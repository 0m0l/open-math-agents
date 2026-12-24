import OMAStatements.S_mo_359169
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Ring

open OMA.S_mo_359169
open scoped BigOperators

namespace OMA.P_mo_359169

theorem chain_zero {G : Groupoid} {y : G.Obj} (c : Chain G 0 y) :
    c = Chain.nil y := by cases c; rfl

theorem cons_eq {G : Groupoid} {n : Nat} {x y : G.Obj} {f g : G.Mor}
    (h : f = g) (hf : G.src f = x) (hf' : G.tgt f = y)
    (hg : G.src g = x) (hg' : G.tgt g = y) (r : Chain G n x) :
    Chain.cons f hf hf' r = Chain.cons g hg hg' r := by cases h; rfl

theorem keep_step {G : Groupoid} {n : Nat} {x y : G.Obj} {f : G.Mor}
    (hs : G.src f = x) (ht : G.tgt f = y) (r : Chain G (n+1) x) (i : Fin (n+1)) :
    faceKeepTgt G (n+1) i.succ (Chain.cons f hs ht r) =
      Chain.cons f hs ht (faceKeepTgt G n i r) := by cases i; rfl

theorem keep_comm (G : Groupoid) (n : Nat) {y : G.Obj} (r : Chain G (n+2) y)
    (i j : Fin (n+1)) (h : i ≤ j) :
    faceKeepTgt G n i (faceKeepTgt G (n+1) j.succ r) =
      faceKeepTgt G n j (faceKeepTgt G (n+1) i.castSucc r) := by
  induction n generalizing y with
  | zero => exact (chain_zero _).trans (chain_zero _).symm
  | succ n ih =>
    cases r with
    | cons f hf hf' r =>
      revert h
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        cases r with
        | cons g hg hg' r =>
          cases r with
          | cons k hk hk' r =>
            simp only [keep_step]
            apply cons_eq
            exact (G.comp_assoc f g k _ _).symm
      · intro _
        cases r with
        | cons g hg hg' r =>
          simp only [keep_step, ← Fin.succ_castSucc]
          rfl
      · intro h
        change i.val + 1 ≤ 0 at h
        omega
      · intro h
        simp only [← Fin.succ_castSucc, keep_step]
        rw [ih _ i j (Fin.succ_le_succ_iff.mp h)]

theorem face_step {G : Groupoid} {n : Nat} (i : Fin (n+1)) (s : Nerve G (n+1)) :
    face G n i.succ s = ⟨s.1, faceKeepTgt G n i s.2⟩ := by
  cases i; cases s; rfl

theorem face_comm (G : Groupoid) (n : Nat) (s : Nerve G (n+2))
    (i j : Fin (n+2)) (h : i ≤ j) :
    face G n i (face G (n+1) j.succ s) =
      face G n j (face G (n+1) i.castSucc s) := by
  rcases s with ⟨y, r⟩
  cases r with
  | cons f hf hf' r =>
    revert h
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      cases r
      rfl
    · intro _
      simp only [face_step, keep_step]
      rfl
    · intro h
      change i.val + 1 ≤ 0 at h
      omega
    · intro h
      exact congrArg (fun t : Chain G n y => (⟨y,t⟩ : Nerve G n))
        (keep_comm G n (Chain.cons f hf hf' r) i j (Fin.succ_le_succ_iff.mp h))

theorem sum_eq {n : Nat} (f : Fin n → Int) : sumFinInt f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, Fin.sum_univ_castSucc, ih]

theorem sign_succ (i : Nat) : altSign (i+1) = -altSign i := by
  unfold altSign
  split <;> split <;> omega

theorem square (G : Groupoid) (n : Nat) (c : Nerve G n → Int) (s : Nerve G (n+2)) :
    nerveDiff G (n+1) (nerveDiff G n c) s = 0 := by
  simp only [nerveDiff, sum_eq, Finset.mul_sum, ← Finset.sum_product']
  let P := Fin (n+3) × Fin (n+2)
  let S : Finset P := {ij | ij.1.val ≤ ij.2.val}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (ij.2.succ, Fin.castLT ij.1 (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.2.isLt))
  apply Finset.sum_bij φ
  · intro ij hij
    simp [S, φ] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    exact Prod.ext (Fin.ext (congrArg (fun x : P => x.2.val) h))
      (Fin.succ_injective _ (congrArg Prod.fst h))
  · rintro ⟨i,j⟩ hij
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij
    have hi : i ≠ 0 := by intro e; subst i; simp at hij
    refine ⟨(j.castSucc, i.pred hi), ?_, ?_⟩
    · simpa [S] using Nat.le_sub_one_of_lt hij
    · simp [φ]
  · rintro ⟨i,j⟩ hij
    have h : i.val ≤ j.val := (Finset.mem_filter.mp hij).2
    let k : Fin (n+2) := i.castLT (lt_of_le_of_lt h j.isLt)
    have hk : k.castSucc = i := Fin.ext rfl
    have hc := face_comm G n s k j h
    rw [hk] at hc
    change altSign i.val * (altSign j.val * c (face G n j (face G (n+1) i s))) =
      -(altSign (j.val+1) * (altSign i.val * c (face G n k (face G (n+1) j.succ s))))
    rw [hc, sign_succ]
    ring

theorem cone_step {X : Type} (x : X) (n : Nat) (i : Fin (n+2))
    (s : Nerve (PairGroupoid X) (n+1)) :
    face (PairGroupoid X) (n+1) i.succ (pairCone x (n+1) s) =
      pairCone x n (face (PairGroupoid X) n i s) := by
  rcases s with ⟨y,r⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · cases r with
    | cons f hf hf' r =>
      rcases f with ⟨a,b⟩
      change b = _ at hf
      subst b
      rfl
  · cases j; rfl

theorem contract {X : Type} (x : X) (n : Nat)
    (c : Nerve (PairGroupoid X) (n+1) → Int) (s : Nerve (PairGroupoid X) (n+1)) :
    nerveDiff (PairGroupoid X) n (pairHomotopy x n c) s +
      pairHomotopy x (n+1) (nerveDiff (PairGroupoid X) (n+1) c) s = c s := by
  simp only [pairHomotopy, nerveDiff, sum_eq]
  nth_rw 2 [Fin.sum_univ_succ]
  simp only [Fin.val_zero, show altSign 0 = 1 by rfl, one_mul, Fin.val_succ,
    sign_succ, cone_step, neg_mul, Finset.sum_neg_distrib]
  have h : face (PairGroupoid X) (n+1) 0 (pairCone x (n+1) s) = s := by cases s; rfl
  rw [h]
  omega

def bg {n : Nat} (b : Bool) (s : Nerve BG_Z2 n) : Nerve BG_Z2 (n+1) :=
  ⟨(), Chain.cons (b,s.1) rfl rfl s.2⟩

def pt : Nerve BG_Z2 0 := ⟨(), @Chain.nil BG_Z2 ()⟩

theorem bg_zero (s : Nerve BG_Z2 0) : s = pt := by
  rcases s with ⟨y, r⟩
  cases r with
  | nil y => cases y; rfl

theorem bg_step {n : Nat} (s : Nerve BG_Z2 (n+1)) : ∃ b r, s = bg b r := by
  rcases s with ⟨y, r⟩
  cases r with
  | cons f hf hf' r =>
    cases y
    rcases f with ⟨b,u⟩
    change u = _ at hf
    subst u
    exact ⟨b, ⟨_,r⟩, rfl⟩

theorem closed (s : Nerve BG_Z2 3) : nerveDiff BG_Z2 2 z2Cocycle s = 0 := by
  obtain ⟨a,r,rfl⟩ := bg_step s
  obtain ⟨b,r,rfl⟩ := bg_step r
  obtain ⟨d,r,rfl⟩ := bg_step r
  rw [bg_zero r]
  cases a <;> cases b <;> cases d <;> rfl

theorem no_int (β : Nerve BG_Z2 1 → Int)
    (h : ∀ s, nerveDiff BG_Z2 1 β s = z2Cocycle s) : False := by
  have h₀ := h (bg false (bg false pt))
  have h₁ := h (bg true (bg true pt))
  change 0 + 1 * β (bg false pt) + (-1) * β (bg false pt) + 1 * β (bg false pt) = 0 at h₀
  change 0 + 1 * β (bg true pt) + (-1) * β (bg false pt) + 1 * β (bg true pt) = 1 at h₁
  omega

def firstBit (s : Nerve BG_Z2 1) : Bool :=
  match s with | ⟨_, Chain.cons f _ _ _⟩ => f.1

theorem rational_class :
    ∃ β : Nerve BG_Z2 1 → Rat, ∀ s, nerveDiffRat BG_Z2 1 β s = Rat.ofInt (z2Cocycle s) := by
  refine ⟨fun s => if firstBit s then 1/2 else 0, ?_⟩
  intro s
  obtain ⟨a,r,rfl⟩ := bg_step s
  obtain ⟨b,r,rfl⟩ := bg_step r
  rw [bg_zero r]
  cases a <;> cases b <;> decide +kernel

theorem twice_class :
    ∃ β : Nerve BG_Z2 1 → Int, ∀ s, nerveDiff BG_Z2 1 β s = 2 * z2Cocycle s := by
  refine ⟨fun s => if firstBit s then 1 else 0, ?_⟩
  intro s
  obtain ⟨a,r,rfl⟩ := bg_step s
  obtain ⟨b,r,rfl⟩ := bg_step r
  rw [bg_zero r]
  cases a <;> cases b <;> rfl

theorem pair_class : PairContraction := by
  refine ⟨fun _ => contract, ?_, ?_⟩
  · intro X x n c hc
    refine ⟨pairHomotopy x n c, fun s => ?_⟩
    have h := contract x n c s
    simpa [pairHomotopy, hc] using h
  · intro X c
    constructor
    · intro h x y
      have h' := h ⟨y, Chain.cons (y,x) rfl rfl (@Chain.nil (PairGroupoid X) x)⟩
      change 0 + 1 * c ⟨x, @Chain.nil (PairGroupoid X) x⟩ +
        (-1) * c ⟨y, @Chain.nil (PairGroupoid X) y⟩ = 0 at h'
      omega
    · intro h s
      rcases s with ⟨y,r⟩
      cases r with
      | cons f hf hf' r =>
        cases r with
        | nil =>
          rename_i x
          change 0 + 1 * c ⟨x, @Chain.nil (PairGroupoid X) x⟩ +
            (-1) * c ⟨y, @Chain.nil (PairGroupoid X) y⟩ = 0
          have he := h x y
          omega

end OMA.P_mo_359169

open OMA.P_mo_359169

theorem OMA.solution : type_of% @OMA.S_mo_359169.main :=
  ⟨square, pair_class, ⟨closed, fun ⟨β,h⟩ => no_int β h, rational_class⟩, twice_class⟩
