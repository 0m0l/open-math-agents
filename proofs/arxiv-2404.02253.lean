import OMAStatements.S_arxiv_2404_02253
import Mathlib

namespace OMA_H_O
open OMA.S_arxiv_2404_02253

theorem seqPow_comm {A : Type} [Ring A] (g : ℕ → A) (y : A) (m : ℕ) : ∀ n : ℕ,
    (∀ j ≤ n, Commute y (g j)) → Commute y (seqPow g m n) := by
  induction m with
  | zero =>
    intro n _
    cases n with
    | zero => simp only [seqPow]; exact Commute.one_right y
    | succ n => simp only [seqPow]; exact Commute.zero_right y
  | succ m ih =>
    intro n h
    simp only [seqPow]
    refine Commute.sum_right _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact (h i (by omega)).mul_right (ih _ fun j hj => h j (by omega))

theorem seqPow_zero {A : Type} [Ring A] (g : ℕ → A) (h0 : g 0 = 0) (m : ℕ) :
    seqPow g (m+1) 0 = 0 := by
  simp [seqPow, h0]

theorem seqPow_one {A : Type} [Ring A] (g : ℕ → A) (n : ℕ) : seqPow g 1 n = g n := by
  simp only [seqPow]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [seqPow]
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
    rw [hk]; simp [seqPow]

theorem exp_comm {A : Type} [Ring A] [Algebra ℂ A] (g : ℕ → A) (y : A) (n : ℕ)
    (h : ∀ j ≤ n, Commute y (g j)) : Commute y (expCoeff g n) := by
  unfold expCoeff
  exact Commute.sum_right _ _ _ fun i _ => (seqPow_comm g y i n h).smul_right _

theorem comm_of_exp {A : Type} [Ring A] [Algebra ℂ A] (g : ℕ → A) (y : A) (h0 : g 0 = 0)
    (h : ∀ n, Commute y (expCoeff g n)) (n : ℕ) : Commute y (g n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h0]; exact Commute.zero_right y
    | succ k =>
      have h1 := h (k+1)
      unfold expCoeff at h1
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h1
      have h2 : Commute y (∑ m ∈ Finset.range k,
          (((m+1+1).factorial : ℂ)⁻¹) • seqPow g (m+1+1) (k+1)) := by
        refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
        rw [seqPow]
        refine Commute.sum_right _ _ _ fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        by_cases hi0 : i = 0
        · subst hi0; rw [h0, zero_mul]; exact Commute.zero_right y
        by_cases hik : i = k + 1
        · subst hik; rw [Nat.sub_self, seqPow_zero g h0, mul_zero]; exact Commute.zero_right y
        exact (ih i (by omega)).mul_right (seqPow_comm g y _ _ fun j hj => ih j (by omega))
      have h3 : seqPow g 0 (k+1) = 0 := by simp [seqPow]
      rw [h3, smul_zero, add_zero, zero_add, seqPow_one] at h1
      have h4 := h1.sub_right h2
      simpa using h4

theorem map_seqPow {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    (g : ℕ → A) (m : ℕ) : ∀ n, φ (seqPow g m n) = seqPow (fun k => φ (g k)) m n := by
  induction m with
  | zero => intro n; cases n <;> simp [seqPow]
  | succ m ih => intro n; simp [seqPow, ih]

theorem map_exp {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    (g : ℕ → A) (n : ℕ) : φ (expCoeff g n) = expCoeff (fun k => φ (g k)) n := by
  simp only [expCoeff, map_sum, map_smul, map_seqPow]

def idx {K : Type} : Gen K → K
  | .xPos i _ => i
  | .xNeg i _ => i
  | .phiPos i _ => i
  | .phiNeg i _ => i
  | .invPhiPos i => i
  | .invPhiNeg i => i
  | .h i _ => i

noncomputable def F {K₁ K₂ : Type} (f : K₁ → K₂) : FreeUq K₁ →ₐ[ℂ] FreeUq K₂ :=
  FreeAlgebra.lift ℂ (fun g => freeGen (mapGen f g))

theorem F_gen {K₁ K₂ : Type} (f : K₁ → K₂) (g : Gen K₁) :
    F f (freeGen g) = freeGen (mapGen f g) := by
  simp [F, freeGen]

theorem F_pos {K₁ K₂ : Type} (f : K₁ → K₂) (d : K₂ → ℕ) (q : ℂˣ) (i : K₁) (k : ℕ) :
    F f (expCoeff (hSeqPos (fun i => d (f i)) q i) k) = expCoeff (hSeqPos d q (f i)) k := by
  rw [map_exp]
  congr 1
  funext m
  unfold hSeqPos
  split
  · simp
  · rw [map_smul, F_gen]; rfl

theorem F_neg {K₁ K₂ : Type} (f : K₁ → K₂) (d : K₂ → ℕ) (q : ℂˣ) (i : K₁) (k : ℕ) :
    F f (expCoeff (hSeqNeg (fun i => d (f i)) q i) k) = expCoeff (hSeqNeg d q (f i)) k := by
  rw [map_exp]
  congr 1
  funext m
  unfold hSeqNeg
  split
  · simp
  · rw [map_neg, map_smul, F_gen]; rfl

theorem F_serre {K₁ K₂ : Type} (f : K₁ → K₂) (C : K₂ → K₂ → ℤ) (d : K₂ → ℕ) (q : ℂˣ)
    (sgn : Bool) (i j : K₁) (r' : ℤ) (r : Fin (1 - C (f i) (f j)).toNat → ℤ) :
    F f (qSerreElem (fun i j => C (f i) (f j)) (fun i => d (f i)) q sgn i j r' r) =
      qSerreElem C d q sgn (f i) (f j) r' r := by
  unfold qSerreElem
  cases sgn <;>
  simp only [map_sum, map_smul, map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
    F_gen, if_true, if_false, mapGen, Bool.false_eq_true]

theorem serre_aux {A : Type} [Ring A] [Algebra ℂ A] (x : ℤ → A) (y : A) (u : ℂˣ)
    (h1 : qInt u 1 = 1) (p : ℕ) (hp : p = 1) (r : Fin p → ℤ) :
    ∃ k, (∑ π : Equiv.Perm (Fin p), ∑ ℓ : Fin (p + 1),
    ((-1 : ℂ) ^ ℓ.val * qBinom u p ℓ.val) •
      ((List.ofFn (fun k : Fin ℓ.val => x (r (π ⟨k.val, by omega⟩)))).prod * y *
        (List.ofFn (fun k : Fin (p - ℓ.val) => x (r (π ⟨ℓ.val + k.val, by omega⟩)))).prod))
      = y * x (r k) - x (r k) * y := by
  subst hp
  refine ⟨0, ?_⟩
  have e1 : ∀ x : Fin 1, x = 0 := fun x => Subsingleton.elim _ _
  simp [Fin.sum_univ_two, qBinom, qFact, h1, e1, sub_eq_add_neg]

theorem serre_one {K : Type} (C : K → K → ℤ) (d : K → ℕ) (q : ℂˣ) (sgn : Bool) (i j : K)
    (hq : ((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹ ≠ 0) (hC : C i j = 0)
    (r' : ℤ) (r : Fin (1 - C i j).toNat → ℤ) :
    ∃ k, qSerreElem C d q sgn i j r' r =
      (if sgn then freeGen (.xPos j r') else freeGen (.xNeg j r')) *
        (if sgn then freeGen (.xPos i (r k)) else freeGen (.xNeg i (r k))) -
      (if sgn then freeGen (.xPos i (r k)) else freeGen (.xNeg i (r k))) *
        (if sgn then freeGen (.xPos j r') else freeGen (.xNeg j r')) := by
  have hp : (1 - C i j).toNat = 1 := by rw [hC]; rfl
  have h1 : qInt (q ^ d i) 1 = 1 := by
    unfold qInt; rw [zpow_one, zpow_neg_one]; exact div_self hq
  exact serre_aux (fun t => if sgn then freeGen (.xPos i t) else freeGen (.xNeg i t))
    (if sgn then freeGen (.xPos j r') else freeGen (.xNeg j r')) (q ^ d i) h1 _ hp r

section
variable {K : Type} [DecidableEq K] {C : K → K → ℤ} {d : K → ℕ} {q : ℂˣ} {μ : K → ℤ}
  {B : Type} [Ring B] [Algebra ℂ B] (φ : FreeUq K →ₐ[ℂ] B)
  (H : ∀ a b, UqRel C d q μ a b → φ a = φ b)
  (hq : ∀ i, ((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹ ≠ 0)
include H

theorem inv_comm {y a b : B} (h1 : b * a = 1) (h2 : a * b = 1) (h : Commute y a) :
    Commute y b := by
  have : y * b = b * y := by
    calc y * b = (b * a) * y * b := by rw [h1, one_mul]
      _ = b * (a * y) * b := by noncomm_ring
      _ = b * (y * a) * b := by rw [h.eq]
      _ = b * y * (a * b) := by noncomm_ring
      _ = b * y := by rw [h2, mul_one]
  exact this

theorem invs (i : K) (y : B) (h1 : Commute y (φ (freeGen (.phiPos i 0))))
    (h2 : Commute y (φ (freeGen (.phiNeg i (μ i))))) :
    Commute y (φ (freeGen (.invPhiPos i))) ∧ Commute y (φ (freeGen (.invPhiNeg i))) := by
  have a1 := H _ _ (.invPhiPos_left i)
  have a2 := H _ _ (.invPhiPos_right i)
  have a3 := H _ _ (.invPhiNeg_left i)
  have a4 := H _ _ (.invPhiNeg_right i)
  simp only [map_mul, map_one] at a1 a2 a3 a4
  exact ⟨inv_comm φ H a1 a2 h1, inv_comm φ H a3 a4 h2⟩

theorem lemA (i : K) (y : B) (h1 : Commute y (φ (freeGen (.phiPos i 0))))
    (h2 : Commute y (φ (freeGen (.phiNeg i (μ i)))))
    (h3 : ∀ m, Commute y (φ (freeGen (.h i m)))) :
    (∀ r, Commute y (φ (freeGen (.phiPos i r)))) ∧
    (∀ r, Commute y (φ (freeGen (.phiNeg i r)))) := by
  constructor
  · intro r
    by_cases hr : r < 0
    · rw [H _ _ (.phiPos_neg_zero i r hr), map_zero]; exact Commute.zero_right y
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hr)
    rw [H _ _ (.relPhiPos i k), map_mul, map_exp]
    refine h1.mul_right (exp_comm _ _ _ fun j _ => ?_)
    unfold hSeqPos
    split
    · rw [map_zero]; exact Commute.zero_right y
    · rw [map_smul]; exact (h3 _).smul_right _
  · intro r
    by_cases hr : μ i < r
    · rw [H _ _ (.phiNeg_gt_zero i r hr), map_zero]; exact Commute.zero_right y
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (not_lt.mp hr))
    obtain rfl : r = μ i - (k : ℤ) := by omega
    rw [H _ _ (.relPhiNeg i k), map_mul, map_exp]
    refine h2.mul_right (exp_comm _ _ _ fun j _ => ?_)
    unfold hSeqNeg
    split
    · rw [map_zero]; exact Commute.zero_right y
    · rw [map_neg, map_smul]; exact ((h3 _).smul_right _).neg_right

include hq in
theorem lemB (i : K) (y : B) (h1 : ∀ r, Commute y (φ (freeGen (.phiPos i r))))
    (h2 : ∀ r, Commute y (φ (freeGen (.phiNeg i r)))) (m : {m : ℤ // m ≠ 0}) :
    Commute y (φ (freeGen (.h i m))) := by
  obtain ⟨i1, i2⟩ := invs φ H i y (h1 0) (h2 _)
  have a1 := H _ _ (.invPhiPos_left i)
  have a3 := H _ _ (.invPhiNeg_left i)
  simp only [map_mul, map_one] at a1 a3
  have P := comm_of_exp (fun k => φ (hSeqPos d q i k)) y (by simp [hSeqPos]) (fun n => by
    rw [← map_exp]
    have := H _ _ (.relPhiPos i n)
    rw [map_mul] at this
    have e : φ (expCoeff (hSeqPos d q i) n) =
        φ (freeGen (.invPhiPos i)) * φ (freeGen (.phiPos i n)) := by
      rw [this, ← mul_assoc, a1, one_mul]
    rw [e]; exact i1.mul_right (h1 _))
  have N := comm_of_exp (fun k => φ (hSeqNeg d q i k)) y (by simp [hSeqNeg]) (fun n => by
    rw [← map_exp]
    have := H _ _ (.relPhiNeg i n)
    rw [map_mul] at this
    have e : φ (expCoeff (hSeqNeg d q i) n) =
        φ (freeGen (.invPhiNeg i)) * φ (freeGen (.phiNeg i (μ i - n))) := by
      rw [this, ← mul_assoc, a3, one_mul]
    rw [e]; exact i2.mul_right (h2 _))
  obtain ⟨m, hm⟩ := m
  rcases lt_or_gt_of_ne hm with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨m.natAbs, by omega⟩
    have hk : k ≠ 0 := by omega
    have := N k
    simp only [hSeqNeg, hk, dif_neg, not_false_eq_true, map_neg, map_smul] at this
    have h5 := (this.neg_right).smul_right
      (((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹)⁻¹
    rwa [neg_neg, smul_smul, inv_mul_cancel₀ (hq i), one_smul] at h5
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.natAbs, by omega⟩
    have hk : k ≠ 0 := by omega
    have := P k
    simp only [hSeqPos, hk, dif_neg, not_false_eq_true, map_smul] at this
    have h5 := this.smul_right (((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ (hq i), one_smul] at h5

include hq in
theorem xx (i j : K) (hij : i ≠ j) (h : C i j = 0) (r s : ℤ) :
    Commute (φ (freeGen (.xPos i r))) (φ (freeGen (.xPos j s))) ∧
    Commute (φ (freeGen (.xNeg i r))) (φ (freeGen (.xNeg j s))) ∧
    Commute (φ (freeGen (.xPos i r))) (φ (freeGen (.xNeg j s))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := H _ _ (.qSerre true i j hij s (fun _ => r))
    obtain ⟨k, hk⟩ := serre_one C d q true i j (hq i) h s (fun _ => r)
    rw [hk] at h1
    simp only [if_true, map_sub, map_mul, map_zero] at h1
    exact (sub_eq_zero.mp h1).symm
  · have h1 := H _ _ (.qSerre false i j hij s (fun _ => r))
    obtain ⟨k, hk⟩ := serre_one C d q false i j (hq i) h s (fun _ => r)
    rw [hk] at h1
    simp only [Bool.false_eq_true, if_false, map_sub, map_mul, map_zero] at h1
    exact (sub_eq_zero.mp h1).symm
  · have h1 := H _ _ (.xPos_xNeg i j r s)
    rw [if_neg hij, map_smul, map_zero, map_sub, map_mul, map_mul] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (hq i))

theorem cx (i j : K) (h : C i j = 0) (s : ℤ) :
    (∀ g, idx g = i → (∀ k r, g ≠ .xPos k r) → (∀ k r, g ≠ .xNeg k r) →
      Commute (φ (freeGen (.xPos j s))) (φ (freeGen g)) ∧
      Commute (φ (freeGen (.xNeg j s))) (φ (freeGen g))) := by
  have a1 := H _ _ (.phiPos_xPos i j s)
  have a2 := H _ _ (.phiPos_xNeg i j s)
  have a3 := H _ _ (.phiNeg_xPos i j s)
  have a4 := H _ _ (.phiNeg_xNeg i j s)
  have a5 := fun m => H _ _ (.h_xPos i j m s)
  have a6 := fun m => H _ _ (.h_xNeg i j m s)
  simp only [h, neg_zero, zpow_zero, one_smul, map_mul, mul_zero, qInt, sub_self, zero_div,
    zero_smul, map_zero, map_sub, sub_eq_zero] at a1 a2 a3 a4 a5 a6
  have p := lemA φ H i (φ (freeGen (.xPos j s))) a1.symm a3.symm (fun m => (a5 m).symm)
  have n := lemA φ H i (φ (freeGen (.xNeg j s))) a2.symm a4.symm (fun m => (a6 m).symm)
  have p' := invs φ H i (φ (freeGen (.xPos j s))) a1.symm a3.symm
  have n' := invs φ H i (φ (freeGen (.xNeg j s))) a2.symm a4.symm
  intro g hg n1 n2
  cases g <;> simp only [idx] at hg <;> subst hg
  · exact absurd rfl (n1 _ _)
  · exact absurd rfl (n2 _ _)
  · exact ⟨p.1 _, n.1 _⟩
  · exact ⟨p.2 _, n.2 _⟩
  · exact ⟨p'.1, n'.1⟩
  · exact ⟨p'.2, n'.2⟩
  · exact ⟨(a5 _).symm, (a6 _).symm⟩

include hq in
theorem allcomm (i j : K) (hij : i ≠ j) (h : C i j = 0) (h' : C j i = 0) (g g' : Gen K)
    (hg : idx g = i) (hg' : idx g' = j) : Commute (φ (freeGen g)) (φ (freeGen g')) := by
  have s2 : ∀ i j, i ≠ j → C i j = 0 → C j i = 0 → ∀ g, idx g = i → ∀ s,
      Commute (φ (freeGen g)) (φ (freeGen (.phiPos j s))) ∧
      Commute (φ (freeGen g)) (φ (freeGen (.phiNeg j s))) := by
    intro i j hij h h' g hg s
    have b1 : ∀ r, Commute (φ (freeGen (.phiPos j s))) (φ (freeGen (.phiPos i r))) := fun r => by
      have := H _ _ (.comm_phiPos_phiPos j i s r); rw [map_mul, map_mul] at this; exact this
    have b2 : ∀ r, Commute (φ (freeGen (.phiPos j s))) (φ (freeGen (.phiNeg i r))) := fun r => by
      have := H _ _ (.comm_phiPos_phiNeg j i s r); rw [map_mul, map_mul] at this; exact this
    have b3 : ∀ r, Commute (φ (freeGen (.phiNeg j s))) (φ (freeGen (.phiPos i r))) := fun r => by
      have := H _ _ (.comm_phiPos_phiNeg i j r s); rw [map_mul, map_mul] at this
      exact this.symm
    have b4 : ∀ r, Commute (φ (freeGen (.phiNeg j s))) (φ (freeGen (.phiNeg i r))) := fun r => by
      have := H _ _ (.comm_phiNeg_phiNeg j i s r); rw [map_mul, map_mul] at this; exact this
    have x1 := fun t => cx φ H j i h' t (.phiPos j s) rfl (by simp) (by simp)
    have x2 := fun t => cx φ H j i h' t (.phiNeg j s) rfl (by simp) (by simp)
    cases g <;> simp only [idx] at hg <;> subst hg
    · exact ⟨(x1 _).1, (x2 _).1⟩
    · exact ⟨(x1 _).2, (x2 _).2⟩
    · exact ⟨(b1 _).symm, (b3 _).symm⟩
    · exact ⟨(b2 _).symm, (b4 _).symm⟩
    · exact ⟨(invs φ H _ _ (b1 _) (b2 _)).1.symm, (invs φ H _ _ (b3 _) (b4 _)).1.symm⟩
    · exact ⟨(invs φ H _ _ (b1 _) (b2 _)).2.symm, (invs φ H _ _ (b3 _) (b4 _)).2.symm⟩
    · exact ⟨(lemB φ H hq _ _ b1 b2 _).symm, (lemB φ H hq _ _ b3 b4 _).symm⟩
  have t := s2 i j hij h h' g hg
  have t' := s2 j i hij.symm h' h g' hg'
  cases g' <;> simp only [idx] at hg' <;> subst hg'
  · cases g <;> simp only [idx] at hg <;> subst hg
    · exact (xx φ H hq _ _ hij h _ _).1
    · exact (xx φ H hq _ _ hij.symm h' _ _).2.2.symm
    all_goals exact (cx φ H _ _ h _ _ rfl (by simp) (by simp)).1.symm
  · cases g <;> simp only [idx] at hg <;> subst hg
    · exact (xx φ H hq _ _ hij h _ _).2.2
    · exact (xx φ H hq _ _ hij h _ _).2.1
    all_goals exact (cx φ H _ _ h _ _ rfl (by simp) (by simp)).2.symm
  · exact (t _).1
  · exact (t _).2
  · exact (invs φ H _ _ (t _).1 (t _).2).1
  · exact (invs φ H _ _ (t _).1 (t _).2).2
  · exact lemB φ H hq _ _ (fun s => (t s).1) (fun s => (t s).2) _
end

theorem relmap {K K₁ : Type} [DecidableEq K] [DecidableEq K₁] (C : K → K → ℤ) (d : K → ℕ)
    (q : ℂˣ) (μ : K → ℤ) (f : K₁ → K) (hf : Function.Injective f) (a b : FreeUq K₁)
    (h : UqRel (fun i j => C (f i) (f j)) (fun i => d (f i)) q (fun i => μ (f i)) a b) :
    UqRel C d q μ (F f a) (F f b) := by
  cases h with
  | xPos_xNeg i j r s =>
    have := UqRel.xPos_xNeg (C := C) (d := d) (q := q) (μ := μ) (f i) (f j) r s
    by_cases hij : i = j
    · subst hij
      simpa only [map_mul, map_sub, map_smul, F_gen, mapGen, if_true] using this
    · rw [if_neg (fun h => hij (hf h))] at this
      simpa only [map_mul, map_sub, map_smul, F_gen, mapGen, if_neg hij, map_zero] using this
  | qSerre sgn i j hij r' r =>
    rw [F_serre, map_zero]; exact .qSerre sgn _ _ (fun h => hij (hf h)) r' r
  | relPhiPos i k => rw [map_mul, F_pos, F_gen, F_gen]; exact .relPhiPos _ k
  | relPhiNeg i k => rw [map_mul, F_neg, F_gen, F_gen]; exact .relPhiNeg _ k
  | _ =>
    simp only [map_mul, map_sub, map_smul, map_one, map_zero, F_gen, mapGen]
    constructor <;> assumption

theorem same {K : Type} [DecidableEq K] {C : K → K → ℤ} {d : K → ℕ}
    {q : ℂˣ} {μ : K → ℤ}
    {B : Type} [Ring B] [Algebra ℂ B] (φ : FreeUq K →ₐ[ℂ] B)
    (cov : ∀ i j, (∃ (K₁ : Type) (_ : DecidableEq K₁) (f : K₁ → K) (_ : Function.Injective f)
      (_ : ∀ a b, UqRel (fun i j => C (f i) (f j)) (fun i => d (f i)) q (fun i => μ (f i)) a b →
      φ (F f a) = φ (F f b)) (i' j' : K₁), f i' = i ∧ f j' = j) ∨
      (i ≠ j ∧ C i j = 0 ∧ (∀ g g', idx g = i → idx g' = j →
        Commute (φ (freeGen g)) (φ (freeGen g')))))
    (hq : ∀ i, ((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹ ≠ 0)
    (a b : FreeUq K) (h : UqRel C d q μ a b) : φ a = φ b := by
  have key : ∀ i j, (∀ (K₁ : Type) (_ : DecidableEq K₁) (f : K₁ → K) (_ : Function.Injective f)
      (_ : ∀ a b, UqRel (fun i j => C (f i) (f j)) (fun i => d (f i)) q (fun i => μ (f i)) a b →
      φ (F f a) = φ (F f b)) (i' j' : K₁), f i' = i → f j' = j → φ a = φ b) →
      (True → i ≠ j → C i j = 0 → (∀ g g', idx g = i → idx g' = j →
        Commute (φ (freeGen g)) (φ (freeGen g'))) →
        ((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹ ≠ 0 → φ a = φ b) →
      φ a = φ b := by
    intro i j h1 h2
    rcases cov i j with ⟨K₁, ins, f, hf, H, i', j', e1, e2⟩ | ⟨e, c, hc⟩
    · exact h1 K₁ ins f hf H i' j' e1 e2
    · exact h2 trivial e c hc (hq i)
  cases h with
  | invPhiPos_left i =>
    refine key i i ?_ (fun _ e => absurd rfl e)
    rintro K₁ _ f hf H i' _ rfl _
    simpa only [map_mul, map_one, F_gen, mapGen] using H _ _ (.invPhiPos_left i')
  | invPhiPos_right i =>
    refine key i i ?_ (fun _ e => absurd rfl e)
    rintro K₁ _ f hf H i' _ rfl _
    simpa only [map_mul, map_one, F_gen, mapGen] using H _ _ (.invPhiPos_right i')
  | invPhiNeg_left i =>
    refine key i i ?_ (fun _ e => absurd rfl e)
    rintro K₁ _ f hf H i' _ rfl _
    simpa only [map_mul, map_one, F_gen, mapGen] using H _ _ (.invPhiNeg_left i')
  | invPhiNeg_right i =>
    refine key i i ?_ (fun _ e => absurd rfl e)
    rintro K₁ _ f hf H i' _ rfl _
    simpa only [map_mul, map_one, F_gen, mapGen] using H _ _ (.invPhiNeg_right i')
  | phiPos_neg_zero i r hr =>
    refine key i i ?_ (fun _ e => absurd rfl e)
    rintro K₁ _ f hf H i' _ rfl _
    simpa only [map_zero, F_gen, mapGen] using H _ _ (.phiPos_neg_zero i' r hr)
  | phiNeg_gt_zero i r hr =>
    refine key i i ?_ (fun _ e => absurd rfl e)
    rintro K₁ _ f hf H i' _ rfl _
    simpa only [map_zero, F_gen, mapGen] using H _ _ (.phiNeg_gt_zero i' r hr)
  | relPhiPos i k =>
    refine key i i ?_ (fun _ e => absurd rfl e)
    rintro K₁ _ f hf H i' _ rfl _
    have := H _ _ (.relPhiPos i' k)
    rw [map_mul (F f), F_pos, F_gen, F_gen] at this
    exact this
  | relPhiNeg i k =>
    refine key i i ?_ (fun _ e => absurd rfl e)
    rintro K₁ _ f hf H i' _ rfl _
    have := H _ _ (.relPhiNeg i' k)
    rw [map_mul (F f), F_neg, F_gen, F_gen] at this
    exact this
  | comm_phiPos_phiPos i j r s =>
    refine key i j ?_ (fun _ _ _ c _ => by rw [map_mul, map_mul]; exact c _ _ rfl rfl)
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, F_gen, mapGen] using H _ _ (.comm_phiPos_phiPos i' j' r s)
  | comm_phiNeg_phiNeg i j r s =>
    refine key i j ?_ (fun _ _ _ c _ => by rw [map_mul, map_mul]; exact c _ _ rfl rfl)
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, F_gen, mapGen] using H _ _ (.comm_phiNeg_phiNeg i' j' r s)
  | comm_phiPos_phiNeg i j r s =>
    refine key i j ?_ (fun _ _ _ c _ => by rw [map_mul, map_mul]; exact c _ _ rfl rfl)
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, F_gen, mapGen] using H _ _ (.comm_phiPos_phiNeg i' j' r s)
  | phiPos_xPos i j r =>
    refine key i j ?_ (fun _ _ z c _ => by
      simp only [z, neg_zero, zpow_zero, one_smul, map_mul]; exact c _ _ rfl rfl)
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, map_smul, F_gen, mapGen] using H _ _ (.phiPos_xPos i' j' r)
  | phiPos_xNeg i j r =>
    refine key i j ?_ (fun _ _ z c _ => by
      simp only [z, neg_zero, zpow_zero, one_smul, map_mul]; exact c _ _ rfl rfl)
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, map_smul, F_gen, mapGen] using H _ _ (.phiPos_xNeg i' j' r)
  | phiNeg_xPos i j r =>
    refine key i j ?_ (fun _ _ z c _ => by
      simp only [z, neg_zero, zpow_zero, one_smul, map_mul]; exact c _ _ rfl rfl)
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, map_smul, F_gen, mapGen] using H _ _ (.phiNeg_xPos i' j' r)
  | phiNeg_xNeg i j r =>
    refine key i j ?_ (fun _ _ z c _ => by
      simp only [z, neg_zero, zpow_zero, one_smul, map_mul]; exact c _ _ rfl rfl)
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, map_smul, F_gen, mapGen] using H _ _ (.phiNeg_xNeg i' j' r)
  | h_xPos i j m r =>
    refine key i j ?_ (fun _ _ z c _ => by
      simp only [z, mul_zero, qInt, neg_zero, sub_self, zero_div, zero_smul, map_mul, map_sub,
        map_zero]
      exact sub_eq_zero.mpr (c _ _ rfl rfl))
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, map_sub, map_smul, F_gen, mapGen] using H _ _ (.h_xPos i' j' m r)
  | h_xNeg i j m r =>
    refine key i j ?_ (fun _ _ z c _ => by
      simp only [z, mul_zero, qInt, neg_zero, sub_self, zero_div, zero_smul, map_mul, map_sub,
        map_zero]
      exact sub_eq_zero.mpr (c _ _ rfl rfl))
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, map_sub, map_smul, F_gen, mapGen] using H _ _ (.h_xNeg i' j' m r)
  | xPos_xNeg i j r s =>
    refine key i j ?_ (fun _ e _ c _ => by
      rw [if_neg e, map_smul, map_sub, map_mul, map_mul, (c _ _ rfl rfl).eq, sub_self, smul_zero,
        map_zero])
    rintro K₁ _ f hf H i' j' rfl rfl
    have := H _ _ (.xPos_xNeg i' j' r s)
    by_cases hij : i' = j'
    · subst hij
      simpa only [map_mul, map_sub, map_smul, F_gen, mapGen, if_true] using this
    · rw [if_neg (fun h => hij (hf h))]
      simpa only [map_mul, map_sub, map_smul, F_gen, mapGen, if_neg hij, map_zero] using this
  | xPos_supp i j r s =>
    refine key i j ?_ (fun _ _ z c _ => by
      simp only [z, neg_zero, zpow_zero, one_smul, map_mul, map_sub]
      rw [(c _ _ rfl rfl).eq, (c (.xPos i r) (.xPos j (s+1)) rfl rfl).eq, sub_self, sub_self])
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, map_sub, map_smul, F_gen, mapGen] using H _ _ (.xPos_supp i' j' r s)
  | xNeg_supp i j r s =>
    refine key i j ?_ (fun _ _ z c _ => by
      simp only [z, neg_zero, zpow_zero, one_smul, map_mul, map_sub]
      rw [(c _ _ rfl rfl).eq, (c (.xNeg i r) (.xNeg j (s+1)) rfl rfl).eq, sub_self, sub_self])
    rintro K₁ _ f hf H i' j' rfl rfl
    simpa only [map_mul, map_sub, map_smul, F_gen, mapGen] using H _ _ (.xNeg_supp i' j' r s)
  | qSerre sgn i j hij r' r =>
    refine key i j ?_ (fun _ _ z c hq => by
      obtain ⟨k, hk⟩ := serre_one C d q sgn i j hq z r' r
      rw [hk, map_sub, map_mul, map_mul, map_zero, sub_eq_zero]
      cases sgn
      · exact (c (.xNeg i (r k)) (.xNeg j r') rfl rfl).symm
      · exact (c (.xPos i (r k)) (.xPos j r') rfl rfl).symm)
    rintro K₁ _ f hf H i' j' rfl rfl
    have := H _ _ (.qSerre sgn i' j' (fun h => hij (congrArg f h)) r' r)
    rw [F_serre, map_zero (F f)] at this
    exact this

theorem mapGen_inj {K₁ K : Type} (f : K₁ → K) (hf : Function.Injective f) :
    Function.Injective (mapGen f) := by
  intro a b h
  cases a <;> cases b <;> simp_all [mapGen, hf.eq_iff]

theorem idx_map {K₁ K : Type} (f : K₁ → K) (g : Gen K₁) : idx (mapGen f g) = f (idx g) := by
  cases g <;> rfl

theorem ex_map {K₁ K : Type} (f : K₁ → K) (g : Gen K) (i : K₁) (h : f i = idx g) :
    ∃ g', mapGen f g' = g := by
  cases g <;> simp only [idx] at h <;> subst h
  · exact ⟨.xPos i _, rfl⟩
  · exact ⟨.xNeg i _, rfl⟩
  · exact ⟨.phiPos i _, rfl⟩
  · exact ⟨.phiNeg i _, rfl⟩
  · exact ⟨.invPhiPos i, rfl⟩
  · exact ⟨.invPhiNeg i, rfl⟩
  · exact ⟨.h i _, rfl⟩

theorem comm_free {X Y B : Type} [Ring B] [Algebra ℂ B] (α : FreeAlgebra ℂ X →ₐ[ℂ] B)
    (β : FreeAlgebra ℂ Y →ₐ[ℂ] B)
    (h : ∀ x y, Commute (α (FreeAlgebra.ι ℂ x)) (β (FreeAlgebra.ι ℂ y))) (a b) :
    Commute (α a) (β b) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | grade1 x =>
    induction b using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
    | grade1 y => exact h x y

open TensorProduct in
theorem general {K K₁ K₂ : Type} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
    (C : K → K → ℤ) (d : K → ℕ) (q : ℂˣ) (μ : K → ℤ) (f₁ : K₁ → K) (f₂ : K₂ → K)
    (i₁ : Function.Injective f₁) (i₂ : Function.Injective f₂) (dis : ∀ i j, f₁ i ≠ f₂ j)
    (cov : ∀ k, (∃ i, f₁ i = k) ∨ ∃ i, f₂ i = k)
    (hq : ∀ i, ((q ^ d i : ℂˣ) : ℂ) - ((q ^ d i : ℂˣ) : ℂ)⁻¹ ≠ 0)
    (hC : ∀ i j, C (f₁ i) (f₂ j) = 0) (hC' : ∀ i j, C (f₂ j) (f₁ i) = 0) :
    ∃ e : TensorProduct ℂ
        (UqMu (fun i j => C (f₁ i) (f₁ j)) (fun i => d (f₁ i)) q (fun i => μ (f₁ i)))
        (UqMu (fun i j => C (f₂ i) (f₂ j)) (fun i => d (f₂ i)) q (fun i => μ (f₂ i)))
        ≃ₐ[ℂ] UqMu C d q μ,
      (∀ g, e (uqGen (fun i j => C (f₁ i) (f₁ j)) (fun i => d (f₁ i)) q (fun i => μ (f₁ i)) g
          ⊗ₜ[ℂ] 1) = uqGen C d q μ (mapGen f₁ g)) ∧
      (∀ g, e (1 ⊗ₜ[ℂ] uqGen (fun i j => C (f₂ i) (f₂ j)) (fun i => d (f₂ i)) q
          (fun i => μ (f₂ i)) g) = uqGen C d q μ (mapGen f₂ g)) := by
  classical
  set R := UqRel C d q μ with hR
  set R₁ := UqRel (fun i j => C (f₁ i) (f₁ j)) (fun i => d (f₁ i)) q (fun i => μ (f₁ i)) with hR₁
  set R₂ := UqRel (fun i j => C (f₂ i) (f₂ j)) (fun i => d (f₂ i)) q (fun i => μ (f₂ i)) with hR₂
  let π := RingQuot.mkAlgHom ℂ R
  let π₁ := RingQuot.mkAlgHom ℂ R₁
  let π₂ := RingQuot.mkAlgHom ℂ R₂
  have Hπ : ∀ a b, R a b → π a = π b := fun a b h => RingQuot.mkAlgHom_rel ℂ h
  let m₁ : RingQuot R₁ →ₐ[ℂ] RingQuot R := RingQuot.liftAlgHom ℂ
    ⟨π.comp (F f₁), fun a b h => Hπ _ _ (relmap C d q μ f₁ i₁ a b h)⟩
  let m₂ : RingQuot R₂ →ₐ[ℂ] RingQuot R := RingQuot.liftAlgHom ℂ
    ⟨π.comp (F f₂), fun a b h => Hπ _ _ (relmap C d q μ f₂ i₂ a b h)⟩
  have hm₁ : ∀ x, m₁ (π₁ x) = π (F f₁ x) := fun x => RingQuot.liftAlgHom_mkAlgHom_apply ..
  have hm₂ : ∀ x, m₂ (π₂ x) = π (F f₂ x) := fun x => RingQuot.liftAlgHom_mkAlgHom_apply ..
  have hc : ∀ a b, Commute (m₁ a) (m₂ b) := by
    intro a b
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ R₁ a
    obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ R₂ b
    have := comm_free (π.comp (F f₁)) (π.comp (F f₂)) (fun x y => by
      have e1 := F_gen f₁ x
      have e2 := F_gen f₂ y
      unfold freeGen at e1 e2
      rw [AlgHom.comp_apply, AlgHom.comp_apply, e1, e2]
      exact allcomm π Hπ hq _ _ (dis (idx x) (idx y)) (hC _ _) (hC' _ _) _ _
        (idx_map _ _) (idx_map _ _)) a b
    have h1 := hm₁ a
    have h2 := hm₂ b
    change Commute (m₁ (π₁ a)) (m₂ (π₂ b))
    rw [h1, h2]; exact this
  let Φ := Algebra.TensorProduct.lift m₁ m₂ hc
  let v : Gen K → RingQuot R₁ ⊗[ℂ] RingQuot R₂ :=
    Function.extend (mapGen f₁) (fun g => π₁ (freeGen g) ⊗ₜ 1)
      (Function.extend (mapGen f₂) (fun g => 1 ⊗ₜ π₂ (freeGen g)) 0)
  have v₁ : ∀ g, v (mapGen f₁ g) = π₁ (freeGen g) ⊗ₜ 1 := fun g =>
    (mapGen_inj f₁ i₁).extend_apply _ _ g
  have v₂ : ∀ g, v (mapGen f₂ g) = 1 ⊗ₜ π₂ (freeGen g) := fun g => by
    have : ¬ ∃ a, mapGen f₁ a = mapGen f₂ g := by
      rintro ⟨a, ha⟩
      have := congrArg idx ha
      rw [idx_map, idx_map] at this
      exact dis _ _ this
    change Function.extend _ _ _ _ = _
    rw [Function.extend_apply' _ _ _ this]
    exact (mapGen_inj f₂ i₂).extend_apply _ _ g
  let φ := FreeAlgebra.lift ℂ v
  have φg : ∀ g, φ (freeGen g) = v g := fun g => FreeAlgebra.lift_ι_apply v g
  have c₁ : φ.comp (F f₁) = (Algebra.TensorProduct.includeLeft).comp π₁ := by
    apply FreeAlgebra.hom_ext
    funext g
    change φ (F f₁ (freeGen g)) = π₁ (freeGen g) ⊗ₜ 1
    rw [F_gen, φg, v₁]
  have c₂ : φ.comp (F f₂) = (Algebra.TensorProduct.includeRight).comp π₂ := by
    apply FreeAlgebra.hom_ext
    funext g
    change φ (F f₂ (freeGen g)) = 1 ⊗ₜ π₂ (freeGen g)
    rw [F_gen, φg, v₂]
  have H₁ : ∀ a b, R₁ a b → φ (F f₁ a) = φ (F f₁ b) := fun a b h => by
    have e := RingQuot.mkAlgHom_rel ℂ h
    have ea := DFunLike.congr_fun c₁ a
    have eb := DFunLike.congr_fun c₁ b
    exact ea.trans ((congrArg (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ)
      (B := RingQuot R₂)) e).trans eb.symm)
  have H₂ : ∀ a b, R₂ a b → φ (F f₂ a) = φ (F f₂ b) := fun a b h => by
    have e := RingQuot.mkAlgHom_rel ℂ h
    have ea := DFunLike.congr_fun c₂ a
    have eb := DFunLike.congr_fun c₂ b
    exact ea.trans ((congrArg (Algebra.TensorProduct.includeRight (R := ℂ)
      (A := RingQuot R₁)) e).trans eb.symm)
  have cr : ∀ i j g g', idx g = f₁ i → idx g' = f₂ j →
      Commute (φ (freeGen g)) (φ (freeGen g')) := by
    intro i j g g' h h'
    obtain ⟨g, rfl⟩ := ex_map f₁ g i h.symm
    obtain ⟨g', rfl⟩ := ex_map f₂ g' j h'.symm
    rw [φg, φg, v₁, v₂]
    change _ * _ = _ * _
    simp
  have Hφ : ∀ a b, R a b → φ a = φ b := by
    refine same (B := RingQuot R₁ ⊗[ℂ] RingQuot R₂) φ (fun i j => ?_) hq
    rcases cov i with ⟨i', hi⟩ | ⟨i', hi⟩ <;> rcases cov j with ⟨j', hj⟩ | ⟨j', hj⟩
    · exact Or.inl ⟨K₁, inferInstance, f₁, i₁, H₁, i', j', hi, hj⟩
    · subst hi hj
      exact Or.inr ⟨dis _ _, hC _ _, fun g g' h h' => cr _ _ g g' h h'⟩
    · subst hi hj
      exact Or.inr ⟨(dis _ _).symm, hC' _ _, fun g g' h h' => (cr _ _ g' g h' h).symm⟩
    · exact Or.inl ⟨K₂, inferInstance, f₂, i₂, H₂, i', j', hi, hj⟩
  let Ψ : RingQuot R →ₐ[ℂ] RingQuot R₁ ⊗[ℂ] RingQuot R₂ := RingQuot.liftAlgHom ℂ ⟨φ, Hφ⟩
  have hΨ : ∀ x, Ψ (π x) = φ x := fun x => RingQuot.liftAlgHom_mkAlgHom_apply ..
  have Φ₁ : ∀ x, Φ (π₁ x ⊗ₜ 1) = π (F f₁ x) := fun x => by
    rw [← hm₁]; simp [Φ]
  have Φ₂ : ∀ x, Φ (1 ⊗ₜ π₂ x) = π (F f₂ x) := fun x => by
    rw [← hm₂]; simp [Φ]
  have E₁ : Φ.comp Ψ = AlgHom.id ℂ _ := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext g
    change Φ (Ψ (π (freeGen g))) = π (freeGen g)
    rw [hΨ, φg]
    rcases cov (idx g) with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨g, rfl⟩ := ex_map f₁ g i hi
      rw [v₁, Φ₁, F_gen]
    · obtain ⟨g, rfl⟩ := ex_map f₂ g i hi
      rw [v₂, Φ₂, F_gen]
  have E₂ : Ψ.comp Φ = AlgHom.id ℂ _ := by
    apply Algebra.TensorProduct.ext
    · apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext g
      change Ψ (Φ (π₁ (freeGen g) ⊗ₜ 1)) = π₁ (freeGen g) ⊗ₜ 1
      rw [Φ₁, hΨ, F_gen, φg, v₁]
    · apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext g
      change Ψ (Φ (1 ⊗ₜ π₂ (freeGen g))) = 1 ⊗ₜ π₂ (freeGen g)
      rw [Φ₂, hΨ, F_gen, φg, v₂]
  refine ⟨AlgEquiv.ofAlgHom Φ Ψ E₁ E₂, fun g => ?_, fun g => ?_⟩
  · exact (Φ₁ (freeGen g)).trans (congrArg π (F_gen f₁ g))
  · exact (Φ₂ (freeGen g)).trans (congrArg π (F_gen f₂ g))

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_02253.main := by
  intro n C d q μ J J' hd hsym _ _ hq hsub hC
  have hC0 : ∀ j ∈ J \ J', ∀ j' ∈ J', C j' j = 0 := by
    intro j hj j' hj'
    have h := hsym j' j
    rw [hC j hj j' hj', mul_zero] at h
    have := hd j'
    exact (mul_eq_zero.mp h).resolve_left (by omega)
  refine OMA_H_O.general (K := {i : Fin n // i ∈ J}) (K₁ := {i : Fin n // i ∈ J'})
    (K₂ := {i : Fin n // i ∈ J \ J'}) (fun i j => C i.val j.val) (fun i => d i.val) q
    (fun i => μ i.val) (fun i => ⟨i.val, hsub i.property⟩)
    (fun i => ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b h; exact Subtype.ext (congrArg (fun x => x.val) h)
  · intro a b h; exact Subtype.ext (congrArg (fun x => x.val) h)
  · intro a b h
    have h' : a.val = b.val := congrArg (fun x => x.val) h
    exact (Finset.mem_sdiff.mp b.property).2 (h' ▸ a.property)
  · intro k
    by_cases h : k.val ∈ J'
    · exact Or.inl ⟨⟨k.val, h⟩, rfl⟩
    · exact Or.inr ⟨⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, h⟩⟩, rfl⟩
  · intro i h
    have h0 : ((q ^ d i.val : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have h1 := sub_eq_zero.mp h
    have h2 : ((q ^ d i.val : ℂˣ) : ℂ) * ((q ^ d i.val : ℂˣ) : ℂ) = 1 := by
      nth_rewrite 2 [h1]; exact mul_inv_cancel₀ h0
    refine hq (d i.val + d i.val) (by have := hd i.val; omega) ?_
    rw [pow_add]; simpa using h2
  · intro i j; exact hC0 _ j.property _ i.property
  · intro i j; exact hC _ j.property _ i.property
