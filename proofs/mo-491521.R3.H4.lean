import OMAReductions.R_mo_491521_R3

namespace MO491521Capacity
open Finset

def moves {n : ℕ} (x : Fin (n+1) → Fin 2) : Finset (Fin n) :=
  univ.filter fun i => x i.castSucc ≠ x i.succ

private theorem sameBit (a b c d : Fin 2) (h : (a ≠ b) ↔ (c ≠ d)) :
    (a = c) ↔ (b = d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private theorem samePattern {n : ℕ} {x y : Fin (n+1) → Fin 2}
    (h : moves x = moves y) (i : Fin (n+1)) : (x i = y i) ↔ (x 0 = y 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have he := Finset.ext_iff.mp h i
    simp only [moves, mem_filter, mem_univ, true_and] at he
    exact (sameBit _ _ _ _ he).symm.trans ih

private theorem binaryOther (a b c : Fin 2) (h : a ≠ b) : (b ≠ c) ↔ ¬ (a ≠ c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

theorem lightPattern {n r : ℕ} (z : Fin (n+1) → Fin 2) (hr : 2*r < n+1)
    {x y : Fin (n+1) → Fin 2} (hx : hammingDist x z ≤ r) (hy : hammingDist y z ≤ r)
    (h : moves x = moves y) : x = y := by
  by_cases hh : x 0 = y 0
  · exact funext fun i => (samePattern h i).mpr hh
  · have he (i : Fin (n+1)) : x i ≠ y i := fun hi => hh ((samePattern h i).mp hi)
    have hc : hammingDist x z + hammingDist y z = n+1 := by
      classical
      unfold hammingDist
      have hf : (univ.filter fun i => y i ≠ z i) = (univ.filter fun i => ¬ (x i ≠ z i)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        exact binaryOther _ _ _ (he i)
      rw [hf, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    omega

private def pieces {n : ℕ} (z x : Fin (n+1) → Fin 2) :=
  (moves z \ moves x, moves x \ moves z)

private theorem reconstruct {n : ℕ} {x y z : Fin (n+1) → Fin 2}
    (h : pieces z x = pieces z y) : moves x = moves y := by
  ext i
  have h₁ := Finset.ext_iff.mp (congrArg Prod.fst h) i
  have h₂ := Finset.ext_iff.mp (congrArg Prod.snd h) i
  change (i ∈ moves z \ moves x ↔ i ∈ moves z \ moves y) at h₁
  change (i ∈ moves x \ moves z ↔ i ∈ moves y \ moves z) at h₂
  simp only [mem_sdiff] at h₁ h₂
  tauto

theorem fiberCapacity {n r : ℕ} (z : Fin (n+1) → Fin 2) (hr : 2*r < n+1) (a b : ℕ) :
    (univ.filter fun x : Fin (n+1) → Fin 2 => hammingDist x z ≤ r ∧
      (pieces z x).1.card = a ∧ (pieces z x).2.card = b).card ≤
      (moves z).card.choose a * (n - (moves z).card).choose b := by
  classical
  let center := moves z
  have hc : center ⊆ univ := subset_univ _
  let cap := center.powersetCard a ×ˢ (univ \ center).powersetCard b
  have hcap : cap.card = center.card.choose a * (n - center.card).choose b := by
    simp [cap, card_product, card_powersetCard, card_sdiff_of_subset hc]
  change _ ≤ center.card.choose a * (n - center.card).choose b
  rw [← hcap]
  apply card_le_card_of_injOn (pieces z)
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    apply mem_product.mpr
    constructor
    · apply mem_powersetCard.mpr
      exact ⟨sdiff_subset, hx'.2.1⟩
    · apply mem_powersetCard.mpr
      refine ⟨?_, hx'.2.2⟩
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
  · intro x hx y hy hxy
    exact lightPattern z hr (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 (reconstruct hxy)

theorem moves_card {n : ℕ} (x : Fin (n+1) → Fin 2) :
    (moves x).card = OMA.S_mo_491521.jumps x := by
  unfold OMA.S_mo_491521.jumps
  refine Finset.card_nbij Fin.castSucc ?_ (Fin.castSucc_injective n).injOn ?_
  · intro i hi
    have hi' : x i.castSucc ≠ x i.succ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, ⟨i.succ, rfl, hi'⟩⟩
  · intro j hj
    obtain ⟨i, hv, hne⟩ := (mem_filter.mp hj).2
    let q : Fin n := ⟨j.val, by omega⟩
    have hq : q.castSucc = j := Fin.ext rfl
    have hqi : q.succ = i := Fin.ext hv.symm
    exact ⟨q, mem_filter.mpr ⟨mem_univ _, by simpa only [hq, hqi] using hne⟩, hq⟩

theorem moves_after_pieces {n : ℕ} (z x : Fin (n+1) → Fin 2) :
    (moves x).card = (moves z).card - (pieces z x).1.card + (pieces z x).2.card := by
  have h₁ := card_sdiff_add_card_inter (moves z) (moves x)
  have h₂ := card_sdiff_add_card_inter (moves x) (moves z)
  rw [inter_comm (moves x) (moves z)] at h₂
  dsimp [pieces]
  omega

theorem summedCapacity {n r : ℕ} (z : Fin (n+1) → Fin 2) (hr : 2*r < n+1)
    (t j : ℕ) :
    (univ.filter fun x : Fin (n+1) → Fin 2 => hammingDist x z ≤ r ∧
      (pieces z x).1.card + (pieces z x).2.card = t ∧
      OMA.S_mo_491521.jumps x ≤ j).card ≤
      ∑ a ∈ range ((OMA.S_mo_491521.jumps z) + 1),
        ∑ b ∈ range (n - (OMA.S_mo_491521.jumps z) + 1),
          ((OMA.S_mo_491521.jumps z).choose a) *
          ((n - OMA.S_mo_491521.jumps z).choose b) *
          (if a+b=t ∧ OMA.S_mo_491521.jumps z-a+b≤j then 1 else 0) := by
  classical
  rw [← moves_card z]
  let A (x : Fin (n+1) → Fin 2) := (pieces z x).1.card
  let B (x : Fin (n+1) → Fin 2) := (pieces z x).2.card
  let J := (moves z).card
  let s := univ.filter fun x : Fin (n+1) → Fin 2 => hammingDist x z ≤ r ∧ A x + B x = t ∧
    OMA.S_mo_491521.jumps x ≤ j
  change s.card ≤ ∑ a ∈ range (J+1), ∑ b ∈ range (n-J+1),
    J.choose a * (n-J).choose b * (if a+b=t ∧ J-a+b≤j then 1 else 0)
  have ha (x : Fin (n+1) → Fin 2) : A x ∈ range (J+1) := by
    have h : A x ≤ J := card_le_card sdiff_subset
    exact mem_range.mpr (by omega)
  have hB (x : Fin (n+1) → Fin 2) : B x ∈ range (n-J+1) := by
    have hsub : (pieces z x).2 ⊆ univ \ moves z := by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
    have h := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h
    change B x ≤ n - J at h
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise (f := A) (t := range (J+1)) (fun x _ => ha x)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [card_eq_sum_card_fiberwise (f := B) (t := range (n-J+1)) (fun x _ => hB x)]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hab : a+b=t ∧ J-a+b≤j
  · rw [if_pos hab, mul_one]
    refine (card_le_card ?_).trans (fiberCapacity z hr a b)
    intro x hx
    have hb' := mem_filter.mp hx
    have ha' := mem_filter.mp hb'.1
    have hs' := (mem_filter.mp ha'.1).2
    exact mem_filter.mpr ⟨mem_univ _, hs'.1, ha'.2, hb'.2⟩
  · have he : ((s.filter fun x => A x = a).filter fun x => B x = b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hb' := mem_filter.mp hx
      have ha' := mem_filter.mp hb'.1
      have hs' := (mem_filter.mp ha'.1).2
      have hmove := moves_after_pieces z x
      change (moves x).card = J - A x + B x at hmove
      rw [← moves_card x, hmove] at hs'
      exact hab ⟨by simpa only [ha'.2, hb'.2] using hs'.2.1,
        by simpa only [ha'.2, hb'.2] using hs'.2.2⟩
    simp [he]

end MO491521Capacity
namespace MO491521Seam
open Finset

def step (a b : Fin 2) : ℕ := if a ≠ b then 1 else 0

def path {n : ℕ} (x : Fin (n+1) → Fin 2) := ∑ i : Fin n, step (x i.castSucc) (x i.succ)

def seam {n : ℕ} (x : Fin (n+1) → Fin 2) := step (x 0) (x (Fin.last n))

private theorem step_lt (a b : Fin 2) : step a b < 2 := by
  unfold step
  split <;> decide

private theorem step_parity (a b c : Fin 2) : (step a b + step b c) % 2 = step a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem path_parity {n : ℕ} (x : Fin (n+1) → Fin 2) : path x % 2 = seam x := by
  induction n with
  | zero =>
    have he : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    simp [path, seam, step, he]
  | succ n ih =>
    let y : Fin (n+1) → Fin 2 := fun i => x i.succ
    have he (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    have hp : path x = step (x 0) (y 0) + path y := by
      unfold path
      rw [Fin.sum_univ_succ]
      simp only [y, he, Fin.castSucc_zero]
    rw [hp, Nat.add_mod, ih y]
    have hb := Nat.mod_eq_of_lt (step_lt (x 0) (y 0))
    rw [hb]
    simpa only [seam, y, Fin.succ_last] using step_parity (x 0) (y 0) (x (Fin.last (n+1)))

theorem path_eq_jumps {n : ℕ} (x : Fin (n+1) → Fin 2) :
    path x = OMA.S_mo_491521.jumps x := by
  rw [← MO491521Capacity.moves_card]
  exact Finset.sum_boole (R := ℕ) (fun i : Fin n => x i.castSucc ≠ x i.succ) univ

def augmented {n : ℕ} (twist : ℕ) (x : Fin (n+1) → Fin 2) := path x + (seam x + twist) % 2

theorem augmented_parity {n : ℕ} (j : ℕ) (x : Fin (n+1) → Fin 2) :
    augmented j x % 2 = j % 2 := by
  have hp := path_parity x
  have hd := step_lt (x 0) (x (Fin.last n))
  change seam x < 2 at hd
  unfold augmented
  omega

theorem augmented_center {n : ℕ} (j : ℕ) (z : Fin (n+1) → Fin 2) :
    augmented j z = OMA.S_mo_491521.jumps z + (OMA.S_mo_491521.jumps z+j)%2 := by
  have hp := path_parity z
  have hd := step_lt (z 0) (z (Fin.last n))
  change seam z < 2 at hd
  rw [← path_eq_jumps]
  unfold augmented
  omega

theorem augmented_le {n : ℕ} (j : ℕ) (x : Fin (n+1) → Fin 2)
    (hx : OMA.S_mo_491521.jumps x ≤ j) : augmented j x ≤ j := by
  rw [← path_eq_jumps] at hx
  have hp := augmented_parity j x
  have hb : augmented j x ≤ path x + 1 := by unfold augmented; omega
  omega

end MO491521Seam
namespace MO491521Cyclic
open Finset MO491521Seam

def error (a c : Fin 2) : Fin 2 := if a = c then 0 else 1

def flatStep (a b c d : Fin 2) (twist : ℕ) : ℕ :=
  if (step a b + twist) % 2 = 0 then step (error a c) (error b d) else 0

private theorem reduce_twist (s t : ℕ) : (s+t)%2 = (s+t%2)%2 := by omega

private theorem edgeAccount (a b c d : Fin 2) (t : ℕ) :
    (step c d+t)%2 + step (error a c) (error b d) =
      (step a b+t)%2 + 2 * flatStep a b c d t := by
  unfold flatStep
  simp only [reduce_twist _ t]
  have ht : t%2=0 ∨ t%2=1 := by omega
  rcases ht with ht|ht <;> rw [ht] <;> fin_cases a <;> fin_cases b <;>
    fin_cases c <;> fin_cases d <;> decide

def flatCount {n : ℕ} (j : ℕ) (z x : Fin (n+1) → Fin 2) : ℕ :=
  (∑ i : Fin n, flatStep (z i.castSucc) (z i.succ) (x i.castSucc) (x i.succ) 0) +
  flatStep (z 0) (z (Fin.last n)) (x 0) (x (Fin.last n)) j

def halfChanges {n : ℕ} (v : Fin (n+1) → Fin 2) : ℕ := (path v + seam v)/2

theorem double_halfChanges {n : ℕ} (v : Fin (n+1) → Fin 2) :
    2 * halfChanges v = path v + seam v := by
  have hp := path_parity v
  have hs : seam v < 2 := hp ▸ Nat.mod_lt _ (by decide)
  unfold halfChanges
  omega

theorem countAccount {n : ℕ} (j : ℕ) (z x : Fin (n+1) → Fin 2) :
    augmented j x + 2 * halfChanges (fun i => error (z i) (x i)) =
    augmented j z + 2 * flatCount j z x := by
  let v : Fin (n+1) → Fin 2 := fun i => error (z i) (x i)
  let F (i : Fin n) := flatStep (z i.castSucc) (z i.succ) (x i.castSucc) (x i.succ) 0
  have hmod (a b : Fin 2) : (step a b + 0)%2 = step a b := by
    unfold step
    split <;> decide
  have h₁ : path x + path v = path z + 2 * ∑ i, F i := by
    unfold path
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simpa only [F, v, hmod] using edgeAccount (z i.castSucc) (z i.succ) (x i.castSucc) (x i.succ) 0
  have h₂ : (seam x+j)%2 + seam v = (seam z+j)%2 +
        2 * flatStep (z 0) (z (Fin.last n)) (x 0) (x (Fin.last n)) j :=
    edgeAccount (z 0) (z (Fin.last n)) (x 0) (x (Fin.last n)) j
  change augmented j x + 2 * halfChanges v = augmented j z + 2 * flatCount j z x
  rw [double_halfChanges]
  unfold augmented flatCount
  change path x + (seam x+j)%2 + (path v + seam v) =
    path z + (seam z+j)%2 + 2 * ((∑ i, F i) + flatStep (z 0) (z (Fin.last n)) (x 0) (x (Fin.last n)) j)
  omega

theorem strictLower {n j r u : ℕ} (z x : Fin (n+1) → Fin 2)
    (hJ : (OMA.S_mo_491521.jumps z) + (OMA.S_mo_491521.jumps z+j)%2 + 2*u+1 = j+1+2*r)
    (hx : OMA.S_mo_491521.jumps x ≤ j) (hu : u ≤ r) :
    r-u+flatCount j z x ≤ halfChanges (fun i => error (z i) (x i)) := by
  have hc := countAccount j z x
  rw [augmented_center j z] at hc
  have hle := augmented_le j x hx
  omega

end MO491521Cyclic
namespace MO491521Bonds
open Finset MO491521Seam MO491521Cyclic

def prev {n : ℕ} (i : Fin (n+1)) : Fin (n+1) := i-1

theorem prev_zero (n : ℕ) : prev (0 : Fin (n+1)) = Fin.last n := by
  apply Fin.ext
  simp [prev]

theorem prev_succ {n : ℕ} (i : Fin n) : prev i.succ = i.castSucc := by
  apply Fin.ext
  exact Fin.val_sub_one_of_ne_zero i.succ_ne_zero

theorem prev_add {n : ℕ} (i s : Fin (n+1)) : prev (i+s) = prev i+s := by
  simp only [prev, sub_eq_add_neg]
  ac_rfl

theorem step_symm (a b : Fin 2) : step a b = step b a := by
  simp only [step, ne_comm]

def centerBond {n : ℕ} (j : ℕ) (z : Fin (n+1) → Fin 2) (i : Fin (n+1)) : ℕ :=
  if i = 0 then (seam z+j)%2 else step (z (prev i)) (z i)

def errorBond {n : ℕ} (v : Fin (n+1) → Fin 2) (i : Fin (n+1)) : ℕ :=
  step (v (prev i)) (v i)

abbrev errorWord {n : ℕ} (z x : Fin (n+1) → Fin 2) (i : Fin (n+1)) : Fin 2 :=
  error (z i) (x i)

def flatMask {n : ℕ} (j : ℕ) (z x : Fin (n+1) → Fin 2) : Finset (Fin (n+1)) :=
  univ.filter fun i => centerBond j z i = 0 ∧ errorBond (errorWord z x) i = 1

def centerMask {n : ℕ} (j : ℕ) (z : Fin (n+1) → Fin 2) : Finset (Fin (n+1)) :=
  univ.filter fun i => centerBond j z i = 1

theorem centerBond_lt {n j : ℕ} (z : Fin (n+1) → Fin 2) (i : Fin (n+1)) :
    centerBond j z i < 2 := by
  unfold centerBond
  split
  · exact Nat.mod_lt _ (by decide)
  · unfold step
    split <;> decide

theorem centerMask_card {n j : ℕ} (z : Fin (n+1) → Fin 2) :
    (centerMask j z).card = augmented j z := by
  have hs : (∑ i : Fin (n+1), if centerBond j z i = 1 then (1 : ℕ) else 0) =
      (centerMask j z).card := Finset.sum_boole (R := ℕ) _ univ
  have hb (i : Fin (n+1)) : (if centerBond j z i = 1 then (1 : ℕ) else 0) = centerBond j z i := by
    have hl := centerBond_lt z i (j := j)
    split <;> omega
  rw [← hs]
  simp only [hb]
  rw [Fin.sum_univ_succ]
  simp only [centerBond, Fin.succ_ne_zero, if_false, prev_succ]
  exact Nat.add_comm _ _

theorem errorBond_zero {n : ℕ} (v : Fin (n+1) → Fin 2) : errorBond v 0 = seam v := by
  unfold errorBond seam
  rw [prev_zero, step_symm]

theorem flatMask_card {n j : ℕ} (z x : Fin (n+1) → Fin 2) :
    (flatMask j z x).card = flatCount j z x := by
  have hs : (∑ i : Fin (n+1), if centerBond j z i = 0 ∧ errorBond (errorWord z x) i = 1
      then (1 : ℕ) else 0) = (flatMask j z x).card := Finset.sum_boole (R := ℕ) _ univ
  have hi (a b : Fin 2) : (if step a b = 1 then (1 : ℕ) else 0) = step a b := by
    unfold step
    split <;> decide
  have hp (a b : Fin 2) : step a b % 2 = step a b := by
    unfold step
    split <;> decide
  have he (c : Prop) [Decidable c] (a b : Fin 2) :
      (if c ∧ step a b = 1 then (1 : ℕ) else 0) = (if c then step a b else 0) := by
    by_cases hc : c <;> simp only [hc,true_and,false_and,if_false,if_true,hi]
  rw [← hs, Fin.sum_univ_succ]
  have hz : centerBond j z 0 = (seam z+j)%2 := by
    unfold centerBond
    exact if_pos rfl
  rw [hz, errorBond_zero]
  simp only [centerBond, Fin.succ_ne_zero, if_false, errorBond, prev_succ, seam, he]
  unfold flatCount flatStep
  simp only [Nat.add_zero, hp]
  have hseam := he ((step (z 0) (z (Fin.last n)) + j) % 2 = 0)
    (errorWord z x 0) (errorWord z x (Fin.last n))
  exact (congrArg (fun t : ℕ => t + _) hseam).trans (Nat.add_comm _ _)

theorem masks_disjoint {n j : ℕ} (z x : Fin (n+1) → Fin 2) :
    Disjoint (centerMask j z) (flatMask j z x) := by
  apply Finset.disjoint_left.mpr
  intro i hi hif
  have h₁ := (Finset.mem_filter.mp hi).2
  have h₂ := (Finset.mem_filter.mp hif).2.1
  omega

theorem skip_unchanged {n j : ℕ} (z x : Fin (n+1) → Fin 2) (i : Fin (n+1))
    (hi : i ∉ centerMask j z ∪ flatMask j z x) :
    errorWord z x (prev i) = errorWord z x i := by
  have hz : centerBond j z i ≠ 1 := fun h => hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _,h⟩))
  have hlt := centerBond_lt z i (j := j)
  have hf : centerBond j z i = 0 := by omega
  by_contra hn
  have hb : errorBond (errorWord z x) i = 1 := if_pos hn
  exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _,hf,hb⟩))

end MO491521Bonds

namespace MO491521Contract

abbrev Tagged := List (Bool × Bool)

def valid (h : Bool) : Tagged → Prop
  | [] => True
  | (keep,b) :: xs => (keep = false → b = h) ∧ valid b xs

def retained : Tagged → List Bool
  | [] => []
  | (false,_) :: xs => retained xs
  | (true,b) :: xs => b :: retained xs

def jumps (h : Bool) : List Bool → ℕ
  | [] => 0
  | b :: xs => (if h = b then 0 else 1) + jumps b xs

def endpoint (h : Bool) : List Bool → Bool
  | [] => h
  | b :: xs => endpoint b xs

def weight : List Bool → ℕ
  | [] => 0
  | b :: xs => (if b then 1 else 0) + weight xs

def kept : Tagged → ℕ
  | [] => 0
  | (false,_) :: xs => kept xs
  | (true,_) :: xs => kept xs + 1

theorem retain_length (xs : Tagged) : (retained xs).length = kept xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,b⟩
    cases k <;> simp only [retained, kept, List.length_cons, ih]

theorem retain_stats (h : Bool) (xs : Tagged) (hx : valid h xs) :
    jumps h (retained xs) = jumps h (xs.map Prod.snd) ∧
    endpoint h (retained xs) = endpoint h (xs.map Prod.snd) ∧
    weight (retained xs) ≤ weight (xs.map Prod.snd) := by
  induction xs generalizing h with
  | nil => exact ⟨rfl,rfl,le_rfl⟩
  | cons p xs ih =>
    rcases p with ⟨k,b⟩
    rcases hx with ⟨hs,hx⟩
    obtain ⟨hj,he,hw⟩ := ih b hx
    cases k with
    | false =>
      have hb := hs rfl
      subst b
      simp only [retained, List.map_cons, jumps, endpoint, weight, if_true, zero_add]
      exact ⟨hj,he,le_trans hw (Nat.le_add_left _ _)⟩
    | true =>
      simp only [retained, List.map_cons, jumps, endpoint, weight]
      exact ⟨congrArg (fun t => (if h = b then 0 else 1) + t) hj,
        he,Nat.add_le_add_left hw _⟩

theorem retain_injective (h : Bool) (xs ys : Tagged)
    (hx : valid h xs) (hy : valid h ys)
    (hk : xs.map Prod.fst = ys.map Prod.fst) (hr : retained xs = retained ys) : xs = ys := by
  induction xs generalizing h ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons q ys => simp at hk
  | cons p xs ih =>
    cases ys with
    | nil => simp at hk
    | cons q ys =>
      rcases p with ⟨k,b⟩
      rcases q with ⟨l,c⟩
      have hk' : k = l ∧ xs.map Prod.fst = ys.map Prod.fst := List.cons.inj hk
      obtain ⟨rfl,ht⟩ := hk'
      obtain ⟨hb,hx⟩ := hx
      obtain ⟨hc,hy⟩ := hy
      cases k with
      | false =>
        have eb := hb rfl
        have ec := hc rfl
        subst b
        subst c
        rw [ih h ys hx hy ht hr]
      | true =>
        have hr' : b=c ∧ retained xs = retained ys := List.cons.inj hr
        obtain ⟨rfl,hs⟩ := hr'
        rw [ih b ys hx hy ht hs]

def cyclicJumps (h : Bool) (xs : List Bool) : ℕ :=
  jumps h xs + if endpoint h xs = h then 0 else 1

theorem retain_cycle (h : Bool) (xs : Tagged) (hx : valid h xs) :
    cyclicJumps h (retained xs) = cyclicJumps h (xs.map Prod.snd) := by
  obtain ⟨hj,he,_⟩ := retain_stats h xs hx
  simp only [cyclicJumps, hj, he]

end MO491521Contract
namespace MO491521Contract
open Finset

def tagsOf {n : ℕ} (keep : Fin n → Bool) (x : Fin (n+1) → Bool) : Tagged :=
  List.ofFn fun i => (keep i, x i.succ)

theorem valid_tagsOf {n : ℕ} (keep : Fin n → Bool) (x : Fin (n+1) → Bool)
    (hv : ∀ i, keep i = false → x i.succ = x i.castSucc) :
    valid (x 0) (tagsOf keep x) := by
  induction n with
  | zero => simp [tagsOf,valid]
  | succ n ih =>
    unfold tagsOf
    rw [List.ofFn_succ]
    refine ⟨?_, ?_⟩
    · intro h
      simpa only [Fin.castSucc_zero] using hv 0 h
    · let y : Fin (n+1) → Bool := fun i => x i.succ
      refine ih (fun i => keep i.succ) y ?_
      intro i hi
      have he : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      simpa only [y,he] using hv i.succ hi

theorem tagsOf_map_snd {n : ℕ} (keep : Fin n → Bool) (x : Fin (n+1) → Bool) :
    (tagsOf keep x).map Prod.snd = List.ofFn fun i : Fin n => x i.succ := by
  exact (List.ofFn_comp' (fun i : Fin n => (keep i,x i.succ)) Prod.snd).symm

theorem tagsOf_map_fst {n : ℕ} (keep : Fin n → Bool) (x : Fin (n+1) → Bool) :
    (tagsOf keep x).map Prod.fst = List.ofFn keep := by
  exact (List.ofFn_comp' (fun i : Fin n => (keep i,x i.succ)) Prod.fst).symm

theorem kept_tagsOf {n : ℕ} (keep : Fin n → Bool) (x : Fin (n+1) → Bool) :
    kept (tagsOf keep x) = (univ.filter fun i => keep i = true).card := by
  have hsum : (∑ i : Fin n, if keep i = true then (1 : ℕ) else 0) =
      (univ.filter fun i => keep i = true).card :=
    Finset.sum_boole (R := ℕ) (fun i => keep i = true) univ
  rw [← hsum]
  clear hsum
  induction n with
  | zero => simp [tagsOf,kept]
  | succ n ih =>
    unfold tagsOf
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    have hp := ih (fun i => keep i.succ) (fun i => x i.succ)
    unfold tagsOf at hp
    cases h : keep 0 <;> simp only [h,kept,hp,Bool.false_eq_true,if_false,if_true,Nat.zero_add,Nat.add_comm]

theorem ofFn_rotate {α : Type*} {n : ℕ} (x : Fin (n+1) → α) (s : Fin (n+1)) :
    (List.ofFn x).rotate s.val = List.ofFn (fun i => x (i+s)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_rotate]
    simp only [List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [List.length_ofFn,Fin.val_add]

end MO491521Contract
namespace MO491521Contract

def cycle : List Bool → ℕ
  | [] => 0
  | h :: xs => cyclicJumps h xs

private theorem jumps_close (h b : Bool) (xs : List Bool) :
    jumps h (xs ++ [b]) = jumps h xs + (if endpoint h xs = b then 0 else 1) := by
  induction xs generalizing h with
  | nil =>
    by_cases hEq : h = b <;> simp [jumps, endpoint, hEq]
  | cons a xs ih =>
    rw [List.cons_append]
    change (if h = a then 0 else 1) + jumps a (xs ++ [b]) =
      ((if h = a then 0 else 1) + jumps a xs) + (if endpoint a xs = b then 0 else 1)
    rw [ih a, Nat.add_assoc]

private theorem endpoint_close (h b : Bool) (xs : List Bool) : endpoint h (xs ++ [b]) = b := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => exact ih a

theorem cycle_shift (h b : Bool) (xs : List Bool) :
    cycle (b :: (xs ++ [h])) = cycle (h :: b :: xs) := by
  change jumps b (xs ++ [h]) + (if endpoint b (xs ++ [h]) = b then 0 else 1) =
    ((if h = b then 0 else 1) + jumps b xs) + (if endpoint b xs = h then 0 else 1)
  rw [jumps_close, endpoint_close]
  exact (Nat.add_comm _ _).trans (Nat.add_assoc _ _ _).symm

theorem cycle_rotate (xs : List Bool) (i : ℕ) : cycle (xs.rotate i) = cycle xs := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons h xs =>
      rw [List.rotate_cons_succ, ih]
      cases xs with
      | nil => rfl
      | cons b xs => exact cycle_shift h b xs

private theorem weight_close (h : Bool) (xs : List Bool) :
    weight (xs ++ [h]) = weight xs + (if h then 1 else 0) := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih => simp only [List.cons_append, weight, ih, Nat.add_assoc]

theorem weight_rotate (xs : List Bool) (i : ℕ) : weight (xs.rotate i) = weight xs := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons h xs => rw [List.rotate_cons_succ, ih, weight_close, weight, Nat.add_comm]

theorem retain_full_injective (h h' : Bool) (xs ys : Tagged)
    (hx : valid h xs) (hy : valid h' ys)
    (hk : xs.map Prod.fst = ys.map Prod.fst)
    (hr : h :: retained xs = h' :: retained ys) : h :: xs.map Prod.snd = h' :: ys.map Prod.snd := by
  have hhead : h = h' := (List.cons.inj hr).1
  have htail : retained xs = retained ys := (List.cons.inj hr).2
  subst h'
  rw [retain_injective h xs ys hx hy hk htail]

end MO491521Contract
namespace MO491521Contract
open Finset

def shifted {α : Type*} {n : ℕ} (s : Fin (n+1)) (x : Fin (n+1) → α) :
    Fin (n+1) → α := fun i => x (i+s)

def shiftedKeep {n : ℕ} (s : Fin (n+1)) (keep : Fin (n+1) → Bool) :
    Fin n → Bool := fun i => keep (i.succ+s)

def compress {n : ℕ} (s : Fin (n+1)) (keep x : Fin (n+1) → Bool) : List Bool :=
    shifted s x 0 :: retained (tagsOf (shiftedKeep s keep) (shifted s x))

theorem compress_length {n : ℕ} (s : Fin (n+1)) (keep : Fin (n+1) → Bool)
    (x : Fin (n+1) → Bool) (hc : keep s = true) :
    (compress s keep x).length = (univ.filter fun i => keep i = true).card := by
  have hs : (∑ i : Fin (n+1), if keep (i+s) = true then (1 : ℕ) else 0) =
      ∑ i : Fin (n+1), if keep i = true then (1 : ℕ) else 0 :=
    Fintype.sum_equiv (Equiv.addRight s)
      (fun i => if keep (i+s) = true then (1 : ℕ) else 0)
      (fun i => if keep i = true then (1 : ℕ) else 0) (fun _ => rfl)
  rw [Fin.sum_univ_succ, zero_add, hc, if_pos (rfl : true = true)] at hs
  have ht : (∑ i : Fin n, if shiftedKeep s keep i = true then (1 : ℕ) else 0) =
      (univ.filter fun i => shiftedKeep s keep i = true).card :=
    Finset.sum_boole (R := ℕ) (fun i => shiftedKeep s keep i = true) univ
  have hu : (∑ i : Fin (n+1), if keep i = true then (1 : ℕ) else 0) =
      (univ.filter fun i => keep i = true).card :=
    Finset.sum_boole (R := ℕ) (fun i => keep i = true) univ
  change (retained (tagsOf (shiftedKeep s keep) (shifted s x))).length + 1 = _
  rw [retain_length, kept_tagsOf, ← ht]
  exact (Nat.add_comm _ _).trans (hs.trans hu)

theorem compress_stats {n : ℕ} (s : Fin (n+1)) (keep x : Fin (n+1) → Bool)
    (hx : ∀ i : Fin n, keep (i.succ+s) = false → x (i.succ+s) = x (i.castSucc+s)) :
    cycle (compress s keep x) = cycle (List.ofFn x) ∧
    weight (compress s keep x) ≤ weight (List.ofFn x) ∧
    (compress s keep x).getLast? = some (x (Fin.last n + s)) := by
  let y := shifted s x
  let K := shiftedKeep s keep
  have hv := valid_tagsOf K y hx
  obtain ⟨_,he,hw⟩ := retain_stats (y 0) (tagsOf K y) hv
  have hf : y 0 :: (tagsOf K y).map Prod.snd = (List.ofFn x).rotate s.val := by
    rw [tagsOf_map_snd, ofFn_rotate, List.ofFn_succ]
    rfl
  have getLast_cons (b : Bool) (l : List Bool) : (b :: l).getLast? = some (endpoint b l) := by
    induction l generalizing b with
    | nil => rfl
    | cons h t ih => exact ih h
  have hl : endpoint (y 0) ((tagsOf K y).map Prod.snd) = y (Fin.last n) := by
    have ge : (List.ofFn y).getLast? = some (y (Fin.last n)) := by
      rw [List.ofFn_succ']
      simp
    rw [List.ofFn_succ, ← tagsOf_map_snd K y, getLast_cons] at ge
    exact Option.some.inj ge
  constructor
  · change cycle (y 0 :: retained (tagsOf K y)) = _
    exact (retain_cycle (y 0) (tagsOf K y) hv).trans
      ((congrArg cycle hf).trans (cycle_rotate _ _))
  constructor
  · change weight (y 0 :: retained (tagsOf K y)) ≤ _
    rw [← weight_rotate (List.ofFn x) s.val, ← hf]
    exact Nat.add_le_add_left hw _
  · change (y 0 :: retained (tagsOf K y)).getLast? = some (y (Fin.last n))
    rw [getLast_cons, he, hl]

theorem compress_injective {n : ℕ} (s : Fin (n+1)) (keep x y : Fin (n+1) → Bool)
    (hx : ∀ i : Fin n, keep (i.succ+s) = false → x (i.succ+s) = x (i.castSucc+s))
    (hy : ∀ i : Fin n, keep (i.succ+s) = false → y (i.succ+s) = y (i.castSucc+s))
    (he : compress s keep x = compress s keep y) : x = y := by
  let K := shiftedKeep s keep
  have hvx := valid_tagsOf K (shifted s x) hx
  have hvy := valid_tagsOf K (shifted s y) hy
  have hK : (tagsOf K (shifted s x)).map Prod.fst = (tagsOf K (shifted s y)).map Prod.fst := by
    rw [tagsOf_map_fst, tagsOf_map_fst]
  have hf := retain_full_injective (shifted s x 0) (shifted s y 0) _ _ hvx hvy hK he
  rw [tagsOf_map_snd, tagsOf_map_snd, ← List.ofFn_succ (f := shifted s x),
    ← List.ofFn_succ (f := shifted s y)] at hf
  have hr : (List.ofFn x).rotate s.val = (List.ofFn y).rotate s.val :=
    (ofFn_rotate x s).trans (hf.trans (ofFn_rotate y s).symm)
  exact List.ofFn_injective (List.rotate_injective s.val hr)

end MO491521Contract
namespace MO491521Bonds
open Finset MO491521Contract MO491521Seam MO491521Cyclic

def asBit (a : Fin 2) : Bool := decide (a = 1)

theorem asBit_injective : Function.Injective asBit := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem bit_step (a b : Fin 2) : (if asBit a = asBit b then 0 else 1) = step a b := by
  fin_cases a <;> fin_cases b <;> decide

theorem bit_error (a b : Fin 2) : (if asBit (error a b) then (1 : ℕ) else 0) = step a b := by
  fin_cases a <;> fin_cases b <;> decide

theorem endpoint_bits {n : ℕ} (x : Fin (n+1) → Bool) :
    endpoint (x 0) (List.ofFn fun i : Fin n => x i.succ) = x (Fin.last n) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero]
    exact congrArg x (Fin.ext rfl)
  | succ n ih =>
    rw [List.ofFn_succ, endpoint]
    let y : Fin (n+1) → Bool := fun i => x i.succ
    simpa only [y, Fin.succ_last] using ih y

theorem path_bits {n : ℕ} (v : Fin (n+1) → Fin 2) :
    MO491521Contract.jumps (asBit (v 0)) (List.ofFn fun i : Fin n => asBit (v i.succ)) = path v := by
  induction n with
  | zero => simp [MO491521Contract.jumps,path]
  | succ n ih =>
    let y : Fin (n+1) → Fin 2 := fun i => v i.succ
    rw [List.ofFn_succ, MO491521Contract.jumps, bit_step]
    unfold path
    rw [Fin.sum_univ_succ]
    have he (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    have ht := ih y
    unfold path at ht
    simp only [y, he] at ht
    rw [ht, Fin.castSucc_zero]

theorem cycle_bits {n : ℕ} (v : Fin (n+1) → Fin 2) :
    cycle (List.ofFn (fun i => asBit (v i))) = 2 * halfChanges v := by
  rw [double_halfChanges, List.ofFn_succ]
  change MO491521Contract.jumps (asBit (v 0)) _ +
    (if endpoint (asBit (v 0)) _ = asBit (v 0) then 0 else 1) = _
  rw [path_bits, endpoint_bits (fun i => asBit (v i)), bit_step]
  exact congrArg (path v + ·) (step_symm _ _)

theorem weight_bits {n : ℕ} (z x : Fin n → Fin 2) :
    weight (List.ofFn fun i => asBit (error (z i) (x i))) = hammingDist x z := by
  have hw : (∑ i : Fin n, step (z i) (x i)) = hammingDist x z := by
    change (∑ i : Fin n, if z i ≠ x i then (1 : ℕ) else 0) = _
    simp only [ne_comm (a := z _) (b := x _)]
    exact Finset.sum_boole (R := ℕ) (fun i => x i ≠ z i) univ
  rw [← hw]
  clear hw
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [List.ofFn_succ, weight, bit_error, Fin.sum_univ_succ]
    exact congrArg (step (z 0) (x 0) + ·) (ih (z ∘ Fin.succ) (x ∘ Fin.succ))

end MO491521Bonds
namespace MO491521Bonds
open Finset MO491521Contract MO491521Seam MO491521Cyclic

def maskKeep {n : ℕ} (j : ℕ) (z : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (i : Fin (n+1)) : Bool := decide (i ∈ centerMask j z ∪ F)

def bitWord {n : ℕ} (z x : Fin (n+1) → Fin 2) : Fin (n+1) → Bool :=
  fun i => asBit (errorWord z x i)

def code {n : ℕ} (j : ℕ) (z x : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (s : Fin (n+1)) : List Bool := compress s (maskKeep j z F) (bitWord z x)

theorem code_valid {n j : ℕ} (z x : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (s : Fin (n+1)) (hF : flatMask j z x = F) (i : Fin n)
    (hi : maskKeep j z F (i.succ+s) = false) :
    bitWord z x (i.succ+s) = bitWord z x (i.castSucc+s) := by
  have hn : i.succ+s ∉ centerMask j z ∪ flatMask j z x := by
    rw [hF]
    intro hm
    simp [maskKeep,hm] at hi
  have he := skip_unchanged z x (i.succ+s) hn
  rw [prev_add,prev_succ] at he
  exact congrArg asBit he.symm

theorem code_length {n j : ℕ} (z x : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (s : Fin (n+1)) (hF : flatMask j z x = F) (hs : s ∈ centerMask j z ∪ F) :
    (code j z x F s).length = augmented j z + F.card := by
  have hK : maskKeep j z F s = true := by simp [maskKeep,hs]
  unfold code
  rw [compress_length _ _ _ hK]
  have he : (univ.filter fun i => maskKeep j z F i = true) = centerMask j z ∪ F := by
    ext i
    simp [maskKeep]
  rw [he,card_union_of_disjoint (hF ▸ masks_disjoint z x),centerMask_card]

theorem code_stats {n j : ℕ} (z x : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (s : Fin (n+1)) (hF : flatMask j z x = F) :
    cycle (code j z x F s) = 2 * halfChanges (errorWord z x) ∧
    weight (code j z x F s) ≤ hammingDist x z ∧
    (code j z x F s).getLast? = some (bitWord z x (prev s)) ∧
    (code j z x F s).head? = some (bitWord z x s) := by
  have h := compress_stats s (maskKeep j z F) (bitWord z x) (code_valid z x F s hF)
  have hp : Fin.last n + s = prev s := by
    simpa only [prev_zero,zero_add] using (prev_add (0 : Fin (n+1)) s).symm
  exact ⟨h.1.trans (cycle_bits _), h.2.1.trans_eq (weight_bits z x),
    h.2.2.trans (congrArg (fun t => some (bitWord z x t)) hp), by simp [code,compress,shifted]⟩

theorem code_marked {n j : ℕ} (z x : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (s : Fin (n+1)) (hF : flatMask j z x = F) (hs : s ∈ F) :
    (code j z x F s).head? ≠ (code j z x F s).getLast? := by
  have hm := (mem_filter.mp (hF.symm ▸ hs)).2.2
  have h := (code_stats z x F s hF).2.2
  rw [h.1,h.2]
  intro he
  have he' := asBit_injective (Option.some.inj he)
  unfold errorBond step at hm
  rw [he'] at hm
  exact (by decide : (if (0 : Fin 2) ≠ 0 then (1 : ℕ) else 0) ≠ 1) (by simpa using hm)

theorem code_injective {n j : ℕ} (z x y : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (s : Fin (n+1)) (hx : flatMask j z x = F) (hy : flatMask j z y = F)
    (he : code j z x F s = code j z y F s) : x = y := by
  have hv := compress_injective s (maskKeep j z F) (bitWord z x) (bitWord z y)
    (code_valid z x F s hx) (code_valid z y F s hy) he
  funext i
  have hb := asBit_injective (congrFun hv i)
  have hf (a : Fin 2) : Function.Injective (error a) := by
    intro b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact hf (z i) hb

end MO491521Bonds
namespace MO491521Runs
open Finset

def interiorEmb {n : ℕ} : Fin (n-1) ↪ Fin (n+1) :=
  ⟨fun i => ⟨i.val + 1, by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by have := congrArg Fin.val h; change i.val + 1 = j.val + 1 at this; omega)⟩

private theorem interior_ne_zero {n : ℕ} (i : Fin (n-1)) : interiorEmb i ≠ (0 : Fin (n+1)) := by
  intro h
  have h' := congrArg Fin.val h
  change i.val + 1 = 0 at h'
  omega

private theorem interior_ne_last {n : ℕ} (i : Fin (n-1)) : interiorEmb i ≠ Fin.last n := by
  intro h
  have h' := congrArg Fin.val h
  change i.val + 1 = n at h'
  have := i.isLt
  omega

private theorem interiors_count {n : ℕ} (hn : 0 < n) (c : Composition n) :
    ((compositionAsSetEquiv n) c.toCompositionAsSet).card = c.length - 1 := by
  classical
  let s := (compositionAsSetEquiv n) c.toCompositionAsSet
  have hm (i : Fin (n-1)) : i ∈ s ↔ interiorEmb i ∈ c.boundaries := by
    simp only [s, compositionAsSetEquiv, Equiv.coe_fn_mk,
      Composition.toCompositionAsSet_boundaries]
    have he : (⟨1 + i.val, by have := i.isLt; omega⟩ : Fin (n+1)) = interiorEmb i :=
      Fin.ext (by change 1 + i.val = i.val + 1; omega)
    refine Set.mem_toFinset.trans ?_
    change (⟨1 + i.val, by have := i.isLt; omega⟩ : Fin (n+1)) ∈ c.boundaries ↔ _
    rw [he]
  have hmemlast : Fin.last n ∈ c.boundaries := c.toCompositionAsSet.getLast_mem
  have hmemzero : 0 ∈ c.boundaries := c.toCompositionAsSet.zero_mem
  have hne (h : (0 : Fin (n+1)) = Fin.last n) : False := by
    have hv := congrArg Fin.val h
    change 0 = n at hv
    omega
  have he : s.map interiorEmb = (c.boundaries.erase 0).erase (Fin.last n) := by
    ext x
    rw [mem_map, mem_erase, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨interior_ne_last i, interior_ne_zero i, (hm i).mp hi⟩
    · rintro ⟨hl, hz, hx⟩
      have hp : 0 < x.val := by
        by_contra h
        apply hz
        exact Fin.ext (by change x.val = 0; omega)
      have hlt : x.val < n := by
        have hx' := x.isLt
        by_contra h
        apply hl
        exact Fin.ext (by change x.val = n; omega)
      let i : Fin (n-1) := ⟨x.val-1, by omega⟩
      have hi : interiorEmb i = x := Fin.ext (by change x.val-1+1 = x.val; omega)
      exact ⟨i, (hm i).mpr (hi ▸ hx), hi⟩
  have hcard := congrArg Finset.card he
  rwa [card_map, card_erase_of_mem (mem_erase.mpr ⟨fun h => hne h.symm, hmemlast⟩),
    card_erase_of_mem hmemzero, c.card_boundaries_eq_succ_length,
    Nat.add_sub_cancel] at hcard

theorem positiveCompositionsCard (n a : ℕ) (hn : 0 < n) :
    (univ.filter fun c : Composition n => c.length = a).card ≤ (n-1).choose (a-1) := by
  classical
  let e := (compositionEquiv n).trans (compositionAsSetEquiv n)
  have ht := card_powersetCard (a-1) (univ : Finset (Fin (n-1)))
  rw [card_univ, Fintype.card_fin] at ht
  rw [← ht]
  apply card_le_card_of_injOn e
  · intro c hc
    have hlen := (mem_filter.mp hc).2
    exact mem_powersetCard.mpr ⟨subset_univ _, by simpa only [e, Equiv.trans_apply, compositionEquiv,
      Equiv.coe_fn_mk, hlen] using interiors_count hn c⟩
  · exact e.injective.injOn

end MO491521Runs

namespace MO491521Runs

structure RunCode where
  extra : ℕ
  same : List ℕ
  other : List ℕ

private def stay (c : RunCode) : RunCode := ⟨c.extra + 1, c.same, c.other⟩
private def flip (c : RunCode) : RunCode := ⟨0, c.other, (c.extra + 1) :: c.same⟩

def encode (b : Bool) : List Bool → RunCode
  | [] => ⟨0, [], []⟩
  | a :: xs => if a = b then stay (encode a xs) else flip (encode a xs)

def changes (b : Bool) : List Bool → ℕ
  | [] => 0
  | a :: xs => changes a xs + if a = b then 0 else 1

def countBit (b : Bool) : List Bool → ℕ
  | [] => 0
  | a :: xs => countBit b xs + if a = b then 1 else 0

private theorem stay_inj : Function.Injective stay := by
  rintro ⟨e,s,o⟩ ⟨e',s',o'⟩ h
  simpa [stay] using h

private theorem flip_inj : Function.Injective flip := by
  rintro ⟨e,s,o⟩ ⟨e',s',o'⟩ h
  simp [flip] at h ⊢
  exact ⟨h.2.1,h.2.2,h.1⟩

private theorem bool_eq_of_ne {a a' b : Bool} (h : a ≠ b) (h' : a' ≠ b) : a = a' := by
  cases a <;> cases a' <;> cases b <;> simp_all

theorem encode_injective (b : Bool) : Function.Injective (encode b) := by
  intro xs
  induction xs generalizing b with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons a ys =>
      by_cases ha : a = b <;> simp [encode, ha, stay, flip] at h
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil =>
      by_cases ha : a = b <;> simp [encode, ha, stay, flip] at h
    | cons a' ys =>
      by_cases ha : a = b <;> by_cases ha' : a' = b
      · have hb : a = a' := ha.trans ha'.symm
        rw [← hb] at h ⊢
        exact congrArg (List.cons a) (ih a (stay_inj (by simpa only [encode, if_pos ha] using h)))
      · simp [encode, ha, ha', stay, flip] at h
      · simp [encode, ha, ha', stay, flip] at h
      · have hb := bool_eq_of_ne ha ha'
        subst a'
        exact congrArg (List.cons a) (ih a (flip_inj (by simpa [encode, ha] using h)))

theorem encode_lengths (b : Bool) (xs : List Bool) :
    (encode b xs).same.length = changes b xs / 2 ∧
    (encode b xs).other.length = (changes b xs + 1) / 2 := by
  induction xs generalizing b with
  | nil => simp [encode, changes]
  | cons a xs ih =>
    have h := ih a
    by_cases ha : a = b
    · simpa [encode, changes, stay, ha] using h
    · simp [encode, changes, flip, ha, h.1, h.2]
      omega

theorem encode_positive (b : Bool) (xs : List Bool) :
    (∀ n ∈ (encode b xs).same, 0 < n) ∧ (∀ n ∈ (encode b xs).other, 0 < n) := by
  induction xs generalizing b with
  | nil => simp [encode]
  | cons a xs ih =>
    have h := ih a
    by_cases ha : a = b
    · simpa [encode, stay, ha] using h
    · simp only [encode, ha, if_false, flip, List.mem_cons]
      exact ⟨h.2, fun n hn => hn.elim (fun h => h ▸ Nat.zero_lt_succ _) (h.1 n)⟩

theorem encode_sums (b : Bool) (xs : List Bool) :
    (encode b xs).extra + 1 + (encode b xs).same.sum = countBit b xs + 1 ∧
    (encode b xs).other.sum = countBit (!b) xs := by
  induction xs generalizing b with
  | nil => simp [encode, countBit]
  | cons a xs ih =>
    have h := ih a
    by_cases ha : a = b
    · subst a
      have hn : b ≠ !b := by cases b <;> decide
      simp [encode, countBit, stay, hn, h.2]
      omega
    · have hnot : a = !b := by cases a <;> cases b <;> simp_all
      have hbb : (!a) = b := by rw [hnot]; simp
      simp only [encode, countBit, flip, if_neg ha, if_pos hnot, List.sum_cons, Nat.zero_add]
      have ho := h.2.trans (congrArg (fun c => countBit c xs) hbb)
      have ht := congrArg (fun c => countBit c xs) hnot
      change countBit a xs = countBit (!b) xs at ht
      omega

end MO491521Runs
namespace MO491521Runs
open Finset

theorem card_fixed_runs (b : Bool) (t n₁ n₂ : ℕ) (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (s : Finset (List Bool))
    (hs : ∀ l ∈ s, changes b l = t ∧ countBit b l + 1 = n₁ ∧ countBit (!b) l = n₂) :
    s.card ≤ (n₁-1).choose (t/2) * (n₂-1).choose ((t-1)/2) := by
  classical
  let A := univ.filter fun c : Composition n₁ => c.length = t/2+1
  let B := univ.filter fun c : Composition n₂ => c.length = (t+1)/2
  let f (l : s) : A × B := by
    have hl := hs l.val l.property
    have hpos := encode_positive b l.val
    have hlen := encode_lengths b l.val
    have hsum := encode_sums b l.val
    let ha : Composition n₁ :=
      ⟨((encode b l.val).extra+1) :: (encode b l.val).same,
        by intro i hi; rcases List.mem_cons.mp hi with rfl | hi
           · omega
           · exact hpos.1 i hi,
        by rw [List.sum_cons, hsum.1, hl.2.1]⟩
    let hb : Composition n₂ :=
      ⟨(encode b l.val).other, fun h => hpos.2 _ h, hsum.2.trans hl.2.2⟩
    exact ⟨⟨ha, mem_filter.mpr ⟨mem_univ _, by simp [ha, Composition.length, hlen.1, hl.1]⟩⟩,
      ⟨hb, mem_filter.mpr ⟨mem_univ _, by simpa [hb, Composition.length, hl.1] using hlen.2⟩⟩⟩
  have hf : Function.Injective f := by
    intro l l' h
    apply Subtype.ext
    apply encode_injective b
    have hA := congrArg (fun x : A × B => x.1.val.blocks) h
    have hB := congrArg (fun x : A × B => x.2.val.blocks) h
    change ((encode b l.val).extra+1) :: (encode b l.val).same =
      ((encode b l'.val).extra+1) :: (encode b l'.val).same at hA
    change (encode b l.val).other = (encode b l'.val).other at hB
    rcases he : encode b l.val with ⟨e,a,c⟩
    rcases he' : encode b l'.val with ⟨e',a',c'⟩
    simp [he, he', List.cons.injEq] at hA hB
    rw [hA.1, hA.2, hB]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hc
  have ha := positiveCompositionsCard n₁ (t/2+1) h₁
  have hb := positiveCompositionsCard n₂ ((t+1)/2) h₂
  have he : (t+1)/2-1 = (t-1)/2 := by omega
  rw [he] at hb
  exact hc.trans (Nat.mul_le_mul (by simpa [A] using ha) (by simpa [B] using hb))

end MO491521Runs
namespace MO491521CyclicRuns
open Finset MO491521Contract MO491521Runs

theorem jumps_changes (b : Bool) (l : List Bool) : jumps b l = changes b l := by
  induction l generalizing b with
  | nil => rfl
  | cons h t ih =>
    rw [jumps,changes,ih, Nat.add_comm]
    simp only [eq_comm]

theorem bit_total (b : Bool) (l : List Bool) : countBit b l + countBit (!b) l = l.length := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [countBit,countBit,List.length_cons]
    cases b
    · change countBit false t + countBit true t = t.length at ih
      change countBit false t + (if h = false then 1 else 0) +
        (countBit true t + (if h = true then 1 else 0)) = t.length + 1
      cases h <;> simp only [if_true,if_false,Bool.false_eq_true,Bool.true_eq_false,Nat.add_zero] <;> omega
    · change countBit true t + countBit false t = t.length at ih
      change countBit true t + (if h = true then 1 else 0) +
        (countBit false t + (if h = false then 1 else 0)) = t.length + 1
      cases h <;> simp only [if_true,if_false,Bool.false_eq_true,Bool.true_eq_false,Nat.add_zero] <;> omega

theorem true_weight (l : List Bool) : countBit true l = weight l := by
  induction l with
  | nil => rfl
  | cons h t ih => rw [countBit, weight, ih, Nat.add_comm]

theorem path_bit_bound (c b : Bool) (l : List Bool) :
    jumps b l + (if endpoint b l = c then 1 else 0) ≤
      2 * countBit c l + (if b = c then 1 else 0) := by
  induction l generalizing b with
  | nil => exact Nat.le_refl _
  | cons h t ih =>
    have ht := ih h
    rw [jumps,endpoint,countBit]
    have hb (x y : Bool) : (if x = y then 0 else 1) + (if y = c then 1 else 0) ≤
        2 * (if y = c then 1 else 0) + (if x = c then 1 else 0) := by
      cases c <;> cases x <;> cases y <;> decide
    have hb' := hb b h
    omega

theorem cycle_bit_bound (c b : Bool) (l : List Bool) :
    cycle (b::l) ≤ 2 * (countBit c l + (if b = c then 1 else 0)) := by
  have hp := path_bit_bound c b l
  change jumps b l + (if endpoint b l = b then 0 else 1) ≤ _
  generalize he : endpoint b l = d at hp ⊢
  cases c <;> cases b <;> cases d <;>
    simp only [if_true,if_false,Bool.false_eq_true,Bool.true_eq_false,Nat.add_zero] at hp ⊢ <;> omega

theorem tail_stats {a e N : ℕ} (b : Bool) (l : List Bool)
    (hc : cycle (b::l) = 2*a) (hw : weight (b::l) = e) (hN : (b::l).length = N) :
    a ≤ e ∧ a ≤ N-e ∧
    countBit b l + 1 = (if b then e else N-e) ∧
    countBit (!b) l = (if b then N-e else e) ∧
    changes b l = 2*a - (if endpoint b l = b then 0 else 1) := by
  have h₁ := cycle_bit_bound true b l
  have h₀ := cycle_bit_bound false b l
  have ht := bit_total true l
  rw [hc] at h₁ h₀
  rw [weight,← true_weight] at hw
  rw [List.length_cons] at hN
  change jumps b l + (if endpoint b l = b then 0 else 1) = 2*a at hc
  rw [jumps_changes] at hc
  refine ⟨?_,?_,?_,?_,by omega⟩ <;> cases b <;>
    simp only [Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true,
      Bool.true_eq_false,Nat.add_zero] at h₁ h₀ ht hw ⊢ <;> omega

end MO491521CyclicRuns
namespace MO491521CyclicRuns
open Finset MO491521Runs MO491521Contract

theorem card_tail_seam {a N₁ N₂ : ℕ} (b same : Bool) (ha : 0 < a) (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (s : Finset (List Bool))
    (hs : ∀ l ∈ s, cycle (b::l) = 2*a ∧ countBit b l+1 = N₁ ∧ countBit (!b) l = N₂ ∧
      (endpoint b l = b ↔ same = true)) :
    s.card ≤ (N₁-1).choose (if same then a else a-1) * (N₂-1).choose (a-1) := by
  let t := 2*a - (if same then 0 else 1)
  have h := card_fixed_runs b t N₁ N₂ h₁ h₂ s (by
    intro l hl
    rcases hs l hl with ⟨hc, hcnt₁, hcnt₂, he⟩
    change jumps b l + (if endpoint b l = b then 0 else 1) = 2*a at hc
    rw [jumps_changes] at hc
    refine ⟨?_,hcnt₁,hcnt₂⟩
    cases same <;> simp only [if_false,if_true,Bool.false_eq_true] at he ⊢ <;>
      simp only [t,he,if_false,if_true,Bool.false_eq_true] at hc ⊢ <;> omega)
  have hleft : t/2 = (if same then a else a-1) := by
    cases same <;> simp only [t,if_true,if_false,Bool.false_eq_true] <;> omega
  have hright : (t-1)/2 = a-1 := by
    cases same <;> simp only [t,if_true,if_false,Bool.false_eq_true] <;> omega
  rwa [hleft,hright] at h

theorem card_tail_unmarked {a N₁ N₂ : ℕ} (b : Bool) (ha : 0 < a) (h₁ : 0 < N₁) (h₂ : 0 < N₂)
    (s : Finset (List Bool))
    (hs : ∀ l ∈ s, cycle (b::l) = 2*a ∧ countBit b l+1 = N₁ ∧ countBit (!b) l = N₂) :
    s.card ≤ N₁.choose a * (N₂-1).choose (a-1) := by
  let p (l : List Bool) := endpoint b l = b
  have hA := card_tail_seam b true ha h₁ h₂ (s.filter p) (by
    intro l hl
    obtain ⟨hl,he⟩ := mem_filter.mp hl
    rcases hs l hl with ⟨hc,hc₁,hc₂⟩
    exact ⟨hc,hc₁,hc₂,by simp [p] at he; simp [he]⟩)
  have hB := card_tail_seam b false ha h₁ h₂ (s.filter fun l => ¬ p l) (by
    intro l hl
    obtain ⟨hl,he⟩ := mem_filter.mp hl
    rcases hs l hl with ⟨hc,hc₁,hc₂⟩
    exact ⟨hc,hc₁,hc₂,by simpa [p] using he⟩)
  simp only [if_true] at hA
  simp only [Bool.false_eq_true,if_false] at hB
  have hC := Nat.add_le_add hA hB
  have hp := card_filter_add_card_filter_not (s := s) p
  have hpascal := Nat.choose_succ_succ' (N₁-1) (a-1)
  have eN : N₁-1+1 = N₁ := by omega
  have ea : a-1+1 = a := by omega
  rw [eN,ea] at hpascal
  rw [hp, ← Nat.add_mul, Nat.add_comm ((N₁-1).choose a), ← hpascal] at hC
  exact hC

end MO491521CyclicRuns
namespace MO491521CyclicRuns
open Finset MO491521Runs MO491521Contract

private theorem getLast_cons (b : Bool) (l : List Bool) :
    (b :: l).getLast? = some (endpoint b l) := by
  induction l generalizing b with
  | nil => rfl
  | cons h t ih => exact ih h

theorem card_words_head {N e a : ℕ} (b marked : Bool) (ha : 0 < a) (he : a ≤ e)
    (hz : a ≤ N-e) (s : Finset (List Bool))
    (hs : ∀ l ∈ s, l.head? = some b ∧ l.length = N ∧ weight l = e ∧ cycle l = 2*a ∧
      (marked = true → l.head? ≠ l.getLast?)) :
    s.card ≤ let N₁ := if b then e else N-e
      let N₂ := if b then N-e else e
      (if marked then (N₁-1).choose (a-1) else N₁.choose a) * (N₂-1).choose (a-1) := by
  classical
  have recov (l : List Bool) (hl : l ∈ s) : b :: l.tail = l := by
    have hb := (hs l hl).1
    cases l with
    | nil => simp at hb
    | cons h t => exact congrArg (· :: t) (Option.some.inj hb).symm
  let T := s.image List.tail
  have hcard : T.card = s.card := card_image_of_injOn (by
    intro l hl m hm h
    exact (recov l hl).symm.trans ((congrArg (b :: ·) h).trans (recov m hm)))
  let N₁ := if b then e else N-e
  let N₂ := if b then N-e else e
  have h₁ : 0 < N₁ := by cases b <;> simp [N₁] <;> omega
  have h₂ : 0 < N₂ := by cases b <;> simp [N₂] <;> omega
  have hT (l : List Bool) (hl : l ∈ T) :
      cycle (b::l) = 2*a ∧ countBit b l+1 = N₁ ∧ countBit (!b) l = N₂ ∧
      (marked = true → endpoint b l ≠ b) := by
    obtain ⟨w,hw,ht⟩ := mem_image.mp hl
    have hr : b :: l = w := ht ▸ recov w hw
    obtain ⟨hh,hN,he,hc,hm⟩ := hs w hw
    rw [← hr] at hN he hc hm
    have h := tail_stats b l hc he hN
    refine ⟨hc,h.2.2.1,h.2.2.2.1,?_⟩
    intro ht hEq
    apply hm ht
    rw [getLast_cons,hEq]
    rfl
  change s.card ≤ (if marked then (N₁-1).choose (a-1) else N₁.choose a) * (N₂-1).choose (a-1)
  rw [← hcard]
  cases marked
  · exact card_tail_unmarked b ha h₁ h₂ T (fun l hl => ⟨(hT l hl).1,(hT l hl).2.1,(hT l hl).2.2.1⟩)
  · exact card_tail_seam b false ha h₁ h₂ T (by
      intro l hl
      obtain ⟨hc,h₁,h₂,hn⟩ := hT l hl
      exact ⟨hc,h₁,h₂,by simpa using hn rfl⟩)

theorem card_words {N e a : ℕ} (marked : Bool) (ha : 0 < a) (he : a ≤ e) (hz : a ≤ N-e)
    (s : Finset (List Bool))
    (hs : ∀ l ∈ s, l.length = N ∧ weight l = e ∧ cycle l = 2*a ∧
      (marked = true → l.head? ≠ l.getLast?)) :
    s.card ≤ if marked then 2*(e-1).choose (a-1)*(N-e-1).choose (a-1)
      else (e-1).choose (a-1)*(N-e).choose a + e.choose a*(N-e-1).choose (a-1) := by
  classical
  let p (l : List Bool) := l.head? = some true
  have hA := card_words_head true marked ha he hz (s.filter p) (by
    intro l hl
    obtain ⟨hl,hp⟩ := mem_filter.mp hl
    exact ⟨hp,hs l hl⟩)
  have hB := card_words_head false marked ha he hz (s.filter fun l => ¬ p l) (by
    intro l hl
    obtain ⟨hl,hp⟩ := mem_filter.mp hl
    refine ⟨?_, hs l hl⟩
    have hlen := (hs l hl).1
    cases l with
    | nil => simp at hlen; omega
    | cons b l => cases b <;> simp_all [p])
  have hC := Nat.add_le_add hA hB
  rw [card_filter_add_card_filter_not (s := s) p] at hC
  cases marked
  · exact hC.trans_eq (Nat.add_comm _ _ |>.trans (congrArg (· + _) (Nat.mul_comm _ _)))
  · let A := (e-1).choose (a-1)
    let B := (N-e-1).choose (a-1)
    change s.card ≤ A*B + B*A at hC
    change s.card ≤ 2*A*B
    exact hC.trans_eq (by rw [Nat.mul_comm B A, two_mul, Nat.add_mul])

end MO491521CyclicRuns
namespace MO491521CyclicVolume
open Finset OMA.S_mo_491521 MO491521Seam MO491521Cyclic MO491521Bonds
open MO491521Contract MO491521CyclicRuns

noncomputable def cut {n j : ℕ} (z : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1))) : Fin (n+1) :=
  if h : F.Nonempty then h.choose else if h : (centerMask j z).Nonempty then h.choose else 0

theorem cut_flat {n j : ℕ} (z : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (h : F.Nonempty) : cut (j := j) z F ∈ F := by
  unfold cut
  rw [dif_pos h]
  exact h.choose_spec

theorem cut_union {n j : ℕ} (z : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (hC : (centerMask j z).Nonempty) : cut (j := j) z F ∈ centerMask j z ∪ F := by
  by_cases h : F.Nonempty
  · exact mem_union_right _ (cut_flat z F h)
  · have hs : cut (j := j) z F ∈ centerMask j z := by
      unfold cut
      rw [dif_neg h, dif_pos hC]
      exact hC.choose_spec
    exact mem_union_left _ hs

def term (q f e a : ℕ) :=
  if f = 0 then (e-1).choose (a-1)*(q+f-e).choose a + e.choose a*(q+f-e-1).choose (a-1)
  else 2*(e-1).choose (a-1)*(q+f-e-1).choose (a-1)

theorem code_intervals {n j r u : ℕ} (z x : Fin (n+1) → Fin 2)
    (F : Finset (Fin (n+1))) (s : Fin (n+1)) (hF : flatMask j z x = F)
    (hs : s ∈ centerMask j z ∪ F)
    (hJ : jumps z + (jumps z+j)%2 + 2*u+1 = j+1+2*r) (hu : u < r)
    (hx : jumps x ≤ j) (hw : hammingDist x z ≤ r) :
    let a := halfChanges (errorWord z x)
    let e := weight (code j z x F s)
    F.card ∈ range (u+1) ∧ e ∈ Icc (r-u+F.card) r ∧ a ∈ Icc (r-u+F.card) e ∧
      a ≤ augmented j z+F.card-e := by
  have hl := code_length z x F s hF hs
  obtain ⟨hc,he,_,_⟩ := code_stats z x F s hF
  have hf := strictLower z x hJ hx (Nat.le_of_lt hu)
  rw [← flatMask_card z x,hF] at hf
  change r-u+F.card ≤ halfChanges (errorWord z x) at hf
  have hab : halfChanges (errorWord z x) ≤ weight (code j z x F s) ∧
      halfChanges (errorWord z x) ≤ augmented j z+F.card-weight (code j z x F s) := by
    generalize h : code j z x F s = l at hl hc ⊢
    cases l with
    | nil =>
      have hn : cycle ([] : List Bool) = 0 := rfl
      rw [hn] at hc
      constructor <;> omega
    | cons b l => exact ⟨(tail_stats b l hc rfl hl).1,(tail_stats b l hc rfl hl).2.1⟩
  dsimp only
  rw [mem_range, mem_Icc, mem_Icc]
  exact ⟨by omega, ⟨hf.trans hab.1,he.trans hw⟩, ⟨hf,hab.1⟩, hab.2⟩

theorem card_fiber {n j e a : ℕ} (z : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (s : Fin (n+1)) (hs : s ∈ centerMask j z ∪ F) (hm : F.Nonempty → s ∈ F)
    (ha : 0 < a) (he : a ≤ e) (hz : a ≤ augmented j z+F.card-e)
    (V : Finset (Fin (n+1) → Fin 2))
    (hV : ∀ x ∈ V, flatMask j z x = F ∧ weight (code j z x F s) = e ∧
        halfChanges (errorWord z x) = a) : V.card ≤ term (augmented j z) F.card e a := by
  classical
  let marked := decide (F.card ≠ 0)
  have hcard : (V.image (fun x => code j z x F s)).card = V.card :=
    card_image_of_injOn (fun x hx y hy => code_injective z x y F s (hV x hx).1 (hV y hy).1)
  have h := card_words marked ha he hz (V.image (fun x => code j z x F s)) (by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨hF,hew,hae⟩ := hV x hx
    refine ⟨code_length z x F s hF hs, hew, (code_stats z x F s hF).1.trans (congrArg (2*·) hae),?_⟩
    intro ht
    have hn : F.card ≠ 0 := of_decide_eq_true ht
    exact code_marked z x F s hF (hm (card_pos.mp (Nat.pos_of_ne_zero hn))))
  rw [hcard] at h
  by_cases h0 : F.card = 0
  · simpa [term,marked,h0] using h
  · simpa [term,marked,h0] using h

end MO491521CyclicVolume
namespace MO491521CyclicVolume
open Finset OMA.S_mo_491521 MO491521Seam MO491521Cyclic MO491521Bonds
open MO491521Contract (weight)

theorem card_mask {n j r u : ℕ} (z : Fin (n+1) → Fin 2) (F : Finset (Fin (n+1)))
    (hC : (centerMask j z).Nonempty)
    (hJ : jumps z + (jumps z+j)%2 + 2*u+1 = j+1+2*r) (hu : u < r)
    (V : Finset (Fin (n+1) → Fin 2))
    (hV : ∀ x ∈ V, flatMask j z x = F ∧ jumps x ≤ j ∧ hammingDist x z ≤ r) :
    V.card ≤ ∑ e ∈ Icc (r-u+F.card) r, ∑ a ∈ Icc (r-u+F.card) e,
      term (augmented j z) F.card e a := by
  classical
  let s := cut (j := j) z F
  let E (x : Fin (n+1) → Fin 2) := weight (code j z x F s)
  let A (x : Fin (n+1) → Fin 2) := halfChanges (errorWord z x)
  have hs : s ∈ centerMask j z ∪ F := cut_union z F hC
  have hI (x : Fin (n+1) → Fin 2) (hx : x ∈ V) :=
    code_intervals z x F s (hV x hx).1 hs hJ hu (hV x hx).2.1 (hV x hx).2.2
  rw [card_eq_sum_card_fiberwise (f := E) (t := Icc (r-u+F.card) r) (fun x hx => (hI x hx).2.1)]
  refine sum_le_sum fun e _ => ?_
  rw [card_eq_sum_card_fiberwise (f := A) (t := Icc (r-u+F.card) e) (by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact (hI x hx).2.2.1)]
  refine sum_le_sum fun a ha => ?_
  let W := (V.filter fun x => E x = e).filter fun x => A x = a
  change W.card ≤ _
  have hW (x : Fin (n+1) → Fin 2) (hx : x ∈ W) : x ∈ V ∧ E x = e ∧ A x = a := by
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨hx,he,ha⟩
  by_cases hn : W.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hx,he,hae⟩ := hW x hx
    have hb := (hI x hx).2.2.2
    change A x ≤ augmented j z+F.card-E x at hb
    rw [hae,he] at hb
    obtain ⟨hl,hh⟩ := mem_Icc.mp ha
    exact card_fiber z F s hs (cut_flat z F) (by omega) hh hb W (by
      intro y hy
      obtain ⟨hy,hey,hay⟩ := hW y hy
      exact ⟨(hV y hy).1,hey,hay⟩)
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

theorem cyclicVolumeBound {n j r u : ℕ} (z : Fin (n+1) → Fin 2)
    (hu : u < r) (hq : r < jumps z + (jumps z+j)%2)
    (hJ : jumps z + (jumps z+j)%2 + 2*u+1 = j+1+2*r) :
    let q := jumps z + (jumps z+j)%2
    volume (n+1) j r z ≤ ∑ f ∈ range (u+1), ∑ e ∈ Icc (r-u+f) r,
      ∑ a ∈ Icc (r-u+f) e, (n+1-q).choose f * term q f e a := by
  classical
  let q := augmented j z
  have hq' : r < q := by
    change r < augmented j z
    rwa [augmented_center]
  have hC : (centerMask j z).Nonempty := card_pos.mp (by rw [centerMask_card]; exact Nat.zero_lt_of_lt hq')
  let D := univ \ centerMask j z
  let V := univ.filter fun x => jumps x ≤ j ∧ hammingDist x z ≤ r
  let F (x : Fin (n+1) → Fin 2) := flatMask j z x
  have hV (x : Fin (n+1) → Fin 2) (hx : x ∈ V) : jumps x ≤ j ∧ hammingDist x z ≤ r :=
    (mem_filter.mp hx).2
  have hF (x : Fin (n+1) → Fin 2) : F x ⊆ D := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _, fun hm => (disjoint_left.mp (masks_disjoint z x)) hm hi⟩
  have hf (x : Fin (n+1) → Fin 2) (hx : x ∈ V) : (F x).card ∈ range (u+1) :=
    (code_intervals z x (F x) _ rfl (cut_union z (F x) hC) hJ hu (hV x hx).1 (hV x hx).2).1
  dsimp only
  rw [← augmented_center j z]
  change V.card ≤ _
  rw [card_eq_sum_card_fiberwise (f := fun x => (F x).card) (t := range (u+1)) hf]
  refine sum_le_sum fun f _ => ?_
  rw [card_eq_sum_card_fiberwise (f := F) (t := D.powersetCard f) (by
    intro x hx
    exact mem_powersetCard.mpr ⟨hF x,(mem_filter.mp hx).2⟩)]
  let K := ∑ e ∈ Icc (r-u+f) r, ∑ a ∈ Icc (r-u+f) e, term q f e a
  have houter : ∑ T ∈ D.powersetCard f,
      (((V.filter fun x => (F x).card = f).filter fun x => F x = T).card) ≤
      ∑ _T ∈ D.powersetCard f, K := by
    refine sum_le_sum fun T hT => ?_
    have ht := (mem_powersetCard.mp hT).2
    let S := (V.filter fun x => (F x).card = f).filter fun x => F x = T
    have h := card_mask z T hC hJ hu S (by
      intro x hx
      obtain ⟨hx,hT⟩ := mem_filter.mp hx
      exact ⟨hT,hV x (mem_filter.mp hx).1⟩)
    rw [ht] at h
    exact h
  refine houter.trans_eq ?_
  rw [sum_const, Nat.nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,centerMask_card]
  dsimp only [K,q]
  simp only [mul_sum]

end MO491521CyclicVolume

namespace MO491521Runs
open Finset

def tailWord {n : ℕ} (x : Fin (n+1) → Bool) : List Bool := List.ofFn (fun i : Fin n => x i.succ)

theorem word_ext {n : ℕ} {x y : Fin (n+1) → Bool}
    (h₀ : x 0 = y 0) (ht : tailWord x = tailWord y) : x = y := by
  have ht' := List.ofFn_injective ht
  funext i
  refine Fin.cases h₀ (fun j => congrFun ht' j) i

theorem countBit_ofFn (b : Bool) {n : ℕ} (x : Fin n → Bool) :
    countBit b (List.ofFn x) = ∑ i, if x i = b then 1 else 0 := by
  induction n with
  | zero => simp [countBit]
  | succ n ih =>
    rw [List.ofFn_succ, countBit, ih, Fin.sum_univ_succ, Nat.add_comm]

theorem countBit_word (b : Bool) {n : ℕ} (x : Fin (n+1) → Bool) :
    countBit b (tailWord x) + (if x 0 = b then 1 else 0) = (univ.filter fun i => x i = b).card := by
  have hb : (∑ i, if x i = b then (1 : ℕ) else 0) = (univ.filter fun i => x i = b).card :=
    Finset.sum_boole (R := ℕ) (fun i => x i = b) univ
  rw [← hb, Fin.sum_univ_succ, tailWord, countBit_ofFn, Nat.add_comm]

theorem changes_tailWord {n : ℕ} (x : Fin (n+1) → Bool) :
    changes (x 0) (tailWord x) = (univ.filter fun i : Fin n => x i.castSucc ≠ x i.succ).card := by
  have hb : (∑ i : Fin n, if x i.castSucc ≠ x i.succ then (1 : ℕ) else 0) =
      (univ.filter fun i : Fin n => x i.castSucc ≠ x i.succ).card :=
    Finset.sum_boole (R := ℕ) (fun i : Fin n => x i.castSucc ≠ x i.succ) univ
  rw [← hb]
  clear hb
  induction n with
  | zero => simp [tailWord, changes]
  | succ n ih =>
    unfold tailWord
    rw [List.ofFn_succ, changes, Fin.sum_univ_succ]
    let y : Fin (n+1) → Bool := fun i => x i.succ
    change changes (y 0) (tailWord y) + (if y 0 = x 0 then 0 else 1) = _
    rw [ih y, Nat.add_comm]
    have he (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    simp only [y, he]
    congr 1
    have hz : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := Fin.ext rfl
    have hz' := congrArg x hz
    by_cases h : x (0 : Fin (n+1)).castSucc = x (Fin.succ 0)
    · have h' : x (Fin.succ 0) = x 0 := (hz'.trans h).symm
      exact (if_pos h').trans (if_neg (fun hn => hn h)).symm
    · have h' : x (Fin.succ 0) ≠ x 0 := fun he => h (hz'.symm.trans he.symm)
      exact (if_neg h').trans (if_pos h).symm

def errorWord {n : ℕ} (z x : Fin n → Fin 2) : Fin n → Bool := fun i => decide (x i ≠ z i)

theorem errorWord_inj {n : ℕ} (z : Fin n → Fin 2) : Function.Injective (errorWord z) := by
  intro x y h
  funext i
  have hi := congrFun h i
  unfold errorWord at hi
  have he (a b c : Fin 2) (h : decide (a ≠ c) = decide (b ≠ c)) : a = b := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> revert h <;> decide
  exact he _ _ _ hi

theorem errorWord_weight {n : ℕ} (z x : Fin n → Fin 2) :
    (univ.filter fun i => errorWord z x i = true).card = hammingDist x z := by
  unfold hammingDist
  congr 1
  ext i
  simp [errorWord]

end MO491521Runs

namespace MO491521Runs
open Finset

def firstCount (b : Bool) (n w : ℕ) : ℕ := if b then w else n-w

theorem wordCount (b : Bool) {n : ℕ} (x : Fin n → Bool) :
    (univ.filter fun i => x i = b).card = firstCount b n (univ.filter fun i => x i = true).card := by
  cases b
  · have hf : (univ.filter fun i => x i = false) = (univ.filter fun i => ¬ x i = true) := by
      ext i
      simp
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = true)
    rw [card_univ, Fintype.card_fin] at hc
    simp only [firstCount, Bool.false_eq_true, if_false, hf]
    omega
  · rfl

theorem wordFiberBound {n t w : ℕ} (z : Fin (n+1) → Fin 2) (b : Bool)
    (hw : 0 < w) (hwn : w < n+1) (s : Finset (Fin (n+1) → Fin 2))
    (hs : ∀ x ∈ s, (errorWord z x) 0 = b ∧
      changes b (tailWord (errorWord z x)) = t ∧ hammingDist x z = w) :
    s.card ≤ (firstCount b (n+1) w-1).choose (t/2) *
      (firstCount (!b) (n+1) w-1).choose ((t-1)/2) := by
  classical
  let f := fun x => tailWord (errorWord z x)
  have hi : Set.InjOn f (s : Set (Fin (n+1) → Fin 2)) := by
    intro x hx y hy hxy
    exact errorWord_inj z (word_ext ((hs x hx).1.trans (hs y hy).1.symm) hxy)
  rw [← card_image_of_injOn hi]
  have hp (c : Bool) : 0 < firstCount c (n+1) w := by
    cases c <;> simp [firstCount] <;> omega
  refine card_fixed_runs b t _ _ (hp b) (hp (!b)) (s.image f) ?_
  · intro l hl
    rcases mem_image.mp hl with ⟨x, hx, rfl⟩
    obtain ⟨h₀, ht, hd⟩ := hs x hx
    refine ⟨ht, ?_, ?_⟩
    · have h := countBit_word b (errorWord z x)
      rw [h₀, if_pos rfl, wordCount, errorWord_weight, hd] at h
      exact h
    · have h := countBit_word (!b) (errorWord z x)
      have hn : b ≠ !b := by cases b <;> decide
      rw [h₀, if_neg hn, Nat.add_zero, wordCount, errorWord_weight, hd] at h
      exact h

end MO491521Runs

namespace MO491521Runs
open Finset

theorem summedRunBound {n t r : ℕ} (z : Fin (n+1) → Fin 2) (hr : r < n+1)
    (s : Finset (Fin (n+1) → Fin 2))
    (hs : ∀ x ∈ s, 0 < hammingDist x z ∧ hammingDist x z ≤ r ∧
      changes ((errorWord z x) 0) (tailWord (errorWord z x)) = t) :
    s.card ≤ ∑ w ∈ range r,
      (w.choose (t/2) * (n-w-1).choose ((t-1)/2) +
      (n-w-1).choose (t/2) * w.choose ((t-1)/2)) := by
  classical
  let f := fun x => (hammingDist x z - 1, (errorWord z x) 0)
  let U := (range r) ×ˢ (univ : Finset Bool)
  have hf : Set.MapsTo f (s : Set (Fin (n+1) → Fin 2)) U := by
    intro x hx
    have hh := hs x hx
    exact mem_product.mpr ⟨mem_range.mpr (by change hammingDist x z-1 < r; omega), mem_univ _⟩
  rw [card_eq_sum_card_fiberwise hf, show U = (range r) ×ˢ univ from rfl, sum_product]
  apply sum_le_sum
  intro w hw
  rw [mem_range] at hw
  have hw' : w+1 < n+1 := by omega
  have hb (b : Bool) :
      (s.filter fun x => f x = (w,b)).card ≤ (firstCount b (n+1) (w+1)-1).choose (t/2) *
        (firstCount (!b) (n+1) (w+1)-1).choose ((t-1)/2) := by
    refine wordFiberBound z b (by omega) hw' _ ?_
    intro x hx
    obtain ⟨hx, hlabel⟩ := mem_filter.mp hx
    obtain ⟨hp, _, ht⟩ := hs x hx
    have hh : (errorWord z x) 0 = b := congrArg Prod.snd hlabel
    have hd := congrArg Prod.fst hlabel
    change hammingDist x z-1 = w at hd
    refine ⟨hh, ?_, by omega⟩
    rw [← hh]
    exact ht
  have ht := hb true
  have hf := hb false
  have hs' : n+1-(w+1) = n-w := by omega
  simp [firstCount, hs'] at ht hf
  simpa only [Fintype.sum_bool, add_comm] using Nat.add_le_add ht hf

end MO491521Runs

namespace MO491521Linear
open Finset MO491521Capacity MO491521Runs
open OMA.S_mo_491521

private theorem xorMove (a b c d : Fin 2) :
    (decide (c ≠ a) ≠ decide (d ≠ b)) ↔
      ((a ≠ b ∧ ¬ c ≠ d) ∨ (c ≠ d ∧ ¬ a ≠ b)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

def changesOf {n : ℕ} (z x : Fin (n+1) → Fin 2) :=
  (pieces z x).1.card + (pieces z x).2.card

private theorem changesOf_eq {n : ℕ} (z x : Fin (n+1) → Fin 2) :
    changes ((errorWord z x) 0) (tailWord (errorWord z x)) = changesOf z x := by
  rw [changes_tailWord]
  have he : (univ.filter fun i : Fin n =>
      errorWord z x i.castSucc ≠ errorWord z x i.succ) = (pieces z x).1 ∪ (pieces z x).2 := by
    refine Finset.ext fun i => ?_
    rw [Finset.mem_filter, Finset.mem_union]
    simp only [Finset.mem_univ, true_and, pieces, Finset.mem_sdiff, moves, Finset.mem_filter, errorWord]
    exact xorMove (z i.castSucc) (z i.succ) (x i.castSucc) (x i.succ)
  rw [he, changesOf, card_union_of_disjoint]
  refine disjoint_left.mpr ?_
  intro i hi hj
  exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1

private theorem changesOf_le {n : ℕ} (z x : Fin (n+1) → Fin 2) : changesOf z x ≤ n := by
  rw [← changesOf_eq, changes_tailWord]
  simpa only [card_univ, Fintype.card_fin] using card_le_card (filter_subset _ (univ : Finset (Fin n)))

private theorem changesOf_self {n : ℕ} (z : Fin (n+1) → Fin 2) : changesOf z z = 0 := by
  simp [changesOf, pieces]

private theorem changesOf_zero {n r : ℕ} (z x : Fin (n+1) → Fin 2) (hr : 2*r < n+1)
    (hx : hammingDist x z ≤ r) (ht : changesOf z x = 0) : x = z := by
  have hz : hammingDist z z ≤ r := by simp
  refine lightPattern z hr hx hz ?_
  obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp ht
  have h₁' := card_eq_zero.mp h₁
  have h₂' := card_eq_zero.mp h₂
  ext i
  have h₁'' := Finset.ext_iff.mp h₁' i
  have h₂'' := Finset.ext_iff.mp h₂' i
  simp only [pieces, mem_sdiff, notMem_empty, iff_false] at h₁'' h₂''
  tauto

set_option maxHeartbeats 500000 in
theorem linearVolumeBound {n r : ℕ} (z : Fin (n+1) → Fin 2) (hr : 2*r < n+1) (j : ℕ) :
    volume (n+1) j r z ≤ ∑ t ∈ range (n+1), min
      (if t=0 then 1 else ∑ w ∈ range r,
        (w.choose (t/2) * (n-w-1).choose ((t-1)/2) +
          (n-w-1).choose (t/2) * w.choose ((t-1)/2)))
      (∑ a ∈ range (jumps z+1), ∑ b ∈ range (n-jumps z+1),
        (jumps z).choose a * (n-jumps z).choose b * (if a+b=t ∧ jumps z-a+b≤j then 1 else 0)) := by
  classical
  let s := univ.filter fun x : Fin (n+1) → Fin 2 => jumps x ≤ j ∧ hammingDist x z ≤ r
  let T (t : ℕ) := s.filter fun x => changesOf z x = t
  have hT (t : ℕ) : T t = univ.filter fun x : Fin (n+1) → Fin 2 =>
      hammingDist x z ≤ r ∧ changesOf z x = t ∧ jumps x ≤ j := by
    ext x
    simp only [T, s, mem_filter, mem_univ, true_and]
    tauto
  have hf : Set.MapsTo (changesOf z) s (range (n+1)) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (changesOf_le z x))
  change s.card ≤ _
  rw [card_eq_sum_card_fiberwise hf]
  refine sum_le_sum fun t _ => le_min ?_ ?_
  · change (T t).card ≤ _
    split_ifs with ht
    · have hsub : T t ⊆ {z} := by
        intro x hx
        rw [hT] at hx
        have hs := (mem_filter.mp hx).2
        exact mem_singleton.mpr (changesOf_zero z x hr hs.1 (hs.2.1.trans ht))
      simpa only [card_singleton] using card_le_card hsub
    · refine summedRunBound z (by omega) _ ?_
      intro x hx
      rw [hT] at hx
      have hs := (mem_filter.mp hx).2
      refine ⟨Nat.pos_of_ne_zero ?_, hs.1, (changesOf_eq z x).trans hs.2.1⟩
      intro hz
      exact ht (hs.2.1.symm.trans (hammingDist_eq_zero.mp hz ▸ changesOf_self z))
  · change (T t).card ≤ _
    rw [hT]
    exact summedCapacity z hr t j

end MO491521Linear

/-- The selected flat bonds each mark a change in the compressed error word.
The alternative count bounds each linear change fiber by both runs and capacity. -/
theorem OMA.solution : OMA.R_mo_491521_R3.H4 := by
  intro m j r b z hm h
  apply Nat.le_trans ?_ (Nat.le_add_right _ _)
  rcases h with ⟨u,hu,hq,hJ,hbound⟩ | hbound
  · exact (MO491521CyclicVolume.cyclicVolumeBound z hu hq hJ).trans hbound
  · exact (MO491521Linear.linearVolumeBound z (by omega) j).trans hbound
