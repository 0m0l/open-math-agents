import OMAStatements.S_mo_420885
import Mathlib

-- Proof of mo-420885 (all eight parts).

namespace P420885
open Finset OMA.S_mo_420885 OMA.S_mo_420885.SubsetProductTransfer

section Gen
variable {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]

theorem wp_snoc {k : ℕ} (a : Fin k → A) (s : A) (w : Fin k → Bool) (b : Bool) :
    wordProduct (Fin.snoc a s : Fin (k+1) → A) (Fin.snoc w b : Fin (k+1) → Bool) =
      if b then wordProduct a w * s else wordProduct a w := by
  simp [wordProduct, Fin.init_snoc]

theorem sum_snoc {β R : Type*} [Fintype β] [AddCommMonoid R] {k : ℕ}
    (f : (Fin (k+1) → β) → R) :
    ∑ x, f x = ∑ x : Fin k → β, ∑ y : β, f (Fin.snoc x y) := by
  rw [← (Fin.snocEquiv (fun _ => β)).sum_comp, Fintype.sum_prod_type_right]
  rfl

theorem mult_snoc {k : ℕ} (a : Fin k → A) (s z : A) :
    SubsetProductTransfer.multiplicity (Fin.snoc a s : Fin (k+1) → A) z =
      SubsetProductTransfer.multiplicity a z + ∑ b ∈ univ.filter (fun b : A => b * s = z), SubsetProductTransfer.multiplicity a b := by
  unfold SubsetProductTransfer.multiplicity
  rw [sum_snoc]
  simp only [wp_snoc, Fintype.sum_bool, if_true]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_filter]

def prof {k : ℕ} (a : Fin k → A) : Profile A := fun z => cap (SubsetProductTransfer.multiplicity a z)

theorem min_two_sum {ι : Type*} (s : Finset ι) (x : ι → ℕ) (y : ℕ) :
    min 2 (y + ∑ i ∈ s, x i) = min 2 (y + ∑ i ∈ s, min 2 (x i)) := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← add_assoc, ih, ← add_assoc]
    omega

theorem prof_snoc {k : ℕ} (a : Fin k → A) (s : A) :
    prof (Fin.snoc a s : Fin (k+1) → A) = advance (prof a) s := by
  funext z
  simp only [prof, advance, mult_snoc]
  apply Fin.ext
  simp only [cap]
  rw [min_two_sum]
  omega


theorem sum_fiber {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β] [CommSemiring R]
    (p : α → β) (f : β → R) :
    ∑ c, (∑ a, if p a = c then (1:R) else 0) * f c = ∑ a, f (p a) := by
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem prof_zero (a : Fin 0 → A) : prof a = empty A := by
  funext z
  by_cases h : z = 1
  · subst h
    simp [prof, empty, SubsetProductTransfer.multiplicity, wordProduct, cap]
  · have h' : ¬ (1 : A) = z := fun e => h e.symm
    simp [prof, empty, SubsetProductTransfer.multiplicity, wordProduct, cap, h, h']

theorem weight_eq (k : ℕ) (c : Profile A) :
    weight k c = ∑ a : Fin k → A, if prof a = c then 1 else 0 := by
  induction k generalizing c with
  | zero =>
    rw [Fintype.sum_unique, prof_zero]
    rfl
  | succ k ih =>
    rw [show weight (k+1) c = ∑ b, weight k b * transition b c from rfl]
    simp_rw [ih]
    rw [sum_fiber (R := ℕ), sum_snoc]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [transition, prof_snoc]

theorem fl_weight {R : Type*} [CommSemiring R] (k : ℕ) (f : Profile A → R) :
    ∑ c, (weight k c : R) * f c = ∑ a : Fin k → A, f (prof a) := by
  simp_rw [weight_eq]
  push_cast
  exact sum_fiber _ _

theorem hits_eq {k : ℕ} (a : Fin k → A) : hits a = stateHits (prof a) := by
  unfold hits stateHits
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, prof, cap, Fin.ext_iff]
  have : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [this]
  omega

theorem part1 (k j : ℕ) :
    ((univ.filter (fun a : Fin k → A => hits a = j)).card : ℚ) =
      ∑ c ∈ univ.filter (fun c : Profile A => stateHits c = j), (weight k c : ℚ) := by
  rw [Finset.card_filter, Finset.sum_filter]
  push_cast
  have := fl_weight (R := ℚ) (A := A) k (fun c => if stateHits c = j then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  simp [hits_eq]

theorem part2 (k : ℕ) :
    ∑ a : Fin k → A, (hits a : ℚ) = ∑ c : Profile A, (weight k c : ℚ) * stateHits c := by
  rw [fl_weight (R := ℚ) k (fun c => (stateHits c : ℚ))]
  simp [hits_eq]

theorem part3 (k : ℕ) (m : ℚ) :
    ∑ a : Fin k → A, ((hits a : ℚ) - m)^2 =
      ∑ c : Profile A, (weight k c : ℚ) * ((stateHits c : ℚ) - m)^2 := by
  rw [fl_weight (R := ℚ) k (fun c => ((stateHits c : ℚ) - m)^2)]
  simp [hits_eq]


theorem wp_succ {k : ℕ} (a : Fin (k+1) → A) (w : Fin (k+1) → Bool) :
    wordProduct a w = if w (Fin.last k) then wordProduct (Fin.init a) (Fin.init w) * a (Fin.last k)
      else wordProduct (Fin.init a) (Fin.init w) := rfl

theorem W1 : ∀ (k : ℕ) (a : Fin k → A) (w : Fin k → Bool),
    (∀ j, w j = true → a j = 1) → wordProduct a w = 1
  | 0, _, _, _ => rfl
  | k+1, a, w, h => by
    rw [wp_succ, W1 k (Fin.init a) (Fin.init w) (fun j hj => h j.castSucc hj)]
    cases hw : w (Fin.last k)
    · simp
    · simp [h _ hw]

theorem W2 : ∀ (k : ℕ) (a : Fin k → A) (w : Fin k → Bool) (i : Fin k),
    (∀ j, j ≠ i → w j = true → a j = 1) → wordProduct a w = if w i then a i else 1
  | 0, _, _, i, _ => i.elim0
  | k+1, a, w, i, h => by
    rw [wp_succ]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [W2 k (Fin.init a) (Fin.init w) i'
        (fun j hj hw => h j.castSucc (fun e => hj (Fin.castSucc_injective _ e)) hw)]
      have hl : w (Fin.last k) = true → a (Fin.last k) = 1 :=
        h _ (Fin.castSucc_lt_last i').ne'
      cases hw : w (Fin.last k)
      · simp only [Bool.false_eq_true, if_false]
        rfl
      · simp only [if_true, hl hw, mul_one]
        rfl
    · rw [W1 k (Fin.init a) (Fin.init w)
        (fun j hj => h j.castSucc (Fin.castSucc_lt_last j).ne hj)]
      cases hw : w (Fin.last k) <;> simp

theorem two_le_mult {k : ℕ} (a : Fin k → A) (h : ∀ z, ∃ i, a i = z) (z : A) :
    2 ≤ SubsetProductTransfer.multiplicity a z := by
  obtain ⟨i0, hi0⟩ := h 1
  obtain ⟨i, hi⟩ := h z
  have key : ∀ w1 w2 : Fin k → Bool, w1 ≠ w2 → wordProduct a w1 = z → wordProduct a w2 = z →
      2 ≤ SubsetProductTransfer.multiplicity a z := by
    intro w1 w2 hne h1 h2
    unfold SubsetProductTransfer.multiplicity
    rw [← Finset.card_filter]
    calc 2 = ({w1, w2} : Finset (Fin k → Bool)).card := (Finset.card_pair hne).symm
      _ ≤ _ := by
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [h1, h2]
  by_cases hz : z = 1
  · subst hz
    refine key (fun _ => false) (fun j => decide (j = i0)) ?_ ?_ ?_
    · intro e
      have := congrFun e i0
      simp at this
    · exact W1 k a _ (fun j hj => by simp at hj)
    · rw [W2 k a _ i0 (fun j hj hw => by simp at hw; exact absurd hw hj)]
      simp [hi0]
  · have hne : i ≠ i0 := by
      intro e; subst e; exact hz (hi.symm.trans hi0)
    refine key (fun j => decide (j = i)) (fun j => decide (j = i ∨ j = i0)) ?_ ?_ ?_
    · intro e
      have := congrFun e i0
      simp [hne.symm] at this
    · rw [W2 k a _ i (fun j hj hw => by simp at hw; exact absurd hw hj)]
      simp [hi]
    · rw [W2 k a _ i (fun j hj hw => by
        simp at hw
        rcases hw with hw | hw
        · exact absurd hw hj
        · rw [hw, hi0])]
      simp [hi]

theorem part4 (k : ℕ) :
    ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) /
      (Fintype.card A)^k ≤ (Fintype.card A : ℚ) * (1 - 1 / (Fintype.card A : ℚ))^k := by
  set N := Fintype.card A with hN
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hsub : univ.filter (fun a : Fin k → A => hits a < N) ⊆
      univ.biUnion (fun z : A => univ.filter (fun a : Fin k → A => ∀ i, a i ≠ z)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra hc
    push Not at hc
    have : hits a = N := by
      unfold hits
      rw [Finset.filter_true_of_mem (fun z _ => two_le_mult a hc z)]
      rfl
    omega
  have hcard : ∀ z : A, (univ.filter (fun a : Fin k → A => ∀ i, a i ≠ z)).card = (N - 1)^k := by
    intro z
    have : univ.filter (fun a : Fin k → A => ∀ i, a i ≠ z) =
        Fintype.piFinset (fun _ : Fin k => univ.erase z) := by
      ext a; simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem, hN]
  have hle : (univ.filter (fun a : Fin k → A => hits a < N)).card ≤ N * (N - 1)^k := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ z : A, (univ.filter (fun a : Fin k → A => ∀ i, a i ≠ z)).card :=
          Finset.card_biUnion_le
      _ = N * (N - 1)^k := by simp [hcard, hN]
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN1
  have hrw : (N : ℚ) * (1 - 1 / (N : ℚ))^k = ((N * (N - 1)^k : ℕ) : ℚ) / (N : ℚ)^k := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hN1, one_sub_div hNq.ne', div_pow]
    push_cast
    ring
  rw [hrw]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hle

end Gen

section Grp
variable {Gp : Type*} [Group Gp] [Fintype Gp] [DecidableEq Gp]

theorem sum_eq_mul (x y : Gp) : ∑ s : Gp, (if x = y * s then 1 else 0 : ℕ) = 1 := by
  have : ∀ s, (x = y * s ↔ y⁻¹ * x = s) := fun s => by
    constructor
    · rintro rfl; group
    · rintro rfl; group
  simp_rw [this]
  simp

theorem sum_mul_eq (x y : Gp) : ∑ s : Gp, (if x * s = y then 1 else 0 : ℕ) = 1 := by
  have : ∀ s, (x * s = y ↔ x⁻¹ * y = s) := fun s => by
    constructor
    · rintro rfl; group
    · rintro rfl; group
  simp_rw [this]
  simp

theorem part8 : ∀ (k : ℕ) (u v : Fin k → Bool), u ≠ v →
    SubsetGroup.pairMatches (G := Gp) u v * Fintype.card Gp = (Fintype.card Gp)^k
  | 0, u, v, h => absurd (Subsingleton.elim u v) h
  | k+1, u, v, h => by
    unfold SubsetGroup.pairMatches
    rw [sum_snoc]
    have hu := Fin.snoc_init_self u
    have hv := Fin.snoc_init_self v
    rw [← hu, ← hv]
    simp only [wp_snoc]
    have ih := fun hne => part8 k (Fin.init u) (Fin.init v) hne
    unfold SubsetGroup.pairMatches at ih
    cases hu' : u (Fin.last k) <;> cases hv' : v (Fin.last k)
    · have hne : Fin.init u ≠ Fin.init v := by
        intro e; apply h; rw [← hu, ← hv, e, hu', hv']
      simp only [Bool.false_eq_true, if_false]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← Finset.mul_sum, mul_assoc, ih hne, pow_succ, mul_comm]
    · simp only [Bool.false_eq_true, if_false, if_true, sum_eq_mul]
      simp [pow_succ]
    · simp only [Bool.false_eq_true, if_false, if_true, sum_mul_eq]
      simp [pow_succ]
    · have hne : Fin.init u ≠ Fin.init v := by
        intro e; apply h; rw [← hu, ← hv, e, hu', hv']
      simp only [if_true, mul_left_inj]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← Finset.mul_sum, mul_assoc, ih hne, pow_succ, mul_comm]

end Grp
end P420885

namespace P420885
open Finset OMA.S_mo_420885 OMA.S_mo_420885.SubsetProductTransfer

theorem mult2 {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] (a : Fin 2 → A) (z : A) :
    SubsetProductTransfer.multiplicity a z =
      (if 1 = z then 1 else 0) + (if a 0 = z then 1 else 0) + (if a 1 = z then 1 else 0) +
        (if a 0 * a 1 = z then 1 else 0) := by
  unfold SubsetProductTransfer.multiplicity
  rw [sum_snoc, sum_snoc, Fintype.sum_unique]
  have wp0 : ∀ (b : Fin 0 → A) (w : Fin 0 → Bool), wordProduct b w = 1 := fun _ _ => rfl
  simp only [wp_succ, wp0, Fin.init_snoc, Fin.snoc_last, Fintype.sum_bool, if_true,
    Bool.false_eq_true, if_false, one_mul]
  have e0 : Fin.init a (Fin.last 0) = a 0 := rfl
  have e1 : a (Fin.last 1) = a 1 := rfl
  rw [e0, e1]
  omega

section PW
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem pw_count (p q r s : α) :
    ((univ.filter (fun z => 2 ≤ (if p = z then 1 else 0) + (if q = z then 1 else 0) +
        (if r = z then 1 else 0) + (if s = z then 1 else 0))).card : ℤ) =
      (if q = p then 1 else 0) + (if r = p then 1 else 0) + (if s = p then 1 else 0) +
      (if r = q then 1 else 0) + (if s = q then 1 else 0) + (if s = r then 1 else 0) -
      2 * ((if q = p then 1 else 0) * (if r = p then 1 else 0) +
        (if q = p then 1 else 0) * (if s = p then 1 else 0) +
        (if r = p then 1 else 0) * (if s = p then 1 else 0) +
        (if r = q then 1 else 0) * (if s = q then 1 else 0)) +
      3 * ((if q = p then 1 else 0) * (if r = p then 1 else 0) * (if s = p then 1 else 0)) := by
  rw [Finset.card_filter]
  push_cast
  have key : ∀ z : α, (if 2 ≤ (if p = z then 1 else 0) + (if q = z then 1 else 0) +
        (if r = z then 1 else 0) + (if s = z then 1 else 0) then (1:ℤ) else 0) =
      (if p = z then 1 else 0) * (if q = z then 1 else 0) +
      (if p = z then 1 else 0) * (if r = z then 1 else 0) +
      (if p = z then 1 else 0) * (if s = z then 1 else 0) +
      (if q = z then 1 else 0) * (if r = z then 1 else 0) +
      (if q = z then 1 else 0) * (if s = z then 1 else 0) +
      (if r = z then 1 else 0) * (if s = z then 1 else 0) -
      2 * ((if p = z then 1 else 0) * (if q = z then 1 else 0) * (if r = z then 1 else 0) +
        (if p = z then 1 else 0) * (if q = z then 1 else 0) * (if s = z then 1 else 0) +
        (if p = z then 1 else 0) * (if r = z then 1 else 0) * (if s = z then 1 else 0) +
        (if q = z then 1 else 0) * (if r = z then 1 else 0) * (if s = z then 1 else 0)) +
      3 * ((if p = z then 1 else 0) * (if q = z then 1 else 0) * (if r = z then 1 else 0) *
        (if s = z then 1 else 0)) := by
    intro z
    by_cases hp : p = z <;> by_cases hq : q = z <;> by_cases hr : r = z <;>
      by_cases hs : s = z <;> simp [hp, hq, hr, hs]
  rw [Finset.sum_congr rfl (fun z _ => key z)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem pw_sq (p q r s : α) :
    let P : ℤ := (if q = p then 1 else 0) + (if r = p then 1 else 0) + (if s = p then 1 else 0) +
      (if r = q then 1 else 0) + (if s = q then 1 else 0) + (if s = r then 1 else 0) -
      2 * ((if q = p then 1 else 0) * (if r = p then 1 else 0) +
        (if q = p then 1 else 0) * (if s = p then 1 else 0) +
        (if r = p then 1 else 0) * (if s = p then 1 else 0) +
        (if r = q then 1 else 0) * (if s = q then 1 else 0)) +
      3 * ((if q = p then 1 else 0) * (if r = p then 1 else 0) * (if s = p then 1 else 0))
    P ^ 2 = P + 2 * ((if q = p then 1 else 0) * (if s = r then 1 else 0) * (1 - (if r = p then 1 else 0)) +
      (if r = p then 1 else 0) * (if s = q then 1 else 0) * (1 - (if q = p then 1 else 0)) +
      (if s = p then 1 else 0) * (if r = q then 1 else 0) * (1 - (if q = p then 1 else 0))) := by
  intro P
  simp only [P]
  clear P
  by_cases h1 : q = p <;> by_cases h2 : r = p <;> by_cases h3 : s = p <;>
    by_cases h4 : r = q <;> by_cases h5 : s = q <;> by_cases h6 : s = r <;>
    simp_all

end PW

theorem sum_fin2 {β R : Type*} [Fintype β] [AddCommMonoid R] (f : β → β → R) :
    ∑ a : Fin 2 → β, f (a 0) (a 1) = ∑ x, ∑ y, f x y := by
  rw [← (piFinTwoEquiv fun _ => β).symm.sum_comp, Fintype.sum_prod_type]
  simp

section Rg
variable {R : Type*} [Ring R] [Fintype R] [DecidableEq R]

theorem card_pairs (c : R → R → Prop) [DecidableRel c] :
    ∑ x : R, ∑ y : R, (if c x y then (1:ℤ) else 0) = Fintype.card {p : R × R // c p.1 p.2} := by
  rw [Fintype.card_subtype, Finset.card_filter, ← Fintype.sum_prod_type']
  push_cast
  rfl

theorem cE : ∑ x : R, ∑ y : R, (if x * y = x then (1:ℤ) else 0) =
    Fintype.card {p : R × R // p.1 * p.2 = 0} := by
  refine Eq.trans ?_ (card_pairs (fun x y => x * y = 0))
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← (Equiv.subLeft (1:R)).sum_comp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [Equiv.subLeft_apply]
  have : x * (1 - y) = x ↔ x * y = 0 := by
    rw [mul_sub, mul_one, sub_eq_self]
  simp only [this]

theorem cF : ∑ x : R, ∑ y : R, (if x * y = y then (1:ℤ) else 0) =
    Fintype.card {p : R × R // p.1 * p.2 = 0} := by
  refine Eq.trans ?_ (card_pairs (fun x y => x * y = 0))
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => if x * y = 0 then (1:ℤ) else 0)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← (Equiv.subLeft (1:R)).sum_comp]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Equiv.subLeft_apply]
  have : (1 - x) * y = y ↔ x * y = 0 := by
    rw [sub_mul, one_mul, sub_eq_self]
  simp only [this]

theorem cC (hcomm : ∀ x y : R, x * y = 1 → y * x = 1) :
    ∑ x : R, ∑ y : R, (if x * y = 1 then (1:ℤ) else 0) = Fintype.card Rˣ := by
  rw [card_pairs]
  congr 1
  exact Fintype.card_congr
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2, hcomm _ _ p.2⟩
      invFun := fun u => ⟨((u : R), ((u⁻¹ : Rˣ) : R)), u.mul_inv⟩
      left_inv := fun p => rfl
      right_inv := fun u => Units.ext rfl }

theorem cD : ∑ x : R, ∑ y : R, (if y = x then (1:ℤ) else 0) * (if x * y = x then 1 else 0) =
    Fintype.card {x : R // x * x = x} := by
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem cJ : ∑ x : R, ∑ y : R, (if x * y = 1 then (1:ℤ) else 0) * (if y = x then 1 else 0) *
    (1 - if x = 1 then 1 else 0) = Fintype.card {x : R // x * x = 1} - 1 := by
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  simp [mul_ite, Finset.sum_ite_eq']


def Pf {α : Type*} [DecidableEq α] (p q r s : α) : ℤ :=
  (if q = p then 1 else 0) + (if r = p then 1 else 0) + (if s = p then 1 else 0) +
      (if r = q then 1 else 0) + (if s = q then 1 else 0) + (if s = r then 1 else 0) -
      2 * ((if q = p then 1 else 0) * (if r = p then 1 else 0) +
        (if q = p then 1 else 0) * (if s = p then 1 else 0) +
        (if r = p then 1 else 0) * (if s = p then 1 else 0) +
        (if r = q then 1 else 0) * (if s = q then 1 else 0)) +
      3 * ((if q = p then 1 else 0) * (if r = p then 1 else 0) * (if s = p then 1 else 0))

def Qf {α : Type*} [DecidableEq α] (p q r s : α) : ℤ :=
  (if q = p then 1 else 0) * (if s = r then 1 else 0) * (1 - (if r = p then 1 else 0)) +
      (if r = p then 1 else 0) * (if s = q then 1 else 0) * (1 - (if q = p then 1 else 0)) +
      (if s = p then 1 else 0) * (if r = q then 1 else 0) * (1 - (if q = p then 1 else 0))

theorem hits2 (a : Fin 2 → R) : (hits a : ℤ) = Pf 1 (a 0) (a 1) (a 0 * a 1) := by
  unfold hits
  simp_rw [mult2]
  exact pw_count _ _ _ _

theorem hits2_sq (a : Fin 2 → R) :
    (hits a : ℤ)^2 = Pf 1 (a 0) (a 1) (a 0 * a 1) + 2 * Qf 1 (a 0) (a 1) (a 0 * a 1) := by
  rw [hits2]
  exact pw_sq _ _ _ _

theorem S1 (hcomm : ∀ x y : R, x * y = 1 → y * x = 1) :
    ∑ a : Fin 2 → R, (hits a : ℤ) = 3 * Fintype.card R + Fintype.card Rˣ +
      2 * Fintype.card {p : R × R // p.1 * p.2 = 0} - 2 * Fintype.card {x : R // x * x = x} - 3 := by
  simp_rw [hits2]
  rw [sum_fin2 (fun x y => Pf 1 x y (x*y))]
  unfold Pf
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [cE, cF, cC hcomm, cD]
  simp [Finset.sum_ite_eq', mul_ite, ite_mul]
  have e1 : ∀ x y : R, (if x * y = 1 then (if y = 1 then (1:ℤ) else 0) else 0) =
      if x = 1 then (if y = 1 then 1 else 0) else 0 := by
    intro x y; by_cases hy : y = 1 <;> by_cases hx : x = 1 <;> simp [hx, hy]
  have e2 : ∀ x y : R, (if x * y = 1 then (if y = 1 then (if x = 1 then (1:ℤ) else 0) else 0)
      else 0) = if x = 1 then (if y = 1 then 1 else 0) else 0 := by
    intro x y; by_cases hy : y = 1 <;> by_cases hx : x = 1 <;> simp [hx, hy]
  simp only [e1, e2]
  simp [Finset.sum_ite_eq', Finset.filter_eq']
  ring


theorem SQ : ∑ a : Fin 2 → R, Qf 1 (a 0) (a 1) (a 0 * a 1) =
    2 * Fintype.card R + Fintype.card {x : R // x * x = 1} - 3 := by
  rw [sum_fin2 (fun x y => Qf 1 x y (x*y))]
  unfold Qf
  simp only [Finset.sum_add_distrib]
  rw [cJ]
  have e1 : ∀ x y : R, (if x = 1 then (1:ℤ) else 0) * (if x * y = y then 1 else 0) *
      (1 - if y = 1 then 1 else 0) = if x = 1 then (1 - if y = 1 then 1 else 0) else 0 := by
    intro x y; by_cases hx : x = 1 <;> simp [hx]
  have e2 : ∀ x y : R, (if y = 1 then (1:ℤ) else 0) * (if x * y = x then 1 else 0) *
      (1 - if x = 1 then 1 else 0) = if y = 1 then (1 - if x = 1 then 1 else 0) else 0 := by
    intro x y; by_cases hy : y = 1 <;> simp [hy]
  simp only [e1, e2]
  simp [Finset.sum_ite_eq', Finset.sum_sub_distrib]
  ring

theorem S2 (hcomm : ∀ x y : R, x * y = 1 → y * x = 1) :
    ∑ a : Fin 2 → R, (hits a : ℤ)^2 = 7 * Fintype.card R + Fintype.card Rˣ +
      2 * Fintype.card {x : R // x * x = 1} +
      2 * Fintype.card {p : R × R // p.1 * p.2 = 0} - 2 * Fintype.card {x : R // x * x = x} - 9 := by
  simp_rw [hits2_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, SQ]
  have := S1 (R := R) hcomm
  simp_rw [hits2] at this
  rw [this]
  ring

end Rg
end P420885

namespace P420885
open Finset OMA.S_mo_420885 OMA.S_mo_420885.SubsetProductTransfer OMA.S_mo_420885.MatrixCollisionCounts

theorem sum_cons {β R : Type*} [Fintype β] [AddCommMonoid R] {t : ℕ}
    (f : (Fin (t+1) → β) → R) :
    ∑ x, f x = ∑ y : β, ∑ x : Fin t → β, f (Fin.cons y x) := by
  rw [← (Fin.consEquiv (fun _ => β)).sum_comp, Fintype.sum_prod_type]
  rfl

section Mx
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem RR (n : ℕ) (w : ℕ → ℕ) : ∀ (t : ℕ) (V : Submodule F (Fin n → F)),
    ∑ v : Fin t → (Fin n → F), w (Module.finrank F ↥(V ⊔ Submodule.span F (Set.range v))) =
      rankRec (Fintype.card F) n w t (Module.finrank F V)
  | 0, V => by
    rw [Fintype.sum_unique, Set.range_eq_empty, Submodule.span_empty, sup_bot_eq]
    rfl
  | t+1, V => by
    classical
    rw [sum_cons]
    have step : ∀ v0 : Fin n → F, ∑ v : Fin t → (Fin n → F),
        w (Module.finrank F ↥(V ⊔ Submodule.span F (Set.range (Fin.cons v0 v : Fin (t+1) → (Fin n → F))))) =
        rankRec (Fintype.card F) n w t (Module.finrank F ↥(V ⊔ Submodule.span F {v0})) := by
      intro v0
      rw [← RR n w t (V ⊔ Submodule.span F {v0})]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Fin.range_cons, Submodule.span_insert, sup_assoc]
    simp_rw [step]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun v0 => v0 ∈ V)]
    have h1 : ∀ v0 ∈ univ.filter (fun v0 => v0 ∈ V),
        rankRec (Fintype.card F) n w t (Module.finrank F ↥(V ⊔ Submodule.span F {v0})) =
        rankRec (Fintype.card F) n w t (Module.finrank F V) := by
      intro v0 hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)]
    have h2 : ∀ v0 ∈ univ.filter (fun v0 => ¬ v0 ∈ V),
        rankRec (Fintype.card F) n w t (Module.finrank F ↥(V ⊔ Submodule.span F {v0})) =
        rankRec (Fintype.card F) n w t (Module.finrank F V + 1) := by
      intro v0 hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Submodule.finrank_sup_span_singleton hv]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul]
    have hc1 : (univ.filter (fun v0 : Fin n → F => v0 ∈ V)).card =
        Fintype.card F ^ Module.finrank F V := by
      rw [← Module.card_eq_pow_finrank (K := F) (V := V), Fintype.card_subtype]
    have hc2 : (univ.filter (fun v0 : Fin n → F => ¬ v0 ∈ V)).card =
        Fintype.card F ^ n - Fintype.card F ^ Module.finrank F V := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hc1,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [hc1, hc2]
    rfl

theorem card_ker (n : ℕ) (X : Matrix (Fin n) (Fin n) F) :
    Fintype.card {Y : Matrix (Fin n) (Fin n) F // X * Y = 0} =
      Fintype.card F ^ (n * (n - X.rank)) := by
  classical
  have e : {Y : Matrix (Fin n) (Fin n) F // X * Y = 0} ≃ (Fin n → LinearMap.ker X.mulVecLin) :=
    { toFun := fun Y j => ⟨fun i => Y.1 i j, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext i
        have := congrFun (congrFun Y.2 i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      invFun := fun f => ⟨Matrix.of (fun i j => (f j).1 i), by
        funext i j
        have := (f j).2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
        have := congrFun this i
        rw [Matrix.mul_apply]
        simpa [Matrix.mulVec, dotProduct, Matrix.of_apply] using this⟩
      left_inv := fun Y => rfl
      right_inv := fun f => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := F)]
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hr : X.rank = Module.finrank F (LinearMap.range X.mulVecLin) := rfl
  rw [← pow_mul, mul_comm, hr]
  congr 2
  omega

theorem part6 (n : ℕ) :
    T F n = rankRec (Fintype.card F) n (fun r => Fintype.card F ^ (n * (n - r))) n 0 := by
  classical
  unfold T
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ X : Matrix (Fin n) (Fin n) F,
      ∑ Y : Matrix (Fin n) (Fin n) F, (if X * Y = 0 then 1 else 0) =
        Fintype.card F ^ (n * (n - X.rank)) := by
    intro X
    rw [← card_ker, Fintype.card_subtype, Finset.card_filter]
  simp_rw [h1]
  have h2 := RR (F := F) n (fun r => Fintype.card F ^ (n * (n - r))) n ⊥
  rw [finrank_bot] at h2
  rw [← h2]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [Matrix.rank_eq_finrank_span_row, bot_sup_eq]
  rfl

theorem part7 (n : ℕ) :
    G F n = ∏ j : Fin n, (Fintype.card F ^ n - Fintype.card F ^ j.val) := by
  unfold G
  exact Matrix.card_GL_field n

end Mx
end P420885

theorem OMA.solution : type_of% @OMA.S_mo_420885.main := by
  intro F _ _ _ n k
  intro A
  have hcomm : ∀ x y : A, x * y = 1 → y * x = 1 := fun x y h => mul_eq_one_comm.mp h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [P420885.part1]
  · rw [P420885.part2]
    rfl
  · intro μ
    have hμ : μ = OMA.S_mo_420885.SubsetProductTransfer.transferMean A k := by
      simp only [μ]
      rw [P420885.part2]
      rfl
    rw [P420885.part3 k μ, hμ]
  · exact P420885.part4 k
  · intro M μ
    have hM : (Fintype.card A : ℚ) = M := by
      simp only [M]
      have : Fintype.card A = Fintype.card F ^ (n * n) := by
        rw [Fintype.card_congr (show A ≃ (Fin n → Fin n → F) from Equiv.refl _), Fintype.card_fun,
          Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      rw [this]
      push_cast
      rfl
    have hM0 : M ≠ 0 := by
      simp only [M]
      have : 0 < Fintype.card F := Fintype.card_pos
      positivity
    have hG : (OMA.S_mo_420885.MatrixCollisionCounts.G F n : ℤ) = Fintype.card Aˣ := by
      unfold OMA.S_mo_420885.MatrixCollisionCounts.G
      rw [Nat.card_eq_fintype_card]
    have hT : (OMA.S_mo_420885.MatrixCollisionCounts.T F n : ℤ) =
        Fintype.card {p : A × A // p.1 * p.2 = 0} := by
      unfold OMA.S_mo_420885.MatrixCollisionCounts.T
      rw [Nat.card_eq_fintype_card]
    have hD : (OMA.S_mo_420885.MatrixCollisionCounts.D F n : ℤ) =
        Fintype.card {x : A // x * x = x} := by
      unfold OMA.S_mo_420885.MatrixCollisionCounts.D
      rw [Nat.card_eq_fintype_card]
    have hJ : (OMA.S_mo_420885.MatrixCollisionCounts.J F n : ℤ) =
        Fintype.card {x : A // x * x = 1} := by
      unfold OMA.S_mo_420885.MatrixCollisionCounts.J
      rw [Nat.card_eq_fintype_card]
    have hsumZ := P420885.S1 (R := A) hcomm
    have hsqZ := P420885.S2 (R := A) hcomm
    rw [← hG, ← hT, ← hD] at hsumZ
    rw [← hG, ← hT, ← hD, ← hJ] at hsqZ
    have hsum : ∑ a : Fin 2 → A, (OMA.S_mo_420885.SubsetProductTransfer.hits a : ℚ) =
        3 * M + OMA.S_mo_420885.MatrixCollisionCounts.G F n +
          2 * OMA.S_mo_420885.MatrixCollisionCounts.T F n -
          2 * OMA.S_mo_420885.MatrixCollisionCounts.D F n - 3 := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hsumZ
      push_cast at this
      rw [this, hM]
    have hsq : ∑ a : Fin 2 → A, (OMA.S_mo_420885.SubsetProductTransfer.hits a : ℚ)^2 =
        7 * M + OMA.S_mo_420885.MatrixCollisionCounts.G F n +
          2 * OMA.S_mo_420885.MatrixCollisionCounts.J F n +
          2 * OMA.S_mo_420885.MatrixCollisionCounts.T F n -
          2 * OMA.S_mo_420885.MatrixCollisionCounts.D F n - 9 := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hsqZ
      push_cast at this
      rw [this, hM]
    have hc2 : (Fintype.card (Fin 2 → A) : ℚ) = M^2 := by
      rw [Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [hM]
    constructor
    · rw [hsum]
    · have expand : ∑ a : Fin 2 → A, ((OMA.S_mo_420885.SubsetProductTransfer.hits a : ℚ) - μ)^2 =
          ∑ a : Fin 2 → A, (OMA.S_mo_420885.SubsetProductTransfer.hits a : ℚ)^2 -
            2 * μ * ∑ a : Fin 2 → A, (OMA.S_mo_420885.SubsetProductTransfer.hits a : ℚ) +
            (Fintype.card (Fin 2 → A) : ℚ) * μ^2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [expand, hsq, hsum, hc2]
      simp only [μ]
      field_simp
      ring
  · exact P420885.part6 n
  · exact P420885.part7 n
  · intro u v h
    exact P420885.part8 k u v h
