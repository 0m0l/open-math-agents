import OMAStatements.S_mo_354519

/-!
Choose the negative term of the Weyl factor exactly at roots in S.
A pair of a subset and a weight occurrence contributes only when its
shifted weight is the target. Its sign records the parity of S.
-/

-- Credit: @fallen-blossom

namespace BlockCharacters

open OMA.S_mo_354519 AddMonoidAlgebra
open scoped Classical

private theorem sign (n : ℕ) :
    (-1 : ℤ)^n = (if n % 2 = 0 then 1 else 0) - (if n % 2 = 1 then 1 else 0) := by
  have h := Nat.mod_add_div n 2
  calc
    (-1 : ℤ)^n = (-1 : ℤ)^(n % 2 + 2 * (n / 2)) := by rw [h]
    _ = _ := by
      rw [pow_add, pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow, mul_one]
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> simp [e]

private theorem product (S : Finset Target) :
    (∏ a ∈ S, single (-a) (-1 : ℤ)) = single (-(∑ a ∈ S, a)) ((-1 : ℤ)^S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, neg_zero, Finset.card_empty, pow_zero]
    exact AddMonoidAlgebra.one_def
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih,
      single_mul_single, pow_succ', neg_add]

private theorem denominator (R : Finset Target) :
    (∏ a ∈ R, (1 - single (-a) (1 : ℤ))) =
      ∑ S ∈ R.powerset, single (-(∑ a ∈ S, a)) ((-1 : ℤ)^S.card) := by
  simp only [sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
  rw [Finset.prod_one_add (f := fun a => single (-a) (-1 : ℤ))]
  exact Finset.sum_congr rfl (fun S _ => product S)

private theorem term (S : Finset Target) (x v : Target) :
    (single (-(∑ a ∈ S, a)) ((-1 : ℤ)^S.card) * single x 1).coeff v =
      (if S.card % 2 = 0 ∧ x - ∑ a ∈ S, a = v then 1 else 0) -
      (if S.card % 2 = 1 ∧ x - ∑ a ∈ S, a = v then 1 else 0) := by
  rw [single_mul_single, mul_one, coeff_single, Finsupp.single_apply, add_comm, ← sub_eq_add_neg]
  by_cases h : x - ∑ a ∈ S, a = v
  · simp only [h, if_true, and_true]
    exact sign _
  · simp [h]

end BlockCharacters

open OMA.S_mo_354519 AddMonoidAlgebra
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_354519.main := by
  intro g n m ι _ w v
  unfold multiplicity choices
  dsimp only
  rw [BlockCharacters.denominator, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', coeff_sum, Finsupp.finsetSum_apply,
    ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact BlockCharacters.term p.1 (restrictWeight g n m (w p.2)) v
