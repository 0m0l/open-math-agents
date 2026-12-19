import OMAStatements.S_mo_413617

open OMA.S_mo_413617

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance : Fact (∀ r : ZMod 5, r ^ 2 ≠ (2 : ZMod 5) + 0 * r) := ⟨by decide⟩

local instance : Fintype (QuadraticAlgebra (ZMod 5) 2 0) :=
  Fintype.ofEquiv (ZMod 5 × ZMod 5) (QuadraticAlgebra.equivProd 2 0).symm

namespace OMA.P_mo_413617

abbrev F25 := QuadraticAlgebra (ZMod 5) 2 0

private lemma fieldSize : Fintype.card F25 = 25 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd 2 0), Fintype.card_prod, ZMod.card]

private lemma formWeight_nonneg (x : ℤ × ℤ × ℤ) : 0 ≤ formWeight x := by
  obtain ⟨a, b, c⟩ := x
  simp only [formWeight]
  split_ifs <;> norm_num

private lemma formWeight_le_hurwitz (m : ℕ) (x : ℤ × ℤ × ℤ)
    (hx : x ∈ reducedForms m) : formWeight x ≤ hurwitz m := by
  exact Finset.single_le_sum (s := reducedForms m) (f := formWeight) (a := x)
    (fun y _ => formWeight_nonneg y) hx

set_option maxRecDepth 10000 in
private lemma classNumberBound : 1 ≤ hurwitz 75 := by
  have hm : (1, 1, 19) ∈ reducedForms 75 := by
    norm_num [reducedForms]
  calc
    1 = formWeight (1, 1, 19) := by norm_num [formWeight]
    _ ≤ hurwitz 75 := formWeight_le_hurwitz 75 (1, 1, 19) hm

/-- A table of square-root counts in the quadratic field, indexed by its two coordinates. -/
private def rootCount (r : F25) : ℕ :=
  if r.re = 0 then
    if r.im = 0 then 1 else 0
  else if r.im = 0 ∨ r.im = r.re ∨ r.im = -r.re then 2 else 0

private lemma rootCount_eq :
    ∀ r : F25, (Finset.univ.filter fun y : F25 => y ^ 2 = r).card = rootCount r := by
  decide +kernel

private lemma pointCount_eq (a b : F25) :
    pointCount a b = 1 + ∑ x : F25, rootCount (x ^ 3 + a * x + b) := by
  rw [pointCount, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine congrArg (fun n : ℕ => 1 + n) ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  exact rootCount_eq (x ^ 3 + a * x + b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma countModels : equationCount F25 21 = 8 := by
  have heq : equationCount F25 21 =
      (Finset.univ.filter fun ab : F25 × F25 =>
        4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧
        1 + (∑ x : F25, rootCount (x ^ 3 + ab.1 * x + ab.2)) = 21).card := by
    unfold equationCount
    refine congrArg (fun s : Finset (F25 × F25) => s.card) ?_
    ext ab
    simp only [Finset.mem_filter, pointCount_eq]
  rw [heq]
  decide +kernel

end OMA.P_mo_413617

open OMA.P_mo_413617

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413617.main) := by
  intro h
  have ht : ((Fintype.card F25 : ℤ) + 1 - (21 : ℕ)) ^ 2 < 4 * Fintype.card F25 := by
    norm_num [fieldSize]
  have hc := h F25 (by decide) (by decide) 21 ht
  norm_num [fieldSize, countModels] at hc
  change (8 : ℚ) = 12 * hurwitz 75 at hc
  linarith [classNumberBound]
