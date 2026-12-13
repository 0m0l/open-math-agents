import OMAStatements.S_mo_325685

open OMA.S_mo_325685 Matrix

-- Since A is a unit, the residual A (x^2 + b x + d) vanishes iff each scalar quadratic does;
-- one simp call folds the residual and cancels A, then nlinarith handles each coordinate.
theorem OMA.solution : type_of% @OMA.S_mo_325685.main := by
  refine ⟨fun n hn => ⟨1, 1, 1, isUnit_one, isUnit_one, fun ⟨x, hx⟩ => ?_⟩, fun n A b d hA => ?_⟩
  · simp [quadraticResidual, funext_iff] at hx
    nlinarith [hx ⟨0, hn⟩]
  simp [quadraticResidual, ← mulVec_mulVec, ← mulVec_add, (mulVec_injective_iff_isUnit.2 hA).eq_iff' A.mulVec_zero, funext_iff, mulVec_diagonal, -sub_nonneg]
  exact ⟨fun ⟨x, hx⟩ i => by nlinarith [hx i, sq_nonneg (2 * x i + b i)], fun hd => ⟨fun i => (√(b i ^ 2 - 4 * d i) - b i) / 2, fun i => by nlinarith [Real.sq_sqrt (hd i)]⟩⟩
