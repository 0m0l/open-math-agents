import OMAStatements.S_mo_259813
import Mathlib

/-!
Write `M = Uᴴ A U`, where `U` is the eigenvector unitary of `B`. `M` is positive definite, so its
diagonal entries are positive, and `tr M = tr A > 0`; this gives the first two parts. With the
spectral theorem `B = U D Uᴴ`, `tr (A B) = tr (M D) = Σ M i i λ i`, which is the third part. For the
last part take `B' = c • 1` with `c = tr (A B) / tr A = Σ w i λ i > 0`.
-/

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB U w
  have hM : conjStarAlgAut ℝ _ (star U) A = star (U : Matrix n n ℝ) * A * U := by simp
  have hMpd : (star (U : Matrix n n ℝ) * A * U).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff Unitary.isUnit_coe).2 hA
  have htrA : 0 < A.trace := hA.trace_pos
  have htrM : (star (U : Matrix n n ℝ) * A * U).trace = A.trace := by
    rw [trace_mul_cycle, ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul]
  have hw : ∀ i, w i = (star (U : Matrix n n ℝ) * A * U) i i / A.trace := fun i => by
    show (conjStarAlgAut ℝ _ (star U) A) i i / A.trace = _
    rw [hM]
  have hB' : B = (U : Matrix n n ℝ) * diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) *
      star (U : Matrix n n ℝ) := hB.isHermitian.spectral_theorem
  have e : (A * B).trace = (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ) *
      diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues)).trace := by
    conv_lhs => rw [hB']
    simp only [mul_assoc]
    rw [trace_mul_comm (star (U : Matrix n n ℝ))]
    simp only [mul_assoc]
  have hspec : (A * B).trace =
      ∑ i, (star (U : Matrix n n ℝ) * A * U) i i * hB.isHermitian.eigenvalues i := by
    rw [e]
    simp [trace, mul_diagonal]
  have hpos : ∀ i, 0 < w i := fun i => by
    rw [hw]
    exact div_pos hMpd.diag_pos htrA
  have h3 : (A * B).trace / A.trace = ∑ i, w i * hB.isHermitian.eigenvalues i := by
    rw [hspec, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw]
    ring
  have hc : 0 < (A * B).trace / A.trace := by
    rw [h3]
    exact Finset.sum_pos (fun i _ => mul_pos (hpos i) (hB.eigenvalues_pos i)) Finset.univ_nonempty
  refine ⟨hpos, ?_, h3, ⟨((A * B).trace / A.trace) • (1 : Matrix n n ℝ), PosDef.one.smul hc, ?_, ?_⟩⟩
  · simp only [hw]
    rw [← Finset.sum_div]
    exact (div_eq_one_iff_eq htrA.ne').2 htrM
  · rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · rw [mul_smul_comm, mul_one, trace_smul, smul_eq_mul, div_mul_cancel₀ _ htrA.ne']
