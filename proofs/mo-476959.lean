import OMAStatements.S_mo_476959
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_476959.main := by
  intro n k x v a X residual hv hev
  have hr : ∀ j, residual j = (X.transpose.mulVec v) j := by
    intro j
    simp only [residual, X, Matrix.mulVec, dotProduct]; rfl
  have hkey : dotProduct v ((X * X.transpose).mulVec v) =
      dotProduct (X.transpose.mulVec v) (X.transpose.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hsum : a = ∑ j, (residual j) ^ 2 := by
    rw [hev, dotProduct_smul, smul_eq_mul] at hkey
    have : dotProduct v v = 1 := by
      rw [← hv]; simp [dotProduct, sq]
    rw [this, mul_one] at hkey
    rw [hkey]; simp [dotProduct, hr, sq]
  refine ⟨hsum, ?_, ?_⟩
  · intro j
    rw [hsum]
    exact Finset.single_le_sum (f := fun j => (residual j) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  · rw [hsum, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    simp
