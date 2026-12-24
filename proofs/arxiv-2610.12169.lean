import OMAStatements.S_arxiv_2610_12169
import Mathlib

/-!
With `C = V⁻¹ B U⁻¹` one has `diag(factors) * C = U (A B) U⁻¹ = d • 1`. The entry `(0, 0)` reads
`factors 0 * C 0 0 = d`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12169.main := by
  intro r A B U V factors d _ _ _ hUAV hAB
  have h : Matrix.diagonal factors * (V⁻¹.val * B * U⁻¹.val)
      = Matrix.diagonal (fun _ => d) := by
    rw [← hUAV]
    calc U.val * A * V.val * (V⁻¹.val * B * U⁻¹.val)
        = U.val * (A * (V.val * V⁻¹.val) * B) * U⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = U.val * (A * B) * U⁻¹.val := by rw [Units.mul_inv, Matrix.mul_one]
      _ = Matrix.diagonal (fun _ => d) := by
          rw [hAB, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul, Units.mul_inv]
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.diagonal_mul, Matrix.diagonal_apply_eq] at h00
  exact Dvd.intro _ h00
