import OMAStatements.S_mo_366831
import Mathlib

private lemma charpoly_fin_two {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.trace_fin_two, Matrix.det_fin_two, map_add, map_sub, map_mul]
  ring

private lemma two_det_eq_traces {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    2 * A.det = A.trace ^ 2 - (A ^ 2).trace := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two, show A ^ 2 = A * A by rw [pow_two]]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_366831.main := by
  refine ⟨?_, ?_, fun _ _ A ↦ charpoly_fin_two A, ?_⟩
  · intro K _ h2 A B
    refine ⟨two_det_eq_traces A, fun htr htr2 ↦ ?_⟩
    have hdet : A.det = B.det := by
      have ha := two_det_eq_traces A
      have hb := two_det_eq_traces B
      rw [htr, htr2] at ha
      exact mul_left_cancel₀ h2 (ha.trans hb.symm)
    rw [charpoly_fin_two A, charpoly_fin_two B, htr, hdet]
  · intro K _ A
    rw [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.trace_fin_three, Matrix.trace_fin_three]
    rw [show A ^ 3 = A * A * A by rw [pow_succ, pow_two], show A ^ 2 = A * A by rw [pow_two]]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · intro K _ n k g A
    have hconj : ((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) ^ k =
        (g : Matrix (Fin n) (Fin n) K) * (A ^ k) * (↑g⁻¹ : Matrix (Fin n) (Fin n) K) := by
      induction k with
      | zero =>
        simp only [pow_zero, Matrix.mul_one]
        have h1 : (g : Matrix (Fin n) (Fin n) K) * (↑g⁻¹ : Matrix (Fin n) (Fin n) K) = 1 := congrArg Units.val (mul_inv_cancel g)
        exact h1.symm
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        calc (g : Matrix (Fin n) (Fin n) K) * A ^ m * ↑g⁻¹ * ((g : Matrix (Fin n) (Fin n) K) * A * ↑g⁻¹)
            = (g : Matrix (Fin n) (Fin n) K) * A ^ m * ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) * g) * A * ↑g⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = (g : Matrix (Fin n) (Fin n) K) * (A ^ m * A) * ↑g⁻¹ := by
                rw [show (↑g⁻¹ : Matrix (Fin n) (Fin n) K) * g = 1 from by
                  simpa using congrArg Units.val (inv_mul_cancel g), Matrix.mul_one]
                simp only [Matrix.mul_assoc]
    rw [hconj, Matrix.trace_mul_cycle,
      show (↑g⁻¹ : Matrix (Fin n) (Fin n) K) * g = 1 from by
        simpa using congrArg Units.val (inv_mul_cancel g),
      Matrix.one_mul]
