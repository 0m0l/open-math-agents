import OMAStatements.S_mo_243472
import Mathlib

/-!
The statement is false. Take n = m = 1, A = 0, P = 1, U = V = 1, D = 0. Near t = 0 an SVD of
the 1 x 1 matrix (t) has u^2 = 1, v^2 = 1, d ≥ 0 and t = u d v, so d^2 = t^2 and d = |t|.
Then the entry function of d would have a derivative at 0, but |t| is not differentiable at 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243472.main) := by
  intro H
  have hS : OMA.S_mo_243472.IsSVD (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 :=
    ⟨by simp, by simp, fun _ _ _ => rfl, fun _ _ => le_refl _, by simp⟩
  obtain ⟨u, d, v, -, -, -, hev, -, hd, -⟩ := H 1 1 0 1 1 0 1 hS
  obtain ⟨a, b, ha, -⟩ := hd 0 0
  have heq : (abs : ℝ → ℝ) =ᶠ[nhds 0] (fun t => d t 0 0) := by
    filter_upwards [hev] with t ht
    obtain ⟨hu, hv, -, hnn, hA⟩ := ht
    have hu' := congrFun (congrFun hu 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.one_apply_eq] at hu'
    have hv' := congrFun (congrFun hv 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.one_apply_eq] at hv'
    have hA' := congrFun (congrFun hA 0) 0
    rw [Matrix.add_apply, Matrix.zero_apply, zero_add, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.transpose_apply] at hA'
    have hsq : d t 0 0 ^ 2 = t ^ 2 := by
      linear_combination (-(d t 0 0 ^ 2 * v t 0 0 ^ 2)) * hu' - d t 0 0 ^ 2 * hv'
        - (t + u t 0 0 * d t 0 0 * v t 0 0) * hA'
    rw [← Real.sqrt_sq (hnn 0 0), hsq, Real.sqrt_sq_eq_abs]
  exact not_differentiableAt_abs_zero (ha.congr_of_eventuallyEq heq).differentiableAt
