import OMAStatements.S_mo_79332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  apply tendsto_tsum_of_dominated_convergence hx
  · intro k
    have hc : Continuous (fun h : ℝ => ((Real.sinc ((k : ℝ) * h) : ℂ) * x k)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [Real.sinc_zero] using this
  · refine Filter.Eventually.of_forall (fun h k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _)
