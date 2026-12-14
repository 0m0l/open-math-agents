import OMAStatements.S_mo_79332
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  apply tendsto_tsum_of_dominated_convergence hx
  · intro k
    have hc : Continuous (fun h : ℝ => (Real.sinc ((k:ℝ) * h) : ℂ) * x k) := by
      have := Real.continuous_sinc
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [Real.sinc_zero] using this
  · filter_upwards with h k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.sinc ((k:ℝ) * h)| * ‖x k‖ ≤ 1 * ‖x k‖ := by
          gcongr; exact Real.abs_sinc_le_one _
      _ = ‖x k‖ := one_mul _
