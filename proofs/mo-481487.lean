import OMAStatements.S_mo_481487
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481487.main := by
  intro ε hε
  have hε0 : ε ≠ 0 := hε.ne'
  have hpt : ∀ u : ℝ, 1 / Real.sqrt (u ^ 2 + 1) =
      ε * (1 / ‖(-ε : ℂ) + (((ε * u : ℝ)) : ℂ) * Complex.I‖) := by
    intro u
    have e : (-ε : ℂ) = ((-ε : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.norm_add_mul_I]
    have e2 : (-ε) ^ 2 + (ε * u) ^ 2 = ε ^ 2 * (u ^ 2 + 1) := by ring
    rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
    have : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
    field_simp
  have part1 : (∫ t in (-1 : ℝ)..1, 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖) =
      (∫ u in (-1 / ε)..(1 / ε), 1 / Real.sqrt (u ^ 2 + 1)) := by
    have e1 : ε * (-1 / ε) = -1 := by field_simp
    have e2 : ε * (1 / ε) = 1 := by field_simp
    have h := intervalIntegral.smul_integral_comp_mul_left
      (fun t : ℝ => 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖) (a := -1 / ε) (b := 1 / ε) ε
    rw [e1, e2, smul_eq_mul, ← intervalIntegral.integral_const_mul] at h
    rw [← h]
    exact intervalIntegral.integral_congr (fun u _ => (hpt u).symm)
  have hcont : Continuous (fun x : ℝ => (Real.sqrt (1 + x ^ 2))⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  have part2 : (∫ u in (-1 / ε)..(1 / ε), 1 / Real.sqrt (u ^ 2 + 1)) =
      2 * Real.log (Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε) := by
    have e : (∫ u in (-1 / ε)..(1 / ε), 1 / Real.sqrt (u ^ 2 + 1)) =
        ∫ u in (-1 / ε)..(1 / ε), (Real.sqrt (1 + u ^ 2))⁻¹ := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [one_div, add_comm]
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_arsinh x)
      (hcont.intervalIntegrable _ _)]
    rw [neg_div, Real.arsinh_neg]
    simp only [Real.arsinh]
    rw [div_pow, one_pow, add_comm (1 / ε)]
    ring
  refine ⟨part1, part2, ?_⟩
  have h1 : 1 / ε < Real.sqrt (1 + 1 / ε ^ 2) := by
    rw [Real.lt_sqrt (by positivity), div_pow, one_pow]; linarith
  have h2 : 2 / ε < Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε := by
    have : 2 / ε = 1 / ε + 1 / ε := by ring
    linarith
  have := Real.log_lt_log (by positivity) h2
  linarith
