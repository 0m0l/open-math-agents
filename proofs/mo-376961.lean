import OMAStatements.S_mo_376961
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

theorem OMA.solution : type_of% @OMA.S_mo_376961.main := by
  intro α σ μ hα hσ hμ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp
  · intro t
    simp [Real.zero_rpow (ne_of_gt hα)]
  · intro t u
    simp [mul_neg, abs_neg]
  · intro t₁ t₂ u
    rw [← Real.exp_add]
    congr 1
    ring
  · intro u
    have hαμ : 0 < α * μ := mul_pos hα hμ
    have hfun : (fun s : ℝ => |Real.exp (-μ * s) * σ * u| ^ α) =
        (fun s : ℝ => Real.exp (-(α * μ) * s) * |σ * u| ^ α) := by
      funext s
      rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (le_of_lt (Real.exp_pos _)) (abs_nonneg _), ← Real.exp_mul]
      congr 2
      ring
    rw [hfun, MeasureTheory.integral_mul_const]
    have hint : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * μ) * s) = (α * μ)⁻¹ := by
      have h1 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
        (g := fun s : ℝ => -(α * μ)⁻¹ * Real.exp (-(α * μ) * s))
        (g' := fun s : ℝ => Real.exp (-(α * μ) * s))
        (a := (0 : ℝ)) (l := (0 : ℝ))
        (by
          intro s _
          have hd1 : HasDerivAt (fun x : ℝ => -(α * μ) * x) (-(α * μ)) s := by
            simpa using (hasDerivAt_id s).const_mul (-(α * μ))
          have hd2 := (hd1.exp).const_mul (-(α * μ)⁻¹)
          refine hd2.congr_deriv ?_
          field_simp [ne_of_gt hαμ])
        (fun s _ => le_of_lt (Real.exp_pos _))
        (by
          have ht : Filter.Tendsto (fun s : ℝ => -(α * μ) * s) Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hαμ) Filter.tendsto_id
          have hexp : Filter.Tendsto (fun s : ℝ => Real.exp (-(α * μ) * s)) Filter.atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp ht
          simpa using hexp.const_mul (-(α * μ)⁻¹))
      simpa using h1
    rw [hint]
    ring
