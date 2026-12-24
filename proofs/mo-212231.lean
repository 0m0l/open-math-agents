import OMAStatements.S_mo_212231

open OMA.S_mo_212231

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_212231.main := by
  intro Ω m P _ F B hB hcont hzero a ha ha1 μ ν hμ hν
  set τ : ℝ → ℝ := fun t => a⁻¹ * t + (1 - a⁻¹) with hτ
  have hτmono : Monotone τ := by
    intro s t hst
    simp only [hτ]
    have : 0 < a⁻¹ := inv_pos.mpr ha
    nlinarith
  have hτ1 : τ 1 = 1 := by simp only [hτ]; ring
  have hd : 1 - a⁻¹ ≤ 0 := by
    have : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.mpr ha1
    linarith
  have hτ0 : τ 0 = 1 - a⁻¹ := by simp only [hτ]; ring
  let G : Filtration ℝ m :=
    { seq := fun t => F (τ t)
      mono' := fun s t hst => F.mono (hτmono hst)
      le' := fun t => F.le (τ t) }
  refine ⟨G, fun t w => B (τ t) w, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t => hB.1 (τ t), fun i j hij => ?_⟩
    exact hB.2 (τ i) (τ j) (hτmono hij)
  · filter_upwards [hcont] with w hw
    exact hw.comp (by simp only [hτ]; fun_prop)
  · intro w
    exact hzero _ (by rw [hτ0]; exact hd) w
  · have : (fun w => B (τ 1) w) = B 1 := by rw [hτ1]
    simpa [this] using hμ
  · refine hν.congr ?_
    filter_upwards [hcont] with w hw
    have hne : a⁻¹ ≠ 0 := inv_ne_zero ha.ne'
    have h1 : (∫ t in (0:ℝ)..1, B (τ t) w)
        = a⁻¹⁻¹ • ∫ x in a⁻¹ * 0 + (1 - a⁻¹)..a⁻¹ * 1 + (1 - a⁻¹), B x w := by
      simp only [hτ]
      exact intervalIntegral.integral_comp_mul_add (fun x => B x w) hne (1 - a⁻¹)
    have hb0 : a⁻¹ * 0 + (1 - a⁻¹) = 1 - a⁻¹ := by ring
    have hb1 : a⁻¹ * 1 + (1 - a⁻¹) = 1 := by ring
    rw [hb0, hb1, inv_inv, smul_eq_mul] at h1
    rw [h1]
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun x => B x w) volume u v :=
      fun u v => hw.intervalIntegrable u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (1 - a⁻¹) 0) (hint 0 1)]
    have hz : (∫ x in (1 - a⁻¹)..0, B x w) = 0 := by
      have : (∫ x in (1 - a⁻¹)..0, B x w) = ∫ x in (1 - a⁻¹)..0, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hd] at hx
        exact hzero x hx.2 w
      rw [this]; simp
    rw [hz, zero_add]
