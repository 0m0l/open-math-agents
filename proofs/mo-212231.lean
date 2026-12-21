import OMAStatements.S_mo_212231

open OMA.S_mo_212231
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_212231.main := by
  intro Ω m P _ F B hB hcont hzero a ha ha_one μ ν hμ hν
  let c : ℝ := 1 - a
  let τ : ℝ → ℝ := fun t => (t - c) / a
  have hc : 0 ≤ c := by
    dsimp [c]
    linarith
  have hτmono : Monotone τ := by
    intro s t hst
    change (s - c) / a ≤ (t - c) / a
    exact div_le_div_of_nonneg_right (sub_le_sub_right hst c) ha.le
  have hτnonpos : ∀ {t : ℝ}, t ≤ c → τ t ≤ 0 := by
    intro t ht
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) ha.le
  have hτ_one : τ 1 = 1 := by
    change (1 - c) / a = 1
    have hac : 1 - c = a := by
      dsimp [c]
      ring
    rw [hac, div_self ha.ne']
  have hτcont : Continuous τ := by
    exact (continuous_id.sub continuous_const).div_const a
  let G : Filtration ℝ m :=
    ⟨fun t => F (τ t), fun _ _ hst => F.mono (hτmono hst), fun t => F.le (τ t)⟩
  let X : ℝ → Ω → ℝ := fun t w => B (τ t) w
  have hXmart : Martingale X G P := by
    refine ⟨?_, ?_⟩
    · intro t
      exact hB.1 (τ t)
    · intro s t hst
      exact hB.2 (τ s) (τ t) (hτmono hst)
  have hXcont : ∀ᵐ w ∂P, Continuous (fun t => X t w) := by
    filter_upwards [hcont] with w hw
    simpa only [X, Function.comp_def] using hw.comp hτcont
  have hX0 : ∀ w, X 0 w = 0 := by
    intro w
    change B (τ 0) w = 0
    exact hzero _ (hτnonpos (t := 0) (by dsimp [c]; linarith)) w
  have hX1 : X 1 = B 1 := by
    funext w
    change B (τ 1) w = B 1 w
    rw [hτ_one]
  have hintegral : ∀ᵐ w ∂P,
      (∫ t in (0 : ℝ)..1, X t w) = a * ∫ t in (0 : ℝ)..1, B t w := by
    filter_upwards [hcont] with w hw
    have hfirst : (∫ t in (0 : ℝ)..c, B (τ t) w) = 0 := by
      have hcongr : (∫ t in (0 : ℝ)..c, B (τ t) w) =
          ∫ _t in (0 : ℝ)..c, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hc] at ht
        exact hzero _ (hτnonpos ht.2) w
      simpa using hcongr
    have hcut : (∫ t in (0 : ℝ)..1, B (τ t) w) =
        ∫ t in c..1, B (τ t) w := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := c) (c := (1 : ℝ))
        (f := fun t => B (τ t) w)
        (hab := (hw.comp hτcont).intervalIntegrable 0 c)
        (hbc := (hw.comp hτcont).intervalIntegrable c 1), hfirst, zero_add]
    have htrans : (∫ t in c..1, B (τ t) w) =
        ∫ t in (0 : ℝ)..a, B (t / a) w := by
      have h := intervalIntegral.integral_comp_sub_right
        (a := c) (b := (1 : ℝ)) (d := c) (f := fun t => B (t / a) w)
      simpa [τ, c] using h
    have hscale : (∫ t in (0 : ℝ)..a, B (t / a) w) =
        a * ∫ t in (0 : ℝ)..1, B t w := by
      have h := intervalIntegral.integral_comp_mul_left
        (a := (0 : ℝ)) (b := a) (c := a⁻¹) (f := fun t => B t w)
        (inv_ne_zero ha.ne')
      simpa [div_eq_inv_mul, ha.ne'] using h
    change (∫ t in (0 : ℝ)..1, B (τ t) w) = a * ∫ t in (0 : ℝ)..1, B t w
    exact hcut.trans (htrans.trans hscale)
  refine ⟨G, X, hXmart, hXcont, hX0, ?_, ?_⟩
  · rw [hX1]
    exact hμ
  · have hfun : (fun w => ∫ t in (0 : ℝ)..1, X t w) =ᵐ[P]
        (fun w => a * ∫ t in (0 : ℝ)..1, B t w) := hintegral
    exact ⟨hν.1.congr hfun.symm, (Measure.map_congr hfun).trans hν.2⟩
