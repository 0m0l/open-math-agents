import OMAStatements.S_mo_122273
open OMA.S_mo_122273
open MeasureTheory
namespace OMAAux_S_mo_122273
open MeasureTheory
theorem main_aux : ∀ P₁ P₂ : ℝ × ℝ,
    ∫ x in triangle P₁ P₂, (x.1 ^ 2 + x.2 ^ 2) =
      |P₁.1 * P₂.2 - P₁.2 * P₂.1| / 12 *
        ((P₁.1 ^ 2 + P₁.2 ^ 2) + (P₁.1 * P₂.1 + P₁.2 * P₂.2) + (P₂.1 ^ 2 + P₂.2 ^ 2))  := by
  intro P1 P2
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight P1 + (LinearMap.snd ℝ ℝ ℝ).smulRight P2
  let L' : ℝ × ℝ →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap L
  have hL : ∀ u, L' u = u.1 • P1 + u.2 • P2 := fun u => rfl
  set D := P1.1 * P2.2 - P1.2 * P2.1 with hD
  have hdet : LinearMap.det L = D := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, hD]
    ring
  have hdet' : L'.det = D := by
    show LinearMap.det (L' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = D
    rw [← hdet]
    rfl
  let T : Set (ℝ × ℝ) := {u | 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1 + u.2 ≤ 1}
  have himg : triangle P1 P2 = L' '' T := by
    ext x
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨(s, t), ⟨hs, ht, hst⟩, rfl⟩
    · rintro ⟨u, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨u.1, u.2, h1, h2, h3, rfl⟩
  have Tclosed : IsClosed T := by
    refine (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have Tcomp : IsCompact T := by
    refine ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset Tclosed ?_
    rintro u ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  have Tm : MeasurableSet T := Tclosed.measurableSet
  by_cases h0 : D = 0
  · have : volume (triangle P1 P2) = 0 := by
      have z : LinearMap.det (L' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0 := by
        rw [← h0]
        exact hdet'
      rw [himg, Measure.addHaar_image_continuousLinearMap, z]
      simp
    rw [setIntegral_measure_zero _ this, h0]
    simp
  have inj : Function.Injective L' := by
    have : LinearMap.ker L = ⊥ := by
      by_contra hk
      exact h0 (hdet ▸ LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
    exact LinearMap.ker_eq_bot.mp this
  rw [himg, integral_image_eq_integral_abs_det_fderiv_smul volume Tm
    (f' := fun _ => L') (fun x _ => L'.hasFDerivAt.hasFDerivWithinAt) inj.injOn]
  rw [hdet']
  simp only [smul_eq_mul]
  rw [integral_const_mul]
  set a := P1.1^2 + P1.2^2 with ha
  set b := 2 * (P1.1 * P2.1 + P1.2 * P2.2) with hb
  set c := P2.1^2 + P2.2^2 with hc
  let h : ℝ × ℝ → ℝ := fun u => a * u.1^2 + b * u.1 * u.2 + c * u.2^2
  have e : (fun u => (L' u).1 ^ 2 + (L' u).2 ^ 2) = h := by
    funext u
    simp only [h, hL, ha, hb, hc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  have hcont : Continuous h := by
    simp only [h]
    fun_prop
  have hint : Integrable (T.indicator h) (volume.prod volume) := by
    rw [integrable_indicator_iff Tm, ← Measure.volume_eq_prod]
    exact hcont.continuousOn.integrableOn_compact Tcomp
  have key : ∀ c0 c1 c2 c3 u : ℝ, ∫ x in (0:ℝ)..u, (c0 + c1 * x + c2 * x^2 + c3 * x^3)
      = c0 * u + c1 * u^2/2 + c2 * u^3/3 + c3 * u^4/4 := by
    intro c0 c1 c2 c3 u
    have hd : ∀ x : ℝ, HasDerivAt (fun x => c0 * x + c1 * x^2/2 + c2 * x^3/3 + c3 * x^4/4)
        (c0 + c1 * x + c2 * x^2 + c3 * x^3) x := by
      intro x
      have h1 := (hasDerivAt_id x).const_mul c0
      have h2 := (((hasDerivAt_pow 2 x).const_mul c1).div_const 2)
      have h3 := (((hasDerivAt_pow 3 x).const_mul c2).div_const 3)
      have h4 := (((hasDerivAt_pow 4 x).const_mul c3).div_const 4)
      refine (((h1.add h2).add h3).add h4).congr_deriv ?_
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have inner : ∀ s : ℝ, ∫ t, T.indicator h (s, t) =
      (Set.Icc (0:ℝ) 1).indicator (fun s => a * s^2 * (1-s) + b * s * (1-s)^2/2 + c * (1-s)^3/3) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have : (fun t => T.indicator h (s, t)) = (Set.Icc (0:ℝ) (1-s)).indicator (fun t => h (s,t)) := by
        funext t
        by_cases ht : t ∈ Set.Icc (0:ℝ) (1-s)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem]
          exact ⟨hs.1, ht.1, by show s + t ≤ 1; linarith [ht.2]⟩
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
          rintro ⟨_, h2, h3⟩
          change s + t ≤ 1 at h3
          exact ht ⟨h2, by linarith⟩
      have le : (0:ℝ) ≤ 1 - s := by linarith [hs.2]
      rw [this, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le le]
      have p : (fun t => h (s,t)) = fun t => a * s^2 + (b * s) * t + c * t^2 + 0 * t^3 := by
        funext t
        simp only [h]
        ring
      rw [p, key]
      ring
    · rw [Set.indicator_of_notMem hs]
      have : (fun t => T.indicator h (s, t)) = fun _ => 0 := by
        funext t
        rw [Set.indicator_of_notMem]
        rintro ⟨h1, h2, h3⟩
        change 0 ≤ s at h1
        change 0 ≤ t at h2
        change s + t ≤ 1 at h3
        exact hs ⟨h1, by linarith⟩
      rw [this, integral_zero]
  have total : ∫ u in T, h u = (a + b/2 + c)/12 := by
    rw [← integral_indicator Tm, Measure.volume_eq_prod, integral_prod _ hint]
    simp only [inner]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have : (fun s : ℝ => a * s^2 * (1-s) + b * s * (1-s)^2/2 + c * (1-s)^3/3) =
        fun s => c/3 + (b/2 - c) * s + (a - b + c) * s^2 + (-a + b/2 - c/3) * s^3 := by
      funext s; ring
    rw [this, key]
    ring
  rw [total, hb]
  ring
end OMAAux_S_mo_122273

theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by exact @OMAAux_S_mo_122273.main_aux
