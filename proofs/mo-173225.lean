import OMAStatements.S_mo_173225
import Mathlib

open MeasureTheory Set OMA.S_mo_173225

/-!
No maximizing thrust exists, already for zero drag (`k ≡ 0`, `g = 1`), as the statement's own
warning anticipates. For an admissible `f` with `F = ∫f` and `W = 1 - F`, the trajectory
satisfies `v' = f/W - 1` a.e. The FTC for absolutely continuous functions gives
`v t ≤ F/W - t`, hence `x t ≤ (F/W) t - t²/2 ≤ (F/W)²/2`, so every peak is finite.
The thrust `c e^{-t}` with `c/(1-c) = a` has the explicit smooth trajectory
`x(t) = a(t - 1 + e^{-t}) - t²/2`, and `x(a) ≥ a²/2 - a`. Taking `a = 2B + 4` beats any finite bound `B`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173225.main) := by
  intro hmain
  obtain ⟨f, hf, x, v, htr, hmax⟩ := hmain 1 (fun _ => 0) one_pos contDiffOn_const
  -- peak helpers
  have hpeak_le : ∀ (y : ℝ → ℝ) (B : ℝ), (∀ t ∈ Ici (0:ℝ), y t ≤ B) → peak y ≤ (B : WithTop ℝ) := by
    intro y B hB
    have hbdd : BddAbove (y '' Ici 0) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
    unfold peak
    split
    · exact WithTop.coe_le_coe.mpr (csSup_le ⟨y 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact hB t ht))
    · contradiction
  have hpeak_ge : ∀ (y : ℝ → ℝ) (t : ℝ), 0 ≤ t → ((y t : ℝ) : WithTop ℝ) ≤ peak y := by
    intro y t ht
    unfold peak
    split
    · rename_i hb _
      exact WithTop.coe_le_coe.mpr (le_csSup hb ⟨t, ht, rfl⟩)
    · exact le_top
  -- bound for the given profile
  set W := fuelWeight f with hWdef
  set F := ∫ t in Ici (0:ℝ), f t with hFdef
  have hWpos : 0 < W := hf.2.2
  have hF0 : 0 ≤ F := setIntegral_nonneg measurableSet_Ici (fun t _ => hf.1 t)
  obtain ⟨hx0, hv0, hac, hae⟩ := htr
  have hae' : ∀ᵐ s ∂volume, s ∈ Ici (0:ℝ) → deriv x s = v s ∧ deriv v s = f s / W - 1 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hae] with s hs h0
    obtain ⟨h1, h2⟩ := hs h0
    refine ⟨h1.deriv, ?_⟩
    rw [h2.deriv]
    simp [← hWdef]
  have hfi : ∀ t, IntervalIntegrable f volume 0 t → True := fun _ _ => trivial
  have hvb : ∀ t, 0 ≤ t → v t ≤ F / W - t := by
    intro t ht
    have h1 := (hac t ht).2.integral_deriv_eq_sub
    rw [hv0, sub_zero] at h1
    have hfint : IntervalIntegrable f volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hf.2.1.mono_set Icc_subset_Ici_self)
    have h2 : ∫ s in (0:ℝ)..t, deriv v s = ∫ s in (0:ℝ)..t, (f s / W - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae'] with s hs hst
      rw [Set.uIoc_of_le ht] at hst
      exact (hs (le_of_lt hst.1)).2
    rw [h2, intervalIntegral.integral_sub (hfint.div_const W) intervalIntegrable_const,
      intervalIntegral.integral_div, intervalIntegral.integral_const] at h1
    have h3 : ∫ s in (0:ℝ)..t, f s ≤ F := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_mono_set hf.2.1 (Filter.Eventually.of_forall fun s => hf.1 s)
        (Filter.Eventually.of_forall fun s hs => le_of_lt hs.1)
    have h4 : (∫ s in (0:ℝ)..t, f s) / W ≤ F / W := div_le_div_of_nonneg_right h3 hWpos.le
    simp only [smul_eq_mul, mul_one, sub_zero] at h1
    linarith
  set B := (F / W) ^ 2 / 2 with hBdef
  have hxb : ∀ t ∈ Ici (0:ℝ), x t ≤ B := by
    intro t ht
    have ht' : (0:ℝ) ≤ t := ht
    have h1 := (hac t ht').1.integral_deriv_eq_sub
    rw [hx0, sub_zero] at h1
    have hle : ∫ s in (0:ℝ)..t, deriv x s ≤ ∫ s in (0:ℝ)..t, (F / W - s) := by
      refine intervalIntegral.integral_mono_ae_restrict ht' (hac t ht').1.intervalIntegrable_deriv
        ((by fun_prop : Continuous fun s : ℝ => F / W - s).intervalIntegrable _ _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae'] with s hs1 hs2
      rw [(hs2 hs1.1).1]
      exact hvb s hs1.1
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id] at hle
    simp only [smul_eq_mul, sub_zero] at hle
    nlinarith [sq_nonneg (t - F / W)]
  have hpx : peak x ≤ (B : WithTop ℝ) := hpeak_le x B hxb
  -- a better profile
  have hB0 : 0 ≤ B := by positivity
  set a : ℝ := 2 * B + 4 with ha
  have ha0 : 0 < a := by linarith
  set c : ℝ := a / (1 + a) with hc
  have hc1 : c < 1 := by rw [hc, div_lt_one (by linarith)]; linarith
  have hc0 : 0 < c := by positivity
  have hca : c / (1 - c) = a := by
    rw [hc]
    have h1a : (1:ℝ) + a ≠ 0 := by linarith
    field_simp
    try simp
  let f' : ℝ → ℝ := fun t => c * Real.exp (-t)
  have hf'int : IntegrableOn f' (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr ((integrableOn_exp_neg_Ioi 0).const_mul c)
  have hF' : ∫ t in Ici (0:ℝ), f' t = c := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hW' : fuelWeight f' = 1 - c := by simp only [fuelWeight, hF']
  have hf'adm : AdmissibleThrust f' :=
    ⟨fun t => by positivity, hf'int, by rw [hW']; linarith⟩
  let x' : ℝ → ℝ := fun t => a * (t - 1 + Real.exp (-t)) - t ^ 2 / 2
  let v' : ℝ → ℝ := fun t => a * (1 - Real.exp (-t)) - t
  have hx'd : ∀ t, HasDerivAt x' (v' t) t := by
    intro t
    have h := ((((hasDerivAt_id' t).sub_const 1).add ((hasDerivAt_neg' t).exp)).const_mul a).sub
      ((hasDerivAt_pow 2 t).div_const 2)
    exact h.congr_deriv (by simp only [v']; rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
  have hv'd : ∀ t, HasDerivAt v' ((f' t - (v' t) ^ 2 * 0) / fuelWeight f' - 1) t := by
    intro t
    have h := (((hasDerivAt_neg' t).exp.const_sub 1).const_mul a).sub (hasDerivAt_id' t)
    refine h.congr_deriv ?_
    rw [hW']
    simp only [f', mul_zero, sub_zero]
    rw [← hca]
    have h1c : (1:ℝ) - c ≠ 0 := by linarith
    field_simp
    try ring
  have htr' : IsRocketTrajectory 1 (fun _ => 0) f' x' v' := by
    refine ⟨by simp [x'], by simp [v'], fun T _ => ⟨?_, ?_⟩, ?_⟩
    · exact ContDiffOn.absolutelyContinuousOnInterval (by simp only [x']; fun_prop)
    · exact ContDiffOn.absolutelyContinuousOnInterval (by simp only [v']; fun_prop)
    · exact Filter.Eventually.of_forall fun t => ⟨hx'd t, hv'd t⟩
  have hgt : B < x' a := by
    simp only [x']
    have he : 0 < Real.exp (-a) := Real.exp_pos _
    nlinarith
  have h1 := hmax f' hf'adm x' v' htr'
  have h2 := hpeak_ge x' a ha0.le
  have h3 : ((x' a : ℝ) : WithTop ℝ) ≤ (B : WithTop ℝ) := h2.trans (h1.trans hpx)
  exact absurd (WithTop.coe_le_coe.mp h3) (not_le.mpr hgt)
