import OMAStatements.S_mo_492260
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_492260 MeasureTheory Filter

private lemma gronwall_zero (T C : ℝ) (u : ℝ → ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ u t)
    (hgron : ∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ C * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t = 0 := by
  let I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, u s
  let F : ℝ → ℝ := fun t => Real.exp (-C * t) * I t
  have hI_int : ∀ t ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable u volume 0 t := by
    intro t ht
    refine (hcont.mono ?_).intervalIntegrable (μ := volume)
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc_right ht.2
  have hI_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt I (u t) t := by
    intro t ht
    have hmem : t ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self ht
    have hcont_at : ContinuousAt u t := hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsm : StronglyMeasurableAtFilter u (nhds t) volume :=
      (hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right (hI_int t hmem) hsm hcont_at
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt F (Real.exp (-C * t) * (u t - C * I t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => -C * x) (-C) t := by
      simpa using (hasDerivAt_id t).const_mul (-C)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-C * x)) (Real.exp (-C * t) * (-C)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-C * t)).comp t h1
    have h3 := h2.mul (hI_deriv t ht)
    refine h3.congr_deriv ?_
    ring
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    have hu_int : IntervalIntegrable u volume 0 T := hI_int T ⟨hT, le_rfl⟩
    have hcont_uIcc := intervalIntegral.continuousOn_primitive_interval' hu_int
      (by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
    rwa [Set.uIcc_of_le hT] at hcont_uIcc
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hI_cont
  intro t ht
  have hF0 : F 0 = 0 := by simp [F, I]
  have hF_le : F t ≤ 0 := by
    by_cases ht0 : t = 0
    · subst ht0; rw [hF0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
        (fun x => Real.exp (-C * x) * (u x - C * I x)) ht_pos
        (hF_cont.mono (Set.Icc_subset_Icc_right ht.2))
        (fun x hx => hF_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
      have hcmem : c ∈ Set.Icc (0 : ℝ) T := ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) ht.2⟩
      have hder_nonpos : Real.exp (-C * c) * (u c - C * I c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr (hgron c hcmem))
      rw [hF0, sub_zero, sub_zero, eq_div_iff (ne_of_gt ht_pos)] at hslope
      rw [← hslope]
      exact mul_nonpos_of_nonpos_of_nonneg hder_nonpos (le_of_lt ht_pos)
  have hI_nonneg : 0 ≤ I t :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs => hnn s ⟨hs.1, le_trans hs.2 ht.2⟩)
  have hI_le : I t ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have : 0 < F t := mul_pos (Real.exp_pos _) hpos
    linarith
  have hI_eq : I t = 0 := le_antisymm hI_le hI_nonneg
  have hu_le : u t ≤ 0 := by
    have := hgron t ht
    rw [show ∫ s in (0 : ℝ)..t, u s = I t from rfl, hI_eq, mul_zero] at this
    exact this
  exact le_antisymm hu_le (hnn t ht)

theorem OMA.solution : type_of% @OMA.S_mo_492260.main := by
  refine ⟨gronwall_zero, ?_, ?_⟩
  · intro E X Y τ hτ hstop t ht
    have hev : ∀ᶠ R in atTop, t ≤ τ R := hτ.eventually_ge_atTop t
    obtain ⟨R, hR⟩ := hev.exists
    have h := hstop R t ht
    rwa [min_eq_left hR] at h
  · intro Ω E _ _ μ T L X Y τ hT hL hcont hgron R t ht
    refine gronwall_zero T (L R)
      (fun s => ∫ ω, dist (X ω (min s (τ R ω))) (Y ω (min s (τ R ω))) ^ 2 ∂μ)
      hT (hL R) (hcont R) ?_ (hgron R) t ht
    intro s _
    exact integral_nonneg (fun ω => sq_nonneg _)
