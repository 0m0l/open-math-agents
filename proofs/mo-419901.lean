import OMAStatements.S_mo_419901
import Mathlib

/-!
# Proof of mo-419901: Negative second Lie derivative implies strict negativity off tangency

Uses `mfderiv_comp` on a neighborhood of `0` to show `g := rho ∘ γ` has derivative
`h := lie X rho ∘ γ` near `0`, and at `0` shows `h` has negative derivative
`lie X (lie X rho) (γ 0) < 0` with `h 0 = 0`. Hence `h < 0` on `(0, δ)` and `h > 0` on
`(-δ, 0)`, and the mean value theorem from `0` yields `g t < 0` on `(-δ, δ) \ {0}`.
-/

namespace OMA.P_mo_419901

open OMA.S_mo_419901 Filter
open scoped Manifold Topology

private lemma hasDerivAt_of_mdiffAt {f : ℝ → ℝ} {t : ℝ} (hf : MDiffAt f t) :
    HasDerivAt f (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) f t 1) t := by
  have hdiff : DifferentiableAt ℝ f t := mdifferentiableAt_iff_differentiableAt.mp hf
  have hmf : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) f t 1 = deriv f t := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hmf]
  exact hdiff.hasDerivAt

theorem main_proof : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Type) [TopologicalSpace P] [ChartedSpace E P] [IsManifold (𝓘(ℝ, E)) 1 P]
    (X : (p : P) → TangentSpace (𝓘(ℝ, E)) p) (rho : P → ℝ) (γ : ℝ → P),
    (∀ᶠ t in 𝓝 0, MDiffAt γ t ∧
      mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t 1 = X (γ t) ∧ MDiffAt rho (γ t)) →
    MDiffAt (lie X rho) (γ 0) →
    rho (γ 0) = 0 → lie X rho (γ 0) = 0 → lie X (lie X rho) (γ 0) < 0 →
    ∀ᶠ t in 𝓝[≠] 0, rho (γ t) < 0 := by
  intro E _ _ P _ _ _ X rho γ hev hmd0 hrho0 hlie0 hlie2
  let g : ℝ → ℝ := fun t => rho (γ t)
  let h : ℝ → ℝ := fun t => lie X rho (γ t)
  have h0_mem := hev.self_of_nhds
  have hg_ev : ∀ᶠ t in 𝓝 0, HasDerivAt g (h t) t := by
    filter_upwards [hev] with t ⟨hγt, hX, hρt⟩
    have hcomp : MDiffAt g t := hρt.comp t hγt
    have hhd := hasDerivAt_of_mdiffAt hcomp
    have hmf : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) g t 1 = h t := by
      change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (rho ∘ γ) t 1 = lie X rho (γ t)
      rw [mfderiv_comp t hρt hγt]
      simp only [ContinuousLinearMap.comp_apply, hX, lie]
    rwa [hmf] at hhd
  have hh0 : HasDerivAt h (lie X (lie X rho) (γ 0)) 0 := by
    have hcomp : MDiffAt h 0 := hmd0.comp 0 h0_mem.1
    have hhd := hasDerivAt_of_mdiffAt hcomp
    have hmf : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) h 0 1 = lie X (lie X rho) (γ 0) := by
      change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (lie X rho ∘ γ) 0 1 = lie X (lie X rho) (γ 0)
      rw [mfderiv_comp 0 hmd0 h0_mem.1]
      change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (lie X rho) (γ 0)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ 0 1) = lie X (lie X rho) (γ 0)
      rw [h0_mem.2.1]
      rfl
    rwa [hmf] at hhd
  have hslope : Tendsto (fun t : ℝ => h t / t) (𝓝[≠] 0) (𝓝 (lie X (lie X rho) (γ 0))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hh0
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp [slope_def_field, h, hlie0]
  have hneg_slope : ∀ᶠ t in 𝓝[≠] 0, h t / t < 0 := hslope (Iio_mem_nhds hlie2)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_slope
  obtain ⟨δ₁, hδ₁, hslope_lt⟩ := hneg_slope
  rw [Metric.eventually_nhds_iff] at hg_ev
  obtain ⟨δ₂, hδ₂, hg_deriv⟩ := hg_ev
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht hne => ?_⟩
  have ht_abs : |t| < δ := by simpa [Real.dist_eq] using ht
  rcases lt_or_gt_of_ne hne with ht_neg | ht_pos
  · have hcont : ContinuousOn g (Set.Icc t 0) := by
      intro s hs
      have hs_abs : |s| < δ₂ := by
        have : |s| ≤ |t| := by
          rw [abs_of_nonpos hs.2, abs_of_neg ht_neg]
          linarith [hs.1]
        exact lt_of_le_of_lt this (lt_of_lt_of_le ht_abs (min_le_right _ _))
      exact (hg_deriv (by simpa [Real.dist_eq] using hs_abs)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo t 0, HasDerivAt g (h s) s := by
      intro s hs
      have hs_abs : |s| < δ₂ := by
        have : |s| ≤ |t| := by
          rw [abs_of_neg hs.2, abs_of_neg ht_neg]
          linarith [hs.1]
        exact lt_of_le_of_lt this (lt_of_lt_of_le ht_abs (min_le_right _ _))
      exact hg_deriv (by simpa [Real.dist_eq] using hs_abs)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g h ht_neg hcont hderiv
    have hc_dist : dist c 0 < δ₁ := by
      have hc_abs : |c| < δ₁ := by
        rw [abs_of_neg hc.2]
        have : -t < δ₁ := by
          have := lt_of_lt_of_le ht_abs (min_le_left _ _)
          rwa [abs_of_neg ht_neg] at this
        linarith [hc.1]
      simpa [Real.dist_eq] using hc_abs
    have hcd : h c / c < 0 := hslope_lt hc_dist hc.2.ne
    have hc_neg : c < 0 := hc.2
    have hhc_pos : 0 < h c := by
      have := mul_pos_of_neg_of_neg hcd hc_neg
      rwa [div_mul_cancel₀ _ hc_neg.ne] at this
    have hg0 : g 0 = 0 := hrho0
    rw [hg0, zero_sub] at hmv
    have hsub_pos : 0 < 0 - t := sub_pos.mpr ht_neg
    have hneg_gt : 0 < -g t := by
      have := (div_eq_iff (sub_ne_zero.mpr ht_neg.ne')).mp hmv.symm
      rw [this]
      exact mul_pos hhc_pos hsub_pos
    linarith
  · have hcont : ContinuousOn g (Set.Icc 0 t) := by
      intro s hs
      have hs_abs : |s| < δ₂ := by
        have : |s| ≤ |t| := by
          rw [abs_of_nonneg hs.1, abs_of_pos ht_pos]
          exact hs.2
        exact lt_of_le_of_lt this (lt_of_lt_of_le ht_abs (min_le_right _ _))
      exact (hg_deriv (by simpa [Real.dist_eq] using hs_abs)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (h s) s := by
      intro s hs
      have hs_abs : |s| < δ₂ := by
        have : |s| ≤ |t| := by
          rw [abs_of_pos hs.1, abs_of_pos ht_pos]
          exact hs.2.le
        exact lt_of_le_of_lt this (lt_of_lt_of_le ht_abs (min_le_right _ _))
      exact hg_deriv (by simpa [Real.dist_eq] using hs_abs)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g h ht_pos hcont hderiv
    have hc_dist : dist c 0 < δ₁ := by
      have hc_abs : |c| < δ₁ := by
        rw [abs_of_pos hc.1]
        have : t < δ₁ := by
          have := lt_of_lt_of_le ht_abs (min_le_left _ _)
          rwa [abs_of_pos ht_pos] at this
        linarith [hc.2]
      simpa [Real.dist_eq] using hc_abs
    have hcd : h c / c < 0 := hslope_lt hc_dist hc.1.ne'
    have hc_pos : 0 < c := hc.1
    have hhc_neg : h c < 0 := by
      have := mul_neg_of_neg_of_pos hcd hc_pos
      rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
    have hg0 : g 0 = 0 := hrho0
    rw [hg0, sub_zero, sub_zero] at hmv
    have := (div_eq_iff ht_pos.ne').mp hmv.symm
    change g t < 0
    rw [this]
    exact mul_neg_of_neg_of_pos hhc_neg ht_pos

end OMA.P_mo_419901

theorem OMA.solution : type_of% @OMA.S_mo_419901.main := OMA.P_mo_419901.main_proof
