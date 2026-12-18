import OMAStatements.S_mo_232728

/-!
# Isolation of planar point-source equilibria

The analytic preparation lemma below is adapted from `atlas-lean`, revision
`035e1808ca0c8983682b74153a02628d616d77ce`, under Apache-2.0. The adaptation
updates one lemma name for the pinned version and inlines the code for the checker.
The rest of this file proves the branch estimates, elimination, and isolation.
-/

section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/




open scoped Topology

open scoped ContDiff ENNReal NNReal

/-!
# Weierstrass preparation theorem in `E × ℂ`
-/

namespace MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

/-- Uniform Cauchy-type bound for a re-centered power series. -/
private theorem wprep_changeOrigin_norm_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {W F : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : FormalMultilinearSeries 𝕜 W F) {r₁ r' : ℝ≥0} (hr' : 0 < r')
    (hr : (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) < p.radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : W), ‖y‖ ≤ (r₁ : ℝ) →
      ∀ k : ℕ, ‖p.changeOrigin y k‖ ≤ C / (r' : ℝ) ^ k := by
  have hsumm : Summable (fun s : (Σ k l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) :=
    p.changeOriginSeries_summable_aux₁ hr
  refine ⟨((∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1 : ℝ≥0) : ℝ),
    NNReal.coe_nonneg _, fun y hy k => ?_⟩
  have hy1 : ‖y‖₊ ≤ r₁ := NNReal.coe_le_coe.mpr hy
  have hylt : (‖y‖₊ : ℝ≥0∞) < p.radius := by
    have h1 : (‖y‖₊ : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hy1
    have h2 : (r₁ : ℝ≥0∞) + 0 < (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) := by
      have h2' : r₁ + 0 < r₁ + r' := add_lt_add_right hr' r₁
      exact_mod_cast h2'
    calc (‖y‖₊ : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) + 0 := by rwa [add_zero]
      _ < (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) := h2
      _ < p.radius := hr
  have hfib : Summable (fun s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) :=
    p.changeOriginSeries_summable_aux₂ hylt k
  have hfib' : Summable (fun s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k) :=
    (NNReal.summable_sigma.1 hsumm).1 k
  have hle_fib : (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 * r' ^ k)
      ≤ (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k) := by
    apply Summable.tsum_le_tsum _ (hfib.mul_right _) hfib'
    intro s
    apply mul_le_mul_left _ _
    apply mul_le_mul_right _ _
    exact pow_le_pow_left₀ zero_le hy1 _
  have hnn := p.nnnorm_changeOrigin_le k hylt
  have hfib_le_total : (∑' s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k)
      ≤ (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) := by
    have hinj : Function.Injective (@Sigma.mk ℕ
        (fun k' => Σ l : ℕ, { s : Finset (Fin (k' + l)) // s.card = l }) k) :=
      sigma_mk_injective
    calc (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k)
        = (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          (fun t : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }) =>
            ‖p (t.1 + t.2.1)‖₊ * r₁ ^ t.2.1 * r' ^ t.1) (Sigma.mk k s)) := rfl
      _ ≤ (∑' t : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          ‖p (t.1 + t.2.1)‖₊ * r₁ ^ t.2.1 * r' ^ t.1) :=
        NNReal.tsum_comp_le_tsum_of_inj hsumm hinj
  have key : ‖p.changeOrigin y k‖₊ * r' ^ k ≤
      (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) := by
    calc ‖p.changeOrigin y k‖₊ * r' ^ k
        ≤ (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
            ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) * r' ^ k :=
          mul_le_mul_left hnn _
      _ = (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
            ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 * r' ^ k) :=
          (NNReal.tsum_mul_right _ _).symm
      _ ≤ _ := hle_fib.trans hfib_le_total
  have hle : ‖p.changeOrigin y k‖₊ ≤
      (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) / r' ^ k :=
    (le_div_iff₀ (pow_pos hr' k)).mpr key
  have hleR := NNReal.coe_le_coe.mpr hle
  rw [NNReal.coe_div, NNReal.coe_pow] at hleR
  exact hleR

/-- Term-by-term integration of a re-centered series along an arc. -/
private theorem wprep_hasSum_arc_integral_changeOrigin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ)
    (v₀ : V) (ζ₁ : ℂ) (r : ℝ≥0∞)
    (hH : HasFPowerSeriesOnBall H p (v₀, ζ₁) r)
    (s : ℝ≥0) (hs0 : 0 < s) (hss : ((s + s : ℝ≥0) : ℝ≥0∞) < r)
    (c : ℂ) (R : ℝ) (θ₁ θ₂ : ℝ)
    (hcov : ∀ θ ∈ Set.uIcc θ₁ θ₂, ‖circleMap c R θ - ζ₁‖ ≤ (s : ℝ))
    (h : V) (hh : ‖h‖ < (s : ℝ)) :
    HasSum (fun k : ℕ => ∫ θ in θ₁..θ₂,
        deriv (circleMap c R) θ • ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k)
          fun _ => (h, (0 : ℂ))))
      (∫ θ in θ₁..θ₂, deriv (circleMap c R) θ • H (v₀ + h, circleMap c R θ)) := by
  have hrad : (0:ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt zero_le (lt_of_lt_of_le hss hH.r_le)
  have hs_lt_radius : ((s : ℝ≥0) : ℝ≥0∞) < p.radius := by
    have h1 : ((s : ℝ≥0) : ℝ≥0∞) ≤ (((s + s : ℝ≥0))) := by
      rw [ENNReal.coe_add]
      exact le_add_of_nonneg_right zero_le
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hss hH.r_le)
  have hradius : (s : ℝ≥0∞) + (s : ℝ≥0∞) < p.radius := by
    have h := lt_of_lt_of_le hss hH.r_le
    rwa [ENNReal.coe_add] at h
  obtain ⟨C, hC0, hC⟩ := wprep_changeOrigin_norm_le p hs0 hradius
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hqs : ‖h‖ / (s:ℝ) < 1 := by
    rw [div_lt_one hsR]
    exact hh
  have hqs0 : 0 ≤ ‖h‖ / (s:ℝ) := div_nonneg (norm_nonneg _) hsR.le
  have hsumable : Summable fun n => |R| * C * (‖h‖ / (s:ℝ)) ^ n :=
    (summable_geometric_of_lt_one hqs0 hqs).mul_left _
  have hderiv_cont : Continuous (fun θ => deriv (circleMap c R) θ) := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
    intro θ
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k θ => |R| * C * (‖h‖ / (s:ℝ)) ^ k) ?_ ?_ ?_ ?_ ?_
  · -- measurability of each summand
    intro n
    have hseries : ContinuousOn (fun y : V × ℂ => p.changeOrigin y n)
        (Metric.eball 0 p.radius) :=
      (p.hasFPowerSeriesOnBall_changeOrigin n hrad).continuousOn
    have hinner : ContinuousOn (fun θ => ((0 : V), circleMap c R θ - ζ₁))
        (Set.uIoc θ₁ θ₂) :=
      (continuous_const.prodMk
        ((continuous_circleMap c R).sub continuous_const)).continuousOn
    have hmaps : Set.MapsTo (fun θ => ((0 : V), circleMap c R θ - ζ₁))
        (Set.uIoc θ₁ θ₂) (Metric.eball (0 : V × ℂ) p.radius) := by
      intro θ hθ
      have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
        simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyleR
      rw [mem_eball_zero_iff, enorm_eq_nnnorm]
      calc ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          ≤ ((s : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr g2
        _ < p.radius := hs_lt_radius
    have hcoeff : ContinuousOn
        (fun θ => (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ)))
        (Set.uIoc θ₁ θ₂) := by
      have houter : ContinuousOn
          (fun y : V × ℂ => (p.changeOrigin y n) fun _ => (h, (0 : ℂ)))
          (Metric.eball 0 p.radius) :=
        (ContinuousMultilinearMap.apply ℂ _ _ (fun _ => (h, (0 : ℂ)))).continuous.comp_continuousOn
          hseries
      exact houter.comp hinner hmaps
    have hcont : ContinuousOn
        (fun θ => deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))))
        (Set.uIoc θ₁ θ₂) :=
      hderiv_cont.continuousOn.smul hcoeff
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  · -- pointwise norm bound
    intro n
    apply Filter.Eventually.of_forall
    intro θ hθ
    have hyle : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s:ℝ) := by
      simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
    have hN1 := hC ((0 : V), circleMap c R θ - ζ₁) hyle n
    have hop : ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖
        ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n := by
      have hle := ContinuousMultilinearMap.le_opNorm
        (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) (fun _ => (h, (0 : ℂ)))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      have hnorm : (‖(h, (0 : ℂ))‖ : ℝ) = ‖h‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      rwa [hnorm] at hle
    have hS : (0:ℝ) < (s:ℝ) ^ n := pow_pos hsR n
    have hMC : ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n
        ≤ C / (s:ℝ) ^ n * ‖h‖ ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
      exact hN1
    calc ‖deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ)))‖
        = ‖deriv (circleMap c R) θ‖ *
          ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖ :=
          norm_smul _ _
      _ = |R| * ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖ := by
          rw [hderiv]
      _ ≤ |R| * (‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n) := by
          gcongr
      _ ≤ |R| * (C / (s:ℝ) ^ n * ‖h‖ ^ n) :=
          mul_le_mul_of_nonneg_left hMC (abs_nonneg _)
      _ = |R| * C * (‖h‖ / (s:ℝ)) ^ n := by
          rw [div_pow]
          ring
  · -- summability of the bound
    apply Filter.Eventually.of_forall
    intro θ _
    exact hsumable
  · -- integrability of the summed bound
    rw [show (fun t => ∑' n, |R| * C * (‖h‖ / (s:ℝ)) ^ n)
        = fun _ => |R| * C * (1 - ‖h‖ / (s:ℝ))⁻¹ from
      funext (fun t => by rw [tsum_mul_left, tsum_geometric_of_lt_one hqs0 hqs])]
    exact intervalIntegrable_const
  · -- pointwise sums
    apply Filter.Eventually.of_forall
    intro θ hθ
    have hyle : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s:ℝ) := by
      simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
    have hylt : ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞) < r := by
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyle
      have g1 : ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          ≤ (((s + s : ℝ≥0)) : ℝ≥0∞) := by
        have g3 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s + s :=
          le_trans g2 (le_add_of_nonneg_right zero_le)
        exact ENNReal.coe_le_coe.mpr g3
      exact lt_of_le_of_lt g1 hss
    have hco := hH.changeOrigin (y := ((0 : V), circleMap c R θ - ζ₁)) hylt
    have h10 : ‖(h, (0 : ℂ))‖ = ‖h‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    have hmem : (h, (0 : ℂ)) ∈
        Metric.eball (0 : V × ℂ) (r - ‖((0 : V), circleMap c R θ - ζ₁)‖₊) := by
      have g1 : ‖(h, (0 : ℂ))‖₊ < s := by
        rw [← NNReal.coe_lt_coe, coe_nnnorm, h10]
        exact hh
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyle
      have g3 : ‖(h, (0 : ℂ))‖₊ + ‖((0 : V), circleMap c R θ - ζ₁)‖₊ < s + s :=
        add_lt_add_of_lt_of_le g1 g2
      have g4 : ((‖(h, (0 : ℂ))‖₊ + ‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          < (((s + s : ℝ≥0)) : ℝ≥0∞) := by
        exact_mod_cast g3
      rw [ENNReal.coe_add] at g4
      have g5 : ((‖(h, (0 : ℂ))‖₊ : ℝ≥0) : ℝ≥0∞) +
          ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞) < r :=
        lt_of_lt_of_le g4 (le_of_lt hss)
      rw [mem_eball_zero_iff, enorm_eq_nnnorm, lt_tsub_iff_right]
      exact g5
    have hsum := hco.hasSum hmem
    have hcenter : (v₀, ζ₁) + ((0 : V), circleMap c R θ - ζ₁) + (h, 0)
        = (v₀ + h, circleMap c R θ) := by
      ext <;> simp
    rw [hcenter] at hsum
    exact hsum.const_smul _

/-- Analyticity of an arc integral in the parameter. -/
private theorem wprep_analyticAt_arc_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ)
    (v₀ : V) (ζ₁ : ℂ) (r : ℝ≥0∞)
    (hH : HasFPowerSeriesOnBall H p (v₀, ζ₁) r)
    (s : ℝ≥0) (hs0 : 0 < s) (hss : ((s + s : ℝ≥0) : ℝ≥0∞) < r)
    (c : ℂ) (R : ℝ) (θ₁ θ₂ : ℝ)
    (hcov : ∀ θ ∈ Set.uIcc θ₁ θ₂, ‖circleMap c R θ - ζ₁‖ ≤ (s : ℝ)) :
    AnalyticAt ℂ (fun v => ∫ θ in θ₁..θ₂,
      deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ := by
  have hrad : (0:ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt zero_le (lt_of_lt_of_le hss hH.r_le)
  have hradius : (s : ℝ≥0∞) + (s : ℝ≥0∞) < p.radius := by
    have h := lt_of_lt_of_le hss hH.r_le
    rwa [ENNReal.coe_add] at h
  obtain ⟨C, hC0, hC⟩ := wprep_changeOrigin_norm_le p hs0 hradius
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
    intro θ
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  have hderiv_cont : Continuous (fun θ => deriv (circleMap c R) θ) := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hinner : ContinuousOn (fun θ => ((0 : V), circleMap c R θ - ζ₁))
      (Set.uIcc θ₁ θ₂) :=
    (continuous_const.prodMk
      ((continuous_circleMap c R).sub continuous_const)).continuousOn
  have hmaps : Set.MapsTo (fun θ => ((0 : V), circleMap c R θ - ζ₁))
      (Set.uIcc θ₁ θ₂) (Metric.eball (0 : V × ℂ) p.radius) := by
    intro θ hθ
    have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
      simpa [Prod.norm_mk] using hcov θ hθ
    have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
      NNReal.coe_le_coe.mpr hyleR
    have hs_lt : ((s : ℝ≥0) : ℝ≥0∞) < p.radius := by
      have h1 : ((s : ℝ≥0) : ℝ≥0∞) ≤ (((s + s : ℝ≥0))) := by
        rw [ENNReal.coe_add]
        exact le_add_of_nonneg_right zero_le
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hss hH.r_le)
    rw [mem_eball_zero_iff, enorm_eq_nnnorm]
    calc ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
        ≤ ((s : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr g2
      _ < p.radius := hs_lt
  set Q : FormalMultilinearSeries ℂ V ℂ := fun k =>
    ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
      ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℂ V ℂ)) with hQdef
  have hseries : ∀ k : ℕ, ContinuousOn (fun y : V × ℂ => p.changeOrigin y k)
      (Metric.eball 0 p.radius) := fun k =>
    (p.hasFPowerSeriesOnBall_changeOrigin k hrad).continuousOn
  have hcontMl : ∀ k : ℕ, ContinuousOn
      (fun θ => deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)))
      (Set.uIcc θ₁ θ₂) := by
    intro k
    have hM : ContinuousOn
        (fun θ => (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ))
        (Set.uIcc θ₁ θ₂) := by
      have hcomp : Continuous (fun M : ContinuousMultilinearMap ℂ
          (fun _ : Fin k => V × ℂ) ℂ => M.compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)) :=
        ContinuousMultilinearMap.continuous_precomp _
      exact (hcomp.comp_continuousOn (hseries k)).comp hinner hmaps
    exact hderiv_cont.continuousOn.smul hM
  have heval : ∀ (k : ℕ) (hh : V),
      Q k (fun _ => hh) = ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (hh, (0 : ℂ))) := by
    intro k hh
    have hint : IntervalIntegrable (fun θ => deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ))) MeasureTheory.volume θ₁ θ₂ :=
      (hcontMl k).intervalIntegrable
    have hcomm := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ
      (fun _ => hh)).intervalIntegral_comp_comm hint
    calc Q k (fun _ => hh)
        = (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ (fun _ => hh)) (Q k) :=
          ContinuousMultilinearMap.apply_apply.symm
      _ = ∫ θ in θ₁..θ₂, (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ
          (fun _ => hh)) (deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ))) := by
          rw [hQdef]
          exact hcomm.symm
      _ = ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (hh, (0 : ℂ))) := by
          congr 1
  have hQbound : ∀ k : ℕ,
      ‖Q k‖ ≤ |θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k)) := by
    intro k
    have hper : ∀ θ ∈ Set.uIoc θ₁ θ₂,
        ‖deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ))‖
        ≤ |R| * (C / (s:ℝ) ^ k) := by
      intro θ hθ
      have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
        simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
      have hMk := hC ((0 : V), circleMap c R θ - ζ₁) hyleR k
      have hcomp : ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ ≤ C / (s:ℝ) ^ k := by
        calc ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖
            ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ *
              ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℂ V ℂ‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ * 1 := by
              have hprod : ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℂ V ℂ‖ ≤ 1 := by
                refine Finset.prod_le_one ?_ ?_
                · intro i _
                  exact norm_nonneg _
                · intro i _
                  exact ContinuousLinearMap.norm_inl_le_one ℂ V ℂ
              exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ := mul_one _
          _ ≤ C / (s:ℝ) ^ k := hMk
      calc ‖deriv (circleMap c R) θ •
            ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ))‖
          = ‖deriv (circleMap c R) θ‖ *
            ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ := norm_smul _ _
        _ = |R| * ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ := by rw [hderiv]
        _ ≤ |R| * (C / (s:ℝ) ^ k) := by
            gcongr
    calc ‖Q k‖ ≤ (|R| * (C / (s:ℝ) ^ k)) * |θ₂ - θ₁| := by
            rw [hQdef]
            exact intervalIntegral.norm_integral_le_of_norm_le_const (fun θ hθ => hper θ hθ)
      _ = |θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k)) := by ring
  have hrad_Q : ((s : ℝ≥0) : ℝ≥0∞) ≤ Q.radius := by
    refine Q.le_radius_of_bound (|θ₂ - θ₁| * (|R| * C)) fun k => ?_
    have hSk : (s:ℝ) ^ k ≠ 0 := (pow_pos hsR k).ne'
    calc ‖Q k‖ * (s:ℝ) ^ k
        ≤ (|θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k))) * (s:ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hQbound k) (pow_nonneg hsR.le k)
      _ = |θ₂ - θ₁| * (|R| * C) := by
          field_simp
  have hHB : HasFPowerSeriesOnBall (fun v => ∫ θ in θ₁..θ₂,
      deriv (circleMap c R) θ • H (v, circleMap c R θ)) Q v₀ ↑s := by
    refine ⟨hrad_Q, by exact_mod_cast hs0, fun {y} hy => ?_⟩
    rw [mem_eball_zero_iff, enorm_eq_nnnorm] at hy
    have hyR : ‖y‖ < (s:ℝ) := by
      have h2 : ‖y‖₊ < s := by exact_mod_cast hy
      exact_mod_cast h2
    have hN2 := wprep_hasSum_arc_integral_changeOrigin H p v₀ ζ₁ r hH s hs0 hss
      c R θ₁ θ₂ hcov y hyR
    have hterm : ∀ k : ℕ, (∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (y, (0 : ℂ))))
        = Q k (fun _ => y) := fun k => (heval k y).symm
    simpa only [hterm] using hN2
  exact hHB.analyticAt

/-- Analyticity of a parametric circle integral. -/
private theorem wprep_analyticAt_circleIntegral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (v₀ : V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hH : ∀ ζ ∈ Metric.sphere c R, AnalyticAt ℂ H (v₀, ζ)) :
    AnalyticAt ℂ (fun v => ∮ ζ in C(c, R), H (v, ζ)) v₀ := by
  have hall : ∀ θ : ℝ, ∃ (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall H p (v₀, circleMap c R θ) r ∧ ∃ (s : ℝ≥0),
        0 < s ∧ ((s + s : ℝ≥0) : ℝ≥0∞) < r := by
    intro θ
    have hmem : circleMap c R θ ∈ Metric.sphere c R :=
      circleMap_mem_sphere c hR.le θ
    obtain ⟨p, r, hpr⟩ := hH _ hmem
    obtain ⟨s₀, hs0a, hs0b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpr.r_pos
    have hs0' : (0 : ℝ≥0) < s₀ := by exact_mod_cast hs0a
    refine ⟨p, r, hpr, s₀ / 2, by positivity, ?_⟩
    have hadd : s₀ / 2 + s₀ / 2 = s₀ := add_halves _
    calc (((s₀ / 2 + s₀ / 2 : ℝ≥0)) : ℝ≥0∞) = ((s₀ : ℝ≥0) : ℝ≥0∞) := by
          rw [hadd]
      _ < r := hs0b
  choose p r hpr s hs0 hss using hall
  have hopen : ∀ θ : ℝ, IsOpen
      (circleMap c R ⁻¹' Metric.ball (circleMap c R θ) (s θ)) :=
    fun θ => (continuous_circleMap c R).isOpen_preimage _ Metric.isOpen_ball
  have hcover : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ ⋃ θ : ℝ,
      circleMap c R ⁻¹' Metric.ball (circleMap c R θ) (s θ) := by
    intro t ht
    rw [Set.mem_iUnion]
    refine ⟨t, Metric.mem_ball_self ?_⟩
    show (0 : ℝ) < ((s t : ℝ≥0) : ℝ)
    exact_mod_cast hs0 t
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / δ)
  have h2pid : (0 : ℝ) < 2 * Real.pi / δ := div_pos (by positivity) hδ0
  have hnR : (0 : ℝ) < (n : ℝ) := lt_trans h2pid hn
  have hnR0 : ((n : ℕ) : ℝ) ≠ 0 := ne_of_gt hnR
  set t : ℕ → ℝ := fun k => 2 * Real.pi * k / n with ht
  have ht0 : t 0 = 0 := by simp [ht]
  have htn : t n = 2 * Real.pi := by
    rw [ht]
    beta_reduce
    exact mul_div_cancel_right₀ _ hnR0
  have hdiff : ∀ k : ℕ, t (k + 1) - t k = 2 * Real.pi / n := by
    intro k
    rw [ht]
    beta_reduce
    rw [← sub_div]
    congr 1
    push_cast
    ring
  have htle : ∀ k : ℕ, t k ≤ t (k + 1) := by
    intro k
    have hnn : (0 : ℝ) ≤ 2 * Real.pi / n := le_of_lt (div_pos (by positivity) hnR)
    linarith [hdiff k]
  have htk0 : ∀ k : ℕ, 0 ≤ t k := by
    intro k
    rw [ht]
    beta_reduce
    exact div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k))
      (Nat.cast_nonneg n)
  have htkn : ∀ k : ℕ, k ≤ n → t k ≤ 2 * Real.pi := by
    intro k hk
    rw [ht]
    beta_reduce
    have hkn : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hnR]
      exact_mod_cast hk
    calc 2 * Real.pi * k / n = (2 * Real.pi) * ((k : ℝ) / n) := by ring
      _ ≤ 2 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = 2 * Real.pi := mul_one _
  have h2pi : 2 * Real.pi / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnR]
    have h2 := (div_lt_iff₀ hδ0).mp hn
    linarith
  have hder : Continuous fun θ => deriv (circleMap c R) θ := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hAk : ∀ k ∈ Finset.range n, AnalyticAt ℂ (fun v =>
      ∫ θ in t k..t (k + 1), deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hmem : t k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Set.mem_Icc.mpr ⟨htk0 k, htkn k (le_of_lt hkn)⟩
    obtain ⟨θk, hθk⟩ := hδ (t k) hmem
    have hcov : ∀ θ ∈ Set.uIcc (t k) (t (k + 1)),
        ‖circleMap c R θ - circleMap c R θk‖ ≤ ((s θk : ℝ≥0) : ℝ) := by
      intro θ hθ
      have hIk : θ ∈ Set.Icc (t k) (t (k + 1)) := by
        rw [← Set.uIcc_of_le (htle k)]
        exact hθ
      have hmem2 : θ ∈ Metric.ball (t k) δ := by
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ θ - t k by linarith [hIk.1])]
        have hle : θ - t k ≤ t (k + 1) - t k := by linarith [hIk.2]
        have hlt : t (k + 1) - t k < δ := by
          rw [hdiff k]
          exact h2pi
        linarith
      have hU : circleMap c R θ ∈ Metric.ball (circleMap c R θk) (s θk) :=
        hθk hmem2
      have hball : dist (circleMap c R θ) (circleMap c R θk)
          < ((s θk : ℝ≥0) : ℝ) :=
        Metric.mem_ball.mp hU
      rw [dist_eq_norm] at hball
      exact le_of_lt hball
    exact wprep_analyticAt_arc_integral H (p θk) v₀ (circleMap c R θk) (r θk)
      (hpr θk) (s θk) (hs0 θk) (hss θk) c R (t k) (t (k + 1)) hcov
  have hsumA : AnalyticAt ℂ (fun v => ∑ k ∈ Finset.range n,
      ∫ θ in t k..t (k + 1), deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ :=
    Finset.analyticAt_fun_sum _ (fun k hk => hAk k hk)
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ ζ ∈ Metric.sphere c R, AnalyticAt ℂ H (v, ζ) := by
    have hopen2 := isOpen_analyticAt ℂ H
    have hpt : ∀ ζ₀ ∈ Metric.sphere c R,
        ∀ᶠ p in 𝓝 (v₀, ζ₀), AnalyticAt ℂ H (p.1, p.2) := by
      intro ζ₀ hζ₀
      have hmem : (v₀, ζ₀) ∈ {x : V × ℂ | AnalyticAt ℂ H x} := hH ζ₀ hζ₀
      have hev0 : ∀ᶠ p in 𝓝 (v₀, ζ₀), p ∈ {x : V × ℂ | AnalyticAt ℂ H x} :=
        hopen2.mem_nhds hmem
      refine hev0.mono fun p hp => ?_
      rw [Prod.mk.eta]
      exact hp
    exact IsCompact.eventually_forall_of_forall_eventually (isCompact_sphere c R) hpt
  have heq : (fun v => ∑ k ∈ Finset.range n, ∫ θ in t k..t (k + 1),
        deriv (circleMap c R) θ • H (v, circleMap c R θ)) =ᶠ[𝓝 v₀]
      (fun v => ∮ ζ in C(c, R), H (v, ζ)) := by
    filter_upwards [hev] with v hv
    have hcv : ContinuousOn (fun ζ => H (v, ζ)) (Metric.sphere c R) := by
      refine continuousOn_of_forall_continuousAt fun ζ hζ => ?_
      have h1 : ContinuousAt H (v, ζ) := (hv ζ hζ).continuousAt
      have h2 : ContinuousAt (fun ζ' : ℂ => ((v, ζ') : V × ℂ)) ζ :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact h1.comp h2
    have hpiece : ∀ k < n, IntervalIntegrable
        (fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ))
        MeasureTheory.volume (t k) (t (k + 1)) := by
      intro k hk
      have hFc : ContinuousOn
          (fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ))
          (Set.uIcc (t k) (t (k + 1))) :=
        hder.continuousOn.smul (hcv.comp (continuous_circleMap c R).continuousOn
          (fun θ _ => circleMap_mem_sphere c hR.le θ))
      exact hFc.intervalIntegrable
    change (∑ k ∈ Finset.range n, ∫ θ in t k..t (k + 1),
        deriv (circleMap c R) θ • H (v, circleMap c R θ))
      = (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap c R) θ • H (v, circleMap c R θ))
    have hbase := intervalIntegral.sum_integral_adjacent_intervals (a := t)
      (f := fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ)) hpiece
    rw [ht0, htn] at hbase
    exact hbase
  exact hsumA.congr heq

/-- Laurent-coefficient evaluation, vanishing part. -/
private theorem wprep_circleIntegral_pow_ratio_eq_zero
    (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (n k : ℕ) (hnk : n ≤ k) :
    (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ n) = 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hF : DifferentiableOn ℂ (fun ζ => g ζ * ζ ^ (k - n))
      (Metric.closedBall 0 ρ) :=
    hg.mul (differentiableOn_pow _)
  have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ 0 := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hEq : Set.EqOn (fun ζ => g ζ * ζ ^ k / ζ ^ n)
      (fun ζ => g ζ * ζ ^ (k - n)) (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    change g ζ * ζ ^ k / ζ ^ n = g ζ * ζ ^ (k - n)
    rw [div_eq_mul_inv, mul_assoc, ← pow_sub₀ ζ (hne ζ hζ) hnk]
  rw [circleIntegral.integral_congr hρ0 hEq]
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0
    Set.countable_empty hF.continuousOn (fun z hz => hF.differentiableAt
      (Metric.closedBall_mem_nhds_of_mem hz.1))

/-- Laurent-coefficient evaluation, residue part. -/
private theorem wprep_circleIntegral_pow_ratio_eq_two_pi_I
    (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (n k : ℕ) (hnk : k + 1 = n) :
    (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ n) = 2 * Real.pi * Complex.I * g 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hw : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ 0 := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hEq : Set.EqOn (fun ζ => g ζ * ζ ^ k / ζ ^ n)
      (fun ζ => (ζ - 0)⁻¹ • g ζ) (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hζ0 := hne ζ hζ
    have hζk : ζ ^ k ≠ 0 := pow_ne_zero _ hζ0
    subst hnk
    change g ζ * ζ ^ k / ζ ^ (k + 1) = (ζ - 0)⁻¹ • g ζ
    rw [sub_zero, smul_eq_mul]
    field_simp
    ring
  rw [circleIntegral.integral_congr hρ0 hEq, hg.circleIntegral_sub_inv_smul hw,
    smul_eq_mul]

/-- Geometric-sum quotient identity. -/
private theorem wprep_geom_div (x y : ℂ) (n : ℕ) (hxy : x ≠ y) :
    (x ^ n - y ^ n) / (x - y)
      = ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  exact ((eq_div_iff hsub).mpr (geom_sum₂_mul x y n)).symm

/-- Difference of monic-polynomial values, split off. -/
private theorem wprep_poly_sub (d : ℕ) (b : Fin d → ℂ) (ζ w : ℂ) :
    (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))
      = (ζ ^ d - w ^ d)
        + ∑ j : Fin d, b j * (ζ ^ (j : ℕ) - w ^ (j : ℕ)) := by
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (mul_sub _ _ _).symm)

/-- Quotient of monic-polynomial values by `ζ - w`. -/
private theorem wprep_poly_div (d : ℕ) (b : Fin d → ℂ) (ζ w : ℂ) (hζw : ζ ≠ w) :
    ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)
      = (∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
        + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
          ζ ^ i * w ^ ((j : ℕ) - 1 - i) := by
  rw [wprep_poly_sub, add_div, wprep_geom_div ζ w d hζw]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc, wprep_geom_div ζ w (j : ℕ) hζw]

/-- Splitting of the Cauchy integrand. -/
private theorem wprep_split_integrand (d : ℕ) (b : Fin d → ℂ) (h : ℂ → ℂ)
    (ζ w : ℂ) (hP : ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0) (hζw : ζ ≠ w) :
    (ζ - w)⁻¹ • h ζ
      = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
          (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))
        + h ζ * (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
            - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) := by
  have hsub : ζ - w ≠ 0 := sub_ne_zero.mpr hζw
  have hS := wprep_poly_div d b ζ w hζw
  have hAD : (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w) ≠ 0 :=
    mul_ne_zero hP hsub
  rw [smul_eq_mul, inv_mul_eq_div, hS]
  have e1 : (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))
        * (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))
      = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) * h ζ /
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)) := by
    rw [mul_div_assoc]
  have e2 : h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i))
        / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      = h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w) /
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)) := by
    rw [eq_div_iff hAD, ← mul_assoc, div_mul_cancel₀ _ hP]
  have hnum : (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) * h ζ
        + h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w)
      = (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * h ζ := by
    have hSmul : ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w)
        = (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) := by
      rw [← hS]
      exact div_mul_cancel₀ _ hsub
    linear_combination h ζ * hSmul
  rw [e1, e2, ← add_div, hnum, mul_div_mul_left _ _ hP]

/-- Distribution of the remainder over the geometric sums. -/
private theorem wprep_remainder_distrib (d : ℕ) (b : Fin d → ℂ) (h : ℂ → ℂ)
    (ζ w : ℂ) :
    h ζ * (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
        + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
          ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      = (∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        + ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) := by
  rw [← mul_div_assoc, mul_add, add_div]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Integrability of the moment integrands. -/
private theorem wprep_moment_integrable
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0) :
    ∀ i : ℕ, CircleIntegrable
      (fun ζ => h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ := by
  intro i
  have hhcont : ContinuousOn h (Metric.sphere 0 ρ) :=
    hh.continuousOn.mono Metric.sphere_subset_closedBall
  have hAsum : Continuous fun ζ : ℂ => ∑ j : Fin d, b j * ζ ^ (j : ℕ) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (continuous_pow _)
  have hAcont : ContinuousOn
      (fun ζ : ℂ => ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      (Metric.sphere 0 ρ) :=
    ((continuous_pow d).add hAsum).continuousOn
  have hdiv : CircleIntegrable
      (fun ζ : ℂ => h ζ / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ :=
    (hhcont.div hAcont (fun ζ hζ => hb ζ hζ)).circleIntegrable hρ.le
  have hpowc : ContinuousOn (fun ζ : ℂ => ζ ^ i) (Metric.sphere 0 |ρ|) := by
    rw [abs_of_nonneg hρ.le]
    exact (continuous_pow i).continuousOn.mono (Set.subset_univ _)
  have e : (fun ζ => h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      = (fun ζ => ζ ^ i) *
        (fun ζ => h ζ / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) := by
    funext ζ
    simp only [Pi.mul_apply]
    ring
  rw [e]
  exact CircleIntegrable.continuousOn_mul hdiv hpowc

/-- The remainder integral vanishes. -/
private theorem wprep_remainder_integral_eq_zero
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0)
    (hmom : ∀ i : ℕ, i < d →
      (∮ ζ in C((0 : ℂ), ρ), h ζ * ζ ^ i /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0)
    (w : ℂ) :
    (∮ ζ in C((0 : ℂ), ρ), h ζ *
        (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hint := wprep_moment_integrable h ρ hρ hh d b hb
  have hF : ∀ i : ℕ, CircleIntegrable
      (fun ζ => w ^ (d - 1 - i) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro i
    have hc : ContinuousOn (fun _ : ℂ => w ^ (d - 1 - i))
        (Metric.sphere 0 |ρ|) := by
      rw [abs_of_nonneg hρ.le]
      exact continuous_const.continuousOn
    exact CircleIntegrable.continuousOn_mul (hint i) hc
  have hG : ∀ (j : Fin d) (i : ℕ), CircleIntegrable
      (fun ζ => (b j * w ^ ((j : ℕ) - 1 - i)) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro j i
    have hc : ContinuousOn (fun _ : ℂ => b j * w ^ ((j : ℕ) - 1 - i))
        (Metric.sphere 0 |ρ|) := by
      rw [abs_of_nonneg hρ.le]
      exact continuous_const.continuousOn
    exact CircleIntegrable.continuousOn_mul (hint i) hc
  have hinner : ∀ j : Fin d, CircleIntegrable
      (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ :=
    fun j => CircleIntegrable.sum _ (fun i _ => hG j i)
  have hinnerL : ∀ j : Fin d, CircleIntegrable
      (fun ζ => ∑ i ∈ Finset.range (j : ℕ),
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro j
    have heq : Set.EqOn (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (fun ζ => ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp (hinner j)
  have hsum1 : CircleIntegrable
      (fun ζ => ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    have hbase : CircleIntegrable (∑ i ∈ Finset.range d, fun ζ : ℂ =>
        w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ :=
      CircleIntegrable.sum _ (fun i _ => hF i)
    have heq : Set.EqOn (∑ i ∈ Finset.range d, fun ζ : ℂ =>
        w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (fun ζ => ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp hbase
  have hsum2 : CircleIntegrable
      (fun ζ => ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    have hbase : CircleIntegrable (∑ j : Fin d,
        (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))) 0 ρ :=
      CircleIntegrable.sum _ (fun j _ => hinner j)
    have heq : Set.EqOn (∑ j : Fin d,
        (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))))
        (fun ζ => ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp hbase
  rw [circleIntegral.integral_congr hρ0
    (fun ζ _ => wprep_remainder_distrib d b h ζ w),
    circleIntegral.integral_add hsum1 hsum2]
  have eS1 : (∮ ζ in C((0 : ℂ), ρ), ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
      (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
    rw [circleIntegral.integral_fun_sum (fun i hi => hF i)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [circleIntegral.integral_const_mul,
      hmom i (Finset.mem_range.mp hi), mul_zero]
  have eS2 : (∮ ζ in C((0 : ℂ), ρ), ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
      (b j * w ^ ((j : ℕ) - 1 - i)) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
    rw [circleIntegral.integral_fun_sum (fun j _ => hinnerL j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [circleIntegral.integral_fun_sum (fun i _ => hG j i)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [circleIntegral.integral_const_mul,
      hmom i (lt_trans (Finset.mem_range.mp hi) j.is_lt), mul_zero]
  rw [eS1, eS2, add_zero]

/-- One-variable division by a monic polynomial with vanishing moments. -/
private theorem wprep_eq_mul_circleIntegral_of_moments_eq_zero
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0)
    (hmom : ∀ i : ℕ, i < d →
      (∮ ζ in C((0 : ℂ), ρ), h ζ * ζ ^ i /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0)
    (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ρ) :
    h w = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
      ((2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), ρ),
        h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))) := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hCauchy : (∮ ζ in C((0 : ℂ), ρ), (ζ - w)⁻¹ • h ζ)
      = (2 * Real.pi * Complex.I) • h w :=
    hh.circleIntegral_sub_inv_smul hw
  have hwnorm : ‖w‖ < ρ := by
    have h1 : dist w 0 < ρ := Metric.mem_ball.mp hw
    rwa [dist_zero_right] at h1
  have hζw : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ w := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon] at hζ
    linarith
  have hhcont : ContinuousOn h (Metric.sphere 0 ρ) :=
    hh.continuousOn.mono Metric.sphere_subset_closedBall
  have hAsum : Continuous fun ζ : ℂ => ∑ j : Fin d, b j * ζ ^ (j : ℕ) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (continuous_pow _)
  have hAcont : ContinuousOn
      (fun ζ : ℂ => ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      (Metric.sphere 0 ρ) :=
    ((continuous_pow d).add hAsum).continuousOn
  have hsubc : ContinuousOn (fun ζ : ℂ => ζ - w) (Metric.sphere 0 ρ) :=
    (continuous_id.sub continuous_const).continuousOn
  have hQint : CircleIntegrable (fun ζ =>
      (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
        (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))) 0 ρ := by
    have hden : ContinuousOn
        (fun ζ : ℂ => (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))
        (Metric.sphere 0 ρ) := hAcont.mul hsubc
    have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w) ≠ 0 :=
      fun ζ hζ => mul_ne_zero (hb ζ hζ) (sub_ne_zero.mpr (hζw ζ hζ))
    have hcont : ContinuousOn (fun ζ : ℂ =>
        (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
          (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.mul continuous_const.continuousOn ?_
      exact hhcont.div hden hne
    exact hcont.circleIntegrable hρ.le
  have hRint : CircleIntegrable (fun ζ => h ζ *
      (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ := by
    have hQcont : ContinuousOn (fun ζ : ℂ =>
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.div ?_ hsubc ?_
      · exact hAcont.sub continuous_const.continuousOn
      · exact fun ζ hζ => sub_ne_zero.mpr (hζw ζ hζ)
    have hcont : ContinuousOn (fun ζ : ℂ => h ζ *
        (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
        (Metric.sphere 0 ρ) := by
      have hmul := hhcont.mul (hQcont.div hAcont (fun ζ hζ => hb ζ hζ))
      refine hmul.congr fun ζ _ => ?_
      rw [Pi.mul_apply, Pi.div_apply, mul_div_assoc]
    exact hcont.circleIntegrable hρ.le
  have hR := wprep_remainder_integral_eq_zero h ρ hρ hh d b hb hmom w
  have hR0 : (∮ ζ in C((0 : ℂ), ρ), h ζ *
      (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0 := by
    have hEq : Set.EqOn (fun ζ => h ζ *
        (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
        (fun ζ => h ζ *
          (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
            + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
              ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
            (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 ρ) := by
      intro ζ hζ
      change h ζ * (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) = h ζ *
        (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      rw [wprep_poly_div d b ζ w (hζw ζ hζ), mul_div_assoc]
    rw [circleIntegral.integral_congr hρ0 hEq]
    exact hR
  rw [circleIntegral.integral_congr hρ0
    (fun ζ hζ => wprep_split_integrand d b h ζ w (hb ζ hζ) (hζw ζ hζ)),
    circleIntegral.integral_add hQint hRint, hR0, add_zero,
    circleIntegral.integral_const_mul, smul_eq_mul] at hCauchy
  have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  calc h w = (2 * Real.pi * Complex.I)⁻¹ * ((2 * Real.pi * Complex.I) * h w) :=
        (inv_mul_cancel_left₀ h2 _).symm
    _ = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
        ((2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), ρ),
          h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))) := by
        rw [← hCauchy]
        ring

/-- Choice of radii and setup facts. -/
private theorem wprep_setup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0 : E × ℂ))
    {d : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (0 : ℂ))
    (h_order : ∀ᶠ w in 𝓝 (0 : ℂ), f ((0 : E), w) = w ^ d * g w) :
    ∃ r ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r) ∧
      DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ) ∧
      (∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) ∧
      (∀ z : E, ‖z‖ < r →
        DifferentiableOn ℂ (fun ζ => f (z, ζ)) (Metric.closedBall (0 : ℂ) ρ)) := by
  obtain ⟨r, hr0, hfr⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨rg, hrg0, hgr⟩ := hg.exists_ball_analyticOnNhd
  rw [Metric.eventually_nhds_iff] at h_order
  obtain ⟨ε, hε0, hε⟩ := h_order
  have hmin : 0 < min r (min rg ε) := lt_min hr0 (lt_min hrg0 hε0)
  set ρ := min r (min rg ε) / 2 with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρr : ρ < r := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < r := by linarith [min_le_left r (min rg ε), hmin]
  have hρrg : ρ < rg := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < rg := by linarith [min_le_right r (min rg ε), min_le_left rg ε, hmin]
  have hρε : ρ < ε := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < ε := by linarith [min_le_right r (min rg ε), min_le_right rg ε, hmin]
  refine ⟨r, ρ, hρ0, hρr, hfr, ?_, ?_, ?_⟩
  · -- `g` is differentiable on the closed ball of radius `ρ`
    have hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) rg) := hgr.differentiableOn
    have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) rg := by
      intro ζ hζ
      rw [Metric.mem_ball]
      have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      calc dist ζ 0 ≤ ρ := hζ'
        _ < rg := hρrg
    exact hgd.mono hsub
  · -- the order hypothesis holds on the closed ball
    intro ζ hζ
    have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
    have hmem : ζ ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball]
      calc dist ζ 0 ≤ ρ := hζ'
        _ < ε := hρε
    exact hε hmem
  · -- each slice is differentiable on the closed ball
    intro z hz
    have hpair : DifferentiableOn ℂ (fun ζ => (z, ζ)) (Metric.closedBall (0 : ℂ) ρ) :=
      (differentiableOn_const z).prodMk differentiableOn_id
    have hmaps : Set.MapsTo (fun ζ => (z, ζ)) (Metric.closedBall (0 : ℂ) ρ)
        (Metric.ball (0 : E × ℂ) r) := by
      intro ζ hζ
      change (z, ζ) ∈ Metric.ball (0 : E × ℂ) r
      have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      have hζn : ‖ζ‖ ≤ ρ := by simpa using hζ'
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk]
      calc max ‖z‖ ‖ζ‖ ≤ max ‖z‖ ρ := by
            apply max_le_max le_rfl hζn
        _ < r := by
            rw [max_lt_iff]
            exact ⟨hz, hρr⟩
    exact (hfr.differentiableOn.comp hpair hmaps)

/-- The monic polynomial stays nonzero on the circle near `b = 0`. -/
private theorem wprep_monic_ne_zero_eventually
    (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0 := by
  have hcont : Continuous (fun p : (Fin d → ℂ) × ℂ =>
      p.2 ^ d + ∑ j : Fin d, p.1 j * p.2 ^ (j : ℕ)) := by
    refine Continuous.add ?_ (continuous_finsetSum _ fun j _ => ?_)
    · change Continuous ((Prod.snd : (Fin d → ℂ) × ℂ → ℂ) ^ d)
      exact continuous_snd.pow d
    · refine Continuous.mul ?_ ?_
      · exact (continuous_apply j).comp continuous_fst
      · change Continuous ((Prod.snd : (Fin d → ℂ) × ℂ → ℂ) ^ (j : ℕ))
        exact continuous_snd.pow (j : ℕ)
  have hne : ∀ ζ₀ ∈ Metric.sphere (0 : ℂ) ρ, ζ₀ ≠ 0 := by
    intro ζ₀ hζ₀ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hpt : ∀ ζ₀ ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ᶠ p in 𝓝 ((0 : Fin d → ℂ), ζ₀),
        p.2 ^ d + ∑ j : Fin d, p.1 j * p.2 ^ (j : ℕ) ≠ 0 := by
    intro ζ₀ hζ₀
    have hval : ((0 : Fin d → ℂ), ζ₀).2 ^ d +
        ∑ j : Fin d, ((0 : Fin d → ℂ), ζ₀).1 j * ((0 : Fin d → ℂ), ζ₀).2 ^ (j : ℕ)
        ≠ 0 := by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact pow_ne_zero _ (hne ζ₀ hζ₀)
    exact hcont.continuousAt.eventually_ne hval
  exact IsCompact.eventually_forall_of_forall_eventually (isCompact_sphere _ _) hpt

/-- Analyticity of the moment map. -/
private theorem wprep_analyticAt_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) := by
  refine analyticAt_pi_iff.mpr fun m => ?_
  refine wprep_analyticAt_circleIntegral
    (fun p : (E × (Fin d → ℂ)) × ℂ => f (p.1.1, p.2) * p.2 ^ (m : ℕ) /
      (p.2 ^ d + ∑ j : Fin d, p.1.2 j * p.2 ^ (j : ℕ)))
    (0, 0) 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : (ζ₀ ^ d + ∑ j : Fin d, ((0, 0) : E × (Fin d → ℂ)).2 j * ζ₀ ^ (j : ℕ))
      ≠ 0 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact pow_ne_zero _ hζ0
  have hfst1 : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.1) ((0, 0), ζ₀) :=
    analyticAt_fst.comp analyticAt_fst
  have hfst2 : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.2) ((0, 0), ζ₀) :=
    analyticAt_snd.comp analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.2) ((0, 0), ζ₀) :=
    analyticAt_snd
  have hcoord : ∀ j : Fin d, AnalyticAt ℂ
      (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.2 j) ((0, 0), ζ₀) := by
    intro j
    exact ((ContinuousLinearMap.proj j).analyticAt _).comp hfst2
  fun_prop

/-- Analyticity of the quotient integral. -/
private theorem wprep_analyticAt_quotient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    AnalyticAt ℂ (fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2)))
      ((0, 0), 0) := by
  refine wprep_analyticAt_circleIntegral
    (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => f (p.1.1.1, p.2) /
      ((p.2 ^ d + ∑ j : Fin d, p.1.1.2 j * p.2 ^ (j : ℕ)) * (p.2 - p.1.2)))
    ((0, 0), 0) 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : ((ζ₀ ^ d + ∑ j : Fin d, ((0, 0) : E × (Fin d → ℂ)).2 j * ζ₀ ^ (j : ℕ))
      * (ζ₀ - (((0, 0), 0) : (E × (Fin d → ℂ)) × ℂ).2)) ≠ 0 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
    exact mul_ne_zero (pow_ne_zero _ hζ0) hζ0
  have h111 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.1)
      (((0, 0), 0), ζ₀) :=
    analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  have h112 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have h12 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd.comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd
  have hcoord : ∀ j : Fin d, AnalyticAt ℂ
      (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.2 j) (((0, 0), 0), ζ₀) := by
    intro j
    exact ((ContinuousLinearMap.proj j).analyticAt _).comp h112
  fun_prop

/-- Analyticity of the linearized moment map along a line. -/
private theorem wprep_analyticAt_moment_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    (α : Fin d → ℂ) :
    AnalyticAt ℂ (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (0, ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 := by
  refine analyticAt_pi_iff.mpr fun m => ?_
  refine wprep_analyticAt_circleIntegral
    (fun q : ℂ × ℂ => f (0, q.2) * q.2 ^ (m : ℕ) *
      (∑ j : Fin d, α j * q.2 ^ (j : ℕ)) /
      (q.2 ^ d * (q.2 ^ d + ∑ j : Fin d, (q.1 • α) j * q.2 ^ (j : ℕ))))
    0 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : (ζ₀ ^ d * (ζ₀ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ₀ ^ (j : ℕ)))
      ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hζ0) (pow_ne_zero _ hζ0)
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) (0, ζ₀) := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) (0, ζ₀) := analyticAt_snd
  have hsmul : ∀ j : Fin d, AnalyticAt ℂ
      (fun q : ℂ × ℂ => (q.1 • α) j) (0, ζ₀) := by
    intro j
    have e : (fun q : ℂ × ℂ => (q.1 • α) j) = (fun q : ℂ × ℂ => q.1 • α j) := by
      funext q
      exact Pi.smul_apply _ _ _
    rw [e]
    exact analyticAt_fst.smul analyticAt_const
  fun_prop

/-- Base values of the moments vanish. -/
private theorem wprep_moment_base_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) = 0 := by
  funext m
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hEq : Set.EqOn (fun ζ => f (0, ζ) * ζ ^ (m : ℕ) / ζ ^ d)
      (fun ζ => g ζ * ζ ^ (d + (m : ℕ)) / ζ ^ d)
      (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    change f (0, ζ) * ζ ^ (m : ℕ) / ζ ^ d = g ζ * ζ ^ (d + (m : ℕ)) / ζ ^ d
    rw [hfg ζ hmem]
    ring
  rw [circleIntegral.integral_congr hρ0 hEq]
  exact wprep_circleIntegral_pow_ratio_eq_zero g ρ hρ hg d (d + (m : ℕ))
    (Nat.le_add_right _ _)

/-- Base value of the quotient integral. -/
private theorem wprep_quotient_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C((0 : ℂ), ρ), f (0, ζ) /
      ((ζ ^ d + ∑ j : Fin d, ((0 : E × (Fin d → ℂ)).2) j * ζ ^ (j : ℕ)) *
        (ζ - 0))) = g 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  simp only [Prod.snd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    sub_zero]
  have hEq : Set.EqOn (fun ζ => f (0, ζ) / (ζ ^ d * ζ))
      (fun ζ => g ζ * ζ ^ 0 / ζ ^ 1)
      (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    have hζ0 : ζ ≠ 0 := by
      intro hcon
      rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
      linarith
    have hpow : ζ ^ d ≠ 0 := pow_ne_zero _ hζ0
    change f (0, ζ) / (ζ ^ d * ζ) = g ζ * ζ ^ 0 / ζ ^ 1
    rw [hfg ζ hmem]
    field_simp
  rw [circleIntegral.integral_congr hρ0 hEq,
    wprep_circleIntegral_pow_ratio_eq_two_pi_I g ρ hρ hg 1 0 rfl,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- Each central slice of `f` is differentiable on the closed disc. -/
private theorem wprep_slice_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {r ρ : ℝ} (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    DifferentiableOn ℂ (fun ζ : ℂ => f ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) := by
  have hpair : DifferentiableOn ℂ (fun ζ : ℂ => ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) :=
    (differentiableOn_const (0 : E)).prodMk differentiableOn_id
  have hmaps : Set.MapsTo (fun ζ : ℂ => ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) (Metric.ball (0 : E × ℂ) r) := by
    intro ζ hζ
    have hζn : ‖ζ‖ ≤ ρ := by
      have h1 : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      simpa using h1
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
    exact lt_of_le_of_lt hζn hρr
  exact hfball.differentiableOn.comp hpair hmaps

/-- Coordinate form of the vanishing base moments. -/
private theorem wprep_moment_base_zero_coord
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (m : Fin d) :
    (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) / ζ ^ d) = 0 := by
  have hbase := wprep_moment_base_zero (E := E) hρ hg hfg (f := f) (d := d)
  have hm := congrFun hbase m
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hm
  exact hm

/-- Pointwise polynomial identity for the moment difference. -/
private theorem wprep_moment_pointwise
    (d : ℕ) (α : Fin d → ℂ) (t ζ : ℂ)
    (hζ : ζ ^ d ≠ 0)
    (hP : ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ) ≠ 0)
    (a : ℂ) (m : ℕ) :
    a * ζ ^ m / (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)) - a * ζ ^ m / ζ ^ d
      = (-t) * (a * ζ ^ m * (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) := by
  have hPs : ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)
      = ζ ^ d + t * ∑ j : Fin d, α j * ζ ^ (j : ℕ) := by
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hPs] at hP ⊢
  field_simp
  ring

/-- Value of the linearized map at `t = 0`. -/
private theorem wprep_moment_line_value_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) (m : Fin d) :
    (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ))))
      = ∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) := by
  have hb0 : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, (0 : Fin d → ℂ) j * ζ ^ (j : ℕ) ≠ 0 := by
    intro ζ hζ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hint : ∀ j : Fin d, CircleIntegrable
      (fun ζ => α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) 0 ρ := by
    intro j
    have hmj := wprep_moment_integrable g ρ hρ hg d 0 hb0 ((m : ℕ) + (j : ℕ))
    have hmj' : CircleIntegrable
        (fun ζ => g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) 0 ρ := by
      simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] using hmj
    have hc : ContinuousOn (fun _ : ℂ => α j) (Metric.sphere 0 |ρ|) :=
      continuous_const.continuousOn
    have hmj2 := CircleIntegrable.continuousOn_mul hmj' hc
    have heq : Set.EqOn ((fun _ : ℂ => α j) *
        (fun ζ => g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
        (fun ζ => α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Pi.mul_apply]
    exact (circleIntegrable_congr heq).mp hmj2
  have hterm : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ)))
      = ∑ j : Fin d, α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    have hζd : ζ ^ d ≠ 0 := by
      apply pow_ne_zero _ _
      intro hcon
      rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
      linarith
    have hP0 : ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ) = ζ ^ d := by
      simp only [Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
        add_zero]
    rw [hP0, hfg ζ hmem, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    field_simp
  have hEq : Set.EqOn
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ))))
      (fun ζ => ∑ j : Fin d, α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
      (Metric.sphere (0 : ℂ) ρ) := hterm
  rw [circleIntegral.integral_congr hρ.le hEq,
    circleIntegral.integral_fun_sum (fun j _ => hint j)]
  exact Finset.sum_congr rfl fun j _ =>
    circleIntegral.integral_const_mul _ _ _ _

/-- The moment line equals a scalar multiple of the linearized map near `t = 0`. -/
private theorem wprep_moment_line_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α))
      =ᶠ[𝓝 (0 : ℂ)] ((fun t : ℂ => -t) • (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))))) := by
  have hlim : Filter.Tendsto (fun t : ℂ => t • α) (𝓝 (0 : ℂ))
      (𝓝 (0 : Fin d → ℂ)) := by
    have hca : ContinuousAt (fun t : ℂ => t • α) (0 : ℂ) :=
      (continuous_id.smul continuous_const).continuousAt
    have h1 : Filter.Tendsto (fun t : ℂ => t • α) (𝓝 (0 : ℂ))
        (𝓝 ((0 : ℂ) • α)) := hca.tendsto
    rwa [zero_smul] at h1
  have hslice := wprep_slice_differentiableOn (E := E) hρr hfball (f := f)
  filter_upwards [hlim.eventually (wprep_monic_ne_zero_eventually d ρ hρ)]
    with t ht
  funext m
  have hb0 : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, (0 : Fin d → ℂ) j * ζ ^ (j : ℕ) ≠ 0 := by
    intro ζ hζ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hA : CircleIntegrable
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))) 0 ρ :=
    wprep_moment_integrable _ ρ hρ hslice d (t • α) ht m
  have hB : CircleIntegrable
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) / ζ ^ d) 0 ρ := by
    have hB' := wprep_moment_integrable (fun ζ => f ((0 : E), ζ)) ρ hρ hslice
      d 0 hb0 m
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero] using hB'
  have h0m := wprep_moment_base_zero_coord (E := E) hρ hg hfg (f := f) m
  have hsub := circleIntegral.integral_sub hA hB
  rw [h0m, sub_zero] at hsub
  change (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) /
      (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))
    = (-t) • (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))))
  rw [smul_eq_mul, ← circleIntegral.integral_const_mul, ← hsub]
  apply circleIntegral.integral_congr hρ.le
  intro ζ hζ
  have hζd : ζ ^ d ≠ 0 := by
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  exact wprep_moment_pointwise d α t ζ hζd (ht ζ hζ) _ _

/-- Derivative of the moment map along a line through the base point. -/
private theorem wprep_hasDerivAt_moment_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    HasDerivAt (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α))
      (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) 0 := by
  have hN : AnalyticAt ℂ (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 :=
    wprep_analyticAt_moment_line hρ hρr hfball α
  have hNder := hN.differentiableAt.hasDerivAt
  have hscalar : HasDerivAt (fun t : ℂ => -t) (-1 : ℂ) (0 : ℂ) := by
    have h := (hasDerivAt_id (0 : ℂ)).neg
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rfl
  have hsmul := hscalar.smul hNder
  have hEq := wprep_moment_line_eventuallyEq hρ hρr hfball hg hfg α
  simp only [neg_zero] at hsmul
  have e1 : (0 : ℂ) • deriv (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 = 0 := by
    simp
  rw [e1, zero_add] at hsmul
  have hderiv : ((-1 : ℂ) • ((fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0))
      = (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) := by
    funext m
    change (-1 : ℂ) • (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ)))) = _
    rw [wprep_moment_line_value_zero (E := E) hρ hg hfg (f := f) α m]
    simp
  rw [hderiv] at hsmul
  exact hsmul.congr_of_eventuallyEq hEq

/-- Formula for the Jacobian applied to a vector. -/
private theorem wprep_jacobian_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α)
      = (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) := by
  have hG : AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    wprep_analyticAt_moment hρ hρr hfball
  have hGfd := hG.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℂ => ((0 : E), t • α))
      ((ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α) 0 := by
    have hbase : HasDerivAt (fun y : ℂ => id y • ((0 : E), α))
        ((1 : ℂ) • ((0 : E), α)) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const _
    have hval : ((1 : ℂ) • ((0 : E), (α : Fin d → ℂ)))
        = (ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α := by
      simp
    rw [hval] at hbase
    refine hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have hy : ((0 : E), (0 : Fin d → ℂ)) = ((0 : E), (0 : ℂ) • α) :=
    Prod.ext rfl (by simp)
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (hl := hGfd) (hf := hline)
    (hy := hy)
  have hfun : ((fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ∘
      (fun t : ℂ => ((0 : E), t • α)))
      =ᶠ[𝓝 (0 : ℂ)] (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α)) :=
    Filter.Eventually.of_forall fun t => rfl
  have hcomp2 := hcomp.congr_of_eventuallyEq hfun
  have hN11 := wprep_hasDerivAt_moment_line hρ hρr hfball hg hfg α
  have heq := hcomp2.unique hN11
  rw [ContinuousLinearMap.comp_apply]
  exact heq

/-- Injectivity of an anti-triangular moment matrix. -/
private theorem wprep_jacobian_injective
    {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hg0 : g (0 : ℂ) ≠ 0)
    (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (hform : ∀ α : Fin d → ℂ, L α = fun m : Fin d => -∑ j : Fin d, α j *
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) :
    Function.Injective L := by
  intro α β hab
  have hsub : L (α - β) = 0 := by
    rw [map_sub, hab, sub_self]
  have hcoord : ∀ m : Fin d, ∑ j : Fin d, (α - β) j *
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) = 0 := by
    intro m
    have hm := congrFun hsub m
    rw [hform (α - β)] at hm
    simpa only [Pi.zero_apply, neg_eq_zero] using hm
  have hc_ge : ∀ k : ℕ, d ≤ k →
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ d) = 0 :=
    fun k hk => wprep_circleIntegral_pow_ratio_eq_zero g ρ hρ hg d k hk
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · funext j
    exact Fin.elim0 j
  · have hc_sub : (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ (d - 1) / ζ ^ d)
        = 2 * Real.pi * Complex.I * g 0 :=
      wprep_circleIntegral_pow_ratio_eq_two_pi_I g ρ hρ hg d (d - 1) (by omega)
    have hc0 : 2 * Real.pi * Complex.I * g (0 : ℂ) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero hg0
    have key : ∀ n : ℕ, ∀ j : Fin d, (j : ℕ) = n → (α - β) j = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro j hj
        have hmj : ((Fin.rev j : Fin d) : ℕ) = d - ((j : ℕ) + 1) :=
          Fin.val_rev _
        have hmsum : ((Fin.rev j : Fin d) : ℕ) + (j : ℕ) = d - 1 := by
          omega
        have hrow := hcoord (Fin.rev j)
        have h0 : ∀ i ∈ Finset.univ, i ≠ j → (α - β) i *
            (∮ ζ in C((0 : ℂ), ρ),
              g ζ * ζ ^ (((Fin.rev j : Fin d) : ℕ) + (i : ℕ)) / ζ ^ d) = 0 := by
          intro i _ hii
          by_cases hlt : (i : ℕ) < (j : ℕ)
          · have hi0 := ih _ (lt_of_lt_of_le hlt hj.le) i rfl
            rw [hi0, zero_mul]
          · have hji : (j : ℕ) < (i : ℕ) := by
              have hne : (i : ℕ) ≠ (j : ℕ) :=
                fun h => hii (Fin.val_injective h)
              omega
            have hge : d ≤ ((Fin.rev j : Fin d) : ℕ) + (i : ℕ) := by
              omega
            rw [hc_ge _ hge, mul_zero]
        rw [Finset.sum_eq_single j h0 (by simp)] at hrow
        rw [hmsum, hc_sub] at hrow
        exact (mul_eq_zero.mp hrow).resolve_right hc0
    have h0 : α - β = 0 := by
      funext j
      exact key _ j rfl
    exact sub_eq_zero.mp h0

/-- Invertibility of the partial Jacobian in the `b` variable. -/
private theorem wprep_jacobian_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hg0 : g (0 : ℂ) ≠ 0)
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)).IsInvertible := by
  have hform : ∀ α : Fin d → ℂ,
      ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α)
        = (fun m : Fin d => -∑ j : Fin d, α j *
          (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) :=
    fun α => wprep_jacobian_apply hρ hρr hfball hg hfg α
  have hinj : Function.Injective
      ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ))) :=
    wprep_jacobian_injective hρ hg hg0 _ hform
  have hinj' : Function.Injective
      (((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) :
        (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) := hinj
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj').toContinuousLinearEquiv, ?_⟩
  ext x
  simp only [ContinuousLinearEquiv.coe_coe,
    LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.coe_ofInjectiveEndo, ContinuousLinearMap.coe_coe]

/-- The implicit coefficient map. -/
private theorem wprep_implicit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ}
    {d : ℕ} {g : ℂ → ℂ} (hg0 : g (0 : ℂ) ≠ 0)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    (hgball : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    ∃ ψ : E → (Fin d → ℂ), ψ 0 = 0 ∧ AnalyticAt ℂ ψ 0 ∧
      ∀ᶠ z in 𝓝 (0 : E),
        (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
          ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
            (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (z, ψ z) = 0 := by
  have := FiniteDimensional.complete ℂ E
  have hG : AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    wprep_analyticAt_moment hρ hρr hfball
  have hGc : ContDiffAt ℂ ω (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    hG.contDiffAt
  have hJ : (fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)).IsInvertible :=
    wprep_jacobian_isInvertible hρ hρr hfball hgball hg0 hfg
  refine ⟨hGc.implicitFunction (by simp) hJ, ?_, ?_, ?_⟩
  · exact hGc.implicitFunction_apply_self (by simp) hJ
  · exact (hGc.contDiffAt_implicitFunction (by simp) hJ).analyticAt
  · have hev := hGc.eventually_apply_implicitFunction (by simp) hJ
    have hbase := wprep_moment_base_zero (E := E) hρ hgball hfg (f := f)
      (d := d)
    filter_upwards [hev] with z hz
    rw [hz]
    exact hbase

/--
Let `E` be finite-dimensional over `ℂ`, `f : E × ℂ → ℂ` analytic at `0` with `f (0, w)=w^d g w`
near `0` for analytic `g`, `g 0 ≠ 0`. Then near `0`, `f p = u p * (p.2^d + ∑ j, a_j p.1 *
p.2^(j:ℕ))` for analytic `a_j : E → ℂ`, `a_j 0=0` and unit `u`, `u 0≠0`. Source: Weierstrass
preparation theorem in several complex variables; see Hörmander; Lean is finite-dimensional E × ℂ
product form, order d slice factorization w^d g w, Weierstrass polynomial with vanishing
coefficients and unit u, local open U, fixed field ℂ specialization.

Proves `Wanted` entry `weierstrass_preparation`.
-/
theorem weierstrass_preparation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0 : E × ℂ))
    {d : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (0 : ℂ)) (hg0 : g (0 : ℂ) ≠ 0)
    (h_order : ∀ᶠ w in 𝓝 (0 : ℂ), f ((0 : E), w) = w ^ d * g w) :
    ∃ (a : Fin d → E → ℂ) (u : E × ℂ → ℂ),
      (∀ j, AnalyticAt ℂ (a j) (0 : E)) ∧
      (∀ j, a j (0 : E) = 0) ∧
      AnalyticAt ℂ u (0 : E × ℂ) ∧ u (0 : E × ℂ) ≠ 0 ∧
      ∃ U : Set (E × ℂ), IsOpen U ∧ (0 : E × ℂ) ∈ U ∧
        ∀ p ∈ U, f p = u p * (p.2 ^ d + ∑ j : Fin d, a j p.1 * p.2 ^ (j : ℕ)) := by
  obtain ⟨r, ρ, hρ, hρr, hfball, hgball, hfg, hslice⟩ :=
    wprep_setup hf hg h_order
  obtain ⟨ψ, hψ0, hψan, hψvan⟩ :=
    wprep_implicit hg0 hρ hρr hfball hgball hfg
  have hψcont : ContinuousAt ψ (0 : E) := hψan.continuousAt
  have hlim : Filter.Tendsto ψ (𝓝 (0 : E)) (𝓝 (0 : Fin d → ℂ)) := by
    have h1 : Filter.Tendsto ψ (𝓝 (0 : E)) (𝓝 (ψ (0 : E))) :=
      hψcont.tendsto
    rwa [hψ0] at h1
  have hnonvan : ∀ᶠ z in 𝓝 (0 : E), ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, ψ z j * ζ ^ (j : ℕ) ≠ 0 :=
    hlim.eventually (wprep_monic_ne_zero_eventually d ρ hρ)
  have hr0 : 0 < r := lt_trans hρ hρr
  have hball : ∀ᶠ z in 𝓝 (0 : E), ‖z‖ < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr0] with z hz
    simpa using hz
  have hcomb := hψvan.and (hnonvan.and hball)
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ0, hδ⟩ := hcomb
  have hQ : AnalyticAt ℂ (fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2)))
      ((0, 0), 0) :=
    wprep_analyticAt_quotient hρ hρr hfball
  have hψfst : AnalyticAt ℂ (ψ ∘ fun p : E × ℂ => p.1) (0 : E × ℂ) :=
    AnalyticAt.comp (g := ψ) (f := fun p : E × ℂ => p.1) (x := (0 : E × ℂ))
      hψan analyticAt_fst
  have hΦraw := (analyticAt_fst.prod hψfst).prod analyticAt_snd
  have hΦ : AnalyticAt ℂ (fun p : E × ℂ => ((p.1, ψ p.1), p.2))
      (0 : E × ℂ) := by
    refine hΦraw.congr (Filter.Eventually.of_forall fun p => ?_)
    rfl
  have hΦ0 : ((fun p : E × ℂ => ((p.1, ψ p.1), p.2)) (0 : E × ℂ))
      = ((0, 0), 0) := by
    simp [hψ0]
  have hQu : AnalyticAt ℂ ((fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2))) ∘
      (fun p : E × ℂ => ((p.1, ψ p.1), p.2))) (0 : E × ℂ) :=
    hQ.comp_of_eq hΦ hΦ0
  have hu_an : AnalyticAt ℂ (fun p : E × ℂ =>
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
          ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))))
      (0 : E × ℂ) := by
    have hconst : AnalyticAt ℂ (fun _ : E × ℂ => (2 * Real.pi * Complex.I)⁻¹)
        (0 : E × ℂ) := analyticAt_const
    have hmul := hconst.mul hQu
    refine hmul.congr (Filter.Eventually.of_forall fun p => ?_)
    rfl
  have hu0val : (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) /
        ((ζ ^ d + ∑ j : Fin d, ψ (0 : E) j * ζ ^ (j : ℕ)) * (ζ - (0 : ℂ))))
      = g (0 : ℂ) := by
    have hbase := wprep_quotient_base (E := E) hρ hgball hfg (f := f) (d := d)
    rw [hψ0]
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Prod.snd_zero] using hbase
  refine ⟨fun j z => ψ z j,
    fun p => (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))),
    fun j => analyticAt_pi_iff.mp hψan j,
    fun j => by simp [hψ0],
    hu_an, ?_, Metric.ball (0 : E) δ ×ˢ Metric.ball (0 : ℂ) ρ, ?_, ?_, ?_⟩
  · -- `u 0 = g 0 ≠ 0`
    have hu0 : (fun p : E × ℂ => (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
          ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))))
        (0 : E × ℂ) ≠ 0 := by
      have e := hu0val
      simp only [Prod.fst_zero, Prod.snd_zero] at e ⊢
      rw [e]
      exact hg0
    exact hu0
  · exact IsOpen.prod Metric.isOpen_ball Metric.isOpen_ball
  · exact ⟨Metric.mem_ball_self hδ0, Metric.mem_ball_self hρ⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have h1 : ‖p.1‖ < δ := by
      rwa [Metric.mem_ball, dist_zero_right] at hp1
    have hzδ : p.1 ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact h1
    obtain ⟨hi, hii, hiii⟩ := hδ hzδ
    have hmom : ∀ i : ℕ, i < d →
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) * ζ ^ i /
          (ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ))) = 0 := by
      intro i hii2
      have hm := congrFun hi ⟨i, hii2⟩
      simpa using hm
    have hfac := wprep_eq_mul_circleIntegral_of_moments_eq_zero
      (fun ζ => f (p.1, ζ)) ρ hρ (hslice p.1 hiii) d (ψ p.1) hii hmom p.2 hp2
    have hp12 : p = (p.1, p.2) := Prod.mk.eta.symm
    rw [hp12, mul_comm]
    exact hfac

end MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

end

section

open Filter Set
open scoped BigOperators Polynomial Topology

namespace PlanarSources

noncomputable def plane : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toLinearEquiv.toLinearMap.comp
    ((LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toLinearEquiv.toLinearMap)

theorem plane_injective : Function.Injective plane :=
  Complex.equivRealProdCLM.symm.injective.comp <|
    (LinearEquiv.finTwoArrow ℝ ℝ).injective.comp <|
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).injective

theorem plane_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖plane v‖ = ‖v‖ := by
  have hs : ‖plane v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, PiLp.norm_sq_eq_of_L2, Complex.normSq_apply, Fin.sum_univ_two]
    change v 0 * v 0 + v 1 * v 1 = _
    simp [sq, abs_mul_abs_self]
  nlinarith [norm_nonneg (plane v), norm_nonneg v]

theorem plane_isometry : Isometry plane := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, plane_norm]

theorem plane_conj_div (z : ℂ) (q : ℝ) :
    starRingEnd ℂ (((q / ‖z‖ ^ (2 : ℝ) : ℝ) : ℂ) * z) = (q : ℂ) / z := by
  rw [map_mul, Complex.conj_ofReal, div_eq_mul_inv (q : ℂ), Complex.inv_def]
  rw [Real.rpow_two, Complex.sq_norm, div_eq_mul_inv, Complex.ofReal_mul]
  ring

theorem rational_zero_set_finite {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ)
    (ha : Function.Injective a) (q : Fin n → ℂ) (hq : ∀ i, q i ≠ 0) :
    Set.Finite {z : ℂ | (∀ i, z ≠ a i) ∧ ∑ i, q i / (z - a i) = 0} := by
  classical
  let numerator : ℂ[X] := ∑ i : Fin n, Polynomial.C (q i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j))
  have hne : numerator ≠ 0 := by
    let i : Fin n := ⟨0, hn⟩
    intro hz
    have hEval : numerator.eval (a i) =
        q i * ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
      simp only [numerator, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
          (sub_self (a i)), mul_zero]
      · simp
    rw [hz, Polynomial.eval_zero] at hEval
    exact (mul_ne_zero (hq i) (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun hij => (Finset.mem_erase.mp hj).1 (ha hij).symm)) hEval.symm
  apply (numerator.finite_setOfPred_isRoot hne).subset
  intro z hz
  obtain ⟨hz, hsum⟩ := hz
  change numerator.eval z = 0
  calc
    numerator.eval z = ∑ i : Fin n, (∏ j : Fin n, (z - a j)) * (q i / (z - a i)) := by
      simp only [numerator, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      field_simp [sub_ne_zero.mpr (hz i)]
    _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]

theorem logarithmic_isolated {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hp : Function.Injective p)
    (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (c : EuclideanSpace ℝ (Fin 2)) :
    ∀ᶠ x in 𝓝[≠] c, ¬ ((∀ i, x ≠ p i) ∧
        ∑ i, (q i / ‖x - p i‖ ^ (2 : ℝ)) • (x - p i) = 0) := by
  let a : Fin n → ℂ := plane ∘ p
  let S : Set ℂ := {z | (∀ i, z ≠ a i) ∧ ∑ i, (q i : ℂ) / (z - a i) = 0}
  have hS : S.Finite := rational_zero_set_finite (by omega) a
    (plane_injective.comp hp) (fun i => q i) (fun i => by exact_mod_cast (hq i).ne')
  have hfinite : (plane ⁻¹' S).Finite := hS.preimage plane_injective.injOn
  have hclosed : IsClosed (plane ⁻¹' S \ {c}) := hfinite.sdiff.isClosed
  have hh := hclosed.isOpen_compl.mem_nhds (x := c) (by simp)
  filter_upwards [nhdsWithin_le_nhds hh, self_mem_nhdsWithin] with x hx hxc hcrit
  apply hx
  refine ⟨⟨fun i hi => hcrit.1 i (plane_injective hi), ?_⟩, hxc⟩
  have H := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => starRingEnd ℂ (plane v)) hcrit.2
  change starRingEnd ℂ (plane (∑ i, _)) = starRingEnd ℂ (plane 0) at H
  rw [map_sum, map_sum, map_zero, map_zero] at H
  simpa only [a, Function.comp_apply, map_smul, Complex.real_smul,
    ← plane_norm (x - _), plane_conj_div, map_sub] using H


end PlanarSources

end

section

open Filter Set Asymptotics
open scoped BigOperators Topology

namespace PlanarSources

structure CriticalLevelData {n : ℕ} (s : ℝ) (a b : Fin n → ℂ) (q : Fin n → ℝ) (C : ℂ)
    (z w : ℂ) (Y : Fin n → ℂ) : Prop where
  z_ne : ∀ i, z ≠ a i
  w_ne : ∀ i, w ≠ b i
  size : ∀ i, ‖Y i‖ = q i * ‖z - a i‖ ^ s * ‖w - b i‖ ^ s
  level : ∑ i, Y i = C
  left : ∑ i, Y i / (z - a i) = 0
  right : ∑ i, Y i / (w - b i) = 0

theorem CriticalLevelData.swap {n : ℕ} {s : ℝ} {a b : Fin n → ℂ} {q : Fin n → ℝ} {C z w : ℂ}
    {Y : Fin n → ℂ} (h : CriticalLevelData s a b q C z w Y) :
    CriticalLevelData s b a q C w z Y := by
  refine ⟨h.w_ne, h.z_ne, fun i => ?_, h.level, h.right, h.left⟩
  rw [h.size, mul_right_comm]

theorem CriticalLevelData.left_weighted {n : ℕ} {s : ℝ} {a b : Fin n → ℂ} {q : Fin n → ℝ}
    {C z w : ℂ} {Y : Fin n → ℂ} (h : CriticalLevelData s a b q C z w Y) :
    C = -(∑ i, a i * (Y i / (z - a i))) := by
  calc
    C = ∑ i, (z - a i) * (Y i / (z - a i)) := by
      rw [← h.level]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [sub_ne_zero.mpr (h.z_ne i)]
    _ = -(∑ i, a i * (Y i / (z - a i))) := by
      rw [Finset.sum_congr rfl (fun i _ => sub_mul z (a i) (Y i / (z - a i)))]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.left, mul_zero, zero_sub]

theorem CriticalLevelData.left_eliminate {n : ℕ} {s : ℝ} {a b : Fin n → ℂ} {q : Fin n → ℝ}
    {C z w : ℂ} {Y : Fin n → ℂ} (h : CriticalLevelData s a b q C z w Y) (j : Fin n) :
    (∑ i ∈ Finset.univ.erase j, Y i * ((z - a i)⁻¹ - (z - a j)⁻¹)) = -(C / (z - a j)) := by
  classical
  rw [← add_zero (∑ i ∈ Finset.univ.erase j, _), ← show Y j * ((z - a j)⁻¹ - (z - a j)⁻¹) = 0 by simp,
    Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hleft := h.left
  simp only [div_eq_mul_inv] at hleft ⊢
  rw [hleft, h.level, zero_sub]

section Limits

variable {ι : Type*} {l : Filter ι} {z : ι → ℂ} {v a : ℂ}

private theorem norm_sub_escape (hz : Tendsto (fun x => ‖z x‖) l atTop) (a : ℂ) :
    Tendsto (fun x => ‖z x - a‖) l atTop := by
  refine tendsto_atTop_mono' l (.of_forall fun x => ?_)
    (tendsto_atTop_add_const_right _ (-‖a‖) hz)
  have h := norm_add_le (z x - a) a
  rw [sub_add_cancel] at h
  linarith

private theorem norm_sub_rpow_finite (hz : Tendsto z l (𝓝 v)) (hv : v ≠ a) (s : ℝ) :
    Tendsto (fun x => ‖z x - a‖ ^ s) l (𝓝 (‖v - a‖ ^ s)) := by
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)))).tendsto.comp
    (hz.sub (tendsto_const_nhds (x := a))).norm

private theorem norm_sub_rpow_pole_neg (hz : Tendsto z l (𝓝 a))
    (hza : ∀ᶠ x in l, z x ≠ a) {s : ℝ} (hs : s < 0) :
    Tendsto (fun x => ‖z x - a‖ ^ s) l atTop := by
  have hz0 : Tendsto (fun x => ‖z x - a‖) l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa only [sub_self, norm_zero] using (hz.sub (tendsto_const_nhds (x := a))).norm,
      hza.mono fun x hx => norm_pos_iff.mpr (sub_ne_zero.mpr hx)⟩
  exact (tendsto_rpow_neg_nhdsGT_zero hs).comp hz0

private theorem norm_sub_rpow_escape_neg (hz : Tendsto (fun x => ‖z x‖) l atTop) (a : ℂ)
    {s : ℝ} (hs : s < 0) : Tendsto (fun x => ‖z x - a‖ ^ s) l (𝓝 0) := by
  simpa only [neg_neg, Function.comp_def] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp (norm_sub_escape hz a)

private theorem tendsto_onePoint_cases {p : OnePoint ℂ}
    (hz : Tendsto (fun x => (z x : OnePoint ℂ)) l (𝓝 p)) :
    (∃ v : ℂ, Tendsto z l (𝓝 v)) ∨ Tendsto (fun x => ‖z x‖) l atTop := by
  induction p using OnePoint.rec with
  | infty =>
      right
      apply tendsto_norm_cocompact_atTop.comp
      rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
      exact hz
  | coe v =>
      left
      exact ⟨v, by rwa [← OnePoint.comap_coe_nhds, tendsto_comap_iff]⟩

private theorem not_escape_of_bigO_one {g : ι → ℂ} [l.NeBot]
    (h : g =O[l] (fun _ => (1 : ℝ))) (h' : Tendsto (fun x => ‖g x‖) l atTop) : False := by
  obtain ⟨M, _, hM⟩ := h.exists_nonneg
  have hlow := h'.eventually_gt_atTop M
  obtain ⟨x, hx, hx'⟩ := (hM.bound.and hlow).exists
  simp only [norm_one, mul_one] at hx
  exact (not_lt_of_ge hx) hx'

private theorem bigO_one_sum {J : Type*} {g : J → ι → ℂ} (T : Finset J)
    (hg : ∀ j ∈ T, g j =O[l] (fun _ => (1 : ℝ))) :
    (fun x => ∑ j ∈ T, g j x) =O[l] (fun _ => (1 : ℝ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isBigO_zero (fun _ : ι => (1 : ℝ)) l (E' := ℂ)
  | insert j T hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hg j (Finset.mem_insert_self ..)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

end Limits

section LevelLimits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ} {a b : Fin n → ℂ} {q : Fin n → ℝ}
  {s : ℝ} {C : ℂ} {z w : ι → ℂ} {Y : ι → Fin n → ℂ}

omit [l.NeBot] in
private theorem eventually_abs_weight_limit
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t)) (i : Fin n)
    {A B : ℝ} (hz : Tendsto (fun t => ‖z t - a i‖ ^ s) l (𝓝 A))
    (hw : Tendsto (fun t => ‖w t - b i‖ ^ s) l (𝓝 B)) :
    Tendsto (fun t => ‖Y t i‖) l (𝓝 (q i * A * B)) := by
  exact ((tendsto_const_nhds.mul hz).mul hw).congr' (h.mono fun t h => (h.size i).symm)

omit [l.NeBot] in
private theorem eventually_abs_weight_escape
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t)) (i : Fin n)
    (hq : 0 < q i) {B : ℝ} (hB : 0 < B)
    (hz : Tendsto (fun t => ‖z t - a i‖ ^ s) l atTop)
    (hw : Tendsto (fun t => ‖w t - b i‖ ^ s) l (𝓝 B)) :
    Tendsto (fun t => ‖Y t i‖) l atTop := by
  exact ((hz.const_mul_atTop hq).atTop_mul_pos hB hw).congr' (h.mono fun t h => (h.size i).symm)

omit [l.NeBot] in
private theorem single_term_bigO_of_sum {g : ι → Fin n → ℂ} {D : ι → ℂ} (i : Fin n)
    (hD : D =O[l] (fun _ => (1 : ℝ))) (hsum : ∀ᶠ t in l, ∑ j, g t j = D t)
    (hrest : ∀ j, j ≠ i → (fun t => g t j) =O[l] (fun _ => (1 : ℝ))) :
    (fun t => g t i) =O[l] (fun _ => (1 : ℝ)) := by
  classical
  have H := hD.sub <| bigO_one_sum (Finset.univ.erase i) fun j hj => hrest j (Finset.mem_erase.mp hj).1
  refine H.congr' (hsum.mono fun t ht => ?_) EventuallyEq.rfl
  change D t - (∑ j ∈ Finset.univ.erase i, g t j) = g t i
  rw [← ht, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_left]

omit [l.NeBot] in
private theorem critical_y_bounded_away_from_poles {v u : ℂ} (hz : Tendsto z l (𝓝 v))
    (hw : Tendsto w l (𝓝 u))
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t)) (i : Fin n)
    (ha : v ≠ a i) (hb : u ≠ b i) : (fun t => Y t i) =O[l] (fun _ => (1 : ℝ)) := by
  rw [← isBigO_norm_left]
  exact (eventually_abs_weight_limit h i (norm_sub_rpow_finite hz ha s)
    (norm_sub_rpow_finite hw hb s)).isBigO_one ℝ

private theorem no_negative_exponent_pole_at_finite (hs : s < 0)
    (ha : Function.Injective a) (hb : Function.Injective b) (hq : ∀ i, 0 < q i)
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t))
    {i : Fin n} (hz : Tendsto z l (𝓝 (a i))) {u : ℂ} (hw : Tendsto w l (𝓝 u)) : False := by
  classical
  have hzpow := norm_sub_rpow_pole_neg hz (h.mono fun t ht => ht.z_ne i) hs
  have hlarge : Tendsto (fun t => ‖Y t i‖) l atTop := by
    by_cases hui : u = b i
    · subst u
      have hwpow := norm_sub_rpow_pole_neg hw (h.mono fun t ht => ht.w_ne i) hs
      exact ((hzpow.const_mul_atTop (hq i)).atTop_mul_atTop₀ hwpow).congr'
        (h.mono fun t ht => (ht.size i).symm)
    · exact eventually_abs_weight_escape h i (hq i) (Real.rpow_pos_of_pos (norm_pos_iff.mpr
        (sub_ne_zero.mpr hui)) s) hzpow (norm_sub_rpow_finite hw hui s)
  by_cases hcollision : ∃ j, j ≠ i ∧ u = b j
  · obtain ⟨j, hji, rfl⟩ := hcollision
    let G := fun t k => Y t k * ((z t - a k)⁻¹ - (z t - a j)⁻¹)
    have hinv (k : Fin n) (hk : k ≠ i) :
        Tendsto (fun t => (z t - a k)⁻¹) l (𝓝 (a i - a k)⁻¹) :=
      (hz.sub (tendsto_const_nhds (x := a k))).inv₀ (sub_ne_zero.mpr fun he => hk (ha he).symm)
    have hG (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
        (fun t => G t k) =O[l] (fun _ => (1 : ℝ)) := by
      have hY := critical_y_bounded_away_from_poles hz hw h k
        (fun he => hki (ha he).symm) (fun he => hkj (hb he).symm)
      have H := hY.mul (((hinv k hki).sub (hinv j hji)).isBigO_one ℝ)
      simpa only [G, mul_one] using H
    have hD : (fun t => -(C / (z t - a j))) =O[l] (fun _ => (1 : ℝ)) := by
      simp only [div_eq_mul_inv]
      exact ((tendsto_const_nhds.mul (hinv j hji)).neg).isBigO_one ℝ
    have hgb : (fun t => G t i) =O[l] (fun _ => (1 : ℝ)) := by
      let T := (Finset.univ.erase j).erase i
      have H := hD.sub (bigO_one_sum T (g := fun k t => G t k) fun k hk =>
        hG k (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1)
      refine H.congr' (h.mono fun t ht => ?_) EventuallyEq.rfl
      change -(C / (z t - a j)) - (∑ k ∈ T, G t k) = G t i
      rw [← ht.left_eliminate j, ← Finset.sum_erase_add _ _
        (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩), add_sub_cancel_left]
    have hdz : Tendsto (fun t => z t - a i) l (𝓝 0) := by
      simpa only [sub_self] using hz.sub (tendsto_const_nhds (x := a i))
    have hprod : Tendsto (fun t => (z t - a i) * (z t - a j)⁻¹) l (𝓝 0) := by
      simpa only [zero_mul] using hdz.mul (hinv j hji)
    have hfactor : Tendsto (fun t => 1 - (z t - a i) * (z t - a j)⁻¹) l (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℂ))).sub hprod
    have hprod2 : (fun t => (z t - a i) * G t i) =O[l] (fun _ => (1 : ℝ)) := by
      simpa only [mul_one] using (hdz.isBigO_one ℝ).mul hgb
    have hgb' : (fun t => Y t i * (1 - (z t - a i) * (z t - a j)⁻¹)) =O[l] (fun _ => (1 : ℝ)) := by
      refine hprod2.congr' (h.mono fun t ht => ?_) EventuallyEq.rfl
      dsimp [G]
      rw [mul_left_comm, mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr (ht.z_ne i))]
    have H := hgb'.mul (hfactor.inv₀ one_ne_zero |>.isBigO_one ℝ)
    have hnz := hfactor.eventually_ne (show (1 : ℂ) ≠ 0 by simp)
    have hYi : (fun t => Y t i) =O[l] (fun _ => (1 : ℝ)) := by
      simpa only [mul_one] using H.congr' (hnz.mono fun t ht => mul_inv_cancel_right₀ ht (Y t i))
        EventuallyEq.rfl
    exact not_escape_of_bigO_one hYi hlarge
  · have hYi := single_term_bigO_of_sum i (tendsto_const_nhds (x := C) |>.isBigO_one ℝ)
      (h.mono fun t ht => ht.level) (fun k hki => critical_y_bounded_away_from_poles hz hw h k
        (fun hij => hki (ha hij).symm) (fun huk => hcollision ⟨k, hki, huk⟩))
    exact not_escape_of_bigO_one hYi hlarge

private theorem no_negative_exponent_pole_at_infinity (hs : s < 0)
    (ha : Function.Injective a) (hC : C ≠ 0)
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t))
    {i : Fin n} (hz : Tendsto z l (𝓝 (a i))) (hw : Tendsto (fun t => ‖w t‖) l atTop) : False := by
  classical
  let T := Finset.univ.erase i
  have hY (k : Fin n) (hk : k ≠ i) : Tendsto (fun t => Y t k) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [mul_zero] using eventually_abs_weight_limit h k
      (norm_sub_rpow_finite hz (fun he => hk (ha he).symm) s)
      (norm_sub_rpow_escape_neg hw (b k) hs)
  have hsum : Tendsto (fun t => ∑ k ∈ T, Y t k) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum T (fun k hk => hY k (Finset.mem_erase.mp hk).1)
  have hC' : Tendsto (fun t => Y t i) l (𝓝 C) := by
    have H := (tendsto_const_nhds (x := C)).sub hsum
    rw [sub_zero] at H
    refine H.congr' (h.mono fun t ht => ?_)
    rw [← ht.level, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_left]
  have hterm (k : Fin n) (hk : k ≠ i) :
      Tendsto (fun t => (z t - a i) * (Y t k / (z t - a k))) l (𝓝 0) := by
    have hd := (hY k hk).div (hz.sub (tendsto_const_nhds (x := a k))) (sub_ne_zero.mpr fun he => hk (ha he).symm)
    simpa only [zero_div, mul_zero, Pi.div_apply] using ((hz.sub (tendsto_const_nhds (x := a i))).mul hd)
  have hsum' : Tendsto (fun t => ∑ k ∈ T, (z t - a i) * (Y t k / (z t - a k))) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum T (fun k hk => hterm k (Finset.mem_erase.mp hk).1)
  have hzero : Tendsto (fun t => Y t i) l (𝓝 0) := by
    simpa only [neg_zero] using hsum'.neg.congr' (h.mono fun t ht => by
      have H := congrArg ((z t - a i) * ·) ht.left
      rw [Finset.mul_sum, mul_zero, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        mul_comm (z t - a i), div_mul_cancel₀ _ (sub_ne_zero.mpr (ht.z_ne i))] at H
      exact (eq_neg_of_add_eq_zero_right H).symm)
  exact hC (tendsto_nhds_unique hC' hzero)

private theorem no_negative_exponent_escape (hs : s < 0) (hC : C ≠ 0)
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t))
    (hz : Tendsto (fun t => ‖z t‖) l atTop)
    (hw : (∃ u : ℂ, (∀ i, u ≠ b i) ∧ Tendsto w l (𝓝 u)) ∨ Tendsto (fun t => ‖w t‖) l atTop) : False := by
  have hY (i : Fin n) : Tendsto (fun t => Y t i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    rcases hw with ⟨u, hbu, hwu⟩ | hw
    · simpa only [mul_zero, zero_mul] using eventually_abs_weight_limit h i
        (norm_sub_rpow_escape_neg hz (a i) hs) (norm_sub_rpow_finite hwu (hbu i) s)
    · simpa only [mul_zero] using eventually_abs_weight_limit h i
        (norm_sub_rpow_escape_neg hz (a i) hs) (norm_sub_rpow_escape_neg hw (b i) hs)
  have hz0 : Tendsto (fun _ : ι => C) l (𝓝 0) := by
    have H := tendsto_finsetSum Finset.univ (fun i _ => hY i)
    simpa only [Finset.sum_const_zero] using H.congr' (h.mono fun t ht => ht.level)
  exact hC (tendsto_nhds_unique hz0 tendsto_const_nhds).symm

private theorem no_positive_exponent_escape (hs : 0 < s) (hs' : s < 1 / 2)
    (hq : ∀ i, 0 < q i) (hC : C ≠ 0)
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t))
    (hdom : ∀ᶠ t in l, ‖w t‖ ≤ ‖z t‖) (hz : Tendsto (fun t => ‖z t‖) l atTop) : False := by
  have htend (i : Fin n) : Tendsto (fun t => Y t i / (z t - a i)) l (𝓝 0) := by
    have hza := norm_sub_escape hz (a i)
    have hlimit := (tendsto_const_nhds (x := q i * (2 : ℝ) ^ s)).mul <|
      (tendsto_rpow_neg_atTop (y := 1 - 2 * s) (by linarith)).comp hza
    rw [mul_zero] at hlimit
    refine squeeze_zero_norm' (a := fun t => (q i * (2 : ℝ) ^ s) *
      ‖z t - a i‖ ^ (-(1 - 2 * s))) ?_ ?_
    · filter_upwards [h, hdom, hza.eventually_ge_atTop (‖a i‖ + ‖b i‖)] with t ht hdom hb
      have hn : 0 < ‖z t - a i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ht.z_ne i))
      have hcomp : ‖w t - b i‖ ≤ 2 * ‖z t - a i‖ := by
        have h₁ := norm_sub_le (w t) (b i)
        have h₂ := norm_add_le (z t - a i) (a i)
        rw [sub_add_cancel] at h₂
        linarith
      rw [norm_div, ht.size]
      calc
        q i * ‖z t - a i‖ ^ s * ‖w t - b i‖ ^ s / ‖z t - a i‖ ≤
            q i * ‖z t - a i‖ ^ s * (2 * ‖z t - a i‖) ^ s / ‖z t - a i‖ := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hcomp hs.le)
            (mul_nonneg (hq i).le (Real.rpow_nonneg hn.le _))) hn.le
        _ = (q i * (2 : ℝ) ^ s) * ‖z t - a i‖ ^ (-(1 - 2 * s)) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn.le]
          have he : -(1 - 2 * s) = s + s - 1 := by ring
          rw [he, Real.rpow_sub hn, Real.rpow_add hn, Real.rpow_one]
          ring
    · simpa only [Function.comp_def] using hlimit
  have hterms (i : Fin n) : Tendsto (fun t => a i * (Y t i / (z t - a i))) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := a i)).mul (htend i)
  have hsum : Tendsto (fun t => ∑ i, a i * (Y t i / (z t - a i))) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hterms i)
  have hlim : Tendsto (fun _ : ι => C) l (𝓝 0) := by
    simpa only [neg_zero] using hsum.neg.congr' (h.mono fun t ht => ht.left_weighted.symm)
  exact hC (tendsto_nhds_unique hlim tendsto_const_nhds).symm

omit [l.NeBot] in
private theorem abs_left_weight
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t)) (i : Fin n) :
    ∀ᶠ t in l, ‖Y t i / (z t - a i)‖ = q i * ‖z t - a i‖ ^ (s - 1) * ‖w t - b i‖ ^ s := by
  filter_upwards [h] with t ht
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ht.z_ne i))
  rw [norm_div, ht.size, Real.rpow_sub hp, Real.rpow_one]
  ring

omit [l.NeBot] in
private theorem norm_sub_tendsto_nhdsGT_of_pole (a : ℂ) (hz : Tendsto z l (𝓝 a))
    (hn : ∀ᶠ t in l, z t ≠ a) : Tendsto (fun t => ‖z t - a‖) l (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa only [sub_self, norm_zero] using (hz.sub (tendsto_const_nhds (x := a))).norm,
    hn.mono fun _ ht => norm_pos_iff.mpr (sub_ne_zero.mpr ht)⟩

omit [l.NeBot] in
private theorem left_weight_bounded_at_finite (hs : 0 < s)
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t))
    {v u : ℂ} (hz : Tendsto z l (𝓝 v)) (hw : Tendsto w l (𝓝 u)) (i : Fin n)
    (ha : v ≠ a i) : (fun t => Y t i / (z t - a i)) =O[l] (fun _ => (1 : ℝ)) := by
  have hwlim := (Real.continuousAt_rpow_const _ s (Or.inr hs.le)).tendsto.comp
    (hw.sub (tendsto_const_nhds (x := b i))).norm
  have H := (tendsto_const_nhds (x := q i)).mul (norm_sub_rpow_finite hz ha (s - 1)) |>.mul hwlim
  rw [← isBigO_norm_left]
  exact (H.isBigO_one ℝ).congr' ((abs_left_weight h i).mono (fun _ ht => ht.symm)) EventuallyEq.rfl

private theorem no_positive_exponent_pole_at_finite (hs : 0 < s) (hs' : s < 1 / 2)
    (ha : Function.Injective a) (hb : Function.Injective b) (hq : ∀ i, 0 < q i)
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t))
    {i : Fin n} (hz : Tendsto z l (𝓝 (a i))) {u : ℂ} (hw : Tendsto w l (𝓝 u)) : False := by
  have hleft : (fun t => Y t i / (z t - a i)) =O[l] (fun _ => (1 : ℝ)) :=
    single_term_bigO_of_sum i (isBigO_zero _ _) (h.mono fun t ht => ht.left) (fun j hji =>
      left_weight_bounded_at_finite hs h hz hw j (fun he => hji (ha he).symm))
  have hzbase := norm_sub_tendsto_nhdsGT_of_pole (a i) hz (h.mono fun t ht => ht.z_ne i)
  by_cases hu : u = b i
  · subst u
    have hswap := h.mono fun t ht => ht.swap
    have hright : (fun t => Y t i / (w t - b i)) =O[l] (fun _ => (1 : ℝ)) :=
      single_term_bigO_of_sum i (isBigO_zero _ _) (h.mono fun t ht => ht.right) (fun j hji =>
        left_weight_bounded_at_finite hs hswap hw hz j (fun he => hji (hb he).symm))
    have hbounded : (fun t => (Y t i / (z t - a i)) * (Y t i / (w t - b i))) =O[l] (fun _ => (1 : ℝ)) := by
      simpa only [mul_one] using hleft.mul hright
    have hwbase := norm_sub_tendsto_nhdsGT_of_pole (b i) hw (h.mono fun t ht => ht.w_ne i)
    have hprod : Tendsto (fun t => ‖z t - a i‖ * ‖w t - b i‖) l (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff] at hzbase hwbase ⊢
      refine ⟨by simpa only [mul_zero] using hzbase.1.mul hwbase.1, ?_⟩
      filter_upwards [hzbase.2, hwbase.2] with t ht ht'
      exact Set.mem_Ioi.mpr (mul_pos (Set.mem_Ioi.mp ht) (Set.mem_Ioi.mp ht'))
    have Hd := ((tendsto_rpow_neg_nhdsGT_zero (show 2 * s - 1 < 0 by linarith)).comp hprod).const_mul_atTop
      (mul_pos (hq i) (hq i))
    apply not_escape_of_bigO_one hbounded
    refine Hd.congr' ((abs_left_weight h i).and ((abs_left_weight hswap i).and h) |>.mono ?_)
    rintro t ⟨hx, hy, ht⟩
    change q i * q i * (‖z t - a i‖ * ‖w t - b i‖) ^ (2 * s - 1) =
      ‖(Y t i / (z t - a i)) * (Y t i / (w t - b i))‖
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ht.z_ne i))
    have hp' := norm_pos_iff.mpr (sub_ne_zero.mpr (ht.w_ne i))
    have he : 2 * s - 1 = (s - 1) + s := by ring
    rw [norm_mul, hx, hy, Real.mul_rpow hp.le hp'.le, he, Real.rpow_add hp, Real.rpow_add hp']
    ring
  · have hlarge := (tendsto_rpow_neg_nhdsGT_zero (show s - 1 < 0 by linarith)).comp hzbase
    have hwlim := norm_sub_rpow_finite hw hu s
    have hwpos := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu)) s
    apply not_escape_of_bigO_one hleft
    exact ((hlarge.const_mul_atTop (hq i)).atTop_mul_pos hwpos hwlim).congr'
      ((abs_left_weight h i).mono fun _ ht => ht.symm)

private theorem no_positive_exponent_pole_at_infinity (hs : 0 < s) (hs' : s < 1 / 2)
    (ha : Function.Injective a) (hq : ∀ i, 0 < q i)
    (h : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t))
    {i : Fin n} (hz : Tendsto z l (𝓝 (a i))) (hw : Tendsto (fun t => ‖w t‖) l atTop) : False := by
  let G := fun t k => (Y t k / (z t - a k)) / ((‖w t‖ ^ s : ℝ) : ℂ)
  have hwne := (hw.eventually_gt_atTop 0).mono fun t ht => norm_pos_iff.mp ht
  have hratio (k : Fin n) : Tendsto (fun t => (‖w t - b k‖ / ‖w t‖) ^ s) l (𝓝 1) := by
    have hinv : Tendsto (fun t => (w t)⁻¹) l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [norm_inv]
      change Tendsto ((fun t => ‖w t‖)⁻¹) l (𝓝 (0 : ℝ))
      exact hw.inv_tendsto_atTop
    have hb : Tendsto (fun t => b k / w t) l (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := b k)).mul hinv
    have hr : Tendsto (fun t => (w t - b k) / w t) l (𝓝 1) := by
      have H := (tendsto_const_nhds (x := (1 : ℂ))).sub hb
      rw [sub_zero] at H
      refine H.congr' (hwne.mono fun t ht => ?_)
      change 1 - b k / w t = (w t - b k) / w t
      rw [sub_div, div_self ht]
    have hr' : Tendsto (fun t => ‖w t - b k‖ / ‖w t‖) l (𝓝 1) := by
      simpa only [norm_div, norm_one] using hr.norm
    simpa only [Real.one_rpow, Function.comp_def] using
      (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hr'
  have hG (k : Fin n) : ∀ᶠ t in l, ‖G t k‖ =
      (q k * ‖z t - a k‖ ^ (s - 1)) * (‖w t - b k‖ / ‖w t‖) ^ s := by
    filter_upwards [abs_left_weight h k] with t ht
    dsimp [G]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ht, Real.div_rpow (norm_nonneg _) (norm_nonneg _), mul_div_assoc]
  have hsum : ∀ᶠ t in l, ∑ k, G t k = 0 := by
    filter_upwards [h] with t ht
    rw [show (∑ k, G t k) = (∑ k, Y t k / (z t - a k)) / ((‖w t‖ ^ s : ℝ) : ℂ) by
      simp only [G, div_eq_mul_inv, Finset.sum_mul], ht.left, zero_div]
  have hbounded (k : Fin n) (hki : k ≠ i) : (fun t => G t k) =O[l] (fun _ => (1 : ℝ)) := by
    rw [← isBigO_norm_left]
    have hpart := norm_sub_rpow_finite hz (a := a k) (fun he => hki (ha he).symm) (s - 1)
    have H := ((tendsto_const_nhds (x := q k)).mul hpart).mul (hratio k)
    exact (H.isBigO_one ℝ).congr' ((hG k).mono fun _ ht => ht.symm) EventuallyEq.rfl
  have hBi := single_term_bigO_of_sum i (isBigO_zero _ _) hsum hbounded
  have hzbase := norm_sub_tendsto_nhdsGT_of_pole (a i) hz (h.mono fun t ht => ht.z_ne i)
  have hlarge := (tendsto_rpow_neg_nhdsGT_zero (show s - 1 < 0 by linarith)).comp hzbase
  apply not_escape_of_bigO_one hBi
  exact ((hlarge.const_mul_atTop (hq i)).atTop_mul_pos zero_lt_one (hratio i)).congr'
    ((hG i).mono fun _ ht => ht.symm)

end LevelLimits

private theorem ultrafilter_complex_limit {T : Type*} (U : Ultrafilter T) (v : T → ℂ) :
    (∃ t : ℂ, Tendsto v (U : Filter T) (𝓝 t)) ∨ Tendsto (fun t => ‖v t‖) (U : Filter T) atTop := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.map (fun t => (v t : OnePoint ℂ))) (le_principal_iff.mpr univ_mem)
  exact tendsto_onePoint_cases hp

theorem critical_level_compact {n : ℕ} {s : ℝ} (hs0 : s ≠ 0) (hs : s < 1 / 2)
    {a b : Fin n → ℂ} (ha : Function.Injective a) (hb : Function.Injective b) {q : Fin n → ℝ}
    (hq : ∀ i, 0 < q i) {C : ℂ} (hC : C ≠ 0) :
    IsCompact {r : ℂ × ℂ × (Fin n → ℂ) | CriticalLevelData s a b q C r.1 r.2.1 r.2.2} := by
  classical
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro U hU
  let T := ℂ × ℂ × (Fin n → ℂ)
  let l : Filter T := U
  let z : T → ℂ := Prod.fst
  let w : T → ℂ := fun r => r.2.1
  let Y : T → Fin n → ℂ := fun r => r.2.2
  have D : ∀ᶠ t in l, CriticalLevelData s a b q C (z t) (w t) (Y t) := hU
  have D' : ∀ᶠ t in l, CriticalLevelData s b a q C (w t) (z t) (Y t) := D.mono fun _ hx => hx.swap
  have hlz := ultrafilter_complex_limit U z
  have hlw := ultrafilter_complex_limit U w
  have hfinite : (∃ v : ℂ, (∀ i, v ≠ a i) ∧ Tendsto z l (𝓝 v)) ∧
      (∃ u : ℂ, (∀ i, u ≠ b i) ∧ Tendsto w l (𝓝 u)) := by
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have hza (v : ℂ) (hv : Tendsto z l (𝓝 v)) : ∀ i, v ≠ a i := by
        intro i hi
        subst v
        rcases hlw with ⟨u, hu⟩ | hu
        · exact no_negative_exponent_pole_at_finite hneg ha hb hq D hv hu
        · exact no_negative_exponent_pole_at_infinity hneg ha hC D hv hu
      have hwb (u : ℂ) (hu : Tendsto w l (𝓝 u)) : ∀ i, u ≠ b i := by
        intro i hi
        subst u
        rcases hlz with ⟨v, hv⟩ | hv
        · exact no_negative_exponent_pole_at_finite hneg hb ha hq D' hu hv
        · exact no_negative_exponent_pole_at_infinity hneg hb hC D' hu hv
      have hzl : (∃ v : ℂ, (∀ i, v ≠ a i) ∧ Tendsto z l (𝓝 v)) ∨
          Tendsto (fun t => ‖z t‖) l atTop := hlz.imp (fun ⟨v, hv⟩ => ⟨v, hza v hv, hv⟩) id
      have hwl : (∃ u : ℂ, (∀ i, u ≠ b i) ∧ Tendsto w l (𝓝 u)) ∨
          Tendsto (fun t => ‖w t‖) l atTop := hlw.imp (fun ⟨u, hu⟩ => ⟨u, hwb u hu, hu⟩) id
      exact ⟨hzl.resolve_right (fun hz => no_negative_exponent_escape hneg hC D hz hwl),
        hwl.resolve_right (fun hw => no_negative_exponent_escape hneg hC D' hw hzl)⟩
    · have hdom : (∀ᶠ t in l, ‖w t‖ ≤ ‖z t‖) ∨ (∀ᶠ t in l, ‖z t‖ ≤ ‖w t‖) :=
        U.eventually_or.mp (.of_forall fun _ => le_total _ _)
      have hef : (¬Tendsto (fun t => ‖z t‖) l atTop) ∧ (¬Tendsto (fun t => ‖w t‖) l atTop) := by
        rcases hdom with h | h
        · have H : ¬Tendsto (fun t => ‖z t‖) l atTop := no_positive_exponent_escape hpos hs hq hC D h
          exact ⟨H, fun hw => H (tendsto_atTop_mono' _ h hw)⟩
        · have H : ¬Tendsto (fun t => ‖w t‖) l atTop := no_positive_exponent_escape hpos hs hq hC D' h
          exact ⟨fun hz => H (tendsto_atTop_mono' _ h hz), H⟩
      obtain ⟨v, hv⟩ := hlz.resolve_right hef.1
      obtain ⟨u, hu⟩ := hlw.resolve_right hef.2
      refine ⟨⟨v, ?_, hv⟩, ⟨u, ?_, hu⟩⟩
      · intro i hi
        subst v
        exact no_positive_exponent_pole_at_finite hpos hs ha hb hq D hv hu
      · intro i hi
        subst u
        exact no_positive_exponent_pole_at_finite hpos hs hb ha hq D' hu hv
  obtain ⟨⟨v, hva, hv⟩, ⟨u, hub, hu⟩⟩ := hfinite
  have hsize (i : Fin n) := eventually_abs_weight_limit D i
    (norm_sub_rpow_finite hv (hva i) s) (norm_sub_rpow_finite hu (hub i) s)
  have hlY (i : Fin n) : ∃ y : ℂ, Tendsto (fun t => Y t i) l (𝓝 y) :=
    (ultrafilter_complex_limit U (fun t => Y t i)).resolve_right (fun hy =>
      not_escape_of_bigO_one (by rw [← isBigO_norm_left]; exact (hsize i).isBigO_one ℝ) hy)
  choose y hy using hlY
  have hY := tendsto_pi_nhds.mpr hy
  refine ⟨(v, u, y), ?_, hv.prodMk_nhds (hu.prodMk_nhds hY)⟩
  refine ⟨hva, hub, fun i => tendsto_nhds_unique (hy i).norm (hsize i), ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun i _ => hy i))
      (tendsto_const_nhds.congr' (D.mono fun _ hx => hx.level.symm))
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun i _ =>
      (hy i).div (hv.sub (tendsto_const_nhds (x := a i))) (sub_ne_zero.mpr (hva i))))
      (tendsto_const_nhds.congr' (D.mono fun _ hx => hx.left.symm))
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun i _ =>
      (hy i).div (hu.sub (tendsto_const_nhds (x := b i))) (sub_ne_zero.mpr (hub i))))
      (tendsto_const_nhds.congr' (D.mono fun _ hx => hx.right.symm))


end PlanarSources

end

section

open Filter Polynomial Set
open scoped BigOperators Topology

namespace PlanarSources

/-- Test for a common zero of three polynomials using a family of two-polynomial resultants. -/
theorem common_root_iff_resultants {P Q R : ℂ[X]} (hP : P.Monic) (d : ℕ)
    (hQ : Q.natDegree ≤ d) (hR : R.natDegree ≤ d) :
    (∃ w : ℂ, P.eval w = 0 ∧ Q.eval w = 0 ∧ R.eval w = 0) ↔
    ∀ η : ℂ, P.resultant (Q + C η * R) P.natDegree d = 0 := by
  classical
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hresult : ∀ η : ℂ, P.resultant (Q + C η * R) P.natDegree d = 0 ↔
      ∃ w : ℂ, P.eval w = 0 ∧ Q.eval w + η * R.eval w = 0 := by
    intro η
    have hdeg : (Q + C η * R).natDegree ≤ d :=
      natDegree_add_le_of_degree_le hQ ((natDegree_mul_le).trans (by simpa using hR))
    rw [resultant_eq_prod_eval _ _ _ hdeg hsplit, hP.leadingCoeff, one_pow, one_mul,
      Multiset.prod_eq_zero_iff, Multiset.mem_map]
    simp only [mem_roots hP.ne_zero, IsRoot.def, eval_add, eval_mul, eval_C]
  constructor
  · rintro ⟨w, hw, hq, hr⟩ η
    exact (hresult η).2 ⟨w, hw, by simp [hq, hr]⟩
  · intro hall
    by_contra hn
    let forbidden := P.roots.toFinset.image (fun w => -(Q.eval w) / R.eval w)
    obtain ⟨η, hη⟩ := Set.infinite_univ.exists_notMem_finset forbidden
    obtain ⟨w, hw, hzero⟩ := (hresult η).1 (hall η)
    have hr : R.eval w ≠ 0 := by
      intro hr
      exact hn ⟨w, hw, by simpa [hr] using hzero, hr⟩
    have hvalue : η = -(Q.eval w) / R.eval w :=
      (eq_div_iff hr).2 (eq_neg_of_add_eq_zero_right hzero)
    exact hη.2 (Finset.mem_image.mpr ⟨w, by simpa [hP.ne_zero, IsRoot.def] using hw, hvalue.symm⟩)

/-- A resultant taken with fixed size bounds is analytic in analytic coefficients. -/
theorem analyticAt_resultant_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {P Q : E → ℂ[X]} (m n : ℕ)
    (hP : ∀ k, AnalyticAt ℂ (fun y => (P y).coeff k) x)
    (hQ : ∀ k, AnalyticAt ℂ (fun y => (Q y).coeff k) x) :
    AnalyticAt ℂ (fun y => (P y).resultant (Q y) m n) x := by
  classical
  have hentry : ∀ i j, AnalyticAt ℂ (fun y => sylvester (P y) (Q y) m n i j) x := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> first | exact hQ _ | exact analyticAt_const
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> first | exact hP _ | exact analyticAt_const
  have hterm (σ : Equiv.Perm (Fin (m + n))) :
      AnalyticAt ℂ (fun y => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ j, sylvester (P y) (Q y) m n (σ j) j) x := by
    apply analyticAt_const.mul
    exact (Finset.analyticAt_prod Finset.univ (fun j _ => hentry (σ j) j)).congr
      (.of_forall fun y => Finset.prod_apply y _ _)
  exact (Finset.analyticAt_sum Finset.univ (fun σ _ => hterm σ)).congr
    (.of_forall fun y => by simp only [Finset.sum_apply, resultant, Matrix.det_apply, Units.smul_def,
      zsmul_eq_mul])

/-- A local accumulation of projected common roots forces a common root at every point of
the connected parameter disk. The degree bounds keep the determinant a single analytic function. -/
theorem common_root_on_ball {P Q R : ℂ → ℂ[X]} (m d : ℕ) (u : ℂ) (r : ℝ)
    (hP : ∀ z ∈ Metric.ball u r, (P z).Monic)
    (hM : ∀ z ∈ Metric.ball u r, (P z).natDegree = m)
    (hQ : ∀ z ∈ Metric.ball u r, (Q z).natDegree ≤ d)
    (hR : ∀ z ∈ Metric.ball u r, (R z).natDegree ≤ d)
    (haP : ∀ k, AnalyticOnNhd ℂ (fun z => (P z).coeff k) (Metric.ball u r))
    (haQ : ∀ k, AnalyticOnNhd ℂ (fun z => (Q z).coeff k) (Metric.ball u r))
    (haR : ∀ k, AnalyticOnNhd ℂ (fun z => (R z).coeff k) (Metric.ball u r))
    {x : ℂ} (hx : x ∈ Metric.ball u r)
    (hfreq : ∃ᶠ z in 𝓝[≠] x, ∃ w, (P z).eval w = 0 ∧ (Q z).eval w = 0 ∧ (R z).eval w = 0) :
    ∀ z ∈ Metric.ball u r, ∃ w, (P z).eval w = 0 ∧ (Q z).eval w = 0 ∧ (R z).eval w = 0 := by
  intro z hz
  apply (common_root_iff_resultants (hP z hz) d (hQ z hz) (hR z hz)).2
  intro η
  let F := fun z => (P z).resultant (Q z + C η * R z) m d
  have hF : AnalyticOnNhd ℂ F (Metric.ball u r) := by
    intro z hz
    refine analyticAt_resultant_coeff m d (fun k => haP k z hz) (fun k => ?_)
    simp only [coeff_add, coeff_C_mul]
    exact (haQ k z hz).add (analyticAt_const.mul (haR k z hz))
  have htest : ∃ᶠ z in 𝓝[≠] x, F z = 0 := by
    refine (hfreq.and_eventually (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx))).mono ?_
    rintro y ⟨hw, hy⟩
    have ht := (common_root_iff_resultants (hP y hy) d (hQ y hy) (hR y hy)).1 hw η
    simpa only [F, hM y hy] using ht
  have hid : EqOn F (fun _ => 0) (Metric.ball u r) :=
    hF.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const (convex_ball u r).isPreconnected hx htest
  simpa only [F, hM z hz] using hid hz


end PlanarSources

end

section

open Filter Polynomial Set
open scoped BigOperators Topology

namespace PlanarSources

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def preparedPolynomial (d : ℕ) (a : Fin d → E → ℂ) (e : E) : ℂ[X] :=
  X ^ d + ∑ j : Fin d, C (a j e) * X ^ (j : ℕ)

private theorem preparedPolynomial_data {d : ℕ} {a : Fin d → E → ℂ}
    (ha : ∀ j, AnalyticAt ℂ (a j) 0) (ha0 : ∀ j, a j 0 = 0) :
    (∀ e, (preparedPolynomial d a e).Monic) ∧
    (∀ e, (preparedPolynomial d a e).natDegree = d) ∧
    preparedPolynomial d a 0 = X ^ d ∧
    (∀ k, AnalyticAt ℂ (fun e => (preparedPolynomial d a e).coeff k) 0) := by
  have hsmall (e : E) : (∑ j : Fin d, C (a j e) * X ^ (j : ℕ) : ℂ[X]).degree <
      (X ^ d : ℂ[X]).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    intro k hk
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    exact Finset.sum_eq_zero fun j _ => by
      simp [show k ≠ (j : ℕ) by have := j.isLt; omega]
  refine ⟨fun e => ?_, fun e => ?_, by simp [preparedPolynomial, ha0], fun k => ?_⟩
  · exact (monic_X_pow d).add_of_left (hsmall e)
  · rw [preparedPolynomial, natDegree_add_eq_left_of_degree_lt (hsmall e), natDegree_X_pow]
  · simp only [preparedPolynomial, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine analyticAt_const.add ?_
    exact (Finset.analyticAt_sum Finset.univ (fun j _ =>
      (ha j).mul (analyticAt_const (v := if k = (j : ℕ) then (1 : ℂ) else 0)))).congr
      (.of_forall fun e => Finset.sum_apply e _ _)

/-- A vertically regular analytic germ gives a monic polynomial family with the same local zeros. -/
theorem analytic_germ_polynomial [FiniteDimensional ℂ E] {f : E × ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hzero : f 0 = 0)
    (hreg : ¬ ∀ᶠ w : ℂ in 𝓝 0, f (0, w) = 0) :
    ∃ (d : ℕ) (P : E → ℂ[X]),
      0 < d ∧ (∀ e, (P e).Monic) ∧ (∀ e, (P e).natDegree = d) ∧ P 0 = X ^ d ∧
      (∀ k, AnalyticAt ℂ (fun e => (P e).coeff k) 0) ∧
      ∀ᶠ v : E × ℂ in 𝓝 0, (P v.1).eval v.2 = 0 ↔ f v = 0 := by
  have hs : AnalyticAt ℂ (fun w : ℂ => f (0, w)) 0 :=
    hf.comp_of_eq (analyticAt_const.prod analyticAt_id) (by simp)
  obtain ⟨d, g, hg, hg0, horder⟩ := hs.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hreg
  simp only [sub_zero, smul_eq_mul] at horder
  have hd : 0 < d := by
    by_contra! hd
    have hdz : d = 0 := by omega
    have heq := mem_of_mem_nhds horder
    change f ((0 : E), (0 : ℂ)) = 0 ^ d * g 0 at heq
    change f ((0 : E), (0 : ℂ)) = 0 at hzero
    exact hg0 (by simpa [hzero, hdz] using heq.symm)
  obtain ⟨a, u, ha, ha0, hu, hu0, S, hS, hS0, hfactor⟩ :=
    MathlibExt.Analysis.Complex.WeierstrassPreparationWanted.weierstrass_preparation hf hg hg0 horder
  obtain ⟨hm, hdeg, hbase, hcoeff⟩ := preparedPolynomial_data ha ha0
  refine ⟨d, preparedPolynomial d a, hd, hm, hdeg, hbase, hcoeff, ?_⟩
  have hun : ∀ᶠ v in 𝓝 0, u v ≠ 0 :=
    hu.continuousAt.eventually_ne hu0
  filter_upwards [hS.mem_nhds hS0, hun] with v hv huv
  rw [hfactor v hv, mul_eq_zero, or_iff_right huv]
  simp [preparedPolynomial, eval_finsetSum]

/-- All roots of a monic continuously varying polynomial stay near zero if the central
polynomial is a pure positive power. -/
theorem eventually_roots_near_zero {d : ℕ} (hd : 0 < d) {P : E → ℂ[X]}
    (hm : ∀ e, (P e).Monic) (hdeg : ∀ e, (P e).natDegree = d) (hbase : P 0 = X ^ d)
    (hcont : ∀ k, ContinuousAt (fun e => (P e).coeff k) 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ e in 𝓝 0, ∀ w : ℂ, (P e).eval w = 0 → ‖w‖ < r := by
  let t : ℝ := min r 1 / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by have := min_le_right r (1 : ℝ); dsimp [t]; linarith
  have htr : t < r := by have := min_le_left r (1 : ℝ); dsimp [t]; linarith
  let ε : ℝ := t ^ d / (d + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hclose : ∀ᶠ e in 𝓝 0, ∀ k : Fin (d + 1),
      ‖((P 0).coeff (k : ℕ) - (P e).coeff (k : ℕ))‖ < ε := by
    rw [Filter.eventually_all]
    intro k
    have h : Tendsto (fun e => (P 0).coeff (k : ℕ) - (P e).coeff (k : ℕ)) (𝓝 0) (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (P 0).coeff (k : ℕ))).sub (hcont (k : ℕ)).tendsto
    have hn : Tendsto (fun e => ‖(P 0).coeff (k : ℕ) - (P e).coeff (k : ℕ)‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using h.norm
    exact hn.eventually_lt_const hε
  filter_upwards [hclose] with e he
  intro w hw
  have hcoeff (k : ℕ) : ‖(P 0).coeff k - (P e).coeff k‖ < ε := by
    by_cases hk : k < d + 1
    · exact he ⟨k, hk⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega : (P 0).natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega : (P e).natDegree < k),
        sub_zero, norm_zero]
      exact hε
  obtain ⟨b, hb, hdist⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt
    (f := P e) (g := P 0) hε hw (hm e) (hm 0) (by rw [hdeg, hdeg]) hcoeff
    (IsAlgClosed.splits _)
  have hb0 : b = 0 := by
    have hb' : (P 0).eval b = 0 := (mem_roots (hm 0).ne_zero).mp hb
    rw [hbase, eval_pow, eval_X] at hb'
    exact (pow_eq_zero_iff (Nat.ne_of_gt hd)).mp hb'
  have hh : ((d + 1 : ℝ) * ε) ^ (d : ℝ)⁻¹ = t := by
    have hmul : ((d + 1 : ℝ) * ε) = t ^ d := by
      dsimp [ε]
      field_simp
    rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_inv_cancel₀ (by positivity), Real.rpow_one]
  rw [hb0, sub_zero, hdeg, hh] at hdist
  by_contra! hn
  by_cases hw1 : ‖w‖ ≤ 1
  · rw [max_eq_right hw1, mul_one] at hdist
    linarith
  · rw [max_eq_left (le_of_not_ge hw1)] at hdist
    have hmul := mul_lt_mul_of_pos_right ht1 (zero_lt_one.trans (lt_of_not_ge hw1))
    linarith

theorem analytic_coeffs_nearby {P : E → ℂ[X]} (d : ℕ) (hdeg : ∀ e, (P e).natDegree = d)
    (ha : ∀ k, AnalyticAt ℂ (fun e => (P e).coeff k) 0) :
    ∀ᶠ e in 𝓝 0, ∀ k, AnalyticAt ℂ (fun v => (P v).coeff k) e := by
  have h : ∀ᶠ e in 𝓝 0, ∀ k : Fin (d + 1), AnalyticAt ℂ (fun v => (P v).coeff (k : ℕ)) e :=
    Filter.eventually_all.mpr fun k => (ha k).eventually_analyticAt
  filter_upwards [h] with e he
  intro k
  by_cases hk : k < d + 1
  · exact he ⟨k, hk⟩
  · exact (analyticAt_const (v := (0 : ℂ))).congr (.of_forall fun v =>
      (coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega : (P v).natDegree < k)).symm)

/-- A polynomial model of the simultaneous zeros of one vertically regular and two
arbitrary analytic germs vanishing at the center. -/
theorem triple_analytic_germ_polynomials [FiniteDimensional ℂ E] {f g h : E × ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hreg : ¬ ∀ᶠ w : ℂ in 𝓝 0, f (0, w) = 0) :
    ∃ (dP dQ dR : ℕ) (P Q R : E → ℂ[X]),
      0 < dP ∧ (∀ e, (P e).Monic) ∧ (∀ e, (P e).natDegree = dP) ∧ P 0 = X ^ dP ∧
      (∀ e, (Q e).natDegree = dQ) ∧ (∀ e, (R e).natDegree = dR) ∧
      (∀ k, AnalyticAt ℂ (fun e => (P e).coeff k) 0) ∧
      (∀ k, AnalyticAt ℂ (fun e => (Q e).coeff k) 0) ∧
      (∀ k, AnalyticAt ℂ (fun e => (R e).coeff k) 0) ∧
      ∀ᶠ v : E × ℂ in 𝓝 0, ((P v.1).eval v.2 = 0 ∧ (Q v.1).eval v.2 = 0 ∧ (R v.1).eval v.2 = 0) ↔
        (f v = 0 ∧ g v = 0 ∧ h v = 0) := by
  have augment {g : E × ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
      ∃ g' : E × ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ g' 0 = 0 ∧
        (¬ ∀ᶠ w : ℂ in 𝓝 0, g' (0, w) = 0) ∧ (∀ v, f v = 0 → (g' v = 0 ↔ g v = 0)) := by
    by_cases hs : ∀ᶠ w : ℂ in 𝓝 0, g (0, w) = 0
    · refine ⟨fun v => g v + f v, hg.add hf, by simp [hg0, hf0], ?_, fun v hv => by simp [hv]⟩
      intro hz
      exact hreg ((hs.and hz).mono fun w ⟨hw, hw'⟩ => by simpa only [hw, zero_add] using hw')
    · exact ⟨g, hg, hg0, hs, fun _ _ => Iff.rfl⟩
  obtain ⟨g', hga, hg0', hgw, hge⟩ := augment hg hg0
  obtain ⟨h', hha, hh0', hhw, hhe⟩ := augment hh hh0
  obtain ⟨dP, P, hPpos, hPm, hPD, hP0, hPa, hPe⟩ := analytic_germ_polynomial hf hf0 hreg
  obtain ⟨dQ, Q, _, _, hQD, _, hQa, hQe⟩ := analytic_germ_polynomial hga hg0' hgw
  obtain ⟨dR, R, _, _, hRD, _, hRa, hRe⟩ := analytic_germ_polynomial hha hh0' hhw
  refine ⟨dP, dQ, dR, P, Q, R, hPpos, hPm, hPD, hP0, hQD, hRD, hPa, hQa, hRa, ?_⟩
  filter_upwards [hPe, hQe, hRe] with v hvP hvQ hvR
  rw [hvP, hvQ, hvR]
  exact and_congr_right fun hv => (hge v hv).and (hhe v hv)


end PlanarSources

end

section

open Complex Filter Set
open scoped BigOperators Topology

namespace PlanarSources

noncomputable def powerBranch (s : ℝ) (a c z : ℂ) : ℂ :=
  exp ((s : ℂ) * log ((z - a) / (c - a)))

theorem powerBranch_ne_zero (s : ℝ) (a c z : ℂ) : powerBranch s a c z ≠ 0 :=
  exp_ne_zero _

theorem powerBranch_center (s : ℝ) {a c : ℂ} (hc : c ≠ a) : powerBranch s a c c = 1 := by
  simp [powerBranch, div_self (sub_ne_zero.mpr hc)]

theorem powerBranch_norm (s : ℝ) {a c z : ℂ} (hc : c ≠ a) (hz : z ≠ a) :
    ‖powerBranch s a c z‖ = (‖z - a‖ / ‖c - a‖) ^ s := by
  rw [powerBranch, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    log_re, norm_div, Real.rpow_def_of_pos]
  · rw [mul_comm]
  · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (norm_pos_iff.mpr (sub_ne_zero.mpr hc))

theorem powerBranch_analytic (s : ℝ) {a c z : ℂ}
    (hz : (z - a) / (c - a) ∈ slitPlane) : AnalyticAt ℂ (powerBranch s a c) z := by
  unfold powerBranch
  have h : AnalyticAt ℂ (fun x : ℂ => (x - a) / (c - a)) z :=
    (analyticAt_id.sub analyticAt_const).div_const
  exact (analyticAt_const.mul (h.clog hz)).cexp

theorem powerBranch_hasDerivAt (s : ℝ) {a c z : ℂ}
    (hz : (z - a) / (c - a) ∈ slitPlane) :
    HasDerivAt (powerBranch s a c) ((s : ℂ) * powerBranch s a c z / (z - a)) z := by
  have hn := slitPlane_ne_zero hz
  have hza : z - a ≠ 0 := (div_ne_zero_iff.mp hn).1
  have hca : c - a ≠ 0 := (div_ne_zero_iff.mp hn).2
  have hu : HasDerivAt (fun x : ℂ => (x - a) / (c - a)) (1 / (c - a)) z :=
    ((hasDerivAt_id z).sub_const a).div_const _
  have hl := (hasDerivAt_log hz).comp z hu
  have he := (hl.const_mul (s : ℂ)).cexp
  have hh : ((z - a) / (c - a))⁻¹ * (1 / (c - a)) = (z - a)⁻¹ := by
    rw [inv_div]
    field_simp [hza, hca]
  change HasDerivAt (powerBranch s a c)
    (powerBranch s a c z * ((s : ℂ) * (((z - a) / (c - a))⁻¹ * (1 / (c - a))))) z at he
  rw [hh] at he
  simpa only [div_eq_mul_inv, ← mul_assoc, mul_comm (powerBranch s a c z) (s : ℂ)] using he

theorem eventually_powerBranch_domain {a c : ℂ} (hc : c ≠ a) :
    ∀ᶠ z in 𝓝 c, (z - a) / (c - a) ∈ slitPlane := by
  apply (continuousAt_id.sub continuousAt_const |>.div_const (c - a)).eventually_mem
  exact isOpen_slitPlane.mem_nhds (by simp [div_self (sub_ne_zero.mpr hc)])

/-- Two branches with the same logarithmic derivative differ locally by their value ratio. -/
theorem powerBranch_recenter (s : ℝ) {a c d : ℂ}
    (h : (d - a) / (c - a) ∈ slitPlane) :
    ∀ᶠ z in 𝓝 d, powerBranch s a c z = powerBranch s a c d * powerBranch s a d z := by
  have hd : d ≠ a := sub_ne_zero.mp (div_ne_zero_iff.mp (slitPlane_ne_zero h)).1
  have H := (continuousAt_id.sub continuousAt_const |>.div_const (c - a)).eventually_mem
    (isOpen_slitPlane.mem_nhds h)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (H.and (eventually_powerBranch_domain hd))
  let f := fun z => powerBranch s a c z / powerBranch s a d z
  have hderiv z (hz : z ∈ Metric.ball d r) : HasDerivAt f 0 z := by
    have hs := hball (show dist z d < r from hz)
    have hf := (powerBranch_hasDerivAt s hs.1).div (powerBranch_hasDerivAt s hs.2)
      (powerBranch_ne_zero s a d z)
    change HasDerivAt f _ z at hf
    convert hf using 1
    ring
  have hconst : ∀ z ∈ Metric.ball d r, f z = f d := fun z hz =>
    (Metric.isOpen_ball).is_const_of_deriv_eq_zero (convex_ball d r).isPreconnected
    (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hderiv z hz).deriv) hz (Metric.mem_ball_self hr)
  filter_upwards [Metric.ball_mem_nhds d hr] with z hz
  have hf := hconst z hz
  change powerBranch s a c z / powerBranch s a d z = powerBranch s a c d / powerBranch s a d d at hf
  rw [powerBranch_center s hd, div_one] at hf
  exact (div_eq_iff (powerBranch_ne_zero s a d z)).mp hf

theorem powerBranch_conj (s : ℝ) {a c z : ℂ} (h : (z - a) / (c - a) ∈ slitPlane) :
    powerBranch s (starRingEnd ℂ a) (starRingEnd ℂ c) (starRingEnd ℂ z) =
      starRingEnd ℂ (powerBranch s a c z) := by
  simp only [powerBranch, ← map_sub, ← map_div₀, log_conj _ (slitPlane_arg_ne_pi h), ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal]

private theorem powerBranch_quot_pow_hasDerivAt (s : ℝ) {a c z : ℂ} (m : ℕ)
    (hz : (z - a) / (c - a) ∈ slitPlane) :
    HasDerivAt (fun y => powerBranch s a c y / (y - a) ^ m)
      (((s : ℂ) - m) * (powerBranch s a c z / (z - a) ^ (m + 1))) z := by
  have hne := (div_ne_zero_iff.mp (slitPlane_ne_zero hz)).1
  have H := (powerBranch_hasDerivAt s hz).div (((hasDerivAt_id z).sub_const a).pow m) (pow_ne_zero _ hne)
  change HasDerivAt (fun y => powerBranch s a c y / (y - a) ^ m)
    (((s : ℂ) * powerBranch s a c z / (z - a) * (z - a) ^ m -
      powerBranch s a c z * (m * (z - a) ^ (m - 1) * 1)) / ((z - a) ^ m) ^ 2) z at H
  have he : ((s : ℂ) - m) * (powerBranch s a c z / (z - a) ^ (m + 1)) =
      ((s : ℂ) * powerBranch s a c z / (z - a) * (z - a) ^ m -
        powerBranch s a c z * (m * (z - a) ^ (m - 1) * 1)) / ((z - a) ^ m) ^ 2 := by
    cases m with
    | zero => simp [div_eq_mul_inv, mul_assoc]
    | succ k =>
        simp only [Nat.add_one_sub_one, mul_one, pow_succ]
        field_simp [hne]
  exact he ▸ H

/-- A finite sum of these distinct centered powers cannot be locally constant when any
coefficient is nonzero. -/
theorem powerBranch_sum_regular {n : ℕ} {s : ℝ} (hs : s < 1 / 2) (hs0 : s ≠ 0)
    {a : Fin n → ℂ} (ha : Function.Injective a) {c : ℂ} (hc : ∀ i, c ≠ a i)
    (Y : Fin n → ℂ) (hY : ∃ i, Y i ≠ 0) (C : ℂ) :
    ¬ ∀ᶠ w in 𝓝 c, ∑ i, Y i * powerBranch s (a i) c w = C := by
  classical
  intro heq
  let F (m : ℕ) (w : ℂ) := ∑ i, Y i * (powerBranch s (a i) c w / (w - a i) ^ m)
  have hdomain : ∀ᶠ w in 𝓝 c, ∀ i, (w - a i) / (c - a i) ∈ slitPlane :=
    Filter.eventually_all.mpr fun i => eventually_powerBranch_domain (hc i)
  have hderiv (m : ℕ) :
      ∀ᶠ w in 𝓝 c, deriv (F m) w = ((s : ℂ) - m) * F (m + 1) w := by
    filter_upwards [hdomain] with w hw
    have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (powerBranch_quot_pow_hasDerivAt s m (hw i)).const_mul (Y i))
    rw [show deriv (F m) w = ∑ i, Y i * (((s : ℂ) - m) *
        (powerBranch s (a i) c w / (w - a i) ^ (m + 1))) by exact H.deriv]
    simp only [F, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hneq (m : ℕ) : (s : ℂ) - m ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h' : s = (m : ℝ) := by exact_mod_cast h
    cases m with
    | zero => exact hs0 (by simpa using h')
    | succ m => have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
                exact (not_le_of_gt hs) (by linarith)
  have hstep (m : ℕ) (K : ℂ) (hF : F m =ᶠ[𝓝 c] fun _ => K) :
      F (m + 1) =ᶠ[𝓝 c] fun _ => 0 := by
    filter_upwards [hderiv m, hF.deriv] with w hd h0
    rw [deriv_const] at h0
    exact (mul_eq_zero.mp (hd.symm.trans h0)).resolve_left (hneq m)
  have hz (m : ℕ) : F (m + 1) =ᶠ[𝓝 c] fun _ => 0 := by
    induction m with
    | zero => exact hstep 0 C (heq.mono fun _ hw => by simpa only [F, pow_zero, div_one] using hw)
    | succ m ih => exact hstep (m + 1) 0 ih
  let t : Fin n → ℂ := fun i => (c - a i)⁻¹
  have ht : Function.Injective t := by
    intro i j h
    exact ha (sub_right_inj.mp (inv_injective h))
  have htn (i : Fin n) : t i ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (hc i))
  have hmom (m : ℕ) : ∑ i, (Y i * t i) * t i ^ m = 0 := by
    have H := (hz m).eq_of_nhds
    simp only [F, powerBranch_center s (hc _), one_div, pow_succ', mul_inv_rev, ← inv_pow] at H
    rw [← H]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [t]; ring)
  have hpoly (p : Polynomial ℂ) : ∑ i, (Y i * t i) * p.eval (t i) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial m d =>
        simpa only [Polynomial.eval_monomial, Finset.mul_sum, mul_left_comm, mul_zero] using congrArg (d * ·) (hmom m)
  obtain ⟨i, hi⟩ := hY
  let P : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (t j))
  have H := hpoly P
  rw [Finset.sum_eq_single i] at H
  · refine (mul_ne_zero (mul_ne_zero hi (htn i)) ?_) H
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun hij => (Finset.mem_erase.mp hj).1 (ht hij).symm
  · intro j _ hji
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (sub_self (t j)), mul_zero]
  · simp

end PlanarSources

end

section

open Complex Filter Polynomial Set
open scoped BigOperators Topology

namespace PlanarSources

abbrev LevelPoint (n : ℕ) := ℂ × ℂ × (Fin n → ℂ)

variable {n : ℕ}

def InBranchChart (a b : Fin n → ℂ) (p : LevelPoint n) (z w : ℂ) : Prop :=
  (∀ i, (z - a i) / (p.1 - a i) ∈ slitPlane) ∧
  (∀ i, (w - b i) / (p.2.1 - b i) ∈ slitPlane)

noncomputable def branchWeight (s : ℝ) (a b : Fin n → ℂ) (p : LevelPoint n)
    (z w : ℂ) (A : Fin n → ℂ) (i : Fin n) : ℂ :=
  A i * powerBranch s (a i) p.1 z * powerBranch s (b i) p.2.1 w

def NonisolatedLevelPoint (s : ℝ) (a b : Fin n → ℂ) (q : Fin n → ℝ) (C : ℂ)
    (p : LevelPoint n) : Prop :=
  ∃ᶠ x : ℂ × ℂ in 𝓝[≠] (p.1, p.2.1),
    CriticalLevelData s a b q C x.1 x.2 (branchWeight s a b p x.1 x.2 p.2.2)

noncomputable def branchParameter (s : ℝ) (a b : Fin n → ℂ) (p r : LevelPoint n) (i : Fin n) : ℂ :=
  r.2.2 i / (powerBranch s (a i) p.1 r.1 * powerBranch s (b i) p.2.1 r.2.1)

theorem branchWeight_parameter (s : ℝ) (a b : Fin n → ℂ) (p r : LevelPoint n) :
    branchWeight s a b p r.1 r.2.1 (branchParameter s a b p r) = r.2.2 := by
  ext i
  unfold branchWeight branchParameter
  field_simp [powerBranch_ne_zero]

theorem branchWeight_recenter (s : ℝ) (a b : Fin n → ℂ) (p r : LevelPoint n)
    (hr : InBranchChart a b p r.1 r.2.1) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (r.1, r.2.1),
      branchWeight s a b p x.1 x.2 (branchParameter s a b p r) =
        branchWeight s a b r x.1 x.2 r.2.2 := by
  have hz := Filter.eventually_all.mpr fun i => powerBranch_recenter s (hr.1 i)
  have hw := Filter.eventually_all.mpr fun i => powerBranch_recenter s (hr.2 i)
  have hz' : Tendsto Prod.fst (𝓝 (r.1, r.2.1)) (𝓝 r.1) := continuousAt_fst.tendsto
  have hw' : Tendsto Prod.snd (𝓝 (r.1, r.2.1)) (𝓝 r.2.1) := continuousAt_snd.tendsto
  filter_upwards [hz'.eventually hz, hw'.eventually hw] with x hx hx'
  ext i
  unfold branchWeight branchParameter
  rw [hx i, hx' i]
  field_simp [powerBranch_ne_zero]

theorem branchParameter_at_center {s : ℝ} {a b : Fin n → ℂ} {p : LevelPoint n}
    (ha : ∀ i, p.1 ≠ a i) (hb : ∀ i, p.2.1 ≠ b i) :
    branchParameter s a b p p = p.2.2 := by
  ext i
  simp [branchParameter, powerBranch_center s (ha i), powerBranch_center s (hb i)]

theorem branchParameter_continuousAt {s : ℝ} {a b : Fin n → ℂ} {p r : LevelPoint n}
    (hr : InBranchChart a b p r.1 r.2.1) : ContinuousAt (branchParameter s a b p) r := by
  rw [continuousAt_pi]
  intro i
  have hz := (powerBranch_analytic s (hr.1 i)).continuousAt.comp continuousAt_fst
  have hww : ContinuousAt (fun x : LevelPoint n => x.2.1) r := by fun_prop
  have hY : ContinuousAt (fun x : LevelPoint n => x.2.2 i) r := by fun_prop
  have hw : ContinuousAt (fun x : LevelPoint n => powerBranch s (b i) p.2.1 x.2.1) r :=
    (powerBranch_analytic s (hr.2 i)).continuousAt.comp' (f := fun x : LevelPoint n => x.2.1) hww
  exact hY.div
    (hz.mul hw) (mul_ne_zero (powerBranch_ne_zero s (a i) p.1 r.1) (powerBranch_ne_zero s (b i) p.2.1 r.2.1))

theorem branchWeight_has_size {s : ℝ} {a b : Fin n → ℂ} {q : Fin n → ℝ} {C : ℂ}
    {p r : LevelPoint n} (hp : CriticalLevelData s a b q C p.1 p.2.1 p.2.2)
    (hr : CriticalLevelData s a b q C r.1 r.2.1 r.2.2) {z w : ℂ}
    (hz : ∀ i, z ≠ a i) (hw : ∀ i, w ≠ b i) (i : Fin n) :
    ‖branchWeight s a b p z w (branchParameter s a b p r) i‖ =
      q i * ‖z - a i‖ ^ s * ‖w - b i‖ ^ s := by
  simp only [branchWeight, branchParameter, norm_mul, norm_div, hr.size,
    powerBranch_norm s (hp.z_ne i) (hr.z_ne i), powerBranch_norm s (hp.w_ne i) (hr.w_ne i),
    powerBranch_norm s (hp.z_ne i) (hz i), powerBranch_norm s (hp.w_ne i) (hw i),
    Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  have hpos {x y : ℂ} (h : x ≠ y) : ‖x - y‖ ^ s ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _).ne'
  field_simp [hpos (hp.z_ne i), hpos (hp.w_ne i), hpos (hr.z_ne i), hpos (hr.w_ne i)]

noncomputable def centeredWeight (s : ℝ) (a b : Fin n → ℂ) (p : LevelPoint n)
    (v : (ℂ × (Fin n → ℂ)) × ℂ) : Fin n → ℂ :=
  branchWeight s a b p (p.1 + v.1.1) (p.2.1 + v.2) (p.2.2 + v.1.2)

theorem centeredWeight_analytic {s : ℝ} {a b : Fin n → ℂ} {q : Fin n → ℝ} {C : ℂ}
    {p : LevelPoint n} (hp : CriticalLevelData s a b q C p.1 p.2.1 p.2.2) (i : Fin n) :
    AnalyticAt ℂ (fun v => centeredWeight s a b p v i) 0 := by
  let V := (ℂ × (Fin n → ℂ)) × ℂ
  have hsz : ((p.1 - a i) / (p.1 - a i)) ∈ slitPlane := by simp [div_self (sub_ne_zero.mpr (hp.z_ne i))]
  have hsw : ((p.2.1 - b i) / (p.2.1 - b i)) ∈ slitPlane := by simp [div_self (sub_ne_zero.mpr (hp.w_ne i))]
  have hz : AnalyticAt ℂ (fun v : V => powerBranch s (a i) p.1 (p.1 + v.1.1)) 0 :=
    (powerBranch_analytic s hsz).comp_of_eq (analyticAt_const.add (analyticAt_fst.comp analyticAt_fst)) (by simp)
  have hw : AnalyticAt ℂ (fun v : V => powerBranch s (b i) p.2.1 (p.2.1 + v.2)) 0 :=
    (powerBranch_analytic s hsw).comp_of_eq (analyticAt_const.add analyticAt_snd) (by simp)
  have hay : AnalyticAt ℂ (fun v : V => v.1.2 i) 0 := by
    exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) i
  exact ((analyticAt_const.add hay).mul hz).mul hw

abbrev ChartBase (n : ℕ) := ℂ × (Fin n → ℂ)

/-- Local simultaneous polynomial equations in the translated vertical coordinate. -/
structure PointPolynomialModel (s : ℝ) (a b : Fin n → ℂ) (q : Fin n → ℝ) (C : ℂ) (p : LevelPoint n) where
  radius : ℝ
  height : ℝ
  radius_pos : 0 < radius
  height_pos : 0 < height
  m : ℕ
  dQ : ℕ
  dR : ℕ
  P : ChartBase n → ℂ[X]
  Q : ChartBase n → ℂ[X]
  R : ChartBase n → ℂ[X]
  P_pos : 0 < m
  P_monic : ∀ v, (P v).Monic
  P_degree : ∀ v, (P v).natDegree = m
  Q_degree : ∀ v, (Q v).natDegree = dQ
  R_degree : ∀ v, (R v).natDegree = dR
  P_center : P 0 = X ^ m
  P_analytic : ∀ k v, ‖v‖ < radius → AnalyticAt ℂ (fun e => (P e).coeff k) v
  Q_analytic : ∀ k v, ‖v‖ < radius → AnalyticAt ℂ (fun e => (Q e).coeff k) v
  R_analytic : ∀ k v, ‖v‖ < radius → AnalyticAt ℂ (fun e => (R e).coeff k) v
  root_bound : ∀ v, ‖v‖ < radius → ∀ w, (P v).eval w = 0 → ‖w‖ < height / 2
  chart : ∀ z w, ‖z‖ < radius → ‖w‖ < height → InBranchChart a b p (p.1 + z) (p.2.1 + w)
  zeros : ∀ v w, ‖v‖ < radius → ‖w‖ < height →
    (((P v).eval w = 0 ∧ (Q v).eval w = 0 ∧ (R v).eval w = 0) ↔
      (∑ i, centeredWeight s a b p (v, w) i = C) ∧
      (∑ i, centeredWeight s a b p (v, w) i / (p.1 + v.1 - a i) = 0) ∧
      (∑ i, centeredWeight s a b p (v, w) i / (p.2.1 + w - b i) = 0))

theorem pointPolynomialModel_nonempty {s : ℝ} (hs : s < 1 / 2) (hs0 : s ≠ 0)
    {a b : Fin n → ℂ} (hb : Function.Injective b) {q : Fin n → ℝ} {C : ℂ} (hC : C ≠ 0)
    {p : LevelPoint n} (hp : CriticalLevelData s a b q C p.1 p.2.1 p.2.2) :
    Nonempty (PointPolynomialModel s a b q C p) := by
  let V := ChartBase n × ℂ
  let f : V → ℂ := fun v => (∑ i, centeredWeight s a b p v i) - C
  let g : V → ℂ := fun v => ∑ i, centeredWeight s a b p v i / (p.1 + v.1.1 - a i)
  let h : V → ℂ := fun v => ∑ i, centeredWeight s a b p v i / (p.2.1 + v.2 - b i)
  have hterm i := centeredWeight_analytic hp i
  have hsum {k : Fin n → V → ℂ} (hk : ∀ i, AnalyticAt ℂ (k i) 0) :
      AnalyticAt ℂ (fun v => ∑ i, k i v) 0 :=
    (Finset.analyticAt_sum Finset.univ (fun i _ => hk i)).congr
      (.of_forall fun v => Finset.sum_apply v _ _)
  have haF : AnalyticAt ℂ f 0 := (hsum hterm).sub analyticAt_const
  have haG : AnalyticAt ℂ g 0 := hsum fun i => by
    have hlin : AnalyticAt ℂ (fun v : V => p.1 + v.1.1 - a i) 0 :=
      (analyticAt_const.add (analyticAt_fst.comp analyticAt_fst)).sub analyticAt_const
    exact (hterm i).div hlin (by simpa using sub_ne_zero.mpr (hp.z_ne i))
  have haH : AnalyticAt ℂ h 0 := hsum fun i => by
    have hlin : AnalyticAt ℂ (fun v : V => p.2.1 + v.2 - b i) 0 :=
      (analyticAt_const.add analyticAt_snd).sub analyticAt_const
    exact (hterm i).div hlin (by simpa using sub_ne_zero.mpr (hp.w_ne i))
  have hcw (i : Fin n) : centeredWeight s a b p 0 i = p.2.2 i := by
    simp [centeredWeight, branchWeight, powerBranch_center s (hp.z_ne i), powerBranch_center s (hp.w_ne i)]
  have hf0 : f 0 = 0 := by simp [f, hcw, hp.level]
  have hg0 : g 0 = 0 := by simpa [g, hcw] using hp.left
  have hh0 : h 0 = 0 := by simpa [h, hcw] using hp.right
  have he : ∃ i, p.2.2 i ≠ 0 := by
    by_contra! hh
    apply hC
    simpa [hh] using hp.level.symm
  have hreg : ¬ ∀ᶠ w : ℂ in 𝓝 0, f (0, w) = 0 := by
    intro H
    have hsub : Tendsto (fun w : ℂ => w - p.2.1) (𝓝 p.2.1) (𝓝 0) := by
      simpa only [sub_self, id_eq] using (tendsto_id (x := 𝓝 p.2.1)).sub (tendsto_const_nhds (x := p.2.1))
    apply powerBranch_sum_regular hs hs0 hb hp.w_ne p.2.2 he C
    filter_upwards [hsub.eventually H] with w hw
    simpa [f, centeredWeight, branchWeight, powerBranch_center s (hp.z_ne _), add_sub_cancel_left, sub_eq_zero] using hw
  obtain ⟨m, dQ, dR, P, Q, R, hmp, hPm, hPd, hP0, hQd, hRd, hPa, hQa, hRa, hfit⟩ :=
    triple_analytic_germ_polynomials haF haG haH hf0 hg0 hh0 hreg
  have hchart : ∀ᶠ v : V in 𝓝 0, InBranchChart a b p (p.1 + v.1.1) (p.2.1 + v.2) := by
    have hz (i : Fin n) := eventually_powerBranch_domain (hp.z_ne i)
    have hw (i : Fin n) := eventually_powerBranch_domain (hp.w_ne i)
    have hz' : ContinuousAt (fun v : V => p.1 + v.1.1) 0 := by fun_prop
    have hw' : ContinuousAt (fun v : V => p.2.1 + v.2) 0 := by fun_prop
    have hzc : Tendsto (fun v : V => p.1 + v.1.1) (𝓝 0) (𝓝 p.1) := by
      simpa only [Prod.fst_zero, add_zero] using hz'.tendsto
    have hwc : Tendsto (fun v : V => p.2.1 + v.2) (𝓝 0) (𝓝 p.2.1) := by
      simpa only [Prod.snd_zero, add_zero] using hw'.tendsto
    exact (hzc.eventually (eventually_all.mpr hz)).and (hwc.eventually (eventually_all.mpr hw))
  obtain ⟨δ, hδ, hδfit⟩ := Metric.eventually_nhds_iff.mp (hfit.and hchart)
  have H := (analytic_coeffs_nearby m hPd hPa).and ((analytic_coeffs_nearby dQ hQd hQa).and
    ((analytic_coeffs_nearby dR hRd hRa).and
      (eventually_roots_near_zero hmp hPm hPd hP0 (fun k => (hPa k).continuousAt) (half_pos hδ))))
  obtain ⟨ε, hε, hεfit⟩ := Metric.eventually_nhds_iff.mp H
  let r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  have hrδ : r ≤ δ := min_le_left _ _
  have hrε : r ≤ ε := min_le_right _ _
  have hlocal (v : ChartBase n) (w : ℂ) (hv : ‖v‖ < r) (hw : ‖w‖ < δ) :
      dist (v, w) (0 : V) < δ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hv.trans_le hrδ, hw⟩
  have hbase (v : ChartBase n) (hv : ‖v‖ < r) : dist v 0 < ε := by
    rw [dist_zero_right]
    exact hv.trans_le hrε
  refine ⟨⟨r, δ, hr, hδ, m, dQ, dR, P, Q, R, hmp, hPm, hPd, hQd, hRd, hP0,
    fun k v hv => (hεfit (hbase v hv)).1 k,
    fun k v hv => (hεfit (hbase v hv)).2.1 k,
    fun k v hv => (hεfit (hbase v hv)).2.2.1 k,
    fun v hv => (hεfit (hbase v hv)).2.2.2, ?_, ?_⟩⟩
  · intro z w hz hw
    have hv : ‖(z, (0 : Fin n → ℂ))‖ < r := by simp [Prod.norm_def, hz]
    exact (hδfit (hlocal (z, 0) w hv hw)).2
  · intro v w hv hw
    simpa only [f, g, h, sub_eq_zero] using (hδfit (hlocal v w hv hw)).1

end PlanarSources

end

section

open Complex Filter Polynomial Set
open scoped BigOperators Topology

namespace PlanarSources

variable {n : ℕ} {s : ℝ} {a b : Fin n → ℂ} {q : Fin n → ℝ} {C : ℂ}

namespace PointPolynomialModel

variable {p : LevelPoint n} (M : PointPolynomialModel s a b q C p)

def CommonRoot (A : Fin n → ℂ) (z w : ℂ) : Prop :=
  (M.P (z, A)).eval w = 0 ∧ (M.Q (z, A)).eval w = 0 ∧ (M.R (z, A)).eval w = 0

def Saturated (A : Fin n → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < M.radius → ∃ w : ℂ, M.CommonRoot A z w

theorem resultant_test (A : Fin n → ℂ) (z : ℂ) :
    (∃ w, M.CommonRoot A z w) ↔
      ∀ η : ℂ, (M.P (z, A)).resultant (M.Q (z, A) + Polynomial.C η * M.R (z, A))
        M.m (max M.dQ M.dR) = 0 := by
  simpa only [CommonRoot, M.P_degree] using
    (common_root_iff_resultants (M.P_monic (z, A)) (max M.dQ M.dR)
      (by rw [M.Q_degree]; exact le_max_left _ _) (by rw [M.R_degree]; exact le_max_right _ _))

theorem saturated_from_frequent (A : Fin n → ℂ) (hA : ‖A‖ < M.radius) {z : ℂ}
    (hz : ‖z‖ < M.radius) (h : ∃ᶠ u in 𝓝[≠] z, ∃ w, M.CommonRoot A u w) : M.Saturated A := by
  have hb {u : ℂ} (hu : u ∈ Metric.ball 0 M.radius) : ‖(u, A)‖ < M.radius := by
    have hu' : ‖u‖ < M.radius := by simpa [Metric.mem_ball, dist_zero_right] using hu
    simpa only [Prod.norm_def, max_lt_iff] using And.intro hu' hA
  have han {P : ChartBase n → ℂ[X]}
      (hP : ∀ k v, ‖v‖ < M.radius → AnalyticAt ℂ (fun e => (P e).coeff k) v) (k : ℕ) :
      AnalyticOnNhd ℂ (fun u => (P (u, A)).coeff k) (Metric.ball 0 M.radius) :=
    fun u hu => (hP k (u, A) (hb hu)).comp₂ (f := id) (g := fun _ => A) analyticAt_id analyticAt_const
  have H := common_root_on_ball M.m (max M.dQ M.dR) 0 M.radius
    (fun u _ => M.P_monic (u, A)) (fun u _ => M.P_degree (u, A))
    (fun u _ => (M.Q_degree (u, A)).trans_le (le_max_left _ _))
    (fun u _ => (M.R_degree (u, A)).trans_le (le_max_right _ _))
    (han M.P_analytic) (han M.Q_analytic) (han M.R_analytic)
    (by simpa [Metric.mem_ball, dist_zero_right] using hz) h
  intro u hu
  exact H u (by simpa [Metric.mem_ball, dist_zero_right] using hu)

theorem nonisolated_implies_saturated {r : LevelPoint n}
    (hr : NonisolatedLevelPoint s a b q C r)
    (hz : ‖r.1 - p.1‖ < M.radius) (hw : ‖r.2.1 - p.2.1‖ < M.height)
    (hA : ‖branchParameter s a b p r - p.2.2‖ < M.radius) :
    M.Saturated (branchParameter s a b p r - p.2.2) := by
  classical
  let u := r.1 - p.1
  let v := r.2.1 - p.2.1
  let A := branchParameter s a b p r - p.2.2
  have hrchart : InBranchChart a b p r.1 r.2.1 := by
    simpa only [u, v, add_sub_cancel] using M.chart u v hz hw
  have htr : ∀ᶠ x : ℂ × ℂ in 𝓝[≠] (r.1, r.2.1),
      branchWeight s a b p x.1 x.2 (branchParameter s a b p r) = branchWeight s a b r x.1 x.2 r.2.2 :=
    nhdsWithin_le_nhds (branchWeight_recenter s a b p r hrchart)
  have hclose : ∀ᶠ x : ℂ × ℂ in 𝓝[≠] (r.1, r.2.1),
      ‖(x.1 - p.1, A)‖ < M.radius ∧ ‖x.2 - p.2.1‖ < M.height := by
    apply nhdsWithin_le_nhds
    have ht₁ : ContinuousAt (fun x : ℂ × ℂ => ‖(x.1 - p.1, A)‖) (r.1, r.2.1) := by fun_prop
    have ht₂ : ContinuousAt (fun x : ℂ × ℂ => ‖x.2 - p.2.1‖) (r.1, r.2.1) := by fun_prop
    refine (ht₁.tendsto.eventually_lt_const ?_).and (ht₂.tendsto.eventually_lt_const hw)
    simpa only [Prod.norm_def, max_lt_iff] using And.intro hz hA
  have hf : ∃ᶠ x : ℂ × ℂ in 𝓝[≠] (r.1, r.2.1), M.CommonRoot A (x.1 - p.1) (x.2 - p.2.1) := by
    refine (hr.and_eventually (htr.and hclose)).mono ?_
    rintro x ⟨hx, hxe, hc, hc'⟩
    apply (M.zeros (x.1 - p.1, A) (x.2 - p.2.1) hc hc').mpr
    simpa only [centeredWeight, A, add_sub_cancel, hxe] using And.intro hx.level (And.intro hx.left hx.right)
  let B : Set ℂ := {w | (M.P (u, A)).IsRoot w} \ {v}
  have hB : IsClosed B := ((M.P (u, A)).finite_setOfPred_isRoot (M.P_monic _).ne_zero).sdiff.isClosed
  have hBc : ∀ᶠ x : ℂ × ℂ in 𝓝[≠] (r.1, r.2.1), x.2 - p.2.1 ∉ B := by
    apply nhdsWithin_le_nhds
    have ht : ContinuousAt (fun x : ℂ × ℂ => x.2 - p.2.1) (r.1, r.2.1) := by fun_prop
    exact ht.tendsto.eventually (hB.isOpen_compl.mem_nhds (by simp [B, v]))
  have hf' : ∃ᶠ x : ℂ × ℂ in 𝓝 (r.1, r.2.1),
      (∃ w, M.CommonRoot A (x.1 - p.1) w) ∧ x.1 - p.1 ≠ u := by
    apply (frequently_nhdsWithin_iff.mp ((hf.and_eventually hBc).and_eventually self_mem_nhdsWithin)).mono
    rintro x ⟨⟨⟨hroot, hnot⟩, hne⟩, _⟩
    refine ⟨⟨_, hroot⟩, ?_⟩
    intro he
    apply hnot
    refine ⟨?_, ?_⟩
    · exact he ▸ hroot.1
    · intro hv
      apply hne
      exact Prod.ext (sub_left_inj.mp he) (sub_left_inj.mp hv)
  have ht : Tendsto (fun x : ℂ × ℂ => x.1 - p.1) (𝓝 (r.1, r.2.1)) (𝓝 u) := by
    exact (continuousAt_fst.sub continuousAt_const).tendsto
  apply M.saturated_from_frequent A hA hz
  exact frequently_nhdsWithin_iff.mpr <| ht.frequently hf'

theorem saturated_of_frequently {A : Fin n → ℂ} (hA : ‖A‖ < M.radius)
    (hs : ∃ᶠ B in 𝓝 A, M.Saturated B) : M.Saturated A := by
  intro z hz
  apply (M.resultant_test A z).mpr
  intro η
  let f := fun v : ChartBase n => (M.P v).resultant (M.Q v + Polynomial.C η * M.R v) M.m (max M.dQ M.dR)
  have hv : ‖(z, A)‖ < M.radius := by simpa [Prod.norm_def, max_lt_iff] using And.intro hz hA
  have hf : AnalyticAt ℂ f (z, A) := by
    refine analyticAt_resultant_coeff _ _ (fun k => M.P_analytic k _ hv) (fun k => ?_)
    simp only [coeff_add, coeff_C_mul]
    exact (M.Q_analytic k _ hv).add (analyticAt_const.mul (M.R_analytic k _ hv))
  have hfc : ContinuousAt (fun B => f (z, B)) A :=
    hf.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  exact tendsto_nhds_unique_of_frequently_eq hfc.tendsto tendsto_const_nhds
    (hs.mono fun B hB => (M.resultant_test B z).mp (hB z hz) η)

private theorem eval_continuousAt {P : ChartBase n → ℂ[X]} {m : ℕ}
    (hdeg : ∀ v, (P v).natDegree = m) {A : Fin n → ℂ} {z w : ℂ}
    (hP : ∀ k, ContinuousAt (fun v => (P v).coeff k) (z, A)) :
    ContinuousAt (fun x : ℂ × ℂ => (P (x.1, A)).eval x.2) (z, w) := by
  simp only [eval_eq_sum_range, hdeg]
  have hparam : ContinuousAt (fun x : ℂ × ℂ => (x.1, A)) (z, w) := by fun_prop
  have hterm (k : ℕ) : ContinuousAt (fun x : ℂ × ℂ => (P (x.1, A)).coeff k * x.2 ^ k) (z, w) := by
    have hc : ContinuousAt (fun x : ℂ × ℂ => (P (x.1, A)).coeff k) (z, w) :=
      (hP k).comp_of_eq (f := fun x : ℂ × ℂ => (x.1, A)) hparam rfl
    have hp : ContinuousAt (fun x : ℂ × ℂ => x.2 ^ k) (z, w) := by fun_prop
    exact (hc.mul hp).congr (.of_forall fun _ => rfl)
  exact tendsto_finsetSum _ (fun k _ => (hterm k).tendsto)

theorem saturated_has_cluster (A : Fin n → ℂ) (hA : ‖A‖ < M.radius) {z : ℂ}
    (hz : ‖z‖ < M.radius) (hs : M.Saturated A) :
    ∃ w : ℂ, ‖w‖ ≤ M.height / 2 ∧ M.CommonRoot A z w ∧
      ∃ᶠ x : ℂ × ℂ in 𝓝 (z, w), M.CommonRoot A x.1 x.2 ∧ x.1 ≠ z := by
  classical
  let U := Ultrafilter.of (𝓝[≠] z)
  let l : Filter ℂ := U
  have hU : l ≤ 𝓝[≠] z := Ultrafilter.of_le _
  have hzlim : Tendsto id l (𝓝 z) := (hU.trans nhdsWithin_le_nhds : l ≤ 𝓝 z)
  have hzne : ∀ᶠ u in l, u ≠ z := hU self_mem_nhdsWithin
  have hzsmall : ∀ᶠ u in l, ‖u‖ < M.radius := hzlim.norm.eventually_lt_const hz
  choose f hf using fun u => (show ∃ w, ‖u‖ < M.radius → M.CommonRoot A u w by
    by_cases hu : ‖u‖ < M.radius
    · obtain ⟨w, hw⟩ := hs u hu
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hu h).elim⟩)
  have hclosedball : ∀ᶠ u in l, f u ∈ Metric.closedBall 0 (M.height / 2) := by
    filter_upwards [hzsmall] with u hu
    have hbase : ‖(u, A)‖ < M.radius := by simpa [Prod.norm_def, max_lt_iff] using And.intro hu hA
    simpa [Metric.mem_closedBall, dist_zero_right] using (M.root_bound (u, A) hbase (f u) (hf u hu).1).le
  obtain ⟨w, hw, hwlim⟩ := (isCompact_closedBall (0 : ℂ) (M.height / 2)).ultrafilter_le_nhds'
    (U.map f) hclosedball
  have hlim : Tendsto (fun u => (u, f u)) l (𝓝 (z, w)) := hzlim.prodMk_nhds hwlim
  have hfreq : ∃ᶠ x : ℂ × ℂ in 𝓝 (z, w), M.CommonRoot A x.1 x.2 ∧ x.1 ≠ z :=
    hlim.frequently ((hzsmall.and hzne).mono (fun u ⟨hu, hne⟩ => ⟨hf u hu, hne⟩)).frequently
  have hbase : ‖(z, A)‖ < M.radius := by simpa [Prod.norm_def, max_lt_iff] using And.intro hz hA
  have hone {P : ChartBase n → ℂ[X]} (m : ℕ) (hd : ∀ v, (P v).natDegree = m)
      (ha : ∀ k, AnalyticAt ℂ (fun v => (P v).coeff k) (z, A))
      (he : ∀ u w, M.CommonRoot A u w → (P (u, A)).eval w = 0) : (P (z, A)).eval w = 0 :=
    tendsto_nhds_unique_of_frequently_eq (eval_continuousAt hd (fun k => (ha k).continuousAt)).tendsto
      tendsto_const_nhds (hfreq.mono fun x hx => he x.1 x.2 hx.1)
  exact ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hw,
    ⟨hone M.m M.P_degree (fun k => M.P_analytic k _ hbase) (fun _ _ hx => hx.1),
      hone M.dQ M.Q_degree (fun k => M.Q_analytic k _ hbase) (fun _ _ hx => hx.2.1),
      hone M.dR M.R_degree (fun k => M.R_analytic k _ hbase) (fun _ _ hx => hx.2.2)⟩, hfreq⟩

theorem cluster_is_nonisolated {r : LevelPoint n}
    (hp : CriticalLevelData s a b q C p.1 p.2.1 p.2.2)
    (hr : CriticalLevelData s a b q C r.1 r.2.1 r.2.2) {z w : ℂ}
    (hA : ‖branchParameter s a b p r - p.2.2‖ < M.radius)
    (hz : ‖z‖ < M.radius) (hw : ‖w‖ < M.height)
    (hroot : M.CommonRoot (branchParameter s a b p r - p.2.2) z w)
    (hfreq : ∃ᶠ x : ℂ × ℂ in 𝓝 (z, w),
      M.CommonRoot (branchParameter s a b p r - p.2.2) x.1 x.2 ∧ x.1 ≠ z) :
    let y : LevelPoint n := (p.1 + z, p.2.1 + w,
      branchWeight s a b p (p.1 + z) (p.2.1 + w) (branchParameter s a b p r))
    CriticalLevelData s a b q C y.1 y.2.1 y.2.2 ∧ NonisolatedLevelPoint s a b q C y := by
  dsimp only
  let A := branchParameter s a b p r - p.2.2
  let y : LevelPoint n := (p.1 + z, p.2.1 + w,
    branchWeight s a b p (p.1 + z) (p.2.1 + w) (branchParameter s a b p r))
  have hyp : branchParameter s a b p y = branchParameter s a b p r := by
    ext i
    dsimp [y, branchParameter, branchWeight]
    field_simp [powerBranch_ne_zero]
  have hdata {u v : ℂ} (hu : ‖u‖ < M.radius) (hv : ‖v‖ < M.height)
      (hzero : M.CommonRoot A u v) :
      CriticalLevelData s a b q C (p.1 + u) (p.2.1 + v)
        (branchWeight s a b p (p.1 + u) (p.2.1 + v) (branchParameter s a b p r)) := by
    have hbase : ‖(u, A)‖ < M.radius := by simpa [Prod.norm_def, max_lt_iff] using And.intro hu hA
    have hh := (M.zeros (u, A) v hbase hv).mp hzero
    have hc := M.chart u v hu hv
    have hleft i := sub_ne_zero.mp (div_ne_zero_iff.mp (slitPlane_ne_zero (hc.1 i))).1
    have hright i := sub_ne_zero.mp (div_ne_zero_iff.mp (slitPlane_ne_zero (hc.2 i))).1
    have hweights : centeredWeight s a b p ((u, A), v) =
        branchWeight s a b p (p.1 + u) (p.2.1 + v) (branchParameter s a b p r) := by
      simp [centeredWeight, A]
    rw [hweights] at hh
    exact ⟨hleft, hright, branchWeight_has_size hp hr hleft hright, hh.1, hh.2.1, hh.2.2⟩
  refine ⟨hdata hz hw hroot, ?_⟩
  change NonisolatedLevelPoint s a b q C y
  have hchart : InBranchChart a b p y.1 y.2.1 := M.chart z w hz hw
  have htrans := branchWeight_recenter s a b p y hchart
  have hshift : Tendsto (fun x : ℂ × ℂ => (p.1 + x.1, p.2.1 + x.2))
      (𝓝 (z, w)) (𝓝 (y.1, y.2.1)) := by
    change ContinuousAt (fun x : ℂ × ℂ => (p.1 + x.1, p.2.1 + x.2)) (z, w)
    fun_prop
  have hclose : ∀ᶠ x : ℂ × ℂ in 𝓝 (z, w), ‖x.1‖ < M.radius ∧ ‖x.2‖ < M.height := by
    exact ((continuousAt_fst (p := (z, w))).tendsto.norm.eventually_lt_const hz).and
      ((continuousAt_snd (p := (z, w))).tendsto.norm.eventually_lt_const hw)
  apply frequently_nhdsWithin_iff.mpr
  apply hshift.frequently
  refine (hfreq.and_eventually ((hshift.eventually htrans).and hclose)).mono ?_
  rintro x ⟨⟨hx, hne⟩, ht, h₁, h₂⟩
  rw [hyp] at ht
  refine ⟨ht ▸ hdata h₁ h₂ hx, ?_⟩
  intro he
  exact hne (add_left_cancel (congrArg Prod.fst he))

end PointPolynomialModel

theorem no_nonisolated_level_points (hs : s < 1 / 2) (hs0 : s ≠ 0)
    (ha : Function.Injective a) (hb : Function.Injective b) (hq : ∀ i, 0 < q i) (hC : C ≠ 0) :
    ∀ p : LevelPoint n, CriticalLevelData s a b q C p.1 p.2.1 p.2.2 →
      ¬NonisolatedLevelPoint s a b q C p := by
  let K : Set (LevelPoint n) := {p | CriticalLevelData s a b q C p.1 p.2.1 p.2.2}
  let S : Set (LevelPoint n) := K ∩ {p | NonisolatedLevelPoint s a b q C p}
  have hK : IsCompact K := critical_level_compact hs0 hs ha hb hq hC
  classical
  have hS : IsClosed S := by
    apply isClosed_of_closure_subset
    intro p hp
    have hpK : p ∈ K := (closure_minimal inter_subset_left hK.isClosed) hp
    obtain ⟨M⟩ := pointPolynomialModel_nonempty hs hs0 hb hC hpK
    have hParam := branchParameter_at_center (s := s) hpK.z_ne hpK.w_ne
    have hctr : InBranchChart a b p p.1 p.2.1 := by
      simpa only [add_zero] using M.chart 0 0 (by simpa using M.radius_pos) (by simpa using M.height_pos)
    have ht : Tendsto (fun r => branchParameter s a b p r - p.2.2) (𝓝 p) (𝓝 0) := by
      simpa only [hParam, sub_self] using (branchParameter_continuousAt (s := s) hctr).tendsto.sub
        (tendsto_const_nhds (x := p.2.2))
    have hA := ht.norm.eventually_lt_const (by simpa using M.radius_pos)
    have hz : ∀ᶠ r : LevelPoint n in 𝓝 p, ‖r.1 - p.1‖ < M.radius := by
      simpa only [Metric.mem_ball, dist_eq_norm] using
        (continuousAt_fst (p := p)).tendsto.eventually (Metric.ball_mem_nhds _ M.radius_pos)
    have hw : ∀ᶠ r : LevelPoint n in 𝓝 p, ‖r.2.1 - p.2.1‖ < M.height := by
      have hcont : ContinuousAt (fun r : LevelPoint n => r.2.1) p := by fun_prop
      simpa only [Metric.mem_ball, dist_eq_norm] using
        hcont.tendsto.eventually (Metric.ball_mem_nhds _ M.height_pos)
    have hfreq : ∃ᶠ A : Fin n → ℂ in 𝓝 0, M.Saturated A := by
      apply ht.frequently
      exact ((mem_closure_iff_frequently.mp hp).and_eventually (hz.and (hw.and hA))).mono (fun r hr =>
        M.nonisolated_implies_saturated hr.1.2 hr.2.1 hr.2.2.1 hr.2.2.2)
    have h0 : ‖(0 : Fin n → ℂ)‖ < M.radius := by simpa using M.radius_pos
    have hz0 : ‖(0 : ℂ)‖ < M.radius := by simpa using M.radius_pos
    have hsat := M.saturated_of_frequently h0 hfreq
    obtain ⟨w, hw, hwroot, hwfreq⟩ := M.saturated_has_cluster 0 h0 hz0 hsat
    have hww : w = 0 := by
      have H := hwroot.1
      change (M.P 0).eval w = 0 at H
      rw [M.P_center, eval_pow, eval_X] at H
      exact (pow_eq_zero_iff (Nat.ne_of_gt M.P_pos)).mp H
    subst w
    have hA0 : ‖branchParameter s a b p p - p.2.2‖ < M.radius := by simpa [hParam] using M.radius_pos
    have H := M.cluster_is_nonisolated hpK hpK hA0 hz0 (show ‖(0 : ℂ)‖ < M.height by simpa using M.height_pos)
      (by simpa [hParam] using hwroot) (by simpa [hParam] using hwfreq)
    have hpbad : NonisolatedLevelPoint s a b q C p := by
      have he : branchWeight s a b p p.1 p.2.1 (branchParameter s a b p p) = p.2.2 :=
        branchWeight_parameter s a b p p
      simpa only [add_zero, he, Prod.eta] using H.2
    exact ⟨hpK, hpbad⟩
  intro p hp hpb
  have hSC' : IsCompact S := hK.of_isClosed_subset hS inter_subset_left
  obtain ⟨r, hr, hmax⟩ := hSC'.exists_isMaxOn ⟨p, hp, hpb⟩
    ((continuous_norm.comp continuous_fst).continuousOn : ContinuousOn (fun x : LevelPoint n => ‖x.1‖) S)
  have hrK := hr.1
  obtain ⟨M⟩ := pointPolynomialModel_nonempty hs hs0 hb hC hrK
  have hParam := branchParameter_at_center (s := s) hrK.z_ne hrK.w_ne
  have hA0 : ‖branchParameter s a b r r - r.2.2‖ < M.radius := by simpa [hParam] using M.radius_pos
  have hz0 : ‖r.1 - r.1‖ < M.radius := by simpa using M.radius_pos
  have hw0 : ‖r.2.1 - r.2.1‖ < M.height := by simpa using M.height_pos
  have hsat := M.nonisolated_implies_saturated hr.2 hz0 hw0 hA0
  have heb : ∃ z : ℂ, ‖z‖ < M.radius ∧ ‖r.1‖ < ‖r.1 + z‖ := by
    by_cases hr0 : r.1 = 0
    · refine ⟨((M.radius / 2 : ℝ) : ℂ), ?_⟩
      rw [hr0, zero_add, norm_zero, Complex.norm_of_nonneg (half_pos M.radius_pos).le]
      exact ⟨half_lt_self M.radius_pos, half_pos M.radius_pos⟩
    · let δ := M.radius / (2 * ‖r.1‖)
      have hdpos : 0 < δ := div_pos M.radius_pos (by positivity)
      have hn : 0 < ‖r.1‖ := norm_pos_iff.mpr hr0
      refine ⟨(δ : ℂ) * r.1, ?_, ?_⟩
      · rw [norm_mul, Complex.norm_of_nonneg hdpos.le]
        have he : δ * ‖r.1‖ = M.radius / 2 := by dsimp [δ]; field_simp [hn.ne']
        rw [he]
        exact half_lt_self M.radius_pos
      · rw [show r.1 + (δ : ℂ) * r.1 = (1 + (δ : ℂ)) * r.1 by ring,
          norm_mul, ← ofReal_one, ← ofReal_add,
          Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + δ)]
        nlinarith
  obtain ⟨z, hz, hbig⟩ := heb
  obtain ⟨w, hw, hwroot, hwfreq⟩ := M.saturated_has_cluster _ hA0 hz hsat
  have hw' : ‖w‖ < M.height := hw.trans_lt (half_lt_self M.height_pos)
  have hnew := M.cluster_is_nonisolated hrK hrK hA0 hz hw' hwroot hwfreq
  exact (not_lt_of_ge (isMaxOn_iff.mp hmax _ hnew)) hbig


end PlanarSources

end

section

open Complex Filter Set
open scoped BigOperators Topology ContDiff

namespace PlanarSources

private theorem analytic_implicit_graph {F : ℂ × ℂ → ℂ} {z w γ : ℂ}
    (ha : AnalyticAt ℂ F (z, w)) (hd : HasDerivAt (fun u => F (z, u)) γ w) (hγ : γ ≠ 0) :
    ∃ ψ : ℂ → ℂ, ψ z = w ∧ AnalyticAt ℂ ψ z ∧
      (∀ᶠ u in 𝓝 z, F (u, ψ u) = F (z, w)) ∧
      ∀ᶠ x in 𝓝 (z, w), F x = F (z, w) ↔ ψ x.1 = x.2 := by
  have hvertical : HasFDerivAt (fun u : ℂ => (z, u)) (ContinuousLinearMap.inr ℂ ℂ ℂ) w := by
    have H := (ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt (x := w)
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (hasFDerivAt_const_add_iff ((z, 0) : ℂ × ℂ)).mpr H
  have H := ha.differentiableAt.hasFDerivAt.comp w hvertical
  have hj : (fderiv ℂ F (z, w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    let e := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 γ hγ)
    have hh : HasFDerivAt (fun u => F (z, u)) (e : ℂ →L[ℂ] ℂ) w := hd.hasFDerivAt_equiv hγ
    rw [H.unique hh]
    exact ContinuousLinearMap.isInvertible_equiv
  let h : ContDiffAt ℂ ω F (z, w) := ha.contDiffAt
  refine ⟨h.implicitFunction (by simp) hj, h.implicitFunction_apply_self (by simp) hj,
    (h.contDiffAt_implicitFunction (by simp) hj).analyticAt,
    h.eventually_apply_implicitFunction (by simp) hj, h.eventually_apply_eq_iff_implicitFunction (by simp) hj⟩

variable {n : ℕ} {s : ℝ} {a b : Fin n → ℂ} {q : Fin n → ℝ} {C : ℂ} {p : LevelPoint n}

noncomputable def chartLeft (s : ℝ) (a b : Fin n → ℂ) (p : LevelPoint n) (x : ℂ × ℂ) : ℂ :=
  ∑ i, branchWeight s a b p x.1 x.2 p.2.2 i / (x.1 - a i)

noncomputable def chartRight (s : ℝ) (a b : Fin n → ℂ) (p : LevelPoint n) (x : ℂ × ℂ) : ℂ :=
  ∑ i, branchWeight s a b p x.1 x.2 p.2.2 i / (x.2 - b i)

theorem chart_analytic (x : ℂ × ℂ) (hx : InBranchChart a b p x.1 x.2) :
    AnalyticAt ℂ (chartLeft s a b p) x ∧ AnalyticAt ℂ (chartRight s a b p) x := by
  have hterm (i : Fin n) : AnalyticAt ℂ (fun y : ℂ × ℂ => branchWeight s a b p y.1 y.2 p.2.2 i) x :=
    (analyticAt_const.mul ((powerBranch_analytic s (hx.1 i)).comp analyticAt_fst)).mul
      ((powerBranch_analytic s (hx.2 i)).comp analyticAt_snd)
  constructor
  · exact (Finset.analyticAt_sum Finset.univ (fun i _ => (hterm i).div
      (analyticAt_fst.sub analyticAt_const) (div_ne_zero_iff.mp (slitPlane_ne_zero (hx.1 i))).1)).congr
      (.of_forall fun y => Finset.sum_apply y _ _)
  · exact (Finset.analyticAt_sum Finset.univ (fun i _ => (hterm i).div
      (analyticAt_snd.sub analyticAt_const) (div_ne_zero_iff.mp (slitPlane_ne_zero (hx.2 i))).1)).congr
      (.of_forall fun y => Finset.sum_apply y _ _)

theorem chartLeft_vertical (hp : CriticalLevelData s a b q C p.1 p.2.1 p.2.2) :
    HasDerivAt (fun u => chartLeft s a b p (p.1, u))
      ((s : ℂ) * ∑ i, p.2.2 i / ((p.1 - a i) * (p.2.1 - b i))) p.2.1 := by
  have hD (i : Fin n) : HasDerivAt
      (fun u => branchWeight s a b p p.1 u p.2.2 i / (p.1 - a i))
      ((s : ℂ) * (p.2.2 i / ((p.1 - a i) * (p.2.1 - b i)))) p.2.1 := by
    have hw : (p.2.1 - b i) / (p.2.1 - b i) ∈ slitPlane := by simp [div_self (sub_ne_zero.mpr (hp.w_ne i))]
    have H := ((powerBranch_hasDerivAt s hw).const_mul (p.2.2 i * powerBranch s (a i) p.1 p.1)).div_const
      (p.1 - a i)
    simpa [branchWeight, powerBranch_center s (hp.z_ne i), powerBranch_center s (hp.w_ne i),
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using H
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hD i

private theorem graph_potential_deriv {ψ : ℂ → ℂ} {z : ℂ} (hψ : DifferentiableAt ℂ ψ z)
    (hchart : InBranchChart a b p z (ψ z)) :
    HasDerivAt (fun u => ∑ i, branchWeight s a b p u (ψ u) p.2.2 i)
      ((s : ℂ) * (chartLeft s a b p (z, ψ z) + deriv ψ z * chartRight s a b p (z, ψ z))) z := by
  have ht (i : Fin n) := ((powerBranch_hasDerivAt s (hchart.1 i)).const_mul (p.2.2 i)).mul
    ((powerBranch_hasDerivAt s (hchart.2 i)).comp z hψ.hasDerivAt)
  have ht' (i : Fin n) : HasDerivAt (fun u => branchWeight s a b p u (ψ u) p.2.2 i)
      ((s : ℂ) * (branchWeight s a b p z (ψ z) p.2.2 i / (z - a i) +
        deriv ψ z * (branchWeight s a b p z (ψ z) p.2.2 i / (ψ z - b i)))) z := by
    have D := ht i
    let A := powerBranch s (a i) p.1 z
    let B := powerBranch s (b i) p.2.1 (ψ z)
    change HasDerivAt (fun u => branchWeight s a b p u (ψ u) p.2.2 i)
      (p.2.2 i * ((s : ℂ) * A / (z - a i)) * B +
        (p.2.2 i * A) * (((s : ℂ) * B / (ψ z - b i)) * deriv ψ z)) z at D
    have hEq : p.2.2 i * ((s : ℂ) * A / (z - a i)) * B +
        (p.2.2 i * A) * (((s : ℂ) * B / (ψ z - b i)) * deriv ψ z) =
      (s : ℂ) * (branchWeight s a b p z (ψ z) p.2.2 i / (z - a i) +
        deriv ψ z * (branchWeight s a b p z (ψ z) p.2.2 i / (ψ z - b i))) := by
      change _ = (s : ℂ) * (p.2.2 i * A * B / (z - a i) +
        deriv ψ z * (p.2.2 i * A * B / (ψ z - b i)))
      ring
    exact hEq ▸ D
  simp only [chartLeft, chartRight, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ht' i

theorem chart_critical_accumulation (hp : CriticalLevelData s a b q C p.1 p.2.1 p.2.2)
    (hD : ((s : ℂ) * ∑ i, p.2.2 i / ((p.1 - a i) * (p.2.1 - b i))) ≠ 0)
    {χ : ℂ → ℂ} (hχ : ContinuousAt χ p.1) (hχp : χ p.1 = p.2.1)
    (hfreq : ∃ᶠ z in 𝓝[≠] p.1, chartLeft s a b p (z, χ z) = 0 ∧ chartRight s a b p (z, χ z) = 0) :
    NonisolatedLevelPoint s a b q C p := by
  have hweights : branchWeight s a b p p.1 p.2.1 p.2.2 = p.2.2 := by
    ext i
    simp [branchWeight, powerBranch_center s (hp.z_ne i), powerBranch_center s (hp.w_ne i)]
  have hbase : InBranchChart a b p p.1 p.2.1 :=
    ⟨fun i => by simp [div_self (sub_ne_zero.mpr (hp.z_ne i))],
      fun i => by simp [div_self (sub_ne_zero.mpr (hp.w_ne i))]⟩
  have han := chart_analytic (s := s) (p.1, p.2.1) hbase
  obtain ⟨ψ, hψp, hψan, hleft, hiff⟩ := analytic_implicit_graph han.1 (chartLeft_vertical hp) hD
  have hleft0 : chartLeft s a b p (p.1, p.2.1) = 0 := by simpa only [chartLeft, hweights] using hp.left
  have hχlim : Tendsto (fun z => (z, χ z)) (𝓝 p.1) (𝓝 (p.1, p.2.1)) := by
    simpa only [hχp, id_eq] using (tendsto_id (x := 𝓝 p.1)).prodMk_nhds hχ.tendsto
  have hrightfreq : ∃ᶠ z in 𝓝[≠] p.1, chartRight s a b p (z, ψ z) = 0 := by
    refine (hfreq.and_eventually (nhdsWithin_le_nhds (hχlim.eventually hiff))).mono ?_
    rintro z ⟨⟨hl, hr⟩, hi⟩
    have he := hi.mp (hl.trans hleft0.symm)
    simpa only [he] using hr
  have hψgraph : AnalyticAt ℂ (fun z => (z, ψ z)) p.1 := analyticAt_id.prod hψan
  have hrightan := han.2.comp_of_eq hψgraph (by simp [hψp])
  have hright := (hrightan.frequently_eq_iff_eventually_eq analyticAt_const).mp hrightfreq
  have hψlim : Tendsto ψ (𝓝 p.1) (𝓝 p.2.1) := by
    simpa only [hψp] using hψan.continuousAt.tendsto
  have hchart : ∀ᶠ z in 𝓝 p.1, InBranchChart a b p z (ψ z) :=
    (eventually_all.mpr fun i => eventually_powerBranch_domain (hp.z_ne i)).and
      (hψlim.eventually (eventually_all.mpr fun i => eventually_powerBranch_domain (hp.w_ne i)))
  have hderiv : ∀ᶠ z in 𝓝 p.1, HasDerivAt
      (fun u => ∑ i, branchWeight s a b p u (ψ u) p.2.2 i) 0 z := by
    filter_upwards [hψan.eventually_analyticAt, hchart, hleft, hright] with z hψ hc hl hr
    change chartRight s a b p (z, ψ z) = 0 at hr
    simpa [hl, hleft0, hr] using graph_potential_deriv (s := s) hψ.differentiableAt hc
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.mp hderiv
  have hlevel : ∀ᶠ z in 𝓝 p.1, ∑ i, branchWeight s a b p z (ψ z) p.2.2 i = C := by
    filter_upwards [Metric.ball_mem_nhds p.1 hr] with z hz
    have E := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball p.1 r).isPreconnected
      (fun z hz => (H hz).differentiableAt.differentiableWithinAt) (fun z hz => (H hz).deriv)
      hz (Metric.mem_ball_self hr)
    exact E.trans (by simpa only [hψp, hweights] using hp.level)
  have htarget : Tendsto (fun z => (z, ψ z)) (𝓝[≠] p.1) (𝓝[≠] (p.1, p.2.1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hψp] using hψgraph.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have hf : ∀ᶠ z in 𝓝[≠] p.1, z ≠ p.1 := self_mem_nhdsWithin
      exact hf.mono fun z hz h => hz (congrArg Prod.fst h)
  apply htarget.frequently
  have hadata : ∀ᶠ z in 𝓝[≠] p.1, InBranchChart a b p z (ψ z) ∧
      (∑ i, branchWeight s a b p z (ψ z) p.2.2 i = C) ∧
      chartLeft s a b p (z, ψ z) = chartLeft s a b p (p.1, p.2.1) ∧
      chartRight s a b p (z, ψ z) = 0 :=
    nhdsWithin_le_nhds (hchart.and (hlevel.and (hleft.and hright)))
  refine hadata.frequently.mono ?_
  rintro z ⟨hc, hl, hgl, hgr⟩
  have hza i := sub_ne_zero.mp (div_ne_zero_iff.mp (slitPlane_ne_zero (hc.1 i))).1
  have hwb i := sub_ne_zero.mp (div_ne_zero_iff.mp (slitPlane_ne_zero (hc.2 i))).1
  refine ⟨hza, hwb, ?_, hl, hgl.trans hleft0, hgr⟩
  intro i
  simpa only [branchParameter_at_center (s := s) hp.z_ne hp.w_ne] using branchWeight_has_size hp hp hza hwb i

end PlanarSources

end

section

open Complex Filter Set
open scoped BigOperators Topology

namespace PlanarSources

variable {n : ℕ}

noncomputable def physicalWeight (s : ℝ) (a : Fin n → ℂ) (q : Fin n → ℝ) (z : ℂ) (i : Fin n) : ℂ :=
  ((q i * ‖z - a i‖ ^ (2 * s) : ℝ) : ℂ)

def PlaneEquilibrium (α : ℝ) (a : Fin n → ℂ) (q : Fin n → ℝ) (z : ℂ) : Prop :=
  (∀ i, z ≠ a i) ∧ ∑ i, ((q i / ‖z - a i‖ ^ α : ℝ) : ℂ) * (z - a i) = 0

private theorem physicalWeight_div (α : ℝ) (q : ℝ) {v : ℂ} (hv : v ≠ 0) :
    ((q * ‖v‖ ^ (2 * (1 - α / 2)) : ℝ) : ℂ) / v =
      starRingEnd ℂ (((q / ‖v‖ ^ α : ℝ) : ℂ) * v) := by
  apply (div_eq_iff hv).mpr
  rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (starRingEnd ℂ v) v,
    mul_conj, normSq_eq_norm_sq, ← ofReal_mul]
  congr 1
  have hn := norm_pos_iff.mpr hv
  rw [show 2 * (1 - α / 2) = 2 - α by ring, Real.rpow_sub hn,
    show ‖v‖ ^ (2 : ℝ) = ‖v‖ ^ (2 : ℕ) by norm_cast]
  ring

theorem PlaneEquilibrium.complex_equations {α : ℝ} {a : Fin n → ℂ} {q : Fin n → ℝ} {z : ℂ}
    (hz : PlaneEquilibrium α a q z) :
    (∑ i, physicalWeight (1 - α / 2) a q z i / (z - a i) = 0) ∧
    (∑ i, physicalWeight (1 - α / 2) a q z i / (starRingEnd ℂ z - starRingEnd ℂ (a i)) = 0) := by
  have hleft : ∑ i, physicalWeight (1 - α / 2) a q z i / (z - a i) = 0 := by
    simp only [physicalWeight, physicalWeight_div α _ (sub_ne_zero.mpr (hz.1 _)), ← map_sum, hz.2, map_zero]
  refine ⟨hleft, ?_⟩
  simpa only [map_sum, map_div₀, map_sub, physicalWeight, Complex.conj_ofReal, map_zero] using
    congrArg (starRingEnd ℂ) hleft

private theorem physicalWeight_centered (s : ℝ) (a : Fin n → ℂ) (q : Fin n → ℝ)
    {c z : ℂ} (hc : ∀ i, c ≠ a i) (hz : ∀ i, (z - a i) / (c - a i) ∈ slitPlane) :
    let b := fun i => starRingEnd ℂ (a i)
    let p : LevelPoint n := (c, starRingEnd ℂ c, physicalWeight s a q c)
    branchWeight s a b p z (starRingEnd ℂ z) p.2.2 = physicalWeight s a q z := by
  dsimp only
  ext i
  have hza : z ≠ a i := sub_ne_zero.mp (div_ne_zero_iff.mp (slitPlane_ne_zero (hz i))).1
  have hcn := norm_pos_iff.mpr (sub_ne_zero.mpr (hc i))
  have hzn := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  rw [branchWeight, powerBranch_conj s (hz i), mul_assoc, mul_conj, normSq_eq_norm_sq]
  simp only [physicalWeight, powerBranch_norm s (hc i) hza, ← ofReal_mul]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hzn.le hcn.le), mul_comm s,
    Real.div_rpow hzn.le hcn.le]
  field_simp [(Real.rpow_pos_of_pos hcn (2 * s)).ne']
  norm_num [mul_comm s]

theorem planar_power_isolated {α : ℝ} (hα : 1 < α) (hα2 : α ≠ 2) (hn : 0 < n)
    (a : Fin n → ℂ) (ha : Function.Injective a) (q : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    {c : ℂ} (hc : PlaneEquilibrium α a q c) :
    ∀ᶠ z in 𝓝[≠] c, ¬PlaneEquilibrium α a q z := by
  let s := 1 - α / 2
  have hs : s < 1 / 2 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by intro hz; apply hα2; dsimp [s] at hz; linarith
  let b := fun i => starRingEnd ℂ (a i)
  have hb : Function.Injective b := Complex.conjLIE.injective.comp ha
  let Y := physicalWeight s a q c
  let p : LevelPoint n := (c, starRingEnd ℂ c, Y)
  let C := ∑ i, Y i
  have ht : ∀ i, 0 < q i * ‖c - a i‖ ^ (2 * s) := fun i =>
    mul_pos (hq i) (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hc.1 i))) _)
  have hfnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hC : C ≠ 0 := by
    have H := Finset.sum_pos (fun i _ => ht i) hfnonempty
    change (∑ i, ((q i * ‖c - a i‖ ^ (2 * s) : ℝ) : ℂ)) ≠ 0
    rw [← Complex.ofReal_sum]
    exact_mod_cast H.ne'
  have he := hc.complex_equations
  have hp : CriticalLevelData s a b q C p.1 p.2.1 p.2.2 := by
    refine ⟨hc.1, fun i hi => hc.1 i (Complex.conjLIE.injective hi), ?_, rfl, he.1, he.2⟩
    intro i
    change ‖Y i‖ = q i * ‖c - a i‖ ^ s * ‖starRingEnd ℂ c - starRingEnd ℂ (a i)‖ ^ s
    simp only [Y, physicalWeight]
    rw [Complex.norm_of_nonneg (ht i).le, ← map_sub, Complex.norm_conj,
      two_mul, Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr (hc.1 i))), mul_assoc]
  have hD : ((s : ℂ) * ∑ i, p.2.2 i / ((p.1 - a i) * (p.2.1 - b i))) ≠ 0 := by
    apply mul_ne_zero (by exact_mod_cast hs0)
    have H (i : Fin n) : p.2.2 i / ((p.1 - a i) * (p.2.1 - b i)) =
        ((q i * ‖c - a i‖ ^ (2 * s) / ‖c - a i‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
      dsimp [p, b, Y, physicalWeight]
      rw [← map_sub, mul_conj, normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_pow]
    simp_rw [H]
    rw [← Complex.ofReal_sum]
    exact_mod_cast (Finset.sum_pos (fun i _ => div_pos (ht i) (pow_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hc.1 i))) 2)) hfnonempty).ne'
  by_contra hneg
  have hfreq : ∃ᶠ z in 𝓝[≠] c, PlaneEquilibrium α a q z :=
    (not_eventually.mp hneg).mono fun _ hz => not_not.mp hz
  apply no_nonisolated_level_points hs hs0 ha hb hq hC p hp
  apply chart_critical_accumulation hp hD Complex.continuous_conj.continuousAt rfl
  have H : ∀ᶠ z in 𝓝[≠] c, ∀ i, (z - a i) / (c - a i) ∈ slitPlane :=
    nhdsWithin_le_nhds (eventually_all.mpr fun i => eventually_powerBranch_domain (hc.1 i))
  refine (hfreq.and_eventually H).mono ?_
  rintro z ⟨hz, hzc⟩
  have hy : branchWeight s a b p z (starRingEnd ℂ z) p.2.2 = physicalWeight s a q z :=
    physicalWeight_centered s a q hc.1 hzc
  simp only [chartLeft, chartRight, hy]
  exact hz.complex_equations

theorem full_planar_isolation (α : ℝ) (hα : 1 < α) (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hp : Function.Injective p)
    (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (c : EuclideanSpace ℝ (Fin 2))
    (hc : (∀ i, c ≠ p i) ∧ ∑ i, (q i / ‖c - p i‖ ^ α) • (c - p i) = 0) :
    ∀ᶠ x in 𝓝[≠] c, ¬ ((∀ i, x ≠ p i) ∧ ∑ i, (q i / ‖x - p i‖ ^ α) • (x - p i) = 0) := by
  by_cases h : α = 2
  · subst α
    exact logarithmic_isolated hn p hp q hq c
  let a := plane ∘ p
  have hcP (x : EuclideanSpace ℝ (Fin 2))
      (hx : (∀ i, x ≠ p i) ∧ ∑ i, (q i / ‖x - p i‖ ^ α) • (x - p i) = 0) :
      PlaneEquilibrium α a q (plane x) := by
    refine ⟨fun i hi => hx.1 i (plane_injective hi), ?_⟩
    simpa only [a, Function.comp_apply, ← plane_norm (x - _), map_sub, map_sum, map_smul,
      Complex.real_smul, map_zero] using congrArg plane hx.2
  have H := planar_power_isolated hα h (by omega) a (plane_injective.comp hp) q hq (hcP c hc)
  have ht : Tendsto plane (𝓝[≠] c) (𝓝[≠] plane c) := by
    have hcne : ∀ᶠ x in 𝓝[≠] c, x ≠ c := self_mem_nhdsWithin
    exact tendsto_nhdsWithin_iff.mpr ⟨plane_isometry.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hcne.mono fun _ hx he => hx (plane_injective he)⟩
  exact (ht.eventually H).mono fun x hx he => hx (hcP x he)


end PlanarSources

end

theorem OMA.solution : type_of% @OMA.S_mo_232728.main := by
  intro α ha n hn p hp q hq c hc
  exact PlanarSources.full_planar_isolation α ha n hn p hp q hq c hc
