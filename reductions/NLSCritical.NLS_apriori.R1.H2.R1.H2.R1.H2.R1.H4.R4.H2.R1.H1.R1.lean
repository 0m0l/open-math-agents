import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H4.R4.H2.R1.H1.R1` of short-time perturbation `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H4.R4.H2.R1.H1` (flattened 4-child Wave-3 reduction).
Credit: @ssydyc2

- `H1`: Homogeneous `(10/3, 10/3)` Strichartz on Schwartz functions and `L^8 L^{12/5}` gradient Duhamel.
- `H2`: Pointwise residual gradient representation `Fe` and `B8` Duhamel triangle splits.
- `H3`: Qualitative `B8 a b s.u ≠ ⊤` for exact `LocalSchwartzSolution l`.
- `H4`: Quintic nonlinear Duhamel `B8` estimate on both `[c, d]` and `[-l, l]`.
- `main`: combines `H1..H3` into residual Duhamel control, then runs forward/backward cubic IVT bootstrap with `H4`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1_H1_R1

open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace EuclideanGeometry
open scoped Laplacian ContDiff ENNReal

private lemma lintegral_Icc_split {G : ℝ → ℝ≥0∞} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ t in Icc a c, G t = (∫⁻ t in Icc a b, G t) + ∫⁻ t in Icc b c, G t := by
  have hun : Icc a c = Icc a b ∪ Ioc b c := (Icc_union_Ioc_eq_Icc hab hbc).symm
  have hdisj : Disjoint (Icc a b) (Ioc b c) := Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
  rw [hun, lintegral_union measurableSet_Ioc hdisj, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma lintegral_Icc_self_zero (G : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Icc a a, G t = 0 := by
  rw [Set.Icc_self, Measure.restrict_eq_zero.mpr (by simp [Real.volume_singleton]), lintegral_zero_measure]

private lemma continuousOn_lintegral_toReal {a b : ℝ} {G : ℝ → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict (Icc a b)))
    (hab : a ≤ b) (hfin : ∫⁻ t in Icc a b, G t ≠ ⊤) :
    ContinuousOn (fun t => (∫⁻ r in Icc a t, G r).toReal) (Icc a b) := by
  let Gm : ℝ → ℝ≥0∞ := hG.mk G
  have hGm_m : Measurable Gm := hG.measurable_mk
  have hGm_ae : G =ᵐ[volume.restrict (Icc a b)] Gm := hG.ae_eq_mk
  have hfin_m : ∫⁻ t in Icc a b, Gm t ≠ ⊤ := by rwa [← lintegral_congr_ae hGm_ae]
  let f : ℝ → ℝ := (Icc a b).indicator (fun r => (Gm r).toReal)
  have hf_int : Integrable f volume := by
    refine ⟨(hGm_m.ennreal_toReal.indicator measurableSet_Icc).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r => by
      dsimp only [f]; by_cases h : r ∈ Icc a b <;> simp [h, ENNReal.toReal_nonneg])]
    have hle : ∫⁻ r, ENNReal.ofReal (f r) ≤ ∫⁻ r in Icc a b, Gm r := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun r => ?_
      dsimp only [f]
      by_cases h : r ∈ Icc a b
      · simp [h, ENNReal.ofReal_toReal_le]
      · simp [h]
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hfin_m)
  have hcont : Continuous (fun t => ∫ r in a..t, f r) :=
    intervalIntegral.continuous_primitive (fun x y => hf_int.intervalIntegrable) a
  have hae_lt : ∀ᵐ r ∂(volume.restrict (Icc a b)), Gm r ≠ ⊤ :=
    ae_lt_top hGm_m hfin_m |>.mono fun _ hr => hr.ne
  refine hcont.continuousOn.congr fun t ht => ?_
  dsimp only; symm
  rw [intervalIntegral.integral_of_le ht.1]
  have hsub : Ioc a t ⊆ Icc a b := fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
  have h1 : ∫ r in Ioc a t, f r = ∫ r in Ioc a t, (Gm r).toReal :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr => Set.indicator_of_mem (hsub hr) _
  rw [h1]
  have hf_sub : IntegrableOn (fun r => (Gm r).toReal) (Ioc a t) volume :=
    (hf_int.integrableOn.mono_set hsub).congr_fun (fun r hr => Set.indicator_of_mem (hsub hr) _) measurableSet_Ioc
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hf_sub.aestronglyMeasurable]
  congr 1
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hae_sub : ∀ᵐ r ∂(volume.restrict (Ioc a t)), Gm r ≠ ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hsub hae_lt
  have hGm_sub : G =ᵐ[volume.restrict (Ioc a t)] Gm :=
    ae_restrict_of_ae_restrict_of_subset hsub hGm_ae
  refine lintegral_congr_ae ?_
  filter_upwards [hae_sub, hGm_sub] with r hr hreq
  rw [hreq, ENNReal.ofReal_toReal hr]

private lemma ivt_cubic_bootstrap {c d A B C : ℝ} (hcd : c ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA_small : 3 * A ≤ min 1 (1 / (4 * (B + C + 1))))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc c d)) (hfc : f c = 0)
    (hf_nn : ∀ t ∈ Icc c d, 0 ≤ f t)
    (hf_ineq : ∀ t ∈ Icc c d, f t ≤ A + (1 / 4) * f t + B * f t ^ 2 + C * f t ^ 3) :
    f d ≤ 3 * A := by
  by_contra hgt; push_neg at hgt
  have hBC_pos : 0 < B + C + 1 := by linarith
  by_cases hA0 : A = 0
  · subst hA0
    have hfd_pos : 0 < f d := by linarith
    set y : ℝ := min (f d) (min 1 (1 / (4 * (B + C + 1))))
    have hy_pos : 0 < y := lt_min hfd_pos (lt_min zero_lt_one (by positivity))
    have hy_le1 : y ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hy_le_inv : y ≤ 1 / (4 * (B + C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hy_mem : y ∈ Icc (f c) (f d) := ⟨by rw [hfc]; exact hy_pos.le, min_le_left _ _⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hcd hf_cont hy_mem
    have hineq := hf_ineq t ht; rw [hft] at hineq
    have hy2 : y ^ 2 ≤ y := by nlinarith
    have hy3 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have hquad : B * y ^ 2 + C * y ^ 3 ≤ (1 / 4) * y := by
      have h1 : B * y ^ 2 + C * y ^ 3 ≤ (B + C) * y ^ 2 := by nlinarith
      have h2 : (B + C) * y ≤ 1 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hy_le_inv (by linarith : 0 ≤ B + C)
        have hlt : (B + C) * (1 / (4 * (B + C + 1))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact hmul.trans hlt
      nlinarith
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmem : 3 * A ∈ Icc (f c) (f d) := ⟨by rw [hfc]; linarith, hgt.le⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hcd hf_cont hmem
    have hineq := hf_ineq t ht; rw [hft] at hineq
    have h3A_le1 : 3 * A ≤ 1 := hA_small.trans (min_le_left _ _)
    have h3A_inv : 3 * A ≤ 1 / (4 * (B + C + 1)) := hA_small.trans (min_le_right _ _)
    have h3A_sq : (3 * A) ^ 3 ≤ (3 * A) ^ 2 := by nlinarith [sq_nonneg (3 * A)]
    have hquad : B * (3 * A) ^ 2 + C * (3 * A) ^ 3 ≤ (1 / 4) * (3 * A) := by
      have h1 : B * (3 * A) ^ 2 + C * (3 * A) ^ 3 ≤ (B + C) * (3 * A) ^ 2 := by nlinarith
      have h2 : (B + C) * (3 * A) ≤ 1 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left h3A_inv (by linarith : 0 ≤ B + C)
        have hlt : (B + C) * (1 / (4 * (B + C + 1))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact hmul.trans hlt
      nlinarith
    linarith

private lemma L10_spatial_le_L6_L12 (f : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : Measurable f) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (‖f y‖ ^ 10) ≤
      (∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (‖f y‖ ^ 6)) ^ (1 / 3 : ℝ) *
      (∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (‖f y‖ ^ 12)) ^ (2 / 3 : ℝ) := by
  have hconj : ((3 : ℝ)).HolderConjugate (3 / 2 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (f := fun y : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (‖f y‖ ^ 2))
    (g := fun y : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (‖f y‖ ^ 8))
    (by fun_prop) (by fun_prop)
  have hrew_l : (fun y : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (‖f y‖ ^ 10)) =
      fun y => ENNReal.ofReal (‖f y‖ ^ 2) * ENNReal.ofReal (‖f y‖ ^ 8) := by
    ext y; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hrew1 : (fun y : EuclideanSpace ℝ (Fin 3) => (ENNReal.ofReal (‖f y‖ ^ 2)) ^ (3 : ℝ)) =
      fun y => ENNReal.ofReal (‖f y‖ ^ 6) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]; congr 1; ring
  have hrew2 : (fun y : EuclideanSpace ℝ (Fin 3) => (ENNReal.ofReal (‖f y‖ ^ 8)) ^ (3 / 2 : ℝ)) =
      fun y => ENNReal.ofReal (‖f y‖ ^ 12) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_natCast ‖f y‖ 8,
      ← rpow_mul (norm_nonneg _)]; norm_num
  rw [hrew_l]
  refine hh.trans (le_of_eq ?_)
  rw [hrew1, hrew2, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]

private lemma norm_sub_pow_le_two_pow {n : ℕ} (hn : 1 ≤ n) (z w : ℂ) :
    ‖z - w‖ ^ n ≤ (2 : ℝ) ^ n * (‖z‖ ^ n + ‖w‖ ^ n) := by
  have h1 : ‖z - w‖ ^ n ≤ (2 * max ‖z‖ ‖w‖) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le z w).trans (by linarith [le_max_left ‖z‖ ‖w‖, le_max_right ‖z‖ ‖w‖])) n
  refine h1.trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total ‖z‖ ‖w‖ with h | h
  · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg z) n]
  · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg w) n]

private lemma energy_L6_le (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) {E₀ : ℝ}
    (hE : energy (f : EuclideanSpace ℝ (Fin 3) → ℂ) ≤ E₀) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (‖f y‖ ^ 6) ≤ ENNReal.ofReal (6 * E₀) := by
  have h6_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ‖f y‖ ^ 6) volume := by
    have hmem : MemLp (fun y : EuclideanSpace ℝ (Fin 3) => f y) 6 volume := f.memLp 6 volume
    have h1 := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.rpow_ofNat] using h1
  have hkin_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
      (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (f : EuclideanSpace ℝ (Fin 3) → ℂ) y (single j (1 : ℝ))‖ ^ 2) volume := by
    refine Integrable.const_mul (integrable_finset_sum _ fun j _ => ?_) (1 / 2)
    exact ((SchwartzMap.evalCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℂ (single j (1 : ℝ))
      (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℂ f)).memLp 2 volume).norm.integrable_sq
  have hle : (1 / 6 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3), ‖f y‖ ^ 6 ≤ energy (f : EuclideanSpace ℝ (Fin 3) → ℂ) := by
    unfold energy
    rw [integral_add hkin_int (h6_int.const_mul (1 / 6)), integral_const_mul (1 / 6)]
    have hnn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (f : EuclideanSpace ℝ (Fin 3) → ℂ) y (single j (1 : ℝ))‖ ^ 2 :=
      integral_nonneg fun _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal h6_int (Eventually.of_forall fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma aemeasurable_B8s_of_continuousOn {a b : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : ContinuousOn (uncurry g) (Icc a b ×ˢ univ)) :
    AEMeasurable (fun t : ℝ => ∫⁻ h : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
      (∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (‖g t (y + h) - g t y‖ ^ 4)) ^ (2 : ℝ))
      (volume.restrict (Icc a b)) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  have hpair1 : Continuous (fun q : (ℝ × R3) × R3 => (q.1.1, q.2 + q.1.2)) := by fun_prop
  have hpair2 : Continuous (fun q : (ℝ × R3) × R3 => (q.1.1, q.2)) := by fun_prop
  have hg1 : ContinuousOn (fun q : (ℝ × R3) × R3 => g q.1.1 (q.2 + q.1.2))
      ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
    hg.comp hpair1.continuousOn (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
  have hg2 : ContinuousOn (fun q : (ℝ × R3) × R3 => g q.1.1 q.2)
      ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
    hg.comp hpair2.continuousOn (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
  have hsm3 : AEStronglyMeasurable (fun q : (ℝ × R3) × R3 => ‖g q.1.1 (q.2 + q.1.2) - g q.1.1 q.2‖ ^ 4)
      (((volume.restrict (Icc a b)).prod volume).prod volume) := by
    have h1 := ((hg1.sub hg2).norm.pow 4).aestronglyMeasurable
      (μ := (volume : Measure ((ℝ × R3) × R3)))
      ((measurableSet_Icc.prod MeasurableSet.univ).prod MeasurableSet.univ)
    rw [show (volume : Measure ((ℝ × R3) × R3)) = (volume.prod volume).prod volume from rfl,
      ← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ] at h1
    exact h1
  have hinner : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal (‖p.2‖ ^ (-(7 : ℝ))) *
      (∫⁻ y : R3, ENNReal.ofReal (‖g p.1 (y + p.2) - g p.1 y‖ ^ 4)) ^ (2 : ℝ))
      ((volume.restrict (Icc a b)).prod volume) :=
    ((continuous_snd.norm.measurable.pow_const (-(7 : ℝ))).ennreal_ofReal.aemeasurable).mul
      (hsm3.aemeasurable.ennreal_ofReal.lintegral_prod_right'.pow_const (2 : ℝ))
  exact hinner.lintegral_prod_right'


private lemma fin3_sum_rpow_le (a : Fin 3 → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (∑ k : Fin 3, a k) ^ p ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * ∑ k : Fin 3, (a k) ^ p := by
  set M : ℝ≥0∞ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ a
  have hle : ∀ k : Fin 3, a k ≤ M := fun k => Finset.le_sup' a (Finset.mem_univ k)
  have hsum_le : ∑ k : Fin 3, a k ≤ ENNReal.ofReal 3 * M := by
    calc ∑ k : Fin 3, a k ≤ ∑ _k : Fin 3, M := Finset.sum_le_sum fun k _ => hle k
      _ = 3 * M := by simp
      _ = ENNReal.ofReal 3 * M := by rw [ENNReal.ofReal_ofNat]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ a
  have hM_le : M ^ p ≤ ∑ k : Fin 3, (a k) ^ p := by
    dsimp only [M]; rw [hk₀]
    exact Finset.single_le_sum (f := fun k : Fin 3 => (a k) ^ p) (fun _ _ => zero_le) (Finset.mem_univ k₀)
  calc (∑ k : Fin 3, a k) ^ p
      ≤ (ENNReal.ofReal 3 * M) ^ p := ENNReal.rpow_le_rpow hsum_le hp
    _ = ENNReal.ofReal ((3 : ℝ) ^ p) * M ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp]
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * ∑ k : Fin 3, (a k) ^ p := mul_le_mul' le_rfl hM_le

private lemma laplacian_eq_sum_second_coord_deriv {u : ℝ^3 → ℂ} (hu : ContDiff ℝ 2 u) (x : ℝ^3) :
    Δ u x = ∑ j : Fin 3,
      deriv (fun s : ℝ => deriv (fun r : ℝ => u ((x + s • single j (1 : ℝ)) +
        r • single j (1 : ℝ))) 0) 0 := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  set v : ℝ^3 := single j (1 : ℝ)
  rw [iteratedFDeriv_two_apply]
  have h1 : ∀ y : ℝ^3, deriv (fun r : ℝ => u (y + r • v)) 0 = fderiv ℝ u y v := fun y => by
    have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
    have hfd : HasFDerivAt u (fderiv ℝ u y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hu.differentiable (by norm_num) y).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
  simp_rw [h1]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
  have hfd2 : HasFDerivAt (fun y : ℝ^3 => fderiv ℝ u y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) x)) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
      (hfd_u.differentiable (by simp) x).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • v) v)
      (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
    simpa [Function.comp_def] using hfd2.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

private lemma contDiff_laplacian_uncurry {u : ℝ → ℝ^3 → ℂ} (hu : ContDiff ℝ ∞ (uncurry u)) :
    ContDiff ℝ ∞ (uncurry fun t x => Δ (u t) x) := by
  have heq : (uncurry fun t x => Δ (u t) x) =
      fun p : ℝ × ℝ^3 => ∑ j : Fin 3,
        fderiv ℝ (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), single j (1 : ℝ))) p ((0 : ℝ), single j (1 : ℝ)) := by
    ext ⟨t, x⟩
    dsimp only [uncurry]
    have hu_t : ContDiff ℝ 2 (u t) :=
      (hu.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [laplacian_eq_sum_second_coord_deriv hu_t x]
    refine Finset.sum_congr rfl fun j _ => ?_
    set v : ℝ^3 := single j (1 : ℝ)
    have hd1 : ∀ y : ℝ^3, deriv (fun b : ℝ => u t (y + b • v)) 0 =
        fderiv ℝ (uncurry u) (t, y) ((0 : ℝ), v) := fun y => by
      have hline : HasDerivAt (fun b : ℝ => (t, y + b • v)) ((0 : ℝ), v) 0 :=
        (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y)
      have hfd : HasFDerivAt (uncurry u) (fderiv ℝ (uncurry u) (t, y)) (t, y + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (hu.differentiable (by simp) (t, y)).hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hline).deriv
    simp_rw [hd1]
    have hcd1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), v)) :=
      (hu.fderiv_right (by simp)).clm_apply contDiff_const
    have hline : HasDerivAt (fun a : ℝ => (t, x + a • v)) ((0 : ℝ), v) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hfd : HasFDerivAt (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), v))
        (fderiv ℝ (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), v)) (t, x)) (t, x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hcd1.differentiable (by simp) (t, x)).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
  rw [heq]
  refine ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), single j (1 : ℝ))) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  exact (h1.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_res_of_smooth {u : ℝ → ℝ^3 → ℂ} (hu : ContDiff ℝ ∞ (uncurry u)) :
    ContDiff ℝ ∞ (uncurry fun t z =>
      I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) := by
  have hdt : (uncurry fun t z => deriv (fun r => u r z) t) =
      fun p : ℝ × ℝ^3 => fderiv ℝ (uncurry u) p ((1 : ℝ), (0 : ℝ^3)) := by
    ext ⟨t, z⟩
    have hline : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : ℝ^3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact ((hu.differentiable (by simp) (t, z)).hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hcd_dt : ContDiff ℝ ∞ (uncurry fun t z => deriv (fun r => u r z) t) := by
    rw [hdt]; exact (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hcd_nl : ContDiff ℝ ∞ (uncurry fun t z => ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) := by
    have heq : (uncurry fun t z => ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) =
        fun p : ℝ × ℝ^3 => (uncurry u p) ^ 3 * (starRingEnd ℂ (uncurry u p)) ^ 2 := by
      ext ⟨t, z⟩; dsimp only [uncurry]
      have h1 : ((‖u t z‖ ^ 2 : ℝ) : ℂ) = u t z * starRingEnd ℂ (u t z) := by
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      calc ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z = (((‖u t z‖ ^ 2 : ℝ) : ℂ) ^ 2) * u t z := by push_cast; ring
        _ = (u t z * starRingEnd ℂ (u t z)) ^ 2 * u t z := by rw [h1]
        _ = u t z ^ 3 * starRingEnd ℂ (u t z) ^ 2 := by ring
    rw [heq]
    exact (hu.pow 3).mul ((Complex.conjCLE.contDiff.comp hu).pow 2)
  exact ((contDiff_const.mul hcd_dt).add (contDiff_laplacian_uncurry hu)).sub hcd_nl

private lemma continuous_grad_res_of_smooth {u : ℝ → ℝ^3 → ℂ} (hu : ContDiff ℝ ∞ (uncurry u)) (k : Fin 3) :
    Continuous (uncurry (fun t y => fderiv ℝ (fun z =>
      I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) y (single k (1 : ℝ)))) := by
  let Res : ℝ → ℝ^3 → ℂ := fun t z =>
    I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z
  have hcd : ContDiff ℝ ∞ (uncurry Res) := contDiff_res_of_smooth hu
  have heq : (uncurry fun t y => fderiv ℝ (Res t) y (single k (1 : ℝ))) =
      fun p : ℝ × ℝ^3 => fderiv ℝ (uncurry Res) p ((0 : ℝ), single k (1 : ℝ)) := by
    ext ⟨t, y⟩; dsimp only [uncurry]
    have hline : HasDerivAt (fun a : ℝ => (t, y + a • single k (1 : ℝ))) ((0 : ℝ), single k (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y)
    have hfd1 : HasFDerivAt (uncurry Res) (fderiv ℝ (uncurry Res) (t, y)) (t, y + (0 : ℝ) • single k (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact (hcd.differentiable (by simp) (t, y)).hasFDerivAt
    have h1 := (hfd1.comp_hasDerivAt (0 : ℝ) hline).deriv
    have hcd_t : ContDiff ℝ ∞ (Res t) := hcd.comp (contDiff_const.prodMk contDiff_id)
    have hline2 : HasDerivAt (fun a : ℝ => y + a • single k (1 : ℝ)) (single k (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y
    have hfd2 : HasFDerivAt (Res t) (fderiv ℝ (Res t) y) (y + (0 : ℝ) • single k (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact (hcd_t.differentiable (by simp) y).hasFDerivAt
    have h2 := (hfd2.comp_hasDerivAt (0 : ℝ) hline2).deriv
    rw [← h2, ← h1]; rfl
  rw [heq]
  exact ((hcd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous


/-- Homogeneous `(10/3, 10/3)` Strichartz on Schwartz functions and `L^8 L^{12/5}` gradient Duhamel construction. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ; let ofR := ENNReal.ofReal
  let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  ∃ C > (0 : ℝ),
    (∀ T > (0 : ℝ), ∀ ψ : S, (∫⁻ t in Icc (-T) T, ∫⁻ x : R3, ofR (‖U t ψ x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) ≤ ofR C * (∫⁻ x : R3, ofR (‖ψ x‖ ^ 2)) ^ (1 / 2 : ℝ)) ∧
    (∀ a b t₁, a ≤ b → t₁ ∈ Icc a b → ∀ G : ℝ → R3 → ℂ, ContinuousOn (uncurry G) (Icc a b ×ˢ univ) →
      let MG := (∫⁻ τ in Icc a b, ∫⁻ x : R3, ofR (‖G τ x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
      MG ≠ ⊤ → ∃ D : ℝ → ℝ → R3 → ℂ,
        (∀ t₀ ∈ Icc a b, ∀ t, Measurable (D t₀ t) ∧ MemLp (D t₀ t) 2 volume) ∧
        AEMeasurable (fun t => (∫⁻ x : R3, ofR (‖D t t x‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) (volume.restrict (Icc a b)) ∧
        (∀ l > (0 : ℝ), ∀ t₂ ∈ Icc a b, AEMeasurable (fun t => (∫⁻ x : R3, ofR (‖D t₂ t x‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) (volume.restrict (Icc (-l) l))) ∧
        (∫⁻ t in Icc a b, (∫⁻ x : R3, ofR (‖D t t x‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ^ (1 / 8 : ℝ) ≤ ofR C * MG ∧
        (∀ l > (0 : ℝ), ∀ t₂ ∈ Icc a b, (∫⁻ t in Icc (-l) l, (∫⁻ x : R3, ofR (‖D t₂ t x‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ^ (1 / 8 : ℝ) ≤ ofR C * MG) ∧
        (∀ (ψ : S) (v : R3) t₀, t₀ ∈ Icc a b → ∀ t, ∫ x : R3, starRingEnd ℂ (ψ x) * D t₀ t (x + v) = ∫ τ in t₁..t₀, ∫ x : R3, starRingEnd ℂ (U (τ - t) ψ x) * G τ (x + v)))

/-- Pointwise residual gradient representation `Fe` and `B8` Duhamel triangle splits. -/
def H2 : Prop :=
  let S := SchwartzMap (ℝ^3) ℂ; let o := ENNReal.ofReal
  let U (t : ℝ) (g : ℝ^3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let N t₁ t₂ t (u v : ℝ → ℝ^3 → ℂ) z := -I * ∫ τ in t₁..t₂, U (t - τ) (fun y => (‖u τ y‖ ^ 4 : ℝ) * u τ y - (‖v τ y‖ ^ 4 : ℝ) * v τ y) z
  let R (u : ℝ → ℝ^3 → ℂ) t z := I * deriv (fun r => u r z) t + Δ (u t) z - (‖u t z‖ ^ 4 : ℝ) * u t z
  let B (f : ℝ^3 → ℂ) := ∫⁻ h : ℝ^3, o (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : ℝ^3, o (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  let B8 a b f := ∫⁻ t in Icc a b, B (f t)
  (∃ C > (0 : ℝ), ∀ T > 0, ∀ ψ : S, (∫⁻ t in Icc (-T) T, ∫⁻ x, o (‖U t ψ x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) ≤ o C * (∫⁻ x, o (‖ψ x‖ ^ 2)) ^ (1 / 2 : ℝ)) →
  ∃ C > (0 : ℝ), ∀ l > 0, ∀ s : LocalSchwartzSolution l, ∀ u : ℝ → ℝ^3 → ℂ, ContDiff ℝ ∞ (uncurry u) → (∀ t, ∃ h : S, u t = h) →
  ∀ a b t₁ t₂, -l ≤ a → a ≤ b → b ≤ l → t₁ ∈ Icc a b → t₂ ∈ Icc a b →
  (∃ M > 0, ∀ t ∈ Icc a b, ∫⁻ y, o (‖s.u t y - u t y‖ ^ 6) ≤ o M) →
  ∫⁻ t in Icc a b, ∫⁻ y, o (‖u t y‖ ^ 10) ≠ ⊤ →
  let G k τ y := fderiv ℝ (R u τ) y (single k 1); let W t₀ t := U (t - t₀) (fun y => s.u t₀ y - u t₀ y)
  (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y, o (‖G k t y‖ ^ (10 / 7 : ℝ))) ≠ ⊤ →
  ∀ D : Fin 3 → ℝ → ℝ → ℝ^3 → ℂ, (∀ k, ∀ t₀ ∈ Icc a b, ∀ t, Measurable (D k t₀ t) ∧ MemLp (D k t₀ t) 2 volume) →
  (∀ k (ψ : S) v, ∀ t₀ ∈ Icc a b, ∀ t, ∫ x, star (ψ x) * D k t₀ t (x + v) = ∫ τ in t₁..t₀, ∫ x, star (U (τ - t) ψ x) * G k τ (x + v)) →
  ∃ F : ℝ → ℝ → ℝ^3 → ℂ,
    (∀ t₀ ∈ Icc a b, ∀ t, Measurable (F t₀ t) ∧ ∀ h, ∀ᵐ y, o ‖F t₀ t (y + h) - F t₀ t y‖ ≤ o ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1, ∑ k : Fin 3, o ‖D k t₀ t (y + θ • h)‖) ∧
    (∀ c d, a ≤ c → c ≤ d → d ≤ b → t₁ ∈ Icc c d → B8 c d (fun t z => s.u t z - u t z) ≤ o C * (B8 (-l) l (W t₁) + B8 c d (fun t => N t₁ t t s.u u) + B8 c d (fun t => F t t))) ∧
    B8 (-l) l (W t₂) ≤ o C * (B8 (-l) l (W t₁) + B8 (-l) l (fun t => N t₁ t₂ t s.u u) + B8 (-l) l (fun t => F t₂ t))

/-- Qualitative `B8 a b s.u ≠ ⊤` for exact `LocalSchwartzSolution l`. -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let ofR := ENNReal.ofReal
  let B8s (f : R3 → ℂ) := ∫⁻ h : R3, ofR (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ofR (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  ∀ C_emb > (0 : ℝ),
    (∀ (f : R3 → ℂ) (G : R3 → ℝ≥0∞), Measurable f → Measurable G → (∀ h, ∀ᵐ y, ofR ‖f (y + h) - f y‖ ≤ ofR ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1, G (y + θ • h)) → B8s f ≤ ofR C_emb * (∫⁻ y, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ)) →
    ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b, -l ≤ a → a ≤ b → b ≤ l →
    (∃ M₆ > (0 : ℝ), ∀ t ∈ Icc a b, ∫⁻ y : R3, ofR (‖s.u t y‖ ^ 6) ≤ ofR M₆) →
    ∫⁻ t in Icc a b, B8s (s.u t) ≠ ⊤


/-- Quintic nonlinear Duhamel `B8` estimate on both `[c, d]` and `[-l, l]`. -/
def H4 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ; let ofR := ENNReal.ofReal
  let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let Nd t₁ t₂ t (u1 u0 : ℝ → R3 → ℂ) z := -I * ∫ τ in t₁..t₂, U (t - τ) (fun y => (‖u1 τ y‖ ^ 4 : ℝ) * u1 τ y - (‖u0 τ y‖ ^ 4 : ℝ) * u0 τ y) z
  let L10 a b (f : ℝ → R3 → ℂ) := ∫⁻ t in Icc a b, ∫⁻ y : R3, ofR (‖f t y‖ ^ 10)
  let B8s (f : R3 → ℂ) := ∫⁻ h : R3, ofR (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ofR (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  let B8 a b (f : ℝ → R3 → ℂ) := ∫⁻ t in Icc a b, B8s (f t)
  ∃ C > (0 : ℝ), ∀ C_emb > (0 : ℝ),
    (∀ f : S, ∫⁻ y : R3, ofR (‖f y‖ ^ 12) ≤ ofR C_emb * (B8s f) ^ (3 / 2 : ℝ)) →
    ∀ l > (0 : ℝ), ∀ c d t₁ t₂, -l ≤ c → c ≤ d → d ≤ l → t₁ ∈ Icc c d → t₂ ∈ Icc c d →
    ∀ u1 u0 : ℝ → R3 → ℂ, ContinuousOn (uncurry u1) (Icc c d ×ˢ univ) → ContinuousOn (uncurry u0) (Icc c d ×ˢ univ) →
    (∀ τ ∈ Icc c d, ∃ f : S, u1 τ = f) → (∀ τ ∈ Icc c d, ∃ f : S, u0 τ = f) →
    ∀ K6 > (0 : ℝ), (∀ τ ∈ Icc c d, ∫⁻ y : R3, ofR (‖u1 τ y - u0 τ y‖ ^ 6) ≤ ofR K6 ∧ ∫⁻ y : R3, ofR (‖u0 τ y‖ ^ 6) ≤ ofR K6) →
    L10 c d u1 ≠ ⊤ → L10 c d u0 ≠ ⊤ →
    let B8w := B8 c d (fun τ y => u1 τ y - u0 τ y); let B8u := B8 c d u0; let Lu := L10 c d u0
    let R := ofR C * (ofR (K6 ^ 2) * Lu ^ (2 : ℝ) * B8w + ofR (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * Lu * B8u * B8w + ofR (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8u * B8w ^ (2 : ℝ) + ofR (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8w ^ (3 : ℝ))
    B8 c d (fun t => Nd t₁ t t u1 u0) ≤ R ∧ B8 (-l) l (fun t => Nd t₁ t₂ t u1 u0) ≤ R

section Main
set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1.H1 := by
  intro hr1 hr2 hr3 h2 h3 E₀ M₆ hE₀ hM₆
  have h1 :
      let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ; let ofR := ENNReal.ofReal
        let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
        let Nd t₁ t₂ t (u1 u0 : ℝ → R3 → ℂ) z := -I * ∫ τ in t₁..t₂, U (t - τ) (fun y => (‖u1 τ y‖ ^ 4 : ℝ) * u1 τ y - (‖u0 τ y‖ ^ 4 : ℝ) * u0 τ y) z
        let Res (u : ℝ → R3 → ℂ) t z := I * deriv (fun r => u r z) t + Δ (u t) z - (‖u t z‖ ^ 4 : ℝ) * u t z
        let B8s (f : R3 → ℂ) := ∫⁻ h : R3, ofR (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ofR (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
        let B8 a b (f : ℝ → R3 → ℂ) := ∫⁻ t in Icc a b, B8s (f t)
        let Eres a b u := (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3, ofR (‖fderiv ℝ (Res u t) y (single k 1)‖ ^ (10 / 7 : ℝ))) ^ (28 / 5 : ℝ)
        ∃ C > (0 : ℝ), ∀ C_emb > (0 : ℝ),
          (∀ (f : R3 → ℂ) (G : R3 → ℝ≥0∞), Measurable f → Measurable G → (∀ h, ∀ᵐ y, ofR ‖f (y + h) - f y‖ ≤ ofR ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1, G (y + θ • h)) → B8s f ≤ ofR C_emb * (∫⁻ y, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ)) →
          ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ u0 : ℝ → R3 → ℂ, ContDiff ℝ ∞ (uncurry u0) → (∀ t, ∃ h : S, u0 t = h) →
          ∀ a b t₁ t₂, -l ≤ a → a ≤ b → b ≤ l → t₁ ∈ Icc a b → t₂ ∈ Icc a b →
          ∀ M₆ > (0 : ℝ), (∀ t ∈ Icc a b, ∫⁻ y : R3, ofR (‖s.u t y - u0 t y‖ ^ 6) ≤ ofR M₆ ∧ ∫⁻ y : R3, ofR (‖s.u t y‖ ^ 6) ≤ ofR M₆) →
          ∫⁻ t in Icc a b, ∫⁻ y : R3, ofR (‖u0 t y‖ ^ 10) ≠ ⊤ → Eres a b u0 ≠ ⊤ →
          B8 a b s.u ≠ ⊤ ∧
          (∀ c d, a ≤ c → c ≤ d → d ≤ b → t₁ ∈ Icc c d → B8 c d (fun t z => s.u t z - u0 t z) ≤ ofR C * (B8 (-l) l (fun t => U (t - t₁) (fun y => s.u t₁ y - u0 t₁ y)) + B8 c d (fun t => Nd t₁ t t s.u u0) + ofR C_emb * Eres a b u0)) ∧
          B8 (-l) l (fun t => U (t - t₂) (fun y => s.u t₂ y - u0 t₂ y)) ≤ ofR C * (B8 (-l) l (fun t => U (t - t₁) (fun y => s.u t₁ y - u0 t₁ y)) + B8 (-l) l (fun t => Nd t₁ t₂ t s.u u0) + ofR C_emb * Eres a b u0) := by
    have h1 := hr1
    have h2 := hr2
    have h3 := hr3
    obtain ⟨C₁, hC1, hh10, hgrad⟩ := h1
    obtain ⟨C₂, hC2, hfe⟩ := h2 ⟨C₁, hC1, hh10⟩
    set C_res : ℝ := 3 ^ 13 * C₁ ^ 8
    set C_out : ℝ := max C₂ (C₂ * C_res)
    have hCout : 0 < C_out := lt_of_lt_of_le hC2 (le_max_left _ _)
    refine ⟨C_out, hCout, ?_⟩
    intro C_emb hCemb hpoinc l hl s u0 hu0_cd hu0_s a b t₁ t₂ ha hab hb ht₁ ht₂ M₆ hM6 hL6 hL10_u0 hEres_fin
    let R3 := EuclideanSpace ℝ (Fin 3)
    let Res : (ℝ → R3 → ℂ) → ℝ → R3 → ℂ := fun u t z =>
      I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z
    let B8s : (R3 → ℂ) → ℝ≥0∞ := fun f =>
      ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
    let G : Fin 3 → ℝ → R3 → ℂ := fun k τ y => fderiv ℝ (Res u0 τ) y (single k 1)
    set Eres : ℝ≥0∞ := (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k t y‖ ^ (10 / 7 : ℝ))) ^ (28 / 5 : ℝ)
    have hsum_fin : ∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k t y‖ ^ (10 / 7 : ℝ)) ≠ ⊤ := by
      intro htop; apply hEres_fin
      dsimp only [Eres]; rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 28 / 5)]
    have hGk_fin : ∀ k : Fin 3, (∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) ≠ ⊤ := fun k => by
      have hk : ∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ)) ≠ ⊤ :=
        (lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)) (lt_top_iff_ne_top.mpr hsum_fin)).ne
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hk).ne
    choose D hD_mm hD_am_ret hD_am_free hD_ret hD_free hD_weak using fun k : Fin 3 =>
      hgrad a b t₁ hab ht₁ (G k) (continuous_grad_res_of_smooth hu0_cd k).continuousOn (hGk_fin k)
    obtain ⟨Fe, hFe_grad, hsplit_cd, hsplit_free⟩ :=
      hfe l hl s u0 hu0_cd hu0_s a b t₁ t₂ ha hab hb ht₁ ht₂ ⟨M₆, hM6, fun t ht => (hL6 t ht).1⟩
        hL10_u0 hsum_fin D hD_mm (fun k ψ v t₀ ht₀ t => by simp only [Complex.star_def]; exact hD_weak k ψ v t₀ ht₀ t)
    -- Spatial Besov bound from hpoinc + fin3_sum_rpow_le
    have hB8s_Fe : ∀ t₀ ∈ Icc a b, ∀ t : ℝ, B8s (Fe t₀ t) ≤
        ENNReal.ofReal (3 ^ 12 * C_emb) * ∑ k : Fin 3, (∫⁻ y : R3, ENNReal.ofReal (‖D k t₀ t y‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) := by
      intro t₀ ht₀ t
      have hGm : Measurable (fun y : R3 => ∑ k : Fin 3, ENNReal.ofReal ‖D k t₀ t y‖) :=
        Finset.measurable_sum _ fun k _ => ((hD_mm k t₀ ht₀ t).1.norm).ennreal_ofReal
      have h1 := hpoinc (Fe t₀ t) (fun y => ∑ k : Fin 3, ENNReal.ofReal ‖D k t₀ t y‖) (hFe_grad t₀ ht₀ t).1 hGm (hFe_grad t₀ ht₀ t).2
      refine h1.trans ?_
      have hpt_y : ∀ y : R3, (∑ k : Fin 3, ENNReal.ofReal ‖D k t₀ t y‖) ^ (12 / 5 : ℝ) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (12 / 5 : ℝ)) * ∑ k : Fin 3, ENNReal.ofReal (‖D k t₀ t y‖ ^ (12 / 5 : ℝ)) := fun y => by
        refine (fin3_sum_rpow_le (fun k => ENNReal.ofReal ‖D k t₀ t y‖) (by norm_num)).trans (le_of_eq ?_)
        congr 1; exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
      have hint_y : ∫⁻ y : R3, (∑ k : Fin 3, ENNReal.ofReal ‖D k t₀ t y‖) ^ (12 / 5 : ℝ) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (12 / 5 : ℝ)) * ∑ k : Fin 3, ∫⁻ y : R3, ENNReal.ofReal (‖D k t₀ t y‖ ^ (12 / 5 : ℝ)) := by
        refine (lintegral_mono hpt_y).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finset_sum _ fun k _ => (((hD_mm k t₀ ht₀ t).1.norm).pow_const (12 / 5 : ℝ)).ennreal_ofReal]
      have hp := ENNReal.rpow_le_rpow hint_y (by norm_num : (0 : ℝ) ≤ 10 / 3)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← rpow_mul (by norm_num), show (12 / 5 : ℝ) * (10 / 3) = 8 by norm_num, Real.rpow_ofNat] at hp
      have h3 := fin3_sum_rpow_le (fun k => ∫⁻ y : R3, ENNReal.ofReal (‖D k t₀ t y‖ ^ (12 / 5 : ℝ))) (by norm_num : (0 : ℝ) ≤ 10 / 3)
      have h3_12 : (3 : ℝ) ^ 8 * (3 : ℝ) ^ (10 / 3 : ℝ) ≤ (3 : ℝ) ^ 12 := by
        calc (3 : ℝ) ^ 8 * (3 : ℝ) ^ (10 / 3 : ℝ)
            ≤ (3 : ℝ) ^ 8 * (3 : ℝ) ^ (4 : ℝ) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
          _ = (3 : ℝ) ^ 12 := by rw [rpow_ofNat]; norm_num
      have hstep : ENNReal.ofReal ((3 : ℝ) ^ 8) * (ENNReal.ofReal ((3 : ℝ) ^ (10 / 3 : ℝ)) *
          ∑ k : Fin 3, (∫⁻ y : R3, ENNReal.ofReal (‖D k t₀ t y‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ 12) * ∑ k : Fin 3, (∫⁻ y : R3, ENNReal.ofReal (‖D k t₀ t y‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal h3_12) le_rfl
      refine (mul_le_mul' le_rfl (hp.trans ((mul_le_mul' le_rfl h3).trans hstep))).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hCemb.le, mul_comm C_emb]
    have hsum_MG8 : ENNReal.ofReal (3 ^ 12 * C_emb) *
        ∑ k : Fin 3, (ENNReal.ofReal C₁ * (∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)) ^ (8 : ℝ) ≤
        ENNReal.ofReal (C_res * C_emb) * Eres := by
      have hterm : ∀ k : Fin 3,
          (ENNReal.ofReal C₁ * (∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)) ^ (8 : ℝ) ≤
            ENNReal.ofReal (C₁ ^ 8) * Eres := fun k => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hC1.le (by norm_num),
          ← ENNReal.rpow_mul, show (7 / 10 : ℝ) * 8 = 28 / 5 by norm_num, Real.rpow_ofNat]
        refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j : Fin 3 => ∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G j τ y‖ ^ (10 / 7 : ℝ))) (fun _ _ => zero_le) (Finset.mem_univ k)) (by norm_num))
      have hsum : ∑ k : Fin 3, (ENNReal.ofReal C₁ * (∫⁻ τ in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)) ^ (8 : ℝ) ≤
          ENNReal.ofReal (3 * C₁ ^ 8) * Eres := by
        refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; rfl
      refine (mul_le_mul' le_rfl hsum).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; dsimp only [C_res]; ring
    have hB8_Fe_ab : ∫⁻ t in Icc a b, B8s (Fe t t) ≤ ENNReal.ofReal (C_res * C_emb) * Eres := by
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t ht => hB8s_Fe t ht t)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finset_sum' _ fun k _ => hD_am_ret k]
      refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => ?_)).trans hsum_MG8
      have hp := ENNReal.rpow_le_rpow (hD_ret k) (by norm_num : (0 : ℝ) ≤ 8)
      rwa [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one] at hp
    have hB8_Fe_free : ∫⁻ t in Icc (-l) l, B8s (Fe t₂ t) ≤ ENNReal.ofReal (C_res * C_emb) * Eres := by
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t _ => hB8s_Fe t₂ ht₂ t)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finset_sum' _ fun k _ => hD_am_free k l hl t₂ ht₂]
      refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => ?_)).trans hsum_MG8
      have hp := ENNReal.rpow_le_rpow (hD_free k l hl t₂ ht₂) (by norm_num : (0 : ℝ) ≤ 8)
      rwa [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one] at hp
    have habsorb : ∀ X Y : ℝ≥0∞, ENNReal.ofReal C₂ * (X + Y + ENNReal.ofReal (C_res * C_emb) * Eres) ≤
        ENNReal.ofReal C_out * (X + Y + ENNReal.ofReal C_emb * Eres) := fun X Y => by
      rw [mul_add, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hC2.le,
        show C₂ * (C_res * C_emb) = (C₂ * C_res) * C_emb by ring, ENNReal.ofReal_mul (by positivity), mul_assoc]
      have h1 := ENNReal.ofReal_le_ofReal (le_max_left C₂ (C₂ * C_res))
      have h2 := ENNReal.ofReal_le_ofReal (le_max_right C₂ (C₂ * C_res))
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add (mul_le_mul' h1 le_rfl) (mul_le_mul' h1 le_rfl)) (mul_le_mul' h2 le_rfl)
    refine ⟨h3 C_emb hCemb hpoinc l hl s a b ha hab hb ⟨M₆, hM6, fun t ht => (hL6 t ht).2⟩, ?_, ?_⟩
    · intro c d hac hcd hdb ht1_cd
      refine (hsplit_cd c d hac hcd hdb ht1_cd).trans ?_
      refine (mul_le_mul' le_rfl (add_le_add le_rfl ((lintegral_mono_set (Icc_subset_Icc hac hdb)).trans hB8_Fe_ab))).trans ?_
      exact habsorb _ _
    · refine hsplit_free.trans ?_
      refine (mul_le_mul' le_rfl (add_le_add le_rfl hB8_Fe_free)).trans ?_
      exact habsorb _ _

  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
    exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let Nd : ℝ → ℝ → ℝ → (ℝ → R3 → ℂ) → (ℝ → R3 → ℂ) → R3 → ℂ := fun t₁ t₂ t u1 u0 z =>
    -I * ∫ τ in t₁..t₂, U (t - τ) (fun y => (‖u1 τ y‖ ^ 4 : ℝ) * u1 τ y - (‖u0 τ y‖ ^ 4 : ℝ) * u0 τ y) z
  let Res : (ℝ → R3 → ℂ) → ℝ → R3 → ℂ := fun u t z =>
    I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z
  let L10 : ℝ → ℝ → (ℝ → R3 → ℂ) → ℝ≥0∞ := fun a b f =>
    ∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖f t y‖ ^ 10)
  let B8s : (R3 → ℂ) → ℝ≥0∞ := fun f =>
    ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  let B8 : ℝ → ℝ → (ℝ → R3 → ℂ) → ℝ≥0∞ := fun a b f => ∫⁻ t in Icc a b, B8s (f t)
  let Eres : ℝ → ℝ → (ℝ → R3 → ℂ) → ℝ≥0∞ := fun a b u =>
    (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3,
      ENNReal.ofReal (‖fderiv ℝ (Res u t) y (single k 1)‖ ^ (10 / 7 : ℝ))) ^ (28 / 5 : ℝ)
  obtain ⟨C_emb, hCemb, hsob, hB12, hpoinc⟩ := h3
  obtain ⟨C₁, hC1, h1'⟩ := h1
  obtain ⟨C₂, hC2, h2'⟩ := h2
  set K6 : ℝ := 64 * (6 * E₀ + C_emb * (2 * M₆) ^ 3)
  have hK6_pos : 0 < K6 := by dsimp only [K6]; positivity
  set A1 : ℝ := C₁ * C₂ * (K6 ^ 2 + K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ))
  have hA1_pos : 0 < A1 := by dsimp only [A1]; positivity
  set A2 : ℝ := C₁ * C₂ * (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ))
  have hA2_pos : 0 < A2 := by dsimp only [A2]; positivity
  set η : ℝ := min 1 (1 / (4 * A1 + 1))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hA1η : A1 * η ^ 2 ≤ 1 / 4 := by
    have hη_inv : η ≤ 1 / (4 * A1 + 1) := min_le_right _ _
    have hsq : η ^ 2 ≤ η := by nlinarith
    calc A1 * η ^ 2 ≤ A1 * η := mul_le_mul_of_nonneg_left hsq hA1_pos.le
      _ ≤ A1 * (1 / (4 * A1 + 1)) := mul_le_mul_of_nonneg_left hη_inv hA1_pos.le
      _ ≤ 1 / 4 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set ε : ℝ := min (1 / (6 * C₁ * (1 + C_emb))) (1 / (24 * C₁ * (1 + C_emb) * (2 * A2 + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  set C_nd : ℝ := C₂ * (K6 ^ 2 + K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ) + 2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ))
  have hCnd_pos : 0 < C_nd := by dsimp only [C_nd]; positivity
  set C_L10 : ℝ := 2 ^ 10 * (η + K6 ^ (1 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ) * 2)
  set C_W : ℝ := C₁ * (1 + C_emb + C_nd * (6 * C₁ * (1 + C_emb)))
  set C_out : ℝ := max C_L10 (4 * C_W)
  have hCout_pos : 0 < C_out := lt_of_lt_of_le (by dsimp only [C_L10]; positivity) (le_max_left _ _)
  refine ⟨η, hη_pos, ε, hε_pos, C_out, hCout_pos, ?_⟩
  intro l hl s u0 ⟨hu0_cd, hu0_s, _hu0_c0⟩ a b t₁ t₂ ha hab hb ht₁ ht₂ hEK hL10_u0 hB8_u0 hW_t1 hEres_le
  have hsub_l : Icc a b ⊆ Icc (-l) l := Icc_subset_Icc ha hb
  -- Uniform L^6 bounds on s.u, u0, and w = s.u - u0
  have hL6_all : ∀ t ∈ Icc a b,
      ∫⁻ y : R3, ENNReal.ofReal (‖s.u t y‖ ^ 6) ≤ ENNReal.ofReal K6 ∧
      ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 6) ≤ ENNReal.ofReal K6 ∧
      ∫⁻ y : R3, ENNReal.ofReal (‖s.u t y - u0 t y‖ ^ 6) ≤ ENNReal.ofReal K6 := fun t ht => by
    obtain ⟨fs, hfs⟩ := s.schwartz t (hsub_l ht)
    obtain ⟨f0, hf0⟩ := hu0_s t
    have hs6 : ∫⁻ y : R3, ENNReal.ofReal (‖s.u t y‖ ^ 6) ≤ ENNReal.ofReal (6 * E₀) := by
      rw [hfs]; exact energy_L6_le fs (by rw [← hfs]; exact (hEK t ht).1)
    have hu6 : ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 6) ≤ ENNReal.ofReal (C_emb * (2 * M₆) ^ 3) := by
      rw [hf0]
      refine (hsob f0).trans ?_
      set S0 : ℝ := ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f0 : R3 → ℂ) y (single j 1)‖ ^ 2
      have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hkin : S0 ≤ 2 * M₆ := by
        have h1 := (hEK t ht).2; rw [hf0] at h1; dsimp only [S0]; linarith
      have hrp : (ENNReal.ofReal S0) ^ (3 : ℝ) = ENNReal.ofReal (S0 ^ 3) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hS0_nn]
      change ENNReal.ofReal C_emb * (ENNReal.ofReal S0) ^ (3 : ℝ) ≤ _
      rw [hrp, ← ENNReal.ofReal_mul hCemb.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0_nn hkin 3) hCemb.le)
    have hw6 : ∫⁻ y : R3, ENNReal.ofReal (‖s.u t y - u0 t y‖ ^ 6) ≤ ENNReal.ofReal K6 := by
      have hpt : ∀ y : R3, ENNReal.ofReal (‖s.u t y - u0 t y‖ ^ 6) ≤
          ENNReal.ofReal 64 * (ENNReal.ofReal (‖s.u t y‖ ^ 6) + ENNReal.ofReal (‖u0 t y‖ ^ 6)) := fun y => by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by simpa [show (2 : ℝ) ^ 6 = 64 by norm_num] using norm_sub_pow_le_two_pow (n := 6) (by norm_num) (s.u t y) (u0 t y))
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (by rw [hfs]; exact (fs.continuous.norm.pow 6).measurable.ennreal_ofReal)]
      refine (mul_le_mul' le_rfl (add_le_add hs6 hu6)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ⟨hs6.trans (ENNReal.ofReal_le_ofReal (by dsimp only [K6]; nlinarith [pow_pos (by linarith : (0 : ℝ) < 2 * M₆) 3])),
      hu6.trans (ENNReal.ofReal_le_ofReal (by dsimp only [K6]; nlinarith [pow_pos (by linarith : (0 : ℝ) < 2 * M₆) 3])),
      hw6⟩
  have hL10_u0_fin : L10 a b u0 ≠ ⊤ := (lt_of_le_of_lt hL10_u0 ENNReal.ofReal_lt_top).ne
  have hEres_fin : Eres a b u0 ≠ ⊤ := (lt_of_le_of_lt hEres_le ENNReal.ofReal_lt_top).ne
  have hL10_s_fin : L10 a b s.u ≠ ⊤ := by
    have h1 : L10 a b s.u = ENNReal.ofReal (∫ τ in Icc a b, ∫ x : R3, ‖s.u τ x‖ ^ 10) := by
      have hint_τ : IntegrableOn (fun τ => ∫ x : R3, ‖s.u τ x‖ ^ 10) (Icc a b) volume := s.L10_loc.mono_set hsub_l
      rw [ofReal_integral_eq_lintegral_ofReal hint_τ (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)]
      refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
      obtain ⟨f, hf⟩ := s.schwartz τ (hsub_l hτ)
      have hint_x : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 10) volume := by
        rw [hf]
        have h10 := (f.memLp 10 volume).integrable_norm_rpow (by norm_num) (by norm_num)
        simpa [Real.rpow_ofNat] using h10
      exact (ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun _ => by positivity)).symm
    rw [h1]; exact ENNReal.ofReal_ne_top
  -- Apply H1 to get B8 a b s.u ≠ ⊤ and Duhamel triangle splits
  obtain ⟨hB8_s_fin, hsplit_cd, hsplit_free⟩ := h1' C_emb hCemb hpoinc l hl s u0 hu0_cd hu0_s
    a b t₁ t₂ ha hab hb ht₁ ht₂ K6 hK6_pos (fun t ht => ⟨(hL6_all t ht).2.2, (hL6_all t ht).1⟩)
    hL10_u0_fin hEres_fin
  let w : ℝ → R3 → ℂ := fun t z => s.u t z - u0 t z
  have hw_c : ContinuousOn (uncurry w) (Icc a b ×ˢ univ) :=
    (s.smooth.continuousOn.mono (Set.prod_mono_left hsub_l)).sub hu0_cd.continuous.continuousOn
  -- Show B8 a b w ≠ ⊤ from B8 a b s.u ≠ ⊤ and B8 a b u0 ≤ ofR η
  have hB8_w_fin : B8 a b w ≠ ⊤ := by
    have hpt : ∀ t ∈ Icc a b, B8s (w t) ≤ ENNReal.ofReal 1024 * (B8s (s.u t) + B8s (u0 t)) := fun t ht => by
      obtain ⟨fs, hfs⟩ := s.schwartz t (hsub_l ht)
      obtain ⟨f0, hf0⟩ := hu0_s t
      have hinner : ∀ h : R3, (∫⁻ y : R3, ENNReal.ofReal (‖w t (y + h) - w t y‖ ^ 4)) ^ (2 : ℝ) ≤
          ENNReal.ofReal 1024 * ((∫⁻ y : R3, ENNReal.ofReal (‖s.u t (y + h) - s.u t y‖ ^ 4)) ^ (2 : ℝ) +
            (∫⁻ y : R3, ENNReal.ofReal (‖u0 t (y + h) - u0 t y‖ ^ 4)) ^ (2 : ℝ)) := fun h => by
        have h4 : ∀ y : R3, ENNReal.ofReal (‖w t (y + h) - w t y‖ ^ 4) ≤
            ENNReal.ofReal 16 * (ENNReal.ofReal (‖s.u t (y + h) - s.u t y‖ ^ 4) +
              ENNReal.ofReal (‖u0 t (y + h) - u0 t y‖ ^ 4)) := fun y => by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have heq : w t (y + h) - w t y = (s.u t (y + h) - s.u t y) - (u0 t (y + h) - u0 t y) := by dsimp only [w]; ring
          rw [heq]
          simpa [show (2 : ℝ) ^ 4 = 16 by norm_num] using norm_sub_pow_le_two_pow (n := 4) (by norm_num) (s.u t (y + h) - s.u t y) (u0 t (y + h) - u0 t y)
        have hms : Measurable (fun y : R3 => ENNReal.ofReal (‖s.u t (y + h) - s.u t y‖ ^ 4)) := by
          rw [hfs]; exact (((fs.continuous.comp (continuous_id.add continuous_const)).sub fs.continuous).norm.pow 4).measurable.ennreal_ofReal
        have hsum : ∫⁻ y : R3, ENNReal.ofReal (‖w t (y + h) - w t y‖ ^ 4) ≤
            ENNReal.ofReal 16 * ((∫⁻ y : R3, ENNReal.ofReal (‖s.u t (y + h) - s.u t y‖ ^ 4)) +
              ∫⁻ y : R3, ENNReal.ofReal (‖u0 t (y + h) - u0 t y‖ ^ 4)) := by
          refine (lintegral_mono h4).trans ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hms]
        refine (ENNReal.rpow_le_rpow hsum (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.rpow_ofNat]
        set X := ∫⁻ y : R3, ENNReal.ofReal (‖s.u t (y + h) - s.u t y‖ ^ 4)
        set Y := ∫⁻ y : R3, ENNReal.ofReal (‖u0 t (y + h) - u0 t y‖ ^ 4)
        have hxy : (X + Y) ^ (2 : ℝ) ≤ ENNReal.ofReal 4 * (X ^ (2 : ℝ) + Y ^ (2 : ℝ)) := by
          rcases le_total X Y with hle | hle
          · calc (X + Y) ^ (2 : ℝ) ≤ (ENNReal.ofReal 2 * Y) ^ (2 : ℝ) :=
                  ENNReal.rpow_le_rpow (by rw [ENNReal.ofReal_ofNat, two_mul]; exact add_le_add hle le_rfl) (by norm_num)
              _ = ENNReal.ofReal 4 * Y ^ (2 : ℝ) := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.rpow_ofNat]; norm_num
              _ ≤ ENNReal.ofReal 4 * (X ^ (2 : ℝ) + Y ^ (2 : ℝ)) := mul_le_mul' le_rfl le_add_self
          · calc (X + Y) ^ (2 : ℝ) ≤ (ENNReal.ofReal 2 * X) ^ (2 : ℝ) :=
                  ENNReal.rpow_le_rpow (by rw [ENNReal.ofReal_ofNat, two_mul]; exact add_le_add le_rfl hle) (by norm_num)
              _ = ENNReal.ofReal 4 * X ^ (2 : ℝ) := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.rpow_ofNat]; norm_num
              _ ≤ ENNReal.ofReal 4 * (X ^ (2 : ℝ) + Y ^ (2 : ℝ)) := mul_le_mul' le_rfl le_self_add
        refine (mul_le_mul' le_rfl hxy).trans (le_of_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      have hms_h : AEMeasurable (fun h : R3 => ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖s.u t (y + h) - s.u t y‖ ^ 4)) ^ (2 : ℝ)) volume := by
        have hpair : Continuous (fun q : R3 × R3 => ‖fs (q.2 + q.1) - fs q.2‖ ^ 4) := by
          have hc1 : Continuous (fun q : R3 × R3 => fs (q.2 + q.1)) := fs.continuous.comp (continuous_snd.add continuous_fst)
          have hc2 : Continuous (fun q : R3 × R3 => fs q.2) := fs.continuous.comp continuous_snd
          exact (hc1.sub hc2).norm.pow 4
        have hm1 : Measurable (fun h : R3 => ∫⁻ y : R3, ENNReal.ofReal (‖fs (y + h) - fs y‖ ^ 4)) :=
          hpair.measurable.ennreal_ofReal.lintegral_prod_right'
        rw [hfs]
        exact ((continuous_norm.measurable.pow_const (-(7 : ℝ))).ennreal_ofReal.mul (hm1.pow_const (2 : ℝ))).aemeasurable
      have hpt_h : ∀ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖w t (y + h) - w t y‖ ^ 4)) ^ (2 : ℝ) ≤
          ENNReal.ofReal 1024 * (ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖s.u t (y + h) - s.u t y‖ ^ 4)) ^ (2 : ℝ) +
            ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖u0 t (y + h) - u0 t y‖ ^ 4)) ^ (2 : ℝ)) := fun h => by
        refine (mul_le_mul' le_rfl (hinner h)).trans (le_of_eq ?_)
        rw [mul_left_comm, mul_add]
      dsimp only [B8s]
      refine (lintegral_mono hpt_h).trans (le_of_eq ?_)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hms_h]
    have hms_t : AEMeasurable (fun t : ℝ => B8s (s.u t)) (volume.restrict (Icc a b)) :=
      aemeasurable_B8s_of_continuousOn (s.smooth.continuousOn.mono (Set.prod_mono_left hsub_l))
    have hle_w : B8 a b w ≤ ENNReal.ofReal 1024 * (B8 a b s.u + B8 a b u0) := by
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hms_t]
    exact (lt_of_le_of_lt hle_w (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hB8_s_fin, lt_of_le_of_lt hB8_u0 ENNReal.ofReal_lt_top⟩))).ne
  -- Bootstrap inequality on any [c, d] ⊆ [a, b] containing t₁
  set W1 : ℝ≥0∞ := B8 (-l) l (fun t => U (t - t₁) (fun y => s.u t₁ y - u0 t₁ y))
  have hW1_fin : W1 ≠ ⊤ := (lt_of_le_of_lt hW_t1 ENNReal.ofReal_lt_top).ne
  set A_val : ℝ := (ENNReal.ofReal C₁ * (W1 + ENNReal.ofReal C_emb * Eres a b u0)).toReal
  have hA_nn : 0 ≤ A_val := ENNReal.toReal_nonneg
  have hA_fin : ENNReal.ofReal C₁ * (W1 + ENNReal.ofReal C_emb * Eres a b u0) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hW1_fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEres_fin⟩)
  have hA_eq : ENNReal.ofReal A_val = ENNReal.ofReal C₁ * (W1 + ENNReal.ofReal C_emb * Eres a b u0) :=
    ENNReal.ofReal_toReal hA_fin
  have hA_small : 3 * A_val ≤ min 1 (1 / (4 * (A2 + A2 + 1))) := by
    have hle_e : ENNReal.ofReal C₁ * (W1 + ENNReal.ofReal C_emb * Eres a b u0) ≤
        ENNReal.ofReal (C₁ * (1 + C_emb) * ε) := by
      refine (mul_le_mul' le_rfl (add_le_add hW_t1 (mul_le_mul' le_rfl hEres_le))).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hCemb.le, ← ENNReal.ofReal_add hε_pos.le (by positivity),
        ← ENNReal.ofReal_mul hC1.le]; congr 1; ring
    have hA_le : A_val ≤ C₁ * (1 + C_emb) * ε := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hε1 : ε ≤ 1 / (6 * C₁ * (1 + C_emb)) := min_le_left _ _
    have hε2 : ε ≤ 1 / (24 * C₁ * (1 + C_emb) * (2 * A2 + 1)) := min_le_right _ _
    refine le_min ?_ ?_
    · calc 3 * A_val ≤ 3 * (C₁ * (1 + C_emb) * ε) := by linarith
        _ ≤ 3 * (C₁ * (1 + C_emb) * (1 / (6 * C₁ * (1 + C_emb)))) := by gcongr
        _ = 1 / 2 := by field_simp [hC1.ne', show (1 : ℝ) + C_emb ≠ 0 by positivity]; ring
        _ ≤ 1 := by norm_num
    · calc 3 * A_val ≤ 3 * (C₁ * (1 + C_emb) * ε) := by linarith
        _ ≤ 3 * (C₁ * (1 + C_emb) * (1 / (24 * C₁ * (1 + C_emb) * (2 * A2 + 1)))) := by gcongr
        _ = 1 / (8 * (2 * A2 + 1)) := by field_simp [hC1.ne', show (1 : ℝ) + C_emb ≠ 0 by positivity, show (2 : ℝ) * A2 + 1 ≠ 0 by positivity]; ring
        _ ≤ 1 / (4 * (A2 + A2 + 1)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hsub_ineq : ∀ c d, a ≤ c → c ≤ d → d ≤ b → t₁ ∈ Icc c d →
      (B8 c d w).toReal ≤ A_val + (1 / 4) * (B8 c d w).toReal + A2 * (B8 c d w).toReal ^ 2 + A2 * (B8 c d w).toReal ^ 3 := by
    intro c d hac hcd hdb ht1_cd
    have hsub_ab : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    have hbw_fin : B8 c d w ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set hsub_ab) (lt_top_iff_ne_top.mpr hB8_w_fin)).ne
    have hnd_bd := (h2' C_emb hCemb hB12 l hl c d t₁ t₁ (le_trans ha hac) hcd (le_trans hdb hb) ht1_cd ht1_cd
      s.u u0 (s.smooth.continuousOn.mono (Set.prod_mono_left (hsub_ab.trans hsub_l)))
      (hu0_cd.continuous.continuousOn.mono (Set.prod_mono_left (Set.subset_univ _)))
      (fun τ hτ => s.schwartz τ (hsub_l (hsub_ab hτ))) (fun τ _ => hu0_s τ)
      K6 hK6_pos (fun τ hτ => ⟨(hL6_all τ (hsub_ab hτ)).2.2, (hL6_all τ (hsub_ab hτ)).2.1⟩)
      ((lt_of_le_of_lt (lintegral_mono_set hsub_ab) (lt_top_iff_ne_top.mpr hL10_s_fin)).ne)
      ((lt_of_le_of_lt (lintegral_mono_set hsub_ab) (lt_top_iff_ne_top.mpr hL10_u0_fin)).ne)).1
    have hLu_le : L10 c d u0 ≤ ENNReal.ofReal η := (lintegral_mono_set hsub_ab).trans hL10_u0
    have hBu_le : B8 c d u0 ≤ ENNReal.ofReal η := (lintegral_mono_set hsub_ab).trans hB8_u0
    set y : ℝ := (B8 c d w).toReal
    have hy_nn : 0 ≤ y := ENNReal.toReal_nonneg
    have hy_eq : B8 c d w = ENNReal.ofReal y := (ENNReal.ofReal_toReal hbw_fin).symm
    have hnd_real : ENNReal.ofReal C₁ * B8 c d (fun t => Nd t₁ t t s.u u0) ≤
        ENNReal.ofReal ((1 / 4) * y + A2 * y ^ 2 + A2 * y ^ 3) := by
      refine (mul_le_mul' le_rfl hnd_bd).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC1.le]
      have hterm1 : ENNReal.ofReal (K6 ^ 2) * (L10 c d u0) ^ (2 : ℝ) * B8 c d w ≤
          ENNReal.ofReal (K6 ^ 2 * η ^ 2 * y) := by
        refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hLu_le (by norm_num))) (le_of_eq hy_eq)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg hη_pos.le (by norm_num), Real.rpow_ofNat,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hterm2 : ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10 c d u0 * B8 c d u0 * B8 c d w ≤
          ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ) * η ^ 2 * y) := by
        refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hLu_le) hBu_le) (le_of_eq hy_eq)).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hterm3 : ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8 c d u0 * (B8 c d w) ^ (2 : ℝ) ≤
          ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ) * y ^ 2) := by
        refine (mul_le_mul' (mul_le_mul' le_rfl (hBu_le.trans (ENNReal.ofReal_le_ofReal hη_le1)))
          (le_of_eq (by rw [hy_eq, ENNReal.ofReal_rpow_of_nonneg hy_nn (by norm_num), Real.rpow_ofNat]))).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by positivity)]
      have hterm4 : ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * (B8 c d w) ^ (3 : ℝ) ≤
          ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ) * y ^ 3) := by
        rw [hy_eq, ENNReal.ofReal_rpow_of_nonneg hy_nn (by norm_num), Real.rpow_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlin : C₁ * C₂ * (K6 ^ 2 * η ^ 2 * y + K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ) * η ^ 2 * y) ≤ (1 / 4) * y := by
        calc C₁ * C₂ * (K6 ^ 2 * η ^ 2 * y + K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ) * η ^ 2 * y)
            = (A1 * η ^ 2) * y := by dsimp only [A1]; ring
          _ ≤ (1 / 4) * y := mul_le_mul_of_nonneg_right hA1η hy_nn
      have hq : C₁ * C₂ * (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ) * y ^ 2) = A2 * y ^ 2 := by dsimp only [A2]; ring
      have hc : C₁ * C₂ * (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ) * y ^ 3) = A2 * y ^ 3 := by dsimp only [A2]; ring
      linarith
    have hsp := hsplit_cd c d hac hcd hdb ht1_cd
    have htot : ENNReal.ofReal y ≤ ENNReal.ofReal (A_val + (1 / 4) * y + A2 * y ^ 2 + A2 * y ^ 3) := by
      rw [← hy_eq]
      refine hsp.trans ?_
      have hrearr : ENNReal.ofReal C₁ * (W1 + B8 c d (fun t => Nd t₁ t t s.u u0) + ENNReal.ofReal C_emb * Eres a b u0) =
          ENNReal.ofReal C₁ * (W1 + ENNReal.ofReal C_emb * Eres a b u0) +
            ENNReal.ofReal C₁ * B8 c d (fun t => Nd t₁ t t s.u u0) := by ring
      rw [hrearr, ← hA_eq]
      refine (add_le_add le_rfl hnd_real).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add hA_nn (by positivity)]; congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
  -- Forward bootstrap on [t₁, b]
  have hB8_fwd : (B8 t₁ b w).toReal ≤ 3 * A_val := by
    have hcont : ContinuousOn (fun τ => (B8 t₁ τ w).toReal) (Icc t₁ b) :=
      continuousOn_lintegral_toReal ((aemeasurable_B8s_of_continuousOn hw_c).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_left ht₁.1) le_rfl)) ht₁.2
        ((lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_left ht₁.1)) (lt_top_iff_ne_top.mpr hB8_w_fin)).ne)
    exact ivt_cubic_bootstrap ht₁.2 hA_nn hA2_pos.le hA2_pos.le hA_small hcont
      (by simp [B8, lintegral_Icc_self_zero]) (fun _ _ => ENNReal.toReal_nonneg)
      (fun τ hτ => hsub_ineq t₁ τ ht₁.1 hτ.1 hτ.2 ⟨le_rfl, hτ.1⟩)
  -- Backward bootstrap on [a, t₁]
  have hB8_bwd : (B8 a t₁ w).toReal ≤ 3 * A_val := by
    have hfin_at1 : B8 a t₁ w ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right ht₁.2)) (lt_top_iff_ne_top.mpr hB8_w_fin)).ne
    have hcont_a : ContinuousOn (fun τ => (B8 a τ w).toReal) (Icc a t₁) :=
      continuousOn_lintegral_toReal ((aemeasurable_B8s_of_continuousOn hw_c).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right ht₁.2) le_rfl)) ht₁.1 hfin_at1
    have hcont_rev : ContinuousOn (fun r => (B8 (t₁ - r) t₁ w).toReal) (Icc 0 (t₁ - a)) := by
      have hsub_c : ContinuousOn (fun r => (B8 a t₁ w).toReal - (B8 a (t₁ - r) w).toReal) (Icc 0 (t₁ - a)) :=
        continuousOn_const.sub (hcont_a.comp (continuous_const.sub continuous_id).continuousOn
          fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      refine hsub_c.congr fun r hr => ?_
      have hsp := lintegral_Icc_split (G := fun t => B8s (w t)) (show a ≤ t₁ - r by linarith [hr.2]) (show t₁ - r ≤ t₁ by linarith [hr.1])
      have hf1 : B8 a (t₁ - r) w ≠ ⊤ :=
        (lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right (show t₁ - r ≤ t₁ by linarith [hr.1]))) (lt_top_iff_ne_top.mpr hfin_at1)).ne
      have hf2 : B8 (t₁ - r) t₁ w ≠ ⊤ :=
        (lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_left (show a ≤ t₁ - r by linarith [hr.2]))) (lt_top_iff_ne_top.mpr hfin_at1)).ne
      have htr : (B8 a t₁ w).toReal = (B8 a (t₁ - r) w).toReal + (B8 (t₁ - r) t₁ w).toReal := by
        dsimp only [B8]; rw [hsp, ENNReal.toReal_add hf1 hf2]
      linarith
    have hres := ivt_cubic_bootstrap (show (0 : ℝ) ≤ t₁ - a by linarith [ht₁.1]) hA_nn hA2_pos.le hA2_pos.le hA_small hcont_rev
      (by simp [B8, lintegral_Icc_self_zero]) (fun _ _ => ENNReal.toReal_nonneg)
      (fun r hr => hsub_ineq (t₁ - r) t₁ (by linarith [hr.2]) (by linarith [hr.1]) ht₁.2 ⟨by linarith [hr.1], le_rfl⟩)
    simpa [sub_sub_cancel] using hres
  -- Combine: B8 a b w ≤ ofR (6 * A_val) ≤ ofR 2!
  have hB8_w_le : B8 a b w ≤ ENNReal.ofReal (6 * A_val) := by
    have hsp := lintegral_Icc_split (G := fun t => B8s (w t)) ht₁.1 ht₁.2
    have hf1 : B8 a t₁ w ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right ht₁.2)) (lt_top_iff_ne_top.mpr hB8_w_fin)).ne
    have hf2 : B8 t₁ b w ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_left ht₁.1)) (lt_top_iff_ne_top.mpr hB8_w_fin)).ne
    dsimp only [B8]; rw [hsp]
    change B8 a t₁ w + B8 t₁ b w ≤ ENNReal.ofReal (6 * A_val)
    rw [← ENNReal.ofReal_toReal hf1, ← ENNReal.ofReal_toReal hf2,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3A_le1 : 3 * A_val ≤ 1 := hA_small.trans (min_le_left _ _)
  have hB8_w_le2 : B8 a b w ≤ ENNReal.ofReal 2 := hB8_w_le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  constructor
  · -- Goal 1: L10 a b s.u ≤ ofR C_out
    have hL10_w : L10 a b w ≤ ENNReal.ofReal (K6 ^ (1 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * B8 a b w := by
      have hpt : ∀ t ∈ Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖w t y‖ ^ 10) ≤
          ENNReal.ofReal (K6 ^ (1 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * B8s (w t) := fun t ht => by
        obtain ⟨fs, hfs⟩ := s.schwartz t (hsub_l ht)
        obtain ⟨f0, hf0⟩ := hu0_s t
        have hw_eq : w t = (fs - f0 : SchwartzMap R3 ℂ) := by ext y; simp [w, hfs, hf0]
        have h10 := L10_spatial_le_L6_L12 (w t) (by rw [hw_eq]; exact (fs - f0).continuous.measurable)
        have h12 : ∫⁻ y : R3, ENNReal.ofReal (‖w t y‖ ^ 12) ≤ ENNReal.ofReal C_emb * (B8s (w t)) ^ (3 / 2 : ℝ) := by
          rw [hw_eq]; exact hB12 (fs - f0)
        refine h10.trans ((mul_le_mul' (ENNReal.rpow_le_rpow (hL6_all t ht).2.2 (by norm_num))
          (ENNReal.rpow_le_rpow h12 (by norm_num))).trans (le_of_eq ?_))
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hK6_pos.le (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hCemb.le (by norm_num), ← ENNReal.rpow_mul,
          show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt)).trans (le_of_eq ?_)
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hL10_s : L10 a b s.u ≤ ENNReal.ofReal (2 ^ 10) * (L10 a b u0 + L10 a b w) := by
      have hpt : ∀ t ∈ Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖s.u t y‖ ^ 10) ≤
          ENNReal.ofReal (2 ^ 10) * ((∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10)) +
            ∫⁻ y : R3, ENNReal.ofReal (‖w t y‖ ^ 10)) := fun t ht => by
        obtain ⟨f0, hf0⟩ := hu0_s t
        have h10 : ∀ y : R3, ENNReal.ofReal (‖s.u t y‖ ^ 10) ≤
            ENNReal.ofReal (2 ^ 10) * (ENNReal.ofReal (‖u0 t y‖ ^ 10) + ENNReal.ofReal (‖w t y‖ ^ 10)) := fun y => by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have heq : s.u t y = u0 t y - (-w t y) := by dsimp only [w]; ring
          rw [heq]
          simpa [norm_neg] using norm_sub_pow_le_two_pow (n := 10) (by norm_num) (u0 t y) (-w t y)
        refine (lintegral_mono h10).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (by rw [hf0]; exact (f0.continuous.norm.pow 10).measurable.ennreal_ofReal)]
      have hmu_t : AEMeasurable (fun t : ℝ => ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10)) (volume.restrict (Icc a b)) := by
        have hc : ContinuousOn (fun p : ℝ × R3 => ‖u0 p.1 p.2‖ ^ 10) (Icc a b ×ˢ Set.univ) :=
          (hu0_cd.continuous.continuousOn.mono (Set.prod_mono_left (Set.subset_univ _))).norm.pow 10
        have h1 := hc.aestronglyMeasurable (μ := (volume : Measure (ℝ × R3))) (measurableSet_Icc.prod MeasurableSet.univ)
        rw [show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl, ← Measure.restrict_prod_eq_prod_univ] at h1
        exact h1.aemeasurable.ennreal_ofReal.lintegral_prod_right'
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmu_t]
    refine hL10_s.trans ((mul_le_mul' le_rfl (add_le_add hL10_u0 (hL10_w.trans (mul_le_mul' le_rfl hB8_w_le2)))).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη_pos.le (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_max_left C_L10 (4 * C_W))
  · -- Goal 2: B8 (-l) l (U (t - t₂) (s.u t₂ - u0 t₂)) ≤ ofR C_out * (W1 + Eres a b u0)
    have hnd_free := (h2' C_emb hCemb hB12 l hl a b t₁ t₂ ha hab hb ht₁ ht₂
      s.u u0 (s.smooth.continuousOn.mono (Set.prod_mono_left hsub_l))
      (hu0_cd.continuous.continuousOn.mono (Set.prod_mono_left (Set.subset_univ _)))
      (fun τ hτ => s.schwartz τ (hsub_l hτ)) (fun τ _ => hu0_s τ)
      K6 hK6_pos (fun τ hτ => ⟨(hL6_all τ hτ).2.2, (hL6_all τ hτ).2.1⟩) hL10_s_fin hL10_u0_fin).2
    have hbw_le1 : B8 a b w ≤ ENNReal.ofReal 2 := hB8_w_le2
    have hbw_sq : (B8 a b w) ^ (2 : ℝ) ≤ ENNReal.ofReal 2 * B8 a b w := by
      have h1 : (B8 a b w) ^ (2 : ℝ) = B8 a b w * B8 a b w := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
      rw [h1]; exact mul_le_mul' hbw_le1 le_rfl
    have hbw_cu : (B8 a b w) ^ (3 : ℝ) ≤ ENNReal.ofReal 4 * B8 a b w := by
      have h1 : (B8 a b w) ^ (3 : ℝ) = (B8 a b w) ^ (2 : ℝ) * B8 a b w := by
        rw [show (3 : ℝ) = 2 + 1 by norm_num, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
      rw [h1]
      refine (mul_le_mul' (hbw_sq.trans (mul_le_mul' le_rfl hbw_le1)) le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hnd_lin : B8 (-l) l (fun t => Nd t₁ t₂ t s.u u0) ≤
        ENNReal.ofReal (4 * C_nd) * B8 a b w := by
      refine hnd_free.trans ?_
      have ht1 : ENNReal.ofReal (K6 ^ 2) * (L10 a b u0) ^ (2 : ℝ) * B8 a b w ≤ ENNReal.ofReal (4 * K6 ^ 2) * B8 a b w := by
        have hLu1 : (L10 a b u0) ^ (2 : ℝ) ≤ 1 :=
          (ENNReal.rpow_le_rpow (hL10_u0.trans (ENNReal.ofReal_le_ofReal hη_le1)) (by norm_num)).trans
            (le_of_eq (by rw [ENNReal.ofReal_one, ENNReal.one_rpow]))
        refine mul_le_mul' ((mul_le_mul' le_rfl hLu1).trans ?_) le_rfl
        rw [mul_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg K6])
      have ht2 : ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10 a b u0 * B8 a b u0 * B8 a b w ≤
          ENNReal.ofReal (4 * (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ))) * B8 a b w := by
        refine mul_le_mul' ((mul_le_mul' (mul_le_mul' le_rfl (hL10_u0.trans (ENNReal.ofReal_le_ofReal hη_le1)))
          (hB8_u0.trans (ENNReal.ofReal_le_ofReal hη_le1))).trans ?_) le_rfl
        rw [ENNReal.ofReal_one, mul_one, mul_one]; exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ) by positivity])
      have ht3 : ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8 a b u0 * (B8 a b w) ^ (2 : ℝ) ≤
          ENNReal.ofReal (4 * (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ))) * B8 a b w := by
        refine (mul_le_mul' (mul_le_mul' le_rfl (hB8_u0.trans (ENNReal.ofReal_le_ofReal hη_le1))) hbw_sq).trans ?_
        rw [ENNReal.ofReal_one, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ) by positivity])) le_rfl
      have ht4 : ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * (B8 a b w) ^ (3 : ℝ) ≤
          ENNReal.ofReal (4 * (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ))) * B8 a b w := by
        refine (mul_le_mul' le_rfl hbw_cu).trans (le_of_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
      refine (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)).trans (le_of_eq ?_)
      rw [← add_mul, ← add_mul, ← add_mul, ← mul_assoc,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hC2.le]
      congr 2; dsimp only [C_nd]; ring
    have h6A : ENNReal.ofReal (6 * A_val) ≤ ENNReal.ofReal (6 * C₁ * (1 + C_emb)) * (W1 + Eres a b u0) := by
      rw [ENNReal.ofReal_mul (by norm_num), hA_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      have h1 : W1 + ENNReal.ofReal C_emb * Eres a b u0 ≤ ENNReal.ofReal (1 + C_emb) * (W1 + Eres a b u0) := by
        rw [mul_add]
        refine add_le_add ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
        calc W1 = ENNReal.ofReal 1 * W1 := by rw [ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal (1 + C_emb) * W1 := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hnd_final : B8 (-l) l (fun t => Nd t₁ t₂ t s.u u0) ≤
        ENNReal.ofReal (4 * C_nd * (6 * C₁ * (1 + C_emb))) * (W1 + Eres a b u0) := by
      refine (hnd_lin.trans (mul_le_mul' le_rfl (hB8_w_le.trans h6A))).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine hsplit_free.trans ?_
    have h1 : W1 + B8 (-l) l (fun t => Nd t₁ t₂ t s.u u0) + ENNReal.ofReal C_emb * Eres a b u0 ≤
        ENNReal.ofReal (1 + C_emb + 4 * C_nd * (6 * C₁ * (1 + C_emb))) * (W1 + Eres a b u0) := by
      have hWE : W1 + ENNReal.ofReal C_emb * Eres a b u0 ≤ ENNReal.ofReal (1 + C_emb) * (W1 + Eres a b u0) := by
        rw [mul_add]
        refine add_le_add ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
        calc W1 = ENNReal.ofReal 1 * W1 := by rw [ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal (1 + C_emb) * W1 := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      calc W1 + B8 (-l) l (fun t => Nd t₁ t₂ t s.u u0) + ENNReal.ofReal C_emb * Eres a b u0
          = (W1 + ENNReal.ofReal C_emb * Eres a b u0) + B8 (-l) l (fun t => Nd t₁ t₂ t s.u u0) := by ring
        _ ≤ ENNReal.ofReal (1 + C_emb) * (W1 + Eres a b u0) +
            ENNReal.ofReal (4 * C_nd * (6 * C₁ * (1 + C_emb))) * (W1 + Eres a b u0) := add_le_add hWE hnd_final
        _ = ENNReal.ofReal (1 + C_emb + 4 * C_nd * (6 * C₁ * (1 + C_emb))) * (W1 + Eres a b u0) := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC1.le]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hCW : C₁ * (1 + C_emb + 4 * C_nd * (6 * C₁ * (1 + C_emb))) ≤ 4 * C_W := by
      dsimp only [C_W]; nlinarith [hC1, hCemb, hCnd_pos]
    exact hCW.trans (by dsimp only [C_out]; linarith [le_max_right C_L10 (4 * C_W)])


end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1_H1_R1
