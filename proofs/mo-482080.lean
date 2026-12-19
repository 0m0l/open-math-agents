import OMAStatements.S_mo_482080
import Mathlib

namespace MO482080Proof

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Bayes posterior mean `gMean μ ε y` for `V` given `W + ε V = y` -/

noncomputable def gKer (ε u : ℝ) : ℝ := Real.exp (-(u / ε) ^ 2 / 2)

noncomputable def gNum (μ : Measure ℝ) (ε y : ℝ) : ℝ :=
  ∫ w, ((y - w) / ε) * gKer ε (y - w) ∂μ

noncomputable def gDen (μ : Measure ℝ) (ε y : ℝ) : ℝ :=
  ∫ w, gKer ε (y - w) ∂μ

noncomputable def gMean (μ : Measure ℝ) (ε y : ℝ) : ℝ :=
  gNum μ ε y / gDen μ ε y

theorem gKer_pos (ε u : ℝ) : 0 < gKer ε u := Real.exp_pos _

theorem gKer_le_one (ε u : ℝ) : gKer ε u ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u / ε)])

theorem abs_mul_gKer_le (ε u : ℝ) : |(u / ε) * gKer ε u| ≤ 2 := by
  rw [abs_mul, abs_of_pos (gKer_pos ε u)]
  set t := |u / ε|
  have hexp : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (t ^ 2 / 2)]
  have hg : gKer ε u = (Real.exp (t ^ 2 / 2))⁻¹ := by
    rw [gKer, ← Real.exp_neg]; congr 1; rw [← sq_abs (u / ε)]; ring
  rw [hg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg (t - 1), abs_nonneg (u / ε)]

theorem integrable_gKer (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε y : ℝ) :
    Integrable (fun w => gKer ε (y - w)) μ :=
  Integrable.of_bound (by unfold gKer; fun_prop) 1
    (ae_of_all μ fun w => by rw [Real.norm_eq_abs, abs_of_pos (gKer_pos _ _)]; exact gKer_le_one _ _)

theorem integrable_gNum (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε y : ℝ) :
    Integrable (fun w => ((y - w) / ε) * gKer ε (y - w)) μ :=
  Integrable.of_bound (by unfold gKer; fun_prop) 2
    (ae_of_all μ fun w => by rw [Real.norm_eq_abs]; exact abs_mul_gKer_le ε (y - w))

theorem gDen_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε y : ℝ) : 0 < gDen μ ε y := by
  unfold gDen
  rw [integral_pos_iff_support_of_nonneg (fun w => (gKer_pos ε (y - w)).le) (integrable_gKer μ ε y)]
  have : Function.support (fun w => gKer ε (y - w)) = univ :=
    eq_univ_of_forall fun w => (gKer_pos ε (y - w)).ne'
  simp [this]

theorem measurable_gMean (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) :
    Measurable (gMean μ ε) :=
  ((StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × ℝ => ((p.1 - p.2) / ε) * gKer ε (p.1 - p.2))
      (by unfold gKer; fun_prop)).measurable).div
  ((StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × ℝ => gKer ε (p.1 - p.2))
      (by unfold gKer; fun_prop)).measurable)

theorem abs_gMean_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    |gMean μ ε y| ≤ (|y| + 1) / ε := by
  have hd : 0 < gDen μ ε y := gDen_pos μ ε y
  rw [gMean, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have hae : ∀ᵐ w ∂μ, w ∈ Icc (0 : ℝ) 1 := by rwa [ae_iff]
  calc |gNum μ ε y|
      ≤ ∫ w, |((y - w) / ε) * gKer ε (y - w)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w, ((|y| + 1) / ε) * gKer ε (y - w) ∂μ := by
        refine integral_mono_ae (integrable_gNum μ ε y).abs
          ((integrable_gKer μ ε y).const_mul _) (hae.mono fun w hw => ?_)
        dsimp only
        rw [abs_mul, abs_of_pos (gKer_pos _ _)]
        refine mul_le_mul_of_nonneg_right ?_ (gKer_pos _ _).le
        rw [abs_div, abs_of_pos hε]
        refine div_le_div_of_nonneg_right ?_ hε.le
        have hw1 : |w| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
        linarith [abs_sub y w]
    _ = ((|y| + 1) / ε) * gDen μ ε y := by rw [gDen, integral_const_mul]

theorem gMean_reflect {μ : Measure ℝ} (hsym : Measure.map (fun w : ℝ => 1 - w) μ = μ)
    (ε y : ℝ) : gMean μ ε (1 - y) = -gMean μ ε y := by
  have hmeas : AEMeasurable (fun w : ℝ => 1 - w) μ := (by fun_prop : Measurable _).aemeasurable
  have hN : gNum μ ε (1 - y) = -gNum μ ε y := by
    unfold gNum; conv_lhs => rw [← hsym]
    rw [integral_map hmeas (by unfold gKer; fun_prop)]
    have : (fun w : ℝ => ((1 - y - (1 - w)) / ε) * gKer ε (1 - y - (1 - w))) =
        fun w => -(((y - w) / ε) * gKer ε (y - w)) := by
      ext w; have he : 1 - y - (1 - w) = -(y - w) := by ring
      rw [he]; simp only [gKer, neg_div, neg_sq]; ring
    rw [this, integral_neg]
  have hD : gDen μ ε (1 - y) = gDen μ ε y := by
    unfold gDen; conv_lhs => rw [← hsym]
    rw [integral_map hmeas (by unfold gKer; fun_prop)]
    congr 1; ext w
    have he : 1 - y - (1 - w) = -(y - w) := by ring
    rw [he]; simp only [gKer, neg_div, neg_sq]
  rw [gMean, gMean, hN, hD, neg_div]

/-- General Fubini identity for `∫ h(W + ε V) K(V) dP` when `V ~ N(0,1)` is independent of `W`. -/
theorem gauss_conv_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {V W : Ω → ℝ} (hV : Measurable V) (hW : Measurable W)
    (hVlaw : Measure.map V P = gaussianReal 0 1) (hind : IndepFun V W P)
    {ε : ℝ} (hε : 0 < ε) {h K : ℝ → ℝ} (hh : Measurable h) (hK : Measurable K)
    (hint : Integrable (fun ω => h (W ω + ε * V ω) * K (V ω)) P) :
    ∫ ω, h (W ω + ε * V ω) * K (V ω) ∂P =
      (Real.sqrt (2 * Real.pi))⁻¹ * ε⁻¹ *
        ∫ y, h y * (∫ w, K ((y - w) / ε) * gKer ε (y - w) ∂(Measure.map W P)) := by
  set μ : Measure ℝ := Measure.map W P
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hW.aemeasurable
  let c0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc0 : 0 < c0 := by positivity
  have hprod : Measure.map (fun ω => (V ω, W ω)) P = (gaussianReal 0 1).prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable).mp hind, hVlaw]
  let F : ℝ × ℝ → ℝ := fun p => h (p.2 + ε * p.1) * K p.1
  have hFm : Measurable F :=
    (hh.comp (measurable_snd.add (measurable_const.mul measurable_fst))).mul (hK.comp measurable_fst)
  have hFi : Integrable F ((gaussianReal 0 1).prod μ) := by
    rw [← hprod]
    exact (integrable_map_measure hFm.aestronglyMeasurable (hV.prodMk hW).aemeasurable).mpr hint
  let G : ℝ × ℝ → ℝ := fun p => h p.2 * (K ((p.2 - p.1) / ε) * gKer ε (p.2 - p.1))
  have hGm : Measurable G :=
    (hh.comp measurable_snd).mul
      ((hK.comp ((measurable_snd.sub measurable_fst).div_const ε)).mul
        (by unfold gKer; fun_prop))
  have hcov_enorm : ∀ w : ℝ, ∫⁻ y, ‖G (w, y)‖ₑ =
      ENNReal.ofReal (ε * c0⁻¹) * ∫⁻ v, ‖F (v, w)‖ₑ ∂(gaussianReal 0 1) := fun w => by
    have hgm : Measurable (fun y : ℝ => ‖G (w, y)‖ₑ) :=
      (hGm.comp (Measurable.prodMk measurable_const measurable_id)).enorm
    have h2 : ∫⁻ y, ‖G (w, y)‖ₑ = ENNReal.ofReal ε * ∫⁻ v, ‖G (w, w + ε * v)‖ₑ := by
      have ha : ∫⁻ y, ‖G (w, y)‖ₑ = ∫⁻ u, ‖G (w, w + u)‖ₑ :=
        (lintegral_add_left_eq_self (fun y => ‖G (w, y)‖ₑ) w).symm
      have hm : ∫⁻ v, ‖G (w, w + ε * v)‖ₑ = ENNReal.ofReal (|ε⁻¹|) * ∫⁻ u, ‖G (w, w + u)‖ₑ := by
        have htr := lintegral_map (hgm.comp (measurable_const_add w))
          (measurable_const_smul ε) (μ := (volume : Measure ℝ))
        rw [Measure.map_addHaar_smul (volume : Measure ℝ) hε.ne', Module.finrank_self, pow_one,
          lintegral_smul_measure] at htr
        simpa only [Function.comp_apply, smul_eq_mul] using htr.symm
      rw [abs_of_pos (inv_pos.mpr hε)] at hm
      rw [ha, hm, ← mul_assoc, ← ENNReal.ofReal_mul hε.le, mul_inv_cancel₀ hε.ne',
        ENNReal.ofReal_one, one_mul]
    rw [h2, ENNReal.ofReal_mul hε.le, mul_assoc]; congr 1
    have hfmv : AEMeasurable (fun v : ℝ => ‖F (v, w)‖ₑ) volume :=
      (hFm.comp (Measurable.prodMk measurable_id measurable_const)).enorm.aemeasurable
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable hfmv]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext v
    have he : (w + ε * v - w) / ε = v := by rw [add_sub_cancel_left, mul_div_cancel_left₀ v hε.ne']
    have hpdf : gaussianPDF 0 1 v = ENNReal.ofReal (c0 * Real.exp (-v ^ 2 / 2)) := by
      simp [gaussianPDF_def, gaussianPDFReal, c0, div_eq_mul_inv, mul_comm, mul_left_comm]
    simp only [G, F, gKer, he, hpdf, Pi.mul_apply]
    rw [← mul_assoc (h _), enorm_mul, Real.enorm_eq_ofReal (Real.exp_pos _).le,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc0.le), ← mul_assoc,
      inv_mul_cancel₀ hc0.ne', one_mul, mul_comm]
  have hGi : Integrable G (μ.prod volume) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod _ hGm.enorm.aemeasurable]
    simp_rw [hcov_enorm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [← lintegral_prod_symm _ hFm.enorm.aemeasurable]
    exact hFi.2
  have hslice : ∀ w : ℝ, ∫ v, F (v, w) ∂(gaussianReal 0 1) = c0 * ε⁻¹ * ∫ y, G (w, y) := fun w => by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have hcov : ∫ v, G (w, w + ε * v) = ε⁻¹ * ∫ y, G (w, y) := by
      have h1 := Measure.integral_comp_mul_left (fun u => G (w, w + u)) ε
      rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul, integral_add_left_eq_self (fun y => G (w, y)) w] at h1
      exact h1
    rw [mul_assoc, ← hcov, ← integral_const_mul]
    congr 1; ext v
    have he : (w + ε * v - w) / ε = v := by rw [add_sub_cancel_left, mul_div_cancel_left₀ v hε.ne']
    have hnn : 0 ≤ c0 * Real.exp (-v ^ 2 / 2) := by positivity
    have hpdf : (gaussianPDF 0 1 v).toReal = c0 * Real.exp (-v ^ 2 / 2) := by
      have : gaussianPDF 0 1 v = ENNReal.ofReal (c0 * Real.exp (-v ^ 2 / 2)) := by
        simp [gaussianPDF_def, gaussianPDFReal, c0, div_eq_mul_inv, mul_comm, mul_left_comm]
      rw [this, ENNReal.toReal_ofReal hnn]
    simp only [hpdf, smul_eq_mul, F, G, gKer, he]; ring
  calc ∫ ω, h (W ω + ε * V ω) * K (V ω) ∂P
      = ∫ p, F p ∂((gaussianReal 0 1).prod μ) := by
          rw [← hprod, integral_map (hV.prodMk hW).aemeasurable hFm.aestronglyMeasurable]
    _ = ∫ w, (∫ v, F (v, w) ∂(gaussianReal 0 1)) ∂μ := integral_prod_symm F hFi
    _ = ∫ w, (c0 * ε⁻¹ * ∫ y, G (w, y)) ∂μ := by simp_rw [hslice]
    _ = c0 * ε⁻¹ * ∫ w, (∫ y, G (w, y)) ∂μ := integral_const_mul _ _
    _ = c0 * ε⁻¹ * ∫ y, (∫ w, G (w, y) ∂μ) := by rw [integral_prod _ hGi |>.symm, integral_prod_symm _ hGi]
    _ = c0 * ε⁻¹ * ∫ y, h y * (∫ w, K ((y - w) / ε) * gKer ε (y - w) ∂μ) := by
          congr 1; exact integral_congr_ae (ae_of_all _ fun y => by simp only [G, integral_const_mul])

theorem condExp_eq_gMean {Ω : Type*} [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {V W : Ω → ℝ} (hV : Measurable V) (hW : Measurable W)
    (hVlaw : Measure.map V P = gaussianReal 0 1) (hind : IndepFun V W P)
    (hWsupp : (Measure.map W P) (Icc (0 : ℝ) 1)ᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    P[V | MeasurableSpace.comap (fun ω => W ω + ε * V ω) inferInstance] =ᵐ[P]
      fun ω => gMean (Measure.map W P) ε (W ω + ε * V ω) := by
  set μ : Measure ℝ := Measure.map W P
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hW.aemeasurable
  set Z : Ω → ℝ := fun ω => W ω + ε * V ω
  have hZ : Measurable Z := hW.add (measurable_const.mul hV)
  have hmZ : MeasurableSpace.comap Z inferInstance ≤ m0 := hZ.comap_le
  have hintV : Integrable V P := by
    have hg : Integrable (id : ℝ → ℝ) (Measure.map V P) := by
      rw [hVlaw]; exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact (integrable_map_measure aestronglyMeasurable_id hV.aemeasurable).mp hg
  have hintW : Integrable W P := by
    have hae : ∀ᵐ ω ∂P, W ω ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      change P (W ⁻¹' (Icc (0 : ℝ) 1)ᶜ) = 0
      rwa [← Measure.map_apply hW isClosed_Icc.measurableSet.compl]
    exact Integrable.of_bound hW.aestronglyMeasurable 1 (hae.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h.1], h.2⟩)
  have hintG : Integrable (fun ω => gMean μ ε (Z ω)) P := by
    refine Integrable.mono'
      (((hintW.norm.add (hintV.norm.const_mul ε)).add (integrable_const 1)).div_const ε)
      ((measurable_gMean μ ε).comp hZ).aestronglyMeasurable (ae_of_all P fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_gMean_le hWsupp hε (Z ω)).trans (div_le_div_of_nonneg_right ?_ hε.le)
    have h1 : |Z ω| ≤ |W ω| + |ε * V ω| := abs_add_le _ _
    rw [abs_mul, abs_of_pos hε] at h1
    simp only [Pi.add_apply, Real.norm_eq_abs]; linarith
  have hsm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] (fun ω => gMean μ ε (Z ω)) :=
    (measurable_gMean μ ε).stronglyMeasurable.comp_measurable (comap_measurable Z)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmZ hintV
    (fun _ _ _ => hintG.integrableOn) ?_ hsm.aestronglyMeasurable).symm
  intro s hs _
  rcases hs with ⟨B, hB, rfl⟩
  have h1 : ∫ ω in Z ⁻¹' B, gMean μ ε (Z ω) ∂P =
      ∫ ω, B.indicator (gMean μ ε) (W ω + ε * V ω) * (1 : ℝ) ∂P := by
    rw [← integral_indicator (hZ hB)]; congr 1; ext ω; by_cases h : Z ω ∈ B <;> simp [Z, h]
  have h2 : ∫ ω in Z ⁻¹' B, V ω ∂P =
      ∫ ω, B.indicator (fun _ => (1 : ℝ)) (W ω + ε * V ω) * V ω ∂P := by
    rw [← integral_indicator (hZ hB)]; congr 1; ext ω; by_cases h : Z ω ∈ B <;> simp [Z, h]
  have hi1 : Integrable (fun ω => B.indicator (gMean μ ε) (W ω + ε * V ω) * (1 : ℝ)) P := by
    have : (fun ω => B.indicator (gMean μ ε) (W ω + ε * V ω) * (1 : ℝ)) =
        (Z ⁻¹' B).indicator (fun ω => gMean μ ε (Z ω)) := by
      ext ω; by_cases h : Z ω ∈ B <;> simp [Z, h]
    rw [this]; exact hintG.indicator (hZ hB)
  have hi2 : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) (W ω + ε * V ω) * V ω) P := by
    have : (fun ω => B.indicator (fun _ => (1 : ℝ)) (W ω + ε * V ω) * V ω) =
        (Z ⁻¹' B).indicator V := by
      ext ω; by_cases h : Z ω ∈ B <;> simp [Z, h]
    rw [this]; exact hintV.indicator (hZ hB)
  rw [h1, h2,
    gauss_conv_integral P hV hW hVlaw hind hε ((measurable_gMean μ ε).indicator hB)
      measurable_const hi1,
    gauss_conv_integral P hV hW hVlaw hind hε (measurable_const.indicator hB) measurable_id' hi2]
  congr 1; exact integral_congr_ae (ae_of_all _ fun y => by
    by_cases hy : y ∈ B
    · simp only [hy, indicator_of_mem, one_mul, gMean]
      exact div_mul_cancel₀ (gNum μ ε y) (gDen_pos μ ε y).ne'
    · simp [hy])

/-! ### 2. Middle-thirds Cantor series and measure estimates -/

noncomputable def cTerm (b : Bool) (j : ℕ) : ℝ := (if b then (2 : ℝ) else 0) / (3 : ℝ) ^ (j + 1)

noncomputable def cantorSum (b : ℕ → Bool) : ℝ := ∑' j : ℕ, cTerm (b j) j

noncomputable def prefSum (k : ℕ) (b : ℕ → Bool) : ℝ := ∑ j ∈ Finset.range k, cTerm (b j) j

theorem summable_cTerm (b : ℕ → Bool) : Summable (fun j => cTerm (b j) j) := by
  refine Summable.of_nonneg_of_le (fun j => by unfold cTerm; positivity)
    (fun j => by
      unfold cTerm; cases b j
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_div]
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) j)
      · simp only [↓reduceIte, pow_succ, one_div, inv_pow]; exact le_of_eq (by ring))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 3 : ℝ))

theorem tsum_two_div_three_pow : ∑' j : ℕ, (2 : ℝ) / (3 : ℝ) ^ (j + 1) = 1 := by
  have heq : (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (j + 1)) =
      fun j => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ j := by ext j; simp [pow_succ]; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

theorem cantorSum_mem_Icc (b : ℕ → Bool) : cantorSum b ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun j => by unfold cTerm; positivity, ?_⟩
  rw [← tsum_two_div_three_pow]
  refine (summable_cTerm b).tsum_le_tsum (fun j => ?_) (summable_cTerm fun _ => true)
  unfold cTerm; cases b j <;> simp; positivity

theorem cantorSum_split (b : ℕ → Bool) (k : ℕ) :
    cantorSum b = prefSum k b + ((1 / 3 : ℝ) ^ k) * cantorSum (fun m => b (k + m)) := by
  unfold cantorSum prefSum
  rw [← (summable_cTerm b).sum_add_tsum_nat_add k]; congr 1
  rw [← tsum_mul_left]; congr 1; ext m
  simp only [cTerm, add_comm k m, pow_add, pow_succ, one_div, inv_pow]; ring

theorem cantorSum_tail_Icc (b : ℕ → Bool) (k : ℕ) :
    cantorSum b ∈ Icc (prefSum k b) (prefSum k b + (1 / 3 : ℝ) ^ k) := by
  obtain ⟨h0, h1⟩ := cantorSum_mem_Icc (fun m => b (k + m))
  have hk : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  rw [cantorSum_split b k]
  exact ⟨by linarith [mul_nonneg hk h0], by nlinarith⟩

theorem cantorSum_mem_block_iff (b pat : ℕ → Bool) (k : ℕ) :
    cantorSum b ∈ Icc (prefSum k pat) (prefSum k pat + (1 / 3 : ℝ) ^ k) ↔
      ∀ j < k, b j = pat j := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne; push Not at hne
    let j := Nat.find hne
    have hjk : j < k := (Nat.find_spec hne).1
    have hneq : b j ≠ pat j := (Nat.find_spec hne).2
    have hprev : prefSum j b = prefSum j pat :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi
        have : b i = pat i := of_not_not (Nat.find_min hne hi |> fun hn e => hn ⟨hi.trans hjk, e⟩)
        rw [this]
    have hb_split : prefSum (j + 1) b = prefSum j b + cTerm (b j) j := Finset.sum_range_succ _ j
    have hp_split : prefSum (j + 1) pat = prefSum j pat + cTerm (pat j) j := Finset.sum_range_succ _ j
    have hp_bounds : prefSum (j + 1) pat ≤ prefSum k pat ∧
        prefSum k pat + (1 / 3 : ℝ) ^ k ≤ prefSum (j + 1) pat + (1 / 3 : ℝ) ^ (j + 1) := by
      have h1 := cantorSum_tail_Icc pat k
      have h2 := cantorSum_tail_Icc pat (j + 1)
      have hzero : prefSum k (fun i => if i < k then pat i else false) = prefSum k pat :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
      let pmin : ℕ → Bool := fun i => if i < k then pat i else false
      let pmax : ℕ → Bool := fun i => if i < k then pat i else true
      have hmin_eq : cantorSum pmin = prefSum k pat := by
        rw [cantorSum_split pmin k]
        have h0 : cantorSum (fun m => pmin (k + m)) = 0 := by
          simp [cantorSum, pmin, cTerm]
        have hp : prefSum k pmin = prefSum k pat :=
          Finset.sum_congr rfl fun i hi => by simp [pmin, Finset.mem_range.mp hi]
        rw [h0, hp]; ring
      have hmax_eq : cantorSum pmax = prefSum k pat + (1 / 3 : ℝ) ^ k := by
        rw [cantorSum_split pmax k]
        have h1' : cantorSum (fun m => pmax (k + m)) = 1 := by
          simpa [cantorSum, pmax, cTerm] using tsum_two_div_three_pow
        have hp : prefSum k pmax = prefSum k pat :=
          Finset.sum_congr rfl fun i hi => by simp [pmax, Finset.mem_range.mp hi]
        rw [h1', hp]; ring
      have hp1 : prefSum (j + 1) pmin = prefSum (j + 1) pat :=
        Finset.sum_congr rfl fun i hi => by
          have : i < k := (Finset.mem_range.mp hi).trans_le hjk; simp [pmin, this]
      have hp2 : prefSum (j + 1) pmax = prefSum (j + 1) pat :=
        Finset.sum_congr rfl fun i hi => by
          have : i < k := (Finset.mem_range.mp hi).trans_le hjk; simp [pmax, this]
      exact ⟨by linarith [(cantorSum_tail_Icc pmin (j + 1)).1, hmin_eq, hp1],
             by linarith [(cantorSum_tail_Icc pmax (j + 1)).2, hmax_eq, hp2]⟩
    have hb_tail := cantorSum_tail_Icc b (j + 1)
    have hpow : (0 : ℝ) < (1 / 3 : ℝ) ^ (j + 1) := by positivity
    have hc0 : cTerm false j = 0 := by simp [cTerm]
    have hc1 : cTerm true j = 2 * (1 / 3 : ℝ) ^ (j + 1) := by simp [cTerm, inv_pow, div_eq_mul_inv]
    cases hbj : b j <;> cases hpj : pat j
    · exact hneq (hbj.trans hpj.symm)
    · rw [hbj, hc0] at hb_split; rw [hpj, hc1] at hp_split
      linarith [h.1, hb_tail.2, hp_bounds.1]
    · rw [hbj, hc1] at hb_split; rw [hpj, hc0] at hp_split
      linarith [h.2, hb_tail.1, hp_bounds.2]
    · exact hneq (hbj.trans hpj.symm)
  · have : prefSum k b = prefSum k pat :=
      Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
    rw [← this]; exact cantorSum_tail_Icc b k

theorem cantorSum_not_mem_gap (b pat : ℕ → Bool) (q : ℕ) :
    cantorSum b ∉ Ioo (prefSum q pat + (1 / 3 : ℝ) ^ (q + 1))
      (prefSum q pat + 2 * (1 / 3 : ℝ) ^ (q + 1)) := by
  rintro ⟨hl, hr⟩
  have hsub : cantorSum b ∈ Icc (prefSum q pat) (prefSum q pat + (1 / 3 : ℝ) ^ q) := by
    have hq : (1 / 3 : ℝ) ^ (q + 1) = (1 / 3) * (1 / 3 : ℝ) ^ q := pow_succ' _ _
    have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ q := by positivity
    exact ⟨by linarith, by linarith⟩
  have hpre : prefSum q b = prefSum q pat :=
    Finset.sum_congr rfl fun j hj => by
      rw [(cantorSum_mem_block_iff b pat q).mp hsub j (Finset.mem_range.mp hj)]
  have hbt := cantorSum_tail_Icc b (q + 1)
  rw [prefSum, Finset.sum_range_succ, ← prefSum, hpre] at hbt
  cases hbq : b q
  · rw [hbq] at hbt; simp only [cTerm, Bool.false_eq_true, ↓reduceIte, zero_div, add_zero] at hbt
    linarith [hbt.2]
  · have hc1 : cTerm true q = 2 * (1 / 3 : ℝ) ^ (q + 1) := by
      simp [cTerm, inv_pow, div_eq_mul_inv]
    rw [hbq, hc1] at hbt; linarith [hbt.1]

theorem prefSum_int_mul (b : ℕ → Bool) (q : ℕ) :
    ∃ z : ℤ, prefSum q b = (z : ℝ) * (1 / 3 : ℝ) ^ q := by
  induction q with
  | zero => exact ⟨0, by simp [prefSum]⟩
  | succ q ih =>
    rcases ih with ⟨z, hz⟩
    refine ⟨3 * z + if b q then 2 else 0, ?_⟩
    rw [prefSum, Finset.sum_range_succ, ← prefSum, hz]
    unfold cTerm; split_ifs <;> (push_cast; simp [pow_succ, one_div, inv_pow]; ring)

theorem cantorSum_reflect (b : ℕ → Bool) : cantorSum (fun j => !b j) = 1 - cantorSum b := by
  rw [eq_sub_iff_add_eq, ← tsum_two_div_three_pow]
  rw [cantorSum, cantorSum, ← (summable_cTerm _).tsum_add (summable_cTerm b)]
  congr 1; ext j; unfold cTerm; cases b j <;> simp

section CantorLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ} {digit : ℕ → Ω → Bool}

theorem fair_digit_meas (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2)
    (hd : ∀ j, Measurable (digit j)) (j : ℕ) (v : Bool) :
    P {ω | digit j ω = v} = 1 / 2 := by
  cases v
  · have hcompl : {ω | digit j ω = false} = {ω | digit j ω = true}ᶜ := by
      ext ω; cases digit j ω <;> simp
    have hms : MeasurableSet {ω | digit j ω = true} := hd j (MeasurableSingletonClass.measurableSet_singleton true)
    rw [hcompl, prob_compl_eq_one_sub hms, hfair j]
    exact ENNReal.sub_eq_of_eq_add (by norm_num) (by rw [ENNReal.add_halves])
  · exact hfair j

theorem finset_cyl_meas (hd : ∀ j, Measurable (digit j)) (hind : iIndepFun digit P)
    (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2)
    (S : Finset ℕ) (pat : ℕ → Bool) :
    P {ω | ∀ j ∈ S, digit j ω = pat j} = (1 / 2 : ℝ≥0∞) ^ S.card := by
  have heq : {ω | ∀ j ∈ S, digit j ω = pat j} = ⋂ j ∈ S, digit j ⁻¹' {pat j} := by
    ext ω; simp
  rw [heq, hind.meas_biInter (fun j _ => ⟨{pat j}, measurableSet_singleton _, rfl⟩)]
  have hf : ∀ j, P (digit j ⁻¹' {pat j}) = 1 / 2 := fun j => fair_digit_meas hfair hd j (pat j)
  simp_rw [hf, Finset.prod_const]

theorem cantor_block_meas (hW : Measurable W) (hd : ∀ j, Measurable (digit j))
    (hind : iIndepFun digit P) (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2)
    (hWae : ∀ᵐ ω ∂P, W ω = cantorSum (fun j => digit j ω)) (pat : ℕ → Bool) (k : ℕ) :
    ((Measure.map W P) (Icc (prefSum k pat) (prefSum k pat + (1 / 3 : ℝ) ^ k))).toReal =
      (1 / 2 : ℝ) ^ k := by
  rw [Measure.map_apply hW isClosed_Icc.measurableSet]
  have hae : (W ⁻¹' Icc (prefSum k pat) (prefSum k pat + (1 / 3 : ℝ) ^ k) : Set Ω) =ᵐ[P]
      {ω | ∀ j ∈ Finset.range k, digit j ω = pat j} :=
    hWae.mono fun ω hω => propext <| by
      change W ω ∈ Icc _ _ ↔ ∀ j ∈ Finset.range k, digit j ω = pat j
      rw [hω, cantorSum_mem_block_iff]
      simp only [Finset.mem_range]
  rw [measure_congr hae, finset_cyl_meas hd hind hfair (Finset.range k) pat, Finset.card_range]
  simp [ENNReal.toReal_pow]

omit [IsProbabilityMeasure P] in
theorem cantor_gap_meas (hW : Measurable W)
    (hWae : ∀ᵐ ω ∂P, W ω = cantorSum (fun j => digit j ω)) (pat : ℕ → Bool) (q : ℕ) :
    (Measure.map W P) (Ioo (prefSum q pat + (1 / 3 : ℝ) ^ (q + 1))
      (prefSum q pat + 2 * (1 / 3 : ℝ) ^ (q + 1))) = 0 := by
  rw [Measure.map_apply hW isOpen_Ioo.measurableSet]
  have h0 : P {ω | ¬ W ω = cantorSum (fun j => digit j ω)} = 0 := ae_iff.mp hWae
  have hsub : W ⁻¹' Ioo (prefSum q pat + (1 / 3 : ℝ) ^ (q + 1))
      (prefSum q pat + 2 * (1 / 3 : ℝ) ^ (q + 1)) ⊆
      {ω | ¬ W ω = cantorSum (fun j => digit j ω)} := fun ω hω heq =>
    cantorSum_not_mem_gap (fun j => digit j ω) pat q (by simpa only [mem_preimage, heq] using hω)
  exact measure_mono_null hsub h0

omit [IsProbabilityMeasure P] in
theorem cantor_supp (hW : Measurable W)
    (hWae : ∀ᵐ ω ∂P, W ω = cantorSum (fun j => digit j ω)) :
    (Measure.map W P) (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [Measure.map_apply hW isClosed_Icc.measurableSet.compl]
  have h0 : P {ω | ¬ W ω = cantorSum (fun j => digit j ω)} = 0 := ae_iff.mp hWae
  have hsub : W ⁻¹' (Icc (0 : ℝ) 1)ᶜ ⊆ {ω | ¬ W ω = cantorSum (fun j => digit j ω)} :=
    fun ω hω heq => by
      change W ω ∉ Icc (0 : ℝ) 1 at hω; rw [heq] at hω; exact hω (cantorSum_mem_Icc _)
  exact measure_mono_null hsub h0

theorem cantor_singleton_zero (hW : Measurable W) (hd : ∀ j, Measurable (digit j))
    (hind : iIndepFun digit P) (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2)
    (hWae : ∀ᵐ ω ∂P, W ω = cantorSum (fun j => digit j ω)) (x : ℝ) :
    (Measure.map W P) {x} = 0 := by
  rw [Measure.map_apply hW (measurableSet_singleton x)]
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) fun k => ?_)
    bot_le
  by_cases hex : ∃ b : ℕ → Bool, cantorSum b = x
  · rcases hex with ⟨b0, rfl⟩
    have hsub : W ⁻¹' {cantorSum b0} ⊆
        {ω | W ω ≠ cantorSum (fun j => digit j ω)} ∪
          {ω | ∀ j ∈ Finset.range k, digit j ω = b0 j} := by
      intro ω hω
      by_cases he : W ω = cantorSum (fun j => digit j ω)
      · refine Or.inr fun j hj => ?_
        have hmem : cantorSum (fun i => digit i ω) ∈
            Icc (prefSum k b0) (prefSum k b0 + (1 / 3 : ℝ) ^ k) := by
          rw [← he, show W ω = cantorSum b0 from hω]; exact cantorSum_tail_Icc b0 k
        exact (cantorSum_mem_block_iff _ b0 k).mp hmem j (Finset.mem_range.mp hj)
      · exact Or.inl he
    have h0 : P {ω | W ω ≠ cantorSum (fun j => digit j ω)} = 0 := by rwa [ae_iff] at hWae
    calc P (W ⁻¹' {cantorSum b0})
        ≤ P {ω | W ω ≠ cantorSum (fun j => digit j ω)} +
            P {ω | ∀ j ∈ Finset.range k, digit j ω = b0 j} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = (1 / 2 : ℝ≥0∞) ^ k := by
          rw [h0, zero_add, finset_cyl_meas hd hind hfair, Finset.card_range]
  · have hsub : W ⁻¹' {x} ⊆ {ω | W ω ≠ cantorSum (fun j => digit j ω)} :=
      fun ω hω he => hex ⟨_, he.symm.trans hω⟩
    have h0 : P {ω | W ω ≠ cantorSum (fun j => digit j ω)} = 0 := by rwa [ae_iff] at hWae
    exact ((measure_mono hsub).trans_eq h0).trans bot_le

theorem cantor_dyadic_Ioo_le (hW : Measurable W) (hd : ∀ j, Measurable (digit j))
    (hind : iIndepFun digit P) (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2)
    (hWae : ∀ᵐ ω ∂P, W ω = cantorSum (fun j => digit j ω)) (q : ℕ) (z : ℤ) :
    ((Measure.map W P) (Ioo ((z : ℝ) * (1 / 3 : ℝ) ^ q) (((z + 1 : ℤ) : ℝ) * (1 / 3 : ℝ) ^ q))).toReal ≤
      (1 / 2 : ℝ) ^ q := by
  set h : ℝ := (1 / 3 : ℝ) ^ q
  have hh : 0 < h := by positivity
  by_cases hex : ∃ b : ℕ → Bool, cantorSum b ∈ Ioo ((z : ℝ) * h) (((z + 1 : ℤ) : ℝ) * h)
  · rcases hex with ⟨b0, hb0⟩
    obtain ⟨z0, hz0⟩ := prefSum_int_mul b0 q
    have hbt := cantorSum_tail_Icc b0 q
    rw [hz0] at hbt
    have hzz : z0 = z := by
      have h1 : (z0 : ℝ) < (z + 1 : ℤ) :=
        lt_of_mul_lt_mul_right (hbt.1.trans_lt hb0.2) hh.le
      have h2 : (z : ℝ) < ((z0 + 1 : ℤ) : ℝ) := by
        refine lt_of_mul_lt_mul_right (hb0.1.trans_le ?_) hh.le
        push_cast; linarith [hbt.2]
      have i1 : z0 < z + 1 := by exact_mod_cast h1
      have i2 : z < z0 + 1 := by exact_mod_cast h2
      omega
    subst hzz
    have hsub : Ioo ((z0 : ℝ) * h) (((z0 + 1 : ℤ) : ℝ) * h) ⊆
        Icc (prefSum q b0) (prefSum q b0 + h) := by
      rw [hz0]; push_cast; intro w ⟨l, r⟩; exact ⟨l.le, by linarith⟩
    rw [← cantor_block_meas hW hd hind hfair hWae b0 q]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  · have h0 : (Measure.map W P) (Ioo ((z : ℝ) * h) (((z + 1 : ℤ) : ℝ) * h)) = 0 := by
      rw [Measure.map_apply hW isOpen_Ioo.measurableSet]
      have h0' : P {ω | ¬ W ω = cantorSum (fun j => digit j ω)} = 0 := ae_iff.mp hWae
      have hsub : W ⁻¹' Ioo ((z : ℝ) * h) (((z + 1 : ℤ) : ℝ) * h) ⊆
          {ω | ¬ W ω = cantorSum (fun j => digit j ω)} := fun ω hω he =>
        hex ⟨_, by simpa only [mem_preimage, he] using hω⟩
      exact measure_mono_null hsub h0'
    rw [h0]; simp only [ENNReal.toReal_zero]; exact pow_nonneg (by norm_num) q

theorem cantor_shell_meas_le (hW : Measurable W) (hd : ∀ j, Measurable (digit j))
    (hind : iIndepFun digit P) (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2)
    (hWae : ∀ᵐ ω ∂P, W ω = cantorSum (fun j => digit j ω)) (k m : ℕ) (x : ℝ) :
    ((Measure.map W P) (Ioc (x - (3 : ℝ) ^ m * (1 / 3 : ℝ) ^ k) x)).toReal ≤
      (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ k := by
  set μ := Measure.map W P
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hW.aemeasurable
  by_cases hkm : k ≤ m
  · have h1 : (μ (Ioc (x - (3 : ℝ) ^ m * (1 / 3 : ℝ) ^ k) x)).toReal ≤ 1 := by
      calc (μ _).toReal ≤ (μ univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
        _ = 1 := by simp
    refine h1.trans ?_
    have h1eq : (1 : ℝ) = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := h1eq
      _ ≤ (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
  · have hmk : m < k := lt_of_not_ge hkm
    set q : ℕ := k - m
    set h : ℝ := (1 / 3 : ℝ) ^ q
    have hh : 0 < h := by positivity
    have hlen : (3 : ℝ) ^ m * (1 / 3 : ℝ) ^ k = h := by
      have hk : k = m + q := by omega
      rw [hk, pow_add, ← mul_assoc, ← mul_pow]; norm_num; rfl
    rw [hlen]
    let z : ℤ := ⌊x / h⌋
    have hz1 : (z : ℝ) * h ≤ x := (le_div_iff₀ hh).mp (Int.floor_le (x / h))
    have hz2 : x < ((z + 1 : ℤ) : ℝ) * h := by
      push_cast; exact (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))
    have hsub : Ioc (x - h) x ⊆
        Ioo (((z - 1 : ℤ) : ℝ) * h) ((z : ℝ) * h) ∪ ({(z : ℝ) * h} ∪
          Ioo ((z : ℝ) * h) (((z + 1 : ℤ) : ℝ) * h)) := by
      intro w ⟨hw1, hw2⟩
      rcases lt_trichotomy w ((z : ℝ) * h) with hl | he | hr
      · exact Or.inl ⟨by push_cast; linarith, hl⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨hr, hw2.trans_lt hz2⟩)
    have hsing : μ {(z : ℝ) * h} = 0 := cantor_singleton_zero hW hd hind hfair hWae _
    have hmu : (μ (Ioc (x - h) x)).toReal ≤
        (μ (Ioo (((z - 1 : ℤ) : ℝ) * h) ((z : ℝ) * h))).toReal +
        (μ (Ioo ((z : ℝ) * h) (((z + 1 : ℤ) : ℝ) * h))).toReal := by
      have hle : μ (Ioc (x - h) x) ≤
          μ (Ioo (((z - 1 : ℤ) : ℝ) * h) ((z : ℝ) * h)) +
          μ (Ioo ((z : ℝ) * h) (((z + 1 : ℤ) : ℝ) * h)) := by
        calc μ (Ioc (x - h) x)
            ≤ μ _ + μ _ := (measure_mono hsub).trans (measure_union_le _ _)
          _ ≤ μ _ + (μ {(z : ℝ) * h} + μ _) := add_le_add_right (measure_union_le _ _) _
          _ = _ := by rw [hsing, zero_add]
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    have hb1 := cantor_dyadic_Ioo_le hW hd hind hfair hWae q (z - 1)
    have hb2 := cantor_dyadic_Ioo_le hW hd hind hfair hWae q z
    simp only [sub_add_cancel] at hb1
    have hpow : 2 * (1 / 2 : ℝ) ^ q = (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ k := by
      have hk : k = m + q := by omega
      have h1 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      rw [hk, pow_succ, pow_add]
      calc 2 * (1 / 2 : ℝ) ^ q = 2 * 1 * (1 / 2 : ℝ) ^ q := by ring
        _ = 2 * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ q := by rw [h1]
        _ = (2 : ℝ) ^ m * 2 * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ q) := by ring
    linarith

theorem cantor_reflect_law (hW : Measurable W) (hd : ∀ j, Measurable (digit j))
    (hind : iIndepFun digit P) (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2)
    (hWae : ∀ᵐ ω ∂P, W ω = cantorSum (fun j => digit j ω)) :
    Measure.map (fun w : ℝ => 1 - w) (Measure.map W P) = Measure.map W P := by
  let Φ : Ω → ℕ → Bool := fun ω j => digit j ω
  let d' : ℕ → Ω → Bool := fun j ω => !digit j ω
  let Φ' : Ω → ℕ → Bool := fun ω j => d' j ω
  have hmnot : Measurable (not : Bool → Bool) := measurable_of_countable not
  have hd' : ∀ j, Measurable (d' j) := fun j => hmnot.comp (hd j)
  have hΦ : Measurable Φ := measurable_pi_lambda _ hd
  have hΦ' : Measurable Φ' := measurable_pi_lambda _ hd'
  have hind' : iIndepFun d' P := hind.comp (fun _ => not) (fun _ => hmnot)
  have hfair' : ∀ j, P {ω | d' j ω = true} = 1 / 2 := fun j => by
    have : {ω | d' j ω = true} = {ω | digit j ω = false} := by ext ω; cases digit j ω <;> simp [d']
    rw [this]; exact fair_digit_meas hfair hd j false
  have hmap_eq : Measure.map Φ' P = Measure.map Φ P := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hd).mp hind,
        (iIndepFun_iff_map_fun_eq_infinitePi_map hd').mp hind']
    congr 1; ext j s _
    have hd_eq : ∀ b : Bool, Measure.map (d' j) P {b} =
        Measure.map (digit j) P {b} := fun b => by
      rw [Measure.map_apply (hd' j) (measurableSet_singleton b),
          Measure.map_apply (hd j) (measurableSet_singleton b)]
      exact (fair_digit_meas hfair' hd' j b).trans (fair_digit_meas hfair hd j b).symm
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s
    · have hs_eq : s = {true} ∪ {false} := by ext b; cases b <;> simp [h1, h2]
      rw [hs_eq, measure_union hdisj (measurableSet_singleton false),
        measure_union hdisj (measurableSet_singleton false), hd_eq, hd_eq]
    · have hs_eq : s = {true} := by ext b; cases b <;> simp [h1, h2]
      rw [hs_eq, hd_eq]
    · have hs_eq : s = {false} := by ext b; cases b <;> simp [h1, h2]
      rw [hs_eq, hd_eq]
    · have hs_eq : s = ∅ := by ext b; cases b <;> simp [h1, h2]
      rw [hs_eq, measure_empty, measure_empty]
  have hcs_meas : Measurable cantorSum :=
    measurable_of_tendsto_metrizable
      (fun N => Finset.measurable_sum (Finset.range N) fun j _ => by
        have hmj : MeasurableSet ((fun b : ℕ → Bool => b j) ⁻¹' ({true} : Set Bool)) :=
          measurable_pi_apply j (measurableSet_singleton true)
        have hnum : Measurable (fun b : ℕ → Bool => if b j = true then (2 : ℝ) else 0) :=
          Measurable.ite hmj measurable_const measurable_const
        exact hnum.div_const ((3 : ℝ) ^ (j + 1)))
      (tendsto_pi_nhds.mpr fun b => (summable_cTerm b).hasSum.tendsto_sum_nat)
  rw [Measure.map_map (by fun_prop) hW]
  have h1 : Measure.map (cantorSum ∘ Φ) P = Measure.map W P :=
    Measure.map_congr (hWae.mono fun ω h => h.symm)
  have h2 : Measure.map (cantorSum ∘ Φ') P = Measure.map ((fun w : ℝ => 1 - w) ∘ W) P :=
    Measure.map_congr (hWae.mono fun ω h => by
      change cantorSum (fun j => !digit j ω) = 1 - W ω
      rw [cantorSum_reflect, h])
  rw [← h2, ← Measure.map_map hcs_meas hΦ', hmap_eq, Measure.map_map hcs_meas hΦ, h1]

/-! ### 3. Asymptotic upper bound on `gMean` at left-isolated Cantor scales -/

theorem shell_exp_ineq (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℝ) ^ (n + 2) *
      (4 * (3 : ℝ) ^ n * Real.exp (-((1 / 2 : ℝ) * (3 : ℝ) ^ n) ^ 2 / 2)) ≤
      16 * (2 / 3 : ℝ) ^ n := by
  set u0 : ℝ := (1 / 2 : ℝ) * (3 : ℝ) ^ n
  have hexp_ge : ((3 : ℝ) ^ n) ^ 2 ≤ Real.exp (u0 ^ 2 / 2) := by
    have h27 : (27 : ℝ) ≤ (3 : ℝ) ^ n := by
      calc (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
        _ ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h1 : 1 + (3 : ℝ) ^ n ≤ Real.exp ((3 : ℝ) ^ n) := by
      linarith [Real.add_one_le_exp ((3 : ℝ) ^ n)]
    have h2 : ((3 : ℝ) ^ n) ^ 2 ≤ Real.exp (2 * (3 : ℝ) ^ n) := by
      rw [show 2 * (3 : ℝ) ^ n = (3 : ℝ) ^ n + (3 : ℝ) ^ n by ring, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp ((3 : ℝ) ^ n) - (1 + (3 : ℝ) ^ n)),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]
    exact h2.trans (Real.exp_le_exp.mpr (by
      have hu0 : u0 ^ 2 / 2 = (1 / 8 : ℝ) * ((3 : ℝ) ^ n) ^ 2 := by dsimp [u0]; ring
      nlinarith))
  rw [show -u0 ^ 2 / 2 = -(u0 ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
    mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
  have hpow2 : (2 : ℝ) ^ (n + 2) * (4 * (3 : ℝ) ^ n) =
      16 * (2 / 3 : ℝ) ^ n * ((3 : ℝ) ^ n) ^ 2 := by
    have h23 : (2 / 3 : ℝ) ^ n * (3 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ (n + 2) * (4 * (3 : ℝ) ^ n)
        = 16 * ((2 : ℝ) ^ n * (3 : ℝ) ^ n) := by rw [pow_succ, pow_succ]; ring
      _ = 16 * (((2 / 3 : ℝ) ^ n * (3 : ℝ) ^ n) * (3 : ℝ) ^ n) := by rw [h23]
      _ = 16 * (2 / 3 : ℝ) ^ n * ((3 : ℝ) ^ n) ^ 2 := by ring
  rw [hpow2]
  exact mul_le_mul_of_nonneg_left hexp_ge
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) n))

theorem gMean_le_sub_of_left_gap (hW : Measurable W) (hd : ∀ j, Measurable (digit j))
    (hind : iIndepFun digit P) (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2)
    (hWae : ∀ᵐ ω ∂P, W ω = cantorSum (fun j => digit j ω)) (v : ℝ) :
    ∃ (R : ℕ) (δ : ℝ), 0 < R ∧ 0 < δ ∧
      ∀ (k : ℕ), R + 1 ≤ k →
      ∀ (b : ℕ → Bool), b (k - R - 1) = true → (∀ j, k - R ≤ j → j < k + R → b j = false) →
        gMean (Measure.map W P) ((1 / 3 : ℝ) ^ k)
          (cantorSum b + (1 / 3 : ℝ) ^ k * v) ≤ v - δ := by
  set μ := Measure.map W P
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hW.aemeasurable
  let cv : ℝ := Real.exp (-(|v| + 2) ^ 2 / 2)
  have hcv : 0 < cv := Real.exp_pos _
  let δ : ℝ := min (1 / 12) (cv / 16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ12 : δ ≤ 1 / 12 := min_le_left _ _
  have hδcv : δ ≤ cv / 16 := min_le_right _ _
  -- Pick R large enough for all three finite threshold inequalities
  have ht1 : Tendsto (fun R : ℕ => (1 / 3 : ℝ) ^ R) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht2 : Tendsto (fun R : ℕ => (96 : ℝ) * (2 / 3 : ℝ) ^ R) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)).const_mul 96
  have ht3 : Tendsto (fun R : ℕ => (3 : ℝ) ^ R) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev : ∀ᶠ R : ℕ in atTop, 3 ≤ R ∧ (1 / 3 : ℝ) ^ R ≤ δ ∧
      (96 : ℝ) * (2 / 3 : ℝ) ^ R ≤ δ ∧ 2 * (|v| + 2) ≤ (3 : ℝ) ^ R :=
    (eventually_ge_atTop 3).and <|
      (ht1.eventually (ge_mem_nhds hδ)).and <|
        (ht2.eventually (ge_mem_nhds hδ)).and (ht3.eventually (eventually_ge_atTop _))
  obtain ⟨R, hR2, hRδ, hRtail, hRv⟩ := hev.exists
  refine ⟨R, δ, by omega, hδ, fun k hk b hb_hi hb_lo => ?_⟩
  set ε : ℝ := (1 / 3 : ℝ) ^ k
  have hε : 0 < ε := by positivity
  set y : ℝ := cantorSum b + ε * v
  -- Suffices to show ∫ ((y - w)/ε - (v - δ)) * gKer ε (y - w) dμ ≤ 0
  let ψ : ℝ → ℝ := fun w => ((y - w) / ε - (v - δ)) * gKer ε (y - w)
  have hψ_int : Integrable ψ μ := by
    have : ψ = fun w => ((y - w) / ε) * gKer ε (y - w) - (v - δ) * gKer ε (y - w) := by
      ext w; dsimp [ψ]; ring
    rw [this]; exact (integrable_gNum μ ε y).sub ((integrable_gKer μ ε y).const_mul _)
  suffices hsum_le : ∫ w, ψ w ∂μ ≤ 0 by
    have heq : ∫ w, ψ w ∂μ = gNum μ ε y - (v - δ) * gDen μ ε y := by
      have : ψ = fun w => ((y - w) / ε) * gKer ε (y - w) - (v - δ) * gKer ε (y - w) := by
        ext w; dsimp [ψ]; ring
      rw [this, integral_sub (integrable_gNum μ ε y) ((integrable_gKer μ ε y).const_mul _),
        integral_const_mul, gNum, gDen]
    rw [gMean, div_le_iff₀ (gDen_pos μ ε y)]; linarith
  -- Identify `a = prefSum k b = prefSum (k - R) b = prefSum q b + 2 * (1/3)^(q+1)` with `q = k - R - 1`
  set q : ℕ := k - R - 1
  have hq1 : q + 1 = k - R := by omega
  set a : ℝ := prefSum k b
  have ha_kR : a = prefSum (k - R) b := by
    dsimp [a, prefSum]
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnj => ?_
    rw [Finset.mem_range] at hj hnj
    rw [hb_lo j (by omega) (by omega)]; simp [cTerm]
  have ha_gap : a = prefSum q b + 2 * (1 / 3 : ℝ) ^ (q + 1) := by
    rw [ha_kR, ← hq1, prefSum, Finset.sum_range_succ, ← prefSum, hb_hi]
    simp [cTerm, inv_pow, div_eq_mul_inv]
  have h3Rε : (3 : ℝ) ^ R * ε = (1 / 3 : ℝ) ^ (q + 1) := by
    have hk' : k = R + (q + 1) := by omega
    rw [show ε = (1 / 3 : ℝ) ^ k from rfl, hk', pow_add, ← mul_assoc, ← mul_pow]; norm_num
  -- Bounds on `W = cantorSum b ∈ [a, a + (1/3)^R * ε]` and `(y - a)/ε ∈ [v, v + (1/3)^R]`
  have hWb : cantorSum b ∈ Icc a (a + (1 / 3 : ℝ) ^ R * ε) := by
    have ht := cantorSum_tail_Icc b (k + R)
    have hpkR : prefSum (k + R) b = a := by
      dsimp [a, prefSum]
      symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnj => ?_
      rw [Finset.mem_range] at hj hnj
      rw [hb_lo j (by omega) hj]; simp [cTerm]
    rw [hpkR, pow_add] at ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hya_lo : v ≤ (y - a) / ε := by
    rw [le_div_iff₀ hε]; dsimp [y]; linarith [hWb.1]
  have hya_hi : (y - a) / ε ≤ v + (1 / 3 : ℝ) ^ R := by
    rw [div_le_iff₀ hε]; dsimp [y]; linarith [hWb.2]
  have hshift : ∀ w : ℝ, (y - w) / ε = (y - a) / ε - (w - a) / ε := fun w => by ring
  -- Split ℝ into `Iic (a - 3^R * ε)`, `Ioo (a - 3^R * ε) a`, `Icc a (a + ε)`, `Ioi (a + ε)`
  have hsplit1 : ∫ w, ψ w ∂μ =
      (∫ w in Iic a, ψ w ∂μ) + (∫ w in Ioi a, ψ w ∂μ) := by
    have hd0 : Disjoint (Iic a) (Ioi a) := Iic_disjoint_Ioi le_rfl
    have hun := setIntegral_union hd0 measurableSet_Ioi
      (hψ_int.integrableOn (s := Iic a)) (hψ_int.integrableOn (s := Ioi a))
    rw [Iic_union_Ioi, setIntegral_univ] at hun
    exact hun
  -- (A) Gap `(a - 3^R * ε, a)` has μ-measure 0, plus singleton `{a}` has μ-measure 0!
  have hgap0 : μ (Ioc (a - (3 : ℝ) ^ R * ε) a) = 0 := by
    have hlt_a : a - (3 : ℝ) ^ R * ε < a := by linarith [show (0 : ℝ) < (3 : ℝ) ^ R * ε by positivity]
    have : Ioc (a - (3 : ℝ) ^ R * ε) a = Ioo (a - (3 : ℝ) ^ R * ε) a ∪ {a} := by
      ext w; simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      exact ⟨fun ⟨l, r⟩ => (eq_or_lt_of_le r).elim (Or.inr ·) (fun h => Or.inl ⟨l, h⟩),
        by rintro (⟨l, r⟩ | rfl); exact ⟨l, r.le⟩; exact ⟨hlt_a, le_rfl⟩⟩
    rw [this, measure_union_null_iff]
    refine ⟨?_, cantor_singleton_zero hW hd hind hfair hWae a⟩
    have he1 : a - (3 : ℝ) ^ R * ε = prefSum q b + (1 / 3 : ℝ) ^ (q + 1) := by linarith
    have he2 : a = prefSum q b + 2 * (1 / 3 : ℝ) ^ (q + 1) := ha_gap
    rw [he1, he2]; exact cantor_gap_meas hW hWae b q
  -- (B) Far left `Iic (a - 3^R * ε)`: decompose into shells `S m = Ioc (a - 3^(R+m+1)*ε) (a - 3^(R+m)*ε)`
  have hleft : ∫ w in Iic a, ψ w ∂μ ≤ δ * (1 / 2 : ℝ) ^ k := by
    have hsplitL : ∫ w in Iic a, ψ w ∂μ = ∫ w in Iic (a - (3 : ℝ) ^ R * ε), ψ w ∂μ := by
      have hu : Iic (a - (3 : ℝ) ^ R * ε) ∪ Ioc (a - (3 : ℝ) ^ R * ε) a = Iic a :=
        Iic_union_Ioc_eq_Iic (by linarith [show (0 : ℝ) < (3 : ℝ) ^ R * ε by positivity])
      have hdL : Disjoint (Iic (a - (3 : ℝ) ^ R * ε)) (Ioc (a - (3 : ℝ) ^ R * ε) a) :=
        disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1 h2.1
      rw [← hu, setIntegral_union hdL measurableSet_Ioc hψ_int.integrableOn hψ_int.integrableOn,
        setIntegral_measure_zero _ hgap0, add_zero]
    rw [hsplitL]
    let S : ℕ → Set ℝ := fun m => Ioc (a - (3 : ℝ) ^ (R + m + 1) * ε) (a - (3 : ℝ) ^ (R + m) * ε)
    have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij => by
      have hmono : ∀ n1 n2 : ℕ, n1 < n2 → Disjoint (S n1) (S n2) := fun n1 n2 hlt => by
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have hle : (3 : ℝ) ^ (R + n1 + 1) ≤ (3 : ℝ) ^ (R + n2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have : (3 : ℝ) ^ (R + n1 + 1) * ε ≤ (3 : ℝ) ^ (R + n2) * ε :=
          mul_le_mul_of_nonneg_right hle hε.le
        linarith [hw1.1, hw2.2]
      exact (lt_or_gt_of_ne hij).elim (hmono i j) fun h => (hmono j i h).symm
    have hS_union : (⋃ m : ℕ, S m) = Iic (a - (3 : ℝ) ^ R * ε) := by
      ext w; simp only [mem_iUnion, mem_Ioc, mem_Iic, S]
      refine ⟨fun ⟨m, _, hr⟩ => ?_, fun hw => ?_⟩
      · have : (3 : ℝ) ^ R * ε ≤ (3 : ℝ) ^ (R + m) * ε :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hε.le
        linarith
      · have hex : ∃ m : ℕ, a - w < (3 : ℝ) ^ (R + m + 1) * ε := by
          obtain ⟨M, hM⟩ := ((ht3.eventually (eventually_gt_atTop ((a - w) / ε))).and
            (eventually_ge_atTop (R + 1))).exists
          refine ⟨M - R - 1, ?_⟩
          rw [show R + (M - R - 1) + 1 = M by omega]
          exact (div_lt_iff₀ hε).mp hM.1
        refine ⟨Nat.find hex, by linarith [Nat.find_spec hex], ?_⟩
        by_cases hm0 : Nat.find hex = 0
        · rw [hm0]; simpa using hw
        · have hprev := not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos))
          rw [show R + (Nat.find hex - 1) + 1 = R + Nat.find hex by omega] at hprev; linarith
    have hS_bound : ∀ m : ℕ, ∫ w in S m, ψ w ∂μ ≤
        (16 * (2 / 3 : ℝ) ^ (R + m)) * (1 / 2 : ℝ) ^ k := fun m => by
      have hm3 : 3 ≤ R + m := by omega
      have h3Rm : 2 * (|v| + 2) ≤ (3 : ℝ) ^ (R + m) :=
        hRv.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      let B_m : ℝ := 4 * (3 : ℝ) ^ (R + m) *
        Real.exp (-((1 / 2 : ℝ) * (3 : ℝ) ^ (R + m)) ^ 2 / 2)
      have hpt : ∀ w ∈ S m, ψ w ≤ B_m := fun w ⟨hw1, hw2⟩ => by
        set u := (y - w) / ε
        have haw_lo : (3 : ℝ) ^ (R + m) ≤ (a - w) / ε := (le_div_iff₀ hε).mpr (by linarith)
        have haw_hi : (a - w) / ε ≤ 3 * (3 : ℝ) ^ (R + m) := by
          rw [div_le_iff₀ hε]
          have : (3 : ℝ) ^ (R + m + 1) = 3 * (3 : ℝ) ^ (R + m) := pow_succ' _ _
          nlinarith
        have hv1 : -|v| ≤ v := neg_abs_le v
        have hv2 : v ≤ |v| := le_abs_self v
        have hR1 : (1 / 3 : ℝ) ^ R ≤ 1 := by linarith
        have hu_lo : (1 / 2 : ℝ) * (3 : ℝ) ^ (R + m) ≤ u := by
          have : u = (y - a) / ε + (a - w) / ε := by dsimp [u]; ring
          linarith
        have hu_hi : u - (v - δ) ≤ 4 * (3 : ℝ) ^ (R + m) := by
          have : u = (y - a) / ε + (a - w) / ε := by dsimp [u]; ring
          linarith
        have hg_le : gKer ε (y - w) ≤ Real.exp (-((1 / 2 : ℝ) * (3 : ℝ) ^ (R + m)) ^ 2 / 2) := by
          unfold gKer; apply Real.exp_le_exp.mpr
          have : ((1 / 2 : ℝ) * (3 : ℝ) ^ (R + m)) ^ 2 ≤ u ^ 2 :=
            sq_le_sq' (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (R + m)]) hu_lo
          linarith
        by_cases hpos : 0 ≤ u - (v - δ)
        · exact mul_le_mul hu_hi hg_le (gKer_pos _ _).le (by positivity)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (gKer_pos _ _).le).trans
            (by positivity)
      have hmeas_le : (μ (S m)).toReal ≤ (2 : ℝ) ^ (R + m + 2) * (1 / 2 : ℝ) ^ k := by
        have hsub : S m ⊆ Ioc (a - (3 : ℝ) ^ (R + m + 1) * ε) a :=
          fun w ⟨l, r⟩ => ⟨l, r.trans (by linarith [show (0 : ℝ) < (3 : ℝ) ^ (R + m) * ε by positivity])⟩
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
          (cantor_shell_meas_le hW hd hind hfair hWae k (R + m + 1) a)
      have hintC : IntegrableOn (fun _ : ℝ => B_m) (S m) μ := by simp
      calc ∫ w in S m, ψ w ∂μ
          ≤ ∫ _ in S m, B_m ∂μ :=
            setIntegral_mono_on hψ_int.integrableOn hintC measurableSet_Ioc hpt
        _ = (μ (S m)).toReal * B_m := by simp [Measure.real, mul_comm]
        _ ≤ ((2 : ℝ) ^ (R + m + 2) * (1 / 2 : ℝ) ^ k) * B_m :=
            mul_le_mul_of_nonneg_right hmeas_le (by positivity)
        _ = ((2 : ℝ) ^ (R + m + 2) * B_m) * (1 / 2 : ℝ) ^ k := by ring
        _ ≤ (16 * (2 / 3 : ℝ) ^ (R + m)) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (shell_exp_ineq (R + m) hm3) (pow_nonneg (by norm_num) k)
    rw [← hS_union, integral_iUnion (fun _ => measurableSet_Ioc) hS_disj hψ_int.integrableOn]
    have hsum_geom : Summable (fun m : ℕ => (16 * (2 / 3 : ℝ) ^ (R + m)) * (1 / 2 : ℝ) ^ k) := by
      have : (fun m : ℕ => (16 * (2 / 3 : ℝ) ^ (R + m)) * (1 / 2 : ℝ) ^ k) =
          fun m => (16 * (2 / 3 : ℝ) ^ R * (1 / 2 : ℝ) ^ k) * (2 / 3 : ℝ) ^ m := by
        ext m; rw [pow_add]; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_eq : ∑' m : ℕ, (16 * (2 / 3 : ℝ) ^ (R + m)) * (1 / 2 : ℝ) ^ k =
        (48 * (2 / 3 : ℝ) ^ R) * (1 / 2 : ℝ) ^ k := by
      have : (fun m : ℕ => (16 * (2 / 3 : ℝ) ^ (R + m)) * (1 / 2 : ℝ) ^ k) =
          fun m => (16 * (2 / 3 : ℝ) ^ R * (1 / 2 : ℝ) ^ k) * (2 / 3 : ℝ) ^ m := by
        ext m; rw [pow_add]; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hsum_int : Summable (fun m : ℕ => ∫ w in S m, ψ w ∂μ) :=
      (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hS_disj hψ_int.integrableOn).summable
    calc ∑' m : ℕ, ∫ w in S m, ψ w ∂μ
        ≤ ∑' m : ℕ, (16 * (2 / 3 : ℝ) ^ (R + m)) * (1 / 2 : ℝ) ^ k :=
          hsum_int.tsum_le_tsum hS_bound hsum_geom
      _ = (48 * (2 / 3 : ℝ) ^ R) * (1 / 2 : ℝ) ^ k := htsum_eq
      _ ≤ δ * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ R by positivity])
            (by positivity)
  -- (C) Right `Ioi a`: split into `Ioc a (a + ε/3)`, `Ioo (a + ε/3) (a + 2ε/3)` (μ = 0),
  --     `Icc (a + 2ε/3) (a + ε)` (≤ -4δ * (1/2)^k), and `Ioi (a + ε)` (≤ 0)!
  have hright : ∫ w in Ioi a, ψ w ∂μ ≤ (-3 * δ) * (1 / 2 : ℝ) ^ k := by
    let J1 := Ioc a (a + (1 / 3 : ℝ) ^ (k + 1))
    let Jg := Ioo (a + (1 / 3 : ℝ) ^ (k + 1)) (a + 2 * (1 / 3 : ℝ) ^ (k + 1))
    let J2 := Icc (a + 2 * (1 / 3 : ℝ) ^ (k + 1)) (a + ε)
    let J3 := Ioi (a + ε)
    have hε3 : (1 / 3 : ℝ) ^ (k + 1) = ε / 3 := by
      show (1 / 3 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ k / 3; rw [pow_succ]; ring
    have hu1 : Ioi a = (J1 ∪ Jg) ∪ (J2 ∪ J3) := by
      ext w; simp only [J1, Jg, J2, J3, mem_Ioi, mem_union, mem_Ioc, mem_Ioo, mem_Icc, hε3]
      constructor
      · intro hw
        by_cases c1 : w ≤ a + ε / 3; · exact Or.inl (Or.inl ⟨hw, c1⟩)
        by_cases c2 : w < a + 2 * (ε / 3); · exact Or.inl (Or.inr ⟨lt_of_not_ge c1, c2⟩)
        by_cases c3 : w ≤ a + ε; · exact Or.inr (Or.inl ⟨le_of_not_gt c2, c3⟩)
        exact Or.inr (Or.inr (lt_of_not_ge c3))
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | h)) <;> linarith
    have hd1 : Disjoint J1 Jg := disjoint_left.mpr fun w h1 h2 => not_lt_of_ge h1.2 h2.1
    have hd2 : Disjoint J2 J3 := disjoint_left.mpr fun w h1 h2 => not_lt_of_ge h1.2 h2
    have hd12 : Disjoint (J1 ∪ Jg) (J2 ∪ J3) := disjoint_left.mpr fun w h1 h2 => by
      simp only [J1, Jg, J2, J3, mem_union, mem_Ioc, mem_Ioo, mem_Icc, mem_Ioi, hε3] at h1 h2
      rcases h1 with ⟨_, r⟩ | ⟨_, r⟩ <;> rcases h2 with ⟨l, _⟩ | l <;> linarith
    rw [hu1,
      setIntegral_union hd12 (isClosed_Icc.measurableSet.union measurableSet_Ioi)
        hψ_int.integrableOn hψ_int.integrableOn,
      setIntegral_union hd1 measurableSet_Ioo hψ_int.integrableOn hψ_int.integrableOn,
      setIntegral_union hd2 measurableSet_Ioi hψ_int.integrableOn hψ_int.integrableOn,
      setIntegral_measure_zero _ (cantor_gap_meas hW hWae b k), add_zero]
    -- Bound on J1: ψ w ≤ 2δ and (μ J1).toReal ≤ (1/2)^k (in fact (1/2)^(k+1))
    have hJ1 : ∫ w in J1, ψ w ∂μ ≤ δ * (1 / 2 : ℝ) ^ k := by
      have hpt : ∀ w ∈ J1, ψ w ≤ 2 * δ := fun w ⟨hl, _⟩ => by
        have h1 : (y - w) / ε - (v - δ) ≤ 2 * δ := by
          have : 0 ≤ (w - a) / ε := div_nonneg (by linarith) hε.le
          rw [hshift]; linarith
        by_cases hp : 0 ≤ (y - w) / ε - (v - δ)
        · exact (mul_le_mul h1 (gKer_le_one _ _) (gKer_pos _ _).le (by positivity)).trans (by linarith)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (gKer_pos _ _).le).trans (by positivity)
      have hmJ1 : (μ J1).toReal ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        have hpk : prefSum (k + 1) b = a := by
          rw [prefSum, Finset.sum_range_succ, ← prefSum, hb_lo k (by omega) (by omega)]
          simp [a, cTerm]
        have hsub : J1 ⊆ Icc (prefSum (k + 1) b) (prefSum (k + 1) b + (1 / 3 : ℝ) ^ (k + 1)) := by
          rw [hpk]; exact Ioc_subset_Icc_self
        rw [← cantor_block_meas hW hd hind hfair hWae b (k + 1)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      calc ∫ w in J1, ψ w ∂μ
          ≤ ∫ _ in J1, (2 * δ) ∂μ :=
            setIntegral_mono_on hψ_int.integrableOn (integrable_const (2 * δ)).integrableOn
              measurableSet_Ioc hpt
        _ = (μ J1).toReal * (2 * δ) := by simp [Measure.real, mul_comm]
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) * (2 * δ) := mul_le_mul_of_nonneg_right hmJ1 (by positivity)
        _ = δ * (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
    -- Bound on J2: ψ w ≤ -(cv / 2) and (μ J2).toReal = (1/2)^(k+1), giving ≤ -4δ * (1/2)^k
    have hJ2 : ∫ w in J2, ψ w ∂μ ≤ (-4 * δ) * (1 / 2 : ℝ) ^ k := by
      have hpt : ∀ w ∈ J2, ψ w ≤ -(cv / 2) := fun w ⟨hl, hr⟩ => by
        rw [hε3] at hl
        have hwa_lo : 2 / 3 ≤ (w - a) / ε := (le_div_iff₀ hε).mpr (by linarith)
        have hwa_hi : (w - a) / ε ≤ 1 := (div_le_iff₀ hε).mpr (by linarith)
        have hcoef : (y - w) / ε - (v - δ) ≤ -(1 / 2 : ℝ) := by rw [hshift]; linarith
        have habs : |(y - w) / ε| ≤ |v| + 2 := by
          rw [hshift, abs_le]
          exact ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩
        have hg_ge : cv ≤ gKer ε (y - w) := by
          unfold gKer; dsimp [cv]; apply Real.exp_le_exp.mpr
          have : ((y - w) / ε) ^ 2 ≤ (|v| + 2) ^ 2 := by
            rw [← sq_abs ((y - w) / ε)]
            exact sq_le_sq' (by linarith [abs_nonneg ((y - w) / ε)]) habs
          linarith
        nlinarith [gKer_pos ε (y - w)]
      let pat2 : ℕ → Bool := fun j => if j = k then true else b j
      have hp2 : prefSum (k + 1) pat2 = a + 2 * (1 / 3 : ℝ) ^ (k + 1) := by
        rw [prefSum, Finset.sum_range_succ]
        have : ∑ j ∈ Finset.range k, cTerm (pat2 j) j = a :=
          Finset.sum_congr rfl fun j hj => by simp [pat2, (Finset.mem_range.mp hj).ne]
        rw [this]; simp [pat2, cTerm, inv_pow, div_eq_mul_inv]
      have hJ2_eq : J2 = Icc (prefSum (k + 1) pat2) (prefSum (k + 1) pat2 + (1 / 3 : ℝ) ^ (k + 1)) := by
        dsimp [J2]; rw [hp2]; congr 1; linarith
      have hmJ2 : (μ J2).toReal = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [hJ2_eq]; exact cantor_block_meas hW hd hind hfair hWae pat2 (k + 1)
      calc ∫ w in J2, ψ w ∂μ
          ≤ ∫ _ in J2, (-(cv / 2)) ∂μ :=
            setIntegral_mono_on hψ_int.integrableOn (by simp) isClosed_Icc.measurableSet hpt
        _ = (μ J2).toReal * (-(cv / 2)) := by simp [Measure.real, mul_comm]
        _ = -(cv / 4) * (1 / 2 : ℝ) ^ k := by rw [hmJ2, pow_succ]; ring
        _ ≤ (-4 * δ) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) k)
    -- Bound on J3: ψ w ≤ 0 everywhere
    have hJ3 : ∫ w in J3, ψ w ∂μ ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioi fun w hw => ?_
      have hltw : a + ε < w := hw
      have hwa : 1 < (w - a) / ε := (one_lt_div hε).mpr (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (by rw [hshift]; linarith) (gKer_pos _ _).le
    linarith
  have hpos_dk : 0 < δ * (1 / 2 : ℝ) ^ k := mul_pos hδ (by positivity)
  rw [hsplit1]; linarith

/-! ### 4. Second Borel–Cantelli lemma on disjoint digit blocks and almost-sure oscillation -/

theorem ae_frequently_block {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {digit : ℕ → Ω → Bool}
    (hd : ∀ j, Measurable (digit j)) (hind : iIndepFun digit P)
    (hfair : ∀ j, P {ω | digit j ω = true} = 1 / 2) (R : ℕ) (top : Bool) :
    ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, R + 1 ≤ k ∧
      digit (k - R - 1) ω = top ∧ ∀ j, k - R ≤ j → j < k + R → digit j ω = !top := by
  let L : ℕ := 2 * R + 2
  let ks : ℕ → ℕ := fun s => L * (s + 1)
  let B : ℕ → Finset ℕ := fun s => Finset.Ico (ks s - R - 1) (ks s + R)
  have hks_ge : ∀ s : ℕ, 2 * R + 2 ≤ ks s := fun s =>
    Nat.le_mul_of_pos_right L (Nat.succ_pos s)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun s1 s2 hne => by
    have ord : ∀ a b : ℕ, a < b → Disjoint (B a) (B b) := fun a b hab => by
      refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
      simp only [B, Finset.mem_Ico] at h1 h2
      have hstep : ks a + L ≤ ks b := by
        have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hab)
        simpa [ks, Nat.mul_succ] using this
      have ha := hks_ge a
      have hb := hks_ge b
      dsimp only [L] at hstep ha hb
      omega
    exact (lt_or_gt_of_ne hne).elim (ord s1 s2) fun h => (ord s2 s1 h).symm
  let E : ℕ → Set Ω := fun s =>
    {ω | ∀ j ∈ B s, digit j ω = if j = ks s - R - 1 then top else !top}
  have hEm : ∀ s, MeasurableSet (E s) := fun s => by
    have : E s = ⋂ j ∈ B s, {ω | digit j ω = if j = ks s - R - 1 then top else !top} := by
      ext ω; simp [E]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ => hd j (measurableSet_singleton _)
  have hE_indep : iIndepSet E P := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro T
    have hdisjT : (T : Set ℕ).PairwiseDisjoint B := fun a _ b _ h => hB_disj h
    let pat : ℕ → Bool := fun j =>
      if h : ∃ s ∈ T, j ∈ B s then
        if j = ks h.choose - R - 1 then top else !top
      else false
    have hpat : ∀ s ∈ T, ∀ j ∈ B s, pat j = (if j = ks s - R - 1 then top else !top) := by
      intro s hs j hj
      have hex : ∃ s' ∈ T, j ∈ B s' := ⟨s, hs, hj⟩
      simp only [pat, dif_pos hex]
      have heq : hex.choose = s := by_contra fun hne =>
        Finset.disjoint_left.mp (hB_disj hne) hex.choose_spec.2 hj
      rw [heq]
    have hinter : (⋂ s ∈ T, E s) = {ω | ∀ j ∈ T.biUnion B, digit j ω = pat j} := by
      ext ω; simp only [mem_iInter, Finset.mem_biUnion]
      exact ⟨fun h j ⟨s, hs, hj⟩ => (hpat s hs j hj) ▸ h s hs j hj,
        fun h s hs j hj => (hpat s hs j hj) ▸ h j ⟨s, hs, hj⟩⟩
    rw [hinter, finset_cyl_meas hd hind hfair, Finset.card_biUnion hdisjT,
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun s _ => (finset_cyl_meas hd hind hfair (B s) _).symm
  have hE_prob : ∀ s, P (E s) = (1 / 2 : ℝ≥0∞) ^ (2 * R + 1) := fun s => by
    rw [finset_cyl_meas hd hind hfair]
    congr 1; simp only [B, Nat.card_Ico]; have := hks_ge s; omega
  have hsum_top : (∑' s : ℕ, P (E s)) = ⊤ := by
    simp_rw [hE_prob]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero _ (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0))
  have hbc : P (limsup E atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hEm hE_indep hsum_top
  have hmlim : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun (_ : n ≤ i) => hEm i
  have hae : ∀ᵐ ω ∂P, ∃ᶠ s : ℕ in atTop, ω ∈ E s := by
    have : (limsup E atTop)ᶜ = {ω | ¬ ∃ᶠ s : ℕ in atTop, ω ∈ E s} := by
      ext ω; simp [mem_limsup_iff_frequently_mem]
    rw [ae_iff, ← this, prob_compl_eq_one_sub hmlim, hbc, tsub_self]
  refine hae.mono fun ω hfreq => ?_
  rw [Filter.frequently_atTop] at hfreq ⊢
  intro N
  obtain ⟨s, hs, hω⟩ := hfreq N
  have hkg := hks_ge s
  refine ⟨ks s, ?_, by omega, ?_, ?_⟩
  · have : 1 * (s + 1) ≤ L * (s + 1) := Nat.mul_le_mul_right (s + 1) (by dsimp [L]; omega)
    dsimp only [ks]; omega
  · have hm : ks s - R - 1 ∈ B s := by simp only [B, Finset.mem_Ico]; omega
    simpa using hω (ks s - R - 1) hm
  · intro j hj1 hj2
    have hm : j ∈ B s := by simp only [B, Finset.mem_Ico]; exact ⟨by omega, hj2⟩
    have hne : j ≠ ks s - R - 1 := by omega
    simpa [hne] using hω j hm

end CantorLaw

end MO482080Proof

open Filter MeasureTheory ProbabilityTheory Set MO482080Proof in
theorem OMA.solution : type_of% @OMA.S_mo_482080.main := by
  intro Ω _ P _ V W digit hV hW hd hVlaw hind hdind hfair hWae
  have hWsupp := cantor_supp hW hWae
  have hsym := cantor_reflect_law hW hd hdind hfair hWae
  have hce : ∀ᵐ ω ∂P, ∀ n : ℕ, OMA.S_mo_482080.conditionalMean P V W n ω =
      gMean (Measure.map W P) (((n : ℝ) + 1)⁻¹) (W ω + (((n : ℝ) + 1)⁻¹) * V ω) := by
    rw [ae_all_iff]; intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have heq : (fun ω => W ω + V ω / ((n : ℝ) + 1)) =
        fun ω => W ω + ((n : ℝ) + 1)⁻¹ * V ω := by ext ω; ring
    unfold OMA.S_mo_482080.conditionalMean
    rw [heq]
    exact condExp_eq_gMean P hV hW hVlaw hind hWsupp hpos
  have hbc_t : ∀ᵐ ω ∂P, ∀ R : ℕ, ∃ᶠ k : ℕ in atTop, R + 1 ≤ k ∧
      digit (k - R - 1) ω = true ∧ ∀ j, k - R ≤ j → j < k + R → digit j ω = false :=
    ae_all_iff.mpr fun R => ae_frequently_block hd hdind hfair R true
  have hbc_f : ∀ᵐ ω ∂P, ∀ R : ℕ, ∃ᶠ k : ℕ in atTop, R + 1 ≤ k ∧
      digit (k - R - 1) ω = false ∧ ∀ j, k - R ≤ j → j < k + R → digit j ω = true :=
    ae_all_iff.mpr fun R => ae_frequently_block hd hdind hfair R false
  filter_upwards [hWae, hce, hbc_t, hbc_f] with ω hWω hceω hbt hbf
  change liminf (fun n : ℕ => (OMA.S_mo_482080.conditionalMean P V W n ω : EReal)) atTop <
    limsup (fun n : ℕ => (OMA.S_mo_482080.conditionalMean P V W n ω : EReal)) atTop
  set a : ℕ → EReal := fun n => (OMA.S_mo_482080.conditionalMean P V W n ω : EReal)
  have h3n : ∀ k : ℕ, (((3 ^ k - 1 : ℕ) : ℝ) + 1)⁻¹ = (1 / 3 : ℝ) ^ k := fun k => by
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hadd : ((3 ^ k - 1 : ℕ) : ℝ) + 1 = (3 : ℝ) ^ k := by
      exact_mod_cast Nat.sub_add_cancel h1
    rw [hadd, one_div, inv_pow]
  -- Upper bound on liminf: ≤ V ω - δ₁
  obtain ⟨R1, δ1, _, hδ1, hle1⟩ := gMean_le_sub_of_left_gap hW hd hdind hfair hWae (V ω)
  have hfreq_lo : ∃ᶠ n : ℕ in atTop, a n ≤ ((V ω - δ1 : ℝ) : EReal) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hkR, hhi, hlo⟩ := Filter.frequently_atTop.mp (hbt R1) (N + 1)
    refine ⟨3 ^ k - 1, ?_, ?_⟩
    · have : k < 3 ^ k := Nat.lt_pow_self (by decide)
      omega
    · dsimp only [a]; rw [hceω, h3n, EReal.coe_le_coe_iff]
      have hW' : W ω = cantorSum (fun j => digit j ω) := hWω
      rw [hW']
      exact hle1 k hkR (fun j => digit j ω) hhi hlo
  have hliminf : liminf a atTop ≤ ((V ω - δ1 : ℝ) : EReal) :=
    liminf_le_of_frequently_le' hfreq_lo
  -- Lower bound on limsup: ≥ V ω + δ₂ (by reflection symmetry `1 - W` and `-V ω`)
  obtain ⟨R2, δ2, _, hδ2, hle2⟩ := gMean_le_sub_of_left_gap hW hd hdind hfair hWae (-V ω)
  have hfreq_hi : ∃ᶠ n : ℕ in atTop, ((V ω + δ2 : ℝ) : EReal) ≤ a n := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hkR, hhi, hlo⟩ := Filter.frequently_atTop.mp (hbf R2) (N + 1)
    refine ⟨3 ^ k - 1, ?_, ?_⟩
    · have : k < 3 ^ k := Nat.lt_pow_self (by decide)
      omega
    · dsimp only [a]; rw [hceω, h3n, EReal.coe_le_coe_iff]
      let b' : ℕ → Bool := fun j => !digit j ω
      have hW' : W ω = 1 - cantorSum b' := by
        have : W ω = cantorSum (fun j => digit j ω) := hWω
        rw [this, cantorSum_reflect]; ring
      have hy : W ω + (1 / 3 : ℝ) ^ k * V ω = 1 - (cantorSum b' + (1 / 3 : ℝ) ^ k * (-V ω)) := by
        rw [hW']; ring
      rw [hy, gMean_reflect hsym]
      have := hle2 k hkR b' (by simp [b', hhi]) (fun j h1 h2 => by simp [b', hlo j h1 h2])
      linarith
  have hlimsup : ((V ω + δ2 : ℝ) : EReal) ≤ limsup a atTop :=
    le_limsup_of_frequently_le' hfreq_hi
  have hstrict : ((V ω - δ1 : ℝ) : EReal) < ((V ω + δ2 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  exact (hliminf.trans_lt hstrict).trans_le hlimsup
