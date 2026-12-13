import OMAStatements.S_mo_419103
import Mathlib

/-!
# Proof of MO 419103: Distributional convergence of f (K^ε - K^ε * G^ε)

Source: https://mathoverflow.net/questions/419103
Credit: @Andyi955

Proof outline:
1. 3D Sobolev embedding `W^{1, 12/5}(ℝ³) ↪ L^{18/5}(ℝ³) ↪ L^{7/2}(ℝ³)`:
   proved directly from the distributional weak derivative definition via Gaussian
   mollification, smooth cutoffs, the 3D Loomis-Whitney / Gagliardo-Nirenberg inequality
   applied to `v(x) = |u(x)|^{12/5}`, Hölder's inequality with exponents `(12/7, 12/5)`,
   Fatou's lemma, and pointwise interpolation `a^{7/2} ≤ a^{12/5} + a^{18/5}`.
2. Symmetry of the Gaussian kernel `G^ε(-y) = G^ε(y)` and Fubini's theorem transfer the
   mollification from `K^ε` to `ψ_t(x) := f(x) φ(t, x)`:
   `∫ ψ_t (K^ε - K^ε * G^ε) = ∫ (ψ_t - ψ_t * G^ε) K^ε`.
3. Since `f ∈ L^{7/2}(ℝ³)` and `φ ∈ C_c^∞(ℝ × ℝ³)` is bounded and globally Lipschitz in `x`,
   `‖ψ_t - ψ_t * G^ε‖_{L^{7/2}(ℝ³)} → 0` as `ε → 0⁺` uniformly in `t ∈ ℝ`.
4. Hölder's inequality with conjugate exponents `(7/2, 7/5)` and the uniform `L^{7/5}`
   bound on `K^ε` give `|∬ f(x) (K^ε - K̃^ε) φ dx dt| ≤ 2 T M E(ε) → 0` as `ε → 0⁺`.
-/

namespace OMA.Mo419103Proof

open MeasureTheory Filter Topology OMA.S_mo_419103
open scoped ENNReal NNReal Pointwise

lemma mp_sub_right (y : R3) : MeasurePreserving (fun x : R3 => x - y) volume volume := by
  simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure R3) (-y)

/-! ### Stage 1: Coordinate equivalence on R3 and Gaussian kernel properties -/

noncomputable def equivR3 : R3 ≃ᵐ ℝ × ℝ × ℝ :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

lemma measurePreserving_equivR3 :
    MeasurePreserving equivR3 (volume : Measure R3) (volume : Measure (ℝ × ℝ × ℝ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
      volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

lemma equivR3_apply (x : R3) : equivR3 x = (x 0, x 1, x 2) := rfl

lemma equivR3_symm_coord (a b c : ℝ) :
    (equivR3.symm (a, b, c)) 0 = a ∧
    (equivR3.symm (a, b, c)) 1 = b ∧
    (equivR3.symm (a, b, c)) 2 = c := by
  have h : equivR3 (equivR3.symm (a, b, c)) = (a, b, c) := equivR3.apply_symm_apply (a, b, c)
  rw [equivR3_apply] at h
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

lemma norm_sq_R3 (x : R3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma norm_sq_equivR3_symm (a b c : ℝ) :
    ‖equivR3.symm (a, b, c)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [norm_sq_R3]
  obtain ⟨h0, h1, h2⟩ := equivR3_symm_coord a b c
  rw [h0, h1, h2]

/-- 1D Gaussian heat kernel `(π ε)^{-1/2} exp(-t² / ε)`. -/
noncomputable def g1 (ε : ℝ) (t : ℝ) : ℝ :=
  (Real.pi * ε) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2) / ε)

lemma g1_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < g1 ε t := by
  unfold g1
  positivity

lemma integrable_g1 {ε : ℝ} (hε : 0 < ε) : Integrable (g1 ε) volume := by
  unfold g1
  apply Integrable.const_mul
  have h1 : Integrable (fun t : ℝ => Real.exp (-(1 / ε) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have heq : (fun t : ℝ => Real.exp (-(t ^ 2) / ε)) = (fun t : ℝ => Real.exp (-(1 / ε) * t ^ 2)) := by
    ext t; congr 1; ring
  rw [heq]
  exact h1

lemma integral_g1 {ε : ℝ} (hε : 0 < ε) : ∫ t : ℝ, g1 ε t = 1 := by
  unfold g1
  rw [integral_const_mul]
  have heq : (fun t : ℝ => Real.exp (-(t ^ 2) / ε)) = (fun t : ℝ => Real.exp (-(1 / ε) * t ^ 2)) := by
    ext t; congr 1; ring
  rw [heq, integral_gaussian (1 / ε)]
  have hpi : 0 < Real.pi * ε := by positivity
  rw [div_div_eq_mul_div, div_one, Real.sqrt_eq_rpow]
  rw [← Real.rpow_add hpi]
  norm_num

lemma gaussianKernel_eq_prod_g1 {ε : ℝ} (hε : 0 < ε) (a b c : ℝ) :
    gaussianKernel ε (equivR3.symm (a, b, c)) = g1 ε a * (g1 ε b * g1 ε c) := by
  unfold gaussianKernel g1
  rw [norm_sq_equivR3_symm]
  have hpi : 0 < Real.pi * ε := by positivity
  have hexp : Real.exp (-(a ^ 2 + b ^ 2 + c ^ 2) / ε) =
      Real.exp (-(a ^ 2) / ε) * (Real.exp (-(b ^ 2) / ε) * Real.exp (-(c ^ 2) / ε)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hpow : (Real.pi * ε) ^ (-(3 : ℝ) / 2) =
      (Real.pi * ε) ^ (-(1 : ℝ) / 2) *
        ((Real.pi * ε) ^ (-(1 : ℝ) / 2) * (Real.pi * ε) ^ (-(1 : ℝ) / 2)) := by
    rw [← Real.rpow_add hpi, ← Real.rpow_add hpi]
    congr 1; ring
  rw [hexp, hpow]
  ring

lemma gaussianKernel_pos {ε : ℝ} (hε : 0 < ε) (x : R3) : 0 < gaussianKernel ε x := by
  unfold gaussianKernel
  positivity

lemma gaussianKernel_nonneg {ε : ℝ} (hε : 0 < ε) (x : R3) : 0 ≤ gaussianKernel ε x :=
  (gaussianKernel_pos hε x).le

lemma gaussianKernel_le_const {ε : ℝ} (hε : 0 < ε) (x : R3) :
    gaussianKernel ε x ≤ (Real.pi * ε) ^ (-(3 : ℝ) / 2) := by
  unfold gaussianKernel
  have hexp : Real.exp (-(‖x‖ ^ 2) / ε) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hε.le
  calc (Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / ε)
      ≤ (Real.pi * ε) ^ (-(3 : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.pi * ε) ^ (-(3 : ℝ) / 2) := mul_one _

lemma gaussianKernel_neg (ε : ℝ) (x : R3) : gaussianKernel ε (-x) = gaussianKernel ε x := by
  unfold gaussianKernel
  simp

lemma continuous_gaussianKernel (ε : ℝ) : Continuous (gaussianKernel ε) := by
  unfold gaussianKernel
  fun_prop

lemma measurable_gaussianKernel (ε : ℝ) : Measurable (gaussianKernel ε) :=
  (continuous_gaussianKernel ε).measurable

lemma integrable_gaussianKernel {ε : ℝ} (hε : 0 < ε) : Integrable (gaussianKernel ε) volume := by
  rw [← measurePreserving_equivR3.symm.integrable_comp_emb equivR3.symm.measurableEmbedding]
  have h1 : Integrable (fun p : ℝ × ℝ × ℝ => g1 ε p.1 * (g1 ε p.2.1 * g1 ε p.2.2)) volume :=
    (integrable_g1 hε).mul_prod ((integrable_g1 hε).mul_prod (integrable_g1 hε))
  refine h1.congr (Filter.Eventually.of_forall fun ⟨a, b, c⟩ => ?_)
  exact (gaussianKernel_eq_prod_g1 hε a b c).symm

lemma integral_gaussianKernel {ε : ℝ} (hε : 0 < ε) : ∫ x : R3, gaussianKernel ε x = 1 := by
  rw [← measurePreserving_equivR3.symm.integral_comp equivR3.symm.measurableEmbedding]
  have heq : (fun p : ℝ × ℝ × ℝ => gaussianKernel ε (equivR3.symm p)) =
      (fun p : ℝ × ℝ × ℝ => g1 ε p.1 * ((fun q : ℝ × ℝ => g1 ε q.1 * g1 ε q.2) p.2)) := by
    ext ⟨a, b, c⟩; exact gaussianKernel_eq_prod_g1 hε a b c
  rw [heq]
  have h2 : ∫ q : ℝ × ℝ, g1 ε q.1 * g1 ε q.2 = 1 := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (f := g1 ε) (g := g1 ε),
      integral_g1 hε, mul_one]
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (f := g1 ε) (g := fun q : ℝ × ℝ => g1 ε q.1 * g1 ε q.2),
    integral_g1 hε, h2, mul_one]

lemma lintegral_gaussianKernel {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x : R3, ENNReal.ofReal (gaussianKernel ε x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianKernel hε)
    (Filter.Eventually.of_forall (gaussianKernel_nonneg hε))]
  rw [integral_gaussianKernel hε, ENNReal.ofReal_one]

lemma memLp_gaussianKernel {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (gaussianKernel ε) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine ⟨(measurable_gaussianKernel ε).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hp0.le]
  set C := (Real.pi * ε) ^ (-(3 : ℝ) / 2)
  have hC : 0 ≤ C := by positivity
  have hle : ∫⁻ x : R3, ‖gaussianKernel ε x‖ₑ ^ p ≤
      ENNReal.ofReal (C ^ (p - 1)) * ∫⁻ x : R3, ENNReal.ofReal (gaussianKernel ε x) := by
    rw [← lintegral_const_mul _ (measurable_gaussianKernel ε).ennreal_ofReal]
    refine lintegral_mono fun x => ?_
    rw [Real.enorm_eq_ofReal (gaussianKernel_nonneg hε x)]
    rw [ENNReal.ofReal_rpow_of_nonneg (gaussianKernel_nonneg hε x) hp0.le]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgx := gaussianKernel_pos hε x
    have hsplit : gaussianKernel ε x ^ p = gaussianKernel ε x ^ (p - 1) * gaussianKernel ε x := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hgx, Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hgx.le (gaussianKernel_le_const hε x) (sub_nonneg.mpr hp))
      hgx.le
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_gaussianKernel hε, mul_one]
  exact ENNReal.ofReal_lt_top

lemma gaussianKernel_smul_sqrt {ε : ℝ} (hε : 0 < ε) (z : R3) :
    gaussianKernel ε (Real.sqrt ε • z) = ε ^ (-(3 : ℝ) / 2) * gaussianKernel 1 z := by
  unfold gaussianKernel
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε.le]
  have h1 : -(ε * ‖z‖ ^ 2) / ε = -(‖z‖ ^ 2) / 1 := by
    field_simp
  rw [h1, mul_one]
  rw [Real.mul_rpow Real.pi_pos.le hε.le]
  ring

lemma integral_mul_gaussianKernel_scale {ε : ℝ} (hε : 0 < ε) (h : R3 → ℝ) :
    ∫ x : R3, h x * gaussianKernel ε x =
      ∫ z : R3, h (Real.sqrt ε • z) * gaussianKernel 1 z := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hfin : Module.finrank ℝ R3 = 3 := by
    simp [R3]
  have hsmul := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (fun x => h x * gaussianKernel ε x) (Real.sqrt ε) (hR := hsqrt_pos.le)
  rw [hfin] at hsmul
  have hpow : (Real.sqrt ε) ^ 3 = ε ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hstep : ∫ x : R3, h x * gaussianKernel ε x =
      (Real.sqrt ε) ^ 3 • ∫ z : R3, h (Real.sqrt ε • z) * gaussianKernel ε (Real.sqrt ε • z) := by
    rw [hsmul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [hstep, smul_eq_mul, ← integral_const_mul]
  congr 1
  ext z
  rw [gaussianKernel_smul_sqrt hε z, hpow]
  have hcancel : ε ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hε]
    norm_num
  calc ε ^ ((3 : ℝ) / 2) * (h (Real.sqrt ε • z) * (ε ^ (-(3 : ℝ) / 2) * gaussianKernel 1 z))
      = (ε ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2)) * (h (Real.sqrt ε • z) * gaussianKernel 1 z) := by
        ring
    _ = h (Real.sqrt ε • z) * gaussianKernel 1 z := by rw [hcancel, one_mul]

lemma tendsto_integral_mul_gaussianKernel {h : R3 → ℝ}
    (hm : Measurable h)
    (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (h0 : Tendsto h (𝓝 0) (𝓝 0)) :
    Tendsto (fun ε => ∫ x : R3, h x * gaussianKernel ε x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  have heq : (fun ε => ∫ x : R3, h x * gaussianKernel ε x) =ᶠ[𝓝[>] 0]
      (fun ε => ∫ z : R3, h (Real.sqrt ε • z) * gaussianKernel 1 z) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact integral_mul_gaussianKernel_scale hε h
  rw [tendsto_congr' heq]
  have hlim : Tendsto (fun ε => ∫ z : R3, h (Real.sqrt ε • z) * gaussianKernel 1 z)
      (𝓝[>] 0) (𝓝 (∫ z : R3, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z => C * gaussianKernel 1 z) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact ((hm.comp (continuous_const_smul (Real.sqrt ε)).measurable).mul
        (measurable_gaussianKernel 1)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos one_pos z)]
      exact mul_le_mul_of_nonneg_right (hC _) (gaussianKernel_nonneg one_pos z)
    · exact (integrable_gaussianKernel one_pos).const_mul C
    · refine Filter.Eventually.of_forall fun z => ?_
      have hsm : Tendsto (fun ε : ℝ => Real.sqrt ε • z) (𝓝[>] 0) (𝓝 (0 : R3)) := by
        have h1 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
          ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by simp)
        simpa using h1.smul_const z
      have h2 : Tendsto (fun ε : ℝ => h (Real.sqrt ε • z)) (𝓝[>] 0) (𝓝 0) :=
        h0.comp hsm
      simpa using h2.mul_const (gaussianKernel 1 z)
  simpa using hlim

/-! ### Stage 2: Jensen/Young convolution inequalities and L^p continuity of translation -/

lemma lintegral_rpow_le_jensen_gaussianKernel {ε p q : ℝ} (hε : 0 < ε)
    (hpq : p.HolderConjugate q) {H : R3 → R3 → ENNReal}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ x : R3, (∫⁻ y : R3, H x y * ENNReal.ofReal (gaussianKernel ε y)) ^ p ≤
      ∫⁻ y : R3, (∫⁻ x : R3, H x y ^ p) * ENNReal.ofReal (gaussianKernel ε y) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hGmeas : Measurable (fun y : R3 => ENNReal.ofReal (gaussianKernel ε y)) :=
    (measurable_gaussianKernel ε).ennreal_ofReal
  have hpt : ∀ x : R3,
      (∫⁻ y : R3, H x y * ENNReal.ofReal (gaussianKernel ε y)) ^ p ≤
        ∫⁻ y : R3, H x y ^ p * ENNReal.ofReal (gaussianKernel ε y) := by
    intro x
    have hHx : Measurable (fun y : R3 => H x y) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have hsplit : (fun y : R3 => H x y * ENNReal.ofReal (gaussianKernel ε y)) =
        (fun y => (H x y * (ENNReal.ofReal (gaussianKernel ε y)) ^ (1 / p)) *
          ((ENNReal.ofReal (gaussianKernel ε y)) ^ (1 / q))) := by
      ext y
      have hgy_ne0 : ENNReal.ofReal (gaussianKernel ε y) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (gaussianKernel_pos hε y)).ne'
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hgy_ne0 ENNReal.ofReal_ne_top]
      rw [one_div, one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hholder :
        ∫⁻ y : R3, H x y * ENNReal.ofReal (gaussianKernel ε y) ≤
          (∫⁻ y : R3, (H x y * (ENNReal.ofReal (gaussianKernel ε y)) ^ (1 / p)) ^ p) ^ (1 / p) *
          (∫⁻ y : R3, ((ENNReal.ofReal (gaussianKernel ε y)) ^ (1 / q)) ^ q) ^ (1 / q) := by
      rw [hsplit]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
        (hHx.mul (hGmeas.pow_const (1 / p))).aemeasurable
        (hGmeas.pow_const (1 / q)).aemeasurable
    have hq_int : ∫⁻ y : R3, ((ENNReal.ofReal (gaussianKernel ε y)) ^ (1 / q)) ^ q = 1 := by
      have : (fun y : R3 => ((ENNReal.ofReal (gaussianKernel ε y)) ^ (1 / q)) ^ q) =
          (fun y : R3 => ENNReal.ofReal (gaussianKernel ε y)) := by
        ext y
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      rw [this, lintegral_gaussianKernel hε]
    have hp_eq : (fun y : R3 => (H x y * (ENNReal.ofReal (gaussianKernel ε y)) ^ (1 / p)) ^ p) =
        (fun y : R3 => H x y ^ p * ENNReal.ofReal (gaussianKernel ε y)) := by
      ext y
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hq_int, ENNReal.one_rpow, mul_one, hp_eq] at hholder
    calc (∫⁻ y : R3, H x y * ENNReal.ofReal (gaussianKernel ε y)) ^ p
        ≤ ((∫⁻ y : R3, H x y ^ p * ENNReal.ofReal (gaussianKernel ε y)) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hholder hp0.le
      _ = ∫⁻ y : R3, H x y ^ p * ENNReal.ofReal (gaussianKernel ε y) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc ∫⁻ x : R3, (∫⁻ y : R3, H x y * ENNReal.ofReal (gaussianKernel ε y)) ^ p
      ≤ ∫⁻ x : R3, ∫⁻ y : R3, H x y ^ p * ENNReal.ofReal (gaussianKernel ε y) :=
        lintegral_mono hpt
    _ = ∫⁻ y : R3, ∫⁻ x : R3, H x y ^ p * ENNReal.ofReal (gaussianKernel ε y) := by
        have hm : AEMeasurable (fun z : R3 × R3 => H z.1 z.2 ^ p *
            ENNReal.ofReal (gaussianKernel ε z.2)) (volume.prod volume) :=
          ((hH.pow_const p).mul (hGmeas.comp measurable_snd)).aemeasurable
        rw [← lintegral_prod _ hm, lintegral_prod_symm _ hm]
    _ = ∫⁻ y : R3, (∫⁻ x : R3, H x y ^ p) * ENNReal.ofReal (gaussianKernel ε y) := by
        congr 1; ext y
        rw [lintegral_mul_const']
        exact ENNReal.ofReal_ne_top

lemma spatialConv_eq_sub (K : R3 → ℝ) (ε : ℝ) (x : R3) :
    spatialConv K ε x = ∫ y : R3, K (x - y) * gaussianKernel ε y := by
  unfold spatialConv
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y : R3 => K y * gaussianKernel ε (x - y)) volume x
  simpa using h.symm

lemma ennreal_holderConjugate_of_real {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le)]
  have h1 : p⁻¹ + q⁻¹ = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  simp [h1]

lemma integrable_mul_gaussianKernel_sub {K : R3 → ℝ} {ε p : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (hK : MemLp K (ENNReal.ofReal p) volume) (x : R3) :
    Integrable (fun y : R3 => K y * gaussianKernel ε (x - y)) volume := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by field_simp; ring⟩
  have hq : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr hp)]; linarith
  have hG : MemLp (fun y : R3 => gaussianKernel ε (x - y)) (ENNReal.ofReal (p / (p - 1))) volume := by
    have hG0 := memLp_gaussianKernel hε hq
    have hmp : MeasurePreserving (fun y : R3 => x - y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    exact hG0.comp_measurePreserving hmp
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    ennreal_holderConjugate_of_real hpq
  exact hK.integrable_mul hG

lemma memLp_and_eLpNorm_spatialConv_le {K : R3 → ℝ} {ε p : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (hK : MemLp K (ENNReal.ofReal p) volume) :
    MemLp (spatialConv K ε) (ENNReal.ofReal p) volume ∧
      eLpNorm (spatialConv K ε) (ENNReal.ofReal p) volume ≤ eLpNorm K (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by field_simp; ring⟩
  set K' : R3 → ℝ := hK.1.mk K
  have hK'm : Measurable K' := hK.1.stronglyMeasurable_mk.measurable
  have hK'ae : K =ᵐ[volume] K' := hK.1.ae_eq_mk
  have hconv_eq : spatialConv K ε = spatialConv K' ε := by
    ext x
    unfold spatialConv
    refine integral_congr_ae ?_
    filter_upwards [hK'ae] with y hy
    rw [hy]
  have hmeas_prod : AEStronglyMeasurable (fun z : R3 × R3 => K z.2 * gaussianKernel ε (z.1 - z.2))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun z : R3 × R3 => K z.2) (volume.prod volume) :=
      hK.1.comp_snd
    have h2 : AEStronglyMeasurable (fun z : R3 × R3 => gaussianKernel ε (z.1 - z.2))
        (volume.prod volume) :=
      ((continuous_gaussianKernel ε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    exact h1.mul h2
  have hconv_meas : AEStronglyMeasurable (spatialConv K ε) volume :=
    hmeas_prod.integral_prod_right'
  have hK'sub_meas : Measurable (Function.uncurry fun x y : R3 => ‖K' (x - y)‖ₑ) :=
    hK'm.enorm.comp (measurable_fst.sub measurable_snd)
  have hlint_K' : ∫⁻ x : R3, ‖K' x‖ₑ ^ p = ∫⁻ x : R3, ‖K x‖ₑ ^ p := by
    refine lintegral_congr_ae ?_
    filter_upwards [hK'ae] with x hx
    rw [hx]
  have hlint : ∫⁻ x : R3, ‖spatialConv K ε x‖ₑ ^ p ≤ ∫⁻ x : R3, ‖K x‖ₑ ^ p := by
    rw [hconv_eq, ← hlint_K']
    calc ∫⁻ x : R3, ‖spatialConv K' ε x‖ₑ ^ p
        ≤ ∫⁻ x : R3, (∫⁻ y : R3, ‖K' (x - y)‖ₑ * ENNReal.ofReal (gaussianKernel ε y)) ^ p := by
          refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp0.le
          rw [spatialConv_eq_sub]
          refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun y => ?_)
          rw [enorm_mul, Real.enorm_eq_ofReal (gaussianKernel_nonneg hε y)]
      _ ≤ ∫⁻ y : R3, (∫⁻ x : R3, ‖K' (x - y)‖ₑ ^ p) * ENNReal.ofReal (gaussianKernel ε y) :=
          lintegral_rpow_le_jensen_gaussianKernel hε hpq hK'sub_meas
      _ = ∫⁻ y : R3, (∫⁻ x : R3, ‖K' x‖ₑ ^ p) * ENNReal.ofReal (gaussianKernel ε y) := by
          congr 1; ext y
          rw [lintegral_sub_right_eq_self (fun x => ‖K' x‖ₑ ^ p) y]
      _ = (∫⁻ x : R3, ‖K' x‖ₑ ^ p) * ∫⁻ y : R3, ENNReal.ofReal (gaussianKernel ε y) :=
          lintegral_const_mul _ (measurable_gaussianKernel ε).ennreal_ofReal
      _ = ∫⁻ x : R3, ‖K' x‖ₑ ^ p := by rw [lintegral_gaussianKernel hε, mul_one]
  have hel : eLpNorm (spatialConv K ε) (ENNReal.ofReal p) volume ≤
      eLpNorm K (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow hlint (by positivity)
  exact ⟨⟨hconv_meas, lt_of_le_of_lt hel hK.2⟩, hel⟩

lemma tendsto_eLpNorm_sub_translate {u : R3 → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    Tendsto (fun y : R3 => eLpNorm (fun x => u x - u (x - y)) (ENNReal.ofReal p) volume)
      (𝓝 0) (𝓝 0) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : η / 3 ≠ 0 := by
    intro h
    have := ENNReal.div_eq_zero_iff.mp h
    rcases this with h1 | h2
    · exact hη.ne' h1
    · norm_num at h2
  obtain ⟨g, hgsupp, hgle, hgcont, hgLp⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top hη3
  have hguc : UniformContinuous g := hgsupp.uniformContinuous_of_continuous hgcont
  set K : Set R3 := tsupport g + Metric.closedBall (0 : R3) 1
  have hKcomp : IsCompact K := IsCompact.add hgsupp (isCompact_closedBall (0 : R3) 1)
  have hKvol : volume K < ⊤ := hKcomp.measure_lt_top
  set M : ℝ := ((volume K).toReal ^ (1 / p)) + 1
  have hMpos : 0 < M := by positivity
  have hε0 : 0 < (min (η / 3) 1).toReal / M := by
    apply div_pos _ hMpos
    apply ENNReal.toReal_pos
    · exact ne_of_gt (lt_min (pos_iff_ne_zero.mpr hη3) zero_lt_one)
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hguc _ hε0
  filter_upwards [Metric.ball_mem_nhds (0 : R3) (lt_min hδpos zero_lt_one)] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hyδ : ‖y‖ < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : ‖y‖ ≤ 1 := (lt_of_lt_of_le hy (min_le_right _ _)).le
  have hsplit : (fun x => u x - u (x - y)) =
      (fun x => (u x - g x) + (g x - g (x - y)) + (g (x - y) - u (x - y))) := by
    ext x; ring
  rw [hsplit]
  have hmeas1 : AEStronglyMeasurable (fun x => u x - g x) volume :=
    hu.1.sub hgLp.1
  have hmeas2 : AEStronglyMeasurable (fun x => g x - g (x - y)) volume :=
    (hgcont.sub (hgcont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hmeas3 : AEStronglyMeasurable (fun x => g (x - y) - u (x - y)) volume :=
    (hgLp.1.sub hu.1).comp_measurePreserving (mp_sub_right y)
  have htri1 := eLpNorm_add_le (hmeas1.add hmeas2) hmeas3 hp1
  have htri2 := eLpNorm_add_le hmeas1 hmeas2 hp1
  have hterm3 : eLpNorm (fun x => g (x - y) - u (x - y)) (ENNReal.ofReal p) volume =
      eLpNorm (u - g) (ENNReal.ofReal p) volume := by
    have hneg : (fun x => g (x - y) - u (x - y)) = -(fun x => (u - g) (x - y)) := by
      ext x; simp [Pi.sub_apply]
    rw [hneg, eLpNorm_neg]
    exact eLpNorm_comp_measurePreserving (hu.1.sub hgLp.1) (mp_sub_right y)
  have hterm2 : eLpNorm (fun x => g x - g (x - y)) (ENNReal.ofReal p) volume ≤ η / 3 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    set c := (min (η / 3) 1).toReal / M
    have hc0 : 0 ≤ c := hε0.le
    have hpt : ∀ x : R3, ‖g x - g (x - y)‖ₑ ^ p ≤
        Set.indicator K (fun _ => (ENNReal.ofReal c) ^ p) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        have hdist : dist x (x - y) < δ := by
          simpa [dist_eq_norm] using hyδ
        exact (hδ hdist).le
      · rw [Set.indicator_of_notMem hx]
        have hx1 : x ∉ tsupport g := fun h => hx ⟨x, h, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩
        have hx2 : x - y ∉ tsupport g := by
          intro h
          apply hx
          refine ⟨x - y, h, y, ?_, sub_add_cancel x y⟩
          simpa [Metric.mem_closedBall, dist_zero_right] using hy1
        have hg1 : g x = 0 := image_eq_zero_of_notMem_tsupport hx1
        have hg2 : g (x - y) = 0 := image_eq_zero_of_notMem_tsupport hx2
        simp [hg1, hg2, ENNReal.zero_rpow_of_pos hp0]
    calc (∫⁻ x : R3, ‖g x - g (x - y)‖ₑ ^ p) ^ (1 / p)
        ≤ (∫⁻ x : R3, Set.indicator K (fun _ => (ENNReal.ofReal c) ^ p) x) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
      _ = ((ENNReal.ofReal c) ^ p * volume K) ^ (1 / p) := by
          rw [lintegral_indicator hKcomp.measurableSet, lintegral_const,
            Measure.restrict_apply_univ]
      _ = ENNReal.ofReal c * (volume K) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ min (η / 3) 1 := by
          rw [← ENNReal.ofReal_toReal hKvol.ne,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ← ENNReal.ofReal_mul hc0]
          have hfin : min (η / 3) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
          rw [← ENNReal.ofReal_toReal hfin]
          apply ENNReal.ofReal_le_ofReal
          have hleM : (volume K).toReal ^ (1 / p) ≤ M := by linarith
          calc c * (volume K).toReal ^ (1 / p)
              ≤ c * M := mul_le_mul_of_nonneg_left hleM hc0
            _ = (min (η / 3) 1).toReal := div_mul_cancel₀ _ hMpos.ne'
      _ ≤ η / 3 := min_le_left _ _
  calc eLpNorm (fun x => (u x - g x) + (g x - g (x - y)) + (g (x - y) - u (x - y)))
        (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun x => (u x - g x) + (g x - g (x - y))) (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g (x - y) - u (x - y)) (ENNReal.ofReal p) volume := htri1
    _ ≤ (eLpNorm (u - g) (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - g (x - y)) (ENNReal.ofReal p) volume) +
        eLpNorm (u - g) (ENNReal.ofReal p) volume := by
        rw [hterm3]
        exact add_le_add htri2 le_rfl
    _ ≤ (η / 3 + η / 3) + η / 3 := add_le_add (add_le_add hgle hterm2) hgle
    _ = η := by
        have h3 : (3 : ENNReal) ≠ 0 := by norm_num
        have h3t : (3 : ENNReal) ≠ ⊤ := by norm_num
        have hsum : η / 3 + η / 3 + η / 3 = (3 : ENNReal) * (η / 3) := by ring
        rw [hsum, mul_comm, ENNReal.div_mul_cancel h3 h3t]

lemma tendsto_eLpNorm_sub_spatialConv {u : R3 → ℝ} {p : ℝ} (hp : 1 < p)
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    Tendsto (fun ε => eLpNorm (fun x => u x - spatialConv u ε x) (ENNReal.ofReal p) volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by field_simp; ring⟩
  set u' : R3 → ℝ := hu.1.mk u
  have hu'm : Measurable u' := hu.1.stronglyMeasurable_mk.measurable
  have hu'ae : u =ᵐ[volume] u' := hu.1.ae_eq_mk
  have hu'Lp : MemLp u' (ENNReal.ofReal p) volume := hu.ae_eq hu'ae
  set h : R3 → ℝ := fun y => (∫⁻ x : R3, ‖u' x - u' (x - y)‖ₑ ^ p).toReal
  have hmeas_H : Measurable (Function.uncurry fun x y : R3 => ‖u' x - u' (x - y)‖ₑ) :=
    ((hu'm.comp measurable_fst).sub (hu'm.comp (measurable_fst.sub measurable_snd))).enorm
  have hmeas_h : Measurable h := by
    have h1 : Measurable (fun y : R3 => ∫⁻ x : R3, ‖u' x - u' (x - y)‖ₑ ^ p) :=
      (hmeas_H.pow_const p).lintegral_prod_left'
    exact h1.ennreal_toReal
  have hfin_u' : ∫⁻ x : R3, ‖u' x‖ₑ ^ p < ⊤ := by
    have hlt := hu'Lp.2
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le] at hlt
    exact hlt
  have hbound_enn : ∀ y : R3,
      ∫⁻ x : R3, ‖u' x - u' (x - y)‖ₑ ^ p ≤ (2 * eLpNorm u' (ENNReal.ofReal p) volume) ^ p := by
    intro y
    have htri : eLpNorm (fun x => u' x - u' (x - y)) (ENNReal.ofReal p) volume ≤
        2 * eLpNorm u' (ENNReal.ofReal p) volume := by
      have h1 : eLpNorm (fun x => u' x - u' (x - y)) (ENNReal.ofReal p) volume ≤
          eLpNorm u' (ENNReal.ofReal p) volume +
            eLpNorm (fun x => u' (x - y)) (ENNReal.ofReal p) volume :=
        eLpNorm_sub_le hu'Lp.1
          (hu'Lp.1.comp_measurePreserving (mp_sub_right y)) hp1
      have h2 : eLpNorm (fun x => u' (x - y)) (ENNReal.ofReal p) volume =
          eLpNorm u' (ENNReal.ofReal p) volume :=
        eLpNorm_comp_measurePreserving hu'Lp.1 (mp_sub_right y)
      rw [h2, ← two_mul] at h1
      exact h1
    have hpow := ENNReal.rpow_le_rpow htri hp0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one] at hpow
    exact hpow
  have hbound_top : (2 * eLpNorm u' (ENNReal.ofReal p) volume) ^ p < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.mul_ne_top (by norm_num) hu'Lp.2.ne)
  have hbound_real : ∃ C : ℝ, ∀ y, |h y| ≤ C := by
    refine ⟨((2 * eLpNorm u' (ENNReal.ofReal p) volume) ^ p).toReal, fun y => ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hbound_top.ne (hbound_enn y)
  have h0 : Tendsto h (𝓝 0) (𝓝 0) := by
    have ht := tendsto_eLpNorm_sub_translate hp.le hu'Lp
    have ht_pow : Tendsto (fun y : R3 =>
        (eLpNorm (fun x => u' x - u' (x - y)) (ENNReal.ofReal p) volume) ^ p) (𝓝 0) (𝓝 0) := by
      have hcont := (ENNReal.continuous_rpow_const (y := p)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos hp0] at hcont
      exact hcont.comp ht
    have hEq : (fun y : R3 => (eLpNorm (fun x => u' x - u' (x - y)) (ENNReal.ofReal p) volume) ^ p) =
        (fun y : R3 => ∫⁻ x : R3, ‖u' x - u' (x - y)‖ₑ ^ p) := by
      ext y
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
    rw [hEq] at ht_pow
    simpa [Function.comp_def, h] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_pow
  have hint_zero : Tendsto (fun ε => ∫ y : R3, h y * gaussianKernel ε y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_mul_gaussianKernel hmeas_h hbound_real h0
  have hint_enn : Tendsto (fun ε => ENNReal.ofReal (∫ y : R3, h y * gaussianKernel ε y))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hint_zero
  have hint_rpow : Tendsto (fun ε => (ENNReal.ofReal (∫ y : R3, h y * gaussianKernel ε y)) ^ (1 / p))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at hcont
    exact hcont.comp hint_enn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hint_rpow
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hconv_eq : spatialConv u ε = spatialConv u' ε := by
    ext x; unfold spatialConv
    refine integral_congr_ae ?_
    filter_upwards [hu'ae] with y hy; rw [hy]
  have hsub_ae : (fun x => u x - spatialConv u ε x) =ᵐ[volume] (fun x => u' x - spatialConv u' ε x) := by
    rw [hconv_eq]
    filter_upwards [hu'ae] with x hx; rw [hx]
  rw [eLpNorm_congr_ae hsub_ae]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hlint_le : ∫⁻ x : R3, ‖u' x - spatialConv u' ε x‖ₑ ^ p ≤
      ∫⁻ y : R3, (∫⁻ x : R3, ‖u' x - u' (x - y)‖ₑ ^ p) * ENNReal.ofReal (gaussianKernel ε y) := by
    calc ∫⁻ x : R3, ‖u' x - spatialConv u' ε x‖ₑ ^ p
        ≤ ∫⁻ x : R3, (∫⁻ y : R3, ‖u' x - u' (x - y)‖ₑ * ENNReal.ofReal (gaussianKernel ε y)) ^ p := by
          refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp0.le
          have hdiff : u' x - spatialConv u' ε x =
              ∫ y : R3, (u' x - u' (x - y)) * gaussianKernel ε y := by
            rw [spatialConv_eq_sub]
            have hi1 : Integrable (fun y : R3 => u' x * gaussianKernel ε y) volume :=
              (integrable_gaussianKernel hε).const_mul (u' x)
            have hi2 : Integrable (fun y : R3 => u' (x - y) * gaussianKernel ε y) volume := by
              have h1 := integrable_mul_gaussianKernel_sub hε hp hu'Lp x
              have h2 := (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable h1
              simpa [Function.comp_def, sub_sub_cancel] using h2
            rw [show (fun y : R3 => (u' x - u' (x - y)) * gaussianKernel ε y) =
                (fun y => u' x * gaussianKernel ε y - u' (x - y) * gaussianKernel ε y) by
                ext y; ring]
            rw [integral_sub hi1 hi2, integral_const_mul, integral_gaussianKernel hε, mul_one]
          rw [hdiff]
          refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun y => ?_)
          rw [enorm_mul, Real.enorm_eq_ofReal (gaussianKernel_nonneg hε y)]
      _ ≤ ∫⁻ y : R3, (∫⁻ x : R3, ‖u' x - u' (x - y)‖ₑ ^ p) * ENNReal.ofReal (gaussianKernel ε y) :=
          lintegral_rpow_le_jensen_gaussianKernel hε hpq hmeas_H
  refine le_trans hlint_le ?_
  have hInt_h : Integrable (fun y : R3 => h y * gaussianKernel ε y) volume := by
    obtain ⟨C, hC⟩ := hbound_real
    refine ((integrable_gaussianKernel hε).const_mul C).mono'
      (hmeas_h.mul (measurable_gaussianKernel ε)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos hε y)]
    exact mul_le_mul_of_nonneg_right (hC y) (gaussianKernel_nonneg hε y)
  rw [ofReal_integral_eq_lintegral_ofReal hInt_h (Filter.Eventually.of_forall fun y =>
    mul_nonneg ENNReal.toReal_nonneg (gaussianKernel_nonneg hε y))]
  refine le_of_eq (lintegral_congr fun y => ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (lt_of_le_of_lt (hbound_enn y) hbound_top).ne]

/-! ### Stage 3: 3D Loomis-Whitney / Gagliardo-Nirenberg and Sobolev embedding W^{1, 12/5} ↪ L^{7/2} -/

lemma equivR3_symm_add_single_zero (a b c s : ℝ) :
    equivR3.symm (a, b, c) + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
      equivR3.symm (a + s, b, c) := by
  apply equivR3.injective
  rw [equivR3.apply_symm_apply, equivR3_apply]
  obtain ⟨h0, h1, h2⟩ := equivR3_symm_coord a b c
  simp [h0, h1, h2]

lemma equivR3_symm_add_single_one (a b c s : ℝ) :
    equivR3.symm (a, b, c) + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) =
      equivR3.symm (a, b + s, c) := by
  apply equivR3.injective
  rw [equivR3.apply_symm_apply, equivR3_apply]
  obtain ⟨h0, h1, h2⟩ := equivR3_symm_coord a b c
  simp [h0, h1, h2]

lemma equivR3_symm_add_single_two (a b c s : ℝ) :
    equivR3.symm (a, b, c) + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
      equivR3.symm (a, b, c + s) := by
  apply equivR3.injective
  rw [equivR3.apply_symm_apply, equivR3_apply]
  obtain ⟨h0, h1, h2⟩ := equivR3_symm_coord a b c
  simp [h0, h1, h2]

lemma equivR3_symm_eq_lincomb (p : ℝ × ℝ × ℝ) :
    equivR3.symm p =
      p.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      p.2.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      p.2.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  apply equivR3.injective
  rw [equivR3.apply_symm_apply, equivR3_apply]
  simp

lemma continuous_equivR3_symm : Continuous (equivR3.symm : ℝ × ℝ × ℝ → R3) := by
  have heq : (equivR3.symm : ℝ × ℝ × ℝ → R3) = fun p =>
      p.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      p.2.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      p.2.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := funext equivR3_symm_eq_lincomb
  rw [heq]; fun_prop

lemma hasDerivAt_shift {f : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt (fun s => f (t + s)) a 0) :
    HasDerivAt f a t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa using h

lemma ftc_le_lintegral_deriv {f f' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ t, R ≤ |t| → f t = 0)
    (hf'c : Continuous f')
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (a : ℝ) :
    ENNReal.ofReal (f a) ≤ ∫⁻ t : ℝ, ‖f' t‖ₑ := by
  by_cases ha : a ≤ -R
  · have hzero : f a = 0 := hsupp a (by rw [abs_of_nonpos (by linarith)]; linarith)
    simp [hzero]
  · push Not at ha
    have hfa : f a = ∫ t in (-R)..a, f' t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := f')
        (fun t _ => hderiv t) (hf'c.intervalIntegrable (-R) a)
      have hnegR : f (-R) = 0 := hsupp (-R) (by simp [abs_of_pos hR])
      linarith
    have hle : f a ≤ ∫ t in Set.Ioc (-R) a, ‖f' t‖ := by
      rw [hfa, intervalIntegral.integral_of_le ha.le]
      exact le_trans (le_abs_self _) (by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
    have hint : IntegrableOn (fun t => ‖f' t‖) (Set.Ioc (-R) a) volume :=
      (hf'c.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ENNReal.ofReal (f a)
        ≤ ENNReal.ofReal (∫ t in Set.Ioc (-R) a, ‖f' t‖) := ENNReal.ofReal_le_ofReal hle
      _ = ∫⁻ t in Set.Ioc (-R) a, ENNReal.ofReal ‖f' t‖ :=
          ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫⁻ t in Set.Ioc (-R) a, ‖f' t‖ₑ := by
          congr 1; ext t; rw [ofReal_norm]
      _ ≤ ∫⁻ t : ℝ, ‖f' t‖ₑ := setLIntegral_le_lintegral _ _

/-- 3D Loomis-Whitney / Gagliardo-Nirenberg inequality in `ENNReal` for compactly supported C¹ functions. -/
lemma loomis_whitney_R3 {v : R3 → ℝ} {dv : Fin 3 → R3 → ℝ}
    (_hv_nonneg : ∀ x, 0 ≤ v x)
    (hv_cont : Continuous v)
    (hv_supp : HasCompactSupport v)
    (hdv_cont : ∀ i, Continuous (dv i))
    (hdv : ∀ i x, HasDerivAt (fun s : ℝ => v (x + s • EuclideanSpace.single i 1)) (dv i x) 0) :
    ∫⁻ x : R3, ENNReal.ofReal (v x) ^ ((3 : ℝ) / 2) ≤
      (∫⁻ x : R3, ‖dv 0 x‖ₑ) ^ ((1 : ℝ) / 2) *
      (∫⁻ x : R3, ‖dv 1 x‖ₑ) ^ ((1 : ℝ) / 2) *
      (∫⁻ x : R3, ‖dv 2 x‖ₑ) ^ ((1 : ℝ) / 2) := by
  -- Find R > 0 such that v vanishes for ‖x‖ ≥ R
  obtain ⟨R0, hR0⟩ := hv_supp.isBounded.subset_closedBall (0 : R3)
  set R : ℝ := max R0 0 + 1
  have hRpos : 0 < R := by positivity
  have hv_zero : ∀ x : R3, R ≤ ‖x‖ → v x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hmem' := hR0 hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hmem'
    have : R0 < R := lt_of_le_of_lt (le_max_left R0 0) (lt_add_one _)
    linarith
  set V : ℝ → ℝ → ℝ → ℝ := fun a b c => v (equivR3.symm (a, b, c))
  set D : Fin 3 → ℝ → ℝ → ℝ → ℝ := fun i a b c => dv i (equivR3.symm (a, b, c))
  set F0 : ℝ → ℝ → ENNReal := fun b c => ∫⁻ a : ℝ, ‖D 0 a b c‖ₑ
  set F1 : ℝ → ℝ → ENNReal := fun a c => ∫⁻ b : ℝ, ‖D 1 a b c‖ₑ
  set F2 : ℝ → ℝ → ENNReal := fun a b => ∫⁻ c : ℝ, ‖D 2 a b c‖ₑ
  have hequiv_cont : Continuous (equivR3.symm : ℝ × ℝ × ℝ → R3) := continuous_equivR3_symm
  have hD_cont : ∀ i, Continuous (fun p : ℝ × ℝ × ℝ => D i p.1 p.2.1 p.2.2) :=
    fun i => (hdv_cont i).comp hequiv_cont
  have hD_meas : ∀ i, Measurable (fun p : ℝ × ℝ × ℝ => ‖D i p.1 p.2.1 p.2.2‖ₑ) :=
    fun i => (hD_cont i).measurable.enorm
  have hF0_meas : Measurable (fun q : ℝ × ℝ => F0 q.1 q.2) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => ‖dv 0 (equivR3.symm (p.2, p.1.1, p.1.2))‖ₑ) :=
      ((hdv_cont 0).comp (continuous_equivR3_symm.comp
        (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd)))).measurable.enorm
    exact hm.lintegral_prod_right'
  have hF1_meas : Measurable (fun q : ℝ × ℝ => F1 q.1 q.2) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => ‖dv 1 (equivR3.symm (p.1.1, p.2, p.1.2))‖ₑ) :=
      ((hdv_cont 1).comp (continuous_equivR3_symm.comp
        (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)))).measurable.enorm
    exact hm.lintegral_prod_right'
  have hF2_meas : Measurable (fun q : ℝ × ℝ => F2 q.1 q.2) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => ‖dv 2 (equivR3.symm (p.1.1, p.1.2, p.2))‖ₑ) :=
      ((hdv_cont 2).comp (continuous_equivR3_symm.comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))).measurable.enorm
    exact hm.lintegral_prod_right'
  -- Coordinate FTC bounds
  have hV_le0 : ∀ a b c, ENNReal.ofReal (V a b c) ≤ F0 b c := by
    intro a b c
    refine ftc_le_lintegral_deriv (f := fun t => V t b c) (f' := fun t => D 0 t b c)
      hRpos (fun t ht => ?_) ?_ (fun t => ?_) a
    · apply hv_zero
      have hsq : t ^ 2 ≤ ‖equivR3.symm (t, b, c)‖ ^ 2 := by
        rw [norm_sq_equivR3_symm]; nlinarith [sq_nonneg b, sq_nonneg c]
      have hle : |t| ≤ ‖equivR3.symm (t, b, c)‖ := by
        nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (equivR3.symm (t, b, c))]
      linarith
    · exact (hD_cont 0).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    · have h0 := hdv 0 (equivR3.symm (t, b, c))
      have h1 : (fun s => v (equivR3.symm (t, b, c) + s • EuclideanSpace.single 0 1)) =
          (fun s => V (t + s) b c) := by
        ext s; simp [V, equivR3_symm_add_single_zero]
      rw [h1] at h0
      exact hasDerivAt_shift h0
  have hV_le1 : ∀ a b c, ENNReal.ofReal (V a b c) ≤ F1 a c := by
    intro a b c
    refine ftc_le_lintegral_deriv (f := fun t => V a t c) (f' := fun t => D 1 a t c)
      hRpos (fun t ht => ?_) ?_ (fun t => ?_) b
    · apply hv_zero
      have hsq : t ^ 2 ≤ ‖equivR3.symm (a, t, c)‖ ^ 2 := by
        rw [norm_sq_equivR3_symm]; nlinarith [sq_nonneg a, sq_nonneg c]
      have hle : |t| ≤ ‖equivR3.symm (a, t, c)‖ := by
        nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (equivR3.symm (a, t, c))]
      linarith
    · exact (hD_cont 1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    · have h0 := hdv 1 (equivR3.symm (a, t, c))
      have h1 : (fun s => v (equivR3.symm (a, t, c) + s • EuclideanSpace.single 1 1)) =
          (fun s => V a (t + s) c) := by
        ext s; simp [V, equivR3_symm_add_single_one]
      rw [h1] at h0
      exact hasDerivAt_shift h0
  have hV_le2 : ∀ a b c, ENNReal.ofReal (V a b c) ≤ F2 a b := by
    intro a b c
    refine ftc_le_lintegral_deriv (f := fun t => V a b t) (f' := fun t => D 2 a b t)
      hRpos (fun t ht => ?_) ?_ (fun t => ?_) c
    · apply hv_zero
      have hsq : t ^ 2 ≤ ‖equivR3.symm (a, b, t)‖ ^ 2 := by
        rw [norm_sq_equivR3_symm]; nlinarith [sq_nonneg a, sq_nonneg b]
      have hle : |t| ≤ ‖equivR3.symm (a, b, t)‖ := by
        nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (equivR3.symm (a, b, t))]
      linarith
    · exact (hD_cont 2).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    · have h0 := hdv 2 (equivR3.symm (a, b, t))
      have h1 : (fun s => v (equivR3.symm (a, b, t) + s • EuclideanSpace.single 2 1)) =
          (fun s => V a b (t + s)) := by
        ext s; simp [V, equivR3_symm_add_single_two]
      rw [h1] at h0
      exact hasDerivAt_shift h0
  -- Pointwise bound: V^{3/2} ≤ F0^{1/2} * F1^{1/2} * F2^{1/2}
  have hpt : ∀ a b c, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2) ≤
      F0 b c ^ ((1 : ℝ) / 2) * (F1 a c ^ ((1 : ℝ) / 2) * F2 a b ^ ((1 : ℝ) / 2)) := by
    intro a b c
    have hsplit : ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2) =
        ENNReal.ofReal (V a b c) ^ ((1 : ℝ) / 2) *
          (ENNReal.ofReal (V a b c) ^ ((1 : ℝ) / 2) * ENNReal.ofReal (V a b c) ^ ((1 : ℝ) / 2)) := by
      by_cases h0 : ENNReal.ofReal (V a b c) = 0
      · simp [h0, ENNReal.zero_rpow_of_pos]
      · rw [← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top,
          ← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top]
        congr 1; norm_num
    rw [hsplit]
    gcongr
    · exact hV_le0 a b c
    · exact hV_le1 a b c
    · exact hV_le2 a b c
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  -- Step 1: Integrate in a
  have hstep1 : ∀ b c, ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2) ≤
      F0 b c ^ ((1 : ℝ) / 2) *
        (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
        (∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) := by
    intro b c
    have hm1 : Measurable (fun a : ℝ => F1 a c ^ ((1 : ℝ) / 2)) :=
      (hF1_meas.comp (measurable_id.prodMk measurable_const)).pow_const _
    have hm2 : Measurable (fun a : ℝ => F2 a b ^ ((1 : ℝ) / 2)) :=
      (hF2_meas.comp (measurable_id.prodMk measurable_const)).pow_const _
    calc ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2)
        ≤ ∫⁻ a : ℝ, F0 b c ^ ((1 : ℝ) / 2) * (F1 a c ^ ((1 : ℝ) / 2) * F2 a b ^ ((1 : ℝ) / 2)) :=
          lintegral_mono fun a => hpt a b c
      _ = F0 b c ^ ((1 : ℝ) / 2) * ∫⁻ a : ℝ, F1 a c ^ ((1 : ℝ) / 2) * F2 a b ^ ((1 : ℝ) / 2) :=
          lintegral_const_mul _ (hm1.mul hm2)
      _ ≤ F0 b c ^ ((1 : ℝ) / 2) *
            ((∫⁻ a : ℝ, (F1 a c ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
             (∫⁻ a : ℝ, (F2 a b ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22 hm1.aemeasurable hm2.aemeasurable
      _ = F0 b c ^ ((1 : ℝ) / 2) *
            (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
            (∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) := by
          simp_rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
          ring
  -- Step 2: Integrate in b
  have hstep2 : ∀ c, ∫⁻ b : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2) ≤
      (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
        (∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2) *
        (∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) := by
    intro c
    have hm0 : Measurable (fun b : ℝ => F0 b c ^ ((1 : ℝ) / 2)) :=
      (hF0_meas.comp (measurable_id.prodMk measurable_const)).pow_const _
    have hm2 : Measurable (fun b : ℝ => (∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2)) :=
      (hF2_meas.lintegral_prod_left').pow_const _
    calc ∫⁻ b : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2)
        ≤ ∫⁻ b : ℝ, (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
            (F0 b c ^ ((1 : ℝ) / 2) * (∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2)) := by
          refine lintegral_mono fun b => ?_
          calc ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2)
              ≤ F0 b c ^ ((1 : ℝ) / 2) * (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
                  (∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) := hstep1 b c
            _ = _ := by ring
      _ = (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
            ∫⁻ b : ℝ, F0 b c ^ ((1 : ℝ) / 2) * (∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) :=
          lintegral_const_mul _ (hm0.mul hm2)
      _ ≤ (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
            ((∫⁻ b : ℝ, (F0 b c ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
             (∫⁻ b : ℝ, ((∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22 hm0.aemeasurable hm2.aemeasurable
      _ = (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
            (∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2) *
            (∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) := by
          simp_rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
          ring
  -- Step 3: Integrate in c
  have hstep3 : ∫⁻ c : ℝ, ∫⁻ b : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2) ≤
      (∫⁻ c : ℝ, ∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2) *
      (∫⁻ c : ℝ, ∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
      (∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) := by
    have hm1 : Measurable (fun c : ℝ => (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2)) :=
      (hF1_meas.lintegral_prod_left').pow_const _
    have hm0 : Measurable (fun c : ℝ => (∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2)) :=
      (hF0_meas.lintegral_prod_left').pow_const _
    calc ∫⁻ c : ℝ, ∫⁻ b : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2)
        ≤ ∫⁻ c : ℝ, (∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) *
            ((∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) * (∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2)) := by
          refine lintegral_mono fun c => ?_
          calc ∫⁻ b : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2)
              ≤ (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) * (∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2) *
                  (∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) := hstep2 c
            _ = _ := by ring
      _ = (∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) *
            ∫⁻ c : ℝ, (∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) * (∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2) :=
          lintegral_const_mul _ (hm1.mul hm0)
      _ ≤ (∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) *
            ((∫⁻ c : ℝ, ((∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
             (∫⁻ c : ℝ, ((∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22 hm1.aemeasurable hm0.aemeasurable
      _ = (∫⁻ c : ℝ, ∫⁻ b : ℝ, F0 b c) ^ ((1 : ℝ) / 2) *
          (∫⁻ c : ℝ, ∫⁻ a : ℝ, F1 a c) ^ ((1 : ℝ) / 2) *
          (∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b) ^ ((1 : ℝ) / 2) := by
          simp_rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
          ring
  -- Convert iterated integrals back to R3 via measurePreserving_equivR3
  have hLHS : ∫⁻ x : R3, ENNReal.ofReal (v x) ^ ((3 : ℝ) / 2) =
      ∫⁻ c : ℝ, ∫⁻ b : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (V a b c) ^ ((3 : ℝ) / 2) := by
    rw [← measurePreserving_equivR3.symm.lintegral_comp_emb equivR3.symm.measurableEmbedding]
    have hVm : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (V p.1 p.2.1 p.2.2) ^ ((3 : ℝ) / 2)) :=
      ((hv_cont.comp hequiv_cont).measurable.ennreal_ofReal).pow_const _
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hVm.aemeasurable]
    rw [Measure.volume_eq_prod, lintegral_prod_symm _
      (hVm.lintegral_prod_left').aemeasurable]
  have hI0 : ∫⁻ c : ℝ, ∫⁻ b : ℝ, F0 b c = ∫⁻ x : R3, ‖dv 0 x‖ₑ := by
    rw [← measurePreserving_equivR3.symm.lintegral_comp_emb equivR3.symm.measurableEmbedding]
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hD_meas 0).aemeasurable]
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ ((hD_meas 0).lintegral_prod_left').aemeasurable]
  have hI1 : ∫⁻ c : ℝ, ∫⁻ a : ℝ, F1 a c = ∫⁻ x : R3, ‖dv 1 x‖ₑ := by
    rw [← measurePreserving_equivR3.symm.lintegral_comp_emb equivR3.symm.measurableEmbedding]
    rw [Measure.volume_eq_prod, lintegral_prod _ (hD_meas 1).aemeasurable]
    have hinner : ∀ a : ℝ, ∫⁻ q : ℝ × ℝ, ‖D 1 a q.1 q.2‖ₑ = ∫⁻ c : ℝ, F1 a c := by
      intro a
      have hm1_a : Measurable (fun q : ℝ × ℝ => ‖D 1 a q.1 q.2‖ₑ) :=
        ((hdv_cont 1).comp (continuous_equivR3_symm.comp
          (continuous_const.prodMk continuous_id))).measurable.enorm
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm1_a.aemeasurable]
    simp_rw [hinner]
    rw [← lintegral_prod _ hF1_meas.aemeasurable, lintegral_prod_symm _ hF1_meas.aemeasurable]
  have hI2 : ∫⁻ b : ℝ, ∫⁻ a : ℝ, F2 a b = ∫⁻ x : R3, ‖dv 2 x‖ₑ := by
    rw [← measurePreserving_equivR3.symm.lintegral_comp_emb equivR3.symm.measurableEmbedding]
    rw [Measure.volume_eq_prod, lintegral_prod _ (hD_meas 2).aemeasurable]
    have hinner : ∀ a : ℝ, ∫⁻ q : ℝ × ℝ, ‖D 2 a q.1 q.2‖ₑ = ∫⁻ b : ℝ, F2 a b := by
      intro a
      have hm2_a : Measurable (fun q : ℝ × ℝ => ‖D 2 a q.1 q.2‖ₑ) :=
        ((hdv_cont 2).comp (continuous_equivR3_symm.comp
          (continuous_const.prodMk continuous_id))).measurable.enorm
      rw [Measure.volume_eq_prod, lintegral_prod _ hm2_a.aemeasurable]
    simp_rw [hinner]
    rw [← lintegral_prod _ hF2_meas.aemeasurable, lintegral_prod_symm _ hF2_meas.aemeasurable]
  rw [hLHS, ← hI0, ← hI1, ← hI2]
  exact hstep3

lemma hasDerivAt_sq_rpow_six_fifths (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s ^ 2) ^ ((6 : ℝ) / 5))
      ((12 : ℝ) / 5 * t * (t ^ 2) ^ ((1 : ℝ) / 5)) t := by
  by_cases ht : t = 0
  · subst ht
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : ((0 : ℝ) ^ 2) ^ ((6 : ℝ) / 5) = 0 := by
      rw [zero_pow (by norm_num), Real.zero_rpow (by norm_num)]
    simp only [zero_add, h0, sub_zero, mul_zero, zero_mul, smul_eq_mul]
    have hle : ∀ s : ℝ, ‖s⁻¹ * ((s ^ 2) ^ ((6 : ℝ) / 5))‖ ≤ |s| ^ ((7 : ℝ) / 5) := by
      intro s
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg s) _)]
      by_cases hs : s = 0
      · simp [hs, Real.zero_rpow (by norm_num : ((6 : ℝ) / 5) ≠ 0),
          Real.zero_rpow (by norm_num : ((7 : ℝ) / 5) ≠ 0)]
      · have hspos : 0 < |s| := abs_pos.mpr hs
        have hsq : (s ^ 2) ^ ((6 : ℝ) / 5) = |s| ^ ((12 : ℝ) / 5) := by
          rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul hspos.le]; norm_num
        rw [hsq, inv_mul_eq_div]
        have hdiv : |s| ^ ((12 : ℝ) / 5) / |s| = |s| ^ ((7 : ℝ) / 5) := by
          rw [← Real.rpow_sub_one hspos.ne']; norm_num
        rw [hdiv]
    refine squeeze_zero_norm (fun s => hle s) ?_
    have hcont : Continuous (fun s : ℝ => |s| ^ ((7 : ℝ) / 5)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))
    have ht0 : Tendsto (fun s : ℝ => |s| ^ ((7 : ℝ) / 5)) (𝓝[≠] 0) (𝓝 (|0| ^ ((7 : ℝ) / 5))) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by norm_num : ((7 : ℝ) / 5) ≠ 0)] using ht0
  · have hpos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h3 := h1.rpow_const (Or.inl hpos.ne') (p := ((6 : ℝ) / 5))
    convert h3 using 1
    rw [show (6 : ℝ) / 5 - 1 = 1 / 5 by norm_num]; ring

/-- One-shot 3D Sobolev bound: for compactly supported C¹ `u`,
`∫⁻ |u|^{18/5} ≤ C * (∫⁻ |u|^{12/5})^{7/8} * ∏_i (∫⁻ |∂_i u|^{12/5})^{5/24}`. -/
lemma sobolev_18_5_of_compact_c1 {u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (hu_cont : Continuous u)
    (hu_supp : HasCompactSupport u)
    (hdu_cont : ∀ i, Continuous (du i))
    (hdu : ∀ i x, HasDerivAt (fun s : ℝ => u (x + s • EuclideanSpace.single i 1)) (du i x) 0) :
    ∫⁻ x : R3, ‖u x‖ₑ ^ ((18 : ℝ) / 5) ≤
      (ENNReal.ofReal ((12 : ℝ) / 5) *
        (∫⁻ x : R3, ‖u x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((7 : ℝ) / 12)) ^ ((3 : ℝ) / 2) *
      ((∫⁻ x : R3, ‖du 0 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) *
       (∫⁻ x : R3, ‖du 1 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) *
       (∫⁻ x : R3, ‖du 2 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24)) := by
  set v : R3 → ℝ := fun x => (u x ^ 2) ^ ((6 : ℝ) / 5)
  set dv : Fin 3 → R3 → ℝ := fun i x => (12 : ℝ) / 5 * u x * (u x ^ 2) ^ ((1 : ℝ) / 5) * du i x
  have hv_nonneg : ∀ x, 0 ≤ v x := fun x => Real.rpow_nonneg (sq_nonneg _) _
  have hv_cont : Continuous v :=
    (hu_cont.pow 2).rpow_const (fun _ => Or.inr (by norm_num))
  have hv_supp : HasCompactSupport v :=
    hu_supp.comp_left (g := fun s : ℝ => (s ^ 2) ^ ((6 : ℝ) / 5)) (by
      rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), Real.zero_rpow (by norm_num : ((6 : ℝ) / 5) ≠ 0)])
  have hdv_cont : ∀ i, Continuous (dv i) := fun i =>
    ((continuous_const.mul hu_cont).mul
      ((hu_cont.pow 2).rpow_const (fun _ => Or.inr (by norm_num)))).mul (hdu_cont i)
  have hdv : ∀ i x, HasDerivAt (fun s : ℝ => v (x + s • EuclideanSpace.single i 1)) (dv i x) 0 := by
    intro i x
    have hcomp := (hasDerivAt_sq_rpow_six_fifths (u (x + (0 : ℝ) • EuclideanSpace.single i 1))).comp
      (0 : ℝ) (hdu i x)
    simpa [Function.comp_def, v, dv, zero_smul, add_zero] using hcomp
  have hlw := loomis_whitney_R3 hv_nonneg hv_cont hv_supp hdv_cont hdv
  have hLHS : ∫⁻ x : R3, ENNReal.ofReal (v x) ^ ((3 : ℝ) / 2) =
      ∫⁻ x : R3, ‖u x‖ₑ ^ ((18 : ℝ) / 5) := by
    congr 1; ext x
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (hv_nonneg x) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    dsimp only [v]
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  rw [hLHS] at hlw
  -- Bound each ∫⁻ ‖dv i x‖ₑ by Hölder (12/7, 12/5)
  have hpq : ((12 : ℝ) / 7).HolderConjugate ((12 : ℝ) / 5) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hbound_i : ∀ i : Fin 3,
      ∫⁻ x : R3, ‖dv i x‖ₑ ≤
        ENNReal.ofReal ((12 : ℝ) / 5) *
        (∫⁻ x : R3, ‖u x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((7 : ℝ) / 12) *
        (∫⁻ x : R3, ‖du i x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 12) := by
    intro i
    have hpt : ∀ x : R3, ‖dv i x‖ₑ =
        ENNReal.ofReal ((12 : ℝ) / 5) * (‖u x‖ₑ ^ ((7 : ℝ) / 5) * ‖du i x‖ₑ) := by
      intro x
      dsimp only [dv]
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 5),
        abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      have h75 : |u x| * (u x ^ 2) ^ ((1 : ℝ) / 5) = |u x| ^ ((7 : ℝ) / 5) := by
        by_cases hu0 : u x = 0
        · simp [hu0, Real.zero_rpow (by norm_num : ((7 : ℝ) / 5) ≠ 0)]
        · have hpos : 0 < |u x| := abs_pos.mpr hu0
          have h25 : (u x ^ 2) ^ ((1 : ℝ) / 5) = |u x| ^ ((2 : ℝ) / 5) := by
            rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
          rw [h25, ← Real.rpow_one_add' hpos.le (by norm_num)]
          norm_num
      rw [mul_assoc, mul_assoc, ← mul_assoc |u x|, h75]
    simp_rw [hpt]
    have hmeas_prod : Measurable (fun x : R3 => ‖u x‖ₑ ^ ((7 : ℝ) / 5) * ‖du i x‖ₑ) :=
      (hu_cont.measurable.enorm.pow_const ((7 : ℝ) / 5)).mul (hdu_cont i).measurable.enorm
    rw [lintegral_const_mul _ hmeas_prod, mul_assoc]
    gcongr
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      (hu_cont.measurable.enorm.pow_const ((7 : ℝ) / 5)).aemeasurable
      (hdu_cont i).measurable.enorm.aemeasurable
    have hexp : (fun x : R3 => (‖u x‖ₑ ^ ((7 : ℝ) / 5)) ^ ((12 : ℝ) / 7)) =
        (fun x : R3 => ‖u x‖ₑ ^ ((12 : ℝ) / 5)) := by
      ext x; rw [← ENNReal.rpow_mul]; norm_num
    rw [hexp] at hhol
    simpa only [Pi.mul_apply, show (1 : ℝ) / ((12 : ℝ) / 7) = 7 / 12 by norm_num,
      show (1 : ℝ) / ((12 : ℝ) / 5) = 5 / 12 by norm_num] using hhol
  set A := ENNReal.ofReal ((12 : ℝ) / 5) * (∫⁻ x : R3, ‖u x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((7 : ℝ) / 12)
  have hpow_i : ∀ i : Fin 3,
      (∫⁻ x : R3, ‖dv i x‖ₑ) ^ ((1 : ℝ) / 2) ≤
        A ^ ((1 : ℝ) / 2) * (∫⁻ x : R3, ‖du i x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) := by
    intro i
    calc (∫⁻ x : R3, ‖dv i x‖ₑ) ^ ((1 : ℝ) / 2)
        ≤ (A * (∫⁻ x : R3, ‖du i x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 12)) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow (hbound_i i) (by norm_num)
      _ = A ^ ((1 : ℝ) / 2) * (∫⁻ x : R3, ‖du i x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
  calc ∫⁻ x : R3, ‖u x‖ₑ ^ ((18 : ℝ) / 5)
      ≤ (∫⁻ x : R3, ‖dv 0 x‖ₑ) ^ ((1 : ℝ) / 2) *
        (∫⁻ x : R3, ‖dv 1 x‖ₑ) ^ ((1 : ℝ) / 2) *
        (∫⁻ x : R3, ‖dv 2 x‖ₑ) ^ ((1 : ℝ) / 2) := hlw
    _ ≤ (A ^ ((1 : ℝ) / 2) * (∫⁻ x : R3, ‖du 0 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24)) *
        (A ^ ((1 : ℝ) / 2) * (∫⁻ x : R3, ‖du 1 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24)) *
        (A ^ ((1 : ℝ) / 2) * (∫⁻ x : R3, ‖du 2 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24)) := by
        gcongr
        · exact hpow_i 0
        · exact hpow_i 1
        · exact hpow_i 2
    _ = (A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 2)) *
        ((∫⁻ x : R3, ‖du 0 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) *
         (∫⁻ x : R3, ‖du 1 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) *
         (∫⁻ x : R3, ‖du 2 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24)) := by ring
    _ = A ^ ((3 : ℝ) / 2) *
        ((∫⁻ x : R3, ‖du 0 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) *
         (∫⁻ x : R3, ‖du 1 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) *
         (∫⁻ x : R3, ‖du 2 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24)) := by
        congr 1
        by_cases hA0 : A = 0
        · simp [hA0, ENNReal.zero_rpow_of_pos]
        · by_cases hAt : A = ⊤
          · simp [hAt, ENNReal.top_rpow_of_pos]
          · rw [← ENNReal.rpow_add _ _ hA0 hAt, ← ENNReal.rpow_add _ _ hA0 hAt]
            congr 1; norm_num

/-! ### Smooth cutoffs, Gaussian derivatives, and `W^{1, 12/5} ↪ L^{7/2}` -/

noncomputable def bump0 : ContDiffBump (0 : R3) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def bumpR (R : ℝ) (x : R3) : ℝ :=
  bump0 ((1 / R) • x)

lemma bumpR_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpR R) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => (1 / R) • x) := by fun_prop
  exact (bump0.contDiff (n := (⊤ : ℕ∞))).comp hsm

lemma bumpR_continuous (R : ℝ) : Continuous (bumpR R) :=
  (bumpR_contDiff R).continuous

lemma bumpR_hasCompactSupport {R : ℝ} (hR : 0 < R) : HasCompactSupport (bumpR R) := by
  have hne : (1 / R : ℝ) ≠ 0 := by positivity
  have h := bump0.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (1 / R) hne)
  have heq : (bump0 : R3 → ℝ) ∘ ⇑(Homeomorph.smulOfNeZero (1 / R) hne) = bumpR R := rfl
  rwa [heq] at h

lemma bumpR_nonneg (R : ℝ) (x : R3) : 0 ≤ bumpR R x :=
  bump0.nonneg

lemma bumpR_le_one (R : ℝ) (x : R3) : bumpR R x ≤ 1 :=
  bump0.le_one

lemma bumpR_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) :
    bumpR R x = 1 := by
  apply bump0.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [one_div, inv_mul_le_iff₀ hR]
  simpa [bump0] using hx

lemma fderiv_bumpR (R : ℝ) (x v : R3) :
    fderiv ℝ (bumpR R) x v = (1 / R) * fderiv ℝ bump0 ((1 / R) • x) v := by
  have hd1 : HasFDerivAt (fun y : R3 => (1 / R) • y)
      ((1 / R) • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul (1 / R)
  have hd2 : HasFDerivAt (bump0 : R3 → ℝ) (fderiv ℝ (bump0 : R3 → ℝ) ((1 / R) • x)) ((1 / R) • x) :=
    ((bump0.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (bumpR R)
      ((fderiv ℝ (bump0 : R3 → ℝ) ((1 / R) • x)).comp ((1 / R) • ContinuousLinearMap.id ℝ R3)) x :=
    hd2.comp x hd1
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

lemma fderiv_bumpR_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℝ), 0 < R → ∀ (x : R3) (i : Fin 3),
      ‖fderiv ℝ (bumpR R) x (EuclideanSpace.single i 1)‖ ≤ M / R := by
  have hcont : Continuous (fderiv ℝ (bump0 : R3 → ℝ)) :=
    (bump0.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  have hsupp : HasCompactSupport (fderiv ℝ (bump0 : R3 → ℝ)) :=
    bump0.hasCompactSupport.fderiv ℝ
  obtain ⟨M0, hM0⟩ := hsupp.exists_bound_of_continuous hcont
  refine ⟨max M0 0, le_max_right _ _, fun R hR x i => ?_⟩
  rw [fderiv_bumpR, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / R)]
  have h1 : |fderiv ℝ (bump0 : R3 → ℝ) ((1 / R) • x) (EuclideanSpace.single i 1)| ≤ max M0 0 := by
    calc |fderiv ℝ (bump0 : R3 → ℝ) ((1 / R) • x) (EuclideanSpace.single i 1)|
        = ‖fderiv ℝ (bump0 : R3 → ℝ) ((1 / R) • x) (EuclideanSpace.single i 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (bump0 : R3 → ℝ) ((1 / R) • x)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M0 * 1 := by
          have hnorm1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
            rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
          rw [hnorm1]
          exact mul_le_mul_of_nonneg_right (hM0 _) zero_le_one
      _ ≤ max M0 0 := by rw [mul_one]; exact le_max_left _ _
  calc (1 / R) * |fderiv ℝ (bump0 : R3 → ℝ) ((1 / R) • x) (EuclideanSpace.single i 1)|
      ≤ (1 / R) * max M0 0 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = max M0 0 / R := by ring

lemma contDiff_gaussianKernel {δ : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (gaussianKernel δ) := by
  have heq : gaussianKernel δ = fun x : R3 =>
      (Real.pi * δ) ^ (-(3 : ℝ) / 2) * Real.exp (-(@inner ℝ R3 _ x x) / δ) := by
    ext x
    unfold gaussianKernel
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul
    (((((contDiff_id.inner ℝ contDiff_id).neg).div_const δ)).exp)

lemma norm_sq_add_smul_single (x : R3) (i : Fin 3) (s : ℝ) :
    ‖x + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * s + s ^ 2 := by
  rw [norm_sq_R3, norm_sq_R3]
  fin_cases i <;> simp <;> ring

lemma hasDerivAt_gaussianKernel_axis {δ : ℝ} (x : R3) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => gaussianKernel δ (x + s • EuclideanSpace.single i 1))
      (-(2 * x i / δ) * gaussianKernel δ x) 0 := by
  have heq : (fun s : ℝ => gaussianKernel δ (x + s • EuclideanSpace.single i 1)) =
      (fun s : ℝ => (Real.pi * δ) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(‖x‖ ^ 2 + 2 * x i * s + s ^ 2) / δ)) := by
    ext s; unfold gaussianKernel; rw [norm_sq_add_smul_single]
  rw [heq]
  have hd1 : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + 2 * x i * s + s ^ 2) (2 * x i) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + 2 * x i * s) (2 * x i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x i)).const_add (‖x‖ ^ 2)
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact (h0.add hp).congr_deriv (add_zero _)
  have hd2 : HasDerivAt (fun s : ℝ => -(‖x‖ ^ 2 + 2 * x i * s + s ^ 2) / δ)
      (-(2 * x i) / δ) 0 :=
    (hd1.neg).div_const δ
  have hd3 := (hd2.exp).const_mul ((Real.pi * δ) ^ (-(3 : ℝ) / 2))
  exact hd3.congr_deriv (by unfold gaussianKernel; simp; ring)

lemma fderiv_gaussianKernel_sub {δ : ℝ} (x y : R3) (i : Fin 3) :
    fderiv ℝ (fun z : R3 => gaussianKernel δ (x - z)) y (EuclideanSpace.single i 1) =
      (2 * (x - y) i / δ) * gaussianKernel δ (x - y) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z : R3 => gaussianKernel δ (x - z)) :=
    contDiff_gaussianKernel.comp (contDiff_const.sub contDiff_id)
  have hfd : HasFDerivAt (fun z : R3 => gaussianKernel δ (x - z))
      (fderiv ℝ (fun z : R3 => gaussianKernel δ (x - z)) y) (y + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa [zero_smul, add_zero] using (hcd.differentiable (by simp) y).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => y + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
    simpa using h1
  have hd1 : HasDerivAt (fun s : ℝ => gaussianKernel δ (x - (y + s • EuclideanSpace.single i 1)))
      (fderiv ℝ (fun z : R3 => gaussianKernel δ (x - z)) y (EuclideanSpace.single i 1)) 0 := by
    simpa [Function.comp_def] using hfd.comp_hasDerivAt (0 : ℝ) hline
  have hd2 : HasDerivAt (fun s : ℝ => gaussianKernel δ (x - (y + s • EuclideanSpace.single i 1)))
      ((2 * (x - y) i / δ) * gaussianKernel δ (x - y)) 0 := by
    have hsub : (fun s : ℝ => gaussianKernel δ (x - (y + s • EuclideanSpace.single i 1))) =
        (fun s : ℝ => gaussianKernel δ ((x - y) + (-s) • EuclideanSpace.single i 1)) := by
      ext s; congr 1; rw [neg_smul]; abel
    rw [hsub]
    have h0' : HasDerivAt (fun s : ℝ => gaussianKernel δ ((x - y) + s • EuclideanSpace.single i 1))
        (-(2 * (x - y) i / δ) * gaussianKernel δ (x - y)) (-(0 : ℝ)) := by
      simpa [neg_zero] using hasDerivAt_gaussianKernel_axis (δ := δ) (x - y) i
    have hcomp := h0'.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
    have hval : -(2 * (x - y) i / δ) * gaussianKernel δ (x - y) * -1 =
        (2 * (x - y) i / δ) * gaussianKernel δ (x - y) := by ring
    simpa [Function.comp_def, hval] using hcomp
  exact hd1.unique hd2

lemma abs_coord_le_norm (z : R3) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

lemma gaussianKernel_deriv_dom {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : R3) (i : Fin 3) (s : ℝ), |s| ≤ 1 →
      ‖-(2 * (w + s • EuclideanSpace.single i (1 : ℝ)) i / δ) *
          gaussianKernel δ (w + s • EuclideanSpace.single i (1 : ℝ))‖ ≤
        C * gaussianKernel (4 * δ) w := by
  set C : ℝ := (2 / δ) * (Real.pi * δ) ^ (-(3 : ℝ) / 2) * Real.exp (1 / δ) *
      (4 * δ + 2) * (Real.pi * (4 * δ)) ^ ((3 : ℝ) / 2)
  refine ⟨C, by positivity, fun w i s hs => ?_⟩
  set z : R3 := w + s • EuclideanSpace.single i (1 : ℝ)
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos hδ,
    abs_of_pos (gaussianKernel_pos hδ _)]
  have hnorm_e : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
  have hnorm_s : ‖s • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, hnorm_e, mul_one]; exact hs
  have hcoord : |z i| ≤ ‖w‖ + 1 :=
    le_trans (abs_coord_le_norm z i) (le_trans (norm_add_le _ _) (add_le_add le_rfl hnorm_s))
  have hsq_lb : ‖w‖ ^ 2 / 2 - 1 ≤ ‖z‖ ^ 2 := by
    have htri : ‖w‖ ≤ ‖z‖ + 1 := by
      have : w = z - s • EuclideanSpace.single i (1 : ℝ) := by dsimp only [z]; abel
      calc ‖w‖ = ‖z - s • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← this]
        _ ≤ ‖z‖ + ‖s • EuclideanSpace.single i (1 : ℝ)‖ := norm_sub_le _ _
        _ ≤ ‖z‖ + 1 := add_le_add le_rfl hnorm_s
    nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg w, norm_nonneg z]
  have hexp_le : Real.exp (-(‖z‖ ^ 2) / δ) ≤
      Real.exp (1 / δ) * Real.exp (-(‖w‖ ^ 2) / (2 * δ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiv : (-(‖z‖ ^ 2)) / δ ≤ (-(‖w‖ ^ 2 / 2 - 1)) / δ :=
      div_le_div_of_nonneg_right (neg_le_neg hsq_lb) hδ.le
    calc -(‖z‖ ^ 2) / δ
        ≤ -(‖w‖ ^ 2 / 2 - 1) / δ := hdiv
      _ = 1 / δ + -(‖w‖ ^ 2) / (2 * δ) := by ring
  have hpoly : (‖w‖ + 1) ≤ (4 * δ + 2) * Real.exp (‖w‖ ^ 2 / (4 * δ)) := by
    have h1 : ‖w‖ + 1 ≤ ‖w‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖w‖ - 1 / 2)]
    have h2 : ‖w‖ ^ 2 / (4 * δ) ≤ Real.exp (‖w‖ ^ 2 / (4 * δ)) :=
      le_trans (by linarith) (Real.add_one_le_exp (‖w‖ ^ 2 / (4 * δ)))
    have h3 : ‖w‖ ^ 2 ≤ (4 * δ) * Real.exp (‖w‖ ^ 2 / (4 * δ)) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * δ)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have h4 : (1 : ℝ) ≤ Real.exp (‖w‖ ^ 2 / (4 * δ)) :=
      Real.one_le_exp (by positivity)
    nlinarith
  have hcomb : (‖w‖ + 1) * Real.exp (-(‖w‖ ^ 2) / (2 * δ)) ≤
      (4 * δ + 2) * Real.exp (-(‖w‖ ^ 2) / (4 * δ)) := by
    calc (‖w‖ + 1) * Real.exp (-(‖w‖ ^ 2) / (2 * δ))
        ≤ (4 * δ + 2) * Real.exp (‖w‖ ^ 2 / (4 * δ)) * Real.exp (-(‖w‖ ^ 2) / (2 * δ)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (4 * δ + 2) * Real.exp (-(‖w‖ ^ 2) / (4 * δ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hG4 : Real.exp (-(‖w‖ ^ 2) / (4 * δ)) =
      (Real.pi * (4 * δ)) ^ ((3 : ℝ) / 2) * gaussianKernel (4 * δ) w := by
    unfold gaussianKernel
    rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < Real.pi * (4 * δ))]
    norm_num
  have habs2 : |2 * z i| ≤ 2 * (‖w‖ + 1) := by
    rw [abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left hcoord zero_le_two
  unfold gaussianKernel
  calc |2 * z i| / δ * ((Real.pi * δ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / δ))
      ≤ (2 * (‖w‖ + 1)) / δ *
        ((Real.pi * δ) ^ (-(3 : ℝ) / 2) * (Real.exp (1 / δ) * Real.exp (-(‖w‖ ^ 2) / (2 * δ)))) := by
        gcongr
    _ = (2 / δ) * (Real.pi * δ) ^ (-(3 : ℝ) / 2) * Real.exp (1 / δ) *
        ((‖w‖ + 1) * Real.exp (-(‖w‖ ^ 2) / (2 * δ))) := by ring
    _ ≤ (2 / δ) * (Real.pi * δ) ^ (-(3 : ℝ) / 2) * Real.exp (1 / δ) *
        ((4 * δ + 2) * Real.exp (-(‖w‖ ^ 2) / (4 * δ))) := by gcongr
    _ = C * gaussianKernel (4 * δ) w := by
        rw [hG4]; dsimp only [C]; ring

lemma continuous_spatialConv {u : R3 → ℝ} {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p)
    (hu : MemLp u (ENNReal.ofReal p) volume) : Continuous (spatialConv u δ) := by
  rw [continuous_iff_continuousAt]
  intro x0
  have hbound_dom : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : R3), ‖x - x0‖ ≤ 1 →
      ‖u y * gaussianKernel δ (x - y)‖ ≤ C * |u y| * gaussianKernel (4 * δ) (x0 - y) := by
    set C : ℝ := (Real.pi * δ) ^ (-(3 : ℝ) / 2) * Real.exp (1 / δ) *
        (Real.pi * (4 * δ)) ^ ((3 : ℝ) / 2)
    refine ⟨C, by positivity, fun x y hx => ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos hδ _)]
    have hsq_lb : ‖x0 - y‖ ^ 2 / 2 - 1 ≤ ‖x - y‖ ^ 2 := by
      have htri : ‖x0 - y‖ ≤ ‖x - y‖ + 1 := by
        have : x0 - y = (x - y) - (x - x0) := by abel
        calc ‖x0 - y‖ = ‖(x - y) - (x - x0)‖ := by rw [← this]
          _ ≤ ‖x - y‖ + ‖x - x0‖ := norm_sub_le _ _
          _ ≤ ‖x - y‖ + 1 := add_le_add le_rfl hx
      nlinarith [sq_nonneg (‖x - y‖ - 1), norm_nonneg (x0 - y), norm_nonneg (x - y)]
    have hexp : Real.exp (-(‖x - y‖ ^ 2) / δ) ≤
        Real.exp (1 / δ) * Real.exp (-(‖x0 - y‖ ^ 2) / (4 * δ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -(‖x - y‖ ^ 2) / δ ≤ -(‖x0 - y‖ ^ 2 / 2 - 1) / δ :=
        div_le_div_of_nonneg_right (neg_le_neg hsq_lb) hδ.le
      have h2 : -(‖x0 - y‖ ^ 2) / (2 * δ) ≤ -(‖x0 - y‖ ^ 2) / (4 * δ) := by
        have hnonneg : 0 ≤ ‖x0 - y‖ ^ 2 / (4 * δ) := by positivity
        linarith [show -(‖x0 - y‖ ^ 2) / (2 * δ) = -(‖x0 - y‖ ^ 2) / (4 * δ) - ‖x0 - y‖ ^ 2 / (4 * δ) by ring]
      linarith [show -(‖x0 - y‖ ^ 2 / 2 - 1) / δ = 1 / δ + -(‖x0 - y‖ ^ 2) / (2 * δ) by ring]
    have hG4 : Real.exp (-(‖x0 - y‖ ^ 2) / (4 * δ)) =
        (Real.pi * (4 * δ)) ^ ((3 : ℝ) / 2) * gaussianKernel (4 * δ) (x0 - y) := by
      unfold gaussianKernel
      rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < Real.pi * (4 * δ))]
      norm_num
    unfold gaussianKernel
    calc |u y| * ((Real.pi * δ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / δ))
        ≤ |u y| * ((Real.pi * δ) ^ (-(3 : ℝ) / 2) *
            (Real.exp (1 / δ) * Real.exp (-(‖x0 - y‖ ^ 2) / (4 * δ)))) := by gcongr
      _ = C * |u y| * gaussianKernel (4 * δ) (x0 - y) := by
          rw [hG4]; dsimp only [C]; ring
  obtain ⟨C, hC0, hdom⟩ := hbound_dom
  have hInt_bound : Integrable (fun y : R3 => C * |u y| * gaussianKernel (4 * δ) (x0 - y)) volume := by
    have h1 := integrable_mul_gaussianKernel_sub (by positivity : 0 < 4 * δ) hp hu.abs x0
    have h2 : (fun y : R3 => C * |u y| * gaussianKernel (4 * δ) (x0 - y)) =
        (fun y => C * (|u y| * gaussianKernel (4 * δ) (x0 - y))) := by ext y; ring
    rw [h2]
    exact h1.const_mul C
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun y : R3 => C * |u y| * gaussianKernel (4 * δ) (x0 - y)) ?_ ?_ hInt_bound ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    exact hu.1.mul ((continuous_gaussianKernel δ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x0 zero_lt_one] with x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact Filter.Eventually.of_forall fun y => hdom x y hx
  · refine Filter.Eventually.of_forall fun y => ?_
    exact continuousAt_const.mul
      (((continuous_gaussianKernel δ).continuousAt).comp (continuousAt_id.sub continuousAt_const))

lemma hasDerivAt_spatialConv_raw {f : R3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf' : MemLp f (ENNReal.ofReal ((12 : ℝ) / 5)) volume) (i : Fin 3) (x : R3) :
    HasDerivAt (fun s : ℝ => spatialConv f δ (x + s • EuclideanSpace.single i 1))
      (∫ y : R3, f y * (-(2 * (x - y) i / δ) * gaussianKernel δ (x - y))) 0 := by
  have hp_gt1 : (1 : ℝ) < (12 : ℝ) / 5 := by norm_num
  obtain ⟨C, _, hdom⟩ := gaussianKernel_deriv_dom hδ
  let e_i : R3 := EuclideanSpace.single i (1 : ℝ)
  let F : ℝ → R3 → ℝ := fun s y => f y * gaussianKernel δ (x + s • e_i - y)
  let F' : ℝ → R3 → ℝ := fun s y =>
    f y * (-(2 * (x + s • e_i - y) i / δ) * gaussianKernel δ (x + s • e_i - y))
  let bound : R3 → ℝ := fun y => C * (|f y| * gaussianKernel (4 * δ) (x - y))
  have hbound_int : Integrable bound volume :=
    (integrable_mul_gaussianKernel_sub (by positivity : 0 < 4 * δ) hp_gt1 hf'.abs x).const_mul C
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall fun s =>
      hf'.1.mul ((continuous_gaussianKernel δ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    have heq : F 0 = fun y => f y * gaussianKernel δ (x - y) := by
      ext y; simp [F, zero_smul, add_zero]
    rw [heq]
    exact integrable_mul_gaussianKernel_sub hδ hp_gt1 hf' x
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hcont : Continuous (fun y : R3 =>
        -(2 * (x + (0 : ℝ) • e_i - y) i / δ) * gaussianKernel δ (x + (0 : ℝ) • e_i - y)) := by
      have hcoord : Continuous (fun y : R3 => (x + (0 : ℝ) • e_i - y) i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_const.sub continuous_id)
      exact ((continuous_const.mul hcoord).div_const δ).neg.mul
        ((continuous_gaussianKernel δ).comp (continuous_const.sub continuous_id))
    exact hf'.1.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun y s hs => ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hrew : x + s • e_i - y = (x - y) + s • e_i := add_sub_right_comm x (s • e_i) y
    dsimp only [F', bound]
    rw [hrew, norm_mul, Real.norm_eq_abs]
    calc |f y| * ‖-(2 * ((x - y) + s • e_i) i / δ) * gaussianKernel δ ((x - y) + s • e_i)‖
        ≤ |f y| * (C * gaussianKernel (4 * δ) (x - y)) :=
          mul_le_mul_of_nonneg_left (hdom (x - y) i s hs.le) (abs_nonneg _)
      _ = C * (|f y| * gaussianKernel (4 * δ) (x - y)) := by ring
  have h_diff : ∀ᵐ y ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun t => F t y) (F' s y) s := by
    refine Filter.Eventually.of_forall fun y s _ => ?_
    apply hasDerivAt_shift
    have hrew : (fun r : ℝ => F (s + r) y) =
        (fun r : ℝ => f y * gaussianKernel δ ((x + s • e_i - y) + r • e_i)) := by
      ext r
      dsimp only [F]
      congr 2
      rw [add_smul, ← add_assoc, add_sub_right_comm]
    rw [hrew]
    exact (hasDerivAt_gaussianKernel_axis (δ := δ) (x + s • e_i - y) i).const_mul (f y)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hF_eq : (fun s : ℝ => ∫ y : R3, F s y) =
      (fun s : ℝ => spatialConv f δ (x + s • e_i)) := rfl
  have hF'_eq : (∫ y : R3, F' 0 y) =
      ∫ y : R3, f y * (-(2 * (x - y) i / δ) * gaussianKernel δ (x - y)) := by
    congr 1; ext y; simp [F', zero_smul, add_zero]
  rw [hF_eq, hF'_eq] at hres
  exact hres.2

lemma integral_deriv_gaussianKernel_eq_spatialConv {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (hf : MemLp f ((12 : ENNReal) / 5) volume)
    (hg : ∀ i, MemLp (g i) ((12 : ENNReal) / 5) volume)
    (hweak : ∀ (i : Fin 3) (ψ : R3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, f x * fderiv ℝ ψ x (EuclideanSpace.single i 1) = - ∫ x, g i x * ψ x)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) (x : R3) :
    ∫ y : R3, f y * (-(2 * (x - y) i / δ) * gaussianKernel δ (x - y)) =
      spatialConv (g i) δ x := by
  have hp12 : ((12 : ENNReal) / 5) = ENNReal.ofReal ((12 : ℝ) / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hf' : MemLp f (ENNReal.ofReal ((12 : ℝ) / 5)) volume := hp12 ▸ hf
  have hgi' : MemLp (g i) (ENNReal.ofReal ((12 : ℝ) / 5)) volume := hp12 ▸ hg i
  have hp_gt1 : (1 : ℝ) < (12 : ℝ) / 5 := by norm_num
  obtain ⟨C, _, hdom⟩ := gaussianKernel_deriv_dom hδ
  have hbound_int : Integrable (fun y : R3 => C * (|f y| * gaussianKernel (4 * δ) (x - y))) volume :=
    (integrable_mul_gaussianKernel_sub (by positivity : 0 < 4 * δ) hp_gt1 hf'.abs x).const_mul C
  obtain ⟨Mb, hMb0, hMb⟩ := fderiv_bumpR_bound
  have hweak_n : ∀ n : ℕ,
      ∫ y : R3, f y * (fderiv ℝ (bumpR ((n : ℝ) + 1)) y (EuclideanSpace.single i 1) *
          gaussianKernel δ (x - y) +
        bumpR ((n : ℝ) + 1) y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y))) =
      - ∫ y : R3, g i y * (bumpR ((n : ℝ) + 1) y * gaussianKernel δ (x - y)) := by
    intro n
    have hRn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set ψ : R3 → ℝ := fun y => bumpR ((n : ℝ) + 1) y * gaussianKernel δ (x - y)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      (bumpR_contDiff _).mul (contDiff_gaussianKernel.comp (contDiff_const.sub contDiff_id))
    have hψ_supp : HasCompactSupport ψ :=
      (bumpR_hasCompactSupport hRn).mul_right
    have hψ_fderiv : ∀ y : R3, fderiv ℝ ψ y (EuclideanSpace.single i 1) =
        fderiv ℝ (bumpR ((n : ℝ) + 1)) y (EuclideanSpace.single i 1) * gaussianKernel δ (x - y) +
        bumpR ((n : ℝ) + 1) y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y)) := by
      intro y
      have hd_b := ((bumpR_contDiff ((n : ℝ) + 1)).differentiable (by simp) y).hasFDerivAt
      have hcd_g : ContDiff ℝ (⊤ : ℕ∞) (fun z : R3 => gaussianKernel δ (x - z)) :=
        contDiff_gaussianKernel.comp (contDiff_const.sub contDiff_id)
      have hd_g := (hcd_g.differentiable (by simp) y).hasFDerivAt
      have hmul := hd_b.mul hd_g
      have hψ_eq : ψ = bumpR ((n : ℝ) + 1) * (fun z : R3 => gaussianKernel δ (x - z)) := rfl
      rw [hψ_eq, hmul.fderiv]
      simp [smul_eq_mul, fderiv_gaussianKernel_sub]
      ring
    have hw := hweak i ψ hψ_cd hψ_supp
    simp_rw [hψ_fderiv] at hw
    exact hw
  have hLHS_lim : Tendsto (fun n : ℕ =>
      ∫ y : R3, f y * (fderiv ℝ (bumpR ((n : ℝ) + 1)) y (EuclideanSpace.single i 1) *
          gaussianKernel δ (x - y) +
        bumpR ((n : ℝ) + 1) y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y))))
      atTop (𝓝 (∫ y : R3, f y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y)))) := by
    set B : R3 → ℝ := fun y =>
      Mb * |f y| * gaussianKernel δ (x - y) + C * (|f y| * gaussianKernel (4 * δ) (x - y))
    have hB_int : Integrable B volume := by
      have h1 : Integrable (fun y : R3 => Mb * |f y| * gaussianKernel δ (x - y)) volume := by
        have : (fun y : R3 => Mb * |f y| * gaussianKernel δ (x - y)) =
            (fun y => Mb * (|f y| * gaussianKernel δ (x - y))) := by ext y; ring
        rw [this]
        exact (integrable_mul_gaussianKernel_sub hδ hp_gt1 hf'.abs x).const_mul Mb
      exact h1.add hbound_int
    refine MeasureTheory.tendsto_integral_of_dominated_convergence B ?_ hB_int ?_ ?_
    · intro n
      have hcd1 : Continuous (fun y : R3 =>
          fderiv ℝ (bumpR ((n : ℝ) + 1)) y (EuclideanSpace.single i 1)) :=
        ((bumpR_contDiff _).continuous_fderiv (by simp)).clm_apply continuous_const
      have hcd2 : Continuous (fun y : R3 => (x - y) i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_const.sub continuous_id)
      have hcd3 : Continuous (fun y : R3 => gaussianKernel δ (x - y)) :=
        (continuous_gaussianKernel δ).comp (continuous_const.sub continuous_id)
      exact hf'.1.mul ((hcd1.mul hcd3).add
        ((bumpR_continuous _).mul (((continuous_const.mul hcd2).div_const δ).mul hcd3))).aestronglyMeasurable
    · intro n
      have hRn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |fderiv ℝ (bumpR ((n : ℝ) + 1)) y (EuclideanSpace.single i 1) *
          gaussianKernel δ (x - y)| ≤ Mb * gaussianKernel δ (x - y) := by
        rw [abs_mul, abs_of_pos (gaussianKernel_pos hδ _)]
        have hb := hMb ((n : ℝ) + 1) (by positivity) y i
        rw [Real.norm_eq_abs] at hb
        have hdiv : Mb / ((n : ℝ) + 1) ≤ Mb := div_le_self hMb0 hRn
        exact mul_le_mul_of_nonneg_right (le_trans hb hdiv) (gaussianKernel_nonneg hδ _)
      have h2 : |bumpR ((n : ℝ) + 1) y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y))| ≤
          C * gaussianKernel (4 * δ) (x - y) := by
        rw [abs_mul, abs_of_nonneg (bumpR_nonneg _ _)]
        have hdom0 := hdom (x - y) i 0 (by norm_num)
        simp only [zero_smul, add_zero, Real.norm_eq_abs, neg_mul, abs_neg] at hdom0
        calc bumpR ((n : ℝ) + 1) y * |(2 * (x - y) i / δ) * gaussianKernel δ (x - y)|
            ≤ 1 * |(2 * (x - y) i / δ) * gaussianKernel δ (x - y)| :=
              mul_le_mul_of_nonneg_right (bumpR_le_one _ _) (abs_nonneg _)
          _ ≤ C * gaussianKernel (4 * δ) (x - y) := by rw [one_mul]; exact hdom0
      have htri := le_trans (abs_add_le _ _) (add_le_add h1 h2)
      calc |f y| * |fderiv ℝ (bumpR ((n : ℝ) + 1)) y (EuclideanSpace.single i 1) *
              gaussianKernel δ (x - y) +
            bumpR ((n : ℝ) + 1) y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y))|
          ≤ |f y| * (Mb * gaussianKernel δ (x - y) + C * gaussianKernel (4 * δ) (x - y)) :=
            mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = B y := by dsimp only [B]; ring
    · refine Filter.Eventually.of_forall fun y => ?_
      have hterm1 : Tendsto (fun n : ℕ =>
          fderiv ℝ (bumpR ((n : ℝ) + 1)) y (EuclideanSpace.single i 1)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => hMb ((n : ℝ) + 1) (by positivity) y i) ?_
        simpa [Function.comp_def, Nat.cast_add] using
          (tendsto_const_div_atTop_nhds_zero_nat Mb).comp (tendsto_add_atTop_nat 1)
      have hterm2 : Tendsto (fun n : ℕ => bumpR ((n : ℝ) + 1) y) atTop (𝓝 1) := by
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖y‖) fun n hn => ?_
        apply bumpR_eq_one_of_norm_le (by positivity)
        have : ‖y‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
        linarith
      have hcomb := ((hterm1.mul_const (gaussianKernel δ (x - y))).add
        (hterm2.mul_const ((2 * (x - y) i / δ) * gaussianKernel δ (x - y)))).const_mul (f y)
      simpa using hcomb
  have hRHS_lim : Tendsto (fun n : ℕ =>
      - ∫ y : R3, g i y * (bumpR ((n : ℝ) + 1) y * gaussianKernel δ (x - y)))
      atTop (𝓝 (- spatialConv (g i) δ x)) := by
    apply Tendsto.neg
    unfold spatialConv
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y => |g i y| * gaussianKernel δ (x - y)) ?_
      (integrable_mul_gaussianKernel_sub hδ hp_gt1 hgi'.abs x) ?_ ?_
    · intro n
      exact hgi'.1.mul ((bumpR_continuous _).mul
        ((continuous_gaussianKernel δ).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bumpR_nonneg _ _),
        abs_of_pos (gaussianKernel_pos hδ _)]
      calc |g i y| * (bumpR ((n : ℝ) + 1) y * gaussianKernel δ (x - y))
          ≤ |g i y| * (1 * gaussianKernel δ (x - y)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (bumpR_le_one _ _) (gaussianKernel_nonneg hδ _))
              (abs_nonneg _)
        _ = |g i y| * gaussianKernel δ (x - y) := by rw [one_mul]
    · refine Filter.Eventually.of_forall fun y => ?_
      have hterm : Tendsto (fun n : ℕ => bumpR ((n : ℝ) + 1) y) atTop (𝓝 1) := by
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖y‖) fun n hn => ?_
        apply bumpR_eq_one_of_norm_le (by positivity)
        have : ‖y‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
        linarith
      simpa using ((hterm.mul_const (gaussianKernel δ (x - y))).const_mul (g i y))
  have hLHS_lim' : Tendsto (fun n : ℕ =>
      - ∫ y : R3, g i y * (bumpR ((n : ℝ) + 1) y * gaussianKernel δ (x - y)))
      atTop (𝓝 (∫ y : R3, f y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y)))) := by
    simpa only [hweak_n] using hLHS_lim
  have heq_neg : ∫ y : R3, f y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y)) =
      - spatialConv (g i) δ x := tendsto_nhds_unique hLHS_lim' hRHS_lim
  have hneg : ∫ y : R3, f y * (-(2 * (x - y) i / δ) * gaussianKernel δ (x - y)) =
      - ∫ y : R3, f y * ((2 * (x - y) i / δ) * gaussianKernel δ (x - y)) := by
    rw [← integral_neg]; congr 1; ext y; ring
  rw [hneg, heq_neg, neg_neg]

lemma hasDerivAt_spatialConv_of_inSobolevW1 {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (hf : MemLp f ((12 : ENNReal) / 5) volume)
    (hg : ∀ i, MemLp (g i) ((12 : ENNReal) / 5) volume)
    (hweak : ∀ (i : Fin 3) (ψ : R3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, f x * fderiv ℝ ψ x (EuclideanSpace.single i 1) = - ∫ x, g i x * ψ x)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) (x : R3) :
    HasDerivAt (fun s : ℝ => spatialConv f δ (x + s • EuclideanSpace.single i 1))
      (spatialConv (g i) δ x) 0 := by
  have hp12 : ((12 : ENNReal) / 5) = ENNReal.ofReal ((12 : ℝ) / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hf' : MemLp f (ENNReal.ofReal ((12 : ℝ) / 5)) volume := hp12 ▸ hf
  rw [← integral_deriv_gaussianKernel_eq_spatialConv hf hg hweak hδ i x]
  exact hasDerivAt_spatialConv_raw hδ hf' i x

/-- Sobolev embedding `W^{1, 12/5}(ℝ³) ↪ L^{18/5}(ℝ³) ∩ L^{7/2}(ℝ³)`. -/
lemma memLp_seven_halves_of_inSobolevW1 {f : R3 → ℝ}
    (hf_sob : InSobolevW1 ((12 : ENNReal) / 5) f) :
    MemLp f (ENNReal.ofReal ((7 : ℝ) / 2)) volume := by
  obtain ⟨hf_Lp, g, hg_Lp, hweak⟩ := hf_sob
  have hp12 : ((12 : ENNReal) / 5) = ENNReal.ofReal ((12 : ℝ) / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hf : MemLp f (ENNReal.ofReal ((12 : ℝ) / 5)) volume := hp12 ▸ hf_Lp
  have hg : ∀ i, MemLp (g i) (ENNReal.ofReal ((12 : ℝ) / 5)) volume := fun i => hp12 ▸ hg_Lp i
  have hp_gt1 : (1 : ℝ) < (12 : ℝ) / 5 := by norm_num
  have hp12_ge1 : (1 : ENNReal) ≤ ENNReal.ofReal ((12 : ℝ) / 5) := by
    simpa using ENNReal.ofReal_le_ofReal hp_gt1.le
  obtain ⟨Mb, hMb0, hMb⟩ := fderiv_bumpR_bound
  -- Uniform finite bound C0 for ∫⁻ |f_δ|^{18/5}
  set If : ENNReal := ∫⁻ x : R3, ‖f x‖ₑ ^ ((12 : ℝ) / 5)
  have hIf_lt : If < ⊤ := by
    have hlt := hf.2
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at hlt
    exact hlt
  set B : Fin 3 → ENNReal := fun i =>
    (ENNReal.ofReal Mb * eLpNorm f (ENNReal.ofReal ((12 : ℝ) / 5)) volume +
      eLpNorm (g i) (ENNReal.ofReal ((12 : ℝ) / 5)) volume) ^ ((12 : ℝ) / 5)
  have hB_lt : ∀ i, B i < ⊤ := fun i =>
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne, (hg i).2.ne⟩)
  set C0 : ENNReal :=
    (ENNReal.ofReal ((12 : ℝ) / 5) * If ^ ((7 : ℝ) / 12)) ^ ((3 : ℝ) / 2) *
    ((B 0) ^ ((5 : ℝ) / 24) * (B 1) ^ ((5 : ℝ) / 24) * (B 2) ^ ((5 : ℝ) / 24))
  have hC0_lt : C0 < ⊤ := by
    refine ENNReal.mul_lt_top ?_ ?_
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hIf_lt.ne).ne)
    · exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hB_lt 0).ne)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hB_lt 1).ne))
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hB_lt 2).ne)
  -- Step 1: For every δ > 0 and n : ℕ, ∫⁻ |bumpR(n+1) * f_δ|^{18/5} ≤ C0
  have hbound_δR : ∀ (δ : ℝ), 0 < δ → ∀ n : ℕ,
      ∫⁻ x : R3, ‖bumpR ((n : ℝ) + 1) x * spatialConv f δ x‖ₑ ^ ((18 : ℝ) / 5) ≤ C0 := by
    intro δ hδ n
    have hRn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hRn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set u : R3 → ℝ := fun x => bumpR ((n : ℝ) + 1) x * spatialConv f δ x
    set du : Fin 3 → R3 → ℝ := fun i x =>
      fderiv ℝ (bumpR ((n : ℝ) + 1)) x (EuclideanSpace.single i 1) * spatialConv f δ x +
      bumpR ((n : ℝ) + 1) x * spatialConv (g i) δ x
    have hfδ_cont : Continuous (spatialConv f δ) := continuous_spatialConv hδ hp_gt1 hf
    have hgδ_cont : ∀ i, Continuous (spatialConv (g i) δ) :=
      fun i => continuous_spatialConv hδ hp_gt1 (hg i)
    have hu_cont : Continuous u := (bumpR_continuous _).mul hfδ_cont
    have hu_supp : HasCompactSupport u := (bumpR_hasCompactSupport hRn0).mul_right
    have hdu_cont : ∀ i, Continuous (du i) := fun i =>
      ((((bumpR_contDiff _).continuous_fderiv (by simp)).clm_apply continuous_const).mul hfδ_cont).add
        ((bumpR_continuous _).mul (hgδ_cont i))
    have hdu : ∀ i x, HasDerivAt (fun s : ℝ => u (x + s • EuclideanSpace.single i 1)) (du i x) 0 := by
      intro i x
      have hd_b : HasDerivAt (fun s : ℝ => bumpR ((n : ℝ) + 1) (x + s • EuclideanSpace.single i 1))
          (fderiv ℝ (bumpR ((n : ℝ) + 1)) x (EuclideanSpace.single i 1)) 0 := by
        have hfd : HasFDerivAt (bumpR ((n : ℝ) + 1)) (fderiv ℝ (bumpR ((n : ℝ) + 1)) x)
            (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
          simpa [zero_smul, add_zero] using
            ((bumpR_contDiff ((n : ℝ) + 1)).differentiable (by simp) x).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
        simpa [Function.comp_def] using hfd.comp_hasDerivAt (0 : ℝ) hline
      have hd_f := hasDerivAt_spatialConv_of_inSobolevW1 hf_Lp hg_Lp hweak hδ i x
      have hmul : HasDerivAt (fun s : ℝ =>
          bumpR ((n : ℝ) + 1) (x + s • EuclideanSpace.single i 1) *
            spatialConv f δ (x + s • EuclideanSpace.single i 1))
          (fderiv ℝ (bumpR ((n : ℝ) + 1)) x (EuclideanSpace.single i 1) *
            spatialConv f δ (x + (0 : ℝ) • EuclideanSpace.single i 1) +
          bumpR ((n : ℝ) + 1) (x + (0 : ℝ) • EuclideanSpace.single i 1) *
            spatialConv (g i) δ x) 0 := hd_b.mul hd_f
      simpa [u, du, zero_smul, add_zero] using hmul
    have hsob := sobolev_18_5_of_compact_c1 hu_cont hu_supp hdu_cont hdu
    have hu_Lp_le : ∫⁻ x : R3, ‖u x‖ₑ ^ ((12 : ℝ) / 5) ≤ If := by
      have hle1 : ∫⁻ x : R3, ‖u x‖ₑ ^ ((12 : ℝ) / 5) ≤
          ∫⁻ x : R3, ‖spatialConv f δ x‖ₑ ^ ((12 : ℝ) / 5) := by
        refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)
        dsimp only [u]
        rw [enorm_mul, Real.enorm_eq_ofReal (bumpR_nonneg _ _)]
        calc ENNReal.ofReal (bumpR ((n : ℝ) + 1) x) * ‖spatialConv f δ x‖ₑ
            ≤ ENNReal.ofReal 1 * ‖spatialConv f δ x‖ₑ := by
              gcongr; exact bumpR_le_one _ _
          _ = ‖spatialConv f δ x‖ₑ := by rw [ENNReal.ofReal_one, one_mul]
      have hconv_le := (memLp_and_eLpNorm_spatialConv_le hδ hp_gt1 hf).2
      have hconv_pow := ENNReal.rpow_le_rpow hconv_le (by norm_num : (0 : ℝ) ≤ 12 / 5)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one, ENNReal.rpow_one] at hconv_pow
      exact le_trans hle1 hconv_pow
    have hdu_Lp_le : ∀ i : Fin 3, ∫⁻ x : R3, ‖du i x‖ₑ ^ ((12 : ℝ) / 5) ≤ B i := by
      intro i
      have htri : eLpNorm (du i) (ENNReal.ofReal ((12 : ℝ) / 5)) volume ≤
          ENNReal.ofReal Mb * eLpNorm f (ENNReal.ofReal ((12 : ℝ) / 5)) volume +
            eLpNorm (g i) (ENNReal.ofReal ((12 : ℝ) / 5)) volume := by
        have hm1 : AEStronglyMeasurable (fun x : R3 =>
            fderiv ℝ (bumpR ((n : ℝ) + 1)) x (EuclideanSpace.single i 1) * spatialConv f δ x) volume :=
          ((((bumpR_contDiff _).continuous_fderiv (by simp)).clm_apply continuous_const).mul hfδ_cont).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun x : R3 =>
            bumpR ((n : ℝ) + 1) x * spatialConv (g i) δ x) volume :=
          ((bumpR_continuous _).mul (hgδ_cont i)).aestronglyMeasurable
        have h1 : eLpNorm (fun x : R3 =>
            fderiv ℝ (bumpR ((n : ℝ) + 1)) x (EuclideanSpace.single i 1) * spatialConv f δ x)
            (ENNReal.ofReal ((12 : ℝ) / 5)) volume ≤
            ENNReal.ofReal Mb * eLpNorm f (ENNReal.ofReal ((12 : ℝ) / 5)) volume := by
          have hle_pt : eLpNorm (fun x : R3 =>
              fderiv ℝ (bumpR ((n : ℝ) + 1)) x (EuclideanSpace.single i 1) * spatialConv f δ x)
              (ENNReal.ofReal ((12 : ℝ) / 5)) volume ≤
              eLpNorm (fun x : R3 => Mb * spatialConv f δ x) (ENNReal.ofReal ((12 : ℝ) / 5)) volume := by
            refine eLpNorm_mono fun x => ?_
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hMb0]
            have hb := hMb ((n : ℝ) + 1) hRn0 x i
            rw [Real.norm_eq_abs] at hb
            exact mul_le_mul_of_nonneg_right (le_trans hb (div_le_self hMb0 hRn)) (abs_nonneg _)
          have hsc : eLpNorm (fun x : R3 => Mb * spatialConv f δ x) (ENNReal.ofReal ((12 : ℝ) / 5)) volume =
              ENNReal.ofReal Mb * eLpNorm (spatialConv f δ) (ENNReal.ofReal ((12 : ℝ) / 5)) volume := by
            have heq : (fun x : R3 => Mb * spatialConv f δ x) = Mb • spatialConv f δ := rfl
            rw [heq]
            simpa [Real.enorm_eq_ofReal hMb0] using
              eLpNorm_const_smul Mb (spatialConv f δ) (ENNReal.ofReal ((12 : ℝ) / 5)) volume
          rw [hsc] at hle_pt
          refine le_trans hle_pt ?_
          have hconv := (memLp_and_eLpNorm_spatialConv_le hδ hp_gt1 hf).2
          gcongr
        have h2 : eLpNorm (fun x : R3 => bumpR ((n : ℝ) + 1) x * spatialConv (g i) δ x)
            (ENNReal.ofReal ((12 : ℝ) / 5)) volume ≤
            eLpNorm (g i) (ENNReal.ofReal ((12 : ℝ) / 5)) volume := by
          have hle_pt : eLpNorm (fun x : R3 => bumpR ((n : ℝ) + 1) x * spatialConv (g i) δ x)
              (ENNReal.ofReal ((12 : ℝ) / 5)) volume ≤
              eLpNorm (spatialConv (g i) δ) (ENNReal.ofReal ((12 : ℝ) / 5)) volume := by
            refine eLpNorm_mono fun x => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpR_nonneg _ _), Real.norm_eq_abs]
            calc bumpR ((n : ℝ) + 1) x * |spatialConv (g i) δ x|
                ≤ 1 * |spatialConv (g i) δ x| :=
                  mul_le_mul_of_nonneg_right (bumpR_le_one _ _) (abs_nonneg _)
              _ = |spatialConv (g i) δ x| := one_mul _
          exact le_trans hle_pt (memLp_and_eLpNorm_spatialConv_le hδ hp_gt1 (hg i)).2
        exact le_trans (eLpNorm_add_le hm1 hm2 hp12_ge1) (add_le_add h1 h2)
      have hpow := ENNReal.rpow_le_rpow htri (by norm_num : (0 : ℝ) ≤ 12 / 5)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow
      exact hpow
    calc ∫⁻ x : R3, ‖u x‖ₑ ^ ((18 : ℝ) / 5)
        ≤ (ENNReal.ofReal ((12 : ℝ) / 5) *
            (∫⁻ x : R3, ‖u x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((7 : ℝ) / 12)) ^ ((3 : ℝ) / 2) *
          ((∫⁻ x : R3, ‖du 0 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) *
           (∫⁻ x : R3, ‖du 1 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24) *
           (∫⁻ x : R3, ‖du 2 x‖ₑ ^ ((12 : ℝ) / 5)) ^ ((5 : ℝ) / 24)) := hsob
      _ ≤ C0 := by
          dsimp only [C0]
          gcongr
          · exact hdu_Lp_le 0
          · exact hdu_Lp_le 1
          · exact hdu_Lp_le 2
  -- Step 2: Let n → ∞ by Fatou to get ∫⁻ |spatialConv f δ|^{18/5} ≤ C0 for all δ > 0
  have hbound_δ : ∀ (δ : ℝ), 0 < δ →
      ∫⁻ x : R3, ‖spatialConv f δ x‖ₑ ^ ((18 : ℝ) / 5) ≤ C0 := by
    intro δ hδ
    have hfδ_cont : Continuous (spatialConv f δ) := continuous_spatialConv hδ hp_gt1 hf
    have hpt_lim : ∀ x : R3,
        liminf (fun n : ℕ => ‖bumpR ((n : ℝ) + 1) x * spatialConv f δ x‖ₑ ^ ((18 : ℝ) / 5)) atTop =
          ‖spatialConv f δ x‖ₑ ^ ((18 : ℝ) / 5) := by
      intro x
      apply Tendsto.liminf_eq
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun n hn => ?_
      have h1 : bumpR ((n : ℝ) + 1) x = 1 := by
        apply bumpR_eq_one_of_norm_le (by positivity)
        have : ‖x‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
        linarith
      rw [h1, one_mul]
    have hfatou := lintegral_liminf_le (μ := (volume : Measure R3)) (u := atTop)
      (f := fun n : ℕ => fun x : R3 => ‖bumpR ((n : ℝ) + 1) x * spatialConv f δ x‖ₑ ^ ((18 : ℝ) / 5))
      (fun n => (((bumpR_continuous _).mul hfδ_cont).measurable.enorm).pow_const _)
    simp_rw [hpt_lim] at hfatou
    refine le_trans hfatou ?_
    exact liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => hbound_δR δ hδ n)
  -- Step 3: Take δ_n = 1 / (n + 1) → 0, extract a.e. convergent subsequence, apply Fatou
  have hseq_Lp : Tendsto (fun n : ℕ =>
      eLpNorm (spatialConv f (1 / ((n : ℝ) + 1)) - f) (ENNReal.ofReal ((12 : ℝ) / 5)) volume)
      atTop (𝓝 0) := by
    have hsub := tendsto_eLpNorm_sub_spatialConv hp_gt1 hf
    have hδ_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n => by
        show (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity⟩
      simpa [Function.comp_def, Nat.cast_add] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have hcomp := hsub.comp hδ_lim
    refine hcomp.congr fun n => ?_
    have hneg : spatialConv f (1 / ((n : ℝ) + 1)) - f =
        -(fun x => f x - spatialConv f (1 / ((n : ℝ) + 1)) x) := by
      ext x; simp [Pi.sub_apply]
    rw [Function.comp_apply, hneg, eLpNorm_neg]
  have htim : TendstoInMeasure volume
      (fun n : ℕ => spatialConv f (1 / ((n : ℝ) + 1))) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by positivity)
      (fun n => (continuous_spatialConv (by positivity) hp_gt1 hf).aestronglyMeasurable)
      hf.1 hseq_Lp
  obtain ⟨ns, _, hae⟩ := htim.exists_seq_tendsto_ae
  have hbound_f18 : ∫⁻ x : R3, ‖f x‖ₑ ^ ((18 : ℝ) / 5) ≤ C0 := by
    have hfatou := lintegral_liminf_le (μ := (volume : Measure R3)) (u := atTop)
      (f := fun k : ℕ => fun x : R3 =>
        ‖spatialConv f (1 / ((ns k : ℝ) + 1)) x‖ₑ ^ ((18 : ℝ) / 5))
      (fun k => ((continuous_spatialConv (by positivity) hp_gt1 hf).measurable.enorm).pow_const _)
    have hae_eq : (fun x : R3 => ‖f x‖ₑ ^ ((18 : ℝ) / 5)) =ᵐ[volume]
        (fun x : R3 => liminf (fun k : ℕ =>
          ‖spatialConv f (1 / ((ns k : ℝ) + 1)) x‖ₑ ^ ((18 : ℝ) / 5)) atTop) := by
      filter_upwards [hae] with x hx
      symm
      apply Tendsto.liminf_eq
      have h1 : Tendsto (fun k : ℕ => ‖spatialConv f (1 / ((ns k : ℝ) + 1)) x‖ₑ) atTop (𝓝 ‖f x‖ₑ) :=
        (continuous_enorm.tendsto (f x)).comp hx
      exact ((ENNReal.continuous_rpow_const (y := (18 : ℝ) / 5)).tendsto ‖f x‖ₑ).comp h1
    rw [lintegral_congr_ae hae_eq]
    refine le_trans hfatou ?_
    exact liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun k =>
      hbound_δ (1 / ((ns k : ℝ) + 1)) (by positivity))
  -- Step 4: Interpolate pointwise a^{7/2} ≤ a^{12/5} + a^{18/5} to get MemLp f (7/2)
  refine ⟨hf.1, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  have hpt_interp : ∀ a : ENNReal, a ^ ((7 : ℝ) / 2) ≤ a ^ ((12 : ℝ) / 5) + a ^ ((18 : ℝ) / 5) := by
    intro a
    by_cases ha : a ≤ 1
    · refine le_trans ?_ le_self_add
      by_cases ha0 : a = 0
      · simp [ha0, ENNReal.zero_rpow_of_pos]
      · have hne : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
        rw [← ENNReal.ofReal_toReal hne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have hpos : 0 < a.toReal := ENNReal.toReal_pos ha0 hne
        have hle1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
        exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by norm_num)
    · push Not at ha
      exact le_trans (ENNReal.rpow_le_rpow_of_exponent_le ha.le (by norm_num))
        le_add_self
  have hle : ∫⁻ x : R3, ‖f x‖ₑ ^ ((7 : ℝ) / 2) ≤
      (∫⁻ x : R3, ‖f x‖ₑ ^ ((12 : ℝ) / 5)) + ∫⁻ x : R3, ‖f x‖ₑ ^ ((18 : ℝ) / 5) := by
    calc ∫⁻ x : R3, ‖f x‖ₑ ^ ((7 : ℝ) / 2)
        ≤ ∫⁻ x : R3, (‖f x‖ₑ ^ ((12 : ℝ) / 5) + ‖f x‖ₑ ^ ((18 : ℝ) / 5)) :=
          lintegral_mono fun x => hpt_interp _
      _ = (∫⁻ x : R3, ‖f x‖ₑ ^ ((12 : ℝ) / 5)) + ∫⁻ x : R3, ‖f x‖ₑ ^ ((18 : ℝ) / 5) :=
          lintegral_add_left' (hf.1.enorm.pow_const _) _
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hIf_lt, lt_of_le_of_lt hbound_f18 hC0_lt⟩)

/-! ### Stage 4: Symmetry of Gaussian mollifier and distributional convergence -/

lemma spatialConv_symm_integral {ψ K : R3 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hψ : MemLp ψ (ENNReal.ofReal ((7 : ℝ) / 2)) volume)
    (hK : MemLp K (ENNReal.ofReal ((7 : ℝ) / 5)) volume) :
    ∫ x : R3, ψ x * spatialConv K ε x = ∫ y : R3, spatialConv ψ ε y * K y := by
  have hp72 : (1 : ℝ) < (7 : ℝ) / 2 := by norm_num
  have hp75 : (1 : ℝ) < (7 : ℝ) / 5 := by norm_num
  have hpq : ((7 : ℝ) / 2).HolderConjugate ((7 : ℝ) / 5) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have : (ENNReal.ofReal ((7 : ℝ) / 2)).HolderConjugate (ENNReal.ofReal ((7 : ℝ) / 5)) :=
    ennreal_holderConjugate_of_real hpq
  -- Joint integrability of (x, y) ↦ ψ x * K y * gaussianKernel ε (x - y)
  have hmeas_prod : AEStronglyMeasurable
      (fun p : R3 × R3 => ψ p.1 * K p.2 * gaussianKernel ε (p.1 - p.2)) (volume.prod volume) :=
    (hψ.1.comp_fst.mul hK.1.comp_snd).mul
      ((continuous_gaussianKernel ε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hKabs_conv : MemLp (spatialConv (fun y => |K y|) ε) (ENNReal.ofReal ((7 : ℝ) / 5)) volume :=
    (memLp_and_eLpNorm_spatialConv_le hε hp75 hK.abs).1
  have hmul_int : Integrable (fun x : R3 => |ψ x| * spatialConv (fun y => |K y|) ε x) volume :=
    hψ.abs.integrable_mul hKabs_conv
  have hjoint : Integrable
      (fun p : R3 × R3 => ψ p.1 * K p.2 * gaussianKernel ε (p.1 - p.2)) (volume.prod volume) := by
    refine ⟨hmeas_prod, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hswap : ∫⁻ p : R3 × R3, ‖ψ p.1 * K p.2 * gaussianKernel ε (p.1 - p.2)‖ₑ ∂(volume.prod volume) =
        ∫⁻ x : R3, ∫⁻ y : R3, ‖ψ x‖ₑ * (‖K y‖ₑ * ENNReal.ofReal (gaussianKernel ε (x - y))) := by
      rw [lintegral_prod _ hmeas_prod.enorm]
      congr 1; ext x; congr 1; ext y
      rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal (gaussianKernel_nonneg hε _), mul_assoc]
    rw [hswap]
    have hinner : ∀ x : R3,
        ∫⁻ y : R3, ‖ψ x‖ₑ * (‖K y‖ₑ * ENNReal.ofReal (gaussianKernel ε (x - y))) =
          ‖|ψ x| * spatialConv (fun y => |K y|) ε x‖ₑ := by
      intro x
      have hInt_y : Integrable (fun y : R3 => |K y| * gaussianKernel ε (x - y)) volume :=
        integrable_mul_gaussianKernel_sub hε hp75 hK.abs x
      have hconv_nonneg : 0 ≤ spatialConv (fun y => |K y|) ε x :=
        integral_nonneg fun y => mul_nonneg (abs_nonneg _) (gaussianKernel_nonneg hε _)
      rw [lintegral_const_mul' _ _ (by simp)]
      have hl : ∫⁻ y : R3, ‖K y‖ₑ * ENNReal.ofReal (gaussianKernel ε (x - y)) =
          ENNReal.ofReal (spatialConv (fun y => |K y|) ε x) := by
        unfold spatialConv
        rw [ofReal_integral_eq_lintegral_ofReal hInt_y
          (Filter.Eventually.of_forall fun y => mul_nonneg (abs_nonneg _) (gaussianKernel_nonneg hε _))]
        congr 1; ext y
        rw [ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs]
      rw [hl, enorm_mul, Real.enorm_eq_ofReal (abs_nonneg _),
        Real.enorm_eq_ofReal hconv_nonneg, Real.enorm_eq_ofReal_abs]
    simp_rw [hinner]
    exact hmul_int.2
  calc ∫ x : R3, ψ x * spatialConv K ε x
      = ∫ x : R3, ∫ y : R3, ψ x * K y * gaussianKernel ε (x - y) := by
        congr 1; ext x
        unfold spatialConv
        rw [← integral_const_mul]
        congr 1; ext y; ring
    _ = ∫ y : R3, ∫ x : R3, ψ x * K y * gaussianKernel ε (x - y) :=
        MeasureTheory.integral_integral_swap hjoint
    _ = ∫ y : R3, spatialConv ψ ε y * K y := by
        congr 1; ext y
        unfold spatialConv
        rw [← integral_mul_const]
        congr 1; ext x
        have hsym : gaussianKernel ε (x - y) = gaussianKernel ε (y - x) := by
          rw [← gaussianKernel_neg, neg_sub]
        rw [hsym]; ring

lemma main_proof : type_of% @OMA.S_mo_419103.main := by
  intro f hf_sob K hK_meas ⟨M, hM_ne_top, hK_bd⟩ φ hφ_cd hφ_supp
  -- Step 1: f ∈ L^{7/2}(R3) by 3D Sobolev embedding
  have hf72 : MemLp f (ENNReal.ofReal ((7 : ℝ) / 2)) volume :=
    memLp_seven_halves_of_inSobolevW1 hf_sob
  have hp72_pos : (0 : ℝ) < (7 : ℝ) / 2 := by norm_num
  have hp72_gt1 : (1 : ℝ) < (7 : ℝ) / 2 := by norm_num
  have hp72_ge1 : (1 : ENNReal) ≤ ENNReal.ofReal ((7 : ℝ) / 2) := by
    simpa using ENNReal.ofReal_le_ofReal hp72_gt1.le
  have hp75_gt1 : (1 : ℝ) < (7 : ℝ) / 5 := by norm_num
  have hp75_eq : ((7 : ENNReal) / 5) = ENNReal.ofReal ((7 : ℝ) / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hpq : ((7 : ℝ) / 2).HolderConjugate ((7 : ℝ) / 5) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have h72_conj : ((7 : ℝ) / 2).HolderConjugate (((7 : ℝ) / 2) / (((7 : ℝ) / 2) - 1)) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  -- Step 2: Uniform bounds on φ ∈ C_c^∞(ℝ × R3)
  obtain ⟨R0, hR0⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ × R3)
  set T : ℝ := max R0 0 + 1
  have hT_pos : 0 < T := by positivity
  have hφ_zero : ∀ t : ℝ, T < |t| → ∀ x : R3, φ (t, x) = 0 := by
    intro t ht x
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hmem' := hR0 hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hmem'
    have hle : |t| ≤ ‖(t, x)‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    have hR0T : R0 < T := lt_of_le_of_lt (le_max_left R0 0) (lt_add_one _)
    linarith
  obtain ⟨Cφ0, hCφ0⟩ := hφ_supp.exists_bound_of_continuous hφ_cd.continuous
  set Cφ : ℝ := max Cφ0 0
  have hCφ_nonneg : 0 ≤ Cφ := le_max_right _ _
  have hφ_le : ∀ p : ℝ × R3, |φ p| ≤ Cφ := fun p =>
    le_trans (by simpa [Real.norm_eq_abs] using hCφ0 p) (le_max_left _ _)
  obtain ⟨Lφ0, hLφ0⟩ := (hφ_supp.fderiv ℝ).exists_bound_of_continuous
    (hφ_cd.continuous_fderiv (by simp))
  set Lφ : ℝ := max Lφ0 0
  have hLφ_nonneg : 0 ≤ Lφ := le_max_right _ _
  have hφ_lip : ∀ (t : ℝ) (x y : R3), |φ (t, x) - φ (t, x - y)| ≤ Lφ * ‖y‖ := by
    intro t x y
    have hdiff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
    have hbd := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (C := Lφ)
      (fun p _ => hdiff p)
      (fun p _ => le_trans (hLφ0 p) (le_max_left Lφ0 (0 : ℝ)))
      convex_univ (Set.mem_univ (t, x - y)) (Set.mem_univ (t, x))
    have hnorm_sub : ‖(t, x) - (t, x - y)‖ = ‖y‖ := by
      have heq : (t, x) - (t, x - y) = ((0 : ℝ), y) := by
        ext <;> simp
      rw [heq, Prod.norm_def]
      simp [norm_nonneg]
    rw [Real.norm_eq_abs, hnorm_sub] at hbd
    exact hbd
  -- Step 3: Measurable representative f' of f and t-independent L^{7/2} mollification error E(ε) → 0
  set f' : R3 → ℝ := hf72.1.mk f
  have hf'm : Measurable f' := hf72.1.stronglyMeasurable_mk.measurable
  have hf'ae : f =ᵐ[volume] f' := hf72.1.ae_eq_mk
  have hf'72 : MemLp f' (ENNReal.ofReal ((7 : ℝ) / 2)) volume := hf72.ae_eq hf'ae
  set ω : R3 → ℝ := fun y => min (2 * Cφ) (Lφ * ‖y‖)
  have hω_nonneg : ∀ y, 0 ≤ ω y := fun y => le_min (by positivity) (by positivity)
  have hω_le : ∀ y, ω y ≤ 2 * Cφ := fun y => min_le_left _ _
  have hω_cont : Continuous ω := continuous_const.min (continuous_const.mul continuous_norm)
  have hω_zero : Tendsto ω (𝓝 0) (𝓝 0) := by
    have ht := hω_cont.tendsto 0
    have h0 : ω 0 = 0 := by simp [ω, min_eq_right (by positivity : (0 : ℝ) ≤ 2 * Cφ)]
    rwa [h0] at ht
  have hφ_diff_le : ∀ (t : ℝ) (x y : R3), |φ (t, x) - φ (t, x - y)| ≤ ω y := by
    intro t x y
    refine le_min ?_ (hφ_lip t x y)
    calc |φ (t, x) - φ (t, x - y)| ≤ |φ (t, x)| + |φ (t, x - y)| := abs_sub _ _
      _ ≤ Cφ + Cφ := add_le_add (hφ_le _) (hφ_le _)
      _ = 2 * Cφ := by ring
  set Herr : R3 → ENNReal := fun y =>
    (ENNReal.ofReal (ω y) * eLpNorm f' (ENNReal.ofReal ((7 : ℝ) / 2)) volume +
      ENNReal.ofReal Cφ *
        (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) ^ ((7 : ℝ) / 2)
  have hmeas_diff : Measurable (Function.uncurry fun x y : R3 => ‖f' x - f' (x - y)‖ₑ) :=
    ((hf'm.comp measurable_fst).sub (hf'm.comp (measurable_fst.sub measurable_snd))).enorm
  have hHerr_meas : Measurable Herr := by
    have h1 : Measurable (fun y : R3 => ENNReal.ofReal (ω y)) := hω_cont.measurable.ennreal_ofReal
    have h2 : Measurable (fun y : R3 => ∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) :=
      (hmeas_diff.pow_const ((7 : ℝ) / 2)).lintegral_prod_left'
    exact ((h1.mul measurable_const).add (measurable_const.mul (h2.pow_const _))).pow_const _
  set N0 : ENNReal := eLpNorm f' (ENNReal.ofReal ((7 : ℝ) / 2)) volume
  have hN0_lt : N0 < ⊤ := hf'72.2
  have hHerr_le : ∀ y : R3, Herr y ≤ (ENNReal.ofReal (4 * Cφ) * N0) ^ ((7 : ℝ) / 2) := by
    intro y
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have htrans_le : (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7) ≤ 2 * N0 := by
      have hEq : (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7) =
          eLpNorm (fun x => f' x - f' (x - y)) (ENNReal.ofReal ((7 : ℝ) / 2)) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp72_pos.le]
        norm_num
      rw [hEq]
      have h1 : eLpNorm (fun x => f' x - f' (x - y)) (ENNReal.ofReal ((7 : ℝ) / 2)) volume ≤
          N0 + eLpNorm (fun x => f' (x - y)) (ENNReal.ofReal ((7 : ℝ) / 2)) volume :=
        eLpNorm_sub_le hf'72.1 (hf'72.1.comp_measurePreserving (mp_sub_right y)) hp72_ge1
      have h2 : eLpNorm (fun x => f' (x - y)) (ENNReal.ofReal ((7 : ℝ) / 2)) volume = N0 :=
        eLpNorm_comp_measurePreserving hf'72.1 (mp_sub_right y)
      rw [h2, ← two_mul] at h1
      exact h1
    have h1 : ENNReal.ofReal (ω y) * N0 ≤ ENNReal.ofReal (2 * Cφ) * N0 := by
      gcongr; exact hω_le y
    have h2 : ENNReal.ofReal Cφ * (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7) ≤
        ENNReal.ofReal Cφ * (2 * N0) := by gcongr
    have hsum : ENNReal.ofReal (2 * Cφ) * N0 + ENNReal.ofReal Cφ * (2 * N0) =
        ENNReal.ofReal (4 * Cφ) * N0 := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal Cφ) 2, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← add_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; ring
    exact le_trans (add_le_add h1 h2) (le_of_eq hsum)
  have hHerr_top : (ENNReal.ofReal (4 * Cφ) * N0) ^ ((7 : ℝ) / 2) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN0_lt.ne)
  have hHerr_zero : Tendsto (fun y : R3 => (Herr y).toReal) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun y : R3 => ENNReal.ofReal (ω y) * N0) (𝓝 0) (𝓝 0) := by
      have hω_enn : Tendsto (fun y : R3 => ENNReal.ofReal (ω y)) (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hω_zero
      simpa using ENNReal.Tendsto.mul_const hω_enn (Or.inr hN0_lt.ne)
    have h2 : Tendsto (fun y : R3 =>
        ENNReal.ofReal Cφ * (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7))
        (𝓝 0) (𝓝 0) := by
      have ht := tendsto_eLpNorm_sub_translate hp72_gt1.le hf'72
      have hEq : ∀ y : R3, (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7) =
          eLpNorm (fun x => f' x - f' (x - y)) (ENNReal.ofReal ((7 : ℝ) / 2)) volume := by
        intro y
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp72_pos.le]
        norm_num
      simp_rw [hEq]
      simpa using ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
    have hsum : Tendsto (fun y : R3 =>
        ENNReal.ofReal (ω y) * N0 +
          ENNReal.ofReal Cφ * (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7))
        (𝓝 0) (𝓝 0) := by
      simpa using h1.add h2
    have hpow : Tendsto Herr (𝓝 0) (𝓝 0) := by
      have hcont := (ENNReal.continuous_rpow_const (y := (7 : ℝ) / 2)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos hp72_pos] at hcont
      exact hcont.comp hsum
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpow
  set E_int : ℝ → ℝ := fun ε => ∫ y : R3, (Herr y).toReal * gaussianKernel ε y
  have hE_int_zero : Tendsto E_int (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_integral_mul_gaussianKernel hHerr_meas.ennreal_toReal ?_ hHerr_zero
    refine ⟨((ENNReal.ofReal (4 * Cφ) * N0) ^ ((7 : ℝ) / 2)).toReal, fun y => ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hHerr_top.ne (hHerr_le y)
  have hE_int_nonneg : ∀ ε, 0 < ε → 0 ≤ E_int ε := fun ε hε =>
    integral_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (gaussianKernel_nonneg hε y)
  set E : ℝ → ℝ := fun ε => (E_int ε) ^ ((2 : ℝ) / 7)
  have hE_zero : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => r ^ ((2 : ℝ) / 7)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
    have ht := (hcont.tendsto 0).comp hE_int_zero
    simpa [Function.comp_def, E, Real.zero_rpow (by norm_num : ((2 : ℝ) / 7) ≠ 0)] using ht
  -- Uniform-in-t L^{7/2} mollification bound on ψ_t(x) = f(x) * φ(t, x)
  have hψ_Lp : ∀ t : ℝ, MemLp (fun x : R3 => f x * φ (t, x)) (ENNReal.ofReal ((7 : ℝ) / 2)) volume := by
    intro t
    refine MemLp.mono' (hf72.abs.const_mul Cφ)
      (hf72.1.mul (hφ_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |f x| * |φ (t, x)| ≤ |f x| * Cφ := mul_le_mul_of_nonneg_left (hφ_le _) (abs_nonneg _)
      _ = Cφ * |f x| := mul_comm _ _
  have hψ_moll_le : ∀ (ε : ℝ), 0 < ε → ∀ t : ℝ,
      eLpNorm (fun x : R3 => f x * φ (t, x) - spatialConv (fun x => f x * φ (t, x)) ε x)
        (ENNReal.ofReal ((7 : ℝ) / 2)) volume ≤ ENNReal.ofReal (E ε) := by
    intro ε hε t
    set ψ : R3 → ℝ := fun x => f x * φ (t, x)
    set ψ' : R3 → ℝ := fun x => f' x * φ (t, x)
    have hψ'_ae : ψ =ᵐ[volume] ψ' := by
      filter_upwards [hf'ae] with x hx; simp [ψ, ψ', hx]
    have hψ'_Lp : MemLp ψ' (ENNReal.ofReal ((7 : ℝ) / 2)) volume := (hψ_Lp t).ae_eq hψ'_ae
    have hconv_eq : spatialConv ψ ε = spatialConv ψ' ε := by
      ext x; unfold spatialConv
      refine integral_congr_ae ?_
      filter_upwards [hψ'_ae] with y hy; rw [hy]
    have hsub_ae : (fun x => ψ x - spatialConv ψ ε x) =ᵐ[volume]
        (fun x => ψ' x - spatialConv ψ' ε x) := by
      rw [hconv_eq]; filter_upwards [hψ'_ae] with x hx; rw [hx]
    rw [eLpNorm_congr_ae hsub_ae]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp72_pos.le]
    dsimp only [E]
    rw [← ENNReal.ofReal_rpow_of_nonneg (hE_int_nonneg ε hε) (by norm_num)]
    rw [show (1 : ℝ) / ((7 : ℝ) / 2) = (2 : ℝ) / 7 by norm_num]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hmeas_H : Measurable (Function.uncurry fun x y : R3 => ‖ψ' x - ψ' (x - y)‖ₑ) := by
      have hψ'm : Measurable ψ' :=
        hf'm.mul (hφ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      exact ((hψ'm.comp measurable_fst).sub (hψ'm.comp (measurable_fst.sub measurable_snd))).enorm
    have hlint1 : ∫⁻ x : R3, ‖ψ' x - spatialConv ψ' ε x‖ₑ ^ ((7 : ℝ) / 2) ≤
        ∫⁻ y : R3, (∫⁻ x : R3, ‖ψ' x - ψ' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) *
          ENNReal.ofReal (gaussianKernel ε y) := by
      calc ∫⁻ x : R3, ‖ψ' x - spatialConv ψ' ε x‖ₑ ^ ((7 : ℝ) / 2)
          ≤ ∫⁻ x : R3, (∫⁻ y : R3, ‖ψ' x - ψ' (x - y)‖ₑ * ENNReal.ofReal (gaussianKernel ε y)) ^
              ((7 : ℝ) / 2) := by
            refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)
            have hdiff : ψ' x - spatialConv ψ' ε x =
                ∫ y : R3, (ψ' x - ψ' (x - y)) * gaussianKernel ε y := by
              rw [spatialConv_eq_sub]
              have hi1 : Integrable (fun y : R3 => ψ' x * gaussianKernel ε y) volume :=
                (integrable_gaussianKernel hε).const_mul (ψ' x)
              have hi2 : Integrable (fun y : R3 => ψ' (x - y) * gaussianKernel ε y) volume := by
                have h1 := integrable_mul_gaussianKernel_sub hε hp72_gt1 hψ'_Lp x
                have h2 := (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable h1
                simpa [Function.comp_def, sub_sub_cancel] using h2
              rw [show (fun y : R3 => (ψ' x - ψ' (x - y)) * gaussianKernel ε y) =
                  (fun y => ψ' x * gaussianKernel ε y - ψ' (x - y) * gaussianKernel ε y) by
                  ext y; ring]
              rw [integral_sub hi1 hi2, integral_const_mul, integral_gaussianKernel hε, mul_one]
            rw [hdiff]
            refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun y => ?_)
            rw [enorm_mul, Real.enorm_eq_ofReal (gaussianKernel_nonneg hε y)]
        _ ≤ ∫⁻ y : R3, (∫⁻ x : R3, ‖ψ' x - ψ' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) *
              ENNReal.ofReal (gaussianKernel ε y) :=
            lintegral_rpow_le_jensen_gaussianKernel hε hpq hmeas_H
    have hinner_le : ∀ y : R3, ∫⁻ x : R3, ‖ψ' x - ψ' (x - y)‖ₑ ^ ((7 : ℝ) / 2) ≤ Herr y := by
      intro y
      have htri : eLpNorm (fun x => ψ' x - ψ' (x - y)) (ENNReal.ofReal ((7 : ℝ) / 2)) volume ≤
          ENNReal.ofReal (ω y) * N0 +
            ENNReal.ofReal Cφ * (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7) := by
        have hsplit : (fun x : R3 => ψ' x - ψ' (x - y)) =
            (fun x => f' x * (φ (t, x) - φ (t, x - y)) + (f' x - f' (x - y)) * φ (t, x - y)) := by
          ext x; dsimp only [ψ']; ring
        rw [hsplit]
        have hm1 : AEStronglyMeasurable (fun x : R3 => f' x * (φ (t, x) - φ (t, x - y))) volume :=
          hf'72.1.mul ((hφ_cd.continuous.comp (continuous_const.prodMk continuous_id)).sub
            (hφ_cd.continuous.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun x : R3 => (f' x - f' (x - y)) * φ (t, x - y)) volume :=
          (hf'72.1.sub (hf'72.1.comp_measurePreserving (mp_sub_right y))).mul
            (hφ_cd.continuous.comp (continuous_const.prodMk (continuous_id.sub continuous_const))).aestronglyMeasurable
        have h1 : eLpNorm (fun x : R3 => f' x * (φ (t, x) - φ (t, x - y)))
            (ENNReal.ofReal ((7 : ℝ) / 2)) volume ≤ ENNReal.ofReal (ω y) * N0 := by
          have hle : eLpNorm (fun x : R3 => f' x * (φ (t, x) - φ (t, x - y)))
              (ENNReal.ofReal ((7 : ℝ) / 2)) volume ≤
              eLpNorm (ω y • f') (ENNReal.ofReal ((7 : ℝ) / 2)) volume := by
            refine eLpNorm_mono fun x => ?_
            rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (hω_nonneg y), mul_comm |f' x|]
            exact mul_le_mul_of_nonneg_right (hφ_diff_le t x y) (abs_nonneg _)
          simpa [Real.enorm_eq_ofReal (hω_nonneg y)] using
            le_trans hle (le_of_eq (eLpNorm_const_smul (ω y) f' (ENNReal.ofReal ((7 : ℝ) / 2)) volume))
        have h2 : eLpNorm (fun x : R3 => (f' x - f' (x - y)) * φ (t, x - y))
            (ENNReal.ofReal ((7 : ℝ) / 2)) volume ≤
            ENNReal.ofReal Cφ * (∫⁻ x : R3, ‖f' x - f' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) ^ ((2 : ℝ) / 7) := by
          have hle : eLpNorm (fun x : R3 => (f' x - f' (x - y)) * φ (t, x - y))
              (ENNReal.ofReal ((7 : ℝ) / 2)) volume ≤
              eLpNorm (Cφ • (fun x : R3 => f' x - f' (x - y)))
                (ENNReal.ofReal ((7 : ℝ) / 2)) volume := by
            refine eLpNorm_mono fun x => ?_
            rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg hCφ_nonneg, mul_comm |f' x - f' (x - y)|]
            exact mul_le_mul_of_nonneg_right (hφ_le _) (abs_nonneg _)
          have hsc := eLpNorm_const_smul Cφ (fun x : R3 => f' x - f' (x - y))
            (ENNReal.ofReal ((7 : ℝ) / 2)) volume
          rw [Real.enorm_eq_ofReal hCφ_nonneg] at hsc
          conv_rhs at hsc =>
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hp72_pos.le,
              show (1 : ℝ) / ((7 : ℝ) / 2) = (2 : ℝ) / 7 by norm_num]
          exact le_trans hle (le_of_eq hsc)
        exact le_trans (eLpNorm_add_le hm1 hm2 hp72_ge1) (add_le_add h1 h2)
      have hpow := ENNReal.rpow_le_rpow htri (by norm_num : (0 : ℝ) ≤ 7 / 2)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp72_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow
      exact hpow
    have hlint2 : ∫⁻ y : R3, (∫⁻ x : R3, ‖ψ' x - ψ' (x - y)‖ₑ ^ ((7 : ℝ) / 2)) *
        ENNReal.ofReal (gaussianKernel ε y) ≤
        ∫⁻ y : R3, Herr y * ENNReal.ofReal (gaussianKernel ε y) := by
      refine lintegral_mono fun y => mul_le_mul_of_nonneg_right (hinner_le y) bot_le
    refine le_trans (le_trans hlint1 hlint2) ?_
    have hInt_E : Integrable (fun y : R3 => (Herr y).toReal * gaussianKernel ε y) volume := by
      refine ((integrable_gaussianKernel hε).const_mul
        ((ENNReal.ofReal (4 * Cφ) * N0) ^ ((7 : ℝ) / 2)).toReal).mono'
        (hHerr_meas.ennreal_toReal.mul (measurable_gaussianKernel ε)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_pos (gaussianKernel_pos hε y)]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono hHerr_top.ne (hHerr_le y)) (gaussianKernel_nonneg hε y)
    dsimp only [E_int]
    rw [ofReal_integral_eq_lintegral_ofReal hInt_E
      (Filter.Eventually.of_forall fun y =>
        mul_nonneg ENNReal.toReal_nonneg (gaussianKernel_nonneg hε y))]
    refine le_of_eq (lintegral_congr fun y => ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (lt_of_le_of_lt (hHerr_le y) hHerr_top).ne]
  -- Step 4: Bound the spacetime integral by (2 * T) * (E ε * M.toReal) and squeeze to 0
  have hlim_bound : Tendsto (fun ε => (2 * T) * (E ε * M.toReal)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hE_zero.mul_const M.toReal).const_mul (2 * T)
  refine squeeze_zero_norm' ?_ hlim_bound
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hKε_meas : AEStronglyMeasurable (Function.uncurry (K ε)) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hK_meas ε hε
  set K' : ℝ × R3 → ℝ := hKε_meas.mk (Function.uncurry (K ε))
  have hK'm : StronglyMeasurable K' := hKε_meas.stronglyMeasurable_mk
  have hK'ae : Function.uncurry (K ε) =ᵐ[volume.prod volume] K' := hKε_meas.ae_eq_mk
  have hK'ae_slice : ∀ᵐ t : ℝ, (K ε t) =ᵐ[volume] (fun x : R3 => K' (t, x)) :=
    Measure.ae_ae_of_ae_prod hK'ae
  have hKε_ae_meas : ∀ᵐ t : ℝ, AEStronglyMeasurable (K ε t) volume := by
    filter_upwards [hK'ae_slice] with t ht
    exact (hK'm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht.symm
  have hKε_ae_Lp : ∀ᵐ t : ℝ, MemLp (K ε t) (ENNReal.ofReal ((7 : ℝ) / 5)) volume := by
    filter_upwards [hKε_ae_meas] with t ht
    refine ⟨ht, lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hM_ne_top)⟩
    simpa [hp75_eq] using (hK_bd ε hε t).2
  -- Joint measurability of (t, x) ↦ spatialConv (K ε t) ε x
  have hKtilde_meas : AEStronglyMeasurable
      (fun p : ℝ × R3 => spatialConv (K ε p.1) ε p.2) (volume.prod volume) := by
    have hprod : StronglyMeasurable
        (fun q : (ℝ × R3) × R3 => K' (q.1.1, q.2) * gaussianKernel ε (q.1.2 - q.2)) :=
      (hK'm.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).mul
        ((continuous_gaussianKernel ε).comp
          ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable
    have hK'tilde_m : StronglyMeasurable
        (fun p : ℝ × R3 => spatialConv (fun y => K' (p.1, y)) ε p.2) :=
      hprod.integral_prod_right'
    refine hK'tilde_m.aestronglyMeasurable.congr ?_
    have hae_fst : ∀ᵐ p : ℝ × R3 ∂(volume.prod volume),
        (K ε p.1) =ᵐ[volume] (fun y : R3 => K' (p.1, y)) :=
      Measure.quasiMeasurePreserving_fst.ae hK'ae_slice
    filter_upwards [hae_fst] with p hp
    unfold spatialConv
    refine integral_congr_ae ?_
    filter_upwards [hp] with y hy
    rw [hy]
  -- Joint integrability of the integrand on ℝ × R3
  set F_st : ℝ × R3 → ℝ := fun p =>
    f p.2 * (K ε p.1 p.2 - spatialConv (K ε p.1) ε p.2) * φ p
  have hF_st_meas : AEStronglyMeasurable F_st (volume.prod volume) :=
    ((hf72.1.comp_snd).mul (hKε_meas.sub hKtilde_meas)).mul hφ_cd.continuous.aestronglyMeasurable
  have hI_bound : ∀ᵐ t : ℝ,
      ∫⁻ x : R3, ‖F_st (t, x)‖ₑ ≤
        Set.indicator (Set.Icc (-T) T) (fun _ => ENNReal.ofReal Cφ * eLpNorm f (ENNReal.ofReal ((7 : ℝ) / 2)) volume * (M + M)) t := by
    filter_upwards [hKε_ae_Lp] with t hKt
    by_cases ht : t ∈ Set.Icc (-T) T
    · rw [Set.indicator_of_mem ht]
      have hKt_le : eLpNorm (K ε t) (ENNReal.ofReal ((7 : ℝ) / 5)) volume ≤ M := by
        simpa [hp75_eq] using (hK_bd ε hε t).2
      have hKt_conv := memLp_and_eLpNorm_spatialConv_le hε hp75_gt1 hKt
      have hdiff_le : eLpNorm (fun x => K ε t x - spatialConv (K ε t) ε x)
          (ENNReal.ofReal ((7 : ℝ) / 5)) volume ≤ M + M := by
        have hp75_ge1 : (1 : ENNReal) ≤ ENNReal.ofReal ((7 : ℝ) / 5) := by
          simpa using ENNReal.ofReal_le_ofReal hp75_gt1.le
        exact le_trans (eLpNorm_sub_le hKt.1 hKt_conv.1.1 hp75_ge1)
          (add_le_add hKt_le (le_trans hKt_conv.2 hKt_le))
      have hpt : ∀ x : R3, ‖F_st (t, x)‖ₑ ≤
          ENNReal.ofReal Cφ * (‖f x‖ₑ * ‖K ε t x - spatialConv (K ε t) ε x‖ₑ) := by
        intro x
        dsimp only [F_st]
        rw [enorm_mul, enorm_mul, mul_comm _ ‖φ (t, x)‖ₑ, ← mul_assoc]
        calc ‖φ (t, x)‖ₑ * ‖f x‖ₑ * ‖K ε t x - spatialConv (K ε t) ε x‖ₑ
            ≤ ENNReal.ofReal Cφ * ‖f x‖ₑ * ‖K ε t x - spatialConv (K ε t) ε x‖ₑ := by
              gcongr; rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hφ_le _)
          _ = ENNReal.ofReal Cφ * (‖f x‖ₑ * ‖K ε t x - spatialConv (K ε t) ε x‖ₑ) := by ring
      calc ∫⁻ x : R3, ‖F_st (t, x)‖ₑ
          ≤ ∫⁻ x : R3, ENNReal.ofReal Cφ * (‖f x‖ₑ * ‖K ε t x - spatialConv (K ε t) ε x‖ₑ) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal Cφ * ∫⁻ x : R3, ‖f x‖ₑ * ‖K ε t x - spatialConv (K ε t) ε x‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal Cφ * (eLpNorm f (ENNReal.ofReal ((7 : ℝ) / 2)) volume *
              eLpNorm (fun x => K ε t x - spatialConv (K ε t) ε x) (ENNReal.ofReal ((7 : ℝ) / 5)) volume) := by
            gcongr
            have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
              hf72.1.enorm (hKt.1.sub hKt_conv.1.1).enorm
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
            simpa only [Pi.mul_apply, Pi.sub_apply] using hhol
        _ ≤ ENNReal.ofReal Cφ * eLpNorm f (ENNReal.ofReal ((7 : ℝ) / 2)) volume * (M + M) := by
            rw [mul_assoc]; gcongr
    · rw [Set.indicator_of_notMem ht]
      have htabs : T < |t| := by
        rw [Set.mem_Icc] at ht; push Not at ht
        by_cases hle : -T ≤ t
        · have := ht hle; rw [abs_of_nonneg (by linarith)]; exact this
        · push Not at hle; rw [abs_of_neg (by linarith)]; linarith
      have hzero : ∀ x : R3, ‖F_st (t, x)‖ₑ = 0 := fun x => by
        simp [F_st, hφ_zero t htabs x]
      simp [hzero]
  have hF_st_int : Integrable F_st (volume.prod volume) := by
    refine ⟨hF_st_meas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hF_st_meas.enorm]
    refine lt_of_le_of_lt (lintegral_mono_ae hI_bound) ?_
    rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf72.2)
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hM_ne_top, lt_top_iff_ne_top.mpr hM_ne_top⟩)
  -- Apply Fubini in (t, x)
  have hfub : ∫ p : ℝ × R3, F_st p = ∫ t : ℝ, ∫ x : R3, F_st (t, x) := by
    rw [Measure.volume_eq_prod]; exact MeasureTheory.integral_prod F_st hF_st_int
  change ‖∫ p : ℝ × R3, F_st p‖ ≤ (2 * T) * (E ε * M.toReal)
  rw [hfub]
  -- Pointwise bound on the inner spatial integral for a.e. t
  have hinner_bd : ∀ᵐ t : ℝ,
      ‖∫ x : R3, F_st (t, x)‖ ≤ Set.indicator (Set.Icc (-T) T) (fun _ => E ε * M.toReal) t := by
    filter_upwards [hKε_ae_Lp] with t hKt
    by_cases ht : t ∈ Set.Icc (-T) T
    · rw [Set.indicator_of_mem ht]
      set ψ : R3 → ℝ := fun x => f x * φ (t, x)
      have hψ_mem : MemLp ψ (ENNReal.ofReal ((7 : ℝ) / 2)) volume := hψ_Lp t
      have hKt_conv := (memLp_and_eLpNorm_spatialConv_le hε hp75_gt1 hKt).1
      have hψ_conv := (memLp_and_eLpNorm_spatialConv_le hε hp72_gt1 hψ_mem).1
      have hI_eq : ∫ x : R3, F_st (t, x) =
          ∫ x : R3, (ψ x - spatialConv ψ ε x) * K ε t x := by
        have h1 : (fun x : R3 => F_st (t, x)) =
            (fun x => ψ x * K ε t x - ψ x * spatialConv (K ε t) ε x) := by
          ext x; dsimp only [F_st, ψ]; ring
        have h2 : (fun x : R3 => (ψ x - spatialConv ψ ε x) * K ε t x) =
            (fun x => ψ x * K ε t x - spatialConv ψ ε x * K ε t x) := by
          ext x; ring
        have : (ENNReal.ofReal ((7 : ℝ) / 2)).HolderConjugate (ENNReal.ofReal ((7 : ℝ) / 5)) :=
          ennreal_holderConjugate_of_real hpq
        have hi1 : Integrable (fun x : R3 => ψ x * K ε t x) volume := hψ_mem.integrable_mul hKt
        have hi2 : Integrable (fun x : R3 => ψ x * spatialConv (K ε t) ε x) volume :=
          hψ_mem.integrable_mul hKt_conv
        have hi3 : Integrable (fun x : R3 => spatialConv ψ ε x * K ε t x) volume :=
          hψ_conv.integrable_mul hKt
        rw [h1, h2, integral_sub hi1 hi2, integral_sub hi1 hi3,
          spatialConv_symm_integral hε hψ_mem hKt]
      rw [hI_eq]
      have hKt_le : eLpNorm (K ε t) (ENNReal.ofReal ((7 : ℝ) / 5)) volume ≤ M := by
        simpa [hp75_eq] using (hK_bd ε hε t).2
      have hnorm_le : ENNReal.ofReal ‖∫ x : R3, (ψ x - spatialConv ψ ε x) * K ε t x‖ ≤
          ENNReal.ofReal (E ε * M.toReal) := by
        have hdiff_meas : AEStronglyMeasurable (fun x => ψ x - spatialConv ψ ε x) volume :=
          hψ_mem.1.sub hψ_conv.1
        calc ENNReal.ofReal ‖∫ x : R3, (ψ x - spatialConv ψ ε x) * K ε t x‖
            = ‖∫ x : R3, (ψ x - spatialConv ψ ε x) * K ε t x‖ₑ := ofReal_norm _
          _ ≤ ∫⁻ x : R3, ‖(ψ x - spatialConv ψ ε x) * K ε t x‖ₑ :=
              enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ x : R3, ‖ψ x - spatialConv ψ ε x‖ₑ * ‖K ε t x‖ₑ := by
              congr 1; ext x; exact enorm_mul _ _
          _ ≤ eLpNorm (fun x => ψ x - spatialConv ψ ε x) (ENNReal.ofReal ((7 : ℝ) / 2)) volume *
              eLpNorm (K ε t) (ENNReal.ofReal ((7 : ℝ) / 5)) volume := by
              have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hdiff_meas.enorm hKt.1.enorm
              rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
                eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
              simpa only [Pi.mul_apply] using hhol
          _ ≤ ENNReal.ofReal (E ε) * M := mul_le_mul' (hψ_moll_le ε hε t) hKt_le
          _ = ENNReal.ofReal (E ε * M.toReal) := by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hE_int_nonneg ε hε) _),
                ENNReal.ofReal_toReal hM_ne_top]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (Real.rpow_nonneg (hE_int_nonneg ε hε) _) ENNReal.toReal_nonneg)).mp hnorm_le
    · rw [Set.indicator_of_notMem ht]
      have htabs : T < |t| := by
        rw [Set.mem_Icc] at ht; push Not at ht
        by_cases hle : -T ≤ t
        · have := ht hle; rw [abs_of_nonneg (by linarith)]; exact this
        · push Not at hle; rw [abs_of_neg (by linarith)]; linarith
      have hzero : (fun x : R3 => F_st (t, x)) = 0 := by
        ext x; simp [F_st, hφ_zero t htabs x]
      simp [hzero]
  have hbound_int : Integrable (Set.indicator (Set.Icc (-T) T) (fun _ : ℝ => E ε * M.toReal)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  calc ‖∫ t : ℝ, ∫ x : R3, F_st (t, x)‖
      ≤ ∫ t : ℝ, ‖∫ x : R3, F_st (t, x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, Set.indicator (Set.Icc (-T) T) (fun _ => E ε * M.toReal) t :=
        integral_mono_ae (hF_st_int.integral_prod_left.norm) hbound_int hinner_bd
    _ = (2 * T) * (E ε * M.toReal) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring

end OMA.Mo419103Proof

theorem OMA.solution : type_of% @OMA.S_mo_419103.main :=
  OMA.Mo419103Proof.main_proof

