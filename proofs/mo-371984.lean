import OMAStatements.S_mo_371984
import Mathlib

-- Credit: @pankajarm
-- Proof: Gagliardo-Nirenberg-Sobolev (Mathlib) plus Lp interpolation for the embeddings;
-- dilations for q < 3/2 and a log-divergent sum of rescaled bumps for q = ∞.

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace X371984

lemma rpow_mid_le (x : ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    x ^ b ≤ x ^ a + x ^ c := by
  rcases le_total x 1 with h | h
  · exact le_add_right (ENNReal.rpow_le_rpow_of_exponent_ge h hab)
  · exact le_add_left (ENNReal.rpow_le_rpow_of_exponent_le h hbc)

lemma interp {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α → E} (hf : AEStronglyMeasurable f μ) {a b c : ℝ≥0∞}
    (ha0 : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≠ ⊤) (hb1 : 1 ≤ b) :
    eLpNorm f b μ ≤ 2 * (eLpNorm f a μ + eLpNorm f c μ) := by
  set t := eLpNorm f a μ + eLpNorm f c μ with ht_def
  by_cases ht : t = ⊤
  · rw [ht]; simp
  by_cases ht0 : t = 0
  · have h0 : eLpNorm f a μ = 0 := by
      rw [ht_def] at ht0; exact (add_eq_zero.1 ht0).1
    rw [eLpNorm_eq_zero_iff hf ha0.ne'] at h0
    rw [eLpNorm_congr_ae h0]; simp
  have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top hc hbc
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top hb_top hab
  have hb0 : b ≠ 0 := (lt_of_lt_of_le ha0 hab).ne'
  have hc0 : c ≠ 0 := (lt_of_lt_of_le ha0 (hab.trans hbc)).ne'
  set g : α → E := (t.toReal)⁻¹ • f with hg
  have htr : 0 < t.toReal := ENNReal.toReal_pos ht0 ht
  have hnorm : ‖(t.toReal)⁻¹‖ₑ = t⁻¹ := by
    rw [Real.enorm_of_nonneg (inv_nonneg.2 htr.le), ENNReal.ofReal_inv_of_pos htr,
      ENNReal.ofReal_toReal ht]
  have hgp : ∀ p, eLpNorm g p μ = t⁻¹ * eLpNorm f p μ := fun p => by
    rw [hg, eLpNorm_const_smul, hnorm]
  have hfg : f = t.toReal • g := by
    rw [hg, smul_smul, mul_inv_cancel₀ htr.ne', one_smul]
  have hgm : AEStronglyMeasurable g μ := hf.const_smul _
  have hle1 : ∀ p, eLpNorm f p μ ≤ t → eLpNorm g p μ ≤ 1 := fun p hp => by
    rw [hgp]
    calc t⁻¹ * eLpNorm f p μ ≤ t⁻¹ * t := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel ht0 ht
  have hga : eLpNorm g a μ ≤ 1 := hle1 a le_self_add
  have hgc : eLpNorm g c μ ≤ 1 := hle1 c le_add_self
  have hint : ∀ p, 0 < p → p ≠ ⊤ → eLpNorm g p μ ≤ 1 →
      ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ ≤ 1 := fun p hp0 hptop h => by
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hpr, ← eLpNorm_eq_eLpNorm' hp0.ne' hptop]
    exact ENNReal.rpow_le_one h hpr.le
  have hIa := hint a ha0 ha_top hga
  have hIc := hint c (lt_of_lt_of_le ha0 (hab.trans hbc)) hc hgc
  have hIb : ∫⁻ x, ‖g x‖ₑ ^ b.toReal ∂μ ≤ 2 := by
    calc ∫⁻ x, ‖g x‖ₑ ^ b.toReal ∂μ
        ≤ ∫⁻ x, (‖g x‖ₑ ^ a.toReal + ‖g x‖ₑ ^ c.toReal) ∂μ := by
          apply lintegral_mono; intro x
          exact rpow_mid_le _ (ENNReal.toReal_mono hb_top hab) (ENNReal.toReal_mono hc hbc)
      _ = ∫⁻ x, ‖g x‖ₑ ^ a.toReal ∂μ + ∫⁻ x, ‖g x‖ₑ ^ c.toReal ∂μ :=
          lintegral_add_left' (hgm.enorm.pow_const _) _
      _ ≤ 1 + 1 := add_le_add hIa hIc
      _ = 2 := one_add_one_eq_two
  have hbr : 1 ≤ b.toReal := by
    have := ENNReal.toReal_mono hb_top hb1; simpa using this
  have hgb : eLpNorm g b μ ≤ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hb0 hb_top]
    calc (∫⁻ x, ‖g x‖ₑ ^ b.toReal ∂μ) ^ (1 / b.toReal) ≤ 2 ^ (1 / b.toReal) :=
          ENNReal.rpow_le_rpow hIb (by positivity)
      _ ≤ 2 ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          (by rw [div_le_one (by linarith)]; exact hbr)
      _ = 2 := ENNReal.rpow_one 2
  rw [hfg, eLpNorm_const_smul, Real.enorm_of_nonneg htr.le, ENNReal.ofReal_toReal ht]
  calc t * eLpNorm g b μ ≤ t * 2 := by gcongr
    _ = 2 * t := mul_comm _ _


open OMA.S_mo_371984

lemma e0 (u : R3 → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => iteratedFDeriv ℝ 0 u x) p volume = eLpNorm u p volume :=
  eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => by simp)

lemma e1 (u : R3 → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => iteratedFDeriv ℝ 1 u x) p volume = eLpNorm (fderiv ℝ u) p volume :=
  eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => by rw [norm_iteratedFDeriv_one])

lemma n2 (u : R3 → ℝ) (x : R3) : ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := u) (n := 1) (x := x)
  rw [norm_iteratedFDeriv_one] at this
  exact this.symm

lemma e2 (u : R3 → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => iteratedFDeriv ℝ 2 u x) p volume =
      eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume :=
  eLpNorm_congr_norm_ae (f := fun x => iteratedFDeriv ℝ 2 u x) (g := fderiv ℝ (fderiv ℝ u))
    (Filter.Eventually.of_forall fun x => n2 u x)

lemma sob2 (u : R3 → ℝ) (p : ℝ≥0∞) : sobolevNorm 2 p u =
    eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume +
      eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume := by
  simp only [sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e0, e1, e2]

lemma sob1 (u : R3 → ℝ) (p : ℝ≥0∞) : sobolevNorm 1 p u =
    eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume := by
  simp only [sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e0, e1]

lemma finrank3 : Module.finrank ℝ R3 = 3 := by simp

lemma tf1 {u : R3 → ℝ} (hu : IsTestFn u) : ContDiff ℝ 1 u :=
  hu.1.of_le (by exact_mod_cast le_top)

lemma tf2 {u : R3 → ℝ} (hu : IsTestFn u) : ContDiff ℝ 1 (fderiv ℝ u) :=
  hu.1.fderiv_right (by first | simp | norm_cast)

lemma tf2s {u : R3 → ℝ} (hu : IsTestFn u) : HasCompactSupport (fderiv ℝ u) :=
  hu.2.fderiv (𝕜 := ℝ)

/-- GNS with a general exponent `p ∈ [1,3)`. -/
lemma gns {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (p p' : ℝ≥0) (hp : 1 ≤ p) (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (3 : ℝ)⁻¹) :
    ∃ K : ℝ≥0, ∀ v : R3 → F, ContDiff ℝ 1 v → HasCompactSupport v →
      eLpNorm v p' (volume : Measure R3) ≤ K * eLpNorm (fderiv ℝ v) p volume := by
  refine ⟨SNormLESNormFDerivOfEqConst F (volume : Measure R3) p, fun v hv h2v => ?_⟩
  exact eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure R3) hv h2v hp (by rw [finrank3]; norm_num)
    (by rw [finrank3]; exact_mod_cast hp')

lemma gns32 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ K : ℝ≥0, ∀ v : R3 → F, ContDiff ℝ 1 v → HasCompactSupport v →
      eLpNorm v 3 (volume : Measure R3) ≤ K * eLpNorm (fderiv ℝ v) (3 / 2) volume := by
  obtain ⟨K, hK⟩ := gns (F := F) (3 / 2) 3 (by rw [le_div_iff₀ (by norm_num)]; norm_num) (by norm_num)
  refine ⟨K, fun v hv h2v => ?_⟩
  have := hK v hv h2v
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  have h32 : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rwa [h3, h32] at this

lemma part1 : SobolevEmbeds 2 (3 / 2) 1 3 := by
  obtain ⟨K1, hK1⟩ := gns32 (F := ℝ)
  obtain ⟨K2, hK2⟩ := gns32 (F := R3 →L[ℝ] ℝ)
  refine ⟨K1 + K2, fun u hu => ?_⟩
  rw [sob1, sob2]
  have a1 := hK1 u (tf1 hu) hu.2
  have a2 := hK2 (fderiv ℝ u) (tf2 hu) (tf2s hu)
  set x := eLpNorm u (3 / 2) volume
  set y := eLpNorm (fderiv ℝ u) (3 / 2) volume
  set z := eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume
  calc _ ≤ (K1 : ℝ≥0∞) * y + K2 * z := add_le_add a1 a2
    _ ≤ (K1 : ℝ≥0∞) * (x + y + z) + K2 * (x + y + z) := by
        gcongr
        · exact le_add_right (le_add_left le_rfl)
        · exact le_add_left le_rfl
    _ = _ := by push_cast; ring


lemma c32 : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 := by
  rw [ENNReal.coe_div (by norm_num)]; norm_num

lemma one_le_32 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num

lemma pos_dir (q : ℝ≥0∞) (hq : 3 / 2 ≤ q) (hqt : q ≠ ⊤) : LebesgueEmbeds 2 (3 / 2) q := by
  obtain ⟨K1, hK1⟩ := gns32 (F := ℝ)
  obtain ⟨K2, hK2⟩ := gns32 (F := R3 →L[ℝ] ℝ)
  have hq1 : 1 ≤ q := le_trans one_le_32 hq
  rcases le_or_gt q 3 with h3 | h3
  · refine ⟨2 * (1 + K1), fun u hu => ?_⟩
    rw [sob2]
    have i1 := interp (μ := volume) hu.1.continuous.aestronglyMeasurable (a := 3 / 2) (b := q)
      (c := 3) (by norm_num) hq h3 (by norm_num) hq1
    have a1 := hK1 u (tf1 hu) hu.2
    set x := eLpNorm u (3 / 2) volume
    set y := eLpNorm (fderiv ℝ u) (3 / 2) volume
    set z := eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume
    calc eLpNorm u q volume ≤ 2 * (x + K1 * y) := i1.trans (by gcongr)
      _ ≤ 2 * ((x + y + z) + K1 * (x + y + z)) := by
          gcongr
          · exact le_add_right le_self_add
          · exact le_add_right (le_add_left le_rfl)
      _ = _ := by push_cast; ring
  · set r := q.toReal with hr
    have hr3 : 3 < r := by
      have := ENNReal.toReal_strict_mono hqt h3; simpa [hr] using this
    set p : ℝ≥0 := ⟨(r⁻¹ + 3⁻¹)⁻¹, by positivity⟩ with hp
    have hpr : (p : ℝ) = (r⁻¹ + 3⁻¹)⁻¹ := rfl
    have hrpos : 0 < r := by linarith
    have hp_lo : (3 / 2 : ℝ) ≤ p := by
      rw [hpr, le_inv_comm₀ (by norm_num) (by positivity)]
      have : r⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hr3.le
      linarith
    have hp_hi : (p : ℝ) ≤ 3 := by
      rw [hpr, inv_le_comm₀ (by positivity) (by norm_num)]
      have : 0 < r⁻¹ := inv_pos.2 hrpos
      linarith
    obtain ⟨Kp, hKp⟩ := gns (F := ℝ) p q.toNNReal
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
      (by rw [hpr, ENNReal.coe_toNNReal_eq_toReal, ← hr, inv_inv]; ring)
    refine ⟨2 * Kp * (1 + K2), fun u hu => ?_⟩
    rw [sob2]
    have b1 := hKp u (tf1 hu) hu.2
    rw [ENNReal.coe_toNNReal hqt] at b1
    have hpe_lo : (3 / 2 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by
      rw [← c32, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast; exact hp_lo
    have hpe_hi : (p : ℝ≥0∞) ≤ 3 := by
      have : (p : ℝ≥0∞) ≤ ((3 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast; exact hp_hi
      simpa using this
    have i1 := interp (μ := volume) (tf2 hu).continuous.aestronglyMeasurable (a := 3 / 2)
      (b := (p : ℝ≥0∞)) (c := 3) (by norm_num) hpe_lo hpe_hi (by norm_num)
      (le_trans one_le_32 hpe_lo)
    have a2 := hK2 (fderiv ℝ u) (tf2 hu) (tf2s hu)
    set x := eLpNorm u (3 / 2) volume
    set y := eLpNorm (fderiv ℝ u) (3 / 2) volume
    set z := eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume
    calc eLpNorm u q volume ≤ Kp * (2 * (y + K2 * z)) := b1.trans (by gcongr; exact i1.trans (by gcongr))
      _ ≤ Kp * (2 * ((x + y + z) + K2 * (x + y + z))) := by
          gcongr
          · exact le_add_right (le_add_left le_rfl)
          · exact le_add_left le_rfl
      _ = _ := by push_cast; ring




lemma comp_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} (c : ℝ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => R3) F) :
    M.compContinuousLinearMap (fun _ => c • ContinuousLinearMap.id ℝ R3) = c ^ j • M := by
  ext m
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  rw [show (fun i => c • m i) = fun i => (fun _ => c) i • m i from rfl,
    ContinuousMultilinearMap.map_smul_univ]
  simp

lemma iter_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : R3 → F}
    (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (j : ℕ) (x : R3) :
    iteratedFDeriv ℝ j (fun y => φ (c • y)) x = c ^ j • iteratedFDeriv ℝ j φ (c • x) := by
  have := (c • ContinuousLinearMap.id ℝ R3).iteratedFDeriv_comp_right hφ x (i := j)
    (by exact_mod_cast le_top)
  rw [comp_scale] at this
  exact this

lemma Lp_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : R3 → F}
    (hg : Continuous g) {c : ℝ} (hc : 0 < c) (p : ℝ≥0∞) :
    eLpNorm (fun x => g (c • x)) p volume =
      ENNReal.ofReal (c ^ 3)⁻¹ ^ (1 / p).toReal * eLpNorm g p volume := by
  have hm : AEMeasurable (fun x : R3 => c • x) volume :=
    (continuous_const_smul c).measurable.aemeasurable
  have h1 := eLpNorm_map_measure (p := p) hg.aestronglyMeasurable hm
  rw [Measure.map_addHaar_smul volume hc.ne', finrank3] at h1
  have hne : ENNReal.ofReal |(c ^ 3)⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [eLpNorm_smul_measure_of_ne_zero hne] at h1
  rw [abs_of_pos (by positivity)] at h1
  exact h1.symm

lemma DL {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : R3 → F}
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c) (j : ℕ) (p : ℝ≥0∞) :
    eLpNorm (fun x => iteratedFDeriv ℝ j (fun y => φ (c • y)) x) p volume =
      ENNReal.ofReal (c ^ j) * (ENNReal.ofReal (c ^ 3)⁻¹ ^ (1 / p).toReal *
        eLpNorm (fun x => iteratedFDeriv ℝ j φ x) p volume) := by
  have hfun : (fun x => iteratedFDeriv ℝ j (fun y => φ (c • y)) x) =
      (c ^ j) • (fun x => iteratedFDeriv ℝ j φ (c • x)) := by
    funext x; rw [iter_scale hφ]; rfl
  rw [hfun, eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity),
    Lp_scale (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)) hc]


/-- The bump used in the counterexamples: `1` on the unit ball, supported in the ball of radius 2. -/
noncomputable def bmp : ContDiffBump (0 : R3) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def φ0 : R3 → ℝ := fun x => bmp x

lemma φ0_smooth : ContDiff ℝ ∞ φ0 := bmp.contDiff

lemma φ0_zero : φ0 0 = 1 := bmp.one_of_mem_closedBall (by simp [bmp])

lemma φ0_supp {y : R3} (h : φ0 y ≠ 0) : ‖y‖ < 2 := by
  have : y ∈ Function.support (fun x => bmp x) := h
  rw [bmp.support_eq] at this
  simpa [bmp] using this

lemma φ0_cs : HasCompactSupport φ0 := bmp.hasCompactSupport

lemma φ0_test : IsTestFn φ0 := ⟨φ0_smooth, φ0_cs⟩

lemma scaled_test {φ : R3 → ℝ} (hφ : IsTestFn φ) {c : ℝ} (hc : c ≠ 0) :
    IsTestFn (fun x => φ (c • x)) :=
  ⟨hφ.1.comp (contDiff_const_smul c), hφ.2.comp_smul hc⟩

lemma d2_supp {y : R3} (h : iteratedFDeriv ℝ 2 φ0 y ≠ 0) : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 := by
  constructor
  · by_contra hlt
    push Not at hlt
    apply h
    have hev : φ0 =ᶠ[nhds y] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball (0 : R3) 1 by simpa using hlt)]
        with z hz
      exact bmp.one_of_mem_closedBall (by simpa [bmp] using (Metric.ball_subset_closedBall hz))
    rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]
    rfl
  · by_contra hlt
    push Not at hlt
    apply h
    have hy : y ∉ tsupport φ0 := by
      rw [show tsupport φ0 = tsupport (fun x => bmp x) from rfl, bmp.tsupport_eq]
      simpa [bmp] using hlt
    by_contra hne
    exact hy (support_iteratedFDeriv_subset 2 hne)

lemma iter_test_memLp {φ : R3 → ℝ} (hφ : IsTestFn φ) (j : ℕ) (p : ℝ≥0∞) :
    eLpNorm (fun x => iteratedFDeriv ℝ j φ x) p volume < ⊤ :=
  ((hφ.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).memLp_of_hasCompactSupport
    (hφ.2.iteratedFDeriv j)).eLpNorm_lt_top

lemma sob_lt_top {φ : R3 → ℝ} (hφ : IsTestFn φ) (k : ℕ) (p : ℝ≥0∞) : sobolevNorm k p φ < ⊤ := by
  unfold sobolevNorm
  exact ENNReal.sum_lt_top.2 fun j _ => iter_test_memLp hφ j p


lemma real_contra {a n K : ℝ} (ha : 2 < a) (hn : 0 < n)
    (h : ∀ R : ℝ, 1 ≤ R → R ^ a * n ≤ K * R ^ (2 : ℝ)) : False := by
  have ht := tendsto_rpow_atTop (show 0 < a - 2 by linarith)
  obtain ⟨R, hR⟩ := ((ht.eventually_gt_atTop (K / n)).and
    (Filter.eventually_ge_atTop 1)).exists
  have hR1 := hR.2
  have hR2 := hR.1
  have hR0 : 0 < R := by linarith
  have hsplit : R ^ a = R ^ (a - 2) * R ^ (2 : ℝ) := by
    rw [← Real.rpow_add hR0]; ring_nf
  have := h R hR1
  rw [hsplit] at this
  have h2 : 0 < R ^ (2 : ℝ) := by positivity
  have : K / n * n < R ^ (a - 2) * n := by gcongr
  rw [div_mul_cancel₀ _ hn.ne'] at this
  nlinarith

lemma c32p : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 := by
  rw [ENNReal.coe_div (by norm_num)]; norm_num

lemma toReal_32 : (1 / (3 / 2 : ℝ≥0∞)).toReal = 2 / 3 := by
  rw [← c32p, one_div, ← ENNReal.coe_inv (by norm_num), ENNReal.coe_toReal]
  push_cast; norm_num

lemma pw {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : ((R⁻¹) ^ 3)⁻¹ ^ t = R ^ (3 * t) := by
  rw [inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num

lemma sob_scale_le {R : ℝ} (hR : 1 ≤ R) :
    sobolevNorm 2 (3 / 2) (fun x => φ0 (R⁻¹ • x)) ≤
      ENNReal.ofReal (R ^ (2 : ℝ)) * sobolevNorm 2 (3 / 2) φ0 := by
  have hR0 : 0 < R := by linarith
  unfold sobolevNorm
  rw [Finset.mul_sum]
  gcongr with j hj
  rw [DL φ0_smooth (inv_pos.2 hR0) j (3 / 2), toReal_32,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), pw hR0.le,
    show (3 : ℝ) * (2 / 3) = 2 by norm_num]
  calc ENNReal.ofReal (R⁻¹ ^ j) * (ENNReal.ofReal (R ^ (2 : ℝ)) *
        eLpNorm (fun x => iteratedFDeriv ℝ j φ0 x) (3 / 2) volume)
      ≤ 1 * (ENNReal.ofReal (R ^ (2 : ℝ)) *
        eLpNorm (fun x => iteratedFDeriv ℝ j φ0 x) (3 / 2) volume) := by
        gcongr
        rw [ENNReal.ofReal_le_one]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
    _ = _ := one_mul _

lemma neg_small (q : ℝ≥0∞) (hq1 : 1 ≤ q) (hq : q < 3 / 2) : ¬ LebesgueEmbeds 2 (3 / 2) q := by
  rintro ⟨C, hC⟩
  have hqt : q ≠ ⊤ := ne_top_of_lt (hq.trans_le le_top) |> fun _ => by
    intro h; rw [h] at hq; exact absurd hq (not_lt.2 le_top)
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  set r := q.toReal with hr
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hqt hq1; simpa [hr] using this
  have hr32 : r < 3 / 2 := by
    have := ENNReal.toReal_strict_mono (by rw [← c32p]; exact ENNReal.coe_ne_top) hq
    rw [← c32p, ENNReal.coe_toReal] at this; simpa [hr] using this
  have htr : (1 / q).toReal = 1 / r := by
    rw [ENNReal.toReal_div]; simp [hr]
  set Nq := eLpNorm φ0 q volume
  set S0 := sobolevNorm 2 (3 / 2) φ0
  have hNq_top : Nq < ⊤ :=
    (φ0_smooth.continuous.memLp_of_hasCompactSupport φ0_cs).eLpNorm_lt_top
  have hNq0 : Nq ≠ 0 := by
    intro h0
    rw [eLpNorm_eq_zero_iff φ0_smooth.continuous.aestronglyMeasurable hq0] at h0
    have := (Continuous.ae_eq_iff_eq volume φ0_smooth.continuous continuous_zero).1 h0
    have h1 := congrFun this 0
    rw [φ0_zero] at h1; simp at h1
  have hS0 : S0 < ⊤ := sob_lt_top φ0_test 2 _
  apply real_contra (a := 3 / r) (n := Nq.toReal) (K := C * S0.toReal)
    (by rw [lt_div_iff₀ (by linarith)]; linarith) (ENNReal.toReal_pos hNq0 hNq_top.ne)
  intro R hR
  have hR0 : 0 < R := by linarith
  have h1 := hC _ (scaled_test φ0_test (inv_ne_zero hR0.ne'))
  rw [Lp_scale φ0_smooth.continuous (inv_pos.2 hR0), htr,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), pw hR0.le] at h1
  have h2 : ENNReal.ofReal (R ^ (3 * (1 / r))) * Nq ≤
      (C : ℝ≥0∞) * (ENNReal.ofReal (R ^ (2 : ℝ)) * S0) :=
    h1.trans (by gcongr; exact sob_scale_le hR)
  have hfin : (C : ℝ≥0∞) * (ENNReal.ofReal (R ^ (2 : ℝ)) * S0) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS0.ne)
  have h3 := ENNReal.toReal_mono hfin h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at h3
  have he : (3 : ℝ) * (1 / r) = 3 / r := by ring
  rw [he] at h3
  linarith


noncomputable def cc (k : ℕ) : ℝ := 4 ^ k
noncomputable def aa (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
noncomputable def ψ (k : ℕ) : R3 → ℝ := fun x => φ0 (cc k • x)
noncomputable def uN (N : ℕ) : R3 → ℝ := fun x => ∑ k ∈ Finset.range N, aa k • ψ k x

lemma cc_pos (k : ℕ) : 0 < cc k := by unfold cc; positivity
lemma cc_one (k : ℕ) : 1 ≤ cc k := one_le_pow₀ (by norm_num)
lemma aa_pos (k : ℕ) : 0 < aa k := by unfold aa; positivity
lemma aa_le (k : ℕ) : aa k ≤ 1 := by
  unfold aa; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma ψ_test (k : ℕ) : IsTestFn (ψ k) := scaled_test φ0_test (cc_pos k).ne'

lemma ψ_zero_out (k : ℕ) {x : R3} (hx : 2 < ‖x‖) : ψ k x = 0 := by
  by_contra h
  have := φ0_supp h
  rw [norm_smul, Real.norm_of_nonneg (cc_pos k).le] at this
  nlinarith [cc_one k, norm_nonneg x]

lemma uN_test (N : ℕ) : IsTestFn (uN N) := by
  refine ⟨?_, ?_⟩
  · exact ContDiff.sum fun k _ => (ψ_test k).1.const_smul (aa k)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun x hx => ?_
    have hx' : 2 < ‖x‖ := by simpa using hx
    simp [uN, ψ_zero_out _ hx']

lemma uN_zero (N : ℕ) : uN N 0 = ∑ k ∈ Finset.range N, aa k := by
  simp [uN, ψ, φ0_zero]

lemma uN_iter (N j : ℕ) : (fun x => iteratedFDeriv ℝ j (uN N) x) =
    ∑ k ∈ Finset.range N, fun x => aa k • iteratedFDeriv ℝ j (ψ k) x := by
  funext x
  rw [Finset.sum_apply]
  unfold uN
  rw [iteratedFDeriv_fun_sum_apply]
  · congr 1; funext k
    have hj : ContDiff ℝ j (ψ k) := (ψ_test k).1.of_le (by exact_mod_cast le_top)
    exact iteratedFDeriv_const_smul_apply' hj.contDiffAt
  · intro k _
    have hj : ContDiff ℝ j (ψ k) := (ψ_test k).1.of_le (by exact_mod_cast le_top)
    exact (hj.const_smul (aa k)).contDiffAt

lemma DL32 {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    eLpNorm (fun x => iteratedFDeriv ℝ j (fun y => φ (c • y)) x) (3 / 2) volume =
      ENNReal.ofReal (c ^ j / c ^ 2) * eLpNorm (fun x => iteratedFDeriv ℝ j φ x) (3 / 2) volume := by
  rw [DL hφ hc j, toReal_32, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le]
  norm_num
  rw [div_eq_mul_inv]

lemma enorm_le_top {u : R3 → ℝ} (hu : Continuous u) (x : R3) :
    ‖u x‖ₑ ≤ eLpNorm u ⊤ volume := by
  by_contra h
  push Not at h
  rw [eLpNorm_exponent_top] at h
  have hae := ae_le_eLpNormEssSup (f := u) (μ := volume)
  have hU : IsOpen {y | eLpNormEssSup u volume < ‖u y‖ₑ} :=
    isOpen_lt continuous_const hu.enorm
  have hpos := hU.measure_pos volume ⟨x, h⟩
  have h0 : volume {y | ¬ (‖u y‖ₑ ≤ eLpNormEssSup u volume)} = 0 := ae_iff.1 hae
  apply hpos.ne'
  rw [← h0]
  congr 1
  ext y; simp

lemma sum_rpow_le_of_disj {ι V : Type*} [NormedAddCommGroup V] (s : Finset ι) (f : ι → V)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0) {p : ℝ} (hp : 0 < p) :
    ‖∑ i ∈ s, f i‖ₑ ^ p ≤ ∑ i ∈ s, ‖f i‖ₑ ^ p := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => (hd j hj i hi hji).resolve_right hfi)]
    exact Finset.single_le_sum (f := fun i => ‖f i‖ₑ ^ p) (fun _ _ => bot_le) hi
  · push Not at h
    rw [Finset.sum_eq_zero h, enorm_zero, ENNReal.zero_rpow_of_pos hp]
    exact bot_le

lemma d2ψ_ne {k : ℕ} {x : R3} (h : iteratedFDeriv ℝ 2 (ψ k) x ≠ 0) :
    1 ≤ cc k * ‖x‖ ∧ cc k * ‖x‖ ≤ 2 := by
  have h' : iteratedFDeriv ℝ 2 φ0 (cc k • x) ≠ 0 := by
    intro h0; apply h
    rw [show ψ k = fun y => φ0 (cc k • y) from rfl, iter_scale φ0_smooth, h0, smul_zero]
  have := d2_supp h'
  rwa [norm_smul, Real.norm_of_nonneg (cc_pos k).le] at this

lemma d2ψ_disj (k l : ℕ) (hkl : k ≠ l) (x : R3) :
    iteratedFDeriv ℝ 2 (ψ k) x = 0 ∨ iteratedFDeriv ℝ 2 (ψ l) x = 0 := by
  by_contra hc
  push Not at hc
  have h1 := d2ψ_ne hc.1
  have h2 := d2ψ_ne hc.2
  have key : ∀ a b : ℕ, a < b → 4 * cc a ≤ cc b := fun a b hab => by
    unfold cc
    calc (4 : ℝ) * 4 ^ a = 4 ^ (a + 1) := by ring
      _ ≤ 4 ^ b := pow_le_pow_right₀ (by norm_num) hab
  have hn := norm_nonneg x
  rcases lt_or_gt_of_ne hkl with h | h
  · have := key k l h; nlinarith
  · have := key l k h; nlinarith



lemma le_inf (j : ℕ) : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top

lemma quarter_pow (k : ℕ) : ENNReal.ofReal ((1 / 4 : ℝ) ^ k) = (4⁻¹ : ℝ≥0∞) ^ k := by
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

lemma coef_le (k j : ℕ) (hj : j ≤ 1) : aa k * (cc k ^ j / cc k ^ 2) ≤ (1 / 4 : ℝ) ^ k := by
  have hc := cc_pos k
  have hc1 := cc_one k
  have h1 : cc k ^ j ≤ cc k := by
    calc cc k ^ j ≤ cc k ^ 1 := pow_le_pow_right₀ hc1 hj
      _ = cc k := pow_one _
  have h2 : cc k ^ j / cc k ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / 4 : ℝ) ^ k * cc k ^ 2 = cc k := by
      unfold cc
      rw [← pow_mul, show k * 2 = k + k by ring, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    linarith
  calc aa k * (cc k ^ j / cc k ^ 2) ≤ 1 * (cc k ^ j / cc k ^ 2) := by
        gcongr; exact aa_le k
    _ ≤ _ := by rw [one_mul]; exact h2

lemma E01 (N j : ℕ) (hj : j ≤ 1) :
    eLpNorm (fun x => iteratedFDeriv ℝ j (uN N) x) (3 / 2) volume ≤
      (∑' k : ℕ, (4⁻¹ : ℝ≥0∞) ^ k) * eLpNorm (fun x => iteratedFDeriv ℝ j φ0 x) (3 / 2) volume := by
  set Ej := eLpNorm (fun x => iteratedFDeriv ℝ j φ0 x) (3 / 2) volume
  rw [uN_iter]
  calc _ ≤ ∑ k ∈ Finset.range N,
        eLpNorm (fun x => aa k • iteratedFDeriv ℝ j (ψ k) x) (3 / 2) volume :=
        eLpNorm_sum_le (fun k _ => (((ψ_test k).1.continuous_iteratedFDeriv
          (by exact_mod_cast le_top)).const_smul (aa k)).aestronglyMeasurable) one_le_32
    _ = ∑ k ∈ Finset.range N, ENNReal.ofReal (aa k) *
          (ENNReal.ofReal (cc k ^ j / cc k ^ 2) * Ej) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (fun x => aa k • iteratedFDeriv ℝ j (ψ k) x) =
          aa k • (fun x => iteratedFDeriv ℝ j (ψ k) x) from rfl, eLpNorm_const_smul,
          Real.enorm_of_nonneg (aa_pos k).le]
        rw [show ψ k = fun y => φ0 (cc k • y) from rfl, DL32 φ0_smooth (cc_pos k)]
    _ ≤ ∑ k ∈ Finset.range N, (4⁻¹ : ℝ≥0∞) ^ k * Ej := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (aa_pos k).le, ← quarter_pow]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (coef_le k j hj)) bot_le
    _ = (∑ k ∈ Finset.range N, (4⁻¹ : ℝ≥0∞) ^ k) * Ej := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _

lemma toReal_32' : (3 / 2 : ℝ≥0∞).toReal = 3 / 2 := by
  rw [← c32p, ENNReal.coe_toReal]; push_cast; norm_num

lemma lint_eq {V : Type*} [NormedAddCommGroup V] (g : R3 → V) :
    ∫⁻ x, ‖g x‖ₑ ^ ((3 : ℝ) / 2) ∂volume = eLpNorm g (3 / 2) volume ^ ((3 : ℝ) / 2) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by rw [← c32p]; exact ENNReal.coe_ne_top), toReal_32',
    lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num)]

lemma E2b (N : ℕ) :
    eLpNorm (fun x => iteratedFDeriv ℝ 2 (uN N) x) (3 / 2) volume ≤
      ((∑' k : ℕ, ENNReal.ofReal (aa k) ^ ((3 : ℝ) / 2)) *
        eLpNorm (fun x => iteratedFDeriv ℝ 2 φ0 x) (3 / 2) volume ^ ((3 : ℝ) / 2)) ^
          ((3 : ℝ) / 2)⁻¹ := by
  set E2 := eLpNorm (fun x => iteratedFDeriv ℝ 2 φ0 x) (3 / 2) volume
  rw [ENNReal.le_rpow_inv_iff (by norm_num), ← lint_eq]
  have hpt : ∀ x, iteratedFDeriv ℝ 2 (uN N) x =
      ∑ k ∈ Finset.range N, aa k • iteratedFDeriv ℝ 2 (ψ k) x := fun x => by
    have := congrFun (uN_iter N 2) x
    rw [Finset.sum_apply] at this
    exact this
  have hmeas : ∀ k, Continuous (fun x => aa k • iteratedFDeriv ℝ 2 (ψ k) x) := fun k =>
    ((ψ_test k).1.continuous_iteratedFDeriv (le_inf 2)).const_smul (aa k)
  calc ∫⁻ x, ‖iteratedFDeriv ℝ 2 (uN N) x‖ₑ ^ ((3 : ℝ) / 2) ∂volume
      ≤ ∫⁻ x, ∑ k ∈ Finset.range N, ‖aa k • iteratedFDeriv ℝ 2 (ψ k) x‖ₑ ^ ((3 : ℝ) / 2)
          ∂volume := by
        apply lintegral_mono; intro x
        dsimp only
        rw [hpt]
        apply sum_rpow_le_of_disj _ _ _ (by norm_num)
        intro i _ j _ hij
        rcases d2ψ_disj i j hij x with h | h
        · left; rw [h, smul_zero]
        · right; rw [h, smul_zero]
    _ = ∑ k ∈ Finset.range N, ∫⁻ x, ‖aa k • iteratedFDeriv ℝ 2 (ψ k) x‖ₑ ^ ((3 : ℝ) / 2)
          ∂volume :=
        lintegral_finset_sum' _ fun k _ => (hmeas k).aestronglyMeasurable.enorm.pow_const _
    _ = ∑ k ∈ Finset.range N, ENNReal.ofReal (aa k) ^ ((3 : ℝ) / 2) * E2 ^ ((3 : ℝ) / 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lint_eq (fun x => aa k • iteratedFDeriv ℝ 2 (ψ k) x)]
        rw [show (fun x => aa k • iteratedFDeriv ℝ 2 (ψ k) x) =
          aa k • (fun x => iteratedFDeriv ℝ 2 (ψ k) x) from rfl, eLpNorm_const_smul,
          Real.enorm_of_nonneg (aa_pos k).le,
          show ψ k = fun y => φ0 (cc k • y) from rfl, DL32 φ0_smooth (cc_pos k),
          div_self (by have := cc_pos k; positivity), ENNReal.ofReal_one, one_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ ≤ ∑' k, ENNReal.ofReal (aa k) ^ ((3 : ℝ) / 2) * E2 ^ ((3 : ℝ) / 2) :=
        ENNReal.sum_le_tsum _
    _ = _ := ENNReal.tsum_mul_right

lemma Z_fin : (∑' k : ℕ, ENNReal.ofReal (aa k) ^ ((3 : ℝ) / 2)) ≠ ⊤ := by
  have hs : Summable (fun k : ℕ => (aa k) ^ ((3 : ℝ) / 2)) := by
    have h := (Real.summable_one_div_nat_rpow (p := (3 : ℝ) / 2)).2 (by norm_num)
    rw [← summable_nat_add_iff 1] at h
    refine h.congr fun k => ?_
    unfold aa
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
    push_cast; rfl
  have : (∑' k : ℕ, ENNReal.ofReal (aa k) ^ ((3 : ℝ) / 2)) =
      ENNReal.ofReal (∑' k : ℕ, (aa k) ^ ((3 : ℝ) / 2)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by have := aa_pos k; positivity) hs]
    congr 1; funext k
    rw [ENNReal.ofReal_rpow_of_nonneg (aa_pos k).le (by norm_num)]
  rw [this]; exact ENNReal.ofReal_ne_top

lemma G_fin : (∑' k : ℕ, (4⁻¹ : ℝ≥0∞) ^ k) ≠ ⊤ := by
  rw [ENNReal.tsum_geometric, ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
  exact ENNReal.inv_lt_one.2 (by norm_num)

lemma neg_top : ¬ LebesgueEmbeds 2 (3 / 2) ⊤ := by
  rintro ⟨C, hC⟩
  set G := ∑' k : ℕ, (4⁻¹ : ℝ≥0∞) ^ k
  set Z := ∑' k : ℕ, ENNReal.ofReal (aa k) ^ ((3 : ℝ) / 2)
  set E0 := eLpNorm (fun x => iteratedFDeriv ℝ 0 φ0 x) (3 / 2) volume
  set E1 := eLpNorm (fun x => iteratedFDeriv ℝ 1 φ0 x) (3 / 2) volume
  set E2 := eLpNorm (fun x => iteratedFDeriv ℝ 2 φ0 x) (3 / 2) volume
  set B := G * E0 + G * E1 + (Z * E2 ^ ((3 : ℝ) / 2)) ^ ((3 : ℝ) / 2)⁻¹
  have hB : (C : ℝ≥0∞) * B ≠ ⊤ := by
    have h0 := (iter_test_memLp φ0_test 0 (3 / 2)).ne
    have h1 := (iter_test_memLp φ0_test 1 (3 / 2)).ne
    have h2 := (iter_test_memLp φ0_test 2 (3 / 2)).ne
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top G_fin h0,
      ENNReal.mul_ne_top G_fin h1⟩, ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_⟩
    exact ENNReal.mul_ne_top Z_fin (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h2)
  have hN : ∀ N, (∑ k ∈ Finset.range N, aa k) ≤ ((C : ℝ≥0∞) * B).toReal := fun N => by
    rw [← ENNReal.ofReal_le_iff_le_toReal hB]
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, aa k :=
      Finset.sum_nonneg fun k _ => (aa_pos k).le
    calc ENNReal.ofReal (∑ k ∈ Finset.range N, aa k) = ‖uN N 0‖ₑ := by
          rw [uN_zero, Real.enorm_eq_ofReal hnn]
      _ ≤ eLpNorm (uN N) ⊤ volume := enorm_le_top (uN_test N).1.continuous 0
      _ ≤ C * sobolevNorm 2 (3 / 2) (uN N) := hC _ (uN_test N)
      _ ≤ C * B := by
          gcongr
          simp only [sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          exact add_le_add (add_le_add (E01 N 0 (by norm_num)) (E01 N 1 le_rfl)) (E2b N)
  obtain ⟨N, hNb⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    ((C : ℝ≥0∞) * B).toReal).exists
  exact absurd (hN N) (not_le.2 hNb)

end X371984

theorem OMA.solution : type_of% @OMA.S_mo_371984.main := by
  refine ⟨X371984.part1, fun q hq1 => ⟨fun h => ?_, fun hq => X371984.pos_dir q hq.1 hq.2⟩⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact X371984.neg_small q hq1 hlt h
  · rintro rfl
    exact X371984.neg_top h
