import OMAStatements.S_mo_277088
import Mathlib

namespace OMA.P277088

open MeasureTheory Filter Topology
open OMA.S_mo_277088

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Basic properties of `dilate`, `translate`, `radialMaximal`, `hardyNorm` -/

lemma complex_enorm_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

lemma integral_complex_ofReal {n : ℕ} {h : E n → ℝ} (hh : Integrable h) :
    ∫ a : E n, (h a : ℂ) = ↑(∫ a : E n, h a) :=
  Complex.ofRealCLM.integral_comp_comm hh

lemma schwartz_bound_zero {n : ℕ} (φ : SchwartzMap (E n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E n, ‖φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := φ.decay' 0 0
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx := hC x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
  exact hx.trans (le_max_left _ _)

lemma schwartz_decay_pow {n : ℕ} (φ : SchwartzMap (E n) ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E n, (1 + ‖x‖) ^ k * ‖φ x‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := φ.decay' 0 0
  obtain ⟨Ck, hCk⟩ := φ.decay' k 0
  refine ⟨(2 : ℝ) ^ k * (max C0 0 + max Ck 0), by positivity, fun x => ?_⟩
  have h0 : ‖φ x‖ ≤ max C0 0 := by
    have := hC0 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hk : ‖x‖ ^ k * ‖φ x‖ ≤ max Ck 0 := by
    have := hCk x
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hpow : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total 1 ‖x‖ with hx | hx
    · calc (1 + ‖x‖) ^ k ≤ (‖x‖ + ‖x‖) ^ k := by gcongr
        _ = (2 : ℝ) ^ k * ‖x‖ ^ k := by rw [← two_mul, mul_pow]
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by gcongr; linarith
    · calc (1 + ‖x‖) ^ k ≤ (1 + 1) ^ k := by gcongr
        _ = (2 : ℝ) ^ k * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
            gcongr; linarith [pow_nonneg (norm_nonneg x) k]
  calc (1 + ‖x‖) ^ k * ‖φ x‖
      ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) * ‖φ x‖ := by gcongr
    _ = (2 : ℝ) ^ k * (‖φ x‖ + ‖x‖ ^ k * ‖φ x‖) := by ring
    _ ≤ (2 : ℝ) ^ k * (max C0 0 + max Ck 0) := by gcongr

lemma schwartz_lip {n : ℕ} (φ : SchwartzMap (E n) ℂ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E n, ‖φ x - φ y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := φ.decay' 0 1
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  have hdiff : ∀ z ∈ (Set.univ : Set (E n)), DifferentiableAt ℝ (φ : E n → ℂ) z :=
    fun z _ => (φ.smooth 1).differentiable (by norm_num) z
  have hbound : ∀ z ∈ (Set.univ : Set (E n)), ‖fderiv ℝ (φ : E n → ℂ) z‖ ≤ max C 0 := by
    intro z _
    have hz := hC z
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at hz
    exact hz.trans (le_max_left _ _)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound convex_univ trivial trivial

lemma dilate_continuous {n : ℕ} (φ : SchwartzMap (E n) ℂ) (t : ℝ) :
    Continuous (dilate t φ) := by
  unfold dilate
  exact (φ.continuous.comp (continuous_id.const_smul t⁻¹)).const_smul ((t ^ n)⁻¹ : ℝ)

lemma dilate_integrable {n : ℕ} (φ : SchwartzMap (E n) ℂ) {t : ℝ} (ht : 0 < t) :
    Integrable (dilate t φ) := by
  have hint : Integrable (fun y : E n => φ (t⁻¹ • y)) :=
    (φ.integrable (μ := volume)).comp_smul (inv_ne_zero ht.ne')
  exact hint.smul ((t ^ n)⁻¹ : ℝ)

lemma dilate_integral {n : ℕ} (φ : SchwartzMap (E n) ℂ) {t : ℝ} (ht : 0 < t) :
    ∫ y : E n, dilate t φ y = ∫ y : E n, φ y := by
  simp only [dilate]
  rw [integral_smul, Measure.integral_comp_smul volume (fun y : E n => φ y) t⁻¹]
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos ht n)]
  rw [smul_smul, inv_mul_cancel₀ (pow_pos ht n).ne', one_smul]

lemma dilate_norm_integral {n : ℕ} (φ : SchwartzMap (E n) ℂ) {t : ℝ} (ht : 0 < t) :
    ∫ y : E n, ‖dilate t φ y‖ = ∫ y : E n, ‖φ y‖ := by
  have h1 : ∀ y : E n, ‖dilate t φ y‖ = (t ^ n)⁻¹ * ‖φ (t⁻¹ • y)‖ := by
    intro y
    simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
  simp_rw [h1]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun y : E n => ‖φ y‖) t⁻¹]
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos ht n), smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos ht n).ne', one_mul]

lemma conv_eq_swap {n : ℕ} (φ : SchwartzMap (E n) ℂ) (f : E n → ℂ) (t : ℝ) (x : E n) :
    ∫ y : E n, f (x - y) * dilate t φ y = ∫ y : E n, f y * dilate t φ (x - y) := by
  have h := integral_sub_left_eq_self (fun y : E n => f y * dilate t φ (x - y)) volume x
  simpa only [sub_sub_cancel] using h

lemma conv_continuous_x {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ} (hf : Integrable f)
    {t : ℝ} (ht : 0 < t) :
    Continuous (fun x : E n => ∫ y : E n, f (x - y) * dilate t φ y) := by
  simp_rw [conv_eq_swap]
  obtain ⟨C, hC0, hC⟩ := schwartz_bound_zero φ
  refine continuous_of_dominated (bound := fun y => ‖f y‖ * ((t ^ n)⁻¹ * C)) ?_ ?_ ?_ ?_
  · intro x
    have hcont : Continuous (fun y : E n => dilate t φ (x - y)) :=
      (dilate_continuous φ t).comp (continuous_const.sub continuous_id)
    exact hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · intro x
    filter_upwards with y
    rw [norm_mul]
    have hd : ‖dilate t φ (x - y)‖ ≤ (t ^ n)⁻¹ * C := by
      simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
      exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (pow_nonneg ht.le n))
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  · exact hf.norm.mul_const _
  · filter_upwards with y
    exact continuous_const.mul ((dilate_continuous φ t).comp (continuous_id.sub continuous_const))

lemma radialMaximal_measurable {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ} (hf : Integrable f) :
    Measurable (radialMaximal φ f) := by
  have hlsc : LowerSemicontinuous (radialMaximal φ f) := by
    intro x c hc
    have hc' : c < ⨆ t : {t : ℝ // 0 < t}, ‖∫ z : E n, f (x - z) * dilate t.1 φ z‖ₑ := hc
    rw [lt_iSup_iff] at hc'
    obtain ⟨t, ht⟩ := hc'
    have hcont : Continuous (fun y : E n => ‖∫ z : E n, f (y - z) * dilate t.1 φ z‖ₑ) :=
      continuous_enorm.comp (conv_continuous_x φ hf t.2)
    have hopen : IsOpen {y : E n | c < ‖∫ z : E n, f (y - z) * dilate t.1 φ z‖ₑ} :=
      isOpen_lt continuous_const hcont
    exact Filter.mem_of_superset (hopen.mem_nhds ht) fun y hy =>
      hy.trans_le (le_iSup (fun s : {s : ℝ // 0 < s} => ‖∫ z : E n, f (y - z) * dilate s.1 φ z‖ₑ) t)
  exact hlsc.measurable

lemma radialMaximal_translate {n : ℕ} (φ : SchwartzMap (E n) ℂ) (f : E n → ℂ) (h x : E n) :
    radialMaximal φ (OMA.S_mo_277088.translate h f) x = radialMaximal φ f (x - h) := by
  unfold radialMaximal OMA.S_mo_277088.translate
  congr 1; ext t; congr 2; ext y
  rw [sub_right_comm]

lemma hardyNorm_translate {n : ℕ} (φ : SchwartzMap (E n) ℂ) (f : E n → ℂ) (h : E n) :
    hardyNorm φ (OMA.S_mo_277088.translate h f) = hardyNorm φ f := by
  unfold hardyNorm
  simp_rw [radialMaximal_translate]
  exact lintegral_sub_right_eq_self (radialMaximal φ f) h

lemma conv_integrable_y {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ} (hf : Integrable f)
    {t : ℝ} (ht : 0 < t) (x : E n) :
    Integrable (fun y : E n => f (x - y) * dilate t φ y) := by
  obtain ⟨C, hC0, hC⟩ := schwartz_bound_zero φ
  have h1 : Integrable (fun y : E n => ‖f (x - y)‖ * ((t ^ n)⁻¹ * C)) :=
    (hf.norm.comp_sub_left x).mul_const _
  refine h1.mono' ?_ ?_
  · have hm : AEStronglyMeasurable (fun y : E n => f (x - y)) volume :=
      hf.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    exact hm.mul (dilate_continuous φ t).aestronglyMeasurable
  · filter_upwards with y
    rw [norm_mul]
    have hd : ‖dilate t φ y‖ ≤ (t ^ n)⁻¹ * C := by
      simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
      exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (pow_nonneg ht.le n))
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

lemma radialMaximal_add_le {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f g : E n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (x : E n) :
    radialMaximal φ (fun y => f y + g y) x ≤ radialMaximal φ f x + radialMaximal φ g x := by
  unfold radialMaximal
  refine iSup_le fun t => ?_
  have hadd : ∫ y, (f (x - y) + g (x - y)) * dilate t.1 φ y =
      (∫ y, f (x - y) * dilate t.1 φ y) + ∫ y, g (x - y) * dilate t.1 φ y := by
    simp_rw [add_mul]
    exact integral_add (conv_integrable_y φ hf t.2 x) (conv_integrable_y φ hg t.2 x)
  rw [hadd]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_iSup (fun s : {s : ℝ // 0 < s} => ‖∫ y, f (x - y) * dilate s.1 φ y‖ₑ) t
  · exact le_iSup (fun s : {s : ℝ // 0 < s} => ‖∫ y, g (x - y) * dilate s.1 φ y‖ₑ) t

lemma radialMaximal_neg {n : ℕ} (φ : SchwartzMap (E n) ℂ) (f : E n → ℂ) (x : E n) :
    radialMaximal φ (-f) x = radialMaximal φ f x := by
  unfold radialMaximal
  congr 1; ext t
  simp only [Pi.neg_apply, neg_mul, integral_neg, enorm_neg]

lemma radialMaximal_sub_le {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f g : E n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (x : E n) :
    radialMaximal φ (fun y => f y - g y) x ≤ radialMaximal φ f x + radialMaximal φ g x := by
  have heq : (fun y => f y - g y) = (fun y => f y + (-g) y) := by ext y; simp [sub_eq_add_neg]
  rw [heq]
  exact (radialMaximal_add_le φ hf hg.neg x).trans_eq (by rw [radialMaximal_neg])

lemma hardyNorm_add_le {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f g : E n → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    hardyNorm φ (fun y => f y + g y) ≤ hardyNorm φ f + hardyNorm φ g := by
  unfold hardyNorm
  calc ∫⁻ x, radialMaximal φ (fun y => f y + g y) x
      ≤ ∫⁻ x, (radialMaximal φ f x + radialMaximal φ g x) :=
        lintegral_mono (radialMaximal_add_le φ hf hg)
    _ = (∫⁻ x, radialMaximal φ f x) + ∫⁻ x, radialMaximal φ g x :=
        lintegral_add_left (radialMaximal_measurable φ hf) _

lemma hardyNorm_neg {n : ℕ} (φ : SchwartzMap (E n) ℂ) (f : E n → ℂ) :
    hardyNorm φ (-f) = hardyNorm φ f := by
  unfold hardyNorm
  simp_rw [radialMaximal_neg]

lemma hardyNorm_sub_le {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f g : E n → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    hardyNorm φ (fun y => f y - g y) ≤ hardyNorm φ f + hardyNorm φ g := by
  have heq : (fun y => f y - g y) = (fun y => f y + (-g) y) := by ext y; simp [sub_eq_add_neg]
  rw [heq]
  exact (hardyNorm_add_le φ hf hg.neg).trans_eq (by rw [hardyNorm_neg])

/-! ### Section 2: Normalized Gaussian mollifier `G` -/

noncomputable def g0 {n : ℕ} (x : E n) : ℝ := Real.exp (- ‖x‖ ^ 2)

lemma g0_pos {n : ℕ} (x : E n) : 0 < g0 x := Real.exp_pos _

lemma g0_nonneg {n : ℕ} (x : E n) : 0 ≤ g0 x := (g0_pos x).le

lemma g0_continuous {n : ℕ} : Continuous (g0 (n := n)) :=
  Real.continuous_exp.comp (continuous_norm.pow 2).neg

lemma g0_le_one {n : ℕ} (x : E n) : g0 x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

lemma g0_decay {n : ℕ} (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E n, (1 + ‖x‖) ^ k * g0 x ≤ C := by
  refine ⟨(2 : ℝ) ^ k * (1 + (k.factorial : ℝ)), by positivity, fun x => ?_⟩
  have h1 : ‖x‖ ^ (2 * k) * Real.exp (- ‖x‖ ^ 2) ≤ (k.factorial : ℝ) := by
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hexp : (‖x‖ ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (‖x‖ ^ 2) :=
      Real.pow_div_factorial_le_exp (‖x‖ ^ 2) (sq_nonneg _) k
    have hmul : ‖x‖ ^ (2 * k) ≤ (k.factorial : ℝ) * Real.exp (‖x‖ ^ 2) := by
      rw [pow_mul]
      exact (div_le_iff₀ hfac).mp hexp |>.trans_eq (mul_comm _ _)
    calc ‖x‖ ^ (2 * k) * Real.exp (- ‖x‖ ^ 2)
        ≤ (k.factorial : ℝ) * Real.exp (‖x‖ ^ 2) * Real.exp (- ‖x‖ ^ 2) := by
          gcongr
      _ = (k.factorial : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hpow : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total 1 ‖x‖ with hx | hx
    · calc (1 + ‖x‖) ^ k ≤ (‖x‖ + ‖x‖) ^ k := by gcongr
        _ = (2 : ℝ) ^ k * ‖x‖ ^ k := by rw [← two_mul, mul_pow]
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by gcongr; linarith
    · calc (1 + ‖x‖) ^ k ≤ (1 + 1) ^ k := by gcongr
        _ = (2 : ℝ) ^ k * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
            gcongr; linarith [pow_nonneg (norm_nonneg x) k]
  have he1 : g0 x ≤ 1 := g0_le_one x
  calc (1 + ‖x‖) ^ k * g0 x
      ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) * g0 x := by gcongr; exact g0_nonneg x
    _ = (2 : ℝ) ^ k * (g0 x + ‖x‖ ^ k * g0 x) := by ring
    _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ)) := by
        rcases le_total ‖x‖ 1 with hx | hx
        · have hxk : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
          have h3 : ‖x‖ ^ k * g0 x ≤ (k.factorial : ℝ) := by
            have : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
            have : ‖x‖ ^ k * g0 x ≤ 1 * 1 := mul_le_mul hxk he1 (g0_nonneg x) zero_le_one
            linarith
          gcongr
        · have hxk : ‖x‖ ^ k ≤ ‖x‖ ^ (2 * k) := pow_le_pow_right₀ hx (by omega)
          have h3 : ‖x‖ ^ k * g0 x ≤ (k.factorial : ℝ) :=
            (mul_le_mul_of_nonneg_right hxk (g0_nonneg x)).trans h1
          gcongr

lemma g0_integrable {n : ℕ} : Integrable (g0 (n := n)) := by
  obtain ⟨C, hC0, hC⟩ := g0_decay (n := n) (n + 1)
  have hint : Integrable (fun x : E n => C * (1 + ‖x‖) ^ (-(n + 1 : ℝ))) := by
    have h := integrable_one_add_norm (E := E n) (μ := volume) (r := (n + 1 : ℝ))
      (by rw [finrank_euclideanSpace_fin]; linarith)
    exact h.const_mul C
  refine hint.mono' g0_continuous.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (g0_nonneg x)]
  have hpos : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hpos _)).mpr (by rw [mul_comm]; exact hC x)

lemma g0_integral_pos {n : ℕ} : 0 < ∫ x : E n, g0 x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => g0_nonneg x) g0_integrable]
  have hsupp : Function.support (g0 (n := n)) = Set.univ := by
    ext x; simp [Function.mem_support, (g0_pos x).ne']
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

lemma g0_lip {n : ℕ} (x y : E n) : |g0 x - g0 y| ≤ ‖x - y‖ := by
  have h1d : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Real.exp (- a ^ 2) - Real.exp (- b ^ 2)| ≤ |a - b| := by
    intro a b ha hb
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun r : ℝ => Real.exp (- r ^ 2)) (Real.exp (- t ^ 2) * (-(2 * t))) t := by
      intro t
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact h1.neg.exp
    have hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖Real.exp (- t ^ 2) * (-(2 * t))‖ ≤ 1 := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        abs_of_nonneg (by linarith [Set.mem_Ici.mp ht])]
      have hle : 2 * t ≤ Real.exp (t ^ 2) := by
        have h1 : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
        have h2 : 1 + t ^ 2 ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
        linarith
      calc Real.exp (- t ^ 2) * (2 * t)
          ≤ Real.exp (- t ^ 2) * Real.exp (t ^ 2) := by gcongr
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hconv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hderiv t).hasDerivWithinAt) hbound (convex_Ici 0) hb ha
    simpa only [Real.norm_eq_abs, one_mul] using hconv
  exact (h1d ‖x‖ ‖y‖ (norm_nonneg _) (norm_nonneg _)).trans (abs_norm_sub_norm_le x y)

noncomputable def G {n : ℕ} (x : E n) : ℝ := (∫ y : E n, g0 y)⁻¹ * g0 x

noncomputable def Gdil {n : ℕ} (ε : ℝ) (x : E n) : ℝ := (ε ^ n)⁻¹ * G (ε⁻¹ • x)

lemma G_nonneg {n : ℕ} (x : E n) : 0 ≤ G x :=
  mul_nonneg (inv_nonneg.mpr g0_integral_pos.le) (g0_nonneg x)

lemma G_continuous {n : ℕ} : Continuous (G (n := n)) :=
  continuous_const.mul g0_continuous

lemma G_integrable {n : ℕ} : Integrable (G (n := n)) :=
  g0_integrable.const_mul _

lemma G_integral {n : ℕ} : ∫ x : E n, G x = 1 := by
  unfold G
  rw [integral_const_mul, inv_mul_cancel₀ g0_integral_pos.ne']

lemma G_decay {n : ℕ} (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E n, (1 + ‖x‖) ^ k * G x ≤ C := by
  obtain ⟨C, hC0, hC⟩ := g0_decay (n := n) k
  refine ⟨(∫ y : E n, g0 y)⁻¹ * C, mul_nonneg (inv_nonneg.mpr g0_integral_pos.le) hC0, fun x => ?_⟩
  unfold G
  calc (1 + ‖x‖) ^ k * ((∫ y : E n, g0 y)⁻¹ * g0 x)
      = (∫ y : E n, g0 y)⁻¹ * ((1 + ‖x‖) ^ k * g0 x) := by ring
    _ ≤ (∫ y : E n, g0 y)⁻¹ * C := mul_le_mul_of_nonneg_left (hC x) (inv_nonneg.mpr g0_integral_pos.le)

lemma G_lip {n : ℕ} : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E n, |G x - G y| ≤ L * ‖x - y‖ := by
  refine ⟨(∫ y : E n, g0 y)⁻¹, inv_nonneg.mpr g0_integral_pos.le, fun x y => ?_⟩
  unfold G
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr g0_integral_pos)]
  exact mul_le_mul_of_nonneg_left (g0_lip x y) (inv_nonneg.mpr g0_integral_pos.le)

lemma Gdil_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : E n) : 0 ≤ Gdil ε x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le n)) (G_nonneg _)

lemma Gdil_continuous {n : ℕ} {ε : ℝ} : Continuous (Gdil (n := n) ε) :=
  continuous_const.mul (G_continuous.comp (continuous_id.const_smul ε⁻¹))

lemma Gdil_integrable {n : ℕ} {ε : ℝ} (hε : 0 < ε) : Integrable (Gdil (n := n) ε) :=
  (G_integrable.comp_smul (inv_ne_zero hε.ne')).const_mul _

lemma Gdil_integral {n : ℕ} {ε : ℝ} (hε : 0 < ε) : ∫ x : E n, Gdil ε x = 1 := by
  unfold Gdil
  rw [integral_const_mul, Measure.integral_comp_smul volume (G (n := n)) ε⁻¹]
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hε n), smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hε n).ne', one_mul, G_integral]

lemma Gdil_lintegral {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x : E n, ENNReal.ofReal (Gdil ε x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Gdil_integrable hε) (ae_of_all _ (Gdil_nonneg hε))]
  rw [Gdil_integral hε, ENNReal.ofReal_one]

lemma Gdil_lip {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E n, |Gdil ε x - Gdil ε y| ≤ (L / ε ^ (n + 1)) * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := G_lip (n := n)
  refine ⟨L, hL0, fun x y => ?_⟩
  unfold Gdil
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε n))]
  calc (ε ^ n)⁻¹ * |G (ε⁻¹ • x) - G (ε⁻¹ • y)|
      ≤ (ε ^ n)⁻¹ * (L * ‖ε⁻¹ • x - ε⁻¹ • y‖) := by gcongr; exact hL _ _
    _ = (ε ^ n)⁻¹ * (L * (ε⁻¹ * ‖x - y‖)) := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    _ = (L / ε ^ (n + 1)) * ‖x - y‖ := by
        rw [pow_succ, div_eq_mul_inv, mul_inv]; ring

/-! ### Section 3: Mollification `moll ε f`, Fubini, and Domination -/

noncomputable def moll {n : ℕ} (ε : ℝ) (f : E n → ℂ) (x : E n) : ℂ :=
  ∫ y : E n, f (x - y) * (Gdil ε y : ℂ)

lemma moll_eq_swap {n : ℕ} (ε : ℝ) (f : E n → ℂ) (x : E n) :
    moll ε f x = ∫ y : E n, f y * (Gdil ε (x - y) : ℂ) := by
  unfold moll
  have h := integral_sub_left_eq_self (fun y : E n => f y * (Gdil ε (x - y) : ℂ)) volume x
  simpa only [sub_sub_cancel] using h

lemma moll_continuous {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E n → ℂ} (hf : Integrable f) :
    Continuous (moll ε f) := by
  have heq : moll ε f = fun x => ∫ y : E n, f y * (Gdil ε (x - y) : ℂ) := by
    ext x; exact moll_eq_swap ε f x
  rw [heq]
  obtain ⟨C, hC0, hC⟩ := G_decay (n := n) 0
  have hG : ∀ z : E n, Gdil ε z ≤ (ε ^ n)⁻¹ * C := by
    intro z
    unfold Gdil
    have := hC (ε⁻¹ • z)
    simp only [pow_zero, one_mul] at this
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (pow_nonneg hε.le n))
  refine continuous_of_dominated (bound := fun y => ‖f y‖ * ((ε ^ n)⁻¹ * C)) ?_ ?_ ?_ ?_
  · intro x
    have hc : Continuous (fun y : E n => (Gdil ε (x - y) : ℂ)) :=
      Complex.continuous_ofReal.comp (Gdil_continuous.comp (continuous_const.sub continuous_id))
    exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · intro x
    filter_upwards with y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε _)]
    exact mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)
  · exact hf.norm.mul_const _
  · filter_upwards with y
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (Gdil_continuous.comp (continuous_id.sub continuous_const)))

lemma aestronglyMeasurable_comp_sub_prod {n : ℕ} {f : E n → ℂ} (hf : Integrable f) (x : E n) :
    AEStronglyMeasurable (fun p : E n × E n => f (x - p.1 - p.2)) (volume.prod volume) := by
  obtain ⟨f', hf'm, hf'ae⟩ := hf.aestronglyMeasurable
  refine ⟨fun p => f' (x - p.1 - p.2),
    hf'm.comp_measurable ((measurable_const.sub measurable_fst).sub measurable_snd), ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hset : {p : E n × E n | ¬ f (x - p.1 - p.2) = f' (x - p.1 - p.2)} =
      {p : E n × E n | x - p.1 - p.2 ∈ {z | f z ≠ f' z}} := rfl
  rw [hset]
  have hnull : volume {z : E n | f z ≠ f' z} = 0 := ae_iff.mp hf'ae
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null hnull
  refine measure_mono_null (t := {p : E n × E n | x - p.1 - p.2 ∈ s}) (fun p hp => hs_sub hp) ?_
  have hmeas_pre : MeasurableSet {p : E n × E n | x - p.1 - p.2 ∈ s} :=
    hs_meas.preimage ((measurable_const.sub measurable_fst).sub measurable_snd)
  rw [Measure.prod_apply hmeas_pre]
  have hsec : ∀ u : E n, volume (Prod.mk u ⁻¹' {p : E n × E n | x - p.1 - p.2 ∈ s}) = 0 := by
    intro u
    have hpre : Prod.mk u ⁻¹' {p : E n × E n | x - p.1 - p.2 ∈ s} =
        (fun v : E n => (x - u) - v) ⁻¹' s := rfl
    rw [hpre]
    have hmp := Measure.measurePreserving_sub_left volume (x - u)
    rw [hmp.measure_preimage hs_meas.nullMeasurableSet, hs_zero]
  have hfn : (fun u : E n => volume (Prod.mk u ⁻¹' {p : E n × E n | x - p.1 - p.2 ∈ s})) = fun _ => 0 :=
    funext hsec
  rw [hfn]
  exact lintegral_zero

lemma moll_integrable {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E n → ℂ} (hf : Integrable f) :
    Integrable (moll ε f) := by
  refine ⟨(moll_continuous hε hf).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hle : ∀ x : E n, ‖moll ε f x‖ₑ ≤ ∫⁻ y : E n, ‖f (x - y)‖ₑ * ENNReal.ofReal (Gdil ε y) := by
    intro x
    unfold moll
    calc ‖∫ y, f (x - y) * (Gdil ε y : ℂ)‖ₑ
        ≤ ∫⁻ y, ‖f (x - y) * (Gdil ε y : ℂ)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ‖f (x - y)‖ₑ * ENNReal.ofReal (Gdil ε y) := by
          congr 1; ext y
          rw [enorm_mul, complex_enorm_ofReal_nonneg (Gdil_nonneg hε y)]
  calc ∫⁻ x, ‖moll ε f x‖ₑ
      ≤ ∫⁻ x, ∫⁻ y, ‖f (x - y)‖ₑ * ENNReal.ofReal (Gdil ε y) := lintegral_mono hle
    _ = ∫⁻ y, ∫⁻ x, ‖f (x - y)‖ₑ * ENNReal.ofReal (Gdil ε y) := by
        apply lintegral_lintegral_swap
        have h1 : AEMeasurable (fun p : E n × E n => ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) := by
          have hmp := (Measure.measurePreserving_neg (volume : Measure (E n))).prod
            (MeasurePreserving.id (volume : Measure (E n)))
          have hcomp := ((aestronglyMeasurable_comp_sub_prod hf (0 : E n)).comp_measurePreserving hmp).enorm
          simpa [Function.comp] using hcomp
        have h2 : Measurable (fun p : E n × E n => ENNReal.ofReal (Gdil ε p.2)) :=
          ENNReal.measurable_ofReal.comp (Gdil_continuous.measurable.comp measurable_snd)
        exact h1.mul h2.aemeasurable
    _ = ∫⁻ y, (∫⁻ x, ‖f (x - y)‖ₑ) * ENNReal.ofReal (Gdil ε y) := by
        congr 1; ext y
        exact lintegral_mul_const'' _
          ((hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_right volume y)).enorm)
    _ = (∫⁻ u, ‖f u‖ₑ) * ∫⁻ y, ENNReal.ofReal (Gdil ε y) := by
        simp_rw [lintegral_sub_right_eq_self (fun u => ‖f u‖ₑ)]
        exact lintegral_const_mul'' _ (ENNReal.measurable_ofReal.comp Gdil_continuous.measurable).aemeasurable
    _ = ∫⁻ u, ‖f u‖ₑ := by rw [Gdil_lintegral hε, mul_one]
    _ < ⊤ := hf.2

lemma moll_conv_joint_integrable {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ} (hf : Integrable f)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : E n) :
    Integrable (Function.uncurry fun y u : E n => f (x - y - u) * (Gdil ε u : ℂ) * dilate t φ y)
      (volume.prod volume) := by
  refine ⟨?_, ?_⟩
  · have h1 := aestronglyMeasurable_comp_sub_prod hf x
    have h2 : Continuous (fun p : E n × E n => (Gdil ε p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (Gdil_continuous.comp continuous_snd)
    have h3 : Continuous (fun p : E n × E n => dilate t φ p.1) :=
      (dilate_continuous φ t).comp continuous_fst
    exact (h1.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  · unfold HasFiniteIntegral
    have hnorm : ∀ p : E n × E n,
        ‖f (x - p.1 - p.2) * (Gdil ε p.2 : ℂ) * dilate t φ p.1‖ₑ =
          ‖f (x - p.1 - p.2)‖ₑ * ENNReal.ofReal (Gdil ε p.2) * ‖dilate t φ p.1‖ₑ := by
      intro p
      rw [enorm_mul, enorm_mul, complex_enorm_ofReal_nonneg (Gdil_nonneg hε p.2)]
    simp_rw [Function.uncurry_def, hnorm]
    rw [lintegral_prod]
    · have hinner : ∀ y : E n,
          ∫⁻ u, ‖f (x - y - u)‖ₑ * ENNReal.ofReal (Gdil ε u) * ‖dilate t φ y‖ₑ =
            (∫⁻ u, ‖f (x - y - u)‖ₑ * ENNReal.ofReal (Gdil ε u)) * ‖dilate t φ y‖ₑ := by
        intro y
        exact lintegral_mul_const'' _
          (((hf.aestronglyMeasurable.comp_measurePreserving
            (Measure.measurePreserving_sub_left volume (x - y))).enorm).mul
            (ENNReal.measurable_ofReal.comp Gdil_continuous.measurable).aemeasurable)
      simp_rw [hinner]
      have hle : ∀ y : E n,
          ∫⁻ u, ‖f (x - y - u)‖ₑ * ENNReal.ofReal (Gdil ε u) ≤
            (∫⁻ v, ‖f v‖ₑ) * ENNReal.ofReal ((ε ^ n)⁻¹ * (∫ z : E n, g0 z)⁻¹) := by
        intro y
        have hGbd : ∀ u : E n, Gdil ε u ≤ (ε ^ n)⁻¹ * (∫ z : E n, g0 z)⁻¹ := by
          intro u
          unfold Gdil G
          have hle1 : g0 (ε⁻¹ • u) ≤ 1 := g0_le_one _
          have hpos1 : 0 ≤ (ε ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg hε.le n)
          have hpos2 : 0 ≤ (∫ z : E n, g0 z)⁻¹ := inv_nonneg.mpr g0_integral_pos.le
          calc (ε ^ n)⁻¹ * ((∫ z : E n, g0 z)⁻¹ * g0 (ε⁻¹ • u))
              ≤ (ε ^ n)⁻¹ * ((∫ z : E n, g0 z)⁻¹ * 1) := by gcongr
            _ = (ε ^ n)⁻¹ * (∫ z : E n, g0 z)⁻¹ := by rw [mul_one]
        calc ∫⁻ u, ‖f (x - y - u)‖ₑ * ENNReal.ofReal (Gdil ε u)
            ≤ ∫⁻ u, ‖f (x - y - u)‖ₑ * ENNReal.ofReal ((ε ^ n)⁻¹ * (∫ z : E n, g0 z)⁻¹) :=
              lintegral_mono fun u => by gcongr; exact hGbd u
          _ = (∫⁻ u, ‖f (x - y - u)‖ₑ) * ENNReal.ofReal ((ε ^ n)⁻¹ * (∫ z : E n, g0 z)⁻¹) :=
              lintegral_mul_const'' _ ((hf.aestronglyMeasurable.comp_measurePreserving
                (Measure.measurePreserving_sub_left volume (x - y))).enorm)
          _ = (∫⁻ v, ‖f v‖ₑ) * ENNReal.ofReal ((ε ^ n)⁻¹ * (∫ z : E n, g0 z)⁻¹) := by
              rw [lintegral_sub_left_eq_self (fun v => ‖f v‖ₑ) (x - y)]
      calc ∫⁻ y, (∫⁻ u, ‖f (x - y - u)‖ₑ * ENNReal.ofReal (Gdil ε u)) * ‖dilate t φ y‖ₑ
          ≤ ∫⁻ y, ((∫⁻ v, ‖f v‖ₑ) * ENNReal.ofReal ((ε ^ n)⁻¹ * (∫ z : E n, g0 z)⁻¹)) * ‖dilate t φ y‖ₑ :=
            lintegral_mono fun y => by gcongr; exact hle y
        _ = ((∫⁻ v, ‖f v‖ₑ) * ENNReal.ofReal ((ε ^ n)⁻¹ * (∫ z : E n, g0 z)⁻¹)) * ∫⁻ y, ‖dilate t φ y‖ₑ :=
            lintegral_const_mul'' _ (dilate_integrable φ ht).aestronglyMeasurable.enorm
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ?_ (dilate_integrable φ ht).2
            exact ENNReal.mul_lt_top hf.2 ENNReal.ofReal_lt_top
    · have h1 := (aestronglyMeasurable_comp_sub_prod hf x).enorm
      have h2 : Measurable (fun p : E n × E n => ENNReal.ofReal (Gdil ε p.2)) :=
        ENNReal.measurable_ofReal.comp (Gdil_continuous.measurable.comp measurable_snd)
      have h3 : Measurable (fun p : E n × E n => ‖dilate t φ p.1‖ₑ) :=
        (continuous_enorm.comp ((dilate_continuous φ t).comp continuous_fst)).measurable
      exact (h1.mul h2.aemeasurable).mul h3.aemeasurable

lemma moll_conv_eq_outer_G {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ} (hf : Integrable f)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : E n) :
    ∫ y : E n, moll ε f (x - y) * dilate t φ y =
      ∫ u : E n, (∫ y : E n, f ((x - u) - y) * dilate t φ y) * (Gdil ε u : ℂ) := by
  have h1 : ∀ y : E n, moll ε f (x - y) * dilate t φ y =
      ∫ u : E n, f (x - y - u) * (Gdil ε u : ℂ) * dilate t φ y := by
    intro y
    unfold moll
    rw [integral_mul_const]
  simp_rw [h1]
  rw [integral_integral_swap (moll_conv_joint_integrable φ hf hε ht x)]
  congr 1; ext u
  rw [← integral_mul_const]
  congr 1; ext y
  rw [sub_right_comm]
  ring

lemma moll_conv_eq_kernel {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ} (hf : Integrable f)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : E n) :
    ∫ y : E n, moll ε f (x - y) * dilate t φ y =
      ∫ z : E n, f (x - z) * (∫ u : E n, dilate t φ (z - u) * (Gdil ε u : ℂ)) := by
  rw [moll_conv_eq_outer_G φ hf hε ht x]
  have hshift : ∀ u : E n,
      (∫ y : E n, f ((x - u) - y) * dilate t φ y) * (Gdil ε u : ℂ) =
        ∫ z : E n, f (x - z) * (dilate t φ (z - u) * (Gdil ε u : ℂ)) := by
    intro u
    rw [← integral_mul_const]
    have h := integral_sub_right_eq_self (μ := (volume : Measure (E n)))
      (fun z : E n => f (x - z) * (dilate t φ (z - u) * (Gdil ε u : ℂ))) (-u)
    have h2 : ∀ z : E n, (x - (z - -u)) = (x - u) - z := by intro z; abel
    have h3 : ∀ z : E n, (z - -u) - u = z := by intro z; abel
    simp_rw [h2, h3] at h
    rw [← h]
    congr 1; ext y; ring
  simp_rw [hshift]
  have hjoint : Integrable (Function.uncurry fun u z : E n =>
      f (x - z) * (dilate t φ (z - u) * (Gdil ε u : ℂ))) (volume.prod volume) := by
    refine ⟨?_, ?_⟩
    · have h1 : AEStronglyMeasurable (fun p : E n × E n => f (x - p.2)) (volume.prod volume) :=
        (hf.aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)).comp_snd
      have h2 : Continuous (fun p : E n × E n => dilate t φ (p.2 - p.1) * (Gdil ε p.1 : ℂ)) := by
        have hc1 : Continuous (fun p : E n × E n => dilate t φ (p.2 - p.1)) :=
          (dilate_continuous φ t).comp (continuous_snd.sub continuous_fst)
        have hc2 : Continuous (fun p : E n × E n => (Gdil ε p.1 : ℂ)) :=
          Complex.continuous_ofReal.comp (Gdil_continuous.comp continuous_fst)
        exact hc1.mul hc2
      exact h1.mul h2.aestronglyMeasurable
    · unfold HasFiniteIntegral
      have hnorm : ∀ p : E n × E n,
          ‖f (x - p.2) * (dilate t φ (p.2 - p.1) * (Gdil ε p.1 : ℂ))‖ₑ =
            ‖f (x - p.2)‖ₑ * (‖dilate t φ (p.2 - p.1)‖ₑ * ENNReal.ofReal (Gdil ε p.1)) := by
        intro p
        rw [enorm_mul, enorm_mul, complex_enorm_ofReal_nonneg (Gdil_nonneg hε p.1)]
      simp_rw [Function.uncurry_def, hnorm]
      rw [lintegral_prod]
      · obtain ⟨C, hC0, hC⟩ := schwartz_bound_zero φ
        have hbd : ∀ z u : E n, ‖dilate t φ (z - u)‖ₑ ≤ ENNReal.ofReal ((t ^ n)⁻¹ * C) := by
          intro z u
          rw [← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
          exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (pow_nonneg ht.le n))
        have hinner : ∀ u : E n,
            ∫⁻ z, ‖f (x - z)‖ₑ * (‖dilate t φ (z - u)‖ₑ * ENNReal.ofReal (Gdil ε u)) ≤
              (∫⁻ v, ‖f v‖ₑ) * (ENNReal.ofReal ((t ^ n)⁻¹ * C) * ENNReal.ofReal (Gdil ε u)) := by
          intro u
          calc ∫⁻ z, ‖f (x - z)‖ₑ * (‖dilate t φ (z - u)‖ₑ * ENNReal.ofReal (Gdil ε u))
              ≤ ∫⁻ z, ‖f (x - z)‖ₑ * (ENNReal.ofReal ((t ^ n)⁻¹ * C) * ENNReal.ofReal (Gdil ε u)) :=
                lintegral_mono fun z => by gcongr; exact hbd z u
            _ = (∫⁻ z, ‖f (x - z)‖ₑ) * (ENNReal.ofReal ((t ^ n)⁻¹ * C) * ENNReal.ofReal (Gdil ε u)) :=
                lintegral_mul_const'' _ ((hf.aestronglyMeasurable.comp_measurePreserving
                  (Measure.measurePreserving_sub_left volume x)).enorm)
            _ = (∫⁻ v, ‖f v‖ₑ) * (ENNReal.ofReal ((t ^ n)⁻¹ * C) * ENNReal.ofReal (Gdil ε u)) := by
                rw [lintegral_sub_left_eq_self (fun v => ‖f v‖ₑ) x]
        calc ∫⁻ u, ∫⁻ z, ‖f (x - z)‖ₑ * (‖dilate t φ (z - u)‖ₑ * ENNReal.ofReal (Gdil ε u))
            ≤ ∫⁻ u, (∫⁻ v, ‖f v‖ₑ) * (ENNReal.ofReal ((t ^ n)⁻¹ * C) * ENNReal.ofReal (Gdil ε u)) :=
              lintegral_mono hinner
          _ = ∫⁻ u, ((∫⁻ v, ‖f v‖ₑ) * ENNReal.ofReal ((t ^ n)⁻¹ * C)) * ENNReal.ofReal (Gdil ε u) := by
              congr 1; ext u; rw [mul_assoc]
          _ = ((∫⁻ v, ‖f v‖ₑ) * ENNReal.ofReal ((t ^ n)⁻¹ * C)) * ∫⁻ u, ENNReal.ofReal (Gdil ε u) :=
              lintegral_const_mul'' _ (ENNReal.measurable_ofReal.comp Gdil_continuous.measurable).aemeasurable
          _ = (∫⁻ v, ‖f v‖ₑ) * ENNReal.ofReal ((t ^ n)⁻¹ * C) := by rw [Gdil_lintegral hε, mul_one]
          _ < ⊤ := ENNReal.mul_lt_top hf.2 ENNReal.ofReal_lt_top
      · have h1 : AEMeasurable (fun p : E n × E n => ‖f (x - p.2)‖ₑ) (volume.prod volume) :=
          (hf.aestronglyMeasurable.comp_measurePreserving
            (Measure.measurePreserving_sub_left volume x)).comp_snd.enorm
        have h2 : Measurable (fun p : E n × E n => ‖dilate t φ (p.2 - p.1)‖ₑ) :=
          (continuous_enorm.comp ((dilate_continuous φ t).comp (continuous_snd.sub continuous_fst))).measurable
        have h3 : Measurable (fun p : E n × E n => ENNReal.ofReal (Gdil ε p.1)) :=
          ENNReal.measurable_ofReal.comp (Gdil_continuous.measurable.comp measurable_fst)
        exact h1.mul (h2.mul h3).aemeasurable
  rw [integral_integral_swap hjoint]
  congr 1; ext z
  rw [integral_const_mul]

lemma radialMaximal_moll_le {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ} (hf : Integrable f)
    {ε : ℝ} (hε : 0 < ε) (x : E n) :
    radialMaximal φ (moll ε f) x ≤
      ∫⁻ u : E n, radialMaximal φ f (x - u) * ENNReal.ofReal (Gdil ε u) := by
  unfold radialMaximal
  refine iSup_le fun t => ?_
  rw [moll_conv_eq_outer_G φ hf hε t.2 x]
  calc ‖∫ u, (∫ y, f (x - u - y) * dilate t.1 φ y) * (Gdil ε u : ℂ)‖ₑ
      ≤ ∫⁻ u, ‖(∫ y, f (x - u - y) * dilate t.1 φ y) * (Gdil ε u : ℂ)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ u, ‖∫ y, f (x - u - y) * dilate t.1 φ y‖ₑ * ENNReal.ofReal (Gdil ε u) := by
        congr 1; ext u
        rw [enorm_mul, complex_enorm_ofReal_nonneg (Gdil_nonneg hε u)]
    _ ≤ ∫⁻ u, (⨆ s : {s : ℝ // 0 < s}, ‖∫ y, f (x - u - y) * dilate s.1 φ y‖ₑ) *
          ENNReal.ofReal (Gdil ε u) :=
        lintegral_mono fun u => by
          gcongr
          exact le_iSup (fun s : {s : ℝ // 0 < s} => ‖∫ y, f (x - u - y) * dilate s.1 φ y‖ₑ) t

lemma lintegral_moll_radialMaximal {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ}
    (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x : E n, (∫⁻ u : E n, radialMaximal φ f (x - u) * ENNReal.ofReal (Gdil ε u)) =
      hardyNorm φ f := by
  have hm : Measurable (fun p : E n × E n => radialMaximal φ f (p.1 - p.2) * ENNReal.ofReal (Gdil ε p.2)) :=
    ((radialMaximal_measurable φ hf).comp (measurable_fst.sub measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (Gdil_continuous.measurable.comp measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∀ u : E n,
      ∫⁻ x : E n, radialMaximal φ f (x - u) * ENNReal.ofReal (Gdil ε u) =
        hardyNorm φ f * ENNReal.ofReal (Gdil ε u) := by
    intro u
    have hmu : Measurable (fun x : E n => radialMaximal φ f (x - u)) :=
      (radialMaximal_measurable φ hf).comp (measurable_id.sub measurable_const)
    rw [lintegral_mul_const _ hmu, lintegral_sub_right_eq_self (radialMaximal φ f) u]
    rfl
  simp_rw [h1]
  have hmG : Measurable (fun y : E n => ENNReal.ofReal (Gdil ε y)) :=
    ENNReal.measurable_ofReal.comp Gdil_continuous.measurable
  rw [lintegral_const_mul _ hmG, Gdil_lintegral hε, mul_one]

/-! ### Section 4: Radial majorant `psi`, kernel bounds, and Lebesgue point convergence -/

lemma one_add_norm_rpow_integrable {n : ℕ} :
    Integrable (fun x : E n => (1 + ‖x‖) ^ (-(n + 1 : ℝ))) :=
  integrable_one_add_norm (E := E n) (μ := volume) (r := (n + 1 : ℝ))
    (by rw [finrank_euclideanSpace_fin]; linarith)

noncomputable def psi {n : ℕ} (w : E n) : ℝ := (1 + ‖w‖ / 2) ^ (-(n + 1 : ℝ))

noncomputable def psiDil {n : ℕ} (s : ℝ) (z : E n) : ℝ := (s ^ n)⁻¹ * psi (s⁻¹ • z)

lemma psi_nonneg {n : ℕ} (w : E n) : 0 ≤ psi w := by
  unfold psi
  exact Real.rpow_nonneg (by positivity) _

lemma psi_le_one {n : ℕ} (w : E n) : psi w ≤ 1 := by
  unfold psi
  have h1 : (1 : ℝ) ≤ 1 + ‖w‖ / 2 := by linarith [norm_nonneg w]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

lemma psi_continuous {n : ℕ} : Continuous (psi (n := n)) := by
  unfold psi
  refine Continuous.rpow_const ?_ (fun x => Or.inl (by positivity))
  exact continuous_const.add (continuous_norm.div_const 2)

lemma psi_le_scaled {n : ℕ} (w : E n) :
    psi w ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖w‖) ^ (-(n + 1 : ℝ)) := by
  unfold psi
  have hpos1 : (0 : ℝ) < 1 + ‖w‖ := by positivity
  have hpos2 : (0 : ℝ) < 1 + ‖w‖ / 2 := by positivity
  have hle : (1 + ‖w‖) / 2 ≤ 1 + ‖w‖ / 2 := by linarith
  have h1 : (1 + ‖w‖ / 2) ^ (-(n + 1 : ℝ)) ≤ ((1 + ‖w‖) / 2) ^ (-(n + 1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  refine h1.trans_eq ?_
  rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos1.le, Real.rpow_natCast, Real.rpow_natCast]
  rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]

lemma psi_integrable {n : ℕ} : Integrable (psi (n := n)) := by
  refine (one_add_norm_rpow_integrable.const_mul ((2 : ℝ) ^ (n + 1))).mono'
    psi_continuous.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (psi_nonneg w)]
  exact psi_le_scaled w

lemma psiDil_nonneg {n : ℕ} {s : ℝ} (hs : 0 < s) (z : E n) : 0 ≤ psiDil s z :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hs.le n)) (psi_nonneg _)

lemma psiDil_continuous {n : ℕ} {s : ℝ} : Continuous (psiDil (n := n) s) :=
  continuous_const.mul (psi_continuous.comp (continuous_id.const_smul s⁻¹))

lemma psiDil_integrable {n : ℕ} {s : ℝ} (hs : 0 < s) : Integrable (psiDil (n := n) s) :=
  (psi_integrable.comp_smul (inv_ne_zero hs.ne')).const_mul _

lemma psiDil_le_inv_pow {n : ℕ} {s : ℝ} (hs : 0 < s) (z : E n) : psiDil s z ≤ (s ^ n)⁻¹ := by
  unfold psiDil
  calc (s ^ n)⁻¹ * psi (s⁻¹ • z) ≤ (s ^ n)⁻¹ * 1 := by
        gcongr; exact psi_le_one _
    _ = (s ^ n)⁻¹ := mul_one _

lemma tail_integral_bound {n : ℕ} {h : E n → ℝ} (hh_int : Integrable h)
    (hh_nn : ∀ w, 0 ≤ h w) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ w : E n, (1 + ‖w‖) ^ (2 * n + 2) * h w ≤ C) {R : ℝ} (hR : 0 ≤ R) :
    ∫ w : E n, Set.indicator {w : E n | R < ‖w‖} h w ≤
      C * (∫ w : E n, (1 + ‖w‖) ^ (-(n + 1 : ℝ))) * (1 + R) ^ (-(n + 1 : ℝ)) := by
  have hmeas : MeasurableSet {w : E n | R < ‖w‖} := isOpen_lt continuous_const continuous_norm |>.measurableSet
  have hle : ∀ w : E n, Set.indicator {w : E n | R < ‖w‖} h w ≤
      (C * (1 + R) ^ (-(n + 1 : ℝ))) * (1 + ‖w‖) ^ (-(n + 1 : ℝ)) := by
    intro w
    by_cases hw : R < ‖w‖
    · rw [Set.indicator_of_mem (show w ∈ {w : E n | R < ‖w‖} from hw)]
      have hposR : (0 : ℝ) < 1 + R := by positivity
      have hposw : (0 : ℝ) < 1 + ‖w‖ := by positivity
      have h1 : (1 + R) ^ (n + 1) * (1 + ‖w‖) ^ (n + 1) ≤ (1 + ‖w‖) ^ (2 * n + 2) := by
        have h2 : (1 + R) ^ (n + 1) ≤ (1 + ‖w‖) ^ (n + 1) := by gcongr
        calc (1 + R) ^ (n + 1) * (1 + ‖w‖) ^ (n + 1)
            ≤ (1 + ‖w‖) ^ (n + 1) * (1 + ‖w‖) ^ (n + 1) := by gcongr
          _ = (1 + ‖w‖) ^ (2 * n + 2) := by rw [← pow_add]; ring_nf
      have h3 : (1 + R) ^ (n + 1) * (1 + ‖w‖) ^ (n + 1) * h w ≤ C := by
        calc (1 + R) ^ (n + 1) * (1 + ‖w‖) ^ (n + 1) * h w
            ≤ (1 + ‖w‖) ^ (2 * n + 2) * h w := by gcongr; exact hh_nn w
          _ ≤ C := hC w
      rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring]
      rw [Real.rpow_neg hposR.le, Real.rpow_neg hposw.le, Real.rpow_natCast, Real.rpow_natCast]
      rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv]
      exact (le_div_iff₀ (mul_pos (pow_pos hposR _) (pow_pos hposw _))).mpr
        (by rw [mul_comm]; exact h3)
    · rw [Set.indicator_of_notMem (show w ∉ {w : E n | R < ‖w‖} from hw)]
      exact mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by positivity) _)
  calc ∫ w, Set.indicator {w : E n | R < ‖w‖} h w
      ≤ ∫ w, (C * (1 + R) ^ (-(n + 1 : ℝ))) * (1 + ‖w‖) ^ (-(n + 1 : ℝ)) :=
        integral_mono (hh_int.indicator hmeas) (one_add_norm_rpow_integrable.const_mul _) hle
    _ = (C * (1 + R) ^ (-(n + 1 : ℝ))) * ∫ w : E n, (1 + ‖w‖) ^ (-(n + 1 : ℝ)) :=
        integral_const_mul _ _
    _ = C * (∫ w : E n, (1 + ‖w‖) ^ (-(n + 1 : ℝ))) * (1 + R) ^ (-(n + 1 : ℝ)) := by ring

lemma dilated_tail_integral {n : ℕ} {t R : ℝ} (ht : 0 < t) (h : E n → ℝ) :
    ∫ u : E n, Set.indicator {u : E n | R < ‖u‖} (fun u => (t ^ n)⁻¹ * h (t⁻¹ • u)) u =
      ∫ w : E n, Set.indicator {w : E n | R / t < ‖w‖} h w := by
  have heq : ∀ u : E n,
      Set.indicator {u : E n | R < ‖u‖} (fun u => (t ^ n)⁻¹ * h (t⁻¹ • u)) u =
        (t ^ n)⁻¹ * Set.indicator {w : E n | R / t < ‖w‖} h (t⁻¹ • u) := by
    intro u
    have hiff : R < ‖u‖ ↔ R / t < ‖t⁻¹ • u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
      exact (div_lt_div_iff_of_pos_right ht).symm
    by_cases hu : R < ‖u‖
    · rw [Set.indicator_of_mem (show u ∈ {u : E n | R < ‖u‖} from hu),
        Set.indicator_of_mem (show t⁻¹ • u ∈ {w : E n | R / t < ‖w‖} from hiff.mp hu)]
    · rw [Set.indicator_of_notMem (show u ∉ {u : E n | R < ‖u‖} from hu),
        Set.indicator_of_notMem (show t⁻¹ • u ∉ {w : E n | R / t < ‖w‖} from mt hiff.mpr hu), mul_zero]
  simp_rw [heq]
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (Set.indicator {w : E n | R / t < ‖w‖} h) t⁻¹]
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos ht n), smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos ht n).ne', one_mul]

noncomputable def convKernel {n : ℕ} (φ : SchwartzMap (E n) ℂ) (t ε : ℝ) (z : E n) : ℂ :=
  ∫ u : E n, dilate t φ (z - u) * (Gdil ε u : ℂ)

lemma convKernel_eq_swap {n : ℕ} (φ : SchwartzMap (E n) ℂ) (t ε : ℝ) (z : E n) :
    convKernel φ t ε z = ∫ u : E n, dilate t φ u * (Gdil ε (z - u) : ℂ) := by
  unfold convKernel
  have h := integral_sub_left_eq_self (fun u : E n => dilate t φ u * (Gdil ε (z - u) : ℂ)) volume z
  simpa only [sub_sub_cancel] using h

lemma convKernel_integral {n : ℕ} (φ : SchwartzMap (E n) ℂ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∫ z : E n, convKernel φ t ε z = ∫ z : E n, φ z := by
  unfold convKernel
  have hjoint : Integrable (Function.uncurry fun z u : E n => dilate t φ (z - u) * (Gdil ε u : ℂ))
      (volume.prod volume) := by
    have hcont : Continuous (fun p : E n × E n => dilate t φ (p.1 - p.2) * (Gdil ε p.2 : ℂ)) :=
      ((dilate_continuous φ t).comp (continuous_fst.sub continuous_snd)).mul
        (Complex.continuous_ofReal.comp (Gdil_continuous.comp continuous_snd))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∀ p : E n × E n,
        ‖dilate t φ (p.1 - p.2) * (Gdil ε p.2 : ℂ)‖ₑ =
          ‖dilate t φ (p.1 - p.2)‖ₑ * ENNReal.ofReal (Gdil ε p.2) := by
      intro p
      rw [enorm_mul, complex_enorm_ofReal_nonneg (Gdil_nonneg hε p.2)]
    simp_rw [Function.uncurry_def, hnorm]
    have hm : Measurable (fun p : E n × E n => ‖dilate t φ (p.1 - p.2)‖ₑ * ENNReal.ofReal (Gdil ε p.2)) :=
      (continuous_enorm.comp ((dilate_continuous φ t).comp (continuous_fst.sub continuous_snd))).measurable.mul
        (ENNReal.measurable_ofReal.comp (Gdil_continuous.measurable.comp measurable_snd))
    rw [lintegral_prod _ hm.aemeasurable, lintegral_lintegral_swap hm.aemeasurable]
    have h1 : ∀ u : E n,
        ∫⁻ z : E n, ‖dilate t φ (z - u)‖ₑ * ENNReal.ofReal (Gdil ε u) =
          (∫⁻ v : E n, ‖dilate t φ v‖ₑ) * ENNReal.ofReal (Gdil ε u) := by
      intro u
      have hmu : Measurable (fun z : E n => ‖dilate t φ (z - u)‖ₑ) :=
        (continuous_enorm.comp ((dilate_continuous φ t).comp (continuous_id.sub continuous_const))).measurable
      rw [lintegral_mul_const _ hmu, lintegral_sub_right_eq_self (fun v => ‖dilate t φ v‖ₑ) u]
    simp_rw [h1]
    have hmG : Measurable (fun u : E n => ENNReal.ofReal (Gdil ε u)) :=
      ENNReal.measurable_ofReal.comp Gdil_continuous.measurable
    rw [lintegral_const_mul _ hmG, Gdil_lintegral hε, mul_one]
    exact (dilate_integrable φ ht).2
  rw [integral_integral_swap hjoint]
  have h1 : ∀ u : E n,
      ∫ z : E n, dilate t φ (z - u) * (Gdil ε u : ℂ) = (∫ z : E n, φ z) * (Gdil ε u : ℂ) := by
    intro u
    rw [integral_mul_const, integral_sub_right_eq_self (dilate t φ) u, dilate_integral φ ht]
  simp_rw [h1]
  rw [integral_const_mul, integral_complex_ofReal (Gdil_integrable hε), Gdil_integral hε,
    Complex.ofReal_one, mul_one]

lemma convKernel_bound {n : ℕ} (φ : SchwartzMap (E n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ {t ε : ℝ}, 0 < t → 0 < ε → ∀ z : E n,
        ‖convKernel φ t ε z‖ ≤ K * psiDil (max t ε) z) ∧
      (∀ {t : ℝ}, 0 < t → ∀ z : E n, ‖dilate t φ z‖ ≤ K * psiDil t z) := by
  obtain ⟨Cφ0, hCφ0_nn, hCφ0⟩ := schwartz_bound_zero φ
  obtain ⟨Cφ1, hCφ1_nn, hCφ1⟩ := schwartz_decay_pow φ (n + 1)
  obtain ⟨Cφ2, hCφ2_nn, hCφ2⟩ := schwartz_decay_pow φ (2 * n + 2)
  obtain ⟨CG0, hCG0_nn, hCG0⟩ := G_decay (n := n) 0
  obtain ⟨CG1, hCG1_nn, hCG1⟩ := G_decay (n := n) (n + 1)
  obtain ⟨CG2, hCG2_nn, hCG2⟩ := G_decay (n := n) (2 * n + 2)
  set I1 : ℝ := ∫ w : E n, (1 + ‖w‖) ^ (-(n + 1 : ℝ))
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun w => Real.rpow_nonneg (by positivity) _
  set Iφ : ℝ := ∫ w : E n, ‖φ w‖
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun w => norm_nonneg _
  set K : ℝ := max (Cφ1 * (2 : ℝ) ^ (n + 1))
    (max (CG1 * Iφ + CG0 * (Cφ2 * I1)) (Cφ1 + Cφ0 * (CG2 * I1)))
  have hK0 : 0 ≤ K := by
    refine le_trans ?_ (le_max_left _ _)
    positivity
  refine ⟨K, hK0, ?_, ?_⟩
  · intro t ε ht hε z
    have hG0_le : ∀ w : E n, G w ≤ CG0 := fun w => by
      have := hCG0 w; simp only [pow_zero, one_mul] at this; exact this
    have hG1_le : ∀ w : E n, G w ≤ CG1 * (1 + ‖w‖) ^ (-(n + 1 : ℝ)) := by
      intro w
      have hpos : (0 : ℝ) < 1 + ‖w‖ := by positivity
      rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hpos _)).mpr (by rw [mul_comm]; exact hCG1 w)
    have hφ1_le : ∀ w : E n, ‖φ w‖ ≤ Cφ1 * (1 + ‖w‖) ^ (-(n + 1 : ℝ)) := by
      intro w
      have hpos : (0 : ℝ) < 1 + ‖w‖ := by positivity
      rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hpos _)).mpr (by rw [mul_comm]; exact hCφ1 w)
    have hpsi_eq : ∀ s : ℝ, 0 < s → psiDil s z = (s ^ n)⁻¹ * (1 + ‖z‖ / (2 * s)) ^ (-(n + 1 : ℝ)) := by
      intro s hs
      unfold psiDil psi
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      congr 2; ring
    have hmeas1 : MeasurableSet {u : E n | ‖u‖ ≤ ‖z‖ / 2} :=
      isClosed_le continuous_norm continuous_const |>.measurableSet
    have hmeas2 : MeasurableSet {u : E n | ‖z‖ / 2 < ‖u‖} :=
      isOpen_lt continuous_const continuous_norm |>.measurableSet
    rcases le_total t ε with hte | het
    · rw [max_eq_right hte, convKernel_eq_swap]
      have hint_prod : Integrable (fun u : E n => ‖dilate t φ u‖ * Gdil ε (z - u)) := by
        have hle : ∀ u : E n, ‖dilate t φ u‖ * Gdil ε (z - u) ≤ ‖dilate t φ u‖ * ((ε ^ n)⁻¹ * CG0) := by
          intro u
          have : Gdil ε (z - u) ≤ (ε ^ n)⁻¹ * CG0 :=
            mul_le_mul_of_nonneg_left (hG0_le _) (inv_nonneg.mpr (pow_nonneg hε.le n))
          exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
        refine ((dilate_integrable φ ht).norm.mul_const ((ε ^ n)⁻¹ * CG0)).mono'
          (((dilate_continuous φ t).norm.mul (Gdil_continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable) ?_
        filter_upwards with u
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Gdil_nonneg hε _))]
        exact hle u
      have hsplit : ∀ u : E n, ‖dilate t φ u‖ * Gdil ε (z - u) =
          Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2} (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u +
          Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u := by
        intro u
        by_cases hu : ‖u‖ ≤ ‖z‖ / 2
        · rw [Set.indicator_of_mem (show u ∈ {u : E n | ‖u‖ ≤ ‖z‖ / 2} from hu),
            Set.indicator_of_notMem (show u ∉ {u : E n | ‖z‖ / 2 < ‖u‖} from not_lt.mpr hu), add_zero]
        · rw [Set.indicator_of_notMem (show u ∉ {u : E n | ‖u‖ ≤ ‖z‖ / 2} from hu),
            Set.indicator_of_mem (show u ∈ {u : E n | ‖z‖ / 2 < ‖u‖} from lt_of_not_ge hu), zero_add]
      have hpart1 : ∫ u : E n, Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2}
            (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u ≤
          CG1 * Iφ * psiDil ε z := by
        have hle : ∀ u : E n, Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2}
              (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u ≤
            ‖dilate t φ u‖ * (CG1 * psiDil ε z) := by
          intro u
          by_cases hu : ‖u‖ ≤ ‖z‖ / 2
          · rw [Set.indicator_of_mem (show u ∈ {u : E n | ‖u‖ ≤ ‖z‖ / 2} from hu)]
            have hzu : ‖z‖ / 2 ≤ ‖z - u‖ := by
              have := norm_sub_norm_le z u
              linarith
            have hGd : Gdil ε (z - u) ≤ CG1 * psiDil ε z := by
              rw [hpsi_eq ε hε]
              unfold Gdil
              calc (ε ^ n)⁻¹ * G (ε⁻¹ • (z - u))
                  ≤ (ε ^ n)⁻¹ * (CG1 * (1 + ‖ε⁻¹ • (z - u)‖) ^ (-(n + 1 : ℝ))) := by
                    gcongr; exact hG1_le _
                _ ≤ (ε ^ n)⁻¹ * (CG1 * (1 + ‖z‖ / (2 * ε)) ^ (-(n + 1 : ℝ))) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCG1_nn)
                      (inv_nonneg.mpr (pow_nonneg hε.le n))
                    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div]
                    have : ‖z‖ / (2 * ε) = (‖z‖ / 2) / ε := by ring
                    rw [this]
                    gcongr
                _ = CG1 * ((ε ^ n)⁻¹ * (1 + ‖z‖ / (2 * ε)) ^ (-(n + 1 : ℝ))) := by ring
            exact mul_le_mul_of_nonneg_left hGd (norm_nonneg _)
          · rw [Set.indicator_of_notMem (show u ∉ {u : E n | ‖u‖ ≤ ‖z‖ / 2} from hu)]
            exact mul_nonneg (norm_nonneg _) (mul_nonneg hCG1_nn (psiDil_nonneg hε z))
        calc ∫ u, Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2} (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u
            ≤ ∫ u, ‖dilate t φ u‖ * (CG1 * psiDil ε z) :=
              integral_mono (hint_prod.indicator hmeas1) ((dilate_integrable φ ht).norm.mul_const _) hle
          _ = (∫ u, ‖dilate t φ u‖) * (CG1 * psiDil ε z) := integral_mul_const _ _
          _ = CG1 * Iφ * psiDil ε z := by rw [dilate_norm_integral φ ht]; ring
      have hpart2 : ∫ u : E n, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖}
            (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u ≤
          CG0 * (Cφ2 * I1) * psiDil ε z := by
        have hle : ∀ u : E n, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖}
              (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u ≤
            ((ε ^ n)⁻¹ * CG0) * Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ u‖) u := by
          intro u
          by_cases hu : ‖z‖ / 2 < ‖u‖
          · rw [Set.indicator_of_mem (show u ∈ {u : E n | ‖z‖ / 2 < ‖u‖} from hu),
              Set.indicator_of_mem (show u ∈ {u : E n | ‖z‖ / 2 < ‖u‖} from hu)]
            have : Gdil ε (z - u) ≤ (ε ^ n)⁻¹ * CG0 :=
              mul_le_mul_of_nonneg_left (hG0_le _) (inv_nonneg.mpr (pow_nonneg hε.le n))
            calc ‖dilate t φ u‖ * Gdil ε (z - u)
                ≤ ‖dilate t φ u‖ * ((ε ^ n)⁻¹ * CG0) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
              _ = ((ε ^ n)⁻¹ * CG0) * ‖dilate t φ u‖ := mul_comm _ _
          · rw [Set.indicator_of_notMem (show u ∉ {u : E n | ‖z‖ / 2 < ‖u‖} from hu),
              Set.indicator_of_notMem (show u ∉ {u : E n | ‖z‖ / 2 < ‖u‖} from hu), mul_zero]
        have hrew : ∀ u : E n, ‖dilate t φ u‖ = (t ^ n)⁻¹ * ‖φ (t⁻¹ • u)‖ := by
          intro u
          simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
        have htail : ∫ u : E n, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ u‖) u ≤
            Cφ2 * I1 * (1 + ‖z‖ / (2 * ε)) ^ (-(n + 1 : ℝ)) := by
          simp_rw [hrew]
          rw [dilated_tail_integral ht (fun w => ‖φ w‖)]
          have h1 := tail_integral_bound (φ.integrable (μ := volume)).norm (fun w => norm_nonneg _)
            hCφ2_nn hCφ2 (R := ‖z‖ / 2 / t) (by positivity)
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCφ2_nn hI1_nn))
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          have hdiv : ‖z‖ / (2 * ε) ≤ ‖z‖ / 2 / t := by
            rw [div_div]
            exact div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) (by nlinarith)
          linarith
        calc ∫ u, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u
            ≤ ∫ u, ((ε ^ n)⁻¹ * CG0) * Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ u‖) u :=
              integral_mono (hint_prod.indicator hmeas2)
                (((dilate_integrable φ ht).norm.indicator hmeas2).const_mul _) hle
          _ = ((ε ^ n)⁻¹ * CG0) * ∫ u, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ u‖) u :=
              integral_const_mul _ _
          _ ≤ ((ε ^ n)⁻¹ * CG0) * (Cφ2 * I1 * (1 + ‖z‖ / (2 * ε)) ^ (-(n + 1 : ℝ))) := by
              gcongr
          _ = CG0 * (Cφ2 * I1) * psiDil ε z := by rw [hpsi_eq ε hε]; ring
      calc ‖∫ u, dilate t φ u * (Gdil ε (z - u) : ℂ)‖
          ≤ ∫ u, ‖dilate t φ u * (Gdil ε (z - u) : ℂ)‖ := norm_integral_le_integral_norm _
        _ = ∫ u, ‖dilate t φ u‖ * Gdil ε (z - u) := by
            congr 1; ext u
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε _)]
        _ = (∫ u, Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2} (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u) +
            (∫ u, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ u‖ * Gdil ε (z - u)) u) := by
            conv_lhs => arg 2; ext u; rw [hsplit u]
            exact integral_add (hint_prod.indicator hmeas1) (hint_prod.indicator hmeas2)
        _ ≤ CG1 * Iφ * psiDil ε z + CG0 * (Cφ2 * I1) * psiDil ε z := add_le_add hpart1 hpart2
        _ = (CG1 * Iφ + CG0 * (Cφ2 * I1)) * psiDil ε z := by ring
        _ ≤ K * psiDil ε z := by
            gcongr
            · exact psiDil_nonneg hε z
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [max_eq_left het]
      unfold convKernel
      have hint_prod : Integrable (fun u : E n => ‖dilate t φ (z - u)‖ * Gdil ε u) := by
        have hle : ∀ u : E n, ‖dilate t φ (z - u)‖ * Gdil ε u ≤ ((t ^ n)⁻¹ * Cφ0) * Gdil ε u := by
          intro u
          have hd : ‖dilate t φ (z - u)‖ ≤ (t ^ n)⁻¹ * Cφ0 := by
            simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
            exact mul_le_mul_of_nonneg_left (hCφ0 _) (inv_nonneg.mpr (pow_nonneg ht.le n))
          exact mul_le_mul_of_nonneg_right hd (Gdil_nonneg hε u)
        refine ((Gdil_integrable hε).const_mul ((t ^ n)⁻¹ * Cφ0)).mono'
          ((((dilate_continuous φ t).comp (continuous_const.sub continuous_id)).norm.mul
            Gdil_continuous).aestronglyMeasurable) ?_
        filter_upwards with u
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Gdil_nonneg hε _))]
        exact hle u
      have hsplit : ∀ u : E n, ‖dilate t φ (z - u)‖ * Gdil ε u =
          Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2} (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u +
          Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u := by
        intro u
        by_cases hu : ‖u‖ ≤ ‖z‖ / 2
        · rw [Set.indicator_of_mem (show u ∈ {u : E n | ‖u‖ ≤ ‖z‖ / 2} from hu),
            Set.indicator_of_notMem (show u ∉ {u : E n | ‖z‖ / 2 < ‖u‖} from not_lt.mpr hu), add_zero]
        · rw [Set.indicator_of_notMem (show u ∉ {u : E n | ‖u‖ ≤ ‖z‖ / 2} from hu),
            Set.indicator_of_mem (show u ∈ {u : E n | ‖z‖ / 2 < ‖u‖} from lt_of_not_ge hu), zero_add]
      have hpart1 : ∫ u : E n, Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2}
            (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u ≤
          Cφ1 * psiDil t z := by
        have hle : ∀ u : E n, Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2}
              (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u ≤
            (Cφ1 * psiDil t z) * Gdil ε u := by
          intro u
          by_cases hu : ‖u‖ ≤ ‖z‖ / 2
          · rw [Set.indicator_of_mem (show u ∈ {u : E n | ‖u‖ ≤ ‖z‖ / 2} from hu)]
            have hzu : ‖z‖ / 2 ≤ ‖z - u‖ := by
              have := norm_sub_norm_le z u
              linarith
            have hφd : ‖dilate t φ (z - u)‖ ≤ Cφ1 * psiDil t z := by
              rw [hpsi_eq t ht]
              simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
              calc (t ^ n)⁻¹ * ‖φ (t⁻¹ • (z - u))‖
                  ≤ (t ^ n)⁻¹ * (Cφ1 * (1 + ‖t⁻¹ • (z - u)‖) ^ (-(n + 1 : ℝ))) := by
                    gcongr; exact hφ1_le _
                _ ≤ (t ^ n)⁻¹ * (Cφ1 * (1 + ‖z‖ / (2 * t)) ^ (-(n + 1 : ℝ))) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCφ1_nn)
                      (inv_nonneg.mpr (pow_nonneg ht.le n))
                    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
                    have : ‖z‖ / (2 * t) = (‖z‖ / 2) / t := by ring
                    rw [this]
                    gcongr
                _ = Cφ1 * ((t ^ n)⁻¹ * (1 + ‖z‖ / (2 * t)) ^ (-(n + 1 : ℝ))) := by ring
            exact mul_le_mul_of_nonneg_right hφd (Gdil_nonneg hε u)
          · rw [Set.indicator_of_notMem (show u ∉ {u : E n | ‖u‖ ≤ ‖z‖ / 2} from hu)]
            exact mul_nonneg (mul_nonneg hCφ1_nn (psiDil_nonneg ht z)) (Gdil_nonneg hε u)
        calc ∫ u, Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2} (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u
            ≤ ∫ u, (Cφ1 * psiDil t z) * Gdil ε u :=
              integral_mono (hint_prod.indicator hmeas1) ((Gdil_integrable hε).const_mul _) hle
          _ = (Cφ1 * psiDil t z) * ∫ u, Gdil ε u := integral_const_mul _ _
          _ = Cφ1 * psiDil t z := by rw [Gdil_integral hε, mul_one]
      have hpart2 : ∫ u : E n, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖}
            (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u ≤
          Cφ0 * (CG2 * I1) * psiDil t z := by
        have hle : ∀ u : E n, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖}
              (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u ≤
            ((t ^ n)⁻¹ * Cφ0) * Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (Gdil ε) u := by
          intro u
          by_cases hu : ‖z‖ / 2 < ‖u‖
          · rw [Set.indicator_of_mem (show u ∈ {u : E n | ‖z‖ / 2 < ‖u‖} from hu),
              Set.indicator_of_mem (show u ∈ {u : E n | ‖z‖ / 2 < ‖u‖} from hu)]
            have hd : ‖dilate t φ (z - u)‖ ≤ (t ^ n)⁻¹ * Cφ0 := by
              simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
              exact mul_le_mul_of_nonneg_left (hCφ0 _) (inv_nonneg.mpr (pow_nonneg ht.le n))
            exact mul_le_mul_of_nonneg_right hd (Gdil_nonneg hε u)
          · rw [Set.indicator_of_notMem (show u ∉ {u : E n | ‖z‖ / 2 < ‖u‖} from hu),
              Set.indicator_of_notMem (show u ∉ {u : E n | ‖z‖ / 2 < ‖u‖} from hu), mul_zero]
        have htail : ∫ u : E n, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (Gdil ε) u ≤
            CG2 * I1 * (1 + ‖z‖ / (2 * t)) ^ (-(n + 1 : ℝ)) := by
          unfold Gdil
          rw [dilated_tail_integral hε (G (n := n))]
          have h1 := tail_integral_bound G_integrable G_nonneg hCG2_nn hCG2 (R := ‖z‖ / 2 / ε) (by positivity)
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCG2_nn hI1_nn))
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          have hdiv : ‖z‖ / (2 * t) ≤ ‖z‖ / 2 / ε := by
            rw [div_div]
            exact div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) (by nlinarith)
          linarith
        calc ∫ u, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u
            ≤ ∫ u, ((t ^ n)⁻¹ * Cφ0) * Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (Gdil ε) u :=
              integral_mono (hint_prod.indicator hmeas2)
                (((Gdil_integrable hε).indicator hmeas2).const_mul _) hle
          _ = ((t ^ n)⁻¹ * Cφ0) * ∫ u, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (Gdil ε) u :=
              integral_const_mul _ _
          _ ≤ ((t ^ n)⁻¹ * Cφ0) * (CG2 * I1 * (1 + ‖z‖ / (2 * t)) ^ (-(n + 1 : ℝ))) := by gcongr
          _ = Cφ0 * (CG2 * I1) * psiDil t z := by rw [hpsi_eq t ht]; ring
      calc ‖∫ u, dilate t φ (z - u) * (Gdil ε u : ℂ)‖
          ≤ ∫ u, ‖dilate t φ (z - u) * (Gdil ε u : ℂ)‖ := norm_integral_le_integral_norm _
        _ = ∫ u, ‖dilate t φ (z - u)‖ * Gdil ε u := by
            congr 1; ext u
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε _)]
        _ = (∫ u, Set.indicator {u : E n | ‖u‖ ≤ ‖z‖ / 2} (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u) +
            (∫ u, Set.indicator {u : E n | ‖z‖ / 2 < ‖u‖} (fun u => ‖dilate t φ (z - u)‖ * Gdil ε u) u) := by
            conv_lhs => arg 2; ext u; rw [hsplit u]
            exact integral_add (hint_prod.indicator hmeas1) (hint_prod.indicator hmeas2)
        _ ≤ Cφ1 * psiDil t z + Cφ0 * (CG2 * I1) * psiDil t z := add_le_add hpart1 hpart2
        _ = (Cφ1 + Cφ0 * (CG2 * I1)) * psiDil t z := by ring
        _ ≤ K * psiDil t z := by
            gcongr
            · exact psiDil_nonneg ht z
            · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · intro t ht z
    simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
    have hpos : (0 : ℝ) < 1 + ‖t⁻¹ • z‖ := by positivity
    have h1 : ‖φ (t⁻¹ • z)‖ ≤ Cφ1 * (1 + ‖t⁻¹ • z‖) ^ (-(n + 1 : ℝ)) := by
      rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hpos _)).mpr (by rw [mul_comm]; exact hCφ1 _)
    have h2 : (1 + ‖t⁻¹ • z‖) ^ (-(n + 1 : ℝ)) ≤ psi (t⁻¹ • z) := by
      unfold psi
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      linarith [norm_nonneg (t⁻¹ • z)]
    have h3 : Cφ1 ≤ K := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      calc Cφ1 = Cφ1 * 1 := (mul_one _).symm
        _ ≤ Cφ1 * (2 : ℝ) ^ (n + 1) := by gcongr
        _ ≤ K := le_max_left _ _
    unfold psiDil
    calc (t ^ n)⁻¹ * ‖φ (t⁻¹ • z)‖
        ≤ (t ^ n)⁻¹ * (Cφ1 * psi (t⁻¹ • z)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 hCφ1_nn)
      _ = Cφ1 * ((t ^ n)⁻¹ * psi (t⁻¹ • z)) := by ring
      _ ≤ K * ((t ^ n)⁻¹ * psi (t⁻¹ • z)) := by
          gcongr; exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ht.le n)) (psi_nonneg _)

lemma norm_mul_G_integrable {n : ℕ} : Integrable (fun w : E n => ‖w‖ * G w) := by
  obtain ⟨C, hC0, hC⟩ := G_decay (n := n) (n + 2)
  refine (one_add_norm_rpow_integrable.const_mul C).mono'
    (continuous_norm.mul G_continuous).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (G_nonneg _))]
  have hpos : (0 : ℝ) < 1 + ‖w‖ := by positivity
  rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
  refine (le_div_iff₀ (pow_pos hpos _)).mpr ?_
  calc ‖w‖ * G w * (1 + ‖w‖) ^ (n + 1)
      ≤ (1 + ‖w‖) * G w * (1 + ‖w‖) ^ (n + 1) := by
        gcongr
        · exact G_nonneg w
        · linarith
    _ = (1 + ‖w‖) ^ (n + 2) * G w := by rw [pow_succ]; ring
    _ ≤ C := hC w

lemma convKernel_sub_dilate_bound {n : ℕ} (φ : SchwartzMap (E n) ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t ε : ℝ}, 0 < t → 0 < ε → ∀ z : E n,
      ‖convKernel φ t ε z - dilate t φ z‖ ≤ M * ε / t ^ (n + 1) := by
  obtain ⟨L, hL0, hL⟩ := schwartz_lip φ
  set MG : ℝ := ∫ w : E n, ‖w‖ * G w
  have hMG0 : 0 ≤ MG := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (G_nonneg _)
  refine ⟨L * MG, mul_nonneg hL0 hMG0, fun {t ε} ht hε z => ?_⟩
  have hsub : convKernel φ t ε z - dilate t φ z =
      ∫ u : E n, (dilate t φ (z - u) - dilate t φ z) * (Gdil ε u : ℂ) := by
    unfold convKernel
    have hconst : dilate t φ z = ∫ u : E n, dilate t φ z * (Gdil ε u : ℂ) := by
      rw [integral_const_mul, integral_complex_ofReal (Gdil_integrable hε), Gdil_integral hε,
        Complex.ofReal_one, mul_one]
    have hint1 : Integrable (fun u : E n => dilate t φ (z - u) * (Gdil ε u : ℂ)) := by
      obtain ⟨C, hC0, hC⟩ := schwartz_bound_zero φ
      refine ((Gdil_integrable hε).const_mul ((t ^ n)⁻¹ * C)).mono'
        ((((dilate_continuous φ t).comp (continuous_const.sub continuous_id)).mul
          (Complex.continuous_ofReal.comp Gdil_continuous)).aestronglyMeasurable) ?_
      filter_upwards with u
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε _)]
      have hd : ‖dilate t φ (z - u)‖ ≤ (t ^ n)⁻¹ * C := by
        simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
        exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (pow_nonneg ht.le n))
      exact mul_le_mul_of_nonneg_right hd (Gdil_nonneg hε _)
    have hint2 : Integrable (fun u : E n => dilate t φ z * (Gdil ε u : ℂ)) :=
      (Gdil_integrable hε).ofReal.const_mul _
    conv_lhs => rhs; rw [hconst]
    rw [← integral_sub hint1 hint2]
    congr 1; ext u; ring
  rw [hsub]
  have hlip_t : ∀ u : E n, ‖dilate t φ (z - u) - dilate t φ z‖ ≤ (L / t ^ (n + 1)) * ‖u‖ := by
    intro u
    unfold dilate
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]
    calc (t ^ n)⁻¹ * ‖φ (t⁻¹ • (z - u)) - φ (t⁻¹ • z)‖
        ≤ (t ^ n)⁻¹ * (L * ‖t⁻¹ • (z - u) - t⁻¹ • z‖) := by gcongr; exact hL _ _
      _ = (t ^ n)⁻¹ * (L * (t⁻¹ * ‖u‖)) := by
          rw [← smul_sub, sub_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr ht)]
      _ = (L / t ^ (n + 1)) * ‖u‖ := by rw [pow_succ, div_eq_mul_inv, mul_inv]; ring
  have hint_u : Integrable (fun u : E n => ‖u‖ * Gdil ε u) := by
    have h1 : ∀ u : E n, ‖u‖ * Gdil ε u = (ε ^ n)⁻¹ * ε * (‖ε⁻¹ • u‖ * G (ε⁻¹ • u)) := by
      intro u
      unfold Gdil
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      field_simp [hε.ne']
    simp_rw [h1]
    exact (norm_mul_G_integrable.comp_smul (inv_ne_zero hε.ne')).const_mul _
  have hint_u_val : ∫ u : E n, ‖u‖ * Gdil ε u = ε * MG := by
    have h1 : ∀ u : E n, ‖u‖ * Gdil ε u = ((ε ^ n)⁻¹ * ε) * (‖ε⁻¹ • u‖ * G (ε⁻¹ • u)) := by
      intro u
      unfold Gdil
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      field_simp [hε.ne']
    simp_rw [h1]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun w : E n => ‖w‖ * G w) ε⁻¹]
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hε n), smul_eq_mul]
    field_simp [(pow_pos hε n).ne']
    rfl
  have hint_norm : Integrable (fun u : E n => ‖(dilate t φ (z - u) - dilate t φ z) * (Gdil ε u : ℂ)‖) := by
    refine (hint_u.const_mul (L / t ^ (n + 1))).mono' ?_ ?_
    · exact (((((dilate_continuous φ t).comp (continuous_const.sub continuous_id)).sub continuous_const).mul
        (Complex.continuous_ofReal.comp Gdil_continuous)).norm).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Gdil_nonneg hε _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlip_t u) (Gdil_nonneg hε _)
  calc ‖∫ u, (dilate t φ (z - u) - dilate t φ z) * (Gdil ε u : ℂ)‖
      ≤ ∫ u, ‖(dilate t φ (z - u) - dilate t φ z) * (Gdil ε u : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, (L / t ^ (n + 1)) * (‖u‖ * Gdil ε u) := by
        refine integral_mono hint_norm (hint_u.const_mul _) fun u => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hlip_t u) (Gdil_nonneg hε _)
    _ = (L / t ^ (n + 1)) * ∫ u, ‖u‖ * Gdil ε u := integral_const_mul _ _
    _ = (L / t ^ (n + 1)) * (ε * MG) := by rw [hint_u_val]
    _ = L * MG * ε / t ^ (n + 1) := by ring

lemma exists_dyadic_cover {s ρ : ℝ} (hs : 0 < s) (hsp : s ≤ ρ) :
    ∃ N : ℕ, (2 : ℝ) ^ N * s ≤ ρ ∧ ρ < (2 : ℝ) ^ (N + 1) * s := by
  have hex : ∃ m : ℕ, ρ < (2 : ℝ) ^ m * s := by
    have htend : Tendsto (fun m : ℕ => (2 : ℝ) ^ m * s) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hs
    exact (htend.eventually_gt_atTop ρ).exists
  classical
  let m := Nat.find hex
  have hm : ρ < (2 : ℝ) ^ m * s := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hm
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hlt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one
    exact not_lt.mp (Nat.find_min hex hlt)
  · rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]

lemma indicator_dyadic_sum {n : ℕ} (s : ℝ) (g : E n → ℝ) (N : ℕ) (z : E n) :
    Set.indicator (Metric.closedBall (0 : E n) s) g z +
      ∑ k ∈ Finset.range N,
        Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
          Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z =
      Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s)) g z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    by_cases h1 : z ∈ Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s)
    · have hsub : Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s) ⊆
          Metric.closedBall (0 : E n) ((2 : ℝ) ^ (N + 1) * s) := by
        apply Metric.closedBall_subset_closedBall
        rcases le_total s 0 with hs | hs
        · simp only [Metric.mem_closedBall, dist_zero_right] at h1
          have hnn : 0 ≤ (2 : ℝ) ^ N * s := le_trans (norm_nonneg z) h1
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          have hs0 : s = 0 := le_antisymm hs (nonneg_of_mul_nonneg_right hnn h2pos)
          rw [hs0]; simp
        · rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1),
        Set.indicator_of_notMem (fun h => h.2 h1), add_zero]
    · by_cases h2 : z ∈ Metric.closedBall (0 : E n) ((2 : ℝ) ^ (N + 1) * s)
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem (show z ∈ Metric.closedBall (0 : E n) ((2 : ℝ) ^ (N + 1) * s) \
            Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s) from ⟨h2, h1⟩), zero_add]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem (fun h => h2 h.1), add_zero]

lemma tendsto_psiDil_of_lebesgue_point {n : ℕ} {f : E n → ℂ} (hf : Integrable f) {x : E n}
    (hx : Tendsto (fun r : ℝ => ⨍ y in Metric.closedBall x r, ‖f y - f x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto (fun s : ℝ => ∫ z : E n, ‖f (x - z) - f x‖ * psiDil s z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set c_ball : ℝ := (volume (Metric.ball (0 : E n) 1)).toReal
  have hc_pos : 0 < c_ball := by
    refine ENNReal.toReal_pos ?_ (measure_ball_lt_top.ne)
    exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
  set A : ℝ := 1 + (2 : ℝ) ^ (2 * n + 2)
  have hA_pos : 0 < A := by positivity
  set η : ℝ := ε / (3 * A)
  have hη_pos : 0 < η := by positivity
  have hx' := Metric.tendsto_nhdsWithin_nhds.mp hx (η / c_ball) (div_pos hη_pos hc_pos)
  obtain ⟨ρ0, hρ0_pos, hρ0⟩ := hx'
  set ρ : ℝ := ρ0 / 2
  have hρ_pos : 0 < ρ := half_pos hρ0_pos
  have hball_bd : ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∫ z in Metric.closedBall (0 : E n) r, ‖f (x - z) - f x‖ ≤ η * r ^ n := by
    intro r hr hrr
    have havg : ⨍ y in Metric.closedBall x r, ‖f y - f x‖ ≤ η / c_ball := by
      have hdist : dist r 0 < ρ0 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        have hrr' : r ≤ ρ0 / 2 := hrr
        linarith
      have hlt := hρ0 hr hdist
      have hnn : 0 ≤ ⨍ y in Metric.closedBall x r, ‖f y - f x‖ := by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ => norm_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
      exact hlt.le
    have hvol : (volume (Metric.closedBall x r)).toReal = r ^ n * c_ball := by
      rw [Measure.addHaar_closedBall volume x hr.le, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
    have hshift : ∫ z in Metric.closedBall (0 : E n) r, ‖f (x - z) - f x‖ =
        ∫ y in Metric.closedBall x r, ‖f y - f x‖ := by
      rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
      have h1 := integral_sub_left_eq_self
        (fun y : E n => Set.indicator (Metric.closedBall x r) (fun y => ‖f y - f x‖) y) volume x
      rw [← h1]
      congr 1; ext z
      have hmem : x - z ∈ Metric.closedBall x r ↔ z ∈ Metric.closedBall (0 : E n) r := by
        simp [Metric.mem_closedBall, dist_eq_norm]
      by_cases hz : z ∈ Metric.closedBall (0 : E n) r
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mp hz)]
    rw [hshift]
    rw [setAverage_eq, smul_eq_mul, Measure.real_def, hvol] at havg
    have hpos_den : 0 < r ^ n * c_ball := mul_pos (pow_pos hr n) hc_pos
    have hmul : ∫ y in Metric.closedBall x r, ‖f y - f x‖ ≤ (η / c_ball) * (r ^ n * c_ball) := by
      have := mul_le_mul_of_nonneg_left havg hpos_den.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos_den.ne', one_mul, mul_comm (r ^ n * c_ball)] at this
    refine hmul.trans_eq ?_
    field_simp [hc_pos.ne']
  -- Tail convergence for the `‖f x‖` term
  have htail_psi : Tendsto (fun s : ℝ => ∫ w : E n, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun s : ℝ => ∫ w : E n, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ w : E n, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w => psi w) ?_ ?_ psi_integrable ?_
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun s _ => ?_
        have hms : MeasurableSet {w : E n | ρ / (2 * s) < ‖w‖} :=
          (isOpen_lt continuous_const continuous_norm).measurableSet
        exact (psi_continuous.aestronglyMeasurable.indicator hms)
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun s _ => ?_
        filter_upwards with w
        by_cases hw : ρ / (2 * s) < ‖w‖
        · rw [Set.indicator_of_mem (show w ∈ {w : E n | ρ / (2 * s) < ‖w‖} from hw),
            Real.norm_of_nonneg (psi_nonneg w)]
        · rw [Set.indicator_of_notMem (show w ∉ {w : E n | ρ / (2 * s) < ‖w‖} from hw),
            norm_zero]; exact psi_nonneg w
      · filter_upwards with w
        have hev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
            Set.indicator {u : E n | ρ / (2 * s) < ‖u‖} psi w = 0 := by
          have hpos_d : 0 < ρ / (2 * (‖w‖ + 1)) := by positivity
          have hmem : Set.Ioo 0 (ρ / (2 * (‖w‖ + 1))) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
            Ioo_mem_nhdsGT hpos_d
          refine Filter.mem_of_superset hmem fun s hs => ?_
          apply Set.indicator_of_notMem
          simp only [Set.mem_ofPred_eq, not_lt]
          have hs0 : 0 < s := hs.1
          have h1 : 2 * s * (‖w‖ + 1) < ρ := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖w‖ + 1))).mp hs.2
            linarith
          have h2 : ‖w‖ + 1 < ρ / (2 * s) := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mpr (by linarith)
          linarith
        exact tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
    simpa only [integral_zero] using h1
  have htail_psi' := Metric.tendsto_nhdsWithin_nhds.mp htail_psi
    (ε / (3 * (‖f x‖ + 1))) (by positivity)
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := htail_psi'
  set Cf : ℝ := (4 / ρ) ^ (n + 1) * ∫ y : E n, ‖f y‖
  have hCf_nn : 0 ≤ Cf := mul_nonneg (pow_nonneg (by positivity) _) (integral_nonneg fun _ => norm_nonneg _)
  set δ : ℝ := min (min ρ δ1) (ε / (3 * (Cf + 1)))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun s hs_mem hs_dist => ?_⟩
  have hs_pos : 0 < s := hs_mem
  have hs_lt : s < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_dist
  have hs_le_ρ : s ≤ ρ := le_trans hs_lt.le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hs_lt_δ1 : s < δ1 := lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hs_lt_Cf : s < ε / (3 * (Cf + 1)) := lt_of_lt_of_le hs_lt (min_le_right _ _)
  obtain ⟨N, hN_le, hN_gt⟩ := exists_dyadic_cover hs_pos hs_le_ρ
  have hN_half : ρ / 2 < (2 : ℝ) ^ N * s := by
    rw [pow_succ] at hN_gt; linarith
  -- Integrability of g(z) = ‖f(x-z) - f(x)‖ * psiDil s z
  set g : E n → ℝ := fun z => ‖f (x - z) - f x‖ * psiDil s z
  have hg_int : Integrable g := by
    have hdom : Integrable (fun z : E n => ‖f (x - z)‖ * (s ^ n)⁻¹ + ‖f x‖ * psiDil s z) :=
      ((hf.norm.comp_sub_left x).mul_const _).add ((psiDil_integrable hs_pos).const_mul _)
    have hmeas : AEStronglyMeasurable g volume :=
      (((hf.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).sub aestronglyMeasurable_const).norm).mul
        psiDil_continuous.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (psiDil_nonneg hs_pos z))]
    calc ‖f (x - z) - f x‖ * psiDil s z
        ≤ (‖f (x - z)‖ + ‖f x‖) * psiDil s z :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (psiDil_nonneg hs_pos z)
      _ = ‖f (x - z)‖ * psiDil s z + ‖f x‖ * psiDil s z := add_mul _ _ _
      _ ≤ ‖f (x - z)‖ * (s ^ n)⁻¹ + ‖f x‖ * psiDil s z := by
          gcongr; exact psiDil_le_inv_pow hs_pos z
  -- Partition `g` into B₀, dyadic annuli A_k (k < N), and tail T
  have hpart : ∀ z : E n, g z =
      Set.indicator (Metric.closedBall (0 : E n) s) g z +
      (∑ k ∈ Finset.range N,
        Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
          Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z) +
      Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z := by
    intro z
    rw [indicator_dyadic_sum s g N z]
    by_cases hz : z ∈ Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz), add_zero]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem hz, zero_add]
  have hint_B0 : Integrable (Set.indicator (Metric.closedBall (0 : E n) s) g) :=
    hg_int.indicator measurableSet_closedBall
  have hint_Ak : ∀ k : ℕ, Integrable (Set.indicator
      (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
        Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g) :=
    fun k => hg_int.indicator (measurableSet_closedBall.diff measurableSet_closedBall)
  have hint_T : Integrable (Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g) :=
    hg_int.indicator measurableSet_closedBall.compl
  have hint_sumAk : Integrable (fun z : E n => ∑ k ∈ Finset.range N,
      Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
        Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z) :=
    integrable_finsetSum (Finset.range N) fun k _ => hint_Ak k
  have hsplit_int : ∫ z, g z =
      (∫ z, Set.indicator (Metric.closedBall (0 : E n) s) g z) +
      (∑ k ∈ Finset.range N, ∫ z, Set.indicator
        (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
          Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z) +
      (∫ z, Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z) := by
    calc ∫ z, g z
        = ∫ z, ((Set.indicator (Metric.closedBall (0 : E n) s) g z +
            ∑ k ∈ Finset.range N,
              Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
                Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z) +
            Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z) := by
          congr 1; ext z; exact hpart z
      _ = (∫ z, (Set.indicator (Metric.closedBall (0 : E n) s) g z +
            ∑ k ∈ Finset.range N,
              Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
                Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z)) +
          (∫ z, Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z) :=
          integral_add (hint_B0.add hint_sumAk) hint_T
      _ = ((∫ z, Set.indicator (Metric.closedBall (0 : E n) s) g z) +
            (∫ z, ∑ k ∈ Finset.range N,
              Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
                Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z)) +
          (∫ z, Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z) := by
          rw [integral_add hint_B0 hint_sumAk]
      _ = (∫ z, Set.indicator (Metric.closedBall (0 : E n) s) g z) +
          (∑ k ∈ Finset.range N, ∫ z, Set.indicator
            (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
              Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z) +
          (∫ z, Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z) := by
          rw [integral_finsetSum (Finset.range N) fun k _ => hint_Ak k]
  -- Bound B₀
  have hB0_bd : ∫ z, Set.indicator (Metric.closedBall (0 : E n) s) g z ≤ η := by
    rw [integral_indicator measurableSet_closedBall]
    have hle : ∀ z : E n, g z ≤ ‖f (x - z) - f x‖ * (s ^ n)⁻¹ :=
      fun z => mul_le_mul_of_nonneg_left (psiDil_le_inv_pow hs_pos z) (norm_nonneg _)
    have hint_diff : IntegrableOn (fun z : E n => ‖f (x - z) - f x‖) (Metric.closedBall (0 : E n) s) := by
      have h1 : IntegrableOn (fun z : E n => ‖f (x - z)‖ + ‖f x‖) (Metric.closedBall (0 : E n) s) :=
        (hf.norm.comp_sub_left x).integrableOn.add
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      refine h1.mono' (((hf.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).sub aestronglyMeasurable_const).norm.restrict) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le _ _
    calc ∫ z in Metric.closedBall (0 : E n) s, g z
        ≤ ∫ z in Metric.closedBall (0 : E n) s, ‖f (x - z) - f x‖ * (s ^ n)⁻¹ :=
          integral_mono hg_int.integrableOn (hint_diff.mul_const _) hle
      _ = (∫ z in Metric.closedBall (0 : E n) s, ‖f (x - z) - f x‖) * (s ^ n)⁻¹ :=
          integral_mul_const _ _
      _ ≤ (η * s ^ n) * (s ^ n)⁻¹ := by gcongr; exact hball_bd s hs_pos hs_le_ρ
      _ = η := mul_inv_cancel_right₀ (pow_pos hs_pos n).ne' _
  -- Bound each annulus A_k (k < N)
  have hAk_bd : ∀ k ∈ Finset.range N,
      ∫ z, Set.indicator
        (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
          Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z ≤
        η * (2 : ℝ) ^ (2 * n + 1) * (2⁻¹ : ℝ) ^ k := by
    intro k hk
    have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
    have hr_le : (2 : ℝ) ^ (k + 1) * s ≤ ρ := by
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hkN
      calc (2 : ℝ) ^ (k + 1) * s ≤ (2 : ℝ) ^ N * s := by gcongr
        _ ≤ ρ := hN_le
    have hpsi_ak : ∀ z ∈ Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
        Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s),
        psiDil s z ≤ (s ^ n)⁻¹ * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ k) ^ (-(n + 1 : ℝ)) := by
      intro z hz
      have hgt : (2 : ℝ) ^ k * s < ‖z‖ := by
        have := hz.2
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at this
        exact this
      have harg : (2 : ℝ) ^ k / 2 ≤ 1 + ‖s⁻¹ • z‖ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_eq_div]
        have h1 : (2 : ℝ) ^ k < ‖z‖ / s := (lt_div_iff₀ hs_pos).mpr hgt
        linarith
      unfold psiDil psi
      have hpow_le : (1 + ‖s⁻¹ • z‖ / 2) ^ (-(n + 1 : ℝ)) ≤ ((2 : ℝ) ^ k / 2) ^ (-(n + 1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) harg (by linarith)
      have heq : ((2 : ℝ) ^ k / 2) ^ (-(n + 1 : ℝ)) =
          (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ k) ^ (-(n + 1 : ℝ)) := by
        rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring]
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          Real.rpow_natCast, Real.rpow_natCast, div_pow, inv_div, div_eq_mul_inv, mul_comm]
      calc (s ^ n)⁻¹ * (1 + ‖s⁻¹ • z‖ / 2) ^ (-(n + 1 : ℝ))
          ≤ (s ^ n)⁻¹ * ((2 : ℝ) ^ k / 2) ^ (-(n + 1 : ℝ)) := by gcongr
        _ = (s ^ n)⁻¹ * ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ k) ^ (-(n + 1 : ℝ))) := by rw [heq]
        _ = (s ^ n)⁻¹ * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ k) ^ (-(n + 1 : ℝ)) := by ring
    set M_k : ℝ := (s ^ n)⁻¹ * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ k) ^ (-(n + 1 : ℝ))
    have hMk_nn : 0 ≤ M_k := by positivity
    have hint_diff : IntegrableOn (fun z : E n => ‖f (x - z) - f x‖)
        (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s)) := by
      have h1 : IntegrableOn (fun z : E n => ‖f (x - z)‖ + ‖f x‖)
          (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s)) :=
        (hf.norm.comp_sub_left x).integrableOn.add
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      refine h1.mono' (((hf.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).sub aestronglyMeasurable_const).norm.restrict) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le _ _
    have hle_ind : ∀ z : E n, Set.indicator
          (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
            Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z ≤
        Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s))
          (fun z => ‖f (x - z) - f x‖ * M_k) z := by
      intro z
      by_cases hz : z ∈ Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
          Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz.1]
        exact mul_le_mul_of_nonneg_left (hpsi_ak z hz) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hz]
        exact Set.indicator_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) hMk_nn) z
    calc ∫ z, Set.indicator
            (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
              Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z
        ≤ ∫ z, Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s))
            (fun z => ‖f (x - z) - f x‖ * M_k) z :=
          integral_mono (hint_Ak k)
            ((integrable_indicator_iff measurableSet_closedBall).mpr (hint_diff.mul_const M_k)) hle_ind
      _ = (∫ z in Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s), ‖f (x - z) - f x‖) * M_k := by
          rw [integral_indicator measurableSet_closedBall, integral_mul_const]
      _ ≤ (η * ((2 : ℝ) ^ (k + 1) * s) ^ n) * M_k := by
          gcongr; exact hball_bd _ (by positivity) hr_le
      _ = η * (2 : ℝ) ^ (2 * n + 1) * (2⁻¹ : ℝ) ^ k := by
          dsimp only [M_k]
          rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, pow_succ (2 : ℝ) k, mul_pow]
          rw [inv_pow, pow_succ ((2 : ℝ) ^ k) n]
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hsn : s ^ n ≠ 0 := by positivity
          field_simp [h2k, hsn]
          ring
  -- Sum over k < N
  have hsum_bd : ∑ k ∈ Finset.range N, ∫ z, Set.indicator
        (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
          Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z ≤
      η * (2 : ℝ) ^ (2 * n + 2) := by
    calc ∑ k ∈ Finset.range N, ∫ z, Set.indicator
            (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1) * s) \
              Metric.closedBall (0 : E n) ((2 : ℝ) ^ k * s)) g z
        ≤ ∑ k ∈ Finset.range N, (η * (2 : ℝ) ^ (2 * n + 1) * (2⁻¹ : ℝ) ^ k) :=
          Finset.sum_le_sum hAk_bd
      _ = η * (2 : ℝ) ^ (2 * n + 1) * ∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ η * (2 : ℝ) ^ (2 * n + 1) * 2 := by
          gcongr
          rw [geom_sum_eq (by norm_num : (2⁻¹ : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ N := by positivity
          have hdiv : ((2⁻¹ : ℝ) ^ N - 1) / (2⁻¹ - 1) = 2 * (1 - (2⁻¹ : ℝ) ^ N) := by ring
          rw [hdiv]; linarith
      _ = η * (2 : ℝ) ^ (2 * n + 2) := by rw [pow_succ]; ring
  -- Bound tail T
  have hT_bd : ∫ z, Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z ≤
      Cf * s + ‖f x‖ * ∫ w : E n, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w := by
    have hpsi_T : ∀ z ∈ (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ,
        psiDil s z ≤ (4 / ρ) ^ (n + 1) * s := by
      intro z hz
      have hgt : ρ / 2 < ‖z‖ := by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
        linarith
      have harg : ρ / (4 * s) ≤ 1 + ‖s⁻¹ • z‖ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_eq_div]
        have h1 : ρ / (4 * s) < (‖z‖ / s) / 2 := by
          have : ρ / (4 * s) = (ρ / 2) / (2 * s) := by ring
          have : (‖z‖ / s) / 2 = ‖z‖ / (2 * s) := by ring
          rw [‹ρ / (4 * s) = _›, ‹(‖z‖ / s) / 2 = _›]
          exact div_lt_div_of_pos_right hgt (by positivity)
        linarith
      unfold psiDil psi
      have h1 : (1 + ‖s⁻¹ • z‖ / 2) ^ (-(n + 1 : ℝ)) ≤ (ρ / (4 * s)) ^ (-(n + 1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) harg (by linarith)
      calc (s ^ n)⁻¹ * (1 + ‖s⁻¹ • z‖ / 2) ^ (-(n + 1 : ℝ))
          ≤ (s ^ n)⁻¹ * (ρ / (4 * s)) ^ (-(n + 1 : ℝ)) := by gcongr
        _ = (4 / ρ) ^ (n + 1) * s := by
            rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div,
              mul_pow, pow_succ s n]
            have hsn : s ^ n ≠ 0 := (pow_pos hs_pos n).ne'
            calc (s ^ n)⁻¹ * (4 ^ (n + 1) * (s ^ n * s) / ρ ^ (n + 1))
                = (4 ^ (n + 1) / ρ ^ (n + 1)) * ((s ^ n)⁻¹ * s ^ n) * s := by ring
              _ = (4 / ρ) ^ (n + 1) * s := by rw [inv_mul_cancel₀ hsn, mul_one, ← div_pow]
    have hmeas_ρ : MeasurableSet {z : E n | ρ / 2 < ‖z‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hle_T : ∀ z : E n, Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z ≤
        ((4 / ρ) ^ (n + 1) * s) * ‖f (x - z)‖ +
          ‖f x‖ * Set.indicator {z : E n | ρ / 2 < ‖z‖} (psiDil s) z := by
      intro z
      by_cases hz : z ∈ (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ
      · rw [Set.indicator_of_mem hz]
        have hzρ : ρ / 2 < ‖z‖ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
          linarith
        rw [Set.indicator_of_mem (show z ∈ {z : E n | ρ / 2 < ‖z‖} from hzρ)]
        calc ‖f (x - z) - f x‖ * psiDil s z
            ≤ (‖f (x - z)‖ + ‖f x‖) * psiDil s z :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) (psiDil_nonneg hs_pos z)
          _ = ‖f (x - z)‖ * psiDil s z + ‖f x‖ * psiDil s z := add_mul _ _ _
          _ ≤ ‖f (x - z)‖ * ((4 / ρ) ^ (n + 1) * s) + ‖f x‖ * psiDil s z := by
              gcongr; exact hpsi_T z hz
          _ = ((4 / ρ) ^ (n + 1) * s) * ‖f (x - z)‖ + ‖f x‖ * psiDil s z := by ring
      · rw [Set.indicator_of_notMem hz]
        exact add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => psiDil_nonneg hs_pos _) z))
    have hint_rhs : Integrable (fun z : E n =>
        ((4 / ρ) ^ (n + 1) * s) * ‖f (x - z)‖ +
          ‖f x‖ * Set.indicator {z : E n | ρ / 2 < ‖z‖} (psiDil s) z) :=
      ((hf.norm.comp_sub_left x).const_mul _).add
        (((psiDil_integrable hs_pos).indicator hmeas_ρ).const_mul _)
    calc ∫ z, Set.indicator (Metric.closedBall (0 : E n) ((2 : ℝ) ^ N * s))ᶜ g z
        ≤ ∫ z, (((4 / ρ) ^ (n + 1) * s) * ‖f (x - z)‖ +
            ‖f x‖ * Set.indicator {z : E n | ρ / 2 < ‖z‖} (psiDil s) z) :=
          integral_mono hint_T hint_rhs hle_T
      _ = ((4 / ρ) ^ (n + 1) * s) * (∫ z, ‖f (x - z)‖) +
            ‖f x‖ * ∫ z, Set.indicator {z : E n | ρ / 2 < ‖z‖} (psiDil s) z := by
          rw [integral_add ((hf.norm.comp_sub_left x).const_mul _)
            (((psiDil_integrable hs_pos).indicator hmeas_ρ).const_mul _),
            integral_const_mul, integral_const_mul]
      _ = Cf * s + ‖f x‖ * ∫ w, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w := by
          rw [integral_sub_left_eq_self (fun y => ‖f y‖) volume x]
          unfold psiDil
          rw [dilated_tail_integral hs_pos psi]
          have hdiv : ρ / 2 / s = ρ / (2 * s) := by ring
          simp_rw [hdiv]
          dsimp only [Cf]; ring
  -- Combine all three bounds
  have hCf_term : Cf * s < ε / 3 := by
    have h1 : Cf * s ≤ (Cf + 1) * s := by nlinarith
    have h2 : (Cf + 1) * s < (Cf + 1) * (ε / (3 * (Cf + 1))) := by gcongr
    have h3 : (Cf + 1) * (ε / (3 * (Cf + 1))) = ε / 3 := by
      have : Cf + 1 ≠ 0 := by positivity
      field_simp [this]
    linarith
  have hpsi_term : ‖f x‖ * ∫ w : E n, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w < ε / 3 := by
    have hdist1 : dist s 0 < δ1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt_δ1
    have hlt := hδ1 hs_pos hdist1
    have hnn : 0 ≤ ∫ w : E n, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w :=
      integral_nonneg fun w => Set.indicator_nonneg (fun _ _ => psi_nonneg _) w
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    have h1 : ‖f x‖ * ∫ w, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w ≤
        (‖f x‖ + 1) * ∫ w, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w := by nlinarith
    have h2 : (‖f x‖ + 1) * ∫ w, Set.indicator {w : E n | ρ / (2 * s) < ‖w‖} psi w <
        (‖f x‖ + 1) * (ε / (3 * (‖f x‖ + 1))) := by gcongr
    have h3 : (‖f x‖ + 1) * (ε / (3 * (‖f x‖ + 1))) = ε / 3 := by
      have : ‖f x‖ + 1 ≠ 0 := by positivity
      field_simp [this]
    linarith
  have hη_term : η + η * (2 : ℝ) ^ (2 * n + 2) = ε / 3 := by
    dsimp only [η, A]
    have : 1 + (2 : ℝ) ^ (2 * n + 2) ≠ 0 := by positivity
    field_simp [this]
  have hg_nn : 0 ≤ ∫ z, g z := integral_nonneg fun z => mul_nonneg (norm_nonneg _) (psiDil_nonneg hs_pos z)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hg_nn]
  rw [hsplit_int]
  linarith

/-! ### Section 5: Pointwise a.e. convergence and `hardyNorm φ (moll ε f - f) → 0` -/

lemma ae_tendsto_radialMaximal_moll_sub {n : ℕ} (φ : SchwartzMap (E n) ℂ)
    (hφ : ∫ x : E n, φ x = 1) {f : E n → ℂ} (hf : Integrable f) :
    ∀ᵐ x : E n ∂volume,
      Tendsto (fun ε : ℝ => radialMaximal φ (fun y => moll ε f y - f y) x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hae := (Besicovitch.vitaliFamily (volume : Measure (E n))).ae_tendsto_average_norm_sub
    hf.locallyIntegrable
  filter_upwards [hae] with x hx
  have hx_rad : Tendsto (fun r : ℝ => ⨍ y in Metric.closedBall x r, ‖f y - f x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hx.comp (Besicovitch.tendsto_filterAt volume x)
  have hpsi := tendsto_psiDil_of_lebesgue_point hf hx_rad
  obtain ⟨K, hK0, hK_conv, hK_dil⟩ := convKernel_bound φ
  obtain ⟨M, hM0, hM⟩ := convKernel_sub_dilate_bound φ
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
    rcases eq_or_ne η ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη.ne' htop),
        (ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := η)])).trans
          (ENNReal.ofReal_toReal_le)⟩
  have hpsi' := Metric.tendsto_nhdsWithin_nhds.mp hpsi (r / (2 * (K + 1))) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := hpsi'
  set δ0 : ℝ := min (δ / 2) (r * (δ / 2) ^ (n + 1) / (2 * ((M + 1) * (∫ y : E n, ‖f y‖) + 1)))
  have hδ0_pos : 0 < δ0 := by
    have hnn : 0 ≤ ∫ y : E n, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
    positivity
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ0_pos) fun ε hε => ?_
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < δ0 := hε.2
  have hε_lt_half : ε < δ / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  refine le_trans ?_ hr_le
  unfold radialMaximal
  refine iSup_le fun t => ?_
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have hsub_int : ∫ y : E n, (moll ε f (x - y) - f (x - y)) * dilate t.1 φ y =
      (∫ y : E n, moll ε f (x - y) * dilate t.1 φ y) - ∫ y : E n, f (x - y) * dilate t.1 φ y := by
    simp_rw [sub_mul]
    exact integral_sub (conv_integrable_y φ (moll_integrable hε_pos hf) t.2 x)
      (conv_integrable_y φ hf t.2 x)
  rw [hsub_int, moll_conv_eq_kernel φ hf hε_pos t.2 x]
  rcases le_total t.1 (δ / 2) with ht_le | ht_ge
  · -- Small scale: `t ≤ δ / 2`, `ε < δ / 2`
    have hmax_lt : max t.1 ε < δ := by
      have : max t.1 ε ≤ δ / 2 := max_le ht_le hε_lt_half.le
      linarith
    have hmax_pos : 0 < max t.1 ε := lt_of_lt_of_le t.2 (le_max_left _ _)
    have h1 : (∫ z : E n, f (x - z) * convKernel φ t.1 ε z) - f x =
        ∫ z : E n, (f (x - z) - f x) * convKernel φ t.1 ε z := by
      have hfx : f x = ∫ z : E n, f x * convKernel φ t.1 ε z := by
        rw [integral_const_mul, convKernel_integral φ t.2 hε_pos, hφ, mul_one]
      have hint_K : Integrable (convKernel φ t.1 ε) := by
        refine ((psiDil_integrable hmax_pos).const_mul K).mono' ?_ ?_
        · have hcont : Continuous (convKernel φ t.1 ε) := by
            unfold convKernel
            obtain ⟨C, hC0, hC⟩ := schwartz_bound_zero φ
            refine continuous_of_dominated (bound := fun u => ((t.1 ^ n)⁻¹ * C) * Gdil ε u)
              ?_ ?_ ((Gdil_integrable hε_pos).const_mul _) ?_
            · intro z
              exact (((dilate_continuous φ t.1).comp (continuous_const.sub continuous_id)).mul
                (Complex.continuous_ofReal.comp Gdil_continuous)).aestronglyMeasurable
            · intro z
              filter_upwards with u
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε_pos u)]
              have hd : ‖dilate t.1 φ (z - u)‖ ≤ (t.1 ^ n)⁻¹ * C := by
                simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos t.2 n))]
                exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (pow_nonneg t.2.le n))
              exact mul_le_mul_of_nonneg_right hd (Gdil_nonneg hε_pos u)
            · filter_upwards with u
              exact ((dilate_continuous φ t.1).comp (continuous_id.sub continuous_const)).mul continuous_const
          exact hcont.aestronglyMeasurable
        · filter_upwards with z
          exact hK_conv t.2 hε_pos z
      have hint_fK : Integrable (fun z : E n => f (x - z) * convKernel φ t.1 ε z) := by
        have hbd : ∀ z : E n, ‖convKernel φ t.1 ε z‖ ≤ K * (max t.1 ε ^ n)⁻¹ :=
          fun z => (hK_conv t.2 hε_pos z).trans (mul_le_mul_of_nonneg_left (psiDil_le_inv_pow hmax_pos z) hK0)
        refine ((hf.norm.comp_sub_left x).mul_const (K * (max t.1 ε ^ n)⁻¹)).mono'
          ((hf.aestronglyMeasurable.comp_measurePreserving
            (Measure.measurePreserving_sub_left volume x)).mul hint_K.aestronglyMeasurable) ?_
        filter_upwards with z
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbd z) (norm_nonneg _)
      conv_lhs => rhs; rw [hfx]
      rw [← integral_sub hint_fK (hint_K.const_mul (f x))]
      congr 1; ext z; ring
    have h2 : (∫ z : E n, f (x - z) * dilate t.1 φ z) - f x =
        ∫ z : E n, (f (x - z) - f x) * dilate t.1 φ z := by
      have hfx : f x = ∫ z : E n, f x * dilate t.1 φ z := by
        rw [integral_const_mul, dilate_integral φ t.2, hφ, mul_one]
      conv_lhs => rhs; rw [hfx]
      rw [← integral_sub (conv_integrable_y φ hf t.2 x) ((dilate_integrable φ t.2).const_mul (f x))]
      congr 1; ext z; ring
    have htri : ‖(∫ z : E n, f (x - z) * convKernel φ t.1 ε z) - ∫ z : E n, f (x - z) * dilate t.1 φ z‖ ≤
        ‖∫ z : E n, (f (x - z) - f x) * convKernel φ t.1 ε z‖ +
        ‖∫ z : E n, (f (x - z) - f x) * dilate t.1 φ z‖ := by
      rw [← h1, ← h2]
      calc ‖(∫ z, f (x - z) * convKernel φ t.1 ε z) - ∫ z, f (x - z) * dilate t.1 φ z‖
          = ‖((∫ z, f (x - z) * convKernel φ t.1 ε z) - f x) -
              ((∫ z, f (x - z) * dilate t.1 φ z) - f x)‖ := by ring_nf
        _ ≤ ‖(∫ z, f (x - z) * convKernel φ t.1 ε z) - f x‖ +
            ‖(∫ z, f (x - z) * dilate t.1 φ z) - f x‖ := norm_sub_le _ _
    have hbd_psi : ∀ s : ℝ, 0 < s → s < δ →
        K * ∫ z : E n, ‖f (x - z) - f x‖ * psiDil s z ≤ r / 2 := by
      intro s hs hsd
      have hlt := hδ hs (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsd)
      have hnn : 0 ≤ ∫ z : E n, ‖f (x - z) - f x‖ * psiDil s z :=
        integral_nonneg fun z => mul_nonneg (norm_nonneg _) (psiDil_nonneg hs z)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
      calc K * ∫ z, ‖f (x - z) - f x‖ * psiDil s z
          ≤ (K + 1) * ∫ z, ‖f (x - z) - f x‖ * psiDil s z := by nlinarith
        _ ≤ (K + 1) * (r / (2 * (K + 1))) := by gcongr
        _ = r / 2 := by
            have hK1 : K + 1 ≠ 0 := by positivity
            field_simp [hK1]
    have hint_psi : ∀ s : ℝ, 0 < s → Integrable (fun z : E n => ‖f (x - z) - f x‖ * psiDil s z) := by
      intro s hs
      have hdom : Integrable (fun z : E n => ‖f (x - z)‖ * (s ^ n)⁻¹ + ‖f x‖ * psiDil s z) :=
        ((hf.norm.comp_sub_left x).mul_const _).add ((psiDil_integrable hs).const_mul _)
      refine hdom.mono' ((((hf.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).sub aestronglyMeasurable_const).norm).mul
        psiDil_continuous.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (psiDil_nonneg hs z))]
      calc ‖f (x - z) - f x‖ * psiDil s z
          ≤ (‖f (x - z)‖ + ‖f x‖) * psiDil s z :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (psiDil_nonneg hs z)
        _ = ‖f (x - z)‖ * psiDil s z + ‖f x‖ * psiDil s z := add_mul _ _ _
        _ ≤ ‖f (x - z)‖ * (s ^ n)⁻¹ + ‖f x‖ * psiDil s z := by
            gcongr; exact psiDil_le_inv_pow hs z
    have hb1 : ‖∫ z : E n, (f (x - z) - f x) * convKernel φ t.1 ε z‖ ≤ r / 2 := by
      have hdom : Integrable (fun z : E n => K * (‖f (x - z) - f x‖ * psiDil (max t.1 ε) z)) :=
        (hint_psi _ hmax_pos).const_mul K
      have hint_lhs : Integrable (fun z : E n => ‖(f (x - z) - f x) * convKernel φ t.1 ε z‖) := by
        have hcont_K : Continuous (convKernel φ t.1 ε) := by
          unfold convKernel
          obtain ⟨C, hC0, hC⟩ := schwartz_bound_zero φ
          refine continuous_of_dominated (bound := fun u => ((t.1 ^ n)⁻¹ * C) * Gdil ε u)
            ?_ ?_ ((Gdil_integrable hε_pos).const_mul _) ?_
          · intro z
            exact (((dilate_continuous φ t.1).comp (continuous_const.sub continuous_id)).mul
              (Complex.continuous_ofReal.comp Gdil_continuous)).aestronglyMeasurable
          · intro z
            filter_upwards with u
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε_pos u)]
            have hd : ‖dilate t.1 φ (z - u)‖ ≤ (t.1 ^ n)⁻¹ * C := by
              simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos t.2 n))]
              exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (pow_nonneg t.2.le n))
            exact mul_le_mul_of_nonneg_right hd (Gdil_nonneg hε_pos u)
          · filter_upwards with u
            exact ((dilate_continuous φ t.1).comp (continuous_id.sub continuous_const)).mul continuous_const
        refine hdom.mono' ((((hf.aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)).sub aestronglyMeasurable_const).mul
          hcont_K.aestronglyMeasurable).norm) ?_
        filter_upwards with z
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
        calc ‖f (x - z) - f x‖ * ‖convKernel φ t.1 ε z‖
            ≤ ‖f (x - z) - f x‖ * (K * psiDil (max t.1 ε) z) :=
              mul_le_mul_of_nonneg_left (hK_conv t.2 hε_pos z) (norm_nonneg _)
          _ = K * (‖f (x - z) - f x‖ * psiDil (max t.1 ε) z) := by ring
      calc ‖∫ z, (f (x - z) - f x) * convKernel φ t.1 ε z‖
          ≤ ∫ z, ‖(f (x - z) - f x) * convKernel φ t.1 ε z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, K * (‖f (x - z) - f x‖ * psiDil (max t.1 ε) z) := by
            refine integral_mono hint_lhs hdom fun z => ?_
            rw [norm_mul]
            calc ‖f (x - z) - f x‖ * ‖convKernel φ t.1 ε z‖
                ≤ ‖f (x - z) - f x‖ * (K * psiDil (max t.1 ε) z) :=
                  mul_le_mul_of_nonneg_left (hK_conv t.2 hε_pos z) (norm_nonneg _)
              _ = K * (‖f (x - z) - f x‖ * psiDil (max t.1 ε) z) := by ring
        _ = K * ∫ z, ‖f (x - z) - f x‖ * psiDil (max t.1 ε) z := integral_const_mul _ _
        _ ≤ r / 2 := hbd_psi _ hmax_pos hmax_lt
    have hb2 : ‖∫ z : E n, (f (x - z) - f x) * dilate t.1 φ z‖ ≤ r / 2 := by
      have hdom : Integrable (fun z : E n => K * (‖f (x - z) - f x‖ * psiDil t.1 z)) :=
        (hint_psi _ t.2).const_mul K
      have hint_lhs : Integrable (fun z : E n => ‖(f (x - z) - f x) * dilate t.1 φ z‖) := by
        refine hdom.mono' ((((hf.aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)).sub aestronglyMeasurable_const).mul
          (dilate_continuous φ t.1).aestronglyMeasurable).norm) ?_
        filter_upwards with z
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
        calc ‖f (x - z) - f x‖ * ‖dilate t.1 φ z‖
            ≤ ‖f (x - z) - f x‖ * (K * psiDil t.1 z) :=
              mul_le_mul_of_nonneg_left (hK_dil t.2 z) (norm_nonneg _)
          _ = K * (‖f (x - z) - f x‖ * psiDil t.1 z) := by ring
      calc ‖∫ z, (f (x - z) - f x) * dilate t.1 φ z‖
          ≤ ∫ z, ‖(f (x - z) - f x) * dilate t.1 φ z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, K * (‖f (x - z) - f x‖ * psiDil t.1 z) := by
            refine integral_mono hint_lhs hdom fun z => ?_
            rw [norm_mul]
            calc ‖f (x - z) - f x‖ * ‖dilate t.1 φ z‖
                ≤ ‖f (x - z) - f x‖ * (K * psiDil t.1 z) :=
                  mul_le_mul_of_nonneg_left (hK_dil t.2 z) (norm_nonneg _)
              _ = K * (‖f (x - z) - f x‖ * psiDil t.1 z) := by ring
        _ = K * ∫ z, ‖f (x - z) - f x‖ * psiDil t.1 z := integral_const_mul _ _
        _ ≤ r / 2 := hbd_psi t.1 t.2 (by linarith)
    calc ‖(∫ z, f (x - z) * convKernel φ t.1 ε z) - ∫ z, f (x - z) * dilate t.1 φ z‖
        ≤ r / 2 + r / 2 := htri.trans (add_le_add hb1 hb2)
      _ = r := add_halves r
  · -- Large scale: `t ≥ δ / 2`
    have hint_fK : Integrable (fun z : E n => f (x - z) * convKernel φ t.1 ε z) := by
      have hmax_pos : 0 < max t.1 ε := lt_of_lt_of_le t.2 (le_max_left _ _)
      have hbd : ∀ z : E n, ‖convKernel φ t.1 ε z‖ ≤ K * (max t.1 ε ^ n)⁻¹ :=
        fun z => (hK_conv t.2 hε_pos z).trans (mul_le_mul_of_nonneg_left (psiDil_le_inv_pow hmax_pos z) hK0)
      have hcont_K : Continuous (convKernel φ t.1 ε) := by
        unfold convKernel
        obtain ⟨C, hC0, hC⟩ := schwartz_bound_zero φ
        refine continuous_of_dominated (bound := fun u => ((t.1 ^ n)⁻¹ * C) * Gdil ε u)
          ?_ ?_ ((Gdil_integrable hε_pos).const_mul _) ?_
        · intro z
          exact (((dilate_continuous φ t.1).comp (continuous_const.sub continuous_id)).mul
            (Complex.continuous_ofReal.comp Gdil_continuous)).aestronglyMeasurable
        · intro z
          filter_upwards with u
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε_pos u)]
          have hd : ‖dilate t.1 φ (z - u)‖ ≤ (t.1 ^ n)⁻¹ * C := by
            simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos t.2 n))]
            exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (pow_nonneg t.2.le n))
          exact mul_le_mul_of_nonneg_right hd (Gdil_nonneg hε_pos u)
        · filter_upwards with u
          exact ((dilate_continuous φ t.1).comp (continuous_id.sub continuous_const)).mul continuous_const
      refine ((hf.norm.comp_sub_left x).mul_const (K * (max t.1 ε ^ n)⁻¹)).mono'
        ((hf.aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)).mul hcont_K.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbd z) (norm_nonneg _)
    have hdiff_eq : (∫ z : E n, f (x - z) * convKernel φ t.1 ε z) -
          ∫ z : E n, f (x - z) * dilate t.1 φ z =
        ∫ z : E n, f (x - z) * (convKernel φ t.1 ε z - dilate t.1 φ z) := by
      rw [← integral_sub hint_fK (conv_integrable_y φ hf t.2 x)]
      congr 1; ext z; ring
    change ‖(∫ z : E n, f (x - z) * convKernel φ t.1 ε z) - ∫ z : E n, f (x - z) * dilate t.1 φ z‖ ≤ r
    rw [hdiff_eq]
    have hpow_ge : (δ / 2) ^ (n + 1) ≤ t.1 ^ (n + 1) := pow_le_pow_left₀ (by positivity) ht_ge _
    have hbd_diff : ∀ z : E n, ‖convKernel φ t.1 ε z - dilate t.1 φ z‖ ≤ M * ε / (δ / 2) ^ (n + 1) := by
      intro z
      exact (hM t.2 hε_pos z).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge)
    have hint_diff : Integrable (fun z : E n => ‖f (x - z) * (convKernel φ t.1 ε z - dilate t.1 φ z)‖) :=
      (hint_fK.sub (conv_integrable_y φ hf t.2 x)).norm.congr
        (ae_of_all _ fun z => by dsimp only [Pi.sub_apply]; congr 1; ring)
    have hIf_nn : 0 ≤ ∫ y : E n, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
    have hε_bound : ε ≤ r * (δ / 2) ^ (n + 1) / (2 * ((M + 1) * (∫ y : E n, ‖f y‖) + 1)) :=
      le_trans hε_lt.le (min_le_right _ _)
    calc ‖∫ z, f (x - z) * (convKernel φ t.1 ε z - dilate t.1 φ z)‖
        ≤ ∫ z, ‖f (x - z) * (convKernel φ t.1 ε z - dilate t.1 φ z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖f (x - z)‖ * (M * ε / (δ / 2) ^ (n + 1)) := by
          refine integral_mono hint_diff ((hf.norm.comp_sub_left x).mul_const _) fun z => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbd_diff z) (norm_nonneg _)
      _ = (∫ y : E n, ‖f y‖) * (M * ε / (δ / 2) ^ (n + 1)) := by
          rw [integral_mul_const, integral_sub_left_eq_self (fun y => ‖f y‖) volume x]
      _ ≤ ((M + 1) * (∫ y : E n, ‖f y‖) + 1) * (ε / (δ / 2) ^ (n + 1)) := by
          have h1 : (∫ y : E n, ‖f y‖) * M ≤ (M + 1) * (∫ y : E n, ‖f y‖) + 1 := by nlinarith
          have : (∫ y : E n, ‖f y‖) * (M * ε / (δ / 2) ^ (n + 1)) =
              ((∫ y : E n, ‖f y‖) * M) * (ε / (δ / 2) ^ (n + 1)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ((M + 1) * (∫ y : E n, ‖f y‖) + 1) *
            ((r * (δ / 2) ^ (n + 1) / (2 * ((M + 1) * (∫ y : E n, ‖f y‖) + 1))) / (δ / 2) ^ (n + 1)) := by
          gcongr
      _ = r / 2 := by
          have hd : (δ / 2) ^ (n + 1) ≠ 0 := by positivity
          have hm : (M + 1) * (∫ y : E n, ‖f y‖) + 1 ≠ 0 := by positivity
          field_simp [hd, hm]
      _ ≤ r := by linarith

lemma ae_tendsto_moll_ennreal {n : ℕ} {g : E n → ENNReal} (hg_m : Measurable g)
    (hg_fin : ∫⁻ x : E n, g x < ⊤) :
    ∀ᵐ x : E n ∂volume,
      Tendsto (fun ε : ℝ => ∫⁻ u : E n, g (x - u) * ENNReal.ofReal (Gdil ε u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by
  set gr : E n → ℝ := fun x => (g x).toReal
  have hgr_nn : ∀ x, 0 ≤ gr x := fun x => ENNReal.toReal_nonneg
  have hgr_int : Integrable gr := integrable_toReal_of_lintegral_ne_top hg_m.aemeasurable hg_fin.ne
  have hg_lt_top : ∀ᵐ x : E n ∂volume, g x < ⊤ := ae_lt_top hg_m hg_fin.ne
  have hgc_int : Integrable (fun x : E n => (gr x : ℂ)) := hgr_int.ofReal
  have hae_leb := (Besicovitch.vitaliFamily (volume : Measure (E n))).ae_tendsto_average_norm_sub
    hgc_int.locallyIntegrable
  obtain ⟨CG1, hCG1_nn, hCG1⟩ := G_decay (n := n) (n + 1)
  have hGdil_le : ∀ {ε : ℝ}, 0 < ε → ∀ u : E n, Gdil ε u ≤ CG1 * psiDil ε u := by
    intro ε hε u
    unfold Gdil psiDil psi
    have hpos : (0 : ℝ) < 1 + ‖ε⁻¹ • u‖ := by positivity
    have h1 : G (ε⁻¹ • u) ≤ CG1 * (1 + ‖ε⁻¹ • u‖) ^ (-(n + 1 : ℝ)) := by
      rw [show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hpos _)).mpr (by rw [mul_comm]; exact hCG1 _)
    have h2 : (1 + ‖ε⁻¹ • u‖) ^ (-(n + 1 : ℝ)) ≤ (1 + ‖ε⁻¹ • u‖ / 2) ^ (-(n + 1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_nonneg (ε⁻¹ • u)]) (by linarith)
    calc (ε ^ n)⁻¹ * G (ε⁻¹ • u)
        ≤ (ε ^ n)⁻¹ * (CG1 * (1 + ‖ε⁻¹ • u‖ / 2) ^ (-(n + 1 : ℝ))) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 hCG1_nn)
      _ = CG1 * ((ε ^ n)⁻¹ * (1 + ‖ε⁻¹ • u‖ / 2) ^ (-(n + 1 : ℝ))) := by ring
  filter_upwards [hg_lt_top, hae_leb] with x hx_fin hx_leb
  have hx_rad : Tendsto (fun r : ℝ => ⨍ y in Metric.closedBall x r, ‖(gr y : ℂ) - (gr x : ℂ)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hx_leb.comp (Besicovitch.tendsto_filterAt volume x)
  have hpsi := tendsto_psiDil_of_lebesgue_point hgc_int hx_rad
  have hconv_r : Tendsto (fun ε : ℝ => ∫ u : E n, gr (x - u) * Gdil ε u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gr x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun ε : ℝ => CG1 * ∫ u : E n, ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * psiDil ε u)
      ?_ (by simpa using hpsi.const_mul CG1)
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_
    have hsub : (∫ u : E n, gr (x - u) * Gdil ε u) - gr x =
        ∫ u : E n, (gr (x - u) - gr x) * Gdil ε u := by
      have h1 : gr x = ∫ u : E n, gr x * Gdil ε u := by
        rw [integral_const_mul, Gdil_integral hε, mul_one]
      have hint1 : Integrable (fun u : E n => gr (x - u) * Gdil ε u) := by
        obtain ⟨CG0, hCG0_nn, hCG0⟩ := G_decay (n := n) 0
        refine ((hgr_int.norm.comp_sub_left x).mul_const ((ε ^ n)⁻¹ * CG0)).mono'
          ((hgr_int.aestronglyMeasurable.comp_measurePreserving
            (Measure.measurePreserving_sub_left volume x)).mul Gdil_continuous.aestronglyMeasurable) ?_
        filter_upwards with u
        rw [norm_mul, Real.norm_of_nonneg (Gdil_nonneg hε u)]
        have hG0 : Gdil ε u ≤ (ε ^ n)⁻¹ * CG0 := by
          unfold Gdil
          have := hCG0 (ε⁻¹ • u); simp only [pow_zero, one_mul] at this
          exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (pow_nonneg hε.le n))
        exact mul_le_mul_of_nonneg_left hG0 (norm_nonneg _)
      conv_lhs => rhs; rw [h1]
      rw [← integral_sub hint1 ((Gdil_integrable hε).const_mul (gr x))]
      congr 1; ext u; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ((∫ u : E n, gr (x - u) * Gdil ε u) - gr x)), hsub]
    have hint_psi : Integrable (fun u : E n => ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * psiDil ε u) := by
      have hdom : Integrable (fun u : E n => ‖(gr (x - u) : ℂ)‖ * (ε ^ n)⁻¹ + ‖(gr x : ℂ)‖ * psiDil ε u) :=
        ((hgc_int.norm.comp_sub_left x).mul_const _).add ((psiDil_integrable hε).const_mul _)
      refine hdom.mono' ((((hgc_int.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).sub aestronglyMeasurable_const).norm).mul
        psiDil_continuous.aestronglyMeasurable) ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (psiDil_nonneg hε u))]
      calc ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * psiDil ε u
          ≤ (‖(gr (x - u) : ℂ)‖ + ‖(gr x : ℂ)‖) * psiDil ε u :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (psiDil_nonneg hε u)
        _ = ‖(gr (x - u) : ℂ)‖ * psiDil ε u + ‖(gr x : ℂ)‖ * psiDil ε u := add_mul _ _ _
        _ ≤ ‖(gr (x - u) : ℂ)‖ * (ε ^ n)⁻¹ + ‖(gr x : ℂ)‖ * psiDil ε u := by
            gcongr; exact psiDil_le_inv_pow hε u
    have hint_lhs : Integrable (fun u : E n => ‖(gr (x - u) - gr x) * Gdil ε u‖) := by
      refine (hint_psi.const_mul CG1).mono' ?_ ?_
      · exact (((hgr_int.aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)).sub aestronglyMeasurable_const).mul
          Gdil_continuous.aestronglyMeasurable).norm
      · filter_upwards with u
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Real.norm_of_nonneg (Gdil_nonneg hε u)]
        have hc_eq : ‖gr (x - u) - gr x‖ = ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real]
        rw [hc_eq]
        calc ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * Gdil ε u
            ≤ ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * (CG1 * psiDil ε u) :=
              mul_le_mul_of_nonneg_left (hGdil_le hε u) (norm_nonneg _)
          _ = CG1 * (‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * psiDil ε u) := by ring
    calc ‖∫ u, (gr (x - u) - gr x) * Gdil ε u‖
        ≤ ∫ u, ‖(gr (x - u) - gr x) * Gdil ε u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, CG1 * (‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * psiDil ε u) := by
          refine integral_mono hint_lhs (hint_psi.const_mul CG1) fun u => ?_
          rw [norm_mul, Real.norm_of_nonneg (Gdil_nonneg hε u)]
          have hc_eq : ‖gr (x - u) - gr x‖ = ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ := by
            rw [← Complex.ofReal_sub, Complex.norm_real]
          rw [hc_eq]
          calc ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * Gdil ε u
              ≤ ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * (CG1 * psiDil ε u) :=
                mul_le_mul_of_nonneg_left (hGdil_le hε u) (norm_nonneg _)
            _ = CG1 * (‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * psiDil ε u) := by ring
      _ = CG1 * ∫ u, ‖(gr (x - u) : ℂ) - (gr x : ℂ)‖ * psiDil ε u := integral_const_mul _ _
  have hconv_e : Tendsto (fun ε : ℝ => ENNReal.ofReal (∫ u : E n, gr (x - u) * Gdil ε u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by
    rw [← ENNReal.ofReal_toReal hx_fin.ne]
    exact (ENNReal.continuous_ofReal.tendsto (gr x)).comp hconv_r
  refine hconv_e.congr' ?_
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_
  have hint_prod : Integrable (fun u : E n => gr (x - u) * Gdil ε u) := by
    obtain ⟨CG0, hCG0_nn, hCG0⟩ := G_decay (n := n) 0
    refine ((hgr_int.norm.comp_sub_left x).mul_const ((ε ^ n)⁻¹ * CG0)).mono'
      ((hgr_int.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).mul Gdil_continuous.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul, Real.norm_of_nonneg (Gdil_nonneg hε u)]
    have hG0 : Gdil ε u ≤ (ε ^ n)⁻¹ * CG0 := by
      unfold Gdil
      have := hCG0 (ε⁻¹ • u); simp only [pow_zero, one_mul] at this
      exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (pow_nonneg hε.le n))
    exact mul_le_mul_of_nonneg_left hG0 (norm_nonneg _)
  dsimp only
  rw [ofReal_integral_eq_lintegral_ofReal hint_prod
    (ae_of_all _ fun u => mul_nonneg (hgr_nn _) (Gdil_nonneg hε u))]
  apply lintegral_congr_ae
  have hae_shift : ∀ᵐ u : E n ∂volume, g (x - u) < ⊤ :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hg_lt_top
  filter_upwards [hae_shift] with u hu
  rw [ENNReal.ofReal_mul (hgr_nn _), ENNReal.ofReal_toReal hu.ne]

lemma tendsto_hardyNorm_moll_sub {n : ℕ} (φ : SchwartzMap (E n) ℂ)
    (hφ : ∫ x : E n, φ x = 1) {f : E n → ℂ} (hf : Integrable f)
    (hfH : hardyNorm φ f < ⊤) :
    Tendsto (fun ε : ℝ => hardyNorm φ (fun y => moll ε f y - f y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro εseq hεseq
  have hpos_ev : ∀ᶠ k in atTop, 0 < εseq k := hεseq.eventually self_mem_nhdsWithin
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hpos_ev
  rw [← tendsto_add_atTop_iff_nat k0]
  set e : ℕ → ℝ := fun k => εseq (k + k0)
  have he_pos : ∀ k, 0 < e k := fun k => hk0 (k + k0) (Nat.le_add_left k0 k)
  have he_tend : Tendsto e atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    hεseq.comp (tendsto_add_atTop_nat k0)
  set A : ENNReal := 2 * hardyNorm φ f
  have hA_fin : A < ⊤ := ENNReal.mul_lt_top (by norm_num) hfH
  set u : ℕ → E n → ENNReal := fun k x => radialMaximal φ (fun y => moll (e k) f y - f y) x
  set v : ℕ → E n → ENNReal := fun k x =>
    (∫⁻ z : E n, radialMaximal φ f (x - z) * ENNReal.ofReal (Gdil (e k) z)) + radialMaximal φ f x
  have hu_meas : ∀ k, Measurable (u k) := fun k =>
    radialMaximal_measurable φ ((moll_integrable (he_pos k) hf).sub hf)
  have hv_meas : ∀ k, Measurable (v k) := by
    intro k
    have hm1 : Measurable (fun x : E n =>
        ∫⁻ z : E n, radialMaximal φ f (x - z) * ENNReal.ofReal (Gdil (e k) z)) :=
      Measurable.lintegral_prod_right'
        (((radialMaximal_measurable φ hf).comp (measurable_fst.sub measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp (Gdil_continuous.measurable.comp measurable_snd)))
    exact hm1.add (radialMaximal_measurable φ hf)
  have huv : ∀ k x, u k x ≤ v k x := fun k x =>
    (radialMaximal_sub_le φ (moll_integrable (he_pos k) hf) hf x).trans
      (add_le_add (radialMaximal_moll_le φ hf (he_pos k) x) le_rfl)
  have hv_int : ∀ k, ∫⁻ x : E n, v k x = A := by
    intro k
    dsimp only [v, A]
    have hm1 : Measurable (fun x : E n =>
        ∫⁻ z : E n, radialMaximal φ f (x - z) * ENNReal.ofReal (Gdil (e k) z)) :=
      Measurable.lintegral_prod_right'
        (((radialMaximal_measurable φ hf).comp (measurable_fst.sub measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp (Gdil_continuous.measurable.comp measurable_snd)))
    rw [lintegral_add_left hm1, lintegral_moll_radialMaximal φ hf (he_pos k)]
    change hardyNorm φ f + hardyNorm φ f = 2 * hardyNorm φ f
    rw [two_mul]
  have hu_le_A : ∀ k, ∫⁻ x : E n, u k x ≤ A := fun k =>
    (lintegral_mono (huv k)).trans_eq (hv_int k)
  rcases eq_or_ne A 0 with hA0 | hA_pos
  · have hzero : ∀ k, hardyNorm φ (fun y => moll (e k) f y - f y) = 0 := fun k =>
      le_antisymm ((hu_le_A k).trans_eq hA0) zero_le
    exact tendsto_const_nhds.congr fun k => (hzero k).symm
  · have hae_u : ∀ᵐ x : E n ∂volume, Tendsto (fun k => u k x) atTop (nhds 0) := by
      filter_upwards [ae_tendsto_radialMaximal_moll_sub φ hφ hf] with x hx
      exact hx.comp he_tend
    have hae_v : ∀ᵐ x : E n ∂volume, Tendsto (fun k => v k x) atTop (nhds (2 * radialMaximal φ f x)) := by
      filter_upwards [ae_tendsto_moll_ennreal (radialMaximal_measurable φ hf) hfH] with x hx
      rw [two_mul]
      exact (hx.comp he_tend).add tendsto_const_nhds
    have hae_fin : ∀ᵐ x : E n ∂volume, radialMaximal φ f x < ⊤ :=
      ae_lt_top (radialMaximal_measurable φ hf) hfH.ne
    have hae_diff : ∀ᵐ x : E n ∂volume,
        Tendsto (fun k => v k x - u k x) atTop (nhds (2 * radialMaximal φ f x)) := by
      filter_upwards [hae_u, hae_v, hae_fin] with x hxu hxv hxf
      have h2f : 2 * radialMaximal φ f x ≠ ⊤ :=
        (ENNReal.mul_lt_top (by norm_num) hxf).ne
      simpa only [tsub_zero] using ENNReal.Tendsto.sub hxv hxu (Or.inr ENNReal.zero_ne_top)
    have hfatou : A ≤ liminf (fun k => ∫⁻ x : E n, (v k x - u k x)) atTop := by
      calc A = ∫⁻ x : E n, 2 * radialMaximal φ f x := by
            rw [lintegral_const_mul _ (radialMaximal_measurable φ hf)]; rfl
        _ = ∫⁻ x : E n, liminf (fun k => v k x - u k x) atTop := by
            apply lintegral_congr_ae
            filter_upwards [hae_diff] with x hx
            exact hx.liminf_eq.symm
        _ ≤ liminf (fun k => ∫⁻ x : E n, (v k x - u k x)) atTop :=
            lintegral_liminf_le fun k => (hv_meas k).sub (hu_meas k)
    have hsub_int : ∀ k, ∫⁻ x : E n, (v k x - u k x) = A - ∫⁻ x : E n, u k x := by
      intro k
      have hu_fin : ∫⁻ x : E n, u k x ≠ ⊤ := (lt_of_le_of_lt (hu_le_A k) hA_fin).ne
      rw [lintegral_sub (hu_meas k) hu_fin (ae_of_all _ (huv k)), hv_int k]
    simp_rw [hsub_int] at hfatou
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    have hlt : A - δ < liminf (fun k => A - ∫⁻ x : E n, u k x) atTop := by
      refine lt_of_lt_of_le ?_ hfatou
      exact ENNReal.sub_lt_self hA_fin.ne hA_pos hδ.ne'
    have hev := Filter.eventually_lt_of_lt_liminf hlt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    by_contra hnot
    push Not at hnot
    have hle : A - ∫⁻ x : E n, u k x ≤ A - δ := tsub_le_tsub_left hnot.le A
    exact not_lt.mpr hle h1

/-! ### Section 6: Continuity of translation on `moll ε f` for fixed `ε > 0` -/

lemma radialMaximal_translate_moll_sub_le {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ}
    (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h x : E n,
      radialMaximal φ (fun y => OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y) x ≤
        ENNReal.ofReal (C * ‖h‖) := by
  obtain ⟨L, hL0, hL⟩ := Gdil_lip (n := n) hε
  set If : ℝ := ∫ u : E n, ‖f u‖
  set Iφ : ℝ := ∫ y : E n, ‖φ y‖
  have hIf0 : 0 ≤ If := integral_nonneg fun _ => norm_nonneg _
  have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ => norm_nonneg _
  set C : ℝ := (L / ε ^ (n + 1)) * If * Iφ
  refine ⟨C, by positivity, fun h x => ?_⟩
  have hmoll_diff : ∀ z : E n,
      ‖moll ε f (z - h) - moll ε f z‖ ≤ (L / ε ^ (n + 1)) * If * ‖h‖ := by
    intro z
    rw [moll_eq_swap, moll_eq_swap]
    have hint : ∀ w : E n, Integrable (fun u : E n => f u * (Gdil ε (w - u) : ℂ)) := by
      intro w
      obtain ⟨CG0, hCG0_nn, hCG0⟩ := G_decay (n := n) 0
      refine (hf.norm.mul_const ((ε ^ n)⁻¹ * CG0)).mono'
        (hf.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (Gdil_continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable) ?_
      filter_upwards with u
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Gdil_nonneg hε _)]
      have hG0 : Gdil ε (w - u) ≤ (ε ^ n)⁻¹ * CG0 := by
        unfold Gdil
        have := hCG0 (ε⁻¹ • (w - u)); simp only [pow_zero, one_mul] at this
        exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (pow_nonneg hε.le n))
      exact mul_le_mul_of_nonneg_left hG0 (norm_nonneg _)
    rw [← integral_sub (hint (z - h)) (hint z)]
    have hrew : ∀ u : E n,
        f u * (Gdil ε (z - h - u) : ℂ) - f u * (Gdil ε (z - u) : ℂ) =
          f u * ((Gdil ε (z - h - u) - Gdil ε (z - u) : ℝ) : ℂ) := by
      intro u; push_cast; ring
    simp_rw [hrew]
    have hint_diff : Integrable (fun u : E n => ‖f u * ((Gdil ε (z - h - u) - Gdil ε (z - u) : ℝ) : ℂ)‖) := by
      refine (hf.norm.mul_const ((L / ε ^ (n + 1)) * ‖h‖)).mono' ?_ ?_
      · exact (hf.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            ((Gdil_continuous.comp (continuous_const.sub continuous_id)).sub
              (Gdil_continuous.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable).norm
      · filter_upwards with u
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlip := hL (z - h - u) (z - u)
        have hsub : (z - h - u) - (z - u) = -h := by abel
        rw [hsub, norm_neg] at hlip
        exact mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    calc ‖∫ u, f u * ((Gdil ε (z - h - u) - Gdil ε (z - u) : ℝ) : ℂ)‖
        ≤ ∫ u, ‖f u * ((Gdil ε (z - h - u) - Gdil ε (z - u) : ℝ) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u, ‖f u‖ * ((L / ε ^ (n + 1)) * ‖h‖) := by
          refine integral_mono hint_diff (hf.norm.mul_const _) fun u => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hlip := hL (z - h - u) (z - u)
          have hsub : (z - h - u) - (z - u) = -h := by abel
          rw [hsub, norm_neg] at hlip
          exact mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ = If * ((L / ε ^ (n + 1)) * ‖h‖) := integral_mul_const _ _
      _ = (L / ε ^ (n + 1)) * If * ‖h‖ := by ring
  unfold radialMaximal OMA.S_mo_277088.translate
  refine iSup_le fun t => ?_
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have hint_moll : Integrable (fun y : E n => (moll ε f (x - y - h) - moll ε f (x - y)) * dilate t.1 φ y) := by
    refine (((dilate_integrable φ t.2).norm).const_mul ((L / ε ^ (n + 1)) * If * ‖h‖)).mono' ?_ ?_
    · have hc1 : Continuous (fun y : E n => moll ε f (x - y - h) - moll ε f (x - y)) :=
        ((moll_continuous hε hf).comp ((continuous_const.sub continuous_id).sub continuous_const)).sub
          ((moll_continuous hε hf).comp (continuous_const.sub continuous_id))
      exact (hc1.mul (dilate_continuous φ t.1)).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hmoll_diff (x - y)) (norm_nonneg _)
  calc ‖∫ y, (moll ε f (x - y - h) - moll ε f (x - y)) * dilate t.1 φ y‖
      ≤ ∫ y, ‖(moll ε f (x - y - h) - moll ε f (x - y)) * dilate t.1 φ y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((L / ε ^ (n + 1)) * If * ‖h‖) * ‖dilate t.1 φ y‖ := by
        refine integral_mono hint_moll.norm ((dilate_integrable φ t.2).norm.const_mul _) fun y => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hmoll_diff (x - y)) (norm_nonneg _)
    _ = ((L / ε ^ (n + 1)) * If * ‖h‖) * ∫ y, ‖dilate t.1 φ y‖ := integral_const_mul _ _
    _ = C * ‖h‖ := by rw [dilate_norm_integral φ t.2]; dsimp only [C]; ring

lemma lintegral_tail_lt {n : ℕ} {g : E n → ENNReal} (hg_m : Measurable g)
    (hg_fin : ∫⁻ x : E n, g x < ⊤) {η : ENNReal} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∫⁻ x in (Metric.closedBall (0 : E n) R)ᶜ, g x < η := by
  rcases eq_or_ne (∫⁻ x : E n, g x) 0 with h0 | hpos
  · refine ⟨1, one_pos, ?_⟩
    exact (setLIntegral_le_lintegral _ _).trans_lt (h0.symm ▸ hη)
  · have htend : Tendsto (fun k : ℕ => ∫⁻ x : E n, Set.indicator (Metric.closedBall (0 : E n) (k : ℝ)) g x)
        atTop (nhds (∫⁻ x : E n, g x)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
      · intro k; exact (hg_m.indicator measurableSet_closedBall).aemeasurable
      · refine ae_of_all _ fun x k l hkl => ?_
        dsimp only
        by_cases hx : x ∈ Metric.closedBall (0 : E n) (k : ℝ)
        · have hxl : x ∈ Metric.closedBall (0 : E n) (l : ℝ) :=
            Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hkl) hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxl]
        · rw [Set.indicator_of_notMem hx]; exact zero_le
      · refine ae_of_all _ fun x => ?_
        have hev : ∀ᶠ k : ℕ in atTop,
            Set.indicator (Metric.closedBall (0 : E n) (k : ℝ)) g x = g x := by
          obtain ⟨K, hK⟩ := exists_nat_ge ‖x‖
          refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
          apply Set.indicator_of_mem
          simp only [Metric.mem_closedBall, dist_zero_right]
          exact hK.trans (Nat.cast_le.mpr hk)
        exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
    have hlt : (∫⁻ x : E n, g x) - η < ∫⁻ x : E n, g x :=
      ENNReal.sub_lt_self hg_fin.ne hpos hη.ne'
    obtain ⟨K, hK⟩ := (htend.eventually (Ioi_mem_nhds hlt)).exists
    rw [lintegral_indicator measurableSet_closedBall] at hK
    set R : ℝ := max (K : ℝ) 1
    refine ⟨R, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
    have hle : ∫⁻ x in Metric.closedBall (0 : E n) (K : ℝ), g x ≤
        ∫⁻ x in Metric.closedBall (0 : E n) R, g x :=
      lintegral_mono_set (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hgt : (∫⁻ x : E n, g x) - η < ∫⁻ x in Metric.closedBall (0 : E n) R, g x :=
      lt_of_lt_of_le hK hle
    have hsum := lintegral_add_compl (μ := volume) g (measurableSet_closedBall (x := (0 : E n)) (ε := R))
    by_contra hnot
    push Not at hnot
    have h1 : ∫⁻ x in Metric.closedBall (0 : E n) R, g x ≤ (∫⁻ x : E n, g x) - η := by
      have hfin : ∫⁻ x in (Metric.closedBall (0 : E n) R)ᶜ, g x ≠ ⊤ :=
        (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hg_fin).ne
      have : (∫⁻ x in Metric.closedBall (0 : E n) R, g x) + η ≤ ∫⁻ x : E n, g x := by
        calc (∫⁻ x in Metric.closedBall (0 : E n) R, g x) + η
            ≤ (∫⁻ x in Metric.closedBall (0 : E n) R, g x) +
                ∫⁻ x in (Metric.closedBall (0 : E n) R)ᶜ, g x := add_le_add le_rfl hnot
          _ = ∫⁻ x : E n, g x := hsum
      exact ENNReal.le_sub_of_add_le_right (lt_of_le_of_lt hnot (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hg_fin)).ne this
    exact not_lt.mpr h1 hgt

lemma tendsto_hardyNorm_translate_moll_sub {n : ℕ} (φ : SchwartzMap (E n) ℂ) {f : E n → ℂ}
    (hf : Integrable f) (hfH : hardyNorm φ f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun h : E n => hardyNorm φ (fun y => OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y))
      (nhds 0) (nhds 0) := by
  set H : E n → ENNReal := fun x => ∫⁻ u : E n, radialMaximal φ f (x - u) * ENNReal.ofReal (Gdil ε u)
  have hH_meas : Measurable H :=
    Measurable.lintegral_prod_right'
      (((radialMaximal_measurable φ hf).comp (measurable_fst.sub measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (Gdil_continuous.measurable.comp measurable_snd)))
  have hH_int : ∫⁻ x : E n, H x < ⊤ := by
    rw [lintegral_moll_radialMaximal φ hf hε]; exact hfH
  obtain ⟨C, hC0, hC⟩ := radialMaximal_translate_moll_sub_le φ hf hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3_pos : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨R, hR_pos, hR⟩ := lintegral_tail_lt hH_meas hH_int hη3_pos
  set V : ENNReal := volume (Metric.closedBall (0 : E n) (R + 1))
  have hV_fin : V < ⊤ := measure_closedBall_lt_top
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ENNReal.ofReal (C * δ) * V < η / 3 := by
    have htr : Tendsto (fun t : ℝ => ENNReal.ofReal (C * t) * V) (nhds 0) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (C * t)) (nhds 0) (nhds 0) := by
        have hc : Continuous (fun t : ℝ => ENNReal.ofReal (C * t)) :=
          ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
        simpa only [mul_zero, ENNReal.ofReal_zero] using hc.tendsto 0
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hV_fin.ne)
    have hev := htr.eventually (Iio_mem_nhds hη3_pos)
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min (δ0 / 2) 1, by positivity, min_le_right _ _, hδ0 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0_pos)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E n) hδ_pos) fun h hh => ?_
  show hardyNorm φ (fun y => OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y) ≤ η
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh_le1 : ‖h‖ ≤ 1 := le_trans hh_lt.le hδ.1
  set F : E n → ENNReal := radialMaximal φ (fun y => OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y)
  have hF_dom : ∀ x : E n, F x ≤ H (x - h) + H x := by
    intro x
    have h1 := radialMaximal_sub_le φ ((moll_integrable hε hf).comp_sub_right h) (moll_integrable hε hf) x
    have h2 : radialMaximal φ (fun t => moll ε f (t - h)) x = radialMaximal φ (moll ε f) (x - h) :=
      radialMaximal_translate φ (moll ε f) h x
    exact h1.trans (by rw [h2]; exact add_le_add (radialMaximal_moll_le φ hf hε (x - h)) (radialMaximal_moll_le φ hf hε x))
  have hsplit := (lintegral_add_compl (μ := volume) F (measurableSet_closedBall (x := (0 : E n)) (ε := R + 1))).symm
  change ∫⁻ x : E n, F x ≤ η
  rw [hsplit]
  have hpart1 : ∫⁻ x in Metric.closedBall (0 : E n) (R + 1), F x ≤ η / 3 := by
    calc ∫⁻ x in Metric.closedBall (0 : E n) (R + 1), F x
        ≤ ∫⁻ _ in Metric.closedBall (0 : E n) (R + 1), ENNReal.ofReal (C * ‖h‖) :=
          lintegral_mono fun x => hC h x
      _ = ENNReal.ofReal (C * ‖h‖) * V := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (C * δ) * V := by gcongr
      _ ≤ η / 3 := hδ.2.le
  have hpart2 : ∫⁻ x in (Metric.closedBall (0 : E n) (R + 1))ᶜ, F x ≤ η / 3 + η / 3 := by
    have hsub1 : (Metric.closedBall (0 : E n) (R + 1))ᶜ ⊆ (Metric.closedBall (0 : E n) R)ᶜ :=
      Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (by linarith))
    have hsub2 : (fun x : E n => x - h) ⁻¹' (Metric.closedBall (0 : E n) R)ᶜ ⊇
        (Metric.closedBall (0 : E n) (R + 1))ᶜ := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx ⊢
      have := norm_sub_norm_le x h
      linarith
    have hint_shift : ∫⁻ x in (Metric.closedBall (0 : E n) (R + 1))ᶜ, H (x - h) ≤
        ∫⁻ y in (Metric.closedBall (0 : E n) R)ᶜ, H y := by
      calc ∫⁻ x in (Metric.closedBall (0 : E n) (R + 1))ᶜ, H (x - h)
          ≤ ∫⁻ x in (fun x : E n => x - h) ⁻¹' (Metric.closedBall (0 : E n) R)ᶜ, H (x - h) :=
            lintegral_mono_set hsub2
        _ = ∫⁻ y in (Metric.closedBall (0 : E n) R)ᶜ, H y := by
            have hmpre : MeasurableSet ((fun x : E n => x - h) ⁻¹' (Metric.closedBall (0 : E n) R)ᶜ) :=
              measurableSet_closedBall.compl.preimage (measurable_id.sub measurable_const)
            rw [← lintegral_indicator measurableSet_closedBall.compl, ← lintegral_indicator hmpre]
            have hcomp : ∀ x : E n,
                Set.indicator ((fun x : E n => x - h) ⁻¹' (Metric.closedBall (0 : E n) R)ᶜ)
                  (fun x => H (x - h)) x =
                  Set.indicator (Metric.closedBall (0 : E n) R)ᶜ H (x - h) := by
              intro x; rfl
            simp_rw [hcomp]
            exact lintegral_sub_right_eq_self _ h
    calc ∫⁻ x in (Metric.closedBall (0 : E n) (R + 1))ᶜ, F x
        ≤ ∫⁻ x in (Metric.closedBall (0 : E n) (R + 1))ᶜ, (H (x - h) + H x) :=
          lintegral_mono hF_dom
      _ = (∫⁻ x in (Metric.closedBall (0 : E n) (R + 1))ᶜ, H (x - h)) +
            ∫⁻ x in (Metric.closedBall (0 : E n) (R + 1))ᶜ, H x :=
          lintegral_add_left (hH_meas.comp (measurable_id.sub measurable_const)) _
      _ ≤ (∫⁻ y in (Metric.closedBall (0 : E n) R)ᶜ, H y) +
            ∫⁻ x in (Metric.closedBall (0 : E n) R)ᶜ, H x :=
          add_le_add hint_shift (lintegral_mono_set hsub1)
      _ ≤ η / 3 + η / 3 := add_le_add hR.le hR.le
  calc (∫⁻ x in Metric.closedBall (0 : E n) (R + 1), F x) +
        (∫⁻ x in (Metric.closedBall (0 : E n) (R + 1))ᶜ, F x)
      ≤ η / 3 + (η / 3 + η / 3) := add_le_add hpart1 hpart2
    _ = η := by
        rw [← add_assoc, ← ENNReal.add_div, ← ENNReal.add_div]
        have h3 : η + η + η = 3 * η := by ring
        rw [h3, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-! ### Section 7: Final 3-epsilon argument -/

lemma tendsto_hardyNorm_translate_sub_zero {n : ℕ} (φ : SchwartzMap (E n) ℂ)
    (hφ : ∫ x : E n, φ x = 1) {f : E n → ℂ} (hf : Integrable f)
    (hfH : hardyNorm φ f < ⊤) :
    Tendsto (fun h : E n => hardyNorm φ (fun y => OMA.S_mo_277088.translate h f y - f y))
      (nhds 0) (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3_pos : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  have hmoll := (tendsto_hardyNorm_moll_sub φ hφ hf hfH).eventually (Iio_mem_nhds hη3_pos)
  obtain ⟨ε, hε_pos, hε_bd⟩ : ∃ ε : ℝ, 0 < ε ∧ hardyNorm φ (fun y => moll ε f y - f y) < η / 3 := by
    obtain ⟨ε, hε_mem⟩ := (hmoll.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε_mem.2, hε_mem.1⟩
  have htr := (tendsto_hardyNorm_translate_moll_sub φ hf hfH hε_pos).eventually (Iio_mem_nhds hη3_pos)
  refine Filter.mem_of_superset htr fun h hh => ?_
  show hardyNorm φ (fun y => OMA.S_mo_277088.translate h f y - f y) ≤ η
  have hdecomp : (fun y : E n => OMA.S_mo_277088.translate h f y - f y) =
      (fun y : E n =>
        (OMA.S_mo_277088.translate h (fun z => f z - moll ε f z) y +
          (OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y)) +
          (moll ε f y - f y)) := by
    ext y; unfold OMA.S_mo_277088.translate; ring
  rw [hdecomp]
  have hf_moll : Integrable (fun z : E n => f z - moll ε f z) := hf.sub (moll_integrable hε_pos hf)
  have hmoll_f : Integrable (fun z : E n => moll ε f z - f z) := (moll_integrable hε_pos hf).sub hf
  have htm_m : Integrable (fun y : E n => OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y) :=
    ((moll_integrable hε_pos hf).comp_sub_right h).sub (moll_integrable hε_pos hf)
  have h1 := hardyNorm_add_le φ ((hf_moll.comp_sub_right h).add htm_m) hmoll_f
  have h2 := hardyNorm_add_le φ (hf_moll.comp_sub_right h) htm_m
  have h3 : hardyNorm φ (OMA.S_mo_277088.translate h (fun z => f z - moll ε f z)) =
      hardyNorm φ (fun z => moll ε f z - f z) := by
    rw [hardyNorm_translate]
    have hneg : (fun z : E n => f z - moll ε f z) = -(fun z : E n => moll ε f z - f z) := by
      ext z; simp [neg_sub]
    rw [hneg, hardyNorm_neg]
  calc hardyNorm φ (fun y =>
        (OMA.S_mo_277088.translate h (fun z => f z - moll ε f z) y +
          (OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y)) +
          (moll ε f y - f y))
      ≤ hardyNorm φ (fun y => OMA.S_mo_277088.translate h (fun z => f z - moll ε f z) y +
          (OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y)) +
          hardyNorm φ (fun y => moll ε f y - f y) := h1
    _ ≤ (hardyNorm φ (OMA.S_mo_277088.translate h (fun z => f z - moll ε f z)) +
          hardyNorm φ (fun y => OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y)) +
          hardyNorm φ (fun y => moll ε f y - f y) := add_le_add h2 le_rfl
    _ = hardyNorm φ (fun z => moll ε f z - f z) +
          hardyNorm φ (fun y => OMA.S_mo_277088.translate h (moll ε f) y - moll ε f y) +
          hardyNorm φ (fun y => moll ε f y - f y) := by rw [h3]
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hε_bd.le hh.le) hε_bd.le
    _ = η := by
        rw [← ENNReal.add_div, ← ENNReal.add_div]
        have h3' : η + η + η = 3 * η := by ring
        rw [h3', mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

end OMA.P277088

theorem OMA.solution : type_of% @OMA.S_mo_277088.main := by
  intro n φ hφ f hf hfH x₀
  have hshift : ∀ x : EuclideanSpace ℝ (Fin n),
      OMA.S_mo_277088.hardyNorm φ
        (fun y => OMA.S_mo_277088.translate x f y - OMA.S_mo_277088.translate x₀ f y) =
      OMA.S_mo_277088.hardyNorm φ
        (fun y => OMA.S_mo_277088.translate (x - x₀) f y - f y) := by
    intro x
    have heq : (fun y => OMA.S_mo_277088.translate x f y - OMA.S_mo_277088.translate x₀ f y) =
        OMA.S_mo_277088.translate x₀ (fun y => OMA.S_mo_277088.translate (x - x₀) f y - f y) := by
      ext y
      unfold OMA.S_mo_277088.translate
      congr 2; abel
    rw [heq, OMA.P277088.hardyNorm_translate]
  simp_rw [hshift]
  have hsub : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin n) => x - x₀) (nhds x₀) (nhds 0) := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x - x₀) :=
      continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto x₀
  exact (OMA.P277088.tendsto_hardyNorm_translate_sub_zero φ hφ hf hfH).comp hsub
