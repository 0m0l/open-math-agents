import OMAStatements.S_mo_294394
import Mathlib

-- Problem: mo-294394
-- Upstream: https://mathoverflow.net/questions/294394
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_294394
open OMA.S_mo_294394 MeasureTheory
open scoped FourierTransform

lemma pos_nn (f : SchwartzMap ℝ ℂ) : 0 ≤ position f := by
  unfold position moment
  exact div_nonneg (integral_nonneg fun x => by positivity)
    (integral_nonneg fun x => by positivity)

lemma scale (f g : SchwartzMap ℝ ℂ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ x, g x = c • f (a * x)) : position g = position f / a := by
  have hm (k : ℕ) : moment k g = (c ^ 2 / a ^ k) * (a⁻¹ * moment k f) := by
    unfold moment
    rw [← smul_eq_mul (a⁻¹), ← abs_of_pos (inv_pos.mpr ha),
      ← Measure.integral_comp_mul_left, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hc, abs_mul, abs_of_pos ha, mul_pow]
    field_simp
    rw [mul_pow]
    ring
  unfold position
  rw [hm, hm]
  simp only [pow_zero, pow_one, div_eq_mul_inv, mul_inv_rev]
  field_simp

lemma ft (f g : SchwartzMap ℝ ℂ) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, g x = f (a * x)) (y : ℝ) :
    𝓕 g y = a⁻¹ • 𝓕 f (a⁻¹ * y) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
    Real.fourier_eq]
  nth_rw 1 [← abs_of_pos (inv_pos.mpr ha)]
  rw [← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with x
  rw [h, Real.inner_apply, Real.inner_apply]
  rw [show a * x * (a⁻¹ * y) = x * y by field_simp]

lemma mom_nn (f : SchwartzMap ℝ ℂ) : 0 ≤ momentum f :=
  mul_nonneg (by positivity) (pos_nn _)

lemma energy_le (f : SchwartzMap ℝ ℂ) (hf : f ≠ 0) :
    groundEnergy ≤ position f + momentum f := by
  unfold groundEnergy
  refine csInf_le ?_ ⟨f, hf, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨g, -, rfl⟩
  exact add_nonneg (pos_nn g) (mom_nn g)

lemma dilate (f : SchwartzMap ℝ ℂ) (hf : f ≠ 0) (a : ℝ) (ha : 0 < a) :
    groundEnergy * a ≤ position f + momentum f * a ^ 2 := by
  let e : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ a ha.ne').toContinuousLinearEquiv
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have h (x : ℝ) : g x = f (a * x) := rfl
  have hg : g ≠ 0 := by
    intro hz
    apply hf
    apply DFunLike.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change g y = 0
    rw [hz]
    rfl
  have hs := scale f g ha zero_lt_one (fun x => by rw [one_smul, h])
  have ht := scale (𝓕 f) (𝓕 g) (inv_pos.mpr ha) (inv_pos.mpr ha) (ft f g ha h)
  have he := energy_le g hg
  unfold momentum at *
  rw [hs, ht] at he
  apply (mul_le_mul_of_nonneg_right he ha.le).trans
  exact le_of_eq (by field_simp)

lemma witness : ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), fun hz => ?_⟩
  have h := DFunLike.congr_fun hz 0
  change (b 0 : ℂ) = 0 at h
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at h
  norm_num at h

lemma quadratic {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 < t → d * t ≤ a + b * t ^ 2) : d ^ 2 ≤ 4 * (a * b) := by
  rcases hd.eq_or_lt with he | hp
  · rw [← he, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rcases hb.eq_or_lt with he | hbp
  · have hh := h ((a + 1) / d) (by positivity)
    rw [← he, zero_mul, add_zero, mul_div_cancel₀ _ hp.ne'] at hh
    linarith
  have hh := h (d / (2 * b)) (by positivity)
  field_simp at hh
  nlinarith

end OMA.Aux_mo_294394

open OMA.S_mo_294394 OMA.Aux_mo_294394

theorem OMA.solution : type_of% @OMA.S_mo_294394.main := by
  have hn : 0 ≤ groundEnergy := by
    refine Real.le_sInf ?_ le_rfl
    rintro _ ⟨f, -, rfl⟩
    exact add_nonneg (pos_nn f) (mom_nn f)
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    have h := quadratic (pos_nn f) (mom_nn f) hn (dilate f hf)
    unfold uncertainty
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  · intro l hl
    have hs : Real.sqrt (4 * l / Real.pi) ≤ groundEnergy := by
      obtain ⟨g, hg⟩ := witness
      unfold groundEnergy
      refine le_csInf ⟨_, g, hg, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      apply (Real.sqrt_le_iff).mpr
      refine ⟨add_nonneg (pos_nn f) (mom_nn f), (div_le_iff₀ Real.pi_pos).mpr ?_⟩
      have hh : l ≤ uncertainty f := hl ⟨f, hf, rfl⟩
      unfold uncertainty at hh
      nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (position f - momentum f))]
    have h := (Real.sqrt_le_iff.mp hs).2
    have hh := (div_le_iff₀ Real.pi_pos).mp h
    linarith
