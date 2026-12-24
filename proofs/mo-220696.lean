import OMAStatements.S_mo_220696
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities

open OMA.S_mo_220696
open MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_220696

lemma base_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

lemma energy_finite {p m : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    weightedLpEnergy p m f ≠ ⊤ ↔
      Integrable (fun x : ℝ ↦ ((1 + x ^ 2) ^ (m / 2) * |f x|) ^ p) := by
  apply lintegral_ofReal_ne_top_iff_integrable
  · exact (show Measurable (fun x : ℝ ↦ ((1 + x ^ 2) ^ (m / 2) * |f x|) ^ p) by
      fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (by positivity) _

lemma strict_bound (p q m n : ℝ) (hp : 0 < p) (hpq : p < q)
    (hmn : n < m - (1 / p - 1 / q)) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ f : ℝ → ℝ, Measurable f →
      (weightedLpEnergy p n f) ^ (1 / p) ≤ C * (weightedLpEnergy q m f) ^ (1 / q) := by
  let d : ℝ := 1 / p - 1 / q
  have hd : 0 < d := sub_pos.mpr (one_div_lt_one_div_of_lt hp hpq)
  let r : ℝ := d⁻¹
  have hr : 0 < r := inv_pos.mpr hd
  have hdr : d * r = 1 := mul_inv_cancel₀ hd.ne'
  have hsum : 1 / p = 1 / q + 1 / r := by simp [r, d, one_div]
  let g := fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ ((n - m) / 2))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hgf : (∫⁻ x, g x ^ r) ≠ ⊤ := by
    let s : ℝ := (m - n) * r
    have hs : 1 < s := by
      have h : d < m - n := by dsimp [d]; linarith
      simpa only [hdr] using mul_lt_mul_of_pos_right h hr
    have hi := integrable_rpow_neg_one_add_norm_sq
      (E := ℝ) (μ := volume) (r := s) (by simpa using hs)
    have he (x : ℝ) : g x ^ r = ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2)) := by
      dsimp [g]
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (base_pos x) _),
        ← Real.rpow_mul (base_pos x).le, sq_abs]
      rw [show (n - m) / 2 * r = -s / 2 by dsimp [s]; ring]
    simp_rw [he]
    exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (by positivity) _)).2 hi
  refine ⟨(∫⁻ x, g x ^ r) ^ (1 / r),
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hgf, fun f hf ↦ ?_⟩
  let F := fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ (m / 2) * |f x|)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have he (x : ℝ) : (F * g) x ^ p = ENNReal.ofReal (((1 + x ^ 2) ^ (n / 2) * |f x|) ^ p) := by
    change (ENNReal.ofReal ((1 + x ^ 2) ^ (m / 2) * |f x|) *
      ENNReal.ofReal ((1 + x ^ 2) ^ ((n - m) / 2))) ^ p = _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
    rw [mul_right_comm, ← Real.rpow_add (base_pos x)]
    rw [show m / 2 + (n - m) / 2 = n / 2 by ring]
  have he' (x : ℝ) : F x ^ q = ENNReal.ofReal (((1 + x ^ 2) ^ (m / 2) * |f x|) ^ q) :=
    ENNReal.ofReal_rpow_of_nonneg (by change 0 ≤ (1 + x ^ 2) ^ (m / 2) * |f x|; positivity)
      (hp.trans hpq).le
  have H := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp hpq hsum volume hF.aemeasurable hg.aemeasurable
  simpa only [he, he', weightedLpEnergy] using (H.trans (le_of_eq (mul_comm _ _)))

lemma profile_iff (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ) * Real.log x ^ t) (Ioi (Real.exp 1)) ↔ t < -1 := by
  rw [← integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]
  simpa only [Real.rpow_neg_one, smul_eq_mul, Real.log_exp] using
    integrableOn_comp_log_Ioi (fun x : ℝ ↦ x ^ t) (Real.exp_pos 1)

lemma endpoint (p q m : ℝ) (hp : 0 < p) (hpq : p < q) :
    ∃ f : ℝ → ℝ, Measurable f ∧ weightedLpEnergy q m f ≠ ⊤ ∧
      weightedLpEnergy p (m - (1 / p - 1 / q)) f = ⊤ := by
  have hq := hp.trans hpq
  let s := Ioi (Real.exp 1)
  have hs : MeasurableSet s := measurableSet_Ioi
  let d : ℝ := 1 / p - 1 / q
  have hd : 0 < d := sub_pos.mpr (one_div_lt_one_div_of_lt hp hpq)
  let f := s.indicator (fun x : ℝ ↦ (1 + x ^ 2) ^ (-m / 2) *
    (x ^ (-1 / q) * Real.log x ^ (-1 / p)))
  have hf : Measurable f := by
    dsimp [f]
    exact (show Measurable _ by fun_prop).indicator hs
  have hx1 {x : ℝ} (hx : x ∈ s) : 1 < x :=
    (show 1 < Real.exp 1 by rw [← Real.exp_zero, Real.exp_lt_exp]; norm_num).trans hx
  have on_s (a t : ℝ) {x : ℝ} (hx : x ∈ s) :
      ((1 + x ^ 2) ^ (a / 2) * |f x|) ^ t =
        (1 + x ^ 2) ^ (((a - m) / 2) * t) *
          (x ^ ((-1 / q) * t) * Real.log x ^ ((-1 / p) * t)) := by
    have hx0 : 0 < x := zero_lt_one.trans (hx1 hx)
    have hl : 0 < Real.log x := Real.log_pos (hx1 hx)
    rw [show f x = _ from indicator_of_mem hx _, abs_of_nonneg (by positivity),
      ← mul_assoc, ← Real.rpow_add (base_pos x)]
    rw [show a / 2 + -m / 2 = (a - m) / 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (base_pos x).le, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hl.le]
  refine ⟨f, hf, (energy_finite hf).2 ?_, ?_⟩
  · have hi := (profile_iff ((-1 / p) * q)).2 (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
      linarith)
    have he : (fun x : ℝ ↦ ((1 + x ^ 2) ^ (m / 2) * |f x|) ^ q) =
        s.indicator (fun x ↦ x ^ (-1 : ℝ) * Real.log x ^ ((-1 / p) * q)) := by
      funext x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, on_s m q hx]
        rw [show (-1 / q) * q = -1 by field_simp]
        simp
      · rw [indicator_of_notMem hx, show f x = 0 from indicator_of_notMem hx _]
        simp [Real.zero_rpow hq.ne']
    rw [he]
    exact (integrable_indicator_iff hs).2 hi
  · by_contra htop
    have hi := ((energy_finite hf).1 htop).integrableOn (s := s)
    let b : ℝ := -d / 2 * p
    let c : ℝ := (2 : ℝ) ^ b
    have hb : b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hd.le]) hp.le
    have hc : 0 < c := by dsimp [c]; positivity
    have bad : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ) * Real.log x ^ (-1 : ℝ)) s := by
      refine (hi.const_mul c⁻¹).mono' (by fun_prop) ?_
      refine (ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
      have hx0 : 0 < x := zero_lt_one.trans (hx1 hx)
      have hlog : 0 < Real.log x := Real.log_pos (hx1 hx)
      have hw : (2 * x ^ 2) ^ b ≤ (1 + x ^ 2) ^ b :=
        Real.rpow_le_rpow_of_nonpos (base_pos x) (by nlinarith [mul_nonneg (sub_nonneg.mpr (hx1 hx).le) (by linarith : 0 ≤ x + 1)]) hb
      have hxpow : (x ^ 2) ^ b = x ^ ((2 : ℝ) * b) := by
        rw [Real.rpow_mul hx0.le, Real.rpow_two]
      rw [Real.mul_rpow (by norm_num) (sq_nonneg x), hxpow] at hw
      change ‖x ^ (-1 : ℝ) * Real.log x ^ (-1 : ℝ)‖ ≤ c⁻¹ * _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), le_inv_mul_iff₀ hc, on_s (m - d) p hx, show ((m - d - m) / 2) * p = b by dsimp [b]; ring,
        show (-1 / p) * p = -1 by field_simp]
      have hexp : 2 * b + (-1 / q) * p = -1 := by
        dsimp [b, d]
        field_simp
        <;> ring
      calc
        _ = (c * x ^ ((2 : ℝ) * b)) *
              (x ^ ((-1 / q) * p) * Real.log x ^ (-1 : ℝ)) := by
          rw [← mul_assoc (c * _) _, mul_assoc c, ← Real.rpow_add hx0, hexp, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)
    exact (lt_irrefl (-1 : ℝ)) ((profile_iff (-1)).1 bad)

end OMA.P_mo_220696

theorem OMA.solution : type_of% @OMA.S_mo_220696.main := by
  exact ⟨fun q p m n hp hpq hmn ↦ OMA.P_mo_220696.strict_bound p q m n hp hpq hmn,
    fun q p m hp hpq ↦ OMA.P_mo_220696.endpoint p q m hp hpq⟩
