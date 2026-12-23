import OMAStatements.S_mo_220696
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory Set
open OMA.S_mo_220696

namespace WeightedEnergyProof

private noncomputable def w (a x : ℝ) : ℝ := (1 + x ^ 2) ^ (a / 2)

private lemma w_pos (a x : ℝ) : 0 < w a x :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma w_measurable (a : ℝ) : Measurable (w a) := by
  unfold w
  exact (measurable_const.add (measurable_id.pow_const (2 : ℕ))).pow_const _

private lemma w_add (a b x : ℝ) : w a x * w b x = w (a + b) x := by
  unfold w
  rw [← Real.rpow_add (by positivity : 0 < 1 + x ^ 2)]
  congr 1
  ring

private lemma w_div (a b x y : ℝ) (hy : 0 ≤ y) :
    w a x * |y / w b x| = w (a - b) x * y := by
  rw [abs_of_nonneg (div_nonneg hy (w_pos b x).le)]
  have he : w (a - b) x * w b x = w a x := by rw [w_add, sub_add_cancel]
  rw [← he]
  field_simp [(w_pos b x).ne']
  <;> ring

private lemma gap_pos {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    0 < 1 / q - 1 / p :=
  sub_pos.mpr (one_div_lt_one_div_of_lt hq hqp)

private lemma strictBound (p q a b : ℝ) (hq : 0 < q) (hqp : q < p)
    (hab : b < a - (1 / q - 1 / p)) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ f : ℝ → ℝ, Measurable f →
      (weightedLpEnergy q b f) ^ (1 / q) ≤ C * (weightedLpEnergy p a f) ^ (1 / p) := by
  have hp : 0 < p := hq.trans hqp
  let d := 1 / q - 1 / p
  have hd : 0 < d := gap_pos hq hqp
  let r := 1 / d
  have hr : 0 < r := one_div_pos.mpr hd
  have hqr : 1 / q = 1 / p + 1 / r := by
    rw [show 1 / r = d by simp [r]]
    dsimp [d]
    ring
  have hdim : (Module.finrank ℝ ℝ : ℝ) < (a - b) * r := by
    simp only [Module.finrank_self, Nat.cast_one, r, mul_one_div]
    exact (lt_div_iff₀ hd).mpr (by dsimp [d]; linarith)
  have hi : Integrable (fun x : ℝ => w (b - a) x ^ r) := by
    convert (integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim) using 1
    ext x
    rw [w, ← Real.rpow_mul (by positivity), Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  let B : ℝ → ENNReal := fun x => ENNReal.ofReal (w (b - a) x)
  have hB : Measurable B := (w_measurable _).ennreal_ofReal
  let K : ENNReal := ∫⁻ x, (B x) ^ r
  have hK : K ≠ ⊤ := by
    simpa only [K, B, ENNReal.ofReal_rpow_of_nonneg (w_pos _ _).le hr.le] using
      (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (w_pos _ x).le r)).mpr hi
  refine ⟨K ^ (1 / r), ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr.le) hK, ?_⟩
  intro f hf
  let A : ℝ → ENNReal := fun x => ENNReal.ofReal (w a x * |f x|)
  have hA : Measurable A :=
    ((w_measurable _).mul (continuous_abs.measurable.comp hf)).ennreal_ofReal
  have eA : (∫⁻ x, A x ^ p) = weightedLpEnergy p a f := by
    refine lintegral_congr fun x => ?_
    exact ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (w_pos _ _).le (abs_nonneg _)) hp.le
  have eAB : (∫⁻ x, (A * B) x ^ q) = weightedLpEnergy q b f := by
    refine lintegral_congr fun x => ?_
    change (ENNReal.ofReal (w a x * |f x|) * ENNReal.ofReal (w (b - a) x)) ^ q =
      ENNReal.ofReal ((w b x * |f x|) ^ q)
    rw [← ENNReal.ofReal_mul (mul_nonneg (w_pos _ _).le (abs_nonneg _)),
      mul_right_comm, w_add, add_sub_cancel, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (w_pos _ _).le (abs_nonneg _)) hq.le]
  have H := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hq hqp hqr volume
    hA.aemeasurable hB.aemeasurable
  rw [eAB, eA] at H
  exact H.trans_eq (mul_comm _ _)

private lemma indicatorEnergy {s : Set ℝ} (hs : MeasurableSet s) {p a : ℝ} (hp : 0 < p)
    {f : ℝ → ℝ} (hf : Measurable f) :
    weightedLpEnergy p a (s.indicator f) ≠ ⊤ ↔
      IntegrableOn (fun x => (w a x * |f x|) ^ p) s := by
  let g : ℝ → ℝ := fun x => (w a x * |f x|) ^ p
  have hg : Measurable g :=
    ((w_measurable _).mul (continuous_abs.measurable.comp hf)).pow_const _
  rw [weightedLpEnergy]
  have hEq : (fun x => ENNReal.ofReal (((1 + x ^ 2) ^ (a / 2) * |s.indicator f x|) ^ p)) =
      s.indicator (fun x => ENNReal.ofReal (g x)) := by
    funext x
    by_cases hx : x ∈ s
    · simp [hx, g, w]
    · simp [hx, Real.zero_rpow hp.ne']
  rw [hEq, lintegral_indicator hs]
  apply lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => Real.rpow_nonneg
    (mul_nonneg (w_pos _ x).le (abs_nonneg _)) p

private lemma logProfile (t : ℝ) :
    IntegrableOn (fun x : ℝ => x⁻¹ * (Real.log x) ^ t) (Ioi (Real.exp 1)) ↔ t < -1 := by
  simpa only [smul_eq_mul, Real.log_exp] using
    (integrableOn_comp_log_Ioi (fun x : ℝ => x ^ t) (Real.exp_pos 1)).trans
      (by rw [Real.log_exp]; exact integrableOn_Ioi_rpow_iff (by norm_num))

private lemma w_upper {d x : ℝ} (hd : 0 ≤ d) (hx : 1 < x) :
    w d x ≤ (2 : ℝ) ^ (d / 2) * x ^ d := by
  have hx0 : 0 ≤ x := by linarith
  have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
  calc
    w d x ≤ (2 * x ^ 2) ^ (d / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg _),
        ← Real.rpow_two, ← Real.rpow_mul hx0]
      congr 2
      ring

private lemma endpoint (p q a : ℝ) (hq : 0 < q) (hqp : q < p) :
    ∃ f : ℝ → ℝ, Measurable f ∧ weightedLpEnergy p a f ≠ ⊤ ∧
      weightedLpEnergy q (a - (1 / q - 1 / p)) f = ⊤ := by
  have hp : 0 < p := hq.trans hqp
  let d := 1 / q - 1 / p
  have hd : 0 < d := gap_pos hq hqp
  let b := a - d
  let s := Ioi (Real.exp 1)
  have hs : MeasurableSet s := measurableSet_Ioi
  let g : ℝ → ℝ := fun x => x ^ (-(1 / q)) * (Real.log x) ^ (-(1 / q))
  let f : ℝ → ℝ := fun x => g x / w b x
  have hf : Measurable f :=
    ((measurable_id.pow_const _).mul (Real.measurable_log.pow_const _)).div (w_measurable _)
  have h1x (x : ℝ) (hx : x ∈ s) : 1 < x :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans hx
  have hg (x : ℝ) (hx : x ∈ s) : 0 ≤ g x :=
    mul_nonneg (Real.rpow_nonneg (by linarith [h1x x hx]) _)
      (Real.rpow_nonneg (Real.log_pos (h1x x hx)).le _)
  have hqmul : -(1 / q) * q = -1 := by field_simp
  have hpmul : -(1 / p) * p = -1 := by field_simp
  refine ⟨s.indicator f, hf.indicator hs, (indicatorEnergy hs hp hf).mpr ?_, ?_⟩
  · let c : ℝ := (2 : ℝ) ^ (d / 2)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have H : IntegrableOn (fun x : ℝ => x⁻¹ * (Real.log x) ^ (-(1 / q) * p)) s := by
      apply (logProfile _).mpr
      rw [neg_mul, neg_lt_neg_iff, one_div_mul_eq_div]
      exact (one_lt_div hq).mpr hqp
    refine (H.const_mul (c ^ p)).mono'
      (((w_measurable _).mul (continuous_abs.measurable.comp hf)).pow_const p).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hs] with x hx
    have hx0 : 0 ≤ x := by linarith [h1x x hx]
    have hl : 0 ≤ Real.log x := (Real.log_pos (h1x x hx)).le
    have hab : a - b = d := by dsimp [b]; ring
    have hdx : d + -(1 / q) = -(1 / p) := by dsimp [d]; ring
    have hcompare : w a x * |f x| ≤ c * (x ^ (-(1 / p)) * (Real.log x) ^ (-(1 / q))) := by
      rw [show f x = g x / w b x from rfl, w_div _ _ _ _ (hg x hx), hab]
      calc
        w d x * g x ≤ (c * x ^ d) * g x :=
          mul_le_mul_of_nonneg_right (w_upper hd.le (h1x x hx)) (hg x hx)
        _ = _ := by
          dsimp [g]
          rw [mul_assoc c, ← mul_assoc (x ^ d), ← Real.rpow_add (by linarith [h1x x hx]),
            hdx]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
      (mul_nonneg (w_pos _ _).le (abs_nonneg _)) _)]
    calc
      (w a x * |f x|) ^ p ≤
          (c * (x ^ (-(1 / p)) * (Real.log x) ^ (-(1 / q)))) ^ p :=
        Real.rpow_le_rpow (mul_nonneg (w_pos _ _).le (abs_nonneg _)) hcompare hp.le
      _ = _ := by
        change _ = c ^ p * (x⁻¹ * (Real.log x) ^ (-(1 / q) * p))
        rw [Real.mul_rpow hc (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hl _),
          ← Real.rpow_mul hx0, ← Real.rpow_mul hl, hpmul, Real.rpow_neg_one]
  · change weightedLpEnergy q b (s.indicator f) = ⊤
    by_contra h
    have hi := (indicatorEnergy hs hq hf).mp h
    have hj : IntegrableOn (fun x : ℝ => x⁻¹ * (Real.log x) ^ (-1 : ℝ)) s :=
      hi.congr_fun (fun x hx => by
        have hx0 : 0 ≤ x := by linarith [h1x x hx]
        have hl : 0 ≤ Real.log x := (Real.log_pos (h1x x hx)).le
        change (w b x * |f x|) ^ q = _
        rw [show f x = g x / w b x from rfl, w_div _ _ _ _ (hg x hx), sub_self]
        simp only [w, zero_div, Real.rpow_zero, one_mul, g]
        rw [Real.mul_rpow (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hl _),
          ← Real.rpow_mul hx0, ← Real.rpow_mul hl, hqmul, Real.rpow_neg_one]) hs
    exact (lt_irrefl (-1 : ℝ)) ((logProfile (-1)).mp hj)

end WeightedEnergyProof

theorem OMA.solution : type_of% @OMA.S_mo_220696.main :=
  ⟨WeightedEnergyProof.strictBound, WeightedEnergyProof.endpoint⟩
