import OMAStatements.S_mo_417593
import Mathlib

namespace OMA.W262d
open MeasureTheory OMA.S_mo_417593

lemma osc_le (h : ℝ → ℝ) (hc : Continuous h) (a b c K : ℝ) (hab : a < b)
    (hK : ∫ y in a..b, |h y - c| ≤ K * (b - a)) : meanOsc h a b ≤ 2 * K := by
  have hba : 0 < b - a := sub_pos.2 hab
  unfold meanOsc
  set A := average h a b with hA
  have hi1 : IntervalIntegrable (fun y => |h y - c|) volume a b :=
    (by fun_prop : Continuous fun y => |h y - c|).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y => |h y - A|) volume a b :=
    (by fun_prop : Continuous fun y => |h y - A|).intervalIntegrable _ _
  have hAc : |c - A| ≤ (b - a)⁻¹ * ∫ y in a..b, |h y - c| := by
    have e : c - A = (b - a)⁻¹ * ∫ y in a..b, (c - h y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const, hA]
      unfold OMA.S_mo_417593.average
      simp only [smul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hba)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hba).le
    calc |∫ y in a..b, (c - h y)| ≤ ∫ y in a..b, |c - h y| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ = ∫ y in a..b, |h y - c| := by
          congr 1; ext y; exact abs_sub_comm _ _
  have hmain : ∫ y in a..b, |h y - A| ≤ ∫ y in a..b, (|h y - c| + |c - A|) := by
    apply intervalIntegral.integral_mono_on hab.le hi2 (hi1.add intervalIntegrable_const)
    intro y _
    have : h y - A = (h y - c) + (c - A) := by ring
    rw [this]; exact abs_add_le _ _
  rw [intervalIntegral.integral_add hi1 intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hmain
  have hI : (b - a)⁻¹ * ∫ y in a..b, |h y - c| ≤ K := by
    rw [inv_mul_le_iff₀ hba]; linarith
  calc (b - a)⁻¹ * ∫ y in a..b, |h y - A|
      ≤ (b - a)⁻¹ * ((∫ y in a..b, |h y - c|) + (b - a) * |c - A|) :=
        mul_le_mul_of_nonneg_left hmain (inv_pos.2 hba).le
    _ = (b - a)⁻¹ * (∫ y in a..b, |h y - c|) + |c - A| := by field_simp
    _ ≤ K + K := by linarith
    _ = 2 * K := by ring

noncomputable def f (x : ℝ) : ℝ := Real.log (1 + |x|)

lemma f_cont : Continuous f := by
  have : Continuous (fun x : ℝ => Real.log (1 + |x|)) :=
    Continuous.log (by fun_prop) (fun x => ne_of_gt (by positivity))
  exact this

lemma f_nonneg (x : ℝ) : 0 ≤ f x := Real.log_nonneg (by have := abs_nonneg x; linarith)

lemma f_sub_le (x y : ℝ) : f y - f x ≤ |y - x| := by
  unfold f
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  rw [← Real.log_div hy.ne' hx.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h2 : (1 + |y|) / (1 + |x|) ≤ 1 + |y - x| := by
    rw [div_le_iff₀ hx]
    have := abs_sub_abs_le_abs_sub y x
    nlinarith [abs_nonneg x, abs_nonneg (y - x)]
  linarith

lemma f_lip (x y : ℝ) : |f y - f x| ≤ |y - x| := by
  rw [abs_sub_le_iff]
  exact ⟨f_sub_le x y, by rw [abs_sub_comm]; exact f_sub_le y x⟩

lemma f_small (a b : ℝ) (hab : a < b) : meanOsc f a b ≤ 2 * (b - a) := by
  apply osc_le f f_cont a b (f a) (b - a) hab
  have hi1 : IntervalIntegrable (fun y => |f y - f a|) volume a b :=
    (by have := f_cont; fun_prop : Continuous fun y => |f y - f a|).intervalIntegrable _ _
  calc ∫ y in a..b, |f y - f a| ≤ ∫ y in a..b, (b - a) := by
        apply intervalIntegral.integral_mono_on hab.le hi1 intervalIntegrable_const
        intro y hy
        have := f_lip a y
        have h2 : |y - a| ≤ b - a := by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
        linarith
    _ = (b - a) * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]

lemma hd_pos (c y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt (fun y : ℝ => (1 + y) * (c - Real.log (1 + y)) + y) (c - f y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := (hasDerivAt_id y).const_add 1
  have hne : (1 + y) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun y : ℝ => c - Real.log (1 + y)) (-(1 / (1 + y))) y :=
    (h1.log hne).const_sub c
  have h3 : HasDerivAt (fun y : ℝ => (1 + y) * (c - Real.log (1 + y)) + y)
      (1 * (c - Real.log (1 + y)) + (1 + y) * -(1 / (1 + y)) + 1) y :=
    (h1.mul h2).add (hasDerivAt_id' y)
  refine h3.congr_deriv ?_
  unfold f
  rw [abs_of_nonneg hy]
  field_simp
  ring_nf

lemma hd_neg (c y : ℝ) (hy : y ≤ 0) :
    HasDerivAt (fun y : ℝ => -((1 - y) * (c - Real.log (1 - y))) + y) (c - f y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := (hasDerivAt_id y).const_sub 1
  have hne : (1 - y) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun y : ℝ => c - Real.log (1 - y)) (-(-1 / (1 - y))) y :=
    (h1.log hne).const_sub c
  have h3 : HasDerivAt (fun y : ℝ => -((1 - y) * (c - Real.log (1 - y))) + y)
      (-((-1) * (c - Real.log (1 - y)) + (1 - y) * -(-1 / (1 - y))) + 1) y :=
    ((h1.mul h2).neg).add (hasDerivAt_id' y)
  refine h3.congr_deriv ?_
  unfold f
  rw [abs_of_nonpos hy]
  field_simp
  ring_nf

lemma int_cf (c a b : ℝ) : IntervalIntegrable (fun y => c - f y) volume a b :=
  (by have := f_cont; fun_prop : Continuous fun y => c - f y).intervalIntegrable _ _

lemma int_pos (c a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ y in a..b, (c - f y) = ((1 + b) * (c - Real.log (1 + b)) + b) -
      ((1 + a) * (c - Real.log (1 + a)) + a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (int_cf c a b)
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact hd_pos c y (le_trans ha hy.1)

lemma int_neg (c a b : ℝ) (hb : b ≤ 0) (hab : a ≤ b) :
    ∫ y in a..b, (c - f y) = (-((1 - b) * (c - Real.log (1 - b))) + b) -
      (-((1 - a) * (c - Real.log (1 - a))) + a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (int_cf c a b)
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact hd_neg c y (le_trans hy.2 hb)

lemma logdiff (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p := by
  rw [← Real.log_div hq.ne' hp.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  calc p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h1 hp.le
    _ = q - p := by field_simp

lemma f_big (a b : ℝ) (hab : a < b) : meanOsc f a b ≤ 2 * 2 := by
  set m := max |a| |b| with hm
  have hm0 : 0 ≤ m := le_trans (abs_nonneg a) (le_max_left _ _)
  set c := Real.log (1 + m) with hc
  have hc0 : 0 ≤ c := Real.log_nonneg (by linarith)
  apply osc_le f f_cont a b c 2 hab
  have hfc : ∀ y ∈ Set.uIcc a b, |f y - c| = c - f y := by
    intro y hy
    rw [Set.uIcc_of_le hab.le] at hy
    have h1 : |y| ≤ m := abs_le_max_abs_abs hy.1 hy.2
    have h2 : f y ≤ c := by
      unfold f
      exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonpos (by linarith)]; ring
  rw [intervalIntegral.integral_congr hfc]
  rcases le_or_gt 0 a with ha | ha
  · rw [int_pos c a b ha hab.le]
    have hmb : m = b := by
      rw [hm, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; exact max_eq_right hab.le
    have h1 : 0 ≤ (1 + a) * (c - Real.log (1 + a)) := by
      apply mul_nonneg (by linarith)
      rw [hc, hmb]
      linarith [Real.log_le_log (by linarith : (0:ℝ) < 1 + a) (by linarith : 1 + a ≤ 1 + b)]
    rw [hc, hmb] at *
    nlinarith
  · rcases le_or_gt b 0 with hb | hb
    · rw [int_neg c a b hb hab.le]
      have hma : m = -a := by
        rw [hm, abs_of_neg ha, abs_of_nonpos hb]; exact max_eq_left (by linarith)
      have h1 : 0 ≤ (1 - b) * (c - Real.log (1 - b)) := by
        apply mul_nonneg (by linarith)
        rw [hc, hma]
        linarith [Real.log_le_log (by linarith : (0:ℝ) < 1 - b) (by linarith : 1 - b ≤ 1 + -a)]
      have h2 : c - Real.log (1 - a) = 0 := by rw [hc, hma]; ring_nf
      rw [h2]
      nlinarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (int_cf c a 0) (int_cf c 0 b),
        int_neg c a 0 le_rfl ha.le, int_pos c 0 b le_rfl hb.le]
      have hmle : m ≤ b - a := by
        rw [hm, abs_of_neg ha, abs_of_pos hb]; exact max_le (by linarith) (by linarith)
      have hma : -a ≤ m := by rw [hm, ← abs_of_neg ha]; exact le_max_left _ _
      have hmb : b ≤ m := by rw [hm]; exact le_trans (le_abs_self b) (le_max_right _ _)
      have h1 := logdiff (1 - a) (1 + m) (by linarith) (by linarith)
      have h2 := logdiff (1 + b) (1 + m) (by linarith) (by linarith)
      rw [← hc] at h1 h2
      simp only [sub_zero, add_zero, Real.log_one]
      nlinarith

lemma f_vmo : IsVMO f := by
  refine ⟨⟨f_cont.locallyIntegrable, 4, fun a b hab => by have := f_big a b hab; linarith⟩, ?_⟩
  intro ε hε
  refine ⟨ε / 2, by positivity, fun a b hab hd => ?_⟩
  have := f_small a b hab
  linarith

lemma osc_lower (h : ℝ → ℝ) (hc : Continuous h) (R : ℝ) (hR : 0 < R)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → h x ≤ h y) :
    (h (3 * R / 4) - h (R / 4)) / 8 ≤ meanOsc h 0 R := by
  unfold meanOsc
  set A := average h 0 R with hA
  have hii : ∀ p q : ℝ, IntervalIntegrable (fun y => |h y - A|) volume p q := fun p q =>
    (by fun_prop : Continuous fun y => |h y - A|).intervalIntegrable _ _
  have hnn : ∀ p q : ℝ, p ≤ q → 0 ≤ ∫ y in p..q, |h y - A| := fun p q hpq =>
    intervalIntegral.integral_nonneg hpq (fun _ _ => abs_nonneg _)
  have hsplit : ∫ y in (0:ℝ)..R, |h y - A| =
      (∫ y in (0:ℝ)..(R / 4), |h y - A|) + (∫ y in (R / 4)..(3 * R / 4), |h y - A|) +
        ∫ y in (3 * R / 4)..R, |h y - A| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have h2 := hnn (R / 4) (3 * R / 4) (by linarith)
  set D := h (3 * R / 4) - h (R / 4) with hD
  have key : R / 4 * (D / 2) ≤ ∫ y in (0:ℝ)..R, |h y - A| := by
    rcases le_or_gt ((h (3 * R / 4) + h (R / 4)) / 2) A with hcase | hcase
    · have h1 : ∫ y in (0:ℝ)..(R / 4), (D / 2) ≤ ∫ y in (0:ℝ)..(R / 4), |h y - A| := by
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hii _ _)
        intro y hy
        have := hmono y (R / 4) hy.1 hy.2
        have := neg_abs_le (h y - A)
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h3 := hnn (3 * R / 4) R (by linarith)
      linarith
    · have h1 : ∫ y in (3 * R / 4)..R, (D / 2) ≤ ∫ y in (3 * R / 4)..R, |h y - A| := by
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hii _ _)
        intro y hy
        have := hmono (3 * R / 4) y (by linarith) hy.1
        have := le_abs_self (h y - A)
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h3 := hnn 0 (R / 4) (by linarith)
      linarith
  rw [sub_zero]
  calc D / 8 = R⁻¹ * (R / 4 * (D / 2)) := by field_simp; ring
    _ ≤ R⁻¹ * ∫ y in (0:ℝ)..R, |h y - A| := mul_le_mul_of_nonneg_left key (inv_pos.2 hR).le

lemma not_bmo (C : ℝ) : ∃ a b : ℝ, a < b ∧ C < meanOsc (fun x => f x * f x) a b := by
  set E := Real.exp (8 * |C| + 8) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  refine ⟨0, 4 * E, by linarith, ?_⟩
  have hl := osc_lower (fun x => f x * f x) (f_cont.mul f_cont) (4 * E) (by linarith) (by
    intro x y hx hxy
    have h1 : f x ≤ f y := by
      unfold f
      rw [abs_of_nonneg hx, abs_of_nonneg (le_trans hx hxy)]
      exact Real.log_le_log (by linarith) (by linarith)
    exact mul_le_mul h1 h1 (f_nonneg x) (f_nonneg y))
  have e1 : 3 * (4 * E) / 4 = 3 * E := by ring
  have e2 : 4 * E / 4 = E := by ring
  simp only [e1, e2] at hl
  have hv : f E = Real.log (1 + E) := by unfold f; rw [abs_of_nonneg (by linarith)]
  have hu : f (3 * E) = Real.log (1 + 3 * E) := by unfold f; rw [abs_of_nonneg (by linarith)]
  have hv8 : 8 * |C| + 8 ≤ f E := by
    rw [hv]
    calc 8 * |C| + 8 = Real.log E := by rw [hE, Real.log_exp]
      _ ≤ Real.log (1 + E) := Real.log_le_log (by linarith) (by linarith)
  have huv : f E + 1 / 2 ≤ f (3 * E) := by
    rw [hu, hv]
    have h2 : Real.log (2 * (1 + E)) ≤ Real.log (1 + 3 * E) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h2
    have := Real.log_two_gt_d9
    linarith
  have hC := le_abs_self C
  have hv0 := f_nonneg E
  nlinarith

end OMA.W262d

open OMA.W262d in
theorem OMA.solution : type_of% @OMA.S_mo_417593.main := by
  refine ⟨f, f, f_vmo, f_vmo, fun h => ?_⟩
  obtain ⟨C, hC⟩ := h.1.2
  obtain ⟨a, b, hab, hlt⟩ := not_bmo C
  exact absurd (hC a b hab) (not_le.2 hlt)
