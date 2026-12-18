import OMAStatements.S_mo_94068
import Mathlib

-- Credit: @IbnouT. Mathematical and formal assistance: Codex (GPT-6).
section
/- This adaptation combines selected results from the two upstream modules credited below,
from anthropics/zeta-23-lean at 6bb031d7ecd6f25331359cd20e5d4333f389da9b.
The present version uses the StripSource namespace and Lean 4.33.1. -/
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
noncomputable section
namespace StripSource

open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end StripSource
namespace StripSource
open Complex Topology Filter Interval Set Asymptotics
lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]

lemma one_div_cpow_eq_cpow_neg (x s : ℂ) : 1 / x ^ s = x ^ (-s) := by
  convert div_cpow_eq_cpow_neg 1 x s using 1; simp

lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]

lemma div_rpow_neg_eq_rpow_div {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (-s) / y ^ (-s) = (y / x) ^ s := by
  rw [div_eq_mul_inv, Real.rpow_neg hx, Real.rpow_neg hy, Real.div_rpow hy hx]; field_simp

lemma div_rpow_eq_rpow_div_neg {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ s / y ^ s = (y / x) ^ (-s) := by
  convert div_rpow_neg_eq_rpow_div (s := -s) hx hy using 1; simp only [neg_neg]


noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

/-- We use `riemannZeta` to denote the Rieman zeta function and `riemannZeta0` to denote the alternative Rieman zeta
function. -/

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

-- move near `Real.differentiableAt_rpow_const_of_ne`
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  have h : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ s) (x : ℂ) := DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
  exact h.hasDerivAt.comp_ofReal.differentiableAt

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ StripSource.Complex.one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1

lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp

lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

open MeasureTheory in
lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory in
lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos

lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma Finset.Ioc_eq_Icc (M N : ℕ) : Finset.Ioc N M = Finset.Icc (N + 1) M := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma Finset.Icc_eq_Ico (M N : ℕ) : Finset.Icc N M = Finset.Ico N (M + 1) := by
  ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply StripSource.Complex.cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| StripSource.Complex.cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def riemannZeta0' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (riemannZeta0' N s) s := by
  unfold riemannZeta0 riemannZeta0'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    DifferentiableOn ℂ (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`
lemma HolomorphicOn_riemannZeta :
    DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

end StripSource
end
end

section
open Set Filter MeasureTheory Complex
open scoped Topology Interval
noncomputable section
namespace StripEM

def ker (z : ℂ) (x : ℝ) : ℂ := (x : ℂ)^(-z)
def den (q : ℝ → ℝ) (z : ℂ) (x : ℝ) : ℂ := (q (Int.fract x) : ℂ) * ker z x
def moment (N : ℕ) (q : ℝ → ℝ) (z : ℂ) := ∫ x in Ioi (N:ℝ), den q z x

theorem ker_deriv {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (ker z) (-z * ker (z+1) x) x := by
  have hne : -z ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have h := hasDerivAt_ofReal_cpow_const hx.ne' hne
  unfold ker
  rw [show -(z+1) = -z-1 by ring]
  exact h

private theorem den_bound {q : ℝ → ℝ} {B : ℝ} (hb : ∀ y ∈ Icc (0:ℝ) 1, |q y| ≤ B)
    {z : ℂ} {x : ℝ} (hx : 0 < x) : ‖den q z x‖ ≤ B*x^(-z.re) := by
  rw [den,ker,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.neg_re]
  exact mul_le_mul_of_nonneg_right (hb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) (Real.rpow_nonneg hx.le _)

theorem integrable {q : ℝ → ℝ} (hq : Continuous q) {B : ℝ} (hb : ∀ y ∈ Icc (0:ℝ) 1, |q y| ≤ B)
    {z : ℂ} (hz : 1 < z.re) {a : ℝ} (ha : 0 < a) : IntegrableOn (den q z) (Ioi a) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) ha).const_mul B).mono'
    (by unfold den ker; exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  exact den_bound hb (lt_trans ha hx)

theorem moment_bound {q : ℝ → ℝ} {B : ℝ} (hb : ∀ y ∈ Icc (0:ℝ) 1, |q y| ≤ B)
    {z : ℂ} (hz : 1 < z.re) {N : ℕ} (hn : 0 < N) :
    ‖moment N q z‖ ≤ B*((N:ℝ)^(1-z.re)/(z.re-1)) := by
  have ha : 0 < (N:ℝ) := by exact_mod_cast hn
  have he : -z.re < -1 := by linarith
  apply le_trans (norm_integral_le_of_norm_le (g:=fun x : ℝ => B*x^(-z.re))
    ((integrableOn_Ioi_rpow_of_lt he ha).const_mul B) ?_) ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    exact den_bound hb (lt_trans ha hx)
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt he ha]
    rw [show -z.re+1 = -(z.re-1) by ring,neg_div_neg_eq,neg_sub]

private theorem fract_cell {m : ℕ} {x : ℝ} (hx : x ∈ Ioo (m:ℝ) (m+1)) : Int.fract x = x-m := by
  rw [← Int.fract_sub_natCast x m,Int.fract_eq_self.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩]

private theorem cell {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 1 < z.re) {q Q : ℝ → ℝ}
    (hQ : ∀ y, HasDerivAt Q (q y) y) (hq : Continuous q) (ends : Q 1 = Q 0) :
    (∫ x in (m:ℝ)..(m+1), den q z x) - z*(∫ x in (m:ℝ)..(m+1), den Q (z+1) x) =
      Q 0 * (ker z (m+1) - ker z m) := by
  let a : ℝ := m
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hm
  have hab : a ≤ a+1 := by linarith
  let f := fun x : ℝ => (Q (x-a) : ℂ)*ker z x
  let g := fun x : ℝ => (q (x-a) : ℂ)*ker z x
  let h := fun x : ℝ => (Q (x-a) : ℂ)*ker (z+1) x
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr (fun y => (hQ y).continuousAt)
  have pos : ∀ x ∈ uIcc a (a+1), 0 < x := by rw [uIcc_of_le hab]; exact fun _ hx => ha.trans_le hx.1
  have hg : ContinuousOn g (uIcc a (a+1)) := by
    refine ((Complex.continuous_ofReal.comp (hq.comp (continuous_id.sub continuous_const))).continuousOn).mul ?_
    exact fun x hx => (ker_deriv (pos x hx) (by linarith : 0 < z.re)).continuousAt.continuousWithinAt
  have hh : ContinuousOn h (uIcc a (a+1)) := by
    refine ((Complex.continuous_ofReal.comp (hQc.comp (continuous_id.sub continuous_const))).continuousOn).mul ?_
    exact fun x hx => (ker_deriv (pos x hx) (by simp; linarith : 0 < (z+1).re)).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ uIcc a (a+1), HasDerivAt f (g x-z*h x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (Q (y-a) : ℂ)) (q (x-a) : ℂ) x := by
      simpa using ((hQ (x-a)).comp x ((hasDerivAt_id x).sub_const a)).ofReal_comp
    rw [show g x-z*h x = (q (x-a) : ℂ)*ker z x + (Q (x-a) : ℂ)*(-z*ker (z+1) x) by dsimp [g,h]; ring]
    exact h1.mul (ker_deriv (pos x hx) (by linarith : 0 < z.re))
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hg.sub (continuousOn_const.mul hh)).intervalIntegrable)
  have hi : IntervalIntegrable (fun x => z * h x) volume a (a+1) := (continuousOn_const.mul hh).intervalIntegrable
  rw [intervalIntegral.integral_sub hg.intervalIntegrable hi,
    intervalIntegral.integral_const_mul] at hft
  have changeCell (q : ℝ → ℝ) (z : ℂ) :
      (∫ x in a..a+1, den q z x) = ∫ x in a..a+1, (q (x-a) : ℂ)*ker z x := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    rw [Set.uIoo_of_le hab] at hx
    simp [den,fract_cell (m:=m) hx,a]
  rw [changeCell q z,changeCell Q (z+1)]
  change (∫ x in a..a+1, g x)-z*(∫ x in a..a+1, h x) = _
  rw [hft]; simp [f,ends,a]; ring

theorem step {N : ℕ} (hn : 0 < N) {z : ℂ} (hz : 1 < z.re) {q Q : ℝ → ℝ}
    (hQ : ∀ y, HasDerivAt Q (q y) y) (hq : Continuous q) (ends : Q 1 = Q 0)
    {B C : ℝ} (hb : ∀ y ∈ Icc (0:ℝ) 1, |q y| ≤ B) (hc : ∀ y ∈ Icc (0:ℝ) 1, |Q y| ≤ C) :
    moment N q z = -(Q 0 : ℂ)*ker z N + z*moment N Q (z+1) := by
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr (fun y => (hQ y).continuousAt)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hz' : 1 < (z+1).re := by simp; linarith
  have loc {f : ℝ → ℂ} (hi : IntegrableOn f (Ioi ((N:ℝ)/2))) {a b : ℝ}
      (ha : (N:ℝ) ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (hi.mono_set (by rw [uIcc_of_le hab]; exact fun y hy => by
                        change (N:ℝ)/2 < y; linarith [hy.1])).intervalIntegrable
  have intq := integrable hq hb hz (show 0 < (N:ℝ)/2 by positivity)
  have intQ := integrable hQc hc hz' (show 0 < (N:ℝ)/2 by positivity)
  have sum : ∀ k : ℕ,
      (∫ x in (N:ℝ)..((N+k:ℕ):ℝ), den q z x) - z*(∫ x in (N:ℝ)..((N+k:ℕ):ℝ), den Q (z+1) x) =
      Q 0 * (ker z (N+k:ℕ) - ker z N) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have h₁ : (N:ℝ) ≤ ↑(N+k : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
      have h₂ : ((N+k:ℕ):ℝ) ≤ ((N+k:ℕ):ℝ)+1 := by linarith
      have aux := cell (m:=N+k) (by omega) hz hQ hq ends
      rw [show N+k.succ = (N+k)+1 by omega, Nat.cast_add,Nat.cast_one,
        ← intervalIntegral.integral_add_adjacent_intervals (loc intq le_rfl h₁) (loc intq h₁ h₂),
        ← intervalIntegral.integral_add_adjacent_intervals (loc intQ le_rfl h₁) (loc intQ h₁ h₂)]
      linear_combination ih+aux
  have htopN : Tendsto (fun k : ℕ => N+k) atTop atTop := by
    exact tendsto_atTop_mono (fun k => Nat.le_add_left _ _) tendsto_id
  have htop : Tendsto (fun k : ℕ => ((N+k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htopN
  have tq := intervalIntegral_tendsto_integral_Ioi (N:ℝ) (integrable hq hb hz hN) htop
  have tQ := intervalIntegral_tendsto_integral_Ioi (N:ℝ) (integrable hQc hc hz' hN) htop
  have dec : Tendsto (fun k : ℕ => ker z ((N+k:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,ker,Complex.cpow_neg] using
      (StripSource.Complex.cpow_inv_tendsto (show 0 < z.re by linarith)).comp htopN
  have left := tq.sub (tQ.const_mul z)
  have right := (dec.sub_const (ker z N)).const_mul (Q 0 : ℂ)
  have eq := tendsto_nhds_unique (left.congr (fun k => sum k)) right
  change moment N q z - z * moment N Q (z+1) = _ at eq
  linear_combination eq

end StripEM
end
end

section
noncomputable section
namespace StripBounds
open Complex

def triple (z : ℂ) := z*(z+1)*(z+2)
def four (z : ℂ) := triple z*(z+3)
def regularModel (z : ℂ) := (1:ℂ)/2+z/12-triple z/720
def modelOne (z : ℂ) := (z-1)⁻¹+regularModel z
def twoLead (z : ℂ) := 2/(z-1)+(1:ℂ)/2+z/24
def modelTwo (z : ℂ) := 1+(2:ℂ)^(-z)*(twoLead z-triple z/5760)

def BoundOne (z w : ℂ) := ‖w-modelOne z‖ ≤ ‖four z‖/(720*(z.re+3))
def BoundTwo (z w : ℂ) := ‖w-modelTwo z‖ ≤ ‖four z‖/(5760*(z.re+3))

private theorem componentBound {z : ℂ} {a b c : ℝ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ a)
    (h2 : 0 ≤ z.im) (h3 : z.im ≤ b) (hc : 0 ≤ c) (hh : a*a+b*b ≤ c*c) : ‖z‖ ≤ c := by
  have hsq := Complex.sq_norm z
  rw [Complex.normSq_apply] at hsq
  nlinarith [mul_self_le_mul_self h0 h1, mul_self_le_mul_self h2 h3, norm_nonneg z]
private theorem offset {z : ℂ} {t c : ℝ} (n : ℕ) (hx : 0 ≤ z.re) (hx' : z.re ≤ 1)
    (hy : 0 ≤ z.im) (hy' : z.im ≤ t) (hc : 0 ≤ c)
    (hh : (1+(n:ℝ))*(1+n)+t*t ≤ c*c) : ‖z+(n:ℂ)‖ ≤ c := by
  apply componentBound (a:=1+(n:ℝ)) (b:=t) _ _ _ _ hc hh <;> simp <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
private theorem products {z : ℂ} {t a b c d : ℝ} (hx : 0 ≤ z.re) (hx' : z.re ≤ 1)
    (hy : 0 ≤ z.im) (hy' : z.im ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (a' : 1+t*t ≤ a*a) (b' : 4+t*t ≤ b*b) (c' : 9+t*t ≤ c*c) (d' : 16+t*t ≤ d*d) :
    ‖triple z‖ ≤ a*b*c ∧ ‖four z‖ ≤ a*b*c*d := by
  have u0 : ‖z‖ ≤ a := by simpa using offset 0 hx hx' hy hy' ha (by norm_num at *; linarith)
  have u1 : ‖z+1‖ ≤ b := by simpa using offset 1 hx hx' hy hy' hb (by norm_num at *; linarith)
  have u2 : ‖z+2‖ ≤ c := by simpa using offset 2 hx hx' hy hy' hc (by norm_num at *; linarith)
  have u3 : ‖z+3‖ ≤ d := by simpa using offset 3 hx hx' hy hy' hd (by norm_num at *; linarith)
  have p : ‖triple z‖ ≤ a*b*c := by unfold triple; rw [norm_mul,norm_mul]; gcongr
  refine ⟨p,?_⟩
  unfold four; rw [norm_mul]; gcongr

private theorem error_le {z w : ℂ} {B : ℝ} (hx : 0 ≤ z.re) (h : BoundOne z w)
    (hb : ‖four z‖ ≤ B) : ‖w-modelOne z‖ ≤ B/2160 := by
  apply h.trans
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (le_trans (norm_nonneg _) hb) hx]

private theorem triple_re (z : ℂ) : (triple z).re =
    z.re*(z.re+1)*(z.re+2)-3*(z.re+1)*z.im^2 := by
  simp [triple,Complex.mul_re,Complex.mul_im]; ring
private theorem triple_re_le {z : ℂ} (hx : 0 ≤ z.re) (hx' : z.re ≤ 1) : (triple z).re ≤ 6 := by
  rw [triple_re]
  have h : z.re*(z.re+1)*(z.re+2) ≤ 1*(1+1)*(1+2) := by gcongr <;> linarith
  nlinarith [mul_nonneg (show 0 ≤ z.re+1 by linarith) (sq_nonneg z.im)]

theorem regular_low {z w : ℂ} (hx : 0 ≤ z.re) (hx' : z.re ≤ 1) (hy : 0 ≤ z.im)
    (ht : z.im ≤ 3/2) (h : BoundOne z w) : (w-(z-1)⁻¹).re < 13/20 := by
  obtain ⟨h3,h4⟩ := products (a:=2) (b:=5/2) (c:=7/2) (d:=9/2) hx hx' hy ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp := (Complex.re_le_norm (w-modelOne z)).trans (error_le hx h h4)
  have hn := (abs_le.mp ((Complex.abs_re_le_norm (triple z)).trans h3)).1
  simp [modelOne,regularModel,Complex.div_re] at hp
  simp only [Complex.sub_re,Complex.inv_re,Complex.one_re]
  linarith

private theorem pole_lower {z : ℂ} {L : ℝ} (hx : 0 ≤ z.re) (hx' : z.re ≤ 1)
    (hL : 1 ≤ L) (ht : L ≤ z.im) : -(1/(1+L^2)) ≤ ((z-1)⁻¹).re := by
  rw [Complex.inv_re,Complex.normSq_apply]
  simp only [sub_re,sub_im,one_re,one_im,sub_zero]
  have h1 : 0 < z.im := by linarith
  rw [← neg_div, div_le_div_iff₀ (by positivity) (by nlinarith [sq_nonneg (z.re-1),mul_pos h1 h1])]
  have h2 : L^2 ≤ z.im^2 := by nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ L) ht]
  have h3 : 0 ≤ z.re*(L^2-1) := mul_nonneg hx (by nlinarith [sq_nonneg (L-1)])
  nlinarith [sq_nonneg z.re]

private theorem real_lower {z w : ℂ} {L B : ℝ} (hx : 0 ≤ z.re) (hx' : z.re ≤ 1)
    (hL : 1 ≤ L) (ht : L ≤ z.im) (h : BoundOne z w) (hb : ‖four z‖ ≤ B) :
    1/2-1/(1+L^2)-6/720-B/2160 ≤ w.re := by
  have e := (abs_le.mp ((Complex.abs_re_le_norm (w-modelOne z)).trans (error_le hx h hb))).1
  have p := pole_lower hx hx' hL ht
  have q := triple_re_le hx hx'
  simp [modelOne,regularModel] at e
  simp only [Complex.inv_re,Complex.sub_re,Complex.one_re] at p
  linarith
theorem middle_first {z w : ℂ} (hx : 0 ≤ z.re) (hx' : z.re ≤ 1) (ht : 3/2 ≤ z.im)
    (ht' : z.im ≤ 4) (h : BoundOne z w) : 0 < w.re := by
  have hy : 0 ≤ z.im := by linarith
  by_cases h2 : z.im ≤ 2
  · have P := products (a:=3) (b:=3) (c:=4) (d:=5) hx hx' hy h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := real_lower hx hx' (by norm_num) ht h P.2
    norm_num at this; linarith
  · have P := products (a:=17/4) (b:=9/2) (c:=5) (d:=6) hx hx' hy ht'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := real_lower hx hx' (L:=2) (by norm_num) (by linarith) h P.2
    norm_num at this; linarith
private theorem lead_bound {z : ℂ} (hx : 0 ≤ z.re) (hx' : z.re ≤ 1) (ht : 4 ≤ z.im)
    (ht' : z.im ≤ 7) : ‖twoLead z‖ ≤ 2/3 := by
  let D := (z.re-1)^2+z.im^2
  have hD : 16 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (z.re-1), sq_nonneg (z.im-4)]
  have hpos : 0 < D := by linarith
  have hre : (twoLead z).re = 2*(z.re-1)/D+1/2+z.re/24 := by
    norm_num [twoLead,Complex.div_re,Complex.normSq_apply,D,pow_two]
  have him : (twoLead z).im = -(2*z.im/D)+z.im/24 := by
    simp [twoLead,Complex.div_im,Complex.normSq_apply,D,pow_two] <;> ring
  have r0 : -1/8 ≤ 2*(z.re-1)/D := by
    rw [le_div_iff₀ hpos]; nlinarith
  have r1 : 2*(z.re-1)/D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have i0 : 0 ≤ 2*z.im/D := by positivity
  have i1 : 2*z.im/D ≤ 1/2 := by
    rw [div_le_iff₀ hpos]; dsimp [D]; nlinarith [sq_nonneg (z.re-1), sq_nonneg (z.im-4)]
  have hr0 : 0 ≤ (twoLead z).re := by linarith
  have hr1 : (twoLead z).re ≤ 13/24 := by linarith
  have hi0 : -(1/3) ≤ (twoLead z).im := by linarith
  have hi1 : (twoLead z).im ≤ 1/3 := by linarith
  have sq := Complex.sq_norm (twoLead z)
  rw [Complex.normSq_apply] at sq
  nlinarith [mul_self_le_mul_self hr0 hr1,
    mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hi0),norm_nonneg (twoLead z)]

theorem middle_second {z w : ℂ} (hx : 0 ≤ z.re) (hx' : z.re ≤ 1) (ht : 4 ≤ z.im)
    (ht' : z.im ≤ 7) (h : BoundTwo z w) : 0 < w.re := by
  have hy : 0 ≤ z.im := by linarith
  obtain ⟨h3,h4⟩ := products (a:=15/2) (b:=15/2) (c:=8) (d:=9) hx hx' hy ht'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpow : ‖(2:ℂ)^(-z)‖ ≤ 1 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simpa)
  have hinner := norm_sub_le (twoLead z) (triple z/5760)
  rw [norm_div] at hinner
  norm_num at hinner
  have hlead := lead_bound hx hx' ht ht'
  have herr : ‖w-modelTwo z‖ ≤ 4050/17280 := by
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num at h4; linarith
  have hclose : ‖modelTwo z-1‖ ≤ 2/3+450/5760 := by
    simp only [modelTwo,add_sub_cancel_left,norm_mul]
    calc
      _ ≤ 1 * ‖twoLead z - triple z / 5760‖ := by gcongr
      _ ≤ _ := by norm_num at h3; linarith
  have lower := (abs_le.mp ((Complex.abs_re_le_norm (modelTwo z-1)).trans hclose)).1
  have other := (abs_le.mp ((Complex.abs_re_le_norm (w-modelTwo z)).trans herr)).1
  simp only [Complex.sub_re,Complex.one_re] at lower other
  linarith

end StripBounds
end
end

section
open Complex Set MeasureTheory
noncomputable section
namespace StripEM

def b1 (x : ℝ) := x-1/2
def b2 (x : ℝ) := (x^2-x+1/6)/2
def b3 (x : ℝ) := (x^3-3/2*x^2+x/2)/6
def b4 (x : ℝ) := (x^4-2*x^3+x^2-1/30)/24

private lemma deriv₂ (x : ℝ) : HasDerivAt b2 (b1 x) x := by
  unfold b2 b1; convert! ((((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).add_const _).div_const _) using 1 <;> ring
private lemma deriv₃ (x : ℝ) : HasDerivAt b3 (b2 x) x := by
  unfold b3 b2; convert! ((((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (3/2))).add ((hasDerivAt_id x).div_const 2)).div_const 6) using 1 <;> ring
private lemma deriv₄ (x : ℝ) : HasDerivAt b4 (b3 x) x := by
  unfold b4 b3; convert! (((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add (hasDerivAt_pow 2 x)).sub_const (1/30)).div_const 24) using 1 <;> ring

private lemma half₁ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |b1 x| ≤ 1/2 := by
  unfold b1; rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
private lemma quad (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ x*(1-x) ∧ x*(1-x) ≤ 1/4 := by
  exact ⟨mul_nonneg hx.1 (sub_nonneg.mpr hx.2), by nlinarith [sq_nonneg (x-1/2)]⟩
lemma bound₂ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |b2 x| ≤ 1/12 := by
  obtain ⟨h,h'⟩ := quad x hx
  unfold b2; rw [abs_le]; constructor <;> linarith
private lemma bound₃ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |b3 x| ≤ 1 := by
  have h2 : x^2 ≤ 1 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have h3 : x^3 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2)]
  unfold b3; rw [abs_le]; constructor <;> nlinarith [hx.1,hx.2,sq_nonneg x,pow_nonneg hx.1 3]
private lemma bound₄ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |b4 x| ≤ 1/720 := by
  obtain ⟨h,h'⟩ := quad x hx
  have hs := mul_self_le_mul_self h h'
  unfold b4; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x*(1-x))]

def part (N : ℕ) (z : ℂ) := ∑ n ∈ Finset.range N, 1/(n:ℂ)^z
def leading (N : ℕ) (z : ℂ) := part N z + (N:ℂ)^(1-z)/(z-1) + ker z N/2

private theorem start {N : ℕ} (hn : 0 < N) {z : ℂ} (hx : 0 < z.re) (h1 : z ≠ 1) :
    riemannZeta z = leading N z - z * moment N b1 (z+1) := by
  rw [← StripSource.Zeta0EqZeta hn hx h1, StripSource.riemannZeta0, Finset.sum_range_succ]
  have hi : (∫ x in Ioi (N:ℝ), (↑⌊x⌋ + 1/2 - (x:ℂ))/(x:ℂ)^(z+1)) = -moment N b1 (z+1) := by
    rw [moment, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    simp only [den,b1,ker,Int.fract,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_intCast,
      Complex.ofReal_one,Complex.ofReal_ofNat,Complex.cpow_neg,div_eq_mul_inv]
    norm_num <;> ring
  rw [hi]; unfold leading ker part
  push_cast
  rw [Complex.cpow_neg]
  have pole : -(N:ℂ)^(1-z)/(1-z) = (N:ℂ)^(1-z)/(z-1) := by
    rw [show z-1 = -(1-z) by ring, div_neg]; ring
  rw [pole]; ring

theorem second_order {N : ℕ} (hn : 0 < N) {z : ℂ} (hx : 0 < z.re) (h1 : z ≠ 1) :
    riemannZeta z = leading N z + z*ker (z+1) N/12 - z*(z+1)*moment N b2 (z+2) := by
  have h := step hn (by simp; linarith : 1 < (z+1).re) deriv₂ (by unfold b1; fun_prop)
    (by norm_num [b2]) half₁ bound₂
  rw [start hn hx h1,h,show z+1+1=z+2 by ring]
  norm_num [b2]; ring

theorem fourth_order {N : ℕ} (hn : 0 < N) {z : ℂ} (hx : 0 < z.re) (h1 : z ≠ 1) :
    riemannZeta z = leading N z + z*ker (z+1) N/12 - StripBounds.triple z*ker (z+3) N/720 -
      StripBounds.four z*moment N b4 (z+4) := by
  have h := step hn (by simp; linarith : 1 < (z+2).re) deriv₃ (by unfold b2; fun_prop)
    (by norm_num [b3]) bound₂ bound₃
  have h' := step hn (by simp; linarith : 1 < (z+3).re) deriv₄ (by unfold b3; fun_prop)
    (by norm_num [b4]) bound₃ bound₄
  rw [second_order hn hx h1,h,show z+2+1=z+3 by ring,h',show z+3+1=z+4 by ring]
  norm_num [b3,b4,StripBounds.four,StripBounds.triple]; ring

theorem remainder₄ {N : ℕ} (hn : 0 < N) {z : ℂ} (hx : 0 < z.re) :
    ‖moment N b4 (z+4)‖ ≤ 1/720*((N:ℝ)^(-z.re-3)/(z.re+3)) := by
  have e := moment_bound bound₄ (by simp; linarith : 1 < (z+4).re) hn
  rw [show 1-(z+4).re = -z.re-3 by simp; ring, show (z+4).re-1=z.re+3 by simp; ring] at e
  exact e

theorem boundOne {z : ℂ} (hx : 0 < z.re) (h1 : z ≠ 1) : StripBounds.BoundOne z (riemannZeta z) := by
  have h0 : z ≠ 0 := by intro h; subst z; simp at hx
  have h := fourth_order (N:=1) (by decide) hx h1
  have e := remainder₄ (N:=1) (by decide) hx
  have a : riemannZeta z - StripBounds.modelOne z = -StripBounds.four z * moment 1 b4 (z+4) := by
    rw [h]; unfold leading part ker StripBounds.modelOne StripBounds.regularModel
    simp [Complex.zero_cpow h0]; ring
  unfold StripBounds.BoundOne
  rw [a, norm_mul,norm_neg]
  simp at e
  calc
    _ ≤ ‖StripBounds.four z‖*(1/720*(1/(z.re+3))) := by apply mul_le_mul_of_nonneg_left _ (norm_nonneg _); simpa using e
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

private theorem ker_shift (z : ℂ) (k : ℕ) :
    ker (z+(k:ℂ)) 2 = (2:ℂ)^(-z)/(2:ℂ)^k := by
  unfold ker
  push_cast
  rw [neg_add,Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_neg (2:ℂ) (k:ℂ),Complex.cpow_natCast]
  rfl

theorem boundTwo {z : ℂ} (hx : 0 < z.re) (h1 : z ≠ 1) : StripBounds.BoundTwo z (riemannZeta z) := by
  have h0 : z ≠ 0 := by intro h; subst z; simp at hx
  have h := fourth_order (N:=2) (by decide) hx h1
  have e := remainder₄ (N:=2) (by decide) hx
  have poweq : (2:ℂ)^(1-z) = 2*(2:ℂ)^(-z) := by
    rw [sub_eq_add_neg,Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_one]
  have a : riemannZeta z - StripBounds.modelTwo z = -StripBounds.four z * moment 2 b4 (z+4) := by
    rw [h]; unfold leading part
    norm_num only [Nat.cast_ofNat] 
    rw [show ker (z+1) 2 = (2:ℂ)^(-z)/2 by simpa using ker_shift z 1,
        show ker (z+3) 2 = (2:ℂ)^(-z)/8 by convert ker_shift z 3 using 1 <;> norm_num, poweq]
    norm_num [Finset.sum_range_succ,Complex.zero_cpow h0,StripBounds.modelTwo,StripBounds.twoLead,ker] <;> ring
  unfold StripBounds.BoundTwo
  rw [a,norm_mul,norm_neg]
  have ep : (2:ℝ)^(-z.re-3) ≤ 1/8 := by
    calc
      _ ≤ (2:ℝ)^(-3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num
  have ed : 0 < z.re+3 := by linarith
  norm_num only [Nat.cast_ofNat] at e
  calc
    _ ≤ ‖StripBounds.four z‖*(1/720*((2:ℝ)^(-z.re-3)/(z.re+3))) := mul_le_mul_of_nonneg_left e (norm_nonneg _)
    _ ≤ ‖StripBounds.four z‖*(1/720*((1/8)/(z.re+3))) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem zeta_low {z : ℂ} (hx : 0 < z.re) (hx' : z.re < 1) (hy : 0 ≤ z.im) (ht : z.im ≤ 3/2) :
    (riemannZeta z-(z-1)⁻¹).re < 13/20 := by
  exact StripBounds.regular_low hx.le hx'.le hy ht (boundOne hx (by intro h; subst z; simp at hx'))

theorem zeta_mid {z : ℂ} (hx : 0 < z.re) (hx' : z.re < 1) (ht : 3/2 ≤ z.im) (ht' : z.im ≤ 7) :
    0 < (riemannZeta z).re := by
  have h1 : z ≠ 1 := by intro h; subst z; simp at hx'
  by_cases h : z.im ≤ 4
  · exact StripBounds.middle_first hx.le hx'.le ht h (boundOne hx h1)
  · exact StripBounds.middle_second hx.le hx'.le (le_of_not_ge h) ht' (boundTwo hx h1)

end StripEM
end
end

section
open Complex Set Filter ComplexConjugate
open scoped Interval
noncomputable section
namespace StripContour

private theorem reg_conj (z : ℂ) : riemannZeta₀ (conj z) = conj (riemannZeta₀ z) := by
  by_cases h : z=1
  · simp [h]
  · have h' : conj z ≠ 1 := by intro eq; apply h; simpa using congrArg (starRingEnd ℂ) eq
    simp [riemannZeta₀,h,h',riemannZeta_conj]

private theorem primitive_exists : ∃ g : ℂ → ℂ, (∀ z, HasDerivAt g (riemannZeta₀ z) z) ∧
    ∀ z, g (conj z) = conj (g z) := by
  obtain ⟨f,hf⟩ := differentiable_riemannZeta₀.isExactOn_univ
  refine ⟨fun z => (f z+conj (f (conj z)))/2, ?_, ?_⟩
  · intro z
    have h : HasDerivAt (fun w => conj (f (conj w))) (riemannZeta₀ z) z := by
      simpa [Function.comp_def,reg_conj] using (hf (conj z) (mem_univ _)).conj_conj
    convert! ((hf z (mem_univ _)).add h).div_const 2 using 1 <;> ring
  · intro z
    have c : conj (2:ℂ) = 2 := by exact Complex.ext (by norm_num) (by norm_num)
    simp [map_div₀,add_comm,c]

def g : ℂ → ℂ := primitive_exists.choose
theorem dg (z : ℂ) : HasDerivAt g (riemannZeta₀ z) z := primitive_exists.choose_spec.1 z
theorem cg (z : ℂ) : g (conj z) = conj (g z) := primitive_exists.choose_spec.2 z

def P (z : ℂ) := g z + Complex.log (1-z)
def Q (z : ℂ) := g z + Complex.log (z-1)

theorem dP {z : ℂ} (hz : z.re < 1) : HasDerivAt P (riemannZeta z) z := by
  have slit : 1-z ∈ slitPlane := Or.inl (by simp; linarith)
  have ne : z ≠ 1 := by rintro rfl; simp at hz
  have d := (dg z).add (((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)).clog slit)
  convert! d using 1
  change riemannZeta z = riemannZeta₀ z+(0-1)/(1-z)
  rw [riemannZeta_eq_inv_sub_add ne,zero_sub,show 1-z= -(z-1) by ring,neg_div_neg_eq,one_div,add_comm]

theorem dQ {z : ℂ} (hz : z-1 ∈ slitPlane) : HasDerivAt Q (riemannZeta z) z := by
  have ne : z ≠ 1 := by rintro rfl; simp at hz
  convert! (dg z).add (((hasDerivAt_id z).sub_const 1).clog hz) using 1
  rw [riemannZeta_eq_inv_sub_add ne]; simp; ring

theorem Pconj {z : ℂ} (hz : z.re < 1) : P (conj z) = conj (P z) := by
  have slit : 1-z ∈ slitPlane := Or.inl (by simp; linarith)
  simp only [P,cg,map_add]
  rw [← Complex.log_conj _ (slitPlane_arg_ne_pi slit)]
  simp

theorem branch {z : ℂ} (hz : 0 < z.im) : (P z).im = (Q z).im-Real.pi := by
  have e := arg_neg_eq_arg_sub_pi_of_im_pos (x:=z-1) (by simpa)
  simp only [P,Q,add_im,log_im]
  rw [show 1-z = -(z-1) by ring,e]; ring

def pt (x t : ℝ) : ℂ := (x:ℂ)+(t:ℂ)*I
@[simp] theorem pt_re (x t : ℝ) : (pt x t).re = x := by simp [pt]
@[simp] theorem pt_im (x t : ℝ) : (pt x t).im = t := by simp [pt]
@[simp] theorem pt_eta (z : ℂ) : pt z.re z.im = z := by apply Complex.ext <;> simp
@[simp] theorem conj_pt (x t : ℝ) : conj (pt x t) = pt x (-t) := by apply Complex.ext <;> simp

theorem horizontal {x t : ℝ} {f : ℂ → ℂ} {v : ℂ} (h : HasDerivAt f v (pt x t)) :
    HasDerivAt (fun u : ℝ => (f (pt u t)).re) v.re x := by
  have d : HasDerivAt (fun w : ℂ => f (w+(t:ℂ)*I)) v (x:ℂ) := by
    simpa [Function.comp_def,pt] using h.comp (x:ℂ) ((hasDerivAt_id _).add_const ((t:ℂ)*I))
  exact d.real_of_complex

theorem vertical {x t : ℝ} {f : ℂ → ℂ} {v : ℂ} (h : HasDerivAt f v (pt x t)) :
    HasDerivAt (fun u : ℝ => (f (pt x u)).im) v.re t := by
  have d : HasDerivAt (fun w : ℂ => f ((x:ℂ)+w*I)) (v*I) (t:ℂ) := by
    simpa [pt,Function.comp_def] using h.comp (t:ℂ) (((hasDerivAt_id _).mul_const I).const_add (x:ℂ))
  simpa [Function.comp_def,pt] using! imCLM.hasFDerivAt.comp_hasDerivAt t d.comp_ofReal

theorem integral_eq {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    OMA.S_mo_94068.criticalStripIntegral s = P (1-s) - P s := by
  let path (u : ℂ) := s+u*(1-2*s)
  have along (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : (path u).re < 1 := by
    rw [uIcc_of_le (by norm_num)] at hu
    simp [path,Complex.mul_re]
    rcases eq_or_lt_of_le hu.1 with h|h
    · subst u; simpa
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr h1.le),mul_pos h h0]
  have hd : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt (fun y : ℝ => P (path y))
      ((1-2*s)*riemannZeta (path u)) u := by
    intro u hu
    have d := ((dP (along u hu)).comp (u:ℂ) (((hasDerivAt_id _).mul_const (1-2*s)).const_add s)).comp_ofReal
    simpa [path,Function.comp_def,mul_comm] using d
  have hc : ContinuousOn (fun u : ℝ => riemannZeta (path u)) (uIcc 0 1) := by
    intro u hu
    have ne : path u ≠ 1 := by intro eq; have h := along u hu; simp [eq] at h
    have hc : ContinuousAt (fun v : ℝ => path v) u := by dsimp [path]; fun_prop
    exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (g:=riemannZeta) (f:=fun v : ℝ => path v) (differentiableAt_riemannZeta ne).continuousAt hc)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuousOn_const.mul hc).intervalIntegrable
  simpa [OMA.S_mo_94068.criticalStripIntegral,path,show s+(1-2*s)=1-s by ring] using eq

theorem reflected {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (h : OMA.S_mo_94068.criticalStripIntegral s = 0) :
    P (pt s.re s.im) = conj (P (pt (1-s.re) s.im)) := by
  rw [integral_eq h0 h1,sub_eq_zero] at h
  rw [pt_eta,← h,← Pconj (by simp; linarith)]
  congr 1
  apply Complex.ext <;> simp

theorem middle {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (ht : 3/2 ≤ s.im) (ht' : s.im ≤ 7)
    (h : OMA.S_mo_94068.criticalStripIntegral s = 0) : s.re = 1/2 := by
  let f (x : ℝ) := (P (pt x s.im)).re
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) := horizontal (t:=s.im) (x:=x) (dP (by simpa using hx.2))
  have mono : StrictMonoOn f (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hm := interior_subset hx
    change 0 < deriv (fun u : ℝ => (P (pt u s.im)).re) x
    rw [(hd x hm).deriv]
    apply StripEM.zeta_mid <;> simp_all [Set.mem_Ioo]
  have eq : f s.re = f (1-s.re) := by simpa [f] using congrArg Complex.re (reflected h0 h1 h)
  have v := mono.injOn (show s.re ∈ Ioo 0 1 from ⟨h0,h1⟩) (show 1-s.re ∈ Ioo 0 1 from ⟨by linarith,by linarith⟩) eq
  linarith

end StripContour
end
end

section
open Complex Set Filter ComplexConjugate
noncomputable section
namespace StripContour

private theorem arctan_end : (39:ℝ)/40 < Real.arctan (3/2) := by
  have k : 5/26 ≤ Real.arctan (1/5) := by
    have H := (convex_Icc (0:ℝ) (1/5)).mul_sub_le_image_sub_of_le_deriv
      Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn (C:=25/26)
    have g : ∀ x ∈ interior (Icc (0:ℝ) (1/5)), 25/26 ≤ deriv Real.arctan x := by
      intro x hx
      have h := interior_subset hx
      rw [Real.deriv_arctan, le_div_iff₀ (by positivity)]
      nlinarith [mul_self_le_mul_self h.1 h.2]
    have e := H g 0 ⟨by norm_num,by norm_num⟩ (1/5) ⟨by norm_num,by norm_num⟩ (by norm_num)
    norm_num at e ⊢; linarith
  have angle := Real.arctan_add (x:=1) (y:=1/5) (by norm_num)
  norm_num [Real.arctan_one] at angle
  linarith [Real.pi_gt_d2]

private theorem arctan_lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 3/2) :
    13/20*t < Real.arctan t := by
  have conc : ConcaveOn ℝ (Ici 0) Real.arctan := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
    intro x hx y hy hxy
    have hp : 0 ≤ x := interior_subset hx
    simp only [Real.deriv_arctan]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_self_le_mul_self hp hxy])
  obtain ⟨_,chord⟩ := conc
  have eq := chord (show (0:ℝ) ∈ Ici 0 by simp) (show (3/2:ℝ) ∈ Ici 0 by norm_num)
    (a:=1-2*t/3) (b:=2*t/3) (by linarith) (by positivity) (by ring)
  simp only [smul_eq_mul, Real.arctan_zero, mul_zero,zero_add] at eq
  rw [show 2*t/3*(3/2)=t by ring] at eq
  nlinarith [mul_lt_mul_of_pos_left arctan_end ht]

theorem low_im {x t : ℝ} (hx : 0 < x) (hx' : x < 1) (ht : 0 < t) (ht' : t ≤ 3/2) :
    (P (pt x t)).im < 0 := by
  let f (v : ℝ) := (P (pt x v)).im+Real.arctan (v/(1-x))
  have hv : 0 < 1-x := by linarith
  have hd (y : ℝ) : HasDerivAt f (riemannZeta₀ (pt x y)).re y := by
    have d := (vertical (x:=x) (t:=y) (dP (by simpa using hx'))).add
      (((hasDerivAt_id y).div_const (1-x)).arctan)
    convert! d using 1
    have hp := riemannZeta_eq_inv_sub_add (s:=pt x y) (by intro e; have := congrArg Complex.re e; simp at this; linarith)
    simp only [hp,add_re,Complex.inv_re,Complex.normSq_apply,sub_re,sub_im,one_re,one_im,pt_re,pt_im,sub_zero]
    dsimp
    have hpos : 0 < (x-1)*(x-1)+y*y := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx'.ne), sq_nonneg y]
    have H : 1+(y/(1-x))^2 = ((x-1)*(x-1)+y*y)/((1-x)^2) := by field_simp; ring
    rw [H]
    field_simp [hv.ne',ne_of_gt hpos] <;> ring
  have c0 : (P (pt x 0)).im = 0 := by
    have e := congrArg Complex.im (Pconj (z:=pt x 0) (by simpa using hx'))
    simp at e; linarith
  have hle : ∀ y ∈ interior (Icc 0 t), deriv f y ≤ 13/20 := by
    intro y hy
    have m := interior_subset hy
    rw [(hd y).deriv,riemannZeta₀,if_neg (show pt x y ≠ 1 by
      intro e; have := congrArg Complex.re e; simp at this; linarith)]
    apply le_of_lt
    apply StripEM.zeta_low <;> simp_all [Set.mem_Icc] <;> linarith
  have h := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (f:=f)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    hle 0 ⟨le_rfl,ht.le⟩ t ⟨ht.le,le_rfl⟩ ht.le
  simp [f,c0] at h
  have a := arctan_lower ht ht'
  have inc : Real.arctan t ≤ Real.arctan (t/(1-x)) := Real.arctan_strictMono.monotone
    ((le_div_iff₀ hv).mpr (by nlinarith [mul_nonneg ht.le hx.le]))
  linarith

theorem low {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (ht : 0 < s.im) (ht' : s.im ≤ 3/2) :
    OMA.S_mo_94068.criticalStripIntegral s ≠ 0 := by
  intro h
  have a := low_im h0 h1 ht ht'
  have b := low_im (x:=1-s.re) (by linarith) (by linarith) ht ht'
  have e := congrArg Complex.im (reflected h0 h1 h)
  simp only [Complex.conj_im] at e
  linarith

theorem real_axis {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (ht : s.im = 0)
    (h : OMA.S_mo_94068.criticalStripIntegral s = 0) : s.re = 1/2 := by
  let f (x : ℝ) := -(P (pt x 0)).re
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) := (horizontal (t:=0) (x:=x) (dP (by simpa using hx.2))).neg
  have mono : StrictMonoOn f (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hm := interior_subset hx
    change 0 < deriv (-(fun u : ℝ => (P (pt u 0)).re)) x
    rw [(hd x hm).deriv]
    have e := StripEM.zeta_low (z:=pt x 0) (by simpa using hm.1) (by simpa using hm.2) (by simp) (by norm_num)
    have hne : x-1 ≠ 0 := sub_ne_zero.mpr hm.2.ne
    have inv : (x-1)⁻¹ ≤ -1 := by
      rw [show x-1 = -(1-x) by ring, inv_neg, neg_le_neg_iff, ← one_div,le_div_iff₀ (by linarith [hm.2])]
      linarith [hm.1]
    have er : ((pt x 0-1)⁻¹).re = (x-1)⁻¹ := by
      have e : (pt x 0 - 1) = ((x-1:ℝ):ℂ) := by simp [pt]
      exact (congrArg (fun w : ℂ => w⁻¹.re) e).trans (by rw [← Complex.ofReal_inv]; rfl)
    rw [sub_re,er] at e
    linarith
  have eq : f s.re = f (1-s.re) := by
    have e := congrArg Complex.re (reflected h0 h1 h)
    simp only [conj_re,ht] at e; exact congrArg Neg.neg e
  have v := mono.injOn (show s.re ∈ Ioo 0 1 from ⟨h0,h1⟩) (show 1-s.re ∈ Ioo 0 1 from ⟨by linarith,by linarith⟩) eq
  linarith

end StripContour
end
end

section
open Complex Set
noncomputable section
namespace StripEM

/-- A relative error bound for a partial Dirichlet sum. -/
theorem relative {N : ℕ} (hn : 0 < N) {z : ℂ} (hx : 0 < z.re) (h1 : z ≠ 1) :
    ‖riemannZeta z - part N z‖ ≤ (N:ℝ)^(-z.re) *
      (N/‖z-1‖ + 1/2 + ‖z‖/(12*N) + ‖z‖*‖z+1‖/(12*N*(z.re+1))) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  let W := (N:ℝ)^(-z.re)
  have hW : 0 ≤ W := Real.rpow_nonneg hN.le _
  have m := moment_bound bound₂ (by simp; linarith : 1 < (z+2).re) hn
  rw [show 1-(z+2).re = -z.re-1 by simp; ring,show (z+2).re-1=z.re+1 by simp; ring,
    Real.rpow_sub_one hN.ne'] at m
  have hc (s : ℂ) : ‖(N:ℂ)^s‖ = (N:ℝ)^s.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hN _
  have k0 : ‖ker z N‖ = W := by unfold ker W; rw [Complex.norm_cpow_eq_rpow_re_of_pos hN,neg_re]
  have k1 : ‖ker (z+1) N‖ = W/N := by
    unfold ker W; rw [Complex.norm_cpow_eq_rpow_re_of_pos hN,show (-(z+1)).re = -z.re-1 by simp; ring,Real.rpow_sub_one hN.ne']
  have pp : ‖(N:ℂ)^(1-z)‖ = W*N := by
    rw [hc,show (1-z).re = -z.re+1 by simp; ring, Real.rpow_add_one hN.ne']
  let a := (N:ℂ)^(1-z)/(z-1)
  let b := ker z N/2
  let c := z*ker (z+1) N/12
  let d := z*(z+1)*moment N b2 (z+2)
  have eq : riemannZeta z-part N z = a+b+c-d := by rw [second_order hn hx h1]; unfold leading a b c d; ring
  have v : ‖a+b+c-d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
    linarith [norm_sub_le (a+b+c) d, norm_add_le (a+b) c, norm_add_le a b]
  rw [eq]; apply v.trans
  dsimp only [a,b,c,d]; simp only [norm_div,norm_mul,pp,k0,k1]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ _ + _ + _ + ‖z‖*‖z+1‖*(1/12*(W/N/(z.re+1))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left m (by positivity)) _
    _ = _ := by dsimp [W]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

private theorem high_factors {z : ℂ} (hx : 0 < z.re) (hx' : z.re ≤ 2) (ht : 7 ≤ z.im) :
    ‖z‖ ≤ 11*z.im/10 ∧ ‖z+1‖ ≤ 11*z.im/10 := by
  have hp : 0 ≤ z.im := by linarith
  have hsq : 49 ≤ z.im*z.im := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 7) ht]
  have ss (a : ℂ) (h₁ : 0 ≤ a.re) (h₂ : a.re ≤ 3) (h₃ : a.im = z.im) : ‖a‖ ≤ 11*z.im/10 := by
    have e := Complex.sq_norm a
    rw [Complex.normSq_apply,h₃] at e
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 11*z.im/10) h, mul_self_le_mul_self h₁ h₂]
  exact ⟨ss z hx.le (by linarith) rfl, ss (z+1) (by simp; linarith) (by simp; linarith) (by simp)⟩

theorem high_relative {N : ℕ} {z : ℂ} (hx : 0 < z.re) (hx' : z.re ≤ 2) (ht : 7 ≤ z.im)
    (hN : z.im/2 ≤ N) (hN' : (N:ℝ) ≤ z.im/2+1) :
    ‖riemannZeta z-part N z‖ ≤ (N:ℝ)^(-z.re)*(4/3+z.im/4) := by
  have h₀ : 0 < (N:ℝ) := by linarith
  have ht₀ : 0 < z.im := by linarith
  have ne : z ≠ 1 := by rintro rfl; norm_num at ht
  obtain ⟨za,zb⟩ := high_factors hx hx' ht
  have den : z.im ≤ ‖z-1‖ := by simpa using Complex.im_le_norm (z-1)
  have dd := ht₀.trans_le den
  have hA : (N:ℝ)/‖z-1‖ ≤ 9/14 := by rw [div_le_iff₀ dd]; linarith
  have hB : ‖z‖/(12*N) ≤ 11/60 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hC : ‖z‖*‖z+1‖/(12*N*(z.re+1)) ≤ 121*z.im/600 := by
    rw [div_le_iff₀ (by positivity)]
    have w := mul_le_mul za zb (norm_nonneg _) (by positivity)
    have u : z.im*z.im/2 ≤ z.im*N := by nlinarith [mul_le_mul_of_nonneg_left hN ht₀.le]
    nlinarith [mul_nonneg (mul_nonneg ht₀.le h₀.le) hx.le]
  apply (relative (by exact_mod_cast h₀) hx ne).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h₀.le _)
  linarith

end StripEM
end
end

section
open Complex Set
noncomputable section
namespace StripContour

def atom (n : ℕ) (z : ℂ) := (n:ℂ)^(-z)/(Real.log n:ℂ)
def poly (n : ℕ) (z : ℂ) := z - ∑ k ∈ Finset.range n, if 2 ≤ k then atom k z else 0

theorem poly_two (z : ℂ) : poly 2 z = z := by simp [poly,Finset.sum_range_succ]
theorem poly_step (z : ℂ) {n : ℕ} (hn : 2 ≤ n) : poly (n+1) z = poly n z - atom n z := by
  simp [poly,Finset.sum_range_succ,hn]; ring

theorem datom {n : ℕ} (hn : 2 ≤ n) (z : ℂ) : HasDerivAt (atom n) (-((n:ℂ)^(-z))) z := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have hl : (Real.log n : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hp).ne'
  convert! (((hasDerivAt_id z).neg.const_cpow (c:=(n:ℂ)) (Or.inl nz)).div_const (Real.log n : ℂ)) using 1
  rw [← Complex.natCast_log]; dsimp; field_simp

theorem dpoly {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (poly n) (StripEM.part n z) z := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [funext poly_two]
    have pe : StripEM.part 2 z = 1 := by simp [StripEM.part, Finset.sum_range_succ,Complex.zero_cpow hz]
    rw [pe]; exact hasDerivAt_id z
  | succ n hn ih =>
    rw [show poly (n+1) = fun s => poly n s - atom n s by funext; apply poly_step _ hn]
    convert! ih.sub (datom hn z) using 1
    simp [StripEM.part,Finset.sum_range_succ,Complex.cpow_neg]

theorem norm_atom {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    ‖atom n z‖ = (n:ℝ)^(-z.re)/Real.log n := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  rw [atom,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.log_pos hp)]
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < (n:ℝ)),neg_re]

theorem poly_real {n : ℕ} (hn : 2 ≤ n) (x : ℝ) : (poly n (pt x 0)).im = 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp [poly_two]
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have atomReal : atom n (pt x 0) = (((n:ℝ)^(-x)/Real.log n : ℝ):ℂ) := by
      simp only [atom,pt,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_div,Complex.ofReal_cpow hp.le,Complex.ofReal_neg,Complex.ofReal_natCast]
    rw [poly_step _ hn,sub_im,ih,atomReal,Complex.ofReal_im,sub_zero]

theorem complementary_weights {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    a^(-x) + a^(-(1-x)) ≤ 1+1/a := by
  have pos : 0 < a := by linarith
  have h₁ : a^(-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
  have h₂ : a^(-(1-x)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
  have e : a^(-x)*a^(-(1-x)) = 1/a := by
    rw [← Real.rpow_add pos,show -x+ -(1-x) = -1 by ring,Real.rpow_neg_one,one_div]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem four_log {n : ℕ} (hn : 4 ≤ n) : (4:ℝ)/3 ≤ Real.log n := by
  have e := Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ) ≤ n by exact_mod_cast hn)
  have e₂ : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring
  linarith [Real.log_two_gt_d9]

private theorem pair_atom {n : ℕ} (hn : 2 ≤ n) {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ‖atom n (pt x t)‖ + ‖atom n (pt (1-x) t)‖ ≤ (1+1/n)/Real.log n := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  rw [norm_atom hn,norm_atom hn,pt_re,pt_re,← add_div]
  exact div_le_div_of_nonneg_right (complementary_weights hn'.le hx hx') (Real.log_pos hn').le

theorem pair_poly {n : ℕ} (hn : 4 ≤ n) {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2*t-(n-5/12 : ℝ) ≤ (poly n (pt x t)).im+(poly n (pt (1-x) t)).im := by
  have change (k : ℕ) (hk : 2 ≤ k) :
      (poly k (pt x t)).im+(poly k (pt (1-x) t)).im - (1+1/k)/Real.log k ≤
        (poly (k+1) (pt x t)).im+(poly (k+1) (pt (1-x) t)).im := by
    rw [poly_step _ hk,poly_step _ hk,sub_im,sub_im]
    linarith [pair_atom (t:=t) hk hx hx',Complex.im_le_norm (atom k (pt x t)),Complex.im_le_norm (atom k (pt (1-x) t))]
  induction n, hn using Nat.le_induction with
  | base =>
    have h₂ := change 2 (by decide)
    have h₃ := change 3 (by decide)
    simp only [poly_two,pt_im,Nat.cast_ofNat] at h₂ h₃ ⊢
    have b₂ : (1+1/2)/Real.log 2 ≤ 9/4 := by rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_gt_d9]
    have b₃ : (1+1/3)/Real.log 3 ≤ 4/3 := by rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_three_gt_d9]
    norm_num at h₂ h₃ ⊢; linarith
  | succ n hn ih =>
    have nx : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hl := four_log hn
    have v : (1:ℝ)/n ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) nx
    have b : (1+1/n)/Real.log n ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < Real.log n)]; linarith
    have H := change n (by omega)
    push_cast; linarith

end StripContour
end
end

section
open Complex Set
noncomputable section
namespace StripContour

private theorem norm_pt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖pt x y‖ ≤ x+y := by
  have e := norm_add_le (x:ℂ) ((y:ℂ)*I)
  simpa [pt,norm_mul,Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy] using e

private theorem right_relative {M : ℕ} {v t : ℝ} (hv : 0 ≤ v) (hvt : v ≤ t) (hM : 3+t ≤ M) :
    ‖riemannZeta (pt 2 v) - StripEM.part M (pt 2 v)‖ ≤ 2/M := by
  let z := pt 2 v
  have re : z.re = 2 := pt_re _ _
  have M0 : 0 < (M:ℝ) := by linarith
  have pos : 0 < M := by exact_mod_cast M0
  have nz : z ≠ 1 := by intro e; simp [e] at re
  have e := StripEM.relative pos (show 0 < z.re by rw [re]; norm_num) nz
  have a : ‖z‖ ≤ M := (norm_pt (by norm_num : (0:ℝ) ≤ 2) hv).trans (by linarith)
  have b : ‖z+1‖ ≤ M := by
    have eq : z+1 = pt 3 v := by apply Complex.ext <;> norm_num [z]
    rw [eq]; exact (norm_pt (by norm_num) hv).trans (by linarith)
  have d : 1 ≤ ‖z-1‖ := by have e := Complex.re_le_norm (z-1); rw [sub_re,re,one_re] at e; linarith
  have A : (M:ℝ)/‖z-1‖ ≤ M := by rw [div_le_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_left d M0.le]
  have B : ‖z‖/(12*M) ≤ 1/12 := by rw [div_le_iff₀ (by positivity)]; linarith
  have C : ‖z‖*‖z+1‖/(12*M*(z.re+1)) ≤ M/36 := by
    rw [re, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul a b (norm_nonneg _) M0.le]
  apply e.trans
  have factor : (M:ℝ)/‖z-1‖+1/2+‖z‖/(12*M)+‖z‖*‖z+1‖/(12*M*(z.re+1)) ≤ 2*M := by linarith
  apply (mul_le_mul_of_nonneg_left factor (Real.rpow_nonneg M0.le _)).trans
  rw [re, Real.rpow_neg M0.le]; norm_num
  field_simp; ring_nf; rfl

private theorem right_at_zero : (Q (pt 2 0)).im = 0 := by
  have e := congrArg Complex.im (cg (pt 2 0))
  simp at e
  simp [Q,pt,show (2:ℂ)-1=1 by norm_num] at e ⊢
  linarith

private theorem right_finite {M : ℕ} {t : ℝ} (ht : 0 < t) (hM : 3+t ≤ M) :
    -(2/(M:ℝ))*t ≤ (Q (pt 2 t)).im-(poly M (pt 2 t)).im := by
  let f (v : ℝ) := (Q (pt 2 v)).im-(poly M (pt 2 v)).im
  have M2 : 2 ≤ M := by exact_mod_cast (show (2:ℝ) ≤ M by linarith)
  have hd (v : ℝ) : HasDerivAt f ((riemannZeta (pt 2 v)).re-(StripEM.part M (pt 2 v)).re) v := by
    have nz : pt 2 v ≠ 0 := by intro e; have h := congrArg Complex.re e; norm_num at h
    have dl := vertical (t:=v) (x:=2) (dQ (Or.inl (by simp)))
    exact dl.sub (vertical (dpoly M2 nz))
  have bound (v : ℝ) (hv : v ∈ interior (Icc 0 t)) : -(2/(M:ℝ)) ≤ deriv f v := by
    have m := interior_subset hv
    have e := abs_le.mp ((Complex.abs_re_le_norm (riemannZeta (pt 2 v)-StripEM.part M (pt 2 v))).trans (right_relative m.1 m.2 hM))
    rw [(hd v).deriv]; exact e.1
  have e := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv (f:=f)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    bound 0 ⟨le_rfl,ht.le⟩ t ⟨ht.le,le_rfl⟩ ht.le
  simpa [f,right_at_zero,poly_real M2] using e

private theorem tail_atom {N k : ℕ} (hN : 4 ≤ N) (hk : N ≤ k) (t : ℝ) :
    ‖atom k (pt 2 t)‖ ≤ (1/((k:ℝ)-1)-1/k)/Real.log N := by
  have nx : (4:ℝ) ≤ N := by exact_mod_cast hN
  have kx : (N:ℝ) ≤ k := by exact_mod_cast hk
  have lN := four_log hN
  have lk := Real.log_le_log (by linarith : 0 < (N:ℝ)) kx
  have k0 : 0 < (k:ℝ) := by linarith
  rw [norm_atom (by omega),pt_re, Real.rpow_neg k0.le]
  norm_num only [Real.rpow_ofNat]
  have e : ((k:ℝ)^2)⁻¹ ≤ 1/(k-1)-1/k := by
    have kp : 0 < (k:ℝ)-1 := by linarith
    rw [le_sub_iff_add_le, le_div_iff₀ kp]; field_simp; nlinarith
  exact (div_le_div_of_nonneg_left (by positivity) (by linarith) lk).trans (div_le_div_of_nonneg_right e (by linarith))

theorem right_compare {N M : ℕ} (hN : 4 ≤ N) (hM : N ≤ M) (t : ℝ) :
    (poly N (pt 2 t)).im - (1/((N:ℝ)-1)-1/(M-1))/Real.log N ≤ (poly M (pt 2 t)).im := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have a := (Complex.im_le_norm (atom k (pt 2 t))).trans (tail_atom hN hk t)
    rw [poly_step _ (by omega), sub_im]
    have ls : ((k+1:ℕ):ℝ)-1 = k := by push_cast; ring
    rw [ls]
    linarith [show (1/((N:ℝ)-1)-1/k)/Real.log N = (1/((N:ℝ)-1)-1/(k-1))/Real.log N+
      (1/((k:ℝ)-1)-1/k)/Real.log N by ring]

theorem right_boundary {N : ℕ} (hN : 4 ≤ N) {t : ℝ} (ht : 7 ≤ t) :
    -(1/4+1/100:ℝ) ≤ (Q (pt 2 t)).im-(poly N (pt 2 t)).im := by
  obtain ⟨M,hM⟩ := exists_nat_ge ((N:ℝ)+201*t+4)
  have nx : (4:ℝ) ≤ N := by exact_mod_cast hN
  have mx : 0 < (M:ℝ) := by linarith
  have Mge : N ≤ M := by exact_mod_cast (show (N:ℝ) ≤ M by linarith)
  have r := right_finite (M:=M) (t:=t) (by linarith) (by linarith)
  have q := right_compare hN Mge t
  have e : (2/(M:ℝ))*t ≤ 1/100 := by rw [div_mul_eq_mul_div,div_le_iff₀ mx]; linarith
  have l := four_log hN
  have b₁ : 1/((N:ℝ)-1) ≤ 1/3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have b : (1/((N:ℝ)-1)-1/(M-1))/Real.log N ≤ 1/4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 1/((M:ℝ)-1) := by apply div_nonneg (by norm_num); linarith
    linarith
  linarith

end StripContour
end
end

section
open Complex Set Filter ComplexConjugate
noncomputable section
namespace StripContour

private theorem horizontal_im {x t : ℝ} {f : ℂ → ℂ} {v : ℂ} (h : HasDerivAt f v (pt x t)) :
    HasDerivAt (fun u : ℝ => (f (pt u t)).im) v.im x := by
  have d : HasDerivAt (fun w : ℂ => f (w+(t:ℂ)*I)) v (x:ℂ) := by
    simpa [pt,Function.comp_def] using h.comp (x:ℂ) ((hasDerivAt_id _).add_const ((t:ℂ)*I))
  simpa [pt,Function.comp_def] using! imCLM.hasFDerivAt.comp_hasDerivAt x d.comp_ofReal

private theorem travel {N : ℕ} (hN : 4 ≤ N) {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 2) (ht : 7 ≤ t)
    (hlo : t/2 ≤ N) (hhi : (N:ℝ) ≤ t/2+1) :
    (poly N (pt x t)).im - (1/4+1/100) - (4/3+t/4)*(N:ℝ)^(-x)/Real.log N ≤ (Q (pt x t)).im := by
  let D := 4/3+t/4
  let f (u : ℝ) := (Q (pt u t)).im - (poly N (pt u t)).im + D*(N:ℝ)^(-u)/Real.log N
  have nx : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hl := four_log hN
  have lpos : 0 < Real.log N := by linarith
  have hd (u : ℝ) : HasDerivAt f (((riemannZeta (pt u t)).im-(StripEM.part N (pt u t)).im) - D*(N:ℝ)^(-u)) u := by
    have nz : pt u t ≠ 0 := by intro e; have h := congrArg Complex.im e; simp at h; linarith
    have slit : pt u t-1 ∈ slitPlane := Or.inr (by simp; linarith)
    have dw := (((hasDerivAt_id u).neg.const_rpow hpos).const_mul D).div_const (Real.log N)
    convert! ((horizontal_im (dQ slit)).sub (horizontal_im (dpoly (by omega : 2 ≤ N) nz))).add dw using 1
    dsimp; field_simp; ring
  have dneg (u : ℝ) (hu : u ∈ interior (Icc x 2)) : deriv f u ≤ 0 := by
    have m := interior_subset hu
    have e := StripEM.high_relative (z:=pt u t) (N:=N) (by simp; linarith [m.1]) (by simpa using m.2)
      (by simpa using ht) (by simpa using hlo) (by simpa using hhi)
    have b := (Complex.im_le_norm (riemannZeta (pt u t)-StripEM.part N (pt u t))).trans e
    rw [(hd u).deriv]; simp only [sub_im,pt_im,pt_re] at b; dsimp [D]; linarith
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc x 2)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt) dneg
  have e := anti (show x ∈ Icc x 2 from ⟨le_rfl,hx'⟩) (show (2:ℝ) ∈ Icc x 2 from ⟨hx',le_rfl⟩) hx'
  have r := right_boundary hN ht
  have q : 0 ≤ D*(N:ℝ)^(-(2:ℝ))/Real.log N := by dsimp [D]; positivity
  dsimp [f,D] at e q; linarith

theorem high {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (ht : 7 ≤ s.im) :
    OMA.S_mo_94068.criticalStripIntegral s ≠ 0 := by
  let N := ⌈s.im/2⌉₊
  have hlo : s.im/2 ≤ N := Nat.le_ceil _
  have hhi : (N:ℝ) ≤ s.im/2+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ s.im/2)).le
  have hN : 4 ≤ N := by
    by_contra! hh
    have h3 : (N:ℝ) ≤ 3 := by exact_mod_cast (show N ≤ 3 by omega)
    linarith
  let x := s.re
  let t := s.im
  let D := 4/3+t/4
  have a := travel (x:=x) hN h0 (by dsimp [x]; linarith) ht hlo hhi
  have b := travel (x:=1-x) hN (by dsimp [x]; linarith) (by dsimp [x]; linarith) ht hlo hhi
  have c := pair_poly (t:=t) hN h0.le h1.le
  have n4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have l := four_log hN
  have w := complementary_weights (a:=(N:ℝ)) (by linarith) h0.le h1.le
  have w' : (N:ℝ)^(-x)+(N:ℝ)^(-(1-x)) ≤ Real.log N := by
    have v : (1:ℝ)/N ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) n4
    dsimp [x]; linarith
  have D0 : 0 ≤ D := by dsimp [D,t]; linarith
  have W : D*(N:ℝ)^(-x)/Real.log N + D*(N:ℝ)^(-(1-x))/Real.log N ≤ D := by
    rw [← add_div, ← mul_add,div_le_iff₀ (by linarith)]; exact mul_le_mul_of_nonneg_left w' D0
  intro hz
  have ref := congrArg Complex.im (reflected h0 h1 hz)
  simp only [conj_im] at ref
  have br1 := branch (z:=pt x t) (by simp [t]; linarith)
  have br2 := branch (z:=pt (1-x) t) (by simp [t]; linarith)
  dsimp [x,t,D] at a b c W br1 br2
  linarith [Real.pi_lt_d4]

theorem nonnegative_case {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (ht : 0 ≤ s.im)
    (hz : OMA.S_mo_94068.criticalStripIntegral s = 0) : s.re = 1/2 := by
  rcases ht.eq_or_lt with z|pos
  · exact real_axis h0 h1 z.symm hz
  by_cases L : s.im ≤ 3/2
  · exact (low h0 h1 pos L hz).elim
  by_cases H : 7 ≤ s.im
  · exact (high h0 h1 H hz).elim
  exact middle h0 h1 (le_of_not_ge L) (le_of_not_ge H) hz

theorem solution {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : OMA.S_mo_94068.criticalStripIntegral s = 0) : s.re = 1/2 := by
  by_cases ht : 0 ≤ s.im
  · exact nonnegative_case h0 h1 ht hz
  apply nonnegative_case (s:=conj s) (by simpa using h0) (by simpa using h1) (by simp; linarith)
  rw [integral_eq (by simpa using h0) (by simpa using h1),sub_eq_zero]
  have h := sub_eq_zero.mp ((integral_eq h0 h1).symm.trans hz)
  rw [show 1-conj s = conj (1-s) by simp, Pconj (by simp; linarith),Pconj h1,h]

end StripContour
end
end

theorem OMA.solution : type_of% @OMA.S_mo_94068.main := by
  intro s hs hz
  exact StripContour.solution hs.1 hs.2 hz
