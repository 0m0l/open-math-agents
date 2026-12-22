import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1.H3 states the same proposition as OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H1_R1.H3,
-- solved in proofs/DensityHypothesis.guth_maynard_zero_density.R1.H1.R1.H3.lean (LTS 8294e43). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8294e43586abe3ae02ada5f78e696de19b9eb76e/proofs/DensityHypothesis.guth_maynard_zero_density.R1.H1.R1.H3.lean (via LTS Wiki)

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H1.R1.H3: hypothesis H3 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H1.R1
-- Credit: @jarrettbranch
-- adapted from work/density/H3.lean (all original credit comments below are kept).
-- H3 := ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y → ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 → 1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ + C * Y ^ (1 / 2 - ρ.re) * ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im), ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖

/-!
# H3: zero detection with the mollifier `M_X(s) = ∑_{n ≤ X} μ(n) n^{-s}`

Step `DensityHypothesis.guth_maynard_zero_density.R1.H1.R1.H3` (see `work/density/BLUEPRINT.md`, §1.3, §3.3).

Proof: Gaussian Mellin kernel `e^{w²}/w` applied to `ζ(ρ+w) M_X(ρ+w) Y^w`. Since `ζ(ρ) = 0` the pole at
`w = 0` is removable (`dslope`). Shift the line `Re(ρ+w) = 5/2` to `Re(ρ+w) = 1/2`; the pole of `ζ` at
`ρ + w = 1` is bounded crudely by the sup of the integrand on a small box (no residue computation).
On the right line the Dirichlet series `ζ M_X = ∑ a_X(n) n^{-s}` (`a_X = 1 ⍟ μ·1_{≤X}`) and the Mellin
formula give `∑ a_X(n) n^{-ρ} V(n/Y)`, with `a_X(1) = 1`, `a_X(n) = 0` for `1 < n ≤ X`, `|a_X(n)| ≤ d(n)`.
The left line is bounded by the window integral plus Gaussian tails.

Copied material (credits kept below):
* the Euler–Maclaurin representation of `ζ` and the bound `norm_riemannZeta_le_of_re_pos`
  (PrimeNumberTheoremAnd port, via `work/afe/B4.lean` / `B2.lean`, originally from
  `proofs/DensityHypothesis.guth_maynard_zero_density.R2.H1.lean`);
* the Gaussian Mellin transform `mellin_pos` (`work/afe/A.lean`);
* `Vfun` and its bounds (`work/afe/B1.lean`, `work/afe/C1.lean`);
* `strip_identity` and the term-wise Mellin computation `B3_aux` (`work/afe/B1.lean`), adapted.
-/



/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
namespace Complex

end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

end
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

abbrev HolomorphicOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := DifferentiableOn ℂ f s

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
section
open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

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

end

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
section
open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]

lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]

noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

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
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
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

open MeasureTheory

lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory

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
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

open MeasureTheory

lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory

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

open MeasureTheory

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

open MeasureTheory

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
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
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

open MeasureTheory

open MeasureTheory

open MeasureTheory

open MeasureTheory

end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23

namespace RvM

theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hint := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ
  rw [re_add_im] at hint
  simp only [Nat.cast_one, Real.one_rpow] at hint
  rw [← Zeta0EqZeta (N := 1) one_pos hσ hs]
  simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add]
  set J := ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (s + 1) with hJ
  calc ‖(1 : ℂ) + -1 / (1 - s) + -1 / 2 + s * J‖
      = ‖(1 / 2 : ℂ) + -(1 / (1 - s)) + s * J‖ := by ring_nf
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖-(1 / (1 - s))‖ + ‖s * J‖ := norm_add₃_le
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * ‖J‖ := by
        simp [norm_neg]
    _ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * (1 / s.re) := by gcongr
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by ring

end RvM
end Zeta23
end
end

/-! ## The Gaussian Mellin kernel (copied from `work/afe/A.lean`) -/

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

theorem gauss_line (c L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) =
      (Real.sqrt π : ℂ) * Complex.exp (-(L : ℂ) ^ 2 / 4) := by
  have key : ∀ v : ℝ, ((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L =
      (-1 : ℂ) * (v : ℂ) ^ 2 + (I * (2 * c - L)) * v + (c ^ 2 - c * L) := by
    intro v
    ring_nf
    rw [I_sq]
    ring
  simp_rw [key]
  rw [integral_cexp_quadratic (by norm_num : ((-1 : ℂ)).re < 0)]
  have h1 : ((π : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    norm_num
  rw [h1]
  congr 1
  congr 1
  ring_nf
  rw [I_sq]
  ring

theorem inv_eq_laplace {w : ℂ} (hw : 0 < w.re) :
    ∫ u : ℝ in Set.Ioi 0, Complex.exp (-w * u) = 1 / w := by
  have h := integral_exp_mul_complex_Ioi (a := -w) (by simp; linarith) 0
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
  rw [h]
  simp

theorem norm_integrand (c v L u : ℝ) :
    ‖Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ))‖ =
      Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) * Real.exp (-c * u) := by
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.add_re, Complex.sub_re]
  ring

theorem integrable_prod_integrand {c : ℝ} (hc : 0 < c) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (((c : ℂ) + p.1 * I) ^ 2 -
      ((c : ℂ) + p.1 * I) * ((L + p.2 : ℝ) : ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))) := by
  have hf : Integrable (fun v : ℝ => (Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) : ℝ)) volume := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (c ^ 2 - c * L))
    simpa using this
  have hg : Integrable (fun u : ℝ => Real.exp (-c * u)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hprod := hf.mul_prod hg
  refine hprod.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [norm_integrand]

/-- Mellin transform of the Gaussian kernel, right of the pole. -/
theorem mellin_pos {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I) =
      (Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L + u : ℝ) : ℂ) ^ 2 / 4) := by
  have step1 : ∀ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) /
      ((c : ℂ) + v * I) = ∫ u : ℝ in Set.Ioi 0,
        Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ)) := by
    intro v
    have hre : 0 < ((c : ℂ) + v * I).re := by simp; exact hc
    rw [div_eq_mul_one_div, ← inv_eq_laplace hre, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_integral_swap (integrable_prod_integrand hc L)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only
  rw [gauss_line c (L + u)]

/-! ## The weight `V` (from `work/afe/B1.lean`, bounds from `work/afe/C1.lean`) -/

/-- The smoothing weight `V(y) = (1/(2√π)) ∫_0^∞ exp(-(log y + u)²/4) du`. -/
noncomputable def Vfun (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi 0, Real.exp (-(Real.log y + u) ^ 2 / 4)

/-- Gaussian probability density `e^{-x²/4}/(2√π)`. -/
noncomputable def phi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 4) / (2 * Real.sqrt Real.pi)

lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  have := sqrt_pi_pos
  unfold phi; positivity

lemma integrable_gauss4 : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 4)) := by
  have h := integrable_exp_neg_mul_sq (b := (1/4 : ℝ)) (by norm_num)
  exact h.congr (Eventually.of_forall fun x => congrArg Real.exp (by ring))

lemma integral_gauss4 : ∫ x : ℝ, Real.exp (-x ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
  have h := integral_gaussian (1/4 : ℝ)
  have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / 4)) = fun x => Real.exp (-(1/4) * x ^ 2) := by
    funext x; congr 1; ring
  rw [h1, h, show Real.pi / (1/4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

lemma integrable_phi : Integrable phi := by
  unfold phi; exact integrable_gauss4.div_const _

lemma integral_phi : ∫ x, phi x = 1 := by
  have := sqrt_pi_pos
  unfold phi; rw [integral_div, integral_gauss4]; field_simp

lemma integral_Ioi_shift (g : ℝ → ℝ) (s : ℝ) :
    ∫ u in Set.Ioi (0:ℝ), g (s + u) = ∫ x in Set.Ioi s, g x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x => (Set.Ioi s).indicator g x) s]
  congr 1; funext u
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_mem (show u + s ∈ Set.Ioi s by simp [hu]), add_comm]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_notMem (show u + s ∉ Set.Ioi s by simpa using hu)]

lemma V_eq (y : ℝ) : Vfun y = ∫ x in Set.Ioi (Real.log y), phi x := by
  unfold Vfun phi
  have h := integral_Ioi_shift (fun x => Real.exp (-x ^ 2 / 4)) (Real.log y)
  rw [integral_div, h]
  ring

lemma V_nonneg (y : ℝ) : 0 ≤ Vfun y := by
  rw [V_eq]; exact setIntegral_nonneg measurableSet_Ioi (fun x _ => phi_nonneg x)

lemma V_le_one (y : ℝ) : Vfun y ≤ 1 := by
  rw [V_eq, ← integral_phi]
  exact setIntegral_le_integral integrable_phi (Eventually.of_forall phi_nonneg)

/-- Gaussian tail bound `V(y) ≤ e^{-(log y)²/4}` for `y ≥ 1`. -/
lemma V_le_exp {y : ℝ} (hy : 1 ≤ y) : Vfun y ≤ Real.exp (-(Real.log y) ^ 2 / 4) := by
  unfold Vfun
  have hA0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hmono : ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4) ≤
      ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y) ^ 2 / 4) * Real.exp (-u ^ 2 / 4) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => (Real.exp_pos _).le)
      (integrable_gauss4.integrableOn.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    show Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hu' : 0 < u := hu
    nlinarith [mul_nonneg hA0 hu'.le]
  have hI : ∫ u in Set.Ioi (0:ℝ), Real.exp (-u ^ 2 / 4) ≤ 2 * Real.sqrt Real.pi := by
    rw [← integral_gauss4]
    exact setIntegral_le_integral integrable_gauss4
      (Eventually.of_forall fun u => (Real.exp_pos _).le)
  rw [integral_const_mul] at hmono
  have hpos := sqrt_pi_pos
  calc 1 / (2 * Real.sqrt Real.pi) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)
      ≤ 1 / (2 * Real.sqrt Real.pi) *
          (Real.exp (-(Real.log y) ^ 2 / 4) * (2 * Real.sqrt Real.pi)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hmono.trans (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le)
    _ = Real.exp (-(Real.log y) ^ 2 / 4) := by field_simp

/-- `V(1/Y) = 1 - V(Y)`. -/
lemma V_inv {Y : ℝ} (_hY : 0 < Y) : Vfun (1 / Y) = 1 - Vfun Y := by
  rw [V_eq, V_eq, one_div, Real.log_inv, ← integral_phi]
  have hi := integrable_phi
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := -Real.log Y) hi.integrableOn hi.integrableOn
  have h2 : ∫ x in Set.Iic (-Real.log Y), phi x = ∫ x in Set.Ioi (Real.log Y), phi x := by
    rw [← integral_comp_neg_Ioi]
    congr 1; funext x; unfold phi; ring_nf
  linarith

/-! ## The strip identity (from `work/afe/B1.lean`, with general vertical lines) -/

theorem strip_identity (f : ℂ → ℂ) (xl xr p a b : ℝ) (hb : b < p) (ha : p < a)
    (hdiff : ∀ w : ℂ, w.im ≠ p → DifferentiableAt ℂ f w)
    (hR : Integrable (fun v : ℝ => f (xr + v * I)))
    (hL : Integrable (fun v : ℝ => f (xl + v * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in xl..xr, f (x + T * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in xl..xr, f (x + T * I)) atBot (𝓝 0)) :
    I * ((∫ v : ℝ, f (xr + v * I)) - ∫ v : ℝ, f (xl + v * I)) =
      (∫ x in xl..xr, f (x + b * I)) - (∫ x in xl..xr, f (x + a * I)) +
        I * ∫ y in b..a, (f (xr + y * I) - f (xl + y * I)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, D = fun y : ℝ => f (xr + y * I) - f (xl + y * I) := ⟨_, rfl⟩
  have hDi : Integrable D := by rw [hD]; exact hR.sub hL
  have hrect : ∀ y0 y1 : ℝ, y0 ≤ y1 → (y1 < p ∨ p < y0) →
      I * ∫ y in y0..y1, D y =
        (∫ x in xl..xr, f (x + y1 * I)) - ∫ x in xl..xr, f (x + y0 * I) := by
    intro y0 y1 hy hp
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨xl, y0⟩ ⟨xr, y1⟩
      (by
        intro w hw
        have h2 : w.im ∈ Set.uIcc y0 y1 := hw.2
        rw [Set.uIcc_of_le hy] at h2
        apply (hdiff w _).differentiableWithinAt
        rcases hp with hp | hp
        · exact ne_of_lt (by linarith [h2.2])
        · exact ne_of_gt (by linarith [h2.1]))
    dsimp only at hC
    have hR' : IntervalIntegrable (fun y : ℝ => f (xr + y * I)) volume y0 y1 :=
      hR.intervalIntegrable
    have hL' : IntervalIntegrable (fun y : ℝ => f (xl + y * I)) volume y0 y1 :=
      hL.intervalIntegrable
    rw [hD, intervalIntegral.integral_sub hR' hL']
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have hup : I * ∫ y in Set.Ioi a, D y = -(∫ x in xl..xr, f (x + a * I)) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (I * ∫ y in Set.Ioi a, D y)) :=
      (intervalIntegral_tendsto_integral_Ioi a hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (0 - ∫ x in xl..xr, f (x + a * I))) := by
      refine (htop.sub_const _).congr' ?_
      filter_upwards [eventually_ge_atTop a] with T hT
      exact (hrect a T hT (Or.inr ha)).symm
    rw [tendsto_nhds_unique h1 h2, zero_sub]
  have hdown : I * ∫ y in Set.Iic b, D y = ∫ x in xl..xr, f (x + b * I) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 (I * ∫ y in Set.Iic b, D y)) :=
      (intervalIntegral_tendsto_integral_Iic b hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 ((∫ x in xl..xr, f (x + b * I)) - 0)) := by
      refine (hbot.const_sub _).congr' ?_
      filter_upwards [eventually_le_atBot b] with T hT
      exact (hrect T b hT (Or.inl hb)).symm
    rw [tendsto_nhds_unique h1 h2, sub_zero]
  have hsplit : ∫ v : ℝ, D v =
      (∫ y in Set.Iic b, D y) + (∫ y in b..a, D y) + ∫ y in Set.Ioi a, D y := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hDi.integrableOn hDi.integrableOn (b := a),
      ← intervalIntegral.integral_Iic_sub_Iic hDi.integrableOn hDi.integrableOn (a := b) (b := a)]
    ring
  have hsub : (∫ v : ℝ, f (xr + v * I)) - ∫ v : ℝ, f (xl + v * I) = ∫ v : ℝ, D v := by
    rw [hD]; exact (integral_sub hR hL).symm
  have hmid : (∫ y in b..a, (f (xr + y * I) - f (xl + y * I))) = ∫ y in b..a, D y := by
    rw [hD]
  rw [hsub, hsplit, hmid, mul_add, mul_add, hup, hdown]
  ring

/-! ## Elementary facts -/

lemma norm_cexp_sq (w : ℂ) : ‖Complex.exp (w ^ 2)‖ = Real.exp (w.re ^ 2 - w.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]

lemma integrable_pg {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : ℝ => (1 + |v|) * Real.exp (-b * v ^ 2)) := by
  have h0 : Integrable (fun v : ℝ => Real.exp (-b * v ^ 2)) := integrable_exp_neg_mul_sq hb
  have h1 : Integrable (fun v : ℝ => v * Real.exp (-b * v ^ 2)) := integrable_mul_exp_neg_mul_sq hb
  refine (h0.add h1.norm).congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  ring

lemma integrable_pg1 : Integrable (fun v : ℝ => (1 + |v|) * Real.exp (-v ^ 2)) := by
  have := integrable_pg (b := 1) one_pos
  simpa using this

lemma tendsto_poly_gauss (n : ℕ) :
    Tendsto (fun y : ℝ => (1 + y) ^ n * Real.exp (-y ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2 ^ n)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    calc (1 + y) ^ n * Real.exp (-y ^ 2) ≤ (2 * y) ^ n * Real.exp (-y) := by
          gcongr
          · linarith
          · nlinarith
      _ = 2 ^ n * (y ^ n * Real.exp (-y)) := by ring

lemma tendsto_pg_abs (l : Filter ℝ) (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
    Tendsto (fun T : ℝ => (1 + |T|) * Real.exp (-T ^ 2)) l (𝓝 0) := by
  have h := (tendsto_poly_gauss 1).comp hl
  refine h.congr (fun T => ?_)
  simp [sq_abs]

lemma cont_line {f : ℂ → ℂ} {c : ℝ} (h : ∀ v : ℝ, DifferentiableAt ℂ f (c + v * I)) :
    Continuous (fun v : ℝ => f (c + v * I)) :=
  continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (g := f) (h v).continuousAt (by fun_prop)

/-- `|ζ(s)| ≤ 8(1+|Im s|)` for `1/2 ≤ Re s ≤ 5/2`, `|1 - s| ≥ 1/2` (Euler–Maclaurin bound). -/
lemma zeta_bd {s : ℂ} (h1 : 1/2 ≤ s.re) (h2 : s.re ≤ 5/2) (h3 : 1/2 ≤ ‖1 - s‖) :
    ‖riemannZeta s‖ ≤ 8 * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at h3; linarith
  have h := Zeta23.RvM.norm_riemannZeta_le_of_re_pos (by linarith) hs1
  have ha : 1 / ‖1 - s‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hb : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg s]
  have hc : ‖s‖ ≤ s.re + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s; rwa [abs_of_pos (by linarith)] at this
  nlinarith [abs_nonneg s.im]

end H3Proof

/-! ## The mollifier, the integrand and its bounds -/

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

/-- `M_N(s) = ∑_{n ≤ N} μ(n) n^{-s}`. -/
noncomputable def Mx (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-s)

lemma Mx_differentiable (N : ℕ) : Differentiable ℂ (Mx N) := by
  intro s
  unfold Mx
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  exact (differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl hn0))

lemma norm_Mx_le (N : ℕ) {s : ℂ} (hs : 0 ≤ s.re) : ‖Mx N s‖ ≤ N := by
  unfold Mx
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-s)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1:ℝ) := by
        apply Finset.sum_le_sum; intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
        have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h2 : (n:ℝ) ^ (-s).re ≤ 1 := by
          apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
          simp only [Complex.neg_re]; linarith
        calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 1 := by ring
    _ = N := by simp

/-- `g(w) = ζ(ρ+w) M_N(ρ+w) Y^w`. -/
noncomputable def gfun (N : ℕ) (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  riemannZeta (ρ + w) * Mx N (ρ + w) * (Y : ℂ) ^ w

/-- `H(w) = g(w)/w · exp(w²)` with the removable singularity at `0` filled in. -/
noncomputable def Hfun (N : ℕ) (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  dslope (gfun N ρ Y) 0 w * Complex.exp (w ^ 2)

lemma H_eq {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) {w : ℂ} (hw : w ≠ 0) :
    Hfun N ρ Y w =
      riemannZeta (ρ + w) * Mx N (ρ + w) * (Y : ℂ) ^ w * Complex.exp (w ^ 2) / w := by
  unfold Hfun
  rw [dslope_of_ne _ hw, slope_def_field]
  simp only [gfun, add_zero, hρ, zero_mul, sub_zero]
  ring

lemma norm_H {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {w : ℂ}
    (hw : w ≠ 0) :
    ‖Hfun N ρ Y w‖ = ‖riemannZeta (ρ + w)‖ * ‖Mx N (ρ + w)‖ * Y ^ w.re *
      Real.exp (w.re ^ 2 - w.im ^ 2) / ‖w‖ := by
  rw [H_eq hρ hw, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hY, norm_cexp_sq]

lemma g_diffAt (N : ℕ) (ρ : ℂ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : ρ + w ≠ 1) :
    DifferentiableAt ℂ (gfun N ρ Y) w := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have h1 : DifferentiableAt ℂ (fun w => riemannZeta (ρ + w)) w :=
    (differentiableAt_riemannZeta hw).comp w ((differentiableAt_const ρ).add differentiableAt_id)
  have h2 : DifferentiableAt ℂ (fun w => Mx N (ρ + w)) w :=
    (Mx_differentiable N _).comp w ((differentiableAt_const ρ).add differentiableAt_id)
  exact (h1.mul h2).mul (differentiableAt_id.const_cpow (Or.inl hY'))

lemma H_diffAt (N : ℕ) {ρ : ℂ} {Y : ℝ} (hY : 0 < Y) (hρ1 : ρ ≠ 1) {w : ℂ} (hw : ρ + w ≠ 1) :
    DifferentiableAt ℂ (Hfun N ρ Y) w := by
  have hU : IsOpen {w : ℂ | ρ + w ≠ 1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h0 : (0 : ℂ) ∈ {w : ℂ | ρ + w ≠ 1} := by simpa using hρ1
  have hg : DifferentiableOn ℂ (gfun N ρ Y) {w : ℂ | ρ + w ≠ 1} :=
    fun w hw => (g_diffAt N ρ hY hw).differentiableWithinAt
  have hd := (differentiableOn_dslope (hU.mem_nhds h0)).2 hg
  have h1 := (hd w hw).differentiableAt (hU.mem_nhds hw)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w ^ 2)) w := by fun_prop
  exact h1.mul h2

/-! ### Bounds on vertical lines, horizontal segments and the box around the pole -/

lemma line_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) (hγ : 0 ≤ ρ.im)
    {x : ℝ} (hx : ρ.re + x = 1/2 ∨ ρ.re + x = 5/2) (hx0 : x ≠ 0) (v : ℝ) :
    ‖Hfun N ρ Y (x + v * I)‖ ≤
      (8 * (1 + ρ.im) * N * Y ^ x * Real.exp (x ^ 2) / |x|) * ((1 + |v|) * Real.exp (-v ^ 2)) := by
  have hw : (x : ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hx0 this
  have hre : ((x : ℂ) + v * I).re = x := by simp
  have him : ((x : ℂ) + v * I).im = v := by simp
  rw [norm_H hρ hY hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + v * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + v * I)).im = ρ.im + v := by simp
  have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + v * I))‖ := by
    have := Complex.abs_re_le_norm (1 - (ρ + ((x : ℂ) + v * I)))
    rw [Complex.sub_re, Complex.one_re, hsre] at this
    rcases hx with h | h <;> rw [h] at this <;> norm_num at this <;> linarith
  have hz := zeta_bd (by rw [hsre]; rcases hx with h | h <;> rw [h] <;> norm_num)
    (by rw [hsre]; rcases hx with h | h <;> rw [h] <;> norm_num) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + v * I))‖ ≤ 8 * (1 + ρ.im) * (1 + |v|) := by
    refine hz.trans ?_
    have := abs_add_le ρ.im v
    rw [abs_of_nonneg hγ] at this
    nlinarith [abs_nonneg v]
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + v * I))
    (by rw [hsre]; rcases hx with h | h <;> rw [h] <;> norm_num)
  have hnw : |x| ≤ ‖(x : ℂ) + v * I‖ := by
    have := Complex.abs_re_le_norm ((x : ℂ) + v * I); rwa [hre] at this
  have hx0' : 0 < |x| := abs_pos.mpr hx0
  have hYx : 0 < Y ^ x := Real.rpow_pos_of_pos hY x
  have hexp : Real.exp (x ^ 2 - v ^ 2) = Real.exp (x ^ 2) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  calc ‖riemannZeta (ρ + ((x : ℂ) + v * I))‖ * ‖Mx N (ρ + ((x : ℂ) + v * I))‖ * Y ^ x *
        (Real.exp (x ^ 2) * Real.exp (-v ^ 2)) / ‖(x : ℂ) + v * I‖
      ≤ (8 * (1 + ρ.im) * (1 + |v|)) * N * Y ^ x *
        (Real.exp (x ^ 2) * Real.exp (-v ^ 2)) / |x| := by
        apply div_le_div₀ (by positivity) _ hx0' hnw
        gcongr
    _ = _ := by ring

lemma line_cont {N : ℕ} {ρ : ℂ} {Y : ℝ} (hY : 0 < Y) (hρ1 : ρ ≠ 1)
    {x : ℝ} (hx : ρ.re + x ≠ 1) : Continuous (fun v : ℝ => Hfun N ρ Y (x + v * I)) := by
  refine cont_line fun v => H_diffAt N hY hρ1 ?_
  intro h; have := congrArg Complex.re h; simp at this; exact hx this

lemma line_integrable {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y)
    (hγ : 0 ≤ ρ.im) (hρ1 : ρ ≠ 1)
    {x : ℝ} (hx : ρ.re + x = 1/2 ∨ ρ.re + x = 5/2) (hx0 : x ≠ 0) :
    Integrable (fun v : ℝ => Hfun N ρ Y (x + v * I)) := by
  refine (integrable_pg1.const_mul (8 * (1 + ρ.im) * N * Y ^ x * Real.exp (x ^ 2) / |x|)).mono'
    (line_cont hY hρ1 (by rcases hx with h | h <;> rw [h] <;> norm_num)).aestronglyMeasurable
    (Eventually.of_forall fun v => line_bound hρ hY hγ hx hx0 v)

lemma horiz_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 0 ≤ ρ.im)
    {x T : ℝ} (hx1 : 1/2 ≤ ρ.re + x) (hx2 : ρ.re + x ≤ 5/2) (hx3 : -2 ≤ x) (hx4 : x ≤ 2)
    (hT : ρ.im + 2 ≤ |T|) :
    ‖Hfun N ρ Y (x + T * I)‖ ≤
      (8 * (1 + ρ.im) * N * Y ^ (2:ℝ) * Real.exp 4) * ((1 + |T|) * Real.exp (-T ^ 2)) := by
  have hY0 : 0 < Y := by linarith
  have hT1 : 1 ≤ |T| := by linarith
  have hw : (x : ℂ) + T * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at hT1; simp at hT1; linarith
  have hre : ((x : ℂ) + T * I).re = x := by simp
  have him : ((x : ℂ) + T * I).im = T := by simp
  rw [norm_H hρ hY0 hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + T * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + T * I)).im = ρ.im + T := by simp
  have hgT : 2 ≤ |ρ.im + T| := by
    have := abs_sub_abs_le_abs_sub T (-ρ.im)
    rw [abs_neg, abs_of_nonneg hγ, sub_neg_eq_add, add_comm T] at this
    linarith
  have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + T * I))‖ := by
    have := Complex.abs_im_le_norm (1 - (ρ + ((x : ℂ) + T * I)))
    rw [Complex.sub_im, Complex.one_im, hsim, zero_sub, abs_neg] at this
    linarith
  have hz := zeta_bd (by rw [hsre]; exact hx1) (by rw [hsre]; exact hx2) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ ≤ 8 * (1 + ρ.im) * (1 + |T|) := by
    refine hz.trans ?_
    have := abs_add_le ρ.im T
    rw [abs_of_nonneg hγ] at this
    nlinarith [abs_nonneg T]
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + T * I)) (by rw [hsre]; linarith)
  have hnw : 1 ≤ ‖(x : ℂ) + T * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + T * I); rw [him] at this; linarith
  have hYx : Y ^ x ≤ Y ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hY hx4
  have hYx0 : 0 < Y ^ x := Real.rpow_pos_of_pos hY0 x
  have hexp : Real.exp (x ^ 2 - T ^ 2) ≤ Real.exp 4 * Real.exp (-T ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  calc ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ * ‖Mx N (ρ + ((x : ℂ) + T * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - T ^ 2) / ‖(x : ℂ) + T * I‖
      ≤ ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ * ‖Mx N (ρ + ((x : ℂ) + T * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - T ^ 2) / 1 := by
        apply div_le_div_of_nonneg_left (by positivity) one_pos hnw
    _ ≤ (8 * (1 + ρ.im) * (1 + |T|)) * N * Y ^ (2:ℝ) * (Real.exp 4 * Real.exp (-T ^ 2)) := by
        rw [div_one]; gcongr
    _ = _ := by ring

lemma horiz_decay {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 0 ≤ ρ.im)
    {xl xr : ℝ} (hlr : xl ≤ xr) (hx1 : 1/2 ≤ ρ.re + xl) (hx2 : ρ.re + xr ≤ 5/2) (hx3 : -2 ≤ xl)
    (hx4 : xr ≤ 2) (l : Filter ℝ) (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
    Tendsto (fun T : ℝ => ∫ x in xl..xr, Hfun N ρ Y (x + T * I)) l (𝓝 0) := by
  set K := 8 * (1 + ρ.im) * N * Y ^ (2:ℝ) * Real.exp 4 with hK
  have hlim : Tendsto (fun T : ℝ => K * ((1 + |T|) * Real.exp (-T ^ 2)) * |xr - xl|) l (𝓝 0) := by
    have := ((tendsto_pg_abs l hl).const_mul K).mul_const |xr - xl|
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hl.eventually (eventually_ge_atTop (ρ.im + 2))] with T hT
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [Set.uIoc_of_le hlr] at hx
  exact horiz_bound hρ hY hγ (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1])
    (by linarith [hx.2]) hT

/-- Bound on the boundary of the small box around the pole `ρ + w = 1`. -/
lemma box_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 2 ≤ ρ.im)
    {x y : ℝ} (hx1 : 1/2 ≤ ρ.re + x) (hx2 : ρ.re + x ≤ 5/2) (hx3 : -2 ≤ x) (hx4 : x ≤ 2)
    (hy1 : -ρ.im - 1 ≤ y) (hy2 : y ≤ -ρ.im + 1)
    (h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + y * I))‖) :
    ‖Hfun N ρ Y (x + y * I)‖ ≤ 16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have hy : ρ.im - 1 ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
  have hw : (x : ℂ) + y * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at hy; simp at hy; linarith
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  rw [norm_H hρ hY0 hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + y * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + y * I)).im = ρ.im + y := by simp
  have hz := zeta_bd (by rw [hsre]; exact hx1) (by rw [hsre]; exact hx2) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ ≤ 16 := by
    refine hz.trans ?_
    have : |ρ.im + y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + y * I)) (by rw [hsre]; linarith)
  have hnw : 1 ≤ ‖(x : ℂ) + y * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I); rw [him] at this; linarith
  have hYx : Y ^ x ≤ Y ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hYx0 : 0 < Y ^ x := Real.rpow_pos_of_pos hY0 x
  have hexp : Real.exp (x ^ 2 - y ^ 2) ≤ Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : (ρ.im - 1) ^ 2 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hy 2; rwa [sq_abs] at this
    nlinarith
  calc ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ * ‖Mx N (ρ + ((x : ℂ) + y * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - y ^ 2) / ‖(x : ℂ) + y * I‖
      ≤ ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ * ‖Mx N (ρ + ((x : ℂ) + y * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - y ^ 2) / 1 := by
        apply div_le_div_of_nonneg_left (by positivity) one_pos hnw
    _ ≤ 16 * N * Y ^ (3:ℝ) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
        rw [div_one]; gcongr
    _ = _ := by ring

/-- **Contour shift**: the two line integrals differ by at most `8 B`. -/
theorem shift {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 2 ≤ ρ.im)
    (hβ1 : 1/2 < ρ.re) (hβ2 : ρ.re < 1) :
    ‖(∫ v : ℝ, Hfun N ρ Y ((5/2 - ρ.re : ℝ) + v * I)) -
        ∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      8 * (16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
  set xl : ℝ := 1/2 - ρ.re with hxl
  set xr : ℝ := 5/2 - ρ.re with hxr
  set B := 16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) with hB
  have hY0 : 0 < Y := by linarith
  have hγ0 : 0 ≤ ρ.im := by linarith
  have hρ1 : ρ ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hR := line_integrable (N := N) hρ hY0 hγ0 hρ1 (x := xr) (Or.inr (by rw [hxr]; ring))
    (by rw [hxr]; linarith)
  have hL := line_integrable (N := N) hρ hY0 hγ0 hρ1 (x := xl) (Or.inl (by rw [hxl]; ring))
    (by rw [hxl]; linarith)
  have hdiff : ∀ w : ℂ, w.im ≠ -ρ.im → DifferentiableAt ℂ (Hfun N ρ Y) w := by
    intro w hw
    apply H_diffAt N hY0 hρ1
    intro h; have := congrArg Complex.im h; simp at this; apply hw; linarith
  have hlr : xl ≤ xr := by rw [hxl, hxr]; linarith
  have htop := horiz_decay (N := N) hρ hY hγ0 hlr (by rw [hxl]; linarith) (by rw [hxr]; linarith)
    (by rw [hxl]; linarith) (by rw [hxr]; linarith) atTop tendsto_abs_atTop_atTop
  have hbot := horiz_decay (N := N) hρ hY hγ0 hlr (by rw [hxl]; linarith) (by rw [hxr]; linarith)
    (by rw [hxl]; linarith) (by rw [hxr]; linarith) atBot tendsto_abs_atBot_atTop
  have hstrip := strip_identity (Hfun N ρ Y) xl xr (-ρ.im) (-ρ.im + 1) (-ρ.im - 1)
    (by linarith) (by linarith) hdiff hR hL htop hbot
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hwidth : |xr - xl| = 2 := by rw [hxl, hxr]; norm_num
  have hhor : ∀ y : ℝ, (y = -ρ.im + 1 ∨ y = -ρ.im - 1) →
      ‖∫ x in xl..xr, Hfun N ρ Y (x + y * I)‖ ≤ B * 2 := by
    intro y hy
    rw [← hwidth]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hlr] at hx
    have hsim : (ρ + ((x : ℂ) + y * I)).im = ρ.im + y := by simp
    have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + y * I))‖ := by
      have := Complex.abs_im_le_norm (1 - (ρ + ((x : ℂ) + y * I)))
      rw [Complex.sub_im, Complex.one_im, hsim, zero_sub, abs_neg] at this
      have hy1 : |ρ.im + y| = 1 := by
        rcases hy with h | h
        · rw [h, show ρ.im + (-ρ.im + 1) = 1 by ring, abs_one]
        · rw [h, show ρ.im + (-ρ.im - 1) = -1 by ring, abs_neg, abs_one]
      linarith
    rcases hy with h | h <;>
    exact box_bound hρ hY hγ (by rw [hxl] at hx; linarith [hx.1]) (by rw [hxr] at hx; linarith [hx.2])
      (by rw [hxl] at hx; linarith [hx.1]) (by rw [hxr] at hx; linarith [hx.2])
      (by linarith) (by linarith) h1s
  have hvert : ∀ y ∈ Set.uIoc (-ρ.im - 1) (-ρ.im + 1),
      ‖Hfun N ρ Y (xr + y * I) - Hfun N ρ Y (xl + y * I)‖ ≤ 2 * B := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hR' : ‖Hfun N ρ Y (xr + y * I)‖ ≤ B := by
      have h1s : 1/2 ≤ ‖1 - (ρ + ((xr : ℂ) + y * I))‖ := by
        have hre : (1 - (ρ + ((xr : ℂ) + y * I))).re = -(3/2) := by
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
          rw [hxr]; ring
        have := Complex.abs_re_le_norm (1 - (ρ + ((xr : ℂ) + y * I)))
        rw [hre] at this; norm_num at this; linarith
      exact box_bound hρ hY hγ (by rw [hxr]; linarith) (by rw [hxr]; linarith)
        (by rw [hxr]; linarith) (by rw [hxr]; linarith) hy.1.le hy.2 h1s
    have hL' : ‖Hfun N ρ Y (xl + y * I)‖ ≤ B := by
      have h1s : 1/2 ≤ ‖1 - (ρ + ((xl : ℂ) + y * I))‖ := by
        have hre : (1 - (ρ + ((xl : ℂ) + y * I))).re = 1/2 := by
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
          rw [hxl]; ring
        have := Complex.abs_re_le_norm (1 - (ρ + ((xl : ℂ) + y * I)))
        rw [hre] at this; norm_num at this; linarith
      exact box_bound hρ hY hγ (by rw [hxl]; linarith) (by rw [hxl]; linarith)
        (by rw [hxl]; linarith) (by rw [hxl]; linarith) hy.1.le hy.2 h1s
    calc _ ≤ ‖Hfun N ρ Y (xr + y * I)‖ + ‖Hfun N ρ Y (xl + y * I)‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hR' hL'
      _ = 2 * B := by ring
  have hmid : ‖∫ y in (-ρ.im - 1)..(-ρ.im + 1),
      (Hfun N ρ Y (xr + y * I) - Hfun N ρ Y (xl + y * I))‖ ≤ 2 * B * 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const hvert
    rwa [show |(-ρ.im + 1) - (-ρ.im - 1)| = 2 by
      rw [show (-ρ.im + 1) - (-ρ.im - 1) = (2:ℝ) by ring]; norm_num] at this
  have h1 : ‖(∫ v : ℝ, Hfun N ρ Y (xr + v * I)) - ∫ v : ℝ, Hfun N ρ Y (xl + v * I)‖ =
      ‖I * ((∫ v : ℝ, Hfun N ρ Y (xr + v * I)) - ∫ v : ℝ, Hfun N ρ Y (xl + v * I))‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [h1, hstrip]
  have hb := hhor (-ρ.im - 1) (Or.inr rfl)
  have ha := hhor (-ρ.im + 1) (Or.inl rfl)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have hsub := norm_sub_le (∫ x in xl..xr, Hfun N ρ Y (x + ((-ρ.im - 1 : ℝ) : ℂ) * I))
    (∫ x in xl..xr, Hfun N ρ Y (x + ((-ρ.im + 1 : ℝ) : ℂ) * I))
  linarith

end H3Proof

/-! ## The Dirichlet series of `ζ · M_N` and the right line -/

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

/-- `μ(k) 1_{k ≤ N}`. -/
noncomputable def gco (N : ℕ) (k : ℕ) : ℂ :=
  if k ≤ N then ((ArithmeticFunction.moebius k : ℤ) : ℂ) else 0

/-- `a_N = 1 ⍟ μ 1_{≤ N}`. -/
noncomputable def aco (N : ℕ) : ℕ → ℂ := LSeries.convolution (1 : ℕ → ℂ) (gco N)

lemma norm_gco_le (N k : ℕ) : ‖gco N k‖ ≤ 1 := by
  unfold gco
  split_ifs
  · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

lemma gco_zero (N : ℕ) : gco N 0 = 0 := by simp [gco]

lemma aco_eq (N n : ℕ) : aco N n = ∑ d ∈ n.divisors, gco N d := by
  unfold aco
  rw [LSeries.convolution_def]
  simp only [Pi.one_apply, one_mul]
  exact Nat.sum_divisorsAntidiagonal' (fun _ b => gco N b)

lemma aco_zero (N : ℕ) : aco N 0 = 0 := by simp [aco_eq]

lemma norm_aco_le (N n : ℕ) : ‖aco N n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
  rw [aco_eq, ArithmeticFunction.sigma_zero_apply]
  calc _ ≤ ∑ d ∈ n.divisors, ‖gco N d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ n.divisors, (1:ℝ) := Finset.sum_le_sum fun d _ => norm_gco_le N d
    _ = _ := by simp

lemma aco_one {N : ℕ} (hN : 1 ≤ N) : aco N 1 = 1 := by
  rw [aco_eq, Nat.divisors_one, Finset.sum_singleton]
  simp [gco, hN]

lemma aco_small {N n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ N) : aco N n = 0 := by
  rw [aco_eq]
  have hn0 : n ≠ 0 := by omega
  have h1 : ∀ d ∈ n.divisors, gco N d =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (n / d) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℂ) d := by
    intro d hd
    have hdn : d ≤ n := Nat.divisor_le hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hq : n / d ≠ 0 := by
      intro h
      have := Nat.div_mul_cancel hdvd
      rw [h, zero_mul] at this; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hq,
      ArithmeticFunction.intCoe_apply]
    simp [gco, show d ≤ N by omega]
  rw [Finset.sum_congr rfl h1, ← Nat.sum_divisorsAntidiagonal'
    (fun a b => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a *
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) b),
    ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_zeta_mul_coe_moebius,
    ArithmeticFunction.one_apply_ne (by omega)]

lemma gco_summable (N : ℕ) (s : ℂ) : LSeriesSummable (gco N) s := by
  unfold LSeriesSummable
  apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [LSeries.term_def₀ (gco_zero N)]
  simp [gco, show ¬ n ≤ N by omega]

lemma LSeries_gco (N : ℕ) (s : ℂ) : LSeries (gco N) s = Mx N s := by
  unfold LSeries Mx
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [LSeries.term_def₀ (gco_zero N)]
    simp [gco, (Finset.mem_Icc.mp hn).2]
  · intro n hn
    rw [LSeries.term_def₀ (gco_zero N)]
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this; simp [gco_zero]
    · simp [gco, show ¬ n ≤ N by omega]

lemma zeta_M_tsum (N : ℕ) {z : ℂ} (hz : 1 < z.re) :
    riemannZeta z * Mx N z = ∑' n : ℕ, aco N n * (n : ℂ) ^ (-z) := by
  rw [← LSeries_one_eq_riemannZeta hz, ← LSeries_gco N z,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hz) (gco_summable N z)]
  unfold LSeries
  refine tsum_congr fun n => ?_
  have h0 : aco N 0 = 0 := aco_zero N
  exact LSeries.term_def₀ h0 z n

/-- **Right line** (term-wise Mellin; adapted from `B3_aux` in `work/afe/B1.lean`). -/
theorem right_line {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {c : ℝ}
    (hc : 0 < c) (hrc : ρ.re + c = 5/2) :
    (1 / (2 * π : ℂ)) * ∫ v : ℝ, Hfun N ρ Y (c + v * I) =
      ∑' n : ℕ, aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hw0 : ∀ v : ℝ, ((c:ℂ) + v * I) ≠ 0 := by
    intro v h; have := congrArg Complex.re h; simp at this; linarith
  have hre : ∀ v : ℝ, (ρ + ((c:ℂ) + v * I)).re = 5/2 := by intro v; simp; linarith
  -- the kernel
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun v : ℝ => (Y : ℂ) ^ ((c:ℂ) + v * I) *
      Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    have hl : Continuous (fun v : ℝ => (c:ℂ) + v * I) := by fun_prop
    rw [hφ]
    exact ((hl.const_cpow (Or.inl hY0)).mul (Complex.continuous_exp.comp (hl.pow 2))).div hl hw0
  have hφn : ∀ v : ℝ, ‖φ v‖ ≤ (Y ^ c * Real.exp (c ^ 2) / c) * Real.exp (-1 * v ^ 2) := by
    intro v
    rw [hφ]
    simp only
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, norm_cexp_sq]
    have hr : ((c:ℂ) + v * I).re = c := by simp
    have hi : ((c:ℂ) + v * I).im = v := by simp
    rw [hr, hi]
    have hn : c ≤ ‖(c:ℂ) + v * I‖ := by
      have := Complex.abs_re_le_norm ((c:ℂ) + v * I); rw [hr, abs_of_pos hc] at this; exact this
    have hXc : 0 < Y ^ c := Real.rpow_pos_of_pos hY _
    calc Y ^ c * Real.exp (c ^ 2 - v ^ 2) / ‖(c:ℂ) + v * I‖
        ≤ Y ^ c * Real.exp (c ^ 2 - v ^ 2) / c :=
          div_le_div_of_nonneg_left (by positivity) hc hn
      _ = _ := by rw [show c ^ 2 - v ^ 2 = c ^ 2 + (-1 * v ^ 2) by ring, Real.exp_add]; ring
  have hφi : Integrable φ :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul (Y ^ c * Real.exp (c ^ 2) / c)).mono'
      hφc.aestronglyMeasurable (Eventually.of_forall hφn)
  -- the terms
  obtain ⟨fn, hfn⟩ : ∃ fn : ℕ → ℝ → ℂ, fn = fun (n : ℕ) (v : ℝ) => aco N n *
      (n : ℂ) ^ (-(ρ + ((c:ℂ) + v * I))) * φ v := ⟨_, rfl⟩
  have hpt : ∀ v : ℝ, Hfun N ρ Y ((c:ℂ) + v * I) = ∑' n, fn n v := by
    intro v
    have h1 : 1 < (ρ + ((c:ℂ) + v * I)).re := by rw [hre]; norm_num
    have : Hfun N ρ Y ((c:ℂ) + v * I) =
        (riemannZeta (ρ + ((c:ℂ) + v * I)) * Mx N (ρ + ((c:ℂ) + v * I))) * φ v := by
      rw [H_eq hρ (hw0 v), hφ]; ring
    rw [this, zeta_M_tsum N h1, ← tsum_mul_right, hfn]
  have hnorm : ∀ n : ℕ, ∀ v : ℝ, ‖fn n v‖ = (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) * ‖φ v‖ := by
    intro n v
    simp only [hfn]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [aco_zero]
    · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hre v]
  have hfc : ∀ n : ℕ, Continuous (fn n) := by
    intro n
    rw [hfn]
    simp only
    have hl : Continuous (fun v : ℝ => -(ρ + ((c:ℂ) + v * I))) := by fun_prop
    refine (continuous_const.mul (hl.const_cpow (Or.inr fun v => ?_))).mul hφc
    intro h; have := congrArg Complex.re h; rw [Complex.neg_re, hre v] at this; norm_num at this
  have hfi : ∀ n, Integrable (fn n) := fun n =>
    (hφi.norm.const_mul (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ))).mono'
      (hfc n).aestronglyMeasurable (Eventually.of_forall fun v => le_of_eq (hnorm n v))
  have hsumm : Summable (fun n : ℕ => ‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [aco_zero, norm_zero, zero_mul]
      positivity
    · have h1 : ‖aco N n‖ ≤ n := by
        have := Nat.card_divisors_le_self n
        rw [← ArithmeticFunction.sigma_zero_apply] at this
        exact (norm_aco_le N n).trans (by exact_mod_cast this)
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [show (-(3/2) : ℝ) = 1 + (-(5/2)) by norm_num, Real.rpow_add hn', Real.rpow_one]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum2 : Summable (fun n => ∫ v, ‖fn n v‖) := by
    have : (fun n => ∫ v, ‖fn n v‖) = fun n => (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) *
        ∫ v, ‖φ v‖ := by
      funext n; simp_rw [hnorm n]; exact integral_const_mul _ _
    rw [this]; exact hsumm.mul_right _
  have hswap : ∫ v, ∑' n, fn n v = ∑' n, ∫ v, fn n v :=
    (integral_tsum_of_summable_integral_norm hfi hsum2).symm
  -- the scalar
  have hsc : (1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ) = ((1 / (2 * Real.sqrt π) : ℝ) : ℂ) := by
    have hs0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs0' : (Real.sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    have hsq : (π : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq]; push_cast; field_simp
  -- each term
  have hterm : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ v, fn n v =
      aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hfn, aco_zero]
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      obtain ⟨Lg, hL⟩ : ∃ Lg : ℝ, Lg = Real.log ((n : ℝ) / Y) := ⟨_, rfl⟩
      have hLe : (Lg : ℂ) = (Real.log n : ℂ) - (Real.log Y : ℂ) := by
        rw [hL, Real.log_div hnR hY.ne']; push_cast; ring
      have hfn' : ∀ v : ℝ, fn n v = (aco N n * (n : ℂ) ^ (-ρ)) *
          (Complex.exp (((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) * Lg) /
            ((c:ℂ) + v * I)) := by
        intro v
        simp only [hfn, hφ]
        rw [hLe, neg_add, Complex.cpow_add _ _ hn0,
          Complex.cpow_def_of_ne_zero hn0 (-((c:ℂ) + v * I)),
          Complex.cpow_def_of_ne_zero hY0, ← Complex.natCast_log, ← Complex.ofReal_log hY.le]
        rw [show ((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) *
            ((Real.log n : ℂ) - (Real.log Y : ℂ)) =
            (Real.log n : ℂ) * (-((c:ℂ) + v * I)) +
              ((Real.log Y : ℂ) * ((c:ℂ) + v * I) + ((c:ℂ) + v * I) ^ 2) by ring]
        rw [Complex.exp_add, Complex.exp_add]
        ring
      have hC : ∫ u in Set.Ioi (0:ℝ), Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4) =
          ((∫ u in Set.Ioi (0:ℝ), Real.exp (-(Lg + u) ^ 2 / 4) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        push_cast
        try ring_nf
      calc (1 / (2 * π : ℂ)) * ∫ v, fn n v
          = (1 / (2 * π : ℂ)) * ((aco N n * (n : ℂ) ^ (-ρ)) *
              ∫ v : ℝ, Complex.exp (((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) * Lg) /
                ((c:ℂ) + v * I)) := by
            simp_rw [hfn']; rw [integral_const_mul]
        _ = (1 / (2 * π : ℂ)) * ((aco N n * (n : ℂ) ^ (-ρ)) *
              ((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0,
                Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4))) := by
            rw [mellin_pos hc Lg]
        _ = (aco N n * (n : ℂ) ^ (-ρ)) *
              (((1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ)) *
                ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4)) := by ring
        _ = _ := by
            rw [hsc, hC, Vfun, ← hL]
            push_cast
            ring
  calc (1 / (2 * π : ℂ)) * ∫ v : ℝ, Hfun N ρ Y ((c:ℂ) + v * I)
      = (1 / (2 * π : ℂ)) * ∫ v : ℝ, ∑' n, fn n v := by simp_rw [hpt]
    _ = (1 / (2 * π : ℂ)) * ∑' n, ∫ v : ℝ, fn n v := by rw [hswap]
    _ = ∑' n, (1 / (2 * π : ℂ)) * ∫ v : ℝ, fn n v := by rw [tsum_mul_left]
    _ = _ := tsum_congr hterm

end H3Proof

/-! ## The left line, the Dirichlet tail, and the assembly -/

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

/-- `G(t) = |ζ(1/2+it) M_N(1/2+it)|`. -/
noncomputable def Gfun (N : ℕ) (t : ℝ) : ℝ :=
  ‖riemannZeta (1 / 2 + I * t) * Mx N (1 / 2 + I * t)‖

lemma G_nonneg (N : ℕ) (t : ℝ) : 0 ≤ Gfun N t := norm_nonneg _

lemma G_cont (N : ℕ) : Continuous (Gfun N) := by
  unfold Gfun
  have hl : Continuous (fun t : ℝ => (1 / 2 : ℂ) + I * t) := by fun_prop
  refine Continuous.norm (Continuous.mul ?_ ((Mx_differentiable N).continuous.comp hl))
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hne : (1 / 2 : ℂ) + I * t ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    hl.continuousAt

lemma G_le (N : ℕ) (t : ℝ) : Gfun N t ≤ 8 * N * (1 + |t|) := by
  unfold Gfun; rw [norm_mul]
  have hre : ((1 / 2 : ℂ) + I * t).re = 1/2 := by simp
  have him : ((1 / 2 : ℂ) + I * t).im = t := by simp
  have h1s : 1/2 ≤ ‖1 - ((1 / 2 : ℂ) + I * t)‖ := by
    have := Complex.abs_re_le_norm (1 - ((1 / 2 : ℂ) + I * t))
    rw [Complex.sub_re, Complex.one_re, hre] at this; norm_num at this; linarith
  have hz := zeta_bd (by rw [hre]) (by rw [hre]; norm_num) h1s
  rw [him] at hz
  have hM := norm_Mx_le N (s := (1 / 2 : ℂ) + I * t) (by rw [hre]; norm_num)
  calc _ ≤ 8 * (1 + |t|) * N := mul_le_mul hz hM (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma G_le' (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (v : ℝ) :
    Gfun N (v + γ) ≤ 8 * N * (1 + γ) * (1 + |v|) := by
  refine (G_le N (v + γ)).trans ?_
  have := abs_add_le v γ
  rw [abs_of_nonneg hγ] at this
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [abs_nonneg v, mul_nonneg hN (abs_nonneg v)]

lemma left_pt {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {η : ℝ}
    (hη : 0 < η) (hβ1 : 1/2 + η ≤ ρ.re) (hβ2 : ρ.re ≤ 1) (v : ℝ) :
    ‖Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      (Real.exp (1/4) / η) * Y ^ (1/2 - ρ.re) * (Gfun N (v + ρ.im) * Real.exp (-v ^ 2)) := by
  have hw : ((1/2 - ρ.re : ℝ) : ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : (((1/2 - ρ.re : ℝ) : ℂ) + v * I).re = 1/2 - ρ.re := by simp
  have him : (((1/2 - ρ.re : ℝ) : ℂ) + v * I).im = v := by simp
  rw [norm_H hρ hY hw, hre, him]
  have hs : ρ + (((1/2 - ρ.re : ℝ) : ℂ) + v * I) = 1 / 2 + I * ((v + ρ.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [hs]
  have hG : ‖riemannZeta (1 / 2 + I * ((v + ρ.im : ℝ) : ℂ))‖ *
      ‖Mx N (1 / 2 + I * ((v + ρ.im : ℝ) : ℂ))‖ = Gfun N (v + ρ.im) := by
    unfold Gfun; rw [norm_mul]
  rw [hG]
  have hnw : η ≤ ‖((1/2 - ρ.re : ℝ) : ℂ) + v * I‖ := by
    have := Complex.abs_re_le_norm (((1/2 - ρ.re : ℝ) : ℂ) + v * I)
    rw [hre, abs_of_neg (by linarith)] at this; linarith
  have hexp : Real.exp ((1/2 - ρ.re) ^ 2 - v ^ 2) ≤ Real.exp (1/4) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hG0 : 0 ≤ Gfun N (v + ρ.im) := norm_nonneg _
  have hYx : 0 < Y ^ (1/2 - ρ.re) := Real.rpow_pos_of_pos hY _
  calc Gfun N (v + ρ.im) * Y ^ (1/2 - ρ.re) * Real.exp ((1/2 - ρ.re) ^ 2 - v ^ 2) /
        ‖((1/2 - ρ.re : ℝ) : ℂ) + v * I‖
      ≤ Gfun N (v + ρ.im) * Y ^ (1/2 - ρ.re) * (Real.exp (1/4) * Real.exp (-v ^ 2)) / η := by
        apply div_le_div₀ (by positivity) _ hη hnw
        gcongr
    _ = _ := by ring

/-- `K₀ = ∫ (1+|v|) e^{-v²/2} dv`. -/
noncomputable def K0 : ℝ := ∫ v : ℝ, (1 + |v|) * Real.exp (-(1/2) * v ^ 2)

lemma K0_nonneg : 0 ≤ K0 := integral_nonneg fun v => by positivity

/-- **Left line**: window integral plus a Gaussian tail. -/
theorem left_line {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {η : ℝ}
    (hη : 0 < η) (hβ1 : 1/2 + η ≤ ρ.re) (hβ2 : ρ.re ≤ 1) (hγ : 1 ≤ ρ.im) :
    ‖∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      (Real.exp (1/4) / η) * Y ^ (1/2 - ρ.re) *
        ((∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im), Gfun N t) +
          8 * N * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * K0) := by
  have hγ0 : 0 ≤ ρ.im := by linarith
  have hℓ : 0 ≤ Real.log ρ.im := Real.log_nonneg hγ
  set ℓ := Real.log ρ.im with hℓdef
  set A := Real.exp (1/4) / η * Y ^ (1/2 - ρ.re) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hGc : Continuous (fun v : ℝ => Gfun N (v + ρ.im)) := (G_cont N).comp (by fun_prop)
  have hfi : Integrable (fun v : ℝ => Gfun N (v + ρ.im) * Real.exp (-v ^ 2)) := by
    refine (integrable_pg1.const_mul (8 * N * (1 + ρ.im))).mono'
      (hGc.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G_nonneg N _) (Real.exp_pos _).le)]
    have := G_le' N hγ0 v
    calc Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤ 8 * N * (1 + ρ.im) * (1 + |v|) *
          Real.exp (-v ^ 2) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring
  -- step 1
  have step1 : ‖∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      A * ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hfi.const_mul A)
      (Eventually.of_forall fun v => left_pt hρ hY hη hβ1 hβ2 v)
  -- step 2
  set tl : ℝ → ℝ := fun v => 8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) *
    ((1 + |v|) * Real.exp (-(1/2) * v ^ 2)) with htl
  have htli : Integrable tl := (integrable_pg (by norm_num : (0:ℝ) < 1/2)).const_mul _
  have hind : Integrable ((Set.Ioc (-ℓ) ℓ).indicator (fun v => Gfun N (v + ρ.im))) :=
    ((hGc.integrableOn_Icc (a := -ℓ) (b := ℓ)).mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  have hpt : ∀ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤
      (Set.Ioc (-ℓ) ℓ).indicator (fun v => Gfun N (v + ρ.im)) v + tl v := by
    intro v
    have htl0 : 0 ≤ tl v := by rw [htl]; positivity
    have hG0 : 0 ≤ Gfun N (v + ρ.im) := norm_nonneg _
    by_cases hv : v ∈ Set.Ioc (-ℓ) ℓ
    · rw [Set.indicator_of_mem hv]
      have : Real.exp (-v ^ 2) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      nlinarith
    · rw [Set.indicator_of_notMem hv, zero_add]
      have hv2 : ℓ ^ 2 ≤ v ^ 2 := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
        rcases hv with h | h <;> nlinarith
      have he : Real.exp (-v ^ 2) ≤ Real.exp (-ℓ ^ 2 / 2) * Real.exp (-(1/2) * v ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      have hGv := G_le' N hγ0 v
      rw [htl]
      calc Gfun N (v + ρ.im) * Real.exp (-v ^ 2)
          ≤ (8 * N * (1 + ρ.im) * (1 + |v|)) *
            (Real.exp (-ℓ ^ 2 / 2) * Real.exp (-(1/2) * v ^ 2)) :=
            mul_le_mul hGv he (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have step2 : ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤
      (∫ t in (ρ.im - ℓ)..(ρ.im + ℓ), Gfun N t) +
        8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) * K0 := by
    refine (integral_mono hfi (hind.add htli) hpt).trans (le_of_eq ?_)
    rw [integral_add' hind htli, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), htl, integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t => Gfun N t) ρ.im]
    rw [show -ℓ + ρ.im = ρ.im - ℓ by ring, show ℓ + ρ.im = ρ.im + ℓ by ring]
    rfl
  calc _ ≤ A * ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) := step1
    _ ≤ A * ((∫ t in (ρ.im - ℓ)..(ρ.im + ℓ), Gfun N t) +
        8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) * K0) := mul_le_mul_of_nonneg_left step2 hA0

/-! ### The tail of the Dirichlet series -/

/-- `S₂ = ∑ 1/(i+1)²`. -/
noncomputable def S2 : ℝ := ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2

lemma summable_S2 : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun i => ?_
  push_cast; ring

lemma tail_term {N : ℕ} {ρ : ℂ} {Y η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) (hβ : 0 ≤ ρ.re)
    (hY : 1 < Y) (hlog : 25 / η ^ 2 ≤ Real.log Y) {n : ℕ} (hn : Y ^ (1 + η) < n) :
    ‖aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ)‖ ≤ 1 / (Y * (n:ℝ) ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have hYle : Y ≤ Y ^ (1 + η) := by
    calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have hnY : Y < n := lt_of_le_of_lt hYle hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : 0 < n := by exact_mod_cast hn0
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (V_nonneg _)]
  have ha : ‖aco N n‖ ≤ n := by
    have := Nat.card_divisors_le_self n
    rw [← ArithmeticFunction.sigma_zero_apply] at this
    exact (norm_aco_le N n).trans (by exact_mod_cast this)
  have hp : (n:ℝ) ^ (-ρ).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by simp; linarith)
  have hV : Vfun (n / Y) ≤ Real.exp (-(Real.log (n / Y)) ^ 2 / 4) :=
    V_le_exp (by rw [le_div_iff₀ hY0]; linarith)
  have hlY : 0 < Real.log Y := Real.log_pos hY
  have hln : (1 + η) * Real.log Y < Real.log n := by
    have := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hn
    rwa [Real.log_rpow hY0] at this
  have hL : Real.log (n / Y) = Real.log n - Real.log Y := Real.log_div hn0.ne' hY0.ne'
  have hη2 : 0 < η ^ 2 := by positivity
  have hlnge : 25 / η ^ 2 ≤ Real.log n := by linarith [mul_pos hη hlY]
  have key : 3 * Real.log n + Real.log Y ≤ (Real.log n - Real.log Y) ^ 2 / 4 := by
    have h0 : 0 ≤ Real.log n - Real.log Y := by linarith [mul_pos hη hlY]
    have h1 : η * Real.log n ≤ (Real.log n - Real.log Y) * (5/4) := by
      nlinarith [mul_le_mul_of_nonneg_left hη4 h0]
    have h3 : 25 ≤ η ^ 2 * Real.log n := by
      have := (div_le_iff₀ hη2).mp hlnge; linarith
    have h4 : 4/5 * η * Real.log n ≤ Real.log n - Real.log Y := by linarith
    have h5 : (4/5 * η * Real.log n) ^ 2 ≤ (Real.log n - Real.log Y) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  have hE : Real.exp (-(3 * Real.log n + Real.log Y)) = 1 / ((n:ℝ) ^ 3 * Y) := by
    rw [Real.exp_neg, show 3 * Real.log n + Real.log Y =
      Real.log n + Real.log n + Real.log n + Real.log Y by ring, Real.exp_add, Real.exp_add,
      Real.exp_add, Real.exp_log hn0, Real.exp_log hY0]
    ring
  calc ‖aco N n‖ * (n:ℝ) ^ (-ρ).re * Vfun (n / Y)
      ≤ n * 1 * Real.exp (-(Real.log (n / Y)) ^ 2 / 4) :=
        mul_le_mul (mul_le_mul ha hp (by positivity) (by positivity)) hV (V_nonneg _)
          (by positivity)
    _ ≤ n * 1 * Real.exp (-(3 * Real.log n + Real.log Y)) := by
        gcongr
        rw [hL]; linarith
    _ = 1 / (Y * (n:ℝ) ^ 2) := by rw [hE]; field_simp

lemma tail_sum {N : ℕ} {ρ : ℂ} {Y η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) (hβ : 0 ≤ ρ.re)
    (hY : 1 < Y) (hlog : 25 / η ^ 2 ≤ Real.log Y) :
    Summable (fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ)) ∧
    ‖∑' i : ℕ, (fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ))
        (i + (⌊Y ^ (1 + η)⌋₊ + 1))‖ ≤ S2 / Y := by
  set f := fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) with hf
  set K := ⌊Y ^ (1 + η)⌋₊ + 1 with hK
  have hY0 : 0 < Y := by linarith
  have hb : ∀ i : ℕ, ‖f (i + K)‖ ≤ (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2) := by
    intro i
    have hlt : Y ^ (1 + η) < ((i + K : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Y ^ (1 + η))
      have h2 : ((⌊Y ^ (1 + η)⌋₊ : ℕ) : ℝ) + 1 ≤ ((i + K : ℕ) : ℝ) := by
        rw [hK]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      linarith
    refine (tail_term (N := N) hη hη4 hβ hY hlog hlt).trans ?_
    have hi : (i:ℝ) + 1 ≤ ((i + K : ℕ) : ℝ) := by rw [hK]; push_cast; linarith
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hg : Summable (fun i : ℕ => (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2)) := summable_S2.mul_left _
  have hs : Summable (fun i : ℕ => f (i + K)) := Summable.of_norm_bounded hg hb
  refine ⟨(summable_nat_add_iff K).mp hs, ?_⟩
  calc ‖∑' i, f (i + K)‖ ≤ ∑' i, ‖f (i + K)‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i : ℕ, (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2) := hs.norm.tsum_le_tsum hb hg
    _ = S2 / Y := by rw [tsum_mul_left, S2]; ring

lemma dirichlet_split {N NZ : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ NZ) (ρ : ℂ) (Y : ℝ) :
    ∑ n ∈ Finset.range (NZ + 1), aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) =
      (Vfun (1 / Y) : ℂ) +
        ∑ n ∈ Finset.Ioc N NZ, aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ NZ + 1), ← Finset.Ioc_eq_Ico NZ N]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp [aco_one hN]
  · intro n hn hn1
    rw [Finset.mem_range] at hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 0 := by omega
      subst this; simp [aco_zero]
    · rw [aco_small h (by omega)]; simp
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

/-! ### Eventual smallness -/

lemma tend1 : Tendsto (fun x : ℝ => x ^ 7 * Real.exp (-(x - 1) ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with x hx
    gcongr
    nlinarith

lemma tend2 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (Real.exp 6)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hl : 6 ≤ Real.log x := by
      rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos _) hx
    have h1 : x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2) =
        Real.exp (Real.log x + Real.log x + (-(Real.log x) ^ 2 / 2)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hx0]; ring
    have h2 : x⁻¹ = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx0]
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    nlinarith

end H3Proof

/-! ## The statement -/

/- Zero detection with the mollifier `M_X(s) = ∑_{n ≤ X} μ(n) n^{-s}`: at a zero with real part at least
`1/2 + η`, either a Dirichlet polynomial supported on `(X, Y^{1+η}]` with divisor-bounded coefficients (independent
of the zero) is large, or `ζ M_X` has large L¹ mass on the critical line near the zero. -/

set_option maxHeartbeats 1000000 in
open Real MeasureTheory Complex Filter Topology Set in
theorem H3_proof : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1.H3 := by
  intro η hη hη4
  set C₁ : ℝ := Real.exp (1/4) / (2 * π * η) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hK0 := H3Proof.K0_nonneg
  set ε₁ : ℝ := 1 / (1000 * Real.exp 4) with hε₁
  set ε₂ : ℝ := 1 / (128 * (C₁ * H3Proof.K0 + 1)) with hε₂
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₂0 : 0 < ε₂ := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, Real.exp 12 ≤ x ∧ x ^ 7 * Real.exp (-(x - 1) ^ 2) ≤ ε₁ ∧
      x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2) ≤ ε₂ ∧ 25 / η ^ 2 ≤ Real.log x ∧
      8 * H3Proof.S2 ≤ x :=
    (eventually_ge_atTop _).and ((((tendsto_order.1 H3Proof.tend1).2 ε₁ hε₁0).mono
      (fun x hx => hx.le)).and ((((tendsto_order.1 H3Proof.tend2).2 ε₂ hε₂0).mono
      (fun x hx => hx.le)).and ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      (eventually_ge_atTop _))))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2 + 2 * C₁, T₀, by positivity, fun X Y hX hXY => ?_⟩
  obtain ⟨hX12, -, -, -, -⟩ := hT₀ X hX
  obtain ⟨hY12, -, -, hYlog, hYS⟩ := hT₀ Y (hX.trans hXY)
  have h1e : 1 < Real.exp 12 := by linarith [Real.add_one_le_exp (12:ℝ)]
  have hX1 : 1 ≤ X := h1e.le.trans hX12
  have hY1 : 1 < Y := lt_of_lt_of_le h1e hY12
  have hY0 : 0 < Y := by linarith
  set N := ⌊X⌋₊ with hNdef
  set NZ := ⌊Y ^ (1 + η)⌋₊ with hNZdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX1)
  have hNX : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXZ : X ≤ Y ^ (1 + η) := hXY.trans (by
      calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith))
  have hNNZ : N ≤ NZ := Nat.floor_le_floor hXZ
  refine ⟨fun n => 2 * H3Proof.aco N n * (H3Proof.Vfun (n / Y) : ℂ), fun n => ?_, ?_⟩
  · -- coefficient bound
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (H3Proof.V_nonneg _)]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2]
    have ha := H3Proof.norm_aco_le N n
    have hV := H3Proof.V_le_one (n / Y)
    have hV0 := H3Proof.V_nonneg (n / Y)
    have hs : (0:ℝ) ≤ (ArithmeticFunction.sigma 0 n : ℝ) := Nat.cast_nonneg _
    calc 2 * ‖H3Proof.aco N n‖ * H3Proof.Vfun (n / Y) ≤
          2 * (ArithmeticFunction.sigma 0 n : ℝ) * 1 := by gcongr
      _ ≤ (2 + 2 * C₁) * (ArithmeticFunction.sigma 0 n : ℝ) := by nlinarith
  · intro ρ hρ hβ hγX hYγ
    obtain ⟨hγ12, hγ7, hγ2, -, -⟩ := hT₀ ρ.im (hX.trans hγX)
    have h13 : (13:ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12:ℝ)]
    have hγ1 : 1 ≤ ρ.im := by linarith
    have hγ2' : 2 ≤ ρ.im := by linarith
    have hβ1 : ρ.re < 1 := by
      by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ
    have hβ0 : 1/2 < ρ.re := by linarith
    -- the analytic pieces
    have hshift := H3Proof.shift (N := N) hρ hY1.le hγ2' hβ0 hβ1
    have hright := H3Proof.right_line (N := N) hρ hY0 (c := 5/2 - ρ.re) (by linarith) (by ring)
    have hleft := H3Proof.left_line (N := N) hρ hY0 hη hβ hβ1.le hγ1
    obtain ⟨hsum, htail⟩ := H3Proof.tail_sum (N := N) (ρ := ρ) hη hη4 (by linarith) hY1 hYlog
    have hsplit := H3Proof.dirichlet_split hN1 hNNZ ρ Y
    set F : ℕ → ℂ := fun n => H3Proof.aco N n * (n : ℂ) ^ (-ρ) * (H3Proof.Vfun (n / Y) : ℂ)
      with hF
    have hD := hsum.sum_add_tsum_nat_add (NZ + 1)
    set IR := ∫ v : ℝ, H3Proof.Hfun N ρ Y (((5/2 - ρ.re : ℝ) : ℂ) + v * I) with hIR
    set IL := ∫ v : ℝ, H3Proof.Hfun N ρ Y (((1/2 - ρ.re : ℝ) : ℂ) + v * I) with hIL
    set S' := ∑ n ∈ Finset.Ioc N NZ, F n with hS'
    set tl := ∑' i : ℕ, F (i + (NZ + 1)) with htl
    set J := ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im), H3Proof.Gfun N t with hJ
    have heq : ((H3Proof.Vfun (1 / Y) : ℝ) : ℂ) =
        (1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL - S' - tl := by
      linear_combination (-1 : ℂ) * hright + hD - hsplit
    have hn2π : ‖(1 / (2 * π : ℂ))‖ = 1 / (2 * π) := by
      rw [show (1 / (2 * π : ℂ)) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hVle : H3Proof.Vfun (1 / Y) ≤
        1 / (2 * π) * ‖IR - IL‖ + 1 / (2 * π) * ‖IL‖ + ‖S'‖ + ‖tl‖ := by
      have h0 : H3Proof.Vfun (1 / Y) = ‖((H3Proof.Vfun (1 / Y) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H3Proof.V_nonneg _)]
      rw [h0, heq]
      calc _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL - S'‖ + ‖tl‖ :=
            norm_sub_le _ _
        _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL‖ + ‖S'‖ + ‖tl‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL)‖ + ‖(1 / (2 * π : ℂ)) * IL‖ + ‖S'‖ + ‖tl‖ := by
            gcongr; exact norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul, hn2π]
    -- V(1/Y) ≥ 7/8
    have hlogY : 12 ≤ Real.log Y := by
      rw [← Real.log_exp 12]; exact Real.log_le_log (Real.exp_pos _) hY12
    have he2 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
    have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hVY : H3Proof.Vfun Y ≤ 1 / 8 := by
      refine (H3Proof.V_le_exp hY1.le).trans ?_
      have h16 : (4:ℝ) ^ 2 ≤ (Real.log Y) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      calc Real.exp (-(Real.log Y) ^ 2 / 4) ≤ Real.exp (-4) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 1 / Real.exp 4 := by rw [Real.exp_neg]; ring
        _ ≤ 1 / 8 := by
            apply one_div_le_one_div_of_le (by norm_num)
            rw [he4]
            calc (8:ℝ) ≤ 3 * 3 := by norm_num
              _ ≤ Real.exp 2 * Real.exp 2 := mul_le_mul he2 he2 (by norm_num) (by positivity)
    have hVinv := H3Proof.V_inv hY0
    -- the shift error
    have hπ : 3 < π := Real.pi_gt_three
    have hY3 : Y ^ (3:ℝ) ≤ ρ.im ^ 6 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      calc Y ^ 3 ≤ (ρ.im ^ 2) ^ 3 := pow_le_pow_left₀ hY0.le hYγ 3
        _ = ρ.im ^ 6 := by ring
    have hB : 1 / (2 * π) * ‖IR - IL‖ ≤ 1 / 8 := by
      have h1 : ‖IR - IL‖ ≤ 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2)) := by
        refine hshift.trans ?_
        have hNγ : (N:ℝ) ≤ ρ.im := hNX.trans hγX
        have hE : 0 ≤ Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by positivity
        calc 8 * (16 * (N:ℝ) * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2))
            = 128 * ((N:ℝ) * Y ^ (3:ℝ)) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by ring
          _ ≤ 128 * (ρ.im * ρ.im ^ 6) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
              gcongr
          _ = _ := by ring
      have h2 : 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2)) ≤ 128 / 1000 := by
        calc 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2))
            ≤ 128 * Real.exp 4 * ε₁ := by gcongr
          _ = 128 / 1000 := by rw [hε₁]; field_simp
      have h3 : 1 / (2 * π) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      calc 1 / (2 * π) * ‖IR - IL‖ ≤ 1 / 6 * (128 / 1000) :=
            mul_le_mul h3 (h1.trans h2) (norm_nonneg _) (by norm_num)
        _ ≤ 1 / 8 := by norm_num
    -- the left line
    have hxl : Y ^ (1 / 2 - ρ.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hY1.le (by linarith)
    have hxl0 : 0 ≤ Y ^ (1 / 2 - ρ.re) := (Real.rpow_pos_of_pos hY0 _).le
    have hℓ : 0 ≤ Real.log ρ.im := Real.log_nonneg hγ1
    have hJ0 : 0 ≤ J := by
      rw [hJ]
      exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => H3Proof.G_nonneg N t)
    set Kt := 8 * (N:ℝ) * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0 with hKt
    have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
    have hKt : C₁ * Kt ≤ 1 / 8 := by
      have hNγ : (N:ℝ) ≤ ρ.im := hNX.trans hγX
      have h1 : Kt ≤ 16 * H3Proof.K0 * (ρ.im ^ 2 * Real.exp (-(Real.log ρ.im) ^ 2 / 2)) := by
        rw [hKt]
        have hE := Real.exp_pos (-(Real.log ρ.im) ^ 2 / 2)
        have : (N:ℝ) * (1 + ρ.im) ≤ ρ.im * (2 * ρ.im) :=
          mul_le_mul hNγ (by linarith) (by positivity) (by linarith)
        calc 8 * (N:ℝ) * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0
            = 8 * ((N:ℝ) * (1 + ρ.im)) * (Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0) := by
              ring
          _ ≤ 8 * (ρ.im * (2 * ρ.im)) * (Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0) := by
              gcongr
          _ = _ := by ring
      have h2 : C₁ * Kt ≤ C₁ * (16 * H3Proof.K0 * ε₂) := by
        apply mul_le_mul_of_nonneg_left _ hC₁0.le
        exact h1.trans (by gcongr)
      refine h2.trans ?_
      rw [hε₂]
      rw [show C₁ * (16 * H3Proof.K0 * (1 / (128 * (C₁ * H3Proof.K0 + 1)))) =
        (C₁ * H3Proof.K0) / (8 * (C₁ * H3Proof.K0 + 1)) by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hL : 1 / (2 * π) * ‖IL‖ ≤ C₁ * (Y ^ (1 / 2 - ρ.re) * J) + 1 / 8 := by
      have h1 : 1 / (2 * π) * ‖IL‖ ≤
          1 / (2 * π) * ((Real.exp (1/4) / η) * Y ^ (1 / 2 - ρ.re) * (J + Kt)) :=
        mul_le_mul_of_nonneg_left hleft (by positivity)
      have h2 : 1 / (2 * π) * ((Real.exp (1/4) / η) * Y ^ (1 / 2 - ρ.re) * (J + Kt)) =
          C₁ * (Y ^ (1 / 2 - ρ.re) * J) + Y ^ (1 / 2 - ρ.re) * (C₁ * Kt) := by
        rw [hC₁]; field_simp
      have h3 : Y ^ (1 / 2 - ρ.re) * (C₁ * Kt) ≤ 1 * (1 / 8) :=
        mul_le_mul hxl hKt (by positivity) zero_le_one
      linarith
    -- the tail
    have htl8 : ‖tl‖ ≤ 1 / 8 := by
      refine htail.trans ?_
      rw [div_le_iff₀ hY0]; linarith
    -- conclusion
    have hmain : 1 / 2 ≤ ‖S'‖ + C₁ * (Y ^ (1 / 2 - ρ.re) * J) := by linarith
    have hsumc : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊,
        2 * H3Proof.aco N n * (H3Proof.Vfun (n / Y) : ℂ) * (n : ℂ) ^ (-ρ) = 2 * S' := by
      rw [hS', Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hF]; ring
    have hJeq : (∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
        ‖riemannZeta (1 / 2 + Complex.I * t) *
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖) =
        J := rfl
    rw [hsumc, hJeq, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
    have hP : 0 ≤ Y ^ (1 / 2 - ρ.re) * J := mul_nonneg hxl0 hJ0
    have hfin : (2 + 2 * C₁) * Y ^ (1 / 2 - ρ.re) * J =
        2 * (Y ^ (1 / 2 - ρ.re) * J) + 2 * (C₁ * (Y ^ (1 / 2 - ρ.re) * J)) := by ring
    rw [hfin]
    linarith

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1.H3 := H3_proof
