/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Sudharsan Rajendiran (@SudharsanAnimations) and Claude Opus 5.5, statement commit 9496486003befc161e4b1a4acfc6f65d9a26bd7c, based on the MathOverflow question (https://mathoverflow.net/questions/439510).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #183019.
Source: https://github.com/xor2k/open-math-agents/blob/8ccd185044315b2d559e79922c7cbab256ffe6fa/proofs/mo-439510.lean
Source commit: 8ccd185044315b2d559e79922c7cbab256ffe6fa
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_439510
import Mathlib

/-!
The integrated Airy tail has a vertical contour representation. The Gaussian limit on a
sector gives an identity for its square, and a cubic partial fraction evaluates the
remaining linear integral.
-/

open scoped Topology Real
open Complex Set Filter MeasureTheory Asymptotics
open OMA.S_mo_439510

namespace OMA.Mo439510

private lemma ofReal_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

private lemma ofReal_mul_im (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  simp [Complex.mul_im]

private noncomputable def ray (θ : ℝ) : ℂ := Complex.exp (θ * I)

private lemma norm_ray (θ : ℝ) : ‖ray θ‖ = 1 := by
  simp [ray, Complex.norm_exp]

private lemma ray_re (θ : ℝ) : (ray θ).re = Real.cos θ := by
  simp [ray, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos]
  rfl

private lemma ray_im (θ : ℝ) : (ray θ).im = Real.sin θ := by
  simp [ray, Complex.exp_mul_I]
  rw [← Complex.ofReal_sin]
  rfl

private lemma hasDeriv_ray (θ : ℝ) : HasDerivAt ray (I * ray θ) θ := by
  have hc := (Complex.hasDerivAt_exp ((θ : ℂ) * I)).comp (θ : ℂ)
    ((hasDerivAt_id (θ : ℂ)).mul_const I)
  convert! hc.comp_ofReal using 1
  simp [ray, mul_comm]

private noncomputable def η := ray (Real.pi / 3)
private noncomputable def ω := η ^ 2

private lemma η_re : η.re = 1 / 2 := by simp [η, ray_re, Real.cos_pi_div_three]
private lemma η_im : η.im = Real.sqrt 3 / 2 := by simp [η, ray_im, Real.sin_pi_div_three]
private lemma norm_η : ‖η‖ = 1 := norm_ray _
private lemma η_ne : η ≠ 0 := by
  intro h
  have h' := η_re
  norm_num [h] at h'
private lemma η_cube : η ^ 3 = -1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;>
    simp [pow_succ, Complex.mul_re, Complex.mul_im, η_re, η_im] <;> nlinarith [congrArg (fun x : ℝ => x * Real.sqrt 3) h]
private lemma ω_re : ω.re = -1 / 2 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [ω, pow_two, Complex.mul_re, η_re, η_im]
  nlinarith
private lemma ω_im : ω.im = Real.sqrt 3 / 2 := by
  simp [ω, pow_two, Complex.mul_im, η_re, η_im]
  ring
private lemma ω_cube : ω ^ 3 = 1 := by
  rw [ω, show (η ^ 2) ^ 3 = (η ^ 3) ^ 2 by ring, η_cube]
  norm_num

private lemma uniq {f g f' g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hff : ∀ t, HasDerivAt f' (t * f t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgg : ∀ t, HasDerivAt g' (t * g t) t)
    (h₀ : f 0 = g 0) (h₁ : f' 0 = g' 0) {x : ℝ} (hx : 0 ≤ x) : f x = g x := by
  let v (t : ℝ) (p : ℝ × ℝ) := (p.2, t * p.1)
  let F (t : ℝ) := (f t, f' t)
  let G (t : ℝ) := (g t, g' t)
  have hF (t : ℝ) : HasDerivAt F (v t (F t)) t := (hf t).prodMk (hff t)
  have hG (t : ℝ) : HasDerivAt G (v t (G t)) t := (hg t).prodMk (hgg t)
  have hLip (t : ℝ) (ht : t ∈ Ico 0 x) : LipschitzOnWith ⟨max 1 x, by positivity⟩ (v t) univ := by
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun p q => ?_)
    simp only [v, Prod.dist_eq, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
    have hM : 0 ≤ max 1 x := by positivity
    apply max_le
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · exact mul_le_mul (ht.2.le.trans (le_max_right _ _)) (le_max_left _ _)
        (abs_nonneg _) hM
  have H := ODE_solution_unique_of_mem_Icc_right hLip
    (fun t _ => (hF t).continuousAt.continuousWithinAt)
    (fun t _ => (hF t).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t _ => (hG t).continuousAt.continuousWithinAt)
    (fun t _ => (hG t).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (Prod.ext h₀ h₁ : F 0 = G 0) (show x ∈ Icc 0 x from ⟨hx, le_rfl⟩)
  exact congrArg Prod.fst H

private noncomputable def cubic (x t : ℂ) := t ^ 3 / 3 - x * t

private noncomputable def kernel (n : ℤ) (x t : ℂ) := t ^ n * Complex.exp (cubic x t)

private noncomputable def vertical (a y : ℝ) : ℂ := a + y * I

private lemma vertical_re (a y : ℝ) : (vertical a y).re = a := by simp [vertical]
private lemma vertical_im (a y : ℝ) : (vertical a y).im = y := by simp [vertical]
private lemma vertical_ne {a : ℝ} (ha : 0 < a) (y : ℝ) : vertical a y ≠ 0 := by
  intro h
  simpa [vertical_re, ha.ne'] using congrArg Complex.re h

private lemma cubic_re (x : ℂ) (a y : ℝ) :
    (cubic x (vertical a y)).re = a ^ 3 / 3 - a * y ^ 2 - x.re * a + x.im * y := by
  simp [cubic, pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    vertical_re, vertical_im]
  ring

private lemma gaussian_polynomial (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => (1 + |y| ^ n) * Real.exp (-b * y ^ 2)) := by
  simp_rw [add_mul, one_mul]
  apply (integrable_exp_neg_mul_sq hb).add
  have hh := (integrable_rpow_mul_exp_neg_mul_sq hb (s := n)
    (neg_one_lt_zero.trans_le (Nat.cast_nonneg n))).norm
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (Real.exp_pos _)] using hh

private lemma vertical_bound (n : ℤ) (x : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball x 1, ∀ y : ℝ,
      ‖kernel n z (vertical a y)‖ ≤ C * ((1 + |y| ^ n.natAbs) *
        Real.exp (-(a / 2) * y ^ 2)) := by
  let M := ‖x‖ + 1
  let B := max ((a + 1) ^ n.natAbs) (a⁻¹ ^ n.natAbs)
  let D := a ^ 3 / 3 + M * a + M ^ 2 / (2 * a)
  have hM : 0 ≤ M := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨B * Real.exp D, by positivity, ?_⟩
  intro z hz y
  have hzM : ‖z‖ ≤ M := by
    have hh := norm_add_le (z - x) x
    rw [sub_add_cancel] at hh
    exact hh.trans (by dsimp [M]; linarith [(mem_ball_iff_norm.mp hz).le])
  have hzr := (Complex.abs_re_le_norm z).trans hzM
  have hzi := (Complex.abs_im_le_norm z).trans hzM
  have he : (cubic z (vertical a y)).re ≤ D + (-(a / 2)) * y ^ 2 := by
    rw [cubic_re]
    have hn : -z.re * a ≤ M * a :=
      mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hzr) ha.le
    have hm : z.im * y ≤ M * |y| := by
      calc
        _ ≤ |z.im * y| := le_abs_self _
        _ = |z.im| * |y| := abs_mul _ _
        _ ≤ _ := by gcongr
    have hq : M * |y| ≤ a / 2 * y ^ 2 + M ^ 2 / (2 * a) := by
      have H : M * |y| - a / 2 * y ^ 2 ≤ M ^ 2 / (2 * a) := by
        apply (le_div_iff₀ (by positivity)).2
        nlinarith [sq_nonneg (a * |y| - M),
          congrArg (fun u : ℝ => a^2*u) (sq_abs y)]
      linarith
    dsimp [D]
    linarith
  have ha_lower : a ≤ ‖vertical a y‖ := by
    simpa [vertical_re, abs_of_pos ha] using Complex.abs_re_le_norm (vertical a y)
  have ha_upper : ‖vertical a y‖ ≤ a + |y| := by
    simpa [vertical, norm_mul, abs_of_pos ha] using
      norm_add_le (a : ℂ) ((y : ℂ) * I)
  have hpow : ‖(vertical a y) ^ n‖ ≤ B * (1 + |y| ^ n.natAbs) := by
    rw [norm_zpow]
    cases n with
    | ofNat k =>
      change _ ^ (k : ℤ) ≤ _
      rw [zpow_natCast]
      have h := pow_le_pow_left₀ (norm_nonneg (vertical a y))
        (ha_upper.trans (show a + |y| ≤ (a + 1) * max 1 |y| by
          have h₁ : 1 ≤ max 1 |y| := le_max_left _ _
          have h₂ : |y| ≤ max 1 |y| := le_max_right _ _
          nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h₁)])) k
      rw [mul_pow] at h
      refine h.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) hB)
      change max 1 |y| ^ k ≤ 1 + |y| ^ k
      rcases le_total |y| 1 with h₁ | h₁
      · rw [max_eq_left h₁, one_pow]
        linarith [pow_nonneg (abs_nonneg y) k]
      · rw [max_eq_right h₁]
        linarith
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      refine (pow_le_pow_left₀ (by positivity) (inv_anti₀ ha ha_lower) _).trans ?_
      calc
        _ ≤ B := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right hB (by change 1 ≤ 1 + |y| ^ (k + 1); linarith [pow_nonneg (abs_nonneg y) (k + 1)])
  rw [kernel, norm_mul, Complex.norm_exp]
  calc
    _ ≤ (B * (1 + |y| ^ n.natAbs)) * Real.exp (D + (-(a / 2)) * y ^ 2) :=
      mul_le_mul hpow (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

private lemma continuous_kernel_vertical (n : ℤ) (x : ℂ) {a : ℝ} (ha : 0 < a) :
    Continuous (fun y : ℝ => kernel n x (vertical a y)) := by
  have hv : Continuous (vertical a) := by unfold vertical; fun_prop
  exact (hv.zpow₀ _ (fun y => Or.inl (vertical_ne ha y))).mul (by unfold cubic; fun_prop)

private lemma integrable_vertical (n : ℤ) (x : ℂ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => kernel n x (vertical a y)) := by
  obtain ⟨C, -, hC⟩ := vertical_bound n x ha
  exact ((gaussian_polynomial n.natAbs (by positivity : 0 < a / 2)).const_mul C).mono'
    (continuous_kernel_vertical n x ha).aestronglyMeasurable
    (Eventually.of_forall (hC x (Metric.mem_ball_self zero_lt_one)))

private noncomputable def moment (n : ℤ) (x : ℂ) :=
  (∫ y : ℝ, kernel n x (vertical 1 y)) / (2 * Real.pi)

private lemma moment_deriv (n : ℤ) (x : ℂ) :
    HasDerivAt (moment n) (-moment (n + 1) x) x := by
  obtain ⟨C, -, hC⟩ := vertical_bound (n + 1) x (by norm_num : (0 : ℝ) < 1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => kernel n z (vertical 1 y))
    (F' := fun z y => -kernel (n + 1) z (vertical 1 y))
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (continuous_kernel_vertical n z one_pos).aestronglyMeasurable)
    (integrable_vertical n x one_pos)
    (continuous_kernel_vertical (n + 1) x one_pos).neg.aestronglyMeasurable
    (Eventually.of_forall fun y z hz => by simpa using hC z hz y)
    ((gaussian_polynomial (n + 1).natAbs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C)
    (Eventually.of_forall fun y z _ => by
      let t := vertical 1 y
      have h₁ : HasDerivAt (fun z : ℂ => cubic z t) (-t) z := by
        have h := (hasDerivAt_const z (t ^ 3 / 3)).sub ((hasDerivAt_id z).mul_const t)
        convert! h using 1
        simp
      have hd := h₁.cexp.const_mul (t ^ n)
      convert! hd using 1
      change -kernel (n + 1) z t = _
      rw [kernel, zpow_add₀ (vertical_ne one_pos y), zpow_one]
      ring)
  convert! h.2.div_const (2 * (Real.pi : ℂ)) using 1
  simp [moment, integral_neg, neg_div]

private lemma ne_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  simp [h] at hz

private lemma exp_dslope_primitive (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ∃ G : ℂ → ℂ, ∀ z, HasDerivAt G (dslope f 0 z) z := by
  have hd := (Complex.differentiableOn_dslope (s := univ) (c := (0 : ℂ)) univ_mem).2
    hf.differentiableOn
  simpa [Complex.IsExactOn] using (differentiableOn_univ.mp hd).isExactOn_univ

/- The pole at zero contributes a logarithm to the primitive of the tail kernel. -/
private lemma kernel_primitive (n : ℤ) (hn : -1 ≤ n) (x : ℂ) :
    ∃ G : ℂ → ℂ, ∀ z, 0 < z.re → HasDerivAt G (kernel n x z) z := by
  by_cases hn' : 0 ≤ n
  · lift n to ℕ using hn'
    have h : Differentiable ℂ (kernel (n : ℤ) x) := by
      change Differentiable ℂ (fun z => z ^ (n : ℤ) * Complex.exp (cubic x z))
      simp only [zpow_natCast]
      unfold cubic
      fun_prop
    obtain ⟨G, hG⟩ := h.isExactOn_univ
    exact ⟨G, fun z _ => hG z (mem_univ _)⟩
  have h : n = -1 := by omega
  subst n
  obtain ⟨G, hG⟩ := exp_dslope_primitive (fun z => Complex.exp (cubic x z)) (by
    unfold cubic
    fun_prop)
  refine ⟨G + Complex.log, fun z hz => ?_⟩
  have hz' := ne_of_re_pos hz
  have H := (hG z).add (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz)))
  convert! H using 1
  simp [dslope_of_ne _ hz', slope, cubic, kernel, div_eq_mul_inv]
  ring

private lemma primitive_vertical {G : ℂ → ℂ} {n : ℤ} {x : ℂ}
    (hG : ∀ z, 0 < z.re → HasDerivAt G (kernel n x z) z)
    {a : ℝ} (ha : 0 < a) (l u : ℝ) :
    (∫ y in l..u, I * kernel n x (vertical a y)) =
      G (vertical a u) - G (vertical a l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y _
    have h := (hG (vertical a y) (by rwa [vertical_re])).comp (y : ℂ)
      ((hasDerivAt_id (y : ℂ)).mul_const I |>.const_add (a : ℂ))
    simpa [vertical, mul_comm] using h.comp_ofReal
  · exact ((continuous_kernel_vertical n x ha).const_mul I).intervalIntegrable _ _

private lemma primitive_horizontal_limit {G : ℂ → ℂ} {n : ℤ} {x : ℂ}
    (hG : ∀ z, 0 < z.re → HasDerivAt G (kernel n x z) z)
    {a b : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hab : ∀ᶠ R in atTop, a R ∈ Icc c R ∧ b R ∈ Icc c R)
    {ε : ℝ} (hε : |ε| = 1) :
    Tendsto (fun R => G (vertical (b R) (ε * R)) - G (vertical (a R) (ε * R)))
      atTop (𝓝 0) := by
  let k := n.natAbs
  let M := max (2 ^ k) (c⁻¹ ^ k)
  have hM : 0 ≤ M := by positivity
  have hlim : Tendsto (fun R : ℝ => M * (R ^ (k + 1) * Real.exp (-R))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hab, eventually_ge_atTop (max 1 ((|x.re| + |x.im| + 1) / (c / 2)))] with R hR hlarge
  have h1 : 1 ≤ R := (le_max_left _ _).trans hlarge
  have hR0 : 0 < R := zero_lt_one.trans_le h1
  have hRy : |ε * R| = R := by rw [abs_mul, hε, abs_of_pos hR0, one_mul]
  have hε2 : (ε * R) ^ 2 = R ^ 2 := by rw [← sq_abs, hRy]
  have hlarge' : |x.re| + |x.im| + 1 ≤ c / 2 * R := by
    have := (div_le_iff₀ (show 0 < c / 2 by positivity)).1 ((le_max_right _ _).trans hlarge)
    linarith
  have hpow (d : ℝ) (hd : d ∈ Icc c R) :
      ‖(vertical d (ε * R)) ^ n‖ ≤ M * R ^ k := by
    have hd0 := hc.trans_le hd.1
    have hl : c ≤ ‖vertical d (ε * R)‖ := hd.1.trans (by
      simpa [vertical_re, abs_of_pos hd0] using Complex.abs_re_le_norm (vertical d (ε * R)))
    have hu : ‖vertical d (ε * R)‖ ≤ 2 * R := by
      have hh := norm_add_le (d : ℂ) ((ε * R : ℝ) * I)
      have hu' : ‖vertical d (ε * R)‖ ≤ d + R := by
        simpa only [vertical, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hd0,
          abs_mul, hε, abs_of_pos hR0, norm_I, mul_one, one_mul] using hh
      linarith [hd.2]
    rw [norm_zpow]
    cases n with
    | ofNat m =>
      change _ ^ (m : ℤ) ≤ _
      rw [zpow_natCast]
      refine (pow_le_pow_left₀ (norm_nonneg _) hu m).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    | negSucc m =>
      rw [zpow_negSucc, ← inv_pow]
      exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc hl) _).trans
        ((le_max_right _ _).trans (le_mul_of_one_le_right hM (one_le_pow₀ h1)))
  have hb (d : ℝ) (hd : d ∈ Icc c R) :
      ‖kernel n x (vertical d (ε * R))‖ ≤ M * R ^ k * Real.exp (-R) := by
    rw [kernel, norm_mul, Complex.norm_exp]
    apply mul_le_mul (hpow d hd) (Real.exp_le_exp.mpr _) (by positivity) (by positivity)
    rw [cubic_re, hε2]
    have hd0 := hc.trans_le hd.1
    have hd2 : d ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hd0.le hd.2 2
    have h₁ : d ^ 3 ≤ d * R ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hd2 hd0.le]
    have h₂ : c * R ^ 2 ≤ d * R ^ 2 := mul_le_mul_of_nonneg_right hd.1 (by positivity)
    have h₃ : -x.re * d ≤ |x.re| * R :=
      mul_le_mul (neg_le_abs _) hd.2 hd0.le (abs_nonneg _)
    have h₄ : x.im * (ε * R) ≤ |x.im| * R := by
      simpa [abs_mul, hRy] using le_abs_self (x.im * (ε * R))
    nlinarith [mul_le_mul_of_nonneg_right hlarge' hR0.le, mul_nonneg hc.le (sq_nonneg R)]
  have hd (d : ℝ) (hd : d ∈ Icc c R) : HasDerivWithinAt
      (fun a : ℝ => G (vertical a (ε * R))) (kernel n x (vertical d (ε * R))) (Icc c R) d := by
    have h := (hG (vertical d (ε * R)) (by rw [vertical_re]; exact hc.trans_le hd.1)).comp
      (d : ℂ) ((hasDerivAt_id (d : ℂ)).add_const (((ε * R : ℝ) : ℂ) * I))
    simpa [vertical] using h.comp_ofReal.hasDerivWithinAt
  have H := (convex_Icc c R).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hR.1 hR.2
  have hdist : ‖b R - a R‖ ≤ R := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hR.1.1, hR.1.2, hR.2.1, hR.2.2]
  refine H.trans ?_
  rw [pow_succ]
  calc
    _ ≤ (M * R ^ k * Real.exp (-R)) * R := by gcongr
    _ = _ := by ring

private lemma moment_shift_real (n : ℤ) (hn : -1 ≤ n) (x : ℂ) {a : ℝ} (ha : 0 < a) :
    moment n x = (∫ y : ℝ, kernel n x (vertical a y)) / (2 * Real.pi) := by
  obtain ⟨G, hG⟩ := kernel_primitive n hn x
  have hpos : 0 < min 1 a := lt_min one_pos ha
  have hab : ∀ᶠ R : ℝ in atTop, (1 : ℝ) ∈ Icc (min 1 a) R ∧ a ∈ Icc (min 1 a) R := by
    filter_upwards [eventually_ge_atTop (max 1 a)] with R hR
    exact ⟨⟨min_le_left _ _, (le_max_left _ _).trans hR⟩,
      ⟨min_le_right _ _, (le_max_right _ _).trans hR⟩⟩
  have h₁ := primitive_horizontal_limit hG hpos hab (ε := 1) (by norm_num)
  have h₂ := primitive_horizontal_limit hG hpos hab (ε := -1) (by norm_num)
  have hv₁ := intervalIntegral_tendsto_integral
    ((integrable_vertical n x one_pos).const_mul I) tendsto_neg_atTop_atBot tendsto_id
  have hv₂ := intervalIntegral_tendsto_integral
    ((integrable_vertical n x ha).const_mul I) tendsto_neg_atTop_atBot tendsto_id
  have hzero : Tendsto (fun R : ℝ => (∫ y in -R..R, I * kernel n x (vertical a y)) -
      (∫ y in -R..R, I * kernel n x (vertical 1 y))) atTop (𝓝 0) := by
    have hh := h₁.sub h₂
    simp only [one_mul, neg_one_mul, sub_zero] at hh
    refine hh.congr fun R => ?_
    rw [primitive_vertical hG ha, primitive_vertical hG one_pos]
    abel
  have h := tendsto_nhds_unique (hv₂.sub hv₁) hzero
  simp only [integral_const_mul, sub_eq_zero] at h
  unfold moment
  rw [mul_left_cancel₀ I_ne_zero h]

private lemma moment_shift (n : ℤ) (hn : -1 ≤ n) (x w : ℂ) (hw : 0 < w.re) :
    moment n x = (∫ y : ℝ, kernel n x (w + y * I)) / (2 * Real.pi) := by
  rw [moment_shift_real n hn x hw]
  congr 1
  rw [← integral_add_right_eq_self (fun y => kernel n x (vertical w.re y)) w.im]
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  apply Complex.ext <;> simp [vertical, Complex.mul_re, Complex.mul_im, add_comm]

private lemma moment_ode (x : ℂ) : moment 2 x = x * moment 0 x := by
  have hD (y : ℝ) : HasDerivAt (fun y : ℝ => kernel 0 x (vertical 1 y))
      (I * (kernel 2 x (vertical 1 y) - x * kernel 0 x (vertical 1 y))) y := by
    let t := vertical 1 y
    have h₁ : HasDerivAt (fun t => cubic x t) (t ^ 2 - x) t := by
      have h := ((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_id t).const_mul x)
      convert! h using 1
      norm_num [cubic, Pi.sub_apply]
    have h := h₁.cexp.comp (y : ℂ)
      ((hasDerivAt_id (y : ℂ)).mul_const I |>.const_add 1)
    convert h.comp_ofReal using 1
    · simp [kernel, vertical]
    · simp [kernel, t]
      ring
  obtain ⟨C, -, hC⟩ := vertical_bound 0 x (a := 1) one_pos
  have hlim : Tendsto (fun y : ℝ => kernel 0 x (vertical 1 y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall (hC x (Metric.mem_ball_self zero_lt_one))) ?_
    have h₁ : Tendsto (fun y : ℝ => -(1 / 2) * y ^ 2) atTop atBot := by
      simpa using (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0)
    simpa [mul_assoc, ← two_mul] using (Real.tendsto_exp_atBot.comp h₁).const_mul (C * 2)
  have hlim' : Tendsto (fun y : ℝ => kernel 0 x (vertical 1 y)) atBot (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall (hC x (Metric.mem_ball_self zero_lt_one))) ?_
    have h₁ : Tendsto (fun y : ℝ => -(1 / 2) * y ^ 2) atTop atBot := by
      simpa using (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0)
    have hh := ((Real.tendsto_exp_atBot.comp h₁).const_mul (C * 2)).comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def, mul_assoc, ← two_mul] using hh
  have hi := ((integrable_vertical 2 x one_pos).sub
    ((integrable_vertical 0 x one_pos).const_mul x)).const_mul I
  have h := integral_of_hasDerivAt_of_tendsto hD hi hlim' hlim
  rw [sub_self, integral_const_mul, integral_sub (integrable_vertical 2 x one_pos)
    ((integrable_vertical 0 x one_pos).const_mul x), integral_const_mul, mul_eq_zero] at h
  have H := sub_eq_zero.mp (h.resolve_left I_ne_zero)
  unfold moment
  rw [H]
  ring

private noncomputable def η' := ray (-(Real.pi / 3))

private lemma η'_re : η'.re = 1 / 2 := by simp [η', ray_re, Real.cos_pi_div_three]
private lemma η'_im : η'.im = -(Real.sqrt 3 / 2) := by simp [η', ray_im, Real.sin_pi_div_three]
private lemma η'_ne : η' ≠ 0 := ne_of_re_pos (by rw [η'_re]; norm_num)
private lemma η'_cube : η' ^ 3 = -1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;>
    simp [pow_succ, Complex.mul_re, Complex.mul_im, η'_re, η'_im] <;>
    nlinarith [congrArg (fun x : ℝ => x * Real.sqrt 3) h]

private lemma radical_pos : 0 < Real.sqrt 3 / 2 := by positivity

/- On the rays at angles ±π/3 the cubic exponential is real and decreasing. -/
private lemma moment_of_radial {G : ℂ → ℂ} {n : ℤ} {L : ℂ}
    (hG : ∀ z, 0 < z.re → HasDerivAt G (kernel n 0 z) z)
    (hL : Tendsto (fun R : ℝ => G (R * η) - G (R * η')) atTop (𝓝 L)) :
    moment n 0 = L / (2 * Real.pi * I) := by
  have hS : 1 ≤ Real.sqrt 3 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hR : Tendsto (fun R : ℝ => R / (Real.sqrt 3 / 2)) atTop atTop :=
    tendsto_id.atTop_div_const radical_pos
  have hab : ∀ᶠ R : ℝ in atTop, (1 : ℝ) ∈ Icc 1 R ∧ R / Real.sqrt 3 ∈ Icc 1 R := by
    filter_upwards [eventually_ge_atTop (Real.sqrt 3)] with R hR'
    refine ⟨⟨le_rfl, hS.trans hR'⟩, ⟨?_, ?_⟩⟩
    · exact (le_div_iff₀ (by positivity)).2 (by simpa using hR')
    · exact (div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right (zero_le_one.trans (hS.trans hR')) hS)
  have hp := primitive_horizontal_limit hG one_pos hab (ε := 1) (by norm_num)
  have hm := primitive_horizontal_limit hG one_pos hab (ε := -1) (by norm_num)
  have hvert := intervalIntegral_tendsto_integral
    ((integrable_vertical n 0 one_pos).const_mul I) tendsto_neg_atTop_atBot tendsto_id
  have heq : Tendsto (fun R : ℝ => ∫ y in -R..R, I * kernel n 0 (vertical 1 y))
      atTop (𝓝 L) := by
    have hh := ((hL.comp hR).sub hp).add hm
    simp only [sub_zero, add_zero, one_mul, neg_one_mul] at hh
    refine hh.congr fun R => ?_
    have h₁ : ((R / (Real.sqrt 3 / 2) : ℝ) : ℂ) * η = vertical (R / Real.sqrt 3) R := by
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im,
        η_re, η_im, vertical_re, vertical_im] <;> field_simp <;> ring
    have h₂ : ((R / (Real.sqrt 3 / 2) : ℝ) : ℂ) * η' = vertical (R / Real.sqrt 3) (-R) := by
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im,
        η'_re, η'_im, vertical_re, vertical_im] <;> field_simp <;> ring
    change G _ - G _ - (G _ - G _) + (G _ - G _) = _
    rw [h₁, h₂, primitive_vertical hG one_pos]
    abel
  have h := tendsto_nhds_unique hvert heq
  rw [integral_const_mul] at h
  unfold moment
  rw [← h]
  field_simp

private lemma moment_zero_neg_one : moment (-1) 0 = 1 / 3 := by
  obtain ⟨G, hG⟩ := exp_dslope_primitive Complex.exp Complex.differentiable_exp
  let H (z : ℂ) := G (z ^ 3 / 3) / 3 + Complex.log z
  have hH (z : ℂ) (hz : 0 < z.re) : HasDerivAt H (kernel (-1) 0 z) z := by
    have hz' := ne_of_re_pos hz
    have hz₀ : z ^ 3 / 3 ≠ 0 := div_ne_zero (pow_ne_zero _ hz') (by norm_num)
    have hd : HasDerivAt (fun z : ℂ => z ^ 3 / 3) (z ^ 2) z := by
      convert! (hasDerivAt_pow 3 z).div_const 3 using 1
      norm_num
    have h := (((hG _).comp z hd).div_const 3).add
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz)))
    convert! h using 1
    rw [dslope_of_ne _ hz₀]
    simp [slope, kernel, cubic, sub_eq_add_neg, div_eq_mul_inv]
    field_simp
    ring
  have hlog (θ : ℝ) (h₁ : -Real.pi < θ) (h₂ : θ ≤ Real.pi) :
      Complex.log (ray θ) = θ * I := by
    exact Complex.log_exp (by simpa using h₁) (by simpa using h₂)
  have hlim : Tendsto (fun R : ℝ => H (R * η) - H (R * η')) atTop
      (𝓝 ((2 * Real.pi / 3 : ℝ) * I)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    unfold H
    rw [mul_pow, mul_pow, η_cube, η'_cube,
      Complex.log_ofReal_mul hR η_ne, Complex.log_ofReal_mul hR η'_ne]
    have h₁ : Complex.log η = (Real.pi / 3 : ℝ) * I :=
      hlog _ (by have := Real.pi_pos; linarith) (by have := Real.pi_pos; linarith)
    have h₂ : Complex.log η' = (-(Real.pi / 3) : ℝ) * I :=
      hlog _ (by have := Real.pi_pos; linarith) (by have := Real.pi_pos; linarith)
    rw [h₁, h₂]
    push_cast
    ring
  rw [moment_of_radial hH hlim]
  field_simp [Real.pi_ne_zero, I_ne_zero]
  push_cast
  ring

private lemma moment_zero_nat (n : ℕ) :
    moment (n : ℤ) 0 = (η ^ (n + 1) - η' ^ (n + 1)) *
      ((3 : ℝ) ^ (((n : ℝ) + 1) / 3) * Real.Gamma (((n : ℝ) + 1) / 3) / 3 : ℝ) /
      (2 * Real.pi * I) := by
  have hD : Differentiable ℂ (kernel (n : ℤ) 0) := by
    change Differentiable ℂ (fun z => z ^ (n : ℤ) * Complex.exp (cubic 0 z))
    simp only [zpow_natCast]
    unfold cubic
    fun_prop
  obtain ⟨G, hG⟩ := hD.isExactOn_univ
  simp only [mem_univ, forall_const] at hG
  let f (r : ℝ) := r ^ n * Real.exp (-(1 / 3) * r ^ 3)
  have hfc : Continuous f := by unfold f; fun_prop
  have hfi : IntegrableOn f (Ioi 0) := by
    simpa only [f, Real.rpow_natCast, Real.rpow_ofNat] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := n) (b := 1/3)
        (neg_one_lt_zero.trans_le (Nat.cast_nonneg n)) (by norm_num) (by norm_num))
  have he (q : ℂ) (hq : q ^ 3 = -1) (R : ℝ) :
      G (R * q) - G 0 = q ^ (n + 1) * ((∫ r in 0..R, f r) : ℝ) := by
    have hd (r : ℝ) : HasDerivAt (fun r : ℝ => G (r * q))
        (q ^ (n + 1) * (f r : ℝ)) r := by
      have hh := ((hG ((r : ℂ) * q)).comp (r : ℂ)
        ((hasDerivAt_id (r : ℂ)).mul_const q)).comp_ofReal
      convert! hh using 1
      simp only [kernel, zpow_natCast, cubic, zero_mul, sub_zero, mul_pow, hq, f,
        ofReal_mul, ofReal_pow, ofReal_exp, ofReal_neg, ofReal_div, ofReal_one,
        ofReal_ofNat, pow_succ q n]
      have hExp : cexp (-(1 / 3 : ℂ) * (r : ℂ) ^ 3) =
          cexp (((r : ℂ) ^ 3 * -1) / 3) := by congr 1; ring
      rw [hExp]
      ring
    have hfcc : Continuous (fun r : ℝ => q ^ (n + 1) * (f r : ℝ)) := by fun_prop
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hd r) (hfcc.intervalIntegrable 0 R)
    have hc : (∫ x in 0..R, (f x : ℂ)) = Complex.ofReal (∫ x in 0..R, f x) :=
      (Complex.ofRealCLM.intervalIntegral_comp_comm (hfc.intervalIntegrable 0 R))
    rw [intervalIntegral.integral_const_mul, hc] at hi
    simpa using hi.symm
  have hL : Tendsto (fun R : ℝ => G (R * η) - G (R * η')) atTop
      (𝓝 ((η ^ (n + 1) - η' ^ (n + 1)) * ((∫ r in Ioi 0, f r) : ℝ))) := by
    have hh := (Complex.continuous_ofReal.tendsto _).comp
      (intervalIntegral_tendsto_integral_Ioi 0 hfi tendsto_id)
    refine (hh.const_mul _).congr fun R => ?_
    simp only [Function.comp_apply, id_eq]
    rw [sub_mul, ← he η η_cube, ← he η' η'_cube]
    ring
  rw [moment_of_radial (fun z _ => hG z) hL]
  have hi := integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := (n : ℝ)) (b := 1/3)
    (by norm_num) (neg_one_lt_zero.trans_le (Nat.cast_nonneg n)) (by norm_num)
  simp_rw [Real.rpow_natCast, Real.rpow_ofNat] at hi
  unfold f
  rw [hi, one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 3
  ring

private noncomputable def tail := moment (-1)

private lemma tail_deriv (x : ℂ) : HasDerivAt tail (-moment 0 x) x := by
  simpa [tail] using moment_deriv (-1) x

private lemma moment_differentiable (n : ℤ) : Differentiable ℂ (moment n) :=
  fun x => (moment_deriv n x).differentiableAt

private lemma moment_conj_real (n : ℤ) (x : ℝ) : star (moment n x) = moment n x := by
  have he (y : ℝ) : star (kernel n x (vertical 1 y)) = kernel n x (vertical 1 (-y)) := by
    have H : (starRingEnd ℂ) (vertical 1 y) = vertical 1 (-y) := by
      apply Complex.ext <;> simp [vertical_re, vertical_im]
    change (starRingEnd ℂ) (kernel n x (vertical 1 y)) = _
    rw [kernel, map_mul, map_zpow₀, ← Complex.exp_conj]
    simp [kernel, cubic, H, map_ofNat]
  unfold moment
  change (starRingEnd ℂ) ((∫ y : ℝ, kernel n x (vertical 1 y)) / (2 * Real.pi)) = _
  rw [map_div₀]
  have hs : (star (∫ y : ℝ, kernel n x (vertical 1 y)) : ℂ) =
      ∫ y : ℝ, star (kernel n x (vertical 1 y)) :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_vertical n x one_pos)).symm
  change (star (∫ y : ℝ, kernel n x (vertical 1 y))) / _ = _
  rw [hs]
  simp_rw [he]
  rw [integral_neg_eq_self (fun y : ℝ => kernel n x (vertical 1 y))]
  simp [map_ofNat]

private lemma gamma_reflection_third :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring,
    show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  convert h using 1
  ring

private lemma moment0_initial :
    moment 0 0 = (1 / ((3 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (2 / 3)) : ℝ) := by
  have hi := moment_zero_nat 0
  norm_num at hi
  rw [hi]
  have he : η - η' = (Real.sqrt 3 : ℂ) * I := by
    apply Complex.ext <;> simp [η_re, η'_re, η_im, η'_im]
  rw [he]
  have hpow : (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hp := Real.pi_ne_zero
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hg := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have hg' := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have hpp : (3 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
  have H : (Real.sqrt 3 * ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3) / 3)) /
      (2 * Real.pi) = 1 / ((3 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (2 / 3)) := by
    field_simp
    have H := (eq_div_iff hs).mp gamma_reflection_third
    calc
      _ = ((3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) * Real.sqrt 3) := by ring
      _ = _ := by rw [hpow, H]; ring
  rw [← H]
  push_cast
  ring_nf
  field_simp [I_ne_zero]

private lemma moment1_initial :
    moment 1 0 = (1 / ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3)) : ℝ) := by
  have hi := moment_zero_nat 1
  norm_num at hi
  rw [hi]
  have he : η ^ 2 - η' ^ 2 = (Real.sqrt 3 : ℂ) * I := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im,
      η_re, η'_re, η_im, η'_im]
    ring
  rw [he]
  have hpow : (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hp := Real.pi_ne_zero
  have hg := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have hpp : (3 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
  have H : (Real.sqrt 3 * ((3 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (2 / 3) / 3)) /
      (2 * Real.pi) = 1 / ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3)) := by
    field_simp
    have H := (eq_div_iff hs).mp gamma_reflection_third
    calc
      _ = ((3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) * Real.sqrt 3) := by ring
      _ = _ := by rw [hpow, H]; ring
  rw [← H]
  push_cast
  ring_nf
  field_simp [I_ne_zero]

private noncomputable def A (x : ℝ) : ℝ := 1 / 3 - (tail x).re
private noncomputable def B (x : ℝ) : ℝ := -2 * (tail (ω * x)).im
private noncomputable def a (x : ℝ) : ℝ := (moment 0 x).re
private noncomputable def b (x : ℝ) : ℝ := 2 * (ω * moment 0 (ω * x)).im

private lemma real_deriv_re {F : ℝ → ℂ} {v : ℂ} {x : ℝ} (h : HasDerivAt F v x) :
    HasDerivAt (fun t => (F t).re) v.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma real_deriv_im {F : ℝ → ℂ} {v : ℂ} {x : ℝ} (h : HasDerivAt F v x) :
    HasDerivAt (fun t => (F t).im) v.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma rotated_deriv (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => moment n (ω * t)) (-moment (n + 1) (ω * x) * ω) x := by
  have H := ((moment_deriv n (ω * x)).comp (x : ℂ)
    ((hasDerivAt_id (x : ℂ)).const_mul ω)).comp_ofReal
  convert! H using 1
  simp

private lemma A_deriv (x : ℝ) : HasDerivAt A (a x) x := by
  have H := (hasDerivAt_const x (1 / 3 : ℝ)).sub
    (real_deriv_re (tail_deriv (x : ℂ)).comp_ofReal)
  convert! H using 1
  simp [a]

private lemma B_deriv (x : ℝ) : HasDerivAt B (b x) x := by
  have h := (real_deriv_im (rotated_deriv (-1) x)).const_mul (-2)
  convert! h using 1
  simp only [b, Int.reduceNeg, Int.reduceAdd, neg_mul, neg_im]
  rw [mul_comm (moment 0 _) ω]
  ring

private lemma a_deriv (x : ℝ) : HasDerivAt a (-(moment 1 x).re) x := by
  have H := real_deriv_re (moment_deriv 0 (x : ℂ)).comp_ofReal
  convert! H using 1

private lemma a_deriv₂ (x : ℝ) :
    HasDerivAt (fun t : ℝ => -(moment 1 t).re) (x * a x) x := by
  have H := (real_deriv_re (moment_deriv 1 (x : ℂ)).comp_ofReal).neg
  convert! H using 1
  simp [a, moment_ode]

private noncomputable def b₁ (x : ℝ) : ℝ := -2 * (ω ^ 2 * moment 1 (ω * x)).im

private lemma b_deriv (x : ℝ) : HasDerivAt b (b₁ x) x := by
  have h := (real_deriv_im ((rotated_deriv 0 x).const_mul ω)).const_mul 2
  convert! h using 1
  simp only [b₁, Int.reduceAdd, neg_mul, mul_neg, neg_im]
  rw [show ω * (moment 1 (ω * ↑x) * ω) = ω ^ 2 * moment 1 (ω * ↑x) by ring]

private lemma rotated_ode_algebra (x : ℝ) :
    ω ^ 2 * (moment 2 (ω * x) * ω) = (x : ℂ) * (ω * moment 0 (ω * x)) := by
  rw [moment_ode]
  linear_combination ((x : ℂ) * ω * moment 0 (ω * ↑x)) * ω_cube

private lemma b_deriv₂ (x : ℝ) : HasDerivAt b₁ (x * b x) x := by
  have h := (real_deriv_im ((rotated_deriv 1 x).const_mul (ω ^ 2))).const_mul (-2)
  convert! h using 1
  simp only [b, Int.reduceAdd, neg_mul, mul_neg, neg_im, rotated_ode_algebra, ofReal_mul_im]
  ring

private lemma rotated_real (x : ℝ) (hx : 0 ≤ x) :
    (tail (ω * x)).re = 1 / 3 + A x / 2 := by
  let f (t : ℝ) := (ω * moment 0 (ω * t)).re
  let df (t : ℝ) := (-(ω ^ 2 * moment 1 (ω * t))).re
  have hf (t : ℝ) : HasDerivAt f (df t) t := by
    have h := real_deriv_re ((rotated_deriv 0 t).const_mul ω)
    convert! h using 1
    unfold df
    congr 1
    norm_num
    ring
  have hdf (t : ℝ) : HasDerivAt df (t * f t) t := by
    have h := (real_deriv_re ((rotated_deriv 1 t).const_mul (ω ^ 2))).neg
    convert! h using 1
    simp only [f, Int.reduceAdd, neg_mul, mul_neg, neg_re, neg_neg, rotated_ode_algebra,
      ofReal_mul_re]
  have hω₂ : (ω ^ 2).re = -1 / 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    simp [pow_two, Complex.mul_re, ω_re, ω_im]
    nlinarith
  have hf0 : f 0 = -(a 0) / 2 := by simp [f, a, moment0_initial, ω_re]; ring
  have hdf0 : df 0 = (moment 1 0).re / 2 := by
    simp [df, moment1_initial, hω₂]
    ring
  have he (t : ℝ) (ht : 0 ≤ t) : f t = -(a t) / 2 := by
    have ha (u : ℝ) : HasDerivAt (fun v => -(a v) / 2) ((moment 1 u).re / 2) u := by
      convert! (a_deriv u).neg.div_const 2 using 1
      simp
    have ha₂ (u : ℝ) : HasDerivAt (fun v : ℝ => (moment 1 v).re / 2) (u * (-(a u) / 2)) u := by
      convert! (a_deriv₂ u).neg.div_const 2 using 1
      · funext t
        simp only [Pi.neg_apply, neg_neg]
      · ring
    exact uniq hf hdf ha ha₂ hf0 (by simpa using hdf0) ht
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => (tail (ω * u)).re) (-f t) t := by
    have h := real_deriv_re (rotated_deriv (-1) t)
    convert! h using 1
    simp [f, mul_comm]
  have hF (t : ℝ) : ContinuousAt (fun u : ℝ => (tail (ω * u)).re) t := (hd t).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).neg.intervalIntegrable 0 x)
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (A_deriv t).div_const 2)
    ((continuous_iff_continuousAt.mpr fun t => (a_deriv t).continuousAt).div_const 2
      |>.intervalIntegrable 0 x)
  have same : (∫ t in 0..x, -f t) = ∫ t in 0..x, a t / 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    intro t ht
    change -f t = a t / 2
    rw [he t ht.1]
    ring
  rw [hi, hi'] at same
  simp [A, tail, moment_zero_neg_one] at same ⊢
  linarith

private lemma b_initial :
    b 0 = 1 / ((3 : ℝ) ^ ((1 : ℝ) / 6) * Real.Gamma (2 / 3)) := by
  have H : Real.sqrt 3 * (3 : ℝ) ^ ((1 : ℝ) / 6) = (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  simp only [b, ofReal_zero, mul_zero, moment0_initial, ofReal_im, ofReal_re, Complex.mul_im, mul_zero, zero_add, ω_im]
  rw [← H]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne']

private lemma b₁_initial :
    b₁ 0 = (3 : ℝ) ^ ((1 : ℝ) / 6) / Real.Gamma (1 / 3) := by
  have H : (3 : ℝ) ^ ((1 : ℝ) / 6) * (3 : ℝ) ^ ((1 : ℝ) / 3) = Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  have hω : (ω ^ 2).im = -(Real.sqrt 3 / 2) := by
    simp [pow_two, Complex.mul_im, ω_re, ω_im]
    ring
  simp only [b₁, ofReal_zero, mul_zero, moment1_initial, ofReal_im, ofReal_re, Complex.mul_im, mul_zero, zero_add, hω]
  rw [← H]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne']

private lemma airy_derivs {f : ℝ → ℝ} (hf : AirySol f) :
    (∀ x, HasDerivAt f (deriv f x) x) ∧ (∀ x, HasDerivAt (deriv f) (x * f x) x) := by
  refine ⟨fun x => (hf.1.differentiable (by norm_num) x).hasDerivAt, fun x => ?_⟩
  rw [← hf.2]
  have hh : ContDiff ℝ (1+1) f := hf.1
  exact (hh.deriv'.differentiable (by norm_num) x).hasDerivAt

private lemma primitives_identify {Ai Bi : ℝ → ℝ} (hAi : AirySol Ai) (hBi : AirySol Bi)
    (hA0 : Ai 0 = 1 / ((3 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (2 / 3)))
    (hA1 : deriv Ai 0 = -1 / ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3)))
    (hB0 : Bi 0 = 1 / ((3 : ℝ) ^ ((1 : ℝ) / 6) * Real.Gamma (2 / 3)))
    (hB1 : deriv Bi 0 = (3 : ℝ) ^ ((1 : ℝ) / 6) / Real.Gamma (1 / 3))
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, Ai t) = A x ∧ (∫ t in (0 : ℝ)..x, Bi t) = B x := by
  have HA (t : ℝ) (ht : 0 ≤ t) : Ai t = a t :=
    uniq (airy_derivs hAi).1 (airy_derivs hAi).2 a_deriv a_deriv₂
      (by simp [a, hA0, moment0_initial])
      (by simp [hA1, moment1_initial, neg_div]) ht
  have HB (t : ℝ) (ht : 0 ≤ t) : Bi t = b t :=
    uniq (airy_derivs hBi).1 (airy_derivs hBi).2 b_deriv b_deriv₂
      (hB0.trans b_initial.symm) (hB1.trans b₁_initial.symm) ht
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => A_deriv t)
    ((continuous_iff_continuousAt.mpr fun t => (a_deriv t).continuousAt).intervalIntegrable 0 x)
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => B_deriv t)
    ((continuous_iff_continuousAt.mpr fun t => (b_deriv t).continuousAt).intervalIntegrable 0 x)
  have hA : (∫ t in (0 : ℝ)..x, Ai t) = ∫ t in (0 : ℝ)..x, a t :=
    intervalIntegral.integral_congr (fun t ht => HA t ((uIcc_of_le hx ▸ ht).1))
  have hB : (∫ t in (0 : ℝ)..x, Bi t) = ∫ t in (0 : ℝ)..x, b t :=
    intervalIntegral.integral_congr (fun t ht => HB t ((uIcc_of_le hx ▸ ht).1))
  constructor
  · rw [hA, ha]
    simp [A, tail, moment_zero_neg_one]
  · rw [hB, hb]
    simp [B, tail, moment_zero_neg_one]

/- Rescaling the vertical contour at the saddle gives a Gaussian limit. -/
private noncomputable def saddle (r : ℝ) (q : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-q * (u : ℂ) ^ 2 - I * ((u / Real.sqrt r : ℝ) : ℂ) ^ 3 / 3) /
    (q + I * ((u / (r * Real.sqrt r) : ℝ) : ℂ))

private noncomputable def scaled (r : ℝ) (q : ℂ) : ℂ :=
  (∫ u : ℝ, saddle r q u) / (2 * Real.pi)

private lemma saddle_norm (r : ℝ) (q : ℂ) (hq : 1 / 2 ≤ q.re) (u : ℝ) :
    ‖saddle r q u‖ ≤ 2 * Real.exp (-(1 / 2) * u ^ 2) := by
  have hden : 1 / 2 ≤ ‖q + I * ((u / (r * Real.sqrt r) : ℝ) : ℂ)‖ := by
    have H := Complex.abs_re_le_norm (q + I * ((u / (r * Real.sqrt r) : ℝ) : ℂ))
    have hRe : (q + I * ((u / (r * Real.sqrt r) : ℝ) : ℂ)).re = q.re := by
      simp only [add_re, Complex.mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hRe, abs_of_nonneg (show 0 ≤ q.re by linarith)] at H
    exact hq.trans H
  have hex : ‖Complex.exp (-q * (u : ℂ) ^ 2 - I * ((u / Real.sqrt r : ℝ) : ℂ) ^ 3 / 3)‖
      ≤ Real.exp (-(1 / 2) * u ^ 2) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    norm_cast
    simp [Complex.mul_re, Complex.div_ofNat_re, -ofReal_pow]
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg u)]
  rw [saddle, norm_div]
  calc
    _ ≤ Real.exp (-(1 / 2) * u ^ 2) / (1 / 2) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) hden |>.trans'
        (div_le_div_of_nonneg_right hex (norm_nonneg _))
    _ = _ := by ring

private lemma saddle_meas (r : ℝ) (q : ℂ) (hq : 1 / 2 ≤ q.re) :
    Continuous (saddle r q) := by
  unfold saddle
  refine (by fun_prop : Continuous (fun u : ℝ =>
    Complex.exp (-q * (u : ℂ) ^ 2 - I * ((u / Real.sqrt r : ℝ) : ℂ) ^ 3 / 3))).div
    (by fun_prop) fun u => ne_of_re_pos (by
      simp only [add_re, Complex.mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      linarith)

private lemma scaled_norm (r : ℝ) (q : ℂ) (hq : 1 / 2 ≤ q.re) :
    ‖scaled r q‖ ≤ (∫ u : ℝ, 2 * Real.exp (-(1 / 2) * u ^ 2)) / (2 * Real.pi) := by
  rw [scaled, norm_div, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (norm_integral_le_of_norm_le
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2)
    (Eventually.of_forall (saddle_norm r q hq))) (by positivity)

private lemma saddle_formula {r : ℝ} (hr : 0 < r) {q : ℂ} (hq : 0 < q.re) :
    tail (((r : ℂ) * q) ^ 2) * Complex.exp (2 / 3 * ((r : ℂ) * q) ^ 3) =
      scaled r q / ((r * Real.sqrt r : ℝ) : ℂ) := by
  let w : ℂ := r * q
  have hw : 0 < w.re := by simp [w, hr, hq]
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hss : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  change tail (w^2) * Complex.exp (2/3*w^3) = _
  rw [tail, moment_shift (-1) (by norm_num) _ w hw]
  have he (y : ℝ) : kernel (-1) (w ^ 2) (w + y * I) =
      Complex.exp (-(2 / 3) * w ^ 3) *
        (Complex.exp (-w * (y : ℂ) ^ 2 - I * (y : ℂ) ^ 3 / 3) / (w + y * I)) := by
    have H : cubic (w ^ 2) (w + y * I) =
        -(2 / 3) * w ^ 3 + (-w * (y : ℂ) ^ 2 - I * (y : ℂ) ^ 3 / 3) := by
      unfold cubic
      have hI := Complex.I_sq
      linear_combination
        ((w : ℂ) * (y : ℂ)^2 + (y : ℂ)^3*I/3) * hI
    rw [kernel, zpow_neg_one, H, Complex.exp_add]
    ring
  simp_rw [he, integral_const_mul]
  have hExp : Complex.exp (-(2/3) * w ^ 3) * Complex.exp (2/3 * w ^ 3) = 1 := by
    rw [← Complex.exp_add, show -(2/3 : ℂ) * w^3 + 2/3*w^3 = 0 by ring, Complex.exp_zero]
  let F (y : ℝ) := Complex.exp (-w * (y : ℂ)^2 - I * (y : ℂ)^3 / 3) / (w + y * I)
  change Complex.exp (-(2 / 3) * w ^ 3) * (∫ y : ℝ, F y) / (2 * Real.pi) *
      Complex.exp (2 / 3 * w ^ 3) = _
  rw [show ∀ z : ℂ, Complex.exp (-(2 / 3) * w ^ 3) * z / (2 * Real.pi) *
      Complex.exp (2 / 3 * w ^ 3) = z / (2 * Real.pi) by
    intro z; linear_combination (z / (2 * Real.pi)) * hExp]
  have hscale := Measure.integral_comp_div F (Real.sqrt r)
  rw [abs_of_pos hs] at hscale
  have hsmul : (∫ y : ℝ, F y) = (Real.sqrt r : ℂ)⁻¹ * ∫ u : ℝ, F (u / Real.sqrt r) := by
    rw [hscale, real_smul, inv_mul_cancel_left₀ (ofReal_ne_zero.mpr hs.ne')]
  rw [hsmul]
  have hh (u : ℝ) : F (u / Real.sqrt r) = (r : ℂ)⁻¹ * saddle r q u := by
    have hhE : -w * ((u / Real.sqrt r : ℝ) : ℂ) ^ 2 = -q * (u : ℂ) ^ 2 := by
      push_cast
      rw [div_pow, hss]
      dsimp [w]
      field_simp [hr.ne']
    have hhD : w + ((u / Real.sqrt r : ℝ) : ℂ) * I =
        (r : ℂ) * (q + I * ((u / (r * Real.sqrt r) : ℝ) : ℂ)) := by
      push_cast
      dsimp [w]
      field_simp [hr.ne', hs.ne']
    dsimp only [F, saddle]
    rw [hhE, hhD, div_mul_eq_div_div]
    ring
  simp_rw [hh, integral_const_mul, scaled]
  push_cast
  field_simp [ofReal_ne_zero.mpr hr.ne', ofReal_ne_zero.mpr hs.ne',
    ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma scaled_limit {q : ℂ} (hq : 1 / 2 ≤ q.re) :
    Tendsto (fun r : ℝ => scaled r q) atTop
      (𝓝 ((∫ u : ℝ, Complex.exp (-q * (u : ℂ)^2)) / (q * (2 * Real.pi)))) := by
  have hD := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (F := fun r : ℝ => saddle r q)
    (f := fun u : ℝ => Complex.exp (-q * (u : ℂ)^2) / q)
    (fun u : ℝ => 2 * Real.exp (-(1/2) * u^2))
    (Eventually.of_forall fun r => (saddle_meas r q hq).aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall (saddle_norm r q hq))
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2)
    (Eventually.of_forall fun u => by
      have h₁ : Tendsto (fun r : ℝ => u / Real.sqrt r) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      have hd : Tendsto (fun r : ℝ => r * Real.sqrt r) atTop atTop :=
        tendsto_atTop_mono' atTop (by
          filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
          change r ≤ r * Real.sqrt r
          exact le_mul_of_one_le_right (by linarith) (by simpa using Real.sqrt_le_sqrt hr))
          tendsto_id
      have h₂ : Tendsto (fun r : ℝ => u / (r * Real.sqrt r)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hd
      have hc₁ := (Complex.continuous_ofReal.tendsto _).comp h₁
      have hc₂ := (Complex.continuous_ofReal.tendsto _).comp h₂
      have hconst : Tendsto (fun _ : ℝ => -q * (u : ℂ)^2) atTop (𝓝 (-q * (u : ℂ)^2)) :=
        tendsto_const_nhds
      have he : Tendsto (fun r : ℝ => -q*(u:ℂ)^2 - I*((u/Real.sqrt r:ℝ):ℂ)^3/3)
          atTop (𝓝 (-q*(u:ℂ)^2)) := by
        simpa [Function.comp_def] using hconst.sub ((hc₁.pow 3).const_mul I |>.div_const (3:ℂ))
      have hd' : Tendsto (fun r : ℝ => q + I*((u/(r*Real.sqrt r):ℝ):ℂ)) atTop (𝓝 q) := by
        have hqC : Tendsto (fun _ : ℝ => q) atTop (𝓝 q) := tendsto_const_nhds
        simpa [Function.comp_def] using hqC.add (hc₂.const_mul I)
      have hq' := ne_of_re_pos (show 0 < q.re by linarith)
      exact ((Complex.continuous_exp.tendsto _).comp he).div hd' hq')
  have H := hD.div_const (2 * (Real.pi : ℂ))
  simp only [integral_div] at H
  simpa only [scaled, div_div] using H

private noncomputable def sectorFun (w : ℂ) : ℂ :=
  w ^ 2 * Complex.exp (4/3 * w ^ 3) * tail (w ^ 2) ^ 2

private lemma sectorFun_differentiable : Differentiable ℂ sectorFun := by
  have ht : Differentiable ℂ tail := moment_differentiable _
  unfold sectorFun
  fun_prop

private lemma sector_scaled {r : ℝ} (hr : 0 < r) {q : ℂ} (hq : 0 < q.re) :
    ((r : ℂ) * q) * sectorFun ((r : ℂ) * q) = q ^ 3 * scaled r q ^ 2 := by
  have H := saddle_formula hr hq
  have h := congrArg (· ^ (2 : ℕ)) H
  rw [mul_pow, ← Complex.exp_nat_mul] at h
  have he : (2 : ℕ) * ((2 / 3 : ℂ) * ((r : ℂ) * q)^3) = 4/3 * ((r : ℂ) * q)^3 := by
    norm_num
    ring
  simp only [Nat.cast_ofNat] at he h
  rw [he] at h
  have hss : (Real.sqrt r : ℂ)^2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  unfold sectorFun
  calc
    _ = ((r : ℂ) * q)^3 * (tail (((r : ℂ) * q)^2)^2 *
        Complex.exp (4/3 * ((r : ℂ) * q)^3)) := by ring
    _ = _ := by rw [h]; push_cast; rw [div_pow, mul_pow (r : ℂ) (Real.sqrt r : ℂ), hss]; field_simp [hr.ne']

set_option maxHeartbeats 800000 in
private lemma arc_limit :
    Tendsto (fun R : ℝ => ∫ θ in (0 : ℝ)..Real.pi/3,
      I * ((R : ℂ) * ray θ) * sectorFun ((R : ℂ) * ray θ))
      atTop (𝓝 (I / 12)) := by
  have hp := Real.pi_pos
  have hp' : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  simp_rw [intervalIntegral.integral_of_le hp']
  let C := (∫ u : ℝ, 2 * Real.exp (-(1 / 2) * u ^ 2)) / (2 * Real.pi)
  have C0 : 0 ≤ C := by
    apply div_nonneg
    · exact integral_nonneg (fun _ => by positivity)
    · positivity
  have hre (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) (Real.pi/3)) : 1/2 ≤ (ray θ).re := by
    rw [ray_re, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.1.le (by linarith) hθ.2
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := volume.restrict (Ioc (0 : ℝ) (Real.pi/3)))
    (f := fun _ => I / (4 * Real.pi))
    (F := fun (R : ℝ) θ => I * ((R : ℂ) * ray θ) * sectorFun ((R : ℂ) * ray θ))
    (fun _ => C^2)
    (Eventually.of_forall fun R => by
      have h₁ : Continuous ray := by unfold ray; fun_prop
      have h₂ := sectorFun_differentiable.continuous
      exact (by fun_prop : Continuous (fun θ : ℝ =>
        I * ((R : ℂ) * ray θ) * sectorFun ((R : ℂ) * ray θ))).aestronglyMeasurable)
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with θ hθ
      calc
        _ = ‖scaled R (ray θ)‖ ^ 2 := by
          rw [mul_assoc, sector_scaled hR (show 0 < (ray θ).re by linarith [hre θ hθ])]
          simp [norm_pow, norm_ray]
        _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (scaled_norm R (ray θ) (hre θ hθ)) _)
    (integrable_const _)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with θ hθ
      let q := ray θ
      have hq := hre θ hθ
      have hg := integral_gaussian_sq_complex (b := q) (by linarith : 0 < q.re)
      have hq0 := ne_of_re_pos (by linarith : 0 < q.re)
      have H := ((scaled_limit hq).pow 2 |>.const_mul (q^3) |>.const_mul I)
      have he : I * (q ^ 3 * (((∫ u : ℝ, Complex.exp (-q * (u : ℂ)^2)) /
          (q * (2 * Real.pi))) ^ 2)) = I / (4 * Real.pi) := by
        rw [div_pow, hg]
        field_simp [hq0, Real.pi_ne_zero]
        ring
      rw [he] at H
      refine H.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [mul_assoc, sector_scaled hR (show 0 < q.re by linarith)])
  convert! h using 1
  rw [setIntegral_const]
  simp [hp', real_smul]
  field_simp [Real.pi_ne_zero]
  ring

private lemma deriv_along {F : ℂ → ℂ} {f : ℝ → ℂ} {v u : ℂ} {x : ℝ}
    (hF : HasDerivAt F v (f x)) (hf : HasDerivAt f u x) :
    HasDerivAt (fun t => F (f t)) (v * u) x := by
  have H := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hf
  convert! H using 1
  simp [mul_comm]

private noncomputable def decay (r : ℝ) : ℝ := Real.exp (-(4/3) * r ^ 3)
private noncomputable def weight (r : ℝ) : ℝ := r ^ 2 * decay r

private lemma tail_decay_bound {r : ℝ} (hr : 1 ≤ r) {q : ℂ} (hq : 1 / 2 ≤ q.re) :
    ‖tail (((r : ℂ) * q)^2)‖ ≤
      ((∫ u : ℝ, 2 * Real.exp (-(1/2) * u^2)) / (2 * Real.pi)) *
        Real.exp (-(2/3) * (((r : ℂ) * q)^3).re) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs : 1 ≤ Real.sqrt r := by
    simpa using Real.sqrt_le_sqrt hr
  have hden : 1 ≤ r * Real.sqrt r := one_le_mul_of_one_le_of_one_le hr hs
  have H := congrArg norm (saddle_formula hr0 (show 0 < q.re by linarith))
  rw [norm_mul, Complex.norm_exp, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at H
  have he : (((2/3 : ℂ) * ((r : ℂ) * q)^3)).re =
      (2/3 : ℝ) * (((r : ℂ) * q)^3).re := by
    rw [show (2/3 : ℂ) = ((2/3 : ℝ) : ℂ) by norm_num, ofReal_mul_re]
  rw [he] at H
  have h₁ := div_le_self (norm_nonneg (scaled r q)) hden
  have h₂ := (h₁.trans (scaled_norm r q hq))
  have h := (le_of_eq H).trans h₂
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 h

private lemma tail_eta_bound {r : ℝ} (hr : 1 ≤ r) :
    ‖tail (ω * (r^2 : ℝ))‖ ≤
      ((∫ u : ℝ, 2 * Real.exp (-(1/2) * u^2)) / (2 * Real.pi)) *
        Real.exp (2/3 * r^3) := by
  have H := tail_decay_bound hr (q := η) (by rw [η_re])
  have hs : ((r : ℂ)*η)^2 = ω * (r^2 : ℝ) := by
    rw [mul_pow, ω, ofReal_pow, mul_comm]
  have hc : (((r : ℂ)*η)^3).re = -r^3 := by
    rw [mul_pow, η_cube, mul_neg, mul_one, ← ofReal_pow, neg_re, ofReal_re]
  rw [hs, hc, show -(2/3 : ℝ) * -(r^3) = 2/3*r^3 by ring] at H
  exact H

private lemma tail_real_pos (x : ℝ) : (tail x).im = 0 := by
  have H := congrArg Complex.im (moment_conj_real (-1) x)
  simp at H
  dsimp [tail]
  linarith

private lemma scaled_square_im (c : ℝ) (z : ℂ) :
    ((c : ℂ) * z^2).im = 2 * c * z.re * z.im := by
  rw [ofReal_mul_im, pow_two, Complex.mul_im]
  ring

set_option maxHeartbeats 800000 in
private lemma sector_on_rays (r : ℝ) (_hr : 0 ≤ r) :
    (sectorFun (r : ℂ)).im = 0 ∧
    (η * sectorFun ((r : ℂ) * η)).im =
      weight r * ((A (r^2) + 2/3) * B (r^2)) / 2 := by
  have H : (tail ((r : ℂ)^2)).im = 0 := by
    have hc : ((r^2 : ℝ) : ℂ) = (r : ℂ)^2 := Complex.ofReal_pow r 2
    exact (congrArg (fun z : ℂ => (tail z).im) hc).symm.trans (tail_real_pos (r^2))
  have heReal : Complex.exp (4/3 * (r : ℂ)^3) = (Real.exp (4/3*r^3) : ℂ) := by
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · have hs : (r:ℂ)^2 * Complex.exp (4/3*(r:ℂ)^3) =
        ((r^2*Real.exp (4/3*r^3) : ℝ):ℂ) := by
      rw [heReal, ofReal_mul, ofReal_pow]
    calc
      _ = (((r^2*Real.exp (4/3*r^3) : ℝ):ℂ) * tail ((r:ℂ)^2)^2).im :=
        congrArg (fun u : ℂ => (u * tail ((r:ℂ)^2)^2).im) hs
      _ = 0 := by rw [scaled_square_im, H, mul_zero]
  let w : ℂ := (r : ℂ) * η
  have hsq : w^2 = ω * (r^2 : ℝ) := by
    dsimp only [w]
    rw [mul_pow, ω, ofReal_pow, mul_comm]
  have hcube : w^3 = -((r:ℂ)^3) := by
    dsimp only [w]
    rw [mul_pow, η_cube, mul_neg, mul_one]
  have hm : η * w^2 = -((r:ℂ)^2) := by
    dsimp only [w]
    rw [mul_pow, show η * ((r:ℂ)^2 * η^2) = (r:ℂ)^2 * η^3 by ring,
      η_cube, mul_neg, mul_one]
  have hex : Complex.exp (4/3 * w^3) = (decay r : ℂ) := by
    rw [hcube]
    unfold decay
    push_cast
    congr 1
    ring
  have hmul : -((r:ℂ)^2) * (decay r : ℂ) = ((-weight r:ℝ):ℂ) := by
    unfold weight
    push_cast
    ring
  have he : η * sectorFun w = ((-weight r:ℝ):ℂ) * tail (ω * (r^2 : ℝ))^2 := by
    unfold sectorFun
    rw [show η * (w^2 * cexp (4/3*w^3) * tail (w^2)^2) =
      (η * w^2) * cexp (4/3*w^3) * tail (w^2)^2 by ring, hm, hex, hmul, hsq]
  change (η * sectorFun w).im = _
  rw [he, scaled_square_im, rotated_real (r^2) (sq_nonneg r)]
  unfold B
  ring

private lemma integrable_weight (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, |g r| ≤ C * Real.exp (2/3 * r^3)) :
    IntegrableOn (fun r => weight r * g r) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := h
  have hcont : Continuous (fun r => weight r * g r) := by unfold weight decay; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  refine ⟨hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  have H : IntegrableOn (fun r : ℝ => r^2 * Real.exp (-(2/3) * r^3)) (Ioi 0) := by
    simpa only [Real.rpow_ofNat] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 2) (b := 2/3)
        (by norm_num) (by norm_num) (by norm_num))
  apply ((H.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))).const_mul C).mono'
    hcont.aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun r hr => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold weight decay; positivity)]
  calc
    _ ≤ weight r * (C * Real.exp (2/3 * r^3)) :=
      mul_le_mul_of_nonneg_left (h r hr.le) (by unfold weight decay; positivity)
    _ = _ := by unfold weight decay; rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

private lemma weighted_integrability :
    IntegrableOn (fun r => weight r * B (r^2)) (Ioi 0) ∧
    IntegrableOn (fun r => weight r * (A (r^2) * B (r^2))) (Ioi 0) ∧
    IntegrableOn (fun r => weight r * ((A (r^2) + 2/3) * B (r^2))) (Ioi 0) := by
  let C := (∫ u : ℝ, 2 * Real.exp (-(1/2) * u^2)) / (2 * Real.pi)
  have hc : 0 ≤ C := div_nonneg (integral_nonneg (fun _ => by positivity)) (by positivity)
  have hA (r : ℝ) (hr : 1 ≤ r) : |A (r^2)| ≤ 1/3 + C := by
    have H := tail_decay_bound hr (q := 1) (by norm_num)
    simp only [mul_one, ← ofReal_pow, ofReal_re] at H
    have h₁ : Real.exp (-(2/3) * r^3) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ r ^ 3 := pow_nonneg (by linarith) _
      linarith)
    unfold A
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/3)]
      exact add_le_add_right ((Complex.abs_re_le_norm _).trans
        (H.trans (mul_le_of_le_one_right hc h₁))) _)
  have hB (r : ℝ) (hr : 1 ≤ r) : |B (r^2)| ≤ 2 * C * Real.exp (2/3 * r^3) := by
    unfold B
    rw [abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (tail_eta_bound hr))
      (by norm_num)
  have hAc : Continuous (fun r : ℝ => A (r^2)) :=
    (continuous_iff_continuousAt.mpr fun x => (A_deriv x).continuousAt).comp (continuous_id.pow 2)
  have hBc : Continuous (fun r : ℝ => B (r^2)) :=
    (continuous_iff_continuousAt.mpr fun x => (B_deriv x).continuousAt).comp (continuous_id.pow 2)
  refine ⟨integrable_weight _ hBc ⟨2*C, by positivity, hB⟩,
    integrable_weight _ (hAc.mul hBc) ⟨(1/3+C)*(2*C), by positivity, fun r hr => ?_⟩,
    integrable_weight _ ((hAc.add continuous_const).mul hBc) ⟨(1+C)*(2*C), by positivity,
      fun r hr => ?_⟩⟩
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul (hA r hr) (hB r hr) (abs_nonneg _) (by positivity)
  · rw [abs_mul, mul_assoc]
    have H := (abs_add_le (A (r^2)) (2/3)).trans (add_le_add_left (hA r hr) |(2/3 : ℝ)|)
    exact mul_le_mul (by norm_num at H; linarith) (hB r hr) (abs_nonneg _) (by positivity)

/- The arc integral is the difference of the integrals on the two straight rays. -/
private lemma quadratic_identity :
    (∫ r in Ioi (0 : ℝ), weight r * ((A (r^2) + 2/3) * B (r^2))) = 1/6 := by
  obtain ⟨P, hP⟩ := sectorFun_differentiable.isExactOn_univ
  simp only [mem_univ, forall_const] at hP
  have hrad (q : ℂ) (R : ℝ) : (∫ r in 0..R, q * sectorFun ((r : ℂ) * q)) =
      P ((R : ℂ) * q) - P 0 := by
    have hd (r : ℝ) := ((hP ((r : ℂ) * q)).comp (r : ℂ)
      ((hasDerivAt_id (r : ℂ)).mul_const q)).comp_ofReal
    have hC := sectorFun_differentiable.continuous
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (show HasDerivAt (fun r : ℝ => P ((r : ℂ) * q))
        (q * sectorFun ((r : ℂ) * q)) r by
          convert! hd r using 1
          simp [mul_comm]))
      ((by fun_prop : Continuous (fun r : ℝ => q * sectorFun ((r : ℂ) * q))).intervalIntegrable 0 R)
    simpa using hh
  have harc (R : ℝ) : (∫ θ in (0 : ℝ)..Real.pi/3,
      I * ((R : ℂ) * ray θ) * sectorFun ((R : ℂ) * ray θ)) = P ((R : ℂ) * η) - P R := by
    have hd (θ : ℝ) := deriv_along (f := fun θ : ℝ => (R : ℂ) * ray θ)
      (hP ((R : ℂ) * ray θ)) ((hasDeriv_ray θ).const_mul (R : ℂ))
    have hC := sectorFun_differentiable.continuous
    have hC' : Continuous ray := by unfold ray; fun_prop
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi/3)
      (fun θ _ => (show HasDerivAt (fun θ : ℝ => P ((R : ℂ) * ray θ))
        (I * ((R : ℂ) * ray θ) * sectorFun ((R : ℂ) * ray θ)) θ by
          convert! hd θ using 1
          ring))
      ((by fun_prop : Continuous (fun θ : ℝ =>
        I * ((R : ℂ) * ray θ) * sectorFun ((R : ℂ) * ray θ))).intervalIntegrable _ _)
    simpa [η, ray] using hh
  have he (R : ℝ) (hR : 0 ≤ R) :
      (∫ θ in (0 : ℝ)..Real.pi/3,
        I * ((R : ℂ) * ray θ) * sectorFun ((R : ℂ) * ray θ)).im =
        (∫ r in 0..R, weight r * ((A (r^2) + 2/3) * B (r^2))) / 2 := by
    rw [harc, show P ((R : ℂ) * η) - P R =
        (P ((R : ℂ) * η) - P 0) - (P ((R : ℂ) * 1) - P 0) by simp,
      ← hrad, ← hrad, sub_im]
    have hC := sectorFun_differentiable.continuous
    have him (q : ℂ) : (∫ r in 0..R, q * sectorFun ((r : ℂ) * q)).im =
        ∫ r in 0..R, (q * sectorFun ((r : ℂ) * q)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm
        ((by fun_prop : Continuous (fun r : ℝ => q * sectorFun ((r : ℂ) * q))).intervalIntegrable 0 R)).symm
    rw [him, him, ← intervalIntegral.integral_div]
    have h₁ : (∫ r in 0..R, ((1 : ℂ) * sectorFun ((r : ℂ) * 1)).im) = 0 := by
      conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := R) (μ := volume)]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hR]
      intro r hr
      simpa using (sector_on_rays r hr.1).1
    rw [h₁, sub_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hR]
    exact fun r hr => (sector_on_rays r hr.1).2
  have hh := (Complex.continuous_im.tendsto _).comp arc_limit
  have hreal : Tendsto (fun R : ℝ =>
      (∫ r in 0..R, weight r * ((A (r^2) + 2/3) * B (r^2))) / 2) atTop (𝓝 (1/12)) := by
    have hI : ((I / 12 : ℂ)).im = 1/12 := by norm_num [Complex.div_ofNat_im]
    rw [← hI]
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact he R hR
  have ht := (intervalIntegral_tendsto_integral_Ioi 0 weighted_integrability.2.2 tendsto_id).div_const 2
  have H := tendsto_nhds_unique ht hreal
  linarith

private noncomputable def plusRoot := (2 + Real.sqrt 3) ^ ((1 : ℝ) / 3)
private noncomputable def minusRoot := (2 - Real.sqrt 3) ^ ((1 : ℝ) / 3)
private noncomputable def rootSum := plusRoot + minusRoot

private noncomputable def pole (d y : ℝ) : ℂ := (vertical d y)⁻¹

private lemma pole_cont {d : ℝ} (hd : d ≠ 0) : Continuous (pole d) := by
  have H : Continuous (vertical d) := by unfold vertical; fun_prop
  refine H.inv₀ (fun y h => hd ?_)
  simpa [vertical_re] using congrArg Complex.re h

private lemma pole_short {d : ℝ} (_hd : d ≠ 0) (b : ℝ) {ε : ℝ} (hε : |ε| = 1) :
    Tendsto (fun R : ℝ => ∫ y in ε*R..ε*R-b, pole d y) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => (2 * |b|) * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (2 * |b|))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (2 * |b|)] with R hR
  have hR' : 0 < R := (by positivity : 0 ≤ 2 * |b|).trans_lt hR
  have hnorm (y : ℝ) (hy : y ∈ uIoc (ε * R) (ε * R - b)) : ‖pole d y‖ ≤ 2 / R := by
    have H := uIoc_subset_uIcc hy
    have hdist : |y - ε * R| ≤ |b| := by
      rw [mem_uIcc] at H
      rcases H with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
        rw [abs_le] <;> constructor <;> linarith [le_abs_self b, neg_le_abs b]
    have hlow : R / 2 ≤ |y| := by
      have hh := abs_add_le (ε*R - y) y
      rw [sub_add_cancel, abs_sub_comm (ε*R) y, abs_mul, hε, one_mul, abs_of_pos hR'] at hh
      linarith
    have h := hlow.trans (by simpa only [vertical_im] using Complex.abs_im_le_norm (vertical d y))
    rw [pole, norm_inv, show (2:ℝ) / R = (R/2)⁻¹ by ring]
    exact inv_anti₀ (by positivity) h
  have hs := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  refine hs.trans (le_of_eq ?_)
  rw [sub_sub_cancel_left, abs_neg]
  ring

/- A centered vertical pole integral has an odd imaginary part. -/
private lemma pole_limit_centered {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun R : ℝ => ∫ y in -R..R, pole d y) atTop
      (𝓝 (((|d| / d) * Real.pi : ℝ) : ℂ)) := by
  let f (y : ℝ) := d⁻¹ * (1 + (y / d)^2)⁻¹
  have hf : Continuous f := by
    unfold f
    exact continuous_const.mul ((continuous_const.add
      ((continuous_id.div_const d).pow 2)).inv₀ (fun _ => by dsimp; positivity))
  have hre (y : ℝ) : (pole d y).re = f y := by
    simp [pole, Complex.inv_re, Complex.normSq_apply, vertical_re, vertical_im, f]
    have hden : d ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hd, hden]
  have him (y : ℝ) : (pole d (-y)).im = -(pole d y).im := by
    simp [pole, Complex.inv_im, Complex.normSq_apply, vertical_re, vertical_im, neg_div]
  have hfi : Integrable f := by
    have h₁ : Integrable (fun y : ℝ => (1 + (d⁻¹ * y)^2)⁻¹) :=
      (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hd))
    simpa [f, div_eq_mul_inv, mul_comm] using h₁.const_mul d⁻¹
  have hfval : (∫ y : ℝ, f y) = (|d| / d) * Real.pi := by
    unfold f
    rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1+y^2)⁻¹),
      integral_univ_inv_one_add_sq, smul_eq_mul]
    ring
  have H := intervalIntegral_tendsto_integral hfi tendsto_neg_atTop_atBot tendsto_id
  rw [hfval] at H
  refine ((Complex.continuous_ofReal.tendsto _).comp H).congr fun R => ?_
  have hi := (pole_cont hd).intervalIntegrable (μ := volume) (-R) R
  apply Complex.ext
  · have H := (Complex.reCLM.intervalIntegral_comp_comm hi).symm
    change (∫ y in -R..R, f y) = _
    rw [show (∫ y in -R..R, pole d y).re = ∫ y in -R..R, (pole d y).re from H]
    simp_rw [hre]
  · have H := (Complex.imCLM.intervalIntegral_comp_comm hi).symm
    change 0 = _
    rw [show (∫ y in -R..R, pole d y).im = ∫ y in -R..R, (pole d y).im from H]
    have he := intervalIntegral.integral_comp_neg (f := fun y => (pole d y).im) (a := -R) (b := R)
    simp only [him, intervalIntegral.integral_neg, neg_neg] at he
    linarith

private lemma pole_limit (z : ℂ) (hz : z.re ≠ 1) :
    Tendsto (fun R : ℝ => ∫ y in -R..R, (vertical 1 y - z)⁻¹) atTop
      (𝓝 (((|1 - z.re| / (1 - z.re)) * Real.pi : ℝ) : ℂ)) := by
  let d := 1 - z.re
  let b := z.im
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have he (y : ℝ) : (vertical 1 y - z)⁻¹ = pole d (y - b) := by
    congr 1
    apply Complex.ext <;> simp [vertical_re, vertical_im, d, b]
  have hp := pole_limit_centered hd
  have h := (hp.add (pole_short hd b (ε := 1) (by norm_num))).sub
    (pole_short hd b (ε := -1) (by norm_num))
  simp only [add_zero, sub_zero, one_mul, neg_one_mul] at h
  refine h.congr fun R => ?_
  simp_rw [he]
  have hshift : (∫ y in -R..R, pole d (y-b)) = ∫ y in -R-b..R-b, pole d y := by
    simp [sub_eq_add_neg]
  rw [hshift]
  have hC := pole_cont hd
  have hp₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hC.intervalIntegrable (-R) R) (hC.intervalIntegrable R (R-b))
  have hp₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hC.intervalIntegrable (-R) (-R-b)) (hC.intervalIntegrable (-R-b) (R-b))
  rw [hp₁, ← hp₂]
  ring

private lemma real_cube_data :
    2 < rootSum ∧ rootSum < 9/4 ∧ rootSum ^ 3 = 3 * rootSum + 4 := by
  let s := Real.sqrt 3
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : s < 2 := by nlinarith
  have hp : plusRoot ^ 3 = 2 + s := by
    unfold plusRoot
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 + Real.sqrt 3)]
    norm_num [s]
  have hm : minusRoot ^ 3 = 2 - s := by
    unfold minusRoot
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ 2 - Real.sqrt 3)]
    norm_num [s]
  have hp0 : 0 < plusRoot := by unfold plusRoot; positivity
  have hm0 : 0 < minusRoot := by unfold minusRoot; exact Real.rpow_pos_of_pos (by linarith : 0 < 2-s) _
  have hprod : plusRoot * minusRoot = 1 := by
    have h : (plusRoot * minusRoot)^3 = 1 := by rw [mul_pow, hp, hm]; nlinarith
    nlinarith [sq_nonneg (plusRoot * minusRoot - 1), mul_nonneg (mul_pos hp0 hm0).le
      (sq_nonneg (plusRoot * minusRoot - 1))]
  have hpoly : rootSum^3 = 3*rootSum+4 := by
    unfold rootSum
    nlinarith [congrArg (fun x : ℝ => x * plusRoot) hprod,
      congrArg (fun x : ℝ => x * minusRoot) hprod]
  have hroot0 : 0 ≤ rootSum := by unfold rootSum; positivity
  have hfactor (x : ℝ) : rootSum^3 - 3*rootSum - (x^3 - 3*x) =
      (rootSum-x) * (rootSum^2 + rootSum*x + x^2-3) := by ring
  have hlo : 2 < rootSum := by
    have H := hfactor 2
    rw [hpoly] at H
    exact pos_of_mul_pos_left (by nlinarith : 0 < (rootSum-2) *
      (rootSum^2 + rootSum*2 + 2^2-3)) (by nlinarith [sq_nonneg rootSum])
      |> sub_pos.mp
  have hhi : rootSum < 9/4 := by
    have H := hfactor (9/4)
    rw [hpoly] at H
    have hn : (rootSum-9/4) * (rootSum^2 + rootSum*(9/4) + (9/4)^2-3) < 0 := by nlinarith
    exact sub_neg.mp (neg_of_mul_neg_left hn (by nlinarith [sq_nonneg rootSum]))
  exact ⟨hlo, hhi, hpoly⟩

private noncomputable def den (y : ℝ) : ℂ := 4 + 3 * ω * vertical 1 y - (vertical 1 y)^3

private lemma den_re (y : ℝ) : (1 + y^2) / 4 ≤ (den y).re := by
  have H := cubic_re ω 1 y
  have h : (den y).re = 4 - 3 * (cubic ω (vertical 1 y)).re := by
    unfold den cubic
    norm_num [sub_re, add_re, Complex.mul_re, Complex.div_ofNat_re, mul_assoc]
    ring
  rw [h, H, ω_re, ω_im]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [sq_nonneg (y - Real.sqrt 3/2)]

private lemma den_ne (y : ℝ) : den y ≠ 0 :=
  ne_of_re_pos ((by positivity : 0 < (1+y^2)/4).trans_le (den_re y))

private lemma rational_integrable : Integrable (fun y : ℝ => (den y)⁻¹) := by
  have hC : Continuous den := by
    have H : Continuous (vertical 1) := by unfold vertical; fun_prop
    unfold den
    fun_prop
  apply (integrable_inv_one_add_sq.const_mul 4).mono'
    (hC.inv₀ den_ne).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  have h := (den_re y).trans ((le_abs_self _).trans (Complex.abs_re_le_norm (den y)))
  change ‖(den y)⁻¹‖ ≤ _
  rw [norm_inv, show 4 * (1 + y^2)⁻¹ = ((1+y^2)/4)⁻¹ by
    field_simp [show 1+y^2 ≠ 0 by positivity]]
  exact inv_anti₀ (by positivity) h

/- The vertical line of integration separates one root of the cubic from the other two. -/
set_option maxHeartbeats 800000 in
private lemma rational_roots :
    ∃ z₀ z₁ z₂ v : ℂ,
      z₀.re < 1 ∧ 1 < z₁.re ∧ z₂.re < 1 ∧ z₀ ≠ z₂ ∧
      (∀ s : ℂ, (s-z₀)*(s-z₁)*(s-z₂) = s^3-3*ω*s-4) ∧
      ω * ((z₁-z₀)*(z₁-z₂))⁻¹ = (3*(v^2-1))⁻¹ ∧
      (((v^2-1)⁻¹ : ℂ)).im = rootSum / 4 := by
  let t := rootSum
  let d := 3 / (t^2 - 1)
  have htlo : 2 < t := real_cube_data.1
  have hthi : t < 9/4 := real_cube_data.2.1
  have ht : t^3 = 3*t+4 := real_cube_data.2.2
  have ht2 : 4 < t^2 := by nlinarith
  have hdp : 0 < t^2-1 := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hld : d > 2/3 := by
    change 3/(t^2-1) > 2/3
    apply (lt_div_iff₀ hdp).2
    nlinarith [mul_pos (sub_pos.mpr hthi) (show 0 < 9/4+t by linarith)]
  have hdprod : d * (t^2-1) = 3 := div_mul_cancel₀ _ hdp.ne'
  have hpoly : (t^2-1)^2 * (t^2-4) = 12 := by
    have H : t*(t^2-3) = 4 := by nlinarith
    nlinarith [congrArg (fun x : ℝ => x^2) H]
  have hdSq : d^2 = (3/4)*(t^2-4) := by
    dsimp [d]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hdp.ne')]
    nlinarith
  let v : ℂ := -(t : ℂ)/2 + I*(d : ℂ)
  let v' : ℂ := -(t : ℂ)/2 - I*(d : ℂ)
  let z₀ : ℂ := ω^2 * t
  let z₁ := ω^2 * v
  let z₂ := ω^2 * v'
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hslo : 3/2 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hω₂r : (ω^2).re = -1/2 := by
    simp [pow_two, Complex.mul_re, ω_re, ω_im]
    nlinarith
  have hω₂i : (ω^2).im = -(Real.sqrt 3/2) := by
    simp [pow_two, Complex.mul_im, ω_re, ω_im]
    ring
  have hvre : v.re = -t/2 := by
    norm_num [v, Complex.div_ofNat_re, Complex.mul_re]
  have hvim : v.im = d := by
    norm_num [v, Complex.div_ofNat_im, Complex.mul_im]
  have hv're : v'.re = -t/2 := by
    norm_num [v', Complex.div_ofNat_re, Complex.mul_re]
  have hv'im : v'.im = -d := by
    norm_num [v', Complex.div_ofNat_im, Complex.mul_im]
  refine ⟨z₀, z₁, z₂, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have H : z₀.re = -t/2 := by
      simp only [z₀, Complex.mul_re, hω₂r, ofReal_im, ofReal_re, mul_zero, sub_zero]
      ring
    linarith
  · have H : z₁.re = t/4+(Real.sqrt 3/2)*d := by
      simp only [z₁, Complex.mul_re, hω₂r, hω₂i, hvre, hvim]
      ring
    rw [H]
    have h := mul_lt_mul_of_pos_left hld (by positivity : 0 < Real.sqrt 3/2)
    linarith
  · have H : z₂.re = t/4-(Real.sqrt 3/2)*d := by
      simp only [z₂, Complex.mul_re, hω₂r, hω₂i, hv're, hv'im]
      ring
    rw [H]
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 3/2 by positivity) hd.le]
  · have H : ω^2 ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      rw [hω₂r, zero_re] at hh
      norm_num at hh
    intro he
    have he' : (t : ℂ) = v' := mul_left_cancel₀ H he
    have hh := congrArg Complex.im he'
    rw [ofReal_im, hv'im] at hh
    linarith
  · intro s
    have htv : (t : ℂ)^3 = 3*(t : ℂ)+4 := by exact_mod_cast ht
    have hdv : (d : ℂ)^2 = (3/4:ℂ)*((t : ℂ)^2-4) := by
      have H := congrArg Complex.ofReal hdSq
      push_cast at H
      exact H
    have hsum : v+v' = -(t : ℂ) := by dsimp [v,v']; ring
    have hprod : v*v' = (t : ℂ)^2-3 := by
      dsimp [v,v']
      linear_combination -(d:ℂ)^2 * Complex.I_sq + hdv
    have hw : ω^2*ω = 1 := by rw [← pow_succ, ω_cube]
    have he (u : ℂ) : ω * (s-ω^2*u) = ω*s-u := by
      calc
        _ = ω*s - (ω^2*ω)*u := by ring
        _ = _ := by rw [hw, one_mul]
    calc
      _ = (ω*(s-z₀))*(ω*(s-z₁))*(ω*(s-z₂)) := by
        linear_combination (-((s-z₀)*(s-z₁)*(s-z₂))) * ω_cube
      _ = (ω*s)^3 - 3*(ω*s) - 4 := by
        dsimp only [z₀, z₁, z₂]
        rw [he, he, he]
        calc
          _ = (ω*s-t)*((ω*s)^2-(ω*s)*(v+v')+v*v') := by ring
          _ = _ := by rw [hsum,hprod]; linear_combination -htv
      _ = _ := by rw [mul_pow, ω_cube, one_mul]; ring
  · have hquad : (v-(t:ℂ))*(v-v') = 3*(v^2-1) := by
      have hdv : (d : ℂ)^2 = (3/4:ℂ)*((t : ℂ)^2-4) := by
        have H := congrArg Complex.ofReal hdSq
        push_cast at H
        exact H
      dsimp [v,v']
      linear_combination -(d:ℂ)^2 * Complex.I_sq + hdv
    have hω₀ : ω ≠ 0 := by
      intro h
      have H := ω_cube
      norm_num [h] at H
    have H : (z₁-z₀)*(z₁-z₂) = ω*(3*(v^2-1)) := by
      calc
        _ = (ω^3)*ω*((v-(t:ℂ))*(v-v')) := by dsimp [z₀,z₁,z₂]; ring
        _ = _ := by rw [ω_cube, one_mul, hquad]
    calc
      _ = (ω*ω⁻¹)*(3*(v^2-1))⁻¹ := by rw [H, mul_inv_rev]; ring
      _ = _ := by rw [mul_inv_cancel₀ hω₀, one_mul]
  · have hv2r : (v^2-1).re = t^2/4-d^2-1 := by
      simp only [pow_two, sub_re, Complex.mul_re, hvre, hvim, one_re]
      ring
    have hv2i : (v^2-1).im = -t*d := by
      simp only [pow_two, sub_im, Complex.mul_im, hvre, hvim, one_im, sub_zero]
      ring
    have hnorm : Complex.normSq (v^2-1) = 4*d := by
      rw [Complex.normSq_apply, hv2r, hv2i]
      calc
        _ = (t^2-1)*(t^2-4) := by
          linear_combination (d^2 + (3/4)*(t^2-4) + t^2/2 + 2) * hdSq
        _ = 4*d := by
          linear_combination -(4/3)*(t^2-1)*hdSq + (4*d/3)*hdprod
    rw [Complex.inv_im, hv2i, hnorm]
    change -(-t*d)/(4*d) = t/4
    field_simp [hd.ne']

set_option maxHeartbeats 800000 in
private lemma rational_integral :
    (ω * (∫ y : ℝ, (den y)⁻¹)).im = Real.pi * rootSum / 6 := by
  obtain ⟨z₀,z₁,z₂,v,h₀,h₁,h₂,h₀₂,hfact,hcoef,hv⟩ := rational_roots
  have h₀₁ : z₀ ≠ z₁ := fun h => by rw [h] at h₀; linarith
  have h₁₂ : z₁ ≠ z₂ := fun h => by rw [h] at h₁; linarith
  let c₀ := ((z₀-z₁)*(z₀-z₂))⁻¹
  let c₁ := ((z₁-z₀)*(z₁-z₂))⁻¹
  let c₂ := ((z₂-z₀)*(z₂-z₁))⁻¹
  have hcs : c₀+c₁+c₂ = 0 := by
    dsimp [c₀,c₁,c₂]
    field_simp [sub_ne_zero.mpr h₀₁, sub_ne_zero.mpr h₀₂, sub_ne_zero.mpr h₁₂,
      sub_ne_zero.mpr h₀₁.symm, sub_ne_zero.mpr h₀₂.symm, sub_ne_zero.mpr h₁₂.symm]
    ring
  have he (y : ℝ) : (den y)⁻¹ = -(c₀*(vertical 1 y-z₀)⁻¹ +
      c₁*(vertical 1 y-z₁)⁻¹ + c₂*(vertical 1 y-z₂)⁻¹) := by
    have hD : den y = -((vertical 1 y-z₀)*(vertical 1 y-z₁)*(vertical 1 y-z₂)) := by
      rw [hfact]
      unfold den
      ring
    rw [hD, inv_neg, neg_inj]
    have hn (z : ℂ) (hz : z.re ≠ 1) : vertical 1 y - z ≠ 0 := by
      intro he
      have hh := congrArg Complex.re (sub_eq_zero.mp he)
      rw [vertical_re] at hh
      exact hz hh.symm
    dsimp [c₀,c₁,c₂]
    field_simp [sub_ne_zero.mpr h₀₁, sub_ne_zero.mpr h₀₂, sub_ne_zero.mpr h₁₂,
      sub_ne_zero.mpr h₀₁.symm, sub_ne_zero.mpr h₀₂.symm, sub_ne_zero.mpr h₁₂.symm,
      hn _ h₀.ne, hn _ h₁.ne', hn _ h₂.ne]
    ring
  have h₀p := pole_limit z₀ h₀.ne
  have h₁p := pole_limit z₁ h₁.ne'
  have h₂p := pole_limit z₂ h₂.ne
  rw [abs_of_pos (sub_pos.mpr h₀), div_self (sub_ne_zero.mpr h₀.ne'), one_mul] at h₀p
  rw [abs_of_neg (sub_neg.mpr h₁), neg_div, div_self (sub_ne_zero.mpr h₁.ne), neg_one_mul] at h₁p
  rw [abs_of_pos (sub_pos.mpr h₂), div_self (sub_ne_zero.mpr h₂.ne'), one_mul] at h₂p
  have H := (((h₀p.const_mul c₀).add (h₁p.const_mul c₁)).add (h₂p.const_mul c₂)).neg
  have hp (z : ℂ) (hz : z.re ≠ 1) : Continuous (fun y => (vertical 1 y - z)⁻¹) := by
    have hc : Continuous (vertical 1) := by unfold vertical; fun_prop
    exact (hc.sub continuous_const).inv₀ (fun y he => hz (by
      have hh := congrArg Complex.re (sub_eq_zero.mp he)
      simpa [vertical_re] using hh.symm))
  have hlim : Tendsto (fun R : ℝ => ∫ y in -R..R, (den y)⁻¹) atTop
      (𝓝 (2*Real.pi*c₁)) := by
    have hE : -(c₀*(Real.pi:ℂ) + c₁*((-Real.pi:ℝ):ℂ) + c₂*(Real.pi:ℂ)) =
        2*Real.pi*c₁ := by
      push_cast
      linear_combination -(Real.pi:ℂ) * hcs
    rw [hE] at H
    refine H.congr fun R => ?_
    have hi₀ := ((hp z₀ h₀.ne).const_mul c₀).intervalIntegrable (μ := volume) (-R) R
    have hi₁ := ((hp z₁ h₁.ne').const_mul c₁).intervalIntegrable (μ := volume) (-R) R
    have hi₂ := ((hp z₂ h₂.ne).const_mul c₂).intervalIntegrable (μ := volume) (-R) R
    simp_rw [he, intervalIntegral.integral_neg, intervalIntegral.integral_add (hi₀.add hi₁) hi₂,
      intervalIntegral.integral_add hi₀ hi₁, intervalIntegral.integral_const_mul]
  have h := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral rational_integrable tendsto_neg_atTop_atBot tendsto_id) hlim
  rw [h, show ω * (2 * Real.pi * c₁) = (2 * (Real.pi : ℂ)) * (ω * c₁) by ring, hcoef]
  have h₁' : (3 * (v^2-1))⁻¹ = (((1/3 : ℝ) : ℂ)) * (v^2-1)⁻¹ := by
    rw [mul_inv_rev, mul_comm]
    push_cast
    ring
  rw [h₁', show (2:ℂ)*Real.pi = ((2*Real.pi:ℝ):ℂ) by push_cast; rfl,
    ofReal_mul_im, ofReal_mul_im, hv]
  ring

private noncomputable def phase (y : ℝ) : ℂ := -den y / 3

private noncomputable def laplaceKernel (r y : ℝ) : ℂ :=
  (r : ℂ)^2 * Complex.exp (phase y * (r : ℂ)^3)

private lemma phase_re (y : ℝ) : (phase y).re = -(den y).re/3 := by
  simp [phase, Complex.div_ofNat_re]

private lemma phase_neg (y : ℝ) : (phase y).re < 0 := by
  rw [phase_re]
  linarith [(den_re y), sq_nonneg y]

private lemma laplaceKernel_norm (r y : ℝ) :
    ‖laplaceKernel r y‖ = r^2 * Real.exp ((phase y).re * r^3) := by
  rw [laplaceKernel, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs,
    norm_exp, ← ofReal_pow, mul_comm (phase y), ofReal_mul_re, mul_comm (r^3)]

private lemma laplaceKernel_integrable :
    Integrable (fun p : ℝ × ℝ => laplaceKernel p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ => laplaceKernel p.1 p.2) := by
    have H : Continuous (vertical 1) := by unfold vertical; fun_prop
    unfold laplaceKernel phase den
    fun_prop
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards with y
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 2) (b := -(phase y).re)
      (by norm_num) (by norm_num) (neg_pos.mpr (phase_neg y))
    apply hi.mono' (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    filter_upwards with r
    simp [laplaceKernel_norm, Real.rpow_ofNat]
  · have he (y : ℝ) : (∫ r in Ioi (0 : ℝ), ‖laplaceKernel r y‖) = ((den y).re)⁻¹ := by
      have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := 2) (b := -(phase y).re)
        (by norm_num) (by norm_num) (neg_pos.mpr (phase_neg y))
      simp only [Real.rpow_ofNat, neg_neg] at h
      simp_rw [laplaceKernel_norm]
      rw [h, show -((2:ℝ)+1)/3 = -1 by norm_num, show ((2:ℝ)+1)/3 = 1 by norm_num,
        Real.rpow_neg_one, Real.Gamma_one, mul_one, phase_re, neg_div, neg_neg]
      have hd : (den y).re ≠ 0 := ((by positivity : 0 < (1+y^2)/4).trans_le (den_re y)).ne'
      field_simp [hd]
    simp_rw [he]
    apply (integrable_inv_one_add_sq.const_mul 4).mono'
    · have hC : Continuous (fun y : ℝ => (den y).re) := by
        have H : Continuous (vertical 1) := by unfold vertical; fun_prop
        unfold den
        fun_prop
      exact (hC.inv₀ (fun y => ((by positivity : 0 < (1+y^2)/4).trans_le (den_re y)).ne')).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      have hy : 0 < (1+y^2)/4 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hy.le.trans (den_re y))),
        show (4:ℝ)*(1+y^2)⁻¹ = ((1+y^2)/4)⁻¹ by
          field_simp [show 1+y^2 ≠ 0 by positivity]]
      exact inv_anti₀ hy (den_re y)

private lemma laplaceKernel_integral (y : ℝ) :
    (∫ r in Ioi (0 : ℝ), laplaceKernel r y) = (den y)⁻¹ := by
  have h := integral_comp_rpow_Ioi_of_pos (g := fun r : ℝ => Complex.exp (phase y * r))
    (p := 3) (by norm_num)
  simp only [show (3:ℝ)-1=2 by norm_num, Real.rpow_ofNat, real_smul, ofReal_mul,
    ofReal_pow, ofReal_ofNat] at h
  simp only [show ∀ r : ℝ, (3:ℂ)*(r:ℂ)^2 * cexp (phase y * (r:ℂ)^3) =
    3 * laplaceKernel r y by intro r; unfold laplaceKernel; ring] at h
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (phase_neg y)] at h
  norm_num [phase, den_ne, div_eq_mul_inv, mul_inv_rev] at h ⊢
  exact h

/- Scaling the contour by the radial variable makes its exponent homogeneous of degree three. -/
private lemma moment_laplace (r : ℝ) (hr : 0 < r) :
    (2*r*decay r : ℝ) * moment 0 (ω * (r^2 : ℝ)) =
      (∫ y : ℝ, laplaceKernel r y) / Real.pi := by
  let f (y : ℝ) := kernel 0 (ω * (r^2 : ℝ)) (vertical r y)
  have he : (∫ y : ℝ, f y) = (r : ℂ) * ∫ y : ℝ, f (r*y) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr), real_smul, ofReal_inv,
      mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hr.ne')]
  rw [moment_shift_real 0 (by norm_num) _ hr]
  change ((2*r*decay r : ℝ) : ℂ) * ((∫ y : ℝ, f y)/(2*Real.pi)) = _
  rw [he]
  have hscale (y : ℝ) : laplaceKernel r y = (r : ℂ)^2 * (decay r : ℂ) * f (r*y) := by
    have hv : vertical r (r*y) = (r:ℂ) * vertical 1 y := by unfold vertical; push_cast; ring
    unfold laplaceKernel phase den f kernel decay
    rw [zpow_zero, one_mul, hv, ofReal_exp, mul_assoc ((r:ℂ)^2), ← Complex.exp_add]
    push_cast
    congr 2
    unfold cubic
    ring
  simp_rw [hscale, integral_const_mul]
  push_cast
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma derivative_laplace :
    IntegrableOn (fun r : ℝ => 2*r*decay r * b (r^2)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), 2*r*decay r * b (r^2)) = rootSum / 3 := by
  let F (r : ℝ) := ∫ y : ℝ, laplaceKernel r y
  have hFi : IntegrableOn F (Ioi 0) := laplaceKernel_integrable.integral_prod_left
  have hf (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      2*r*decay r * b (r^2) = (2/Real.pi) * (ω * F r).im := by
    have H := congrArg (fun z : ℂ => (ω*z).im) (moment_laplace r (show 0<r from hr))
    have ht : ω * ((∫ y : ℝ, laplaceKernel r y)/Real.pi) =
        ((Real.pi⁻¹ : ℝ):ℂ) * (ω * F r) := by
      push_cast
      unfold F
      ring
    change (ω * (((2*r*decay r : ℝ):ℂ) * moment 0 (ω*(r^2 : ℝ)))).im =
      (ω * ((∫ y : ℝ, laplaceKernel r y)/Real.pi)).im at H
    rw [ht, show ω * (((2*r*decay r : ℝ):ℂ) * moment 0 (ω*(r^2 : ℝ))) =
      ((2*r*decay r : ℝ):ℂ) * (ω * moment 0 (ω*(r^2 : ℝ))) by ring, ofReal_mul_im,
      ofReal_mul_im] at H
    unfold b
    linear_combination 2 * H
  have hInt := (Complex.imCLM.integrable_comp (hFi.const_mul ω)).const_mul (2/Real.pi)
  change IntegrableOn (fun r : ℝ => (2/Real.pi) * (ω * F r).im) (Ioi 0) at hInt
  refine ⟨hInt.congr (ae_restrict_iff' measurableSet_Ioi |>.2
    (Eventually.of_forall fun r hr => (hf r hr).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hf, integral_const_mul]
  have hc : (∫ r in Ioi (0 : ℝ), (ω * F r).im) =
      (ω * ∫ r in Ioi (0 : ℝ), F r).im := by
    have h := Complex.imCLM.integral_comp_comm (hFi.const_mul ω)
    change (∫ r in Ioi (0 : ℝ), (ω * F r).im) = (∫ r in Ioi (0 : ℝ), ω * F r).im at h
    simpa only [integral_const_mul] using h
  rw [hc]
  have H : (∫ r in Ioi (0 : ℝ), F r) = ∫ y : ℝ, (den y)⁻¹ := by
    have h₁ := integral_prod (fun p : ℝ × ℝ => laplaceKernel p.1 p.2) laplaceKernel_integrable
    have h₂ := integral_prod_symm (fun p : ℝ × ℝ => laplaceKernel p.1 p.2) laplaceKernel_integrable
    rw [← h₁, h₂]
    simp_rw [laplaceKernel_integral]
  rw [H, rational_integral]
  field_simp [Real.pi_ne_zero]
  ring

private lemma weighted_boundary :
    Tendsto (fun r : ℝ => decay r * B (r^2)) atTop (𝓝 0) := by
  let C := (∫ u : ℝ, 2 * Real.exp (-(1/2) * u^2)) / (2 * Real.pi)
  have h := ((Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : -(2/3:ℝ) < 0))).const_mul (2*C))
  refine squeeze_zero_norm' ?_ (by simpa using h)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have HH := tail_eta_bound hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < decay r by unfold decay; positivity), B,
    abs_mul, abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0), neg_neg]
  calc
    _ ≤ decay r * (2 * (C * Real.exp (2/3 * r^3))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm _).trans HH) (by norm_num)) (by unfold decay; positivity)
    _ = _ := by
      unfold decay
      rw [show ∀ a b : ℝ, a * (2 * (C * b)) = (2*C) * (a*b) by intros; ring, ← Real.exp_add]
      congr 2
      ring

private lemma linear_identity :
    (∫ r in Ioi (0 : ℝ), weight r * B (r^2)) = rootSum / 12 := by
  have hd (r : ℝ) : HasDerivAt decay (-4 * weight r) r := by
    have H := ((hasDerivAt_pow 3 r).const_mul (-(4/3:ℝ))).exp
    convert! H using 1
    norm_num [decay, weight]
    ring
  have hb (r : ℝ) : HasDerivAt (fun r : ℝ => B (r^2)) (b (r^2) * (2*r)) r := by
    convert! (B_deriv (r^2)).comp r (hasDerivAt_pow 2 r) using 1
    simp
  have h (r : ℝ) : HasDerivAt (fun r => decay r * B (r^2))
      ((-4 : ℝ) * (weight r * B (r^2)) + 2*r*decay r*b (r^2)) r := by
    convert! (hd r).mul (hb r) using 1
    ring
  have hi := (weighted_integrability.1.const_mul (-4)).add derivative_laplace.1
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => h r) hi weighted_boundary
  rw [integral_add (weighted_integrability.1.const_mul (-4)) derivative_laplace.1,
    integral_const_mul, derivative_laplace.2] at H
  have hB0 : B (0^2) = 0 := by simp [B, tail, moment_zero_neg_one]
  rw [hB0, mul_zero, sub_zero] at H
  linarith

private lemma substitute_square {F : ℝ → ℝ} :
    (∫ x in Ioi (0 : ℝ), Real.sqrt x * Real.exp (-(4/3) * x ^ ((3:ℝ)/2)) * F x) =
      2 * ∫ r in Ioi (0 : ℝ), weight r * F (r^2) := by
  rw [← integral_comp_rpow_Ioi_of_pos
    (g := fun x => Real.sqrt x * Real.exp (-(4/3) * x ^ ((3:ℝ)/2)) * F x)
    (p := 2) (by norm_num)]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have he : (r ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) = r^3 := by
    rw [← Real.rpow_mul hr'.le, show (2 : ℝ) * (3 / 2) = 3 by norm_num, Real.rpow_ofNat]
  simp only [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_ofNat,
    Real.sqrt_sq hr'.le, smul_eq_mul, weight, decay]
  rw [Real.rpow_ofNat] at he
  rw [he]
  ring

private lemma radical_simp :
    ((2 * Real.sqrt 3 + 3) ^ ((1 : ℝ) / 3) + (2 * Real.sqrt 3 - 3) ^ ((1 : ℝ) / 3)) /
      (Real.sqrt 3 * (3 : ℝ) ^ ((5 : ℝ) / 3)) = rootSum / 9 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hplus : 2 * Real.sqrt 3 + 3 = Real.sqrt 3 * (2 + Real.sqrt 3) := by nlinarith
  have hminus : 2 * Real.sqrt 3 - 3 = Real.sqrt 3 * (2 - Real.sqrt 3) := by nlinarith
  rw [hplus, hminus, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by linarith : 0 ≤ 2 - Real.sqrt 3), ← mul_add]
  unfold rootSum plusRoot minusRoot
  have hs' : Real.sqrt 3 * (3 : ℝ) ^ ((5 : ℝ)/3) =
      Real.sqrt 3 ^ ((1 : ℝ)/3) * 9 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (9:ℝ) = 3 ^ (2:ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  rw [hs']
  field_simp [show Real.sqrt 3 ^ ((1 : ℝ) / 3) ≠ 0 by positivity]

private theorem evaluate :
    (∫ r in Ioi (0 : ℝ), weight r * (A (r^2) * B (r^2))) =
      1/6 - rootSum / 18 := by
  have h := quadratic_identity
  have he (r : ℝ) : weight r * ((A (r^2) + 2/3) * B (r^2)) =
      weight r * (A (r^2) * B (r^2)) + (2/3) * (weight r * B (r^2)) := by ring
  simp_rw [he] at h
  rw [integral_add weighted_integrability.2.1 (weighted_integrability.1.const_mul (2/3)),
    integral_const_mul, linear_identity] at h
  linarith

end OMA.Mo439510

open OMA.Mo439510 in
theorem OMA.solution : type_of% @OMA.S_mo_439510.main := by
  intro Ai Bi hAi hBi hA0 hA1 hB0 hB1
  calc
    _ = ∫ x in Ioi (0 : ℝ), Real.sqrt x * Real.exp (-(4/3) * x ^ ((3:ℝ)/2)) *
        (A x * B x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      obtain ⟨ha, hb⟩ := primitives_identify hAi hBi hA0 hA1 hB0 hB1 (le_of_lt hx)
      unfold integrand
      rw [ha, hb]
    _ = _ := by rw [substitute_square, evaluate, radical_simp]; ring
