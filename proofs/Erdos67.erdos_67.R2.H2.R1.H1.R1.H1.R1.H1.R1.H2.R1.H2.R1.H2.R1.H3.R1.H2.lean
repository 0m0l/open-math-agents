import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

open Finset MeasureTheory Set Complex
open scoped Classical

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2`
(Elementary Halász–Montgomery bound on `1`-spaced points `τ ⊆ [-T, T]` with `|τ| ≤ X^(9/25)`)

We use duality with the discrete tent kernel `K(u) = (1 / H) ∑_{k, j < H} (N₁ + k + j)^{-iu}`,
bounded via:
- the trapezoidal rule (twice) for `1 ≤ |u| ≤ M^(4/5)`, giving `‖K(u)‖ ≤ C (M / |u|^2 + |u|^2 / M)`,
- Kusmin–Landau + van der Corput's 2nd derivative test for `M^(4/5) ≤ |u| ≤ 2 T`,
  giving `‖K(u)‖ ≤ C (|u|^(1/2) + M / |u|^(1/2))`.
-/

namespace ElemHM

/-! ## Part 1: Trapezoidal rule for `C²` complex functions -/

lemma trapezoidal_unit (g g' g'' : ℝ → ℂ) (a B : ℝ)
    (hg1 : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt g (g' x) x)
    (hg2 : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt g' (g'' x) x)
    (hg'c : ContinuousOn g' (Set.uIcc a (a + 1)))
    (hg''c : ContinuousOn g'' (Set.uIcc a (a + 1)))
    (hB : ∀ x ∈ Set.Icc a (a + 1), ‖g'' x‖ ≤ B) :
    ‖(∫ x in a..(a + 1), g x) - (g a + g (a + 1)) / 2‖ ≤ B / 8 := by
  have hab : a ≤ a + 1 := by linarith
  -- Step 1: ∫_a^{a+1} g(x) dx = (g(a) + g(a+1)) / 2 - ∫_a^{a+1} (x - (a + 1/2)) g'(x) dx
  let p1 : ℝ → ℂ := fun x => ((x - (a + 1 / 2) : ℝ) : ℂ)
  have hp1_d : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt p1 1 x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => t - (a + 1 / 2)) 1 x := (hasDerivAt_id x).sub_const _
    simpa [p1] using h1.ofReal_comp
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp1_d hg1
    (continuousOn_const.intervalIntegrable) (hg'c.intervalIntegrable)
  -- h1 : ∫ x in a..(a+1), p1 x * g' x = p1 (a+1) * g (a+1) - p1 a * g a - ∫ x in a..(a+1), 1 * g x
  simp only [one_mul] at h1
  have hp1_end : p1 (a + 1) * g (a + 1) - p1 a * g a = (g a + g (a + 1)) / 2 := by
    simp only [p1]; push_cast; ring
  -- Step 2: ∫_a^{a+1} p1(x) g'(x) dx = - ∫_a^{a+1} p2(x) g''(x) dx where p2(x) = ((x - a - 1/2)^2 - 1/4) / 2
  let p2 : ℝ → ℂ := fun x => ((((x - (a + 1 / 2)) ^ 2 - 1 / 4) / 2 : ℝ) : ℂ)
  have hp2_d : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt p2 (p1 x) x := fun x _ => by
    have hsub : HasDerivAt (fun t : ℝ => t - (a + 1 / 2)) 1 x := (hasDerivAt_id x).sub_const _
    have hsq : HasDerivAt (fun t : ℝ => (t - (a + 1 / 2)) ^ 2) (2 * (x - (a + 1 / 2)) ^ 1 * 1) x := hsub.pow 2
    have hsub2 : HasDerivAt (fun t : ℝ => ((t - (a + 1 / 2)) ^ 2 - 1 / 4) / 2)
        ((2 * (x - (a + 1 / 2)) ^ 1 * 1) / 2) x := (hsq.sub_const _).div_const 2
    have hsimpl : (2 * (x - (a + 1 / 2)) ^ 1 * 1) / 2 = x - (a + 1 / 2) := by ring
    rw [hsimpl] at hsub2
    simpa [p1, p2] using hsub2.ofReal_comp
  have hp1_c : ContinuousOn p1 (Set.uIcc a (a + 1)) := by
    have : Continuous p1 := by unfold p1; fun_prop
    exact this.continuousOn
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp2_d hg2
    (hp1_c.intervalIntegrable) (hg''c.intervalIntegrable)
  have hp2_a : p2 a = 0 := by simp only [p2]; norm_num
  have hp2_b : p2 (a + 1) = 0 := by simp only [p2]; ring_nf; norm_num
  rw [hp2_a, hp2_b, zero_mul, zero_mul, sub_zero, zero_sub] at h2
  have hdiff : (∫ x in a..(a + 1), g x) - (g a + g (a + 1)) / 2 = ∫ x in a..(a + 1), p2 x * g'' x := by
    rw [hp1_end] at h1
    rw [h2, h1]; ring
  rw [hdiff]
  have hbound : ∀ x ∈ Set.Ioc a (a + 1), ‖p2 x * g'' x‖ ≤ B / 8 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc a (a + 1) := ⟨hx.1.le, hx.2⟩
    rw [norm_mul]
    have hp2_le : ‖p2 x‖ ≤ 1 / 8 := by
      simp only [p2, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]
      have h1' : -(1 / 2 : ℝ) ≤ x - (a + 1 / 2) := by linarith [hxIcc.1]
      have h2' : x - (a + 1 / 2) ≤ 1 / 2 := by linarith [hxIcc.2]
      have hsq1 : 0 ≤ (x - (a + 1 / 2)) ^ 2 := sq_nonneg _
      have hsq2 : (x - (a + 1 / 2)) ^ 2 ≤ 1 / 4 := by nlinarith
      constructor <;> linarith
    have hg''_le : ‖g'' x‖ ≤ B := hB x hxIcc
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hg''_le
    calc ‖p2 x‖ * ‖g'' x‖ ≤ (1 / 8) * B := mul_le_mul hp2_le hg''_le (norm_nonneg _) (by norm_num)
      _ = B / 8 := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1) (C := B / 8)
    (fun x hx => hbound x (by rwa [Set.uIoc_of_le hab] at hx))
  simpa [hab, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] using hint

lemma trapezoidal_sum (g g' g'' : ℝ → ℂ) (a : ℝ) (H : ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hg1 : ∀ x ∈ Set.Icc a (a + H), HasDerivAt g (g' x) x)
    (hg2 : ∀ x ∈ Set.Icc a (a + H), HasDerivAt g' (g'' x) x)
    (hg'c : ContinuousOn g' (Set.Icc a (a + H)))
    (hg''c : ContinuousOn g'' (Set.Icc a (a + H)))
    (hB : ∀ x ∈ Set.Icc a (a + H), ‖g'' x‖ ≤ B) :
    ‖(∑ j ∈ Finset.range H, g (a + j)) - ((∫ x in a..(a + H), g x) + (g a - g (a + H)) / 2)‖ ≤
      (H : ℝ) * B / 8 := by
  induction H with
  | zero => simp
  | succ k ih =>
    have hk_sub : Set.Icc a (a + k) ⊆ Set.Icc a (a + (k + 1 : ℕ)) := fun x hx =>
      ⟨hx.1, by push_cast; linarith [hx.2]⟩
    have hih := ih (fun x hx => hg1 x (hk_sub hx)) (fun x hx => hg2 x (hk_sub hx))
      (hg'c.mono hk_sub) (hg''c.mono hk_sub) (fun x hx => hB x (hk_sub hx))
    have hstep_sub : Set.Icc (a + k) (a + k + 1) ⊆ Set.Icc a (a + (k + 1 : ℕ)) := fun x hx =>
      ⟨by linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have huIcc : Set.uIcc (a + k) (a + k + 1) = Set.Icc (a + k) (a + k + 1) := Set.uIcc_of_le (by linarith)
    have hstep := trapezoidal_unit g g' g'' (a + k) B
      (fun x hx => hg1 x (hstep_sub (huIcc ▸ hx)))
      (fun x hx => hg2 x (hstep_sub (huIcc ▸ hx)))
      (hg'c.mono (huIcc ▸ hstep_sub)) (hg''c.mono (huIcc ▸ hstep_sub))
      (fun x hx => hB x (hstep_sub hx))
    have hgc : ContinuousOn g (Set.Icc a (a + (k + 1 : ℕ))) :=
      fun x hx => (hg1 x hx).continuousAt.continuousWithinAt
    have hint_add : ∫ x in a..(a + (k + 1 : ℕ)), g x =
        (∫ x in a..(a + k), g x) + ∫ x in (a + k)..(a + k + 1), g x := by
      have hcast : a + ((k + 1 : ℕ) : ℝ) = a + k + 1 := by push_cast; ring
      rw [hcast]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hgc.mono hk_sub).intervalIntegrable_of_Icc (by linarith))
        ((hgc.mono hstep_sub).intervalIntegrable_of_Icc (by linarith))).symm
    have hcast : a + ((k + 1 : ℕ) : ℝ) = a + k + 1 := by push_cast; ring
    have heq : (∑ j ∈ Finset.range (k + 1), g (a + j)) - ((∫ x in a..(a + (k + 1 : ℕ)), g x) + (g a - g (a + (k + 1 : ℕ))) / 2) =
        ((∑ j ∈ Finset.range k, g (a + j)) - ((∫ x in a..(a + k), g x) + (g a - g (a + k)) / 2)) -
        ((∫ x in (a + k)..(a + k + 1), g x) - (g (a + k) + g (a + k + 1)) / 2) := by
      rw [Finset.sum_range_succ, hint_add, hcast]; ring
    rw [heq]
    calc ‖_‖ ≤ ‖(∑ j ∈ Finset.range k, g (a + j)) - ((∫ x in a..(a + k), g x) + (g a - g (a + k)) / 2)‖ +
          ‖(∫ x in (a + k)..(a + k + 1), g x) - (g (a + k) + g (a + k + 1)) / 2‖ := norm_sub_le _ _
      _ ≤ (k : ℝ) * B / 8 + B / 8 := add_le_add hih hstep
      _ = ((k + 1 : ℕ) : ℝ) * B / 8 := by push_cast; ring

/-! ## Part 2: Complex power derivatives and `K(u)` bound for `1 ≤ |u| ≤ M^(4/5)` -/

lemma hasDerivAt_ofReal_cpow (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x : ℂ)⁻¹) x := by
    simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (s * (Real.log t : ℂ)))
      (Complex.exp (s * (Real.log x : ℂ)) * (s * (x : ℂ)⁻¹)) x :=
    (hlog.const_mul s).cexp
  have hfun : (fun t : ℝ => (t : ℂ) ^ s) =ᶠ[nhds x] (fun t : ℝ => Complex.exp (s * (Real.log t : ℂ))) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le, mul_comm]
  have hval : Complex.exp (s * (Real.log x : ℂ)) * (s * (x : ℂ)⁻¹) = s * (x : ℂ) ^ (s - 1) := by
    rw [Complex.ofReal_log hx.le, mul_comm s, ← Complex.cpow_def_of_ne_zero hx0,
      Complex.cpow_sub _ _ hx0, Complex.cpow_one]; ring
  rw [hval] at hexp
  exact hexp.congr_of_eventuallyEq hfun

lemma norm_ofReal_cpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ s‖ = x ^ s.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]

lemma sum_cpow_small_u (a : ℝ) (ha : 1 ≤ a) (H : ℕ) (u : ℝ) (hu : 1 ≤ |u|) :
    ‖(∑ j ∈ Finset.range H, ((a + j : ℝ) : ℂ) ^ (-Complex.I * u)) -
      ((((a + H : ℝ) : ℂ) ^ (1 - Complex.I * u) - (a : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u) +
        ((a : ℂ) ^ (-Complex.I * u) - ((a + H : ℝ) : ℂ) ^ (-Complex.I * u)) / 2)‖ ≤
      (H : ℝ) * (2 * u ^ 2 / a ^ 2) / 8 := by
  set s : ℂ := -Complex.I * u
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ s
  let g' : ℝ → ℂ := fun x => s * (x : ℂ) ^ (s - 1)
  let g'' : ℝ → ℂ := fun x => s * (s - 1) * (x : ℂ) ^ (s - 2)
  have hpos : ∀ x ∈ Set.Icc a (a + H), 0 < x := fun x hx => by linarith [hx.1]
  have hg1 : ∀ x ∈ Set.Icc a (a + H), HasDerivAt g (g' x) x := fun x hx => hasDerivAt_ofReal_cpow s (hpos x hx)
  have hg2 : ∀ x ∈ Set.Icc a (a + H), HasDerivAt g' (g'' x) x := fun x hx => by
    have h := (hasDerivAt_ofReal_cpow (s - 1) (hpos x hx)).const_mul s
    have h2 : s - 1 - 1 = s - 2 := by ring
    simpa [g', g'', mul_assoc, h2] using h
  have hg'c : ContinuousOn g' (Set.Icc a (a + H)) := fun x hx => (hg2 x hx).continuousAt.continuousWithinAt
  have hg''c : ContinuousOn g'' (Set.Icc a (a + H)) :=
    ContinuousOn.mul continuousOn_const fun x hx =>
      (hasDerivAt_ofReal_cpow (s - 2) (hpos x hx)).continuousAt.continuousWithinAt
  have hB : ∀ x ∈ Set.Icc a (a + H), ‖g'' x‖ ≤ 2 * u ^ 2 / a ^ 2 := fun x hx => by
    simp only [g'', norm_mul]
    have hx0 : 0 < x := hpos x hx
    have hs1 : ‖s‖ = |u| := by simp [s]
    have hs2 : ‖s - 1‖ ≤ |u| + 1 := by
      have := norm_sub_le s 1; simp only [hs1, norm_one] at this; exact this
    have hpow : ‖(x : ℂ) ^ (s - 2)‖ = 1 / x ^ 2 := by
      rw [norm_ofReal_cpow x hx0, show (s - 2).re = -2 by simp [s], Real.rpow_neg hx0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [hs1, hpow]
    have hprod : |u| * ‖s - 1‖ ≤ 2 * u ^ 2 := by
      have : |u| * (|u| + 1) ≤ 2 * u ^ 2 := by nlinarith [sq_abs u]
      nlinarith [abs_nonneg u]
    calc |u| * ‖s - 1‖ * (1 / x ^ 2) ≤ (2 * u ^ 2) * (1 / x ^ 2) := by gcongr
      _ = 2 * u ^ 2 / x ^ 2 := by ring
      _ ≤ 2 * u ^ 2 / a ^ 2 := by gcongr; exact hx.1
  have htrap := trapezoidal_sum g g' g'' a H (2 * u ^ 2 / a ^ 2) (by positivity) hg1 hg2 hg'c hg''c hB
  -- Compute ∫_a^{a+H} x^s dx = ((a+H)^(s+1) - a^(s+1)) / (s+1)
  have hs1_ne : (1 : ℂ) - Complex.I * u ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hint : ∫ x in a..(a + H), g x =
      (((a + H : ℝ) : ℂ) ^ (1 - Complex.I * u) - (a : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u) := by
    have hF : ∀ x ∈ Set.uIcc a (a + H),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - Complex.I * u) / (1 - Complex.I * u)) (g x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : a ≤ a + H)] at hx
      have h := (hasDerivAt_ofReal_cpow (1 - Complex.I * u) (hpos x hx)).div_const (1 - Complex.I * u)
      have hsimp : (1 - Complex.I * u) * (x : ℂ) ^ (1 - Complex.I * u - 1) / (1 - Complex.I * u) = g x := by
        rw [mul_div_cancel_left₀ _ hs1_ne]; simp [g, s]
      rwa [hsimp] at h
    have hgc : ContinuousOn g (Set.uIcc a (a + H)) := by
      rw [Set.uIcc_of_le (by linarith : a ≤ a + H)]
      exact fun x hx => (hg1 x hx).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hgc.intervalIntegrable, sub_div]
  rw [hint] at htrap
  exact htrap

lemma sum_cpow_one_small_u (a : ℝ) (ha : 1 ≤ a) (H : ℕ) (u : ℝ) (hu : 1 ≤ |u|) :
    ‖(∑ k ∈ Finset.range H, ((a + k : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u)‖ ≤
      2 * (a + H) ^ 2 / u ^ 2 + (a + H) / |u| + (H : ℝ) * (2 * |u| / a) / 8 := by
  set s : ℂ := 1 - Complex.I * u
  have hs_ne : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hs_norm : |u| ≤ ‖s‖ := by
    have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    simpa [s, abs_neg] using h1
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ s / s
  let g' : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1)
  let g'' : ℝ → ℂ := fun x => (s - 1) * (x : ℂ) ^ (s - 2)
  have hpos : ∀ x ∈ Set.Icc a (a + H), 0 < x := fun x hx => by linarith [hx.1]
  have hg1 : ∀ x ∈ Set.Icc a (a + H), HasDerivAt g (g' x) x := fun x hx => by
    have h := (hasDerivAt_ofReal_cpow s (hpos x hx)).div_const s
    rwa [mul_div_cancel_left₀ _ hs_ne] at h
  have hg2 : ∀ x ∈ Set.Icc a (a + H), HasDerivAt g' (g'' x) x := fun x hx => by
    have h := hasDerivAt_ofReal_cpow (s - 1) (hpos x hx)
    have h2 : s - 1 - 1 = s - 2 := by ring
    simpa [g', g'', h2] using h
  have hg'c : ContinuousOn g' (Set.Icc a (a + H)) := fun x hx => (hg2 x hx).continuousAt.continuousWithinAt
  have hg''c : ContinuousOn g'' (Set.Icc a (a + H)) :=
    ContinuousOn.mul continuousOn_const fun x hx => (hasDerivAt_ofReal_cpow (s - 2) (hpos x hx)).continuousAt.continuousWithinAt
  have hB : ∀ x ∈ Set.Icc a (a + H), ‖g'' x‖ ≤ 2 * |u| / a := fun x hx => by
    simp only [g'', norm_mul]
    have hx0 : 0 < x := hpos x hx
    have hs1 : ‖s - 1‖ = |u| := by simp [s]
    have hpow : ‖(x : ℂ) ^ (s - 2)‖ = 1 / x := by
      rw [norm_ofReal_cpow x hx0, show (s - 2).re = -1 by simp [s]; norm_num, Real.rpow_neg_one, one_div]
    rw [hs1, hpow]
    calc |u| * (1 / x) = |u| / x := by ring
      _ ≤ |u| / a := by gcongr; exact hx.1
      _ ≤ 2 * |u| / a := by gcongr; linarith
  have htrap := trapezoidal_sum g g' g'' a H (2 * |u| / a) (by positivity) hg1 hg2 hg'c hg''c hB
  have hs2_ne : (2 : ℂ) - Complex.I * u ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have hs2_norm : |u| ≤ ‖(2 : ℂ) - Complex.I * u‖ := by
    have h1 : |((2 : ℂ) - Complex.I * u).im| ≤ ‖(2 : ℂ) - Complex.I * u‖ := Complex.abs_im_le_norm _
    simpa [abs_neg] using h1
  have hint : ∫ x in a..(a + H), g x =
      (((a + H : ℝ) : ℂ) ^ (2 - Complex.I * u) - (a : ℂ) ^ (2 - Complex.I * u)) / (s * (2 - Complex.I * u)) := by
    have hF : ∀ x ∈ Set.uIcc a (a + H),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (2 - Complex.I * u) / (s * (2 - Complex.I * u))) (g x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : a ≤ a + H)] at hx
      have h := (hasDerivAt_ofReal_cpow (2 - Complex.I * u) (hpos x hx)).div_const (s * (2 - Complex.I * u))
      have hsimp : (2 - Complex.I * u) * (x : ℂ) ^ (2 - Complex.I * u - 1) / (s * (2 - Complex.I * u)) = g x := by
        have h1 : (2 : ℂ) - Complex.I * u - 1 = s := by simp [s]; ring
        rw [h1, mul_comm s, mul_div_mul_left _ _ hs2_ne]
      rwa [hsimp] at h
    have hgc : ContinuousOn g (Set.uIcc a (a + H)) := by
      rw [Set.uIcc_of_le (by linarith : a ≤ a + H)]
      exact fun x hx => (hg1 x hx).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hgc.intervalIntegrable, sub_div]
  have hint_bd : ‖∫ x in a..(a + H), g x‖ ≤ 2 * (a + H) ^ 2 / u ^ 2 := by
    rw [hint, norm_div, norm_mul]
    have hnum : ‖((a + H : ℝ) : ℂ) ^ (2 - Complex.I * u) - (a : ℂ) ^ (2 - Complex.I * u)‖ ≤ 2 * (a + H) ^ 2 := by
      calc _ ≤ ‖((a + H : ℝ) : ℂ) ^ (2 - Complex.I * u)‖ + ‖(a : ℂ) ^ (2 - Complex.I * u)‖ := norm_sub_le _ _
        _ = (a + H) ^ (2 : ℝ) + a ^ (2 : ℝ) := by
            rw [norm_ofReal_cpow (a + H) (by linarith), norm_ofReal_cpow a (by linarith)]; simp
        _ = (a + H) ^ 2 + a ^ 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        _ ≤ 2 * (a + H) ^ 2 := by nlinarith only [ha, (Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
    have hden : u ^ 2 ≤ ‖s‖ * ‖(2 : ℂ) - Complex.I * u‖ := by
      have : u ^ 2 = |u| * |u| := by rw [← sq, sq_abs]
      rw [this]; exact mul_le_mul hs_norm hs2_norm (by positivity) (norm_nonneg _)
    exact div_le_div₀ (by positivity) hnum (by rw [← sq_abs u]; positivity) hden
  have hend_bd : ‖(g a - g (a + H)) / 2‖ ≤ (a + H) / |u| := by
    simp only [g, norm_div]
    have hnum : ‖(a : ℂ) ^ s / s - ((a + H : ℝ) : ℂ) ^ s / s‖ ≤ 2 * (a + H) / |u| := by
      rw [← sub_div, norm_div]
      have h1 : ‖(a : ℂ) ^ s - ((a + H : ℝ) : ℂ) ^ s‖ ≤ 2 * (a + H) := by
        calc _ ≤ ‖(a : ℂ) ^ s‖ + ‖((a + H : ℝ) : ℂ) ^ s‖ := norm_sub_le _ _
          _ = a + (a + H) := by
              rw [norm_ofReal_cpow a (by linarith), norm_ofReal_cpow (a + H) (by linarith)]
              simp [s]
          _ ≤ 2 * (a + H) := by linarith
      exact div_le_div₀ (by positivity) h1 (by positivity) hs_norm
    calc ‖(a : ℂ) ^ s / s - ((a + H : ℝ) : ℂ) ^ s / s‖ / ‖(2 : ℂ)‖
        ≤ (2 * (a + H) / |u|) / 2 := by rw [Complex.norm_ofNat]; gcongr
      _ = (a + H) / |u| := by ring
  have hsum_eq : (∑ k ∈ Finset.range H, ((a + k : ℝ) : ℂ) ^ s) / s = ∑ k ∈ Finset.range H, g (a + k) := by
    rw [Finset.sum_div]
  rw [hsum_eq]
  have htri : ‖∑ k ∈ Finset.range H, g (a + k)‖ ≤
      ‖(∑ k ∈ Finset.range H, g (a + k)) - ((∫ x in a..(a + H), g x) + (g a - g (a + H)) / 2)‖ +
      ‖∫ x in a..(a + H), g x‖ + ‖(g a - g (a + H)) / 2‖ := by
    have h1 := norm_add_le ((∑ k ∈ Finset.range H, g (a + k)) - ((∫ x in a..(a + H), g x) + (g a - g (a + H)) / 2))
      ((∫ x in a..(a + H), g x) + (g a - g (a + H)) / 2)
    have h2 := norm_add_le (∫ x in a..(a + H), g x) ((g a - g (a + H)) / 2)
    simp only [sub_add_cancel] at h1
    linarith
  linarith

lemma tent_kernel_small_u (N₁ H : ℕ) (M : ℝ) (hM : 10 ≤ M)
    (hN1_lo : M / 3 ≤ N₁) (hN1_hi : (N₁ : ℝ) ≤ M) (hH_lo : M ≤ H) (hH_hi : (H : ℝ) ≤ 2 * M)
    (u : ℝ) (hu1 : 1 ≤ |u|) (hu2 : |u| ≤ M) :
    ‖((1 : ℂ) / (H : ℂ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
        (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)‖ ≤
      400 * (M / u ^ 2 + u ^ 2 / M) := by
  have hH0 : (0 : ℝ) < H := by linarith
  have hN1_ge1 : (1 : ℝ) ≤ N₁ := by linarith
  have hinner : ∀ k ∈ Finset.range H,
      ‖(∑ j ∈ Finset.range H, (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)) -
        (((((N₁ + H + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u) - (((N₁ + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u) +
          ((((N₁ + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u) - (((N₁ + H + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)) / 2)‖ ≤
        6 * u ^ 2 / M := by
    intro k _
    have h1 := sum_cpow_small_u ((N₁ + k : ℕ) : ℝ) (by push_cast; linarith) H u hu1
    have heq1 : ∀ j, ((N₁ + k + j : ℕ) : ℝ) = ((N₁ + k : ℕ) : ℝ) + j := fun j => by push_cast; ring
    have heq2 : ((N₁ + H + k : ℕ) : ℝ) = ((N₁ + k : ℕ) : ℝ) + H := by push_cast; ring
    simp_rw [heq1, heq2]
    refine h1.trans ?_
    have hNk : M / 3 ≤ ((N₁ + k : ℕ) : ℝ) := by push_cast; linarith
    calc (H : ℝ) * (2 * u ^ 2 / ((N₁ + k : ℕ) : ℝ) ^ 2) / 8
        ≤ (2 * M) * (2 * u ^ 2 / (M / 3) ^ 2) / 8 := by gcongr
      _ = 9 / 2 * (u ^ 2 / M) := by field_simp; ring
      _ ≤ 6 * u ^ 2 / M := by
          have hnn : 0 ≤ u ^ 2 / M := by positivity
          linarith [show 6 * u ^ 2 / M = 6 * (u ^ 2 / M) by ring]
  -- Bound the two main k-sums via sum_cpow_one_small_u and the two endpoint k-sums via sum_cpow_small_u!
  have h1_sum : ∀ A : ℕ, M / 3 ≤ (A : ℝ) → (A : ℝ) ≤ 3 * M →
      ‖(∑ k ∈ Finset.range H, (((A + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u)‖ ≤
        80 * M ^ 2 / u ^ 2 + 10 * M / |u| + 2 * M * |u| / M := by
    intro A hAlo hAhi
    have h := sum_cpow_one_small_u (A : ℝ) (by linarith) H u hu1
    have hrew : ∀ k, ((A + k : ℕ) : ℝ) = (A : ℝ) + k := fun k => by push_cast; ring
    simp_rw [hrew]
    refine h.trans ?_
    have hAH : (A : ℝ) + H ≤ 5 * M := by linarith
    have h1 : 2 * ((A : ℝ) + H) ^ 2 / u ^ 2 ≤ 80 * M ^ 2 / u ^ 2 := by
      calc 2 * ((A : ℝ) + H) ^ 2 / u ^ 2 ≤ 2 * (5 * M) ^ 2 / u ^ 2 := by gcongr
        _ = 50 * M ^ 2 / u ^ 2 := by ring
        _ ≤ 80 * M ^ 2 / u ^ 2 := by gcongr; norm_num
    have h2 : ((A : ℝ) + H) / |u| ≤ 10 * M / |u| := by
      calc ((A : ℝ) + H) / |u| ≤ 5 * M / |u| := by gcongr
        _ ≤ 10 * M / |u| := by gcongr; norm_num
    have h3 : (H : ℝ) * (2 * |u| / (A : ℝ)) / 8 ≤ 2 * M * |u| / M := by
      calc (H : ℝ) * (2 * |u| / (A : ℝ)) / 8 ≤ (2 * M) * (2 * |u| / (M / 3)) / 8 := by gcongr
        _ = (3 / 2) * |u| := by field_simp; ring
        _ ≤ 2 * M * |u| / M := by field_simp; linarith [abs_nonneg u]
    linarith
  have h2_sum : ∀ A : ℕ, M / 3 ≤ (A : ℝ) → (A : ℝ) ≤ 3 * M →
      ‖∑ k ∈ Finset.range H, (((A + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)‖ ≤
        10 * M / |u| + 1 + 6 * u ^ 2 / M := by
    intro A hAlo hAhi
    have h := sum_cpow_small_u (A : ℝ) (by linarith) H u hu1
    have hrew : ∀ k, ((A + k : ℕ) : ℝ) = (A : ℝ) + k := fun k => by push_cast; ring
    simp_rw [hrew]
    have herr : (H : ℝ) * (2 * u ^ 2 / (A : ℝ) ^ 2) / 8 ≤ 6 * u ^ 2 / M := by
      calc (H : ℝ) * (2 * u ^ 2 / (A : ℝ) ^ 2) / 8 ≤ (2 * M) * (2 * u ^ 2 / (M / 3) ^ 2) / 8 := by gcongr
        _ = 9 / 2 * (u ^ 2 / M) := by field_simp; ring
        _ ≤ 6 * u ^ 2 / M := by
          have hnn : 0 ≤ u ^ 2 / M := by positivity
          linarith [show 6 * u ^ 2 / M = 6 * (u ^ 2 / M) by ring]
    have hs_norm : |u| ≤ ‖(1 : ℂ) - Complex.I * u‖ := by
      have := Complex.abs_im_le_norm ((1 : ℂ) - Complex.I * u); simpa [abs_neg] using this
    have hmain : ‖((((A : ℝ) + H : ℝ) : ℂ) ^ (1 - Complex.I * u) - ((A : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u)‖ ≤ 10 * M / |u| := by
      rw [norm_div]
      have hnum : ‖(((A : ℝ) + H : ℝ) : ℂ) ^ (1 - Complex.I * u) - ((A : ℝ) : ℂ) ^ (1 - Complex.I * u)‖ ≤ 10 * M := by
        calc _ ≤ ‖(((A : ℝ) + H : ℝ) : ℂ) ^ (1 - Complex.I * u)‖ + ‖((A : ℝ) : ℂ) ^ (1 - Complex.I * u)‖ := norm_sub_le _ _
          _ = ((A : ℝ) + H) + (A : ℝ) := by
              rw [norm_ofReal_cpow ((A : ℝ) + H) (by linarith), norm_ofReal_cpow (A : ℝ) (by linarith)]; simp
          _ ≤ 10 * M := by linarith
      exact div_le_div₀ (by positivity) hnum (by positivity) hs_norm
    have hend : ‖(((A : ℝ) : ℂ) ^ (-Complex.I * u) - (((A : ℝ) + H : ℝ) : ℂ) ^ (-Complex.I * u)) / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 : ‖((A : ℝ) : ℂ) ^ (-Complex.I * u) - (((A : ℝ) + H : ℝ) : ℂ) ^ (-Complex.I * u)‖ ≤ 2 := by
        calc _ ≤ ‖((A : ℝ) : ℂ) ^ (-Complex.I * u)‖ + ‖(((A : ℝ) + H : ℝ) : ℂ) ^ (-Complex.I * u)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [norm_ofReal_cpow (A : ℝ) (by linarith), norm_ofReal_cpow ((A : ℝ) + H) (by linarith)]; simp
          _ = 2 := by norm_num
      linarith
    have htri := norm_add_le
      ((∑ k ∈ Finset.range H, (((A : ℝ) + k : ℝ) : ℂ) ^ (-Complex.I * u)) -
        (((((A : ℝ) + H : ℝ) : ℂ) ^ (1 - Complex.I * u) - ((A : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u) +
          (((A : ℝ) : ℂ) ^ (-Complex.I * u) - (((A : ℝ) + H : ℝ) : ℂ) ^ (-Complex.I * u)) / 2))
      (((((A : ℝ) + H : ℝ) : ℂ) ^ (1 - Complex.I * u) - ((A : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u) +
        (((A : ℝ) : ℂ) ^ (-Complex.I * u) - (((A : ℝ) + H : ℝ) : ℂ) ^ (-Complex.I * u)) / 2)
    simp only [sub_add_cancel] at htri
    have htri2 := norm_add_le
      (((((A : ℝ) + H : ℝ) : ℂ) ^ (1 - Complex.I * u) - ((A : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u))
      ((((A : ℝ) : ℂ) ^ (-Complex.I * u) - (((A : ℝ) + H : ℝ) : ℂ) ^ (-Complex.I * u)) / 2)
    linarith
  -- Combine over k ∈ range H!
  set S1 := ∑ k ∈ Finset.range H, (((N₁ + H + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u)
  set S2 := ∑ k ∈ Finset.range H, (((N₁ + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u)
  set E1 := ∑ k ∈ Finset.range H, (((N₁ + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)
  set E2 := ∑ k ∈ Finset.range H, (((N₁ + H + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)
  set Rsum : ℂ := ∑ k ∈ Finset.range H,
      ((∑ j ∈ Finset.range H, (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)) -
        (((((N₁ + H + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u) - (((N₁ + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u) +
          ((((N₁ + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u) - (((N₁ + H + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)) / 2))
  have hsplit_k : (∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)) =
      (S1 / (1 - Complex.I * u) - S2 / (1 - Complex.I * u) + (E1 - E2) / 2) + Rsum := by
    simp only [S1, S2, E1, E2, Rsum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, hsplit_k]
  have hS1 := h1_sum (N₁ + H) (by push_cast; linarith) (by push_cast; linarith)
  have hS2 := h1_sum N₁ hN1_lo (by linarith)
  have hE1 := h2_sum N₁ hN1_lo (by linarith)
  have hE2 := h2_sum (N₁ + H) (by push_cast; linarith) (by push_cast; linarith)
  have hR_sum : ‖Rsum‖ ≤ (H : ℝ) * (6 * u ^ 2 / M) := by
    calc ‖Rsum‖ ≤ ∑ k ∈ Finset.range H,
            ‖(∑ j ∈ Finset.range H, (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)) -
              (((((N₁ + H + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u) - (((N₁ + k : ℕ) : ℝ) : ℂ) ^ (1 - Complex.I * u)) / (1 - Complex.I * u) +
                ((((N₁ + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u) - (((N₁ + H + k : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)) / 2)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range H, (6 * u ^ 2 / M) := Finset.sum_le_sum hinner
      _ = (H : ℝ) * (6 * u ^ 2 / M) := by simp
  have htot : ‖(S1 / (1 - Complex.I * u) - S2 / (1 - Complex.I * u) + (E1 - E2) / 2) + Rsum‖ ≤
      160 * M ^ 2 / u ^ 2 + 30 * M / |u| + 4 * M * |u| / M + 1 + 6 * u ^ 2 / M + (H : ℝ) * (6 * u ^ 2 / M) := by
    have htri1 := norm_add_le (S1 / (1 - Complex.I * u) - S2 / (1 - Complex.I * u) + (E1 - E2) / 2) Rsum
    have htri2 := norm_add_le (S1 / (1 - Complex.I * u) - S2 / (1 - Complex.I * u)) ((E1 - E2) / 2)
    have htri3 := norm_sub_le (S1 / (1 - Complex.I * u)) (S2 / (1 - Complex.I * u))
    have htri4 : ‖(E1 - E2) / 2‖ ≤ (‖E1‖ + ‖E2‖) / 2 := by
      rw [norm_div, Complex.norm_ofNat]; linarith [norm_sub_le E1 E2]
    linarith [hS1, hS2, hE1, hE2, hR_sum, htri1, htri2, htri3, htri4,
      show 80 * M ^ 2 / u ^ 2 + 80 * M ^ 2 / u ^ 2 = 160 * M ^ 2 / u ^ 2 by ring,
      show 10 * M / |u| + 10 * M / |u| + 10 * M / |u| = 30 * M / |u| by ring,
      show 2 * M * |u| / M + 2 * M * |u| / M = 4 * M * |u| / M by ring]
  have hu_pos : 0 < |u| := by linarith
  have hu2_pos : 0 < u ^ 2 := by rw [← sq_abs u]; positivity
  have hu_le_M : 1 / |u| ≤ M / u ^ 2 := by
    rw [div_le_div_iff₀ hu_pos hu2_pos, one_mul, ← sq_abs u]
    nlinarith [abs_nonneg u]
  have h1_le_M : 1 / M ≤ M / u ^ 2 := by
    rw [div_le_div_iff₀ (by linarith) hu2_pos, one_mul]
    nlinarith [sq_abs u]
  have hu_le_u2 : |u| ≤ u ^ 2 := by nlinarith [sq_abs u]
  calc (1 : ℝ) / (H : ℝ) * ‖_‖
      ≤ (1 / M) * (160 * M ^ 2 / u ^ 2 + 30 * M / |u| + 4 * M * |u| / M + 1 + 6 * u ^ 2 / M + (2 * M) * (6 * u ^ 2 / M)) := by
        have h1H : (1 : ℝ) / (H : ℝ) ≤ 1 / M := one_div_le_one_div_of_le (by linarith) hH_lo
        have hnn : 0 ≤ 160 * M ^ 2 / u ^ 2 + 30 * M / |u| + 4 * M * |u| / M + 1 + 6 * u ^ 2 / M + (H : ℝ) * (6 * u ^ 2 / M) := by positivity
        have h2 : 160 * M ^ 2 / u ^ 2 + 30 * M / |u| + 4 * M * |u| / M + 1 + 6 * u ^ 2 / M + (H : ℝ) * (6 * u ^ 2 / M) ≤
            160 * M ^ 2 / u ^ 2 + 30 * M / |u| + 4 * M * |u| / M + 1 + 6 * u ^ 2 / M + (2 * M) * (6 * u ^ 2 / M) := by gcongr
        exact mul_le_mul h1H (htot.trans h2) (norm_nonneg _) (by positivity)
    _ = 160 * (M / u ^ 2) + 30 * (1 / |u|) + 4 * (|u| / M) + 1 / M + 6 * (u ^ 2 / M ^ 2) + 12 * (u ^ 2 / M) := by
        field_simp; ring
    _ ≤ 400 * (M / u ^ 2 + u ^ 2 / M) := by
        have h3 : |u| / M ≤ u ^ 2 / M := div_le_div_of_nonneg_right hu_le_u2 (by linarith)
        have h4 : u ^ 2 / M ^ 2 ≤ u ^ 2 / M := div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) (by nlinarith)
        have h5 : 0 ≤ M / u ^ 2 := by positivity
        have h6 : 0 ≤ u ^ 2 / M := by positivity
        linarith

/-! ## Part 3: Kusmin–Landau (1st derivative test) and van der Corput (2nd derivative test) -/

lemma sin_ge_two_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x :=
  Real.mul_le_sin hx0 hx1

lemma inv_exp_I_sub_one (Δ : ℝ) (hsin : Real.sin (Δ / 2) ≠ 0) :
    (Complex.exp (↑Δ * Complex.I) - 1) *
      ((-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Δ / 2) / Real.sin (Δ / 2) : ℝ) : ℂ)) = 1 := by
  have h1 : Complex.exp (↑Δ * Complex.I) =
      ((Real.cos Δ : ℝ) : ℂ) + ((Real.sin Δ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [h1]
  have hcos : Real.cos Δ = 1 - 2 * Real.sin (Δ / 2) ^ 2 := by
    have := Real.cos_two_mul' (Δ / 2)
    have h2 : 2 * (Δ / 2) = Δ := by ring
    rw [h2] at this
    have hpyth := Real.sin_sq_add_cos_sq (Δ / 2)
    linarith
  have hsin2 : Real.sin Δ = 2 * Real.sin (Δ / 2) * Real.cos (Δ / 2) := by
    have := Real.sin_two_mul (Δ / 2)
    have h2 : 2 * (Δ / 2) = Δ := by ring
    rw [h2] at this; exact this
  have hsinC : ((Real.sin (Δ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  set s : ℂ := ((Real.sin (Δ / 2) : ℝ) : ℂ)
  set c : ℂ := ((Real.cos (Δ / 2) : ℝ) : ℂ)
  have hpyth : s ^ 2 + c ^ 2 = 1 := by simp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq (Δ / 2)
  have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  rw [hcos, hsin2]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_div]
  change (1 - 2 * s ^ 2 + 2 * s * c * Complex.I - 1) * (-1 / 2 - Complex.I / 2 * (c / s)) = 1
  field_simp [hsinC]
  linear_combination 2 * s * hpyth - 2 * s * c ^ 2 * hI2

lemma cot_half_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy : y < 2 * Real.pi) :
    Real.cos (y / 2) / Real.sin (y / 2) ≤ Real.cos (x / 2) / Real.sin (x / 2) := by
  have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsy : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_le_div_iff₀ hsy hsx]
  have hsub : Real.sin (y / 2) * Real.cos (x / 2) - Real.cos (y / 2) * Real.sin (x / 2) =
      Real.sin ((y - x) / 2) := by
    rw [show (y - x) / 2 = y / 2 - x / 2 by ring, Real.sin_sub]
  have hnn : 0 ≤ Real.sin ((y - x) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith

lemma abs_cot_half_le {Δ δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (h1 : δ ≤ Δ) (h2 : Δ ≤ 2 * Real.pi - δ) :
    |Real.cos (Δ / 2) / Real.sin (Δ / 2)| ≤ 4 / δ := by
  have hsin_pos : 0 < Real.sin (Δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ge : Real.sin (δ / 2) ≤ Real.sin (Δ / 2) := by
    by_cases hmid : Δ / 2 ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid (by linarith)
    · push Not at hmid
      have hsym : Real.sin (Δ / 2) = Real.sin (Real.pi - Δ / 2) := (Real.sin_pi_sub _).symm
      rw [hsym]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_lb : δ / Real.pi ≤ Real.sin (δ / 2) := by
    have := sin_ge_two_div_pi_mul (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ Real.pi / 2)
    linarith [show (2 / Real.pi) * (δ / 2) = δ / Real.pi by ring]
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  rw [abs_div, abs_of_pos hsin_pos]
  calc |Real.cos (Δ / 2)| / Real.sin (Δ / 2)
      ≤ 1 / Real.sin (Δ / 2) := div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le
    _ ≤ 1 / (δ / Real.pi) := one_div_le_one_div_of_le (by positivity) (le_trans hsin_lb hsin_ge)
    _ = Real.pi / δ := by field_simp
    _ ≤ 4 / δ := div_le_div_of_nonneg_right hpi hδ0.le

/-- Kusmin–Landau (1st derivative test) via Abel summation on `e^{i θ(n)}`. -/
lemma kusmin_landau (θ : ℕ → ℝ) (A B : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (hmono : MonotoneOn (fun n => θ (n + 1) - θ n) {n | A ≤ n ∧ n < B})
    (hbd : ∀ n, A ≤ n → n < B → δ ≤ θ (n + 1) - θ n ∧ θ (n + 1) - θ n ≤ 2 * Real.pi - δ) :
    ‖∑ n ∈ Finset.Ico A B, Complex.exp (↑(θ n) * Complex.I)‖ ≤ 8 / δ + 2 := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  push Not at hAB
  let w : ℕ → ℂ := fun n =>
    (-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2) : ℝ) : ℂ)
  let s : ℕ → ℂ := fun n => Complex.exp (↑(θ n) * Complex.I)
  have hterm : ∀ n ∈ Finset.Ico A B, s n = w n * (s (n + 1) - s n) := by
    intro n hn
    have h1 := hbd n (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2
    have hsin : Real.sin ((θ (n + 1) - θ n) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    have hfac : s (n + 1) - s n = s n * (Complex.exp (↑(θ (n + 1) - θ n) * Complex.I) - 1) := by
      simp only [s, mul_sub, mul_one, ← Complex.exp_add]
      congr 1; push_cast; congr 1; ring
    rw [hfac, ← mul_assoc, mul_comm (w n), mul_assoc, mul_comm (w n)]
    dsimp only [w]
    rw [inv_exp_I_sub_one _ hsin, mul_one]
  -- Abel summation: ∑_{n=A}^{B-1} w n * (s (n+1) - s n) = w (B-1) * s B - w A * s A - ∑_{n=A}^{B-2} (w (n+1) - w n) * s (n+1)
  have habel : ∑ n ∈ Finset.Ico A B, w n * (s (n + 1) - s n) =
      w (B - 1) * s B - w A * s A - ∑ n ∈ Finset.Ico A (B - 1), (w (n + 1) - w n) * s (n + 1) := by
    have hB1 : B = (B - 1) + 1 := by omega
    have hind : ∀ m : ℕ, A ≤ m → ∑ n ∈ Finset.Ico A (m + 1), w n * (s (n + 1) - s n) =
        w m * s (m + 1) - w A * s A - ∑ n ∈ Finset.Ico A m, (w (n + 1) - w n) * s (n + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; ring
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top (by omega : A ≤ k + 1), ih, Finset.sum_Ico_succ_top hk]
        ring
    conv_lhs => rw [hB1]
    rw [hind (B - 1) (by omega), ← hB1]
  have hw_norm : ∀ n, A ≤ n → n < B → ‖w n‖ ≤ 1 / 2 + 2 / δ := by
    intro n hn1 hn2
    have h1 := hbd n hn1 hn2
    have hcot := abs_cot_half_le hδ0 hδ h1.1 h1.2
    simp only [w]
    calc ‖(-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2) : ℝ) : ℂ)‖
        ≤ ‖(-1 / 2 : ℂ)‖ + ‖(Complex.I / 2) * ((Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = 1 / 2 + (1 / 2) * |Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2)| := by
          rw [norm_mul, norm_div, norm_neg, norm_div, norm_one, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 / 2 + (1 / 2) * (4 / δ) := by gcongr
      _ = 1 / 2 + 2 / δ := by ring
  have hs_norm : ∀ n, ‖s n‖ = 1 := fun n => Complex.norm_exp_ofReal_mul_I (θ n)
  let c : ℕ → ℝ := fun n => Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2)
  have hdiff_sum : ‖∑ n ∈ Finset.Ico A (B - 1), (w (n + 1) - w n) * s (n + 1)‖ ≤ 4 / δ := by
    calc ‖∑ n ∈ Finset.Ico A (B - 1), (w (n + 1) - w n) * s (n + 1)‖
        ≤ ∑ n ∈ Finset.Ico A (B - 1), ‖(w (n + 1) - w n) * s (n + 1)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico A (B - 1), (1 / 2) * (c n - c (n + 1)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [norm_mul, hs_norm, mul_one]
          have hn1 : A ≤ n := (Finset.mem_Ico.1 hn).1
          have hn2 : n + 1 < B := by have := (Finset.mem_Ico.1 hn).2; omega
          have hΔ_le : θ (n + 1) - θ n ≤ θ (n + 2) - θ (n + 1) :=
            hmono ⟨hn1, by omega⟩ ⟨by omega, hn2⟩ (Nat.le_succ n)
          have hbd1 := hbd n hn1 (by omega)
          have hbd2 := hbd (n + 1) (by omega) hn2
          have hc_le : c (n + 1) ≤ c n := cot_half_antitone (by linarith) hΔ_le (by linarith)
          have hw_sub : w (n + 1) - w n = (Complex.I / 2) * ((c n - c (n + 1) : ℝ) : ℂ) := by
            simp only [w, c]; push_cast; ring
          rw [hw_sub, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ = (1 / 2) * (c A - c (B - 1)) := by
          rw [← Finset.mul_sum]; congr 1
          have htel : ∀ m : ℕ, A ≤ m → ∑ n ∈ Finset.Ico A m, (c n - c (n + 1)) = c A - c m := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
          exact htel (B - 1) (by omega)
      _ ≤ (1 / 2) * (4 / δ + 4 / δ) := by
          have hcA := abs_le.1 (abs_cot_half_le hδ0 hδ (hbd A le_rfl hAB).1 (hbd A le_rfl hAB).2)
          have hcB := abs_le.1 (abs_cot_half_le hδ0 hδ (hbd (B - 1) (by omega) (by omega)).1 (hbd (B - 1) (by omega) (by omega)).2)
          linarith
      _ = 4 / δ := by ring
  rw [Finset.sum_congr rfl hterm, habel]
  have h1 := norm_sub_le (w (B - 1) * s B - w A * s A) (∑ n ∈ Finset.Ico A (B - 1), (w (n + 1) - w n) * s (n + 1))
  have h2 := norm_sub_le (w (B - 1) * s B) (w A * s A)
  rw [norm_mul, norm_mul, hs_norm, hs_norm, mul_one, mul_one] at h2
  have h3 := hw_norm (B - 1) (by omega) (by omega)
  have h4 := hw_norm A le_rfl hAB
  linarith [show 2 / δ + 2 / δ + 4 / δ = 8 / δ by ring]

/-- Kusmin–Landau when `θ(n+1) - θ(n)` is antitone (apply to `-θ` and conjugate!). -/
lemma kusmin_landau_anti (θ : ℕ → ℝ) (A B : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (hanti : AntitoneOn (fun n => θ (n + 1) - θ n) {n | A ≤ n ∧ n < B})
    (hbd : ∀ n, A ≤ n → n < B → δ ≤ -(θ (n + 1) - θ n) ∧ -(θ (n + 1) - θ n) ≤ 2 * Real.pi - δ) :
    ‖∑ n ∈ Finset.Ico A B, Complex.exp (↑(θ n) * Complex.I)‖ ≤ 8 / δ + 2 := by
  have hconj : ‖∑ n ∈ Finset.Ico A B, Complex.exp (↑(θ n) * Complex.I)‖ =
      ‖∑ n ∈ Finset.Ico A B, Complex.exp (↑(-θ n) * Complex.I)‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_conj]; simp
  rw [hconj]
  refine kusmin_landau (fun n => -θ n) A B δ hδ0 hδ ?_ ?_
  · intro x hx y hy hxy
    have := hanti hx hy hxy; linarith
  · intro n hn1 hn2
    have := hbd n hn1 hn2; constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- Van der Corput 2nd derivative test for `∑_{j < H} (a + j)^{-iu}` when `u > 0`. -/
lemma vdc_2nd_deriv_pos (a : ℝ) (ha : 1 ≤ a) (H : ℕ) (u : ℝ) (hu : 0 < u) :
    let lam := u / (a + H + 1) ^ 2
    ‖∑ j ∈ Finset.range H, ((a + j : ℝ) : ℂ) ^ (-Complex.I * u)‖ ≤
      (u / (a ^ 2) * (H : ℝ) / (2 * Real.pi) + 2) * (24 / Real.sqrt lam + 20) := by
  intro lam
  have hlam0 : 0 < lam := by positivity
  -- Rewrite as ∑_{j ∈ Ico 0 H} exp(i * θ j) with θ j = -u * log(a + j)
  let θ : ℕ → ℝ := fun j => -u * Real.log (a + j)
  have hsum_eq : ∑ j ∈ Finset.range H, ((a + j : ℝ) : ℂ) ^ (-Complex.I * u) =
      ∑ j ∈ Finset.Ico 0 H, Complex.exp (↑(θ j) * Complex.I) := by
    rw [Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj0 : 0 < a + j := by positivity
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hj0.ne'), ← Complex.ofReal_log hj0.le]
    congr 1; simp only [θ]; push_cast; ring
  rw [hsum_eq]
  -- Δ j = θ (j + 1) - θ j = -u * log(1 + 1 / (a + j)) is strictly increasing (since log(1 + 1/(a+j)) decreases)!
  let Δ : ℕ → ℝ := fun j => θ (j + 1) - θ j
  have hΔ_step : ∀ j < H, lam ≤ Δ (j + 1) - Δ j := by
    intro j hj
    -- Δ (j + 1) - Δ j = u * (log(a+j+1) - log(a+j) - (log(a+j+2) - log(a+j+1)))
    -- = u * ∫_0^1 (1/(a+j+t) - 1/(a+j+1+t)) dt ≥ u / (a+j+2)^2 ≥ lam
    have h1 : Δ (j + 1) - Δ j = u * (Real.log ((a + j + 1) / (a + j)) - Real.log ((a + j + 2) / (a + j + 1))) := by
      simp only [Δ, θ]; push_cast
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
      ring
    rw [h1]
    have hlog_ge : 1 / (a + H + 1) ^ 2 ≤ Real.log ((a + j + 1) / (a + j)) - Real.log ((a + j + 2) / (a + j + 1)) := by
      have hr : (a + j + 1) / (a + j) / ((a + j + 2) / (a + j + 1)) = 1 + 1 / ((a + j) * (a + j + 2)) := by
        have hne1 : a + j ≠ 0 := by positivity
        have hne2 : a + j + 2 ≠ 0 := by positivity
        have hne3 : a + j + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [← Real.log_div (by positivity) (by positivity), hr]
      have hx0 : 0 < 1 / ((a + j) * (a + j + 2)) := by positivity
      -- log(1 + x) ≥ x / (1 + x) for x > 0 (since log(1/(1+x)) ≤ 1/(1+x) - 1 = -x/(1+x))
      have hlb : (1 / ((a + j) * (a + j + 2))) / (1 + 1 / ((a + j) * (a + j + 2))) ≤
          Real.log (1 + 1 / ((a + j) * (a + j + 2))) := by
        have hinv := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + 1 / ((a + j) * (a + j + 2)))⁻¹)
        rw [Real.log_inv] at hinv
        have hrew : 1 - (1 + 1 / ((a + j) * (a + j + 2)))⁻¹ =
            (1 / ((a + j) * (a + j + 2))) / (1 + 1 / ((a + j) * (a + j + 2))) := by
          have hne : (1 : ℝ) + 1 / ((a + j) * (a + j + 2)) ≠ 0 := by positivity
          field_simp; ring
        linarith
      have hden : (1 / ((a + j) * (a + j + 2))) / (1 + 1 / ((a + j) * (a + j + 2))) = 1 / (a + j + 1) ^ 2 := by
        have hne1 : (a + j) * (a + j + 2) ≠ 0 := by positivity
        field_simp; ring
      rw [hden] at hlb
      have hle : a + j + 1 ≤ a + H + 1 := by
        have : (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast hj.le
        linarith
      exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)) hlb
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hu.le
    rwa [mul_one_div] at hmul
  have hΔ_mono : MonotoneOn Δ {n | 0 ≤ n ∧ n < H} := by
    intro x hx y hy hxy
    induction y, hxy using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hkH : k < H := by have := hy.2; omega
      have h1 := ih ⟨Nat.zero_le k, hkH⟩
      have h2 := hΔ_step k hkH
      linarith
  have hΔ_range : Δ (H - 1) - Δ 0 ≤ u / a ^ 2 * (H : ℝ) := by
    by_cases hH0 : H = 0
    · subst hH0; simp
    -- Actually, Δ (j + 1) - Δ j ≤ u / a^2 for each j!
    have hstep_ub : ∀ j, Δ (j + 1) - Δ j ≤ u / a ^ 2 := by
      intro j
      have h1 : Δ (j + 1) - Δ j = u * Real.log (1 + 1 / ((a + j) * (a + j + 2))) := by
        simp only [Δ, θ]; push_cast
        have hr : (a + j + 1) / (a + j) / ((a + j + 2) / (a + j + 1)) = 1 + 1 / ((a + j) * (a + j + 2)) := by
          have hne1 : a + j ≠ 0 := by positivity
          have hne2 : a + j + 2 ≠ 0 := by positivity
          have hne3 : a + j + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [← hr, Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
        ring
      rw [h1]
      have h2 : Real.log (1 + 1 / ((a + j) * (a + j + 2))) ≤ 1 / ((a + j) * (a + j + 2)) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((a + j) * (a + j + 2)))]
      have h3 : 1 / ((a + j) * (a + j + 2)) ≤ 1 / a ^ 2 := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hu.le
      rwa [mul_one_div] at h4
    have htel : ∀ m : ℕ, Δ m - Δ 0 ≤ (m : ℝ) * (u / a ^ 2) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have := hstep_ub k
        push_cast; linarith
    calc Δ (H - 1) - Δ 0 ≤ ((H - 1 : ℕ) : ℝ) * (u / a ^ 2) := htel (H - 1)
      _ ≤ (H : ℝ) * (u / a ^ 2) := by gcongr; exact_mod_cast Nat.sub_le H 1
      _ = u / a ^ 2 * (H : ℝ) := by ring
  -- Partition Finset.Ico 0 H by k = ⌊(Δ j + π) / (2 * π)⌋!
  by_cases hH0 : H = 0
  · subst hH0; simp; positivity
  set k_lo : ℤ := ⌊(Δ 0 + Real.pi) / (2 * Real.pi)⌋
  set k_hi : ℤ := ⌊(Δ (H - 1) + Real.pi) / (2 * Real.pi)⌋
  have hK_card : ((Finset.Icc k_lo k_hi).card : ℝ) ≤ u / a ^ 2 * (H : ℝ) / (2 * Real.pi) + 2 := by
    have hk_le : k_lo ≤ k_hi := Int.floor_mono (div_le_div_of_nonneg_right
      (by linarith [hΔ_mono ⟨le_rfl, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.zero_le (H - 1))]) (by positivity))
    rw [Int.card_Icc]
    have hcast : ((k_hi + 1 - k_lo).toNat : ℝ) = (k_hi : ℝ) + 1 - (k_lo : ℝ) := by
      have : (0 : ℤ) ≤ k_hi + 1 - k_lo := by omega
      have h1 : (((k_hi + 1 - k_lo).toNat : ℤ) : ℝ) = ((k_hi + 1 - k_lo : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg this
      push_cast at h1 ⊢; linarith
    rw [hcast]
    have h1 : (k_hi : ℝ) ≤ (Δ (H - 1) + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have h2 : (Δ 0 + Real.pi) / (2 * Real.pi) - 1 < (k_lo : ℝ) := by linarith [Int.lt_floor_add_one ((Δ 0 + Real.pi) / (2 * Real.pi))]
    have h3 : (Δ (H - 1) + Real.pi) / (2 * Real.pi) - (Δ 0 + Real.pi) / (2 * Real.pi) =
        (Δ (H - 1) - Δ 0) / (2 * Real.pi) := by ring
    have h4 : (Δ (H - 1) - Δ 0) / (2 * Real.pi) ≤ u / a ^ 2 * (H : ℝ) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hΔ_range (by positivity)
    linarith
  have hmaps : ∀ j ∈ Finset.Ico 0 H, ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ ∈ Finset.Icc k_lo k_hi := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    constructor
    · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hΔ_mono ⟨le_rfl, by omega⟩ ⟨hj.1, hj.2⟩ hj.1]) (by positivity))
    · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hΔ_mono ⟨hj.1, hj.2⟩ ⟨Nat.zero_le _, by omega⟩ (by omega : j ≤ H - 1)]) (by positivity))
  -- For each k ∈ Icc k_lo k_hi, bound the fiber sum by 24 / √lam + 10!
  set δ : ℝ := min (Real.pi / 2) (Real.sqrt lam)
  have hδ0 : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.2 hlam0)
  have hδ_le_pi : δ ≤ Real.pi := le_trans (min_le_left _ _) (by linarith [Real.pi_pos])
  have hfib : ∀ k ∈ Finset.Icc k_lo k_hi,
      ‖∑ j ∈ (Finset.Ico 0 H).filter (fun j => ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ = k),
        Complex.exp (↑(θ j) * Complex.I)‖ ≤ 24 / Real.sqrt lam + 20 := by
    intro k _
    set Fk := (Finset.Ico 0 H).filter (fun j => ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ = k)
    -- Split Fk into F_L (Δ j ≤ 2πk - δ), F_M (|Δ j - 2πk| < δ), F_R (2πk + δ ≤ Δ j)
    set FL := Fk.filter (fun j => Δ j ≤ 2 * Real.pi * k - δ)
    set FM := Fk.filter (fun j => 2 * Real.pi * k - δ < Δ j ∧ Δ j < 2 * Real.pi * k + δ)
    set FR := Fk.filter (fun j => 2 * Real.pi * k + δ ≤ Δ j)
    have hpart : Fk = FL ∪ FM ∪ FR := by
      ext j; simp only [FL, FM, FR, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases le_or_gt (Δ j) (2 * Real.pi * k - δ) with h1 | h1
        · exact Or.inl (Or.inl ⟨hj, h1⟩)
        · rcases lt_or_ge (Δ j) (2 * Real.pi * k + δ) with h2 | h2
          · exact Or.inl (Or.inr ⟨hj, h1, h2⟩)
          · exact Or.inr ⟨hj, h2⟩
      · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
    have hd1 : Disjoint FL FM := by rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith [h2.1]
    have hd2 : Disjoint (FL ∪ FM) FR := by
      rw [Finset.disjoint_union_left]
      exact ⟨by rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith,
             by rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith [h1.2]⟩
    -- Any monotone-filtered subset of Ico 0 H is an interval Ico A B!
    have his_Ico : ∀ (S : Finset ℕ), S ⊆ Finset.Ico 0 H →
        (∀ x ∈ S, ∀ y ∈ S, ∀ z, x ≤ z → z ≤ y → z ∈ S) →
        S = ∅ ∨ ∃ A B, A < B ∧ B ≤ H ∧ S = Finset.Ico A B := by
      intro S hsub hconv
      by_cases hne : S.Nonempty
      · right
        set A := S.min' hne
        set B := S.max' hne + 1
        have hAB : A ≤ S.max' hne := Finset.min'_le S _ (Finset.max'_mem S hne)
        refine ⟨A, B, by omega, ?_, ?_⟩
        · have := (Finset.mem_Ico.1 (hsub (Finset.max'_mem S hne))).2; omega
        · ext z; simp only [Finset.mem_Ico]
          constructor
          · intro hz; exact ⟨Finset.min'_le S z hz, by have := Finset.le_max' S z hz; omega⟩
          · rintro ⟨h1, h2⟩; exact hconv A (Finset.min'_mem S hne) (S.max' hne) (Finset.max'_mem S hne) z h1 (by omega)
      · left; exact Finset.not_nonempty_iff_eq_empty.1 hne
    have hFk_bd : ∀ j ∈ Fk, 2 * Real.pi * k - Real.pi ≤ Δ j ∧ Δ j < 2 * Real.pi * k + Real.pi := by
      intro j hj
      have hk := (Finset.mem_filter.1 hj).2
      have h1 : (k : ℝ) ≤ (Δ j + Real.pi) / (2 * Real.pi) := by rw [← hk]; exact Int.floor_le _
      have h2 : (Δ j + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := by rw [← hk]; exact Int.lt_floor_add_one _
      rw [le_div_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (by positivity)] at h2
      constructor <;> linarith
    -- Bound FL via kusmin_landau on θ'(j) = θ(j) - 2π(k-1)j!
    have hFL_bd : ‖∑ j ∈ FL, Complex.exp (↑(θ j) * Complex.I)‖ ≤ 8 / δ + 2 := by
      have hconv : ∀ x ∈ FL, ∀ y ∈ FL, ∀ z, x ≤ z → z ≤ y → z ∈ FL := by
        intro x hx y hy z hxz hzy
        have hxF := (Finset.mem_filter.1 hx).1; have hyF := (Finset.mem_filter.1 hy).1
        have hxI := Finset.mem_Ico.1 (Finset.mem_filter.1 hxF).1
        have hyI := Finset.mem_Ico.1 (Finset.mem_filter.1 hyF).1
        have hzI : z ∈ Finset.Ico 0 H := Finset.mem_Ico.2 ⟨Nat.zero_le z, by omega⟩
        have hΔ1 : Δ x ≤ Δ z := hΔ_mono ⟨hxI.1, hxI.2⟩ ⟨Nat.zero_le z, by omega⟩ hxz
        have hΔ2 : Δ z ≤ Δ y := hΔ_mono ⟨Nat.zero_le z, by omega⟩ ⟨hyI.1, hyI.2⟩ hzy
        have hzFk : z ∈ Fk := Finset.mem_filter.2 ⟨hzI, le_antisymm
          (by rw [← (Finset.mem_filter.1 hyF).2]; exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))
          (by rw [← (Finset.mem_filter.1 hxF).2]; exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))⟩
        exact Finset.mem_filter.2 ⟨hzFk, le_trans hΔ2 (Finset.mem_filter.1 hy).2⟩
      rcases his_Ico FL (fun j hj => (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1) hconv with hE | ⟨A, B, hAB, hBH, hEq⟩
      · rw [hE, Finset.sum_empty, norm_zero]; positivity
      rw [hEq]
      have hshift : ∀ j, Complex.exp (↑(θ j) * Complex.I) = Complex.exp (↑(θ j - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) * (j : ℝ)) * Complex.I) := by
        intro j
        have heq : (↑(θ j) * Complex.I) = ↑(θ j - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) * (j : ℝ)) * Complex.I +
            (((k - 1 : ℤ) * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp_rw [hshift]
      refine kusmin_landau (fun j => θ j - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) * (j : ℝ)) A B δ hδ0 hδ_le_pi ?_ ?_
      · intro x hx y hy hxy
        have hxB : x < B := hx.2; have hyB : y < B := hy.2
        have h1 := hΔ_mono ⟨Nat.zero_le x, by omega⟩ ⟨Nat.zero_le y, by omega⟩ hxy
        simp only [Δ] at h1; push_cast; linarith
      · intro j hj1 hj2
        have hjFL : j ∈ FL := hEq ▸ Finset.mem_Ico.2 ⟨hj1, hj2⟩
        have hb1 := hFk_bd j (Finset.mem_filter.1 hjFL).1
        have hb2 := (Finset.mem_filter.1 hjFL).2
        simp only [Δ] at hb1 hb2
        push_cast; constructor <;> linarith [Real.pi_pos]
    -- Bound FR via kusmin_landau on θ'(j) = θ(j) - 2πk j!
    have hFR_bd : ‖∑ j ∈ FR, Complex.exp (↑(θ j) * Complex.I)‖ ≤ 8 / δ + 2 := by
      have hconv : ∀ x ∈ FR, ∀ y ∈ FR, ∀ z, x ≤ z → z ≤ y → z ∈ FR := by
        intro x hx y hy z hxz hzy
        have hxF := (Finset.mem_filter.1 hx).1; have hyF := (Finset.mem_filter.1 hy).1
        have hxI := Finset.mem_Ico.1 (Finset.mem_filter.1 hxF).1
        have hyI := Finset.mem_Ico.1 (Finset.mem_filter.1 hyF).1
        have hzI : z ∈ Finset.Ico 0 H := Finset.mem_Ico.2 ⟨Nat.zero_le z, by omega⟩
        have hΔ1 : Δ x ≤ Δ z := hΔ_mono ⟨hxI.1, hxI.2⟩ ⟨Nat.zero_le z, by omega⟩ hxz
        have hΔ2 : Δ z ≤ Δ y := hΔ_mono ⟨Nat.zero_le z, by omega⟩ ⟨hyI.1, hyI.2⟩ hzy
        have hzFk : z ∈ Fk := Finset.mem_filter.2 ⟨hzI, le_antisymm
          (by rw [← (Finset.mem_filter.1 hyF).2]; exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))
          (by rw [← (Finset.mem_filter.1 hxF).2]; exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))⟩
        exact Finset.mem_filter.2 ⟨hzFk, le_trans (Finset.mem_filter.1 hx).2 hΔ1⟩
      rcases his_Ico FR (fun j hj => (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1) hconv with hE | ⟨A, B, hAB, hBH, hEq⟩
      · rw [hE, Finset.sum_empty, norm_zero]; positivity
      rw [hEq]
      have hshift : ∀ j, Complex.exp (↑(θ j) * Complex.I) = Complex.exp (↑(θ j - 2 * Real.pi * (k : ℝ) * (j : ℝ)) * Complex.I) := by
        intro j
        have heq : (↑(θ j) * Complex.I) = ↑(θ j - 2 * Real.pi * (k : ℝ) * (j : ℝ)) * Complex.I +
            ((k * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp_rw [hshift]
      refine kusmin_landau (fun j => θ j - 2 * Real.pi * (k : ℝ) * (j : ℝ)) A B δ hδ0 hδ_le_pi ?_ ?_
      · intro x hx y hy hxy
        have hxB : x < B := hx.2; have hyB : y < B := hy.2
        have h1 := hΔ_mono ⟨Nat.zero_le x, by omega⟩ ⟨Nat.zero_le y, by omega⟩ hxy
        simp only [Δ] at h1; push_cast; linarith
      · intro j hj1 hj2
        have hjFR : j ∈ FR := hEq ▸ Finset.mem_Ico.2 ⟨hj1, hj2⟩
        have hb1 := hFk_bd j (Finset.mem_filter.1 hjFR).1
        have hb2 := (Finset.mem_filter.1 hjFR).2
        simp only [Δ] at hb1 hb2
        push_cast; constructor <;> linarith [Real.pi_pos]
    -- Bound FM trivially by its cardinality ≤ 2 * δ / lam + 1!
    have hFM_bd : ‖∑ j ∈ FM, Complex.exp (↑(θ j) * Complex.I)‖ ≤ 2 * δ / lam + 1 := by
      have hcard : (FM.card : ℝ) ≤ 2 * δ / lam + 1 := by
        by_cases hne : FM.Nonempty
        · set j1 := FM.min' hne
          set j2 := FM.max' hne
          have hj1M : j1 ∈ FM := Finset.min'_mem FM hne
          have hj2M : j2 ∈ FM := Finset.max'_mem FM hne
          have hj12 : j1 ≤ j2 := Finset.min'_le FM j2 hj2M
          have hj2H : j2 < H := (Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hj2M).1).1).2
          have hsub : FM ⊆ Finset.Icc j1 j2 := fun j hj => Finset.mem_Icc.2 ⟨Finset.min'_le FM j hj, Finset.le_max' FM j hj⟩
          have hc1 : (FM.card : ℝ) ≤ ((j2 - j1 : ℕ) : ℝ) + 1 := by
            have hle : FM.card ≤ j2 - j1 + 1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
            exact_mod_cast hle
          have hgap : ((j2 - j1 : ℕ) : ℝ) * lam ≤ Δ j2 - Δ j1 := by
            have htel : ∀ m : ℕ, j1 ≤ m → m < H → ((m - j1 : ℕ) : ℝ) * lam ≤ Δ m - Δ j1 := by
              intro m hm1 hmH
              induction m, hm1 using Nat.le_induction with
              | base => simp
              | succ r hr ih =>
                have h1 := ih (by omega)
                have h2 := hΔ_step r (by omega)
                have hcast : ((r + 1 - j1 : ℕ) : ℝ) = ((r - j1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 - j1 = r - j1 + 1)
                rw [hcast]; linarith
            exact htel j2 hj12 hj2H
          have hbd1 := (Finset.mem_filter.1 hj1M).2
          have hbd2 := (Finset.mem_filter.1 hj2M).2
          have hgap2 : ((j2 - j1 : ℕ) : ℝ) ≤ 2 * δ / lam := (le_div_iff₀ hlam0).2 (by linarith)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; positivity
      calc ‖∑ j ∈ FM, Complex.exp (↑(θ j) * Complex.I)‖
          ≤ ∑ j ∈ FM, ‖Complex.exp (↑(θ j) * Complex.I)‖ := norm_sum_le _ _
        _ = (FM.card : ℝ) := by simp [Complex.norm_exp_ofReal_mul_I]
        _ ≤ 2 * δ / lam + 1 := hcard
    -- Combine FL, FM, FR!
    have hsum_part : ∑ j ∈ Fk, Complex.exp (↑(θ j) * Complex.I) =
        (∑ j ∈ FL, Complex.exp (↑(θ j) * Complex.I)) +
        (∑ j ∈ FM, Complex.exp (↑(θ j) * Complex.I)) +
        (∑ j ∈ FR, Complex.exp (↑(θ j) * Complex.I)) := by
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
    set SL : ℂ := ∑ j ∈ FL, Complex.exp (↑(θ j) * Complex.I)
    set SM : ℂ := ∑ j ∈ FM, Complex.exp (↑(θ j) * Complex.I)
    set SR : ℂ := ∑ j ∈ FR, Complex.exp (↑(θ j) * Complex.I)
    rw [hsum_part]
    have htri : ‖SL + SM + SR‖ ≤ ‖SL‖ + ‖SM‖ + ‖SR‖ :=
      (norm_add_le (SL + SM) SR).trans (add_le_add (norm_add_le SL SM) (le_refl ‖SR‖))
    have hδ_inv : 16 / δ + 2 * δ / lam ≤ 24 / Real.sqrt lam + 15 := by
      rcases le_total (Real.pi / 2) (Real.sqrt lam) with hle | hle
      · have hδeq : δ = Real.pi / 2 := min_eq_left hle
        rw [hδeq]
        have h1 : 16 / (Real.pi / 2) ≤ 11 := by
          rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
        have h2 : 2 * (Real.pi / 2) / lam ≤ 2 / Real.sqrt lam := by
          have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam0).ne'
          calc 2 * (Real.pi / 2) / lam
              ≤ 2 * Real.sqrt lam / lam := by gcongr
            _ = 2 * Real.sqrt lam / (Real.sqrt lam * Real.sqrt lam) := by rw [Real.mul_self_sqrt hlam0.le]
            _ = 2 / Real.sqrt lam := by field_simp [hne]
        have hpos : 0 ≤ 1 / Real.sqrt lam := by positivity
        linarith [show 2 / Real.sqrt lam = 2 * (1 / Real.sqrt lam) by ring,
          show 24 / Real.sqrt lam = 24 * (1 / Real.sqrt lam) by ring]
      · have hδeq : δ = Real.sqrt lam := min_eq_right hle
        rw [hδeq]
        have h2 : 2 * Real.sqrt lam / lam = 2 / Real.sqrt lam := by
          have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam0).ne'
          calc 2 * Real.sqrt lam / lam = 2 * Real.sqrt lam / (Real.sqrt lam * Real.sqrt lam) := by rw [Real.mul_self_sqrt hlam0.le]
            _ = 2 / Real.sqrt lam := by field_simp [hne]
        rw [h2]
        have hpos : 0 ≤ 1 / Real.sqrt lam := by positivity
        linarith [show 16 / Real.sqrt lam + 2 / Real.sqrt lam = 18 * (1 / Real.sqrt lam) by ring,
          show 24 / Real.sqrt lam = 24 * (1 / Real.sqrt lam) by ring]
    linarith [show 8 / δ + 8 / δ = 16 / δ by ring]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ‖∑ k ∈ Finset.Icc k_lo k_hi, ∑ j ∈ (Finset.Ico 0 H).filter (fun j => ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ = k),
        Complex.exp (↑(θ j) * Complex.I)‖
      ≤ ∑ k ∈ Finset.Icc k_lo k_hi, ‖∑ j ∈ (Finset.Ico 0 H).filter (fun j => ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ = k),
        Complex.exp (↑(θ j) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc k_lo k_hi, (24 / Real.sqrt lam + 20) := Finset.sum_le_sum hfib
    _ = ((Finset.Icc k_lo k_hi).card : ℝ) * (24 / Real.sqrt lam + 20) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (u / a ^ 2 * (H : ℝ) / (2 * Real.pi) + 2) * (24 / Real.sqrt lam + 20) := by gcongr

/-! ## Part 4: Tent kernel for large `|u|` and Duality Proof of Elementary Halász–Montgomery -/

lemma vdc_2nd_deriv_abs (a : ℝ) (ha : 1 ≤ a) (H : ℕ) (u : ℝ) (hu : 0 < |u|) :
    let lam := |u| / (a + H + 1) ^ 2
    ‖∑ j ∈ Finset.range H, ((a + j : ℝ) : ℂ) ^ (-Complex.I * u)‖ ≤
      (|u| / a ^ 2 * (H : ℝ) / (2 * Real.pi) + 2) * (24 / Real.sqrt lam + 20) := by
  rcases lt_or_gt_of_ne (abs_pos.1 hu) with hneg | hpos
  · have hpos' : 0 < -u := by linarith
    have habs : |u| = -u := abs_of_neg hneg
    have hconj : ‖∑ j ∈ Finset.range H, ((a + j : ℝ) : ℂ) ^ (-Complex.I * u)‖ =
        ‖∑ j ∈ Finset.range H, ((a + j : ℝ) : ℂ) ^ (-Complex.I * (-u))‖ := by
      rw [← Complex.norm_conj, map_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hj0 : 0 < a + j := by positivity
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hj0.ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hj0.ne'),
        ← Complex.ofReal_log hj0.le, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    rw [hconj, habs]
    simpa only [Complex.ofReal_neg] using vdc_2nd_deriv_pos a ha H (-u) hpos'
  · rw [abs_of_pos hpos]
    exact vdc_2nd_deriv_pos a ha H u hpos

lemma tent_kernel_large_u (N₁ H : ℕ) (M : ℝ) (hM : 10 ≤ M)
    (hN1_lo : M / 3 ≤ N₁) (hN1_hi : (N₁ : ℝ) ≤ M) (hH_lo : M ≤ H) (hH_hi : (H : ℝ) ≤ 2 * M)
    (u : ℝ) (hu1 : 1 ≤ |u|) (hu2 : |u| ≤ M ^ 2) :
    ‖((1 : ℂ) / (H : ℂ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
        (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)‖ ≤
      5000 * (Real.sqrt |u| + M / Real.sqrt |u|) := by
  have hH0 : (0 : ℝ) < H := by linarith
  have hu0 : 0 < |u| := by linarith
  have hinner : ∀ k ∈ Finset.range H,
      ‖∑ j ∈ Finset.range H, (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)‖ ≤
        5000 * (Real.sqrt |u| + M / Real.sqrt |u|) := by
    intro k hk
    have hk_lt : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_range.1 hk).le
    have ha_lo : M / 3 ≤ ((N₁ + k : ℕ) : ℝ) := by push_cast; linarith
    have ha_hi : ((N₁ + k : ℕ) : ℝ) ≤ 3 * M := by push_cast; linarith
    have hrew : ∀ j, ((N₁ + k + j : ℕ) : ℝ) = ((N₁ + k : ℕ) : ℝ) + j := fun j => by push_cast; ring
    simp_rw [hrew]
    have hvdc := vdc_2nd_deriv_abs ((N₁ + k : ℕ) : ℝ) (by linarith) H u hu0
    refine hvdc.trans ?_
    set a := ((N₁ + k : ℕ) : ℝ)
    set lam := |u| / (a + H + 1) ^ 2
    have haH : a + H + 1 ≤ 6 * M := by linarith
    have hlam_ge : |u| / (36 * M ^ 2) ≤ lam := by
      simp only [lam]
      exact div_le_div_of_nonneg_left hu0.le (by positivity) (by nlinarith)
    have hsqrt_lam : Real.sqrt |u| / (6 * M) ≤ Real.sqrt lam := by
      have h1 : Real.sqrt (|u| / (36 * M ^ 2)) = Real.sqrt |u| / (6 * M) := by
        rw [Real.sqrt_div hu0.le, show 36 * M ^ 2 = (6 * M) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      rw [← h1]; exact Real.sqrt_le_sqrt hlam_ge
    have h24 : 24 / Real.sqrt lam ≤ 144 * M / Real.sqrt |u| := by
      calc 24 / Real.sqrt lam ≤ 24 / (Real.sqrt |u| / (6 * M)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_lam
        _ = 144 * M / Real.sqrt |u| := by field_simp; ring
    have hfac1 : |u| / a ^ 2 * (H : ℝ) / (2 * Real.pi) + 2 ≤ 3 * |u| / M + 2 := by
      have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have h1 : |u| / a ^ 2 * (H : ℝ) / (2 * Real.pi) ≤ |u| / (M / 3) ^ 2 * (2 * M) / 6 := by gcongr
      have h2 : |u| / (M / 3) ^ 2 * (2 * M) / 6 = 3 * |u| / M := by field_simp; ring
      linarith
    have hsq_u : |u| / Real.sqrt |u| = Real.sqrt |u| := by
      rw [div_eq_iff (Real.sqrt_pos.2 hu0).ne', Real.mul_self_sqrt hu0.le]
    have h1_le_sq : 1 ≤ Real.sqrt |u| := Real.one_le_sqrt.2 hu1
    have huM_le : |u| / M ≤ Real.sqrt |u| := by
      rw [div_le_iff₀ (by linarith)]
      have : Real.sqrt |u| ≤ M := by rw [Real.sqrt_le_left (by linarith)]; exact hu2
      have := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg |u|)
      rw [Real.mul_self_sqrt hu0.le] at this; exact this
    have hprod : (3 * |u| / M + 2) * (144 * M / Real.sqrt |u| + 20) ≤
        5000 * (Real.sqrt |u| + M / Real.sqrt |u|) := by
      have h1 : (3 * |u| / M) * (144 * M / Real.sqrt |u|) = 432 * Real.sqrt |u| := by
        calc (3 * |u| / M) * (144 * M / Real.sqrt |u|)
            = 432 * (|u| / Real.sqrt |u|) := by field_simp; ring
          _ = 432 * Real.sqrt |u| := by rw [hsq_u]
      have h2 : (3 * |u| / M) * 20 ≤ 60 * Real.sqrt |u| := by
        linarith [show (3 * |u| / M) * 20 = 60 * (|u| / M) by ring]
      have h3 : 2 * (144 * M / Real.sqrt |u|) = 288 * (M / Real.sqrt |u|) := by ring
      have h4 : (40 : ℝ) ≤ 40 * Real.sqrt |u| := by linarith
      have hnn1 : 0 ≤ Real.sqrt |u| := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ M / Real.sqrt |u| := by positivity
      linarith [show (3 * |u| / M + 2) * (144 * M / Real.sqrt |u| + 20) =
          (3 * |u| / M) * (144 * M / Real.sqrt |u|) + (3 * |u| / M) * 20 +
            2 * (144 * M / Real.sqrt |u|) + 40 by ring]
    calc (|u| / a ^ 2 * (H : ℝ) / (2 * Real.pi) + 2) * (24 / Real.sqrt lam + 20)
        ≤ (3 * |u| / M + 2) * (144 * M / Real.sqrt |u| + 20) := by gcongr
      _ ≤ 5000 * (Real.sqrt |u| + M / Real.sqrt |u|) := hprod
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 : ℝ) / (H : ℝ) * ‖∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)‖
      ≤ (1 / (H : ℝ)) * ∑ k ∈ Finset.range H, ‖∑ j ∈ Finset.range H, (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (1 / (H : ℝ)) * ∑ _k ∈ Finset.range H, (5000 * (Real.sqrt |u| + M / Real.sqrt |u|)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
    _ = 5000 * (Real.sqrt |u| + M / Real.sqrt |u|) := by simp; field_simp

/-- Sum of `1 / (t₁ - t₂)^2` over `1`-spaced `t₂ ∈ τ \ {t₁}` is at most `4`. -/
lemma sum_inv_sq_spaced (τ : Finset ℝ) (t₁ : ℝ) (ht₁ : t₁ ∈ τ)
    (hsp : ∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → 1 ≤ |a - b|) :
    ∑ t₂ ∈ τ.filter (fun t => t ≠ t₁), (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 4 := by
  set τ' := τ.filter (fun t => t ≠ t₁)
  by_cases hne : τ'.Nonempty
  · set K := τ'.sup (fun t => ⌊|t₁ - t|⌋₊)
    have hmaps : ∀ t ∈ τ', ⌊|t₁ - t|⌋₊ ∈ Finset.Icc 1 K := fun t ht =>
      Finset.mem_Icc.2 ⟨Nat.le_floor (by push_cast; exact hsp t₁ ht₁ t (Finset.mem_filter.1 ht).1 (Ne.symm (Finset.mem_filter.1 ht).2)),
        Finset.le_sup (f := fun t => ⌊|t₁ - t|⌋₊) ht⟩
    have hfib_card : ∀ k ∈ Finset.Icc 1 K, (τ'.filter (fun t => ⌊|t₁ - t|⌋₊ = k)).card ≤ 2 := by
      intro k _
      set F := τ'.filter (fun t => ⌊|t₁ - t|⌋₊ = k)
      set FL := F.filter (fun t => t < t₁)
      set FR := F.filter (fun t => t₁ ≤ t)
      have hsub : F ⊆ FL ∪ FR := fun t ht => by
        simp only [FL, FR, Finset.mem_union, Finset.mem_filter]
        rcases lt_or_ge t t₁ with h | h; exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩
      have hL1 : FL.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        by_contra hne
        have haF := (Finset.mem_filter.1 ha).1; have hbF := (Finset.mem_filter.1 hb).1
        have haτ : a ∈ τ := (Finset.mem_filter.1 (Finset.mem_filter.1 haF).1).1
        have hbτ : b ∈ τ := (Finset.mem_filter.1 (Finset.mem_filter.1 hbF).1).1
        have hsp_ab := hsp a haτ b hbτ hne
        have hka : (k : ℝ) ≤ t₁ - a ∧ t₁ - a < (k : ℝ) + 1 := by
          have hk := (Finset.mem_filter.1 haF).2
          have habs : |t₁ - a| = t₁ - a := abs_of_pos (by linarith [(Finset.mem_filter.1 ha).2])
          rw [← habs]; exact ⟨by rw [← hk]; exact Nat.floor_le (abs_nonneg _), by rw [← hk]; exact Nat.lt_floor_add_one _⟩
        have hkb : (k : ℝ) ≤ t₁ - b ∧ t₁ - b < (k : ℝ) + 1 := by
          have hk := (Finset.mem_filter.1 hbF).2
          have habs : |t₁ - b| = t₁ - b := abs_of_pos (by linarith [(Finset.mem_filter.1 hb).2])
          rw [← habs]; exact ⟨by rw [← hk]; exact Nat.floor_le (abs_nonneg _), by rw [← hk]; exact Nat.lt_floor_add_one _⟩
        have : |a - b| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      have hR1 : FR.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        by_contra hne
        have haF := (Finset.mem_filter.1 ha).1; have hbF := (Finset.mem_filter.1 hb).1
        have haτ : a ∈ τ := (Finset.mem_filter.1 (Finset.mem_filter.1 haF).1).1
        have hbτ : b ∈ τ := (Finset.mem_filter.1 (Finset.mem_filter.1 hbF).1).1
        have hsp_ab := hsp a haτ b hbτ hne
        have hka : (k : ℝ) ≤ a - t₁ ∧ a - t₁ < (k : ℝ) + 1 := by
          have hk := (Finset.mem_filter.1 haF).2
          have habs : |t₁ - a| = a - t₁ := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [(Finset.mem_filter.1 ha).2])
          rw [← habs]; exact ⟨by rw [← hk]; exact Nat.floor_le (abs_nonneg _), by rw [← hk]; exact Nat.lt_floor_add_one _⟩
        have hkb : (k : ℝ) ≤ b - t₁ ∧ b - t₁ < (k : ℝ) + 1 := by
          have hk := (Finset.mem_filter.1 hbF).2
          have habs : |t₁ - b| = b - t₁ := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [(Finset.mem_filter.1 hb).2])
          rw [← habs]; exact ⟨by rw [← hk]; exact Nat.floor_le (abs_nonneg _), by rw [← hk]; exact Nat.lt_floor_add_one _⟩
        have : |a - b| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le FL FR).trans (by omega))
    have hsum_k : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
      have htel : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
          have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            push_cast
            have h1 : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by field_simp; ring
            rw [h1]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
      have hK1 : 1 ≤ K := by
        obtain ⟨t, ht⟩ := hne
        exact le_trans (Finset.mem_Icc.1 (hmaps t ht)).1 (Finset.mem_Icc.1 (hmaps t ht)).2
      linarith [htel K hK1, show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ k ∈ Finset.Icc 1 K, ∑ t ∈ τ'.filter (fun t => ⌊|t₁ - t|⌋₊ = k), (1 : ℝ) / (t₁ - t) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 K, ∑ _t ∈ τ'.filter (fun t => ⌊|t₁ - t|⌋₊ = k), (1 : ℝ) / (k : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun t ht => ?_
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
          have hle : (k : ℝ) ≤ |t₁ - t| := by rw [← (Finset.mem_filter.1 ht).2]; exact Nat.floor_le (abs_nonneg _)
          rw [← sq_abs (t₁ - t)]
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hk0.le hle 2)
      _ = ∑ k ∈ Finset.Icc 1 K, ((τ'.filter (fun t => ⌊|t₁ - t|⌋₊ = k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 K, 2 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card k hk) (by positivity)
      _ = 2 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]; norm_num

/-- Tent weight identity: `∑_{k, j < H} f(N₁ + k + j) = ∑_{m ∈ [N₁, N₁ + 2H - 2]} w(m) * f(m)` with `w(m) ≥ H / 2` on `[M, 2M]`. -/
lemma tent_weight_nonneg_ge (N₁ H : ℕ) (M : ℝ) (hM : 10 ≤ M)
    (hN1 : N₁ = ⌊M / 2⌋₊) (hH : H = ⌈M⌉₊)
    (m : ℕ) (hm : m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊) :
    (H : ℝ) / 4 ≤ ((Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m)).card := by
  have hm1 : M ≤ (m : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1
  have hm2 : (m : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hm).2
  have hN1_lo : M / 2 - 1 < (N₁ : ℝ) := by rw [hN1]; linarith [Nat.lt_floor_add_one (M / 2)]
  have hN1_hi : (N₁ : ℝ) ≤ M / 2 := by rw [hN1]; exact Nat.floor_le (by linarith)
  have hH_lo : M ≤ (H : ℝ) := by rw [hH]; exact Nat.le_ceil M
  have hH_hi : (H : ℝ) < M + 1 := by rw [hH]; exact Nat.ceil_lt_add_one (by linarith)
  -- For d = m - N₁, we have M / 2 ≤ d ≤ 3 M / 2 + 1; the fiber {(k, d - k)} has size min(d + 1, 2 H - 1 - d) ≥ H / 2!
  have hmN1 : N₁ ≤ m := by
    have : (N₁ : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  set d := m - N₁
  have hd_cast : (d : ℝ) = (m : ℝ) - (N₁ : ℝ) := Nat.cast_sub hmN1
  set k_lo := if d < H then 0 else d - (H - 1)
  set k_hi := min d (H - 1)
  have hsub : (Finset.Icc k_lo k_hi).image (fun k => (k, d - k)) ⊆
      (Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m) := by
    intro kj hkj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hkj
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hH1 : 1 ≤ H := by
      have : (1 : ℝ) ≤ (H : ℝ) := by linarith
      exact_mod_cast this
    have hk_lt : k < H := by have := le_trans hk.2 (min_le_right d (H - 1)); omega
    have hdk_lt : d - k < H := by
      by_cases h : d < H
      · omega
      · simp only [k_lo, if_neg h] at hk; omega
    have hk_le_d : k ≤ d := le_trans hk.2 (min_le_left d (H - 1))
    exact ⟨⟨hk_lt, hdk_lt⟩, by omega⟩
  have hinj : Set.InjOn (fun k => (k, d - k)) (Finset.Icc k_lo k_hi) := fun a _ b _ h => (Prod.mk.inj h).1
  have hcard1 : (Finset.Icc k_lo k_hi).card ≤ ((Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m)).card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  have hcard2 : (H : ℝ) / 4 ≤ ((Finset.Icc k_lo k_hi).card : ℝ) := by
    rw [Nat.card_Icc]
    by_cases h : d < H
    · have hklo : k_lo = 0 := if_pos h
      have hkhi : k_hi = d := min_eq_left (by omega)
      rw [hklo, hkhi, Nat.sub_zero]; push_cast; linarith
    · have hklo : k_lo = d - (H - 1) := if_neg h
      have hkhi : k_hi = H - 1 := min_eq_right (by omega)
      rw [hklo, hkhi]
      have hH1 : 1 ≤ H := by
        have : (1 : ℝ) ≤ (H : ℝ) := by linarith
        exact_mod_cast this
      have hd_le : d ≤ 2 * (H - 1) := by
        have : (d : ℝ) ≤ 2 * ((H : ℝ) - 1) := by linarith
        have hcast : ((2 * (H - 1) : ℕ) : ℝ) = 2 * ((H : ℝ) - 1) := by
          have : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by rw [Nat.cast_sub hH1]; simp
          push_cast; linarith
        exact_mod_cast (hcast ▸ this)
      have hsub_eq : H - 1 + 1 - (d - (H - 1)) = 2 * H - 1 - d := by omega
      rw [hsub_eq]
      have hcast : ((2 * H - 1 - d : ℕ) : ℝ) = 2 * (H : ℝ) - 1 - (d : ℝ) := by
        have hle : d ≤ 2 * H - 1 := by omega
        have h1 : ((2 * H - 1 - d : ℕ) : ℝ) = ((2 * H - 1 : ℕ) : ℝ) - (d : ℝ) := Nat.cast_sub hle
        have h2 : ((2 * H - 1 : ℕ) : ℝ) = 2 * (H : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * H)]; push_cast; ring
        rw [h1, h2]
      rw [hcast]; linarith
  exact le_trans hcard2 (by exact_mod_cast hcard1)

set_option maxHeartbeats 1200000 in
theorem hm_proof :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  refine ⟨100000, Real.exp (Real.exp 1000), by norm_num, fun X T M hX hT1 hTle hM_lo hM_hi b τ hτ_T hτ_sp hτ_card => ?_⟩
  set L := Real.log X with hLdef
  set LL := Real.log L with hLLdef
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL_ge : Real.exp 1000 ≤ L := by
    rw [hLdef, ← Real.log_exp (Real.exp 1000)]; exact Real.log_le_log (Real.exp_pos _) hX
  have hLL_ge : (1000 : ℝ) ≤ LL := by
    rw [hLLdef, ← Real.log_exp 1000]; exact Real.log_le_log (Real.exp_pos _) hL_ge
  have hL0 : 0 < L := by linarith [Real.add_one_le_exp (1000 : ℝ)]
  have hLL0 : 0 < LL := by linarith
  have hX_ge_e1000 : Real.exp 1000 ≤ X := le_trans hL_ge (by linarith [Real.log_le_sub_one_of_pos hX0])
  -- Show X^(99/100) ≤ M
  have hM_ge_pow : X ^ (99 / 100 : ℝ) ≤ M := by
    have h1 : X ^ (99 / 100 : ℝ) ≤ X / Real.exp (L / LL) := by
      rw [le_div_iff₀ (Real.exp_pos _), Real.rpow_def_of_pos hX0, ← Real.exp_add]
      conv_rhs => rw [← Real.exp_log hX0]
      apply Real.exp_le_exp.2
      have : L / LL ≤ (1 / 100 : ℝ) * L := by rw [div_le_iff₀ hLL0]; nlinarith
      linarith
    exact le_trans h1 hM_lo
  have hM10 : 10 ≤ M := by
    have h1 : (10 : ℝ) ≤ X ^ (99 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hX0]
      have : (10 : ℝ) ≤ L * (99 / 100 : ℝ) := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      linarith [Real.add_one_le_exp (L * (99 / 100 : ℝ))]
    linarith
  have hM0 : 0 < M := by linarith
  set S : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, b m * (m : ℂ) ^ (-(1 + Complex.I * t))
  set E : ℝ := ∑ t ∈ τ, ‖S t‖ ^ 2
  set B2 : ℝ := ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖b m‖ ^ 2
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hE0 : E = 0
  · rw [hE0]; positivity
  have hE_pos : 0 < E := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hE0)
  -- Duality with tent kernel K(u) = (1 / H) ∑_{k, j < H} (N₁ + k + j)^{-iu}!
  set N₁ : ℕ := ⌊M / 2⌋₊
  set H : ℕ := ⌈M⌉₊
  have hN1_lo : M / 3 ≤ (N₁ : ℝ) := by
    have := Nat.lt_floor_add_one (M / 2); linarith
  have hN1_hi : (N₁ : ℝ) ≤ M := by
    have := Nat.floor_le (by linarith : 0 ≤ M / 2); linarith
  have hH_lo : M ≤ (H : ℝ) := Nat.le_ceil M
  have hH_hi : (H : ℝ) ≤ 2 * M := by have := Nat.ceil_lt_add_one hM0.le; linarith
  have hH0 : (0 : ℝ) < H := by linarith
  set c : ℝ → ℂ := fun t => star (S t)
  set K : ℝ → ℂ := fun u => ((1 : ℂ) / (H : ℂ)) *
    ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * u)
  -- Step 1: E^2 ≤ (4 / M) * ∑_{t₁ ∈ τ} ∑_{t₂ ∈ τ} ‖c t₁‖ * ‖c t₂‖ * ‖K(t₁ - t₂)‖
  have hduality : E ^ 2 ≤ (4 * B2 / M ^ 2) * ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ * ‖c t₂‖ * ‖K (t₁ - t₂)‖ := by
    have hE_eq : (E : ℂ) = ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊,
        (b m / (m : ℂ)) * ∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t) := by
      have h1 : (E : ℂ) = ∑ t ∈ τ, c t * S t := by
        simp only [E, c, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]; rfl
      rw [h1]
      simp_rw [S, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      have hm0 : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 hM0) (Finset.mem_Icc.1 hm).1
      have hpow : (m : ℂ) ^ (-(1 + Complex.I * t)) = (m : ℂ)⁻¹ * (m : ℂ) ^ (-Complex.I * t) := by
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
        rw [show -(1 + Complex.I * t) = (-1 : ℂ) + (-Complex.I * t) by ring,
          Complex.cpow_add _ _ hmC, Complex.cpow_neg_one]
      rw [hpow, div_eq_mul_inv]; ring
    have hCS : E ^ 2 ≤ (∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖b m / (m : ℂ)‖ ^ 2) *
        (∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2) := by
      have hE_norm : E = ‖(E : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE_pos]
      rw [hE_norm, hE_eq]
      calc ‖∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, (b m / (m : ℂ)) * ∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2
          ≤ (∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖b m / (m : ℂ)‖ * ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by rw [norm_mul])
        _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hb_sum : ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖b m / (m : ℂ)‖ ^ 2 ≤ B2 / M ^ 2 := by
      simp only [B2, Finset.sum_div]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [norm_div, Complex.norm_natCast, div_pow]
      have hmM : M ≤ (m : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hM0.le hmM 2)
    -- Bound ∑_{m ∈ [M, 2M]} ‖∑_t c_t m^{-it}‖^2 ≤ 2 * (1/H) ∑_{k, j < H} ‖∑_t c_t (N₁+k+j)^{-it}‖^2
    have htent_le : ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 ≤
        4 * ((1 / (H : ℝ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
          ‖∑ t ∈ τ, c t * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2) := by
      have h1 : ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 ≤
          (4 / (H : ℝ)) * ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊,
            (((Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m)).card : ℝ) *
              ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hw := tent_weight_nonneg_ge N₁ H M hM10 rfl rfl m hm
        have hfac : (1 : ℝ) ≤ (4 / (H : ℝ)) * (((Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m)).card : ℝ) := by
          rw [div_mul_eq_mul_div, one_le_div hH0]; linarith
        calc ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2
            = 1 * ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 := (one_mul _).symm
          _ ≤ ((4 / (H : ℝ)) * (((Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m)).card : ℝ)) *
                ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 := by gcongr
          _ = _ := by ring
      have h2 : ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊,
            (((Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m)).card : ℝ) *
              ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 ≤
          ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
            ‖∑ t ∈ τ, c t * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2 := by
        have hfib_sum : ∀ m, (((Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m)).card : ℝ) *
              ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 =
            ∑ kj ∈ (Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m),
              ‖∑ t ∈ τ, c t * (((N₁ + kj.1 + kj.2 : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2 := by
          intro m
          symm
          calc ∑ kj ∈ (Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m),
                ‖∑ t ∈ τ, c t * (((N₁ + kj.1 + kj.2 : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2
              = ∑ _kj ∈ (Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m),
                ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 :=
                Finset.sum_congr rfl fun kj hkj => by rw [(Finset.mem_filter.1 hkj).2]; simp
            _ = (((Finset.range H ×ˢ Finset.range H).filter (fun kj => N₁ + kj.1 + kj.2 = m)).card : ℝ) *
                ‖∑ t ∈ τ, c t * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 := by simp
        simp_rw [hfib_sum]
        rw [← Finset.sum_biUnion (fun m₁ _ m₂ _ hne => by
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]; intro kj _ h1 h2; exact hne (h1.symm.trans h2))]
        rw [← Finset.sum_product']
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun kj hkj => ?_) (fun _ _ _ => sq_nonneg _)
        obtain ⟨m, _, hkj'⟩ := Finset.mem_biUnion.1 hkj
        exact (Finset.mem_filter.1 hkj').1
      calc _ ≤ (4 / (H : ℝ)) * _ := h1
        _ ≤ (4 / (H : ℝ)) * _ := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    -- Expand the double sum via K(t₁ - t₂)!
    have hexpand : ((1 / (H : ℝ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
          ‖∑ t ∈ τ, c t * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2) ≤
        ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ * ‖c t₂‖ * ‖K (t₁ - t₂)‖ := by
      have hC : (((1 / (H : ℝ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
            ‖∑ t ∈ τ, c t * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2 : ℝ) : ℂ) =
          ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, c t₁ * star (c t₂) * K (t₁ - t₂) := by
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum]
        have hsq : ∀ (n : ℕ), 0 < n →
            ((‖∑ t ∈ τ, c t * ((n : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2 : ℝ) : ℂ) =
            ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, c t₁ * star (c t₂) * ((n : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) := by
          intro n hn
          rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          have hconj : starRingEnd ℂ (((n : ℝ) : ℂ) ^ (-Complex.I * t₂)) = ((n : ℝ) : ℂ) ^ (Complex.I * t₂) := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),
              ← Complex.ofReal_log hn0.le, ← Complex.exp_conj]
            congr 1; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
          have hmul : ((n : ℝ) : ℂ) ^ (-Complex.I * t₁) * ((n : ℝ) : ℂ) ^ (Complex.I * t₂) =
              ((n : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) := by
            rw [← Complex.cpow_add _ _ (by exact_mod_cast hn0.ne')]; congr 1; push_cast; ring
          rw [map_mul, hconj]
          change c t₁ * ((n : ℝ) : ℂ) ^ (-Complex.I * t₁) * (star (c t₂) * ((n : ℝ) : ℂ) ^ (Complex.I * t₂)) = _
          calc c t₁ * ((n : ℝ) : ℂ) ^ (-Complex.I * t₁) * (star (c t₂) * ((n : ℝ) : ℂ) ^ (Complex.I * t₂))
              = c t₁ * star (c t₂) * (((n : ℝ) : ℂ) ^ (-Complex.I * t₁) * ((n : ℝ) : ℂ) ^ (Complex.I * t₂)) := by ring
            _ = c t₁ * star (c t₂) * ((n : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) := by rw [hmul]
        have hN1_pos : 0 < N₁ := by
          have : (0 : ℝ) < (N₁ : ℝ) := by linarith
          exact_mod_cast this
        have hrew : ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
              ((‖∑ t ∈ τ, c t * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2 : ℝ) : ℂ) =
            ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, ∑ t₁ ∈ τ, ∑ t₂ ∈ τ,
              c t₁ * star (c t₂) * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => hsq (N₁ + k + j) (by omega)
        rw [hrew]
        -- Swap sums!
        calc ((1 : ℂ) / (H : ℂ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, ∑ t₁ ∈ τ, ∑ t₂ ∈ τ,
              c t₁ * star (c t₂) * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂))
            = ((1 : ℂ) / (H : ℂ)) * ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
              c t₁ * star (c t₂) * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) := by
              congr 1
              calc ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, ∑ t₁ ∈ τ, ∑ t₂ ∈ τ,
                    c t₁ * star (c t₂) * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂))
                  = ∑ k ∈ Finset.range H, ∑ t₁ ∈ τ, ∑ j ∈ Finset.range H, ∑ t₂ ∈ τ,
                    c t₁ * star (c t₂) * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) :=
                    Finset.sum_congr rfl fun k _ => Finset.sum_comm
                _ = ∑ t₁ ∈ τ, ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, ∑ t₂ ∈ τ,
                    c t₁ * star (c t₂) * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) :=
                    Finset.sum_comm
                _ = ∑ t₁ ∈ τ, ∑ k ∈ Finset.range H, ∑ t₂ ∈ τ, ∑ j ∈ Finset.range H,
                    c t₁ * star (c t₂) * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) :=
                    Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
                _ = ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
                    c t₁ * star (c t₂) * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * (t₁ - t₂)) :=
                    Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
          _ = ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, c t₁ * star (c t₂) * K (t₁ - t₂) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₁ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ => ?_
              simp only [K, Complex.ofReal_sub, ← Finset.mul_sum]; ring
      have hnn : 0 ≤ (1 / (H : ℝ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
          ‖∑ t ∈ τ, c t * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2 := by positivity
      rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hC]
      calc ‖∑ t₁ ∈ τ, ∑ t₂ ∈ τ, c t₁ * star (c t₂) * K (t₁ - t₂)‖
          ≤ ∑ t₁ ∈ τ, ‖∑ t₂ ∈ τ, c t₁ * star (c t₂) * K (t₁ - t₂)‖ := norm_sum_le _ _
        _ ≤ ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁ * star (c t₂) * K (t₁ - t₂)‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ = ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ * ‖c t₂‖ * ‖K (t₁ - t₂)‖ := by
            refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => by simp [norm_mul]
    calc E ^ 2 ≤ (B2 / M ^ 2) * (4 * ((1 / (H : ℝ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
            ‖∑ t ∈ τ, c t * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2)) :=
          hCS.trans (mul_le_mul hb_sum htent_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = (4 * B2 / M ^ 2) * ((1 / (H : ℝ)) * ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H,
            ‖∑ t ∈ τ, c t * (((N₁ + k + j : ℕ) : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2) := by ring
      _ ≤ (4 * B2 / M ^ 2) * ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ * ‖c t₂‖ * ‖K (t₁ - t₂)‖ :=
          mul_le_mul_of_nonneg_left hexpand (by positivity)
  -- Step 2: Row sum bound: ∀ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖K(t₁ - t₂)‖ ≤ 25000 * M
  have hrow : ∀ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖K (t₁ - t₂)‖ ≤ 25000 * M := by
    intro t₁ ht₁
    have hK0 : ‖K 0‖ ≤ 2 * M := by
      simp only [K, Complex.ofReal_zero, mul_zero, Complex.cpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast hH0.ne'
      rw [show ((1 : ℂ) / (H : ℂ)) * ((H : ℂ) * (H : ℂ)) = (H : ℂ) by field_simp]
      rw [Complex.norm_natCast]; exact hH_hi
    have hK_off : ∀ t₂ ∈ τ.filter (fun t => t ≠ t₁),
        ‖K (t₁ - t₂)‖ ≤ 400 * M / (t₁ - t₂) ^ 2 + 10000 * X ^ (3 / 5 : ℝ) := by
      intro t₂ ht₂
      have ht2_mem : t₂ ∈ τ := (Finset.mem_filter.1 ht₂).1
      have hne : t₁ ≠ t₂ := Ne.symm (Finset.mem_filter.1 ht₂).2
      have hu1 : 1 ≤ |t₁ - t₂| := hτ_sp t₁ ht₁ t₂ ht2_mem hne
      have huT : |t₁ - t₂| ≤ X := by
        have h1 := abs_le.1 (hτ_T t₁ ht₁); have h2 := abs_le.1 (hτ_T t₂ ht2_mem)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rcases le_or_gt |t₁ - t₂| (M ^ (4 / 5 : ℝ)) with hsm | hlg
      · have huM : |t₁ - t₂| ≤ M := by
          refine le_trans hsm ?_
          calc M ^ (4 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = M := Real.rpow_one _
        have h := tent_kernel_small_u N₁ H M hM10 hN1_lo hN1_hi hH_lo hH_hi (t₁ - t₂) hu1 huM
        refine h.trans ?_
        have hu2M : (t₁ - t₂) ^ 2 / M ≤ X ^ (3 / 5 : ℝ) := by
          rw [← sq_abs (t₁ - t₂)]
          have h1 : |t₁ - t₂| ^ 2 ≤ M ^ (8 / 5 : ℝ) := by
            calc |t₁ - t₂| ^ 2 ≤ (M ^ (4 / 5 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsm 2
              _ = M ^ (8 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
          have h2 : M ^ (8 / 5 : ℝ) / M = M ^ (3 / 5 : ℝ) := by
            rw [div_eq_iff hM0.ne', ← Real.rpow_add_one hM0.ne']; congr 1; norm_num
          have h3 : M ^ (3 / 5 : ℝ) ≤ X ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hM0.le hM_hi (by norm_num)
          calc |t₁ - t₂| ^ 2 / M ≤ M ^ (8 / 5 : ℝ) / M := by gcongr
            _ = M ^ (3 / 5 : ℝ) := h2
            _ ≤ X ^ (3 / 5 : ℝ) := h3
        have hnn : 0 ≤ X ^ (3 / 5 : ℝ) := by positivity
        linarith [show 400 * (M / (t₁ - t₂) ^ 2 + (t₁ - t₂) ^ 2 / M) = 400 * M / (t₁ - t₂) ^ 2 + 400 * ((t₁ - t₂) ^ 2 / M) by ring]
      · have huM2 : |t₁ - t₂| ≤ M ^ 2 := by
          have h1 : X ≤ M ^ 2 := by
            have h2 : X = (X ^ (1 / 2 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
            rw [h2]; refine pow_le_pow_left₀ (by positivity) (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hM_ge_pow) 2
          linarith
        have h := tent_kernel_large_u N₁ H M hM10 hN1_lo hN1_hi hH_lo hH_hi (t₁ - t₂) hu1 huM2
        refine h.trans ?_
        have hsq1 : Real.sqrt |t₁ - t₂| ≤ X ^ (3 / 5 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          calc |t₁ - t₂| ^ (1 / 2 : ℝ) ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) huT (by norm_num)
            _ ≤ X ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hsq2 : M / Real.sqrt |t₁ - t₂| ≤ X ^ (3 / 5 : ℝ) := by
          have h1 : M ^ (2 / 5 : ℝ) ≤ Real.sqrt |t₁ - t₂| := by
            rw [Real.sqrt_eq_rpow]
            calc M ^ (2 / 5 : ℝ) = (M ^ (4 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hM0.le]; norm_num
              _ ≤ |t₁ - t₂| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hlg.le (by norm_num)
          have h2 : M / M ^ (2 / 5 : ℝ) = M ^ (3 / 5 : ℝ) := by
            rw [div_eq_iff (by positivity), ← Real.rpow_add hM0, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
          calc M / Real.sqrt |t₁ - t₂| ≤ M / M ^ (2 / 5 : ℝ) := div_le_div_of_nonneg_left hM0.le (by positivity) h1
            _ = M ^ (3 / 5 : ℝ) := h2
            _ ≤ X ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hM0.le hM_hi (by norm_num)
        have hnn : 0 ≤ 400 * M / (t₁ - t₂) ^ 2 := by positivity
        linarith
    have hsplit : ∑ t₂ ∈ τ, ‖K (t₁ - t₂)‖ = ‖K 0‖ + ∑ t₂ ∈ τ.filter (fun t => t ≠ t₁), ‖K (t₁ - t₂)‖ := by
      have h1 := (Finset.add_sum_erase τ (fun t₂ => ‖K (t₁ - t₂)‖) ht₁).symm
      rw [sub_self] at h1
      have h2 : τ.erase t₁ = τ.filter (fun t => t ≠ t₁) := by ext t; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [h1, h2]
    rw [hsplit]
    have hoff_sum : ∑ t₂ ∈ τ.filter (fun t => t ≠ t₁), ‖K (t₁ - t₂)‖ ≤ 1600 * M + 10000 * M := by
      calc ∑ t₂ ∈ τ.filter (fun t => t ≠ t₁), ‖K (t₁ - t₂)‖
          ≤ ∑ t₂ ∈ τ.filter (fun t => t ≠ t₁), (400 * M / (t₁ - t₂) ^ 2 + 10000 * X ^ (3 / 5 : ℝ)) :=
            Finset.sum_le_sum hK_off
        _ = 400 * M * (∑ t₂ ∈ τ.filter (fun t => t ≠ t₁), (1 : ℝ) / (t₁ - t₂) ^ 2) +
              ((τ.filter (fun t => t ≠ t₁)).card : ℝ) * (10000 * X ^ (3 / 5 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun t₂ _ => by ring
        _ ≤ 400 * M * 4 + X ^ (9 / 25 : ℝ) * (10000 * X ^ (3 / 5 : ℝ)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (sum_inv_sq_spaced τ t₁ ht₁ hτ_sp) (by positivity)) ?_
            have hc : ((τ.filter (fun t => t ≠ t₁)).card : ℝ) ≤ X ^ (9 / 25 : ℝ) :=
              le_trans (by exact_mod_cast Finset.card_filter_le _ _) hτ_card
            gcongr
        _ = 1600 * M + 10000 * X ^ (24 / 25 : ℝ) := by
            have : X ^ (9 / 25 : ℝ) * X ^ (3 / 5 : ℝ) = X ^ (24 / 25 : ℝ) := by
              rw [← Real.rpow_add hX0]; congr 1; norm_num
            linarith [show X ^ (9 / 25 : ℝ) * (10000 * X ^ (3 / 5 : ℝ)) = 10000 * (X ^ (9 / 25 : ℝ) * X ^ (3 / 5 : ℝ)) by ring]
        _ ≤ 1600 * M + 10000 * M := by
            have : X ^ (24 / 25 : ℝ) ≤ M :=
              le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hM_ge_pow
            gcongr
    linarith
  -- Step 3: Symmetrize ‖c t₁‖ * ‖c t₂‖ ≤ (‖c t₁‖^2 + ‖c t₂‖^2) / 2 and divide by E!
  have hK_symm : ∀ u : ℝ, ‖K (-u)‖ = ‖K u‖ := by
    intro u
    rw [← Complex.norm_conj]
    congr 1
    simp only [K, map_mul, map_div₀, map_one, map_natCast, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have hN1_pos : 0 < N₁ := by
      have : (0 : ℝ) < (N₁ : ℝ) := by linarith
      exact_mod_cast this
    have hn0 : (0 : ℝ) < (N₁ + k + j : ℕ) := by exact_mod_cast (by omega : 0 < N₁ + k + j)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),
      ← Complex.ofReal_log hn0.le, ← Complex.exp_conj]
    congr 1; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
  have hsym : ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ * ‖c t₂‖ * ‖K (t₁ - t₂)‖ ≤ 25000 * M * E := by
    have h1 : ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ * ‖c t₂‖ * ‖K (t₁ - t₂)‖ ≤
        ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ((‖c t₁‖ ^ 2 + ‖c t₂‖ ^ 2) / 2) * ‖K (t₁ - t₂)‖ := by
      refine Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => ?_
      have : ‖c t₁‖ * ‖c t₂‖ ≤ (‖c t₁‖ ^ 2 + ‖c t₂‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖c t₁‖ - ‖c t₂‖)]
      gcongr
    have h2 : ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ((‖c t₁‖ ^ 2 + ‖c t₂‖ ^ 2) / 2) * ‖K (t₁ - t₂)‖ =
        ∑ t₁ ∈ τ, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ τ, ‖K (t₁ - t₂)‖ := by
      have hsplit : ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ((‖c t₁‖ ^ 2 + ‖c t₂‖ ^ 2) / 2) * ‖K (t₁ - t₂)‖ =
          (1 / 2) * (∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ ^ 2 * ‖K (t₁ - t₂)‖) +
          (1 / 2) * (∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₂‖ ^ 2 * ‖K (t₁ - t₂)‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t₂ _ => by ring
      have hswap : ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₂‖ ^ 2 * ‖K (t₁ - t₂)‖ =
          ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ ^ 2 * ‖K (t₁ - t₂)‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
        rw [show t₂ - t₁ = -(t₁ - t₂) by ring, hK_symm]
      rw [hsplit, hswap]
      have hfac : ∀ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ ^ 2 * ‖K (t₁ - t₂)‖ = ‖c t₁‖ ^ 2 * ∑ t₂ ∈ τ, ‖K (t₁ - t₂)‖ :=
        fun t₁ _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hfac]; ring
    rw [h2] at h1
    calc ∑ t₁ ∈ τ, ∑ t₂ ∈ τ, ‖c t₁‖ * ‖c t₂‖ * ‖K (t₁ - t₂)‖
        ≤ ∑ t₁ ∈ τ, ‖c t₁‖ ^ 2 * (25000 * M) :=
          h1.trans (Finset.sum_le_sum fun t₁ ht₁ => mul_le_mul_of_nonneg_left (hrow t₁ ht₁) (sq_nonneg _))
      _ = 25000 * M * ∑ t₁ ∈ τ, ‖c t₁‖ ^ 2 := by rw [← Finset.sum_mul]; ring
      _ = 25000 * M * E := by congr 1; refine Finset.sum_congr rfl fun t _ => by simp [c]
  have hE2 : E ^ 2 ≤ 100000 * ((1 / M) * B2) * E := by
    calc E ^ 2 ≤ (4 * B2 / M ^ 2) * (25000 * M * E) := hduality.trans (mul_le_mul_of_nonneg_left hsym (by positivity))
      _ = 100000 * ((1 / M) * B2) * E := by field_simp; ring
  nlinarith

end ElemHM

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  ElemHM.hm_proof
