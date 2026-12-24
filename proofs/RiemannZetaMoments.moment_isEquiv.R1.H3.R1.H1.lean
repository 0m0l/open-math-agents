import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1
import Mathlib

/-!
# A lower bound for integral moments on the critical line

For the classical result see Radziwiłł and Soundararajan, arXiv:1202.1351,
Theorem 1. Here we give a direct argument for positive integral k.
The reduction and formulation of this step are due to @zainhash.

Test ζ^k against short logarithmic frequencies. A rectangular contour with
weight (1 - exp(4π(s - 1/2)/T))^k kills horizontal growth, and the vertical
integral at 2 extracts each ordered divisor coefficient with uniform error.
An elementary comparison at even and odd prime exponents transfers the
k²-fold harmonic sum to the required squared coefficients.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5edf07a5932fdf3ea21795c4e626a1bfbe514d6/proofs/oeis-a335263.R1.H2.lean#L16-L550 (via LTS Wiki)
-- Source (Euler–Maclaurin section, reused verbatim except `norm_riemannZeta_le_two`, `norm_riemannZeta_le_sq`,
-- `norm_riemannZeta_le_of_re_ge`): https://github.com/lefttosolve2/open-math-agents/blob/56085b25e5636d1e261abfb5b10a3f6bf842b463/proofs/wp-lindelof-hypothesis-that-for-all-varepsilon-0-zeta-1-2-it-o-t-varepsilon.R1.H2.lean
namespace ZetaPolyGrowth

open Real Complex Set MeasureTheory Filter
open scoped Topology

/-- The Euler–Maclaurin remainder integral `∫_{1}^{∞} (1 - {x}) x^{-(s+1)} dx`. -/
private noncomputable def emIntegral (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

/-- The Euler–Maclaurin analytic continuation `1 / (s - 1) + s * emIntegral s`. -/
private noncomputable def emZeta (s : ℂ) : ℂ :=
  1 / (s - 1) + s * emIntegral s

private lemma measurable_fract_real : Measurable (Int.fract : ℝ → ℝ) := by
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (Int.cast_mono.comp Int.floor_mono).measurable
  exact measurable_id.sub hfl

private lemma measurable_emIntegrand (s : ℂ) :
    Measurable (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
  have h1 : Measurable (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract_real)
  have h2 : Measurable (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) := by fun_prop
  exact h1.mul h2

/-- Integrability of `x ↦ (1 - {x}) * x^{-(s+1)}` on `Ioi 1` for `0 < s.re`. -/
private lemma integrableOn_emIntegrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Ioi (1 : ℝ)) volume := by
  have hdom : IntegrableOn (fun x : ℝ => x ^ (-(s.re + 1))) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)
  refine hdom.mono' (measurable_emIntegrand s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  rw [abs_of_nonneg (by linarith)]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  nlinarith [Real.rpow_pos_of_pos hx0 (-(s.re + 1))]

/-- Step identity on `[n, n + 1]` for `n ≥ 1`:
`(n : ℂ) ^ (-s) = ∫ x in n..(n+1), x^(-s) + s * ∫ x in n..(n+1), (1 - fract x) * x^(-(s+1))`. -/
private lemma euler_maclaurin_step (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) : ℂ) ^ (-s) =
      (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) +
      s * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  let g : ℝ → ℂ := fun x => ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s)
  let g' : ℝ → ℂ := fun x =>
    -(x : ℂ) ^ (-s) - s * (((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
  have hderiv : ∀ x ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 : HasDerivAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) (-1) x := by
      have hr : HasDerivAt (fun t : ℝ => ((n + 1 : ℕ) : ℝ) - t) (0 - 1) x :=
        (hasDerivAt_const x ((n + 1 : ℕ) : ℝ)).sub (hasDerivAt_id x)
      exact (hr.ofReal_comp).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := -s)).comp_ofReal
      exact hc.congr_deriv (by simp only [id_eq]; ring)
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    dsimp only [g']
    have hexp : -s - 1 = -(s + 1) := by ring
    rw [hexp]
    ring
  have hcont_g' : IntervalIntegrable g' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have hc1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s)) x :=
      Complex.continuousAt_ofReal_cpow_const x (-s) (Or.inr hx_pos.ne')
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr hx_pos.ne')
    have hc3 : ContinuousAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) x := by fun_prop
    exact (hc1.neg.sub (continuousAt_const.mul (hc3.mul hc2))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g'
  have hg_hi : g ((n + 1 : ℕ) : ℝ) = 0 := by simp [g]
  have hg_lo : g (n : ℝ) = ((n : ℝ) : ℂ) ^ (-s) := by
    simp [g, Nat.cast_add, Nat.cast_one]
  rw [hg_hi, hg_lo, zero_sub] at hftc
  have hcont1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x (-s)
      (Or.inr (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
  have hcont2 : IntervalIntegrable
      (fun x : ℝ => ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1))
        (Or.inr (lt_of_lt_of_le hn_pos hx.1).ne')
    have hc3 : ContinuousAt (fun t : ℝ => ((((n + 1 : ℕ) : ℝ) - t : ℝ) : ℂ)) x := by fun_prop
    exact (hc3.mul hc2).continuousWithinAt
  have hcont1_neg : IntervalIntegrable (fun x : ℝ => -(x : ℂ) ^ (-s)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    hcont1.neg
  have hsplit : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), g' x =
      -(∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) -
      s * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    dsimp only [g']
    rw [intervalIntegral.integral_sub hcont1_neg (hcont2.const_mul s),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hfract : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hfl : ⌊x⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hx.1.le, by push_cast at hx ⊢; linarith [hx.2]⟩
    have hfr : Int.fract x = x - (n : ℝ) := by
      rw [Int.fract, hfl]; norm_cast
    rw [hfr]
    congr 2; push_cast; ring
  rw [hsplit, hfract] at hftc
  linear_combination hftc

/-- For `1 < s.re`, `riemannZeta s = emZeta s`. -/
private lemma riemannZeta_eq_emZeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = emZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have h1s_ne : 1 - s ≠ 0 := by intro h0; apply hs1; linear_combination -h0
  have hsum_step : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s) =
        (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simpa using euler_maclaurin_step s 1 le_rfl
      · rw [Finset.sum_range_succ, ih hNpos]
        have hstep := euler_maclaurin_step s (N + 1) (by omega)
        have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        have h2 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + 1)
        have hint_p1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le h1]
          intro x hx
          exact (Complex.continuousAt_ofReal_cpow_const x (-s)
            (Or.inr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1).ne')).continuousWithinAt
        have hint_p2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le h2]
          intro x hx
          exact (Complex.continuousAt_ofReal_cpow_const x (-s)
            (Or.inr (lt_of_lt_of_le (by linarith : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)) hx.1).ne')).continuousWithinAt
        have hint_em1 : IntervalIntegrable
            (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
            volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr
            ((integrableOn_emIntegrand hs0).mono_set Ioc_subset_Ioi_self)
        have hint_em2 : IntervalIntegrable
            (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
            volume ((N + 1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
            ((integrableOn_emIntegrand hs0).mono_set (fun x hx => lt_of_le_of_lt h1 hx.1))
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hint_p1 hint_p2
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals hint_em1 hint_em2
        rw [show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by norm_cast, hstep]
        linear_combination hadd1 + s * hadd2
  have hpow_int : ∀ N : ℕ, 1 ≤ N →
      (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) =
        (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) := by
    intro N _
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hderiv : ∀ x ∈ uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      intro x hx
      rw [Set.uIcc_of_le h1] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
      have hc := (((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := 1 - s)).comp_ofReal).div_const (1 - s)
      refine hc.congr_deriv ?_
      have hexp : 1 - s - 1 = -s := by ring
      rw [hexp, mul_one, mul_div_cancel_left₀ _ h1s_ne]
      rfl
    have hcont : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (1 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le h1]
      intro x hx
      exact (Complex.continuousAt_ofReal_cpow_const x (-s)
        (Or.inr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp [hs1, h1s_ne]
    ring
  have hlhs : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum : Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ s) := by
      have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)
      refine Summable.of_norm ?_
      refine h1.congr fun k => ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hk, one_div]
      norm_cast
    refine hsum.hasSum.tendsto_sum_nat.congr fun N => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, Nat.cast_one, Complex.cpow_neg, one_div]
  have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hrhs1 : Tendsto (fun N : ℕ => (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
      atTop (𝓝 (1 / (s - 1))) := by
    have hpow0 : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hr : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      refine (hr.comp hnat).congr fun N => ?_
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hre_eq : -(s.re - 1) = (1 - s).re := by simp
      rw [Function.comp_apply, hre_eq, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hsub : Tendsto (fun N : ℕ => (1 : ℂ) - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow0
    exact hsub.div_const (s - 1)
  have hrhs2 : Tendsto (fun N : ℕ =>
      ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
        ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) atTop
      (𝓝 (emIntegral s)) := by
    dsimp only [emIntegral]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (E := ℂ) (μ := volume) (b := fun N : ℕ => ((N + 1 : ℕ) : ℝ))
      (f := fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (1 : ℝ) (integrableOn_emIntegrand hs0) hnat
  have hrhs : Tendsto (fun N : ℕ =>
      (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      atTop (𝓝 (emZeta s)) := by
    dsimp only [emZeta]
    exact hrhs1.add (hrhs2.const_mul s)
  have hev : (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => (1 - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hsum_step N hN, hpow_int N hN]
  exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)

/-- `emIntegral` is complex-differentiable at every `s` with `0 < s.re`. -/
private lemma differentiableAt_emIntegral {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ emIntegral s₀ := by
  let ε : ℝ := s₀.re / 2
  have hε : 0 < ε := by positivity
  let F : ℂ → ℝ → ℂ := fun s x => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s x =>
    -((1 - Int.fract x : ℝ) : ℂ) * (Real.log x : ℂ) * (x : ℂ) ^ (-(s + 1))
  let bound : ℝ → ℝ := fun x => (2 / ε) * x ^ (-(1 + ε / 2))
  have hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul (2 / ε)
  have hhasDeriv : HasDerivAt (fun s => ∫ x in Ioi (1 : ℝ), F s x)
      (∫ x in Ioi (1 : ℝ), F' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (μ := volume.restrict (Ioi (1 : ℝ)))
      (Metric.ball_mem_nhds s₀ hε)
      ?_ (integrableOn_emIntegrand hs₀) ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun s => (measurable_emIntegrand s).aestronglyMeasurable
    · have h1 : Measurable (fun x : ℝ => -((1 - Int.fract x : ℝ) : ℂ) * (Real.log x : ℂ)) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract_real)).neg.mul
          (Complex.continuous_ofReal.measurable.comp Real.measurable_log)
      exact (h1.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := lt_trans (by norm_num) hx1
      have hs_re : ε ≤ s.re := by
        have hdist : ‖s - s₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa using Complex.abs_re_le_norm (s - s₀)
        have := (abs_le.mp (le_trans hre hdist.le)).1
        dsimp only [ε] at this ⊢
        linarith
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
      have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg hx1.le)]
      have hlog_le : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
        have h1 : Real.log (x ^ (ε / 2)) ≤ x ^ (ε / 2) :=
          le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)) (by linarith)
        rw [Real.log_rpow hx0] at h1
        calc Real.log x = (2 / ε) * ((ε / 2) * Real.log x) := by field_simp [hε.ne']
          _ ≤ (2 / ε) * x ^ (ε / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpow_le : x ^ (-(s + 1)).re ≤ x ^ (-(1 + ε)) := by
        have hre_eq : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre_eq]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      have hcomb : x ^ (ε / 2) * x ^ (-(1 + ε)) = x ^ (-(1 + ε / 2)) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hstep1 : (1 - Int.fract x) * Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
        calc (1 - Int.fract x) * Real.log x
            ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hx1.le)
          _ = Real.log x := one_mul _
          _ ≤ (2 / ε) * x ^ (ε / 2) := hlog_le
      calc (1 - Int.fract x) * Real.log x * x ^ (-(s + 1)).re
          ≤ ((2 / ε) * x ^ (ε / 2)) * x ^ (-(1 + ε)) :=
            mul_le_mul hstep1 hpow_le (Real.rpow_pos_of_pos hx0 _).le (by positivity)
        _ = (2 / ε) * (x ^ (ε / 2) * x ^ (-(1 + ε))) := by ring
        _ = (2 / ε) * x ^ (-(1 + ε / 2)) := by rw [hcomb]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hx0 : 0 < x := lt_trans (by norm_num) (Set.mem_Ioi.mp hx)
      dsimp only [F, F']
      have h1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1) s :=
        ((hasDerivAt_id s).add_const (1 : ℂ)).neg
      have hcpow := h1.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
      have hmul := hcpow.const_mul ((1 - Int.fract x : ℝ) : ℂ)
      refine hmul.congr_deriv ?_
      rw [← Complex.ofReal_log hx0.le]
      ring
  exact hhasDeriv.differentiableAt

/-- Analytic continuation of `riemannZeta = emZeta` to `{s | 0 < s.re ∧ s.im ≠ 0}`. -/
private lemma riemannZeta_eq_emZeta_of_im_ne_zero {s : ℂ} (hs : 0 < s.re) (him : s.im ≠ 0) :
    riemannZeta s = emZeta s := by
  have hdiff_on : ∀ U : Set ℂ, IsOpen U → (∀ z ∈ U, 0 < z.re ∧ z ≠ 1) →
      AnalyticOnNhd ℂ riemannZeta U ∧ AnalyticOnNhd ℂ emZeta U := by
    intro U hUopen hU
    constructor
    · refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro z hz
      exact (differentiableAt_riemannZeta (hU z hz).2).differentiableWithinAt
    · refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro z hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) z :=
        (differentiableAt_const _).div ((differentiableAt_id).sub_const 1)
          (sub_ne_zero.mpr (hU z hz).2)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => w * emIntegral w) z :=
        differentiableAt_id.mul (differentiableAt_emIntegral (hU z hz).1)
      exact (h1.add h2).differentiableWithinAt
  rcases lt_or_gt_of_ne him with hneg | hpos
  · let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.im < 0}
    have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
    have hUconv : Convex ℝ U :=
      (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
    have hUsub : ∀ z ∈ U, 0 < z.re ∧ z ≠ 1 := fun z hz =>
      ⟨hz.1, fun h1 => by have h2 := hz.2; rw [h1, Complex.one_im] at h2; linarith⟩
    obtain ⟨hA1, hA2⟩ := hdiff_on U hUopen hUsub
    let z₀ : ℂ := ⟨2, -1⟩
    have hz₀_mem : z₀ ∈ U := by simp [U, z₀]
    have hev : riemannZeta =ᶠ[𝓝 z₀] emZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by simp [z₀])] with z hz
      exact riemannZeta_eq_emZeta_of_one_lt hz
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hUconv.isPreconnected hz₀_mem hev ⟨hs, hneg⟩
  · let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
    have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
    have hUconv : Convex ℝ U :=
      (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
    have hUsub : ∀ z ∈ U, 0 < z.re ∧ z ≠ 1 := fun z hz =>
      ⟨hz.1, fun h1 => by have h2 := hz.2; rw [h1, Complex.one_im] at h2; linarith⟩
    obtain ⟨hA1, hA2⟩ := hdiff_on U hUopen hUsub
    let z₀ : ℂ := ⟨2, 1⟩
    have hz₀_mem : z₀ ∈ U := by simp [U, z₀]
    have hev : riemannZeta =ᶠ[𝓝 z₀] emZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by simp [z₀])] with z hz
      exact riemannZeta_eq_emZeta_of_one_lt hz
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hUconv.isPreconnected hz₀_mem hev ⟨hs, hpos⟩

/-- `‖ζ s‖ ≤ 2` on `2 ≤ Re s`. -/
theorem norm_riemannZeta_le_two {s : ℂ} (hre2 : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum_norm : Summable (fun k : ℕ => ‖1 / ((k : ℂ) + 1) ^ s‖) := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs1)
    refine h1.congr fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hk, one_div]
    norm_cast
  have hsq2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  have hle_sum : ‖∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ s‖ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    calc ‖∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ s‖
        ≤ ∑' k : ℕ, ‖1 / ((k : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
          refine Summable.tsum_le_tsum (fun k => ?_) hsum_norm hsq2
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
          rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos hk0]
          have hpow : ((k : ℝ) + 1) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) ^ s.re := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num; linarith)
          exact one_div_le_one_div_of_le (by positivity) hpow
  have htele : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
    rw [hsq2.tsum_eq_zero_add]
    have htel : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    have htail : ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
      calc ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2
          ≤ ∑' k : ℕ, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
            refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 1).mpr hsq2) htel.summable
            have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have hsub : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
                1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
            rw [hsub]
            push_cast
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = 1 := htel.tsum_eq
    have h0_eq : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    linarith
  linarith

/-- Polynomial bound `‖ζ(s)‖ ≤ 2 (1 + ‖s‖)^2` on `1/2 ≤ Re s`, `1 ≤ ‖s - 1‖`. -/
theorem norm_riemannZeta_le_sq :
    ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ 2 * (1 + ‖s‖) ^ 2 := by
  intro s hre hs1
  have hsq : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
  by_cases hre2 : 2 ≤ s.re
  · have h2 := norm_riemannZeta_le_two hre2
    have h1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
    linarith
  · push Not at hre2
    have him_ne : s.im ≠ 0 := by
      intro h0
      have hre1 : ‖s - 1‖ = |s.re - 1| := by
        rw [show s - 1 = ((s.re - 1 : ℝ) : ℂ) by
          apply Complex.ext <;> simp [h0], Complex.norm_real, Real.norm_eq_abs]
      rw [hre1] at hs1
      have : |s.re - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    rw [riemannZeta_eq_emZeta_of_im_ne_zero (by linarith) him_ne, emZeta]
    have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact (div_le_one (by linarith)).mpr hs1
    have hint_norm : ‖emIntegral s‖ ≤ 2 := by
      have hdom : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1)
      have hle : ‖emIntegral s‖ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) := by
        calc ‖emIntegral s‖
            ≤ ∫ x in Ioi (1 : ℝ), ‖((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) := by
              refine setIntegral_mono_on (integrableOn_emIntegrand (by linarith)).norm hdom
                measurableSet_Ioi fun x hx => ?_
              have hx1 : 1 < x := Set.mem_Ioi.mp hx
              have hx0 : 0 < x := lt_trans (by norm_num) hx1
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_cpow_eq_rpow_re_of_pos hx0]
              have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
              have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
              rw [abs_of_nonneg (by linarith)]
              have hpow : x ^ (-(s + 1)).re ≤ x ^ (-(3 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hx1.le (by simp; linarith)
              nlinarith [Real.rpow_pos_of_pos hx0 (-(s + 1)).re]
      have heval : ∫ x in Ioi (1 : ℝ), x ^ (-(3 / 2 : ℝ)) = 2 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
        norm_num
      linarith
    calc ‖(1 : ℂ) / (s - 1) + s * emIntegral s‖
        ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖s * emIntegral s‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) / (s - 1)‖ + ‖s‖ * ‖emIntegral s‖ := by rw [norm_mul]
      _ ≤ 1 + ‖s‖ * 2 := by
          have := mul_le_mul_of_nonneg_left hint_norm (norm_nonneg s)
          linarith
      _ ≤ 2 * (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]

/-- Euler–Maclaurin growth bound on `1/10 ≤ Re s`, `Im s ≠ 0`. -/
theorem norm_riemannZeta_le_of_re_ge {s : ℂ} (hre : 1 / 10 ≤ s.re) (him : s.im ≠ 0) :
    ‖riemannZeta s‖ ≤ 1 / |s.im| + 10 * ‖s‖ := by
  rw [riemannZeta_eq_emZeta_of_im_ne_zero (by linarith) him, emZeta]
  have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / |s.im| := by
    rw [norm_div, norm_one]
    have hge : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    exact one_div_le_one_div_of_le (abs_pos.mpr him) hge
  have hint_norm : ‖emIntegral s‖ ≤ 10 := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(11 / 10 : ℝ))) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1)
    have hle : ‖emIntegral s‖ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(11 / 10 : ℝ)) := by
      calc ‖emIntegral s‖
          ≤ ∫ x in Ioi (1 : ℝ), ‖((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(11 / 10 : ℝ)) := by
            refine setIntegral_mono_on (integrableOn_emIntegrand (by linarith)).norm hdom
              measurableSet_Ioi fun x hx => ?_
            have hx1 : 1 < x := Set.mem_Ioi.mp hx
            have hx0 : 0 < x := lt_trans (by norm_num) hx1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
            have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
            rw [abs_of_nonneg (by linarith)]
            have hpow : x ^ (-(s + 1)).re ≤ x ^ (-(11 / 10 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hx1.le (by simp; linarith)
            nlinarith [Real.rpow_pos_of_pos hx0 (-(s + 1)).re]
    have heval : ∫ x in Ioi (1 : ℝ), x ^ (-(11 / 10 : ℝ)) = 10 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : -(11 / 10 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
      norm_num
    linarith
  calc ‖(1 : ℂ) / (s - 1) + s * emIntegral s‖
      ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖s * emIntegral s‖ := norm_add_le _ _
    _ = ‖(1 : ℂ) / (s - 1)‖ + ‖s‖ * ‖emIntegral s‖ := by rw [norm_mul]
    _ ≤ 1 / |s.im| + 10 * ‖s‖ := by
        have := mul_le_mul_of_nonneg_left hint_norm (norm_nonneg s)
        linarith

end ZetaPolyGrowth

/-! ## Short trigonometric tests and the mean square bound -/

open Complex Filter Finset MeasureTheory RiemannZetaMoments
open scoped ComplexConjugate Topology
noncomputable section
namespace ShortTest

def wave (n : ℕ) (t : ℝ) : ℂ := exp (((-Real.log n * t : ℝ) : ℂ) * I)

lemma wave_cont (n : ℕ) : Continuous (wave n) := by unfold wave; fun_prop

lemma sep {m n N : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n ≤ N) :
    1 ≤ (Real.log n - Real.log m) * N := by
  have a : 0 < (m : ℝ) := by exact_mod_cast hm
  have b : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have c : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h : 0 < (n : ℝ) := by linarith
  have e := Real.one_sub_inv_le_log_of_pos (div_pos h a)
  rw [inv_div, Real.log_div h.ne' a.ne'] at e
  have l : 1 ≤ (Real.log n - Real.log m) * n := by
    have v := mul_le_mul_of_nonneg_right e h.le
    rw [sub_mul, div_mul_cancel₀ _ h.ne'] at v
    linarith
  exact l.trans (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr
    (Real.log_le_log a (by linarith))))

lemma off {m n N : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n ≤ N) (a b : ℝ) :
    (∫ t in a..b, (wave m t * conj (wave n t)).re) ≤ 2 * N := by
  let u := Real.log n - Real.log m
  have hu : 0 < u := sub_pos.mpr (Real.log_lt_log (by positivity) (by exact_mod_cast hmn))
  have e : ∀ t, (wave m t * conj (wave n t)).re = Real.cos (u * t) := by
    intro t
    unfold wave
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    dsimp [u]
    push_cast
    ring_nf
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_left Real.cos hu.ne', integral_cos, smul_eq_mul,
    inv_mul_le_iff₀ hu]
  have h : 1 ≤ u * N := sep hm hmn hn
  linarith [Real.sin_le_one (u * b), Real.neg_one_le_sin (u * a)]

lemma gramEntry {m n N : ℕ} (hm : m ∈ Icc 1 N) (hn : n ∈ Icc 1 N)
    {a T : ℝ} (ha : 0 ≤ a) :
    (∫ t in a..T, (wave m t * conj (wave n t)).re) ≤
    2 * (N : ℝ) + if m = n then T else 0 := by
  rcases lt_trichotomy m n with h|rfl|h
  · simpa [h.ne] using off (mem_Icc.mp hm).1 h (mem_Icc.mp hn).2 a T
  · simp only [if_true, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      wave, Complex.norm_exp_ofReal_mul_I, one_pow, intervalIntegral.integral_const, smul_eq_mul]
    linarith [(Nat.cast_nonneg (α := ℝ) m), (Nat.cast_nonneg (α := ℝ) N)]
  · have he : ∀ t, (wave m t * conj (wave n t)).re = (wave n t * conj (wave m t)).re := by
      intro t
      simp [Complex.mul_re]; ring
    simp_rw [he]
    simpa [h.ne'] using off (mem_Icc.mp hn).1 h (mem_Icc.mp hm).2 a T

def poly (N : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ n ∈ Icc 1 N, (c n : ℂ) * wave n t

lemma poly_cont (N : ℕ) (c : ℕ → ℝ) : Continuous (poly N c) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (wave_cont n)

def pair (a b : ℝ) (f g : ℝ → ℂ) : ℝ :=
  ∫ t in a..b, (f t * conj (g t)).re

lemma pair_symm (a b : ℝ) (f g : ℝ → ℂ) : pair a b f g = pair a b g f := by
  unfold pair
  congr 1
  funext t
  simp [Complex.mul_re]; ring

lemma pair_poly (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (N : ℕ) (c : ℕ → ℝ) :
    pair a b f (poly N c) = ∑ n ∈ Icc 1 N, c n * pair a b f (wave n) := by
  have e : ∀ t, (f t * conj (poly N c t)).re =
      ∑ n ∈ Icc 1 N, c n * (f t * conj (wave n t)).re := by
    intro t
    simp only [poly, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_left_comm, Complex.re_ofReal_mul]
  unfold pair
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
  · intro i _
    have := wave_cont i
    exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma gram (N : ℕ) (c : ℕ → ℝ) (hc : ∀ n ∈ Icc 1 N, 0 ≤ c n)
    {a T : ℝ} (ha : 0 ≤ a) (hN : (N : ℝ)^2 ≤ T) :
    pair a T (poly N c) (poly N c) ≤ 3 * T * ∑ n ∈ Icc 1 N, c n ^ 2 := by
  let S := Icc 1 N
  have cs : (∑ n ∈ S, c n)^2 ≤ (N : ℝ) * ∑ n ∈ S, c n ^ 2 := by
    simpa [S, Nat.card_Icc] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) c
  rw [pair_poly a T (poly_cont ..)]
  calc
    _ ≤ ∑ n ∈ S, c n * ((∑ m ∈ S, c m) * (2 * N) + c n * T) := by
      refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (hc n hn)
      rw [pair_symm, pair_poly a T (wave_cont n)]
      calc
        _ ≤ ∑ m ∈ S, c m * (2 * (N:ℝ) + if n = m then T else 0) :=
          sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (gramEntry hn hm ha) (hc m hm)
        _ = _ := by
          simp [mul_add, sum_add_distrib, ← sum_mul, S, hn]
    _ = (∑ n ∈ S, c n)^2 * (2 * N) + (∑ n ∈ S, c n ^ 2) * T := by
      simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, sq]
    _ ≤ _ := by
      have h0 : 0 ≤ ∑ n ∈ S, c n ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      change _ ≤ 3 * T * ∑ n ∈ S, c n ^ 2
      linarith [mul_le_mul_of_nonneg_right cs (show (0:ℝ) ≤ N by positivity),
        mul_le_mul_of_nonneg_right hN h0]

lemma dual {a T : ℝ} (ha : 0 ≤ a) (hat : a ≤ T) (N : ℕ) (hN : (N : ℝ)^2 ≤ T)
    {f : ℝ → ℂ} (hf : Continuous f) (c : ℕ → ℝ) (hc : ∀ n ∈ Icc 1 N, 0 ≤ c n)
    (ht : ∀ n ∈ Icc 1 N, 2 * T * c n ≤ pair a T f (wave n)) :
    T * (∑ n ∈ Icc 1 N, c n ^ 2) ≤ ∫ t in a..T, ‖f t‖^2 := by
  let g := poly N c
  have hg : Continuous g := poly_cont ..
  have low : 2 * T * (∑ n ∈ Icc 1 N, c n ^ 2) ≤ pair a T f g := by
    rw [show g = poly N c from rfl, pair_poly a T hf, Finset.mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ht n hn) (hc n hn)
  have hi : pair a T g g ≤ 3 * T * (∑ n ∈ Icc 1 N, c n ^ 2) := gram N c hc ha hN
  have b : 2 * pair a T f g ≤ (∫ t in a..T, ‖f t‖^2) + pair a T g g := by
    unfold pair
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_mono_on hat
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro t _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h := Complex.re_le_norm (f t * conj (g t))
      rw [norm_mul, RCLike.norm_conj] at h
      nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  linarith

def Z (k : ℕ) (t : ℝ) : ℂ := riemannZeta (1/2 + I * t) ^ k

lemma zcont (k : ℕ) : Continuous (Z k) := by
  apply Continuous.pow
  apply continuous_iff_continuousAt.mpr
  intro t
  have ne : (1/2 + I * t : ℂ) ≠ 1 := by
    intro e
    have := congrArg Complex.re e
    norm_num at this
  exact (differentiableAt_riemannZeta ne).continuousAt.comp (f := fun t : ℝ => 1/2 + I * t)
    (by fun_prop)

theorem moment_test {k N : ℕ} {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hat : a ≤ T)
    (hN : (N : ℝ)^2 ≤ T) {w : ℝ → ℂ} (hw : Continuous w)
    (hb : ∀ t ∈ Set.Icc a T, ‖w t‖ ≤ 1)
    (c : ℕ → ℝ) (hc : ∀ n ∈ Icc 1 N, 0 ≤ c n)
    (ht : ∀ n ∈ Icc 1 N, 2 * T * c n ≤ pair a T (fun t => Z k t * w t) (wave n)) :
    (∑ n ∈ Icc 1 N, c n ^ 2) ≤ moment k T := by
  have hz := zcont k
  have hf := hz.mul hw
  have h := dual ha hat N hN hf c hc ht
  have e : moment k T = (∫ t in (0:ℝ)..T, ‖Z k t‖^2) / T := by
    simp only [moment, Z, norm_pow, ← pow_mul, mul_comm k 2, div_eq_inv_mul, mul_one]
  rw [e, le_div_iff₀ hT, mul_comm]
  refine h.trans (le_trans ?_ (intervalIntegral.integral_mono_interval ha hat le_rfl
    (f := fun t => ‖Z k t‖^2) (Filter.Eventually.of_forall fun t => sq_nonneg _)
    ((hz.norm.pow 2).intervalIntegrable _ _)))
  refine intervalIntegral.integral_mono_on hat ((hf.norm.pow 2).intervalIntegrable _ _)
    ((hz.norm.pow 2).intervalIntegrable _ _) ?_
  intro t ht'
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb t ht')

end ShortTest
end

/-! ## Divisor coefficients and their logarithmic mass -/

open Complex Filter Finset MeasureTheory RiemannZetaMoments
open scoped ComplexConjugate Topology
noncomputable section
open ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace ShortTest

def d (k n : ℕ) := (ζ ^ k) n

lemma dm (k : ℕ) {a b : ℕ} (h : a.Coprime b) : d k (a*b) = d k a * d k b :=
  isMultiplicative_zeta.pow.map_mul_of_coprime h

lemma dp (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    d k (p^e) = Nat.multichoose k e := by
  induction k generalizing e with
  | zero =>
    cases e with
    | zero => simp [d]
    | succ e =>
      simp [d, one_apply, hp.ne_one]
  | succ k ih =>
    unfold d
    rw [pow_succ, mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    change ∑ x ∈ range (e+1), d k (p^x) = _
    simp_rw [ih]
    clear ih
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ, ih, Nat.multichoose_succ_succ, add_comm]

lemma stepD {k : ℕ} (hk : 0 < k) (e : ℕ) :
    Nat.multichoose k (e+1) * (e+1) = (k+e) * Nat.multichoose k e := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show k+(e+1)-1 = k+e by omega,
    show k+e = (k+e-1)+1 by omega, ← Nat.add_one_mul_choose_eq]
  simp

lemma dbl {q : ℕ} (hq : 0 < q) (j : ℕ) :
    Nat.multichoose q (2*j) ≤ Nat.multichoose (q^2) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [mul_add, mul_one, show 2*j+2 = 2*j+1+1 by omega]
    apply le_of_mul_le_mul_right _ (show 0 < (2*j+1+1)*(2*j+1) by positivity)
    rw [← mul_assoc, stepD hq, mul_assoc, stepD hq, ← mul_assoc]
    have cmp : (q+(2*j+1))*(q+2*j) ≤ 2*(2*j+1)*(q^2+j) := by
      nlinarith [Nat.mul_le_mul_right (4*j) (show q ≤ q^2 by nlinarith)]
    refine (Nat.mul_le_mul cmp ih).trans_eq ?_
    rw [mul_assoc, ← stepD (show 0 < q^2 by positivity)]
    ring

lemma oddD {q : ℕ} (hq : 0 < q) (j : ℕ) :
    Nat.multichoose q (2*j+1) ≤ Nat.multichoose (q^2) j * q := by
  apply le_of_mul_le_mul_right _ (show 0 < 2*j+1 by positivity)
  rw [stepD hq]
  calc
    _ ≤ (q*(2*j+1)) * Nat.multichoose (q^2) j :=
      Nat.mul_le_mul (by nlinarith) (dbl hq j)
    _ = _ := by ring

lemma splitD {k : ℕ} (hk : 0 < k) (n : ℕ) (hn : n ≠ 0) :
    ∃ a b : ℕ, a^2*b = n ∧ d (k^2) n ≤ d ((k^2)^2) a * d k b ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p e hp =>
    have hq : 0 < k^2 := by positivity
    rcases Nat.even_or_odd e with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · refine ⟨p^j, 1, by ring, ?_⟩
      have o : d k 1 = 1 := isMultiplicative_zeta.pow.1
      rw [o, one_pow, mul_one, dp _ hp, dp _ hp, ← two_mul]
      exact dbl hq j
    · refine ⟨p^j,p, by ring, ?_⟩
      have o : d k p = k := by
        simpa [Nat.multichoose_eq] using dp k hp 1
      rw [o, dp _ hp, dp _ hp]
      exact oddD hq j
  | coprime x y hx hy hxy ihx ihy =>
    obtain ⟨a,b,rfl,ha⟩ := ihx (by omega)
    obtain ⟨c,e,rfl,hc⟩ := ihy (by omega)
    refine ⟨a*c,b*e,by ring,?_⟩
    have ac : a.Coprime c := by
      exact Nat.Coprime.of_dvd (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) hxy
    have be : b.Coprime e := Nat.Coprime.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _) hxy
    rw [dm _ hxy, dm _ ac, dm _ be]
    exact (Nat.mul_le_mul ha hc).trans_eq (by ring)

def mass (k X : ℕ) := ∑ n ∈ Icc 1 X, (d k n : ℝ)^2 / n

lemma mass_bound (k X : ℕ) (hk : 0 < k) :
    (∑ n ∈ Icc 1 X, (d (k^2) n : ℝ) / n) ≤
    (∑ a ∈ Icc 1 X, (d ((k^2)^2) a : ℝ) / (a:ℝ)^2) * mass k X := by
  let S := Icc 1 X
  let P := S ×ˢ S
  let g := fun z : ℕ × ℕ => z.1^2*z.2
  let f := fun z : ℕ × ℕ => (d ((k^2)^2) z.1 : ℝ) / (z.1:ℝ)^2 *
    ((d k z.2 : ℝ)^2 / z.2)
  have fn : ∀ z, 0 ≤ f z := by intro z; unfold f; positivity
  unfold mass
  rw [sum_mul_sum, ← sum_product']
  change _ ≤ ∑ z ∈ P, f z
  let R := P.filter fun z => g z ∈ S
  have hm : ∀ z ∈ R, g z ∈ S := fun z hz => (mem_filter.mp hz).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show R ⊆ P from filter_subset _ _)
    (fun z _ _ => fn z))
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  obtain ⟨a,b,he,hb⟩ := splitD hk n (by omega)
  have ha : a ≠ 0 := by rintro rfl; simp at he; omega
  have hb' : b ≠ 0 := by rintro rfl; simp at he; omega
  have da : a ∣ n := he ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have db : b ∣ n := he ▸ dvd_mul_left _ _
  have hmem : (a,b) ∈ P := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd hn1 da).trans hn2⟩,
     mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd hn1 db).trans hn2⟩⟩
  have eg : g (a,b) = n := he
  refine le_trans ?_ (single_le_sum (f:=f) (fun z _ => fn z)
    (show (a,b) ∈ R.filter (fun z => g z = n) from mem_filter.mpr
      ⟨mem_filter.mpr ⟨hmem,eg.symm ▸ hn⟩,eg⟩))
  dsimp [f]
  have er : (a:ℝ)^2*b=n := by exact_mod_cast he
  rw [div_mul_div_comm, er]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)

lemma hmstep (k X Y : ℕ) :
    (∑ a ∈ Icc 1 X, (d k a : ℝ) / a) * (∑ b ∈ Icc 1 Y, (b:ℝ)⁻¹) ≤
      ∑ n ∈ Icc 1 (X*Y), (d (k+1) n : ℝ) / n := by
  let g := fun z : ℕ × ℕ => z.1*z.2
  let P := Icc 1 X ×ˢ Icc 1 Y
  have hm : ∀ z ∈ P, g z ∈ Icc 1 (X*Y) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨a,b⟩ := mem_Icc.mp ha
    obtain ⟨c,e⟩ := mem_Icc.mp hb
    exact mem_Icc.mpr ⟨Nat.mul_pos a c, Nat.mul_le_mul b e⟩
  rw [sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun n hn => ?_
  have h : 0 < n := (mem_Icc.mp hn).1
  have sub : P.filter (fun z => g z = n) ⊆ n.divisorsAntidiagonal :=
    fun z hz => Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hz).2,h.ne'⟩
  have de : d (k+1) n = ∑ z ∈ n.divisorsAntidiagonal, d k z.1 := by
    rw [Nat.sum_divisorsAntidiagonal (fun x _ => d k x)]
    simp only [d,pow_succ,mul_zeta_apply]
  rw [de, Nat.cast_sum, Finset.sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  refine le_of_eq (sum_congr rfl fun z hz => ?_)
  have e : z.1*z.2 = n := (mem_filter.mp hz).2
  rw [← div_eq_mul_inv, div_div, ← Nat.cast_mul, e]

lemma harmonicPower (q : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ^ q ≤ ∑ n ∈ Icc 1 (⌊y⌋₊ ^ q), (d q n : ℝ) / n := by
  induction q with
  | zero => simp [d]
  | succ q ih =>
    rw [pow_succ,pow_succ]
    refine le_trans (mul_le_mul ih ?_ (Real.log_nonneg hy)
      (sum_nonneg fun _ _ => by positivity)) (hmstep ..)
    have h := log_le_harmonic_floor y (by linarith)
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h

lemma zsum {s : ℂ} (hs : 1 < s.re) {k : ℕ} (hk : 0 < k) :
    LSeriesHasSum (fun n => (d k n : ℂ)) s (riemannZeta s ^ k) := by
  change LSeriesHasSum (fun n => ((↑(ζ ^ k) : ArithmeticFunction ℂ) n)) s _
  induction k, hk using Nat.le_induction with
  | base => simpa using LSeriesHasSum_zeta hs
  | succ k hk ih =>
    rw [pow_succ, natCoe_mul, pow_succ]
    exact ArithmeticFunction.LSeriesHasSum_mul ih (LSeriesHasSum_zeta hs)

def wt (k n : ℕ) : ℝ := (d k n : ℝ) / (n:ℝ)^2
lemma wt_pos (k n : ℕ) : 0 ≤ wt k n := by unfold wt; positivity

lemma summ {k : ℕ} (hk : 0 < k) : Summable (wt k) := by
  have h := (zsum (s:=2) (by norm_num) hk)
  unfold LSeriesHasSum at h
  convert h.summable.norm using 1
  funext n
  by_cases hn : n = 0
  · simp [hn,wt]
  simp [LSeries.term, hn, wt, Complex.cpow_ofNat]

def tot (k : ℕ) := 1 + ∑' n, wt k n

lemma totpos (k : ℕ) : 0 < tot k := by
  unfold tot
  exact add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (wt_pos k))

lemma mass_final {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ^ (k^2) ≤ tot ((k^2)^2) * mass k (⌊y⌋₊ ^ (k^2)) := by
  refine (harmonicPower _ y hy).trans ((mass_bound _ _ hk).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by unfold mass; positivity)
  exact (Summable.sum_le_tsum _ (fun n _ => wt_pos _ n) (summ (by positivity))).trans
    (le_add_of_nonneg_left zero_le_one)

end ShortTest
end

/-! ## Oscillatory integrals on the half interval -/

open Complex Filter Finset MeasureTheory RiemannZetaMoments
open scoped ComplexConjugate Topology
noncomputable section
namespace ShortTest

def freq (T : ℝ) := 4 * Real.pi / T
def E (u t : ℝ) := exp (u * I * t)
def J (k : ℕ) (T : ℝ) (c : ℂ) (u : ℝ) :=
  ∫ t in T/2..T, (1 - c * E (freq T) t)^k * E u t

lemma En (u t : ℝ) : ‖E u t‖ = 1 := by
  unfold E
  rw [mul_right_comm, ← ofReal_mul, norm_exp_ofReal_mul_I]

lemma Eadd (u v t : ℝ) : E (u+v) t = E u t * E v t := by
  simp [E, add_mul, exp_add]

lemma ends {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t = T/2 ∨ t = T) :
    E (freq T) t = 1 := by
  have h : E (freq T) (T/2) = 1 := by
    unfold E freq
    rw [show ((4*Real.pi/T:ℝ):ℂ) * I * ↑(T/2:ℝ) = 2 * Real.pi * I by
      push_cast; field_simp [ofReal_ne_zero.mpr hT.ne']; ring, exp_two_pi_mul_I]
  rcases ht with ht | ht <;> subst t
  · exact h
  · unfold E at *
    rw [show (freq T:ℂ)*I*T = (freq T:ℂ)*I*↑(T/2:ℝ) + (freq T:ℂ)*I*↑(T/2:ℝ) by
      push_cast; ring, exp_add, h, one_mul]

lemma jr (k : ℕ) (T : ℝ) (c : ℂ) (u : ℝ) :
    J (k+1) T c u = J k T c u - c * J k T c (u + freq T) := by
  unfold J
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · congr 1
    funext t
    rw [pow_succ, Eadd]
    ring
  all_goals exact Continuous.intervalIntegrable (by unfold E; fun_prop) _ _

lemma mainJ {T : ℝ} (hT : 0 < T) (c : ℂ) (k j : ℕ) :
    J k T c (j * freq T) = if j = 0 then (T:ℂ)/2 else 0 := by
  induction k generalizing j with
  | zero =>
    by_cases hj : j = 0
    · simp [J, hj, E, intervalIntegral.integral_const, Complex.real_smul]
      <;> ring
    simp only [J, pow_zero, one_mul, if_neg hj]
    have hp : 0 < (j:ℝ)*freq T := by unfold freq; positivity
    have h (t : ℝ) (ht : t = T/2 ∨ t = T) : E (j * freq T) t = 1 := by
      rw [show E (j * freq T) t = (E (freq T) t)^j by
        unfold E; rw [← exp_nat_mul]; push_cast; ring_nf, ends hT ht, one_pow]
    unfold E at *
    rw [integral_exp_mul_complex (mul_ne_zero (ofReal_ne_zero.mpr hp.ne') I_ne_zero),
      h T (.inr rfl), h _ (.inl rfl), sub_self, zero_div]
  | succ k ih =>
    rw [jr, show (j:ℝ)*freq T + freq T = ((j+1:ℕ):ℝ)*freq T by push_cast; ring, ih, ih]
    simp

lemma decay (k : ℕ) (T : ℝ) (c : ℂ) (u D : ℝ) (hd : 0 < D)
    (hu : ∀ j : ℕ, j ≤ k → D ≤ |u + j * freq T|) :
    ‖J k T c u‖ ≤ (1+‖c‖)^k * (2/D) := by
  induction k generalizing u with
  | zero =>
    have h : D ≤ |u| := by simpa using hu 0 le_rfl
    have hn := abs_pos.mp (hd.trans_le h)
    simp only [J, pow_zero, one_mul]
    have he : (∫ t in T/2..T, E u t) = (E u T - E u (T/2)) / (u * I) :=
      integral_exp_mul_complex (mul_ne_zero (ofReal_ne_zero.mpr hn) I_ne_zero)
    rw [he, norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    refine (div_le_div_of_nonneg_left (norm_nonneg _) hd h).trans (div_le_div_of_nonneg_right ?_ hd.le)
    simpa [En, one_add_one_eq_two] using norm_sub_le (E u T) (E u (T/2))
  | succ k ih =>
    rw [jr]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h1 := ih u fun j hj => hu j (by omega)
    have h2 := ih (u+freq T) fun j hj => by
      convert hu (j+1) (by omega) using 2
      push_cast
      ring
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg c)]

lemma loggap {m n X : ℕ} (hn : 0 < n) (hnX : n ≤ X) (hm : 0 < m) (hne : m ≠ n) :
    1 ≤ |Real.log n - Real.log m| * (2 * X) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hn.trans_le hnX
  rcases hne.lt_or_gt with h | h
  · have a := sep hm h hnX
    exact a.trans (mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _))
  · have a := sep hn (Nat.lt_succ_self n) le_rfl
    have l := Real.log_le_log (show 0 < ((n+1:ℕ):ℝ) by positivity)
      (show ((n+1:ℕ):ℝ) ≤ m by exact_mod_cast h)
    rw [abs_sub_comm]
    refine a.trans (mul_le_mul ((sub_le_sub l (le_refl (Real.log n))).trans (le_abs_self _)) ?_
      (by positivity) (abs_nonneg _))
    push_cast
    linarith [show (n:ℝ) ≤ X by exact_mod_cast hnX]

lemma gap {m n X k : ℕ} {T : ℝ} (hT : 0 < T) (hn : 0 < n) (hnX : n ≤ X)
    (hm : 0 < m) (hne : m ≠ n) (h : 16 * Real.pi * k * X ≤ T)
    (j : ℕ) (hj : j ≤ k) :
    1 / (4 * X : ℝ) ≤ |Real.log n - Real.log m + j * freq T| := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hn.trans_le hnX
  have hh : (j:ℝ)*freq T * (4*X) ≤ 1 := by
    unfold freq
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hT]
    have h' := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k by exact_mod_cast hj)
      (show 0 ≤ Real.pi * X by positivity)
    linarith
  have hp : 0 ≤ (j:ℝ)*freq T := by unfold freq; positivity
  have tri := abs_sub (Real.log n - Real.log m + j * freq T) (j * freq T)
  rw [add_sub_cancel_right, abs_of_nonneg hp] at tri
  rw [div_le_iff₀ (by positivity : 0 < (4:ℝ)*X)]
  linarith [mul_le_mul_of_nonneg_right tri hx.le, loggap hn hnX hm hne]

end ShortTest
end

/-! ## Coefficient extraction on the line of absolute convergence -/

open Complex Filter Finset MeasureTheory RiemannZetaMoments
open scoped ComplexConjugate Topology
noncomputable section
namespace ShortTest

def H (k n : ℕ) (T : ℝ) (s : ℂ) :=
  riemannZeta s ^ k * (1-exp (freq T * (s-1/2)))^k * exp (Real.log n * s)

def V (k n : ℕ) (T x : ℝ) := ∫ t in T/2..T, H k n T (x + t*I)
def amp (T : ℝ) : ℂ := exp (freq T * (2-1/2:ℂ))

lemma expLog {m : ℕ} (hm : 0 < m) (t : ℝ) :
    exp (Real.log m * (2 + t*I:ℂ)) = (m:ℂ)^2 * E (Real.log m) t := by
  rw [mul_add, exp_add, show (Real.log m:ℂ) * 2 = ↑(2:ℕ) * (Real.log m:ℂ) by
    push_cast; ring, exp_nat_mul, ← ofReal_exp, Real.exp_log (by positivity), ofReal_natCast]
  unfold E
  ring_nf

lemma hzeta {k : ℕ} (hk : 0 < k) (t : ℝ) :
    HasSum (fun m => (wt k m:ℂ) * E (-Real.log m) t) (riemannZeta (2+t*I) ^ k) := by
  have h := zsum (s:=2+t*I) (by norm_num) hk
  unfold LSeriesHasSum at h
  refine h.congr_fun ?_
  intro m
  by_cases hm : m = 0
  · simp [hm,wt]
  rw [LSeries.term_of_ne_zero hm, cpow_def_of_ne_zero (by positivity), ← ofReal_natCast m, ← ofReal_log (Nat.cast_nonneg m),
    expLog (by omega)]
  unfold wt E
  push_cast
  rw [neg_mul, neg_mul, exp_neg, div_mul_eq_div_div, div_eq_mul_inv (_ / _)]

lemma ampEq (T t : ℝ) :
    exp (freq T * ((2+t*I:ℂ)-1/2)) = amp T * E (freq T) t := by
  unfold amp E
  rw [← exp_add]; ring_nf

def termR (k n : ℕ) (T : ℝ) (m : ℕ) (t : ℝ) :=
  ((wt k m:ℂ) * (n:ℂ)^2) *
    ((1 - amp T * E (freq T) t)^k * E (Real.log n - Real.log m) t)

lemma rightSeries {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (T : ℝ) :
    HasSum (fun m => (wt k m:ℂ) * (n:ℂ)^2 * J k T (amp T) (Real.log n - Real.log m))
      (V k n T 2) := by
  let B := fun (m : ℕ) (_ : ℝ) => wt k m * ((n:ℝ)^2 * (1+‖amp T‖)^k)
  have h : HasSum (fun m => ∫ t in T/2..T, termR k n T m t) (V k n T 2) := by
    unfold V
    refine intervalIntegral.hasSum_integral_of_dominated_convergence B
      (fun m => Continuous.aestronglyMeasurable (by unfold termR E; fun_prop)) ?_
      (Eventually.of_forall fun t _ => (summ hk).mul_right _)
      (by dsimp [B]; exact intervalIntegrable_const (c := ∑' m, wt k m * ((n:ℝ)^2 * (1+‖amp T‖)^k))) ?_
    · intro m
      refine Eventually.of_forall fun t _ => ?_
      have h := norm_sub_le (1:ℂ) (amp T * E (freq T) t)
      rw [norm_one, norm_mul, En, mul_one] at h
      unfold termR B
      simp only [norm_mul,norm_pow,En,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (wt_pos _ _), Complex.norm_natCast, mul_assoc]
      gcongr
      exact wt_pos _ _
    · refine Eventually.of_forall fun t _ => ?_
      unfold H
      rw [ofReal_ofNat, expLog hn, ampEq]
      refine (((hzeta hk t).mul_right ((1 - amp T * E (freq T) t)^k)).mul_right
        ((n:ℂ)^2 * E (Real.log n) t)).congr_fun ?_
      intro m
      unfold termR
      rw [sub_eq_add_neg (Real.log n), Eadd]
      ring
  simpa only [termR, J, intervalIntegral.integral_const_mul] using h

def K (k : ℕ) := (1+Real.exp 1)^k * 8 * tot k
lemma ampBound {T : ℝ} (ht : 6 * Real.pi ≤ T) :
    ‖amp T‖ ≤ Real.exp 1 := by
  have hp : 0 < T := by linarith [Real.pi_pos]
  rw [amp, norm_exp, Real.exp_le_exp]
  have eq : freq T * ((2:ℂ)-1/2) = ↑(freq T * (2-1/2:ℝ)) := by push_cast; rfl
  rw [eq,ofReal_re,freq,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith

set_option maxHeartbeats 1000000 in
lemma rightErr {k n X : ℕ} {T : ℝ} (hk : 0 < k) (ht : 6 * Real.pi ≤ T)
    (hn : 0 < n) (hx : n ≤ X) (h : 16*Real.pi*k*X ≤ T) :
    ‖V k n T 2 - (d k n:ℂ) * (T/2:ℂ)‖ ≤ K k * X^3 := by
  have hp : 0 < T := by linarith [Real.pi_pos]
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hn.trans_le hx
  let A := (X:ℝ)^2 * ((1+Real.exp 1)^k * (8 * X))
  have hA : 0 ≤ A := by unfold A; positivity
  have diag : HasSum (fun m => if m = n then (d k n:ℂ) * (T/2:ℂ) else 0)
      ((d k n:ℂ)*(T/2:ℂ)) := hasSum_ite_eq n _
  have hs := (rightSeries hk hn T).sub diag
  refine (hs.norm_le_of_bounded ((summ hk).hasSum.mul_right A) ?_).trans ?_
  · intro m
    by_cases e : m = n
    · subst m
      have hj : J k T (amp T) 0 = (T:ℂ)/2 := by simpa using mainJ hp (amp T) k 0
      have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [if_pos rfl, sub_self (Real.log n), hj, wt, ofReal_div, ofReal_pow, ofReal_natCast, ofReal_natCast,
        div_mul_cancel₀ _ (pow_ne_zero 2 hn'), sub_self, norm_zero]
      positivity
    rw [if_neg e, sub_zero, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_real,
      Real.norm_eq_abs, abs_of_nonneg (wt_pos _ _), mul_assoc]
    by_cases hm : m = 0
    · simp [hm,wt]
    refine mul_le_mul_of_nonneg_left ?_ (wt_pos _ _)
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hx) 2) ?_
      (norm_nonneg _) (by positivity)
    have g := decay k T (amp T) _ _ (by positivity) (gap hp hn hx (by omega) e h)
    rw [show (2:ℝ)/(1/(4*X)) = 8*X by field_simp; ring] at g
    exact g.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith [ampBound ht]) _) (by positivity))
  · have hle : ∑' n, wt k n ≤ tot k := le_add_of_nonneg_left zero_le_one
    apply (mul_le_mul_of_nonneg_right hle hA).trans_eq
    unfold A K
    ring

end ShortTest
end

/-! ## Horizontal sides and the rectangle identity -/

open Complex Filter Finset MeasureTheory RiemannZetaMoments
open scoped ComplexConjugate Topology
noncomputable section
namespace ShortTest

lemma side_bound {x T t : ℝ} (hx : x ∈ Set.Icc (1/2:ℝ) 2)
    (hT : 2 ≤ T) (ht : t = T/2 ∨ t = T) :
    ‖riemannZeta (x+t*I)‖ ≤ 21*T := by
  have a : 1 ≤ t := by rcases ht with h|h <;> linarith
  have b : t ≤ T := by rcases ht with h|h <;> linarith
  have re : (x+t*I:ℂ).re = x := by simp
  have im : (x+t*I:ℂ).im = t := by simp
  have h := ZetaPolyGrowth.norm_riemannZeta_le_of_re_ge (s:=x+t*I)
    (by rw [re]; linarith [hx.1]) (by rw [im]; linarith)
  have v := norm_add_le (x:ℂ) (t*I)
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hx.1] : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ t)] at v
  rw [im, abs_of_nonneg (by linarith)] at h
  linarith [hx.2, one_div_le_one_div_of_le zero_lt_one a, one_div_one (G:=ℝ)]

lemma cutoff_bound {x T t : ℝ} (hx : x ∈ Set.Icc (1/2:ℝ) 2)
    (hT : 6 * Real.pi ≤ T) (ht : t = T/2 ∨ t = T) :
    ‖1-exp (freq T * ((x+t*I:ℂ)-1/2))‖ ≤ 12*Real.pi/T := by
  have hp : 0 < T := by linarith [Real.pi_pos]
  let u := freq T * (x-1/2)
  have hu : 0 ≤ u := mul_nonneg (by unfold freq; positivity) (sub_nonneg.mpr hx.1)
  have hv : u ≤ 6*Real.pi/T := by
    unfold u freq
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hp.le
    nlinarith [Real.pi_pos, hx.2]
  have eq : exp (freq T * ((x+t*I:ℂ)-1/2)) = exp (u:ℂ) * E (freq T) t := by
    unfold u E
    rw [← exp_add]
    push_cast
    ring_nf
  rw [eq,ends hp ht,mul_one,norm_sub_rev]
  have v : ‖(u:ℂ)‖ = u := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
  refine (Complex.norm_exp_sub_one_le (by rw [v]; exact hv.trans ((div_le_one hp).mpr hT))).trans ?_
  rw [v]
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def B (k : ℕ) := (252 * Real.pi)^k

lemma edge {k n : ℕ} {t T : ℝ} (hn : 0 < n) (hT : 2 ≤ T) (hp : 6 * Real.pi ≤ T)
    (ht : t = T/2 ∨ t = T) :
    ‖∫ x in (1/2:ℝ)..2, H k n T (x+t*I)‖ ≤ B k * n^2 * (3/2) := by
  have h : 0 < T := by linarith
  rw [show (3/2:ℝ) = |2-1/2| by norm_num]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hx
  have hx' : x ∈ Set.Icc (1/2:ℝ) 2 := ⟨hx.1.le,hx.2⟩
  unfold H B
  rw [norm_mul,norm_mul,norm_pow,norm_pow,← mul_pow]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · apply pow_le_pow_left₀ (by positivity)
    refine (mul_le_mul (side_bound hx' hT ht) (cutoff_bound hx' hp ht)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    <;> ring
  · have he := congrArg norm (expLog hn 0)
    simp only [ofReal_zero,zero_mul,add_zero,norm_mul,norm_pow,Complex.norm_natCast,En,mul_one] at he
    rw [← he,norm_exp,norm_exp,Real.exp_le_exp]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.re_ofNat]
    nlinarith [Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn),hx.2]

lemma rect {k n : ℕ} {T : ℝ} (hn : 0 < n) (hT : 2 ≤ T) (hp : 6*Real.pi ≤ T) :
    ‖V k n T (1/2) - V k n T 2‖ ≤ 3 * B k * n^2 := by
  let z := ((1/2:ℝ):ℂ) + ↑(T/2:ℝ)*I
  let w := ((2:ℝ):ℂ) + T*I
  have hz : z.re = 1/2 := by simp [z]
  have hw : w.re = 2 := by simp [w]
  have hzi : z.im = T/2 := by simp [z]
  have hwi : w.im = T := by simp [w]
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (H k n T) z w
  rw [hz,hw,hzi,hwi] at hr
  specialize hr (by
    intro s hs
    have hi : s.im ∈ Set.uIcc (T/2) T := hs.2
    rw [Set.uIcc_of_le (by linarith : T/2 ≤ T)] at hi
    have ne : s ≠ 1 := by
      intro h
      have := hi.1
      rw [h,one_im] at this
      linarith
    apply DifferentiableAt.differentiableWithinAt
    unfold H
    have := differentiableAt_riemannZeta ne
    fun_prop)
  let L := fun t : ℝ => ∫ x in (1/2:ℝ)..2, H k n T (x+t*I)
  change L (T/2) - L T + I • V k n T 2 - I • V k n T (1/2) = 0 at hr
  have e : I • (V k n T (1/2) - V k n T 2) = L (T/2) - L T := by
    rw [smul_sub]
    linear_combination (norm := abel) -hr
  have b := norm_sub_le (L (T/2)) (L T)
  rw [← e,norm_smul,norm_I,one_mul] at b
  exact b.trans ((add_le_add (edge hn hT hp (.inl rfl)) (edge hn hT hp (.inr rfl))).trans_eq
    (by ring))

end ShortTest
end

/-! ## Lower bound for the individual correlations -/

open Complex Filter Finset MeasureTheory RiemannZetaMoments
open scoped ComplexConjugate Topology
noncomputable section
namespace ShortTest

def W (k : ℕ) (T t : ℝ) := (1 - E (freq T) t)^k / (2:ℂ)^k

lemma wc (k : ℕ) (T : ℝ) : Continuous (W k T) := by unfold W E; fun_prop
lemma wb (k : ℕ) (T t : ℝ) : ‖W k T t‖ ≤ 1 := by
  unfold W
  rw [norm_div,norm_pow,norm_pow,Complex.norm_ofNat,div_le_one (by positivity)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [En, one_add_one_eq_two] using norm_sub_le (1:ℂ) (E (freq T) t)

lemma lhs {n : ℕ} (hn : 0 < n) (k : ℕ) (T t : ℝ) :
    H k n T (↑(1/2:ℝ) + t*I) =
    ↑(Real.sqrt n * (2:ℝ)^k) * (Z k t * W k T t * conj (wave n t)) := by
  have h₁ : exp (freq T * ((↑(1/2:ℝ) + t*I:ℂ)-1/2)) = E (freq T) t := by
    unfold E; push_cast; ring_nf
  have h₂ : conj (wave n t) = E (Real.log n) t := by
    simp only [wave, E, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf
  have h₃ : exp (Real.log n * (↑(1/2:ℝ) + t*I:ℂ)) = (Real.sqrt n:ℂ) * E (Real.log n) t := by
    have he : Real.sqrt n = Real.exp (Real.log n * (1/2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    rw [he,ofReal_exp,ofReal_mul,mul_add,exp_add]
    unfold E; ring_nf
  unfold H
  rw [h₁,h₂,h₃]
  unfold Z W
  push_cast
  field_simp

lemma leftRe {n : ℕ} (hn : 0 < n) (k : ℕ) {T : ℝ} (ht : 0 < T) :
    (V k n T (1/2)).re = Real.sqrt n * 2^k *
      pair (T/2) T (fun t => Z k t * W k T t) (wave n) := by
  unfold V pair
  simp_rw [lhs hn]
  rw [intervalIntegral.integral_const_mul, Complex.re_ofReal_mul,
    intervalIntegral.integral_of_le (by linarith : T/2 ≤ T),
    intervalIntegral.integral_of_le (by linarith : T/2 ≤ T)]
  have hc : Continuous (fun t => Z k t * W k T t * conj (wave n t)) := by
    have := zcont k
    have := wc k T
    have := wave_cont n
    fun_prop
  apply congrArg (fun x : ℝ => Real.sqrt n * 2^k * x)
  exact (integral_re (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).symm

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

lemma dpos {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : 1 ≤ d k n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have e : d i 1 = 1 := isMultiplicative_zeta.pow.1
  unfold d
  rw [pow_succ, mul_zeta_apply]
  exact e.symm.le.trans (single_le_sum (f := fun j => (ζ^i) j)
    (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hn.ne'))

def C (k : ℕ) := K k + 3 * B k

lemma coefficient {k n X : ℕ} {T : ℝ} (hk : 0 < k) (ht : 6 * Real.pi ≤ T) (hT : 2 ≤ T)
    (hn : 0 < n) (hx : n ≤ X) (h : 16*Real.pi*k*X ≤ T) (he : C k * X^3 ≤ T/4) :
    (d k n:ℝ) * T/4 ≤ (V k n T (1/2)).re := by
  have a := rect (k:=k) hn hT ht
  have b := rightErr hk ht hn hx h
  have l := (norm_sub_le_norm_sub_add_norm_sub (V k n T (1/2)) (V k n T 2)
    ((d k n:ℂ) * (T/2:ℂ))).trans (add_le_add a b)
  have u : (n:ℝ)^2 ≤ (X:ℝ)^3 := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (show (n:ℝ) ≤ X by exact_mod_cast hx) 2)
    exact pow_le_pow_right₀ (by exact_mod_cast hn.trans_le hx) (by decide)
  have v : 3*B k*(n:ℝ)^2 + K k*X^3 ≤ T/4 := by
    unfold C at he
    linarith [mul_le_mul_of_nonneg_left u (show 0 ≤ 3 * B k by unfold B; positivity)]
  have z := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (l.trans v))
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.div_ofNat_re, Complex.ofReal_re, zero_mul, sub_zero] at z
  have dd : (1:ℝ) ≤ d k n := by exact_mod_cast dpos hk hn
  nlinarith

end ShortTest
end

/-! ## Choice of length and the normalized lower bound -/

open Complex Filter Finset MeasureTheory RiemannZetaMoments
open scoped ComplexConjugate Topology
noncomputable section
namespace ShortTest

def scale (k : ℕ) := 8 * (2:ℝ)^k

lemma lower {k X : ℕ} {T : ℝ} (hk : 0 < k) (ht : 6 * Real.pi ≤ T) (hT : 2 ≤ T)
    (hs : (X:ℝ)^2 ≤ T) (h : 16*Real.pi*k*X ≤ T) (he : C k * X^3 ≤ T/4) :
    mass k X / (scale k)^2 ≤ moment k T := by
  let c := fun n => (d k n : ℝ) / (Real.sqrt n * scale k)
  have ht' : 0 < T := by linarith
  have eq : mass k X / (scale k)^2 = ∑ n ∈ Icc 1 X, c n ^ 2 := by
    unfold mass
    rw [Finset.sum_div]
    refine sum_congr rfl fun n _ => ?_
    dsimp [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_div]
  rw [eq]
  refine moment_test ht' (by linarith : 0 ≤ T/2) (by linarith) hs (wc k T)
    (fun t _ => wb k T t) c (by intros; unfold c scale; positivity) ?_
  intro n hn
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have b := coefficient hk ht hT hn1 hn2 h he
  rw [leftRe hn1 k ht'] at b
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn1
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt n * 2^k by positivity)
  refine le_trans (le_of_eq ?_) b
  unfold c scale
  field_simp
  <;> ring

lemma eventual_low (k : ℕ) (hk : 0 < k) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ T : ℝ in atTop, b * Real.log T ^ (k^2) ≤ moment k T := by
  let q := k^2
  have hq : 0 < q := by unfold q; positivity
  let r := ((↑(q*4) : ℝ))⁻¹
  have hr : 0 < r := by unfold r; positivity
  let y := fun T : ℝ => T ^ r
  let N := fun T : ℝ => ⌊y T⌋₊ ^ q
  have ty : Tendsto y atTop atTop := tendsto_rpow_atTop hr
  have tn : Tendsto N atTop atTop :=
    (tendsto_pow_atTop hq.ne').comp (tendsto_nat_floor_atTop.comp ty)
  have tr : Tendsto (fun T => (N T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tn
  have hp := totpos (q^2)
  have hs : 0 < scale k := by unfold scale; positivity
  refine ⟨r^q / (tot (q^2) * (scale k)^2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (6*Real.pi),
    ty.eventually (eventually_ge_atTop 1), tr.eventually (eventually_ge_atTop 1),
    tr.eventually (eventually_ge_atTop (4*C k)),
    tr.eventually (eventually_ge_atTop (16*Real.pi*k))] with T ht ht' hy hx hc hk'
  have ht0 : 0 < T := by linarith
  have hx4 : (N T:ℝ)^4 ≤ T := by
    unfold N
    rw [Nat.cast_pow, ← pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith : 0 ≤ y T)) _).trans_eq
      (Real.rpow_inv_natCast_pow ht0.le (by positivity : q*4 ≠ 0))
  have hx2 : (N T:ℝ)^2 ≤ T := (pow_le_pow_right₀ hx (by decide : 2 ≤ 4)).trans hx4
  have h1 : 16*Real.pi*k*N T ≤ T := by
    apply le_trans _ hx2
    rw [sq]
    exact mul_le_mul_of_nonneg_right hk' (by positivity)
  have h2 : C k * (N T:ℝ)^3 ≤ T/4 := by
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (N T:ℝ)^3 by positivity)]
  refine le_trans ?_ (lower hk ht' ht hx2 h1 h2)
  have hmass : Real.log (y T) ^ q ≤ tot (q^2) * mass k (N T) := mass_final hk hy
  unfold y at hmass
  rw [Real.log_rpow ht0, mul_pow] at hmass
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  change r^q * Real.log T ^ q * scale k ^ 2 ≤ _
  linarith [mul_le_mul_of_nonneg_right hmass (sq_nonneg (scale k))]

end ShortTest
end

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1.H1 := by
  intro k hk
  exact ShortTest.eventual_low k (by omega)
