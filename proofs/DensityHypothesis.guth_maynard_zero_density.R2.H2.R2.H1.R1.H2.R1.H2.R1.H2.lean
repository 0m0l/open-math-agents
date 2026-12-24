import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Helper lemmas in ZetaPolyGrowth adapted from open-math-agents proofs/oeis-a335263.R1.H2.lean
-- Helper lemmas in HuxleyRZ adapted from open-math-agents proofs/DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1.H2.lean

namespace ZetaPolyGrowth
open Real Complex Set MeasureTheory Filter
open scoped Topology
noncomputable def emIntegral (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

noncomputable def emZeta (s : ℂ) : ℂ :=
  1 / (s - 1) + s * emIntegral s

lemma measurable_fract_real : Measurable (Int.fract : ℝ → ℝ) := by
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (Int.cast_mono.comp Int.floor_mono).measurable
  exact measurable_id.sub hfl

lemma measurable_emIntegrand (s : ℂ) :
    Measurable (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
  have h1 : Measurable (fun x : ℝ => ((1 - Int.fract x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fract_real)
  have h2 : Measurable (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) := by fun_prop
  exact h1.mul h2

lemma integrableOn_emIntegrand {s : ℂ} (hs : 0 < s.re) :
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

lemma euler_maclaurin_step (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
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

lemma riemannZeta_eq_emZeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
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

lemma differentiableAt_emIntegral {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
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

lemma riemannZeta_eq_emZeta_of_im_ne_zero {s : ℂ} (hs : 0 < s.re) (him : s.im ≠ 0) :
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

end ZetaPolyGrowth

namespace HuxleyRZ
open Complex Real Filter Set Finset MeasureTheory
open scoped Topology
lemma im_mul_arg_sub_pi_div_two_abs_le {s : ℂ} (hre : 0 < s.re) :
    |s.im * s.arg - (π / 2) * (|s.im|)| ≤ s.re := by
  rcases eq_or_ne s.im 0 with him0 | him_ne
  · simp [him0, hre.le]
  · have hpos : 0 < |s.im| := abs_pos.mpr him_ne
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have harg_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ z.arg := fun z hz ↦
      Complex.arg_nonneg_iff.mpr hz.le
    have hsign : s.im * s.arg = |s.im| * |s.arg| := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg hneg, abs_of_neg harg_neg]; ring
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_pos hpos', abs_of_nonneg harg_nn]
    have habs_arg_le : |s.arg| ≤ π / 2 := by
      rw [Complex.arg_of_re_nonneg hre.le]
      exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsin_abs : Real.sin |s.arg| = |s.im| / ‖s‖ := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg harg_neg, Real.sin_neg, Complex.sin_arg, abs_of_neg hneg, neg_div]
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_nonneg harg_nn, Complex.sin_arg, abs_of_pos hpos']
    have hcos_abs : Real.cos |s.arg| = s.re / ‖s‖ := by
      rw [Real.cos_abs, Complex.cos_arg hs_ne]
    set θ : ℝ := π / 2 - |s.arg|
    have hθ_nonneg : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by
      have harg_pos : 0 < |s.arg| := by
        by_contra h0
        have hzero : |s.arg| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        rw [hzero, Real.sin_zero] at hsin_abs
        exact (div_pos hpos hnorm_pos).ne' hsin_abs.symm
      dsimp only [θ]; linarith
    have htan_θ : Real.tan θ = s.re / |s.im| := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        hcos_abs, hsin_abs, div_div_div_cancel_right₀ hnorm_pos.ne']
    have hθ_eq : θ = Real.arctan (s.re / |s.im|) := by
      rw [← htan_θ, Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt]
    rw [hsign, show |s.im| * |s.arg| - π / 2 * |s.im| = -(|s.im| * θ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hpos.le hθ_nonneg), hθ_eq]
    have harctan : Real.arctan (s.re / |s.im|) ≤ s.re / |s.im| := by
      have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (s.re / |s.im|),
          HasDerivAt (fun u : ℝ ↦ u - Real.arctan u) (1 - 1 / (1 + x ^ 2)) x := fun x _ ↦
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      have hmono : MonotoneOn (fun u : ℝ ↦ u - Real.arctan u) (Set.Icc 0 (s.re / |s.im|)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ ↦ (continuousAt_id.sub Real.continuous_arctan.continuousAt).continuousWithinAt)
          (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [(hderiv x (interior_subset hx)).deriv, one_div]
        have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
        linarith
      have h0 := hmono (Set.left_mem_Icc.mpr (div_pos hre hpos).le)
        (Set.right_mem_Icc.mpr (div_pos hre hpos).le) (div_pos hre hpos).le
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    calc |s.im| * Real.arctan (s.re / |s.im|) ≤ |s.im| * (s.re / |s.im|) :=
            mul_le_mul_of_nonneg_left harctan hpos.le
      _ = s.re := mul_div_cancel₀ s.re hpos.ne'

lemma norm_Gamma_re_half_le {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * rexp (-π * |s.im| / 2) := by
  have hconj : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs]; norm_num
    · simp
  have hrefl : Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) =
      (π : ℂ) / Complex.sin ((π : ℂ) * s) := by
    rw [← Complex.Gamma_conj, ← hconj, Complex.Gamma_mul_Gamma_one_sub]
  have hsin_eq : Complex.sin ((π : ℂ) * s) = (Real.cosh (π * s.im) : ℂ) := by
    have hs_eq : (π : ℂ) * s = (π : ℂ) / 2 + ((π * s.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [hs]; ring
      · simp
    rw [hs_eq, add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_pos : 0 < Real.cosh (π * s.im) := Real.cosh_pos _
  have hcosh_ge : rexp (π * |s.im|) / 2 ≤ Real.cosh (π * s.im) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 s.im with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * s.im))]
    · rw [abs_of_neg h, mul_neg]; linarith [Real.exp_pos (π * s.im)]
  have hsq : ‖Complex.Gamma s‖ ^ 2 ≤ 2 * π * rexp (-π * |s.im|) := by
    have hn : ‖Complex.Gamma s‖ ^ 2 = ‖Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s)‖ := by
      rw [norm_mul, Complex.norm_conj, sq]
    rw [hn, hrefl, hsin_eq, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le]
    calc π / Real.cosh (π * s.im) ≤ π / (rexp (π * |s.im|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
      _ = 2 * π * rexp (-π * |s.im|) := by
          rw [show -π * |s.im| = -(π * |s.im|) by ring, Real.exp_neg, div_div_eq_mul_div,
            div_eq_mul_inv]
          ring
  have hrhs : (√(2 * π) * rexp (-π * |s.im| / 2)) ^ 2 = 2 * π * rexp (-π * |s.im|) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
    congr 2; ring
  have hnn : 0 ≤ √(2 * π) * rexp (-π * |s.im| / 2) := by positivity
  nlinarith [norm_nonneg (Complex.Gamma s)]

lemma norm_Gamma_re_three_halves_le {s : ℂ} (hs : s.re = 3 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * (1 + |s.im|) * rexp (-π * |s.im| / 2) := by
  have hsm1_re : (s - 1).re = 1 / 2 := by simp [hs]; norm_num
  have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hsm1_re, zero_re] at this; norm_num at this
  have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using Complex.Gamma_add_one (s - 1) hsm1_ne
  have hnorm_sm1 : ‖s - 1‖ ≤ 1 + |s.im| := by
    have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
    rw [hsm1_re, abs_of_nonneg (by norm_num)] at h1
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have hhalf := norm_Gamma_re_half_le hsm1_re
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at hhalf
  rw [hrec, norm_mul]
  calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
      ≤ (1 + |s.im|) * (√(2 * π) * rexp (-π * |s.im| / 2)) := by gcongr
    _ = √(2 * π) * (1 + |s.im|) * rexp (-π * |s.im| / 2) := by ring

lemma norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
  simp

lemma exists_norm_Gamma_le_on_base_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
  set f : ℂ → ℂ := fun s ↦
    Complex.Gamma s * cexp (-(s - 1 / 2) * Complex.log (s + 1))
  have hlog_re : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      (-(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 - 5 ≤
        (-(s - 1 / 2) * Complex.log (s + 1)).re ∧
      (-(s - 1 / 2) * Complex.log (s + 1)).re ≤
        -(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 + 5) := by
    intro s hs_lo hs_hi
    set w : ℂ := s + 1
    have hw_re : w.re = s.re + 1 := by simp [w]
    have hw_im : w.im = s.im := by simp [w]
    have hw_re_pos : 0 < w.re := by linarith
    have hre_calc : (-(s - 1 / 2) * Complex.log w).re =
        -(s.re - 1 / 2) * Real.log ‖w‖ + s.im * w.arg := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.neg_im, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.log_re, Complex.log_im]
      ring
    rw [hre_calc]
    have harg := im_mul_arg_sub_pi_div_two_abs_le hw_re_pos
    rw [hw_im, hw_re] at harg
    have harg_b := abs_le.mp harg
    have hnorm_lo : (1 + |s.im|) / 2 ≤ ‖w‖ := by
      have h1 : (1 : ℝ) ≤ ‖w‖ := by
        calc (1 : ℝ) ≤ w.re := by linarith
          _ ≤ |w.re| := le_abs_self _
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h2 : |s.im| ≤ ‖w‖ := by rw [← hw_im]; exact Complex.abs_im_le_norm w
      linarith
    have hnorm_pos : 0 < ‖w‖ := by linarith [abs_nonneg s.im]
    have hnorm_hi : ‖w‖ ≤ 3 * (1 + |s.im|) := by
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hw_re_pos, hw_re, hw_im] at h1
      linarith [abs_nonneg s.im]
    have hlog_lo : Real.log (1 + |s.im|) - Real.log 2 ≤ Real.log ‖w‖ := by
      have h := Real.log_le_log (by positivity) hnorm_lo
      rwa [Real.log_div (by positivity) two_ne_zero] at h
    have hlog_hi : Real.log ‖w‖ ≤ Real.log (1 + |s.im|) + Real.log 3 := by
      have h := Real.log_le_log hnorm_pos hnorm_hi
      rw [Real.log_mul (by norm_num) (by positivity)] at h
      linarith
    have hlog2 : Real.log 2 ≤ 2 := by
      have : (2 : ℝ) ≤ rexp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log zero_lt_two this
    have hlog3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ rexp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    have hc_nn : 0 ≤ s.re - 1 / 2 := by linarith
    have hc_le : s.re - 1 / 2 ≤ 1 := by linarith
    constructor <;> nlinarith [Real.log_pos one_lt_two, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hf_diff : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) := by
    have hdiff_strip : DifferentiableOn ℂ f (Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2)) := by
      intro s hs
      have hs_re : (1 / 2 : ℝ) ≤ s.re := hs.1
      have hG : DifferentiableAt ℂ Complex.Gamma s :=
        Complex.differentiableAt_Gamma s fun m hm ↦ by
          have := congrArg Complex.re hm
          simp only [Complex.neg_re, Complex.natCast_re] at this
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hsp : s + 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith)
      have hL : DifferentiableAt ℂ (fun z ↦ Complex.log (z + 1)) s :=
        (Complex.hasDerivAt_log hsp).differentiableAt.comp s (differentiableAt_id.add_const 1)
      have hE : DifferentiableAt ℂ (fun z ↦ cexp (-(z - 1 / 2) * Complex.log (z + 1))) s :=
        ((differentiableAt_id.sub_const (1 / 2 : ℂ)).neg.mul hL).cexp
      exact (hG.mul hE).differentiableWithinAt
    have hcl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) ⊆
        Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2) :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    exact ⟨hdiff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
      hdiff_strip.continuousOn.mono hcl⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn
    (f := Real.Gamma) fun x hx ↦
      (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  have hB : ∃ c < π / (3 / 2 - 1 / 2), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2))]
        fun z ↦ rexp (B * rexp (c * |z.im|)) := by
    refine ⟨1, by rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, div_one]; linarith [Real.two_le_pi],
      π / 2, Asymptotics.IsBigO.of_bound (max M₀ 0 * rexp 5) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards with z hz
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := hz.1.le
    have hz_hi : z.re ≤ 3 / 2 := hz.2.le
    have hG : ‖Complex.Gamma z‖ ≤ max M₀ 0 := by
      have h1 := norm_Gamma_le_real_Gamma (by linarith : 0 < z.re)
      have h2 := hM₀ z.re ⟨hz_lo, hz_hi⟩
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le] at h2
      exact h1.trans (h2.trans (le_max_left _ _))
    have hE : ‖cexp (-(z - 1 / 2) * Complex.log (z + 1))‖ ≤
        rexp 5 * rexp (π / 2 * rexp (1 * |z.im|)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre_hi := (hlog_re z hz_lo hz_hi).2
      have hlog_nn : 0 ≤ Real.log (1 + |z.im|) := Real.log_nonneg (by linarith [abs_nonneg z.im])
      have hexp_ge : |z.im| ≤ rexp (1 * |z.im|) := by
        rw [one_mul]; linarith [Real.add_one_le_exp |z.im|]
      have hterm_nn : 0 ≤ (z.re - 1 / 2) * Real.log (1 + |z.im|) :=
        mul_nonneg (by linarith) hlog_nn
      nlinarith [Real.pi_pos]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [f]
    rw [norm_mul]
    calc ‖Complex.Gamma z‖ * ‖cexp (-(z - 1 / 2) * Complex.log (z + 1))‖
        ≤ max M₀ 0 * (rexp 5 * rexp (π / 2 * rexp (1 * |z.im|))) := by gcongr
      _ = max M₀ 0 * rexp 5 * rexp (π / 2 * rexp (1 * |z.im|)) := by ring
  set C₀ : ℝ := √(2 * π) * rexp 5
  have hleft : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_half_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, sub_self, neg_zero, zero_mul, zero_add] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    calc ‖Complex.Gamma z‖ * rexp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * rexp (-π * |z.im| / 2)) * rexp (π * |z.im| / 2 + 5) := by
          gcongr
      _ = C₀ * (rexp (-π * |z.im| / 2) * rexp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [Real.exp_add]; ring
      _ = C₀ := by
          rw [← Real.exp_add, show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  have hright : ∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_three_halves_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, neg_one_mul] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    have hpow : rexp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) =
        (1 + |z.im|)⁻¹ * rexp (π * |z.im| / 2) * rexp 5 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    calc ‖Complex.Gamma z‖ * rexp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * (1 + |z.im|) * rexp (-π * |z.im| / 2)) *
            rexp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) := by gcongr
      _ = C₀ * ((1 + |z.im|) * (1 + |z.im|)⁻¹) *
            (rexp (-π * |z.im| / 2) * rexp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [hpow]; ring
      _ = C₀ := by
          rw [mul_inv_cancel₀ (by positivity), ← Real.exp_add,
            show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring, Real.exp_zero, mul_one, mul_one]
  refine ⟨C₀ * rexp 5, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hmid := PhragmenLindelof.vertical_strip hf_diff hB hleft hright hs_lo hs_hi
  have hrecover : Complex.Gamma s = f s * cexp ((s - 1 / 2) * Complex.log (s + 1)) := by
    dsimp only [f]
    rw [mul_assoc, ← Complex.exp_add, show -(s - 1 / 2) * Complex.log (s + 1) +
      (s - 1 / 2) * Complex.log (s + 1) = 0 by ring, Complex.exp_zero, mul_one]
  have hre_lo := (hlog_re s hs_lo hs_hi).1
  have hre_pos : ((s - 1 / 2) * Complex.log (s + 1)).re ≤
      (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 := by
    have : ((s - 1 / 2) * Complex.log (s + 1)).re = -(-(s - 1 / 2) * Complex.log (s + 1)).re := by
      rw [← Complex.neg_re, neg_mul, neg_neg]
    linarith
  rw [hrecover, norm_mul, Complex.norm_exp]
  have hpow : rexp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) =
      rexp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
    rw [show (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 =
      5 + (s.re - 1 / 2) * Real.log (1 + |s.im|) + (-π * |s.im| / 2) by ring,
      Real.exp_add, Real.exp_add, mul_comm (s.re - 1 / 2),
      ← Real.rpow_def_of_pos (by positivity)]
  calc ‖f s‖ * rexp ((s - 1 / 2) * Complex.log (s + 1)).re
      ≤ C₀ * rexp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) := by
        gcongr
    _ = C₀ * rexp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
        rw [hpow]; ring

end HuxleyRZ

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2

open Complex Filter Set MeasureTheory

lemma eventually_log_sq_le_two_self :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ 2 ≤ 2 * T := by
  have hLittle := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hLittle.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with T hLog hT1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT1),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hLog
  calc
    (Real.log T) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ (Real.log_nonneg hT1) hLog 2
    _ = T ^ ((1 / 2 : ℝ) * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ = T := by norm_num
    _ ≤ 2 * T := by linarith

lemma decay_le_one (u : ℝ) : (1 + |u|) * Real.exp (-Real.pi * |u| / 2) ≤ 1 := by
  have h1 : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  have h2 : 0 ≤ Real.exp (-Real.pi * |u| / 2) := (Real.exp_pos _).le
  calc (1 + |u|) * Real.exp (-Real.pi * |u| / 2)
      ≤ Real.exp |u| * Real.exp (-Real.pi * |u| / 2) := mul_le_mul_of_nonneg_right h1 h2
    _ = Real.exp (|u| + -Real.pi * |u| / 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, abs_nonneg u])
    _ = 1 := Real.exp_zero

lemma gamma_bound (q : ℝ) (hq : 1 / 2 < q) : ∃ C : ℝ, 0 < C ∧ ∀ σ u : ℝ, q ≤ σ → σ ≤ 1 →
    ‖Complex.Gamma ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖ ≤
      C * ((1 + |u|) * Real.exp (-Real.pi * |u| / 2)) := by
  obtain ⟨C, hC, hb⟩ := HuxleyRZ.exists_norm_Gamma_le_on_base_strip
  have hq0 : 0 < q - 1 / 2 := by linarith
  refine ⟨C / (q - 1 / 2), div_pos hC hq0, ?_⟩
  intro σ u hσ hσ1
  set s : ℂ := (1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ) with hs
  have hre : s.re = 1 / 2 - σ := by simp [hs]
  have him : s.im = u := by simp [hs]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
  have hre1 : (s + 1).re = 3 / 2 - σ := by rw [Complex.add_re, Complex.one_re, hre]; ring
  have him1 : (s + 1).im = u := by rw [Complex.add_im, Complex.one_im, him]; ring
  have h1 := hb (s + 1) (by rw [hre1]; linarith) (by rw [hre1]; linarith)
  rw [hre1, him1] at h1
  have hpow : (1 + |u|) ^ (3 / 2 - σ - 1 / 2) ≤ 1 + |u| := by
    calc (1 + |u|) ^ (3 / 2 - σ - 1 / 2) ≤ (1 + |u|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u]) (by linarith)
      _ = 1 + |u| := Real.rpow_one _
  have hgam : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hnorm : q - 1 / 2 ≤ ‖s‖ := by
    calc q - 1 / 2 ≤ |s.re| := by rw [hre, abs_of_neg (by linarith)]; linarith
      _ ≤ ‖s‖ := Complex.abs_re_le_norm s
  have hE : 0 ≤ Real.exp (-Real.pi * |u| / 2) := (Real.exp_pos _).le
  have hmain : (q - 1 / 2) * ‖Complex.Gamma s‖ ≤ C * ((1 + |u|) * Real.exp (-Real.pi * |u| / 2)) := by
    calc (q - 1 / 2) * ‖Complex.Gamma s‖ ≤ ‖s‖ * ‖Complex.Gamma s‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖Complex.Gamma (s + 1)‖ := by rw [hgam, norm_mul]
      _ ≤ C * (1 + |u|) ^ (3 / 2 - σ - 1 / 2) * Real.exp (-Real.pi * |u| / 2) := h1
      _ ≤ C * (1 + |u|) * Real.exp (-Real.pi * |u| / 2) := by gcongr
      _ = C * ((1 + |u|) * Real.exp (-Real.pi * |u| / 2)) := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
  linarith

lemma zeta_crit_bound : ∃ Cz : ℝ, 0 < Cz ∧ ∀ t : ℝ,
    ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ≤ Cz * (1 + |t|) ^ 2 := by
  have hcont : Continuous (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have h8 : (8 : ℝ) ≤ max M 8 := le_max_right _ _
  have hM8 : M ≤ max M 8 := le_max_left _ _
  refine ⟨max M 8 + 1, by linarith, ?_⟩
  intro t
  have h1 : 1 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  by_cases ht : |t| ≤ 1
  · have hb := hM t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    calc ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ≤ M := hb
      _ ≤ max M 8 + 1 := by linarith
      _ ≤ (max M 8 + 1) * (1 + |t|) ^ 2 := le_mul_of_one_le_right (by linarith) h1
  · replace ht : 1 < |t| := lt_of_not_ge ht
    set s : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ) with hs
    have hre : s.re = 1 / 2 := by simp [hs]
    have him : s.im = t := by simp [hs]
    have hs1 : 1 ≤ ‖s - 1‖ := by
      calc (1 : ℝ) ≤ |t| := ht.le
        _ = |(s - 1).im| := by rw [Complex.sub_im, Complex.one_im, him, sub_zero]
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have hns : ‖s‖ ≤ 1 + |t| := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = 1 / 2 + |t| := by rw [hre, him]; norm_num
        _ ≤ 1 + |t| := by linarith
    have hz := ZetaPolyGrowth.norm_riemannZeta_le_sq s (by rw [hre]) hs1
    calc ‖riemannZeta s‖ ≤ 2 * (1 + ‖s‖) ^ 2 := hz
      _ ≤ 2 * (2 * (1 + |t|)) ^ 2 := by
          gcongr
          linarith [abs_nonneg t]
      _ = 8 * (1 + |t|) ^ 2 := by ring
      _ ≤ (max M 8 + 1) * (1 + |t|) ^ 2 := by gcongr; linarith

lemma moll_bound (X : ℕ) (t : ℝ) :
    ‖∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℂ) *
        (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ≤ X := by
  calc _ ≤ ∑ d ∈ Finset.Icc 1 X, ‖(ArithmeticFunction.moebius d : ℂ) *
        (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdpos : 0 < d := hd1
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hdpos]
        have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hp : (d : ℝ) ^ ((-((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re) ≤ 1 := by
          apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd1)
          norm_num
        calc _ ≤ 1 * 1 := mul_le_mul hmu hp (by positivity) zero_le_one
          _ = 1 := one_mul 1
    _ = X := by simp

lemma int_bound (F : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b)
    (hC : ∀ u ∈ Set.Ioc a b, ‖F u‖ ≤ C) : (∫ u in a..b, F u) ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => hC x (by rwa [Set.uIoc_of_le hab] at hx))
  rw [abs_of_nonneg (by linarith)] at h
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2

open OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1.H2
  intro q hq _hq7
  have hqR : (1 / 2 : ℝ) < (q : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at h
    linarith
  obtain ⟨CG, hCG, hG⟩ := gamma_bound (q : ℝ) hqR
  obtain ⟨Cz, hCz, hZ⟩ := zeta_crit_bound
  refine ⟨⟨CG, hCG, fun σ u h1 h2 => (hG σ u h1 h2).trans ?_⟩, ?_⟩
  · calc CG * ((1 + |u|) * Real.exp (-Real.pi * |u| / 2)) ≤ CG * 1 :=
          mul_le_mul_of_nonneg_left (decay_le_one u) hCG.le
      _ = CG := mul_one _
  intro ε hε
  set B : ℝ := 600 * Cz * CG with hB
  have hTend : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hEv : ∀ᶠ T : ℝ in Filter.atTop, (Real.log T) ^ 2 ≤ 2 * T ∧ 6 ≤ Real.log T ∧
      B / ε ≤ T ∧ 1 ≤ T := by
    filter_upwards [eventually_log_sq_le_two_self, Real.tendsto_log_atTop.eventually_ge_atTop 6,
      Filter.eventually_ge_atTop (B / ε), Filter.eventually_ge_atTop 1] with T h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hTend.eventually hEv)
  refine ⟨K, fun k hk σ γ hσ hσ1 hγ1 hγ2 => ?_⟩
  have hk' : (Real.log ((2 : ℝ) ^ k)) ^ 2 ≤ 2 * (2 : ℝ) ^ k ∧ 6 ≤ Real.log ((2 : ℝ) ^ k) ∧
      B / ε ≤ (2 : ℝ) ^ k ∧ 1 ≤ (2 : ℝ) ^ k := hK k hk
  have hpk : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  rw [hpk] at hγ2
  obtain ⟨hL2T, hlog6, hTB, hT1⟩ := hk'
  set T : ℝ := (2 : ℝ) ^ k with hTdef
  set L : ℝ := (Real.log T) ^ 2 with hLdef
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  have hL0 : 0 < L := by rw [hLdef]; nlinarith
  set E : ℝ := Real.exp (-L) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hσR : (q : ℝ) ≤ σ := hσ
  have hpt : ∀ u : ℝ, L ≤ |u| → |u| ≤ 2 * T →
      ‖‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ)) *
            (∑ d ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊,
              (ArithmeticFunction.moebius d : ℂ) *
                (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ))))‖ *
            ‖Complex.Gamma ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖‖ ≤
        150 * Cz * CG * T ^ 4 * E := by
    intro u hLu hu2
    rw [Real.norm_of_nonneg (by positivity), norm_mul]
    have hγabs : |γ| ≤ 2 * T := by rw [abs_of_pos (by linarith)]; exact hγ2
    have ht : |γ + u| ≤ 4 * T := by linarith [abs_add_le γ u]
    have hz : ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ))‖ ≤ Cz * (25 * T ^ 2) := by
      refine (hZ (γ + u)).trans (mul_le_mul_of_nonneg_left ?_ hCz.le)
      calc (1 + |γ + u|) ^ 2 ≤ (5 * T) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 25 * T ^ 2 := by ring
    have hTr : T ^ (1 / 100 : ℝ) ≤ T := by
      calc T ^ (1 / 100 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        _ = T := Real.rpow_one T
    have hm : ‖∑ d ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊,
              (ArithmeticFunction.moebius d : ℂ) *
                (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ)))‖ ≤ 2 * T := by
      refine (moll_bound _ (γ + u)).trans ?_
      refine (Nat.floor_le (by positivity)).trans ?_
      linarith
    have hexp : Real.exp (-Real.pi * |u| / 2) ≤ E :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, abs_nonneg u])
    have hg : ‖Complex.Gamma ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖ ≤ CG * (3 * T * E) := by
      refine (hG σ u hσR hσ1).trans (mul_le_mul_of_nonneg_left ?_ hCG.le)
      exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    calc ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ))‖ *
          ‖∑ d ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊,
              (ArithmeticFunction.moebius d : ℂ) *
                (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * ((γ + u : ℝ) : ℂ)))‖ *
          ‖Complex.Gamma ((1 / 2 : ℂ) - (σ : ℂ) + Complex.I * (u : ℂ))‖
        ≤ (Cz * (25 * T ^ 2)) * (2 * T) * (CG * (3 * T * E)) := by gcongr
      _ = 150 * Cz * CG * T ^ 4 * E := by ring
  have hle1 : -2 * T ≤ -L := by linarith
  have hle2 : L ≤ 2 * T := hL2T
  have hpf0 : 0 ≤ T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) := by positivity
  have hpf1 : T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hT1 (by nlinarith)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (int_bound _ _ _ (150 * Cz * CG * T ^ 4 * E) hle1 ?_)
    (int_bound _ _ _ (150 * Cz * CG * T ^ 4 * E) hle2 ?_)) hpf0).trans ?_
  · intro u hu
    have hu0 : u < 0 := by linarith [hu.2]
    exact hpt u (by rw [abs_of_neg hu0]; linarith [hu.2]) (by rw [abs_of_neg hu0]; linarith [hu.1])
  · intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    exact hpt u (by rw [abs_of_pos hu0]; linarith [hu.1]) (by rw [abs_of_pos hu0]; linarith [hu.2])
  have hA0 : 0 ≤ 150 * Cz * CG * T ^ 4 * E := by positivity
  have hD0 : 0 ≤ 150 * Cz * CG * T ^ 4 * E * (-L - -2 * T) +
      150 * Cz * CG * T ^ 4 * E * (2 * T - L) := by
    have := mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ -L - -2 * T)
    have := mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ 2 * T - L)
    linarith
  have hBeq : B * (T ^ 5 * E) = 4 * (150 * Cz * CG * T ^ 4 * E) * T := by rw [hB]; ring
  have hDle : 150 * Cz * CG * T ^ 4 * E * (-L - -2 * T) +
      150 * Cz * CG * T ^ 4 * E * (2 * T - L) ≤ B * (T ^ 5 * E) := by
    rw [hBeq]; nlinarith [mul_nonneg hA0 hL0.le]
  have hT6 : T ^ 6 ≤ Real.exp L := by
    calc T ^ 6 = Real.exp (Real.log T) ^ 6 := by rw [Real.exp_log hTpos]
      _ = Real.exp (((6 : ℕ) : ℝ) * Real.log T) := (Real.exp_nat_mul _ 6).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by rw [hLdef]; push_cast; nlinarith)
  have hEL : E * Real.exp L = 1 := by
    rw [hEdef, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hT5E : T ^ 5 * E ≤ 1 / T := by
    rw [le_div_iff₀ hTpos]
    calc T ^ 5 * E * T = T ^ 6 * E := by ring
      _ ≤ Real.exp L * E := mul_le_mul_of_nonneg_right hT6 hE0.le
      _ = 1 := by rw [mul_comm]; exact hEL
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBT : B * (1 / T) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ hTpos]
    rw [div_le_iff₀ hε] at hTB
    linarith
  calc T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) * (150 * Cz * CG * T ^ 4 * E * (-L - -2 * T) +
      150 * Cz * CG * T ^ 4 * E * (2 * T - L))
      ≤ 1 * (150 * Cz * CG * T ^ 4 * E * (-L - -2 * T) +
      150 * Cz * CG * T ^ 4 * E * (2 * T - L)) := mul_le_mul_of_nonneg_right hpf1 hD0
    _ ≤ B * (T ^ 5 * E) := by rw [one_mul]; exact hDle
    _ ≤ B * (1 / T) := mul_le_mul_of_nonneg_left hT5E hB0
    _ ≤ ε := hBT
