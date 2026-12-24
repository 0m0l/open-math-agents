import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H4

open Complex Filter Set MeasureTheory Asymptotics Finset
open scoped BigOperators Topology ArithmeticFunction.Moebius ComplexOrder


-- Use the Mellin integral of the fractional part to bound zeta.
set_option maxHeartbeats 1200000 in
private theorem norm_zeta_critical {s : ℂ} (hs : s.re = 1 / 2) :
    ‖riemannZeta s‖ ≤ 6 * ‖s‖ := by
  have hre : (1 / 4 : ℝ) ≤ s.re := by linarith
  let ker : ℝ → ℂ := fun x => if 1 < x then ((Int.fract x : ℝ) : ℂ) else 0
  have hKerNorm : ∀ x : ℝ, ‖ker x‖ ≤ 1 := by
    intro x
    dsimp [ker]
    split_ifs with hx
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      exact (Int.fract_lt_one x).le
    · simp
  have hKerMeas : Measurable ker :=
    Measurable.ite measurableSet_Ioi (Complex.measurable_ofReal.comp measurable_fract) measurable_const
  have hKerLoc : LocallyIntegrableOn ker (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k _hk hkCompact
    exact IntegrableOn.of_bound hkCompact.measure_lt_top hKerMeas.aestronglyMeasurable.restrict 1
      (Filter.Eventually.of_forall hKerNorm)
  have hKerTop : ker =O[atTop] (fun x : ℝ => x ^ (0 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _hx
    rw [Real.rpow_zero, norm_one, one_mul]
    exact hKerNorm x
  have hKerZero : ∀ b : ℝ, ker =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
    intro b
    apply IsBigO.of_bound 1
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hle : ¬ 1 < x := not_lt.mpr hx.2.le
    dsimp [ker]
    rw [if_neg hle, norm_zero]
    positivity
  let rem : ℂ → ℂ := fun z => mellin ker (-z)
  have hMellinConv : ∀ {z : ℂ}, 0 < z.re → MellinConvergent ker (-z) := by
    intro z hz
    exact mellinConvergent_of_isBigO_rpow (a := 0) (b := -z.re - 1)
      hKerLoc (by simpa using hKerTop) (by simpa using hz) (hKerZero (-z.re - 1)) (by simp)
  have hRemDiff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ rem z := by
    intro z hz
    have hM : DifferentiableAt ℂ (mellin ker) (-z) :=
      mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -z.re - 1)
        hKerLoc (by simpa using hKerTop) (by simpa using hz) (hKerZero (-z.re - 1)) (by simp)
    exact hM.comp z (hasDerivAt_neg z).differentiableAt
  have hRemIntEq : ∀ {z : ℂ}, 0 < z.re →
      rem z = ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
    intro z hz
    let F : ℝ → ℂ := fun t => (t : ℂ) ^ (-z - 1) * ker t
    have hF : IntegrableOn F (Ioi (0 : ℝ)) := by
      simpa [MellinConvergent, F, smul_eq_mul] using hMellinConv hz
    have hFleft : IntegrableOn F (Ioc (0 : ℝ) 1) :=
      hF.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))
    have hFright : IntegrableOn F (Ioi (1 : ℝ)) :=
      hF.mono_set (Ioi_subset_Ioi (by norm_num))
    dsimp [rem]
    rw [mellin]
    change (∫ t in Ioi (0 : ℝ), F t) = _
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hFleft hFright]
    have hLeft : ∫ t in Ioc (0 : ℝ) 1, F t = 0 := by
      rw [show (∫ t in Ioc (0 : ℝ) 1, F t) = ∫ _t in Ioc (0 : ℝ) 1, (0 : ℂ) by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp [F, ker]
        rw [if_neg (not_lt.mpr ht.2), mul_zero]]
      simp
    rw [hLeft, zero_add]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht1 : 1 < t := ht
    dsimp [F, ker]
    rw [if_pos ht1, mul_comm]
    congr 1; ring_nf
  have hRemIntegrand : ∀ {z : ℂ}, 0 < z.re →
      IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) := by
    intro z hz
    have hF : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z - 1) * ker t) (Ioi (0 : ℝ)) := by
      simpa [MellinConvergent, smul_eq_mul] using hMellinConv hz
    have hF' := hF.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))
    rw [integrableOn_congr_fun (s := Ioi (1 : ℝ))
      (g := fun t : ℝ => (t : ℂ) ^ (-z - 1) * ker t) (fun t ht => by
        have ht1 : 1 < t := ht
        dsimp [ker]
        rw [if_pos ht1, mul_comm]
        congr 1; ring_nf) measurableSet_Ioi]
    exact hF'
  let regZ : ℂ → ℂ := Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1
  let regA : ℂ → ℂ := fun z => z - z * (z - 1) * rem z
  have hRegZDiff : ∀ z : ℂ, DifferentiableAt ℂ regZ z := by
    intro z
    dsimp [regZ]
    by_cases hz : z = 1
    · subst z
      refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hbase : DifferentiableAt ℂ (fun u : ℂ => (u - 1) * riemannZeta u) w :=
          (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)
        apply hbase.congr_of_eventuallyEq
        filter_upwards [eventually_ne_nhds hw] with u hu
        simpa using Function.update_of_ne (f := fun u : ℂ => (u - 1) * riemannZeta u) (v := (1 : ℂ)) hu
      · rw [continuousAt_update_same]
        exact riemannZeta_residue_one
    · have hbase : DifferentiableAt ℂ (fun u : ℂ => (u - 1) * riemannZeta u) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)
      apply hbase.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with u hu
      simpa using Function.update_of_ne (f := fun u : ℂ => (u - 1) * riemannZeta u) (v := (1 : ℂ)) hu
  have hRegADiff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ regA z := by
    intro z hz
    dsimp [regA]
    exact differentiableAt_id.sub
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul (hRemDiff hz))
  have hSumBigO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards with n
    simp
  have hZetaGtOne : ∀ {z : ℂ}, 1 < z.re → riemannZeta z = z * (1 / (z - 1) - rem z) := by
    intro z hz
    have hSeries := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hz
      (LSeriesSummable_one_iff.mpr hz) hSumBigO
    rw [LSeries_one_eq_riemannZeta hz] at hSeries
    have hPower : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
    have hRemI := hRemIntegrand (zero_lt_one.trans hz)
    rw [hSeries]
    congr 1
    calc
      (∫ t in Ioi (1 : ℝ), (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1))) =
          ∫ t in Ioi (1 : ℝ),
            ((t : ℂ) ^ (-z) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        have hfloor : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
          have hf : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
            rw [natCast_floor_eq_intCast_floor (zero_le_one.trans ht.le)]
            linarith [Int.floor_add_fract t]
          exact_mod_cast hf
        have hsum1 : ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ) = (⌊t⌋₊ : ℂ) := by simp
        rw [hsum1, hfloor, sub_mul]
        congr 1
        have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ht))
        calc
          (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [cpow_one]
          _ = (t : ℂ) ^ ((1 : ℂ) + (-(z + 1))) := (cpow_add _ _ ht0).symm
          _ = (t : ℂ) ^ (-z) := by congr 1; ring
      _ = (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z)) -
          ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) :=
        integral_sub hPower hRemI
      _ = 1 / (z - 1) - rem z := by
        rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, hRemIntEq (zero_lt_one.trans hz)]
        simp only [ofReal_one, one_cpow]
        rw [show -z + 1 = -(z - 1) by ring, neg_div_neg_eq]
  have hrePos : 0 < s.re := lt_of_lt_of_le (by norm_num) hre
  have hs1 : s ≠ 1 := by
    intro h; subst s; norm_num at hs
  have hRegEq : regZ s = regA s := by
    let U : Set ℂ := {z | 0 < z.re}
    have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
    have hZD : DifferentiableOn ℂ regZ U := fun z _hz => (hRegZDiff z).differentiableWithinAt
    have hAD : DifferentiableOn ℂ regA U := fun z hz => (hRegADiff hz).differentiableWithinAt
    have hZAn : AnalyticOnNhd ℂ regZ U := hZD.analyticOnNhd hUOpen
    have hAAn : AnalyticOnNhd ℂ regA U := hAD.analyticOnNhd hUOpen
    have hEv : regZ =ᶠ[𝓝 (2 : ℂ)] regA := by
      have hOpen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [hOpen1.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
      have hz1 : z ≠ 1 := ne_of_apply_ne re (by simp; linarith)
      dsimp [regZ, regA]
      rw [Function.update_of_ne hz1, hZetaGtOne hz]
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hsub]
    exact hZAn.eqOn_of_preconnected_of_eventuallyEq hAAn
      (convex_halfSpace_re_gt 0).isPreconnected (by change (0 : ℝ) < 2; norm_num) hEv hrePos
  have hZetaS : riemannZeta s = s / (s - 1) - s * rem s := by
    dsimp [regZ, regA] at hRegEq
    rw [Function.update_of_ne hs1] at hRegEq
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub] at hRegEq ⊢
    linear_combination hRegEq
  have hRemNorm : ‖rem s‖ ≤ 4 := by
    have hInt := hRemIntegrand hrePos
    have hPow : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hLe : ‖rem s‖ ≤ 1 / s.re := by
      rw [hRemIntEq hrePos]
      calc
        ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
            ∫ t in Ioi (1 : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
          apply setIntegral_mono_on hInt.norm hPow measurableSet_Ioi
          intro t ht
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
            norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
          change Int.fract t * t ^ (-(s.re + 1)) ≤ t ^ (-s.re - 1)
          rw [show -(s.re + 1) = -s.re - 1 by ring]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Int.fract_lt_one t).le
        _ = 1 / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
          rw [show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
    exact hLe.trans ((div_le_iff₀ hrePos).2 (by nlinarith))
  have hDen : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
    refine le_trans ?_ (abs_re_le_norm (s - 1))
    rw [sub_re, one_re, hs]
    norm_num
  rw [hZetaS]
  calc
    ‖s / (s - 1) - s * rem s‖ ≤ ‖s / (s - 1)‖ + ‖s * rem s‖ := norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖rem s‖ := by rw [norm_div, norm_mul]
    _ ≤ ‖s‖ / (1 / 2) + ‖s‖ * 4 := by gcongr
    _ = 6 * ‖s‖ := by ring

private theorem norm_Gamma_le {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx0]
  simp

private theorem gamma_shift_bound (w : ℂ) (hw : w.im ≠ 0) (n : ℕ) :
    |w.im| ^ n * ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + (n : ℂ))‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have him : (w + (n : ℂ)).im = w.im := by simp
    have hne : w + (n : ℂ) ≠ 0 := by
      intro h
      exact hw (by simpa [him] using congrArg Complex.im h)
    have hnorm : |w.im| ≤ ‖w + (n : ℂ)‖ := by
      simpa only [him] using abs_im_le_norm (w + (n : ℂ))
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul, pow_succ']
    rw [mul_assoc]
    exact mul_le_mul hnorm ih (by positivity) (norm_nonneg _)

private theorem gamma_strip_bound :
    ∃ B > (0 : ℝ), ∀ w : ℂ, -(1 / 2 : ℝ) ≤ w.re → w.re < 0 → w.im ≠ 0 →
      ‖Complex.Gamma w‖ ≤ B / |w.im| ^ 4 := by
  have hcont : ContinuousOn Real.Gamma (Icc (7 / 2 : ℝ) 4) := by
    intro x hx
    exact (Real.differentiableAt_Gamma (fun n hn => by
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro w hlow hhigh him
  have hre : (w + (4 : ℂ)).re = w.re + 4 := by simp
  have hmem : (w + (4 : ℂ)).re ∈ Icc (7 / 2 : ℝ) 4 := by
    rw [hre]
    exact ⟨by linarith, by linarith⟩
  have hGamma := norm_Gamma_le (show 0 < (w + (4 : ℂ)).re by linarith [hmem.1])
  have hB' : Real.Gamma (w + (4 : ℂ)).re ≤ max 1 B :=
    (le_abs_self _).trans ((hB _ hmem).trans (le_max_right _ _))
  have h := (gamma_shift_bound w him 4).trans (hGamma.trans hB')
  exact (le_div_iff₀ (pow_pos (abs_pos.mpr him) _)).2 (by simpa [mul_comm] using h)

private theorem tail_bound {a C : ℝ} (ha : 0 < a) (f : ℝ → ℂ) (hf : Continuous f)
    (hb : ∀ u : ℝ, a < u → ‖f u‖ ≤ C * u ^ (-2 : ℝ)) :
    ‖(∫ u in Ioi a, f u)‖ ≤ C / a := by
  have hG : IntegrableOn (fun u : ℝ => C * u ^ (-2 : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul C
  have hF : IntegrableOn f (Ioi a) :=
    hG.mono' hf.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => hb u hu)
  calc
    ‖(∫ u in Ioi a, f u)‖ ≤ (∫ u in Ioi a, ‖f u‖) := norm_integral_le_integral_norm _
    _ ≤ (∫ u in Ioi a, C * u ^ (-2 : ℝ)) :=
      setIntegral_mono_on hF.norm hG measurableSet_Ioi hb
    _ = C / a := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
      norm_num [Real.rpow_neg ha.le, div_eq_mul_inv]

private theorem norm_mollifier_le (N : ℕ) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ d ∈ Finset.Icc 1 N,
      ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)‖ ≤ 1 := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hp : (d : ℝ) ^ (-s).re ≤ 1 := by
      rw [neg_re, hs]
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [norm_mul, ← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < d)]
    simpa using mul_le_mul hmu hp (by positivity) zero_le_one
  simpa using Finset.sum_le_sum hterm

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H4

open Complex Set MeasureTheory OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro q hq _hq7
  obtain ⟨B, hB, hGamma⟩ := gamma_strip_bound
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (30 * (36 * B)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨K, fun k hk z hqz hz1 hlo hhi => ?_⟩
  have hqR : (1 / 2 : ℝ) < (q : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at this
    linarith
  have hzhalf : (1 / 2 : ℝ) < z.re := hqR.trans_le hqz
  let T : ℝ := 2 ^ k
  let Y : ℝ := T ^ (1 / 2 : ℝ)
  let N : ℕ := ⌊2 * T ^ (1 / 100 : ℝ)⌋₊
  let s : ℝ → ℂ := fun u => (1 / 2 : ℂ) + Complex.I * ((z.im + u : ℝ) : ℂ)
  let w : ℝ → ℂ := fun u => (1 / 2 : ℂ) - (z.re : ℂ) + Complex.I * (u : ℂ)
  let M : ℝ → ℂ := fun u => ∑ d ∈ Finset.Icc 1 N,
    (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s u)
  let f : ℝ → ℂ := fun u =>
    (riemannZeta (s u) * M u) * Complex.Gamma (w u) * (Y : ℂ) ^ (w u)
  change ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ((∫ u in Iic (-2 * T), f u) + ∫ u in Ioi (2 * T), f u)‖ ≤ 1 / 30
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT : 0 < T := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hT _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hT1 (by norm_num)
  have hTlarge : 30 * (36 * B) ≤ T :=
    hK.le.trans (pow_le_pow_right₀ (by norm_num) hk)
  have hsr (u) : (s u).re = 1 / 2 := by simp [s]
  have hsi (u) : (s u).im = z.im + u := by simp [s]
  have hwr (u) : (w u).re = 1 / 2 - z.re := by simp [w]
  have hwi (u) : (w u).im = u := by simp [w]
  have hsc : Continuous s := by dsimp [s]; fun_prop
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hfc : Continuous f := by
    refine (Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_)) (hwc.const_cpow (Or.inl (ofReal_ne_zero.mpr hY.ne')))
    · refine continuous_iff_continuousAt.mpr fun u => ?_
      refine (differentiableAt_riemannZeta ?_).continuousAt.comp hsc.continuousAt
      intro h
      have hr := congrArg Complex.re h
      rw [hsr, one_re] at hr
      norm_num at hr
    · refine continuous_finsetSum _ fun d hd => ?_
      have hd0 : (d : ℂ) ≠ 0 := by
        have hd1 := (Finset.mem_Icc.mp hd).1
        exact_mod_cast (by omega : d ≠ 0)
      exact continuous_const.mul (hsc.neg.const_cpow (Or.inl hd0))
    · refine continuous_iff_continuousAt.mpr fun u => ?_
      refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp hwc.continuousAt
      intro n hn
      have hr := congrArg Complex.re hn
      simp only [hwr, neg_re, natCast_re] at hr
      by_cases hzero : n = 0
      · subst n
        simp at hr
        linarith
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
  have hzIm : 0 ≤ z.im := hT.le.trans hlo.le
  have hzIm' : z.im ≤ 2 * T := by
    simpa only [T, pow_succ, mul_comm] using hhi
  have hN : (N : ℝ) ≤ 2 * T := by
    have hp : T ^ (1 / 100 : ℝ) ≤ T := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1
        (by norm_num : (1 / 100 : ℝ) ≤ 1)
    exact (Nat.floor_le (by positivity)).trans (by gcongr)
  have hpoint (u : ℝ) (hu : 2 * T ≤ |u|) : ‖f u‖ ≤ (36 * B) / |u| ^ 2 := by
    have hu0 : 0 < |u| := by linarith
    have hNorm : ‖s u‖ ≤ 3 * |u| := by
      have hab : |z.im + u| ≤ |z.im| + |u| := abs_add_le _ _
      rw [abs_of_nonneg hzIm] at hab
      have hh := Complex.norm_le_abs_re_add_abs_im (s u)
      rw [hsr, hsi, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hh
      linarith
    have hZ : ‖riemannZeta (s u)‖ ≤ 18 * |u| := by
      have h := norm_zeta_critical (hsr u)
      linarith
    have hM : ‖M u‖ ≤ |u| := ((norm_mollifier_le N (hsr u)).trans hN).trans hu
    have hG : ‖Complex.Gamma (w u)‖ ≤ B / |u| ^ 4 := by
      rw [show |u| = |(w u).im| by rw [hwi]]
      exact hGamma (w u) (by rw [hwr]; linarith) (by rw [hwr]; linarith)
        (by rw [hwi]; exact abs_pos.mp hu0)
    have hP : ‖(Y : ℂ) ^ (w u)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos hY]
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hY1
        (show (w u).re ≤ 0 by rw [hwr]; linarith)
    dsimp only [f]
    simp only [norm_mul]
    calc
      _ ≤ (18 * |u|) * |u| * (B / |u| ^ 4) * 1 := by gcongr
      _ ≤ (36 * B) / |u| ^ 2 := by
        field_simp [hu0.ne']
        nlinarith
  have hboth (g : ℝ → ℂ) (hg : Continuous g)
      (hb : ∀ u : ℝ, 2 * T < u → ‖g u‖ ≤ (36 * B) / u ^ 2) :
      ‖(∫ u in Ioi (2 * T), g u)‖ ≤ (36 * B) / (2 * T) := by
    apply tail_bound (by positivity) g hg
    intro u hu
    have hu0 : 0 < u := by linarith
    simpa only [Real.rpow_neg hu0.le, Real.rpow_ofNat, div_eq_mul_inv] using hb u hu
  have hright := hboth f hfc fun u hu => by
    have hu0 : 0 ≤ u := by linarith
    simpa only [abs_of_nonneg hu0] using hpoint u (by simpa only [abs_of_nonneg hu0] using hu.le)
  have hleft := hboth (fun u => f (-u)) (hfc.comp continuous_neg) fun u hu => by
    have hu0 : 0 ≤ u := by linarith
    simpa only [abs_neg, abs_of_nonneg hu0] using
      hpoint (-u) (by simpa only [abs_neg, abs_of_nonneg hu0] using hu.le)
  rw [integral_comp_neg_Ioi] at hleft
  rw [show -(2 * T) = -2 * T by ring] at hleft
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  rw [norm_mul]
  calc
    _ ≤ 1 * (‖(∫ u in Iic (-2 * T), f u)‖ + ‖(∫ u in Ioi (2 * T), f u)‖) :=
      mul_le_mul hc (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((36 * B) / (2 * T) + (36 * B) / (2 * T)) := by gcongr
    _ = (36 * B) / T := by ring
    _ ≤ 1 / 30 := by rw [div_le_div_iff₀ hT (by norm_num)]; linarith
