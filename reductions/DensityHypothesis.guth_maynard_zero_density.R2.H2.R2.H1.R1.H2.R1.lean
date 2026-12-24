import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Two-part decomposition of the residual non-Type-I zero-density bound `R2.H2.R2.H1.R1.H2` (same statement and proof as `R1.H1.R1.H3.R1`).

Decomposes `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1.H2` into:
1. `H1`: mollified fourth-moment upper bound on `[0, 3 * T]` for `ζ(1/2 + it) * M_X(1/2 + it)`
   with `X = ⌊2 * T^(1/100)⌋₊`.
2. `H2`: Mellin zero-detection contour-shift inequality at residual zeros in `[q, 1] × (2^k, 2^(k+1)]`.

In `main`, Jensen local multiplicity and `1`-separated ordinate extraction combine `H1` and `H2`
via two applications of Cauchy-Schwarz and floor-injectivity of `1`-separated sets.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1

open Complex Filter Set MeasureTheory Asymptotics Finset
open scoped BigOperators Topology
section
open Complex Filter Set MeasureTheory Asymptotics Finset PhragmenLindelof MeromorphicOn
open scoped BigOperators Topology ArithmeticFunction.Moebius ComplexOrder
private theorem norm_riemannZeta_le_five_mul_norm {s : ℂ} (hre : (1 / 4 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 5 * ‖s‖ := by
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
    intro h; subst s; norm_num at him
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
  have hDen : 1 ≤ ‖s - 1‖ := (by simpa using him : 1 ≤ |(s - 1).im|).trans (abs_im_le_norm _)
  rw [hZetaS]
  calc
    ‖s / (s - 1) - s * rem s‖ ≤ ‖s / (s - 1)‖ + ‖s * rem s‖ := norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖rem s‖ := by rw [norm_div, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * 4 := by gcongr; exact div_le_self (norm_nonneg s) hDen
    _ = 5 * ‖s‖ := by ring

private theorem euler_product_lower_bound_2 (t : ℝ) :
    (0.6 : ℝ) ≤ ‖riemannZeta (2 + Complex.I * (t + 1 / 2))‖ := by
  let s : ℂ := 2 + Complex.I * (t + 1 / 2)
  have hsRe : s.re = 2 := by simp [s]
  have hs : 1 < s.re := by rw [hsRe]; norm_num
  have hprod :
      riemannZeta s * LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hnormprod := congrArg norm hprod
  rw [norm_mul, norm_one] at hnormprod
  have hSumM : LSeriesSummable (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hSumTwo : LSeriesSummable 1 (2 : ℂ) := LSeriesSummable_one_iff.mpr (by norm_num)
  have hM : ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ ≤ 5 / 3 := by
    rw [LSeries]
    calc
      ‖∑' n, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
          ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hSumM.norm
      _ ≤ ∑' n, ‖LSeries.term 1 (2 : ℂ) n‖ := by
        apply hSumM.norm.tsum_le_tsum _ hSumTwo.norm
        intro n
        have hmoeb : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ ‖(1 : ℂ)‖ := by
          rw [Complex.norm_intCast, norm_one]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        calc
          ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
              ‖LSeries.term 1 s n‖ := LSeries.norm_term_le s hmoeb
          _ = ‖LSeries.term 1 (2 : ℂ) n‖ := by
            rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsRe]; norm_num
      _ = (LSeries 1 (2 : ℂ)).re := by
        rw [LSeries, Complex.re_tsum hSumTwo]
        apply tsum_congr
        intro n
        have hn : (0 : ℂ) ≤ LSeries.term 1 (2 : ℝ) n := LSeries.term_nonneg (by simp) 2
        simpa using congrArg Complex.re (Complex.norm_of_nonneg' hn)
      _ = Real.pi ^ 2 / 6 := by
        rw [LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two]
        norm_cast
      _ ≤ 5 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hone : (1 : ℝ) ≤ ‖riemannZeta s‖ * (5 / 3) := by
    calc
      (1 : ℝ) = ‖riemannZeta s‖ *
          ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ := hnormprod.symm
      _ ≤ ‖riemannZeta s‖ * (5 / 3) := by gcongr
  change (0.6 : ℝ) ≤ ‖riemannZeta s‖
  nlinarith [norm_nonneg (riemannZeta s)]

private theorem zeta_jensen_sphere_bound (T t : ℝ) (hT : 8 ≤ T)
    (ht : t ∈ Set.Icc (T - 1) (2 * T)) :
    ∀ z ∈ Metric.sphere (2 + Complex.I * (t + 1 / 2)) (7 / 4),
      ‖riemannZeta z‖ ≤ 100 * T ^ (3 : ℝ) := by
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  let c : ℂ := 2 + Complex.I * (t + 1 / 2)
  have hzc : ‖z - c‖ = 7 / 4 := by simpa [c] using hz
  have hreDiff : |z.re - 2| ≤ 7 / 4 :=
    (by simp [c] : |z.re - 2| = |(z - c).re|).trans_le ((abs_re_le_norm _).trans_eq hzc)
  have himDiff : |z.im - (t + 1 / 2)| ≤ 7 / 4 :=
    (by simp [c] : |z.im - (t + 1 / 2)| = |(z - c).im|).trans_le ((abs_im_le_norm _).trans_eq hzc)
  have hre : (1 / 4 : ℝ) ≤ z.re := by linarith [(abs_le.mp hreDiff).1]
  have himPos : 1 ≤ z.im := by linarith [(abs_le.mp himDiff).1, ht.1]
  have him : 1 ≤ |z.im| := himPos.trans (le_abs_self z.im)
  have hcNorm : ‖c‖ ≤ t + 5 / 2 := by
    calc
      ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖Complex.I * ((t + 1 / 2 : ℝ) : ℂ)‖ := by
        simpa [c] using norm_add_le (2 : ℂ) (Complex.I * ((t + 1 / 2 : ℝ) : ℂ))
      _ = 2 + ‖((t + 1 / 2 : ℝ) : ℂ)‖ := by simp
      _ = 2 + |t + 1 / 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = t + 5 / 2 := by rw [abs_of_nonneg (by linarith [ht.1])]; ring
  have hzNorm : ‖z‖ ≤ 3 * T := by
    calc
      ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 7 / 4 + (t + 5 / 2) := by rw [hzc]; gcongr
      _ ≤ 3 * T := by linarith [ht.2]
  calc
    ‖riemannZeta z‖ ≤ 5 * ‖z‖ := norm_riemannZeta_le_five_mul_norm hre him
    _ ≤ 15 * T := by nlinarith [norm_nonneg z]
    _ ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      calc
        15 * T ≤ 100 * T := by nlinarith
        _ ≤ 100 * T * T ^ (2 : ℕ) := by nlinarith
        _ = 100 * T ^ (3 : ℕ) := by ring

private theorem finset_analyticOrder_le_finsum_divisor {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsCompact U) (hpre : IsPreconnected U)
    {c : ℂ} (hc : c ∈ U) (hcOrder : analyticOrderAt f c ≠ ⊤)
    (S : Finset ℂ) (hSU : ∀ u ∈ S, u ∈ U) :
    ((∑ u ∈ S, analyticOrderNatAt f u : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) := by
  let g : ℂ → ℝ := fun u => if u ∈ S then (analyticOrderNatAt f u : ℝ) else 0
  let d : ℂ → ℝ := fun u => (MeromorphicOn.divisor f U u : ℝ)
  have hgFin : Function.HasFiniteSupport g := by
    apply Set.Finite.subset S.finite_toSet
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu
    by_contra huS
    have huS' : u ∉ S := by simpa using huS
    exact hu (by simp [g, huS'])
  have hdFin : Function.HasFiniteSupport d := by
    refine ((MeromorphicOn.divisor f U).finiteSupport hU).subset ?_
    intro u hu
    simpa only [Function.mem_support, d, Int.cast_eq_zero, ne_eq] using hu
  have hgd : g ≤ d := by
    intro u
    by_cases huS : u ∈ S
    · have huU := hSU u huS
      have huOrder := hf.analyticOrderAt_ne_top_of_isPreconnected hpre hc huU hcOrder
      simp only [g, d, if_pos huS]
      rw [hf.divisor_apply huU, ← Nat.cast_analyticOrderNatAt huOrder]
      simp
    · simp only [g, if_neg huS]
      change 0 ≤ (MeromorphicOn.divisor f U u : ℝ)
      exact_mod_cast hf.divisor_nonneg u
  have hle := finsum_le_finsum' hgFin hdFin hgd
  have hgSum : ∑ᶠ u, g u = ∑ u ∈ S, g u :=
    finsum_eq_sum_of_support_subset g (by
      intro u hu
      simp only [Function.mem_support, ne_eq] at hu
      by_contra huS
      have huS' : u ∉ S := by simpa using huS
      exact hu (by simp [g, huS']))
  have hdSum : ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) = ∑ᶠ u, d u := by
    simpa [d] using map_finsum (Int.castRingHom ℝ) ((MeromorphicOn.divisor f U).finiteSupport hU)
  calc
    ((∑ u ∈ S, analyticOrderNatAt f u : ℕ) : ℝ) = ∑ u ∈ S, g u := by simp [g]
    _ = ∑ᶠ u, g u := hgSum.symm
    _ ≤ ∑ᶠ u, d u := hle
    _ = ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) := hdSum.symm

private theorem unit_bin_jensen_bound (σ T : ℝ) (S : Finset ℂ) (z : ℤ)
    (hσLower : 1 / 2 ≤ σ) (hT : 8 ≤ T)
    (hS : ∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) :
    ((∑ ρ ∈ S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
        analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) /
        Real.log ((7 / 4 : ℝ) / (8 / 5 : ℝ)) := by
  let B := S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1)
  by_cases hBEmpty : B = ∅
  · change ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ _
    rw [hBEmpty]
    simp only [Finset.sum_empty, Nat.cast_zero]
    have hLogDen : 0 < Real.log ((7 / 4 : ℝ) / (8 / 5 : ℝ)) := Real.log_pos (by norm_num)
    have hM : 1 ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      nlinarith
    exact div_nonneg (Real.log_nonneg (by norm_num at hM ⊢; nlinarith)) hLogDen.le
  · obtain ⟨ρ₀, hρ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBEmpty
    rcases Finset.mem_filter.mp hρ₀ with ⟨hρ₀S, hρ₀Bin⟩
    have hρ₀Rect := hS ρ₀ hρ₀S
    have hzRange : (z : ℝ) ∈ Set.Icc (T - 1) (2 * T) :=
      ⟨by linarith [hρ₀Rect.2.2.1, hρ₀Bin.2], by linarith [hρ₀Rect.2.2.2, hρ₀Bin.1]⟩
    let c : ℂ := 2 + Complex.I * (((z : ℝ) + 1 / 2 : ℝ) : ℂ)
    let U : Set ℂ := Metric.closedBall c (7 / 4 : ℝ)
    have hUAnalytic : AnalyticOnNhd ℂ riemannZeta U := by
      apply analyticOn_riemannZeta.mono
      intro w hw
      have hwNorm : ‖w - c‖ ≤ 7 / 4 := by simpa [U, Metric.mem_closedBall, dist_eq_norm] using hw
      have hwImDiff : |w.im - ((z : ℝ) + 1 / 2)| ≤ 7 / 4 :=
        (by simp [c] : |w.im - ((z : ℝ) + 1 / 2)| = |(w - c).im|).trans_le
          ((abs_im_le_norm _).trans hwNorm)
      have hwIm : 1 < w.im := by linarith [(abs_le.mp hwImDiff).1, hzRange.1]
      intro hwOne; subst w; norm_num at hwIm
    have hcLower : (0.6 : ℝ) ≤ ‖riemannZeta c‖ := by
      simpa [c] using euler_product_lower_bound_2 (z : ℝ)
    have hcNe : riemannZeta c ≠ 0 := by
      intro hcZero; rw [hcZero, norm_zero] at hcLower; norm_num at hcLower
    have hcOrder : analyticOrderAt riemannZeta c ≠ ⊤ := by
      rw [analyticOrderAt_eq_zero.mpr (Or.inr hcNe)]; exact ENat.natCast_ne_top 0
    let V : Set ℂ := Metric.closedBall c (8 / 5 : ℝ)
    have hBV : ∀ ρ ∈ B, ρ ∈ V := by
      intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨hρS, hρBin⟩
      have hρR := hS ρ hρS
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hreLower : -(3 / 2 : ℝ) ≤ (ρ - c).re := by norm_num [c]; linarith [hσLower, hρR.1]
      have hreUpper : (ρ - c).re ≤ 0 := by norm_num [c]; linarith [hρR.2.1]
      have himLower : -(1 / 2 : ℝ) ≤ (ρ - c).im := by norm_num [c]; linarith [hρBin.1]
      have himUpper : (ρ - c).im ≤ 1 / 2 := by norm_num [c]; linarith [hρBin.2]
      rw [mul_self_le_mul_self_iff (norm_nonneg _) (by norm_num),
        Complex.norm_mul_self_eq_normSq, normSq_apply]
      nlinarith [sq_nonneg ((ρ - c).re + 3 / 2), sq_nonneg ((ρ - c).im + 1 / 2),
        sq_nonneg ((ρ - c).im - 1 / 2)]
    have hVAnalytic : AnalyticOnNhd ℂ riemannZeta V :=
      hUAnalytic.mono (Metric.closedBall_subset_closedBall (by norm_num : (8 / 5 : ℝ) ≤ 7 / 4))
    have hcV : c ∈ V := by simp only [V, Metric.mem_closedBall, dist_self]; norm_num
    have hBridge := finset_analyticOrder_le_finsum_divisor hVAnalytic
      (isCompact_closedBall c (8 / 5 : ℝ)) (convex_closedBall c (8 / 5 : ℝ)).isPreconnected
      hcV hcOrder B hBV
    have hM : 1 ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      nlinarith
    have hUAnalyticAbs : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c |(7 / 4 : ℝ)|) := by
      simpa [U, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] using hUAnalytic
    have hJensen := hUAnalyticAbs.sum_divisor_le
      (r := (8 / 5 : ℝ)) (R := (7 / 4 : ℝ)) (M := 100 * T ^ (3 : ℝ))
      (by norm_num) (by norm_num) hM hcNe (fun w hw =>
        zeta_jensen_sphere_bound T (z : ℝ) hT hzRange w
          (by simpa [c, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] using hw))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)] at hJensen
    change ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ _
    refine hBridge.trans (le_trans (by simpa [c, V] using hJensen) ?_)
    have hLogDen : 0 < Real.log ((7 / 4 : ℝ) / (8 / 5 : ℝ)) := Real.log_pos (by norm_num)
    apply div_le_div_of_nonneg_right _ hLogDen.le
    have hMPos : 0 < 100 * T ^ (3 : ℕ) := by positivity
    have hcNormPos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr hcNe
    have hRatioLe : (100 * T ^ (3 : ℕ)) / ‖riemannZeta c‖ ≤ (100 * T ^ (3 : ℕ)) / (0.6 : ℝ) :=
      div_le_div_of_nonneg_left hMPos.le (by norm_num) hcLower
    exact Real.log_le_log (div_pos hMPos (by simpa [c] using hcNormPos))
      (by simpa [c] using hRatioLe)

private theorem local_multiplicity_bound_gen :
    ∃ CL TL : ℝ, 0 < CL ∧ Real.exp 2 ≤ TL ∧
      ∀ (σ T : ℝ) (S : Finset ℂ),
        1 / 2 ≤ σ → TL ≤ T →
        (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) →
        ∃ L : ℕ, (L : ℝ) ≤ CL * Real.log T ∧
          ∀ z : ℤ,
            ∑ ρ ∈ S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
              analyticOrderNatAt riemannZeta ρ ≤ L := by
  let D : ℝ := Real.log ((7 / 4 : ℝ) / (8 / 5 : ℝ))
  let K : ℝ := 100 / D
  have hD : 0 < D := Real.log_pos (by norm_num)
  have hK : 0 < K := div_pos (by norm_num) hD
  refine ⟨K + 1, max (Real.exp 2) 8, by linarith, le_max_left _ _, ?_⟩
  intro σ T S hσLower hT hS
  have hTExp : Real.exp 2 ≤ T := (le_max_left _ _).trans hT
  have hTEight : 8 ≤ T := (le_max_right _ _).trans hT
  have hTPos : 0 < T := by linarith
  have hLogTwo : 2 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 2) hTExp
  let L : ℕ := ⌈K * Real.log T⌉₊
  refine ⟨L, ?_, ?_⟩
  · have hCeil : (L : ℝ) < K * Real.log T + 1 := Nat.ceil_lt_add_one (mul_nonneg hK.le (by linarith))
    nlinarith
  · intro z
    have hRaw := unit_bin_jensen_bound σ T S z hσLower hTEight hS
    have hNum : Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) ≤ 100 * Real.log T := by
      have hConst := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 500 / 3 by norm_num)
      calc
        Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) =
            Real.log ((500 / 3 : ℝ) * T ^ (3 : ℝ)) := by congr 1; ring
        _ = Real.log (500 / 3 : ℝ) + Real.log (T ^ (3 : ℝ)) :=
          Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hTPos 3).ne'
        _ = Real.log (500 / 3 : ℝ) + 3 * Real.log T := by rw [Real.log_rpow hTPos]
        _ ≤ 100 * Real.log T := by nlinarith
    have hCount :
        ((∑ ρ ∈ S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
            analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ K * Real.log T := by
      calc
        _ ≤ Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) / D := by simpa [D] using hRaw
        _ ≤ (100 * Real.log T) / D := div_le_div_of_nonneg_right hNum hD.le
        _ = K * Real.log T := by dsimp [K]; field_simp
    exact_mod_cast hCount.trans (Nat.le_ceil (K * Real.log T))

private theorem weighted_separated_selection_gen
    (S : Finset ℝ) (weight : ℝ → ℕ) (L : ℕ)
    (hL : ∀ z : ℤ,
      ∑ t ∈ S.filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1), weight t ≤ L) :
    ∃ W ⊆ S, (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) ∧
      ∑ t ∈ S, weight t ≤ 2 * L * W.card := by
  classical
  let S_even := S.filter (fun t => Even ⌊t⌋)
  let S_odd := S.filter (fun t => Odd ⌊t⌋)
  have hDisjoint : Disjoint S_even S_odd := by
    rw [Finset.disjoint_filter]
    intro x _hx ⟨k, hk⟩ ⟨m, hm⟩; omega
  have hUnion : S_even ∪ S_odd = S := by
    ext a; dsimp [S_even, S_odd]; simp only [Finset.mem_union, Finset.mem_filter]
    have hParity : Even ⌊a⌋ ∨ Odd ⌊a⌋ := Int.even_or_odd ⌊a⌋; tauto
  have hHeavy :
      (∑ t ∈ S, weight t) ≤ 2 * (∑ t ∈ S_even, weight t) ∨
        (∑ t ∈ S, weight t) ≤ 2 * (∑ t ∈ S_odd, weight t) := by
    have hWSplit : (∑ t ∈ S_even, weight t) + (∑ t ∈ S_odd, weight t) = ∑ t ∈ S, weight t := by
      rw [← Finset.sum_union hDisjoint, hUnion]
    omega
  have hBinWeight : ∀ z : ℤ, ∑ t ∈ S.filter (fun u => ⌊u⌋ = z), weight t ≤ L := by
    intro z
    have hEq : S.filter (fun u => ⌊u⌋ = z) =
        S.filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1) := by
      ext a; simp only [Finset.mem_filter]; exact and_congr_right' Int.floor_eq_iff
    rw [hEq]; exact hL z
  let rep (A : Finset ℝ) (z : ℤ) : ℝ :=
    if h : (A.filter (fun t => ⌊t⌋ = z)).Nonempty then
      (A.filter (fun t => ⌊t⌋ = z)).max' h
    else 0
  let chooseBins (A : Finset ℝ) : Finset ℝ :=
    (A.image (fun t => ⌊t⌋)).image (rep A)
  have rep_mem (A : Finset ℝ) (z : ℤ) (hz : z ∈ A.image (fun t => ⌊t⌋)) : rep A z ∈ A := by
    dsimp [rep]
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    have hNE : (A.filter (fun u => ⌊u⌋ = ⌊t⌋)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
    rw [dif_pos hNE]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hNE)).1
  have rep_floor (A : Finset ℝ) (z : ℤ) (hz : z ∈ A.image (fun t => ⌊t⌋)) : ⌊rep A z⌋ = z := by
    dsimp [rep]
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    have hNE : (A.filter (fun u => ⌊u⌋ = ⌊t⌋)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
    rw [dif_pos hNE]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hNE)).2
  have chooseBins_subset (A : Finset ℝ) : chooseBins A ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact rep_mem A z hz
  have chooseBins_floor (A : Finset ℝ) :
      ∀ x ∈ chooseBins A, ⌊x⌋ ∈ A.image (fun t => ⌊t⌋) ∧ x = rep A ⌊x⌋ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    rw [rep_floor A z hz]
    exact ⟨hz, rfl⟩
  have chooseBins_card (A : Finset ℝ) :
      (chooseBins A).card = (A.image (fun t => ⌊t⌋)).card := by
    apply Finset.card_image_of_injOn
    intro z₁ hz₁ z₂ hz₂ hEq
    have h₁ := rep_floor A z₁ hz₁
    have h₂ := rep_floor A z₂ hz₂
    rw [hEq] at h₁
    exact h₁.symm.trans h₂
  have sep_of_parity (A : Finset ℝ)
      (hParity : (∀ x ∈ A, Even ⌊x⌋) ∨ (∀ x ∈ A, Odd ⌊x⌋)) :
      ∀ x ∈ chooseBins A, ∀ y ∈ chooseBins A, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    have hxD := chooseBins_floor A x hx
    have hyD := chooseBins_floor A y hy
    have hFlNe : ⌊x⌋ ≠ ⌊y⌋ := fun hEq => hxy (by rw [hxD.2, hyD.2, hEq])
    have hxM := chooseBins_subset A hx
    have hyM := chooseBins_subset A hy
    have hxB : (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
    have hyB : (⌊y⌋ : ℝ) ≤ y ∧ y < (⌊y⌋ : ℝ) + 1 := ⟨Int.floor_le y, Int.lt_floor_add_one y⟩
    rw [Real.dist_eq]
    by_cases hle : ⌊x⌋ ≤ ⌊y⌋
    · have hInt : 2 ≤ ⌊y⌋ - ⌊x⌋ := by
        rcases hParity with hE | hO
        · rcases hE x hxM with ⟨kx, hkx⟩; rcases hE y hyM with ⟨ky, hky⟩; omega
        · rcases hO x hxM with ⟨kx, hkx⟩; rcases hO y hyM with ⟨ky, hky⟩; omega
      have hReal : (2 : ℝ) ≤ (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) := by exact_mod_cast hInt
      rw [abs_sub_comm]
      exact (by linarith : 1 ≤ y - x).trans (le_abs_self _)
    · have hInt : 2 ≤ ⌊x⌋ - ⌊y⌋ := by
        rcases hParity with hE | hO
        · rcases hE x hxM with ⟨kx, hkx⟩; rcases hE y hyM with ⟨ky, hky⟩; omega
        · rcases hO x hxM with ⟨kx, hkx⟩; rcases hO y hyM with ⟨ky, hky⟩; omega
      have hReal : (2 : ℝ) ≤ (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) := by exact_mod_cast hInt
      exact (by linarith : 1 ≤ x - y).trans (le_abs_self _)
  have weighted_by_bins (A : Finset ℝ) (hAS : A ⊆ S) :
      ∑ t ∈ A, weight t ≤ L * (chooseBins A).card := by
    have hAll : A.filter (fun t => ⌊t⌋ ∈ A.image (fun u => ⌊u⌋)) = A :=
      Finset.filter_eq_self.mpr (fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    have hFib := Finset.sum_fiberwise_eq_sum_filter A (A.image (fun t => ⌊t⌋)) (fun t => ⌊t⌋) weight
    rw [hAll] at hFib
    rw [← hFib, chooseBins_card]
    calc
      (∑ z ∈ A.image (fun t => ⌊t⌋), ∑ t ∈ A.filter (fun u => ⌊u⌋ = z), weight t) ≤
          ∑ _z ∈ A.image (fun t => ⌊t⌋), L := by
        apply Finset.sum_le_sum
        intro z _hz
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => Nat.zero_le _)).trans
          (hBinWeight z)
        simp only [Finset.mem_filter] at ht ⊢
        exact ⟨hAS ht.1, ht.2⟩
      _ = L * (A.image (fun t => ⌊t⌋)).card := by simp [mul_comm]
  rcases hHeavy with hEven | hOdd
  · refine ⟨chooseBins S_even, (chooseBins_subset S_even).trans (Finset.filter_subset _ _),
      sep_of_parity S_even (Or.inl fun x hx => (Finset.mem_filter.mp hx).2), ?_⟩
    calc
      ∑ t ∈ S, weight t ≤ 2 * ∑ t ∈ S_even, weight t := hEven
      _ ≤ 2 * (L * (chooseBins S_even).card) :=
        Nat.mul_le_mul_left 2 (weighted_by_bins S_even (Finset.filter_subset _ _))
      _ = 2 * L * (chooseBins S_even).card := by ring
  · refine ⟨chooseBins S_odd, (chooseBins_subset S_odd).trans (Finset.filter_subset _ _),
      sep_of_parity S_odd (Or.inr fun x hx => (Finset.mem_filter.mp hx).2), ?_⟩
    calc
      ∑ t ∈ S, weight t ≤ 2 * ∑ t ∈ S_odd, weight t := hOdd
      _ ≤ 2 * (L * (chooseBins S_odd).card) :=
        Nat.mul_le_mul_left 2 (weighted_by_bins S_odd (Finset.filter_subset _ _))
      _ = 2 * L * (chooseBins S_odd).card := by ring

end

section
open Complex Filter Set MeasureTheory Asymptotics Finset
open scoped BigOperators

private lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hsub : 0 < b - a := sub_pos.mpr hlt
    let c : ℝ := (∫ t in a..b, f t) / (b - a)
    have hf1 : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
    have hf2 : IntervalIntegrable (fun t => (f t) ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
    have hnn : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hexp : ∫ t in a..b, (f t - c) ^ 2 =
        (∫ t in a..b, (f t) ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a) := by
      have hfun : (fun t => (f t - c) ^ 2) =
          (fun t => (f t) ^ 2 - 2 * c * f t + c ^ 2) := by ext t; ring
      rw [hfun]
      rw [intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * c))) intervalIntegrable_const]
      rw [intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * c))]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hexp] at hnn
    have hmul := mul_le_mul_of_nonneg_left hnn hsub.le
    have hid : (b - a) * ((∫ t in a..b, (f t) ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a)) =
        (b - a) * (∫ t in a..b, (f t) ^ 2) - (∫ t in a..b, f t) ^ 2 := by
      dsimp [c]; field_simp [hsub.ne']; ring
    linarith

private lemma fourth_power_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 4 ≤ (b - a) ^ 3 * ∫ t in a..b, (f t) ^ 4 := by
  have h1 : (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 :=
    sq_intervalIntegral_le hab hf
  have h2 : (∫ t in a..b, (f t) ^ 2) ^ 2 ≤ (b - a) * ∫ t in a..b, ((f t) ^ 2) ^ 2 :=
    sq_intervalIntegral_le hab (hf.pow 2)
  have h4eq : (fun t => ((f t) ^ 2) ^ 2) = (fun t => (f t) ^ 4) := by ext t; ring
  rw [h4eq] at h2
  calc
    (∫ t in a..b, f t) ^ 4 = ((∫ t in a..b, f t) ^ 2) ^ 2 := by ring
    _ ≤ ((b - a) * ∫ t in a..b, (f t) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (b - a) ^ 2 * (∫ t in a..b, (f t) ^ 2) ^ 2 := by ring
    _ ≤ (b - a) ^ 2 * ((b - a) * ∫ t in a..b, (f t) ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (b - a) ^ 3 * ∫ t in a..b, (f t) ^ 4 := by ring

private lemma floor_injOn_of_one_separated (W : Finset ℝ)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) :
    Set.InjOn (fun x : ℝ => ⌊x⌋) (W : Set ℝ) := by
  intro x hx y hy hfl
  by_contra hne
  have hdist := hSep x hx y hy hne
  rw [Real.dist_eq] at hdist
  have hx1 : (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
  have hy1 : (⌊y⌋ : ℝ) ≤ y ∧ y < (⌊y⌋ : ℝ) + 1 := ⟨Int.floor_le y, Int.lt_floor_add_one y⟩
  have hflR : (⌊x⌋ : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast hfl
  have hlt : |x - y| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma sum_intervalIntegral_le_of_separated (W : Finset ℝ)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    {L a b : ℝ} (hL : 0 ≤ L) (hab : a ≤ b)
    (hIn : ∀ γ ∈ W, a ≤ γ - L ∧ γ + L ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
    ∑ γ ∈ W, ∫ t in (γ - L)..(γ + L), g t ≤
      ((2 * ⌈L⌉₊ + 3 : ℕ) : ℝ) * ∫ t in a..b, g t := by
  have hIntAB : IntegrableOn g (Ioc a b) :=
    (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  let ind (γ : ℝ) : ℝ → ℝ := (Ioc (γ - L) (γ + L)).indicator g
  have hIndInt : ∀ γ ∈ W, IntegrableOn (ind γ) (Ioc a b) :=
    fun γ _ => hIntAB.indicator measurableSet_Ioc
  have hEq : ∀ γ ∈ W, ∫ t in (γ - L)..(γ + L), g t = ∫ t in Ioc a b, ind γ t := by
    intro γ hγ
    have hγle : γ - L ≤ γ + L := by linarith
    rw [intervalIntegral.integral_of_le hγle]
    have hSub : Ioc (γ - L) (γ + L) ⊆ Ioc a b := Ioc_subset_Ioc (hIn γ hγ).1 (hIn γ hγ).2
    have hInter : Ioc a b ∩ Ioc (γ - L) (γ + L) = Ioc (γ - L) (γ + L) :=
      inter_eq_self_of_subset_right hSub
    dsimp [ind]
    rw [setIntegral_indicator measurableSet_Ioc, hInter]
  have hSumEq : ∑ γ ∈ W, ∫ t in (γ - L)..(γ + L), g t =
      ∫ t in Ioc a b, ∑ γ ∈ W, ind γ t := by
    rw [Finset.sum_congr rfl hEq]
    exact (MeasureTheory.integral_finsetSum W (fun γ hγ => hIndInt γ hγ)).symm
  rw [hSumEq, intervalIntegral.integral_of_le hab, ← integral_const_mul]
  refine setIntegral_mono_on (MeasureTheory.integrable_finsetSum W hIndInt)
    (hIntAB.const_mul _) measurableSet_Ioc ?_
  intro t _ht
  let Wt := W.filter (fun γ => t ∈ Ioc (γ - L) (γ + L))
  have hWtCard : Wt.card ≤ 2 * ⌈L⌉₊ + 3 := by
    let K : Finset ℤ := Finset.Icc ⌊t - L⌋ ⌊t + L⌋
    have hMap : ∀ γ ∈ Wt, ⌊γ⌋ ∈ K := by
      intro γ hγ
      have hmem := (Finset.mem_filter.mp hγ).2
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_mono (by linarith [hmem.2]), Int.floor_mono (by linarith [hmem.1])⟩
    have hInj : Set.InjOn (fun γ : ℝ => ⌊γ⌋) (Wt : Set ℝ) :=
      (floor_injOn_of_one_separated W hSep).mono (by
        intro γ hγ; exact (Finset.mem_coe.mp hγ |> Finset.mem_filter.mp).1)
    have hCardLe := Finset.card_le_card_of_injOn (fun γ => ⌊γ⌋) hMap hInj
    have hKCard : K.card ≤ 2 * ⌈L⌉₊ + 3 := by
      dsimp [K]
      rw [Int.card_Icc]
      have h1 : (⌊t + L⌋ : ℝ) ≤ t + L := Int.floor_le (t + L)
      have h2 : t - L - 1 < (⌊t - L⌋ : ℝ) := Int.sub_one_lt_floor (t - L)
      have hLceil : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
      have hDiff : (⌊t + L⌋ + 1 - ⌊t - L⌋ : ℝ) < (2 * (⌈L⌉₊ : ℝ) + 3) := by
        have : ((⌊t + L⌋ + 1 - ⌊t - L⌋ : ℤ) : ℝ) = (⌊t + L⌋ : ℝ) + 1 - (⌊t - L⌋ : ℝ) := by push_cast; rfl
        linarith
      have hDiffInt : ⌊t + L⌋ + 1 - ⌊t - L⌋ < ((2 * ⌈L⌉₊ + 3 : ℕ) : ℤ) := by
        exact_mod_cast hDiff
      omega
    exact hCardLe.trans hKCard
  have hPt : ∑ γ ∈ W, ind γ t = (Wt.card : ℝ) * g t := by
    have h1 : ∀ γ ∈ W, ind γ t = if γ ∈ Wt then g t else 0 := by
      intro γ hγ
      dsimp only [ind]
      have hiff : γ ∈ Wt ↔ t ∈ Ioc (γ - L) (γ + L) := by simp [Wt, hγ]
      by_cases hmem : t ∈ Ioc (γ - L) (γ + L)
      · rw [Set.indicator_of_mem hmem, if_pos (hiff.mpr hmem)]
      · rw [Set.indicator_of_notMem hmem, if_neg (fun h => hmem (hiff.mp h))]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hFilt : W.filter (fun γ => γ ∈ Wt) = Wt := by
      ext γ; simp only [Finset.mem_filter, Wt]; tauto
    rw [hFilt, Finset.sum_const, nsmul_eq_mul]
  rw [hPt]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hWtCard) (hg_nn t)

private lemma eventually_log_pow_le_rpow_h3 (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ n ≤ T ^ η := by
  have hLittle := isLittleO_log_rpow_rpow_atTop (n : ℝ) hη
  filter_upwards [hLittle.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with T hLog hT
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hT) _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hLog
  rw [← Real.rpow_natCast]
  exact hLog

private lemma continuous_mollifiedZeta (X : ℕ) :
    Continuous (fun t : ℝ =>
      ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) *
        (∑ d ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius d : ℂ) *
            (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))))‖) := by
  refine Continuous.norm (Continuous.mul ?_ ?_)
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  · refine continuous_finsetSum _ fun d hd => ?_
    have hd0 : (d : ℂ) ≠ 0 := by
      have hd1 := (Finset.mem_Icc.mp hd).1
      exact_mod_cast (by omega : d ≠ 0)
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hd0))

end

/-- Mollified fourth-moment upper bound on `[0, 3 * T]` for `ζ(1/2 + it)` times the truncated
Moebius polynomial `M_X(1/2 + it)` of length `X = ⌊2 * T^(1/100)⌋₊` (Watt 1995 / Guth-Maynard App. C). -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..(3 * T),
      ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) *
        (∑ d ∈ Finset.Icc 1 ⌊2 * T ^ (1 / 100 : ℝ)⌋₊,
          (ArithmeticFunction.moebius d : ℂ) *
            (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))))‖ ^ 4 ≤
      C * T ^ (1 + η)

/-- Mellin zero-detection contour-shift bound on residual zeros: if every admissible dyadic
detector block of `z` in `[q, 1] × (2^k, 2^(k+1)]` has norm `< 1 / (3 log(2^k))`, then
shifting the Cahen-Mellin integral to `Re(s) = 1/2` forces a large local `L^1` integral of
`ζ(1/2 + it) * M_X(1/2 + it)` over `|t - z.im| ≤ (log(2^k))^2`. -/
def H2 : Prop :=
  ∀ q : ℚ, 1 / 2 < q → q ≤ 7 / 10 →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ z : ℂ,
      riemannZeta z = 0 →
      (q : ℝ) ≤ z.re → z.re ≤ 1 →
      (2 : ℝ) ^ k < z.im → z.im ≤ (2 : ℝ) ^ (k + 1) →
      (∀ j : ℕ, ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2 →
        ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
          ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
            (ArithmeticFunction.moebius d : ℂ)) *
            (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
          (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log ((2 : ℝ) ^ k))) →
      1 ≤ C * ((2 : ℝ) ^ k) ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
        ∫ t in (z.im - (Real.log ((2 : ℝ) ^ k)) ^ 2)..(z.im + (Real.log ((2 : ℝ) ^ k)) ^ 2),
          ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) *
            (∑ d ∈ Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)⌋₊,
              (ArithmeticFunction.moebius d : ℂ) *
                (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))))‖

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1.H2 := by
  classical
  intro hMom hMellin q hqLo hqHi δ hδ
  have hqLoR : (1 / 2 : ℝ) < (q : ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqLo
  have hqHiR : (q : ℝ) ≤ 7 / 10 := by simpa using (Rat.cast_le (K := ℝ)).mpr hqHi
  obtain ⟨C₁, hC₁, hMomBnd⟩ := hMom (δ / 2) (by positivity)
  obtain ⟨C₂, hC₂, K₂, hMellinBnd⟩ := hMellin q hqLo hqHi
  obtain ⟨CL, TL, hCL, hTLBase, hLocalAll⟩ := local_multiplicity_bound_gen
  obtain ⟨TLog, hTLog⟩ := eventually_atTop.mp (eventually_log_pow_le_rpow_h3 9 (δ / 2) (by positivity))
  obtain ⟨TQuad, hTQuad⟩ := eventually_atTop.mp (eventually_log_pow_le_rpow_h3 2 (1 / 2 : ℝ) (by norm_num))
  let Tmin : ℝ := max (max TL (Real.exp 2)) (max TLog (max TQuad 16))
  obtain ⟨Kmin, hKmin⟩ := pow_unbounded_of_one_lt Tmin (by norm_num : (1 : ℝ) < 2)
  let K : ℕ := max K₂ Kmin
  let C_final : ℝ := 2 * CL * C₁ * C₂ ^ 4 * 200 + 1
  refine ⟨C_final, by positivity, K, fun k hk => ?_⟩
  let T : ℝ := (2 : ℝ) ^ k
  have hTKmin : Tmin ≤ T := hKmin.le.trans (pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hk))
  have hTL : TL ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hTKmin)
  have hTExp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hTKmin)
  have hTLog9 : TLog ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hTKmin)
  have hTQuadT : TQuad ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTKmin))
  have hT16 : 16 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTKmin))
  have hT2 : 2 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hTone : 1 ≤ T := by linarith
  have hLog2 : 2 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 2) hTExp2
  have hLogPos : 0 < Real.log T := by linarith
  let detC : ℕ → ℂ := fun n =>
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
      (ArithmeticFunction.moebius d : ℂ)) *
      (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)
  let resSet : Set ℂ :=
    {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
      ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
        ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j), detC n * (n : ℂ) ^ (-z)‖ <
          1 / (3 * Real.log T)}
  have hFin : (resSet ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
    refine (DensityHypothesis.zetaZeroSet_finite (q : ℝ) (2 * T)).subset fun z hz => ?_
    rcases hz.1 with ⟨hre1, hre2, him1, him2, _⟩
    have hzero : riemannZeta z = 0 := by
      by_contra hn
      exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
    exact ⟨hre1, hre2, hTpos.trans him1, him2, hzero⟩
  let S : Finset ℂ := hFin.toFinset
  have hCountEq : Complex.zeroCountOn riemannZeta resSet =
      ∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ := by
    unfold Complex.zeroCountOn
    exact finsum_mem_eq_sum _ hFin
  have hTwoSucc : (2 : ℝ) ^ (k + 1) = 2 * T := by dsimp [T]; rw [pow_succ]; ring
  change (Complex.zeroCountOn riemannZeta
    {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1) ∧
      ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
        ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j), detC n * (n : ℂ) ^ (-z)‖ <
          1 / (3 * Real.log T)} : ℝ) ≤ C_final * T ^ (2 - 2 * (q : ℝ) + δ)
  rw [hTwoSucc]
  change (Complex.zeroCountOn riemannZeta resSet : ℝ) ≤ _
  rw [hCountEq]
  by_cases hSEmpty : S = ∅
  · rw [hSEmpty, Finset.sum_empty, Nat.cast_zero]
    positivity
  · have hSRect : ∀ ρ ∈ S, (q : ℝ) ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T := by
      intro ρ hρ
      have hMem := (hFin.mem_toFinset.mp hρ).1
      exact ⟨hMem.1, hMem.2.1, hMem.2.2.1.le, hMem.2.2.2.1⟩
    obtain ⟨L₀, hL₀Size, hUnitBins⟩ := hLocalAll (q : ℝ) T S (by linarith) hTL hSRect
    let ordWeight (t : ℝ) : ℕ :=
      ∑ ρ ∈ S.filter (fun ρ => ρ.im = t), analyticOrderNatAt riemannZeta ρ
    have hOrdLocal : ∀ z : ℤ,
        ∑ t ∈ (S.image Complex.im).filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1),
          ordWeight t ≤ L₀ := by
      intro z
      have hFib := Finset.sum_fiberwise_eq_sum_filter S
        ((S.image Complex.im).filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1))
        Complex.im (analyticOrderNatAt riemannZeta)
      have hSub : S.filter (fun ρ => ρ.im ∈ (S.image Complex.im).filter
          (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1)) ⊆
          S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ ⊢
        exact ⟨hρ.1, (Finset.mem_filter.mp hρ.2).2⟩
      calc
        ∑ t ∈ (S.image Complex.im).filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1), ordWeight t
            = ∑ ρ ∈ S.filter (fun ρ => ρ.im ∈ (S.image Complex.im).filter
                (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1)),
                analyticOrderNatAt riemannZeta ρ := hFib
        _ ≤ ∑ ρ ∈ S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
              analyticOrderNatAt riemannZeta ρ :=
            Finset.sum_le_sum_of_subset hSub
        _ ≤ L₀ := hUnitBins z
    obtain ⟨W, hWSub, hWSep, hWWeight⟩ :=
      weighted_separated_selection_gen (S.image Complex.im) ordWeight L₀ hOrdLocal
    have hSFib : ∑ t ∈ S.image Complex.im, ordWeight t =
        ∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ := by
      have hAll : S.filter (fun ρ => ρ.im ∈ S.image Complex.im) = S :=
        Finset.filter_eq_self.mpr (fun ρ hρ => Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
      have hF := Finset.sum_fiberwise_eq_sum_filter S (S.image Complex.im) Complex.im
        (analyticOrderNatAt riemannZeta)
      rw [hAll] at hF
      exact hF
    rw [hSFib] at hWWeight
    let L : ℝ := (Real.log T) ^ 2
    let X : ℕ := ⌊2 * T ^ (1 / 100 : ℝ)⌋₊
    let F : ℝ → ℝ := fun t =>
      ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) *
        (∑ d ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius d : ℂ) *
            (d : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))))‖
    have hFCont : Continuous F := continuous_mollifiedZeta X
    have hFNonneg : ∀ t, 0 ≤ F t := fun t => norm_nonneg _
    have hLNonneg : 0 ≤ L := sq_nonneg _
    have hLleT : L ≤ T := by
      have h1 := hTQuad T hTQuadT
      have h2 : T ^ (1 / 2 : ℝ) ≤ T :=
        (Real.rpow_le_rpow_of_exponent_le hTone (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one T)
      exact h1.trans h2
    have hEachW : ∀ γ ∈ W,
        1 ≤ C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (2 * L) ^ 3 *
          ∫ t in (γ - L)..(γ + L), (F t) ^ 4 := by
      intro γ hγ
      rcases Finset.mem_image.mp (hWSub hγ) with ⟨ρ, hρS, rfl⟩
      have hMem := hFin.mem_toFinset.mp hρS
      have hZero : riemannZeta ρ = 0 := by
        by_contra hn
        exact hMem.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
      have hk2 : K₂ ≤ k := (le_max_left _ _).trans hk
      have hMel := hMellinBnd k hk2 ρ hZero hMem.1.1 hMem.1.2.1
        hMem.1.2.2.1 (by rw [hTwoSucc]; exact hMem.1.2.2.2.1) hMem.1.2.2.2.2
      have hMel' : 1 ≤ C₂ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) *
          ∫ t in (ρ.im - L)..(ρ.im + L), F t := hMel
      have hPow4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hMel' 4
      rw [one_pow] at hPow4
      have hInt4 := fourth_power_intervalIntegral_le (by linarith : ρ.im - L ≤ ρ.im + L) hFCont
      have hLen : (ρ.im + L) - (ρ.im - L) = 2 * L := by ring
      rw [hLen] at hInt4
      have hTpow : (T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ)))) ^ 4 = T ^ (1 - 2 * (q : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
        congr 1; ring
      have hProd : (C₂ * T ^ ((1 / 2 : ℝ) * (1 / 2 - (q : ℝ))) * ∫ t in (ρ.im - L)..(ρ.im + L), F t) ^ 4 =
          C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (∫ t in (ρ.im - L)..(ρ.im + L), F t) ^ 4 := by
        rw [mul_pow, mul_pow, hTpow]
      rw [hProd] at hPow4
      refine hPow4.trans ?_
      have hStep := mul_le_mul_of_nonneg_left hInt4 (by positivity : 0 ≤ C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)))
      linarith [show C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * ((2 * L) ^ 3 * ∫ t in (ρ.im - L)..(ρ.im + L), F t ^ 4) =
        C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (2 * L) ^ 3 * ∫ t in (ρ.im - L)..(ρ.im + L), F t ^ 4 by ring]
    have hWIn : ∀ γ ∈ W, 0 ≤ γ - L ∧ γ + L ≤ 3 * T := by
      intro γ hγ
      rcases Finset.mem_image.mp (hWSub hγ) with ⟨ρ, hρS, rfl⟩
      have hRect := hSRect ρ hρS
      constructor <;> linarith
    have hSumW : (W.card : ℝ) ≤
        C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (2 * L) ^ 3 *
          ∑ γ ∈ W, ∫ t in (γ - L)..(γ + L), (F t) ^ 4 := by
      calc
        (W.card : ℝ) = ∑ _γ ∈ W, (1 : ℝ) := by simp
        _ ≤ ∑ γ ∈ W, C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (2 * L) ^ 3 *
              ∫ t in (γ - L)..(γ + L), (F t) ^ 4 := Finset.sum_le_sum hEachW
        _ = C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (2 * L) ^ 3 *
              ∑ γ ∈ W, ∫ t in (γ - L)..(γ + L), (F t) ^ 4 := by rw [Finset.mul_sum]
    have hOverlap : ∑ γ ∈ W, ∫ t in (γ - L)..(γ + L), (F t) ^ 4 ≤
        ((2 * ⌈L⌉₊ + 3 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..(3 * T), (F t) ^ 4 :=
      sum_intervalIntegral_le_of_separated W hWSep hLNonneg (by linarith : (0 : ℝ) ≤ 3 * T)
        hWIn (by fun_prop) (fun t => pow_nonneg (hFNonneg t) 4)
    have hMomNow : ∫ t in (0 : ℝ)..(3 * T), (F t) ^ 4 ≤ C₁ * T ^ (1 + δ / 2) :=
      hMomBnd T hT2
    have hCeilL : ((2 * ⌈L⌉₊ + 3 : ℕ) : ℝ) ≤ 25 * L := by
      have hL1 : 1 ≤ L := by dsimp [L]; nlinarith
      have hLt : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hLNonneg
      push_cast
      linarith
    have hLog9 : (Real.log T) ^ 9 ≤ T ^ (δ / 2) := hTLog T hTLog9
    have hL3L : 2 * (L₀ : ℝ) * (2 * L) ^ 3 * (25 * L) ≤ 2 * (CL * Real.log T) * 200 * (Real.log T) ^ 8 := by
      have hL₀' : (L₀ : ℝ) ≤ CL * Real.log T := hL₀Size
      have hEq : (2 * L) ^ 3 * (25 * L) = 200 * (Real.log T) ^ 8 := by dsimp [L]; ring
      rw [mul_assoc (2 * (L₀ : ℝ)), hEq]
      have h1 : 0 ≤ (200 : ℝ) * (Real.log T) ^ 8 := by positivity
      calc
        2 * (L₀ : ℝ) * (200 * (Real.log T) ^ 8) ≤ 2 * (CL * Real.log T) * (200 * (Real.log T) ^ 8) := by
          gcongr
        _ = 2 * (CL * Real.log T) * 200 * (Real.log T) ^ 8 := by ring
    have hCountReal : ((∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
        (2 * (L₀ : ℝ)) * (W.card : ℝ) := by
      exact_mod_cast hWWeight
    calc
      ((∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
          ≤ (2 * (L₀ : ℝ)) * (W.card : ℝ) := hCountReal
      _ ≤ (2 * (L₀ : ℝ)) * (C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (2 * L) ^ 3 *
            ∑ γ ∈ W, ∫ t in (γ - L)..(γ + L), (F t) ^ 4) := by
          gcongr
      _ ≤ (2 * (L₀ : ℝ)) * (C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (2 * L) ^ 3 *
            (((2 * ⌈L⌉₊ + 3 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..(3 * T), (F t) ^ 4)) := by
          gcongr
      _ ≤ (2 * (L₀ : ℝ)) * (C₂ ^ 4 * T ^ (1 - 2 * (q : ℝ)) * (2 * L) ^ 3 *
            ((25 * L) * (C₁ * T ^ (1 + δ / 2)))) := by
          gcongr
          exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => pow_nonneg (hFNonneg t) 4)
      _ = (2 * (L₀ : ℝ) * (2 * L) ^ 3 * (25 * L)) *
            (C₁ * C₂ ^ 4 * (T ^ (1 - 2 * (q : ℝ)) * T ^ (1 + δ / 2))) := by ring
      _ ≤ (2 * (CL * Real.log T) * 200 * (Real.log T) ^ 8) *
            (C₁ * C₂ ^ 4 * (T ^ (1 - 2 * (q : ℝ)) * T ^ (1 + δ / 2))) :=
          mul_le_mul_of_nonneg_right hL3L (by positivity)
      _ = (2 * CL * C₁ * C₂ ^ 4 * 200) * (Real.log T) ^ 9 *
            (T ^ (1 - 2 * (q : ℝ)) * T ^ (1 + δ / 2)) := by ring
      _ ≤ (2 * CL * C₁ * C₂ ^ 4 * 200) * T ^ (δ / 2) *
            (T ^ (1 - 2 * (q : ℝ)) * T ^ (1 + δ / 2)) := by
          gcongr
      _ = (2 * CL * C₁ * C₂ ^ 4 * 200) * T ^ (2 - 2 * (q : ℝ) + δ) := by
          rw [mul_assoc _ (T ^ (δ / 2)), ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
          congr 2; ring
      _ ≤ C_final * T ^ (2 - 2 * (q : ℝ) + δ) := by
          gcongr
          dsimp [C_final]; linarith

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1
