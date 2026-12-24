import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1

-- The Euler summation estimate follows the companion zero-density reduction.
namespace ZetaBound
open Complex Filter Set MeasureTheory Asymptotics Finset PhragmenLindelof MeromorphicOn
open scoped BigOperators Topology ArithmeticFunction.Moebius ComplexOrder
theorem norm_riemannZeta_le_five_mul_norm {s : ℂ} (hre : (1 / 4 : ℝ) ≤ s.re)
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

end ZetaBound

open Complex MeasureTheory Set Finset Filter
open scoped Interval

noncomputable section

def vertical (c u : ℝ) : ℂ := (c : ℂ) + (u : ℂ) * I

@[simp] lemma vertical_re (c u : ℝ) : (vertical c u).re = c := by simp [vertical]
@[simp] lemma vertical_im (c u : ℝ) : (vertical c u).im = u := by simp [vertical]

lemma gamma_continuous_vertical {c : ℝ} (hc : 0 < c) :
    Continuous (fun u : ℝ => Complex.Gamma (vertical c u)) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply ContinuousAt.comp _ (show Continuous (vertical c) by unfold vertical; fun_prop).continuousAt
  apply (Complex.differentiableAt_Gamma _ ?_).continuousAt
  intro n hn
  have h := congrArg Complex.re hn
  simp at h
  linarith [show (0 : ℝ) ≤ n by positivity]

lemma norm_gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  simp [norm_exp, norm_cpow_eq_rpow_re_of_pos hx', mul_comm]

lemma gamma_bound {c : ℝ} (hc : 1 ≤ c) (u : ℝ) :
    ‖Complex.Gamma (vertical c u)‖ ≤ Real.Gamma (c + 2) / (1 + u ^ 2) := by
  let s := vertical c u
  have hs : s.re = c := vertical_re _ _
  have hi : s.im = u := vertical_im _ _
  have h0 : s ≠ 0 := by intro h; simp [h] at hs; linarith
  have h1 : s + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [hs] at h'
    linarith
  have hG := norm_gamma_le (s := s + 1 + 1) (by simp [hs]; linarith)
  rw [Complex.Gamma_add_one _ h1, Complex.Gamma_add_one _ h0, norm_mul, norm_mul, ← mul_assoc] at hG
  simp only [add_re, hs, one_re] at hG
  rw [show c + 1 + 1 = c + 2 by ring] at hG
  have ha : 1 + u ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hs, hi]
    nlinarith
  have hb : 1 + u ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, hs, hi, one_re, one_im, add_zero]
    nlinarith
  have hab : 1 + u ^ 2 ≤ ‖s + 1‖ * ‖s‖ := by
    rcases le_total ‖s‖ ‖s + 1‖ with h | h
    · exact ha.trans (by simpa [pow_two] using mul_le_mul_of_nonneg_right h (norm_nonneg s))
    · exact hb.trans (by simpa [pow_two] using mul_le_mul_of_nonneg_left h (norm_nonneg (s+1)))
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans (by simpa only [s, mul_left_comm, mul_comm, mul_assoc] using hG)

lemma gamma_integrable {c : ℝ} (hc : 1 ≤ c) :
    Integrable (fun u : ℝ => Complex.Gamma (vertical c u)) := by
  refine (integrable_inv_one_add_sq.const_mul (Real.Gamma (c + 2))).mono'
    (gamma_continuous_vertical (by linarith : 0 < c)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by simpa [div_eq_mul_inv] using gamma_bound hc u

lemma gamma_inversion {x : ℝ} (hx : 0 < x) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
       (∫ u : ℝ, (x : ℂ) ^ (-vertical 2 u) * Complex.Gamma (vertical 2 u)) =
    (Real.exp (-x) : ℂ) := by
  let f : ℝ → ℂ := fun v => (Real.exp (-v) : ℂ)
  have hΓ (u : ℝ) : mellin f (vertical 2 u) = Complex.Gamma (vertical 2 u) := by
    rw [Complex.Gamma_eq_integral (by simp : 0 < (vertical 2 u).re),
      Complex.GammaIntegral_eq_mellin]
  have hconv : MellinConvergent f (2 : ℂ) := by
    simpa [MellinConvergent, f, smul_eq_mul, mul_comm] using
      (Complex.GammaIntegral_convergent (s := 2) (by norm_num))
  have hint : VerticalIntegrable (mellin f) 2 := by
    change Integrable (fun u : ℝ => mellin f (vertical 2 u))
    simp_rw [hΓ]
    exact gamma_integrable (by norm_num)
  have hinv := mellinInv_mellin_eq 2 f hx hconv hint (by dsimp [f]; fun_prop)
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ u : ℝ, (x : ℂ) ^ (-vertical 2 u) * mellin f (vertical 2 u)) = _ at hinv
  simpa only [hΓ, f] using hinv

lemma splitSum {f : ℕ → ℂ} (hf : Summable f) (hzero : f 0 = 0) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) + (∑' n : ℕ, if N < n then f n else 0) = ∑' n, f n := by
  classical
  rw [← hf.sum_add_tsum_compl (s := Finset.Icc 1 N)]
  congr 1
  rw [_root_.tsum_subtype]
  apply tsum_congr
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hzero, Set.indicator]
  · simp [Set.indicator, Nat.one_le_of_lt hn, not_le]

lemma splitIntegral {f : ℝ → ℂ} (hf : Integrable f) {a b : ℝ} :
    (∫ u : ℝ, f u) = (∫ u in a..b, f u) +
      ((∫ u in Set.Iic a, f u) + ∫ u in Set.Ioi b, f u) := by
  have h1 := intervalIntegral.integral_Iic_sub_Iic (a := a) (b := b) hf.integrableOn hf.integrableOn
  have h2 := intervalIntegral.integral_Iic_add_Ioi (f := f) (b := b) hf.integrableOn hf.integrableOn
  linear_combination h1 - h2

def cutoff (X : ℝ) (d : ℕ) : ℂ :=
  if d ∈ Finset.Icc 1 ⌊X⌋₊ then (ArithmeticFunction.moebius d : ℂ) else 0

def coef (X : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X), (ArithmeticFunction.moebius d : ℂ)

def mollifier (X : ℝ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)

def weighted (X Y : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (coef X n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-z)

def integrand (X Y : ℝ) (z w : ℂ) : ℂ :=
  (riemannZeta (z + w) * mollifier X (z + w)) *
    Complex.Gamma w * (Y : ℂ) ^ w

@[simp] lemma cutoff_zero (X : ℝ) : cutoff X 0 = 0 := by simp [cutoff]
@[simp] lemma coef_zero (X : ℝ) : coef X 0 = 0 := by simp [coef]
@[simp] lemma weighted_zero (X Y : ℝ) (z : ℂ) : weighted X Y z 0 = 0 := by simp [weighted]

lemma coef_convolution {X : ℝ} (hX : 0 ≤ X) :
    coef X = LSeries.convolution (cutoff X) (1 : ℕ → ℂ) := by
  funext n
  rw [LSeries.convolution_def]
  change _ = ∑ p ∈ n.divisorsAntidiagonal, cutoff X p.1 * 1
  simp only [mul_one]
  rw [Nat.sum_divisorsAntidiagonal (fun d _ => cutoff X d)]
  unfold coef
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  simp [cutoff, Finset.mem_Icc, hd1, Nat.le_floor_iff hX]

lemma cutoff_lseries (X : ℝ) (s : ℂ) : LSeriesHasSum (cutoff X) s (mollifier X s) := by
  have h (d : ℕ) (hd : d ∉ Finset.Icc 1 ⌊X⌋₊) :
      LSeries.term (cutoff X) s d = 0 := by
    rw [LSeries.term_def₀ (cutoff_zero X)]
    simp [cutoff, hd]
  have hs : HasSum (LSeries.term (cutoff X) s)
      (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, LSeries.term (cutoff X) s d) :=
    hasSum_sum_of_ne_finset_zero h
  change HasSum (LSeries.term (cutoff X) s) (mollifier X s)
  convert hs using 1
  unfold mollifier
  exact Finset.sum_congr rfl fun d hd => by simp [LSeries.term_def₀ (cutoff_zero X), cutoff, hd]

lemma coef_lseries {X : ℝ} (hX : 0 ≤ X) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (coef X) s (riemannZeta s * mollifier X s) := by
  rw [coef_convolution hX, mul_comm]
  exact (cutoff_lseries X s).convolution (LSeriesHasSum_one hs)

lemma coef_bound (X : ℝ) (n : ℕ) : ‖coef X n‖ ≤ ⌊X⌋₊ := by
  let S := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X)
  have hsub : S ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro d hd
    obtain ⟨hdiv, hle⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdiv
    have hd0 : 0 ≤ (d : ℝ) := by positivity
    exact Finset.mem_Icc.mpr ⟨hd1, (Nat.le_floor_iff (hd0.trans hle)).mpr hle⟩
  calc
    ‖coef X n‖ ≤ ∑ d ∈ S, ‖(ArithmeticFunction.moebius d : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ S, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = (S.card : ℝ) := by simp
    _ ≤ ((Finset.Icc 1 ⌊X⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌊X⌋₊ : ℝ) := by simp [Nat.card_Icc]

lemma weighted_summable {X Y : ℝ} (hY : 0 < Y) {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (weighted X Y z) := by
  apply Summable.of_norm
  have he : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / Y)) := by
    convert (Real.summable_exp_nat_mul_iff.mpr
      (neg_lt_zero.mpr (one_div_pos.mpr hY))) using 2
    rw [div_eq_mul_inv, one_div, mul_neg, neg_mul]
  refine (he.mul_left (⌊X⌋₊ : ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hpow : ‖(n : ℂ) ^ (-z)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn', neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn') (neg_nonpos.mpr hz)
  calc
    ‖weighted X Y z n‖ = (‖coef X n‖ * Real.exp (-(n : ℝ) / Y)) * ‖(n : ℂ) ^ (-z)‖ := by
      simp only [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ((⌊X⌋₊ : ℝ) * Real.exp (-(n : ℝ) / Y)) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (coef_bound X n) (Real.exp_nonneg _))
        hpow (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

lemma initial_line {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) {z : ℂ} (hz : 0 ≤ z.re) :
    (∑' n, weighted X Y z n) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ u : ℝ, integrand X Y z (vertical 2 u)) := by
  let F := fun n (u : ℝ) =>
    LSeries.term (coef X) (z + vertical 2 u) n *
      (Complex.Gamma (vertical 2 u) * (Y : ℂ) ^ vertical 2 u)
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hs (u : ℝ) : 1 < (z + vertical 2 u).re := by simp; linarith
  have hFsum (u : ℝ) : (∑' n, F n u) = integrand X Y z (vertical 2 u) := by
    simp only [F, tsum_mul_right]
    change LSeries (coef X) (z + vertical 2 u) * _ = _
    rw [(coef_lseries hX (hs u)).LSeries_eq, integrand]; ring
  let C := fun n => ‖LSeries.term (coef X) ((z.re + 2 : ℝ) : ℂ) n‖ * Y ^ (2 : ℝ)
  have hnorm (n : ℕ) (u : ℝ) :
      ‖F n u‖ = C n * ‖Complex.Gamma (vertical 2 u)‖ := by
    have ht : ‖LSeries.term (coef X) (z + vertical 2 u) n‖ =
        ‖LSeries.term (coef X) ((z.re + 2 : ℝ) : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, add_re, vertical_re, ofReal_re]
    simp only [F, C, norm_mul, ht, Complex.norm_cpow_eq_rpow_re_of_pos hY, vertical_re]
    ring
  have hnormInt (n : ℕ) : Integrable (fun u => ‖F n u‖) := by
    simp_rw [hnorm]
    exact (gamma_integrable (by norm_num : (1 : ℝ) ≤ 2)).norm.const_mul _
  have hcont (n : ℕ) : Continuous (F n) := by
    have hV : Continuous (vertical 2) := by unfold vertical; fun_prop
    have hw : Continuous (fun u => (Y : ℂ) ^ vertical 2 u) :=
      hV.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
    apply Continuous.mul _ ((gamma_continuous_vertical (by norm_num)).mul hw)
    simp only [LSeries.term_def₀ (coef_zero X)]
    by_cases hn : n = 0
    · subst n
      simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · apply Continuous.const_mul
      exact ((continuous_const.add hV).neg).const_cpow
        (.inl (Nat.cast_ne_zero.mpr hn))
  have hInt (n : ℕ) : Integrable (F n) :=
    (integrable_norm_iff (hcont n).aestronglyMeasurable).mp (hnormInt n)
  have hSummable : Summable (fun n => ∫ u : ℝ, ‖F n u‖) := by
    simp_rw [hnorm, integral_const_mul]
    have hC : Summable C := by
      apply Summable.mul_right
      exact (coef_lseries hX (s := ((z.re + 2 : ℝ) : ℂ))
        (by simp; linarith)).LSeriesSummable.norm
    exact hC.mul_right _
  have hTerm (n : ℕ) : c * (∫ u : ℝ, F n u) = weighted X Y z n := by
    by_cases hn : n = 0
    · subst n
      simp [F]
    let A := coef X n * (n : ℂ) ^ (-z)
    let x : ℝ := (n : ℝ) / Y
    have hx : 0 < x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hY
    have hEq (u : ℝ) : F n u =
        A * ((x : ℂ) ^ (-vertical 2 u) * Complex.Gamma (vertical 2 u)) := by
      have hcp : (x : ℂ) ^ (-vertical 2 u) =
          (n : ℂ) ^ (-vertical 2 u) * (Y : ℂ) ^ vertical 2 u := by
        change (((n : ℝ) / Y : ℝ) : ℂ) ^ (-vertical 2 u) = _
        rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hY.le]
        simp [Complex.cpow_neg (Y : ℂ)]
      simp only [F, A, LSeries.term_def₀ (coef_zero X), neg_add, hcp]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
      ring
    simp_rw [hEq, integral_const_mul]
    rw [mul_left_comm, gamma_inversion hx, weighted]
    dsimp [A, x]
    ring
  simp_rw [← hFsum]
  rw [← integral_tsum_of_summable_integral_norm hInt hSummable, ← tsum_mul_left]
  exact tsum_congr fun n => (hTerm n).symm

open scoped Topology

lemma pole_limit {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ => ∫ u in -t..t, (vertical c u)⁻¹) atTop
      (𝓝 (((c / |c| * Real.pi : ℝ) : ℂ))) := by
  let f : ℝ → ℂ := fun u => (vertical c u)⁻¹
  let g : ℝ → ℝ := fun u => c / (c ^ 2 + u ^ 2)
  have hV : ∀ u : ℝ, vertical c u ≠ 0 := by
    intro u h
    exact hc (by simpa using congrArg re h)
  have hf : Continuous f :=
    (show Continuous (vertical c) by unfold vertical; fun_prop).inv₀ hV
  have hsym (u : ℝ) : f u + f (-u) = 2 * (g u : ℂ) := by
    rw [show (2 : ℂ) * (g u : ℂ) = ((2 * g u : ℝ) : ℂ) by push_cast; ring]
    apply Complex.ext
    · simp only [f, g, add_re, Complex.inv_re, Complex.normSq_apply, vertical_re,
        vertical_im, Complex.ofReal_re, neg_mul_neg, two_mul, pow_two]
    · simp only [f, add_im, Complex.inv_im, Complex.normSq_apply, vertical_re,
        vertical_im, Complex.ofReal_im, neg_mul_neg, neg_neg, neg_div, neg_add_cancel]
  have he (t : ℝ) : (∫ u in -t..t, f u) = ((∫ u in -t..t, g u : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_add
      (hf.intervalIntegrable (μ := volume) (-t) t)
      ((hf.comp continuous_neg).intervalIntegrable (μ := volume) (-t) t)
    change (∫ u in -t..t, f u + f (-u)) =
      (∫ u in -t..t, f u) + (∫ u in -t..t, f (-u)) at h
    rw [intervalIntegral.integral_comp_neg, neg_neg] at h
    simp_rw [hsym, intervalIntegral.integral_const_mul] at h
    rw [← intervalIntegral.integral_ofReal]
    linear_combination -h / 2
  have hscale (u : ℝ) : g u = (c / |c| ^ 2) * (1 + (u / |c|) ^ 2)⁻¹ := by
    dsimp [g]
    rw [sq_abs]
    have hne : (c ^ 2 + u ^ 2) ≠ 0 := ne_of_gt (by positivity)
    have hne' : (1 + (u / |c|) ^ 2) ≠ 0 := ne_of_gt (by positivity)
    field_simp [hc, abs_ne_zero.mpr hc]
    rw [sq_abs]; ring
  have hInt : Integrable g := by
    change Integrable (fun u : ℝ => g u)
    simp_rw [hscale, div_eq_mul_inv]
    exact (integrable_inv_one_add_sq.comp_mul_right' (inv_ne_zero (abs_ne_zero.mpr hc))).const_mul _
  have hfull : ∫ u : ℝ, g u = c / |c| * Real.pi := by
    simp_rw [hscale, integral_const_mul]
    have h := Measure.integral_comp_div (fun v : ℝ => (1 + v ^ 2)⁻¹) |c|
    rw [h, integral_univ_inv_one_add_sq, abs_abs, smul_eq_mul]
    field_simp [abs_ne_zero.mpr hc]
  change Tendsto (fun t : ℝ => ∫ u in -t..t, f u) atTop _
  simp_rw [he]
  rw [← hfull]
  exact (continuous_ofReal.tendsto _).comp
    (intervalIntegral_tendsto_integral hInt tendsto_neg_atTop_atBot tendsto_id)

lemma residue_shift {f g : ℂ → ℂ} {a b : ℝ} {p r : ℂ}
    (hap : a < p.re) (hpb : p.re < b)
    (hg : DifferentiableOn ℂ g {w : ℂ | a ≤ w.re ∧ w.re ≤ b})
    (hfA : Integrable (fun u : ℝ => f (vertical a u)))
    (hfB : Integrable (fun u : ℝ => f (vertical b u)))
    (he : ∀ c : ℝ, (c = a ∨ c = b) → ∀ u : ℝ,
      g (vertical c u) = f (vertical c u) - r * (vertical c u - p)⁻¹)
    (hHp : Tendsto (fun t : ℝ => ∫ x in a..b, g (vertical x (p.im + t))) atTop (𝓝 0))
    (hHn : Tendsto (fun t : ℝ => ∫ x in a..b, g (vertical x (p.im - t))) atTop (𝓝 0)) :
    (∫ u : ℝ, f (vertical b u)) =
      (∫ u : ℝ, f (vertical a u)) + (2 * (Real.pi : ℂ)) * r := by
  let H := fun u : ℝ => ∫ x in a..b, g (vertical x u)
  let V := fun (c t : ℝ) => ∫ u in (p.im - t)..(p.im + t), g (vertical c u)
  have hv (c : ℝ) (hc : c = a ∨ c = b)
      (hi : Integrable (fun u : ℝ => f (vertical c u))) :
      Tendsto (V c) atTop
        (𝓝 ((∫ u : ℝ, f (vertical c u)) - r * (( (c - p.re) / |c - p.re| * Real.pi : ℝ) : ℂ))) := by
    have hne : c - p.re ≠ 0 := by rcases hc with rfl | rfl <;> linarith
    have hP (u : ℝ) : vertical c u - p = vertical (c - p.re) (u - p.im) := by
      apply Complex.ext <;> simp
    have hpCont : Continuous (fun u : ℝ => r * (vertical c u - p)⁻¹) := by
      apply Continuous.const_mul
      apply Continuous.inv₀ (by unfold vertical; fun_prop)
      intro u h
      apply hne
      simpa using congrArg re h
    have hEq (t : ℝ) : V c t = (∫ u in (p.im - t)..(p.im + t), f (vertical c u)) -
        r * (∫ u in -t..t, (vertical (c - p.re) u)⁻¹) := by
      simp_rw [V, he c hc]
      rw [intervalIntegral.integral_sub (hi.intervalIntegrable ..) (hpCont.intervalIntegrable ..),
        intervalIntegral.integral_const_mul]
      congr 1
      congr 1
      simp_rw [hP]
      rw [intervalIntegral.integral_comp_sub_right (fun v : ℝ => (vertical (c - p.re) v)⁻¹)]
      congr 2 <;> ring
    change Tendsto (fun t => V c t) atTop _
    simp_rw [hEq]
    exact (intervalIntegral_tendsto_integral hi
      (by change Tendsto (fun t : ℝ => p.im - t) atTop atBot
          simpa only [sub_eq_add_neg] using
        tendsto_atBot_add_const_left atTop p.im tendsto_neg_atTop_atBot)
      (tendsto_atTop_add_const_left _ _ tendsto_id)).sub ((pole_limit hne).const_mul r)
  have hA := hv a (.inl rfl) hfA
  have hB := hv b (.inr rfl) hfB
  have ha : a - p.re < 0 := by linarith
  have hb : 0 < b - p.re := by linarith
  have ha' : (a - p.re) / |a - p.re| = -1 := by rw [abs_of_neg ha, div_neg, div_self ha.ne]
  have hb' : (b - p.re) / |b - p.re| = 1 := by rw [abs_of_pos hb, div_self hb.ne']
  rw [ha'] at hA
  rw [hb'] at hB
  have hRect (t : ℝ) : H (p.im - t) - H (p.im + t) + I • V b t - I • V a t = 0 := by
    have hsub : Set.uIcc a b ×ℂ Set.uIcc (p.im - t) (p.im + t) ⊆
        {w : ℂ | a ≤ w.re ∧ w.re ≤ b} := by
      intro w hw
      change a ≤ w.re ∧ w.re ≤ b
      simpa only [Set.uIcc_of_le (hap.le.trans hpb.le), Set.mem_Icc] using (Complex.mem_reProdIm.mp hw).1
    have hd := hg.mono hsub
    simpa [H, V, vertical] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      (vertical a (p.im - t)) (vertical b (p.im + t)) (by simpa only [vertical_re, vertical_im, Complex.mem_reProdIm] using hd)
  have hL := ((hHn.sub hHp).add (hB.const_smul I)).sub (hA.const_smul I)
  have hh := tendsto_nhds_unique hL
    (show Tendsto (fun t : ℝ => H (p.im - t) - H (p.im + t) + I • V b t - I • V a t)
      atTop (𝓝 0) by simp_rw [hRect]; exact tendsto_const_nhds)
  simp only [sub_self, zero_add, one_mul, neg_mul, Complex.ofReal_neg,
    smul_eq_mul, sub_eq_zero] at hh
  have hCancel := mul_left_cancel₀ Complex.I_ne_zero hh
  linear_combination hCancel

-- Uniform bounds on the strip and removal of the two singularities.


lemma mollifier_norm_le (X : ℝ) {s : ℂ} (hs : 0 ≤ s.re) : ‖mollifier X s‖ ≤ ⌊X⌋₊ := by
  calc
    ‖mollifier X s‖ ≤ ∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
        ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hm : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hp : ‖(d : ℂ) ^ (-s)‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (by omega), neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd1) (neg_nonpos.mpr hs)
      simpa only [norm_mul, one_mul] using mul_le_mul hm hp (norm_nonneg _) zero_le_one
    _ = (⌊X⌋₊ : ℝ) := by simp [Nat.card_Icc]

lemma gamma_shift_norm {u : ℝ} (hu : u ≠ 0) {s : ℂ} (hs : s.im = u) (n : ℕ) :
    |u| ^ n * ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + (n : ℂ))‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : s + (n : ℂ) ≠ 0 := by
      intro h
      exact hu (by simpa [hs] using congrArg im h)
    have hi : |u| ≤ ‖s + (n : ℂ)‖ := by simpa [hs] using abs_im_le_norm (s + (n : ℂ))
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hn, norm_mul, pow_succ']
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

lemma uniform_gamma_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x u : ℝ, -(1 / 2 : ℝ) ≤ x → x ≤ 2 → 1 ≤ |u| →
      ‖Complex.Gamma (vertical x u)‖ ≤ C / |u| ^ 3 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (5 / 2 : ℝ)) (b := 5)).bddAbove_image
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono
      (fun x hx => show 0 < x from lt_of_lt_of_le (by norm_num) hx.1))
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x u hx hx2 hu
  have hu0 : 0 < |u| := by linarith
  have hΓ := gamma_shift_norm (abs_pos.mp hu0) (vertical_im x u) 3
  have hsh : (vertical x u + (3 : ℂ)).re = x + 3 := by simp
  have hpos : 0 < (vertical x u + (3 : ℂ)).re := by rw [hsh]; linarith
  have hh := norm_gamma_le hpos
  rw [hsh] at hh
  have hb : Real.Gamma (x + 3) ≤ C :=
    hC ⟨x + 3, ⟨by linarith, by linarith⟩, rfl⟩
  apply (le_div_iff₀ (pow_pos hu0 3)).mpr
  simpa only [mul_comm ‖Complex.Gamma (vertical x u)‖] using
    hΓ.trans (hh.trans (hb.trans (le_max_left _ _)))

lemma integrand_decay (X : ℝ) {Y : ℝ} (hY : 1 ≤ Y) {z : ℂ}
    (_hz : 1 / 2 < z.re) (hz1 : z.re ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x u : ℝ, 1 / 2 - z.re ≤ x → x ≤ 2 →
      1 + |z.im| ≤ |u| → ‖integrand X Y z (vertical x u)‖ ≤ D / |u| ^ 2 := by
  obtain ⟨C, hC, hGamma⟩ := uniform_gamma_bound
  refine ⟨25 * (⌊X⌋₊ : ℝ) * C * Y ^ (2 : ℝ), by positivity, ?_⟩
  intro x u hx hx2 hu
  have hY0 : 0 < Y := by linarith
  have hu1 : 1 ≤ |u| := by linarith [abs_nonneg z.im]
  have huPos : 0 < |u| := by linarith
  let s := z + vertical x u
  have hsr : s.re = z.re + x := by simp [s]
  have hsi : s.im = z.im + u := by simp [s]
  have hs0 : 1 / 2 ≤ s.re := by rw [hsr]; linarith
  have hsim : 1 ≤ |s.im| := by
    have htri := abs_add_le (z.im + u) (-z.im)
    rw [show z.im + u + -z.im = u by ring, abs_neg] at htri
    rw [hsi]
    linarith
  have hn : ‖s‖ ≤ 5 * |u| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re), hsr, hsi]
    linarith [abs_add_le z.im u]
  have hZ : ‖riemannZeta s‖ ≤ 25 * |u| := by
    have h := ZetaBound.norm_riemannZeta_le_five_mul_norm (by linarith : 1 / 4 ≤ s.re) hsim
    linarith
  have hG := hGamma x u (by linarith) hx2 hu1
  have hM := mollifier_norm_le X (s := s) (by linarith)
  have hPow : ‖(Y : ℂ) ^ vertical x u‖ ≤ Y ^ (2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0, vertical_re]
    exact Real.rpow_le_rpow_of_exponent_le hY hx2
  calc
    ‖integrand X Y z (vertical x u)‖ =
        ‖riemannZeta s‖ * ‖mollifier X s‖ * ‖Complex.Gamma (vertical x u)‖ *
          ‖(Y : ℂ) ^ vertical x u‖ := by simp only [integrand, s, norm_mul]
    _ ≤ (25 * |u|) * (⌊X⌋₊ : ℝ) * (C / |u| ^ 3) * Y ^ (2 : ℝ) := by gcongr
    _ = (25 * (⌊X⌋₊ : ℝ) * C * Y ^ (2 : ℝ)) / |u| ^ 2 := by
      field_simp [huPos.ne']

lemma integrable_of_tail_bound {f : ℝ → ℂ} (hf : Continuous f) {D L : ℝ}
    (_hD : 0 ≤ D) (hL : 1 ≤ L)
    (hb : ∀ u, L ≤ |u| → ‖f u‖ ≤ D / |u| ^ 2) : Integrable f := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -L) (b := L)).bddAbove_image hf.norm.continuousOn
  let B := max (2 * D) (max M 0 * (1 + L ^ 2))
  refine (integrable_inv_one_add_sq.const_mul B).mono' hf.aestronglyMeasurable ?_
  filter_upwards [] with u
  change ‖f u‖ ≤ B * (1 + u ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hu : L ≤ |u|
  · have hu1 := hL.trans hu
    have h := (le_div_iff₀ (pow_pos (by linarith : 0 < |u|) 2)).mp (hb u hu)
    rw [sq_abs] at h
    have hsq : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
    exact (calc
      ‖f u‖ * (1 + u ^ 2) ≤ ‖f u‖ * (2 * u ^ 2) := by gcongr; linarith
      _ ≤ 2 * D := by linarith).trans (le_max_left _ _)
  · have hu' : |u| ≤ L := (lt_of_not_ge hu).le
    have hs : u ∈ Icc (-L) L := abs_le.mp hu'
    have hfu : ‖f u‖ ≤ max M 0 := (hM ⟨u, hs, rfl⟩).trans (le_max_left _ _)
    have hsq : u ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; gcongr
    exact (calc
      ‖f u‖ * (1 + u ^ 2) ≤ max M 0 * (1 + L ^ 2) := by gcongr
      _ ≤ B := le_max_right _ _)

lemma extension_regular {X Y : ℝ} (hY : 0 < Y) {z : ℂ} (hz : riemannZeta z = 0)
    (hzIm : 0 < z.im) (hz1 : z.re ≤ 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {w : ℂ | -1 < w.re} ∧
      ∀ w : ℂ, w ≠ 0 → w ≠ 1 - z →
        g w = integrand X Y z w -
          (mollifier X 1 * Complex.Gamma (1 - z) * (Y : ℂ) ^ (1 - z)) * (w - (1-z))⁻¹ := by
  let p : ℂ := 1 - z
  let S : Set ℂ := {w | -1 < w.re}
  let Q : ℂ → ℂ := fun w =>
    (riemannZeta₁ (z + w) * mollifier X (z + w)) * Complex.Gamma (w + 1) * (Y : ℂ) ^ w
  let P := dslope Q 0
  have hp : p ≠ 0 := by
    intro h
    have := congrArg im h
    simp [p] at this
    linarith
  have hz' : z ≠ 1 := by
    intro h
    simp [h] at hzIm
  have hOpen : IsOpen S := isOpen_lt continuous_const continuous_re
  have hpS : p ∈ S := by
    change -1 < (1 - z).re
    simp
    linarith
  have hQ : DifferentiableOn ℂ Q S := by
    intro w hw
    have hV : DifferentiableAt ℂ (fun v => z + v) w := by fun_prop
    have hM : DifferentiableAt ℂ (fun v : ℂ => mollifier X (z + v)) w := by
      unfold mollifier
      apply DifferentiableAt.fun_sum
      intro d hd
      let _ : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)⟩
      have hpw : Differentiable ℂ (fun v : ℂ => -(z + v)) := by fun_prop
      exact (((differentiable_const_cpow_of_neZero (d : ℂ)).comp hpw).differentiableAt).const_mul _
    have hG : DifferentiableAt ℂ (fun v : ℂ => Complex.Gamma (v + 1)) w := by
      apply (Complex.differentiableAt_Gamma _ ?_).comp _ (by fun_prop)
      intro n hn
      have h := congrArg re hn
      have hw' : -1 < w.re := hw
      simp at h
      linarith [show (0 : ℝ) ≤ n by positivity]
    let _ : NeZero (Y : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hY.ne'⟩
    have hY' : DifferentiableAt ℂ (fun v : ℂ => (Y : ℂ) ^ v) w :=
      (differentiable_const_cpow_of_neZero (Y : ℂ)).differentiableAt
    exact ((((differentiable_riemannZeta₁.differentiableAt.comp w hV).mul hM).mul hG).mul
      hY').differentiableWithinAt
  have hP : DifferentiableOn ℂ P S :=
    (Complex.differentiableOn_dslope (hOpen.mem_nhds (by change (-1 : ℝ) < (0 : ℂ).re; simp))).mpr hQ
  refine ⟨dslope P p, (Complex.differentiableOn_dslope (hOpen.mem_nhds hpS)).mpr hP, ?_⟩
  have hQ0 : Q 0 = 0 := by
    have h := riemannZeta_eq_inv_sub_mul hz'
    have hmul : (z - 1) * riemannZeta z = riemannZeta₁ z := by
      nth_rw 1 [h]
      rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz'), one_mul]
    have h0 : riemannZeta₁ z = 0 := by rw [← hmul, hz, mul_zero]
    simp [Q, h0]
  have hPp : P p = mollifier X 1 * Complex.Gamma p * (Y : ℂ) ^ p := by
    change dslope Q 0 p = _
    rw [dslope_of_ne _ hp, slope_def_field, hQ0, sub_zero, sub_zero]
    have hzp : z + p = 1 := by dsimp [p]; ring
    simp only [Q]
    rw [hzp, riemannZeta₁_one, one_mul, Complex.Gamma_add_one p hp]
    field_simp [hp]
  intro w hw hwp
  change w ≠ p at hwp
  have hz1' : z + w ≠ 1 := by
    intro h
    apply hwp
    dsimp [p]
    linear_combination h
  have hpw : z + w - 1 = w - p := by dsimp [p]; ring
  change dslope P p w = integrand X Y z w -
    (mollifier X 1 * Complex.Gamma p * (Y : ℂ) ^ p) * (w-p)⁻¹
  have hDiv : Q w / w = riemannZeta₁ (z+w) * mollifier X (z+w) *
      Complex.Gamma w * (Y : ℂ)^w := by
    simp only [Q, Complex.Gamma_add_one w hw]
    field_simp [hw]
  rw [dslope_of_ne _ hwp, slope_def_field, hPp]
  change (dslope Q 0 w - _) / _ = _
  rw [dslope_of_ne _ hw, slope_def_field, hQ0, sub_zero, sub_zero, hDiv]
  simp only [integrand, riemannZeta_eq_inv_sub_mul hz1', hpw, div_eq_mul_inv]
  ring

lemma horizontal_vanish {a b : ℝ} {f g : ℂ → ℂ} {p r : ℂ} {D L : ℝ}
    (hab : a ≤ b) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hb : ∀ x u : ℝ, a ≤ x → x ≤ b → L ≤ |u| → ‖f (vertical x u)‖ ≤ D / |u| ^ 2)
    (he : ∀ w : ℂ, w ≠ 0 → w ≠ p → g w = f w - r * (w-p)⁻¹)
    {e : ℝ} (he1 : |e| = 1) :
    Tendsto (fun t : ℝ => ∫ x in a..b, g (vertical x (p.im + e*t))) atTop (𝓝 0) := by
  have hB : Tendsto (fun t : ℝ => ((2*D + ‖r‖) * |b-a|) / t) atTop (𝓝 0) := by
    simpa only [← div_eq_mul_inv, mul_zero] using
      tendsto_inv_atTop_zero.const_mul ((2*D + ‖r‖) * |b-a|)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB)
  filter_upwards [eventually_ge_atTop (2 * (L + |p.im|))] with t ht
  have ht' : 0 < t := by linarith [abs_nonneg p.im]
  have htAbs : |e*t| = t := by rw [abs_mul, he1, one_mul, abs_of_pos ht']
  let u := p.im + e*t
  have htri : t ≤ |u| + |p.im| := by
    have h := abs_add_le u (-p.im)
    rw [show u + -p.im = e*t by dsimp [u]; ring, htAbs, abs_neg] at h
    exact h
  have huL : L ≤ |u| := by linarith [abs_nonneg p.im]
  have hu1 : 1 ≤ |u| := hL.trans huL
  have hu0 : 0 < |u| := by linarith
  have ht2 : t / 2 ≤ |u| := by linarith
  have hsq : t / 2 ≤ |u| ^ 2 := ht2.trans (by nlinarith)
  have hpt (x : ℝ) (hxa : a ≤ x) (hxb : x ≤ b) :
      ‖g (vertical x u)‖ ≤ (2*D + ‖r‖) / t := by
    have hw0 : vertical x u ≠ 0 := by
      intro h
      have hu' : u = 0 := by simpa using congrArg im h
      simp [hu'] at hu0
    have hpw : (vertical x u - p).im = e * t := by simp [u]
    have hn : t ≤ ‖vertical x u - p‖ := by
      simpa only [hpw, htAbs] using abs_im_le_norm (vertical x u - p)
    have hwp : vertical x u ≠ p := by
      intro h
      simp [h] at hn
      linarith
    have hf := hb x u hxa hxb huL
    have h1 : D / |u| ^ 2 ≤ 2*D / t := by
      have hi := div_le_div_of_nonneg_left hD (by positivity : 0 < t / 2) hsq
      rwa [div_div_eq_mul_div, mul_comm D] at hi
    have h2 : ‖r * (vertical x u - p)⁻¹‖ ≤ ‖r‖ / t := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) ht' hn
    rw [he _ hw0 hwp, add_div]
    exact (norm_sub_le _ _).trans (add_le_add (hf.trans h1) h2)
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun x => g (vertical x u)) (C := (2*D + ‖r‖) / t)
    (fun x hx => by
      rw [uIoc_of_le hab] at hx
      exact hpt x hx.1.le hx.2)
  change ‖∫ x in a..b, g (vertical x u)‖ ≤ _
  convert hInt using 1
  ring

lemma contour_identity (X : ℝ) {Y : ℝ} (hY : 1 ≤ Y) {z : ℂ} (hz : riemannZeta z = 0)
    (hz0 : 1 / 2 < z.re) (hz1 : z.re ≤ 1) (hzIm : 0 < z.im) :
    let a := 1 / 2 - z.re
    Integrable (fun u : ℝ => integrand X Y z (vertical a u)) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ u : ℝ, integrand X Y z (vertical 2 u)) =
      mollifier X 1 * Complex.Gamma (1-z) * (Y : ℂ) ^ (1-z) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ u : ℝ, integrand X Y z (vertical a u)) := by
  dsimp only
  let a : ℝ := 1 / 2 - z.re
  let p : ℂ := 1 - z
  let r : ℂ := mollifier X 1 * Complex.Gamma p * (Y : ℂ) ^ p
  let f := integrand X Y z
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hp : p.re = 1 - z.re := by simp [p]
  have hap : a < p.re := by rw [hp]; dsimp [a]; linarith
  have hpb : p.re < 2 := by rw [hp]; linarith
  have ha0 : a < 0 := by dsimp [a]; linarith
  have ha1 : -1 < a := by dsimp [a]; linarith
  obtain ⟨g, hg, he⟩ := extension_regular (X := X) (Y := Y) (by linarith) hz hzIm hz1
  obtain ⟨D, hD, hb⟩ := integrand_decay X hY hz0 hz1
  have he' (x : ℝ) (hx : x = a ∨ x = 2) (u : ℝ) :
      g (vertical x u) = f (vertical x u) - r * (vertical x u - p)⁻¹ := by
    apply he
    · intro h
      have hh := congrArg re h
      simp at hh
      rcases hx with rfl | rfl <;> linarith
    · intro h
      have hh := congrArg re h
      simp at hh
      rcases hx with rfl | rfl <;> linarith
  have hLine (x : ℝ) (hx : x = a ∨ x = 2) : Integrable (fun u : ℝ => f (vertical x u)) := by
    have hxa : a ≤ x := by rcases hx with rfl | rfl <;> linarith
    have hxb : x ≤ 2 := by rcases hx with rfl | rfl <;> linarith
    apply integrable_of_tail_bound (D := D) (L := 1 + |z.im|) _ hD
      (by linarith [abs_nonneg z.im]) (fun u hu => hb x u hxa hxb hu)
    have hV : Continuous (vertical x) := by unfold vertical; fun_prop
    have hGc : Continuous (fun u : ℝ => g (vertical x u)) := by
      rw [continuous_iff_continuousAt]
      intro u
      have hOpen : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const continuous_re
      have hw : vertical x u ∈ {w : ℂ | -1 < w.re} := by change -1 < (vertical x u).re; simp; linarith
      exact ((hg _ hw).differentiableAt (hOpen.mem_nhds hw)).continuousAt.comp hV.continuousAt
    have hPc : Continuous (fun u : ℝ => r * (vertical x u - p)⁻¹) := by
      apply Continuous.const_mul
      apply Continuous.inv₀ (hV.sub continuous_const)
      intro u h
      have hh := congrArg re (sub_eq_zero.mp h)
      simp at hh
      rcases hx with rfl | rfl <;> linarith
    convert hGc.add hPc using 1
    funext u
    change f (vertical x u) = g (vertical x u) + r * (vertical x u - p)⁻¹
    rw [he' x hx, sub_add_cancel]
  refine ⟨hLine a (.inl rfl), ?_⟩
  have hHorP := horizontal_vanish (p := p) (r := r) (hap.le.trans hpb.le) hD
    (by linarith [abs_nonneg z.im] : 1 ≤ 1 + |z.im|) hb he (e := 1) (by norm_num)
  have hHorN := horizontal_vanish (p := p) (r := r) (hap.le.trans hpb.le) hD
    (by linarith [abs_nonneg z.im] : 1 ≤ 1 + |z.im|) hb he (e := -1) (by norm_num)
  have h := residue_shift (p := p) (r := r) hap hpb (hg.mono (fun w hw => by
      change -1 < w.re
      exact lt_of_lt_of_le ha1 hw.1))
    (hLine a (.inl rfl)) (hLine 2 (.inr rfl)) he'
    (by simpa only [one_mul] using hHorP)
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hHorN)
  change c * (∫ u : ℝ, f (vertical 2 u)) = r + c * (∫ u : ℝ, f (vertical a u))
  rw [h, mul_add, ← mul_assoc]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c * (2 * (Real.pi : ℂ)) = 1 := by
    push_cast [c]
    field_simp
  rw [hc, one_mul, add_comm]

theorem target_proof : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro k z hz hz0 hz1 hzIm
  let T : ℝ := (2 : ℝ) ^ k
  let Y : ℝ := T ^ (1 / 2 : ℝ)
  let X : ℝ := 2 * T ^ (1 / 100 : ℝ)
  let N : ℕ := 2 ^ (Nat.log 2 ⌊Y * (Real.log T) ^ 2⌋₊ + 1)
  let a : ℝ := 1 / 2 - z.re
  let F : ℝ → ℂ := fun u => integrand X Y z (vertical a u)
  have hX : 0 ≤ X := by dsimp [X, T]; positivity
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hY : 1 ≤ Y := Real.one_le_rpow hT (by norm_num)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hzR : 0 ≤ z.re := by linarith
  obtain ⟨hi, hs⟩ := contour_identity X hY hz hz0 hz1 hzIm
  have h := (splitSum (weighted_summable (X := X) hY0 hzR) (weighted_zero X Y z) N).trans
    ((initial_line hX hY0 hzR).trans hs)
  change (∑ n ∈ Finset.Icc 1 N, weighted X Y z n) +
    (∑' n, if N < n then weighted X Y z n else 0) = _ at h
  have hsplit : (∫ u : ℝ, F u) = (∫ u in (-2*T)..(2*T), F u) +
      ((∫ u in Set.Iic (-2*T), F u) + (∫ u in Set.Ioi (2*T), F u)) :=
    splitIntegral hi
  rw [hsplit, mul_add] at h
  have hZ (u : ℝ) : z + vertical a u =
      (1 / 2 : ℂ) + Complex.I * ((z.im + u : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [a]
  have hW (u : ℝ) : vertical a u =
      (1 / 2 : ℂ) - (z.re : ℂ) + Complex.I * (u : ℂ) := by
    apply Complex.ext <;> simp [vertical, a]
  simp only [F, integrand, hZ] at h
  simp only [hW] at h
  simpa only [weighted, coef, mollifier, X, Y, T, N, add_assoc] using h

end

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1.target_proof
