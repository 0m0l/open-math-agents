import OMAReductions.R_mo_514194_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.Order
open ENNReal renaming coe_one → 𝓖
open Filter renaming Tendsto → 𝒪,atTop → 𝒬,tendsto_add_atTop_nat → 𝓎,tendsto_add_atTop_iff_nat → 𝓣,tendsto_atTop_atTop → 𝔎,eventually_ge_atTop → 𝔏
open Filter.Eventually renaming of_forall → 𝒷,and → 𝓥
open Finset renaming range → 𝒜,sum_congr → 𝒯,mem_range → 𝒲,sum_range_succ → 𝒴,Ico → 𝒶,sum_add_distrib → 𝒸,mem_insert_of_mem → 𝒹,mul_sum → 𝒾,sum_Ico_consecutive → 𝓁,sum_mul → 𝓅,sum_eq_zero → 𝓆,sum_insert → 𝓊,mem_insert_self → 𝓋,mem_singleton → 𝓌,induction_on → 𝓐,sum_eq_single_of_mem → 𝓑,sum_range_succ' → 𝓗,abs_sum_le_sum_abs → 𝓨,sum_neg_distrib → 𝓫,sum_range_sub' → 𝓬,sum_singleton → 𝓮,sum_le_sum → 𝓲,sum_const → 𝓳,sum_sub_distrib → 𝔇,sum_range_add_sum_Ico → 𝔈,sum_eq_sum_Ico_succ_bot → 𝔉,sum_comm → 𝔊,range_eq_Ico → 𝔍
open Function renaming comp_def → 𝓯,iterate_add_apply → 𝔅
open MeasureTheory renaming volume → 𝒢,AEStronglyMeasurable → 𝒿,setIntegral_const → 𝓶,setIntegral_congr_fun → 𝓷,norm_integral_le_integral_norm → 𝓸,integral_tsum_of_summable_integral_norm → 𝓹,integral_nonneg → 𝓺,integral_mono_of_nonneg → 𝓻,integrable_const → 𝓼,ae_restrict_mem → 𝓽,ae_of_all → 𝓾,Integrable → 𝓿
open Nat renaming factorial_succ → 𝒦,centralBinom → 𝒩,Ico_succ_singleton → 𝓀,cast_zero → 𝓃,add_sub_cancel → 𝓇,lt_succ_iff → 𝓈,succ_mul_centralBinom_succ → 𝓍,cast_nonneg → 𝓒,cast_one → 𝓓,abs_cast → 𝓔,cast_mul → 𝓙,cast_add → 𝓚,le_succ → 𝓛,centralBinom_eq_two_mul_choose → 𝓦,add_sub_of_le → 𝓴
open Polynomial renaming smeval_X → 𝓪,smeval_sub → 𝔀,smeval_one → 𝔁,smeval_mul → 𝔂,smeval_comp → 𝔃
open Real renaming sin → 𝒞,sqrt → 𝒥,norm_eq_abs → 𝒰,sin_sq_le_one → 𝒱,sqrt_pos → 𝒵,cos → 𝒻,sqrt_le_sqrt → 𝓂,sq_sqrt → 𝓉,cos_sq' → 𝓘,hasDerivAt_sin → 𝓠,abs_sin_le_one → 𝓢,sqrt_nonneg → 𝓧,sqrt_sq → 𝓭,hasDerivAt_cos → 𝓱,dist_eq → 𝓵,volume_real_Ioc_of_le → 𝔑,sqrt_zero → 𝔒,sqrt_eq_rpow → 𝔓,sin_zero → 𝔔,sin_pi_div_two → 𝔖,pi_pos → 𝔗,one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero → 𝔘,norm_of_nonneg → 𝔙,cos_nonneg_of_mem_Icc → 𝔚,continuous_sqrt → 𝔛,continuous_cos → 𝔜
open Ring renaming choose_eq_smul → 𝓰,choose → 𝔐
open Set renaming mem_Iio → 𝒳,uIoc → 𝓏,uIoc_of_le → 𝓜,uIcc → 𝓩,univ → 𝔄


-- Step mo-514194.R1.H1: hypothesis H1 of reduction mo-514194.R1
-- Credit: @tanaeem-moosa
-- H1 := SeriesEquals (fun n =>     ((3 * n).factorial : ℝ) * (5 * n).factorial /       (2 ^ (15 * n) * (2 * n).factorial * (n.factorial : ℝ) ^ 6) *       (6671 * (n : ℝ) ^ 3 + 5278 * (n : ℝ) ^ 2 + 1185 * n + 90) / (2 * n + 1))     (1920 / Real.pi ^ 2)

open scoped BigOperators Topology

section Part1

private lemma B_nat (p q : ℕ) :
    ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ q =
      ((p.factorial * q.factorial : ℕ) : ℝ) / ((p + q + 1).factorial : ℝ) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, mul_one, add_zero, integral_pow, zero_pow
      (Nat.succ_ne_zero p), one_pow, sub_zero]
    rw [𝒦                 , 𝓙           ]
    have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    field_simp [hp]
    push_cast
    ring
  | succ q ih =>
    let u : ℝ → ℝ := fun z => (1 - z) ^ (q + 1)
    let u' : ℝ → ℝ := fun z => -((q + 1 : ℕ) : ℝ) * (1 - z) ^ q
    let v : ℝ → ℝ := fun z => z ^ (p + 1) / ((p + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun z => z ^ p
    have hu : ∀ x ∈ 𝓩        (0 : ℝ) 1, HasDerivAt u (u' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact (h1.pow (q + 1)).congr_deriv (by dsimp [u']; ring)
    have hv : ∀ x ∈ 𝓩        (0 : ℝ) 1, HasDerivAt v (v' x) x := by
      intro x _
      have hp : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact ((hasDerivAt_pow (p + 1) x).div_const ((p + 1 : ℕ) : ℝ)).congr_deriv
        (by dsimp [v']; field_simp [hp])
    have hu_int : IntervalIntegrable u' 𝒢                    0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hv_int : IntervalIntegrable v' 𝒢                    0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
    have h0 : u 0 * v 0 = 0 := by simp [u, v]
    have h1 : u 1 * v 1 = 0 := by simp [u, v]
    rw [h1, h0, sub_zero] at hibp
    have hEq : ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ (q + 1) =
        (((q + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) *
          ∫ z in (0 : ℝ)..1, z ^ (p + 1) * (1 - z) ^ q := by
      have hL : (∫ z in (0 : ℝ)..1, u z * v' z) = ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ (q + 1) := by
        refine intervalIntegral.integral_congr fun z _ => by dsimp [u, v']; ring
      have hR : (∫ z in (0 : ℝ)..1, u' z * v z) =
          -(((q + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) *
            ∫ z in (0 : ℝ)..1, z ^ (p + 1) * (1 - z) ^ q := by
        rw [← intervalIntegral.integral_const_mul (-(((q + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)))]
        refine intervalIntegral.integral_congr fun z _ => by dsimp [u', v]; ring
      rw [hL, hR] at hibp
      linarith
    rw [hEq, ih (p + 1)]
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac2 : ((p + (q + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [show p + 1 + q + 1 = p + (q + 1) + 1 by omega]
    rw [𝒦                  p, 𝒦                  q]
    push_cast
    field_simp [hp1, hfac2]

private lemma wallis_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k) =
      (Real.pi / 2) * ((𝒩                k : ℝ) / 4 ^ k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let u : ℝ → ℝ := fun θ => 𝒞        θ ^ (2 * k + 1)
    let u' : ℝ → ℝ := fun θ => ((2 * k + 1 : ℕ) : ℝ) * 𝒞        θ ^ (2 * k) * 𝒻        θ
    let v : ℝ → ℝ := fun θ => -𝒻        θ
    let v' : ℝ → ℝ := fun θ => 𝒞        θ
    have hu : ∀ θ ∈ 𝓩        (0 : ℝ) (Real.pi / 2), HasDerivAt u (u' θ) θ := by
      intro θ _
      exact ((𝓠                   θ).pow (2 * k + 1)).congr_deriv (by dsimp [u'])
    have hv : ∀ θ ∈ 𝓩        (0 : ℝ) (Real.pi / 2), HasDerivAt v (v' θ) θ := by
      intro θ _
      exact ((𝓱                   θ).neg).congr_deriv (by dsimp [v']; ring)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
    have hbd : u (Real.pi / 2) * v (Real.pi / 2) - u 0 * v 0 = 0 := by
      simp [u, v]
    rw [hbd] at hibp
    have hL : (∫ θ in (0 : ℝ)..(Real.pi / 2), u θ * v' θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * (k + 1)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp [u, v']
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      ring
    have hR : (∫ θ in (0 : ℝ)..(Real.pi / 2), u' θ * v θ) =
        -((2 * k + 1 : ℕ) : ℝ) *
          ((∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k)) -
            ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * (k + 1))) := by
      rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
        (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp [u', v]
      have hsc : 𝒻        θ ^ 2 = 1 - 𝒞        θ ^ 2 := 𝓘            θ
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      linear_combination -((2 * k + 1 : ℕ) : ℝ) * 𝒞        θ ^ (2 * k) * hsc
    rw [hL, hR] at hibp
    have hrec : ((2 * k + 2 : ℕ) : ℝ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * (k + 1)) =
        ((2 * k + 1 : ℕ) : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k) := by
      push_cast at hibp ⊢
      linarith
    have hc : 𝒩                (k + 1) * (k + 1) = (4 * k + 2) * 𝒩                k := by
      have h1 := 𝓍                              k
      linarith
    have hden : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * (k + 1)) =
        (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm _ ((2 * k + 2 : ℕ) : ℝ)]
      exact hrec
    rw [hstep, ih]
    have hcb : (𝒩                (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((4 * k + 2 : ℕ) : ℝ) * (𝒩                k : ℝ) := by exact_mod_cast hc
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast at hcb ⊢
    rw [pow_succ]
    have hcb' : (𝒩                (k + 1) : ℝ) =
        (4 * (k : ℝ) + 2) * (𝒩                k : ℝ) / ((k : ℝ) + 1) :=
      (eq_div_iff hk1).mpr hcb
    rw [hcb']
    field_simp [hden, hk1]
    ring

private noncomputable def c_f (i : ℕ) : ℝ :=
  ((4 * i).factorial : ℝ) / (256 ^ i * (i.factorial : ℝ) ^ 4)

private noncomputable def c_g (j : ℕ) : ℝ :=
  ((𝒩                j : ℝ) ^ 3) / 64 ^ j

private noncomputable def target_term (n : ℕ) : ℝ :=
  ((3 * n).factorial : ℝ) * (5 * n).factorial /
    (2 ^ (15 * n) * (2 * n).factorial * (n.factorial : ℝ) ^ 6) *
    (6671 * (n : ℝ) ^ 3 + 5278 * (n : ℝ) ^ 2 + 1185 * n + 90) / (2 * n + 1)

private noncomputable def p1a_z (n : ℕ) (z : ℝ) : ℝ :=
  if n = 0 then 0 else
    (n : ℝ) ^ 3 * c_f (2 * n) * c_g n * 128 ^ n *
      ((1 / 2 : ℝ) * (z ^ (3 * n - 1) * (1 - z) ^ (5 * n) +
        z ^ (3 * n - 1) * (1 - z) ^ (5 * n + 1) -
        z ^ (3 * n) * (1 - z) ^ (5 * n - 1) +
        z ^ (3 * n) * (1 - z) ^ (5 * n)))

private noncomputable def p1b_z (n : ℕ) (z : ℝ) : ℝ :=
  if n = 0 then 0 else
    (n : ℝ) ^ 3 * c_f (2 * n + 1) * c_g n * 128 ^ n *
      (2 * z ^ (3 * n) * (1 - z) ^ (5 * n + 2) +
        4 * z ^ (3 * n) * (1 - z) ^ (5 * n + 3) +
        2 * z ^ (3 * n) * (1 - z) ^ (5 * n + 4) -
        2 * z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 1) +
        2 * z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 3))

private noncomputable def p2_z (n : ℕ) (z : ℝ) : ℝ :=
  -(((2 * n + 2 : ℕ) : ℝ) ^ 3 * 32) * c_f (2 * n + 2) * c_g n * 128 ^ n *
    (z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 4) +
      z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 5) -
      2 * z ^ (3 * n + 2) * (1 - z) ^ (5 * n + 3) -
      3 * z ^ (3 * n + 2) * (1 - z) ^ (5 * n + 4))

private noncomputable def I_term (n : ℕ) (z : ℝ) : ℝ :=
  p1a_z n z + p1b_z n z + p2_z n z

private lemma c_f_mul_c_g_mul_128 (n : ℕ) :
    c_f (2 * n) * c_g n * 128 ^ n =
      ((8 * n).factorial : ℝ) / (2 ^ (15 * n) * (2 * n).factorial * (n.factorial : ℝ) ^ 6) := by
  dsimp [c_f, c_g]
  rw [𝓦                                 , Nat.choose_eq_factorial_div_factorial (by omega)]
  have hfac_n : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfac_2n : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hdiv : ((2 * n).factorial : ℝ) / ((n.factorial * (2 * n - n).factorial : ℕ) : ℝ) =
      ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
    rw [show 2 * n - n = n by omega, 𝓙           , sq]
  have hdvd : n.factorial * (2 * n - n).factorial ∣ (2 * n).factorial := by
    rw [show 2 * n - n = n by omega, show 2 * n = n + n by omega]
    exact Nat.factorial_mul_factorial_dvd_factorial_add n n
  rw [Nat.cast_div hdvd (by positivity), hdiv]
  rw [show 4 * (2 * n) = 8 * n by omega]
  have hpow : (256 : ℝ) ^ (2 * n) * 64 ^ n / 128 ^ n = (2 : ℝ) ^ (15 * n) := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, show (64 : ℝ) = 2 ^ 6 by norm_num,
      show (128 : ℝ) = 2 ^ 7 by norm_num]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      show 8 * (2 * n) + 6 * n = 15 * n + 7 * n by omega, pow_add]
    field_simp
  rw [← hpow]
  field_simp [hfac_n, hfac_2n]

private lemma c_f_succ_even_ratio (n : ℕ) :
    c_f (2 * n + 1) / c_f (2 * n) =
      ((8 * n + 1 : ℕ) : ℝ) * (8 * n + 3 : ℕ) * (4 * n + 1 : ℕ) /
        (32 * ((2 * n + 1 : ℕ) : ℝ) ^ 3) := by
  dsimp [c_f]
  rw [show 4 * (2 * n + 1) = (8 * n + 3) + 1 by omega, 𝒦                 ,
    show 8 * n + 3 = (8 * n + 2) + 1 by omega, 𝒦                 ,
    show 8 * n + 2 = (8 * n + 1) + 1 by omega, 𝒦                 ,
    show 8 * n + 1 = (8 * n) + 1 by omega, 𝒦                 ,
    show 4 * (2 * n) = 8 * n by omega, 𝒦                  (2 * n)]
  have h1 : ((8 * n).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp [h1, h2, h3]
  ring

private lemma c_f_succ2_even_ratio (n : ℕ) :
    c_f (2 * n + 2) / c_f (2 * n) =
      ((8 * n + 1 : ℕ) : ℝ) * (8 * n + 3 : ℕ) * (4 * n + 1 : ℕ) *
        (8 * n + 5 : ℕ) * (8 * n + 7 : ℕ) * (4 * n + 3 : ℕ) /
        (8192 * ((2 * n + 1 : ℕ) : ℝ) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 3) := by
  dsimp [c_f]
  rw [show 4 * (2 * n + 2) = (8 * n + 7) + 1 by omega, 𝒦                 ,
    show 8 * n + 7 = (8 * n + 6) + 1 by omega, 𝒦                 ,
    show 8 * n + 6 = (8 * n + 5) + 1 by omega, 𝒦                 ,
    show 8 * n + 5 = (8 * n + 4) + 1 by omega, 𝒦                 ,
    show 8 * n + 4 = (8 * n + 3) + 1 by omega, 𝒦                 ,
    show 8 * n + 3 = (8 * n + 2) + 1 by omega, 𝒦                 ,
    show 8 * n + 2 = (8 * n + 1) + 1 by omega, 𝒦                 ,
    show 8 * n + 1 = (8 * n) + 1 by omega, 𝒦                 ,
    show 4 * (2 * n) = 8 * n by omega,
    𝒦                  (2 * n + 1), 𝒦                  (2 * n)]
  have h1 : ((8 * n).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_add]
  field_simp [h1, h2, h3, h4]
  ring

private lemma integral_I_term_zero :
    ∫ z in (0 : ℝ)..1, I_term 0 z = (1 / 1920 : ℝ) * target_term 0 := by
  have heq : I_term 0 = fun z : ℝ =>
      (-(256 : ℝ) * c_f 2 * c_g 0) *
        (z ^ 1 * (1 - z) ^ 4 + z ^ 1 * (1 - z) ^ 5 -
          2 * z ^ 2 * (1 - z) ^ 3 - 3 * z ^ 2 * (1 - z) ^ 4) := by
    ext z
    dsimp [I_term, p1a_z, p1b_z, p2_z]
    norm_num
  rw [heq, intervalIntegral.integral_const_mul]
  have hint : ∫ z in (0 : ℝ)..1,
      (z ^ 1 * (1 - z) ^ 4 + z ^ 1 * (1 - z) ^ 5 -
        2 * z ^ 2 * (1 - z) ^ 3 - 3 * z ^ 2 * (1 - z) ^ 4) =
      (∫ z in (0 : ℝ)..1, z ^ 1 * (1 - z) ^ 4) +
        (∫ z in (0 : ℝ)..1, z ^ 1 * (1 - z) ^ 5) -
        2 * (∫ z in (0 : ℝ)..1, z ^ 2 * (1 - z) ^ 3) -
        3 * (∫ z in (0 : ℝ)..1, z ^ 2 * (1 - z) ^ 4) := by
    have c1 : IntervalIntegrable (fun z : ℝ => z ^ 1 * (1 - z) ^ 4) 𝒢                    0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have c2 : IntervalIntegrable (fun z : ℝ => z ^ 1 * (1 - z) ^ 5) 𝒢                    0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have c3 : IntervalIntegrable (fun z : ℝ => 2 * (z ^ 2 * (1 - z) ^ 3)) 𝒢                    0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have c4 : IntervalIntegrable (fun z : ℝ => 3 * (z ^ 2 * (1 - z) ^ 4)) 𝒢                    0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    simp only [mul_assoc]
    rw [intervalIntegral.integral_sub ((c1.add c2).sub c3) c4,
      intervalIntegral.integral_sub (c1.add c2) c3,
      intervalIntegral.integral_add c1 c2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hint, B_nat 1 4, B_nat 1 5, B_nat 2 3, B_nat 2 4]
  dsimp [c_f, c_g, target_term]
  norm_num [Nat.factorial]

private lemma B_shift_left (n k : ℕ) (hn : 1 ≤ n) :
    ∫ z in (0 : ℝ)..1, z ^ (3 * n - 1) * (1 - z) ^ (5 * n + k) =
      ((3 * n).factorial * (5 * n + k).factorial : ℝ) / ((8 * n + k).factorial : ℝ) / (3 * n) := by
  rw [B_nat (3 * n - 1) (5 * n + k)]
  rw [show (3 * n - 1) + (5 * n + k) + 1 = 8 * n + k by omega]
  have h3n : (3 * n : ℕ) = (3 * n - 1) + 1 := by omega
  have hfac : ((3 * n).factorial : ℝ) = (3 * n : ℕ) * ((3 * n - 1).factorial : ℝ) := by
    rw [h3n, 𝒦                 , 𝓙           ]; simp
  have h3n_ne : (3 * (n : ℝ)) ≠ 0 := by positivity
  have hd_ne : ((8 * n + k).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac]
  push_cast
  field_simp [h3n_ne, hd_ne]

private lemma B_shift_right (n k : ℕ) (hn : 1 ≤ n) :
    ∫ z in (0 : ℝ)..1, z ^ (3 * n + k) * (1 - z) ^ (5 * n - 1) =
      ((3 * n + k).factorial * (5 * n).factorial : ℝ) / ((8 * n + k).factorial : ℝ) / (5 * n) := by
  rw [B_nat (3 * n + k) (5 * n - 1)]
  rw [show (3 * n + k) + (5 * n - 1) + 1 = 8 * n + k by omega]
  have h5n : (5 * n : ℕ) = (5 * n - 1) + 1 := by omega
  have hfac : ((5 * n).factorial : ℝ) = (5 * n : ℕ) * ((5 * n - 1).factorial : ℝ) := by
    rw [h5n, 𝒦                 , 𝓙           ]; simp
  have h5n_ne : (5 * (n : ℝ)) ≠ 0 := by positivity
  have hd_ne : ((8 * n + k).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac]
  push_cast
  field_simp [h5n_ne, hd_ne]

private lemma integral_p1a (n : ℕ) (hn : 1 ≤ n) :
    ∫ z in (0 : ℝ)..1, p1a_z n z =
      (((3 * n).factorial : ℝ) * (5 * n).factorial /
        (2 ^ (15 * n) * (2 * n).factorial * (n.factorial : ℝ) ^ 6)) *
      (7 * (n : ℝ) ^ 2 / 30) := by
  have hne : n ≠ 0 := by omega
  have heq : p1a_z n = fun z : ℝ =>
      ((n : ℝ) ^ 3 * (c_f (2 * n) * c_g n * 128 ^ n) * (1 / 2 : ℝ)) *
        (z ^ (3 * n - 1) * (1 - z) ^ (5 * n) +
          z ^ (3 * n - 1) * (1 - z) ^ (5 * n + 1) -
          z ^ (3 * n) * (1 - z) ^ (5 * n - 1) +
          z ^ (3 * n) * (1 - z) ^ (5 * n)) := by
    ext z
    simp [p1a_z, hne]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  have c1 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n - 1) * (1 - z) ^ (5 * n)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c2 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n - 1) * (1 - z) ^ (5 * n + 1)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c3 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n) * (1 - z) ^ (5 * n - 1)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c4 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n) * (1 - z) ^ (5 * n)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_add ((c1.add c2).sub c3) c4,
    intervalIntegral.integral_sub (c1.add c2) c3,
    intervalIntegral.integral_add c1 c2]
  rw [show (∫ z in (0 : ℝ)..1, z ^ (3 * n - 1) * (1 - z) ^ (5 * n)) =
      ((3 * n).factorial * (5 * n).factorial : ℝ) / ((8 * n).factorial : ℝ) / (3 * n) by
      simpa using B_shift_left n 0 hn]
  rw [B_shift_left n 1 hn, B_nat (3 * n) (5 * n)]
  rw [show (∫ z in (0 : ℝ)..1, z ^ (3 * n) * (1 - z) ^ (5 * n - 1)) =
      ((3 * n).factorial * (5 * n).factorial : ℝ) / ((8 * n).factorial : ℝ) / (5 * n) by
      simpa using B_shift_right n 0 hn]
  rw [show 3 * n + 5 * n + 1 = 8 * n + 1 by omega]
  rw [c_f_mul_c_g_mul_128 n]
  rw [𝒦                  (5 * n), 𝒦                  (8 * n)]
  have hden : (n : ℝ) ≠ 0 := by positivity
  have h8n : ((8 * n).factorial : ℝ) ≠ 0 := by positivity
  have h2n : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hn6 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h81 : 8 * (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hden, h8n, h2n, hn6, h81]
  ring

private lemma integral_p1b (n : ℕ) (hn : 1 ≤ n) :
    ∫ z in (0 : ℝ)..1, p1b_z n z =
      (((3 * n).factorial : ℝ) * (5 * n).factorial /
        (2 ^ (15 * n) * (2 * n).factorial * (n.factorial : ℝ) ^ 6)) *
      ((n : ℝ) ^ 3 * (5 * n + 1) *
        (1456 * (n : ℝ) ^ 3 + 2366 * (n : ℝ) ^ 2 + 1262 * n + 220) /
        (256 * (2 * n + 1) ^ 4 * (8 * n + 5))) := by
  have hne : n ≠ 0 := by omega
  have heq : p1b_z n = fun z : ℝ =>
      ((n : ℝ) ^ 3 * (c_f (2 * n + 1) * c_g n * 128 ^ n)) *
        (2 * (z ^ (3 * n) * (1 - z) ^ (5 * n + 2)) +
          4 * (z ^ (3 * n) * (1 - z) ^ (5 * n + 3)) +
          2 * (z ^ (3 * n) * (1 - z) ^ (5 * n + 4)) -
          2 * (z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 1)) +
          2 * (z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 3))) := by
    ext z; simp [p1b_z, hne]; ring
  rw [heq, intervalIntegral.integral_const_mul]
  have c1 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n) * (1 - z) ^ (5 * n + 2)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c2 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n) * (1 - z) ^ (5 * n + 3)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c3 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n) * (1 - z) ^ (5 * n + 4)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c4 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 1)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c5 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 3)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_add (((c1.const_mul 2).add (c2.const_mul 4)).add (c3.const_mul 2) |>.sub (c4.const_mul 2)) (c5.const_mul 2),
    intervalIntegral.integral_sub (((c1.const_mul 2).add (c2.const_mul 4)).add (c3.const_mul 2)) (c4.const_mul 2),
    intervalIntegral.integral_add ((c1.const_mul 2).add (c2.const_mul 4)) (c3.const_mul 2),
    intervalIntegral.integral_add (c1.const_mul 2) (c2.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rw [B_nat (3 * n) (5 * n + 2), B_nat (3 * n) (5 * n + 3), B_nat (3 * n) (5 * n + 4),
    B_nat (3 * n + 1) (5 * n + 1), B_nat (3 * n + 1) (5 * n + 3)]
  rw [show 3 * n + (5 * n + 2) + 1 = 8 * n + 3 by omega,
    show 3 * n + (5 * n + 3) + 1 = 8 * n + 4 by omega,
    show 3 * n + (5 * n + 4) + 1 = 8 * n + 5 by omega,
    show 3 * n + 1 + (5 * n + 1) + 1 = 8 * n + 3 by omega,
    show 3 * n + 1 + (5 * n + 3) + 1 = 8 * n + 5 by omega]
  have hcf : c_f (2 * n + 1) * c_g n * 128 ^ n =
      (c_f (2 * n + 1) / c_f (2 * n)) * (c_f (2 * n) * c_g n * 128 ^ n) := by
    have h0 : c_f (2 * n) ≠ 0 := by dsimp [c_f]; positivity
    field_simp [h0]
  rw [hcf, c_f_succ_even_ratio n, c_f_mul_c_g_mul_128 n]
  rw [𝒦                  (3 * n),
    𝒦                  (5 * n + 3), 𝒦                  (5 * n + 2),
    𝒦                  (5 * n + 1), 𝒦                  (5 * n),
    𝒦                  (8 * n + 4), 𝒦                  (8 * n + 3),
    𝒦                  (8 * n + 2), 𝒦                  (8 * n + 1),
    𝒦                  (8 * n)]
  have h8n : ((8 * n).factorial : ℝ) ≠ 0 := by positivity
  have h2n : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hn6 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpos : (8 * (n : ℝ) + 2) ≠ 0 ∧ (8 * (n : ℝ) + 4) ≠ 0 ∧ (8 * (n : ℝ) + 5) ≠ 0 ∧
      (2 * (n : ℝ) + 1) ≠ 0 := ⟨by positivity, by positivity, by positivity, by positivity⟩
  push_cast
  field_simp [h8n, h2n, hn6, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2]
  ring

private lemma integral_p2 (n : ℕ) :
    ∫ z in (0 : ℝ)..1, p2_z n z =
      (((3 * n).factorial : ℝ) * (5 * n).factorial /
        (2 ^ (15 * n) * (2 * n).factorial * (n.factorial : ℝ) ^ 6)) *
      ((3 * n + 1) * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) *
        (7 * (n : ℝ) ^ 2 + 7 * n + 1) / (128 * (2 * n + 1) ^ 4)) := by
  have heq : p2_z n = fun z : ℝ =>
      (-(((2 * n + 2 : ℕ) : ℝ) ^ 3 * 32) * (c_f (2 * n + 2) * c_g n * 128 ^ n)) *
        (z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 4) +
          z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 5) -
          2 * (z ^ (3 * n + 2) * (1 - z) ^ (5 * n + 3)) -
          3 * (z ^ (3 * n + 2) * (1 - z) ^ (5 * n + 4))) := by
    ext z; simp [p2_z]; ring
  rw [heq, intervalIntegral.integral_const_mul]
  have c1 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 4)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c2 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n + 1) * (1 - z) ^ (5 * n + 5)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c3 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n + 2) * (1 - z) ^ (5 * n + 3)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have c4 : IntervalIntegrable (fun z : ℝ => z ^ (3 * n + 2) * (1 - z) ^ (5 * n + 4)) 𝒢                    0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_sub ((c1.add c2).sub (c3.const_mul 2)) (c4.const_mul 3),
    intervalIntegral.integral_sub (c1.add c2) (c3.const_mul 2),
    intervalIntegral.integral_add c1 c2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [B_nat (3 * n + 1) (5 * n + 4), B_nat (3 * n + 1) (5 * n + 5),
    B_nat (3 * n + 2) (5 * n + 3), B_nat (3 * n + 2) (5 * n + 4)]
  rw [show 3 * n + 1 + (5 * n + 4) + 1 = 8 * n + 6 by omega,
    show 3 * n + 1 + (5 * n + 5) + 1 = 8 * n + 7 by omega,
    show 3 * n + 2 + (5 * n + 3) + 1 = 8 * n + 6 by omega,
    show 3 * n + 2 + (5 * n + 4) + 1 = 8 * n + 7 by omega]
  have hcf : c_f (2 * n + 2) * c_g n * 128 ^ n =
      (c_f (2 * n + 2) / c_f (2 * n)) * (c_f (2 * n) * c_g n * 128 ^ n) := by
    have h0 : c_f (2 * n) ≠ 0 := by dsimp [c_f]; positivity
    field_simp [h0]
  rw [hcf, c_f_succ2_even_ratio n, c_f_mul_c_g_mul_128 n]
  rw [𝒦                  (3 * n + 1), 𝒦                  (3 * n),
    𝒦                  (5 * n + 4), 𝒦                  (5 * n + 3),
    𝒦                  (5 * n + 2), 𝒦                  (5 * n + 1), 𝒦                  (5 * n),
    𝒦                  (8 * n + 6), 𝒦                  (8 * n + 5),
    𝒦                  (8 * n + 4), 𝒦                  (8 * n + 3),
    𝒦                  (8 * n + 2), 𝒦                  (8 * n + 1), 𝒦                  (8 * n)]
  have h8n : ((8 * n).factorial : ℝ) ≠ 0 := by positivity
  have h2n : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hn6 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpos1 : (8 * (n : ℝ) + 2) ≠ 0 ∧ (8 * (n : ℝ) + 4) ≠ 0 ∧ (8 * (n : ℝ) + 6) ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  have hpos2 : (8 * (n : ℝ) + 8) ≠ 0 ∧ (2 * (n : ℝ) + 1) ≠ 0 ∧ ((n : ℝ) + 1) ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  push_cast
  field_simp [h8n, h2n, hn6, hpos1.1, hpos1.2.1, hpos1.2.2, hpos2.1, hpos2.2.1, hpos2.2.2]
  ring

private lemma integral_I_term (n : ℕ) :
    ∫ z in (0 : ℝ)..1, I_term n z = (1 / 1920 : ℝ) * target_term n := by
  rcases n with _ | m
  · exact integral_I_term_zero
  · set n := m + 1
    have hn : 1 ≤ n := by omega
    have hadd : ∫ z in (0 : ℝ)..1, I_term n z =
        (∫ z in (0 : ℝ)..1, p1a_z n z) + (∫ z in (0 : ℝ)..1, p1b_z n z) +
          (∫ z in (0 : ℝ)..1, p2_z n z) := by
      have c1 : IntervalIntegrable (p1a_z n) 𝒢                    0 1 := by
        change IntervalIntegrable (fun z => p1a_z n z) 𝒢                    0 1
        simp only [p1a_z]; split_ifs <;> exact Continuous.intervalIntegrable (by fun_prop) 0 1
      have c2 : IntervalIntegrable (p1b_z n) 𝒢                    0 1 := by
        change IntervalIntegrable (fun z => p1b_z n z) 𝒢                    0 1
        simp only [p1b_z]; split_ifs <;> exact Continuous.intervalIntegrable (by fun_prop) 0 1
      have c3 : IntervalIntegrable (p2_z n) 𝒢                    0 1 := by
        change IntervalIntegrable (fun z => p2_z n z) 𝒢                    0 1
        simp only [p2_z]; exact Continuous.intervalIntegrable (by fun_prop) 0 1
      dsimp [I_term]
      rw [intervalIntegral.integral_add (c1.add c2) c3, intervalIntegral.integral_add c1 c2]
    rw [hadd, integral_p1a n hn, integral_p1b n hn, integral_p2 n]
    dsimp [target_term]
    have hpos1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hpos2 : (8 * (n : ℝ) + 5) ≠ 0 := by positivity
    field_simp [hpos1, hpos2]
    ring

end Part1

section Part2

private noncomputable def K_ell (x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / 𝒥         (1 - x * 𝒞        θ ^ 2)

private noncomputable def E_ell (x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒥         (1 - x * 𝒞        θ ^ 2)

private noncomputable def F_K (x : ℝ) : ℝ := (2 / Real.pi) * K_ell x

private lemma centralBinom_le_four_pow (k : ℕ) : (𝒩                k : ℝ) ≤ 4 ^ k := by
  have hle : 𝒩                k ≤ 2 ^ (2 * k) := by
    rw [𝓦                                 ]
    exact Nat.choose_le_two_pow (2 * k) k
  have h1 : (𝒩                k : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by exact_mod_cast hle
  simpa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using h1

private lemma ring_choose_half (n : ℕ) :
    𝔐           ((1 / 2 : ℝ) + n - 1) n = (𝒩                n : ℝ) / 4 ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [𝓰                  , descPochhammer_succ_left]
    rw [𝓰                  ] at ih
    rw [𝔂                    , 𝓪                  , 𝔃                     , 𝔀                    ,
      𝓪                  , 𝔁                    , pow_one, pow_zero, one_nsmul]
    have hfac : (((n + 1).factorial : ℝ)⁻¹) = ((n + 1 : ℕ) : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹ := by
      rw [𝒦                 , 𝓙           , mul_inv]
    have hsub : ((1 / 2 : ℝ) + ↑(n + 1) - 1 - 1) = (1 / 2 : ℝ) + ↑n - 1 := by push_cast; ring
    have hlead : ((1 / 2 : ℝ) + ↑(n + 1) - 1) = (2 * (n : ℝ) + 1) / 2 := by push_cast; ring
    simp only [smul_eq_mul] at ih ⊢
    rw [hsub, hfac, mul_assoc, ← mul_assoc ((n.factorial : ℝ)⁻¹),
      mul_comm ((n.factorial : ℝ)⁻¹) ((1 / 2 : ℝ) + ↑(n + 1) - 1), mul_assoc, ih, hlead]
    have hc : 𝒩                (n + 1) * (n + 1) = (4 * n + 2) * 𝒩                n := by
      have h1 := 𝓍                              n; linarith
    have hcb : (𝒩                (n + 1) : ℝ) * ((n : ℝ) + 1) =
        (4 * (n : ℝ) + 2) * (𝒩                n : ℝ) := by exact_mod_cast hc
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcb' : (𝒩                (n + 1) : ℝ) =
        (4 * (n : ℝ) + 2) * (𝒩                n : ℝ) / ((n : ℝ) + 1) :=
      (eq_div_iff hn1).mpr hcb
    rw [hcb', pow_succ]
    push_cast
    field_simp [hn1]
    ring

private lemma one_div_sqrt_hasSum {y : ℝ} (hy : |y| < 1) :
    HasSum (fun k : ℕ => ((𝒩                k : ℝ) / 4 ^ k) * y ^ k) (1 / 𝒥         (1 - y)) := by
  have hball : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← 𝓖              , Metric.eball_coe]
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hps := 𝔘                                                    (1 / 2 : ℝ)
  have hsum := hps.hasSum hball
  have hsqrt : 1 / (1 - (0 + y)) ^ (1 / 2 : ℝ) = 1 / 𝒥         (1 - y) := by
    rw [zero_add, 𝔓                ]
  rw [hsqrt] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ring_choose_half k, mul_comm]

private lemma F_K_hasFPowerSeries :
    HasFPowerSeriesOnBall F_K
      (FormalMultilinearSeries.ofScalars ℝ fun k : ℕ => ((𝒩                k : ℝ) / 4 ^ k) ^ 2) 0 1 := by
  refine ⟨?_, by positivity, ?_⟩
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    have hnorm : ∀ k : ℕ, ‖FormalMultilinearSeries.ofScalars ℝ
        (fun k : ℕ => ((𝒩                k : ℝ) / 4 ^ k) ^ 2) k‖ * (r : ℝ) ^ k ≤ (r : ℝ) ^ k := by
      intro k
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hcb : ((𝒩                k : ℝ) / 4 ^ k) ^ 2 ≤ 1 := by
        have h1 : (𝒩                k : ℝ) / 4 ^ k ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact centralBinom_le_four_pow k
        have h0 : 0 ≤ (𝒩                k : ℝ) / 4 ^ k := by positivity
        nlinarith
      have hnorm_le : ‖((𝒩                k : ℝ) / 4 ^ k) ^ 2‖ ≤ 1 := by
        rw [𝔙                   (by positivity)]
        exact hcb
      exact mul_le_of_le_one_left (by positivity) hnorm_le
    exact (summable_geometric_of_lt_one r.2 (by exact_mod_cast hr)).of_nonneg_of_le
      (fun k => mul_nonneg (norm_nonneg _) (by positivity)) hnorm
  · intro x hx
    have hx_lt : |x| < 1 := by
      have hx' : x ∈ Metric.ball (0 : ℝ) 1 := by
        rwa [← 𝓖              , Metric.eball_coe] at hx
      simpa [Metric.mem_ball, dist_zero_right] using hx'
    have hterm : ∀ k : ℕ,
        ((FormalMultilinearSeries.ofScalars ℝ
          (fun k : ℕ => ((𝒩                k : ℝ) / 4 ^ k) ^ 2)) k) (fun _ => x) =
          ((𝒩                k : ℝ) / 4 ^ k) ^ 2 * x ^ k := by
      intro k
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
    simp_rw [hterm]
    let μ := 𝒢.restrict                    (Set.Ioc (0 : ℝ) (Real.pi / 2))
    let G : ℕ → ℝ → ℝ := fun k θ => ((𝒩                k : ℝ) / 4 ^ k) * x ^ k * 𝒞        θ ^ (2 * k)
    have hG_int : ∀ k : ℕ, 𝓿                        (G k) μ := fun k =>
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hG_bound : ∀ k : ℕ, ∫ θ, ‖G k θ‖ ∂μ ≤ (Real.pi / 2) * |x| ^ k := by
      intro k
      have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), ‖G k θ‖ ≤ |x| ^ k := by
        intro θ _
        dsimp [G]
        rw [abs_mul, abs_mul, abs_pow]
        have hcb : |(𝒩                k : ℝ) / 4 ^ k| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
          exact centralBinom_le_four_pow k
        have hsin : |𝒞        θ ^ (2 * k)| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (𝓢                   θ)
        calc |(𝒩                k : ℝ) / 4 ^ k| * |x| ^ k * |𝒞        θ ^ (2 * k)|
            ≤ 1 * |x| ^ k * 1 := by gcongr
          _ = |x| ^ k := by ring
      have hmeas : ∫ θ, ‖G k θ‖ ∂μ ≤ ∫ _ in Set.Ioc (0 : ℝ) (Real.pi / 2), |x| ^ k := by
        refine 𝓻                                     (𝓾                       _ fun _ => norm_nonneg _)
          (𝓼                              _) ?_
        filter_upwards [𝓽                             measurableSet_Ioc] with θ hθ
        exact hle θ hθ
      have hconst : (∫ _ in Set.Ioc (0 : ℝ) (Real.pi / 2), |x| ^ k) = (Real.pi / 2) * |x| ^ k := by
        rw [𝓶                              , smul_eq_mul,
          𝔑                          (by positivity), sub_zero, mul_comm]
      exact hmeas.trans_eq hconst
    have hG_sum : Summable fun k : ℕ => ∫ θ, ‖G k θ‖ ∂μ := by
      refine ((summable_geometric_of_lt_one (abs_nonneg x) hx_lt).mul_left (Real.pi / 2)).of_nonneg_of_le
        (fun k => 𝓺                             fun _ => norm_nonneg _) hG_bound
    have htsum_eq := 𝓹                                                     hG_int hG_sum
    have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
        (∑' k : ℕ, G k θ) = 1 / 𝒥         (1 - x * 𝒞        θ ^ 2) := by
      intro θ _
      have hy : |x * 𝒞        θ ^ 2| < 1 := by
        rw [abs_mul, abs_pow]
        have h1 : |𝒞        θ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (𝓢                   θ)
        calc |x| * |𝒞        θ| ^ 2 ≤ |x| * 1 := by gcongr
          _ = |x| := mul_one _
          _ < 1 := hx_lt
      have hs := one_div_sqrt_hasSum hy
      refine (hs.congr_fun fun k => ?_).tsum_eq
      dsimp [G]
      rw [mul_pow, ← pow_mul, mul_comm 2 k]
      ring
    have hK_eq : K_ell x = ∑' k : ℕ, ∫ θ in (0 : ℝ)..(Real.pi / 2), G k θ := by
      rw [K_ell, intervalIntegral.integral_of_le (by positivity)]
      have hcon : ∫ θ, (1 / 𝒥         (1 - x * 𝒞        θ ^ 2)) ∂μ = ∫ θ, (∑' k : ℕ, G k θ) ∂μ := by
        refine 𝓷                                   measurableSet_Ioc fun θ hθ => (hpt θ hθ).symm
      rw [hcon, ← htsum_eq]
      refine tsum_congr fun k => ?_
      rw [intervalIntegral.integral_of_le (by positivity)]
    have hsum_final : HasSum (fun k : ℕ => ((𝒩                k : ℝ) / 4 ^ k) ^ 2 * x ^ k) (F_K x) := by
      have hGk : ∀ k : ℕ, (2 / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2), G k θ) =
          ((𝒩                k : ℝ) / 4 ^ k) ^ 2 * x ^ k := by
        intro k
        dsimp [G]
        have hlin : ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (((𝒩                k : ℝ) / 4 ^ k) * x ^ k) * 𝒞        θ ^ (2 * k) =
            (((𝒩                k : ℝ) / 4 ^ k) * x ^ k) *
              ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k) :=
          intervalIntegral.integral_const_mul _ _
        rw [hlin, wallis_even k]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
      have hsum_G : HasSum (fun k : ℕ => ∫ θ in (0 : ℝ)..(Real.pi / 2), G k θ) (K_ell x) := by
        rw [hK_eq]
        exact (hG_sum.of_norm_bounded fun k => by
          rw [intervalIntegral.integral_of_le (by positivity)]
          exact 𝓸                                            _).hasSum
      simpa [F_K, hGk] using hsum_G.mul_left (2 / Real.pi)
    simpa using hsum_final

private lemma F_K_analyticOn : AnalyticOnNhd ℝ F_K (Metric.ball (0 : ℝ) 1) := by
  have h := F_K_hasFPowerSeries.analyticOnNhd
  rwa [← 𝓖              , Metric.eball_coe] at h

private lemma F_K_zero : F_K 0 = 1 := by
  simp [F_K, K_ell, Real.pi_ne_zero]

private lemma hasDerivAt_E_ell {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt E_ell ((E_ell x - K_ell x) / (2 * x)) x := by
  let δ : ℝ := min x (1 - x) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let s := Metric.ball x δ
  let F : ℝ → ℝ → ℝ := fun t θ => 𝒥         (1 - t * 𝒞        θ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun t θ => -𝒞        θ ^ 2 / (2 * 𝒥         (1 - t * 𝒞        θ ^ 2))
  have hpos_s : ∀ t ∈ s, ∀ θ : ℝ, (1 - x) / 2 ≤ 1 - t * 𝒞        θ ^ 2 := by
    intro t ht θ
    have htx : |t - x| < δ := by simpa [s, Metric.mem_ball, 𝓵           ] using ht
    have ht_le : t ≤ x + δ := by linarith [(abs_lt.mp htx).2]
    have h1 : x + δ ≤ (1 + x) / 2 := by dsimp [δ]; linarith [min_le_right x (1 - x)]
    have hs2 : 𝒞        θ ^ 2 ≤ 1 := 𝒱                  θ
    have ht_nonneg : 0 ≤ t := by
      have h2 : x - δ ≤ t := by linarith [(abs_lt.mp htx).1]
      have h3 : δ ≤ x / 2 := by dsimp [δ]; linarith [min_le_left x (1 - x)]
      linarith
    nlinarith
  have hpos_x : (1 - x) / 2 > 0 := by linarith
  let bound : ℝ := 1 / (2 * 𝒥         ((1 - x) / 2))
  have h_meas : ∀ᶠ t in 𝓝 x, 𝒿                                  (F t)
      (𝒢.restrict                    (𝓏        0 (Real.pi / 2))) :=
    𝒷                           fun t =>
      (Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_uIoc
  have h_int : IntervalIntegrable (F x) 𝒢                    0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  have h'_meas : 𝒿                                  (F' x)
      (𝒢.restrict                    (𝓏        0 (Real.pi / 2))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ => ?_
    have hp := lt_of_lt_of_le hpos_x (hpos_s x (Metric.mem_ball_self hδ) θ)
    have hsq := (𝒵.mpr             hp).ne'
    exact mul_ne_zero (by norm_num) hsq
  have h_bound : ∀ᵐ θ ∂𝒢                   , θ ∈ 𝓏        (0 : ℝ) (Real.pi / 2) →
      ∀ t ∈ s, ‖F' t θ‖ ≤ bound := by
    refine 𝒷                           fun θ _ t ht => ?_
    dsimp [F', bound]
    rw [abs_div, abs_neg, abs_pow, sq_abs, abs_mul, abs_of_pos (by norm_num),
      abs_of_nonneg (𝓧                _)]
    have hsq : 𝒥         ((1 - x) / 2) ≤ 𝒥         (1 - t * 𝒞        θ ^ 2) :=
      𝓂                 (hpos_s t ht θ)
    have hsq_pos : 0 < 𝒥         ((1 - x) / 2) := 𝒵.mpr             hpos_x
    have hnum : 𝒞        θ ^ 2 ≤ 1 := 𝒱                  θ
    exact div_le_div₀ (by norm_num) hnum (by positivity) (by nlinarith)
  have h_diff : ∀ᵐ θ ∂𝒢                   , θ ∈ 𝓏        (0 : ℝ) (Real.pi / 2) →
      ∀ t ∈ s, HasDerivAt (fun r => F r θ) (F' t θ) t := by
    refine 𝒷                           fun θ _ t ht => ?_
    have h_inner : HasDerivAt (fun r => 1 - r * 𝒞        θ ^ 2) (-𝒞        θ ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const (𝒞        θ ^ 2))).congr_deriv
        (by ring)
    have hne : 1 - t * 𝒞        θ ^ 2 ≠ 0 := by linarith [hpos_s t ht θ]
    exact (h_inner.sqrt hne).congr_deriv (by dsimp [F'])
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x hδ) h_meas h_int h'_meas h_bound
    intervalIntegrable_const h_diff).2
  have hval : (∫ θ in (0 : ℝ)..(Real.pi / 2), F' x θ) = (E_ell x - K_ell x) / (2 * x) := by
    have hint1 : IntervalIntegrable (fun θ => 𝒥         (1 - x * 𝒞        θ ^ 2))
        𝒢                    0 (Real.pi / 2) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
    have hint2 : IntervalIntegrable (fun θ => 1 / 𝒥         (1 - x * 𝒞        θ ^ 2))
        𝒢                    0 (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun θ _ => ?_
      have hpos : 0 < 1 - x * 𝒞        θ ^ 2 := by
        have hs2 : 𝒞        θ ^ 2 ≤ 1 := 𝒱                  θ
        nlinarith
      exact (𝒵.mpr             hpos).ne'
    have heq : (fun θ : ℝ => F' x θ) = fun θ : ℝ =>
        (1 / (2 * x)) * (𝒥         (1 - x * 𝒞        θ ^ 2) - 1 / 𝒥         (1 - x * 𝒞        θ ^ 2)) := by
      ext θ
      set u := 1 - x * 𝒞        θ ^ 2
      have hpos : 0 < u := by
        have hs2 : 𝒞        θ ^ 2 ≤ 1 := 𝒱                  θ
        dsimp [u]
        nlinarith
      have hsq_ne : 𝒥         u ≠ 0 := (𝒵.mpr             hpos).ne'
      have hsq2 : 𝒥         u ^ 2 = u := 𝓉            hpos.le
      dsimp [F']
      change -𝒞        θ ^ 2 / (2 * 𝒥         u) = (1 / (2 * x)) * (𝒥         u - 1 / 𝒥         u)
      field_simp [hx0.ne', hsq_ne]
      rw [hsq2]
      dsimp [u]
      ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2]
    dsimp [E_ell, K_ell]
    ring
  rwa [hval] at hres

private lemma hasDerivAt_K_ell {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt K_ell ((E_ell x - (1 - x) * K_ell x) / (2 * x * (1 - x))) x := by
  let δ : ℝ := min x (1 - x) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let s := Metric.ball x δ
  let F : ℝ → ℝ → ℝ := fun t θ => 1 / 𝒥         (1 - t * 𝒞        θ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun t θ =>
    𝒞        θ ^ 2 / (2 * (1 - t * 𝒞        θ ^ 2) * 𝒥         (1 - t * 𝒞        θ ^ 2))
  have hpos_s : ∀ t ∈ s, ∀ θ : ℝ, (1 - x) / 2 ≤ 1 - t * 𝒞        θ ^ 2 := by
    intro t ht θ
    have htx : |t - x| < δ := by simpa [s, Metric.mem_ball, 𝓵           ] using ht
    have ht_le : t ≤ x + δ := by linarith [(abs_lt.mp htx).2]
    have h1 : x + δ ≤ (1 + x) / 2 := by dsimp [δ]; linarith [min_le_right x (1 - x)]
    have hs2 : 𝒞        θ ^ 2 ≤ 1 := 𝒱                  θ
    have ht_nonneg : 0 ≤ t := by
      have h2 : x - δ ≤ t := by linarith [(abs_lt.mp htx).1]
      have h3 : δ ≤ x / 2 := by dsimp [δ]; linarith [min_le_left x (1 - x)]
      linarith
    nlinarith
  have hpos_x : (1 - x) / 2 > 0 := by linarith
  let bound : ℝ := 1 / (2 * ((1 - x) / 2) * 𝒥         ((1 - x) / 2))
  have h_meas : ∀ᶠ t in 𝓝 x, 𝒿                                  (F t)
      (𝒢.restrict                    (𝓏        0 (Real.pi / 2))) := by
    filter_upwards [Metric.ball_mem_nhds x hδ] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun θ _ =>
      (𝒵.mpr             (lt_of_lt_of_le hpos_x (hpos_s t ht θ))).ne'
  have h_int : IntervalIntegrable (F x) 𝒢                    0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun θ _ =>
      (𝒵.mpr             (lt_of_lt_of_le hpos_x (hpos_s x (Metric.mem_ball_self hδ) θ))).ne'
  have h'_meas : 𝒿                                  (F' x)
      (𝒢.restrict                    (𝓏        0 (Real.pi / 2))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ => ?_
    have hp := lt_of_lt_of_le hpos_x (hpos_s x (Metric.mem_ball_self hδ) θ)
    have hsq := (𝒵.mpr             hp).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp.ne') hsq
  have h_bound : ∀ᵐ θ ∂𝒢                   , θ ∈ 𝓏        (0 : ℝ) (Real.pi / 2) →
      ∀ t ∈ s, ‖F' t θ‖ ≤ bound := by
    refine 𝒷                           fun θ _ t ht => ?_
    dsimp [F', bound]
    have hp := hpos_s t ht θ
    have hpos_t : 0 < 1 - t * 𝒞        θ ^ 2 := lt_of_lt_of_le hpos_x hp
    change |𝒞        θ ^ 2 / (2 * (1 - t * 𝒞        θ ^ 2) * 𝒥         (1 - t * 𝒞        θ ^ 2))| ≤
      1 / (2 * ((1 - x) / 2) * 𝒥         ((1 - x) / 2))
    rw [abs_div, abs_pow, sq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num),
      abs_of_pos hpos_t, abs_of_nonneg (𝓧                _)]
    have hsq : 𝒥         ((1 - x) / 2) ≤ 𝒥         (1 - t * 𝒞        θ ^ 2) := 𝓂                 hp
    have hsq_pos : 0 < 𝒥         ((1 - x) / 2) := 𝒵.mpr             hpos_x
    have hnum : 𝒞        θ ^ 2 ≤ 1 := 𝒱                  θ
    have hden_le : 2 * ((1 - x) / 2) * 𝒥         ((1 - x) / 2) ≤
        2 * (1 - t * 𝒞        θ ^ 2) * 𝒥         (1 - t * 𝒞        θ ^ 2) := by
      gcongr
    exact div_le_div₀ (by norm_num) hnum (by positivity) hden_le
  have h_diff : ∀ᵐ θ ∂𝒢                   , θ ∈ 𝓏        (0 : ℝ) (Real.pi / 2) →
      ∀ t ∈ s, HasDerivAt (fun r => F r θ) (F' t θ) t := by
    refine 𝒷                           fun θ _ t ht => ?_
    have h_inner : HasDerivAt (fun r => 1 - r * 𝒞        θ ^ 2) (-𝒞        θ ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const (𝒞        θ ^ 2))).congr_deriv
        (by ring)
    have hp : 0 < 1 - t * 𝒞        θ ^ 2 := lt_of_lt_of_le hpos_x (hpos_s t ht θ)
    have hsq_ne : 𝒥         (1 - t * 𝒞        θ ^ 2) ≠ 0 := (𝒵.mpr             hp).ne'
    have hinv := (hasDerivAt_const t (1 : ℝ)).div (h_inner.sqrt hp.ne') hsq_ne
    refine hinv.congr_deriv ?_
    set u := 1 - t * 𝒞        θ ^ 2
    have hsq2 : 𝒥         u ^ 2 = u := 𝓉            hp.le
    have hu_sq_ne : 𝒥         u ≠ 0 := hsq_ne
    dsimp [F']
    change (0 * 𝒥         u - 1 * (-𝒞        θ ^ 2 / (2 * 𝒥         u))) / 𝒥         u ^ 2 =
      𝒞        θ ^ 2 / (2 * u * 𝒥         u)
    rw [hsq2]
    field_simp [hu_sq_ne, hp.ne']
    ring
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x hδ) h_meas h_int h'_meas h_bound
    intervalIntegrable_const h_diff).2
  have hibp : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (-(1 - 2 * 𝒞        θ ^ 2) / 𝒥         (1 - x * 𝒞        θ ^ 2) -
        x * 𝒞        θ ^ 2 * (1 - 𝒞        θ ^ 2) /
          ((1 - x * 𝒞        θ ^ 2) * 𝒥         (1 - x * 𝒞        θ ^ 2))) = 0 := by
    let h : ℝ → ℝ := fun θ => -𝒞        θ * 𝒻        θ / 𝒥         (1 - x * 𝒞        θ ^ 2)
    let h' : ℝ → ℝ := fun θ =>
      -(1 - 2 * 𝒞        θ ^ 2) / 𝒥         (1 - x * 𝒞        θ ^ 2) -
        x * 𝒞        θ ^ 2 * (1 - 𝒞        θ ^ 2) /
          ((1 - x * 𝒞        θ ^ 2) * 𝒥         (1 - x * 𝒞        θ ^ 2))
    have hderiv : ∀ θ ∈ 𝓩        (0 : ℝ) (Real.pi / 2), HasDerivAt h (h' θ) θ := by
      intro θ _
      set u := 1 - x * 𝒞        θ ^ 2
      have hpos : 0 < u := by
        have hs2 : 𝒞        θ ^ 2 ≤ 1 := 𝒱                  θ
        dsimp [u]
        nlinarith
      have hsq_ne : 𝒥         u ≠ 0 := (𝒵.mpr             hpos).ne'
      have hsq2 : 𝒥         u ^ 2 = u := 𝓉            hpos.le
      have hnum : HasDerivAt (fun t => -𝒞        t * 𝒻        t) (-(1 - 2 * 𝒞        θ ^ 2)) θ := by
        refine (((𝓠                   θ).neg).mul (𝓱                   θ)).congr_deriv ?_
        have hcs : 𝒻        θ ^ 2 = 1 - 𝒞        θ ^ 2 := 𝓘            θ
        simp only [Pi.neg_apply]
        nlinarith
      have hden_in : HasDerivAt (fun t => 1 - x * 𝒞        t ^ 2) (-2 * x * 𝒞        θ * 𝒻        θ) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).sub (((𝓠                   θ).pow 2).const_mul x)).congr_deriv
          (by ring)
      have hden := hden_in.sqrt hpos.ne'
      refine (hnum.div hden hsq_ne).congr_deriv ?_
      have hcs : 𝒻        θ ^ 2 = 1 - 𝒞        θ ^ 2 := 𝓘            θ
      dsimp [h']
      change (-(1 - 2 * 𝒞        θ ^ 2) * 𝒥         u -
          -𝒞        θ * 𝒻        θ * (-2 * x * 𝒞        θ * 𝒻        θ / (2 * 𝒥         u))) /
          𝒥         u ^ 2 =
        -(1 - 2 * 𝒞        θ ^ 2) / 𝒥         u -
          x * 𝒞        θ ^ 2 * (1 - 𝒞        θ ^ 2) / (u * 𝒥         u)
      rw [hsq2]
      field_simp [hsq_ne, hpos.ne']
      nlinarith [hcs]
    have hint_h' : IntervalIntegrable h' 𝒢                    0 (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ =>
          (𝒵.mpr             (by have := 𝒱                  θ; nlinarith)).ne'
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ => ?_
        have hp : 0 < 1 - x * 𝒞        θ ^ 2 := by have := 𝒱                  θ; nlinarith
        have hsq := (𝒵.mpr             hp).ne'
        positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_h'
    have hbd : h (Real.pi / 2) - h 0 = 0 := by simp [h]
    rw [hbd] at hftc
    exact hftc
  have hint_E : IntervalIntegrable (fun θ => 𝒥         (1 - x * 𝒞        θ ^ 2))
      𝒢                    0 (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  have hint_K : IntervalIntegrable (fun θ => (1 - x) / 𝒥         (1 - x * 𝒞        θ ^ 2))
      𝒢                    0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun θ _ =>
      (𝒵.mpr             (by have := 𝒱                  θ; nlinarith)).ne'
  have hFx_int : IntervalIntegrable (F' x) 𝒢                    0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ => ?_
    have hp : 0 < 1 - x * 𝒞        θ ^ 2 := by have := 𝒱                  θ; nlinarith
    have hsq := (𝒵.mpr             hp).ne'
    positivity
  have hrel : (2 * x * (1 - x)) * (∫ θ in (0 : ℝ)..(Real.pi / 2), F' x θ) -
      (E_ell x - (1 - x) * K_ell x) = 0 := by
    have h1 : (2 * x * (1 - x)) * (∫ θ in (0 : ℝ)..(Real.pi / 2), F' x θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (2 * x * (1 - x)) * F' x θ :=
      (intervalIntegral.integral_const_mul _ _).symm
    have h2 : E_ell x - (1 - x) * K_ell x =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (𝒥         (1 - x * 𝒞        θ ^ 2) - (1 - x) / 𝒥         (1 - x * 𝒞        θ ^ 2)) := by
      dsimp [E_ell, K_ell]
      rw [intervalIntegral.integral_sub hint_E hint_K]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [h1, h2, ← intervalIntegral.integral_sub (hFx_int.const_mul _) (hint_E.sub hint_K)]
    have heq_in : ∀ θ : ℝ,
        (2 * x * (1 - x)) * F' x θ -
          (𝒥         (1 - x * 𝒞        θ ^ 2) - (1 - x) / 𝒥         (1 - x * 𝒞        θ ^ 2)) =
        x * (-(1 - 2 * 𝒞        θ ^ 2) / 𝒥         (1 - x * 𝒞        θ ^ 2) -
          x * 𝒞        θ ^ 2 * (1 - 𝒞        θ ^ 2) /
            ((1 - x * 𝒞        θ ^ 2) * 𝒥         (1 - x * 𝒞        θ ^ 2))) := by
      intro θ
      set u := 1 - x * 𝒞        θ ^ 2
      have hp : 0 < u := by have := 𝒱                  θ; dsimp [u]; nlinarith
      have hsq_ne : 𝒥         u ≠ 0 := (𝒵.mpr             hp).ne'
      have hsq2 : 𝒥         u ^ 2 = u := 𝓉            hp.le
      dsimp [F']
      change (2 * x * (1 - x)) * (𝒞        θ ^ 2 / (2 * u * 𝒥         u)) -
          (𝒥         u - (1 - x) / 𝒥         u) =
        x * (-(1 - 2 * 𝒞        θ ^ 2) / 𝒥         u -
          x * 𝒞        θ ^ 2 * (1 - 𝒞        θ ^ 2) / (u * 𝒥         u))
      field_simp [hsq_ne, hp.ne']
      rw [hsq2]
      dsimp [u]
      ring
    rw [intervalIntegral.integral_congr fun θ _ => heq_in θ, intervalIntegral.integral_const_mul,
      hibp, mul_zero]
  have hval : (∫ θ in (0 : ℝ)..(Real.pi / 2), F' x θ) =
      (E_ell x - (1 - x) * K_ell x) / (2 * x * (1 - x)) := by
    have hden : 2 * x * (1 - x) ≠ 0 := by nlinarith
    exact (eq_div_iff hden).mpr (by linarith)
  rwa [hval] at hres

private noncomputable def Dx (h : ℝ → ℝ) (x : ℝ) : ℝ := x * (1 - x) * deriv h x

private lemma hasDerivAt_F_K {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt F_K ((E_ell x - (1 - x) * K_ell x) / (Real.pi * x * (1 - x))) x := by
  have h := (hasDerivAt_K_ell hx0 hx1).const_mul (2 / Real.pi)
  refine h.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hx0.ne', (sub_pos.mpr hx1).ne']

private lemma Dx_F_K_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Dx F_K x = (E_ell x - (1 - x) * K_ell x) / Real.pi := by
  dsimp [Dx]
  rw [(hasDerivAt_F_K hx0 hx1).deriv]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hx0.ne', (sub_pos.mpr hx1).ne']

private lemma hasDerivAt_Dx_F_K {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (Dx F_K) (F_K x / 4) x := by
  let g : ℝ → ℝ := fun t => (E_ell t - (1 - t) * K_ell t) / Real.pi
  have hg_ev : Dx F_K =ᶠ[𝓝 x] g := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx0 hx1
    filter_upwards [hmem] with t ht
    exact Dx_F_K_eq ht.1 ht.2
  have hE := hasDerivAt_E_ell hx0 hx1
  have hK := hasDerivAt_K_ell hx0 hx1
  have h1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hprod := h1m.mul hK
  have hnum := hE.sub hprod
  have hdiv := hnum.div_const Real.pi
  have hg : HasDerivAt g (F_K x / 4) x := by
    refine hdiv.congr_deriv ?_
    dsimp [F_K]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hxne : x ≠ 0 := hx0.ne'
    have h1xne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    field_simp [hpi, hxne, h1xne]
    ring
  exact hg.congr_of_eventuallyEq hg_ev

private lemma hasDerivAt_F_K_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => F_K (1 - t))
      (-(E_ell (1 - x) - x * K_ell (1 - x)) / (Real.pi * x * (1 - x))) x := by
  have h1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hF := hasDerivAt_F_K (sub_pos.mpr hx1) (by linarith : 1 - x < 1)
  have hcomp := hF.comp (x := x) h1m
  refine hcomp.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hxne : x ≠ 0 := hx0.ne'
  have h1xne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  rw [show (1 : ℝ) - (1 - x) = x by ring]
  field_simp [hpi, hxne, h1xne]

private lemma Dx_F_K_one_sub_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Dx (fun t => F_K (1 - t)) x = -(E_ell (1 - x) - x * K_ell (1 - x)) / Real.pi := by
  dsimp [Dx]
  rw [(hasDerivAt_F_K_one_sub hx0 hx1).deriv]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hx0.ne', (sub_pos.mpr hx1).ne']

private lemma hasDerivAt_Dx_F_K_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (Dx (fun t => F_K (1 - t))) (F_K (1 - x) / 4) x := by
  let g : ℝ → ℝ := fun t => -Dx F_K (1 - t)
  have hg_ev : Dx (fun t => F_K (1 - t)) =ᶠ[𝓝 x] g := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx0 hx1
    filter_upwards [hmem] with t ht
    rw [Dx_F_K_one_sub_eq ht.1 ht.2]
    dsimp [g]
    rw [Dx_F_K_eq (sub_pos.mpr ht.2) (by linarith [ht.1] : 1 - t < 1), show (1 : ℝ) - (1 - t) = t by ring]
    ring
  have h1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hDx := (hasDerivAt_Dx_F_K (sub_pos.mpr hx1) (by linarith : 1 - x < 1)).comp x h1m
  have hg : HasDerivAt g (F_K (1 - x) / 4) x := by
    refine hDx.neg.congr_deriv ?_
    ring
  exact hg.congr_of_eventuallyEq hg_ev

private noncomputable def W_ell (x : ℝ) : ℝ :=
  F_K (1 - x) * Dx F_K x - Dx (fun t => F_K (1 - t)) x * F_K x

private lemma hasDerivAt_W_ell {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt W_ell 0 x := by
  have h1 := (hasDerivAt_F_K_one_sub hx0 hx1).mul (hasDerivAt_Dx_F_K hx0 hx1)
  have h2 := (hasDerivAt_Dx_F_K_one_sub hx0 hx1).mul (hasDerivAt_F_K hx0 hx1)
  refine (h1.sub h2).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hxne : x ≠ 0 := hx0.ne'
  have h1xne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  dsimp [Dx]
  rw [(hasDerivAt_F_K hx0 hx1).deriv, (hasDerivAt_F_K_one_sub hx0 hx1).deriv]
  field_simp [hpi, hxne, h1xne]
  ring

private lemma W_ell_const_on_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, W_ell x = W_ell (1 / 2) := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv W_ell x = 0 := fun x hx =>
    (hasDerivAt_W_ell hx.1 hx.2).deriv
  intro x hx
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hasDerivAt_W_ell ht.1 ht.2).differentiableAt.differentiableWithinAt)
    hderiv hx (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)

private lemma K_ell_one_sub_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    |K_ell (1 - x)| ≤ (Real.pi / 2) / 𝒥         x := by
  have hpos : ∀ θ : ℝ, x ≤ 1 - (1 - x) * 𝒞        θ ^ 2 := by
    intro θ
    have hs2 : 𝒞        θ ^ 2 ≤ 1 := 𝒱                  θ
    nlinarith
  have h_le : ∀ θ : ℝ, 1 / 𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) ≤ 1 / 𝒥         x := fun θ =>
    one_div_le_one_div_of_le (𝒵.mpr             hx0) (𝓂                 (hpos θ))
  have hint : IntervalIntegrable (fun θ => 1 / 𝒥         (1 - (1 - x) * 𝒞        θ ^ 2))
      𝒢                    0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun θ _ =>
      (𝒵.mpr             (lt_of_lt_of_le hx0 (hpos θ))).ne'
  have hK_nn : 0 ≤ K_ell (1 - x) := by
    rw [K_ell]
    exact intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  have hK_le : K_ell (1 - x) ≤ (Real.pi / 2) / 𝒥         x := by
    rw [K_ell]
    have hm := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      hint intervalIntegrable_const fun θ _ => h_le θ
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, mul_comm] using hm
  rw [abs_of_nonneg hK_nn]
  exact hK_le

private lemma E_ell_sub_K_ell_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    |E_ell x - K_ell x| ≤ Real.pi * x := by
  have hint_E : IntervalIntegrable (fun θ => 𝒥         (1 - x * 𝒞        θ ^ 2))
      𝒢                    0 (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  have hint_K : IntervalIntegrable (fun θ => 1 / 𝒥         (1 - x * 𝒞        θ ^ 2))
      𝒢                    0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun θ _ =>
      (𝒵.mpr             (by have := 𝒱                  θ; nlinarith)).ne'
  have hsub : E_ell x - K_ell x =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), -x * 𝒞        θ ^ 2 / 𝒥         (1 - x * 𝒞        θ ^ 2) := by
    rw [E_ell, K_ell, ← intervalIntegral.integral_sub hint_E hint_K]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    set u := 1 - x * 𝒞        θ ^ 2
    have hp : 0 < u := by have := 𝒱                  θ; dsimp [u]; nlinarith
    have hsq_ne : 𝒥         u ≠ 0 := (𝒵.mpr             hp).ne'
    have hsq2 : 𝒥         u ^ 2 = u := 𝓉            hp.le
    field_simp [hsq_ne]
    rw [hsq2]
    dsimp [u]
    ring
  rw [hsub]
  have hnorm_le : ∀ θ ∈ 𝓏        (0 : ℝ) (Real.pi / 2),
      ‖-x * 𝒞        θ ^ 2 / 𝒥         (1 - x * 𝒞        θ ^ 2)‖ ≤ 2 * x := by
    intro θ _
    change |-x * 𝒞        θ ^ 2 / 𝒥         (1 - x * 𝒞        θ ^ 2)| ≤ 2 * x
    have hp : 1 / 2 ≤ 1 - x * 𝒞        θ ^ 2 := by have := 𝒱                  θ; nlinarith
    have hsq_ge : 1 / 2 ≤ 𝒥         (1 - x * 𝒞        θ ^ 2) := by
      rw [show (1 / 2 : ℝ) = 𝒥         (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, 𝓭            (by norm_num)]]
      exact 𝓂                 (by linarith)
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hx0, abs_pow,
      abs_of_nonneg (𝓧                _)]
    have hs : |𝒞        θ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (𝓢                   θ)
    calc x * |𝒞        θ| ^ 2 / 𝒥         (1 - x * 𝒞        θ ^ 2)
        ≤ (x * 1) / (1 / 2) := div_le_div₀ (by positivity) (by nlinarith) (by positivity) hsq_ge
      _ = 2 * x := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  change |∫ θ in (0 : ℝ)..(Real.pi / 2), -x * 𝒞        θ ^ 2 / 𝒥         (1 - x * 𝒞        θ ^ 2)| ≤
    (2 * x) * |(Real.pi / 2) - 0| at hbound
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] at hbound
  calc |∫ θ in (0 : ℝ)..(Real.pi / 2), -x * 𝒞        θ ^ 2 / 𝒥         (1 - x * 𝒞        θ ^ 2)|
      ≤ (2 * x) * (Real.pi / 2) := hbound
    _ = Real.pi * x := by ring

private lemma E_ell_one_sub_bound {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    |E_ell (1 - x) - 1| ≤ (Real.pi / 2) * 𝒥         x := by
  have hint1 : IntervalIntegrable (fun θ => 𝒥         (1 - (1 - x) * 𝒞        θ ^ 2))
      𝒢                    0 (Real.pi / 2) := Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  have hint2 : IntervalIntegrable 𝒻        𝒢                    0 (Real.pi / 2) :=
    Continuous.intervalIntegrable 𝔜                   0 (Real.pi / 2)
  have hcos_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒻        θ = 1 := by
    rw [integral_cos, 𝔖                  , 𝔔            , sub_zero]
  have hdiff : E_ell (1 - x) - 1 =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) - 𝒻        θ) := by
    calc E_ell (1 - x) - 1
        = (∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒥         (1 - (1 - x) * 𝒞        θ ^ 2)) -
            ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒻        θ := by rw [E_ell, hcos_int]
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), (𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) - 𝒻        θ) :=
          (intervalIntegral.integral_sub hint1 hint2).symm
  rw [hdiff]
  have hnorm_le : ∀ θ ∈ 𝓏        (0 : ℝ) (Real.pi / 2),
      ‖𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) - 𝒻        θ‖ ≤ 𝒥         x := by
    intro θ hθ
    rw [𝓜              (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hcos_nn : 0 ≤ 𝒻        θ := 𝔚                          ⟨by linarith [hθ.1, 𝔗          ], hθ.2⟩
    have hcos_sq : 𝒥         (1 - 𝒞        θ ^ 2) = 𝒻        θ := by
      rw [← 𝓘            θ, 𝓭            hcos_nn]
    have ha_ge : 1 - 𝒞        θ ^ 2 ≤ 1 - (1 - x) * 𝒞        θ ^ 2 := by
      have hs : 0 ≤ 𝒞        θ ^ 2 := sq_nonneg _
      nlinarith
    have hb_nn : 0 ≤ 1 - 𝒞        θ ^ 2 := by rw [← 𝓘            θ]; exact sq_nonneg _
    have hsq_le : 𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) ≤
        𝒥         (1 - 𝒞        θ ^ 2) + 𝒥         (x * 𝒞        θ ^ 2) := by
      rw [← 𝓭            (by positivity : 0 ≤ 𝒥         (1 - 𝒞        θ ^ 2) + 𝒥         (x * 𝒞        θ ^ 2))]
      refine 𝓂                 ?_
      have h1 : 𝒥         (1 - 𝒞        θ ^ 2) ^ 2 = 1 - 𝒞        θ ^ 2 := 𝓉            hb_nn
      have h2 : 𝒥         (x * 𝒞        θ ^ 2) ^ 2 = x * 𝒞        θ ^ 2 :=
        𝓉            (mul_nonneg hx0 (sq_nonneg _))
      have h3 : 0 ≤ 𝒥         (1 - 𝒞        θ ^ 2) * 𝒥         (x * 𝒞        θ ^ 2) := by positivity
      nlinarith
    have hge0 : 0 ≤ 𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) - 𝒻        θ := by
      rw [← hcos_sq, sub_nonneg]
      exact 𝓂                 ha_ge
    change |𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) - 𝒻        θ| ≤ 𝒥         x
    rw [abs_of_nonneg hge0]
    have hsub1 : 𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) - 𝒻        θ ≤ 𝒥         (x * 𝒞        θ ^ 2) := by
      linarith [hsq_le, hcos_sq]
    have hsub2 : 𝒥         (x * 𝒞        θ ^ 2) ≤ 𝒥         x :=
      𝓂                 (by have := 𝒱                  θ; nlinarith)
    exact le_trans hsub1 hsub2
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  change |∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒥         (1 - (1 - x) * 𝒞        θ ^ 2) - 𝒻        θ| ≤
    𝒥         x * |(Real.pi / 2) - 0| at hbound
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] at hbound
  linarith [hbound]

private lemma W_ell_eq_one_div_pi {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    W_ell x = 1 / Real.pi := by
  have hgroup : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      W_ell t = (2 / Real.pi ^ 2) * (K_ell (1 - t) * (E_ell t - K_ell t) + E_ell (1 - t) * K_ell t) := by
    intro t ht
    dsimp [W_ell]
    rw [Dx_F_K_eq ht.1 ht.2, Dx_F_K_one_sub_eq ht.1 ht.2]
    dsimp [F_K]
    ring
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    intro n
    dsimp [u]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu_lim : 𝒪              u 𝒬            (𝓝 0) := by
    have h1 : 𝒪              ((fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ fun a => a + 2) 𝒬            (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (𝓎                            2)
    refine h1.congr fun n => ?_
    dsimp [u]
    push_cast
    ring
  have hsqrt_lim : 𝒪              (fun n : ℕ => 𝒥         (u n)) 𝒬            (𝓝 0) := by
    have h1 := (𝔛.continuousAt.tendsto                   ).comp hu_lim
    simpa only [𝓯                , 𝔒             ] using h1
  have hK_lim : 𝒪              (fun n : ℕ => K_ell (u n)) 𝒬            (𝓝 (Real.pi / 2)) := by
    have hF0 : ContinuousAt F_K 0 :=
      (F_K_analyticOn.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos))
    have hF_lim : 𝒪              (fun n : ℕ => F_K (u n)) 𝒬            (𝓝 1) := by
      have h1 := hF0.tendsto.comp hu_lim
      simpa only [𝓯                , F_K_zero] using h1
    have heq : ∀ n : ℕ, K_ell (u n) = (Real.pi / 2) * F_K (u n) := fun n => by
      dsimp [F_K]; field_simp [Real.pi_ne_zero]
    simp_rw [heq]
    have hmul := hF_lim.const_mul (Real.pi / 2)
    rwa [mul_one] at hmul
  have hE_lim : 𝒪              (fun n : ℕ => E_ell (1 - u n)) 𝒬            (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hsqrt_lim.const_mul (Real.pi / 2))
    change |E_ell (1 - u n) - 1| ≤ (Real.pi / 2) * 𝒥         (u n)
    have hmem := hu_mem n
    exact @E_ell_one_sub_bound (u n) hmem.1.le (by linarith [hmem.2])
  have hprod_lim : 𝒪              (fun n : ℕ => K_ell (1 - u n) * (E_ell (u n) - K_ell (u n)))
      𝒬            (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hsqrt_lim.const_mul (Real.pi ^ 2 / 2))
    change |K_ell (1 - u n) * (E_ell (u n) - K_ell (u n))| ≤ (Real.pi ^ 2 / 2) * 𝒥         (u n)
    rw [abs_mul]
    have hmem := hu_mem n
    have h1 := @K_ell_one_sub_bound (u n) hmem.1 (by linarith [hmem.2])
    have h2 := @E_ell_sub_K_ell_bound (u n) hmem.1 hmem.2.le
    have hsq_pos : 0 < 𝒥         (u n) := 𝒵.mpr             hmem.1
    have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hsq_eq : (Real.pi / 2) / 𝒥         (u n) * (Real.pi * u n) =
        (Real.pi ^ 2 / 2) * 𝒥         (u n) := by
      have hu2 : 𝒥         (u n) ^ 2 = u n := 𝓉            hmem.1.le
      calc (Real.pi / 2) / 𝒥         (u n) * (Real.pi * u n)
          = (Real.pi / 2) / 𝒥         (u n) * (Real.pi * 𝒥         (u n) ^ 2) := by rw [hu2]
        _ = (Real.pi ^ 2 / 2) * 𝒥         (u n) := by field_simp [hsq_pos.ne']
    exact hmul.trans_eq hsq_eq
  have hW_lim : 𝒪              (fun n : ℕ => W_ell (u n)) 𝒬            (𝓝 (1 / Real.pi)) := by
    have heq : ∀ n : ℕ, W_ell (u n) =
        (2 / Real.pi ^ 2) * (K_ell (1 - u n) * (E_ell (u n) - K_ell (u n)) + E_ell (1 - u n) * K_ell (u n)) :=
      fun n => hgroup (u n) ⟨(hu_mem n).1, by linarith [(hu_mem n).2]⟩
    simp_rw [heq]
    have hlim_in := hprod_lim.add (hE_lim.mul hK_lim)
    have hlim_out := hlim_in.const_mul (2 / Real.pi ^ 2)
    have hval : (2 / Real.pi ^ 2) * (0 + 1 * (Real.pi / 2)) = 1 / Real.pi := by
      have hpi := Real.pi_ne_zero
      field_simp [hpi]
      ring
    rwa [hval] at hlim_out
  have hW_const : ∀ n : ℕ, W_ell (u n) = W_ell (1 / 2) := fun n =>
    W_ell_const_on_Ioo (u n) ⟨(hu_mem n).1, by linarith [(hu_mem n).2]⟩
  have hhalf : W_ell (1 / 2) = 1 / Real.pi := by
    simp_rw [hW_const] at hW_lim
    exact tendsto_const_nhds_iff.mp hW_lim
  rw [W_ell_const_on_Ioo x ⟨hx0, hx1⟩, hhalf]

private noncomputable def D_op (h : ℝ → ℝ) (z : ℝ) : ℝ := z * (1 - z) * deriv h z

private noncomputable def x_map (z : ℝ) : ℝ := z / (2 - z)

private noncomputable def xp (z : ℝ) : ℝ := 2 * z * (1 - z) / (2 - z) ^ 2

private noncomputable def bracket (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  D_op (D_op f) z * g z - D_op f z * D_op g z + f z * D_op (D_op g) z - xp z * f z * g z

private noncomputable def L_op (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  D_op (D_op (D_op h)) z - xp z * D_op h z - D_op xp z * h z / 2

private lemma x_map_mem_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    x_map z ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp [x_map]
  refine ⟨div_pos hz0 (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

private lemma hasDerivAt_x_map {z : ℝ} (hz : z ≠ 2) :
    HasDerivAt x_map (2 / (2 - z) ^ 2) z := by
  have hnum : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
  have hden : HasDerivAt (fun t : ℝ => 2 - t) (-1) z :=
    ((hasDerivAt_const z (2 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  refine (hnum.div hden h2z).congr_deriv ?_
  ring

private lemma D_op_comp_x_map {h : ℝ → ℝ} {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hh : DifferentiableAt ℝ h (x_map z)) :
    D_op (fun t => h (x_map t)) z = Dx h (x_map z) := by
  have hc : HasDerivAt (fun t => h (x_map t)) (deriv h (x_map z) * (2 / (2 - z) ^ 2)) z :=
    (hh.hasDerivAt).comp z (hasDerivAt_x_map (by linarith))
  rw [show D_op (fun t => h (x_map t)) z = z * (1 - z) * deriv (fun t => h (x_map t)) z from rfl, hc.deriv]
  dsimp [Dx, x_map]
  have h2z : 2 - z ≠ 0 := by linarith
  field_simp [h2z]
  ring

private lemma bracket_F_K_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    bracket (fun t => F_K (1 - x_map t) ^ 2 / 2) (fun t => F_K (x_map t) ^ 2) z =
      1 / Real.pi ^ 2 := by
  let u : ℝ → ℝ := fun t => F_K (1 - x_map t)
  let v : ℝ → ℝ := fun t => F_K (x_map t)
  have hx_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x_map t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht =>
    x_map_mem_Ioo ht.1 ht.2
  have hu_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u t := by
    intro t ht
    have hxt := hx_mem t ht
    exact (hasDerivAt_F_K_one_sub hxt.1 hxt.2).differentiableAt.comp t
      (hasDerivAt_x_map (by linarith [ht.2])).differentiableAt
  have hv_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ v t := by
    intro t ht
    have hxt := hx_mem t ht
    exact (hasDerivAt_F_K hxt.1 hxt.2).differentiableAt.comp t
      (hasDerivAt_x_map (by linarith [ht.2])).differentiableAt
  have hDu : ∀ t ∈ Set.Ioo (0 : ℝ) 1, D_op u t = Dx (fun s => F_K (1 - s)) (x_map t) := by
    intro t ht
    have hxt := hx_mem t ht
    exact D_op_comp_x_map ht.1 ht.2 (hasDerivAt_F_K_one_sub hxt.1 hxt.2).differentiableAt
  have hDv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, D_op v t = Dx F_K (x_map t) := by
    intro t ht
    have hxt := hx_mem t ht
    exact D_op_comp_x_map ht.1 ht.2 (hasDerivAt_F_K hxt.1 hxt.2).differentiableAt
  have hDDu : D_op (D_op u) z = (xp z / 4) * u z := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 z := Ioo_mem_nhds hz0 hz1
    have hev : D_op u =ᶠ[𝓝 z] (fun t => Dx (fun s => F_K (1 - s)) (x_map t)) := by
      filter_upwards [hmem] with t ht
      exact hDu t ht
    have hxt := hx_mem z ⟨hz0, hz1⟩
    have hd : HasDerivAt (fun t => Dx (fun s => F_K (1 - s)) (x_map t))
        ((F_K (1 - x_map z) / 4) * (2 / (2 - z) ^ 2)) z :=
      (hasDerivAt_Dx_F_K_one_sub hxt.1 hxt.2).comp z (hasDerivAt_x_map (by linarith))
    dsimp [D_op, xp, u]
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    ring
  have hDDv : D_op (D_op v) z = (xp z / 4) * v z := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 z := Ioo_mem_nhds hz0 hz1
    have hev : D_op v =ᶠ[𝓝 z] (fun t => Dx F_K (x_map t)) := by
      filter_upwards [hmem] with t ht
      exact hDv t ht
    have hxt := hx_mem z ⟨hz0, hz1⟩
    have hd : HasDerivAt (fun t => Dx F_K (x_map t))
        ((F_K (x_map z) / 4) * (2 / (2 - z) ^ 2)) z :=
      (hasDerivAt_Dx_F_K hxt.1 hxt.2).comp z (hasDerivAt_x_map (by linarith))
    dsimp [D_op, xp, v]
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    ring
  let f : ℝ → ℝ := fun t => u t ^ 2 / 2
  let g : ℝ → ℝ := fun t => v t ^ 2
  have hDf_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, D_op f t = u t * D_op u t := by
    intro t ht
    have hd := ((hu_diff t ht).hasDerivAt.pow 2).div_const 2
    change HasDerivAt (fun t => u t ^ 2 / 2) (↑2 * u t ^ (2 - 1) * deriv u t / 2) t at hd
    dsimp [D_op, f]
    rw [hd.deriv]
    ring
  have hDg_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, D_op g t = 2 * v t * D_op v t := by
    intro t ht
    have hd := (hv_diff t ht).hasDerivAt.pow 2
    change HasDerivAt (fun t => v t ^ 2) (↑2 * v t ^ (2 - 1) * deriv v t) t at hd
    dsimp [D_op, g]
    rw [hd.deriv]
    ring
  have hDu_diff : DifferentiableAt ℝ (D_op u) z := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 z := Ioo_mem_nhds hz0 hz1
    have hev : D_op u =ᶠ[𝓝 z] (fun t => Dx (fun s => F_K (1 - s)) (x_map t)) := by
      filter_upwards [hmem] with t ht; exact hDu t ht
    have hxt := hx_mem z ⟨hz0, hz1⟩
    exact ((hasDerivAt_Dx_F_K_one_sub hxt.1 hxt.2).comp z (hasDerivAt_x_map (by linarith))).congr_of_eventuallyEq hev |>.differentiableAt
  have hDv_diff : DifferentiableAt ℝ (D_op v) z := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 z := Ioo_mem_nhds hz0 hz1
    have hev : D_op v =ᶠ[𝓝 z] (fun t => Dx F_K (x_map t)) := by
      filter_upwards [hmem] with t ht; exact hDv t ht
    have hxt := hx_mem z ⟨hz0, hz1⟩
    exact ((hasDerivAt_Dx_F_K hxt.1 hxt.2).comp z (hasDerivAt_x_map (by linarith))).congr_of_eventuallyEq hev |>.differentiableAt
  have hDDf : D_op (D_op f) z = D_op u z ^ 2 + (xp z / 4) * u z ^ 2 := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 z := Ioo_mem_nhds hz0 hz1
    have hev : D_op f =ᶠ[𝓝 z] (fun t => u t * D_op u t) := by
      filter_upwards [hmem] with t ht; exact hDf_eq t ht
    have hd := ((hu_diff z ⟨hz0, hz1⟩).hasDerivAt.mul hDu_diff.hasDerivAt).congr_of_eventuallyEq hev
    have h1 : D_op (D_op f) z = D_op u z * D_op u z + u z * D_op (D_op u) z := by
      rw [show D_op (D_op f) z = z * (1 - z) * deriv (D_op f) z from rfl, hd.deriv]
      dsimp [D_op]
      ring
    rw [h1, hDDu]
    ring
  have hDDg : D_op (D_op g) z = 2 * D_op v z ^ 2 + (xp z / 2) * v z ^ 2 := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 z := Ioo_mem_nhds hz0 hz1
    have hev : D_op g =ᶠ[𝓝 z] (fun t => 2 * v t * D_op v t) := by
      filter_upwards [hmem] with t ht; exact hDg_eq t ht
    have hd := (((hv_diff z ⟨hz0, hz1⟩).hasDerivAt.const_mul 2).mul hDv_diff.hasDerivAt).congr_of_eventuallyEq hev
    have h1 : D_op (D_op g) z = 2 * D_op v z * D_op v z + 2 * v z * D_op (D_op v) z := by
      rw [show D_op (D_op g) z = z * (1 - z) * deriv (D_op g) z from rfl, hd.deriv]
      dsimp [D_op]
      ring
    rw [h1, hDDv]
    ring
  have hW : u z * D_op v z - D_op u z * v z = 1 / Real.pi := by
    have hxt := hx_mem z ⟨hz0, hz1⟩
    rw [hDu z ⟨hz0, hz1⟩, hDv z ⟨hz0, hz1⟩]
    exact W_ell_eq_one_div_pi hxt.1 hxt.2
  change bracket f g z = 1 / Real.pi ^ 2
  dsimp [bracket]
  rw [hDDf, hDDg, hDf_eq z ⟨hz0, hz1⟩, hDg_eq z ⟨hz0, hz1⟩]
  have halg : (D_op u z ^ 2 + xp z / 4 * u z ^ 2) * g z - (u z * D_op u z) * (2 * v z * D_op v z) +
      f z * (2 * D_op v z ^ 2 + xp z / 2 * v z ^ 2) - xp z * f z * g z =
      (u z * D_op v z - D_op u z * v z) ^ 2 := by
    dsimp [f, g]
    ring
  rw [halg, hW]
  ring

end Part2

section Part3

private noncomputable def a_fn (z : ℝ) : ℝ := 4 * z * (2 - z) * (1 - z) ^ 2

private noncomputable def b_fn (z : ℝ) : ℝ := 8 * z * (1 - z) / (2 - z) ^ 2

private noncomputable def f_term (i : ℕ) (z : ℝ) : ℝ := (1 - z / 2) * c_f i * a_fn z ^ i

private noncomputable def g_term (j : ℕ) (z : ℝ) : ℝ := c_g j * b_fn z ^ j

private noncomputable def F_sum (z : ℝ) : ℝ := ∑' i : ℕ, f_term i z

private noncomputable def G_sum (z : ℝ) : ℝ := ∑' j : ℕ, g_term j z

private lemma c_g_nonneg (j : ℕ) : 0 ≤ c_g j := by dsimp [c_g]; positivity

private lemma c_g_le_one (j : ℕ) : c_g j ≤ 1 := by
  dsimp [c_g]
  have h1 : (𝒩                j : ℝ) / 4 ^ j ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact centralBinom_le_four_pow j
  have h0 : 0 ≤ (𝒩                j : ℝ) / 4 ^ j := by positivity
  have hcb : ((𝒩                j : ℝ) / 4 ^ j) ^ 3 ≤ 1 := by nlinarith [sq_nonneg ((𝒩                j : ℝ) / 4 ^ j)]
  calc (𝒩                j : ℝ) ^ 3 / 64 ^ j
      = ((𝒩                j : ℝ) / 4 ^ j) ^ 3 := by
        rw [div_pow, ← pow_mul, show (64 : ℝ) = (4 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 j]
    _ ≤ 1 := hcb

private lemma c_f_nonneg (i : ℕ) : 0 ≤ c_f i := by dsimp [c_f]; positivity

private lemma c_f_succ_rel (i : ℕ) :
    ((i + 1 : ℝ) ^ 3) * c_f (i + 1) =
      (i + 1 / 4 : ℝ) * (i + 1 / 2) * (i + 3 / 4) * c_f i := by
  dsimp [c_f]
  have h4 : (4 * (i + 1)).factorial =
      (4 * i + 4) * (4 * i + 3) * (4 * i + 2) * (4 * i + 1) * (4 * i).factorial := by
    rw [show 4 * (i + 1) = (4 * i + 3) + 1 by omega, 𝒦                 ]
    rw [show 4 * i + 3 = (4 * i + 2) + 1 by omega, 𝒦                 ]
    rw [show 4 * i + 2 = (4 * i + 1) + 1 by omega, 𝒦                 ]
    rw [show 4 * i + 1 = (4 * i) + 1 by omega, 𝒦                 ]
    ring
  rw [h4, 𝒦                 , pow_succ]
  have hfac : (i.factorial : ℝ) ≠ 0 := by positivity
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hfac, hi1]
  ring

private lemma c_g_succ_rel (j : ℕ) :
    ((j + 1 : ℝ) ^ 3) * c_g (j + 1) = (j + 1 / 2 : ℝ) ^ 3 * c_g j := by
  dsimp [c_g]
  have hc : 𝒩                (j + 1) * (j + 1) = (4 * j + 2) * 𝒩                j := by
    have h1 := 𝓍                              j; linarith
  have hcb : (𝒩                (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (4 * (j : ℝ) + 2) * (𝒩                j : ℝ) := by exact_mod_cast hc
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hcb' : (𝒩                (j + 1) : ℝ) =
      (4 * (j : ℝ) + 2) * (𝒩                j : ℝ) / ((j : ℝ) + 1) :=
    (eq_div_iff hj1).mpr hcb
  rw [hcb', pow_succ]
  field_simp [hj1]
  ring

private lemma c_f_le_one (i : ℕ) : c_f i ≤ 1 := by
  induction i with
  | zero => simp [c_f]
  | succ i ih =>
    have hrel := c_f_succ_rel i
    have hi3 : (0 : ℝ) < (i + 1 : ℝ) ^ 3 := by positivity
    have hstep : c_f (i + 1) =
        ((i + 1 / 4 : ℝ) * (i + 1 / 2) * (i + 3 / 4) / (i + 1 : ℝ) ^ 3) * c_f i := by
      have h1 := congrArg (fun t => t / (i + 1 : ℝ) ^ 3) hrel
      field_simp [hi3.ne'] at h1 ⊢
      linarith
    rw [hstep]
    have hnum_le : (i + 1 / 4 : ℝ) * (i + 1 / 2) * (i + 3 / 4) ≤ (i + 1 : ℝ) ^ 3 := by
      have h0 : (0 : ℝ) ≤ i := 𝓒               i
      nlinarith
    have hfrac : (i + 1 / 4 : ℝ) * (i + 1 / 2) * (i + 3 / 4) / (i + 1 : ℝ) ^ 3 ≤ 1 :=
      (div_le_one hi3).mpr hnum_le
    have hfrac0 : 0 ≤ (i + 1 / 4 : ℝ) * (i + 1 / 2) * (i + 3 / 4) / (i + 1 : ℝ) ^ 3 := by positivity
    nlinarith [c_f_nonneg i]

private lemma scalarsSeries_radius_ge_one {c : ℕ → ℝ} (m : ℕ) (C : ℝ) (_hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ m * C) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  lift r to NNReal using hr.ne_top
  apply FormalMultilinearSeries.le_radius_of_summable
  have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr
  have hs0 : Summable fun k : ℕ => ((k + 1 : ℝ) ^ m * C) * (r : ℝ) ^ k := by
    have hbase : Summable fun k : ℕ => (k : ℝ) ^ m * (r : ℝ) ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one m (by simpa [𝒰               , abs_of_nonneg r.2] using hr_lt)
    have hshift : Summable fun k : ℕ => ((k + 1 : ℝ) ^ m) * (r : ℝ) ^ (k + 1) :=
      ((summable_nat_add_iff 1).mpr hbase).congr fun k => by push_cast; ring
    by_cases hr0 : (r : ℝ) = 0
    · simp only [hr0]
      refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      rw [𝓌                   ] at hk
      simp [hk]
    · have hdiv : Summable fun k : ℕ => ((k + 1 : ℝ) ^ m * C) * (r : ℝ) ^ k := by
        have hmul := (hshift.mul_right (C / (r : ℝ)))
        refine hmul.congr fun k => ?_
        rw [pow_succ]
        field_simp [hr0]
      exact hdiv
  refine hs0.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (by positivity)) fun k => ?_
  rw [FormalMultilinearSeries.ofScalars_norm, 𝒰               ]
  exact mul_le_mul_of_nonneg_right (hc k) (by positivity)

private lemma scalarsSeries_analytic {c : ℕ → ℝ} (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ m * C) :
    AnalyticOnNhd ℝ (FormalMultilinearSeries.ofScalars ℝ c).sum (Metric.ball 0 1) := by
  have hrad := scalarsSeries_radius_ge_one m C hC hc
  have hfp : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℝ c).sum
      (FormalMultilinearSeries.ofScalars ℝ c) 0 1 :=
    ((FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hrad)).mono
      one_pos hrad
  have h := hfp.analyticOnNhd
  rwa [← 𝓖              , Metric.eball_coe] at h

private lemma scalarsSeries_sum_eq {c : ℕ → ℝ} (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ m * C) {w : ℝ} (hw : |w| < 1) :
    (FormalMultilinearSeries.ofScalars ℝ c).sum w = ∑' k : ℕ, c k * w ^ k := by
  have hrad := scalarsSeries_radius_ge_one m C hC hc
  have h1 : w ∈ Metric.eball (0 : ℝ) (1 : NNReal) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, 𝒰               ]
    exact hw
  have hw_eb : w ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    lt_of_lt_of_le (by simpa using h1) hrad
  have hsum := (FormalMultilinearSeries.ofScalars ℝ c).hasSum hw_eb
  refine (hsum.congr_fun fun k => ?_).tsum_eq.symm
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma scalarsSeries_hasDerivAt {c : ℕ → ℝ} (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ m * C) {w : ℝ} (hw : |w| < 1) :
    HasDerivAt (fun x => ∑' k : ℕ, c k * x ^ k)
      (∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k) w := by
  let r : ℝ := (|w| + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hw_mem : w ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, 𝒰               ]
    dsimp [r]; linarith
  let u : ℕ → ℝ := fun k => ((k + 1 : ℝ) ^ (m + 1) * (2 ^ m * C / r)) * r ^ k
  have hu : Summable u := by
    have hbase : Summable fun k : ℕ => (k : ℝ) ^ (m + 1) * r ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one (m + 1)
        (by rw [𝒰               , abs_of_pos hr_pos]; exact hr_lt)
    have hshift : Summable fun k : ℕ => ((k + 1 : ℝ) ^ (m + 1)) * r ^ (k + 1) :=
      ((summable_nat_add_iff 1).mpr hbase).congr fun k => by push_cast; ring
    refine (hshift.mul_right (2 ^ m * C / r ^ 2)).congr fun k => ?_
    dsimp [u]
    rw [pow_succ]
    field_simp [hr_pos.ne']
    ring
  have hg : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r, HasDerivAt (fun x => c k * x ^ k)
      ((k : ℝ) * c k * y ^ (k - 1)) y := by
    intro k y _
    refine ((hasDerivAt_pow k y).const_mul (c k)).congr_deriv ?_
    ring
  have hbound : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
      ‖(k : ℝ) * c k * y ^ (k - 1)‖ ≤ u k := by
    intro k y hy
    have hy_lt : |y| < r := by
      rw [Metric.mem_ball, dist_zero_right, 𝒰               ] at hy
      exact hy
    cases k with
    | zero =>
      simp only [𝓃            , zero_mul, norm_zero]
      dsimp [u]; positivity
    | succ k =>
      simp only [𝓇                 , 𝒰               , abs_mul, abs_pow]
      have h1 : |((k + 1 : ℕ) : ℝ)| = (k + 1 : ℝ) := by
        rw [abs_of_nonneg (𝓒               _)]; push_cast; ring
      have h2 : |c (k + 1)| ≤ ((k + 1 : ℕ) + 1 : ℝ) ^ m * C := hc (k + 1)
      have h2' : |c (k + 1)| ≤ (k + 2 : ℝ) ^ m * C := by
        convert h2 using 2; push_cast; ring
      have h3 : (k + 2 : ℝ) ^ m ≤ (2 * (k + 1 : ℝ)) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      have h3' : (k + 2 : ℝ) ^ m ≤ 2 ^ m * (k + 1 : ℝ) ^ m := by
        rwa [mul_pow] at h3
      have hy_pow : |y| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg _) hy_lt.le k
      have hsub : u (k + 1) = ((k + 2 : ℝ) ^ (m + 1) * (2 ^ m * C / r)) * r ^ (k + 1) := by
        dsimp [u]; push_cast; ring
      have hle_k : (k + 1 : ℝ) * |c (k + 1)| * |y| ^ k ≤
          ((k + 2 : ℝ) ^ (m + 1) * (2 ^ m * C / r)) * r ^ (k + 1) := by
        have hstep1 : (k + 1 : ℝ) * |c (k + 1)| ≤ (k + 2 : ℝ) ^ (m + 1) * (2 ^ m * C) := by
          have h12 : (k + 1 : ℝ) ≤ k + 2 := by linarith
          have hc_le : |c (k + 1)| ≤ 2 ^ m * (k + 1 : ℝ) ^ m * C :=
            h2'.trans (mul_le_mul_of_nonneg_right h3' hC)
          have hpow_le : (k + 1 : ℝ) ^ m ≤ (k + 2 : ℝ) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith) m
          calc (k + 1 : ℝ) * |c (k + 1)|
              ≤ (k + 2 : ℝ) * (2 ^ m * (k + 1 : ℝ) ^ m * C) :=
                mul_le_mul h12 hc_le (abs_nonneg _) (by positivity)
            _ ≤ (k + 2 : ℝ) * (2 ^ m * (k + 2 : ℝ) ^ m * C) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hC) (by positivity)
            _ = (k + 2 : ℝ) ^ (m + 1) * (2 ^ m * C) := by rw [pow_succ']; ring
        have heq_r : ((k + 2 : ℝ) ^ (m + 1) * (2 ^ m * C / r)) * r ^ (k + 1) =
            ((k + 2 : ℝ) ^ (m + 1) * (2 ^ m * C)) * r ^ k := by
          rw [pow_succ]; field_simp [hr_pos.ne']; ring
        rw [heq_r]
        exact mul_le_mul hstep1 hy_pow (by positivity) (by positivity)
      rw [h1]
      exact hle_k.trans_eq hsub.symm
  have hsum_zero : Summable fun k : ℕ => c k * (0 : ℝ) ^ k := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    rw [𝓌                   ] at hk
    rw [zero_pow hk, mul_zero]
  have hder := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    hg hbound (Metric.mem_ball_self hr_pos) hsum_zero hw_mem
  have h_summ_der : Summable fun k : ℕ => (k : ℝ) * c k * w ^ (k - 1) :=
    hu.of_norm_bounded fun k => hbound k w hw_mem
  have hshift_eq : (∑' k : ℕ, (k : ℝ) * c k * w ^ (k - 1)) =
      ∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k := by
    rw [h_summ_der.tsum_eq_zero_add]
    simp only [𝓃            , zero_mul, zero_add, 𝓇                 , 𝓚           , 𝓓           ]
  rwa [hshift_eq] at hder

private lemma scalarsSeries_summable {c : ℕ → ℝ} (m : ℕ) (C : ℝ) (_hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ m * C) {w : ℝ} (hw : |w| < 1) :
    Summable fun k : ℕ => c k * w ^ k := by
  have hbase : Summable fun k : ℕ => (k : ℝ) ^ m * |w| ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one m (by simpa [𝒰               , abs_abs] using hw)
  have hshift : Summable fun k : ℕ => ((k + 1 : ℝ) ^ m * C) * |w| ^ k := by
    by_cases hw0 : w = 0
    · subst hw0
      refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      rw [𝓌                   ] at hk; simp [hk]
    · have h1 : Summable fun k : ℕ => (k + 1 : ℝ) ^ m * |w| ^ (k + 1) :=
        ((summable_nat_add_iff 1).mpr hbase).congr fun k => by push_cast; ring
      refine (h1.mul_right (C / |w|)).congr fun k => ?_
      rw [pow_succ]; field_simp [abs_ne_zero.mpr hw0]
  refine hshift.of_norm_bounded fun k => ?_
  rw [𝒰               , abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hc k) (by positivity)

private lemma poly_shift_sum {c : ℕ → ℝ} (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ m * C) {w : ℝ} (hw : |w| < 1) :
    (∑' k : ℕ, (k : ℝ) * c k * w ^ k) =
      w * ∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k ∧
    (∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * c k * w ^ k) =
      w ^ 2 * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)) * w ^ k ∧
    (∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * c k * w ^ k) =
      w ^ 3 * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * c (k + 3)) * w ^ k := by
  have hs1 : Summable fun k : ℕ => (k : ℝ) * c k * w ^ k := by
    refine scalarsSeries_summable (m + 1) C hC (fun k => ?_) hw
    rw [abs_mul, 𝓔           ]
    calc (k : ℝ) * |c k| ≤ (k + 1 : ℝ) * ((k + 1 : ℝ) ^ m * C) :=
          mul_le_mul (by linarith) (hc k) (abs_nonneg _) (by positivity)
      _ = (k + 1 : ℝ) ^ (m + 1) * C := by rw [pow_succ']; ring
  have hs2 : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * c k * w ^ k := by
    refine scalarsSeries_summable (m + 2) C hC (fun k => ?_) hw
    rw [abs_mul, abs_mul, 𝓔           ]
    have hkm1 : |(k : ℝ) - 1| ≤ k + 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc (k : ℝ) * |(k : ℝ) - 1| * |c k|
        ≤ (k + 1 : ℝ) * (k + 1 : ℝ) * ((k + 1 : ℝ) ^ m * C) :=
          mul_le_mul (mul_le_mul (by linarith) hkm1 (abs_nonneg _) (by positivity))
            (hc k) (abs_nonneg _) (by positivity)
      _ = (k + 1 : ℝ) ^ (m + 2) * C := by rw [pow_add, pow_two]; ring
  have hs3 : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * c k * w ^ k := by
    refine scalarsSeries_summable (m + 3) (2 * C) (by positivity) (fun k => ?_) hw
    rw [abs_mul, abs_mul, abs_mul, 𝓔           ]
    have hkm1 : |(k : ℝ) - 1| ≤ k + 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hkm2 : |(k : ℝ) - 2| ≤ k + 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hkm2' : |(k : ℝ) - 2| ≤ 2 * (k + 1 : ℝ) := hkm2.trans (by linarith)
    calc (k : ℝ) * |(k : ℝ) - 1| * |(k : ℝ) - 2| * |c k|
        ≤ (k + 1 : ℝ) * (k + 1 : ℝ) * (2 * (k + 1 : ℝ)) * ((k + 1 : ℝ) ^ m * C) :=
          mul_le_mul (mul_le_mul (mul_le_mul (by linarith) hkm1 (abs_nonneg _) (by positivity))
            hkm2' (abs_nonneg _) (by positivity)) (hc k) (abs_nonneg _) (by positivity)
      _ = (k + 1 : ℝ) ^ (m + 3) * (2 * C) := by rw [pow_add, pow_three]; ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hs1.tsum_eq_zero_add
    have hs1' : Summable fun k : ℕ => ((k + 1 : ℝ) * c (k + 1)) * w ^ k := by
      have hsub : Summable fun k : ℕ => ((k + 1 : ℝ) * c (k + 1)) * w ^ (k + 1) :=
        ((summable_nat_add_iff 1).mpr hs1).congr fun k => by push_cast; ring
      by_cases hw0 : w = 0
      · subst hw0
        refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
        rw [𝓌                   ] at hk; simp [hk]
      · refine (hsub.mul_right (1 / w)).congr fun k => ?_
        rw [pow_succ]; field_simp [hw0]
    rw [h1]
    simp only [𝓃            , zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast; rw [pow_succ]; ring
  · have h1 := hs2.tsum_eq_zero_add
    have hs2_1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * c (k + 1) * w ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr hs2
    have h2 := hs2_1.tsum_eq_zero_add
    rw [h1, h2]
    simp only [𝓃            , zero_mul, sub_self, mul_zero, zero_add, 𝓚           , 𝓓           ,
      add_sub_cancel_right]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast; rw [pow_add, pow_two]; ring
  · have h1 := hs3.tsum_eq_zero_add
    have hs3_1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) *
        (((k + 1 : ℕ) : ℝ) - 2) * c (k + 1) * w ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr hs3
    have h2 := hs3_1.tsum_eq_zero_add
    have hs3_2 : Summable fun k : ℕ => ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (((k + 2 : ℕ) : ℝ) - 2) * c (k + 2) * w ^ (k + 2) :=
      ((summable_nat_add_iff 1).mpr hs3_1).congr fun k => by
        rw [show k + 1 + 1 = k + 2 by omega]
    have h3 := hs3_2.tsum_eq_zero_add
    rw [h1, h2, h3]
    simp only [𝓃            , zero_mul, sub_self, mul_zero, zero_add, 𝓚           , 𝓓           ,
      add_sub_cancel_right]
    norm_num
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast; rw [pow_add, pow_three]; ring

private lemma c_f_poly_bound (i : ℕ) : |c_f i| ≤ (i + 1 : ℝ) ^ 0 * 1 := by
  rw [abs_of_nonneg (c_f_nonneg i), pow_zero, one_mul]; exact c_f_le_one i

private lemma c_g_poly_bound (j : ℕ) : |c_g j| ≤ (j + 1 : ℝ) ^ 0 * 1 := by
  rw [abs_of_nonneg (c_g_nonneg j), pow_zero, one_mul]; exact c_g_le_one j

private noncomputable def S_g_series := FormalMultilinearSeries.ofScalars ℝ c_g
private noncomputable def S_g : ℝ → ℝ := S_g_series.sum
private noncomputable def S_f_series := FormalMultilinearSeries.ofScalars ℝ c_f
private noncomputable def S_f : ℝ → ℝ := S_f_series.sum

private lemma S_g_analytic : AnalyticOnNhd ℝ S_g (Metric.ball 0 1) :=
  scalarsSeries_analytic 0 1 zero_le_one c_g_poly_bound

private lemma S_f_analytic : AnalyticOnNhd ℝ S_f (Metric.ball 0 1) :=
  scalarsSeries_analytic 0 1 zero_le_one c_f_poly_bound

private lemma S_g_eq {w : ℝ} (hw : |w| < 1) : S_g w = ∑' j : ℕ, c_g j * w ^ j :=
  scalarsSeries_sum_eq 0 1 zero_le_one c_g_poly_bound hw

private lemma S_f_eq {w : ℝ} (hw : |w| < 1) : S_f w = ∑' i : ℕ, c_f i * w ^ i :=
  scalarsSeries_sum_eq 0 1 zero_le_one c_f_poly_bound hw

private lemma scalarsSeries_three_derivs {c : ℕ → ℝ} (hc_le : ∀ k : ℕ, |c k| ≤ 1)
    {S : ℝ → ℝ} (hS : ∀ w : ℝ, |w| < 1 → S w = ∑' k : ℕ, c k * w ^ k) {w : ℝ} (hw : |w| < 1) :
    deriv S w = ∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k ∧
    deriv (deriv S) w = ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)) * w ^ k ∧
    deriv (deriv (deriv S)) w =
      ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * c (k + 3)) * w ^ k := by
  have hc0 : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ 0 * 1 := fun k => by simpa using hc_le k
  let c1 : ℕ → ℝ := fun k => (k + 1 : ℝ) * c (k + 1)
  have hc1 : ∀ k : ℕ, |c1 k| ≤ (k + 1 : ℝ) ^ 1 * 1 := fun k => by
    dsimp [c1]; rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith [hc_le (k + 1)]
  let c2 : ℕ → ℝ := fun k => (k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)
  have hc2 : ∀ k : ℕ, |c2 k| ≤ (k + 1 : ℝ) ^ 2 * 2 := fun k => by
    dsimp [c2]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hk12 : (k + 1 : ℝ) * (k + 2 : ℝ) ≤ 2 * (k + 1 : ℝ) ^ 2 := by nlinarith
    have h0 : 0 ≤ (k + 1 : ℝ) * (k + 2 : ℝ) := by positivity
    calc (k + 1 : ℝ) * (k + 2 : ℝ) * |c (k + 2)|
        ≤ (k + 1 : ℝ) * (k + 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (hc_le (k + 2)) h0
      _ ≤ (k + 1 : ℝ) ^ 2 * 2 := by linarith
  have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 w :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hd1_on : ∀ t : ℝ, |t| < 1 →
      deriv S t = ∑' k : ℕ, c1 k * t ^ k := by
    intro t ht
    have hmt : Metric.ball (0 : ℝ) 1 ∈ 𝓝 t :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using ht)
    have hev : S =ᶠ[𝓝 t] fun x => ∑' k : ℕ, c k * x ^ k := by
      filter_upwards [hmt] with x hx
      exact hS x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    exact ((scalarsSeries_hasDerivAt 0 1 zero_le_one hc0 ht).congr_of_eventuallyEq hev).deriv
  have hd2_on : ∀ t : ℝ, |t| < 1 →
      deriv (deriv S) t = ∑' k : ℕ, c2 k * t ^ k := by
    intro t ht
    have hmt : Metric.ball (0 : ℝ) 1 ∈ 𝓝 t :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using ht)
    have hev : deriv S =ᶠ[𝓝 t] fun x => ∑' k : ℕ, c1 k * x ^ k := by
      filter_upwards [hmt] with x hx
      exact hd1_on x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    have hder := (scalarsSeries_hasDerivAt 1 1 zero_le_one hc1 ht).congr_of_eventuallyEq hev
    rw [hder.deriv]
    refine tsum_congr fun k => ?_
    dsimp [c1, c2]; push_cast; ring
  have hev2 : deriv (deriv S) =ᶠ[𝓝 w] fun x => ∑' k : ℕ, c2 k * x ^ k := by
    filter_upwards [hmem] with x hx
    exact hd2_on x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hd3 := ((scalarsSeries_hasDerivAt 2 2 (by norm_num) hc2 hw).congr_of_eventuallyEq hev2).deriv
  refine ⟨hd1_on w hw, hd2_on w hw, ?_⟩
  rw [hd3]
  refine tsum_congr fun k => ?_
  dsimp [c2]; push_cast; ring

private lemma hypergeom_ODE {c : ℕ → ℝ} (hc_le : ∀ k : ℕ, |c k| ≤ 1)
    {S : ℝ → ℝ} (hS : ∀ w : ℝ, |w| < 1 → S w = ∑' k : ℕ, c k * w ^ k)
    (p q r : ℝ) (hrec : ∀ k : ℕ, ((k + 1 : ℝ) ^ 3) * c (k + 1) =
      ((k : ℝ) ^ 3 + p * (k : ℝ) ^ 2 + q * k + r) * c k)
    {w : ℝ} (hw : |w| < 1) :
    w ^ 3 * (1 - w) * deriv (deriv (deriv S)) w +
      w ^ 2 * (3 - (3 + p) * w) * deriv (deriv S) w +
      w * (1 - (1 + p + q) * w) * deriv S w - r * w * S w = 0 := by
  have hd := scalarsSeries_three_derivs hc_le hS hw
  have hc0 : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ 0 * 1 := fun k => by simpa using hc_le k
  have hp := poly_shift_sum 0 1 zero_le_one hc0 hw
  rw [hd.1, hd.2.1, hd.2.2, hS w hw]
  have hsum0 : Summable fun k : ℕ => c k * w ^ k :=
    scalarsSeries_summable 0 1 zero_le_one hc0 hw
  have hsum1 : Summable fun k : ℕ => (k : ℝ) * c k * w ^ k :=
    scalarsSeries_summable 1 1 zero_le_one (fun k => by
      rw [abs_mul, 𝓔           ]
      calc (k : ℝ) * |c k| ≤ (k + 1 : ℝ) * 1 := mul_le_mul (by linarith) (hc_le k) (abs_nonneg _) (by positivity)
        _ = (k + 1 : ℝ) ^ 1 * 1 := by ring) hw
  have hsum2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * c k * w ^ k :=
    scalarsSeries_summable 2 1 zero_le_one (fun k => by
      rw [abs_mul, abs_pow, 𝓔           ]
      calc (k : ℝ) ^ 2 * |c k| ≤ (k + 1 : ℝ) ^ 2 * 1 := by
            have := hc_le k; nlinarith [𝓒               (α := ℝ) k]) hw
  have hsum3 : Summable fun k : ℕ => (k : ℝ) ^ 3 * c k * w ^ k :=
    scalarsSeries_summable 3 1 zero_le_one (fun k => by
      rw [abs_mul, abs_pow, 𝓔           ]
      have hk : (k : ℝ) ^ 3 ≤ (k + 1 : ℝ) ^ 3 := by gcongr; linarith
      nlinarith [hc_le k, pow_nonneg (𝓒               (α := ℝ) k) 3]) hw
  set T0 := ∑' k : ℕ, c k * w ^ k
  set T1 := ∑' k : ℕ, (k : ℝ) * c k * w ^ k
  set T2 := ∑' k : ℕ, (k : ℝ) ^ 2 * c k * w ^ k
  set T3 := ∑' k : ℕ, (k : ℝ) ^ 3 * c k * w ^ k
  have hS1 : w * ∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k = T1 := hp.1.symm
  have hS2 : w ^ 2 * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)) * w ^ k = T2 - T1 := by
    rw [← hp.2.1]
    exact ((hsum2.hasSum.sub hsum1.hasSum).congr_fun fun k => by ring).tsum_eq
  have hS3 : w ^ 3 * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * c (k + 3)) * w ^ k =
      T3 - 3 * T2 + 2 * T1 := by
    rw [← hp.2.2]
    exact (((hsum3.hasSum.sub (hsum2.hasSum.mul_left 3)).add (hsum1.hasSum.mul_left 2)).congr_fun
      fun k => by ring).tsum_eq
  have halg : w ^ 3 * (1 - w) * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * c (k + 3)) * w ^ k +
      w ^ 2 * (3 - (3 + p) * w) * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)) * w ^ k +
      w * (1 - (1 + p + q) * w) * ∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k - r * w * T0 =
      T3 - w * (T3 + p * T2 + q * T1 + r * T0) := by
    calc w ^ 3 * (1 - w) * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * c (k + 3)) * w ^ k +
          w ^ 2 * (3 - (3 + p) * w) * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)) * w ^ k +
          w * (1 - (1 + p + q) * w) * ∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k - r * w * T0
        = (1 - w) * (w ^ 3 * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * c (k + 3)) * w ^ k) +
          (3 - (3 + p) * w) * (w ^ 2 * ∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)) * w ^ k) +
          (1 - (1 + p + q) * w) * (w * ∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k) - r * w * T0 := by
          ring
      _ = (1 - w) * (T3 - 3 * T2 + 2 * T1) + (3 - (3 + p) * w) * (T2 - T1) +
            (1 - (1 + p + q) * w) * T1 - r * w * T0 := by rw [hS3, hS2, hS1]
      _ = T3 - w * (T3 + p * T2 + q * T1 + r * T0) := by ring
  rw [halg]
  have hT3_eq : T3 = w * (T3 + p * T2 + q * T1 + r * T0) := by
    have h1 : T3 = ∑' k : ℕ, ((k + 1 : ℝ) ^ 3 * c (k + 1)) * w ^ (k + 1) := by
      dsimp [T3]
      rw [hsum3.tsum_eq_zero_add]
      simp only [𝓃            , ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_add]
      refine tsum_congr fun k => by push_cast; ring
    have h2 : (∑' k : ℕ, ((k + 1 : ℝ) ^ 3 * c (k + 1)) * w ^ (k + 1)) =
        w * (T3 + p * T2 + q * T1 + r * T0) := by
      have hrhs := ((hsum3.hasSum.add (hsum2.hasSum.mul_left p) |>.add (hsum1.hasSum.mul_left q) |>.add
        (hsum0.hasSum.mul_left r)).mul_left w)
      have hmatch : ∀ k : ℕ, ((k + 1 : ℝ) ^ 3 * c (k + 1)) * w ^ (k + 1) =
          w * ((k : ℝ) ^ 3 * c k * w ^ k + p * ((k : ℝ) ^ 2 * c k * w ^ k) +
            q * ((k : ℝ) * c k * w ^ k) + r * (c k * w ^ k)) := by
        intro k
        rw [hrec k, pow_succ]
        ring
      simp_rw [hmatch]
      exact hrhs.tsum_eq
    exact h1.trans h2
  linarith

private lemma S_g_hypergeom_ODE {w : ℝ} (hw : |w| < 1) :
    w ^ 3 * (1 - w) * deriv (deriv (deriv S_g)) w +
      w ^ 2 * (3 - 9 / 2 * w) * deriv (deriv S_g) w +
      w * (1 - 13 / 4 * w) * deriv S_g w - (1 / 8 : ℝ) * w * S_g w = 0 := by
  have h := hypergeom_ODE (fun j => by rw [abs_of_nonneg (c_g_nonneg j)]; exact c_g_le_one j)
    (fun t ht => S_g_eq ht) (3 / 2) (3 / 4) (1 / 8)
    (fun j => by rw [c_g_succ_rel j]; ring) hw
  norm_num at h ⊢
  exact h

private lemma S_f_hypergeom_ODE {w : ℝ} (hw : |w| < 1) :
    w ^ 3 * (1 - w) * deriv (deriv (deriv S_f)) w +
      w ^ 2 * (3 - 9 / 2 * w) * deriv (deriv S_f) w +
      w * (1 - 51 / 16 * w) * deriv S_f w - (3 / 32 : ℝ) * w * S_f w = 0 := by
  have h := hypergeom_ODE (fun i => by rw [abs_of_nonneg (c_f_nonneg i)]; exact c_f_le_one i)
    (fun t ht => S_f_eq ht) (3 / 2) (11 / 16) (3 / 32)
    (fun i => by rw [c_f_succ_rel i]; ring) hw
  norm_num at h ⊢
  exact h

private noncomputable def B3_fn (z : ℝ) : ℝ :=
  8 * z ^ 2 - 28 * z ^ 3 + 38 * z ^ 4 - 25 * z ^ 5 + 8 * z ^ 6 - z ^ 7

private noncomputable def B2_fn (z : ℝ) : ℝ :=
  24 * z - 108 * z ^ 2 + 174 * z ^ 3 - 129 * z ^ 4 + 45 * z ^ 5 - 6 * z ^ 6

private noncomputable def B1_fn (z : ℝ) : ℝ :=
  8 - 64 * z + 132 * z ^ 2 - 111 * z ^ 3 + 42 * z ^ 4 - 6 * z ^ 5

private noncomputable def B0_fn (z : ℝ) : ℝ := -2 + 3 * z

private noncomputable def ODE_res (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  B3_fn z * iteratedDeriv 3 h z + B2_fn z * iteratedDeriv 2 h z +
    B1_fn z * iteratedDeriv 1 h z + B0_fn z * h z

private lemma D_op_xp_eq {z : ℝ} (hz2 : z ≠ 2) :
    D_op xp z = z * (1 - z) * (2 * (2 - 3 * z) / (2 - z) ^ 3) := by
  have hnum : HasDerivAt (fun t : ℝ => 2 * t * (1 - t)) (2 * (1 - 2 * z)) z := by
    refine (((hasDerivAt_id z).const_mul 2).mul ((hasDerivAt_id z).const_sub 1)).congr_deriv
      (by dsimp; ring)
  have hden : HasDerivAt (fun t : ℝ => (2 - t) ^ 2) (-2 * (2 - z)) z := by
    refine (((hasDerivAt_id z).const_sub 2).pow 2).congr_deriv (by dsimp; ring)
  have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr hz2.symm
  have hd : HasDerivAt xp _ z := hnum.div hden (pow_ne_zero 2 h2z)
  dsimp [D_op]
  rw [hd.deriv]
  field_simp [h2z]
  ring

private lemma ODE_res_of_L_op {h : ℝ → ℝ} {z : ℝ} (hh : AnalyticAt ℝ h z)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2) (hL : L_op h z = 0) :
    ODE_res h z = 0 := by
  have hh1 : DifferentiableAt ℝ h z := hh.differentiableAt
  have hh2 : DifferentiableAt ℝ (deriv h) z := hh.deriv.differentiableAt
  have hh3 : DifferentiableAt ℝ (deriv (deriv h)) z := hh.deriv.deriv.differentiableAt
  have hD1 : ∀ᶠ t in 𝓝 z, D_op h t = t * (1 - t) * deriv h t :=
    𝒷                           fun _ => rfl
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := fun t =>
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv (by dsimp; ring)
  have hD2_der : HasDerivAt (D_op h)
      ((1 - 2 * z) * deriv h z + z * (1 - z) * deriv (deriv h) z) z :=
    ((hp z).mul hh2.hasDerivAt).congr_of_eventuallyEq hD1
  have hD2_ev : D_op (D_op h) =ᶠ[𝓝 z] fun t =>
      t * (1 - t) * ((1 - 2 * t) * deriv h t + t * (1 - t) * deriv (deriv h) t) := by
    have h_ana : ∃ U ∈ 𝓝 z, ∀ t ∈ U, AnalyticAt ℝ h t := by
      rcases hh.exists_ball_analyticOnNhd with ⟨r, hr, hU⟩
      exact ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, fun t ht => hU t ht⟩
    rcases h_ana with ⟨U, hU, ht_ana⟩
    filter_upwards [hU] with t ht
    have ht2 : DifferentiableAt ℝ (deriv h) t := (ht_ana t ht).deriv.differentiableAt
    have hd_t : HasDerivAt (D_op h)
        ((1 - 2 * t) * deriv h t + t * (1 - t) * deriv (deriv h) t) t :=
      ((hp t).mul ht2.hasDerivAt).congr_of_eventuallyEq (𝒷                           fun _ => rfl)
    dsimp [D_op]
    rw [hd_t.deriv]
  have hq : HasDerivAt (fun t : ℝ => t * (1 - t) * ((1 - 2 * t) * deriv h t +
      t * (1 - t) * deriv (deriv h) t))
      ((1 - 2 * z) * ((1 - 2 * z) * deriv h z + z * (1 - z) * deriv (deriv h) z) +
        z * (1 - z) * (-2 * deriv h z + (1 - 2 * z) * deriv (deriv h) z +
          (1 - 2 * z) * deriv (deriv h) z + z * (1 - z) * deriv (deriv (deriv h)) z)) z := by
    have h1m2 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) z :=
      (((hasDerivAt_id z).const_mul 2).const_sub 1).congr_deriv (by ring)
    have ha := (h1m2.mul hh2.hasDerivAt).add ((hp z).mul hh3.hasDerivAt)
    have htot := (hp z).mul ha
    refine htot.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have hD3_der := hq.congr_of_eventuallyEq hD2_ev
  have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr hz2.symm
  have hrel : (2 - z) ^ 3 * L_op h z = z * (1 - z) * ODE_res h z := by
    dsimp [L_op]
    rw [D_op_xp_eq hz2]
    rw [show D_op (D_op (D_op h)) z = z * (1 - z) * deriv (D_op (D_op h)) z from rfl, hD3_der.deriv]
    rw [show D_op h z = z * (1 - z) * deriv h z from rfl]
    dsimp [xp, ODE_res, B3_fn, B2_fn, B1_fn, B0_fn]
    rw [iteratedDeriv_one, show iteratedDeriv 2 h z = deriv (deriv h) z by
      rw [iteratedDeriv_succ, iteratedDeriv_one],
      show iteratedDeriv 3 h z = deriv (deriv (deriv h)) z by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]]
    field_simp [h2z]
    ring
  rw [hL, mul_zero] at hrel
  have hnz : z * (1 - z) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hz1.symm)
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero hnz hrel.symm

private lemma b_fn_bounds {z : ℝ} (hz0 : -1 / 5 < z) (hz1 : z < 3 / 5) :
    |b_fn z| < 1 := by
  dsimp [b_fn]
  have h2z : 0 < (2 - z) ^ 2 := by nlinarith
  rw [abs_div, abs_of_pos h2z, div_lt_one h2z]
  by_cases hz_nn : 0 ≤ z
  · have hpos : 0 ≤ 8 * z * (1 - z) := by nlinarith
    rw [abs_of_nonneg hpos]
    have hsq : 0 < (3 * z - 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
    nlinarith
  · have hz_neg : z < 0 := lt_of_not_ge hz_nn
    have hneg : 8 * z * (1 - z) < 0 := by nlinarith
    rw [abs_of_neg hneg]
    nlinarith

private lemma a_fn_bounds {z : ℝ} (hz0 : 1 / 3 < z) (hz1 : z < 11 / 10) :
    |a_fn z| < 1 := by
  dsimp [a_fn]
  have hnn : 0 ≤ 4 * z * (2 - z) * (1 - z) ^ 2 := by
    have hsq : 0 ≤ (1 - z) ^ 2 := sq_nonneg _
    have h4z : 0 ≤ 4 * z * (2 - z) := by nlinarith
    exact mul_nonneg h4z hsq
  rw [abs_of_nonneg hnn]
  have hid : 1 - 4 * z * (2 - z) * (1 - z) ^ 2 = (1 - 2 * (1 - z) ^ 2) ^ 2 := by ring
  have h1mz_sq : (1 - z) ^ 2 ≤ 4 / 9 := by nlinarith
  have hpos : 0 < 1 - 2 * (1 - z) ^ 2 := by nlinarith
  nlinarith [sq_pos_of_pos hpos, hid]

private lemma G_sum_eq_S_g {z : ℝ} (hz0 : -1 / 5 < z) (hz1 : z < 3 / 5) :
    G_sum z = S_g (b_fn z) := by
  rw [G_sum, S_g_eq (b_fn_bounds hz0 hz1)]
  rfl

private lemma F_sum_eq_S_f {z : ℝ} (hz0 : 1 / 3 < z) (hz1 : z < 11 / 10) :
    F_sum z = (1 - z / 2) * S_f (a_fn z) := by
  rw [F_sum, S_f_eq (a_fn_bounds hz0 hz1), ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  dsimp [f_term]
  ring

private lemma b_fn_analytic : AnalyticOnNhd ℝ b_fn (Set.Ioo (-1 / 5) (3 / 5)) := by
  intro z hz
  have h2z : (2 - z) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hz.2])
  exact (((analyticAt_const.mul analyticAt_id).mul
    (analyticAt_const.sub analyticAt_id)).div
    ((analyticAt_const.sub analyticAt_id).pow 2) h2z)

private lemma a_fn_analytic : AnalyticOnNhd ℝ a_fn (Set.Ioo (1 / 3) (11 / 10)) := by
  intro z _
  exact ((analyticAt_const.mul analyticAt_id).mul
    (analyticAt_const.sub analyticAt_id)).mul
    ((analyticAt_const.sub analyticAt_id).pow 2)

private lemma G_sum_analytic : AnalyticOnNhd ℝ G_sum (Set.Ioo (-1 / 5) (3 / 5)) := by
  have heq : (Set.Ioo (-1 / 5 : ℝ) (3 / 5)).EqOn G_sum (fun z => S_g (b_fn z)) :=
    fun z hz => G_sum_eq_S_g hz.1 hz.2
  rw [analyticOnNhd_congr isOpen_Ioo heq]
  exact S_g_analytic.comp b_fn_analytic fun z hz => by
    rw [Metric.mem_ball, dist_zero_right, 𝒰               ]
    exact b_fn_bounds hz.1 hz.2

private lemma F_sum_analytic : AnalyticOnNhd ℝ F_sum (Set.Ioo (1 / 3) (11 / 10)) := by
  have heq : (Set.Ioo (1 / 3 : ℝ) (11 / 10)).EqOn F_sum (fun z => (1 - z / 2) * S_f (a_fn z)) :=
    fun z hz => F_sum_eq_S_f hz.1 hz.2
  rw [analyticOnNhd_congr isOpen_Ioo heq]
  have hlin : AnalyticOnNhd ℝ (fun z : ℝ => 1 - z / 2) (Set.Ioo (1 / 3) (11 / 10)) :=
    fun _ _ => analyticAt_const.sub (analyticAt_id.div analyticAt_const (by norm_num))
  exact hlin.mul (S_f_analytic.comp a_fn_analytic fun z hz => by
    rw [Metric.mem_ball, dist_zero_right, 𝒰               ]
    exact a_fn_bounds hz.1 hz.2)

private lemma x_map_analytic {U : Set ℝ} (h2 : ∀ z ∈ U, z ≠ 2) : AnalyticOnNhd ℝ x_map U := by
  intro z hz
  exact analyticAt_id.div (analyticAt_const.sub analyticAt_id)
    (sub_ne_zero.mpr (h2 z hz).symm)

private lemma F_K_x_map_sq_analytic :
    AnalyticOnNhd ℝ (fun z => F_K (x_map z) ^ 2) (Set.Ioo (-1 / 5) (3 / 5)) := by
  have hx : ∀ z ∈ Set.Ioo (-1 / 5 : ℝ) (3 / 5), x_map z ∈ Metric.ball (0 : ℝ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, 𝒰               ]
    dsimp [x_map]
    rw [abs_div, abs_of_pos (by linarith [hz.2] : 0 < 2 - z), div_lt_one (by linarith [hz.2]), abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  exact (F_K_analyticOn.comp (x_map_analytic fun z hz => by linarith [hz.2]) hx).pow 2

private lemma F_K_one_sub_x_map_sq_analytic :
    AnalyticOnNhd ℝ (fun z => F_K (1 - x_map z) ^ 2 / 2) (Set.Ioo (1 / 3) (11 / 10)) := by
  have hx : ∀ z ∈ Set.Ioo (1 / 3 : ℝ) (11 / 10), 1 - x_map z ∈ Metric.ball (0 : ℝ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, 𝒰               ]
    dsimp [x_map]
    have h2z : 0 < 2 - z := by linarith [hz.2]
    have h1m : 1 - z / (2 - z) = 2 * (1 - z) / (2 - z) := by field_simp [h2z.ne']; ring
    rw [h1m, abs_div, abs_of_pos h2z, div_lt_one h2z, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have h1m_ana : AnalyticOnNhd ℝ (fun z => 1 - x_map z) (Set.Ioo (1 / 3) (11 / 10)) :=
    fun z hz => analyticAt_const.sub (x_map_analytic (fun t ht => by linarith [ht.2]) z hz)
  intro z hz
  exact ((F_K_analyticOn.comp h1m_ana hx z hz).pow 2).div analyticAt_const (by norm_num)

private lemma comp_three_derivs {S u : ℝ → ℝ} {z : ℝ}
    (hS : AnalyticAt ℝ S (u z)) (hu : AnalyticAt ℝ u z) :
    deriv (fun t => S (u t)) z = deriv u z * deriv S (u z) ∧
    deriv (deriv (fun t => S (u t))) z =
      deriv (deriv u) z * deriv S (u z) + deriv u z ^ 2 * deriv (deriv S) (u z) ∧
    deriv (deriv (deriv (fun t => S (u t)))) z =
      deriv (deriv (deriv u)) z * deriv S (u z) +
        3 * deriv u z * deriv (deriv u) z * deriv (deriv S) (u z) +
        deriv u z ^ 3 * deriv (deriv (deriv S)) (u z) := by
  rcases hS.exists_ball_analyticOnNhd with ⟨rS, hrS, hUS⟩
  rcases hu.exists_ball_analyticOnNhd with ⟨ru, hru, hUu⟩
  have hcont : ContinuousAt u z := hu.continuousAt
  have hmem : ∀ᶠ t in 𝓝 z, t ∈ Metric.ball z ru ∧ u t ∈ Metric.ball (u z) rS :=
    𝓥                     (Metric.ball_mem_nhds z hru)
      (hcont.preimage_mem_nhds (Metric.ball_mem_nhds (u z) hrS))
  have hd1_ev : deriv (fun t => S (u t)) =ᶠ[𝓝 z] fun t => deriv u t * deriv S (u t) := by
    filter_upwards [hmem] with t ht
    have hSt := (hUS (u t) ht.2).differentiableAt.hasDerivAt
    have hut := (hUu t ht.1).differentiableAt.hasDerivAt
    exact (hSt.comp t hut).deriv.trans (mul_comm _ _)
  have hd2_pt : HasDerivAt (fun t => deriv u t * deriv S (u t))
      (deriv (deriv u) z * deriv S (u z) + deriv u z ^ 2 * deriv (deriv S) (u z)) z := by
    have h1 := hu.deriv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun t => deriv S (u t)) (deriv (deriv S) (u z) * deriv u z) z :=
      hS.deriv.differentiableAt.hasDerivAt.comp z hu.differentiableAt.hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hd2_ev : deriv (deriv (fun t => S (u t))) =ᶠ[𝓝 z]
      fun t => deriv (deriv u) t * deriv S (u t) + deriv u t ^ 2 * deriv (deriv S) (u t) := by
    filter_upwards [hmem] with t ht
    have hSt := (hUS (u t) ht.2)
    have hut := (hUu t ht.1)
    have h1t := hut.deriv.differentiableAt.hasDerivAt
    have h2t : HasDerivAt (fun s => deriv S (u s)) (deriv (deriv S) (u t) * deriv u t) t :=
      hSt.deriv.differentiableAt.hasDerivAt.comp t hut.differentiableAt.hasDerivAt
    have hev_t : deriv (fun s => S (u s)) =ᶠ[𝓝 t] fun s => deriv u s * deriv S (u s) := by
      have hmt : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball z ru ∧ u s ∈ Metric.ball (u z) rS :=
        𝓥                     (Metric.isOpen_ball.mem_nhds ht.1)
          (hut.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ht.2))
      filter_upwards [hmt] with s hs
      exact ((hUS (u s) hs.2).differentiableAt.hasDerivAt.comp s
        (hUu s hs.1).differentiableAt.hasDerivAt).deriv.trans (mul_comm _ _)
    rw [((h1t.mul h2t).congr_of_eventuallyEq hev_t).deriv]
    ring
  have hd3_pt : HasDerivAt (fun t => deriv (deriv u) t * deriv S (u t) +
      deriv u t ^ 2 * deriv (deriv S) (u t))
      (deriv (deriv (deriv u)) z * deriv S (u z) +
        3 * deriv u z * deriv (deriv u) z * deriv (deriv S) (u z) +
        deriv u z ^ 3 * deriv (deriv (deriv S)) (u z)) z := by
    have hu1 := hu.deriv.differentiableAt.hasDerivAt
    have hu2 := hu.deriv.deriv.differentiableAt.hasDerivAt
    have hS1 : HasDerivAt (fun t => deriv S (u t)) (deriv (deriv S) (u z) * deriv u z) z :=
      hS.deriv.differentiableAt.hasDerivAt.comp z hu.differentiableAt.hasDerivAt
    have hS2 : HasDerivAt (fun t => deriv (deriv S) (u t))
        (deriv (deriv (deriv S)) (u z) * deriv u z) z :=
      hS.deriv.deriv.differentiableAt.hasDerivAt.comp z hu.differentiableAt.hasDerivAt
    have ha := hu2.mul hS1
    have hb := (hu1.pow 2).mul hS2
    refine (ha.add hb).congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact hd1_ev.self_of_nhds
  · exact (hd2_pt.congr_of_eventuallyEq hd1_ev).deriv
  · exact (hd3_pt.congr_of_eventuallyEq hd2_ev).deriv

private lemma ODE_res_G_sum_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 5) :
    ODE_res G_sum z = 0 := by
  have hev : G_sum =ᶠ[𝓝 z] fun t => S_g (b_fn t) := by
    have hmem : Set.Ioo (-1 / 5 : ℝ) (3 / 5) ∈ 𝓝 z := Ioo_mem_nhds (by linarith) hz1
    filter_upwards [hmem] with t ht
    exact G_sum_eq_S_g ht.1 ht.2
  have hiter : G_sum z = S_g (b_fn z) ∧
      iteratedDeriv 1 G_sum z = deriv (fun t => S_g (b_fn t)) z ∧
      iteratedDeriv 2 G_sum z = deriv (deriv (fun t => S_g (b_fn t))) z ∧
      iteratedDeriv 3 G_sum z = deriv (deriv (deriv (fun t => S_g (b_fn t)))) z := by
    refine ⟨hev.self_of_nhds, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_one]; exact hev.deriv_eq
    · have h2 := hev.iteratedDeriv_eq 2
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2 ⊢
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2
    · have h3 := hev.iteratedDeriv_eq 3
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h3 ⊢
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h3
      exact h3
  have hb_ana := b_fn_analytic z ⟨by linarith, hz1⟩
  have hSg_ana := S_g_analytic (b_fn z) (by
    rw [Metric.mem_ball, dist_zero_right, 𝒰               ]; exact b_fn_bounds (by linarith) hz1)
  have hcomp := comp_three_derivs hSg_ana hb_ana
  have h2z : 2 - z ≠ 0 := by linarith
  have hb_d1 : HasDerivAt b_fn (8 * (2 - 3 * z) / (2 - z) ^ 3) z := by
    have hn : HasDerivAt (fun t : ℝ => 8 * t * (1 - t)) (8 * (1 - 2 * z)) z :=
      (((hasDerivAt_id z).const_mul 8).mul ((hasDerivAt_id z).const_sub 1)).congr_deriv
        (by dsimp; ring)
    have hd : HasDerivAt (fun t : ℝ => (2 - t) ^ 2) (-2 * (2 - z)) z :=
      (((hasDerivAt_id z).const_sub 2).pow 2).congr_deriv (by dsimp; ring)
    refine (hn.div hd (pow_ne_zero 2 h2z)).congr_deriv ?_
    field_simp [h2z]; ring
  have hb_d1_ev : deriv b_fn =ᶠ[𝓝 z] fun t : ℝ => 8 * (2 - 3 * t) / (2 - t) ^ 3 := by
    have hmem : Set.Iio (2 : ℝ) ∈ 𝓝 z := Iio_mem_nhds (by linarith)
    filter_upwards [hmem] with t ht
    have h2t : 2 - t ≠ 0 := by linarith [𝒳.mp           ht]
    have hn : HasDerivAt (fun s : ℝ => 8 * s * (1 - s)) (8 * (1 - 2 * t)) t :=
      (((hasDerivAt_id t).const_mul 8).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv
        (by dsimp; ring)
    have hd : HasDerivAt (fun s : ℝ => (2 - s) ^ 2) (-2 * (2 - t)) t :=
      (((hasDerivAt_id t).const_sub 2).pow 2).congr_deriv (by dsimp; ring)
    have hdiv := hn.div hd (pow_ne_zero 2 h2t)
    change HasDerivAt b_fn _ t at hdiv
    rw [hdiv.deriv]
    field_simp [h2t]; ring
  have hb_d2 : HasDerivAt (deriv b_fn) (-48 * z / (2 - z) ^ 4) z := by
    have hn : HasDerivAt (fun t : ℝ => 8 * (2 - 3 * t)) (-24) z :=
      ((((hasDerivAt_id z).const_mul 3).const_sub 2).const_mul 8).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ => (2 - t) ^ 3) (-3 * (2 - z) ^ 2) z :=
      (((hasDerivAt_id z).const_sub 2).pow 3).congr_deriv (by dsimp; ring)
    refine ((hn.div hd (pow_ne_zero 3 h2z)).congr_of_eventuallyEq hb_d1_ev).congr_deriv ?_
    field_simp [h2z]; ring
  have hb_d2_ev : deriv (deriv b_fn) =ᶠ[𝓝 z] fun t : ℝ => -48 * t / (2 - t) ^ 4 := by
    have hmem : Set.Iio (2 : ℝ) ∈ 𝓝 z := Iio_mem_nhds (by linarith)
    filter_upwards [hmem] with t ht
    have h2t : 2 - t ≠ 0 := by linarith [𝒳.mp           ht]
    have hevt : deriv b_fn =ᶠ[𝓝 t] fun s : ℝ => 8 * (2 - 3 * s) / (2 - s) ^ 3 := by
      filter_upwards [Iio_mem_nhds (𝒳.mp           ht)] with s hs
      have h2s : 2 - s ≠ 0 := by linarith [𝒳.mp           hs]
      have hn : HasDerivAt (fun r : ℝ => 8 * r * (1 - r)) (8 * (1 - 2 * s)) s :=
        (((hasDerivAt_id s).const_mul 8).mul ((hasDerivAt_id s).const_sub 1)).congr_deriv
          (by dsimp; ring)
      have hd : HasDerivAt (fun r : ℝ => (2 - r) ^ 2) (-2 * (2 - s)) s :=
        (((hasDerivAt_id s).const_sub 2).pow 2).congr_deriv (by dsimp; ring)
      have hdiv := hn.div hd (pow_ne_zero 2 h2s)
      change HasDerivAt b_fn _ s at hdiv
      rw [hdiv.deriv]; field_simp [h2s]; ring
    have hn : HasDerivAt (fun s : ℝ => 8 * (2 - 3 * s)) (-24) t :=
      ((((hasDerivAt_id t).const_mul 3).const_sub 2).const_mul 8).congr_deriv (by ring)
    have hd : HasDerivAt (fun s : ℝ => (2 - s) ^ 3) (-3 * (2 - t) ^ 2) t :=
      (((hasDerivAt_id t).const_sub 2).pow 3).congr_deriv (by dsimp; ring)
    rw [((hn.div hd (pow_ne_zero 3 h2t)).congr_of_eventuallyEq hevt).deriv]
    field_simp [h2t]; ring
  have hb_d3 : HasDerivAt (deriv (deriv b_fn)) (-48 * (2 + 3 * z) / (2 - z) ^ 5) z := by
    have hn : HasDerivAt (fun t : ℝ => -48 * t) (-48) z :=
      ((hasDerivAt_id z).const_mul (-48)).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ => (2 - t) ^ 4) (-4 * (2 - z) ^ 3) z :=
      (((hasDerivAt_id z).const_sub 2).pow 4).congr_deriv (by dsimp; ring)
    refine ((hn.div hd (pow_ne_zero 4 h2z)).congr_of_eventuallyEq hb_d2_ev).congr_deriv ?_
    field_simp [h2z]; ring
  set w := b_fn z
  set S0 := S_g w
  set S1 := deriv S_g w
  set S2 := deriv (deriv S_g) w
  set S3 := deriv (deriv (deriv S_g)) w
  have hode : w ^ 3 * (1 - w) * S3 + w ^ 2 * (3 - 9 / 2 * w) * S2 +
      w * (1 - 13 / 4 * w) * S1 - (1 / 8 : ℝ) * w * S0 = 0 :=
    S_g_hypergeom_ODE (b_fn_bounds (by linarith) hz1)
  have h1mz_pos : 0 < 1 - z := by linarith
  have h2mz_pos : 0 < 2 - z := by linarith
  have hb0 : 0 < w := by dsimp [w, b_fn]; positivity
  have hb1 : 0 < 1 - w := by
    dsimp [w, b_fn]; rw [sub_pos, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_ne_zero (by linarith : 3 * z - 2 ≠ 0)]
  have hden_nz : w ^ 3 * (1 - w) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hb0.ne') hb1.ne'
  dsimp [ODE_res]
  rw [hiter.1, hiter.2.1, hiter.2.2.1, hiter.2.2.2, hcomp.1, hcomp.2.1, hcomp.2.2,
    hb_d1.deriv, hb_d2.deriv, hb_d3.deriv]
  change B3_fn z * (-48 * (2 + 3 * z) / (2 - z) ^ 5 * S1 +
      3 * (8 * (2 - 3 * z) / (2 - z) ^ 3) * (-48 * z / (2 - z) ^ 4) * S2 +
      (8 * (2 - 3 * z) / (2 - z) ^ 3) ^ 3 * S3) +
      B2_fn z * (-48 * z / (2 - z) ^ 4 * S1 + (8 * (2 - 3 * z) / (2 - z) ^ 3) ^ 2 * S2) +
      B1_fn z * (8 * (2 - 3 * z) / (2 - z) ^ 3 * S1) + B0_fn z * S0 = 0
  suffices hmul : (w ^ 3 * (1 - w)) * (B3_fn z * (-48 * (2 + 3 * z) / (2 - z) ^ 5 * S1 +
      3 * (8 * (2 - 3 * z) / (2 - z) ^ 3) * (-48 * z / (2 - z) ^ 4) * S2 +
      (8 * (2 - 3 * z) / (2 - z) ^ 3) ^ 3 * S3) +
      B2_fn z * (-48 * z / (2 - z) ^ 4 * S1 + (8 * (2 - 3 * z) / (2 - z) ^ 3) ^ 2 * S2) +
      B1_fn z * (8 * (2 - 3 * z) / (2 - z) ^ 3 * S1) + B0_fn z * S0) = 0 from
    eq_zero_of_ne_zero_of_mul_left_eq_zero hden_nz hmul
  have hS3_sub : w ^ 3 * (1 - w) * S3 = -(w ^ 2 * (3 - 9 / 2 * w) * S2 +
      w * (1 - 13 / 4 * w) * S1 - (1 / 8 : ℝ) * w * S0) := by linarith
  have h_pull : (w ^ 3 * (1 - w)) * (B3_fn z * (-48 * (2 + 3 * z) / (2 - z) ^ 5 * S1 +
      3 * (8 * (2 - 3 * z) / (2 - z) ^ 3) * (-48 * z / (2 - z) ^ 4) * S2 +
      (8 * (2 - 3 * z) / (2 - z) ^ 3) ^ 3 * S3) +
      B2_fn z * (-48 * z / (2 - z) ^ 4 * S1 + (8 * (2 - 3 * z) / (2 - z) ^ 3) ^ 2 * S2) +
      B1_fn z * (8 * (2 - 3 * z) / (2 - z) ^ 3 * S1) + B0_fn z * S0) =
      B3_fn z * (8 * (2 - 3 * z) / (2 - z) ^ 3) ^ 3 * (w ^ 3 * (1 - w) * S3) +
      (w ^ 3 * (1 - w)) * (B3_fn z * (-48 * (2 + 3 * z) / (2 - z) ^ 5 * S1 +
        3 * (8 * (2 - 3 * z) / (2 - z) ^ 3) * (-48 * z / (2 - z) ^ 4) * S2) +
        B2_fn z * (-48 * z / (2 - z) ^ 4 * S1 + (8 * (2 - 3 * z) / (2 - z) ^ 3) ^ 2 * S2) +
        B1_fn z * (8 * (2 - 3 * z) / (2 - z) ^ 3 * S1) + B0_fn z * S0) := by ring
  rw [h_pull, hS3_sub]
  dsimp [w, b_fn, B3_fn, B2_fn, B1_fn, B0_fn]
  field_simp [h2z]
  ring

private lemma ODE_res_F_sum_Ioo {z : ℝ} (hz0 : 1 / 2 < z) (hz1 : z < 1) :
    ODE_res F_sum z = 0 := by
  have hev : F_sum =ᶠ[𝓝 z] fun t => (1 - t / 2) * S_f (a_fn t) := by
    have hmem : Set.Ioo (1 / 3 : ℝ) (11 / 10) ∈ 𝓝 z := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with t ht
    exact F_sum_eq_S_f ht.1 ht.2
  let k : ℝ → ℝ := fun t => S_f (a_fn t)
  have hk_ana : AnalyticAt ℝ k z :=
    (S_f_analytic (a_fn z) (by
      rw [Metric.mem_ball, dist_zero_right, 𝒰               ]; exact a_fn_bounds (by linarith) (by linarith))).comp
      (a_fn_analytic z ⟨by linarith, by linarith⟩)
  have ha_ana := a_fn_analytic z ⟨by linarith, by linarith⟩
  have hSf_ana := S_f_analytic (a_fn z) (by
    rw [Metric.mem_ball, dist_zero_right, 𝒰               ]; exact a_fn_bounds (by linarith) (by linarith))
  have hcomp := comp_three_derivs hSf_ana ha_ana
  have ha_poly : ∀ t : ℝ, a_fn t = 8 * t - 20 * t ^ 2 + 16 * t ^ 3 - 4 * t ^ 4 := by
    intro t; dsimp [a_fn]; ring
  have ha_d1_all : ∀ t : ℝ, HasDerivAt a_fn (8 - 40 * t + 48 * t ^ 2 - 16 * t ^ 3) t := by
    intro t
    have h1 := (((hasDerivAt_id t).const_mul 8).sub (((hasDerivAt_pow 2 t).const_mul 20))).add
      (((hasDerivAt_pow 3 t).const_mul 16)) |>.sub ((hasDerivAt_pow 4 t).const_mul 4)
    have hfn : (fun s : ℝ => 8 * s - 20 * s ^ 2 + 16 * s ^ 3 - 4 * s ^ 4) = a_fn := by
      ext s; exact (ha_poly s).symm
    change HasDerivAt (fun s : ℝ => 8 * s - 20 * s ^ 2 + 16 * s ^ 3 - 4 * s ^ 4) _ t at h1
    rw [hfn] at h1
    exact h1.congr_deriv (by dsimp; push_cast; ring)
  have ha_d2_all : ∀ t : ℝ, HasDerivAt (deriv a_fn) (-40 + 96 * t - 48 * t ^ 2) t := by
    intro t
    have hev_a : deriv a_fn = fun s : ℝ => 8 - 40 * s + 48 * s ^ 2 - 16 * s ^ 3 := by
      ext s; exact (ha_d1_all s).deriv
    rw [hev_a]
    have h1 := (((hasDerivAt_const t (8 : ℝ)).sub ((hasDerivAt_id t).const_mul 40)).add
      ((hasDerivAt_pow 2 t).const_mul 48)).sub ((hasDerivAt_pow 3 t).const_mul 16)
    exact h1.congr_deriv (by dsimp; push_cast; ring)
  have ha_d3 : HasDerivAt (deriv (deriv a_fn)) (96 - 96 * z) z := by
    have hev_a2 : deriv (deriv a_fn) = fun s : ℝ => -40 + 96 * s - 48 * s ^ 2 := by
      ext s; exact (ha_d2_all s).deriv
    rw [hev_a2]
    have h1 := ((hasDerivAt_const z (-40 : ℝ)).add ((hasDerivAt_id z).const_mul 96)).sub
      ((hasDerivAt_pow 2 z).const_mul 48)
    exact h1.congr_deriv (by dsimp; push_cast; ring)
  have hlin_all : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 - s / 2) (-1 / 2) t := fun t =>
    ((hasDerivAt_id t).div_const 2).const_sub 1 |>.congr_deriv (by ring)
  have hk_d1_ev : ∀ᶠ t in 𝓝 z, deriv (fun s => (1 - s / 2) * k s) t =
      (1 - t / 2) * deriv k t - 1 / 2 * k t := by
    rcases hk_ana.exists_ball_analyticOnNhd with ⟨rk, hrk, hUk⟩
    filter_upwards [Metric.ball_mem_nhds z hrk] with t ht
    have hkt := (hUk t ht).differentiableAt.hasDerivAt
    have hm := (hlin_all t).mul hkt
    change HasDerivAt (fun s => (1 - s / 2) * k s) _ t at hm
    rw [hm.deriv]
    ring
  have hk_d2_ev : ∀ᶠ t in 𝓝 z, deriv (deriv (fun s => (1 - s / 2) * k s)) t =
      (1 - t / 2) * deriv (deriv k) t - deriv k t := by
    rcases hk_ana.exists_ball_analyticOnNhd with ⟨rk, hrk, hUk⟩
    filter_upwards [Metric.ball_mem_nhds z hrk] with t ht
    have hmt : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball z rk := Metric.isOpen_ball.mem_nhds ht
    have hev1 : deriv (fun s => (1 - s / 2) * k s) =ᶠ[𝓝 t]
        fun s => (1 - s / 2) * deriv k s - 1 / 2 * k s := by
      filter_upwards [hmt] with s hs
      have hm := (hlin_all s).mul (hUk s hs).differentiableAt.hasDerivAt
      change HasDerivAt (fun r => (1 - r / 2) * k r) _ s at hm
      rw [hm.deriv]; ring
    have hkt := (hUk t ht).differentiableAt.hasDerivAt
    have hk2t := (hUk t ht).deriv.differentiableAt.hasDerivAt
    have hder := ((hlin_all t).mul hk2t).sub (hkt.const_mul (1 / 2))
    rw [(hder.congr_of_eventuallyEq hev1).deriv]
    ring
  have hk_d3_pt : deriv (deriv (deriv (fun s => (1 - s / 2) * k s))) z =
      (1 - z / 2) * deriv (deriv (deriv k)) z - 3 / 2 * deriv (deriv k) z := by
    have hk2 := hk_ana.deriv.differentiableAt.hasDerivAt
    have hk3 := hk_ana.deriv.deriv.differentiableAt.hasDerivAt
    have hder := ((hlin_all z).mul hk3).sub hk2
    rw [(hder.congr_of_eventuallyEq hk_d2_ev).deriv]
    ring
  have hiter : F_sum z = (1 - z / 2) * k z ∧
      iteratedDeriv 1 F_sum z = (1 - z / 2) * deriv k z - 1 / 2 * k z ∧
      iteratedDeriv 2 F_sum z = (1 - z / 2) * deriv (deriv k) z - deriv k z ∧
      iteratedDeriv 3 F_sum z = (1 - z / 2) * deriv (deriv (deriv k)) z - 3 / 2 * deriv (deriv k) z := by
    refine ⟨hev.self_of_nhds, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_one, hev.deriv_eq]; exact hk_d1_ev.self_of_nhds
    · have h2 := hev.iteratedDeriv_eq 2
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2 ⊢
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2.trans hk_d2_ev.self_of_nhds
    · have h3 := hev.iteratedDeriv_eq 3
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h3 ⊢
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h3
      exact h3.trans hk_d3_pt
  set w := a_fn z
  set S0 := S_f w
  set S1 := deriv S_f w
  set S2 := deriv (deriv S_f) w
  set S3 := deriv (deriv (deriv S_f)) w
  have hode : w ^ 3 * (1 - w) * S3 + w ^ 2 * (3 - 9 / 2 * w) * S2 +
      w * (1 - 51 / 16 * w) * S1 - (3 / 32 : ℝ) * w * S0 = 0 :=
    S_f_hypergeom_ODE (a_fn_bounds (z := z) (by linarith) (by linarith))
  have ha0 : 0 < w := by
    dsimp [w, a_fn]
    have hsq : 0 < (1 - z) ^ 2 := sq_pos_of_pos (by linarith)
    have h1 : 0 < 4 * z * (2 - z) := by nlinarith
    exact mul_pos h1 hsq
  have ha1 : 0 < 1 - w := by
    dsimp [w, a_fn]
    have hid : 1 - 4 * z * (2 - z) * (1 - z) ^ 2 = (1 - 2 * (1 - z) ^ 2) ^ 2 := by ring
    rw [hid]
    exact sq_pos_of_pos (by nlinarith)
  have hden_nz : w ^ 3 * (1 - w) ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha0.ne') ha1.ne'
  dsimp [ODE_res]
  rw [hiter.1, hiter.2.1, hiter.2.2.1, hiter.2.2.2]
  dsimp [k]
  rw [hcomp.1, hcomp.2.1, hcomp.2.2, (ha_d1_all z).deriv, (ha_d2_all z).deriv, ha_d3.deriv]
  change B3_fn z * ((1 - z / 2) * ((96 - 96 * z) * S1 +
      3 * (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * (-40 + 96 * z - 48 * z ^ 2) * S2 +
      (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 3 * S3) -
      3 / 2 * ((-40 + 96 * z - 48 * z ^ 2) * S1 + (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 2 * S2)) +
      B2_fn z * ((1 - z / 2) * ((-40 + 96 * z - 48 * z ^ 2) * S1 +
        (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 2 * S2) - (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * S1) +
      B1_fn z * ((1 - z / 2) * ((8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * S1) - 1 / 2 * S0) +
      B0_fn z * ((1 - z / 2) * S0) = 0
  suffices hmul : (w ^ 3 * (1 - w)) * (B3_fn z * ((1 - z / 2) * ((96 - 96 * z) * S1 +
      3 * (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * (-40 + 96 * z - 48 * z ^ 2) * S2 +
      (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 3 * S3) -
      3 / 2 * ((-40 + 96 * z - 48 * z ^ 2) * S1 + (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 2 * S2)) +
      B2_fn z * ((1 - z / 2) * ((-40 + 96 * z - 48 * z ^ 2) * S1 +
        (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 2 * S2) - (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * S1) +
      B1_fn z * ((1 - z / 2) * ((8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * S1) - 1 / 2 * S0) +
      B0_fn z * ((1 - z / 2) * S0)) = 0 from
    eq_zero_of_ne_zero_of_mul_left_eq_zero hden_nz hmul
  have hS3_sub : w ^ 3 * (1 - w) * S3 = -(w ^ 2 * (3 - 9 / 2 * w) * S2 +
      w * (1 - 51 / 16 * w) * S1 - (3 / 32 : ℝ) * w * S0) := by linarith
  have h_pull : (w ^ 3 * (1 - w)) * (B3_fn z * ((1 - z / 2) * ((96 - 96 * z) * S1 +
      3 * (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * (-40 + 96 * z - 48 * z ^ 2) * S2 +
      (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 3 * S3) -
      3 / 2 * ((-40 + 96 * z - 48 * z ^ 2) * S1 + (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 2 * S2)) +
      B2_fn z * ((1 - z / 2) * ((-40 + 96 * z - 48 * z ^ 2) * S1 +
        (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 2 * S2) - (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * S1) +
      B1_fn z * ((1 - z / 2) * ((8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * S1) - 1 / 2 * S0) +
      B0_fn z * ((1 - z / 2) * S0)) =
      B3_fn z * (1 - z / 2) * (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 3 * (w ^ 3 * (1 - w) * S3) +
      (w ^ 3 * (1 - w)) * (B3_fn z * ((1 - z / 2) * ((96 - 96 * z) * S1 +
        3 * (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * (-40 + 96 * z - 48 * z ^ 2) * S2) -
        3 / 2 * ((-40 + 96 * z - 48 * z ^ 2) * S1 + (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 2 * S2)) +
        B2_fn z * ((1 - z / 2) * ((-40 + 96 * z - 48 * z ^ 2) * S1 +
          (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) ^ 2 * S2) - (8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * S1) +
        B1_fn z * ((1 - z / 2) * ((8 - 40 * z + 48 * z ^ 2 - 16 * z ^ 3) * S1) - 1 / 2 * S0) +
        B0_fn z * ((1 - z / 2) * S0)) := by ring
  rw [h_pull, hS3_sub]
  dsimp [w, a_fn, B3_fn, B2_fn, B1_fn, B0_fn]
  ring

private lemma L_op_sq_of_D2_eq {U : Set ℝ} (hU : IsOpen U) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h U) (hz2 : ∀ z ∈ U, z ≠ 2)
    (hD2 : ∀ z ∈ U, D_op (D_op h) z = (xp z / 4) * h z) {z : ℝ} (hz : z ∈ U) :
    L_op (fun t => h t ^ 2) z = 0 ∧ L_op (fun t => h t ^ 2 / 2) z = 0 := by
  let g : ℝ → ℝ := fun t => h t ^ 2
  let f : ℝ → ℝ := fun t => h t ^ 2 / 2
  have hg_ana : AnalyticOnNhd ℝ g U := hh.pow 2
  have hf_ana : AnalyticOnNhd ℝ f U := fun t ht => (hg_ana t ht).div analyticAt_const (by norm_num)
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := fun t =>
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv (by dsimp; ring)
  have hDg_on : ∀ t ∈ U, D_op g t = 2 * h t * D_op h t := by
    intro t ht
    have hd := (hh t ht).differentiableAt.hasDerivAt.pow 2
    change HasDerivAt g (↑2 * h t ^ (2 - 1) * deriv h t) t at hd
    dsimp [D_op]
    rw [hd.deriv]
    ring
  have hDh_ana : AnalyticOnNhd ℝ (D_op h) U := by
    intro t ht
    exact (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul (hh t ht).deriv
  have hDDg_on : ∀ t ∈ U, D_op (D_op g) t = 2 * D_op h t ^ 2 + (xp t / 2) * g t := by
    intro t ht
    have hev : D_op g =ᶠ[𝓝 t] fun s => 2 * h s * D_op h s := by
      filter_upwards [hU.mem_nhds ht] with s hs; exact hDg_on s hs
    have h1 := ((hh t ht).differentiableAt.hasDerivAt.const_mul 2).mul
      (hDh_ana t ht).differentiableAt.hasDerivAt
    have hd := h1.congr_of_eventuallyEq hev
    rw [show D_op (D_op g) t = t * (1 - t) * deriv (D_op g) t from rfl, hd.deriv]
    have h2 : t * (1 - t) * (2 * deriv h t * D_op h t + 2 * h t * deriv (D_op h) t) =
        2 * D_op h t ^ 2 + 2 * h t * D_op (D_op h) t := by
      dsimp [D_op]; ring
    rw [h2, hD2 t ht]
    dsimp [g]
    ring
  have hxp_ana : AnalyticAt ℝ xp z := by
    exact ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)).div
      ((analyticAt_const.sub analyticAt_id).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr (hz2 z hz).symm))
  have hev_DDg : D_op (D_op g) =ᶠ[𝓝 z] fun t => 2 * D_op h t ^ 2 + (xp t / 2) * g t := by
    filter_upwards [hU.mem_nhds hz] with t ht; exact hDDg_on t ht
  have hd_DDg : HasDerivAt (D_op (D_op g))
      (4 * D_op h z * deriv (D_op h) z + (deriv xp z / 2) * g z + (xp z / 2) * deriv g z) z := by
    have h1 := ((hDh_ana z hz).differentiableAt.hasDerivAt.pow 2).const_mul 2
    have h2 := (hxp_ana.differentiableAt.hasDerivAt.div_const 2).mul (hg_ana z hz).differentiableAt.hasDerivAt
    refine ((h1.add h2).congr_of_eventuallyEq hev_DDg).congr_deriv ?_
    ring
  have hLg : L_op g z = 0 := by
    dsimp [L_op]
    rw [show D_op (D_op (D_op g)) z = z * (1 - z) * deriv (D_op (D_op g)) z from rfl, hd_DDg.deriv]
    have halg : z * (1 - z) * (4 * D_op h z * deriv (D_op h) z + deriv xp z / 2 * g z +
        xp z / 2 * deriv g z) =
        4 * D_op h z * D_op (D_op h) z + D_op xp z * g z / 2 + xp z * D_op g z / 2 := by
      dsimp [D_op]; ring
    rw [halg, hD2 z hz, hDg_on z hz]
    dsimp [g]
    ring
  have hDf_ev : ∀ t ∈ U, D_op f t = D_op g t / 2 := fun t ht => by
    have h1 : (fun s => g s / 2) = f := rfl
    have hd := ((hg_ana t ht).differentiableAt.hasDerivAt.div_const 2)
    dsimp [D_op]; rw [hd.deriv]; ring
  have hDDf_ev : ∀ t ∈ U, D_op (D_op f) t = D_op (D_op g) t / 2 := fun t ht => by
    have hev : D_op f =ᶠ[𝓝 t] fun s => D_op g s / 2 := by
      filter_upwards [hU.mem_nhds ht] with s hs; exact hDf_ev s hs
    have hDg_diff : DifferentiableAt ℝ (D_op g) t := by
      have hev2 : D_op g =ᶠ[𝓝 t] fun s => 2 * h s * D_op h s := by
        filter_upwards [hU.mem_nhds ht] with s hs; exact hDg_on s hs
      exact (((hh t ht).differentiableAt.hasDerivAt.const_mul 2).mul
        (hDh_ana t ht).differentiableAt.hasDerivAt).congr_of_eventuallyEq hev2 |>.differentiableAt
    have hd := hDg_diff.hasDerivAt.div_const 2
    have hd' := hd.congr_of_eventuallyEq hev
    dsimp [D_op]; rw [hd'.deriv]; ring
  have hDDDf : D_op (D_op (D_op f)) z = D_op (D_op (D_op g)) z / 2 := by
    have hev : D_op (D_op f) =ᶠ[𝓝 z] fun s => D_op (D_op g) s / 2 := by
      filter_upwards [hU.mem_nhds hz] with s hs; exact hDDf_ev s hs
    have hd := (hd_DDg.div_const 2).congr_of_eventuallyEq hev
    rw [show D_op (D_op (D_op f)) z = z * (1 - z) * deriv (D_op (D_op f)) z from rfl,
      show D_op (D_op (D_op g)) z = z * (1 - z) * deriv (D_op (D_op g)) z from rfl, hd.deriv]
    have hD_diff : DifferentiableAt ℝ (D_op (D_op g)) z := hd_DDg.differentiableAt
    rw [hd_DDg.deriv]
    ring
  have hLf : L_op f z = 0 := by
    dsimp [L_op]
    rw [hDDDf, hDf_ev z hz]
    have hfg : f z = g z / 2 := rfl
    rw [hfg]
    dsimp [L_op] at hLg
    linarith
  exact ⟨hLg, hLf⟩

private lemma analyticAt_iteratedDeriv {h : ℝ → ℝ} {z : ℝ} (hh : AnalyticAt ℝ h z) (j : ℕ) :
    AnalyticAt ℝ (iteratedDeriv j h) z := by
  rw [iteratedDeriv_eq_iterate]
  exact hh.iterated_deriv j

private lemma analyticOnNhd_ODE_res {U : Set ℝ} {h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h U) :
    AnalyticOnNhd ℝ (ODE_res h) U := by
  intro z hz
  have h0 := hh z hz
  have h1 := analyticAt_iteratedDeriv h0 1
  have h2 := analyticAt_iteratedDeriv h0 2
  have h3 := analyticAt_iteratedDeriv h0 3
  have hB3 : AnalyticAt ℝ B3_fn z := by unfold B3_fn; fun_prop
  have hB2 : AnalyticAt ℝ B2_fn z := by unfold B2_fn; fun_prop
  have hB1 : AnalyticAt ℝ B1_fn z := by unfold B1_fn; fun_prop
  have hB0 : AnalyticAt ℝ B0_fn z := by unfold B0_fn; fun_prop
  exact (((hB3.mul h3).add (hB2.mul h2)).add (hB1.mul h1)).add (hB0.mul h0)

private lemma ODE_res_sub {f g : ℝ → ℝ} {z : ℝ} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    ODE_res (fun t => f t - g t) z = ODE_res f z - ODE_res g z := by
  dsimp [ODE_res]
  have hf3 : ContDiffAt ℝ 3 f z := hf.contDiffAt
  have hg3 : ContDiffAt ℝ 3 g z := hg.contDiffAt
  have hd1 : iteratedDeriv 1 (fun t => f t - g t) z = iteratedDeriv 1 f z - iteratedDeriv 1 g z :=
    iteratedDeriv_fun_sub (hf3.of_le (by norm_num)) (hg3.of_le (by norm_num))
  have hd2 : iteratedDeriv 2 (fun t => f t - g t) z = iteratedDeriv 2 f z - iteratedDeriv 2 g z :=
    iteratedDeriv_fun_sub (hf3.of_le (by norm_num)) (hg3.of_le (by norm_num))
  have hd3 : iteratedDeriv 3 (fun t => f t - g t) z = iteratedDeriv 3 f z - iteratedDeriv 3 g z :=
    iteratedDeriv_fun_sub hf3 hg3
  rw [hd1, hd2, hd3]
  ring

private lemma B_fn_values_at_zero_or_one {z₀ : ℝ} (hz : z₀ = 0 ∨ z₀ = 1) :
    B3_fn z₀ = 0 ∧ iteratedDeriv 1 B3_fn z₀ = 0 ∧
      iteratedDeriv 2 B3_fn z₀ = (if z₀ = 0 then (16 : ℝ) else 2) ∧
    B2_fn z₀ = 0 ∧ iteratedDeriv 1 B2_fn z₀ = (if z₀ = 0 then (24 : ℝ) else 3) ∧
      B1_fn z₀ = (if z₀ = 0 then (8 : ℝ) else 1) := by
  have hB3_d1 : ∀ t : ℝ, HasDerivAt B3_fn
      (16 * t - 84 * t ^ 2 + 152 * t ^ 3 - 125 * t ^ 4 + 48 * t ^ 5 - 7 * t ^ 6) t := by
    intro t
    have h1 := (((((((hasDerivAt_pow 2 t).const_mul 8).sub
      ((hasDerivAt_pow 3 t).const_mul 28)).add
      ((hasDerivAt_pow 4 t).const_mul 38)).sub
      ((hasDerivAt_pow 5 t).const_mul 25)).add
      ((hasDerivAt_pow 6 t).const_mul 8)).sub (hasDerivAt_pow 7 t))
    change HasDerivAt B3_fn _ t at h1
    exact h1.congr_deriv (by push_cast; ring)
  have hB3_d2 : ∀ t : ℝ, HasDerivAt (deriv B3_fn)
      (16 - 168 * t + 456 * t ^ 2 - 500 * t ^ 3 + 240 * t ^ 4 - 42 * t ^ 5) t := by
    intro t
    have hev : deriv B3_fn =
        fun s : ℝ => 16 * s - 84 * s ^ 2 + 152 * s ^ 3 - 125 * s ^ 4 + 48 * s ^ 5 - 7 * s ^ 6 := by
      ext s; exact (hB3_d1 s).deriv
    rw [hev]
    have h1 := (((((((hasDerivAt_id t).const_mul 16).sub
      ((hasDerivAt_pow 2 t).const_mul 84)).add
      ((hasDerivAt_pow 3 t).const_mul 152)).sub
      ((hasDerivAt_pow 4 t).const_mul 125)).add
      ((hasDerivAt_pow 5 t).const_mul 48)).sub ((hasDerivAt_pow 6 t).const_mul 7))
    exact h1.congr_deriv (by push_cast; ring)
  have hB2_d1 : ∀ t : ℝ, HasDerivAt B2_fn
      (24 - 216 * t + 522 * t ^ 2 - 516 * t ^ 3 + 225 * t ^ 4 - 36 * t ^ 5) t := by
    intro t
    have h1 := (((((((hasDerivAt_id t).const_mul 24).sub
      ((hasDerivAt_pow 2 t).const_mul 108)).add
      ((hasDerivAt_pow 3 t).const_mul 174)).sub
      ((hasDerivAt_pow 4 t).const_mul 129)).add
      ((hasDerivAt_pow 5 t).const_mul 45)).sub ((hasDerivAt_pow 6 t).const_mul 6))
    change HasDerivAt B2_fn _ t at h1
    exact h1.congr_deriv (by push_cast; ring)
  rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_one,
    (hB3_d1 z₀).deriv, (hB3_d2 z₀).deriv, (hB2_d1 z₀).deriv]
  rcases hz with rfl | rfl <;> norm_num [B3_fn, B2_fn, B1_fn]

private lemma ODE_res_uniqueness {U : Set ℝ} (hU : IsOpen U) (hUp : IsPreconnected U)
    {z₀ : ℝ} (hz₀ : z₀ ∈ U) (hz_eq : z₀ = 0 ∨ z₀ = 1) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h U) (h0 : h z₀ = 0) (hODE : ∀ z ∈ U, ODE_res h z = 0) :
    ∀ z ∈ U, h z = 0 := by
  have hall : ∀ n : ℕ, iteratedDeriv n h z₀ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa using h0
      | succ m =>
        have hz_ana := hh z₀ hz₀
        have hP_ev : ODE_res h =ᶠ[𝓝 z₀] 0 := by
          filter_upwards [hU.mem_nhds hz₀] with t ht
          exact hODE t ht
        have hPm : iteratedDeriv m (ODE_res h) z₀ = 0 := by
          rw [hP_ev.iteratedDeriv_eq m]
          simp
        have hB3 : ContDiffAt ℝ m B3_fn z₀ := by unfold B3_fn; fun_prop
        have hB2 : ContDiffAt ℝ m B2_fn z₀ := by unfold B2_fn; fun_prop
        have hB1 : ContDiffAt ℝ m B1_fn z₀ := by unfold B1_fn; fun_prop
        have hB0 : ContDiffAt ℝ m B0_fn z₀ := by unfold B0_fn; fun_prop
        have hh3 : ContDiffAt ℝ m (iteratedDeriv 3 h) z₀ := (analyticAt_iteratedDeriv hz_ana 3).contDiffAt
        have hh2 : ContDiffAt ℝ m (iteratedDeriv 2 h) z₀ := (analyticAt_iteratedDeriv hz_ana 2).contDiffAt
        have hh1 : ContDiffAt ℝ m (iteratedDeriv 1 h) z₀ := (analyticAt_iteratedDeriv hz_ana 1).contDiffAt
        have hh0 : ContDiffAt ℝ m h z₀ := hz_ana.contDiffAt
        have h_add : iteratedDeriv m (ODE_res h) z₀ =
            iteratedDeriv m (fun t => B3_fn t * iteratedDeriv 3 h t) z₀ +
            iteratedDeriv m (fun t => B2_fn t * iteratedDeriv 2 h t) z₀ +
            iteratedDeriv m (fun t => B1_fn t * iteratedDeriv 1 h t) z₀ +
            iteratedDeriv m (fun t => B0_fn t * h t) z₀ := by
          have hc3 : ContDiffAt ℝ m (fun t => B3_fn t * iteratedDeriv 3 h t) z₀ := hB3.mul hh3
          have hc2 : ContDiffAt ℝ m (fun t => B2_fn t * iteratedDeriv 2 h t) z₀ := hB2.mul hh2
          have hc1 : ContDiffAt ℝ m (fun t => B1_fn t * iteratedDeriv 1 h t) z₀ := hB1.mul hh1
          have hc0 : ContDiffAt ℝ m (fun t => B0_fn t * h t) z₀ := hB0.mul hh0
          change iteratedDeriv m (fun t =>
              ((B3_fn t * iteratedDeriv 3 h t + B2_fn t * iteratedDeriv 2 h t) +
                B1_fn t * iteratedDeriv 1 h t) + B0_fn t * h t) z₀ = _
          rw [iteratedDeriv_fun_add ((hc3.add hc2).add hc1) hc0,
            iteratedDeriv_fun_add (hc3.add hc2) hc1, iteratedDeriv_fun_add hc3 hc2]
        have hvals := B_fn_values_at_zero_or_one hz_eq
        have h_iter_add : ∀ a b : ℕ, iteratedDeriv a (iteratedDeriv b h) z₀ = iteratedDeriv (a + b) h z₀ := by
          intro a b
          rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
            ← 𝔅                         ]
        have ht3 : iteratedDeriv m (fun t => B3_fn t * iteratedDeriv 3 h t) z₀ =
            (m.choose 2 : ℝ) * iteratedDeriv 2 B3_fn z₀ * iteratedDeriv (m + 1) h z₀ := by
          rw [iteratedDeriv_fun_mul hB3 hh3]
          by_cases hm2 : 2 ∈ 𝒜            (m + 1)
          · have hm2_le : 2 ≤ m := 𝓈.mp               (𝒲.mp                hm2)
            refine 𝓑                           2 hm2 ?_ |>.trans
              (by rw [h_iter_add, show m - 2 + 3 = m + 1 by omega])
            intro i hi hin2
            have hi_le : i ≤ m := 𝓈.mp               (𝒲.mp                hi)
            rcases lt_or_gt_of_ne hin2 with hi_lt | hi_gt
            · interval_cases i
              · simp [hvals.1]
              · simp [hvals.2.1]
            · rw [h_iter_add, ih (m - i + 3) (by omega), mul_zero]
          · have hm_lt : m < 2 := by simpa [𝒲               ] using hm2
            rw [Nat.choose_eq_zero_of_lt hm_lt, 𝓃            , zero_mul, zero_mul]
            refine 𝓆                  fun i hi => ?_
            have hi_lt : i < 2 := lt_of_lt_of_le (𝒲.mp                hi) (by omega)
            interval_cases i
            · simp [hvals.1]
            · simp [hvals.2.1]
        have ht2 : iteratedDeriv m (fun t => B2_fn t * iteratedDeriv 2 h t) z₀ =
            (m.choose 1 : ℝ) * iteratedDeriv 1 B2_fn z₀ * iteratedDeriv (m + 1) h z₀ := by
          rw [iteratedDeriv_fun_mul hB2 hh2]
          by_cases hm1 : 1 ∈ 𝒜            (m + 1)
          · have hm1_le : 1 ≤ m := 𝓈.mp               (𝒲.mp                hm1)
            refine 𝓑                           1 hm1 ?_ |>.trans
              (by rw [h_iter_add, show m - 1 + 2 = m + 1 by omega])
            intro i hi hin1
            have hi_le : i ≤ m := 𝓈.mp               (𝒲.mp                hi)
            rcases lt_or_gt_of_ne hin1 with hi_lt | hi_gt
            · have : i = 0 := by omega
              subst this; simp [hvals.2.2.2.1]
            · rw [h_iter_add, ih (m - i + 2) (by omega), mul_zero]
          · have hm_lt : m = 0 := by simpa [𝒲               ] using hm1
            subst hm_lt
            simp [hvals.2.2.2.1]
        have ht1 : iteratedDeriv m (fun t => B1_fn t * iteratedDeriv 1 h t) z₀ =
            B1_fn z₀ * iteratedDeriv (m + 1) h z₀ := by
          rw [iteratedDeriv_fun_mul hB1 hh1]
          refine 𝓑                           0 (𝒲.mpr                (Nat.succ_pos m)) ?_ |>.trans ?_
          · intro i hi hin0
            have hi_le : i ≤ m := 𝓈.mp               (𝒲.mp                hi)
            rw [h_iter_add, ih (m - i + 1) (by omega), mul_zero]
          · rw [Nat.choose_zero_right, 𝓓           , one_mul, iteratedDeriv_zero, h_iter_add,
              Nat.sub_zero]
        have ht0 : iteratedDeriv m (fun t => B0_fn t * h t) z₀ = 0 := by
          rw [iteratedDeriv_fun_mul hB0 hh0]
          refine 𝓆                  fun i hi => ?_
          have hi_le : i ≤ m := 𝓈.mp               (𝒲.mp                hi)
          rw [ih (m - i) (by omega), mul_zero]
        rw [ht3, ht2, ht1, ht0, add_zero] at h_add
        rw [hPm] at h_add
        have hch2 : (m.choose 2 : ℝ) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
          have hc : m.choose 2 * 2 = m * (m - 1) := by
            rw [Nat.choose_two_right]
            exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
          have hc' : ((m.choose 2 * 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hc
          cases m with
          | zero => simp
          | succ k => push_cast at hc' ⊢; linarith
        have hch1 : (m.choose 1 : ℝ) = (m : ℝ) := by simp
        let c : ℝ := if z₀ = 0 then 8 else 1
        have hc_nz : c ≠ 0 := by dsimp [c]; split_ifs <;> norm_num
        have hcoeff : (m.choose 2 : ℝ) * iteratedDeriv 2 B3_fn z₀ +
            (m.choose 1 : ℝ) * iteratedDeriv 1 B2_fn z₀ + B1_fn z₀ =
            c * ((m : ℝ) + 1) ^ 2 := by
          rw [hvals.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2, hch1]
          dsimp [c]
          split_ifs
          · linear_combination 8 * hch2
          · linear_combination hch2
        have hfact : (c * ((m : ℝ) + 1) ^ 2) * iteratedDeriv (m + 1) h z₀ = 0 := by
          calc (c * ((m : ℝ) + 1) ^ 2) * iteratedDeriv (m + 1) h z₀
              = ((m.choose 2 : ℝ) * iteratedDeriv 2 B3_fn z₀ +
                  (m.choose 1 : ℝ) * iteratedDeriv 1 B2_fn z₀ + B1_fn z₀) *
                  iteratedDeriv (m + 1) h z₀ := by rw [hcoeff]
            _ = (m.choose 2 : ℝ) * iteratedDeriv 2 B3_fn z₀ * iteratedDeriv (m + 1) h z₀ +
                  (m.choose 1 : ℝ) * iteratedDeriv 1 B2_fn z₀ * iteratedDeriv (m + 1) h z₀ +
                  B1_fn z₀ * iteratedDeriv (m + 1) h z₀ := by ring
            _ = 0 := h_add.symm
        have hnz : c * ((m : ℝ) + 1) ^ 2 ≠ 0 := mul_ne_zero hc_nz (by positivity)
        exact eq_zero_of_ne_zero_of_mul_left_eq_zero hnz hfact
  have h_ord : analyticOrderAt h z₀ = ⊤ := ENat.eq_top_iff_forall_ge.mpr fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hh z₀ hz₀)).mpr fun i _ => hall i
  have hev : h =ᶠ[𝓝 z₀] 0 := analyticOrderAt_eq_top.mp h_ord
  intro z hz
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUp hz₀ hev hz

private lemma G_sum_eq_F_K_sq :
    ∀ z ∈ Set.Ioo (-1 / 5 : ℝ) (3 / 5), G_sum z = F_K (x_map z) ^ 2 := by
  let U := Set.Ioo (-1 / 5 : ℝ) (3 / 5)
  let diff : ℝ → ℝ := fun z => G_sum z - F_K (x_map z) ^ 2
  have hdiff_ana : AnalyticOnNhd ℝ diff U := G_sum_analytic.sub F_K_x_map_sq_analytic
  have hFK_ode : ∀ z ∈ Set.Ioo (0 : ℝ) (3 / 5), ODE_res (fun t => F_K (x_map t) ^ 2) z = 0 := by
    intro z hz
    have hD2 : ∀ t ∈ Set.Ioo (0 : ℝ) (3 / 5),
        D_op (D_op (fun s => F_K (x_map s))) t = (xp t / 4) * F_K (x_map t) := by
      intro t ht
      have hxt := x_map_mem_Ioo ht.1 (by linarith [ht.2])
      have hDv : ∀ s ∈ Set.Ioo (0 : ℝ) (3 / 5), D_op (fun r => F_K (x_map r)) s = Dx F_K (x_map s) := by
        intro s hs
        have hxs := x_map_mem_Ioo hs.1 (by linarith [hs.2])
        exact D_op_comp_x_map hs.1 (by linarith [hs.2]) (hasDerivAt_F_K hxs.1 hxs.2).differentiableAt
      have hev : D_op (fun r => F_K (x_map r)) =ᶠ[𝓝 t] fun s => Dx F_K (x_map s) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hDv s hs
      have hd : HasDerivAt (fun s => Dx F_K (x_map s)) ((F_K (x_map t) / 4) * (2 / (2 - t) ^ 2)) t :=
        (hasDerivAt_Dx_F_K hxt.1 hxt.2).comp t (hasDerivAt_x_map (by linarith [ht.2]))
      dsimp [D_op, xp]
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      ring
    have hv_ana : AnalyticOnNhd ℝ (fun s => F_K (x_map s)) (Set.Ioo 0 (3 / 5)) := by
      intro s hs
      have hxs : x_map s ∈ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, 𝒰               ]
        dsimp [x_map]
        rw [abs_div, abs_of_pos (by linarith [hs.2] : 0 < 2 - s), div_lt_one (by linarith [hs.2]), abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      exact (F_K_analyticOn (x_map s) hxs).comp (x_map_analytic (fun r hr => by linarith [hr.2]) s hs)
    have hL := (L_op_sq_of_D2_eq isOpen_Ioo hv_ana (fun s hs => by linarith [hs.2]) hD2 hz).1
    exact ODE_res_of_L_op (F_K_x_map_sq_analytic z ⟨by linarith [hz.1], hz.2⟩)
      hz.1.ne' (by linarith [hz.2]) (by linarith [hz.2]) hL
  have hODE_on_Ioo : ∀ z ∈ Set.Ioo (0 : ℝ) (3 / 5), ODE_res diff z = 0 := by
    intro z hz
    have h1 := G_sum_analytic z ⟨by linarith [hz.1], hz.2⟩
    have h2 := F_K_x_map_sq_analytic z ⟨by linarith [hz.1], hz.2⟩
    rw [ODE_res_sub h1 h2, ODE_res_G_sum_Ioo hz.1 hz.2, hFK_ode z hz, sub_zero]
  have hODE_ana : AnalyticOnNhd ℝ (ODE_res diff) U := analyticOnNhd_ODE_res hdiff_ana
  have hev_half : ODE_res diff =ᶠ[𝓝 (1 / 2 : ℝ)] 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 5)] with z hz
    exact hODE_on_Ioo z hz
  have hODE_U : ∀ z ∈ U, ODE_res diff z = 0 := fun z hz =>
    hODE_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
      (by norm_num [U] : (1 / 2 : ℝ) ∈ U) hev_half hz
  have h0 : diff 0 = 0 := by
    have hb0 : b_fn 0 = 0 := by simp [b_fn]
    have hx0 : x_map 0 = 0 := by simp [x_map]
    dsimp [diff]
    rw [G_sum_eq_S_g (by norm_num) (by norm_num), hb0, hx0, S_g_eq (by norm_num), F_K_zero]
    rw [tsum_eq_single 0 (fun j hj => by simp [hj])]
    simp [c_g]
  have hzero := ODE_res_uniqueness isOpen_Ioo isPreconnected_Ioo (by norm_num [U] : (0 : ℝ) ∈ U)
    (Or.inl rfl) hdiff_ana h0 hODE_U
  intro z hz
  dsimp [diff] at hzero
  linarith [hzero z hz]

private lemma F_sum_eq_F_K_one_sub_sq :
    ∀ z ∈ Set.Ioo (1 / 3 : ℝ) (11 / 10), F_sum z = F_K (1 - x_map z) ^ 2 / 2 := by
  let U := Set.Ioo (1 / 3 : ℝ) (11 / 10)
  let diff : ℝ → ℝ := fun z => F_sum z - F_K (1 - x_map z) ^ 2 / 2
  have hdiff_ana : AnalyticOnNhd ℝ diff U := F_sum_analytic.sub F_K_one_sub_x_map_sq_analytic
  have hFK_ode : ∀ z ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ODE_res (fun t => F_K (1 - x_map t) ^ 2 / 2) z = 0 := by
    intro z hz
    have hD2 : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
        D_op (D_op (fun s => F_K (1 - x_map s))) t = (xp t / 4) * F_K (1 - x_map t) := by
      intro t ht
      have hxt := x_map_mem_Ioo (by linarith [ht.1]) ht.2
      have hDu : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1,
          D_op (fun r => F_K (1 - x_map r)) s = Dx (fun r => F_K (1 - r)) (x_map s) := by
        intro s hs
        have hxs := x_map_mem_Ioo (by linarith [hs.1]) hs.2
        exact D_op_comp_x_map (by linarith [hs.1]) hs.2
          (hasDerivAt_F_K_one_sub hxs.1 hxs.2).differentiableAt
      have hev : D_op (fun r => F_K (1 - x_map r)) =ᶠ[𝓝 t] fun s => Dx (fun r => F_K (1 - r)) (x_map s) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hDu s hs
      have hd : HasDerivAt (fun s => Dx (fun r => F_K (1 - r)) (x_map s))
          ((F_K (1 - x_map t) / 4) * (2 / (2 - t) ^ 2)) t :=
        (hasDerivAt_Dx_F_K_one_sub hxt.1 hxt.2).comp t (hasDerivAt_x_map (by linarith [ht.2]))
      dsimp [D_op, xp]
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      ring
    have hu_ana : AnalyticOnNhd ℝ (fun s => F_K (1 - x_map s)) (Set.Ioo (1 / 2) 1) := by
      intro s hs
      have hxs : 1 - x_map s ∈ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, 𝒰               ]
        dsimp [x_map]
        have h2s : 0 < 2 - s := by linarith [hs.2]
        have h1m : 1 - s / (2 - s) = 2 * (1 - s) / (2 - s) := by field_simp [h2s.ne']; ring
        rw [h1m, abs_div, abs_of_pos h2s, div_lt_one h2s, abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      have h1m_ana : AnalyticAt ℝ (fun r => 1 - x_map r) s :=
        analyticAt_const.sub (x_map_analytic (fun r hr => by linarith [hr.2]) s hs)
      exact AnalyticAt.comp (g := F_K) (f := fun r => 1 - x_map r)
        (F_K_analyticOn (1 - x_map s) hxs) h1m_ana
    have hL := (L_op_sq_of_D2_eq isOpen_Ioo hu_ana (fun s hs => by linarith [hs.2]) hD2 hz).2
    exact ODE_res_of_L_op (F_K_one_sub_x_map_sq_analytic z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (by linarith [hz.1]) hz.2.ne (by linarith [hz.2]) hL
  have hODE_on_Ioo : ∀ z ∈ Set.Ioo (1 / 2 : ℝ) 1, ODE_res diff z = 0 := by
    intro z hz
    have h1 := F_sum_analytic z ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h2 := F_K_one_sub_x_map_sq_analytic z ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [ODE_res_sub h1 h2, ODE_res_F_sum_Ioo hz.1 hz.2, hFK_ode z hz, sub_zero]
  have hODE_ana : AnalyticOnNhd ℝ (ODE_res diff) U := analyticOnNhd_ODE_res hdiff_ana
  have hev_34 : ODE_res diff =ᶠ[𝓝 (3 / 4 : ℝ)] 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)] with z hz
    exact hODE_on_Ioo z hz
  have hODE_U : ∀ z ∈ U, ODE_res diff z = 0 := fun z hz =>
    hODE_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
      (by norm_num [U] : (3 / 4 : ℝ) ∈ U) hev_34 hz
  have h1 : diff 1 = 0 := by
    have ha1 : a_fn 1 = 0 := by simp [a_fn]
    have hx1 : 1 - x_map 1 = 0 := by norm_num [x_map]
    dsimp [diff]
    rw [F_sum_eq_S_f (by norm_num) (by norm_num), ha1, hx1, S_f_eq (by norm_num), F_K_zero]
    rw [tsum_eq_single 0 (fun i hi => by simp [hi])]
    norm_num [c_f]
  have hzero := ODE_res_uniqueness isOpen_Ioo isPreconnected_Ioo (by norm_num [U] : (1 : ℝ) ∈ U)
    (Or.inr rfl) hdiff_ana h1 hODE_U
  intro z hz
  dsimp [diff] at hzero
  linarith [hzero z hz]

private lemma bracket_F_sum_G_sum_half :
    bracket F_sum G_sum (1 / 2) = 1 / Real.pi ^ 2 := by
  let f := fun z => F_K (1 - x_map z) ^ 2 / 2
  let g := fun z => F_K (x_map z) ^ 2
  have hf_ev : F_sum =ᶠ[𝓝 (1 / 2 : ℝ)] f := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 11 / 10)] with z hz
    exact F_sum_eq_F_K_one_sub_sq z hz
  have hg_ev : G_sum =ᶠ[𝓝 (1 / 2 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 5 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 5)] with z hz
    exact G_sum_eq_F_K_sq z hz
  have hDf_ev : D_op F_sum =ᶠ[𝓝 (1 / 2 : ℝ)] D_op f := by
    filter_upwards [hf_ev.eventuallyEq_nhds] with z hz
    dsimp [D_op]
    rw [hz.deriv_eq]
  have hDg_ev : D_op G_sum =ᶠ[𝓝 (1 / 2 : ℝ)] D_op g := by
    filter_upwards [hg_ev.eventuallyEq_nhds] with z hz
    dsimp [D_op]
    rw [hz.deriv_eq]
  have hbr : bracket F_sum G_sum (1 / 2) = bracket f g (1 / 2) := by
    dsimp [bracket]
    rw [hf_ev.self_of_nhds, hg_ev.self_of_nhds]
    rw [show D_op F_sum (1 / 2) = D_op f (1 / 2) from hDf_ev.self_of_nhds]
    rw [show D_op G_sum (1 / 2) = D_op g (1 / 2) from hDg_ev.self_of_nhds]
    rw [show D_op (D_op F_sum) (1 / 2) = D_op (D_op f) (1 / 2) by
      dsimp [D_op]; rw [hDf_ev.deriv_eq]]
    rw [show D_op (D_op G_sum) (1 / 2) = D_op (D_op g) (1 / 2) by
      dsimp [D_op]; rw [hDg_ev.deriv_eq]]
  rw [hbr]
  exact bracket_F_K_eq (by norm_num) (by norm_num)

end Part3

section Part4

private noncomputable def da_fn (z : ℝ) : ℝ := -2 * (1 - 2 * (1 - z) ^ 2) / (2 - z)

private noncomputable def db_fn (z : ℝ) : ℝ := (2 - 3 * z) / (2 - z)

private lemma a_fn_hasDerivAt (z : ℝ) :
    HasDerivAt a_fn (-8 * (1 - z) * (1 - 2 * (1 - z) ^ 2)) z := by
  have ha_poly : ∀ t : ℝ, a_fn t = 8 * t - 20 * t ^ 2 + 16 * t ^ 3 - 4 * t ^ 4 := by
    intro t; dsimp [a_fn]; ring
  have h1 := (((hasDerivAt_id z).const_mul 8).sub ((hasDerivAt_pow 2 z).const_mul 20)).add
    ((hasDerivAt_pow 3 z).const_mul 16) |>.sub ((hasDerivAt_pow 4 z).const_mul 4)
  have hfn : (fun s : ℝ => 8 * s - 20 * s ^ 2 + 16 * s ^ 3 - 4 * s ^ 4) = a_fn := by
    ext s; exact (ha_poly s).symm
  change HasDerivAt (fun s : ℝ => 8 * s - 20 * s ^ 2 + 16 * s ^ 3 - 4 * s ^ 4) _ z at h1
  rw [hfn] at h1
  exact h1.congr_deriv (by push_cast; ring)

private lemma b_fn_hasDerivAt {z : ℝ} (hz2 : z ≠ 2) :
    HasDerivAt b_fn (8 * (2 - 3 * z) / (2 - z) ^ 3) z := by
  have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr hz2.symm
  have hn : HasDerivAt (fun t : ℝ => 8 * t * (1 - t)) (8 * (1 - 2 * z)) z :=
    (((hasDerivAt_id z).const_mul 8).mul ((hasDerivAt_id z).const_sub 1)).congr_deriv (by dsimp; ring)
  have hd : HasDerivAt (fun t : ℝ => (2 - t) ^ 2) (-2 * (2 - z)) z :=
    (((hasDerivAt_id z).const_sub 2).pow 2).congr_deriv (by dsimp; ring)
  have hdiv := hn.div hd (pow_ne_zero 2 h2z)
  change HasDerivAt b_fn _ z at hdiv
  refine hdiv.congr_deriv ?_
  field_simp [h2z]; ring

private lemma f_term_analytic (i : ℕ) : AnalyticOnNhd ℝ (f_term i) (Set.Iio 2) := by
  intro z _
  unfold f_term a_fn
  exact (((analyticAt_const.sub (analyticAt_id.div analyticAt_const (by norm_num))).mul
    analyticAt_const).mul
    ((((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)).mul
      ((analyticAt_const.sub analyticAt_id).pow 2)).pow i))

private lemma g_term_analytic (j : ℕ) : AnalyticOnNhd ℝ (g_term j) (Set.Iio 2) := by
  intro z hz
  have h2z : (2 - z) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [𝒳.mp           hz])
  unfold g_term b_fn
  exact analyticAt_const.mul ((((analyticAt_const.mul analyticAt_id).mul
    (analyticAt_const.sub analyticAt_id)).div
    ((analyticAt_const.sub analyticAt_id).pow 2) h2z).pow j)

private lemma D_op_bracket {f g : ℝ → ℝ} {z : ℝ} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z)
    (hz2 : z ≠ 2) :
    D_op (bracket f g) z = L_op f z * g z + f z * L_op g z := by
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := fun t =>
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv (by dsimp; ring)
  have hD_ana : ∀ h : ℝ → ℝ, AnalyticAt ℝ h z → AnalyticAt ℝ (D_op h) z := fun h hh =>
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul hh.deriv
  have hDf := hD_ana f hf
  have hDg := hD_ana g hg
  have hDDf := hD_ana (D_op f) hDf
  have hDDg := hD_ana (D_op g) hDg
  have hxp_ana : AnalyticAt ℝ xp z := by
    unfold xp
    exact ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)).div
      ((analyticAt_const.sub analyticAt_id).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hz2.symm))
  have h1 := hDDf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt
  have h2 := hDf.differentiableAt.hasDerivAt.mul hDg.differentiableAt.hasDerivAt
  have h3 := hf.differentiableAt.hasDerivAt.mul hDDg.differentiableAt.hasDerivAt
  have h4 := (hxp_ana.differentiableAt.hasDerivAt.mul hf.differentiableAt.hasDerivAt).mul
    hg.differentiableAt.hasDerivAt
  have hbr := ((h1.sub h2).add h3).sub h4
  change HasDerivAt (bracket f g) _ z at hbr
  rw [show D_op (bracket f g) z = z * (1 - z) * deriv (bracket f g) z from rfl, hbr.deriv]
  dsimp [L_op, D_op]
  ring

private lemma D_op_mul_pow_a (i : ℕ) {P : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hP : AnalyticOnNhd ℝ P U) (h2 : ∀ z ∈ U, z ≠ 2) :
    ∀ z ∈ U, D_op (fun t => P t * a_fn t ^ i) z = (D_op P z + (i : ℝ) * P z * da_fn z) * a_fn z ^ i := by
  intro z hz
  have hd_P := (hP z hz).differentiableAt.hasDerivAt
  have hd_a : HasDerivAt (fun t => a_fn t ^ i) ((i : ℝ) * a_fn z ^ (i - 1) * (-8 * (1 - z) * (1 - 2 * (1 - z) ^ 2))) z :=
    (a_fn_hasDerivAt z).pow i
  have hd := hd_P.mul hd_a
  change HasDerivAt (fun t => P t * a_fn t ^ i) _ z at hd
  rw [show D_op (fun t => P t * a_fn t ^ i) z = z * (1 - z) * deriv (fun t => P t * a_fn t ^ i) z from rfl, hd.deriv]
  have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr (h2 z hz).symm
  cases i with
  | zero =>
    simp [D_op]
  | succ n =>
    simp only [𝓇                 ]
    dsimp [D_op, da_fn, a_fn]
    rw [pow_succ]
    field_simp [h2z]
    push_cast
    ring

private lemma D_op_mul_pow_b (j : ℕ) {Q : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hQ : AnalyticOnNhd ℝ Q U) (h2 : ∀ z ∈ U, z ≠ 2) :
    ∀ z ∈ U, D_op (fun t => Q t * b_fn t ^ j) z = (D_op Q z + (j : ℝ) * Q z * db_fn z) * b_fn z ^ j := by
  intro z hz
  have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr (h2 z hz).symm
  have hd_Q := (hQ z hz).differentiableAt.hasDerivAt
  have hd_b : HasDerivAt (fun t => b_fn t ^ j) ((j : ℝ) * b_fn z ^ (j - 1) * (8 * (2 - 3 * z) / (2 - z) ^ 3)) z :=
    (b_fn_hasDerivAt (h2 z hz)).pow j
  have hd := hd_Q.mul hd_b
  change HasDerivAt (fun t => Q t * b_fn t ^ j) _ z at hd
  rw [show D_op (fun t => Q t * b_fn t ^ j) z = z * (1 - z) * deriv (fun t => Q t * b_fn t ^ j) z from rfl, hd.deriv]
  cases j with
  | zero =>
    simp [D_op]
  | succ n =>
    simp only [𝓇                 ]
    dsimp [D_op, db_fn, b_fn]
    rw [pow_succ]
    field_simp [h2z]

private lemma L_op_f_term (i : ℕ) {z : ℝ} (hz2 : z < 2) :
    L_op (f_term i) z =
      (-8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) *
        ((i : ℝ) ^ 3 * f_term i z - (i + 1 : ℝ) ^ 3 * f_term (i + 1) z) := by
  let P0 : ℝ → ℝ := fun t => c_f i * (1 - t / 2)
  let P1 : ℝ → ℝ := fun t => D_op P0 t + (i : ℝ) * P0 t * da_fn t
  let P2 : ℝ → ℝ := fun t => D_op P1 t + (i : ℝ) * P1 t * da_fn t
  let P3 : ℝ → ℝ := fun t => D_op P2 t + (i : ℝ) * P2 t * da_fn t
  have hP0_ana : AnalyticOnNhd ℝ P0 (Set.Iio 2) := fun t _ =>
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.div analyticAt_const (by norm_num)))
  have hda_ana : AnalyticOnNhd ℝ da_fn (Set.Iio 2) := fun t ht => by
    unfold da_fn
    exact (analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul
      ((analyticAt_const.sub analyticAt_id).pow 2)))).div
      (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (ne_of_lt (𝒳.mp           ht)).symm)
  have hD_ana : ∀ Q : ℝ → ℝ, AnalyticOnNhd ℝ Q (Set.Iio 2) →
      AnalyticOnNhd ℝ (D_op Q) (Set.Iio 2) := fun Q hQ t ht =>
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul (hQ t ht).deriv
  have hP1_ana : AnalyticOnNhd ℝ P1 (Set.Iio 2) := fun t ht =>
    (hD_ana P0 hP0_ana t ht).add ((analyticAt_const.mul (hP0_ana t ht)).mul (hda_ana t ht))
  have hP2_ana : AnalyticOnNhd ℝ P2 (Set.Iio 2) := fun t ht =>
    (hD_ana P1 hP1_ana t ht).add ((analyticAt_const.mul (hP1_ana t ht)).mul (hda_ana t ht))
  have hf_eq : ∀ t : ℝ, f_term i t = P0 t * a_fn t ^ i := fun t => by dsimp [f_term, P0]; ring
  have hD1_eq : ∀ t ∈ Set.Iio (2 : ℝ), D_op (f_term i) t = P1 t * a_fn t ^ i := by
    intro t ht
    have h1 := D_op_mul_pow_a i isOpen_Iio hP0_ana (fun s hs => ne_of_lt (𝒳.mp           hs)) t ht
    rw [show (fun s => P0 s * a_fn s ^ i) = f_term i from (funext hf_eq).symm] at h1
    exact h1
  have hD2_eq : ∀ t ∈ Set.Iio (2 : ℝ), D_op (D_op (f_term i)) t = P2 t * a_fn t ^ i := by
    intro t ht
    have hev : D_op (f_term i) =ᶠ[𝓝 t] fun s => P1 s * a_fn s ^ i := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs; exact hD1_eq s hs
    have h1 := D_op_mul_pow_a i isOpen_Iio hP1_ana (fun s hs => ne_of_lt (𝒳.mp           hs)) t ht
    rw [show D_op (D_op (f_term i)) t = t * (1 - t) * deriv (D_op (f_term i)) t from rfl, hev.deriv_eq]
    exact h1
  have hD3_z : D_op (D_op (D_op (f_term i))) z = P3 z * a_fn z ^ i := by
    have hev : D_op (D_op (f_term i)) =ᶠ[𝓝 z] fun s => P2 s * a_fn s ^ i := by
      filter_upwards [isOpen_Iio.mem_nhds hz2] with s hs; exact hD2_eq s hs
    have h1 := D_op_mul_pow_a i isOpen_Iio hP2_ana (fun s hs => ne_of_lt (𝒳.mp           hs)) z hz2
    rw [show D_op (D_op (D_op (f_term i))) z = z * (1 - z) * deriv (D_op (D_op (f_term i))) z from rfl,
      hev.deriv_eq]
    exact h1
  have hP0_d : ∀ t : ℝ, D_op P0 t = c_f i * (-t * (1 - t) / 2) := fun t => by
    have hd := (((hasDerivAt_id t).div_const 2).const_sub 1).const_mul (c_f i)
    change HasDerivAt P0 _ t at hd
    dsimp [D_op]; rw [hd.deriv]; ring
  let R1 : ℝ → ℝ := fun t => c_f i * (-t * (1 - t) / 2 - (i : ℝ) * (1 - 2 * (1 - t) ^ 2))
  have hP1_eq : ∀ t ∈ Set.Iio (2 : ℝ), P1 t = R1 t := fun t ht => by
    have h2t : 2 - t ≠ 0 := by linarith [𝒳.mp           ht]
    dsimp [P1, R1, P0, da_fn]; rw [hP0_d t]; field_simp [h2t]; ring
  have hR1_d : ∀ t : ℝ, HasDerivAt R1
      (c_f i * (-(1 - 2 * t) / 2 - 4 * (i : ℝ) * (1 - t))) t := by
    intro t
    have hA : HasDerivAt (fun s : ℝ => -s * (1 - s) / 2) (-(1 - 2 * t) / 2) t :=
      (((hasDerivAt_id t).neg.mul ((hasDerivAt_id t).const_sub 1)).div_const 2).congr_deriv (by dsimp; ring)
    have hB : HasDerivAt (fun s : ℝ => 1 - 2 * (1 - s) ^ 2) (4 * (1 - t)) t :=
      (((((hasDerivAt_id t).const_sub 1).pow 2).const_mul 2).const_sub 1).congr_deriv (by dsimp; ring)
    exact ((hA.sub (hB.const_mul (i : ℝ))).const_mul (c_f i)).congr_deriv (by ring)
  let N2 : ℝ → ℝ := fun t =>
    (2 - t) * t * (1 - t) * (-(1 - 2 * t) / 2 - 4 * (i : ℝ) * (1 - t)) -
      2 * (i : ℝ) * (1 - 2 * (1 - t) ^ 2) * (-t * (1 - t) / 2 - (i : ℝ) * (1 - 2 * (1 - t) ^ 2))
  let R2 : ℝ → ℝ := fun t => c_f i * N2 t / (2 - t)
  have hP2_eq : ∀ t ∈ Set.Iio (2 : ℝ), P2 t = R2 t := by
    intro t ht
    have h2t : 2 - t ≠ 0 := by linarith [𝒳.mp           ht]
    have hev : P1 =ᶠ[𝓝 t] R1 := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs; exact hP1_eq s hs
    have hDP1 : D_op P1 t = t * (1 - t) * (c_f i * (-(1 - 2 * t) / 2 - 4 * (i : ℝ) * (1 - t))) := by
      rw [show D_op P1 t = t * (1 - t) * deriv P1 t from rfl, hev.deriv_eq, (hR1_d t).deriv]
    dsimp [P2, R2, N2]; rw [hDP1, hP1_eq t ht]; dsimp [R1, da_fn]; field_simp [h2t]; ring
  have hN2_d : ∀ t : ℝ, HasDerivAt N2
      (((2 - t) * (1 - t) + (2 - t) * t * (-1) - t * (1 - t)) *
          (-(1 - 2 * t) / 2 - 4 * (i : ℝ) * (1 - t)) +
        (2 - t) * t * (1 - t) * (1 + 4 * (i : ℝ)) -
        (8 * (i : ℝ) * (1 - t) * (-t * (1 - t) / 2 - (i : ℝ) * (1 - 2 * (1 - t) ^ 2)) +
          2 * (i : ℝ) * (1 - 2 * (1 - t) ^ 2) * (-(1 - 2 * t) / 2 - 4 * (i : ℝ) * (1 - t)))) t := by
    intro t
    have hA1 : HasDerivAt (fun s : ℝ => (2 - s) * s * (1 - s))
        ((-1) * t * (1 - t) + (2 - t) * (1 - t) + (2 - t) * t * (-1)) t := by
      have h2m : HasDerivAt (fun s : ℝ => (2 - s) * s) (-t + (2 - t)) t :=
        (((hasDerivAt_id t).const_sub 2).mul (hasDerivAt_id t)).congr_deriv (by dsimp; ring)
      exact (h2m.mul ((hasDerivAt_id t).const_sub 1)).congr_deriv (by dsimp; ring)
    have hA2 : HasDerivAt (fun s : ℝ => -(1 - 2 * s) / 2 - 4 * (i : ℝ) * (1 - s))
        (1 + 4 * (i : ℝ)) t := by
      have ha : HasDerivAt (fun s : ℝ => -(1 - 2 * s) / 2) 1 t :=
        ((((((hasDerivAt_id t).const_mul 2).const_sub 1).neg).div_const 2)).congr_deriv (by ring)
      have hb : HasDerivAt (fun s : ℝ => 4 * (i : ℝ) * (1 - s)) (-4 * (i : ℝ)) t :=
        (((hasDerivAt_id t).const_sub 1).const_mul (4 * (i : ℝ))).congr_deriv (by ring)
      exact (ha.sub hb).congr_deriv (by ring)
    have hB1 : HasDerivAt (fun s : ℝ => 2 * (i : ℝ) * (1 - 2 * (1 - s) ^ 2))
        (8 * (i : ℝ) * (1 - t)) t :=
      ((((((hasDerivAt_id t).const_sub 1).pow 2).const_mul 2).const_sub 1).const_mul
        (2 * (i : ℝ))).congr_deriv (by dsimp; ring)
    have hB2 : HasDerivAt (fun s : ℝ => -s * (1 - s) / 2 - (i : ℝ) * (1 - 2 * (1 - s) ^ 2))
        (-(1 - 2 * t) / 2 - 4 * (i : ℝ) * (1 - t)) t := by
      have ha : HasDerivAt (fun s : ℝ => -s * (1 - s) / 2) (-(1 - 2 * t) / 2) t :=
        (((hasDerivAt_id t).neg.mul ((hasDerivAt_id t).const_sub 1)).div_const 2).congr_deriv (by dsimp; ring)
      have hb : HasDerivAt (fun s : ℝ => (i : ℝ) * (1 - 2 * (1 - s) ^ 2)) (4 * (i : ℝ) * (1 - t)) t :=
        (((((hasDerivAt_id t).const_sub 1).pow 2).const_mul 2).const_sub 1).const_mul (i : ℝ) |>.congr_deriv (by dsimp; ring)
      exact ha.sub hb
    exact ((hA1.mul hA2).sub (hB1.mul hB2)).congr_deriv (by ring)
  have h2z : 2 - z ≠ 0 := by linarith
  have hDP2_z : D_op P2 z = z * (1 - z) *
      ((c_f i * deriv N2 z * (2 - z) + c_f i * N2 z) / (2 - z) ^ 2) := by
    have hev : P2 =ᶠ[𝓝 z] R2 := by
      filter_upwards [isOpen_Iio.mem_nhds hz2] with s hs; exact hP2_eq s hs
    have hnum : HasDerivAt (fun s => c_f i * N2 s) (c_f i * deriv N2 z) z :=
      ((hN2_d z).const_mul (c_f i)).congr_deriv (by rw [(hN2_d z).deriv])
    have hden : HasDerivAt (fun s : ℝ => 2 - s) (-1) z :=
      ((hasDerivAt_id z).const_sub 2).congr_deriv (by ring)
    have hdiv := hnum.div hden h2z
    change HasDerivAt R2 _ z at hdiv
    rw [show D_op P2 z = z * (1 - z) * deriv P2 z from rfl, hev.deriv_eq, hdiv.deriv]
    ring
  dsimp [L_op]
  rw [hD3_z, hD1_eq z hz2, hf_eq z, D_op_xp_eq (ne_of_lt hz2)]
  dsimp [P3]
  rw [hDP2_z, hP2_eq z hz2, hP1_eq z hz2, (hN2_d z).deriv]
  dsimp [R2, N2, R1, P0, da_fn, xp]
  rw [show (i + 1 : ℝ) ^ 3 * f_term (i + 1) z =
      ((i + 1 : ℝ) ^ 3 * c_f (i + 1)) * ((1 - z / 2) * a_fn z ^ (i + 1)) by dsimp [f_term]; ring]
  rw [c_f_succ_rel i]
  rw [pow_succ _ i]
  dsimp [a_fn]
  field_simp [h2z]
  ring

private lemma L_op_g_term (j : ℕ) {z : ℝ} (hz2 : z < 2) :
    L_op (g_term j) z =
      ((2 - 3 * z) / (2 - z)) *
        ((j : ℝ) ^ 3 * g_term j z - (j + 1 : ℝ) ^ 3 * g_term (j + 1) z) := by
  let Q0 : ℝ → ℝ := fun _ => c_g j
  let Q1 : ℝ → ℝ := fun t => D_op Q0 t + (j : ℝ) * Q0 t * db_fn t
  let Q2 : ℝ → ℝ := fun t => D_op Q1 t + (j : ℝ) * Q1 t * db_fn t
  let Q3 : ℝ → ℝ := fun t => D_op Q2 t + (j : ℝ) * Q2 t * db_fn t
  have hQ0_ana : AnalyticOnNhd ℝ Q0 (Set.Iio 2) := fun _ _ => analyticAt_const
  have hdb_ana : AnalyticOnNhd ℝ db_fn (Set.Iio 2) := fun t ht => by
    unfold db_fn
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (ne_of_lt (𝒳.mp           ht)).symm)
  have hD_ana : ∀ Q : ℝ → ℝ, AnalyticOnNhd ℝ Q (Set.Iio 2) →
      AnalyticOnNhd ℝ (D_op Q) (Set.Iio 2) := fun Q hQ t ht =>
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul (hQ t ht).deriv
  have hQ1_ana : AnalyticOnNhd ℝ Q1 (Set.Iio 2) := fun t ht =>
    (hD_ana Q0 hQ0_ana t ht).add ((analyticAt_const.mul (hQ0_ana t ht)).mul (hdb_ana t ht))
  have hQ2_ana : AnalyticOnNhd ℝ Q2 (Set.Iio 2) := fun t ht =>
    (hD_ana Q1 hQ1_ana t ht).add ((analyticAt_const.mul (hQ1_ana t ht)).mul (hdb_ana t ht))
  have hg_eq : ∀ t : ℝ, g_term j t = Q0 t * b_fn t ^ j := fun _ => rfl
  have hD1_eq : ∀ t ∈ Set.Iio (2 : ℝ), D_op (g_term j) t = Q1 t * b_fn t ^ j := by
    intro t ht
    have h1 := D_op_mul_pow_b j isOpen_Iio hQ0_ana (fun s hs => ne_of_lt (𝒳.mp           hs)) t ht
    rw [show (fun s => Q0 s * b_fn s ^ j) = g_term j from (funext hg_eq).symm] at h1
    exact h1
  have hD2_eq : ∀ t ∈ Set.Iio (2 : ℝ), D_op (D_op (g_term j)) t = Q2 t * b_fn t ^ j := by
    intro t ht
    have hev : D_op (g_term j) =ᶠ[𝓝 t] fun s => Q1 s * b_fn s ^ j := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs; exact hD1_eq s hs
    have h1 := D_op_mul_pow_b j isOpen_Iio hQ1_ana (fun s hs => ne_of_lt (𝒳.mp           hs)) t ht
    rw [show D_op (D_op (g_term j)) t = t * (1 - t) * deriv (D_op (g_term j)) t from rfl, hev.deriv_eq]
    exact h1
  have hD3_z : D_op (D_op (D_op (g_term j))) z = Q3 z * b_fn z ^ j := by
    have hev : D_op (D_op (g_term j)) =ᶠ[𝓝 z] fun s => Q2 s * b_fn s ^ j := by
      filter_upwards [isOpen_Iio.mem_nhds hz2] with s hs; exact hD2_eq s hs
    have h1 := D_op_mul_pow_b j isOpen_Iio hQ2_ana (fun s hs => ne_of_lt (𝒳.mp           hs)) z hz2
    rw [show D_op (D_op (D_op (g_term j))) z = z * (1 - z) * deriv (D_op (D_op (g_term j))) z from rfl,
      hev.deriv_eq]
    exact h1
  have hQ0_d : ∀ t : ℝ, D_op Q0 t = 0 := fun t => by simp [D_op, Q0]
  let S1 : ℝ → ℝ := fun t => c_g j * (j : ℝ) * (2 - 3 * t) / (2 - t)
  have hQ1_eq : ∀ t ∈ Set.Iio (2 : ℝ), Q1 t = S1 t := fun t _ => by
    dsimp [Q1, S1, Q0, db_fn]; rw [hQ0_d t]; ring
  have hS1_d : ∀ t ∈ Set.Iio (2 : ℝ), HasDerivAt S1 (-4 * c_g j * (j : ℝ) / (2 - t) ^ 2) t := by
    intro t ht
    have h2t : 2 - t ≠ 0 := by linarith [𝒳.mp           ht]
    have hn : HasDerivAt (fun s : ℝ => c_g j * (j : ℝ) * (2 - 3 * s)) (-3 * c_g j * (j : ℝ)) t :=
      ((((hasDerivAt_id t).const_mul 3).const_sub 2).const_mul (c_g j * (j : ℝ))).congr_deriv (by ring)
    have hd : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := ((hasDerivAt_id t).const_sub 2).congr_deriv (by ring)
    have hdiv := hn.div hd h2t
    change HasDerivAt S1 _ t at hdiv
    refine hdiv.congr_deriv ?_; field_simp [h2t]; ring
  let M2 : ℝ → ℝ := fun t => -4 * (j : ℝ) * t * (1 - t) + (j : ℝ) ^ 2 * (2 - 3 * t) ^ 2
  let S2 : ℝ → ℝ := fun t => c_g j * M2 t / (2 - t) ^ 2
  have hQ2_eq : ∀ t ∈ Set.Iio (2 : ℝ), Q2 t = S2 t := by
    intro t ht
    have h2t : 2 - t ≠ 0 := by linarith [𝒳.mp           ht]
    have hev : Q1 =ᶠ[𝓝 t] S1 := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs; exact hQ1_eq s hs
    have hDQ1 : D_op Q1 t = t * (1 - t) * (-4 * c_g j * (j : ℝ) / (2 - t) ^ 2) := by
      rw [show D_op Q1 t = t * (1 - t) * deriv Q1 t from rfl, hev.deriv_eq, (hS1_d t ht).deriv]
    dsimp [Q2, S2, M2]; rw [hDQ1, hQ1_eq t ht]; dsimp [S1, db_fn]; field_simp [h2t]
  have hM2_d : ∀ t : ℝ, HasDerivAt M2
      (-4 * (j : ℝ) * (1 - 2 * t) - 6 * (j : ℝ) ^ 2 * (2 - 3 * t)) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ => -4 * (j : ℝ) * s * (1 - s)) (-4 * (j : ℝ) * (1 - 2 * t)) t :=
      (((hasDerivAt_id t).const_mul (-4 * (j : ℝ))).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv
        (by dsimp; ring)
    have hb : HasDerivAt (fun s : ℝ => (j : ℝ) ^ 2 * (2 - 3 * s) ^ 2)
        (-6 * (j : ℝ) ^ 2 * (2 - 3 * t)) t :=
      (((((hasDerivAt_id t).const_mul 3).const_sub 2).pow 2).const_mul ((j : ℝ) ^ 2)).congr_deriv
        (by dsimp; push_cast; ring)
    exact (ha.add hb).congr_deriv (by ring)
  have h2z : 2 - z ≠ 0 := by linarith
  have hDQ2_z : D_op Q2 z = z * (1 - z) *
      ((c_g j * deriv M2 z * (2 - z) ^ 2 + 2 * (2 - z) * c_g j * M2 z) / (2 - z) ^ 4) := by
    have hev : Q2 =ᶠ[𝓝 z] S2 := by
      filter_upwards [isOpen_Iio.mem_nhds hz2] with s hs; exact hQ2_eq s hs
    have hnum : HasDerivAt (fun s => c_g j * M2 s) (c_g j * deriv M2 z) z :=
      ((hM2_d z).const_mul (c_g j)).congr_deriv (by rw [(hM2_d z).deriv])
    have hden : HasDerivAt (fun s : ℝ => (2 - s) ^ 2) (-2 * (2 - z)) z :=
      (((hasDerivAt_id z).const_sub 2).pow 2).congr_deriv (by dsimp; ring)
    have hdiv := hnum.div hden (pow_ne_zero 2 h2z)
    change HasDerivAt S2 _ z at hdiv
    rw [show D_op Q2 z = z * (1 - z) * deriv Q2 z from rfl, hev.deriv_eq, hdiv.deriv]
    field_simp [h2z]; ring
  dsimp [L_op]
  rw [hD3_z, hD1_eq z hz2, hg_eq z, D_op_xp_eq (ne_of_lt hz2)]
  dsimp [Q3]
  rw [hDQ2_z, hQ2_eq z hz2, hQ1_eq z hz2, (hM2_d z).deriv]
  dsimp [S2, M2, S1, Q0, db_fn, xp]
  rw [show (j + 1 : ℝ) ^ 3 * g_term (j + 1) z =
      ((j + 1 : ℝ) ^ 3 * c_g (j + 1)) * b_fn z ^ (j + 1) by dsimp [g_term]; ring]
  rw [c_g_succ_rel j]
  rw [pow_succ _ j]
  dsimp [b_fn]
  field_simp [h2z]
  ring

private lemma D_op_add {f g : ℝ → ℝ} {z : ℝ} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    D_op (fun t => f t + g t) z = D_op f z + D_op g z := by
  have hd := hf.differentiableAt.hasDerivAt.add hg.differentiableAt.hasDerivAt
  change HasDerivAt (fun t => f t + g t) _ z at hd
  dsimp [D_op]; rw [hd.deriv]; ring

private lemma L_op_add {f g : ℝ → ℝ} {z : ℝ} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    L_op (fun t => f t + g t) z = L_op f z + L_op g z := by
  have hD_ana : ∀ h : ℝ → ℝ, AnalyticAt ℝ h z → AnalyticAt ℝ (D_op h) z := fun h hh =>
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul hh.deriv
  have hD1 : D_op (fun t => f t + g t) =ᶠ[𝓝 z] fun t => D_op f t + D_op g t := by
    rcases (hf.add hg).exists_ball_analyticOnNhd with ⟨r1, hr1, hU1⟩
    rcases hf.exists_ball_analyticOnNhd with ⟨rf, hrf, hUf⟩
    rcases hg.exists_ball_analyticOnNhd with ⟨rg, hrg, hUg⟩
    filter_upwards [Metric.ball_mem_nhds z (lt_min hr1 (lt_min hrf hrg))] with t ht
    have htf := hUf t (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_of_right_le (min_le_left _ _)))
    have htg := hUg t (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_of_right_le (min_le_right _ _)))
    exact D_op_add htf htg
  have hD2 : D_op (D_op (fun t => f t + g t)) =ᶠ[𝓝 z]
      fun t => D_op (D_op f) t + D_op (D_op g) t := by
    have hDf := hD_ana f hf
    have hDg := hD_ana g hg
    rcases hDf.exists_ball_analyticOnNhd with ⟨rf, hrf, hUf⟩
    rcases hDg.exists_ball_analyticOnNhd with ⟨rg, hrg, hUg⟩
    filter_upwards [hD1.eventuallyEq_nhds,
      Metric.ball_mem_nhds z (lt_min hrf hrg)] with t h1 ht
    have htf := hUf t (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
    have htg := hUg t (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
    rw [show D_op (D_op (fun s => f s + g s)) t = t * (1 - t) * deriv (D_op (fun s => f s + g s)) t from rfl,
      h1.deriv_eq]
    exact D_op_add htf htg
  have hD3 : D_op (D_op (D_op (fun t => f t + g t))) z =
      D_op (D_op (D_op f)) z + D_op (D_op (D_op g)) z := by
    rw [show D_op (D_op (D_op (fun s => f s + g s))) z =
        z * (1 - z) * deriv (D_op (D_op (fun s => f s + g s))) z from rfl, hD2.deriv_eq]
    exact D_op_add (hD_ana _ (hD_ana f hf)) (hD_ana _ (hD_ana g hg))
  dsimp [L_op]
  rw [hD3, D_op_add hf hg]
  ring

private lemma bracket_add_left {f₁ f₂ g : ℝ → ℝ} {z : ℝ}
    (hf₁ : AnalyticAt ℝ f₁ z) (hf₂ : AnalyticAt ℝ f₂ z) :
    bracket (fun t => f₁ t + f₂ t) g z = bracket f₁ g z + bracket f₂ g z := by
  have hD_ana : ∀ h : ℝ → ℝ, AnalyticAt ℝ h z → AnalyticAt ℝ (D_op h) z := fun h hh =>
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul hh.deriv
  have hD1 : D_op (fun t => f₁ t + f₂ t) =ᶠ[𝓝 z] fun t => D_op f₁ t + D_op f₂ t := by
    rcases hf₁.exists_ball_analyticOnNhd with ⟨r1, hr1, hU1⟩
    rcases hf₂.exists_ball_analyticOnNhd with ⟨r2, hr2, hU2⟩
    filter_upwards [Metric.ball_mem_nhds z (lt_min hr1 hr2)] with t ht
    exact D_op_add (hU1 t (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _)))
      (hU2 t (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _)))
  have hD2 : D_op (D_op (fun t => f₁ t + f₂ t)) z = D_op (D_op f₁) z + D_op (D_op f₂) z := by
    rw [show D_op (D_op (fun t => f₁ t + f₂ t)) z =
        z * (1 - z) * deriv (D_op (fun t => f₁ t + f₂ t)) z from rfl, hD1.deriv_eq]
    exact D_op_add (hD_ana f₁ hf₁) (hD_ana f₂ hf₂)
  dsimp [bracket]
  rw [hD2, D_op_add hf₁ hf₂]
  ring

private lemma bracket_add_right {f g₁ g₂ : ℝ → ℝ} {z : ℝ}
    (hg₁ : AnalyticAt ℝ g₁ z) (hg₂ : AnalyticAt ℝ g₂ z) :
    bracket f (fun t => g₁ t + g₂ t) z = bracket f g₁ z + bracket f g₂ z := by
  have hD_ana : ∀ h : ℝ → ℝ, AnalyticAt ℝ h z → AnalyticAt ℝ (D_op h) z := fun h hh =>
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul hh.deriv
  have hD1 : D_op (fun t => g₁ t + g₂ t) =ᶠ[𝓝 z] fun t => D_op g₁ t + D_op g₂ t := by
    rcases hg₁.exists_ball_analyticOnNhd with ⟨r1, hr1, hU1⟩
    rcases hg₂.exists_ball_analyticOnNhd with ⟨r2, hr2, hU2⟩
    filter_upwards [Metric.ball_mem_nhds z (lt_min hr1 hr2)] with t ht
    exact D_op_add (hU1 t (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _)))
      (hU2 t (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _)))
  have hD2 : D_op (D_op (fun t => g₁ t + g₂ t)) z = D_op (D_op g₁) z + D_op (D_op g₂) z := by
    rw [show D_op (D_op (fun t => g₁ t + g₂ t)) z =
        z * (1 - z) * deriv (D_op (fun t => g₁ t + g₂ t)) z from rfl, hD1.deriv_eq]
    exact D_op_add (hD_ana g₁ hg₁) (hD_ana g₂ hg₂)
  dsimp [bracket]
  rw [hD2, D_op_add hg₁ hg₂]
  ring

private lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {z : ℝ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) :
    AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  classical
  induction s using 𝓐                   with
  | empty => simp [analyticAt_const]
  | @insert a s has ih =>
    simp only [𝓊                 has]
    exact (hf a (𝓋                      a s)).add (ih fun i hi => hf i (𝒹                        hi))

private lemma bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) U) {z : ℝ} (hz : z ∈ U) :
    bracket (fun t => ∑ i ∈ s, f i t) g z = ∑ i ∈ s, bracket (f i) g z := by
  classical
  induction s using 𝓐                   generalizing z with
  | empty =>
    have hD0 : D_op (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by ext t; simp [D_op]
    simp [bracket, hD0, D_op]
  | @insert a s has ih =>
    have hf_a : AnalyticAt ℝ (f a) z := hf a (𝓋                      a s) z hz
    have hf_s_z : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z :=
      analyticAt_finset_sum s f fun i hi => hf i (𝒹                        hi) z hz
    simp only [𝓊                 has]
    rw [bracket_add_left hf_a hf_s_z, ih (fun i hi => hf i (𝒹                        hi)) hz]

private lemma bracket_sum_right {ι : Type*} (s : Finset ι) (f : ℝ → ℝ) (g : ι → ℝ → ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hg : ∀ i ∈ s, AnalyticOnNhd ℝ (g i) U) {z : ℝ} (hz : z ∈ U) :
    bracket f (fun t => ∑ i ∈ s, g i t) z = ∑ i ∈ s, bracket f (g i) z := by
  classical
  induction s using 𝓐                   generalizing z with
  | empty =>
    have hD0 : D_op (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by ext t; simp [D_op]
    simp [bracket, hD0, D_op]
  | @insert a s has ih =>
    have hg_a : AnalyticAt ℝ (g a) z := hg a (𝓋                      a s) z hz
    have hg_s_z : AnalyticAt ℝ (fun t => ∑ i ∈ s, g i t) z :=
      analyticAt_finset_sum s g fun i hi => hg i (𝒹                        hi) z hz
    simp only [𝓊                 has]
    rw [bracket_add_right hg_a hg_s_z, ih (fun i hi => hg i (𝒹                        hi)) hz]

private noncomputable def f2m (m : ℕ) (z : ℝ) : ℝ := f_term (2 * m) z + f_term (2 * m + 1) z

private noncomputable def F_M (M : ℕ) (z : ℝ) : ℝ := ∑ i ∈ 𝒜            (2 * M + 2), f_term i z

private noncomputable def G_M (M : ℕ) (z : ℝ) : ℝ := ∑ j ∈ 𝒜            (M + 1), g_term j z

private noncomputable def S_L (M : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ 𝒜            (M + 1), ∑ m ∈ 𝒜            (j + 1), bracket (f2m m) (g_term j) z

private noncomputable def S_R (M : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ 𝒜            M, ∑ m ∈ 𝒶          (j + 1) (M + 1), bracket (f2m m) (g_term j) z

private lemma f2m_analytic (m : ℕ) : AnalyticOnNhd ℝ (f2m m) (Set.Iio 2) := fun z hz =>
  (f_term_analytic (2 * m) z hz).add (f_term_analytic (2 * m + 1) z hz)

private lemma F_M_eq_sum_f2m (M : ℕ) (z : ℝ) :
    F_M M z = ∑ m ∈ 𝒜            (M + 1), f2m m z := by
  induction M with
  | zero =>
    simp [F_M, 𝒴                    , f2m]
  | succ M ih =>
    rw [F_M, show 2 * (M + 1) + 2 = (2 * M + 2) + 2 by omega, 𝒴                    ,
      𝒴                    ]
    dsimp [F_M] at ih
    rw [ih, 𝒴                     (fun m => f2m m z) (M + 1), f2m]
    ring

private lemma S_L_add_S_R (M : ℕ) {z : ℝ} (hz2 : z < 2) :
    S_L M z + S_R M z = bracket (F_M M) (G_M M) z := by
  have hFM_eq : F_M M = fun t => ∑ m ∈ 𝒜            (M + 1), f2m m t := by
    ext t; exact F_M_eq_sum_f2m M t
  rw [hFM_eq]
  have hf_ana : ∀ m ∈ 𝒜            (M + 1), AnalyticOnNhd ℝ (f2m m) (Set.Iio 2) :=
    fun m _ => f2m_analytic m
  have hg_ana : ∀ j ∈ 𝒜            (M + 1), AnalyticOnNhd ℝ (g_term j) (Set.Iio 2) :=
    fun j _ => g_term_analytic j
  rw [bracket_sum_left (𝒜            (M + 1)) f2m (G_M M) isOpen_Iio hf_ana hz2]
  have hr : ∀ m ∈ 𝒜            (M + 1),
      bracket (f2m m) (G_M M) z = ∑ j ∈ 𝒜            (M + 1), bracket (f2m m) (g_term j) z :=
    fun m _ => bracket_sum_right (𝒜            (M + 1)) (f2m m) g_term isOpen_Iio hg_ana hz2
  rw [𝒯                rfl hr]
  rw [𝔊              ]
  dsimp [S_L, S_R]
  rw [𝒴                     (fun j => ∑ m ∈ 𝒜            (j + 1), bracket (f2m m) (g_term j) z) M,
    𝒴                     (fun j => ∑ m ∈ 𝒜            (M + 1), bracket (f2m m) (g_term j) z) M,
    add_right_comm _ _ (∑ j ∈ 𝒜            M, _), ← 𝒸                     ]
  have hsplit : ∀ j ∈ 𝒜            M,
      ∑ m ∈ 𝒜            (j + 1), bracket (f2m m) (g_term j) z +
        ∑ m ∈ 𝒶          (j + 1) (M + 1), bracket (f2m m) (g_term j) z =
      ∑ m ∈ 𝒜            (M + 1), bracket (f2m m) (g_term j) z := by
    intro j hj
    exact 𝔈                            (fun m => bracket (f2m m) (g_term j) z)
      (by have := 𝒲.mp                hj; omega)
  rw [𝒯                rfl hsplit]

private lemma bracket_zero_left_right (f g : ℝ → ℝ) : bracket f g 0 = 0 ∧ bracket f g 1 = 0 := by
  simp [bracket, D_op, xp]

private lemma S_L_zero (M : ℕ) : S_L M 0 = 0 := by
  dsimp [S_L]
  refine 𝓆                  fun j _ => 𝓆                  fun m _ =>
    (bracket_zero_left_right (f2m m) (g_term j)).1

private lemma S_R_one (M : ℕ) : S_R M 1 = 0 := by
  dsimp [S_R]
  refine 𝓆                  fun j _ => 𝓆                  fun m _ =>
    (bracket_zero_left_right (f2m m) (g_term j)).2

private lemma bracket_analytic {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U) (h2 : ∀ z ∈ U, z ≠ 2) :
    AnalyticOnNhd ℝ (bracket f g) U := by
  intro z hz
  have hD_ana : ∀ h : ℝ → ℝ, AnalyticAt ℝ h z → AnalyticAt ℝ (D_op h) z := fun h hh =>
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul hh.deriv
  have hf_z := hf z hz
  have hg_z := hg z hz
  have hDf := hD_ana f hf_z
  have hDg := hD_ana g hg_z
  have hDDf := hD_ana (D_op f) hDf
  have hDDg := hD_ana (D_op g) hDg
  have hxp_ana : AnalyticAt ℝ xp z := by
    unfold xp
    exact ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)).div
      ((analyticAt_const.sub analyticAt_id).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr (h2 z hz).symm))
  exact (((hDDf.mul hg_z).sub (hDf.mul hDg)).add (hf_z.mul hDDg)).sub ((hxp_ana.mul hf_z).mul hg_z)

private lemma S_L_analytic (M : ℕ) : AnalyticOnNhd ℝ (S_L M) (Set.Iio 2) := by
  intro z hz
  have hbr : ∀ j m : ℕ, AnalyticAt ℝ (bracket (f2m m) (g_term j)) z := fun j m =>
    bracket_analytic isOpen_Iio (f2m_analytic m) (g_term_analytic j)
      (fun t ht => ne_of_lt (𝒳.mp           ht)) z hz
  refine analyticAt_finset_sum (𝒜            (M + 1))
    (fun j t => ∑ m ∈ 𝒜            (j + 1), bracket (f2m m) (g_term j) t)
    fun j _ => analyticAt_finset_sum (𝒜            (j + 1))
      (fun m t => bracket (f2m m) (g_term j) t) fun m _ => hbr j m

private lemma D_op_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {U : Set ℝ}
    (_hU : IsOpen U) (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) U) {z : ℝ} (hz : z ∈ U) :
    D_op (fun t => ∑ i ∈ s, f i t) z = ∑ i ∈ s, D_op (f i) z := by
  classical
  induction s using 𝓐                   with
  | empty => simp [D_op]
  | @insert a s has ih =>
    have hfa := hf a (𝓋                      a s) z hz
    have hfs := analyticAt_finset_sum s f fun i hi => hf i (𝒹                        hi) z hz
    have hsum : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact 𝓊                 has
    rw [hsum, D_op_add hfa hfs, 𝓊                 has, ih (fun i hi => hf i (𝒹                        hi))]

private lemma S_R_analytic (M : ℕ) : AnalyticOnNhd ℝ (S_R M) (Set.Iio 2) := by
  intro z hz
  have hbr : ∀ j m : ℕ, AnalyticAt ℝ (bracket (f2m m) (g_term j)) z := fun j m =>
    bracket_analytic isOpen_Iio (f2m_analytic m) (g_term_analytic j)
      (fun t ht => ne_of_lt (𝒳.mp           ht)) z hz
  refine analyticAt_finset_sum (𝒜            M)
    (fun j t => ∑ m ∈ 𝒶          (j + 1) (M + 1), bracket (f2m m) (g_term j) t)
    fun j _ => analyticAt_finset_sum (𝒶          (j + 1) (M + 1))
      (fun m t => bracket (f2m m) (g_term j) t) fun m _ => hbr j m

private lemma sum_swap_le (M : ℕ) (P : ℕ → ℕ → ℝ) :
    (∑ j ∈ 𝒜            (M + 1), ∑ m ∈ 𝒜            (j + 1), P m j) =
      ∑ m ∈ 𝒜            (M + 1), ∑ j ∈ 𝒶          m (M + 1), P m j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [𝒴                    , ih]
    rw [𝒴                     (fun m => ∑ j ∈ 𝒶          m (M + 1 + 1), P m j) (M + 1)]
    have hIco : ∀ m ∈ 𝒜            (M + 1),
        (∑ j ∈ 𝒶          m (M + 1 + 1), P m j) =
          (∑ j ∈ 𝒶          m (M + 1), P m j) + P m (M + 1) := by
      intro m hm
      have hm_le : m ≤ M + 1 := (𝒲.mp                hm).le
      rw [← 𝓁                          (fun j => P m j) hm_le (𝓛           (M + 1))]
      simp [𝓀                     ]
    rw [𝒯                rfl hIco, 𝒸                     , 𝒴                     (fun m => P m (M + 1)) (M + 1)]
    simp [𝓀                     ]
    ring

private lemma sum_swap_lt (M : ℕ) (P : ℕ → ℕ → ℝ) :
    (∑ j ∈ 𝒜            M, ∑ m ∈ 𝒶          (j + 1) (M + 1), P m j) =
      ∑ m ∈ 𝒶          1 (M + 1), ∑ j ∈ 𝒜            m, P m j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [𝒴                    , ← 𝓁                         
      (fun m => ∑ j ∈ 𝒜            m, P m j) (by norm_num : 1 ≤ M + 1) (𝓛           (M + 1))]
    have hIco_step : ∀ j ∈ 𝒜            M,
        (∑ m ∈ 𝒶          (j + 1) (M + 1 + 1), P m j) =
          (∑ m ∈ 𝒶          (j + 1) (M + 1), P m j) + P (M + 1) j := by
      intro j hj
      have hj_le : j + 1 ≤ M + 1 := by have := 𝒲.mp                hj; omega
      rw [← 𝓁                          (fun m => P m j) hj_le (𝓛           (M + 1))]
      simp [𝓀                     ]
    rw [𝒯                rfl hIco_step, 𝒸                     , ih]
    simp only [𝓀                     , 𝓮                   ]
    rw [𝒴                     (fun j => P (M + 1) j) M]
    ring

private lemma a_sq_mul_b_eq (z : ℝ) (hz2 : z ≠ 2) :
    a_fn z ^ 2 * b_fn z = 128 * z ^ 3 * (1 - z) ^ 5 := by
  have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr hz2.symm
  dsimp [a_fn, b_fn]
  field_simp [h2z]
  ring

private lemma L_op_f2m (m : ℕ) {z : ℝ} (hz2 : z < 2) :
    L_op (f2m m) z = (-8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) *
      ((2 * m : ℝ) ^ 3 * f_term (2 * m) z - (2 * m + 2 : ℝ) ^ 3 * f_term (2 * m + 2) z) := by
  have heq : f2m m = fun t => f_term (2 * m) t + f_term (2 * m + 1) t := rfl
  rw [heq, L_op_add (f_term_analytic (2 * m) z hz2) (f_term_analytic (2 * m + 1) z hz2)]
  rw [L_op_f_term (2 * m) hz2, L_op_f_term (2 * m + 1) hz2]
  push_cast
  ring

private lemma I_term_mul_z_1mz (n : ℕ) {z : ℝ} (hz2 : z ≠ 2) :
    I_term n z * (z * (1 - z)) =
      (n : ℝ) ^ 3 * f2m n z * g_term n z * ((2 - 3 * z) / (2 - z)) +
        (2 * n + 2 : ℝ) ^ 3 * f_term (2 * n + 2) z * g_term n z *
          (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) := by
  have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr hz2.symm
  have hpow : a_fn z ^ (2 * n) * b_fn z ^ n = 128 ^ n * z ^ (3 * n) * (1 - z) ^ (5 * n) := by
    rw [pow_mul, ← mul_pow, a_sq_mul_b_eq z hz2, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  dsimp [I_term]
  have hp2 : p2_z n z * (z * (1 - z)) =
      (2 * n + 2 : ℝ) ^ 3 * f_term (2 * n + 2) z * g_term n z *
        (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) := by
    dsimp [p2_z, f_term, g_term]
    have hpow2 : (2 * (n : ℝ) + 2) ^ 3 * ((1 - z / 2) * c_f (2 * n + 2) * a_fn z ^ (2 * n + 2)) *
          (c_g n * b_fn z ^ n) * (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) =
        (2 * (n : ℝ) + 2) ^ 3 * (1 - z / 2) * c_f (2 * n + 2) * c_g n *
          ((a_fn z ^ (2 * n) * b_fn z ^ n) * a_fn z ^ 2) *
          (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) := by
      rw [pow_add]; ring
    rw [hpow2, hpow]
    dsimp [a_fn]
    push_cast
    field_simp [h2z]
    ring
  cases n with
  | zero =>
    simp [p1a_z, p1b_z, hp2]
  | succ k =>
    have hp1a : p1a_z (k + 1) z * (z * (1 - z)) =
        ((k + 1 : ℝ)) ^ 3 * f_term (2 * (k + 1)) z * g_term (k + 1) z * ((2 - 3 * z) / (2 - z)) := by
      dsimp [p1a_z, f_term, g_term]
      calc ((k + 1 : ℕ) : ℝ) ^ 3 * c_f (2 * (k + 1)) * c_g (k + 1) * 128 ^ (k + 1) *
            ((1 / 2 : ℝ) * (z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1)) +
              z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1) + 1) -
              z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) - 1) +
              z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1)))) * (z * (1 - z))
          = ((k + 1 : ℕ) : ℝ) ^ 3 * c_f (2 * (k + 1)) * c_g (k + 1) *
              (128 ^ (k + 1) * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1))) *
              ((1 - z / 2) * (2 - 3 * z) / (2 - z)) := by
            rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
              show 3 * (k + 1) = (3 * k + 2) + 1 by omega,
              show 5 * (k + 1) - 1 = 5 * k + 4 by omega,
              show 5 * (k + 1) + 1 = (5 * k + 4) + 2 by omega,
              show 5 * (k + 1) = (5 * k + 4) + 1 by omega,
              pow_succ _ (3 * k + 2), pow_succ _ (5 * k + 4), pow_add _ (5 * k + 4) 2]
            field_simp [h2z]; ring
        _ = _ := by
            rw [← hpow]
            push_cast
            field_simp [h2z]
    have hp1b : p1b_z (k + 1) z * (z * (1 - z)) =
        ((k + 1 : ℝ)) ^ 3 * f_term (2 * (k + 1) + 1) z * g_term (k + 1) z * ((2 - 3 * z) / (2 - z)) := by
      dsimp [p1b_z, f_term, g_term]
      have hpow_b : ((k + 1 : ℝ)) ^ 3 * ((1 - z / 2) * c_f (2 * (k + 1) + 1) * a_fn z ^ (2 * (k + 1) + 1)) *
            (c_g (k + 1) * b_fn z ^ (k + 1)) * ((2 - 3 * z) / (2 - z)) =
          ((k + 1 : ℝ)) ^ 3 * (1 - z / 2) * c_f (2 * (k + 1) + 1) * c_g (k + 1) *
            (a_fn z ^ (2 * (k + 1)) * b_fn z ^ (k + 1)) * a_fn z * ((2 - 3 * z) / (2 - z)) := by
        rw [pow_succ _ (2 * (k + 1))]; ring
      rw [hpow_b, hpow]
      dsimp [a_fn]
      push_cast
      field_simp [h2z]
      ring
    dsimp [f2m]
    push_cast at hp1a hp1b hp2 ⊢
    linarith [hp1a, hp1b, hp2]

private noncomputable def err_L (M : ℕ) (z : ℝ) : ℝ :=
  (M + 1 : ℝ) ^ 3 * (∑ m ∈ 𝒜            (M + 1), f2m m z) * c_g (M + 1) *
    b_fn z ^ M * (8 * (2 - 3 * z) / (2 - z) ^ 3)

private noncomputable def extra_R1 (M : ℕ) (z : ℝ) : ℝ :=
  (M : ℝ) ^ 3 * f2m M z * c_g M * b_fn z ^ (M - 1) * (8 * (2 - 3 * z) / (2 - z) ^ 3)

private noncomputable def extra_R2 (M : ℕ) (z : ℝ) : ℝ :=
  -((2 * M + 2 : ℝ) ^ 3 * c_f (2 * M + 2) * a_fn z ^ (2 * M + 1) *
    (∑ j ∈ 𝒜            M, g_term j z) * (16 * (1 - z) * (1 - 2 * (1 - z) ^ 2) / (2 - z)))

private lemma sum_Ico_sub' (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ 𝒶          a b, (f k - f (k + 1))) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [← 𝓁                          (fun x => f x - f (x + 1)) hk (𝓛           k), ih]
    simp [𝓀                     ]

private lemma hasDerivAt_S_L (M : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (S_L M) ((∑ n ∈ 𝒜            (M + 1), I_term n z) - err_L M z) z := by
  have hz2 : z < 2 := by linarith
  have h2z : 2 - z ≠ 0 := by linarith
  have hdiff := (S_L_analytic M z hz2).differentiableAt.hasDerivAt
  refine hdiff.congr_deriv ?_
  have hz_nz : z * (1 - z) ≠ 0 := mul_ne_zero hz0.ne' (sub_ne_zero.mpr hz1.ne')
  suffices hD : D_op (S_L M) z = ((∑ n ∈ 𝒜            (M + 1), I_term n z) - err_L M z) * (z * (1 - z)) by
    dsimp [D_op] at hD
    have hmul : z * (1 - z) * deriv (S_L M) z =
        z * (1 - z) * ((∑ n ∈ 𝒜            (M + 1), I_term n z) - err_L M z) := by linarith
    exact mul_left_cancel₀ hz_nz hmul
  have hS_eq : S_L M = fun t => ∑ j ∈ 𝒜            (M + 1),
      ∑ m ∈ 𝒜            (j + 1), bracket (f2m m) (g_term j) t := rfl
  have h_ana_in : ∀ j ∈ 𝒜            (M + 1), AnalyticOnNhd ℝ
      (fun t => ∑ m ∈ 𝒜            (j + 1), bracket (f2m m) (g_term j) t) (Set.Iio 2) :=
    fun j _ t ht => analyticAt_finset_sum (𝒜            (j + 1))
      (fun m s => bracket (f2m m) (g_term j) s) fun m _ =>
      bracket_analytic isOpen_Iio (f2m_analytic m) (g_term_analytic j)
        (fun r hr => ne_of_lt (𝒳.mp           hr)) t ht
  rw [hS_eq, D_op_finset_sum (𝒜            (M + 1)) _ isOpen_Iio h_ana_in hz2]
  have h_in : ∀ j ∈ 𝒜            (M + 1),
      D_op (fun t => ∑ m ∈ 𝒜            (j + 1), bracket (f2m m) (g_term j) t) z =
        ∑ m ∈ 𝒜            (j + 1), (L_op (f2m m) z * g_term j z + f2m m z * L_op (g_term j) z) := by
    intro j _
    rw [D_op_finset_sum (𝒜            (j + 1)) (fun m t => bracket (f2m m) (g_term j) t)
      isOpen_Iio (fun m _ => bracket_analytic isOpen_Iio (f2m_analytic m) (g_term_analytic j)
        (fun r hr => ne_of_lt (𝒳.mp           hr))) hz2]
    refine 𝒯                rfl fun m _ => ?_
    exact D_op_bracket (f2m_analytic m z hz2) (g_term_analytic j z hz2) (ne_of_lt hz2)
  rw [𝒯                rfl h_in]
  simp_rw [𝒸                     ]
  have h_part1 : (∑ j ∈ 𝒜            (M + 1), ∑ m ∈ 𝒜            (j + 1), L_op (f2m m) z * g_term j z) =
      ∑ j ∈ 𝒜            (M + 1),
        (2 * j + 2 : ℝ) ^ 3 * f_term (2 * j + 2) z * g_term j z *
          (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) := by
    refine 𝒯                rfl fun j _ => ?_
    rw [← 𝓅             ]
    have hL_f : ∀ m : ℕ, L_op (f2m m) z =
        (-8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) *
          ((2 * m : ℝ) ^ 3 * f_term (2 * m) z - (2 * (m + 1) : ℝ) ^ 3 * f_term (2 * (m + 1)) z) := by
      intro m; rw [L_op_f2m m hz2]; push_cast; ring
    simp_rw [hL_f, ← 𝒾             ]
    have htel := 𝓬                     (fun m => (2 * (m : ℝ)) ^ 3 * f_term (2 * m) z) (j + 1)
    push_cast at htel
    rw [htel]
    simp only [𝓃            , mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_sub]
    push_cast
    ring
  have h_part2 : (∑ j ∈ 𝒜            (M + 1), ∑ m ∈ 𝒜            (j + 1), f2m m z * L_op (g_term j) z) =
      (∑ m ∈ 𝒜            (M + 1), (m : ℝ) ^ 3 * f2m m z * g_term m z * ((2 - 3 * z) / (2 - z))) -
        err_L M z * (z * (1 - z)) := by
    rw [sum_swap_le M (fun m j => f2m m z * L_op (g_term j) z)]
    have h_m : ∀ m ∈ 𝒜            (M + 1),
        (∑ j ∈ 𝒶          m (M + 1), f2m m z * L_op (g_term j) z) =
          (m : ℝ) ^ 3 * f2m m z * g_term m z * ((2 - 3 * z) / (2 - z)) -
            (M + 1 : ℝ) ^ 3 * f2m m z * g_term (M + 1) z * ((2 - 3 * z) / (2 - z)) := by
      intro m hm
      have hm_le : m ≤ M + 1 := by have := 𝒲.mp                hm; omega
      rw [← 𝒾             ]
      have hL_g : ∀ j : ℕ, L_op (g_term j) z = ((2 - 3 * z) / (2 - z)) *
          ((j : ℝ) ^ 3 * g_term j z - (j + 1 : ℝ) ^ 3 * g_term (j + 1) z) :=
        fun j => L_op_g_term j hz2
      simp_rw [hL_g, ← 𝒾             ]
      have htel := sum_Ico_sub' (fun j => (j : ℝ) ^ 3 * g_term j z) hm_le
      push_cast at htel
      rw [htel]
      push_cast; ring
    rw [𝒯                rfl h_m, 𝔇                     ]
    congr 1
    dsimp [err_L, g_term]
    have hLHS : ((M : ℝ) + 1) ^ 3 * (∑ m ∈ 𝒜            (M + 1), f2m m z) * c_g (M + 1) *
          b_fn z ^ M * (8 * (2 - 3 * z) / (2 - z) ^ 3) * (z * (1 - z)) =
        (∑ m ∈ 𝒜            (M + 1), f2m m z) *
          (((M : ℝ) + 1) ^ 3 * c_g (M + 1) * b_fn z ^ M * (8 * (2 - 3 * z) / (2 - z) ^ 3) *
            (z * (1 - z))) := by ring
    rw [hLHS, 𝓅             , pow_succ _ M]
    dsimp [b_fn]
    refine 𝒯                rfl fun m _ => ?_
    field_simp [h2z]
  rw [h_part1, h_part2, sub_mul, 𝓅             ]
  have hI : (∑ n ∈ 𝒜            (M + 1), I_term n z * (z * (1 - z))) =
      (∑ n ∈ 𝒜            (M + 1), (n : ℝ) ^ 3 * f2m n z * g_term n z * ((2 - 3 * z) / (2 - z))) +
        ∑ n ∈ 𝒜            (M + 1),
          (2 * n + 2 : ℝ) ^ 3 * f_term (2 * n + 2) z * g_term n z *
            (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) := by
    rw [← 𝒸                     ]
    exact 𝒯                rfl fun n _ => I_term_mul_z_1mz n (ne_of_lt hz2)
  linarith [hI]

private lemma hasDerivAt_S_R {M : ℕ} (hM : 1 ≤ M) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun t => -S_R M t)
      ((∑ n ∈ 𝒜            M, I_term n z) + extra_R1 M z + extra_R2 M z) z := by
  have hz2 : z < 2 := by linarith
  have h2z : 2 - z ≠ 0 := by linarith
  have hdiff := (S_R_analytic M z hz2).differentiableAt.hasDerivAt.neg
  refine hdiff.congr_deriv ?_
  have hz_nz : z * (1 - z) ≠ 0 := mul_ne_zero hz0.ne' (sub_ne_zero.mpr hz1.ne')
  suffices hD : -D_op (S_R M) z =
      ((∑ n ∈ 𝒜            M, I_term n z) + extra_R1 M z + extra_R2 M z) * (z * (1 - z)) by
    dsimp [D_op] at hD
    have hmul : z * (1 - z) * deriv (fun t => -S_R M t) z =
        z * (1 - z) * ((∑ n ∈ 𝒜            M, I_term n z) + extra_R1 M z + extra_R2 M z) := by
      have hd_neg : deriv (fun t => -S_R M t) z = -deriv (S_R M) z :=
        (S_R_analytic M z hz2).differentiableAt.hasDerivAt.neg.deriv
      rw [hd_neg]
      linarith
    have hd_neg : deriv (fun t => -S_R M t) z = -deriv (S_R M) z :=
      (S_R_analytic M z hz2).differentiableAt.hasDerivAt.neg.deriv
    rw [hd_neg] at hmul
    exact mul_left_cancel₀ hz_nz hmul
  have hS_eq : S_R M = fun t => ∑ j ∈ 𝒜            M,
      ∑ m ∈ 𝒶          (j + 1) (M + 1), bracket (f2m m) (g_term j) t := rfl
  have h_ana_in : ∀ j ∈ 𝒜            M, AnalyticOnNhd ℝ
      (fun t => ∑ m ∈ 𝒶          (j + 1) (M + 1), bracket (f2m m) (g_term j) t) (Set.Iio 2) :=
    fun j _ t ht => analyticAt_finset_sum (𝒶          (j + 1) (M + 1))
      (fun m s => bracket (f2m m) (g_term j) s) fun m _ =>
      bracket_analytic isOpen_Iio (f2m_analytic m) (g_term_analytic j)
        (fun r hr => ne_of_lt (𝒳.mp           hr)) t ht
  rw [hS_eq, D_op_finset_sum (𝒜            M) _ isOpen_Iio h_ana_in hz2]
  have h_in : ∀ j ∈ 𝒜            M,
      D_op (fun t => ∑ m ∈ 𝒶          (j + 1) (M + 1), bracket (f2m m) (g_term j) t) z =
        ∑ m ∈ 𝒶          (j + 1) (M + 1), (L_op (f2m m) z * g_term j z + f2m m z * L_op (g_term j) z) := by
    intro j _
    rw [D_op_finset_sum (𝒶          (j + 1) (M + 1)) (fun m t => bracket (f2m m) (g_term j) t)
      isOpen_Iio (fun m _ => bracket_analytic isOpen_Iio (f2m_analytic m) (g_term_analytic j)
        (fun r hr => ne_of_lt (𝒳.mp           hr))) hz2]
    refine 𝒯                rfl fun m _ => ?_
    exact D_op_bracket (f2m_analytic m z hz2) (g_term_analytic j z hz2) (ne_of_lt hz2)
  rw [𝒯                rfl h_in]
  simp_rw [𝒸                     ]
  have h_part1 : (∑ j ∈ 𝒜            M, ∑ m ∈ 𝒶          (j + 1) (M + 1),
        L_op (f2m m) z * g_term j z) =
      -(∑ j ∈ 𝒜            M,
        (2 * j + 2 : ℝ) ^ 3 * f_term (2 * j + 2) z * g_term j z *
          (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3)) -
        extra_R2 M z * (z * (1 - z)) := by
    have h_j : ∀ j ∈ 𝒜            M,
        (∑ m ∈ 𝒶          (j + 1) (M + 1), L_op (f2m m) z * g_term j z) =
          -(2 * j + 2 : ℝ) ^ 3 * f_term (2 * j + 2) z * g_term j z *
              (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) +
            (2 * M + 2 : ℝ) ^ 3 * f_term (2 * M + 2) z * g_term j z *
              (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) := by
      intro j hj
      have hj_le : j + 1 ≤ M + 1 := by have := 𝒲.mp                hj; omega
      rw [← 𝓅             ]
      have hL_f : ∀ m : ℕ, L_op (f2m m) z =
          (-8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) *
            ((2 * m : ℝ) ^ 3 * f_term (2 * m) z - (2 * (m + 1) : ℝ) ^ 3 * f_term (2 * (m + 1)) z) := by
        intro m; rw [L_op_f2m m hz2]; push_cast; ring
      simp_rw [hL_f, ← 𝒾             ]
      have htel := sum_Ico_sub' (fun m => (2 * (m : ℝ)) ^ 3 * f_term (2 * m) z) hj_le
      push_cast at htel
      rw [htel]
      push_cast; ring
    rw [𝒯                rfl h_j, 𝒸                     ]
    have hsum_neg : (∑ j ∈ 𝒜            M,
        -(2 * j + 2 : ℝ) ^ 3 * f_term (2 * j + 2) z * g_term j z *
          (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3)) =
        -(∑ j ∈ 𝒜            M,
          (2 * j + 2 : ℝ) ^ 3 * f_term (2 * j + 2) z * g_term j z *
            (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3)) := by
      rw [← 𝓫                     ]
      exact 𝒯                rfl fun j _ => by ring
    rw [hsum_neg]
    congr 1
    dsimp [extra_R2, f_term]
    rw [neg_mul, neg_neg, 𝒾             , 𝓅             , 𝓅             ]
    rw [show (2 * M + 2 : ℕ) = (2 * M + 1) + 1 by omega, pow_succ (a_fn z) (2 * M + 1)]
    have heq_j : ∀ j ∈ 𝒜            M,
        (2 * M + 2 : ℝ) ^ 3 * ((1 - z / 2) * c_f (2 * M + 1 + 1) * (a_fn z ^ (2 * M + 1) * a_fn z)) *
          g_term j z * (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) =
        (2 * M + 2 : ℝ) ^ 3 * c_f (2 * M + 1 + 1) * a_fn z ^ (2 * M + 1) *
          g_term j z * (16 * (1 - z) * (1 - 2 * (1 - z) ^ 2) / (2 - z)) * (z * (1 - z)) := by
      intro j _
      dsimp [a_fn]
      field_simp [h2z]
      ring
    rw [𝒯                rfl heq_j]
  have h_part2 : (∑ j ∈ 𝒜            M, ∑ m ∈ 𝒶          (j + 1) (M + 1),
        f2m m z * L_op (g_term j) z) =
      -(∑ n ∈ 𝒜            M, (n : ℝ) ^ 3 * f2m n z * g_term n z * ((2 - 3 * z) / (2 - z))) -
        extra_R1 M z * (z * (1 - z)) := by
    rw [sum_swap_lt M (fun m j => f2m m z * L_op (g_term j) z)]
    have h_m : ∀ m : ℕ,
        (∑ j ∈ 𝒜            m, f2m m z * L_op (g_term j) z) =
          -((m : ℝ) ^ 3 * f2m m z * g_term m z * ((2 - 3 * z) / (2 - z))) := by
      intro m
      rw [← 𝒾             ]
      have hL_g : ∀ j : ℕ, L_op (g_term j) z = ((2 - 3 * z) / (2 - z)) *
          ((j : ℝ) ^ 3 * g_term j z - (j + 1 : ℝ) ^ 3 * g_term (j + 1) z) :=
        fun j => L_op_g_term j hz2
      simp_rw [hL_g, ← 𝒾             ]
      have htel := 𝓬                     (fun j => (j : ℝ) ^ 3 * g_term j z) m
      push_cast at htel
      rw [htel]
      simp only [𝓃            , ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_sub]
      ring
    rw [𝒯                rfl fun m _ => h_m m]
    rw [← 𝓁                         
      (fun m => -((m : ℝ) ^ 3 * f2m m z * g_term m z * ((2 - 3 * z) / (2 - z)))) hM (𝓛           M)]
    have hIco_0 : (∑ m ∈ 𝒶          1 M,
        -((m : ℝ) ^ 3 * f2m m z * g_term m z * ((2 - 3 * z) / (2 - z)))) =
        -(∑ n ∈ 𝒜            M, (n : ℝ) ^ 3 * f2m n z * g_term n z * ((2 - 3 * z) / (2 - z))) := by
      have h0 : ∑ n ∈ 𝒜            M, (n : ℝ) ^ 3 * f2m n z * g_term n z * ((2 - 3 * z) / (2 - z)) =
          ∑ m ∈ 𝒶          1 M, (m : ℝ) ^ 3 * f2m m z * g_term m z * ((2 - 3 * z) / (2 - z)) := by
        rw [𝔍                  , 𝔉                              hM]
        simp
      rw [h0, 𝓫                     ]
    rw [hIco_0]
    simp only [𝓀                     , 𝓮                   ]
    congr 1
    dsimp [extra_R1, g_term]
    rw [show b_fn z ^ M = b_fn z ^ (M - 1) * b_fn z by rw [← pow_succ]; congr 1; omega]
    dsimp [b_fn]
    field_simp [h2z]
  rw [h_part1, h_part2]
  have hI : (∑ n ∈ 𝒜            M, I_term n z * (z * (1 - z))) =
      (∑ n ∈ 𝒜            M, (n : ℝ) ^ 3 * f2m n z * g_term n z * ((2 - 3 * z) / (2 - z))) +
        ∑ n ∈ 𝒜            M,
          (2 * n + 2 : ℝ) ^ 3 * f_term (2 * n + 2) z * g_term n z *
            (8 * (1 - 2 * (1 - z) ^ 2) / (2 - z) ^ 3) := by
    rw [← 𝒸                     ]
    exact 𝒯                rfl fun n _ => I_term_mul_z_1mz n (ne_of_lt hz2)
  rw [add_mul, add_mul, 𝓅             ]
  linarith [hI]

private lemma a_fn_nonneg_le_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ a_fn z ∧ a_fn z ≤ 1 := by
  dsimp [a_fn]
  have hnn : 0 ≤ 4 * z * (2 - z) * (1 - z) ^ 2 := by
    have h4z : 0 ≤ 4 * z * (2 - z) := by nlinarith
    exact mul_nonneg h4z (sq_nonneg _)
  have hid : 1 - 4 * z * (2 - z) * (1 - z) ^ 2 = (1 - 2 * (1 - z) ^ 2) ^ 2 := by ring
  exact ⟨hnn, by nlinarith [sq_nonneg (1 - 2 * (1 - z) ^ 2)]⟩

private lemma b_fn_nonneg_le_8_9 {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    0 ≤ b_fn z ∧ b_fn z ≤ 8 / 9 := by
  dsimp [b_fn]
  have h2z : 0 < (2 - z) ^ 2 := by nlinarith
  refine ⟨div_nonneg (by nlinarith) h2z.le, ?_⟩
  rw [div_le_iff₀ h2z]
  have hfac : 0 ≤ (2 * z - 1) * (5 * z - 4) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith

private lemma a_fn_le_3_4 {z : ℝ} (hz0 : 1 / 2 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ a_fn z ∧ a_fn z ≤ 3 / 4 := by
  refine ⟨(a_fn_nonneg_le_one (by linarith) hz1).1, ?_⟩
  dsimp [a_fn]
  have h1mz_sq : (1 - z) ^ 2 ≤ 1 / 4 := by nlinarith
  have hpos : 1 / 2 ≤ 1 - 2 * (1 - z) ^ 2 := by nlinarith
  have hid : 1 - 4 * z * (2 - z) * (1 - z) ^ 2 = (1 - 2 * (1 - z) ^ 2) ^ 2 := by ring
  have hsq : 1 / 4 ≤ (1 - 2 * (1 - z) ^ 2) ^ 2 := by nlinarith
  nlinarith

private lemma a_sq_mul_b_nonneg_le_8_9 {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ a_fn z ^ 2 * b_fn z ∧ a_fn z ^ 2 * b_fn z ≤ 8 / 9 := by
  have hz2 : z ≠ 2 := by linarith
  rw [a_sq_mul_b_eq z hz2]
  have hnn : 0 ≤ 128 * z ^ 3 * (1 - z) ^ 5 := by
    have h1 : 0 ≤ z ^ 3 := pow_nonneg hz0 3
    have h2 : 0 ≤ (1 - z) ^ 5 := pow_nonneg (by linarith) 5
    positivity
  refine ⟨hnn, ?_⟩
  have hc1 : 27 * z * (1 - z) ^ 2 ≤ 4 := by
    have h1 : 0 ≤ (3 * z - 1) ^ 2 * (4 - 3 * z) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have hc2 : 4 * z * (1 - z) ≤ 1 := by
    have h1 : 0 ≤ (2 * z - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hc1_nn : 0 ≤ z * (1 - z) ^ 2 := mul_nonneg hz0 (sq_nonneg _)
  have hc2_nn : 0 ≤ z * (1 - z) := mul_nonneg hz0 (by linarith)
  have hsq : (z * (1 - z) ^ 2) ^ 2 ≤ (4 / 27 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hc1_nn (by linarith) 2
  have hprod : (z * (1 - z) ^ 2) ^ 2 * (z * (1 - z)) ≤ (4 / 27 : ℝ) ^ 2 * (1 / 4) :=
    mul_le_mul hsq (by linarith) hc2_nn (by positivity)
  have hid : 128 * z ^ 3 * (1 - z) ^ 5 = 128 * ((z * (1 - z) ^ 2) ^ 2 * (z * (1 - z))) := by ring
  rw [hid]
  nlinarith

private lemma prod_a_b_bound_left {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) {m M : ℕ} (hm : m ≤ M) :
    a_fn z ^ (2 * m) * b_fn z ^ M ≤ (8 / 9 : ℝ) ^ M := by
  have hab := a_sq_mul_b_nonneg_le_8_9 hz0 (by linarith)
  have hb := b_fn_nonneg_le_8_9 hz0 hz1
  have hsplit : M = m + (M - m) := (𝓴                 hm).symm
  calc a_fn z ^ (2 * m) * b_fn z ^ M
      = (a_fn z ^ 2 * b_fn z) ^ m * b_fn z ^ (M - m) := by
        conv_lhs => rw [hsplit, pow_add, pow_mul, ← mul_assoc, ← mul_pow]
    _ ≤ (8 / 9 : ℝ) ^ m * (8 / 9 : ℝ) ^ (M - m) :=
        mul_le_mul (pow_le_pow_left₀ hab.1 hab.2 m) (pow_le_pow_left₀ hb.1 hb.2 (M - m))
          (pow_nonneg hb.1 _) (by positivity)
    _ = (8 / 9 : ℝ) ^ M := by rw [← pow_add, ← hsplit]

private lemma prod_a_b_bound_right {z : ℝ} (hz0 : 1 / 2 ≤ z) (hz1 : z ≤ 1) {j M : ℕ} (hj : j ≤ M) :
    a_fn z ^ (2 * M + 1) * b_fn z ^ j ≤ (8 / 9 : ℝ) ^ M := by
  have hab := a_sq_mul_b_nonneg_le_8_9 (by linarith) hz1
  have ha := a_fn_le_3_4 hz0 hz1
  have ha_le : a_fn z ≤ 8 / 9 := ha.2.trans (by norm_num)
  have ha2_le : a_fn z ^ 2 ≤ 8 / 9 := by nlinarith [ha.1]
  have hsplit : M = j + (M - j) := (𝓴                 hj).symm
  have ha_pow : 2 * M + 1 = 2 * j + (2 * (M - j) + 1) := by omega
  have h1 : a_fn z ^ (2 * (M - j) + 1) ≤ (a_fn z ^ 2) ^ (M - j) * 1 := by
    rw [pow_succ, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (ha.2.trans (by norm_num)) (pow_nonneg ha.1 _)
  have h2 : (a_fn z ^ 2) ^ (M - j) ≤ (8 / 9 : ℝ) ^ (M - j) :=
    pow_le_pow_left₀ (sq_nonneg _) ha2_le (M - j)
  calc a_fn z ^ (2 * M + 1) * b_fn z ^ j
      = (a_fn z ^ 2 * b_fn z) ^ j * a_fn z ^ (2 * (M - j) + 1) := by
        rw [ha_pow, pow_add, pow_mul, mul_assoc, mul_comm (a_fn z ^ (2 * (M - j) + 1)),
          ← mul_assoc, ← mul_pow]
    _ ≤ (8 / 9 : ℝ) ^ j * (8 / 9 : ℝ) ^ (M - j) :=
        mul_le_mul (pow_le_pow_left₀ hab.1 hab.2 j) (h1.trans (by linarith))
          (pow_nonneg ha.1 _) (by positivity)
    _ = (8 / 9 : ℝ) ^ M := by rw [← pow_add, ← hsplit]

private lemma errL_bound_Icc (M : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |err_L M z| ≤ 32 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
  have h2z_pos : 0 < 2 - z := by linarith [hz.2]
  have ha := a_fn_nonneg_le_one hz.1 (by linarith [hz.2])
  have hb := b_fn_nonneg_le_8_9 hz.1 hz.2
  have hf_le : ∀ m ∈ 𝒜            (M + 1), |f2m m z * b_fn z ^ M| ≤ 2 * (8 / 9 : ℝ) ^ M := by
    intro m hm
    have hm_le : m ≤ M := 𝓈.mp               (𝒲.mp                hm)
    have hp := prod_a_b_bound_left hz.1 hz.2 hm_le
    have h1mz2 : |1 - z / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    dsimp [f2m, f_term]
    have ha2 : a_fn z ^ (2 * m + 1) * b_fn z ^ M ≤ a_fn z ^ (2 * m) * b_fn z ^ M := by
      rw [pow_succ, mul_assoc, mul_comm (a_fn z), ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb.1 _)) ha.2
    have h_ab1 : 0 ≤ a_fn z ^ (2 * m) * b_fn z ^ M :=
      mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb.1 _)
    have h_ab2 : 0 ≤ a_fn z ^ (2 * m + 1) * b_fn z ^ M :=
      mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb.1 _)
    have hcf1 : |c_f (2 * m)| ≤ 1 := by rw [abs_of_nonneg (c_f_nonneg _)]; exact c_f_le_one _
    have hcf2 : |c_f (2 * m + 1)| ≤ 1 := by rw [abs_of_nonneg (c_f_nonneg _)]; exact c_f_le_one _
    calc |((1 - z / 2) * c_f (2 * m) * a_fn z ^ (2 * m) +
            (1 - z / 2) * c_f (2 * m + 1) * a_fn z ^ (2 * m + 1)) * b_fn z ^ M|
        ≤ |(1 - z / 2) * c_f (2 * m) * (a_fn z ^ (2 * m) * b_fn z ^ M)| +
          |(1 - z / 2) * c_f (2 * m + 1) * (a_fn z ^ (2 * m + 1) * b_fn z ^ M)| := by
            have := abs_add_le ((1 - z / 2) * c_f (2 * m) * a_fn z ^ (2 * m) * b_fn z ^ M)
              ((1 - z / 2) * c_f (2 * m + 1) * a_fn z ^ (2 * m + 1) * b_fn z ^ M)
            simpa [add_mul, mul_assoc] using this
      _ = |1 - z / 2| * |c_f (2 * m)| * (a_fn z ^ (2 * m) * b_fn z ^ M) +
          |1 - z / 2| * |c_f (2 * m + 1)| * (a_fn z ^ (2 * m + 1) * b_fn z ^ M) := by
            simp only [abs_mul, abs_of_nonneg h_ab1, abs_of_nonneg h_ab2]
      _ ≤ 1 * 1 * (8 / 9 : ℝ) ^ M + 1 * 1 * (8 / 9 : ℝ) ^ M := by
            gcongr
            exact ha2.trans hp
      _ = 2 * (8 / 9 : ℝ) ^ M := by ring
  have hsum_le : |∑ m ∈ 𝒜            (M + 1), f2m m z * b_fn z ^ M| ≤
      2 * (M + 1 : ℝ) * (8 / 9 : ℝ) ^ M := by
    calc |∑ m ∈ 𝒜            (M + 1), f2m m z * b_fn z ^ M|
        ≤ ∑ m ∈ 𝒜            (M + 1), |f2m m z * b_fn z ^ M| := 𝓨                         _ _
      _ ≤ ∑ _m ∈ 𝒜            (M + 1), (2 * (8 / 9 : ℝ) ^ M) := 𝓲                 hf_le
      _ = 2 * (M + 1 : ℝ) * (8 / 9 : ℝ) ^ M := by simp [𝓳               , nsmul_eq_mul]; ring
  have hfac : |8 * (2 - 3 * z) / (2 - z) ^ 3| ≤ 16 := by
    rw [abs_div, abs_of_pos (pow_pos h2z_pos 3)]
    have hnum : |8 * (2 - 3 * z)| ≤ 16 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hden : 1 ≤ (2 - z) ^ 3 := one_le_pow₀ (by linarith [hz.2])
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [hnum, hden])
  have hcg : |c_g (M + 1)| ≤ 1 := by rw [abs_of_nonneg (c_g_nonneg _)]; exact c_g_le_one _
  dsimp [err_L]
  have heq : (M + 1 : ℝ) ^ 3 * (∑ m ∈ 𝒜            (M + 1), f2m m z) * c_g (M + 1) *
        b_fn z ^ M * (8 * (2 - 3 * z) / (2 - z) ^ 3) =
      (M + 1 : ℝ) ^ 3 * (∑ m ∈ 𝒜            (M + 1), f2m m z * b_fn z ^ M) *
        c_g (M + 1) * (8 * (2 - 3 * z) / (2 - z) ^ 3) := by
    rw [show (M + 1 : ℝ) ^ 3 * (∑ m ∈ 𝒜            (M + 1), f2m m z) * c_g (M + 1) *
        b_fn z ^ M * (8 * (2 - 3 * z) / (2 - z) ^ 3) =
      (M + 1 : ℝ) ^ 3 * ((∑ m ∈ 𝒜            (M + 1), f2m m z) * b_fn z ^ M) *
        c_g (M + 1) * (8 * (2 - 3 * z) / (2 - z) ^ 3) by ring, 𝓅             ]
  rw [heq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M + 1 : ℝ) ^ 3)]
  calc (M + 1 : ℝ) ^ 3 * |∑ m ∈ 𝒜            (M + 1), f2m m z * b_fn z ^ M| *
        |c_g (M + 1)| * |8 * (2 - 3 * z) / (2 - z) ^ 3|
      ≤ (M + 1 : ℝ) ^ 3 * (2 * (M + 1 : ℝ) * (8 / 9 : ℝ) ^ M) * 1 * 16 := by gcongr
    _ = 32 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by ring

private lemma p1_bound_Icc (M : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |p1a_z M z| + |p1b_z M z| ≤ 2016 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
  have h1mz_nn : 0 ≤ 1 - z := by linarith [hz.2]
  have h1 : z ≤ 1 := by linarith [hz.2]
  have h2 : 1 - z ≤ 1 := by linarith [hz.1]
  have hz2 : z ≠ 2 := by linarith [hz.2]
  cases M with
  | zero => simp [p1a_z, p1b_z]
  | succ k =>
    have hk1 : (1 : ℝ) ≤ (k + 1 + 1 : ℝ) := by linarith
    have hM3 : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((k + 1 : ℝ) + 1) ^ 4 := by
      have : (k + 1 : ℝ) ≤ k + 1 + 1 := by linarith
      have h0 : 0 ≤ (k + 1 : ℝ) := by positivity
      calc ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((k + 1 : ℝ) + 1) ^ 3 := by push_cast; gcongr
        _ ≤ ((k + 1 : ℝ) + 1) ^ 4 := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hk1
    have hk_pow : 128 ^ k * z ^ (3 * k) * (1 - z) ^ (5 * k) ≤ (8 / 9 : ℝ) ^ k := by
      have hp0 := a_sq_mul_b_nonneg_le_8_9 hz.1 h1
      rw [a_sq_mul_b_eq z hz2] at hp0
      have hid : 128 ^ k * z ^ (3 * k) * (1 - z) ^ (5 * k) = (128 * z ^ 3 * (1 - z) ^ 5) ^ k := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      rw [hid]
      exact pow_le_pow_left₀ hp0.1 hp0.2 k
    have hzp_nn : 0 ≤ z ^ (3 * k) * (1 - z) ^ (5 * k) :=
      mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg h1mz_nn _)
    have hp1a : |p1a_z (k + 1) z| ≤ 288 * ((k + 1 + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ (k + 1)) := by
      dsimp [p1a_z]
      have hz_le1 : z ^ (3 * (k + 1) - 1) ≤ z ^ (3 * k) := by
        rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hz.1 _) (pow_le_one₀ hz.1 h1)
      have hz_le2 : z ^ (3 * (k + 1)) ≤ z ^ (3 * k) := by
        rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hz.1 _) (pow_le_one₀ hz.1 h1)
      have h1mz_le0 : (1 - z) ^ (5 * (k + 1) - 1) ≤ (1 - z) ^ (5 * k) := by
        rw [show 5 * (k + 1) - 1 = 5 * k + 4 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2)
      have h1mz_le1 : (1 - z) ^ (5 * (k + 1)) ≤ (1 - z) ^ (5 * k) := by
        rw [show 5 * (k + 1) = 5 * k + 5 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2)
      have h1mz_le2 : (1 - z) ^ (5 * (k + 1) + 1) ≤ (1 - z) ^ (5 * k) := by
        rw [show 5 * (k + 1) + 1 = 5 * k + 6 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2)
      have t1 : |z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1))| ≤ z ^ (3 * k) * (1 - z) ^ (5 * k) := by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg h1mz_nn _))]
        exact mul_le_mul hz_le1 h1mz_le1 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)
      have t2 : |z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1) + 1)| ≤ z ^ (3 * k) * (1 - z) ^ (5 * k) := by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg h1mz_nn _))]
        exact mul_le_mul hz_le1 h1mz_le2 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)
      have t3 : |z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) - 1)| ≤ z ^ (3 * k) * (1 - z) ^ (5 * k) := by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg h1mz_nn _))]
        exact mul_le_mul hz_le2 h1mz_le0 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)
      have t4 : |z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1))| ≤ z ^ (3 * k) * (1 - z) ^ (5 * k) := by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg h1mz_nn _))]
        exact mul_le_mul hz_le2 h1mz_le1 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)
      have hpoly : |(1 / 2 : ℝ) * (z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1)) +
          z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1) + 1) -
          z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) - 1) +
          z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1)))| ≤
          2 * (z ^ (3 * k) * (1 - z) ^ (5 * k)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hsum4 : |z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1)) +
            z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1) + 1) -
            z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) - 1) +
            z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1))| ≤
            4 * (z ^ (3 * k) * (1 - z) ^ (5 * k)) := by
          have h12 := abs_sub_le (z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1)) +
              z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1) + 1)) 0
            (z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) - 1))
          have h34 := abs_add_le (z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1)) +
              z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1) + 1) -
              z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) - 1))
            (z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1)))
          have h56 := abs_add_le (z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1)))
            (z ^ (3 * (k + 1) - 1) * (1 - z) ^ (5 * (k + 1) + 1))
          simp only [sub_zero, zero_sub, abs_neg] at h12
          linarith [t1, t2, t3, t4, h12, h34, h56]
        linarith
      have hcf : |c_f (2 * (k + 1))| ≤ 1 := by rw [abs_of_nonneg (c_f_nonneg _)]; exact c_f_le_one _
      have hcg : |c_g (k + 1)| ≤ 1 := by rw [abs_of_nonneg (c_g_nonneg _)]; exact c_g_le_one _
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 3),
        abs_of_nonneg (by positivity : 0 ≤ (128 : ℝ) ^ (k + 1))]
      calc ((k + 1 : ℕ) : ℝ) ^ 3 * |c_f (2 * (k + 1))| * |c_g (k + 1)| * 128 ^ (k + 1) *
            |(1 / 2 : ℝ) * _|
          ≤ ((k + 1 : ℝ) + 1) ^ 4 * 1 * 1 * (128 * 128 ^ k) * (2 * (z ^ (3 * k) * (1 - z) ^ (5 * k))) := by
            rw [pow_succ' (128 : ℝ) k]; gcongr
        _ = 256 * ((k + 1 + 1 : ℝ) ^ 4 * (128 ^ k * z ^ (3 * k) * (1 - z) ^ (5 * k))) := by ring
        _ ≤ 256 * ((k + 1 + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ k) := by gcongr
        _ = 288 * ((k + 1 + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
    have hp1b : |p1b_z (k + 1) z| ≤ 1728 * ((k + 1 + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ (k + 1)) := by
      dsimp [p1b_z]
      have hz_le0 : z ^ (3 * (k + 1)) ≤ z ^ (3 * k) := by
        rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hz.1 _) (pow_le_one₀ hz.1 h1)
      have hz_le1 : z ^ (3 * (k + 1) + 1) ≤ z ^ (3 * k) := by
        rw [show 3 * (k + 1) + 1 = 3 * k + 4 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hz.1 _) (pow_le_one₀ hz.1 h1)
      have h1mz_1 : (1 - z) ^ (5 * (k + 1) + 1) ≤ (1 - z) ^ (5 * k) := by
        rw [show 5 * (k + 1) + 1 = 5 * k + 6 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2)
      have h1mz_2 : (1 - z) ^ (5 * (k + 1) + 2) ≤ (1 - z) ^ (5 * k) := by
        rw [show 5 * (k + 1) + 2 = 5 * k + 7 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2)
      have h1mz_3 : (1 - z) ^ (5 * (k + 1) + 3) ≤ (1 - z) ^ (5 * k) := by
        rw [show 5 * (k + 1) + 3 = 5 * k + 8 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2)
      have h1mz_4 : (1 - z) ^ (5 * (k + 1) + 4) ≤ (1 - z) ^ (5 * k) := by
        rw [show 5 * (k + 1) + 4 = 5 * k + 9 by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2)
      have t1 : |2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 2)| ≤ 2 * (z ^ (3 * k) * (1 - z) ^ (5 * k)) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz.1 _)) (pow_nonneg h1mz_nn _)),
          mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hz_le0 h1mz_2 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)) (by norm_num)
      have t2 : |4 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 3)| ≤ 4 * (z ^ (3 * k) * (1 - z) ^ (5 * k)) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz.1 _)) (pow_nonneg h1mz_nn _)),
          mul_assoc (4 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hz_le0 h1mz_3 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)) (by norm_num)
      have t3 : |2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 4)| ≤ 2 * (z ^ (3 * k) * (1 - z) ^ (5 * k)) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz.1 _)) (pow_nonneg h1mz_nn _)),
          mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hz_le0 h1mz_4 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)) (by norm_num)
      have t4 : |2 * z ^ (3 * (k + 1) + 1) * (1 - z) ^ (5 * (k + 1) + 1)| ≤ 2 * (z ^ (3 * k) * (1 - z) ^ (5 * k)) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz.1 _)) (pow_nonneg h1mz_nn _)),
          mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hz_le1 h1mz_1 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)) (by norm_num)
      have t5 : |2 * z ^ (3 * (k + 1) + 1) * (1 - z) ^ (5 * (k + 1) + 3)| ≤ 2 * (z ^ (3 * k) * (1 - z) ^ (5 * k)) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz.1 _)) (pow_nonneg h1mz_nn _)),
          mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hz_le1 h1mz_3 (pow_nonneg h1mz_nn _) (pow_nonneg hz.1 _)) (by norm_num)
      have hpoly : |2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 2) +
          4 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 3) +
          2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 4) -
          2 * z ^ (3 * (k + 1) + 1) * (1 - z) ^ (5 * (k + 1) + 1) +
          2 * z ^ (3 * (k + 1) + 1) * (1 - z) ^ (5 * (k + 1) + 3)| ≤
          12 * (z ^ (3 * k) * (1 - z) ^ (5 * k)) := by
        have ha1 := abs_add_le (2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 2) +
            4 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 3) +
            2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 4) -
            2 * z ^ (3 * (k + 1) + 1) * (1 - z) ^ (5 * (k + 1) + 1))
          (2 * z ^ (3 * (k + 1) + 1) * (1 - z) ^ (5 * (k + 1) + 3))
        have hs1 := abs_sub_le (2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 2) +
            4 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 3) +
            2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 4)) 0
          (2 * z ^ (3 * (k + 1) + 1) * (1 - z) ^ (5 * (k + 1) + 1))
        have ha2 := abs_add_le (2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 2) +
            4 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 3))
          (2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 4))
        have ha3 := abs_add_le (2 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 2))
          (4 * z ^ (3 * (k + 1)) * (1 - z) ^ (5 * (k + 1) + 3))
        simp only [sub_zero, zero_sub, abs_neg] at hs1
        linarith [t1, t2, t3, t4, t5, ha1, hs1, ha2, ha3]
      have hcf : |c_f (2 * (k + 1) + 1)| ≤ 1 := by rw [abs_of_nonneg (c_f_nonneg _)]; exact c_f_le_one _
      have hcg : |c_g (k + 1)| ≤ 1 := by rw [abs_of_nonneg (c_g_nonneg _)]; exact c_g_le_one _
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 3),
        abs_of_nonneg (by positivity : 0 ≤ (128 : ℝ) ^ (k + 1))]
      calc ((k + 1 : ℕ) : ℝ) ^ 3 * |c_f (2 * (k + 1) + 1)| * |c_g (k + 1)| * 128 ^ (k + 1) *
            |_|
          ≤ ((k + 1 : ℝ) + 1) ^ 4 * 1 * 1 * (128 * 128 ^ k) * (12 * (z ^ (3 * k) * (1 - z) ^ (5 * k))) := by
            rw [pow_succ' (128 : ℝ) k]; gcongr
        _ = 1536 * ((k + 1 + 1 : ℝ) ^ 4 * (128 ^ k * z ^ (3 * k) * (1 - z) ^ (5 * k))) := by ring
        _ ≤ 1536 * ((k + 1 + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ k) := by gcongr
        _ = 1728 * ((k + 1 + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
    rw [show (k + 1 + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at hp1a hp1b
    linarith [hp1a, hp1b]

private lemma I_term_bound_Icc (M : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |I_term M z| ≤ 4000 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
  have h1mz_nn : 0 ≤ 1 - z := by linarith [hz.2]
  have h1 : z ≤ 1 := by linarith [hz.2]
  have h2 : 1 - z ≤ 1 := by linarith [hz.1]
  have hz2 : z ≠ 2 := by linarith [hz.2]
  have hp := a_sq_mul_b_nonneg_le_8_9 hz.1 h1
  rw [a_sq_mul_b_eq z hz2] at hp
  have hpow : 128 ^ M * z ^ (3 * M) * (1 - z) ^ (5 * M) ≤ (8 / 9 : ℝ) ^ M := by
    have hid : 128 ^ M * z ^ (3 * M) * (1 - z) ^ (5 * M) = (128 * z ^ 3 * (1 - z) ^ 5) ^ M := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [hid]
    exact pow_le_pow_left₀ hp.1 hp.2 M
  have h_p2_le : |p2_z M z| ≤ 1792 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
    dsimp [p2_z]
    have hz_p : 0 ≤ z ^ (3 * M) * (1 - z) ^ (5 * M) :=
      mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg h1mz_nn _)
    have t1 : |z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 4)| ≤ z ^ (3 * M) * (1 - z) ^ (5 * M) := by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg h1mz_nn _)), pow_succ, pow_add]
      calc (z ^ (3 * M) * z) * ((1 - z) ^ (5 * M) * (1 - z) ^ 4)
          = (z ^ (3 * M) * (1 - z) ^ (5 * M)) * (z * (1 - z) ^ 4) := by ring
        _ ≤ z ^ (3 * M) * (1 - z) ^ (5 * M) :=
          mul_le_of_le_one_right hz_p (mul_le_one₀ h1 (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2))
    have t2 : |z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 5)| ≤ z ^ (3 * M) * (1 - z) ^ (5 * M) := by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg h1mz_nn _)), pow_succ, pow_add]
      calc (z ^ (3 * M) * z) * ((1 - z) ^ (5 * M) * (1 - z) ^ 5)
          = (z ^ (3 * M) * (1 - z) ^ (5 * M)) * (z * (1 - z) ^ 5) := by ring
        _ ≤ z ^ (3 * M) * (1 - z) ^ (5 * M) :=
          mul_le_of_le_one_right hz_p (mul_le_one₀ h1 (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2))
    have t3 : |2 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 3)| ≤ 2 * (z ^ (3 * M) * (1 - z) ^ (5 * M)) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz.1 _)) (pow_nonneg h1mz_nn _)),
        pow_add z (3 * M) 2, pow_add (1 - z) (5 * M) 3]
      calc 2 * (z ^ (3 * M) * z ^ 2) * ((1 - z) ^ (5 * M) * (1 - z) ^ 3)
          = 2 * ((z ^ (3 * M) * (1 - z) ^ (5 * M)) * (z ^ 2 * (1 - z) ^ 3)) := by ring
        _ ≤ 2 * (z ^ (3 * M) * (1 - z) ^ (5 * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hz_p
            (mul_le_one₀ (pow_le_one₀ hz.1 h1) (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2))) (by norm_num)
    have t4 : |3 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 4)| ≤ 3 * (z ^ (3 * M) * (1 - z) ^ (5 * M)) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz.1 _)) (pow_nonneg h1mz_nn _)),
        pow_add z (3 * M) 2, pow_add (1 - z) (5 * M) 4]
      calc 3 * (z ^ (3 * M) * z ^ 2) * ((1 - z) ^ (5 * M) * (1 - z) ^ 4)
          = 3 * ((z ^ (3 * M) * (1 - z) ^ (5 * M)) * (z ^ 2 * (1 - z) ^ 4)) := by ring
        _ ≤ 3 * (z ^ (3 * M) * (1 - z) ^ (5 * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hz_p
            (mul_le_one₀ (pow_le_one₀ hz.1 h1) (pow_nonneg h1mz_nn _) (pow_le_one₀ h1mz_nn h2))) (by norm_num)
    have hpoly : |z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 4) +
        z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 5) -
        2 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 3) -
        3 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 4)| ≤
        7 * (z ^ (3 * M) * (1 - z) ^ (5 * M)) := by
      have h12 := abs_sub_le (z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 4) +
          z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 5) - 2 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 3))
        0 (3 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 4))
      have h34 := abs_sub_le (z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 4) +
          z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 5)) 0 (2 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 3))
      have h56 := abs_add_le (z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 4))
        (z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 5))
      simp only [sub_zero, zero_sub, abs_neg] at h12 h34
      linarith [t1, t2, t3, t4, h12, h34, h56]
    have hcf : |c_f (2 * M + 2)| ≤ 1 := by rw [abs_of_nonneg (c_f_nonneg _)]; exact c_f_le_one _
    have hcg : |c_g M| ≤ 1 := by rw [abs_of_nonneg (c_g_nonneg _)]; exact c_g_le_one _
    have hM3 : ((2 * M + 2 : ℕ) : ℝ) ^ 3 * 32 ≤ 256 * (M + 1 : ℝ) ^ 4 := by
      have hM1 : (1 : ℝ) ≤ (M + 1 : ℝ) := by linarith [𝓒               (α := ℝ) M]
      push_cast
      have hc : (2 * (M : ℝ) + 2) ^ 3 * 32 = 256 * ((M : ℝ) + 1) ^ 3 := by ring
      nlinarith [pow_nonneg (by positivity : 0 ≤ (M : ℝ) + 1) 3]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ ((2 * M + 2 : ℕ) : ℝ) ^ 3 * 32),
      abs_of_nonneg (by positivity : 0 ≤ (128 : ℝ) ^ M)]
    calc ((2 * M + 2 : ℕ) : ℝ) ^ 3 * 32 * |c_f (2 * M + 2)| * |c_g M| * 128 ^ M *
          |z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 4) +
            z ^ (3 * M + 1) * (1 - z) ^ (5 * M + 5) -
            2 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 3) -
            3 * z ^ (3 * M + 2) * (1 - z) ^ (5 * M + 4)|
        ≤ (256 * (M + 1 : ℝ) ^ 4) * 1 * 1 * 128 ^ M * (7 * (z ^ (3 * M) * (1 - z) ^ (5 * M))) := by
          gcongr
      _ = 1792 * ((M + 1 : ℝ) ^ 4 * (128 ^ M * z ^ (3 * M) * (1 - z) ^ (5 * M))) := by ring
      _ ≤ 1792 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by gcongr
  have h_p1_le := p1_bound_Icc M hz
  dsimp [I_term]
  have htri1 := abs_add_le (p1a_z M z + p1b_z M z) (p2_z M z)
  have htri2 := abs_add_le (p1a_z M z) (p1b_z M z)
  have hnn : 0 ≤ (M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M := by positivity
  linarith [h_p1_le, h_p2_le, htri1, htri2, hnn]

private lemma extraR_bound_Icc (M : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (1 / 2 : ℝ) 1) :
    |extra_R1 M z + extra_R2 M z| ≤ 300 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
  have h2z_pos : 0 < 2 - z := by linarith [hz.2]
  have ha := a_fn_le_3_4 hz.1 hz.2
  have h1mz_nn : 0 ≤ 1 - z := by linarith [hz.2]
  have h1mz2 : |1 - z / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have h_R1 : |extra_R1 M z| ≤ 36 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
    cases M with
    | zero => simp [extra_R1]
    | succ k =>
      dsimp [extra_R1, f2m, f_term]
      have hab := a_sq_mul_b_nonneg_le_8_9 (by linarith [hz.1]) hz.2
      have h2z : 0 < (2 - z) ^ 3 := pow_pos h2z_pos 3
      have hb_nn : 0 ≤ b_fn z := by
        dsimp [b_fn]
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hz.1])) h1mz_nn) (sq_nonneg _)
      have hp_k : a_fn z ^ (2 * k) * b_fn z ^ k ≤ (8 / 9 : ℝ) ^ k := by
        rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ hab.1 hab.2 k
      have ha_2 : a_fn z ^ (2 * (k + 1)) * b_fn z ^ k ≤ (8 / 9 : ℝ) ^ k := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, mul_assoc, mul_comm (a_fn z ^ 2),
          ← mul_assoc]
        exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb_nn _))
          (by nlinarith [ha.1, ha.2])).trans hp_k
      have ha_3 : a_fn z ^ (2 * (k + 1) + 1) * b_fn z ^ k ≤ (8 / 9 : ℝ) ^ k := by
        rw [pow_succ, mul_assoc, mul_comm (a_fn z), ← mul_assoc]
        exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb_nn _))
          (ha.2.trans (by norm_num))).trans ha_2
      have hf2_le : |(f_term (2 * (k + 1)) z + f_term (2 * (k + 1) + 1) z) * b_fn z ^ k| ≤
          2 * (8 / 9 : ℝ) ^ k := by
        dsimp [f_term]
        have hcf1 : |c_f (2 * (k + 1))| ≤ 1 := by rw [abs_of_nonneg (c_f_nonneg _)]; exact c_f_le_one _
        have hcf2 : |c_f (2 * (k + 1) + 1)| ≤ 1 := by rw [abs_of_nonneg (c_f_nonneg _)]; exact c_f_le_one _
        have h1 : 0 ≤ a_fn z ^ (2 * (k + 1)) * b_fn z ^ k :=
          mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb_nn _)
        have h2 : 0 ≤ a_fn z ^ (2 * (k + 1) + 1) * b_fn z ^ k :=
          mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb_nn _)
        calc |((1 - z / 2) * c_f (2 * (k + 1)) * a_fn z ^ (2 * (k + 1)) +
                (1 - z / 2) * c_f (2 * (k + 1) + 1) * a_fn z ^ (2 * (k + 1) + 1)) * b_fn z ^ k|
            ≤ |(1 - z / 2) * c_f (2 * (k + 1)) * (a_fn z ^ (2 * (k + 1)) * b_fn z ^ k)| +
              |(1 - z / 2) * c_f (2 * (k + 1) + 1) * (a_fn z ^ (2 * (k + 1) + 1) * b_fn z ^ k)| := by
                have := abs_add_le ((1 - z / 2) * c_f (2 * (k + 1)) * a_fn z ^ (2 * (k + 1)) * b_fn z ^ k)
                  ((1 - z / 2) * c_f (2 * (k + 1) + 1) * a_fn z ^ (2 * (k + 1) + 1) * b_fn z ^ k)
                simpa [add_mul, mul_assoc] using this
          _ = |1 - z / 2| * |c_f (2 * (k + 1))| * (a_fn z ^ (2 * (k + 1)) * b_fn z ^ k) +
              |1 - z / 2| * |c_f (2 * (k + 1) + 1)| * (a_fn z ^ (2 * (k + 1) + 1) * b_fn z ^ k) := by
                simp only [abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
          _ ≤ 1 * 1 * (8 / 9 : ℝ) ^ k + 1 * 1 * (8 / 9 : ℝ) ^ k := by gcongr
          _ = 2 * (8 / 9 : ℝ) ^ k := by ring
      have hfac : |8 * (2 - 3 * z) / (2 - z) ^ 3| ≤ 16 := by
        rw [abs_div, abs_of_pos h2z]
        have hnum : |8 * (2 - 3 * z)| ≤ 16 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
        have hden : 1 ≤ (2 - z) ^ 3 := one_le_pow₀ (by linarith [hz.2])
        exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [hnum, hden])
      have hcg : |c_g (k + 1)| ≤ 1 := by rw [abs_of_nonneg (c_g_nonneg _)]; exact c_g_le_one _
      have hM3 : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((k + 1 : ℝ) + 1) ^ 4 := by
        have hk1 : (1 : ℝ) ≤ (k + 1 + 1 : ℝ) := by linarith
        push_cast
        calc ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1 + 1) ^ 3 := by gcongr; linarith
          _ ≤ ((k : ℝ) + 1 + 1) ^ 4 := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hk1
      have heq : ((k + 1 : ℕ) : ℝ) ^ 3 * ((1 - z / 2) * c_f (2 * (k + 1)) * a_fn z ^ (2 * (k + 1)) +
            (1 - z / 2) * c_f (2 * (k + 1) + 1) * a_fn z ^ (2 * (k + 1) + 1)) *
            c_g (k + 1) * b_fn z ^ k * (8 * (2 - 3 * z) / (2 - z) ^ 3) =
          ((k + 1 : ℕ) : ℝ) ^ 3 * ((f_term (2 * (k + 1)) z + f_term (2 * (k + 1) + 1) z) * b_fn z ^ k) *
            c_g (k + 1) * (8 * (2 - 3 * z) / (2 - z) ^ 3) := by
        dsimp [f_term]; ring
      rw [heq, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 3)]
      calc ((k + 1 : ℕ) : ℝ) ^ 3 * |(f_term (2 * (k + 1)) z + f_term (2 * (k + 1) + 1) z) * b_fn z ^ k| *
            |c_g (k + 1)| * |8 * (2 - 3 * z) / (2 - z) ^ 3|
          ≤ ((k + 1 : ℝ) + 1) ^ 4 * (2 * (8 / 9 : ℝ) ^ k) * 1 * 16 := by gcongr
        _ = 36 * ((((k + 1 : ℕ) : ℝ) + 1) ^ 4 * (8 / 9 : ℝ) ^ (k + 1)) := by
            rw [pow_succ]; push_cast; ring
  have h_R2 : |extra_R2 M z| ≤ 128 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
    dsimp [extra_R2]
    have hg_le : ∀ j ∈ 𝒜            M, |a_fn z ^ (2 * M + 1) * g_term j z| ≤ (8 / 9 : ℝ) ^ M := by
      intro j hj
      have hj_le : j ≤ M := le_of_lt (𝒲.mp                hj)
      have hp := prod_a_b_bound_right hz.1 hz.2 hj_le
      have hcg : |c_g j| ≤ 1 := by rw [abs_of_nonneg (c_g_nonneg _)]; exact c_g_le_one _
      dsimp [g_term]
      have hb : 0 ≤ b_fn z := by
        dsimp [b_fn]
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hz.1])) h1mz_nn) (sq_nonneg _)
      have h_ab : 0 ≤ a_fn z ^ (2 * M + 1) * b_fn z ^ j :=
        mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg hb _)
      calc |a_fn z ^ (2 * M + 1) * (c_g j * b_fn z ^ j)|
          = |c_g j| * (a_fn z ^ (2 * M + 1) * b_fn z ^ j) := by
            rw [show a_fn z ^ (2 * M + 1) * (c_g j * b_fn z ^ j) =
              c_g j * (a_fn z ^ (2 * M + 1) * b_fn z ^ j) by ring, abs_mul, abs_of_nonneg h_ab]
        _ ≤ 1 * (8 / 9 : ℝ) ^ M := by gcongr
        _ = (8 / 9 : ℝ) ^ M := one_mul _
    have hsum_le : |∑ j ∈ 𝒜            M, a_fn z ^ (2 * M + 1) * g_term j z| ≤
        (M + 1 : ℝ) * (8 / 9 : ℝ) ^ M := by
      calc |∑ j ∈ 𝒜            M, a_fn z ^ (2 * M + 1) * g_term j z|
          ≤ ∑ j ∈ 𝒜            M, |a_fn z ^ (2 * M + 1) * g_term j z| := 𝓨                         _ _
        _ ≤ ∑ _j ∈ 𝒜            M, (8 / 9 : ℝ) ^ M := 𝓲                 hg_le
        _ = (M : ℝ) * (8 / 9 : ℝ) ^ M := by simp [𝓳               , nsmul_eq_mul]
        _ ≤ (M + 1 : ℝ) * (8 / 9 : ℝ) ^ M := by
            gcongr; linarith
    have hfac : |16 * (1 - z) * (1 - 2 * (1 - z) ^ 2) / (2 - z)| ≤ 16 := by
      rw [abs_div, abs_of_pos h2z_pos]
      have h1 : |1 - z| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have h2 : |1 - 2 * (1 - z) ^ 2| ≤ 1 := by
        have hsq : (1 - z) ^ 2 ≤ 1 / 4 := by nlinarith [hz.1, hz.2]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (1 - z)]⟩
      have hnum : |16 * (1 - z) * (1 - 2 * (1 - z) ^ 2)| ≤ 16 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        calc 16 * |1 - z| * |1 - 2 * (1 - z) ^ 2|
            ≤ 16 * 1 * 1 := by gcongr
          _ = 16 := by ring
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [hnum, hz.2])
    have hcf : |c_f (2 * M + 2)| ≤ 1 := by rw [abs_of_nonneg (c_f_nonneg _)]; exact c_f_le_one _
    have heq : -((2 * (M : ℝ) + 2) ^ 3 * c_f (2 * M + 2) * a_fn z ^ (2 * M + 1) *
          (∑ j ∈ 𝒜            M, g_term j z) * (16 * (1 - z) * (1 - 2 * (1 - z) ^ 2) / (2 - z))) =
        -((2 * (M : ℝ) + 2) ^ 3 * c_f (2 * M + 2) *
          (∑ j ∈ 𝒜            M, a_fn z ^ (2 * M + 1) * g_term j z) *
          (16 * (1 - z) * (1 - 2 * (1 - z) ^ 2) / (2 - z))) := by
      rw [mul_assoc ((2 * (M : ℝ) + 2) ^ 3 * c_f (2 * M + 2)) (a_fn z ^ (2 * M + 1)) _,
        𝒾             ]
    rw [heq, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2 * (M : ℝ) + 2) ^ 3)]
    calc (2 * (M : ℝ) + 2) ^ 3 * |c_f (2 * M + 2)| *
          |∑ j ∈ 𝒜            M, a_fn z ^ (2 * M + 1) * g_term j z| *
          |16 * (1 - z) * (1 - 2 * (1 - z) ^ 2) / (2 - z)|
        ≤ (8 * (M + 1 : ℝ) ^ 3) * 1 * ((M + 1 : ℝ) * (8 / 9 : ℝ) ^ M) * 16 := by
          have h8 : (2 * (M : ℝ) + 2) ^ 3 = 8 * (M + 1 : ℝ) ^ 3 := by ring
          rw [h8]; gcongr
      _ = 128 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by ring
  calc |extra_R1 M z + extra_R2 M z|
      ≤ |extra_R1 M z| + |extra_R2 M z| := abs_add_le _ _
    _ ≤ 300 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
        have hnn : 0 ≤ (M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M := by positivity
        linarith [h_R1, h_R2, hnn]

private lemma rem_tendsto_zero :
    𝒪              (fun M : ℕ =>
      (∫ z in (0 : ℝ)..(1 / 2), I_term M z) -
        (∫ z in (0 : ℝ)..(1 / 2), err_L M z) +
        (∫ z in (1 / 2 : ℝ)..1, (extra_R1 M z + extra_R2 M z)))
      𝒬            (𝓝 0) := by
  have hgeom4 : 𝒪              (fun M : ℕ => (M : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) 𝒬            (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num) (by norm_num)
  have hbase_lim : 𝒪              (fun M : ℕ => 5000 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M))
      𝒬            (𝓝 0) := by
    have hshift : 𝒪              (fun M : ℕ => ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ (M + 1)))
        𝒬            (𝓝 0) := by
      have h1 := hgeom4.comp (𝓎                            1)
      refine h1.congr fun M => by simp [𝓚           , 𝓓           ]
    have h2 : 𝒪              (fun M : ℕ => (5000 * (9 / 8 : ℝ)) * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ (M + 1)))
        𝒬            (𝓝 ((5000 * (9 / 8 : ℝ)) * 0)) := hshift.const_mul (5000 * (9 / 8 : ℝ))
    rw [mul_zero] at h2
    refine h2.congr fun M => by rw [pow_succ (8 / 9 : ℝ) M]; ring
  refine squeeze_zero_norm ?_ hbase_lim
  intro M
  have hint1 : |∫ z in (0 : ℝ)..(1 / 2), I_term M z| ≤
      2000 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1 / 2)
      (C := 4000 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M)) fun z hz => by
        rw [𝓜              (by norm_num)] at hz
        rw [𝒰               ]
        exact I_term_bound_Icc M ⟨hz.1.le, hz.2⟩
    change |∫ z in (0 : ℝ)..(1 / 2), I_term M z| ≤
      4000 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) * |(1 / 2 : ℝ) - 0| at hnorm
    linarith [show |(1 / 2 : ℝ) - 0| = 1 / 2 by norm_num]
  have hint2 : |∫ z in (0 : ℝ)..(1 / 2), err_L M z| ≤
      16 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1 / 2)
      (C := 32 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M)) fun z hz => by
        rw [𝓜              (by norm_num)] at hz
        rw [𝒰               ]
        exact errL_bound_Icc M ⟨hz.1.le, hz.2⟩
    change |∫ z in (0 : ℝ)..(1 / 2), err_L M z| ≤
      32 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) * |(1 / 2 : ℝ) - 0| at hnorm
    linarith [show |(1 / 2 : ℝ) - 0| = 1 / 2 by norm_num]
  have hint3 : |∫ z in (1 / 2 : ℝ)..1, (extra_R1 M z + extra_R2 M z)| ≤
      150 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 1)
      (C := 300 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M)) fun z hz => by
        rw [𝓜              (by norm_num)] at hz
        rw [𝒰               ]
        exact extraR_bound_Icc M ⟨hz.1.le, hz.2⟩
    change |∫ z in (1 / 2 : ℝ)..1, (extra_R1 M z + extra_R2 M z)| ≤
      300 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M) * |(1 : ℝ) - 1 / 2| at hnorm
    linarith [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
  change |(∫ z in (0 : ℝ)..(1 / 2), I_term M z) - (∫ z in (0 : ℝ)..(1 / 2), err_L M z) +
      (∫ z in (1 / 2 : ℝ)..1, (extra_R1 M z + extra_R2 M z))| ≤
    5000 * ((M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M)
  have h12 := abs_sub_le (∫ z in (0 : ℝ)..(1 / 2), I_term M z) 0 (∫ z in (0 : ℝ)..(1 / 2), err_L M z)
  simp only [sub_zero, zero_sub, abs_neg] at h12
  have htri := abs_add_le ((∫ z in (0 : ℝ)..(1 / 2), I_term M z) - ∫ z in (0 : ℝ)..(1 / 2), err_L M z)
    (∫ z in (1 / 2 : ℝ)..1, (extra_R1 M z + extra_R2 M z))
  have hnn : 0 ≤ (M + 1 : ℝ) ^ 4 * (8 / 9 : ℝ) ^ M := by positivity
  linarith [hint1, hint2, hint3, h12, htri, hnn]

private lemma bracket_F_M_G_M_tendsto :
    𝒪              (fun M : ℕ => bracket (F_M M) (G_M M) (1 / 2))
      𝒬            (𝓝 (bracket F_sum G_sum (1 / 2))) := by
  let w_a : ℝ := 3 / 4
  let w_b : ℝ := 8 / 9
  have ha_half : a_fn (1 / 2) = w_a := by norm_num [a_fn, w_a]
  have hb_half : b_fn (1 / 2) = w_b := by norm_num [b_fn, w_b]
  have ha_lt : |w_a| < 1 := by norm_num [w_a]
  have hb_lt : |w_b| < 1 := by norm_num [w_b]
  let P_f : ℕ → ℝ → ℝ := fun N w => ∑ i ∈ 𝒜            N, c_f i * w ^ i
  let P_g : ℕ → ℝ → ℝ := fun N w => ∑ j ∈ 𝒜            N, c_g j * w ^ j
  have h_sum_tendsto : ∀ {c : ℕ → ℝ}, (∀ k, |c k| ≤ 1) → ∀ {w : ℝ}, |w| < 1 →
      𝒪              (fun N => ∑ k ∈ 𝒜            N, c k * w ^ k) 𝒬           
        (𝓝 (∑' k : ℕ, c k * w ^ k)) ∧
      𝒪              (fun N => ∑ k ∈ 𝒜            N, (k : ℝ) * c k * w ^ (k - 1)) 𝒬           
        (𝓝 (∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1)) * w ^ k)) ∧
      𝒪              (fun N => ∑ k ∈ 𝒜            N, (k : ℝ) * ((k : ℝ) - 1) * c k * w ^ (k - 2))
        𝒬            (𝓝 (∑' k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)) * w ^ k)) := by
    intro c hc w hw
    have hc0 : ∀ k : ℕ, |c k| ≤ (k + 1 : ℝ) ^ 0 * 1 := fun k => by simpa using hc k
    have hs0 := scalarsSeries_summable 0 1 zero_le_one hc0 hw
    let c1 : ℕ → ℝ := fun k => (k + 1 : ℝ) * c (k + 1)
    have hc1 : ∀ k : ℕ, |c1 k| ≤ (k + 1 : ℝ) ^ 1 * 1 := fun k => by
      dsimp [c1]; rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith [hc (k + 1)]
    have hs1 := scalarsSeries_summable 1 1 zero_le_one hc1 hw
    let c2 : ℕ → ℝ := fun k => (k + 1 : ℝ) * (k + 2 : ℝ) * c (k + 2)
    have hc2 : ∀ k : ℕ, |c2 k| ≤ (k + 1 : ℝ) ^ 2 * 2 := fun k => by
      dsimp [c2]; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have : (k + 1 : ℝ) * (k + 2 : ℝ) ≤ 2 * (k + 1 : ℝ) ^ 2 := by nlinarith
      calc (k + 1 : ℝ) * (k + 2 : ℝ) * |c (k + 2)|
          ≤ (k + 1 : ℝ) * (k + 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (hc (k + 2)) (by positivity)
        _ ≤ (k + 1 : ℝ) ^ 2 * 2 := by linarith
    have hs2 := scalarsSeries_summable 2 2 (by norm_num) hc2 hw
    refine ⟨hs0.hasSum.tendsto_sum_nat, ?_, ?_⟩
    · have h1 := hs1.hasSum.tendsto_sum_nat
      have hshift : 𝒪              (fun N => ∑ k ∈ 𝒜            (N + 1), (k : ℝ) * c k * w ^ (k - 1))
          𝒬            (𝓝 (∑' k : ℕ, c1 k * w ^ k)) := by
        refine h1.congr fun N => ?_
        rw [𝓗                     ]
        simp [c1]
      exact (𝓣                                1).mp hshift
    · have h2 := hs2.hasSum.tendsto_sum_nat
      have hshift : 𝒪              (fun N => ∑ k ∈ 𝒜            (N + 2),
          (k : ℝ) * ((k : ℝ) - 1) * c k * w ^ (k - 2)) 𝒬            (𝓝 (∑' k : ℕ, c2 k * w ^ k)) := by
        refine h2.congr fun N => ?_
        rw [𝓗                     , 𝓗                     ]
        simp [c2, 𝓚           , 𝓓           ]
        refine 𝒯                rfl fun k _ => by push_cast; ring
      exact (𝓣                                2).mp hshift
  -- Compute P_f', P_f'', P_g', P_g'' and relate bracket (F_M M) (G_M M) (1/2) to bracket F_sum G_sum (1/2):
  have hPf_d : ∀ N : ℕ, ∀ t : ℝ,
      deriv (P_f N) t = ∑ k ∈ 𝒜            N, (k : ℝ) * c_f k * t ^ (k - 1) ∧
      deriv (deriv (P_f N)) t = ∑ k ∈ 𝒜            N, (k : ℝ) * ((k : ℝ) - 1) * c_f k * t ^ (k - 2) := by
    intro N t
    have h1 : ∀ s : ℝ, HasDerivAt (P_f N) (∑ k ∈ 𝒜            N, (k : ℝ) * c_f k * s ^ (k - 1)) s := by
      intro s
      have hs := HasDerivAt.fun_sum (u := 𝒜            N) fun k _ => ((hasDerivAt_pow k s).const_mul (c_f k))
      change HasDerivAt (P_f N) _ s at hs
      refine hs.congr_deriv ?_
      refine 𝒯                rfl fun k _ => by ring
    have h2 : HasDerivAt (deriv (P_f N))
        (∑ k ∈ 𝒜            N, (k : ℝ) * ((k : ℝ) - 1) * c_f k * t ^ (k - 2)) t := by
      have hev : deriv (P_f N) = fun s => ∑ k ∈ 𝒜            N, (k : ℝ) * c_f k * s ^ (k - 1) := by
        ext s; exact (h1 s).deriv
      rw [hev]
      have hs := HasDerivAt.fun_sum (u := 𝒜            N) fun k _ => ((hasDerivAt_pow (k - 1) t).const_mul ((k : ℝ) * c_f k))
      refine hs.congr_deriv ?_
      refine 𝒯                rfl fun k _ => ?_
      rcases k with _ | _ | k
      · simp
      · simp
      · simp only [𝓇                 ]; push_cast; ring
    exact ⟨(h1 t).deriv, h2.deriv⟩
  have hPg_d : ∀ N : ℕ, ∀ t : ℝ,
      deriv (P_g N) t = ∑ k ∈ 𝒜            N, (k : ℝ) * c_g k * t ^ (k - 1) ∧
      deriv (deriv (P_g N)) t = ∑ k ∈ 𝒜            N, (k : ℝ) * ((k : ℝ) - 1) * c_g k * t ^ (k - 2) := by
    intro N t
    have h1 : ∀ s : ℝ, HasDerivAt (P_g N) (∑ k ∈ 𝒜            N, (k : ℝ) * c_g k * s ^ (k - 1)) s := by
      intro s
      have hs := HasDerivAt.fun_sum (u := 𝒜            N) fun k _ => ((hasDerivAt_pow k s).const_mul (c_g k))
      change HasDerivAt (P_g N) _ s at hs
      refine hs.congr_deriv ?_
      refine 𝒯                rfl fun k _ => by ring
    have h2 : HasDerivAt (deriv (P_g N))
        (∑ k ∈ 𝒜            N, (k : ℝ) * ((k : ℝ) - 1) * c_g k * t ^ (k - 2)) t := by
      have hev : deriv (P_g N) = fun s => ∑ k ∈ 𝒜            N, (k : ℝ) * c_g k * s ^ (k - 1) := by
        ext s; exact (h1 s).deriv
      rw [hev]
      have hs := HasDerivAt.fun_sum (u := 𝒜            N) fun k _ => ((hasDerivAt_pow (k - 1) t).const_mul ((k : ℝ) * c_g k))
      refine hs.congr_deriv ?_
      refine 𝒯                rfl fun k _ => ?_
      rcases k with _ | _ | k
      · simp
      · simp
      · simp only [𝓇                 ]; push_cast; ring
    exact ⟨(h1 t).deriv, h2.deriv⟩
  have hPf_ana : ∀ N : ℕ, AnalyticOnNhd ℝ (P_f N) 𝔄        := fun N t _ =>
    analyticAt_finset_sum (𝒜            N) (fun k s => c_f k * s ^ k) fun k _ =>
      analyticAt_const.mul (analyticAt_id.pow k)
  have hPg_ana : ∀ N : ℕ, AnalyticOnNhd ℝ (P_g N) 𝔄        := fun N t _ =>
    analyticAt_finset_sum (𝒜            N) (fun k s => c_g k * s ^ k) fun k _ =>
      analyticAt_const.mul (analyticAt_id.pow k)
  have hD_half : ∀ {h : ℝ → ℝ}, AnalyticAt ℝ h (1 / 2) →
      D_op h (1 / 2) = (1 / 4 : ℝ) * deriv h (1 / 2) ∧
      D_op (D_op h) (1 / 2) = (1 / 16 : ℝ) * deriv (deriv h) (1 / 2) := by
    intro h hh
    refine ⟨by dsimp [D_op]; ring, ?_⟩
    have hD1 : ∀ t : ℝ, D_op h t = (t * (1 - t)) * deriv h t := fun _ => rfl
    have hp : HasDerivAt (fun s : ℝ => s * (1 - s)) 0 (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).mul ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)).congr_deriv
        (by dsimp; ring)
    have hd := hp.mul hh.deriv.differentiableAt.hasDerivAt
    change HasDerivAt (D_op h) _ (1 / 2) at hd
    rw [show D_op (D_op h) (1 / 2) = (1 / 2 : ℝ) * (1 - 1 / 2) * deriv (D_op h) (1 / 2) from rfl,
      hd.deriv]
    ring
  have ha_d1 : deriv a_fn (1 / 2) = -2 := by rw [(a_fn_hasDerivAt (1 / 2)).deriv]; norm_num
  have ha_d2 : deriv (deriv a_fn) (1 / 2) = -4 := by
    have hev : deriv a_fn = fun s => -8 * (1 - s) * (1 - 2 * (1 - s) ^ 2) := by
      ext s; exact (a_fn_hasDerivAt s).deriv
    have h1 : HasDerivAt (fun s : ℝ => -8 * (1 - s)) 8 (1 / 2) :=
      (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).const_mul (-8)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 - 2 * (1 - s) ^ 2) (4 * (1 - 1 / 2)) (1 / 2) :=
      (((((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).pow 2).const_mul 2).const_sub 1).congr_deriv
        (by dsimp; ring)
    have hm := h1.mul h2
    change HasDerivAt (fun s : ℝ => -8 * (1 - s) * (1 - 2 * (1 - s) ^ 2)) _ (1 / 2) at hm
    rw [hev, hm.deriv]; norm_num
  have hb_d1 : deriv b_fn (1 / 2) = 32 / 27 := by
    rw [(b_fn_hasDerivAt (z := (1 / 2 : ℝ)) (by norm_num)).deriv]; norm_num
  have hb_d2 : deriv (deriv b_fn) (1 / 2) = -128 / 27 := by
    have hev : deriv b_fn =ᶠ[𝓝 (1 / 2 : ℝ)] fun s => 8 * (2 - 3 * s) / (2 - s) ^ 3 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 2)] with s hs
      exact (b_fn_hasDerivAt (ne_of_lt hs)).deriv
    have hn : HasDerivAt (fun s : ℝ => 8 * (2 - 3 * s)) (-24) (1 / 2) :=
      ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).const_sub 2).const_mul 8).congr_deriv (by ring)
    have hd : HasDerivAt (fun s : ℝ => (2 - s) ^ 3) (-3 * (2 - 1 / 2 : ℝ) ^ 2) (1 / 2) :=
      (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 2).pow 3).congr_deriv (by dsimp; ring)
    rw [((hn.div hd (by norm_num)).congr_of_eventuallyEq hev).deriv]
    norm_num
  have hD_comp_f : ∀ {S : ℝ → ℝ}, AnalyticAt ℝ S w_a →
      D_op (fun t => (1 - t / 2) * S (a_fn t)) (1 / 2) =
        (-1 / 8 : ℝ) * S w_a + (-3 / 8 : ℝ) * deriv S w_a ∧
      D_op (D_op (fun t => (1 - t / 2) * S (a_fn t))) (1 / 2) =
        (-1 / 16 : ℝ) * deriv S w_a + (3 / 16 : ℝ) * deriv (deriv S) w_a := by
    intro S hS
    have ha_ana := a_fn_analytic (1 / 2) (by norm_num)
    have hk_ana : AnalyticAt ℝ (fun t => S (a_fn t)) (1 / 2) := by
      rw [← ha_half] at hS; exact hS.comp ha_ana
    have hf_ana : AnalyticAt ℝ (fun t => (1 - t / 2) * S (a_fn t)) (1 / 2) :=
      (analyticAt_const.sub (analyticAt_id.div analyticAt_const (by norm_num))).mul hk_ana
    have hcomp := comp_three_derivs (by rwa [ha_half]) ha_ana
    have hD := hD_half hf_ana
    have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 - s / 2) (-1 / 2) t := fun t =>
      (((hasDerivAt_id t).div_const 2).const_sub 1).congr_deriv (by ring)
    have hfd1 : deriv (fun t => (1 - t / 2) * S (a_fn t)) (1 / 2) =
        (3 / 4 : ℝ) * deriv (fun t => S (a_fn t)) (1 / 2) - 1 / 2 * S w_a := by
      have hd := (hlin (1 / 2)).mul hk_ana.differentiableAt.hasDerivAt
      change HasDerivAt (fun t => (1 - t / 2) * S (a_fn t)) _ (1 / 2) at hd
      rw [hd.deriv, ha_half]; ring
    have hfd2 : deriv (deriv (fun t => (1 - t / 2) * S (a_fn t))) (1 / 2) =
        (3 / 4 : ℝ) * deriv (deriv (fun t => S (a_fn t))) (1 / 2) - deriv (fun t => S (a_fn t)) (1 / 2) := by
      rcases hk_ana.exists_ball_analyticOnNhd with ⟨rk, hrk, hUk⟩
      have hev : deriv (fun t => (1 - t / 2) * S (a_fn t)) =ᶠ[𝓝 (1 / 2 : ℝ)]
          fun t => (1 - t / 2) * deriv (fun s => S (a_fn s)) t - 1 / 2 * S (a_fn t) := by
        filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) hrk] with t ht
        have hm := (hlin t).mul (hUk t ht).differentiableAt.hasDerivAt
        change HasDerivAt (fun s => (1 - s / 2) * S (a_fn s)) _ t at hm
        rw [hm.deriv]; ring
      have hd := ((hlin (1 / 2)).mul hk_ana.deriv.differentiableAt.hasDerivAt).sub
        (hk_ana.differentiableAt.hasDerivAt.const_mul (1 / 2))
      rw [(hd.congr_of_eventuallyEq hev).deriv]; ring
    rw [hD.1, hD.2, hfd1, hfd2, hcomp.1, hcomp.2.1, ha_half, ha_d1, ha_d2]
    exact ⟨by ring, by ring⟩
  have hD_comp_g : ∀ {S : ℝ → ℝ}, AnalyticAt ℝ S w_b →
      D_op (fun t => S (b_fn t)) (1 / 2) = (8 / 27 : ℝ) * deriv S w_b ∧
      D_op (D_op (fun t => S (b_fn t))) (1 / 2) =
        (-8 / 27 : ℝ) * deriv S w_b + (64 / 729 : ℝ) * deriv (deriv S) w_b := by
    intro S hS
    have hb_ana := b_fn_analytic (1 / 2) (by norm_num)
    have hg_ana : AnalyticAt ℝ (fun t => S (b_fn t)) (1 / 2) := by
      rw [← hb_half] at hS; exact hS.comp hb_ana
    have hcomp := comp_three_derivs (by rwa [hb_half]) hb_ana
    have hD := hD_half hg_ana
    rw [hD.1, hD.2, hcomp.1, hcomp.2.1, hb_half, hb_d1, hb_d2]
    exact ⟨by ring, by ring⟩
  have hFM_eq : ∀ M : ℕ, F_M M = fun t => (1 - t / 2) * P_f (2 * M + 2) (a_fn t) := by
    intro M; ext t; dsimp [F_M, P_f, f_term]
    rw [𝒾             ]; refine 𝒯                rfl fun i _ => by ring
  have hGM_eq : ∀ M : ℕ, G_M M = fun t => P_g (M + 1) (b_fn t) := fun _ => rfl
  have hFs_ev : F_sum =ᶠ[𝓝 (1 / 2 : ℝ)] fun t => (1 - t / 2) * S_f (a_fn t) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 11 / 10)] with t ht
    exact F_sum_eq_S_f ht.1 ht.2
  have hGs_ev : G_sum =ᶠ[𝓝 (1 / 2 : ℝ)] fun t => S_g (b_fn t) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 5 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 5)] with t ht
    exact G_sum_eq_S_g ht.1 ht.2
  have hFs_D : D_op F_sum (1 / 2) = (-1 / 8 : ℝ) * S_f w_a + (-3 / 8 : ℝ) * deriv S_f w_a ∧
      D_op (D_op F_sum) (1 / 2) = (-1 / 16 : ℝ) * deriv S_f w_a + (3 / 16 : ℝ) * deriv (deriv S_f) w_a := by
    have h1 := hD_comp_f (S_f_analytic w_a (by rw [Metric.mem_ball, dist_zero_right, 𝒰               ]; exact ha_lt))
    have hD1_ev : D_op F_sum =ᶠ[𝓝 (1 / 2 : ℝ)] D_op (fun t => (1 - t / 2) * S_f (a_fn t)) := by
      filter_upwards [hFs_ev.eventuallyEq_nhds] with t ht
      dsimp [D_op]; rw [ht.deriv_eq]
    rw [show D_op F_sum (1 / 2) = D_op (fun t => (1 - t / 2) * S_f (a_fn t)) (1 / 2) from hD1_ev.self_of_nhds,
      show D_op (D_op F_sum) (1 / 2) = D_op (D_op (fun t => (1 - t / 2) * S_f (a_fn t))) (1 / 2) by
        dsimp [D_op]; rw [hD1_ev.deriv_eq]]
    exact h1
  have hGs_D : D_op G_sum (1 / 2) = (8 / 27 : ℝ) * deriv S_g w_b ∧
      D_op (D_op G_sum) (1 / 2) = (-8 / 27 : ℝ) * deriv S_g w_b + (64 / 729 : ℝ) * deriv (deriv S_g) w_b := by
    have h1 := hD_comp_g (S_g_analytic w_b (by rw [Metric.mem_ball, dist_zero_right, 𝒰               ]; exact hb_lt))
    have hD1_ev : D_op G_sum =ᶠ[𝓝 (1 / 2 : ℝ)] D_op (fun t => S_g (b_fn t)) := by
      filter_upwards [hGs_ev.eventuallyEq_nhds] with t ht
      dsimp [D_op]; rw [ht.deriv_eq]
    rw [show D_op G_sum (1 / 2) = D_op (fun t => S_g (b_fn t)) (1 / 2) from hD1_ev.self_of_nhds,
      show D_op (D_op G_sum) (1 / 2) = D_op (D_op (fun t => S_g (b_fn t))) (1 / 2) by
        dsimp [D_op]; rw [hD1_ev.deriv_eq]]
    exact h1
  have hf_sum := h_sum_tendsto (fun i => by rw [abs_of_nonneg (c_f_nonneg i)]; exact c_f_le_one i) ha_lt
  have hg_sum := h_sum_tendsto (fun j => by rw [abs_of_nonneg (c_g_nonneg j)]; exact c_g_le_one j) hb_lt
  have hf_der := scalarsSeries_three_derivs (fun i => by rw [abs_of_nonneg (c_f_nonneg i)]; exact c_f_le_one i)
    (fun t ht => S_f_eq ht) ha_lt
  have hg_der := scalarsSeries_three_derivs (fun j => by rw [abs_of_nonneg (c_g_nonneg j)]; exact c_g_le_one j)
    (fun t ht => S_g_eq ht) hb_lt
  have hmono_f : 𝒪              (fun M : ℕ => 2 * M + 2) 𝒬            𝒬            := by
    rw [𝔎                         ]; intro b; refine ⟨b, fun a ha => by omega⟩
  have hmono_g : 𝒪              (fun M : ℕ => M + 1) 𝒬            𝒬            :=
    𝓎                            1
  have hPf0 : 𝒪              (fun M => P_f (2 * M + 2) w_a) 𝒬            (𝓝 (S_f w_a)) := by
    rw [S_f_eq ha_lt]; exact hf_sum.1.comp hmono_f
  have hPf1 : 𝒪              (fun M => deriv (P_f (2 * M + 2)) w_a) 𝒬            (𝓝 (deriv S_f w_a)) := by
    rw [hf_der.1]
    exact (hf_sum.2.1.comp hmono_f).congr fun M => (hPf_d (2 * M + 2) w_a).1.symm
  have hPf2 : 𝒪              (fun M => deriv (deriv (P_f (2 * M + 2))) w_a) 𝒬           
      (𝓝 (deriv (deriv S_f) w_a)) := by
    rw [hf_der.2.1]
    exact (hf_sum.2.2.comp hmono_f).congr fun M => (hPf_d (2 * M + 2) w_a).2.symm
  have hPg0 : 𝒪              (fun M => P_g (M + 1) w_b) 𝒬            (𝓝 (S_g w_b)) := by
    rw [S_g_eq hb_lt]; exact hg_sum.1.comp hmono_g
  have hPg1 : 𝒪              (fun M => deriv (P_g (M + 1)) w_b) 𝒬            (𝓝 (deriv S_g w_b)) := by
    rw [hg_der.1]
    exact (hg_sum.2.1.comp hmono_g).congr fun M => (hPg_d (M + 1) w_b).1.symm
  have hPg2 : 𝒪              (fun M => deriv (deriv (P_g (M + 1))) w_b) 𝒬           
      (𝓝 (deriv (deriv S_g) w_b)) := by
    rw [hg_der.2.1]
    exact (hg_sum.2.2.comp hmono_g).congr fun M => (hPg_d (M + 1) w_b).2.symm
  have hFM0 : 𝒪              (fun M => F_M M (1 / 2)) 𝒬            (𝓝 (F_sum (1 / 2))) := by
    have h1 : ∀ M : ℕ, F_M M (1 / 2) = (3 / 4 : ℝ) * P_f (2 * M + 2) w_a := fun M => by
      rw [hFM_eq M]; dsimp only; rw [ha_half]; ring
    have h2 : F_sum (1 / 2) = (3 / 4 : ℝ) * S_f w_a := by
      rw [hFs_ev.self_of_nhds]; dsimp only; rw [ha_half]; ring
    simp_rw [h1]; rw [h2]; exact hPf0.const_mul (3 / 4)
  have hGM0 : 𝒪              (fun M => G_M M (1 / 2)) 𝒬            (𝓝 (G_sum (1 / 2))) := by
    have h1 : ∀ M : ℕ, G_M M (1 / 2) = P_g (M + 1) w_b := fun M => by rw [hGM_eq M]; dsimp only; rw [hb_half]
    have h2 : G_sum (1 / 2) = S_g w_b := by rw [hGs_ev.self_of_nhds]; dsimp only; rw [hb_half]
    simp_rw [h1]; rw [h2]; exact hPg0
  have hFM1 : 𝒪              (fun M => D_op (F_M M) (1 / 2)) 𝒬            (𝓝 (D_op F_sum (1 / 2))) := by
    have h1 : ∀ M : ℕ, D_op (F_M M) (1 / 2) =
        (-1 / 8 : ℝ) * P_f (2 * M + 2) w_a + (-3 / 8 : ℝ) * deriv (P_f (2 * M + 2)) w_a := fun M => by
      rw [hFM_eq M]; exact (hD_comp_f (hPf_ana (2 * M + 2) w_a trivial)).1
    simp_rw [h1]; rw [hFs_D.1]
    exact (hPf0.const_mul (-1 / 8)).add (hPf1.const_mul (-3 / 8))
  have hFM2 : 𝒪              (fun M => D_op (D_op (F_M M)) (1 / 2)) 𝒬           
      (𝓝 (D_op (D_op F_sum) (1 / 2))) := by
    have h1 : ∀ M : ℕ, D_op (D_op (F_M M)) (1 / 2) =
        (-1 / 16 : ℝ) * deriv (P_f (2 * M + 2)) w_a + (3 / 16 : ℝ) * deriv (deriv (P_f (2 * M + 2))) w_a :=
      fun M => by rw [hFM_eq M]; exact (hD_comp_f (hPf_ana (2 * M + 2) w_a trivial)).2
    simp_rw [h1]; rw [hFs_D.2]
    exact (hPf1.const_mul (-1 / 16)).add (hPf2.const_mul (3 / 16))
  have hGM1 : 𝒪              (fun M => D_op (G_M M) (1 / 2)) 𝒬            (𝓝 (D_op G_sum (1 / 2))) := by
    have h1 : ∀ M : ℕ, D_op (G_M M) (1 / 2) = (8 / 27 : ℝ) * deriv (P_g (M + 1)) w_b := fun M => by
      rw [hGM_eq M]; exact (hD_comp_g (hPg_ana (M + 1) w_b trivial)).1
    simp_rw [h1]; rw [hGs_D.1]
    exact hPg1.const_mul (8 / 27)
  have hGM2 : 𝒪              (fun M => D_op (D_op (G_M M)) (1 / 2)) 𝒬           
      (𝓝 (D_op (D_op G_sum) (1 / 2))) := by
    have h1 : ∀ M : ℕ, D_op (D_op (G_M M)) (1 / 2) =
        (-8 / 27 : ℝ) * deriv (P_g (M + 1)) w_b + (64 / 729 : ℝ) * deriv (deriv (P_g (M + 1))) w_b :=
      fun M => by rw [hGM_eq M]; exact (hD_comp_g (hPg_ana (M + 1) w_b trivial)).2
    simp_rw [h1]; rw [hGs_D.2]
    exact (hPg1.const_mul (-8 / 27)).add (hPg2.const_mul (64 / 729))
  unfold bracket
  exact (((hFM2.mul hGM0).sub (hFM1.mul hGM1)).add (hFM0.mul hGM2)).sub
    ((hFM0.const_mul (xp (1 / 2))).mul hGM0)

private lemma H1_statement :
    𝒪              (fun m : ℕ => ∑ n ∈ 𝒜            m, target_term n) 𝒬           
      (𝓝 (1920 / Real.pi ^ 2)) := by
  have h_identity : ∀ M : ℕ, 1 ≤ M →
      bracket (F_M M) (G_M M) (1 / 2) =
        (∑ n ∈ 𝒜            M, ∫ z in (0 : ℝ)..1, I_term n z) +
          ((∫ z in (0 : ℝ)..(1 / 2), I_term M z) -
            (∫ z in (0 : ℝ)..(1 / 2), err_L M z) +
            (∫ z in (1 / 2 : ℝ)..1, (extra_R1 M z + extra_R2 M z))) := by
    intro M hM
    have hI_cont : ∀ n : ℕ, Continuous (I_term n) := fun n => by
      unfold I_term p1a_z p1b_z p2_z
      split_ifs <;> fun_prop
    have herrL_cont : ContinuousOn (err_L M) (Set.Icc 0 (1 / 2)) := by
      unfold err_L f2m f_term a_fn b_fn
      refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
        continuousOn_const (by fun_prop)) continuousOn_const) ?_) ?_
      · exact ContinuousOn.pow (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun z hz => pow_ne_zero 2 (by linarith [hz.2])) M
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => pow_ne_zero 3 (by linarith [hz.2])
    have hextraR_cont : ContinuousOn (fun z => extra_R1 M z + extra_R2 M z) (Set.Icc (1 / 2) 1) := by
      unfold extra_R1 extra_R2 f2m f_term g_term a_fn b_fn
      refine ContinuousOn.add ?_ ?_
      · refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
          continuousOn_const (by fun_prop)) continuousOn_const) ?_) ?_
        · exact ContinuousOn.pow (ContinuousOn.div (by fun_prop) (by fun_prop)
            fun z hz => pow_ne_zero 2 (by linarith [hz.2])) (M - 1)
        · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => pow_ne_zero 3 (by linarith [hz.2])
      · refine ContinuousOn.neg ?_
        refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
          continuousOn_const continuousOn_const) (by fun_prop)) ?_) ?_
        · refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul continuousOn_const ?_
          exact ContinuousOn.pow (ContinuousOn.div (by fun_prop) (by fun_prop)
            fun z hz => pow_ne_zero 2 (by linarith [hz.2])) j
        · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => by linarith [hz.2]
    have hSL_cont : ContinuousOn (S_L M) (Set.Icc 0 (1 / 2)) :=
      (S_L_analytic M).continuousOn.mono fun z hz => by
        rw [𝒳          ]; linarith [hz.2]
    have hSR_cont : ContinuousOn (fun z => -S_R M z) (Set.Icc (1 / 2) 1) :=
      ((S_R_analytic M).continuousOn.mono fun z hz => by
        rw [𝒳          ]; linarith [hz.2]).neg
    have hsum_int_L : IntervalIntegrable (fun z => ∑ n ∈ 𝒜            (M + 1), I_term n z)
        𝒢                    0 (1 / 2) :=
      (continuous_finsetSum _ fun n _ => hI_cont n).intervalIntegrable 0 (1 / 2)
    have hsum_int_R : IntervalIntegrable (fun z => ∑ n ∈ 𝒜            M, I_term n z)
        𝒢                    (1 / 2) 1 :=
      (continuous_finsetSum _ fun n _ => hI_cont n).intervalIntegrable (1 / 2) 1
    have hL_int : IntervalIntegrable (fun z => (∑ n ∈ 𝒜            (M + 1), I_term n z) - err_L M z)
        𝒢                    0 (1 / 2) :=
      hsum_int_L.sub (herrL_cont.intervalIntegrable_of_Icc (by norm_num))
    have hR_int : IntervalIntegrable (fun z => (∑ n ∈ 𝒜            M, I_term n z) + extra_R1 M z + extra_R2 M z)
        𝒢                    (1 / 2) 1 := by
      have h2 : IntervalIntegrable (fun z => extra_R1 M z + extra_R2 M z)
          𝒢                    (1 / 2) 1 :=
        hextraR_cont.intervalIntegrable_of_Icc (by norm_num)
      simpa [add_assoc] using hsum_int_R.add h2
    have hftc_L := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hSL_cont (fun z hz => hasDerivAt_S_L M hz.1 (by linarith [hz.2])) hL_int
    have hftc_R := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hSR_cont (fun z hz => hasDerivAt_S_R hM (by linarith [hz.1]) hz.2) hR_int
    rw [S_L_zero M, sub_zero] at hftc_L
    rw [S_R_one M, neg_zero, zero_sub, neg_neg] at hftc_R
    have hsum_L : (∫ z in (0 : ℝ)..(1 / 2), (∑ n ∈ 𝒜            (M + 1), I_term n z) - err_L M z) =
        (∑ n ∈ 𝒜            M, ∫ z in (0 : ℝ)..(1 / 2), I_term n z) +
          (∫ z in (0 : ℝ)..(1 / 2), I_term M z) - ∫ z in (0 : ℝ)..(1 / 2), err_L M z := by
      rw [intervalIntegral.integral_sub hsum_int_L (herrL_cont.intervalIntegrable_of_Icc (by norm_num)),
        intervalIntegral.integral_finsetSum (μ := 𝒢                   ) fun n _ =>
          (hI_cont n).intervalIntegrable 0 (1 / 2),
        𝒴                    ]
    have hsum_R : (∫ z in (1 / 2 : ℝ)..1, (∑ n ∈ 𝒜            M, I_term n z) + extra_R1 M z + extra_R2 M z) =
        (∑ n ∈ 𝒜            M, ∫ z in (1 / 2 : ℝ)..1, I_term n z) +
          ∫ z in (1 / 2 : ℝ)..1, (extra_R1 M z + extra_R2 M z) := by
      have heq : (fun z => (∑ n ∈ 𝒜            M, I_term n z) + extra_R1 M z + extra_R2 M z) =
          fun z => (∑ n ∈ 𝒜            M, I_term n z) + (extra_R1 M z + extra_R2 M z) := by
        ext z; ring
      rw [heq, intervalIntegral.integral_add hsum_int_R (hextraR_cont.intervalIntegrable_of_Icc (by norm_num)),
        intervalIntegral.integral_finsetSum (μ := 𝒢                   ) fun n _ =>
          (hI_cont n).intervalIntegrable (1 / 2) 1]
    have hcomb : (∑ n ∈ 𝒜            M, ∫ z in (0 : ℝ)..(1 / 2), I_term n z) +
        (∑ n ∈ 𝒜            M, ∫ z in (1 / 2 : ℝ)..1, I_term n z) =
        ∑ n ∈ 𝒜            M, ∫ z in (0 : ℝ)..1, I_term n z := by
      rw [← 𝒸                     ]
      refine 𝒯                rfl fun n _ => ?_
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hI_cont n).intervalIntegrable 0 (1 / 2)) ((hI_cont n).intervalIntegrable (1 / 2) 1)
    rw [← S_L_add_S_R M (by norm_num : (1 / 2 : ℝ) < 2), ← hftc_L, ← hftc_R, hsum_L, hsum_R]
    linarith [hcomb]
  have hbr_lim : 𝒪              (fun M : ℕ => bracket (F_M M) (G_M M) (1 / 2))
      𝒬            (𝓝 (1 / Real.pi ^ 2)) := by
    rw [← bracket_F_sum_G_sum_half]; exact bracket_F_M_G_M_tendsto
  have hI_lim : 𝒪              (fun M : ℕ => ∑ n ∈ 𝒜            M, ∫ z in (0 : ℝ)..1, I_term n z)
      𝒬            (𝓝 (1 / Real.pi ^ 2)) := by
    have hdiff := hbr_lim.sub rem_tendsto_zero
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [𝔏                          1] with M hM
    linarith [h_identity M hM]
  have hfinal := hI_lim.const_mul (1920 : ℝ)
  have hval : (1920 : ℝ) * (1 / Real.pi ^ 2) = 1920 / Real.pi ^ 2 := by ring
  rw [hval] at hfinal
  refine hfinal.congr fun M => ?_
  rw [𝒾             ]
  refine 𝒯                rfl fun n _ => ?_
  rw [integral_I_term n]
  ring

end Part4

theorem OMA.solution : OMA.R_mo_514194_R1.H1 := H1_statement
