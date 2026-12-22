import FormalConjectures.ErdosProblems.«311»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open ArithmeticFunction renaming vonMangoldt → 𝒦,vonMangoldt_nonneg → 𝓋,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → 𝓱,LSeriesSummable_vonMangoldt → 𝓲
open Complex renaming exp → 𝒜,continuous_ofReal → 𝒢,norm_real → 𝒬,continuous_exp → 𝒯,norm_exp → 𝒱,log → 𝒳,exp_ne_zero → 𝒷,exp_add → 𝒻,ofReal_exp → 𝒾,exp_ofReal_mul_I_re → 𝓇,norm_I → 𝓉,mem_slitPlane_iff → 𝓊,im → 𝓍,mul_re → 𝓎,slitPlane → 𝓐,ofReal_re → 𝓑,ofRealCLM → 𝓒,norm_exp_ofReal_mul_I → 𝓗,differentiableAt_exp → 𝓙,log_ofReal_mul → 𝓛,abs_re_le_norm → 𝓜,re → 𝓥,ofReal_neg → 𝓦,norm_ofNat → 𝓧,real_smul → 𝓨,ofReal_im → 𝓩,exp_zero → 𝓫,exp_neg → 𝓬,dist_eq → 𝓭,I_re → 𝓴,I_im → 𝓵,re_ofReal_mul → 𝓻,re_add_im → 𝓼,ofReal_zero → 𝓽,ofReal_sub → 𝓾,ofReal_one → 𝓿,ofReal_natCast → 𝔀,ofReal_mul → 𝔁,ofReal_log → 𝔂,ofReal_cos → 𝔃,ofReal_add → 𝔄,norm_natCast_cpow_of_re_ne_zero → 𝔅,mem_reProdIm → 𝔇,log_neg_I → 𝔈,log_I → 𝔉,integral_boundary_rect_eq_zero_of_differentiable_on_off_countable → 𝔊,integral_boundary_rect_eq_zero_of_differentiableOn → 𝔍,im_ofReal_mul → 𝔎,ext → 𝔏,exp_two_pi_mul_I → 𝔐,exp_pi_div_two_mul_I → 𝔑,exp_ofReal_mul_I_im → 𝔒,exp_mul_I → 𝔓,cpow_def_of_ne_zero → 𝔔,cos → 𝔖,continuous_re → 𝔗,circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable → 𝔘
open Filter.Eventually renaming of_forall → 𝒵
open Function renaming update_of_ne → 𝒸,update → 𝓸,comp_apply → 𝓹,Periodic → 𝓺
open Nat renaming lcmUpto → 𝒿,cast_pos → 𝓃,eq_zero_or_pos → 𝓔,one_le_cast → 𝓚,cast_ne_zero → 𝓳,lcmUpto_pos → 𝓶
open Real renaming exp → 𝒞,log → 𝒥,exp_nonneg → 𝒩,cos → 𝒰,continuous_exp → 𝒲,exp_log → 𝒶,norm_eq_abs → 𝒹,pi_pos → 𝒽,norm_of_nonneg → 𝓁,exp_le_exp → 𝓂,log_nonneg → 𝓈,cos_nonneg_of_mem_Icc → 𝓌,exp_zero → 𝓏,exp_add → 𝓖,exp_neg → 𝓠,log_le_iff_le_exp → 𝓣,exp_monotone → 𝓮,exp_pos → 𝓷,tendsto_log_atTop → 𝔛,tendsto_exp_atBot → 𝔜,sin_le_one → 𝔞,rpow_def_of_pos → 𝔟,neg_one_le_sin → 𝔡,log_pos → 𝔢,log_le_log → 𝔣,hasDerivAt_exp → 𝔤,exp_sub → 𝔥,dist_eq → 𝔦,cos_sub_pi → 𝔧,cos_le_one → 𝔨
open Set renaming uIcc_of_le → 𝒪,uIoc_of_le → 𝓀,uIcc → 𝓅,uIcc_subset_uIcc → 𝓆,Ioi_subset_Ioi → 𝓓,inter_eq_self_of_subset_left → 𝓘,Ioo_subset_Icc_self → 𝓢,uIoc → 𝓪,left_mem_uIcc → 𝓰


/-!
Proof of `Erdos311.delta_ge_exp` via the elementary lcm lower bound and Newman's Tauberian
proof of the Prime Number Theorem upper bound.
-/

-- Problem: Erdős Problem 311 — delta ge exp
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/311.lean:70 (declaration Erdos311.delta_ge_exp)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section Erdos311Proof

open scoped Real
open Complex Filter Topology MeasureTheory Finset

/- Part 1: Elementary lower bound `delta N ≥ 1 / lcmUpto N` -/

private lemma delta_ge_inv_lcm_aux (N : ℕ) :
    1 / ((𝒿           N : ℕ) : ℝ) ≤ Erdos311.delta N := by
  unfold Erdos311.delta
  refine le_csInf ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩ ?_
  rintro x ⟨hx, A, hA, rfl⟩
  set L : ℕ := 𝒿           N
  have hL_pos : 0 < L := 𝓶               N
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := 𝓃.mpr            hL_pos
  set k : ℤ := (L : ℤ) - ∑ n ∈ A, ((L / n : ℕ) : ℤ)
  have hk_cast : (k : ℝ) = (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / n) := by
    simp only [k, Int.cast_sub, Int.cast_natCast, Int.cast_sum, mul_sub, mul_one, mul_sum]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have hn_mem : n ∈ Icc 1 N := hA hn
    have hn_pos : 0 < n := (mem_Icc.mp hn_mem).1
    have hn_dvd : n ∣ L := by
      simpa [L, 𝒿          ] using (Finset.dvd_lcm hn_mem : id n ∣ (Icc 1 N).lcm id)
    rw [Nat.cast_div hn_dvd (𝓳.mpr                hn_pos.ne'), mul_one_div]
  have hLx : (L : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / n| = |(k : ℝ)| := by
    rw [hk_cast, abs_mul, abs_of_pos hL_pos_real]
  have hk_ne : k ≠ 0 := by
    intro hk0
    have : (L : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / n| = 0 := by rw [hLx, hk0]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact hL_pos_real.ne' h
    · exact hx h
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    exact_mod_cast h1
  rw [div_le_iff₀ hL_pos_real, mul_comm]
  linarith [hLx, hk_abs]

/- Part 2: Holomorphic continuation of the Laplace transform of `e^{-t} ψ(e^t) - 1` -/

private noncomputable def Phi (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s / DirichletCharacter.LFunctionTrivChar₁ 1 s

private noncomputable def G_fun (z : ℂ) : ℂ :=
  (Phi (z + 1) - 1) / (z + 1)

private def U_dom : Set ℂ :=
  {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) ≠ 0 ∧ z + 1 ≠ 0}

private lemma isOpen_U_dom : IsOpen U_dom := by
  have hcont : Continuous (fun z : ℂ => DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1)) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous.comp
      (continuous_id.add continuous_const)
  exact (isOpen_ne.preimage hcont).inter (isOpen_ne.preimage (continuous_id.add continuous_const))

private lemma re_nonneg_subset_U_dom : {z : ℂ | 0 ≤ z.re} ⊆ U_dom := by
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz
  have hre : 1 ≤ (z + 1).re := by simp [hz]
  have hs0 : z + 1 ≠ 0 := by
    intro h
    have : (z + 1).re = 0 := by rw [h]; simp
    linarith
  refine ⟨?_, hs0⟩
  rcases eq_or_ne (z + 1) 1 with h1 | h1
  · rw [h1]
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [DirichletCharacter.LFunctionTrivChar₁, 𝒸                     h1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hre)

private lemma differentiableOn_G_fun : DifferentiableOn ℂ G_fun U_dom := by
  have hL : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hdL : Differentiable ℂ (deriv (DirichletCharacter.LFunctionTrivChar₁ 1)) :=
    hL.deriv
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hadd : DifferentiableAt ℂ (fun w : ℂ => w + 1) z := differentiableAt_id.add (differentiableAt_const 1)
  have hPhi : DifferentiableAt ℂ (fun w : ℂ => Phi (w + 1)) z := by
    unfold Phi
    have h1 : DifferentiableAt ℂ (fun w : ℂ => deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (w + 1)) z :=
      ((hdL (z + 1)).hasDerivAt.comp_add_const z 1).differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ 1 (w + 1)) z :=
      ((hL (z + 1)).hasDerivAt.comp_add_const z 1).differentiableAt
    exact h1.neg.div h2 hz.1
  exact (hPhi.sub (differentiableAt_const 1)).div hadd hz.2

private lemma G_fun_eq_LSeries {z : ℂ} (hz : 0 < z.re) :
    G_fun z = LSeries (fun n => (𝒦                              n : ℂ)) (z + 1) / (z + 1) - 1 / z := by
  have hs_re : 1 < (z + 1).re := by simp [hz]
  have hs1 : z + 1 ≠ 1 := by
    intro h
    have : (z + 1).re = 1 := by rw [h]; simp
    linarith
  have hs0 : z + 1 ≠ 0 := by
    intro h
    have : (z + 1).re = 0 := by rw [h]; simp
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hzeta : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
  have hLmod : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  have hPhi : Phi (z + 1) = LSeries (fun n => (𝒦                              n : ℂ)) (z + 1) - 1 / z := by
    unfold Phi
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs1,
      DirichletCharacter.LFunctionTrivChar₁, 𝒸                     hs1,
      hLmod, 𝓱                                                               hs_re]
    have hsub : z + 1 - 1 = z := add_sub_cancel_right z 1
    rw [hsub]
    field_simp [hz0, hzeta]
    ring
  unfold G_fun
  rw [hPhi]
  field_simp [hs0, hz0]
  ring

/- Part 3: Laplace transform of `f_psi` equals `G_fun` on `Re(z) > 0` -/
-- Shortening note (Part 3): rewritten `integrableOn_cexp_neg_mul_Ioi` and `integral_cexp_neg_mul_Ioi`
-- (now direct from Mathlib's `integrableOn_exp_mul_complex_Ioi` / `integral_exp_mul_complex_Ioi`) and
-- `integral_psi_cexp_Ioi` (its real exponential integral now uses `integral_exp_mul_Ioi`).

private noncomputable def f_psi (t : ℝ) : ℝ :=
  𝒞        (-t) * Chebyshev.psi (𝒞        t) - 1

private lemma f_psi_measurable : Measurable f_psi := by
  unfold f_psi
  exact ((𝒲.comp                   continuous_neg).measurable.mul
    (Chebyshev.psi_mono.measurable.comp 𝒲.measurable                  )).sub measurable_const

private lemma f_psi_abs_le {t : ℝ} : |f_psi t| ≤ 𝒥        4 + 4 := by
  unfold f_psi
  have h0 : 0 ≤ 𝒞        (-t) * Chebyshev.psi (𝒞        t) :=
    mul_nonneg (𝒩               _) (Chebyshev.psi_nonneg _)
  have h1 : 𝒞        (-t) * Chebyshev.psi (𝒞        t) ≤ 𝒥        4 + 4 := by
    have hpsi := Chebyshev.psi_le_const_mul_self (𝒩               t)
    calc 𝒞        (-t) * Chebyshev.psi (𝒞        t)
        ≤ 𝒞        (-t) * ((𝒥        4 + 4) * 𝒞        t) := by
          gcongr
      _ = 𝒥        4 + 4 := by
          rw [mul_left_comm, ← 𝓖           , neg_add_cancel, 𝓏            , mul_one]
  have hlog : 0 ≤ 𝒥        4 := 𝓈               (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private lemma integrableOn_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    IntegrableOn (fun t : ℝ => 𝒜           (-z * (t : ℂ))) (Set.Ioi a) volume :=
  integrableOn_exp_mul_complex_Ioi (by simpa using hz) a

private lemma integral_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    ∫ t in Set.Ioi a, 𝒜           (-z * (t : ℂ)) = 𝒜           (-z * (a : ℂ)) / z :=
  (integral_exp_mul_complex_Ioi (by simpa using hz) a).trans (neg_div_neg_eq _ _)

private lemma integral_psi_cexp_Ioi {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (𝒞        t) : ℂ) * 𝒜           (-s * (t : ℂ)) =
      LSeries (fun n => (𝒦                              n : ℂ)) s / s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs_ne : s ≠ 0 := by
    intro h; rw [h] at hs0; simp at hs0
  let u : ℕ → ℝ → ℂ := fun n t =>
    if 1 ≤ n ∧ 𝒥        n ≤ t then (𝒦                              n : ℂ) * 𝒜           (-s * (t : ℂ))
    else 0
  have hu_eq : ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        u n t = (Set.Ioi (𝒥        n)).indicator
          (fun t => (𝒦                              n : ℂ) * 𝒜           (-s * (t : ℂ))) t := by
    intro n hn
    have hlog_nonneg : 0 ≤ 𝒥        (n : ℝ) := 𝓈               (𝓚.mpr               hn)
    have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ≠ 𝒥        n := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht htn
    simp only [u, hn, true_and, Set.indicator, Set.mem_Ioi]
    by_cases hlt : 𝒥        n < t
    · simp [hlt, hlt.le]
    · have hle : ¬ 𝒥        n ≤ t := fun h => hlt (lt_of_le_of_ne h htn.symm)
      simp [hlt, hle]
  have hu_int : ∀ n : ℕ, Integrable (u n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    rcases 𝓔                  n with rfl | hn
    · have hu0 : u 0 = 0 := by ext t; simp [u]
      rw [hu0]
      exact integrable_zero _ _ _
    · have h1 : IntegrableOn (fun t : ℝ => (𝒦                              n : ℂ) * 𝒜           (-s * (t : ℂ)))
          (Set.Ioi (𝒥        n)) volume :=
        (integrableOn_cexp_neg_mul_Ioi hs0 (𝒥        n)).const_mul _
      have h2 : Integrable ((Set.Ioi (𝒥        n)).indicator
          (fun t : ℝ => (𝒦                              n : ℂ) * 𝒜           (-s * (t : ℂ))))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (h1.integrable_indicator measurableSet_Ioi).restrict
      exact h2.congr (Filter.EventuallyEq.symm (hu_eq n hn))
  have hu_integral : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), u n t =
        LSeries.term (fun n => (𝒦                              n : ℂ)) s n / s := by
    intro n
    rcases 𝓔                  n with rfl | hn
    · simp [u]
    · have hlog_nonneg : 0 ≤ 𝒥        (n : ℝ) := 𝓈               (𝓚.mpr               hn)
      have hsub : Set.Ioi (𝒥        n) ⊆ Set.Ioi (0 : ℝ) := 𝓓                  hlog_nonneg
      rw [integral_congr_ae (hu_eq n hn), integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, 𝓘                                hsub,
        integral_const_mul, integral_cexp_neg_mul_Ioi hs0 (𝒥        n)]
      rw [LSeries.term_of_ne_zero hn.ne']
      have hcpow : 𝒜           (-s * (𝒥        (n : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := 𝓃.mpr            hn
        rw [𝔔                           (𝓳.mpr                hn.ne'), ← 𝓬              ,
          ← 𝔀                     , ← 𝔂                  hn_pos.le]
        congr 1
        ring
      rw [hcpow]
      simp [div_eq_mul_inv, mul_assoc, mul_comm]
  have hu_norm_integral : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖u n t‖ =
        ‖LSeries.term (fun n => (𝒦                              n : ℂ)) s n‖ / s.re := by
    intro n
    rcases 𝓔                  n with rfl | hn
    · simp [u]
    · have hlog_nonneg : 0 ≤ 𝒥        (n : ℝ) := 𝓈               (𝓚.mpr               hn)
      have hsub : Set.Ioi (𝒥        n) ⊆ Set.Ioi (0 : ℝ) := 𝓓                  hlog_nonneg
      have hnorm_ae : (fun t => ‖u n t‖) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (Set.Ioi (𝒥        n)).indicator
            (fun t => 𝒦                              n * 𝒞        ((-s.re) * t)) := by
        filter_upwards [hu_eq n hn] with t ht
        rw [ht]
        by_cases hmem : t ∈ Set.Ioi (𝒥        n)
        · simp only [Set.indicator_of_mem hmem, norm_mul, 𝒬                ,
            𝓁                   𝓋                                    , 𝒱               ]
          simp
        · simp [Set.indicator_of_notMem hmem]
      rw [integral_congr_ae hnorm_ae, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, 𝓘                                hsub,
        integral_const_mul]
      have hreal_int : ∫ t in Set.Ioi (𝒥        (n : ℝ)), 𝒞        ((-s.re) * t) =
          𝒞        ((-s.re) * 𝒥        (n : ℝ)) / s.re := by
        rw [integral_exp_mul_Ioi (by linarith) _, neg_div_neg_eq]
      rw [hreal_int, LSeries.term_of_ne_zero hn.ne', norm_div, 𝒬                ,
        𝓁                   𝓋                                    ,
        𝔅                                       n hs0.ne']
      have hn_pos : (0 : ℝ) < (n : ℝ) := 𝓃.mpr            hn
      rw [show 𝒞        ((-s.re) * 𝒥        (n : ℝ)) = ((n : ℝ) ^ s.re)⁻¹ by
        rw [𝔟                    hn_pos, ← 𝓠           ]; congr 1; ring]
      ring
  have hsum_norm : Summable (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖u n t‖) := by
    simp_rw [hu_norm_integral]
    exact (𝓲                                              hs).norm.div_const s.re
  have htsum_eq := integral_tsum_of_summable_integral_norm hu_int hsum_norm
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∑' n : ℕ, u n t = (Chebyshev.psi (𝒞        t) : ℂ) * 𝒜           (-s * (t : ℂ)) := by
    intro t ht
    have hsupp : ∀ n : ℕ, n ∉ Ioc 0 ⌊𝒞        t⌋₊ → u n t = 0 := by
      intro n hn
      simp only [u, ite_eq_right_iff]
      intro ⟨hn1, hlog⟩
      exfalso
      apply hn
      rw [mem_Ioc]
      refine ⟨hn1, Nat.le_floor ?_⟩
      have hnpos : (0 : ℝ) < (n : ℝ) := 𝓃.mpr            hn1
      rwa [← 𝓣                      hnpos]
    rw [tsum_eq_sum hsupp]
    have hsum_eq : ∑ n ∈ Ioc 0 ⌊𝒞        t⌋₊, u n t =
        ∑ n ∈ Ioc 0 ⌊𝒞        t⌋₊, (𝒦                              n : ℂ) * 𝒜           (-s * (t : ℂ)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [mem_Ioc] at hn
      have hlog : 𝒥        (n : ℝ) ≤ t := by
        rw [𝓣                      (𝓃.mpr            hn.1)]
        exact (Nat.le_floor_iff (𝒩               t)).mp hn.2
      have hcond : 1 ≤ n ∧ 𝒥        (n : ℝ) ≤ t := ⟨hn.1, hlog⟩
      simp only [u, hcond, and_self, ↓reduceIte]
    rw [hsum_eq, ← sum_mul, Chebyshev.psi]
    simp
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, u n t =
      ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (𝒞        t) : ℂ) * 𝒜           (-s * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => hpt t ht
  rw [← hcongr, ← htsum_eq]
  simp_rw [hu_integral, tsum_div_const]
  rfl

private lemma G_fun_eq_laplace {z : ℂ} (hz : 0 < z.re) :
    G_fun z = ∫ t in Set.Ioi (0 : ℝ), (f_psi t : ℂ) * 𝒜           (-z * (t : ℂ)) := by
  have hs : 1 < (z + 1).re := by simp [hz]
  rw [G_fun_eq_LSeries hz, ← integral_psi_cexp_Ioi hs]
  have h1 : IntegrableOn (fun t : ℝ => (Chebyshev.psi (𝒞        t) : ℂ) * 𝒜           (-(z + 1) * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (Chebyshev.psi (𝒞        t) : ℂ) * 𝒜           (-(z + 1) * (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((𝒢.measurable.comp                        
        (Chebyshev.psi_mono.measurable.comp 𝒲.measurable                  )).mul
        (𝒯.comp                      (continuous_const.mul 𝒢                        )).measurable).aestronglyMeasurable
    have hdom : IntegrableOn (fun t : ℝ => (𝒥        4 + 4) * 𝒞        ((-z.re) * t)) (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _
    refine hdom.mono' hmeas (𝒵                           fun t => ?_)
    rw [norm_mul, 𝒬                , 𝓁                   (Chebyshev.psi_nonneg _), 𝒱               ]
    have hre : (-(z + 1) * (t : ℂ)).re = (-z.re) * t - t := by simp; ring
    rw [hre, 𝔥           ]
    calc Chebyshev.psi (𝒞        t) * (𝒞        ((-z.re) * t) / 𝒞        t)
        = (Chebyshev.psi (𝒞        t) / 𝒞        t) * 𝒞        ((-z.re) * t) := by ring
      _ ≤ (𝒥        4 + 4) * 𝒞        ((-z.re) * t) := by
          gcongr
          rw [div_le_iff₀ (𝓷            t)]
          exact Chebyshev.psi_le_const_mul_self (𝒩               t)
  have h2 : IntegrableOn (fun t : ℝ => 𝒜           (-z * (t : ℂ))) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_cexp_neg_mul_Ioi hz 0
  have h2val : ∫ t in Set.Ioi (0 : ℝ), 𝒜           (-z * (t : ℂ)) = 1 / z := by
    simpa using integral_cexp_neg_mul_Ioi hz 0
  rw [← h2val, ← integral_sub h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [f_psi, 𝓾                 , 𝔁                 , 𝒾                 , 𝓦                 ,
    𝓿                 , sub_mul, one_mul]
  congr 1
  rw [mul_comm (𝒜           (-(t : ℂ))), mul_assoc, ← 𝒻              ]
  congr 2
  ring

/- Part 4: Newman's Analytic Theorem -/
-- Shortening note (Part 4): added `circle_mem_rect`; rewritten `integral_comp_exp_complex` (now via
-- `intervalIntegral.integral_deriv_smul_comp'`), `contour_formula_G` (uses `circle_mem_rect`; the final
-- `ε → 0⁺` step uses `ge_of_tendsto`) and `newman_tauberian` (uses `circle_mem_rect`,
-- `intervalIntegral.integral_interval_add_Ioi` and `integral_exp_mul_Ioi`).

private noncomputable def laplaceTrunc (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (f t : ℂ) * 𝒜           (-z * (t : ℂ))

private lemma differentiable_laplaceTrunc {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable f) (hf_bound : ∀ t ≥ 0, |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (laplaceTrunc f T) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * 𝒜           (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * (f t : ℂ) * 𝒜           (-z * (t : ℂ))
  let s : Set ℂ := Metric.ball z₀ 1
  let bound : ℝ → ℝ := fun _ => T * B * 𝒞        ((‖z₀‖ + 1) * T)
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (𝓪        0 T)) := fun z =>
    ((𝒢.measurable.comp                         hf_meas).mul
      (𝒯.comp                      (continuous_const.mul 𝒢                        )).measurable).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hdom : IntegrableOn (fun _ : ℝ => B * 𝒞        (‖z₀‖ * T)) (Set.Ioc 0 T) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' (by simpa [𝓀              hT] using hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [F, norm_mul, 𝒬                , 𝒹               , 𝒱               ]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      have : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
      rw [this]
      calc -z₀.re * t ≤ |z₀.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs z₀.re) ht.1.le
        _ ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right (𝓜                      z₀) ht.1.le
        _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z₀)
    exact mul_le_mul (hf_bound t ht.1.le) (𝓂.mpr               hre) (𝒩               _) hB.le
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (𝓪        0 T)) :=
    (((𝒢.measurable.neg                        ).mul (𝒢.measurable.comp                         hf_meas)).mul
      (𝒯.comp                      (continuous_const.mul 𝒢                        )).measurable).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ 𝓪        0 T → ∀ z ∈ s, ‖F' z t‖ ≤ bound t := by
    refine 𝒵                           fun t ht z hz => ?_
    rw [𝓀              hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have : ‖z - z₀‖ < 1 := by simpa [𝓭              ] using Metric.mem_ball.mp hz
      have htri := norm_add_le (z - z₀) z₀
      simp only [sub_add_cancel] at htri
      linarith
    simp only [F', bound, norm_mul, norm_neg, 𝒬                , 𝒹               ,
      abs_of_pos ht.1, 𝒱               ]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      have : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [this]
      calc -z.re * t ≤ |z.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs z.re) ht.1.le
        _ ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right (𝓜                      z) ht.1.le
        _ ≤ (‖z₀‖ + 1) * T := mul_le_mul hz_norm ht.2 ht.1.le (by positivity)
    have h1 : t * |f t| ≤ T * B := mul_le_mul ht.2 (hf_bound t ht.1.le) (abs_nonneg _) hT
    exact mul_le_mul h1 (𝓂.mpr               hre) (𝒩               _) (mul_nonneg hT hB.le)
  have h_diff : ∀ᵐ t ∂volume, t ∈ 𝓪        0 T → ∀ z ∈ s, HasDerivAt (fun w => F w t) (F' z t) z := by
    refine 𝒵                           fun t _ z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => (f t : ℂ) * 𝒜           (-w * (t : ℂ)))
        ((f t : ℂ) * (𝒜           (-z * (t : ℂ)) * -(t : ℂ))) z := h1.cexp.const_mul _
    convert h2 using 1
    simp only [F']
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (𝒵                           hF_meas) hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2.differentiableAt

private lemma exists_delta_rect_subset {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, (Set.Icc (-δ) R) ×ℂ (Set.Icc (-R) R) ⊆ U := by
  let K : Set ℂ := Set.Icc (0 : ℝ) R ×ℂ Set.Icc (-R) R
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ U := fun z hz => hU_sub hz.1.1
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_compact.exists_thickening_subset_open hU_open hK_sub
  refine ⟨δ / 2, half_pos hδ_pos, fun z hz => hδ_sub ?_⟩
  rw [Metric.mem_thickening_iff]
  rcases le_or_gt 0 z.re with hre | hre
  · exact ⟨z, ⟨⟨hre, hz.1.2⟩, hz.2⟩, by simp [hδ_pos]⟩
  · refine ⟨(z.im : ℂ) * I, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp [hR.le]
      · simpa using hz.2
    · rw [𝓭              ]
      have hsub : z - (z.im : ℂ) * I = (z.re : ℂ) := by
        apply 𝔏           <;> simp
      rw [hsub, 𝒬                , 𝒹               , abs_of_neg hre]
      linarith [hz.1.1]

private lemma circle_mem_rect {R δ r θ : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hθ : θ ∈ Set.Icc (-π / 2) (π / 2)) :
    (r : ℂ) * 𝒜           ((θ : ℂ) * I) ∈ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := by
  simp only [𝔇                   , Set.mem_Icc, 𝓻                    , 𝔎                    ,
    𝓇                          , 𝔒                          ]
  have := 𝓌                          ⟨by linarith [hθ.1], hθ.2⟩
  refine ⟨⟨by nlinarith, by nlinarith [𝔨               θ]⟩, by nlinarith [𝔡                   θ],
    by nlinarith [𝔞               θ]⟩

/-- Key algebraic norm identity on the circle `z = R * exp(θ * I)`:
`(I * z) * (1 / z + z / R^2) = I * exp(θ * I) * (2 * cos θ)`. -/
private lemma circle_kernel_eq (R θ : ℝ) (hR : 0 < R) :
    (I * (R * 𝒜           ((θ : ℂ) * I))) *
      (1 / (R * 𝒜           ((θ : ℂ) * I)) + (R * 𝒜           ((θ : ℂ) * I)) / (R : ℂ) ^ 2) =
    I * 𝒜           ((θ : ℂ) * I) * (2 * (𝒰        θ : ℂ)) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hexp0 : 𝒜           ((θ : ℂ) * I) ≠ 0 := 𝒷                   _
  have hcos : (2 : ℂ) * (𝒰        θ : ℂ) = 𝒜           ((θ : ℂ) * I) + 𝒜           (-((θ : ℂ) * I)) := by
    rw [𝔃                 , 𝔖          ]
    have : -((θ : ℂ) * I) = -(θ : ℂ) * I := by ring
    rw [this]
    ring
  rw [hcos]
  field_simp [hR0, hexp0]
  rw [mul_add, ← sq, ← 𝒻              , add_neg_cancel, 𝓫               , add_comm]

private lemma norm_circle_kernel (R θ : ℝ) (hR : 0 < R) :
    ‖(I * (R * 𝒜           ((θ : ℂ) * I))) *
      (1 / (R * 𝒜           ((θ : ℂ) * I)) + (R * 𝒜           ((θ : ℂ) * I)) / (R : ℂ) ^ 2)‖ =
    2 * |𝒰        θ| := by
  rw [circle_kernel_eq R θ hR, norm_mul, norm_mul, 𝓉             , one_mul,
    𝓗                            , one_mul, norm_mul, 𝓧                 ,
    𝒬                , 𝒹               ]

private lemma integral_comp_exp_complex {g : ℝ → ℂ} {a b : ℝ}
    (hg : ContinuousOn g (𝓅        (𝒞        a) (𝒞        b))) :
    (∫ x : ℝ in a..b, g (𝒞        x) * (𝒞        x : ℂ)) =
      ∫ u : ℝ in 𝒞        a..Real.exp b, g u := by
  simpa [𝓨                , mul_comm] using intervalIntegral.integral_deriv_smul_comp'
    (fun x _ => 𝔤                   x) 𝒲.continuousOn                  
    (hg.mono (𝓮.mapsTo_uIcc.image_subset                ))

private lemma inv_left_rect_integral {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    -(∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, (1 : ℂ) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * I)) = -(I * (π : ℂ)) := by
  have hbot : ∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
      𝒳           (-(((0 : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      𝒳           (-(((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => 𝒳           (-((x : ℂ) + ((-R : ℝ) : ℂ) * I))) (fun x _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => -((t : ℂ) + ((-R : ℝ) : ℂ) * I)) (-1 : ℂ) x :=
        ((𝓒.hasDerivAt                 (x := x)).add_const (((-R : ℝ) : ℂ) * I)).fun_neg
      have hslit : -((x : ℂ) + ((-R : ℝ) : ℂ) * I) ∈ 𝓐                 := by
        rw [𝓊                        ]
        right
        simp [hR.ne']
      have h2 := h1.clog_real hslit
      have heq : (-1 : ℂ) / -((x : ℂ) + ((-R : ℝ) : ℂ) * I) = (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
        rw [div_neg, neg_div, neg_neg]
      exact heq ▸ h2
    · refine ContinuousOn.intervalIntegrable ?_
      intro x _
      refine (continuousAt_const.div ?_ ?_).continuousWithinAt
      · exact (𝒢.add                         continuous_const).continuousAt
      · intro h; have := congrArg 𝓍          h; simp [hR.ne'] at this
  have htop : ∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * I) =
      𝒳           (-(((0 : ℝ) : ℂ) + (R : ℂ) * I)) -
      𝒳           (-(((-δ : ℝ) : ℂ) + (R : ℂ) * I)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => 𝒳           (-((x : ℂ) + (R : ℂ) * I))) (fun x _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => -((t : ℂ) + (R : ℂ) * I)) (-1 : ℂ) x :=
        ((𝓒.hasDerivAt                 (x := x)).add_const ((R : ℂ) * I)).fun_neg
      have hslit : -((x : ℂ) + (R : ℂ) * I) ∈ 𝓐                 := by
        rw [𝓊                        ]
        right
        simp [hR.ne']
      have h2 := h1.clog_real hslit
      have heq : (-1 : ℂ) / -((x : ℂ) + (R : ℂ) * I) = (1 : ℂ) / ((x : ℂ) + (R : ℂ) * I) := by
        rw [div_neg, neg_div, neg_neg]
      exact heq ▸ h2
    · refine ContinuousOn.intervalIntegrable ?_
      intro x _
      refine (continuousAt_const.div ?_ ?_).continuousWithinAt
      · exact (𝒢.add                         continuous_const).continuousAt
      · intro h; have := congrArg 𝓍          h; simp [hR.ne'] at this
  have hleft : I * (∫ y : ℝ in (-R)..R, (1 : ℂ) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
      𝒳           (-(((-δ : ℝ) : ℂ) + (R : ℂ) * I)) -
      𝒳           (-(((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => 𝒳           (-(((-δ : ℝ) : ℂ) + (y : ℂ) * I))) (fun y _ => ?_) ?_
    · have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) y :=
        (𝓒.hasDerivAt                 (x := y)).mul_const I
      have h1 : HasDerivAt (fun t : ℝ => -(((-δ : ℝ) : ℂ) + (t : ℂ) * I)) (-I) y := by
        simpa using (h0.const_add ((-δ : ℝ) : ℂ)).fun_neg
      have hslit : -(((-δ : ℝ) : ℂ) + (y : ℂ) * I) ∈ 𝓐                 := by
        rw [𝓊                        ]
        left
        simp [hδ]
      have h2 := h1.clog_real hslit
      have heq : (-I) / -(((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
          I * ((1 : ℂ) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
        rw [div_neg, neg_div, neg_neg, mul_one_div]
      exact heq ▸ h2
    · refine ContinuousOn.intervalIntegrable ?_
      intro y _
      refine (continuousAt_const.mul (continuousAt_const.div ?_ ?_)).continuousWithinAt
      · exact (continuous_const.add (𝒢.mul                         continuous_const)).continuousAt
      · intro h; have := congrArg 𝓥          h; simp [hδ.ne'] at this
  rw [hbot, htop, hleft]
  have htel :
      -(𝒳           (-(((0 : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        𝒳           (-(((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I))) +
      (𝒳           (-(((-δ : ℝ) : ℂ) + (R : ℂ) * I)) -
        𝒳           (-(((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I))) +
      (𝒳           (-(((0 : ℝ) : ℂ) + (R : ℂ) * I)) -
        𝒳           (-(((-δ : ℝ) : ℂ) + (R : ℂ) * I))) =
      𝒳           (-((R : ℂ) * I)) - 𝒳           ((R : ℂ) * I) := by
    simp only [𝓽                  , zero_add, 𝓦                 , neg_mul, neg_neg]
    ring
  rw [htel]
  have hlog_pos : 𝒳           ((R : ℂ) * I) = (𝒥        R : ℂ) + (π / 2 : ℝ) * I := by
    rw [𝓛                      hR I_ne_zero, 𝔉            ]
    push_cast
    ring
  have hlog_neg : 𝒳           (-((R : ℂ) * I)) = (𝒥        R : ℂ) - (π / 2 : ℝ) * I := by
    rw [show -((R : ℂ) * I) = (R : ℂ) * (-I) by ring,
      𝓛                      hR (neg_ne_zero.mpr I_ne_zero), 𝔈                ]
    push_cast
    ring
  rw [hlog_pos, hlog_neg]
  push_cast
  ring

private lemma contour_formula_G {G : ℂ → ℂ} {U : Set ℂ} {R δ T : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hU_open : IsOpen U)
    (hrect : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U)
    (hG_diff : DifferentiableOn ℂ G U) :
    let H_G : ℂ → ℂ := fun z => G z * 𝒜           (z * (T : ℂ)) * (1 / z + z / (R : ℂ) ^ 2)
    (2 * (π : ℂ) * I) * G 0 =
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I))) -
      (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
        I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
        (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I))) := by
  intro H_G
  have h0_mem : (0 : ℂ) ∈ U := hrect ⟨⟨by simp; linarith, by simp; exact hR.le⟩,
    ⟨by simp; linarith, by simp; exact hR.le⟩⟩
  let g_exp : ℂ → ℂ := fun w => G w * 𝒜           (w * (T : ℂ))
  have hg_diff : DifferentiableOn ℂ g_exp U :=
    hG_diff.mul ((differentiable_id.mul (differentiable_const (T : ℂ))).cexp.differentiableOn)
  have hg0_diff : DifferentiableAt ℂ g_exp 0 := hg_diff.differentiableAt (hU_open.mem_nhds h0_mem)
  let F : ℂ → ℂ := 𝓸              
    (fun z => (g_exp z - G 0) / z + g_exp z * z / (R : ℂ) ^ 2) 0 (deriv g_exp 0)
  have hF_of_ne : ∀ z : ℂ, z ≠ 0 → F z = H_G z - G 0 / z := by
    intro z hz
    simp only [F, 𝒸                     hz, H_G, g_exp]
    field_simp [hz, Complex.ofReal_ne_zero.mpr hR.ne']
    ring
  have hF_cont : ContinuousOn F U := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : Tendsto (fun w : ℂ => (g_exp w - g_exp 0) / w) (𝓝[≠] 0) (𝓝 (deriv g_exp 0)) :=
        hg0_diff.hasDerivAt.tendsto_slope_zero.congr fun w => by
          simp [zero_add, smul_eq_mul, inv_mul_eq_div]
      have h2 : Tendsto (fun w : ℂ => g_exp w * w / (R : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℂ => g_exp w * w / (R : ℂ) ^ 2) 0 :=
          (hg0_diff.continuousAt.mul continuousAt_id).div_const _
        have hc' : Tendsto (fun w : ℂ => g_exp w * w / (R : ℂ) ^ 2) (𝓝[≠] 0)
            (𝓝 (g_exp 0 * 0 / (R : ℂ) ^ 2)) := hc.continuousWithinAt
        simpa using hc'
      have h3 : Tendsto (fun w : ℂ => (g_exp w - G 0) / w + g_exp w * w / (R : ℂ) ^ 2)
          (𝓝[≠] 0) (𝓝 (deriv g_exp 0 + 0)) := by
        have h1' : Tendsto (fun w : ℂ => (g_exp w - G 0) / w) (𝓝[≠] 0) (𝓝 (deriv g_exp 0)) := by
          simpa [g_exp] using h1
        exact h1'.add h2
      rw [add_zero] at h3
      refine continuousWithinAt_compl_self.mp ?_
      have hF0 : F 0 = deriv g_exp 0 := by simp [F]
      rw [ContinuousWithinAt, hF0]
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [F, 𝒸                     hw]
    · refine ContinuousAt.continuousWithinAt ?_
      have hg_at : DifferentiableAt ℂ g_exp z := hg_diff.differentiableAt (hU_open.mem_nhds hz)
      have hcont_at : ContinuousAt (fun w => (g_exp w - G 0) / w + g_exp w * w / (R : ℂ) ^ 2) z :=
        ((hg_at.continuousAt.sub continuousAt_const).div continuousAt_id hz0).add
          ((hg_at.continuousAt.mul continuousAt_id).div_const _)
      refine hcont_at.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp only [F, 𝒸                     hw]
  have hF_diff : ∀ z ∈ U \ {0}, DifferentiableAt ℂ F z := by
    intro z ⟨hzU, hz0⟩
    have hg_at : DifferentiableAt ℂ g_exp z := hg_diff.differentiableAt (hU_open.mem_nhds hzU)
    have hd : DifferentiableAt ℂ (fun w => (g_exp w - G 0) / w + g_exp w * w / (R : ℂ) ^ 2) z :=
      ((hg_at.sub (differentiableAt_const _)).div differentiableAt_id hz0).add
        ((hg_at.mul differentiableAt_id).div_const _)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    simp only [F, 𝒸                     hw]
  -- Step 1: Left rectangle `[-δ, 0] × [-R, R]`
  have hrect_left :
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
    let z₁ : ℂ := ⟨-δ, -R⟩
    let w₁ : ℂ := ⟨0, R⟩
    have hsub1 : 𝓅        z₁.re w₁.re ×ℂ 𝓅        z₁.im w₁.im ⊆ U := by
      intro z hz
      apply hrect
      simp only [z₁, w₁, 𝒪              (show -δ ≤ 0 by linarith),
        𝒪              (show -R ≤ R by linarith)] at hz
      exact ⟨⟨hz.1.1, hz.1.2.trans hR.le⟩, hz.2⟩
    have h := 𝔊                                                                         F z₁ w₁ {0}
      (Set.countable_singleton 0) (hF_cont.mono hsub1) (fun z hz => hF_diff z ⟨hsub1 ⟨?_, ?_⟩, hz.2⟩)
    · simpa [z₁, w₁, smul_eq_mul] using h
    · exact 𝓢                       (by simpa [𝓅       ] using hz.1.1)
    · exact 𝓢                       (by simpa [𝓅       ] using hz.1.2)
  -- Step 2: Right semicircle via polar rectangle `[log ε, log R] × [-π/2, π/2]`, sending `ε → 0⁺`
  have hsemi :
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * F (R * 𝒜           ((θ : ℂ) * I))) =
      I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I)) := by
    -- For each `ε ∈ (0, R)`, Cauchy-Goursat on `[log ε, log R] × [-π/2, π/2]` applied to `w ↦ F (exp w) * exp w`
    have h_eps : ∀ ε : ℝ, 0 < ε → ε < R →
        (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * F (R * 𝒜           ((θ : ℂ) * I))) -
        (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (ε * 𝒜           ((θ : ℂ) * I))) * F (ε * 𝒜           ((θ : ℂ) * I))) =
        I * (∫ y : ℝ in (-R)..(-ε), F ((y : ℂ) * I)) + I * (∫ y : ℝ in ε..R, F ((y : ℂ) * I)) := by
      intro ε hε hεR
      let z₂ : ℂ := ⟨𝒥        ε, -π / 2⟩
      let w₂ : ℂ := ⟨𝒥        R, π / 2⟩
      let g_pol : ℂ → ℂ := fun w => F (𝒜           w) * 𝒜           w
      have hpol_mem : ∀ w ∈ 𝓅        z₂.re w₂.re ×ℂ 𝓅        z₂.im w₂.im, 𝒜           w ∈ U \ {0} := by
        intro w hw
        have hre_le : 𝒥        ε ≤ 𝒥        R := 𝔣               hε hεR.le
        have him_le : -π / 2 ≤ π / 2 := by linarith [𝒽          ]
        simp only [z₂, w₂, 𝒪              hre_le, 𝒪              him_le] at hw
        refine ⟨hrect ?_, 𝒷                   w⟩
        rw [← 𝓼                 w, 𝒻              , ← 𝒾                 ]
        exact circle_mem_rect hδ.le (𝒩               _)
          ((𝓂.mpr               hw.1.2).trans_eq (𝒶            hR)) hw.2
      have hpol_diff : DifferentiableOn ℂ g_pol (𝓅        z₂.re w₂.re ×ℂ 𝓅        z₂.im w₂.im) := by
        intro w hw
        have hm := hpol_mem w hw
        exact ((hF_diff _ hm).comp w (𝓙                           )).mul
          𝓙                            |>.differentiableWithinAt
      have hcg := 𝔍                                                          g_pol z₂ w₂ hpol_diff
      simp only [z₂, w₂, smul_eq_mul] at hcg
      -- Rewrite each of the 4 sides
      have hbot : (∫ x : ℝ in 𝒥        ε..Real.log R, g_pol ((x : ℂ) + ((-π / 2 : ℝ) : ℂ) * I)) =
          -I * (∫ y : ℝ in (-R)..(-ε), F ((y : ℂ) * I)) := by
        have hstep1 : (∫ x : ℝ in 𝒥        ε..Real.log R, g_pol ((x : ℂ) + ((-π / 2 : ℝ) : ℂ) * I)) =
            ∫ x : ℝ in 𝒥        ε..Real.log R, (-I) * (F ((-𝒞        x : ℝ) * I) * (𝒞        x : ℂ)) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          simp only [g_pol, 𝒻              ]
          have hpi : 𝒜           (((-π / 2 : ℝ) : ℂ) * I) = -I := by
            rw [show (((-π / 2 : ℝ) : ℂ) * I) = -((π / 2 : ℂ) * I) by push_cast; ring,
              𝓬              , 𝔑                           , inv_I]
          rw [hpi, ← 𝒾                 ]
          push_cast
          ring
        rw [hstep1, intervalIntegral.integral_const_mul]
        congr 1
        have hsub_exp : (∫ x : ℝ in 𝒥        ε..Real.log R, F ((-𝒞        x : ℝ) * I) * (𝒞        x : ℂ)) =
            ∫ u : ℝ in ε..R, F ((-u : ℝ) * I) := by
          have hcomp := integral_comp_exp_complex (g := fun u : ℝ => F ((-u : ℝ) * I))
            (a := 𝒥        ε) (b := 𝒥        R) (by
              rw [𝒶            hε, 𝒶            hR, 𝒪              hεR.le]
              refine hF_cont.comp ((𝒢.comp                         continuous_neg).mul continuous_const).continuousOn
                fun u hu => hrect ⟨⟨by simp; linarith, by simp; exact hR.le⟩, ?_⟩
              exact ⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩)
          simpa [𝒶            hε, 𝒶            hR] using hcomp
        rw [hsub_exp]
        have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => F ((y : ℂ) * I)) (a := ε) (b := R)
        simpa using hneg
      have htop : (∫ x : ℝ in 𝒥        ε..Real.log R, g_pol ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * I)) =
          I * (∫ y : ℝ in ε..R, F ((y : ℂ) * I)) := by
        have hstep1 : (∫ x : ℝ in 𝒥        ε..Real.log R, g_pol ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * I)) =
            ∫ x : ℝ in 𝒥        ε..Real.log R, I * (F ((𝒞        x : ℝ) * I) * (𝒞        x : ℂ)) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          simp only [g_pol, 𝒻              ]
          have hpi : 𝒜           (((π / 2 : ℝ) : ℂ) * I) = I := by
            rw [𝔓                ]
            simp
          rw [hpi, ← 𝒾                 ]
          ring
        rw [hstep1, intervalIntegral.integral_const_mul]
        congr 1
        have hcomp := integral_comp_exp_complex (g := fun u : ℝ => F ((u : ℂ) * I))
          (a := 𝒥        ε) (b := 𝒥        R) (by
            rw [𝒶            hε, 𝒶            hR, 𝒪              hεR.le]
            refine hF_cont.comp (𝒢.mul                         continuous_const).continuousOn
              fun u hu => hrect ⟨⟨by simp; linarith, by simp; exact hR.le⟩, ?_⟩
            exact ⟨by simp; linarith [hu.1], by simp; exact hu.2⟩)
        simpa [𝒶            hε, 𝒶            hR] using hcomp
      have hright : I * (∫ θ : ℝ in (-π / 2)..(π / 2), g_pol ((𝒥        R : ℂ) + (θ : ℂ) * I)) =
          ∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * F (R * 𝒜           ((θ : ℂ) * I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [g_pol, 𝒻              , ← 𝒾                 , 𝒶            hR]
        ring
      have hleft : I * (∫ θ : ℝ in (-π / 2)..(π / 2), g_pol ((𝒥        ε : ℂ) + (θ : ℂ) * I)) =
          ∫ θ : ℝ in (-π / 2)..(π / 2), (I * (ε * 𝒜           ((θ : ℂ) * I))) * F (ε * 𝒜           ((θ : ℂ) * I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [g_pol, 𝒻              , ← 𝒾                 , 𝒶            hε]
        ring
      rw [hbot, htop, hright, hleft] at hcg
      linear_combination hcg
    -- Take limit as `ε → 0⁺`
    have hK_comp : IsCompact (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF_cont.mono hrect)
    have hcont_axis : ContinuousOn (fun y : ℝ => F ((y : ℂ) * I)) (Set.Icc (-R) R) := by
      refine hF_cont.comp (𝒢.mul                         continuous_const).continuousOn fun y hy => ?_
      apply hrect
      exact ⟨⟨by simp; linarith, by simp; exact hR.le⟩, by simpa using hy⟩
    have hint_axis : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume (-R) R :=
      (hcont_axis.mono (by rw [𝒪              (by linarith)])).intervalIntegrable
    have hdiff_bound : ∀ ε : ℝ, 0 < ε → ε < R →
        ‖(∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * F (R * 𝒜           ((θ : ℂ) * I))) -
          I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I))‖ ≤ (π + 2) * M * ε := by
      intro ε hε hεR
      have hsplit1 : (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I)) =
          (∫ y : ℝ in (-R)..(-ε), F ((y : ℂ) * I)) +
          (∫ y : ℝ in (-ε)..ε, F ((y : ℂ) * I)) +
          (∫ y : ℝ in ε..R, F ((y : ℂ) * I)) := by
        have hint_a : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume (-R) (-ε) :=
          hint_axis.mono_set (𝓆                    𝓰                
            (by rw [𝒪              (by linarith)]; exact ⟨by linarith, by linarith⟩))
        have hint_b : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume (-ε) ε :=
          hint_axis.mono_set (𝓆                   
            (by rw [𝒪              (by linarith)]; exact ⟨by linarith, by linarith⟩)
            (by rw [𝒪              (by linarith)]; exact ⟨by linarith, by linarith⟩))
        have hint_c : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume ε R :=
          hint_axis.mono_set (𝓆                   
            (by rw [𝒪              (by linarith)]; exact ⟨by linarith, by linarith⟩)
            Set.right_mem_uIcc)
        have hint_ab : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume (-R) ε :=
          hint_axis.mono_set (𝓆                    𝓰                
            (by rw [𝒪              (by linarith)]; exact ⟨by linarith, by linarith⟩))
        have h1 := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
        have h2 := intervalIntegral.integral_add_adjacent_intervals hint_ab hint_c
        rw [← h2, ← h1]
      have heq :
          (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * F (R * 𝒜           ((θ : ℂ) * I))) -
          I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I)) =
          (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (ε * 𝒜           ((θ : ℂ) * I))) * F (ε * 𝒜           ((θ : ℂ) * I))) -
          I * (∫ y : ℝ in (-ε)..ε, F ((y : ℂ) * I)) := by
        rw [hsplit1]
        linear_combination h_eps ε hε hεR
      rw [heq]
      have hnorm1 : ‖∫ θ : ℝ in (-π / 2)..(π / 2),
          (I * (ε * 𝒜           ((θ : ℂ) * I))) * F (ε * 𝒜           ((θ : ℂ) * I))‖ ≤ M * ε * π := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ε)
          (a := -π / 2) (b := π / 2) (f := fun θ : ℝ =>
            (I * (ε * 𝒜           ((θ : ℂ) * I))) * F (ε * 𝒜           ((θ : ℂ) * I)))
          (fun θ hθ => by
            rw [𝓀              (by linarith [𝒽          ])] at hθ
            rw [norm_mul, norm_mul, norm_mul, 𝓉             , one_mul, 𝒬                ,
              𝓁                   hε.le, 𝓗                            , mul_one]
            have hmem := circle_mem_rect hδ.le hε.le hεR.le ⟨hθ.1.le, hθ.2⟩
            have hFle := hM _ hmem
            nlinarith)
        calc _ ≤ M * ε * |π / 2 - -π / 2| := hb
          _ = M * ε * π := by
              rw [show π / 2 - -π / 2 = π by ring, abs_of_pos 𝒽          ]
      have hnorm2 : ‖I * (∫ y : ℝ in (-ε)..ε, F ((y : ℂ) * I))‖ ≤ 2 * M * ε := by
        rw [norm_mul, 𝓉             , one_mul]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
          (a := -ε) (b := ε) (f := fun y : ℝ => F ((y : ℂ) * I))
          (fun y hy => by
            rw [𝓀              (by linarith)] at hy
            refine hM _ ⟨⟨?_, ?_⟩, ?_⟩
            · simp only [𝓎             , 𝓑                , 𝓴           , mul_zero,
                𝓩                , 𝓵           , zero_mul, sub_self]
              linarith
            · simp only [𝓎             , 𝓑                , 𝓴           , mul_zero,
                𝓩                , 𝓵           , zero_mul, sub_self]
              exact hR.le
            · exact ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩)
        calc _ ≤ M * |ε - -ε| := hb
          _ = 2 * M * ε := by
              rw [show ε - -ε = 2 * ε by ring, abs_of_pos (by linarith)]
              ring
      calc _ ≤ ‖∫ θ : ℝ in (-π / 2)..(π / 2),
              (I * (ε * 𝒜           ((θ : ℂ) * I))) * F (ε * 𝒜           ((θ : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-ε)..ε, F ((y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ M * ε * π + 2 * M * ε := add_le_add hnorm1 hnorm2
        _ = (π + 2) * M * ε := by ring
    refine sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul ((π + 2) * M)).tendsto 0))
      ?_))
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε using hdiff_bound ε hε.1 hε.2
  -- Step 3: Combine `hsemi` and `hrect_left` and peel off `G 0 / z`
  have hF_eq :
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * F (R * 𝒜           ((θ : ℂ) * I))) =
      -(∫ x : ℝ in (-δ)..0, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + (R : ℂ) * I)) := by
    have h0 : I * (∫ y : ℝ in (-R)..R, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)) =
        I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I)) := by simp
    rw [h0] at hrect_left
    linear_combination hsemi + hrect_left
  -- Rewrite each integral of `F` as integral of `H_G` minus `G 0 * integral of (1/z)`
  have hH_cont : ContinuousOn H_G (U \ {0}) := by
    intro z ⟨hzU, hz0⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hG_at : ContinuousAt G z := (hG_diff.differentiableAt (hU_open.mem_nhds hzU)).continuousAt
    exact (hG_at.mul ((continuous_id.mul continuous_const).cexp.continuousAt)).mul
      ((continuousAt_const.div continuousAt_id hz0).add (continuousAt_id.div_const _))
  have hinv_cont : ContinuousOn (fun z : ℂ => G 0 / z) (U \ {0}) := fun z hz =>
    (continuousAt_const.div continuousAt_id hz.2).continuousWithinAt
  have hsemi_split :
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * F (R * 𝒜           ((θ : ℂ) * I))) =
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I))) -
      I * (π : ℂ) * G 0 := by
    have hcongr : ∀ θ ∈ 𝓅        (-π / 2) (π / 2),
        (I * (R * 𝒜           ((θ : ℂ) * I))) * F (R * 𝒜           ((θ : ℂ) * I)) =
        (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I)) - I * G 0 := by
      intro θ _
      have hz0 : (R : ℂ) * 𝒜           ((θ : ℂ) * I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (𝒷                   _)
      rw [hF_of_ne _ hz0, mul_sub]
      congr 1
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hexp0 : 𝒜           ((θ : ℂ) * I) ≠ 0 := 𝒷                   _
      field_simp [hR0, hexp0]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub]
    · simp only [intervalIntegral.integral_const, 𝓨                ]
      have : (π / 2 - -π / 2 : ℝ) = π := by ring
      rw [this]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : Continuous (fun θ : ℝ => (R : ℂ) * 𝒜           ((θ : ℂ) * I)) :=
        continuous_const.mul (𝒯.comp                      (𝒢.mul                         continuous_const))
      refine (continuous_const.mul hmap).continuousOn.mul (hH_cont.comp hmap.continuousOn fun θ hθ => ?_)
      rw [𝒪              (by linarith [𝒽          ])] at hθ
      exact ⟨hrect (circle_mem_rect hδ.le hR.le le_rfl hθ),
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (𝒷                   _)⟩
    · exact intervalIntegrable_const
  have hbot_split :
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
      (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      G 0 * (∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
    have hne : ∀ x : ℝ, (x : ℂ) + ((-R : ℝ) : ℂ) * I ≠ 0 := fun x h => by
      have := congrArg 𝓍          h; simp [hR.ne'] at this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hF_of_ne _ (hne x), mul_one_div]
    · refine ContinuousOn.intervalIntegrable ?_
      refine hH_cont.comp (𝒢.add                         continuous_const).continuousOn fun x hx => ?_
      rw [𝒪              (by linarith)] at hx
      exact ⟨hrect ⟨⟨by simpa using hx.1, by simp; linarith [hx.2]⟩,
        ⟨by simp, by simp; linarith⟩⟩, hne x⟩
    · refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      intro x _
      exact (continuousAt_const.div (𝒢.add                         continuous_const).continuousAt
        (hne x)).continuousWithinAt
  have htop_split :
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + (R : ℂ) * I)) =
      (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I)) -
      G 0 * (∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * I)) := by
    have hne : ∀ x : ℝ, (x : ℂ) + (R : ℂ) * I ≠ 0 := fun x h => by
      have := congrArg 𝓍          h; simp [hR.ne'] at this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hF_of_ne _ (hne x), mul_one_div]
    · refine ContinuousOn.intervalIntegrable ?_
      refine hH_cont.comp (𝒢.add                         continuous_const).continuousOn fun x hx => ?_
      rw [𝒪              (by linarith)] at hx
      exact ⟨hrect ⟨⟨by simpa using hx.1, by simp; linarith [hx.2]⟩,
        ⟨by simp; linarith, by simp⟩⟩, hne x⟩
    · refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      intro x _
      exact (continuousAt_const.div (𝒢.add                         continuous_const).continuousAt
        (hne x)).continuousWithinAt
  have hleft_split :
      (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) -
      G 0 * (∫ y : ℝ in (-R)..R, (1 : ℂ) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hne : ∀ y : ℝ, ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
      have := congrArg 𝓥          h; simp [hδ.ne'] at this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      rw [hF_of_ne _ (hne y), mul_one_div]
    · refine ContinuousOn.intervalIntegrable ?_
      refine hH_cont.comp (continuous_const.add (𝒢.mul                         continuous_const)).continuousOn
        fun y hy => ?_
      rw [𝒪              (by linarith)] at hy
      exact ⟨hrect ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, hne y⟩
    · refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      intro y _
      exact (continuousAt_const.div
        (continuous_const.add (𝒢.mul                         continuous_const)).continuousAt
        (hne y)).continuousWithinAt
  rw [hsemi_split, hbot_split, htop_split, hleft_split] at hF_eq
  have hinv := inv_left_rect_integral hR hδ
  linear_combination -hF_eq + G 0 * hinv

private lemma circle_formula_laplaceTrunc {f : ℝ → ℝ} {B R T : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hT : 0 ≤ T)
    (hf_meas : Measurable f) (hf_bound : ∀ t ≥ 0, |f t| ≤ B) :
    let H_g : ℂ → ℂ := fun z => laplaceTrunc f T z * 𝒜           (z * (T : ℂ)) * (1 / z + z / (R : ℂ) ^ 2)
    (2 * (π : ℂ) * I) * laplaceTrunc f T 0 =
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I))) +
      (∫ θ : ℝ in (π / 2)..(3 * π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I))) := by
  intro H_g
  let P : ℂ → ℂ := fun z => laplaceTrunc f T z * 𝒜           (z * (T : ℂ)) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hP_diff : Differentiable ℂ P :=
    ((differentiable_laplaceTrunc hB hf_meas hf_bound hT).mul
      ((differentiable_id.mul (differentiable_const (T : ℂ))).cexp)).mul
      ((differentiable_const 1).add ((differentiable_id.pow 2).div_const _))
  have hcauchy := 𝔘                                                                            
    (c := 0) (f := P) hR Set.countable_empty hP_diff.continuous.continuousOn
    (fun z _ => hP_diff z)
  have hP0 : P 0 = laplaceTrunc f T 0 := by simp [P]
  rw [hP0] at hcauchy
  simp only [smul_eq_mul, sub_zero] at hcauchy
  -- Unfold `circleIntegral`
  let φ : ℝ → ℂ := fun θ => (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I))
  have hcircle_eq : (∮ z in C(0, R), z⁻¹ * P z) = ∫ θ : ℝ in (0 : ℝ)..(2 * π), φ θ := by
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hz0 : (R : ℂ) * 𝒜           ((θ : ℂ) * I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (𝒷                   _)
    have hmap : circleMap 0 R θ = (R : ℂ) * 𝒜           ((θ : ℂ) * I) := by simp [circleMap]
    have hderiv : deriv (circleMap 0 R) θ = (R : ℂ) * 𝒜           ((θ : ℂ) * I) * I := by
      simp [deriv_circleMap, circleMap]
    rw [smul_eq_mul, hderiv, hmap]
    simp only [P, φ, H_g]
    field_simp [hz0, Complex.ofReal_ne_zero.mpr hR.ne']
  have hφ_per : 𝓺                 φ (2 * π) := by
    intro θ
    simp only [φ]
    have hexp : 𝒜           (((θ + 2 * π : ℝ) : ℂ) * I) = 𝒜           ((θ : ℂ) * I) := by
      rw [𝔄                 , add_mul, 𝒻              ]
      have : ((2 * π : ℝ) : ℂ) * I = 2 * (π : ℂ) * I := by push_cast; ring
      rw [this, 𝔐                       , mul_one]
    rw [hexp]
  have hφ_cont : Continuous φ := by
    have hmap : Continuous (fun θ : ℝ => (R : ℂ) * 𝒜           ((θ : ℂ) * I)) :=
      continuous_const.mul (𝒯.comp                      (𝒢.mul                         continuous_const))
    have hmap_ne : ∀ θ : ℝ, (R : ℂ) * 𝒜           ((θ : ℂ) * I) ≠ 0 := fun θ =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (𝒷                   _)
    have hg_cont : Continuous (laplaceTrunc f T) :=
      (differentiable_laplaceTrunc hB hf_meas hf_bound hT).continuous
    refine (continuous_const.mul hmap).mul ?_
    exact ((hg_cont.comp hmap).mul
      (𝒯.comp                      (hmap.mul continuous_const))).mul
      ((continuous_const.div hmap hmap_ne).add (hmap.div_const _))
  have hshift : (∫ θ : ℝ in (0 : ℝ)..(2 * π), φ θ) = ∫ θ : ℝ in (-π / 2)..(3 * π / 2), φ θ := by
    have h := hφ_per.intervalIntegral_add_eq (-π / 2) 0
    simpa [show -π / 2 + 2 * π = 3 * π / 2 by ring] using h.symm
  have hsplit : (∫ θ : ℝ in (-π / 2)..(3 * π / 2), φ θ) =
      (∫ θ : ℝ in (-π / 2)..(π / 2), φ θ) + (∫ θ : ℝ in (π / 2)..(3 * π / 2), φ θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable _ _) (hφ_cont.intervalIntegrable _ _)).symm
  rw [← hcauchy, hcircle_eq, hshift, hsplit]

private lemma newman_tauberian
    {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable f)
    (hf_bound : ∀ t ≥ 0, |f t| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hG_diff : DifferentiableOn ℂ G U)
    (hG_lap : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * 𝒜           (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => laplaceTrunc f T 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose `R > 0` so that `2 * B / R < η / 2`
  let R : ℝ := 4 * B / η + 1
  have hR : 0 < R := by positivity
  have hBR : 2 * B / R < η / 2 := by
    rw [div_lt_iff₀ hR]
    have h1 : 4 * B / η < R := by simp [R]
    have : 2 * B = (η / 2) * (4 * B / η) := by field_simp [hη.ne']; ring
    rw [this]
    exact mul_lt_mul_of_pos_left h1 (half_pos hη)
  -- Choose `δ > 0` such that `[-δ, R] × [-R, R] ⊆ U`
  obtain ⟨δ, hδ, hrect⟩ := exists_delta_rect_subset hU_open hU_sub hR
  -- Uniform bound `M` on `G(z) * (1/z + z/R^2)` along the three segments of `L_rect`
  let K_base : ℂ → ℂ := fun z => G z * (1 / z + z / (R : ℂ) ^ 2)
  have hK_cont : ContinuousOn K_base (U \ {0}) := by
    intro z ⟨hzU, hz0⟩
    exact ((hG_diff.differentiableAt (hU_open.mem_nhds hzU)).continuousAt.mul
      ((continuousAt_const.div continuousAt_id hz0).add (continuousAt_id.div_const _))).continuousWithinAt
  have hbot_cont : ContinuousOn (fun x : ℝ => K_base ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-δ) 0) := by
    refine hK_cont.comp (𝒢.add                         continuous_const).continuousOn fun x hx => ?_
    refine ⟨hrect ⟨⟨by simpa using hx.1, by simp; linarith [hx.2]⟩, ⟨by simp, by simp; linarith⟩⟩, ?_⟩
    intro h; have := congrArg 𝓍          h; simp [hR.ne'] at this
  have htop_cont : ContinuousOn (fun x : ℝ => K_base ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-δ) 0) := by
    refine hK_cont.comp (𝒢.add                         continuous_const).continuousOn fun x hx => ?_
    refine ⟨hrect ⟨⟨by simpa using hx.1, by simp; linarith [hx.2]⟩, ⟨by simp; linarith, by simp⟩⟩, ?_⟩
    intro h; have := congrArg 𝓍          h; simp [hR.ne'] at this
  have hleft_cont : ContinuousOn (fun y : ℝ => K_base (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine hK_cont.comp (continuous_const.add (𝒢.mul                         continuous_const)).continuousOn
      fun y hy => ?_
    refine ⟨hrect ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, ?_⟩
    intro h; have := congrArg 𝓥          h; simp [hδ.ne'] at this
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hbot_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn htop_cont
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hleft_cont
  let M : ℝ := max 1 (max M₁ (max M₂ M₃))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM₁_le : ∀ x ∈ Set.Icc (-δ) 0, ‖K_base ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ M := fun x hx =>
    (hM₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM₂_le : ∀ x ∈ Set.Icc (-δ) 0, ‖K_base ((x : ℂ) + (R : ℂ) * I)‖ ≤ M := fun x hx =>
    (hM₂ x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hM₃_le : ∀ y ∈ Set.Icc (-R) R, ‖K_base (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M := fun y hy =>
    (hM₃ y hy).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  -- Main estimate for any `T > 0`
  have hmain : ∀ T : ℝ, 0 < T →
      ‖G 0 - laplaceTrunc f T 0‖ ≤ 2 * B / R + (M / π) * (R * 𝒞        (-δ * T) + 1 / T) := by
    intro T hT
    let H_G : ℂ → ℂ := fun z => G z * 𝒜           (z * (T : ℂ)) * (1 / z + z / (R : ℂ) ^ 2)
    let H_g : ℂ → ℂ := fun z => laplaceTrunc f T z * 𝒜           (z * (T : ℂ)) * (1 / z + z / (R : ℂ) ^ 2)
    have hG_eq := contour_formula_G (T := T) hR hδ hU_open hrect hG_diff
    have hg_eq := circle_formula_laplaceTrunc hB hR hT.le hf_meas hf_bound
    have hsub_eq :
        (2 * (π : ℂ) * I) * (G 0 - laplaceTrunc f T 0) =
        ((∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I))) -
         (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I)))) -
        (∫ θ : ℝ in (π / 2)..(3 * π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I))) -
        (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
          (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I))) := by
      linear_combination hG_eq - hg_eq
    -- Bound Term 1: right semicircle `θ ∈ [-π/2, π/2]`
    have hterm1 :
        ‖(∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I))) -
         (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I)))‖ ≤
        2 * π * B / R := by
      have hmap : Continuous (fun θ : ℝ => (R : ℂ) * 𝒜           ((θ : ℂ) * I)) :=
        continuous_const.mul (𝒯.comp                      (𝒢.mul                         continuous_const))
      have hmap_ne : ∀ θ : ℝ, (R : ℂ) * 𝒜           ((θ : ℂ) * I) ≠ 0 := fun θ =>
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (𝒷                   _)
      have hG_int : IntervalIntegrable
          (fun θ : ℝ => (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I)))
          volume (-π / 2) (π / 2) := by
        refine ContinuousOn.intervalIntegrable ?_
        have hH_cont : ContinuousOn H_G (U \ {0}) := fun z ⟨hzU, hz0⟩ =>
          (((hG_diff.differentiableAt (hU_open.mem_nhds hzU)).continuousAt.mul
            ((continuous_id.mul continuous_const).cexp.continuousAt)).mul
            ((continuousAt_const.div continuousAt_id hz0).add (continuousAt_id.div_const _))).continuousWithinAt
        refine (continuous_const.mul hmap).continuousOn.mul (hH_cont.comp hmap.continuousOn fun θ hθ => ?_)
        rw [𝒪              (by linarith [𝒽          ])] at hθ
        exact ⟨hrect (circle_mem_rect hδ.le hR.le le_rfl hθ), hmap_ne θ⟩
      have hg_int : IntervalIntegrable
          (fun θ : ℝ => (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I)))
          volume (-π / 2) (π / 2) := by
        have hcont : Continuous
            (fun θ : ℝ => (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I))) :=
          (continuous_const.mul hmap).mul
            ((((differentiable_laplaceTrunc hB hf_meas hf_bound hT.le).continuous.comp hmap).mul
              (𝒯.comp                      (hmap.mul continuous_const))).mul
              ((continuous_const.div hmap hmap_ne).add (hmap.div_const _)))
        exact hcont.intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hG_int hg_int]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R)
        (a := -π / 2) (b := π / 2)
        (f := fun θ : ℝ =>
          (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I)) -
          (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I)))
        (fun θ hθ => ?_)
      · calc _ ≤ (2 * B / R) * |π / 2 - -π / 2| := hb
          _ = 2 * π * B / R := by
              rw [show π / 2 - -π / 2 = π by ring, abs_of_pos 𝒽          ]
              ring
      · rw [𝓀              (by linarith [𝒽          ])] at hθ
        set z : ℂ := (R : ℂ) * 𝒜           ((θ : ℂ) * I)
        have hfact :
            (I * z) * H_G z - (I * z) * H_g z =
            (G z - laplaceTrunc f T z) * 𝒜           (z * (T : ℂ)) *
              ((I * z) * (1 / z + z / (R : ℂ) ^ 2)) := by
          simp only [H_G, H_g]; ring
        rw [hfact, norm_mul, norm_mul, norm_circle_kernel R θ hR]
        rcases eq_or_lt_of_le (𝓌                          ⟨by linarith [hθ.1], hθ.2⟩) with hcos0 | hcos_pos
        · rw [← hcos0, abs_zero, mul_zero, mul_zero]
          positivity
        · have hz_re : z.re = R * 𝒰        θ := by
            simp [z, 𝓎             , 𝓇                          ]
          have hz_re_pos : 0 < z.re := by rw [hz_re]; positivity
          have htail : G z - laplaceTrunc f T z =
              ∫ t in Set.Ioi T, (f t : ℂ) * 𝒜           (-z * (t : ℂ)) := by
            have hint_all : IntegrableOn (fun t : ℝ => (f t : ℂ) * 𝒜           (-z * (t : ℂ)))
                (Set.Ioi (0 : ℝ)) volume := by
              have hmeas : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ) * 𝒜           (-z * (t : ℂ)))
                  (volume.restrict (Set.Ioi (0 : ℝ))) :=
                ((𝒢.measurable.comp                         hf_meas).mul
                  (𝒯.comp                      (continuous_const.mul 𝒢                        )).measurable).aestronglyMeasurable
              have hdom : IntegrableOn (fun t : ℝ => B * 𝒞        ((-z.re) * t)) (Set.Ioi (0 : ℝ)) volume :=
                (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz_re_pos) 0).const_mul B
              refine hdom.mono' hmeas ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [norm_mul, 𝒬                , 𝒹               , 𝒱               ]
              have hre : (-z * (t : ℂ)).re = (-z.re) * t := by simp
              rw [hre]
              exact mul_le_mul_of_nonneg_right (hf_bound t ht.le) (𝒩               _)
            rw [hG_lap z hz_re_pos, laplaceTrunc, ← intervalIntegral.integral_interval_add_Ioi hint_all
              (hint_all.mono_set (𝓓                  hT.le)), add_sub_cancel_left]
          have htail_norm : ‖G z - laplaceTrunc f T z‖ ≤ B * 𝒞        (-z.re * T) / z.re := by
            rw [htail]
            have hdom : IntegrableOn (fun t : ℝ => B * 𝒞        ((-z.re) * t)) (Set.Ioi T) volume :=
              (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz_re_pos) T).const_mul B
            have hle : ‖∫ t in Set.Ioi T, (f t : ℂ) * 𝒜           (-z * (t : ℂ))‖ ≤
                ∫ t in Set.Ioi T, B * 𝒞        ((-z.re) * t) := by
              refine (norm_integral_le_integral_norm _).trans ?_
              refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun t ht => ?_
              · have hmeas : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ) * 𝒜           (-z * (t : ℂ)))
                    (volume.restrict (Set.Ioi T)) :=
                  ((𝒢.measurable.comp                         hf_meas).mul
                    (𝒯.comp                      (continuous_const.mul 𝒢                        )).measurable).aestronglyMeasurable
                exact (hdom.mono' hmeas (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                    rw [norm_mul, 𝒬                , 𝒹               , 𝒱               ]
                    have : (-z * (u : ℂ)).re = (-z.re) * u := by simp
                    rw [this]
                    exact mul_le_mul_of_nonneg_right (hf_bound u (hT.trans hu).le) (𝒩               _))).norm
              · rw [norm_mul, 𝒬                , 𝒹               , 𝒱               ]
                have : (-z * (t : ℂ)).re = (-z.re) * t := by simp
                rw [this]
                exact mul_le_mul_of_nonneg_right (hf_bound t (hT.trans ht).le) (𝒩               _)
            have hreal_int : ∫ t in Set.Ioi T, B * 𝒞        ((-z.re) * t) =
                B * 𝒞        (-z.re * T) / z.re := by
              rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _, neg_div_neg_eq, mul_div_assoc]
            exact hle.trans_eq hreal_int
          have hexp_norm : ‖𝒜           (z * (T : ℂ))‖ = 𝒞        (z.re * T) := by
            rw [𝒱               ]; simp
          rw [hexp_norm, abs_of_pos hcos_pos]
          calc ‖G z - laplaceTrunc f T z‖ * 𝒞        (z.re * T) * (2 * 𝒰        θ)
              ≤ (B * 𝒞        (-z.re * T) / z.re) * 𝒞        (z.re * T) * (2 * 𝒰        θ) := by
                gcongr
            _ = 2 * B / R := by
                rw [hz_re]
                have hexp_cancel : 𝒞        (-(R * 𝒰        θ) * T) * 𝒞        (R * 𝒰        θ * T) = 1 := by
                  rw [← 𝓖           ]; simp
                have : (B * 𝒞        (-(R * 𝒰        θ) * T) / (R * 𝒰        θ)) *
                    𝒞        (R * 𝒰        θ * T) * (2 * 𝒰        θ) =
                    (B * (𝒞        (-(R * 𝒰        θ) * T) * 𝒞        (R * 𝒰        θ * T)) *
                      (2 * 𝒰        θ)) / (R * 𝒰        θ) := by ring
                rw [this, hexp_cancel, mul_one]
                field_simp [hR.ne', hcos_pos.ne']
    -- Bound Term 2: left semicircle `θ ∈ [π/2, 3π/2]`
    have hterm2 :
        ‖∫ θ : ℝ in (π / 2)..(3 * π / 2),
          (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I))‖ ≤
        2 * π * B / R := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R)
        (a := π / 2) (b := 3 * π / 2)
        (f := fun θ : ℝ =>
          (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I)))
        (fun θ hθ => ?_)
      · calc _ ≤ (2 * B / R) * |3 * π / 2 - π / 2| := hb
          _ = 2 * π * B / R := by
              rw [show 3 * π / 2 - π / 2 = π by ring, abs_of_pos 𝒽          ]
              ring
      · rw [𝓀              (by linarith [𝒽          ])] at hθ
        set z : ℂ := (R : ℂ) * 𝒜           ((θ : ℂ) * I)
        have hfact :
            (I * z) * H_g z =
            laplaceTrunc f T z * 𝒜           (z * (T : ℂ)) *
              ((I * z) * (1 / z + z / (R : ℂ) ^ 2)) := by
          simp only [H_g]; ring
        rw [hfact, norm_mul, norm_mul, norm_circle_kernel R θ hR]
        have hcos_nonpos : 𝒰        θ ≤ 0 := by
          have hθ' : θ - π ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          have h := 𝓌                          hθ'
          rw [𝔧              ] at h
          linarith
        rcases eq_or_lt_of_le hcos_nonpos with hcos0 | hcos_neg
        · rw [hcos0, abs_zero, mul_zero, mul_zero]
          positivity
        · have hz_re : z.re = R * 𝒰        θ := by
            simp [z, 𝓎             , 𝓇                          ]
          have hz_re_neg : z.re < 0 := by
            rw [hz_re]
            exact mul_neg_of_pos_of_neg hR hcos_neg
          have hpos_a : 0 < -z.re := neg_pos.mpr hz_re_neg
          have hg_norm : ‖laplaceTrunc f T z‖ ≤ B * 𝒞        (-z.re * T) / (-z.re) := by
            unfold laplaceTrunc
            have hle : ‖∫ t : ℝ in (0 : ℝ)..T, (f t : ℂ) * 𝒜           (-z * (t : ℂ))‖ ≤
                ∫ t : ℝ in (0 : ℝ)..T, B * 𝒞        ((-z.re) * t) := by
              refine intervalIntegral.norm_integral_le_of_norm_le hT.le ?_ ?_
              · refine 𝒵                           fun t ht => ?_
                rw [norm_mul, 𝒬                , 𝒹               , 𝒱               ]
                have : (-z * (t : ℂ)).re = (-z.re) * t := by simp
                rw [this]
                exact mul_le_mul_of_nonneg_right (hf_bound t ht.1.le) (𝒩               _)
              · exact (continuous_const.mul (𝒲.comp                  
                  (continuous_const.mul continuous_id))).intervalIntegrable _ _
            have hcalc : ∫ t : ℝ in (0 : ℝ)..T, B * 𝒞        ((-z.re) * t) =
                B * (𝒞        ((-z.re) * T) - 1) / (-z.re) := by
              rw [intervalIntegral.integral_const_mul]
              have hftc : ∫ t : ℝ in (0 : ℝ)..T, 𝒞        ((-z.re) * t) =
                  𝒞        ((-z.re) * T) / (-z.re) - 𝒞        ((-z.re) * 0) / (-z.re) := by
                refine intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (f := fun x : ℝ => 𝒞        ((-z.re) * x) / (-z.re)) (fun t _ => ?_) ?_
                · have h1 : HasDerivAt (fun x : ℝ => (-z.re) * x) (-z.re) t := by
                    simpa using (hasDerivAt_id t).const_mul (-z.re)
                  have h2 := (h1.exp).div_const (-z.re)
                  have heq : 𝒞        ((-z.re) * t) * (-z.re) / (-z.re) = 𝒞        ((-z.re) * t) :=
                    mul_div_cancel_right₀ _ hpos_a.ne'
                  exact heq ▸ h2
                · exact (𝒲.comp                   (continuous_const.mul continuous_id)).intervalIntegrable _ _
              rw [hftc, mul_zero, 𝓏            ]
              ring
            rw [hcalc] at hle
            refine hle.trans ?_
            gcongr
            linarith
          have hexp_norm : ‖𝒜           (z * (T : ℂ))‖ = 𝒞        (z.re * T) := by
            rw [𝒱               ]; simp
          rw [hexp_norm, abs_of_neg hcos_neg]
          calc ‖laplaceTrunc f T z‖ * 𝒞        (z.re * T) * (2 * -𝒰        θ)
              ≤ (B * 𝒞        (-z.re * T) / (-z.re)) * 𝒞        (z.re * T) * (2 * -𝒰        θ) := by
                gcongr
                linarith
            _ = 2 * B / R := by
                rw [hz_re]
                have hexp_cancel : 𝒞        (-(R * 𝒰        θ) * T) * 𝒞        (R * 𝒰        θ * T) = 1 := by
                  rw [← 𝓖           ]; simp
                have : (B * 𝒞        (-(R * 𝒰        θ) * T) / -(R * 𝒰        θ)) *
                    𝒞        (R * 𝒰        θ * T) * (2 * -𝒰        θ) =
                    (B * (𝒞        (-(R * 𝒰        θ) * T) * 𝒞        (R * 𝒰        θ * T)) *
                      (2 * -𝒰        θ)) / (R * -𝒰        θ) := by ring
                rw [this, hexp_cancel, mul_one]
                field_simp [hR.ne', hcos_neg.ne]
    -- Bound Term 3: left rectangle `L_rect`
    have hbot_norm : ‖∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ M / T := by
      have hle : ‖∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤
          ∫ x : ℝ in (-δ)..0, M * 𝒞        (x * T) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
        · refine 𝒵                           fun x hx => ?_
          have hfact : H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
              K_base ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
                𝒜           (((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (T : ℂ)) := by
            simp only [H_G, K_base]; ring
          rw [hfact, norm_mul, 𝒱               ]
          have hre : (((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (T : ℂ)).re = x * T := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hM₁_le x ⟨hx.1.le, hx.2⟩) (𝒩               _)
        · exact (continuous_const.mul (𝒲.comp                  
            (continuous_id.mul continuous_const))).intervalIntegrable _ _
      have hcalc : ∫ x : ℝ in (-δ)..0, M * 𝒞        (x * T) = M * (1 - 𝒞        (-δ * T)) / T := by
        rw [intervalIntegral.integral_const_mul]
        have hftc : ∫ x : ℝ in (-δ)..0, 𝒞        (x * T) =
            𝒞        (0 * T) / T - 𝒞        ((-δ) * T) / T := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ => 𝒞        (u * T) / T) (fun x _ => ?_) ?_
          · have h1 : HasDerivAt (fun u : ℝ => u * T) T x := by
              simpa using (hasDerivAt_id x).mul_const T
            have h2 := (h1.exp).div_const T
            have heq : 𝒞        (x * T) * T / T = 𝒞        (x * T) := mul_div_cancel_right₀ _ hT.ne'
            exact heq ▸ h2
          · exact (𝒲.comp                   (continuous_id.mul continuous_const)).intervalIntegrable _ _
        rw [hftc, zero_mul, 𝓏            ]
        ring
      rw [hcalc] at hle
      refine hle.trans ?_
      have : 1 - 𝒞        (-δ * T) ≤ 1 := by linarith [𝒩               (-δ * T)]
      calc M * (1 - 𝒞        (-δ * T)) / T ≤ M * 1 / T := by gcongr
        _ = M / T := by ring
    have htop_norm : ‖∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I)‖ ≤ M / T := by
      have hle : ‖∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I)‖ ≤
          ∫ x : ℝ in (-δ)..0, M * 𝒞        (x * T) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
        · refine 𝒵                           fun x hx => ?_
          have hfact : H_G ((x : ℂ) + (R : ℂ) * I) =
              K_base ((x : ℂ) + (R : ℂ) * I) *
                𝒜           (((x : ℂ) + (R : ℂ) * I) * (T : ℂ)) := by
            simp only [H_G, K_base]; ring
          rw [hfact, norm_mul, 𝒱               ]
          have hre : (((x : ℂ) + (R : ℂ) * I) * (T : ℂ)).re = x * T := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hM₂_le x ⟨hx.1.le, hx.2⟩) (𝒩               _)
        · exact (continuous_const.mul (𝒲.comp                  
            (continuous_id.mul continuous_const))).intervalIntegrable _ _
      have hcalc : ∫ x : ℝ in (-δ)..0, M * 𝒞        (x * T) = M * (1 - 𝒞        (-δ * T)) / T := by
        rw [intervalIntegral.integral_const_mul]
        have hftc : ∫ x : ℝ in (-δ)..0, 𝒞        (x * T) =
            𝒞        (0 * T) / T - 𝒞        ((-δ) * T) / T := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ => 𝒞        (u * T) / T) (fun x _ => ?_) ?_
          · have h1 : HasDerivAt (fun u : ℝ => u * T) T x := by
              simpa using (hasDerivAt_id x).mul_const T
            have h2 := (h1.exp).div_const T
            have heq : 𝒞        (x * T) * T / T = 𝒞        (x * T) := mul_div_cancel_right₀ _ hT.ne'
            exact heq ▸ h2
          · exact (𝒲.comp                   (continuous_id.mul continuous_const)).intervalIntegrable _ _
        rw [hftc, zero_mul, 𝓏            ]
        ring
      rw [hcalc] at hle
      refine hle.trans ?_
      have : 1 - 𝒞        (-δ * T) ≤ 1 := by linarith [𝒩               (-δ * T)]
      calc M * (1 - 𝒞        (-δ * T)) / T ≤ M * 1 / T := by gcongr
        _ = M / T := by ring
    have hleft_norm : ‖I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
        2 * R * M * 𝒞        (-δ * T) := by
      rw [norm_mul, 𝓉             , one_mul]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * 𝒞        (-δ * T))
        (a := -R) (b := R) (f := fun y : ℝ => H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (fun y hy => by
          rw [𝓀              (by linarith)] at hy
          have hfact : H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
              K_base (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
                𝒜           ((((-δ : ℝ) : ℂ) + (y : ℂ) * I) * (T : ℂ)) := by
            simp only [H_G, K_base]; ring
          rw [hfact, norm_mul, 𝒱               ]
          have hre : ((((-δ : ℝ) : ℂ) + (y : ℂ) * I) * (T : ℂ)).re = -δ * T := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hM₃_le y ⟨hy.1.le, hy.2⟩) (𝒩               _))
      calc _ ≤ M * 𝒞        (-δ * T) * |R - -R| := hb
        _ = 2 * R * M * 𝒞        (-δ * T) := by
            rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
            ring
    have hterm3 :
        ‖-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
          (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I))‖ ≤
        2 * R * M * 𝒞        (-δ * T) + 2 * M / T := by
      have h1 := norm_add_le
        (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
        (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I))
      have h2 := norm_add_le
        (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))
        (I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
      rw [norm_neg] at h2
      have h2MT : M / T + M / T = 2 * M / T := by ring
      linarith
    have htotal : ‖(2 * (π : ℂ) * I) * (G 0 - laplaceTrunc f T 0)‖ ≤
        4 * π * B / R + 2 * R * M * 𝒞        (-δ * T) + 2 * M / T := by
      rw [hsub_eq]
      have h1 := norm_sub_le
        (((∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I))) -
         (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I)))) -
        (∫ θ : ℝ in (π / 2)..(3 * π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I))))
        (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
          (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I)))
      have h2 := norm_sub_le
        ((∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_G (R * 𝒜           ((θ : ℂ) * I))) -
         (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I))))
        (∫ θ : ℝ in (π / 2)..(3 * π / 2), (I * (R * 𝒜           ((θ : ℂ) * I))) * H_g (R * 𝒜           ((θ : ℂ) * I)))
      have h4pi : 2 * π * B / R + 2 * π * B / R = 4 * π * B / R := by ring
      linarith
    have hnorm_lhs : ‖(2 * (π : ℂ) * I) * (G 0 - laplaceTrunc f T 0)‖ =
        (2 * π) * ‖G 0 - laplaceTrunc f T 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, 𝓧                 , 𝒬                ,
        𝓁                   𝒽.le          , 𝓉             , mul_one]
    rw [hnorm_lhs] at htotal
    have h2pi : 0 < 2 * π := by positivity
    rw [← le_div_iff₀' h2pi] at htotal
    refine htotal.trans_eq ?_
    field_simp [𝒽.ne'          ]
    ring
  -- Now choose `T₀` large enough that `(M / π) * (R * exp(-δ * T) + 1 / T) < η / 2`
  have htail_tend : Tendsto (fun T : ℝ => (M / π) * (R * 𝒞        (-δ * T) + 1 / T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => R * 𝒞        (-δ * T)) atTop (𝓝 0) := by
      have hexp := 𝔜.comp                     
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id)
      simpa using hexp.const_mul R
    have h2 : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.add h2).const_mul (M / π)
  have hev := (tendsto_order.mp htail_tend).2 (η / 2) (half_pos hη)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  refine ⟨max 1 T₁, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos ((le_max_left 1 T₁).trans hT)
  have hT_ge : T₁ ≤ T := (le_max_right 1 T₁).trans hT
  rw [dist_comm, dist_eq_norm]
  calc ‖G 0 - laplaceTrunc f T 0‖
      ≤ 2 * B / R + (M / π) * (R * 𝒞        (-δ * T) + 1 / T) := hmain T hT_pos
    _ < η / 2 + η / 2 := add_lt_add hBR (hT₁ T hT_ge)
    _ = η := add_halves η

/- Part 5: From convergence of `∫_0^T (e^{-t} ψ(e^t) - 1) dt` to `ψ(N) ≤ (1 + ε) * N` -/

private lemma psi_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Chebyshev.psi N ≤ (1 + ε) * (N : ℝ) := by
  have hB : (0 : ℝ) < 𝒥        4 + 4 := by
    have : 0 ≤ 𝒥        4 := 𝓈               (by norm_num)
    linarith
  have htend_c : Tendsto (fun T : ℝ => laplaceTrunc f_psi T 0) atTop (𝓝 (G_fun 0)) :=
    newman_tauberian hB f_psi_measurable (fun t _ => f_psi_abs_le)
      isOpen_U_dom re_nonneg_subset_U_dom differentiableOn_G_fun (fun z hz => G_fun_eq_laplace hz)
  have htend : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f_psi t) atTop (𝓝 (G_fun 0).re) := by
    have hre := (𝔗.tendsto                     (G_fun 0)).comp htend_c
    refine hre.congr fun T => ?_
    simp only [𝓹                  , laplaceTrunc, neg_zero, zero_mul, 𝓫               , mul_one]
    rw [intervalIntegral.integral_ofReal, 𝓑                ]
  set δ : ℝ := 𝒥        (1 + ε / 2)
  have hδ_pos : 0 < δ := 𝔢            (by linarith)
  have hexp_δ : 𝒞        δ = 1 + ε / 2 := 𝒶            (by linarith)
  set c : ℝ := (1 + ε) / (1 + ε / 2) - 1
  have hc_pos : 0 < c := by
    have hden : 0 < 1 + ε / 2 := by linarith
    rw [sub_pos, one_lt_div hden]
    linarith
  have hcδ : 0 < c * δ / 2 := by positivity
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T₀, hT₀⟩ := htend (c * δ / 2) hcδ
  have hN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ T₀ ≤ 𝒥        (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
    have h2 : ∀ᶠ N : ℕ in atTop, T₀ ≤ 𝒥        (N : ℝ) :=
      (𝔛.comp                      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop T₀)
    exact h1.and h2
  filter_upwards [hN_ev] with N ⟨hN1, hN_log⟩
  by_contra! hgt
  set T : ℝ := 𝒥        (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := 𝓃.mpr            hN1
  have hexp_T : 𝒞        T = (N : ℝ) := 𝒶            hN_pos
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f_psi volume a b := fun a b => by
    have hmono : Monotone (fun t : ℝ => Chebyshev.psi (𝒞        t)) :=
      Chebyshev.psi_mono.comp 𝓮                
    have h1 : IntervalIntegrable (fun t : ℝ => Chebyshev.psi (𝒞        t)) volume a b :=
      hmono.intervalIntegrable
    have h2 : Continuous (fun t : ℝ => 𝒞        (-t)) :=
      𝒲.comp                   continuous_neg
    have hprod : IntervalIntegrable (fun t : ℝ => 𝒞        (-t) * Chebyshev.psi (𝒞        t)) volume a b := by
      simpa only [mul_comm] using h1.continuousOn_mul h2.continuousOn
    exact hprod.sub intervalIntegrable_const
  have hint_upper : (∫ t in T..(T + δ), f_psi t) < c * δ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 T) (hf_int T (T + δ))
    have hdiff : ∫ t in T..(T + δ), f_psi t =
        (∫ t in (0 : ℝ)..(T + δ), f_psi t) - (∫ t in (0 : ℝ)..T, f_psi t) := by
      linarith
    rw [hdiff]
    have h1 := hT₀ (T + δ) (by linarith)
    have h2 := hT₀ T hN_log
    rw [𝔦           ] at h1 h2
    have h3 : (∫ t in (0 : ℝ)..(T + δ), f_psi t) - (∫ t in (0 : ℝ)..T, f_psi t) ≤
        |(∫ t in (0 : ℝ)..(T + δ), f_psi t) - (G_fun 0).re| +
        |(∫ t in (0 : ℝ)..T, f_psi t) - (G_fun 0).re| := by
      calc _ = ((∫ t in (0 : ℝ)..(T + δ), f_psi t) - (G_fun 0).re) -
              ((∫ t in (0 : ℝ)..T, f_psi t) - (G_fun 0).re) := by ring
        _ ≤ _ := by linarith [le_abs_self ((∫ t in (0 : ℝ)..(T + δ), f_psi t) - (G_fun 0).re),
            neg_le_abs ((∫ t in (0 : ℝ)..T, f_psi t) - (G_fun 0).re)]
    linarith
  have hint_lower : c * δ ≤ ∫ t in T..(T + δ), f_psi t := by
    have hconst : ∫ _ in T..(T + δ), c = c * δ := by
      simp [smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hf_int T (T + δ))
      fun t ht => ?_
    have hexp_ge : (N : ℝ) ≤ 𝒞        t := by
      rw [← hexp_T]
      exact 𝓂.mpr               ht.1
    have hexp_le : 𝒞        t ≤ (N : ℝ) * (1 + ε / 2) := by
      calc 𝒞        t ≤ 𝒞        (T + δ) := 𝓂.mpr               ht.2
        _ = 𝒞        T * 𝒞        δ := 𝓖            T δ
        _ = (N : ℝ) * (1 + ε / 2) := by rw [hexp_T, hexp_δ]
    have hpsi_ge : (1 + ε) * (N : ℝ) ≤ Chebyshev.psi (𝒞        t) :=
      hgt.le.trans (Chebyshev.psi_mono hexp_ge)
    unfold f_psi
    rw [𝓠           , inv_mul_eq_div]
    have hden_pos : 0 < (N : ℝ) * (1 + ε / 2) := by positivity
    have h1 : (1 + ε) / (1 + ε / 2) = ((1 + ε) * (N : ℝ)) / ((N : ℝ) * (1 + ε / 2)) := by
      field_simp [hN_pos.ne']
    have h2 : ((1 + ε) * (N : ℝ)) / ((N : ℝ) * (1 + ε / 2)) ≤
        Chebyshev.psi (𝒞        t) / 𝒞        t := by
      calc ((1 + ε) * (N : ℝ)) / ((N : ℝ) * (1 + ε / 2))
          ≤ ((1 + ε) * (N : ℝ)) / 𝒞        t :=
            div_le_div_of_nonneg_left (by positivity) (𝓷            t) hexp_le
        _ ≤ Chebyshev.psi (𝒞        t) / 𝒞        t :=
            div_le_div_of_nonneg_right hpsi_ge (𝒩               t)
    linarith [h1, h2]
  linarith

end Erdos311Proof

theorem OMA.solution : type_of% @Erdos311.delta_ge_exp := by
  intro ε hε
  filter_upwards [psi_eventually_le ε hε] with N hN
  have hlcm_pos : (0 : ℝ) < ((𝒿           N : ℕ) : ℝ) :=
    𝓃.mpr            (𝓶               N)
  have hlog : 𝒥        ((𝒿           N : ℕ) : ℝ) ≤ (1 + ε) * (N : ℝ) := by
    rwa [← Chebyshev.psi_eq_log_lcmUpto]
  have hlcm_le : ((𝒿           N : ℕ) : ℝ) ≤ 𝒞        ((1 + ε) * (N : ℝ)) := by
    calc ((𝒿           N : ℕ) : ℝ)
        = 𝒞        (𝒥        ((𝒿           N : ℕ) : ℝ)) := (𝒶            hlcm_pos).symm
      _ ≤ 𝒞        ((1 + ε) * (N : ℝ)) := 𝓂.mpr               hlog
  calc 𝒞        (-(1 + ε) * (N : ℝ))
      = 1 / 𝒞        ((1 + ε) * (N : ℝ)) := by
        rw [neg_mul, 𝓠           , one_div]
    _ ≤ 1 / ((𝒿           N : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hlcm_pos hlcm_le
    _ ≤ Erdos311.delta N := delta_ge_inv_lcm_aux N
