import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝒢,vonMangoldt → 𝒰,LSeriesSummable_vonMangoldt → 𝒵,LSeries_zeta_eq_riemannZeta → 𝓇,LSeriesSummable_zeta_iff → 𝓒,zeta_apply → 𝓓,moebius → 𝓳,moebius_apply_of_squarefree → 𝕤,LSeries_zeta_mul_Lseries_moebius → 𝕥,LSeries_zeta_eq → 𝕦,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → 𝕧
open Complex renaming cpow_def_of_ne_zero → 𝒪,norm_real → 𝒬,re → 𝒯,abs_im_le_norm → 𝒲,norm_cpow_eq_rpow_re_of_pos → 𝒴,norm_natCast_cpow_of_pos → 𝒸,continuous_re → 𝒹,continuous_ofReal → 𝒽,ofReal_cpow → 𝒿,ofReal_re → 𝓀,measurable_ofReal → 𝓁,abs_re_le_norm → 𝓃,mem_reProdIm → 𝓅,normSq_eq_norm_sq → 𝓈,ofReal_log → 𝓉,sub_re → 𝓊,reCLM_apply → 𝓋,ofReal_natCast → 𝓌,sub_im → 𝓏,mul_re → 𝓐,ofReal_mul → 𝓑,im → 𝓖,one_im → 𝓛,normSq → 𝓜,equivRealProdCLM → 𝓬,ofReal_div → 𝓭,ext → 𝓮,differentiableOn_dslope → 𝓴,re_ofReal_mul → 𝓷,reCLM → 𝓺,normSq_apply → 𝓻,one_re → 𝓾,neg_re → 𝓿,ofReal_one → 𝔀,norm_le_of_forall_mem_frontier_norm_le → 𝔅,cpow_one → 𝔇,zero_re → 𝔏,exp_add → 𝔐,add_re → 𝔓,norm_le_abs_re_add_abs_im → 𝔘,ofRealCLM → 𝔚,conj_conj → 𝔛,one_cpow → 𝔡,cpow_sub → 𝔢,cpow_add → 𝔣,log → 𝔤,norm_exp_ofReal_mul_I → 𝔦,norm_I → 𝔫,ofRealCLM_apply → 𝔯,I_sq → 𝔰,normSq_ofReal → 𝔴,div_ofReal_re → 𝔵,ofReal_zero → 𝕀,exp_ne_zero → 𝕁,conj_ofReal → 𝕂,ofReal_sum → 𝕃,ofReal_inv → 𝕄,norm_ofNat → 𝕆,normSq_sub → 𝕊,ofReal_im → 𝕌,norm_conj → 𝕍,norm_exp → 𝕘,exp_zero → 𝕙,cpow_neg → 𝕚,conj_re → 𝕝,mul_im → 𝕠,inv_re → 𝕡,conj_I → 𝕢,real_smul → 𝕾,re_sum → 𝕿,ofReal_sub → 𝖀,ofReal_exp → 𝖁,norm_natCast → 𝖂,normSq_conj → 𝖃,integral_boundary_rect_eq_zero_of_differentiableOn → 𝖄,exp_two_pi_mul_I → 𝖅,exp_sub → 𝖆,exp_neg → 𝖇,exp_conj → 𝖈,cpow_natCast → 𝖉,continuous_conj → 𝖊,conjCLE_apply → 𝖋,conjCLE → 𝖌,circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable → 𝖍,circleIntegral_eq_zero_of_differentiable_on_off_countable → 𝖎,borelCaratheodory_zero → 𝖏,add_conj → 𝖐,I_re → 𝖑,I_im → 𝖒
open Finset renaming range → 𝒻,Icc → 𝓆,sum_congr → 𝓠,sum_insert → 𝓥,mem_range → 𝓧,mem_Icc → 𝓱,mem_insert → 𝓲,Ioc → 𝔍,sum_nonneg → 𝔞,mul_sum → 𝔭,sum_le_sum → 𝕗,sum_subset → 𝖓,sum_sub_distrib → 𝖔,sum_le_sum_of_subset_of_nonneg → 𝖕,sum_Ioc_consecutive → 𝖖,range_mono → 𝖗,mem_Ioc → 𝖘,lt_inf'_iff → 𝖙,inf'_le → 𝖚,add_sum_Ioc_eq_sum_Icc → 𝖛
open List renaming mem_cons_of_mem → 𝓙,mem_cons_self → 𝓰,map_cons → 𝔉,mem_map → 𝔒,prod_cons → 𝔮,sum_cons → 𝔳,sum_nonneg → 𝕪,mem_cons → 𝕬,prod_ne_zero → Č,prod_eq_zero_iff → č,prod_eq_zero → Ď
open MeasureTheory renaming integral_neg_eq_self → 𝕳,integral_Ici_eq_integral_Ioi → 𝕴,Ioi_ae_eq_Ici → 𝕵
open MeasureTheory.Measure renaming integral_comp_mul_left → 𝓹
open Nat renaming pos_of_ne_zero → 𝒾,cast_nonneg → 𝓘,floor_natCast → 𝓦,cast_pos → 𝓫,lt_floor_add_one → 𝓽,one_le_cast → 𝔔,measurable_floor → 𝔗,eq_zero_or_pos → 𝔟,floor_le → 𝔧,Coprime → 𝕐,cast_ne_zero → 𝕩,primesLE → 𝕱,cast_one → 𝕲,zero_le → 𝕸,floor → 𝕹
open Real renaming log → 𝒜,sqrt → 𝒞,rpow_nonneg → 𝒥,exp → 𝒦,norm_of_nonneg → 𝒩,log_le_log → 𝒱,arctan → 𝒷,log_pos → 𝓍,rpow_add → 𝓎,exp_pos → 𝓗,rpow_neg → 𝓚,log_nonneg → 𝓢,exp_le_exp → 𝓣,log_pow → 𝓩,norm_eq_abs → 𝓪,log_exp → 𝓵,rpow_zero → 𝓶,rpow_le_rpow_of_exponent_le → 𝓸,rpow_def_of_pos → 𝓼,sq_sqrt → 𝔁,log_two_lt_d9 → 𝔂,log_le_sub_one_of_pos → 𝔃,rpow_one → 𝔈,exp_nat_mul → 𝔎,exp_add → 𝔑,log_le_rpow_div → 𝔖,one_rpow → 𝔙,exp_one_lt_d9 → 𝔜,sqrt_le_sqrt → 𝔥,sqrt_nonneg → 𝔩,arctan_neg → 𝔬,sqrt_pos → 𝔱,exp_zero → 𝔲,log_mul → 𝔷,exp_neg → 𝔸,arctan_inv_of_pos → 𝔾,measurable_log → 𝕕,hasDerivAt_log → 𝕖,mul_self_sqrt → 𝕜,rpow_natCast → 𝕞,log_lt_log → 𝕨,log_div → 𝕮,pi_pos → 𝕰,sqrt_eq_rpow → 𝖞,rpow_neg_one → 𝖟,log_two_gt_d9 → Ā,log_sqrt → ā,log_nonpos → Ă,le_sqrt_of_sq_le → ă,fourier_eq' → Ą,fourierInv_eq' → ą,exp_one_gt_d9 → Ć,exp_log → ć,exp_le_one_iff → Ĉ,div_rpow → ĉ,continuousOn_log → Ċ,add_one_le_exp → ċ
open Set renaming uIcc_of_le → 𝒳,uIcc → 𝒶,mem_singleton_iff → 𝓔,uIoc_of_le → 𝓨,right_mem_uIcc → 𝔄,left_mem_uIcc → 𝔊,Iic_union_Ioi → 𝔨,indicator_of_notMem → 𝔹,mem_Ioc → 𝕏,uIoc_subset_uIcc → 𝕒,indicator_of_mem → 𝕓,Iic_disjoint_Ioi → 𝕔,countable_empty → 𝕛,mem_ofPred_eq → 𝕣,EqOn → 𝕫,mem_image → 𝕭,mem_prod → 𝕯,mem_Iic → 𝕶,mem_Icc → 𝕷,uIoc → 𝕻
open ZMod renaming isUnit_iff_coprime → 𝔶


/-! # Abel summation for the Nicolas prime-power increment

The effective psi estimate is reused byte for byte from the merged Lagarias
comparison proof (#22359), itself adapted from @nil-commits' Arithmetica4
under Apache-2.0. The finite summation follows Mathlib's Abel formula and
its Chebyshev prime-power partition. The accepted comparison's partial
summation proof supplies the derivative and baseline identities.
-/

/-
# Logarithmic savings for the Chebyshev theta function

The effective prime number theorem and its analytic dependencies are adapted
from @nil-commits, Arithmetica4 (https://github.com/nil-commits/Arithmetica4),
at commit 023f6441c22a9ca0db1670e351e8ac44f00555ea, under Apache-2.0.
Arithmetica4 builds on Mathlib4 at 0df444a360eaa60ab8c11dca51a86af692955474,
under Apache-2.0. The final comparison uses that exponential decay in
the square root of log x dominates any fixed power of log x.
-/

/- ## From RHDirect/ElementaryEquiv.lean -/
noncomputable section

open Complex DirichletCharacter Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect

theorem LSeries_vonMangoldt_eq_neg_deriv_zeta_div {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using 𝕧                                                               hs

theorem LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs, deriv_LFunction_eq_deriv_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs

def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒻            (⌊x⌋₊ + 1), Λ n

theorem chebyshevPsi_nonneg (x : ℝ) : 0 ≤ chebyshevPsi x :=
  𝔞                 fun _ _ => 𝒢                                    

end RHDirect

end

/- ## From RHDirect/Stage2DirichletAP.lean -/
noncomputable section

open Complex DirichletCharacter Finset RHDirect

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage2DirichletAP

theorem isUnit_zmod_of_coprime {q a : ℕ} (hcop : 𝕐           a q) :
    IsUnit (a : ZMod q) :=
  (𝔶                       a q).mpr hcop

theorem principal_char_apply_nat {q : ℕ} (n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) = if 𝕐           n q then 1 else 0 := by
  by_cases hcop : 𝕐           n q
  · simp [hcop, MulChar.one_apply (isUnit_zmod_of_coprime hcop)]
  · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((𝔶                       n q).mp hu)
    simp [hcop, MulChar.map_nonunit _ hnu]

end RHDirect.Stage2DirichletAP

end

/- ## From RHDirect/Stage3RealAnalyticLandau.lean -/
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage3RealAnalyticLandau

theorem dirSeriesSummable_iff_real {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ n, 0 ≤ a n) (s : ℂ) :
    LSeriesSummable (fun n => (a n : ℂ)) s ↔ Summable (fun n : ℕ => a n * (n : ℝ) ^ (-s.re)) := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine summable_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero, ha0]
  · have hpos : (0 : ℝ) < (n : ℝ) := 𝓫.mpr            (𝒾                  hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, 𝒬                , 𝒩                   (ha n),
      𝒸                                (𝒾                  hn), 𝓚             hpos.le,
      div_eq_mul_inv]

def stepSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ 𝓆          1 ⌊x⌋₊, a n

theorem stepSum_const_on_Ico (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (𝓘               k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, 𝓦                ]

theorem measurable_stepSum (a : ℕ → ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ 𝓆          1 k, a n) ∘ 𝕹         := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) 𝔗                   

private lemma intervalIntegral_stepSum_unit (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ 𝒶        (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (𝒶        (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ 𝕻        (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [𝓨              hle, 𝕏          ] at ht
    rw [stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]

private lemma intervalIntegrable_stepSum_mul_unit (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc : ContinuousOn φ' (𝒶        (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [𝓨              hle, 𝕏          ] at ht
  exact (congrArg (· * φ' t) (stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm

theorem abel_summation_general (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ 𝓆          1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := 𝔧            (zero_le_one.trans hx)
  
  have hint_nat : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x →
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n ∈ 𝓆          1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have hsub_u : 𝒶        (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [𝒳              (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := 𝔔.mpr               hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have hint_step := intervalIntegrable_stepSum_mul_unit a m (hc.mono hsub_u)
      have hval_step := intervalIntegral_stepSum_unit a m (fun t ht => hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_step]
      have hIcc : 𝓆          1 (m + 1) = insert (m + 1) (𝓆          1 m) := by
        ext k; simp only [𝓱             , 𝓲                ]; omega
      have hnot : m + 1 ∉ 𝓆          1 m := by simp
      have hstep_succ : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [𝓦                , 𝓦                , hIcc, 𝓥                 hnot]
        ring
      rw [hIcc, 𝓥                 hnot, heq_m, hstep_succ]
      ring
  obtain ⟨hint_N, heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le
  
  have hsub_tail : 𝒶        (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [𝒳              hfl_le]
    intro t ht
    exact ⟨le_trans (𝔔.mpr               hN1) ht.1, ht.2⟩
  have htail_ae : ∀ᵐ t ∂volume, t ∈ 𝕻        (⌊x⌋₊ : ℝ) x →
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [𝓨              hfl_le, 𝕏          ] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact 𝓽                    x)
    rw [stepSum_const_on_Ico a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae htail_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [𝓦                ]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail, hval_tail, heq_N,
    hstep_x]
  ring

theorem abel_summation_dirichlet (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ 𝓆          1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((𝒜        u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [𝒪                           huC, 𝓉                  hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((𝒜        u : ℂ) * (-s)))
        (cexp ((𝒜        t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t := by
      exact (((𝕖                   ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp : cexp ((𝒜        t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [𝒪                           htC, 𝓉                  ht0.le]
    rw [hcp, 𝔢                _ _ htC, 𝔇               ]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((𝒜        t : ℂ) * (-s - 1))) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine 𝒽.comp_continuousOn                         ?_
      exact Ċ.mono                     fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [𝒪                           htC, ← 𝓉                  ht0.le]
  have hab := abel_summation_general a hx hd hc
  have hcast : ∀ n ∈ 𝓆          1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [𝓠                rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint]
  ring

theorem integrableOn_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      𝓁.pow_const                         (-s - 1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, 𝒴                                   ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (𝒥                ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← 𝓎             ht0]; congr 2; ring

theorem hasDerivAt_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(𝒜        t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((𝓃                      (z - s)).trans hz.le)).1
    rw [𝓊             ] at h1
    linarith
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (𝓁.pow_const                         (-z - 1))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(𝒜        t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((𝓁.comp                         𝕕                  ).neg).mul
      (𝓁.pow_const                         (-s - 1)))).aestronglyMeasurable
  have hint := integrableOn_mellin_of_rpow_bound hE hbd hs
  have hdom_int : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(𝒜        t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have hlog : 𝒜        t ≤ e⁻¹ * t ^ e := by
      have := 𝔖                    ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, 𝒬                ,
      𝒩                   (𝓢               ht1.le),
      𝒴                                   ht0]
    have hre_z : (-z - 1).re = -z.re - 1 := by simp
    rw [hre_z]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      𝓸                                ht1.le (by linarith)
    have hcomb : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← 𝓎             ht0, ← 𝓎             ht0]
      congr 1; linarith
    calc ‖E t‖ * (𝒜        t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (𝓢               ht1.le) (𝒥                ht0.le _))
            (mul_nonneg hC (𝒥                ht0.le _))
          exact mul_le_mul hlog hz_pow (𝒥                ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((𝒜        t : ℂ) * (-w - 1)) := by
      funext w
      rw [𝒪                           htC, 𝓉                  ht0.le]
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => (𝒜        t : ℂ) * (-w - 1)) (-(𝒜        t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (𝒜        t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [𝒪                           htC, 𝓉                  ht0.le]
    ring

theorem analyticOnNhd_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1 + s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have hopen : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const 𝒹                    
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  have hd := hasDerivAt_mellin_of_rpow_bound hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt

theorem LSeries_eq_mul_mellin_stepSum {a : ℕ → ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by
  
  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ 𝓆          1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ 𝒻            (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset : 𝒻            (N + 1) = insert 0 (𝓆          1 N) := by
      ext n; simp only [𝓧               , 𝓲                , 𝓱             ]; omega
    rw [hset, 𝓥                 (by simp : (0 : ℕ) ∉ 𝓆          1 N), LSeries.term_zero, zero_add]
    refine 𝓠                rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (𝓱.mp              hn).1
    rw [LSeries.term_of_ne_zero hn0, 𝕚               , div_eq_mul_inv]
  
  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := 𝔔.mpr               hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, 𝒸                                hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (𝒥                hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← 𝓎             hN0]; congr 2; ring
  
  have hint := integrableOn_mellin_of_rpow_bound (measurable_stepSum a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ 𝓆          1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := abel_summation_dirichlet a (𝔔.mpr               hN) s
    simpa [𝓦                ] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS

theorem LSeries_sub_pole_eq_mellin_error {a : ℕ → ℂ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t) {s : ℂ} (hs : 1 < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s - 1 / (s - 1) =
      1 + s * ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg 𝒯          h; simp at this; linarith
  have ha_pow : (-s).re < -1 := by simp; linarith
  have hlin_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_cpow_of_lt ha_pow zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [𝔢                _ _ htC, 𝔇               ]; field_simp
  have hlin_val : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := fun t ht => by
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [𝔢                _ _ htC, 𝔇               ]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_of_lt ha_pow zero_lt_one, 𝔀                 , 𝔡               ]
    have h1s : -s + 1 = -(s - 1) := by ring
    rw [h1s]; field_simp
  have hstep_int : IntegrableOn (fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_mellin_of_rpow_bound (measurable_stepSum a)
      (fun t ht => by simpa [𝔈            ] using hbd t ht) hs
  have hL := LSeries_eq_mul_mellin_stepSum
    (fun t ht => by simpa [𝔈            ] using hbd t ht) hs hsum
  have hsub_eq : ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    have hpt : (fun t : ℝ => (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1)) =
        fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1) - (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      funext t; ring
    rw [hpt, integral_sub hstep_int hlin_int, hlin_val]
  rw [hL, hsub_eq]
  field_simp
  ring

theorem chebyshevPsi_eq_mathlib_psi (x : ℝ) :
    chebyshevPsi x = Chebyshev.psi x := by
  unfold chebyshevPsi Chebyshev.psi
  have hset : 𝒻            (⌊x⌋₊ + 1) = insert 0 (𝔍          0 ⌊x⌋₊) := by
    ext n; simp only [𝓧               , 𝓲                , 𝖘             ]; omega
  rw [hset, 𝓥                 (by simp : (0 : ℕ) ∉ 𝔍          0 ⌊x⌋₊)]
  simp

theorem chebyshevPsi_le_six_mul {t : ℝ} (ht : 1 ≤ t) :
    chebyshevPsi t ≤ 6 * t := by
  rw [chebyshevPsi_eq_mathlib_psi]
  have h := Chebyshev.psi_le ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hl4 : 𝒜        4 ≤ 1.4 := by
    have h4 : 𝒜        4 = 2 * 𝒜        2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓩           ]; norm_num
    linarith [𝔂                 ]
  have hlog : 𝒜        t ≤ 2 * 𝒞         t := by
    have h1 := 𝔖                    ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← 𝖞                ] at h1
    linarith
  have hsq : 𝒞         t * 𝒞         t = t := 𝕜                  ht0.le
  have h2 : 2 * 𝒞         t * 𝒜        t ≤ 4 * t := by
    calc 2 * 𝒞         t * 𝒜        t
        ≤ 2 * 𝒞         t * (2 * 𝒞         t) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * (𝒞         t * 𝒞         t) := by ring
      _ = 4 * t := by rw [hsq]
  nlinarith

end RHDirect.Stage3RealAnalyticLandau

end

/- ## From RHDirect/Stage3ZeroFreeRegion.lean -/
noncomputable section

open Complex DirichletCharacter Finset RHDirect

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage3ZeroFreeRegion

def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

def negLogDerivL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

theorem three_four_one_complex_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : 𝓜              z = ‖z‖ ^ 2 := 𝓈                         z
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [𝓻                   ] at h1
    linarith
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, 𝓐             ]
    ring
  rw [hsq]
  nlinarith [sq_nonneg (1 + z.re)]

theorem negLogDerivZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    negLogDerivZeta s = LSeries (fun n => (Λ n : ℂ)) s :=
  (RHDirect.LSeries_vonMangoldt_eq_neg_deriv_zeta_div hs).symm

theorem negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivL χ s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
  (RHDirect.LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div χ hs).symm

private lemma LSeries_term_add_I_mul (f : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => f m * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hnC : (n : ℂ) ≠ 0 := 𝕩.mpr                hn
    rw [𝔣                _ _ hnC, 𝕚               ]
    ring

theorem three_four_one_negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
      4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
      negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ)) =
    LSeries (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs0,
      negLogDerivL_eq_LSeries χ hs1,
      negLogDerivL_eq_LSeries (χ ^ 2) hs2]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  have hsum2 : LSeriesSummable (fun n => (χ ^ 2) n * (Λ n : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n :=
    fun n => LSeries_term_add_I_mul _ σ t n
  have hterm2 : ∀ n, LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsum1' : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum1.congr hterm1
  have hsum2' : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum2.congr hterm2
  unfold LSeries
  rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1'.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1'.mul_left 4)).tsum_add hsum2']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring

private lemma real_tsum_nonneg_of_complex {f : ℕ → ℂ} (hf : Summable f)
    (hre : ∀ n, 0 ≤ (f n).re) : 0 ≤ (∑' n, f n).re := by
  have hsum_re : Summable (fun n => (f n).re) := 𝓺.summable             hf
  have heq : (∑' n, f n).re = ∑' n, (f n).re := by
    simpa [𝓋                  ] using 𝓺.map_tsum             hf
  rw [heq]
  exact tsum_nonneg hre

private lemma norm_cpow_neg_I_mul_nat {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [𝒸                                hn]
  have hre : (-(I * (t : ℂ))).re = 0 := by simp
  rw [hre, 𝓶             ]

theorem three_four_one_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hre_comb :
      3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
          4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
          negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
    simp
  rw [hre_comb, three_four_one_negLogDerivL_eq_LSeries χ hσ t]
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr (fun n => LSeries_term_add_I_mul _ σ t n)
  have hsum2 : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) := by
    refine ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).congr fun n => ?_
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsumm : Summable (LSeries.term (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ)) := by
    refine (((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  refine real_tsum_nonneg_of_complex hsumm fun n => ?_
  rcases 𝔟                  n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← 𝓌                     , 𝒿                   hnR.le]
    rw [hcpow, div_eq_mul_inv, ← 𝕄                 ]
    have hcoeff :
        ((Λ n : ℂ) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
          ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)).re =
        (Λ n * ((n : ℝ) ^ σ)⁻¹) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      have hreorder :
          (Λ n : ℂ) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
            ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) =
          (((Λ n * ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [hreorder, 𝓷                    ]
    rw [hcoeff]
    refine mul_nonneg (mul_nonneg 𝒢                                    
      (inv_nonneg.mpr (𝒥                hnR.le σ))) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · set z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_sq : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        have hpow2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
          rw [sq, ← 𝔣                _ _ (𝕩.mpr                hn.ne')]
          congr 1; ring
        rw [sq, MulChar.mul_apply, hpow2]
        dsimp only [z]
        ring
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hu
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [norm_mul, norm_cpow_neg_I_mul_nat hn t, mul_one]
        exact χ.norm_le_one _
      have hre_z :
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re =
          3 + 4 * z.re + (z ^ 2).re := by
        rw [h1, hz_sq]
        have h4 : 4 * χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ))) = 4 * z := by
          dsimp only [z]; ring
        rw [h4]
        simp
      rw [hre_z]
      exact three_four_one_complex_nonneg hz_norm
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp

theorem negLogDerivL_one_re_le_negLogDerivZeta_re {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re ≤ (negLogDerivZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs, negLogDerivZeta_eq_LSeries hs]
  have hsum1 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs
  have hsumZ : LSeriesSummable (fun n => (Λ n : ℂ)) (σ : ℂ) :=
    𝒵                                              hs
  have hdiff : 0 ≤ (LSeries (fun n => (Λ n : ℂ)) (σ : ℂ) -
      LSeries (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ)).re := by
    unfold LSeries
    rw [← Summable.tsum_sub hsumZ hsum1]
    refine real_tsum_nonneg_of_complex (Summable.sub hsumZ hsum1) fun n => ?_
    rcases 𝔟                  n with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn.ne', ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← 𝓌                     , 𝒿                   hnR.le]
      rw [hcpow]
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu, one_mul, sub_self, 𝔏              ]
      · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, sub_zero, ← 𝓭                 ,
          𝓀                ]
        exact div_nonneg 𝒢                                     (𝒥                hnR.le σ)
  simpa [𝓊             ] using hdiff

theorem three_four_one_zeta_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h1 := three_four_one_negLogDerivL_re_nonneg χ hσ t
  have h2 := negLogDerivL_one_re_le_negLogDerivZeta_re (q := q) hσ
  linarith

theorem three_four_one_zeta_re_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivZeta ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := three_four_one_zeta_negLogDerivL_re_nonneg (1 : DirichletCharacter ℂ 1) hσ t
  have hL : ∀ s : ℂ, negLogDerivL (1 : DirichletCharacter ℂ 1) s = negLogDerivZeta s := fun s => by
    unfold negLogDerivL negLogDerivZeta
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [one_pow, hL, hL] at h
  exact h

end RHDirect.Stage3ZeroFreeRegion

end

/- ## From RHDirect/Stage4ExplicitFormula.lean -/
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage4ExplicitFormula

theorem integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = Real.pi / c := by
  have h1 : (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) =
      fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ := by
    funext t
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc.ne', hc2]
  rw [h1, integral_const_mul,
    𝓹                                            (fun x : ℝ => (1 + x ^ 2)⁻¹) c⁻¹,
    integral_univ_inv_one_add_sq]
  simp only [inv_inv, smul_eq_mul, abs_of_pos hc]
  field_simp [hc.ne']

theorem integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun t : ℝ => (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    h1.comp_mul_left' (inv_ne_zero hc.ne')
  refine (h2.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hc2]

def cesaro1Integrand (y c t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
    (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))

def perronKernel1Full (y c : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, cesaro1Integrand y c t

private lemma norm_sq_vertical_eq (c t : ℝ) :
    ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [← 𝓈                        , 𝓻                   ]
  simp [sq]

private lemma norm_cesaro1Integrand_le_inv_sq_add_sq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (t : ℝ) :
    ‖cesaro1Integrand y c t‖ ≤ y ^ c * (c ^ 2 + t ^ 2)⁻¹ := by
  unfold cesaro1Integrand
  rw [norm_div, norm_mul, 𝒴                                   hy]
  have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
  rw [hre]
  have hle : ‖(c : ℂ) + I * (t : ℂ)‖ ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    have hsq : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 := by
      have h1 : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := norm_sq_vertical_eq c t
      have h2 : ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        have : (c : ℂ) + 1 + I * (t : ℂ) = ((c + 1 : ℝ) : ℂ) + I * (t : ℂ) := by push_cast; ring
        rw [this, norm_sq_vertical_eq]
      nlinarith
    nlinarith [norm_nonneg ((c : ℂ) + I * (t : ℂ)), norm_nonneg ((c : ℂ) + 1 + I * (t : ℂ))]
  have hden_pos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hprod : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    calc c ^ 2 + t ^ 2 = ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + I * (t : ℂ)‖ := by
          rw [← sq, norm_sq_vertical_eq]
      _ ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (𝒥                hy.le c) hden_pos hprod

theorem continuous_cesaro1Integrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous (cesaro1Integrand y c) := by
  unfold cesaro1Integrand
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) := by
    have hEq : (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) =
        fun t : ℝ => cexp (𝔤           (y : ℂ) * ((c : ℂ) + I * (t : ℂ))) :=
      funext fun t => 𝒪                           hyC _
    rw [hEq]; fun_prop
  refine hpow.div (by fun_prop) fun t => mul_ne_zero ?_ ?_
  · intro h
    have := congrArg 𝒯          h
    simp at this; linarith
  · intro h
    have := congrArg 𝒯          h
    simp at this; linarith

theorem integrable_cesaro1Integrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (cesaro1Integrand y c) :=
  ((integrable_inv_sq_add_sq hc).const_mul (y ^ c)).mono'
    (continuous_cesaro1Integrand hy hc).aestronglyMeasurable
    (Eventually.of_forall (norm_cesaro1Integrand_le_inv_sq_add_sq hy hc))

set_option maxHeartbeats 2000000 in
theorem perronKernel1Full_eq_max {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    perronKernel1Full y c = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
  
  let h : ℝ → ℂ := fun u =>
    ((𝒦        (-c * max u 0) - 𝒦        (-(c + 1) * max u 0) : ℝ) : ℂ)
  have hh_cont : Continuous h := by
    dsimp only [h]; fun_prop
  have hh_le_zero : ∀ u ≤ (0 : ℝ), h u = 0 := by
    intro u hu
    simp [h, max_eq_right hu]
  have hh_pos : ∀ u : ℝ, 0 < u →
      h u = cexp (-(c : ℂ) * (u : ℂ)) - cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ)) := by
    intro u hu
    simp only [h, max_eq_left hu.le, 𝖀                 , 𝖁                 ]
    push_cast
    rfl
  have hh_int : Integrable h := by
    rw [← integrableOn_univ, ← 𝔨                 (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
        (fun u hu => (hh_le_zero u hu).symm) measurableSet_Iic
    · have hi1 : IntegrableOn (fun u : ℝ => cexp (-(c : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp [hc]) 0
      have hi2 : IntegrableOn (fun u : ℝ => cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
      exact (hi1.sub hi2).congr_fun (fun u hu => (hh_pos u hu).symm) measurableSet_Ioi
  
  have hf_eq : ∀ ξ : ℝ, FourierTransform.fourier h ξ =
      1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
           ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := by
    intro ξ
    rw [Ą               ]
    have hsplit : ∫ u : ℝ, cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u =
        (∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) +
        (∫ u in Ioi (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
      have hint_all : Integrable (fun u : ℝ =>
          cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
        refine hh_int.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
        · exact ((by fun_prop : Continuous fun u : ℝ =>
            cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I)).smul hh_cont).aestronglyMeasurable
        · rw [smul_eq_mul, norm_mul, 𝔦                            , one_mul]
      rw [← setIntegral_union (𝕔                    le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, 𝔨                , setIntegral_univ]
    rw [hsplit]
    have hleft : ∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      rw [hh_le_zero u hu, smul_zero]
    rw [hleft, zero_add]
    set a₁ : ℂ := -((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    set a₂ : ℂ := -((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    have ha₁ : a₁.re < 0 := by simp [a₁, hc]
    have ha₂ : a₂.re < 0 := by simp [a₂]; linarith
    have hcongr : 𝕫       
        (fun u : ℝ => cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u)
        (fun u : ℝ => cexp (a₁ * (u : ℂ)) - cexp (a₂ * (u : ℂ))) (Ioi 0) := by
      intro u hu
      dsimp only
      rw [smul_eq_mul, hh_pos u hu, mul_sub, ← 𝔐              , ← 𝔐              ]
      have hinner : inner ℝ u ξ = u * ξ := by simp [mul_comm]
      rw [hinner]
      congr 1
      · congr 1; dsimp only [a₁]; push_cast; ring
      · congr 1; dsimp only [a₂]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (integrableOn_exp_mul_complex_Ioi ha₁ 0) (integrableOn_exp_mul_complex_Ioi ha₂ 0),
      integral_exp_mul_complex_Ioi ha₁ 0, integral_exp_mul_complex_Ioi ha₂ 0]
    simp only [𝕀                  , mul_zero, 𝕙               ]
    have hne₁ : (c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg 𝒯          h0; simp at this; linarith
    have hne₂ : (c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg 𝒯          h0; simp at this; linarith
    dsimp only [a₁, a₂]
    field_simp [hne₁, hne₂]
    ring
  
  have hfh_int : Integrable (FourierTransform.fourier h) := by
    have hfun : FourierTransform.fourier h = fun ξ : ℝ =>
        1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
             ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := funext hf_eq
    rw [hfun]
    have hdom : Integrable (fun ξ : ℝ => (c ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
      (integrable_inv_sq_add_sq hc).comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have hcont : Continuous (fun ξ : ℝ =>
          1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
               ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)))) := by
        refine continuous_const.div (by fun_prop) fun ξ => mul_ne_zero ?_ ?_
        · intro h0; have := congrArg 𝒯          h0; simp at this; linarith
        · intro h0; have := congrArg 𝒯          h0; simp at this; linarith
      exact hcont.aestronglyMeasurable
    · have h0 := norm_cesaro1Integrand_le_inv_sq_add_sq one_pos hc (2 * Real.pi * ξ)
      simpa [cesaro1Integrand, 𝔡               ] using h0
  
  have hinv := hh_int.fourierInv_fourier_eq hfh_int (hh_cont.continuousAt (x := 𝒜        y))
  rw [ą                  ] at hinv
  have hsub : ∫ ξ : ℝ, cexp (((2 * Real.pi * inner ℝ ξ (𝒜        y) : ℝ) : ℂ) * I) •
      FourierTransform.fourier h ξ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, cexp (I * (t : ℂ) * (𝒜        y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    have hrew : (fun ξ : ℝ =>
        cexp (((2 * Real.pi * inner ℝ ξ (𝒜        y) : ℝ) : ℂ) * I) •
          FourierTransform.fourier h ξ) =
        fun ξ : ℝ => (fun t : ℝ => cexp (I * (t : ℂ) * (𝒜        y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi * ξ) := by
      funext ξ
      rw [hf_eq ξ, smul_eq_mul, mul_one_div]
      have hinner : inner ℝ ξ (𝒜        y) = 𝒜        y * ξ := rfl
      rw [hinner]
      congr 2
      push_cast; ring
    rw [hrew]
    have hcomp := 𝓹                                           
      (fun t : ℝ => cexp (I * (t : ℂ) * (𝒜        y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi)
    rw [hcomp]
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos (inv_pos.mpr h2pi), 𝕾                , 𝕄                 ]
  rw [hsub] at hinv
  
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hmul := congrArg ((y : ℂ) ^ (c : ℂ) * ·) hinv
  have hLHS : (y : ℂ) ^ (c : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, cexp (I * (t : ℂ) * (𝒜        y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) =
      perronKernel1Full y c := by
    unfold perronKernel1Full
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    unfold cesaro1Integrand
    rw [mul_div_assoc', 𝒪                           hyC, 𝒪                           hyC,
      ← 𝓉                  hy.le, ← 𝔐              ]
    congr 2; ring
  have hRHS : (y : ℂ) ^ (c : ℂ) * h (𝒜        y) = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
    rw [← 𝒿                   hy.le]
    by_cases hy1 : 1 ≤ y
    · have hlog_nn : 0 ≤ 𝒜        y := 𝓢               hy1
      have hmax : max (1 - 1 / y) 0 = 1 - 1 / y := by
        rw [max_eq_left]
        have : 1 / y ≤ 1 := (div_le_one hy).mpr hy1
        linarith
      rw [hmax]
      dsimp only [h]
      rw [max_eq_left hlog_nn, ← 𝓑                 ]
      congr 1
      have h1 : y ^ c * 𝒦        (-c * 𝒜        y) = 1 := by
        rw [𝓼                    hy, ← 𝔑           ]
        have : 𝒜        y * c + -c * 𝒜        y = 0 := by ring
        rw [this, 𝔲            ]
      have h2 : y ^ c * 𝒦        (-(c + 1) * 𝒜        y) = 1 / y := by
        rw [𝓼                    hy, ← 𝔑           ]
        have : 𝒜        y * c + -(c + 1) * 𝒜        y = -𝒜        y := by ring
        rw [this, 𝔸           , ć            hy, one_div]
      rw [mul_sub, h1, h2]
    · push Not at hy1
      have hlog_np : 𝒜        y ≤ 0 := Ă               hy.le hy1.le
      have hmax : max (1 - 1 / y) 0 = 0 := by
        rw [max_eq_right]
        have : 1 ≤ 1 / y := (one_le_div hy).mpr hy1.le
        linarith
      rw [hmax, hh_le_zero (𝒜        y) hlog_np, mul_zero, 𝕀                  ]
  rw [hLHS, hRHS] at hmul
  exact hmul

private lemma integral_diff_Icc_tail {f : ℝ → ℂ} (hf : Integrable f) {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, f t) - (∫ t : ℝ, f t) =
      -((∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t)) := by
  have h1 : (∫ t in Iic (-T), f t) + (∫ t in Ioc (-T) T, f t) = ∫ t in Iic T, f t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioc_eq_Iic (by linarith)]
  have h2 : (∫ t in Iic T, f t) + (∫ t in Ioi T, f t) = ∫ t : ℝ, f t := by
    rw [← setIntegral_union (𝕔                    le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, 𝔨                , setIntegral_univ]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  linear_combination h1 + h2

private lemma integral_Ioi_inv_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, (t ^ 2)⁻¹ = 1 / T := by
  have hcongr : 𝕫        (fun t : ℝ => (t ^ 2)⁻¹) (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi T) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := hT.trans ht
    rw [𝓚             ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝕞                ]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
  have hpow : T ^ (-2 + 1 : ℝ) = T⁻¹ := by
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, 𝖟                ]
  rw [hpow]
  field_simp [hT.ne']
  ring

private lemma integral_Iic_neg_eq_Ioi (g : ℝ → ℝ) (T : ℝ) :
    ∫ t in Iic (-T), g (-t) = ∫ t in Ioi T, g t := by
  rw [← integral_indicator measurableSet_Iic, ← 𝕳                                  _ volume,
    ← 𝕴                                         , ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : T ≤ t
  · have h1 : -t ∈ Iic (-T) := by simp [ht]
    have h2 : t ∈ Ici T := ht
    simp [𝕓                    h1, 𝕓                    h2]
  · have h1 : -t ∉ Iic (-T) := by simp [ht]
    have h2 : t ∉ Ici T := ht
    simp [𝔹                       h1, 𝔹                       h2]

private lemma chebyshevPsi_nonneg (x : ℝ) : 0 ≤ RHDirect.chebyshevPsi x :=
  𝔞                 fun _ _ => 𝒢                                    

theorem chebyshevPsi_le_six_mul {x : ℝ} (hx : 1 ≤ x) :
    RHDirect.chebyshevPsi x ≤ 6 * x := by
  have hx0 : 0 < x := by linarith
  have hpsi : RHDirect.chebyshevPsi x = Chebyshev.psi x := by
    unfold RHDirect.chebyshevPsi Chebyshev.psi
    rw [Nat.range_succ_eq_Icc_zero, ← 𝖛                             (𝕸           _)]
    simp
  rw [hpsi]
  have h1 := Chebyshev.psi_le hx
  have hlog4 : 𝒜        4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, 𝓩           ]; push_cast
    linarith [𝔂                 ]
  have hsqrt_pos : 0 < 𝒞         x := 𝔱.mpr             hx0
  have hlogx : 𝒜        x ≤ 2 * 𝒞         x := by
    have h2 : 𝒜        x = 2 * 𝒜        (𝒞         x) := by
      rw [ā             hx0.le]; ring
    have h3 : 𝒜        (𝒞         x) ≤ 𝒞         x - 1 :=
      𝔃                          hsqrt_pos
    linarith
  have hsq : 𝒞         x * 𝒞         x = x := 𝕜                  hx0.le
  nlinarith

set_option maxHeartbeats 2000000 in
theorem tsum_vonMangoldt_mul_rpow_le {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c) ≤ 6 * c / (c - 1) := by
  have hc0 : 0 < c := by linarith
  have hsumm : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => 𝒢                                    ) (c : ℂ)).mp
      (𝒵                                              (by simpa using hc))
    simpa using h
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp [div_nonneg (by positivity : 0 ≤ 6 * c) (by linarith : 0 ≤ c - 1)]
  · push Not at hN
    set M : ℕ := N - 1
    have hM1 : 1 ≤ M := by omega
    have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hrange : ∑ n ∈ 𝒻            N, Λ n * (n : ℝ) ^ (-c) =
        ∑ n ∈ 𝓆          1 M, Λ n * (n : ℝ) ^ (-c) := by
      have hsub : 𝒻            N = insert 0 (𝓆          1 M) := by
        ext k; simp only [𝓧               , 𝓲                , 𝓱             ]; omega
      rw [hsub, 𝓥                 (by simp)]
      simp
    rw [hrange]
    have hab := Stage3RealAnalyticLandau.abel_summation_dirichlet (fun n => (Λ n : ℂ)) hMR (c : ℂ)
    have hre := congrArg 𝒯          hab
    have hLHS : (∑ n ∈ 𝓆          1 ⌊(M : ℝ)⌋₊, (Λ n : ℂ) * (n : ℂ) ^ (-(c : ℂ))).re =
        ∑ n ∈ 𝓆          1 M, Λ n * (n : ℝ) ^ (-c) := by
      rw [𝓦                , 𝕿             ]
      refine 𝓠                rfl fun n hn => ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := 𝓫.mpr            (𝓱.mp              hn).1
      have hpow : (n : ℂ) ^ (-(c : ℂ)) = (((n : ℝ) ^ (-c) : ℝ) : ℂ) := by
        rw [← 𝓌                     , 𝒿                   hn0.le]; simp
      rw [hpow, ← 𝓑                 , 𝓀                ]
    have hstep : ∀ t : ℝ, Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t =
        (RHDirect.chebyshevPsi t : ℂ) := fun t => by
      unfold Stage3RealAnalyticLandau.stepSum RHDirect.chebyshevPsi
      rw [𝕃                 ]
      have hsub : 𝒻            (⌊t⌋₊ + 1) = insert 0 (𝓆          1 ⌊t⌋₊) := by
        ext k; simp only [𝓧               , 𝓲                , 𝓱             ]; omega
      rw [hsub, 𝓥                 (by simp)]; simp
    have hMpow : ((M : ℝ) : ℂ) ^ (-(c : ℂ)) = (((M : ℝ) ^ (-c) : ℝ) : ℂ) := by
      rw [𝒿                   (by linarith)]; simp
    have hint_re : (∫ t in (1 : ℝ)..(M : ℝ),
        Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t * (t : ℂ) ^ (-(c : ℂ) - 1)).re =
        ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) := by
      have hcongr : 𝕫       
          (fun t : ℝ => Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t * (t : ℂ) ^ (-(c : ℂ) - 1))
          (fun t : ℝ => ((RHDirect.chebyshevPsi t * t ^ (-c - 1) : ℝ) : ℂ)) (𝒶        1 M) := by
        intro t ht
        dsimp only
        rw [𝒳              hMR] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [hstep t, 𝓑                 ]
        congr 1
        rw [𝒿                   ht0.le]; simp
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal, 𝓀                ]
    rw [hLHS, hstep M, hMpow, 𝔓             , ← 𝓑                 , 𝓀                ,
      𝓷                    , hint_re] at hre
    rw [hre]
    
    have hpsiM : RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c) ≤ 6 * (M : ℝ) ^ (1 - c) := by
      have h1 : RHDirect.chebyshevPsi M ≤ 6 * (M : ℝ) := chebyshevPsi_le_six_mul hMR
      have hpow : (M : ℝ) * (M : ℝ) ^ (-c) = (M : ℝ) ^ (1 - c) := by
        calc (M : ℝ) * (M : ℝ) ^ (-c) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-c) := by rw [𝔈            ]
          _ = (M : ℝ) ^ (1 + -c) := (𝓎             (by linarith) _ _).symm
          _ = (M : ℝ) ^ (1 - c) := by rw [sub_eq_add_neg]
      calc RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c)
          ≤ (6 * (M : ℝ)) * (M : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right h1 (𝒥                (by linarith) _)
        _ = 6 * ((M : ℝ) * (M : ℝ) ^ (-c)) := by ring
        _ = 6 * (M : ℝ) ^ (1 - c) := by rw [hpow]
    have hint_le : ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) ≤
        ∫ t in (1 : ℝ)..(M : ℝ), 6 * t ^ (-c) := by
      have hint1 : IntervalIntegrable (fun t : ℝ => RHDirect.chebyshevPsi t * t ^ (-c - 1))
          volume (1 : ℝ) M := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hMR).mpr ?_
        refine Integrable.mono'
          (integrableOn_const (C := 6 * (M : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · have hm : Measurable RHDirect.chebyshevPsi := by
            have h : RHDirect.chebyshevPsi =
                (fun k : ℕ => ∑ n ∈ 𝒻            (k + 1), Λ n) ∘ 𝕹         := rfl
            rw [h]; exact Measurable.comp (measurable_of_countable _) 𝔗                   
          exact (hm.mul (measurable_id.pow_const _)).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
          have ht1 : 1 ≤ t := ht.1.le
          have ht0 : 0 < t := by linarith
          have hpow_le : t ^ (-c - 1) ≤ 1 := by
            calc t ^ (-c - 1) ≤ t ^ (0 : ℝ) := 𝓸                                ht1 (by linarith)
              _ = 1 := 𝓶              t
          rw [𝒩                   (mul_nonneg (chebyshevPsi_nonneg t)
            (𝒥                ht0.le _))]
          calc RHDirect.chebyshevPsi t * t ^ (-c - 1)
              ≤ RHDirect.chebyshevPsi t * 1 :=
                mul_le_mul_of_nonneg_left hpow_le (chebyshevPsi_nonneg t)
            _ = RHDirect.chebyshevPsi t := mul_one _
            _ ≤ 6 * t := chebyshevPsi_le_six_mul ht1
            _ ≤ 6 * (M : ℝ) := by linarith [ht.2]
      have hint2 : IntervalIntegrable (fun t : ℝ => 6 * t ^ (-c)) volume (1 : ℝ) M := by
        have hc_cont : ContinuousOn (fun t : ℝ => 6 * t ^ (-c)) (𝒶        1 M) := by
          rw [𝒳              hMR]
          exact continuousOn_const.mul
            (continuousOn_id.rpow_const fun t ht => Or.inl (by simp; linarith [ht.1]))
        exact hc_cont.intervalIntegrable
      refine intervalIntegral.integral_mono_on hMR hint1 hint2 fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have hpow : t * t ^ (-c - 1) = t ^ (-c) := by
        calc t * t ^ (-c - 1) = t ^ (1 : ℝ) * t ^ (-c - 1) := by rw [𝔈            ]
          _ = t ^ (1 + (-c - 1)) := (𝓎             ht0 _ _).symm
          _ = t ^ (-c) := by congr 1; ring
      calc RHDirect.chebyshevPsi t * t ^ (-c - 1)
          ≤ (6 * t) * t ^ (-c - 1) :=
            mul_le_mul_of_nonneg_right (chebyshevPsi_le_six_mul ht.1) (𝒥                ht0.le _)
        _ = 6 * (t * t ^ (-c - 1)) := by ring
        _ = 6 * t ^ (-c) := by rw [hpow]
    have hint_eval : ∫ t in (1 : ℝ)..(M : ℝ), 6 * t ^ (-c) =
        6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, fun h => by
          rw [𝒳              hMR] at h; linarith [h.1]⟩)]
      rw [𝔙            ]
      have heq : -c + 1 = 1 - c := by ring
      rw [heq]
      field_simp [show c - 1 ≠ 0 by linarith, show 1 - c ≠ 0 by linarith]
      ring
    have hstep1 : RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c) +
        c * ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) ≤
        6 * (M : ℝ) ^ (1 - c) + c * (6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1)) := by
      linarith [mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) hc0.le]
    have hstep2 : 6 * (M : ℝ) ^ (1 - c) + c * (6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1)) =
        6 * c / (c - 1) - 6 * (M : ℝ) ^ (1 - c) / (c - 1) := by
      field_simp [show c - 1 ≠ 0 by linarith]
      ring
    have hnn : 0 ≤ 6 * (M : ℝ) ^ (1 - c) / (c - 1) :=
      div_nonneg (mul_nonneg (by norm_num) (𝒥                (by linarith) _)) (by linarith)
    linarith

def psi1Char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ 𝒻            (⌊x⌋₊ + 1), (Λ n : ℂ) * χ n * ((max (x - (n : ℝ)) 0 : ℝ) : ℂ)

def truncatedPerronPsi1 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x c T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T,
      Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
        (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))

private lemma psi1Char_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)))
      (psi1Char χ x) := by
  have hEq : ∑ n ∈ 𝒻            (⌊x⌋₊ + 1),
      (if n = 0 then (0 : ℂ)
       else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ))) = psi1Char χ x := by
    unfold psi1Char
    refine 𝓠                rfl fun n _ => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [if_neg hn0, ← 𝓑                 ]
      congr 2
      rw [mul_max_of_nonneg _ _ hx.le, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne', mul_zero]
  rw [← hEq]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have hn' : ⌊x⌋₊ + 1 ≤ n := by simpa using hn
  have hn0 : n ≠ 0 := by omega
  rw [if_neg hn0]
  have hlt : x < (n : ℝ) := by
    have h1 := 𝓽                    x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2; linarith
  have hmax : max (1 - (n : ℝ) / x) 0 = 0 :=
    max_eq_right (by rw [sub_nonpos, one_le_div hx]; exact hlt.le)
  rw [hmax]; simp

private lemma norm_negLogDerivL_le_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))‖ ≤
      ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c) := by
  have hs : 1 < ((c : ℂ) + I * (t : ℂ)).re := by simp [hc]
  rw [Stage3ZeroFreeRegion.negLogDerivL_eq_LSeries χ hs]
  have hsumL : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  have hsumR : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => 𝒢                                    ) (c : ℂ)).mp
      (𝒵                                              (by simpa using hc))
    simpa using h
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsumL.norm).trans (hsumL.norm.tsum_le_tsum (fun n => ?_) hsumR)
  rcases 𝔟                  n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte, norm_div, norm_mul, 𝒬                ,
      𝒩                   𝒢                                    ,
      𝒸                                hn]
    have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hre, 𝓚             hnR.le, div_eq_mul_inv]
    calc ‖χ (n : ZMod q)‖ * Λ n * ((n : ℝ) ^ c)⁻¹
        ≤ 1 * Λ n * ((n : ℝ) ^ c)⁻¹ := by
          gcongr; exact χ.norm_le_one _
      _ = Λ n * ((n : ℝ) ^ c)⁻¹ := by ring

set_option maxHeartbeats 2000000 in
theorem psi1Char_eq_perron_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    psi1Char χ x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ,
          Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
            (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
            (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
  have hc0 : 0 < c := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0
    else (Λ n : ℂ) * χ n * (x : ℂ) * cesaro1Integrand (x / (n : ℝ)) c t
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := 𝓫.mpr            (𝒾                  hn)
      exact (integrable_cesaro1Integrand (div_pos hx hnR) hc0).const_mul _
  have hsumR : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => 𝒢                                    ) (c : ℂ)).mp
      (𝒵                                              (by simpa using hc))
    simpa using h
  have hF_sum_norm : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hsumR.mul_left (x ^ (c + 1) * (Real.pi / c)))
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := 𝓫.mpr            (𝒾                  hn)
      calc ∫ t : ℝ, ‖(Λ n : ℂ) * χ n * (x : ℂ) * cesaro1Integrand (x / (n : ℝ)) c t‖
          ≤ ∫ t : ℝ, (Λ n * x * (x / (n : ℝ)) ^ c) * (c ^ 2 + t ^ 2)⁻¹ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_inv_sq_add_sq hc0).const_mul _) (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_mul, 𝒬                , 𝒬                ,
              𝒩                   𝒢                                    , 𝒩                   hx.le]
            calc Λ n * ‖χ n‖ * x * ‖cesaro1Integrand (x / (n : ℝ)) c t‖
                ≤ Λ n * 1 * x * ((x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹) := by
                  gcongr
                  · exact χ.norm_le_one _
                  · exact norm_cesaro1Integrand_le_inv_sq_add_sq (div_pos hx hnR) hc0 t
              _ = Λ n * x * (x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹ := by ring
        _ = (Λ n * x * (x / (n : ℝ)) ^ c) * (Real.pi / c) := by
            rw [integral_const_mul, integral_inv_sq_add_sq hc0]
        _ = x ^ (c + 1) * (Real.pi / c) * (Λ n * (n : ℝ) ^ (-c)) := by
            rw [ĉ             hx.le hnR.le, 𝓎             hx, 𝔈            ,
              𝓚             hnR.le, div_eq_mul_inv]
            ring
  
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
  
  have htsum_t : ∀ t : ℝ, ∑' n : ℕ, F n t =
      Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
        (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    intro t
    have hs : 1 < ((c : ℂ) + I * (t : ℂ)).re := by simp [hc]
    rw [Stage3ZeroFreeRegion.negLogDerivL_eq_LSeries χ hs]
    set W : ℂ := (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
      (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
    have hsumL : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + I * (t : ℂ)) :=
      χ.LSeriesSummable_twist_vonMangoldt hs
    have h1 := (hsumL.hasSum.mul_right W).tsum_eq
    rw [mul_div_assoc]
    change ∑' n : ℕ, F n t = (∑' n : ℕ, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((c : ℂ) + I * (t : ℂ)) n) * W
    rw [← h1]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    · simp only [F, LSeries.term, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := 𝓫.mpr            (𝒾                  hn)
      unfold cesaro1Integrand
      have hpow1 : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) =
          (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) := by
        have hxnC : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hx hnR).ne'
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
        rw [𝒪                           hxnC, 𝒪                           hxC,
          𝒪                           hnC, ← 𝖆              , ← 𝓉                  (div_pos hx hnR).le,
          𝕮            hx.ne' hnR.ne', ← 𝓉                  hx.le, ← 𝓌                     ,
          ← 𝓉                  hnR.le]
        congr 1; push_cast; ring
      have hpow2 : (x : ℂ) * (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) =
          (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) := by
        have hadd : (c : ℂ) + 1 + I * (t : ℂ) = 1 + ((c : ℂ) + I * (t : ℂ)) := by ring
        rw [hadd, 𝔣                1 ((c : ℂ) + I * (t : ℂ)) hxC, 𝔇               ]
      rw [hpow1]
      dsimp only [W]
      calc (Λ n : ℂ) * χ (n : ZMod q) * (x : ℂ) *
              ((x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
                (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))))
          = χ (n : ZMod q) * (Λ n : ℂ) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) *
              (((x : ℂ) * (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) /
                (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) := by ring
        _ = _ := by rw [hpow2]
  simp_rw [htsum_t] at hswap
  
  have hmul := hswap.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hterm_eq : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := 𝓫.mpr            (𝒾                  hn)
      rw [integral_const_mul, mul_left_comm]
      change (Λ n : ℂ) * χ n * (x : ℂ) * perronKernel1Full (x / (n : ℝ)) c = _
      rw [perronKernel1Full_eq_max (div_pos hx hnR) hc0]
      have hdiv : 1 / (x / (n : ℝ)) = (n : ℝ) / x := by field_simp [hx.ne', hnR.ne']
      rw [hdiv]
      ring
  have hsum1 := hmul.congr_fun fun n => (hterm_eq n).symm
  exact (psi1Char_hasSum χ hx).unique hsum1

set_option maxHeartbeats 2000000 in
theorem norm_psi1Char_sub_truncatedPerron_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T) :
    ‖psi1Char χ x - truncatedPerronPsi1 χ x c T‖ ≤
      (6 * c / Real.pi) * x ^ (c + 1) / ((c - 1) * T) := by
  have hc0 : 0 < c := by linarith
  set f : ℝ → ℂ := fun t =>
    Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
      (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
      (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
  set S : ℝ := ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg 𝒢                                     (𝒥                (𝓘               n) _)
  have hS_le : S ≤ 6 * c / (c - 1) := tsum_vonMangoldt_mul_rpow_le hc
  have hf_meas : AEStronglyMeasurable f volume := by
    have hcont : Continuous f := by
      dsimp only [f]
      have hL : Continuous (fun t : ℝ => Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))) := by
        unfold Stage3ZeroFreeRegion.negLogDerivL
        have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const 𝒹                    
        have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | 1 < s.re} := by
          intro s hs
          have hs1 : s ≠ 1 := fun h => by subst h; simp at hs
          exact (DirichletCharacter.differentiableAt_LFunction χ s (.inl hs1)).differentiableWithinAt
        have hcontL : ContinuousOn (DirichletCharacter.LFunction χ) {s : ℂ | 1 < s.re} :=
          hdiff.continuousOn
        have hcontL' : ContinuousOn (deriv (DirichletCharacter.LFunction χ)) {s : ℂ | 1 < s.re} :=
          (hdiff.deriv hopen).continuousOn
        have hmap : Continuous (fun t : ℝ => (c : ℂ) + I * (t : ℂ)) := by fun_prop
        have hmem : ∀ t : ℝ, ((c : ℂ) + I * (t : ℂ)) ∈ {s : ℂ | 1 < s.re} := fun t => by simp [hc]
        refine (hcontL'.comp_continuous hmap hmem).neg.div (hcontL.comp_continuous hmap hmem) fun t => ?_
        have hs1 : (c : ℂ) + I * (t : ℂ) ≠ 1 := fun h => by
          have := congrArg 𝒯          h; simp at this; linarith
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs1) (by simp [hc.le])
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hpow : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ))) := by
        have hEq : (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ))) =
            fun t : ℝ => cexp (𝔤           (x : ℂ) * ((c : ℂ) + 1 + I * (t : ℂ))) :=
          funext fun t => 𝒪                           hxC _
        rw [hEq]; fun_prop
      refine (hL.mul hpow).div (by fun_prop) fun t => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg 𝒯          h0; simp at this; linarith
      · intro h0; have := congrArg 𝒯          h0; simp at this; linarith
    exact hcont.aestronglyMeasurable
  have hf_norm_all : ∀ t : ℝ, ‖f t‖ ≤ (S * x ^ (c + 1)) * (c ^ 2 + t ^ 2)⁻¹ := by
    intro t
    dsimp only [f]
    have hre : ((c : ℂ) + 1 + I * (t : ℂ)).re = c + 1 := by simp
    have h0 := norm_cesaro1Integrand_le_inv_sq_add_sq one_pos hc0 t
    have hden : ‖(1 : ℂ) / (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))‖ ≤
        (c ^ 2 + t ^ 2)⁻¹ := by
      simpa [cesaro1Integrand, 𝔡               ] using h0
    rw [mul_div_assoc, norm_mul, norm_div, 𝒴                                   hx, hre]
    have hden' : x ^ (c + 1) / ‖((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))‖ ≤
        x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (𝒥                hx.le _)
      simpa [norm_div, norm_one, one_div] using hden
    calc ‖Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))‖ *
            (x ^ (c + 1) / ‖((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))‖)
        ≤ S * (x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) :=
          mul_le_mul (norm_negLogDerivL_le_tsum χ hc t) hden' (by positivity) hS_nn
      _ = S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by ring
  have hf_int : Integrable f :=
    ((integrable_inv_sq_add_sq hc0).const_mul (S * x ^ (c + 1))).mono' hf_meas
      (Eventually.of_forall hf_norm_all)
  have hf_norm_t : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ S * x ^ (c + 1) / t ^ 2 := by
    intro t ht
    have h1 := hf_norm_all t
    have h2 : (c ^ 2 + t ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_ne_zero ht) (by linarith [sq_nonneg c])
    calc ‖f t‖ ≤ S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := h1
      _ ≤ S * x ^ (c + 1) * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = S * x ^ (c + 1) / t ^ 2 := by rw [div_eq_mul_inv]
  rw [psi1Char_eq_perron_integral χ hx hc]
  unfold truncatedPerronPsi1
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, f t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, f t)‖ ≤ _
  rw [← mul_sub, ← neg_sub (∫ t in (-T)..T, f t), integral_diff_Icc_tail hf_int hT, neg_neg,
    norm_mul, norm_inv, 𝒬                , 𝒩                   (by positivity)]
  have hint_sq : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / t ^ 2) (Ioi T) := by
    have h1 : IntegrableOn (fun t : ℝ => (S * x ^ (c + 1)) * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul (S * x ^ (c + 1))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    have ht0 : 0 < t := hT.trans ht
    rw [𝓚             ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝕞                , div_eq_mul_inv]
  have hpos_tail : ‖∫ t in Ioi T, f t‖ ≤ S * x ^ (c + 1) / T := by
    calc ‖∫ t in Ioi T, f t‖ ≤ ∫ t in Ioi T, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, S * x ^ (c + 1) / t ^ 2 :=
          setIntegral_mono_on hf_int.integrableOn.norm hint_sq measurableSet_Ioi fun t ht =>
            hf_norm_t t (hT.trans ht).ne'
      _ = S * x ^ (c + 1) / T := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, integral_Ioi_inv_sq hT]; ring
  have hint_sq_neg : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / (-t) ^ 2) (Iic (-T)) := by
    have h1 : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / t ^ 2) (Ici T) :=
      hint_sq.congr_set_ae 𝕵.symm                          
    have h2 : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / (-t) ^ 2) (Neg.neg ⁻¹' Ici T) := h1.comp_neg
    have hset : Neg.neg ⁻¹' Ici T = Iic (-T) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ici, 𝕶          ]; constructor <;> intro h <;> linarith
    rwa [hset] at h2
  have hneg_tail : ‖∫ t in Iic (-T), f t‖ ≤ S * x ^ (c + 1) / T := by
    calc ‖∫ t in Iic (-T), f t‖ ≤ ∫ t in Iic (-T), ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Iic (-T), S * x ^ (c + 1) / (-t) ^ 2 :=
          setIntegral_mono_on hf_int.integrableOn.norm hint_sq_neg measurableSet_Iic fun t ht => by
            have ht0 : t ≠ 0 := by linarith [𝕶.mp           ht]
            simpa [neg_sq] using hf_norm_t t ht0
      _ = ∫ t in Ioi T, S * x ^ (c + 1) / t ^ 2 :=
          integral_Iic_neg_eq_Ioi (fun u => S * x ^ (c + 1) / u ^ 2) T
      _ = S * x ^ (c + 1) / T := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, integral_Ioi_inv_sq hT]; ring
  calc (2 * Real.pi)⁻¹ * ‖(∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * (S * x ^ (c + 1) / T)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by positivity)
    _ = S * x ^ (c + 1) / (Real.pi * T) := by field_simp [Real.pi_ne_zero, hT.ne']
    _ ≤ (6 * c / (c - 1)) * x ^ (c + 1) / (Real.pi * T) := by gcongr
    _ = (6 * c / Real.pi) * x ^ (c + 1) / ((c - 1) * T) := by
        field_simp [Real.pi_ne_zero, hT.ne', show c - 1 ≠ 0 by linarith]

end RHDirect.Stage4ExplicitFormula

end

/- ## From RHDirect/Stage5ZetaZeroFree.lean -/
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage5ZetaZeroFree

theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [𝓊             ]
      linarith [hre (z₀ + w) hw']
    have hbc := 𝖏                              hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

theorem borelCaratheodory_deriv_at_center {f : ℂ → ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ (2 / R) * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => ‖(f (z₀ + (t : ℂ)) - f z₀) / (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖) := by
    have h1 : Tendsto (fun w : ℂ => (f (z₀ + w) - f z₀) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)) := by
      have hs := hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (𝒽.tendsto                         (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have hlim_rhs : Tendsto (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / R) * (M - (f z₀).re))) := by
    have hcont : ContinuousAt (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re)) 0 := by
      have hsub : ContinuousAt (fun t : ℝ => R - t) 0 := continuousAt_const.sub continuousAt_id
      have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
      exact ((continuousAt_const.div hsub hne).mul continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0 : 0 < t := ht.1
  have htR : t < R := ht.2
  have hbc := borelCaratheodory_sub_center hR htR hf hre
    (z := z₀ + (t : ℂ)) (r := t) (by simp [𝒩                   ht0.le])
  rw [norm_div, 𝒬                , 𝒩                   ht0.le, div_le_iff₀ ht0]
  have hmul : (2 / (R - t)) * (M - (f z₀).re) * t = (2 * t / (R - t)) * (M - (f z₀).re) := by
    ring
  linarith

private lemma circleIntegral_sub_sq_inv_mul_eq_deriv {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ Metric.ball c R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f z = (2 * Real.pi * I) * deriv f w := by
  have hmem_nhds : Metric.closedBall c R ∈ 𝓝 w :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
      (fun x hx => by
        rw [Metric.mem_closedBall]
        exact le_of_lt (lt_of_le_of_lt (dist_triangle x w c) (by
          rw [Metric.mem_ball] at hx
          linarith)))
  have hds_diff : DifferentiableOn ℂ (dslope f w) (Metric.closedBall c R) :=
    (𝓴                               hmem_nhds).mpr hf
  have hds_dc : DiffContOnCl ℂ (dslope f w) (Metric.ball c R) := by
    refine ⟨hds_diff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact hds_diff.continuousOn
  have hcauchy := hds_dc.circleIntegral_sub_inv_smul hw
  rw [dslope_same] at hcauchy
  
  have hzero : ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f w = 0 := by
    unfold circleIntegral
    have hcm_ne : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := by
      intro θ h0
      have heq : circleMap c R θ = w := sub_eq_zero.mp h0
      have hdist : dist w c = R := by
        rw [← heq]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere c hR.le θ)
      exact (Metric.mem_ball.mp hw).ne hdist
    have hderiv : ∀ θ ∈ 𝒶        (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => -(circleMap c R t - w)⁻¹ * f w)
          (deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => circleMap c R t - w) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact (hasDerivAt_circleMap c R θ).sub_const w
      have h2 := (h1.inv (hcm_ne θ)).neg.mul_const (f w)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hcm_ne θ]
    have hcont : ContinuousOn (fun θ : ℝ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w))
        (𝒶        (0 : ℝ) (2 * Real.pi)) := by
      have hEq : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap c R θ
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap c R) θ) (𝒶        0 (2 * Real.pi)) := by
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => (circleMap c R θ - w)⁻¹ ^ 2 * f w)
          (𝒶        0 (2 * Real.pi)) :=
        ((ContinuousOn.inv₀ ((continuous_circleMap c R).continuousOn.sub continuousOn_const)
          (fun θ _ => hcm_ne θ)).pow 2).mul continuousOn_const
      exact h1.smul h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, 𝖅                       ]
    rw [h2pi, sub_self]
  have hcongr : EqOn (fun z : ℂ => (z - w)⁻¹ • dslope f w z)
      (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z - (z - w)⁻¹ ^ 2 * f w) (Metric.sphere c R) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hzw : z ≠ w := by
      intro h; subst h; exact (Metric.mem_ball.mp hw).ne hz
    dsimp only
    rw [dslope_of_ne f hzw, slope_def_field, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzw]
  have hint1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      (hf.continuousOn.mono Metric.sphere_subset_closedBall)
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hint2 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f w) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      continuousOn_const
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hsub := circleIntegral.integral_sub hint1 hint2
  rw [hzero, sub_zero] at hsub
  rw [← hsub, ← circleIntegral.integral_congr hR.le hcongr]
  simpa [smul_eq_mul] using hcauchy

set_option maxHeartbeats 2000000 in
theorem borelCaratheodory_deriv_le {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R))
    (hre : ∀ ζ ∈ Metric.closedBall z₀ R, (f ζ).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖deriv f z‖ ≤ (2 * R / (R - r) ^ 2) * (M - (f z₀).re) := by
  have hz_ball : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz hrR
  set w : ℂ := z - z₀ with hw_def
  have hw_norm : ‖w‖ ≤ r := hz
  have hw_lt : ‖w‖ < R := lt_of_le_of_lt hz hrR
  
  have hcauchy := circleIntegral_sub_sq_inv_mul_eq_deriv hR hz_ball hf

  have hden_ne : ∀ ζ ∈ Metric.closedBall z₀ R,
      (R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀) ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ w * (ζ - z₀) := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [norm_pow, 𝒬                , 𝒩                   hR.le, norm_mul, 𝕍                ] at hn
    have hlt : ‖w‖ * ‖ζ - z₀‖ < R ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg (ζ - z₀)]
    linarith
  have hconj_zero :
      ∮ ζ in C(z₀, R), f ζ * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀))⁻¹ ^ 2 = 0 := by
    refine 𝖎                                                                 hR.le
      𝕛                   ?_ ?_
    · refine (hf.continuousOn.mul continuousOn_const).mul ?_
      refine (ContinuousOn.inv₀ (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun ζ hζ => hden_ne ζ hζ)).pow 2
    · intro ζ hζ
      have hζ_ball : ζ ∈ Metric.ball z₀ R := hζ.1
      have hζ_cb : ζ ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hζ_ball
      have hf_at : DifferentiableAt ℂ f ζ :=
        (hf.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
      have hden_at : DifferentiableAt ℂ
          (fun u : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ w * (u - z₀)) ζ :=
        (differentiableAt_const _).sub
          ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _)))
      exact (hf_at.mul (differentiableAt_const _)).mul ((hden_at.inv (hden_ne ζ hζ_cb)).pow 2)
  
  have hM_zero : ∮ ζ in C(z₀, R), (ζ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ) = 0 := by
    have hconst := circleIntegral_sub_sq_inv_mul_eq_deriv (f := fun _ => ((2 * M : ℝ) : ℂ))
      hR hz_ball (differentiableOn_const _)
    simpa [deriv_const] using hconst
  
  have hmean := 𝖍                                                                            
    hR 𝕛                   hf.continuousOn
    (fun ζ hζ => (hf.mono Metric.ball_subset_closedBall).differentiableAt
      (Metric.isOpen_ball.mem_nhds hζ.1))
  
  unfold circleIntegral at hcauchy hconj_zero hM_zero hmean
  
  have hkern_conj : ∀ θ : ℝ,
      starRingEnd ℂ (deriv (circleMap z₀ R) θ *
        (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) =
      -(deriv (circleMap z₀ R) θ *
        ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) := by
    intro θ
    set e : ℂ := cexp ((θ : ℂ) * I) with he_def
    have he_ne : e ≠ 0 := 𝕁                   _
    have he_conj : starRingEnd ℂ e = e⁻¹ := by
      rw [he_def, ← 𝖈               , map_mul, 𝕂                  , 𝕢             , mul_neg,
        𝖇              ]
    have hcm : circleMap z₀ R θ - z₀ = (R : ℂ) * e := by simp [circleMap, he_def]
    have hcm_z : circleMap z₀ R θ - z = (R : ℂ) * e - w := by
      rw [hw_def]; simp [circleMap, he_def]; ring
    have hdcm : deriv (circleMap z₀ R) θ = (R : ℂ) * e * I := by
      rw [deriv_circleMap, circleMap, zero_add, he_def]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hsub_ne : (R : ℂ) * e - w ≠ 0 := by
      intro h0
      have h1 : (R : ℂ) * e = w := sub_eq_zero.mp h0
      have hn := congrArg norm h1
      rw [norm_mul, 𝒬                , 𝒩                   hR.le, he_def,
        𝔦                            , mul_one] at hn
      linarith
    rw [hcm, hcm_z, hdcm, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_inv₀, map_sub, map_pow, map_mul, map_mul, 𝕂                  , 𝕢             ,
      he_conj, 𝔛                ]
    have hfac : (R : ℂ) ^ 2 - w * ((R : ℂ) * e⁻¹) = (R : ℂ) * e⁻¹ * ((R : ℂ) * e - w) := by
      field_simp [he_ne]
    rw [hfac]
    field_simp [hRne, he_ne, hsub_ne]
  
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) = 0 := by
    have hint_conj : IntervalIntegrable (fun θ : ℝ =>
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2))
        volume 0 (2 * Real.pi) := by
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (𝒶        0 (2 * Real.pi)) := by
        have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact deriv_circleMap z₀ R θ
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ) * (R : ℂ) ^ 2)
          (𝒶        0 (2 * Real.pi)) :=
        (hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
          (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))).mul
          continuousOn_const
      have h3 : ContinuousOn (fun θ : ℝ =>
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)
          (𝒶        0 (2 * Real.pi)) := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul
          ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const))) fun θ _ => ?_).pow 2
        exact hden_ne _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
      exact (h1.mul (h2.mul h3)).intervalIntegrable
    have h1 : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) = 0 := by
      simpa [smul_eq_mul] using congrArg (starRingEnd ℂ) hconj_zero
    rw [← 𝖋                    , ← ContinuousLinearEquiv.coe_coe,
      ← 𝖌.toContinuousLinearMap.intervalIntegral_comp_comm               hint_conj] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) = 0 := by
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun θ _ => (hkern_conj θ).symm
    rw [intervalIntegral.integral_neg] at h2
    exact neg_eq_zero.mp h2
  
  have hcont_f : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ)) (𝒶        0 (2 * Real.pi)) :=
    hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
      (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
  have hcont_kern : ContinuousOn (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2) (𝒶        0 (2 * Real.pi)) := by
    refine ContinuousOn.mul ?_ ?_
    · show ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (𝒶        0 (2 * Real.pi))
      have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap z₀ R θ
      rw [hEq]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    · refine (ContinuousOn.inv₀ ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const)
        fun θ _ => ?_).pow 2
      intro h0
      have h1 : circleMap z₀ R θ = z := sub_eq_zero.mp h0
      have h2 : dist z z₀ = R := by
        rw [← h1]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
      rw [Metric.mem_ball] at hz_ball
      linarith
  have hint_f : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul hcont_f).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hint_fc : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (𝖊.comp_continuousOn                       hcont_f)).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply, Function.comp]; ring
  have hint_M : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (continuousOn_const (c := ((2 * M : ℝ) : ℂ)))).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hcomb : (2 * Real.pi * I) * deriv f z =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
          (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
    have h1 : (2 * Real.pi * I) * deriv f z =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ))) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))) := by
      simp only [smul_eq_mul] at hcauchy hM_zero
      rw [hcauchy, hconj_int, hM_zero]
      ring
    rw [h1, ← intervalIntegral.integral_add hint_f hint_fc,
      ← intervalIntegral.integral_sub (hint_f.add hint_fc) hint_M]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hre_sum : f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) =
        (((2 * (f (circleMap z₀ R θ)).re : ℝ) : ℂ)) := by
      simpa using 𝖐                (f (circleMap z₀ R θ))
    calc deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)) +
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) -
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))
        = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) - ((2 * M : ℝ) : ℂ)) := by
          ring
      _ = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
          rw [hre_sum]; push_cast; ring
  
  have hmean_re :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (f (circleMap z₀ R θ)).re) =
        2 * Real.pi * (M - (f z₀).re) := by
    have hsimpl : ∀ θ : ℝ,
        deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) =
          I * f (circleMap z₀ R θ) := by
      intro θ
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have h1 : circleMap z₀ R θ - z₀ = circleMap 0 R θ := by simp [circleMap]
      have hne : circleMap 0 R θ ≠ 0 := by
        simp [circleMap, hR.ne', 𝕁                  ]
      rw [h1]
      field_simp [hne]
    have hmean2 : I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        (2 * Real.pi * I) * f z₀ := by
      rw [← intervalIntegral.integral_const_mul]
      have hEq : ∫ θ in (0 : ℝ)..(2 * Real.pi), I * f (circleMap z₀ R θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) :=
        intervalIntegral.integral_congr fun θ _ => (hsimpl θ).symm
      rw [hEq]
      simpa [smul_eq_mul] using hmean
    have hmean3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        ((2 * Real.pi : ℝ) : ℂ) * f z₀ := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hmean2]; push_cast; ring
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap z₀ R θ)).re =
        2 * Real.pi * (f z₀).re := by
      have h1 := congrArg 𝒯          hmean3
      rw [← 𝓋                  , ← 𝓺.intervalIntegral_comp_comm             hcont_f.intervalIntegrable] at h1
      simpa [𝓋                  ] using h1
    have hint_re : IntervalIntegrable (fun θ : ℝ => (f (circleMap z₀ R θ)).re)
        volume 0 (2 * Real.pi) :=
      (𝒹.comp_continuousOn                     hcont_f).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_re,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hre_int]
    ring
  
  have hnorm_lhs : ‖(2 * Real.pi * I) * deriv f z‖ = (2 * Real.pi) * ‖deriv f z‖ := by
    rw [norm_mul, norm_mul, norm_mul, 𝕆                 , 𝒬                ,
      𝒩                   𝕰.le          , 𝔫             , mul_one]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hRr_pos : 0 < R - r := by linarith
  have hnorm_bound :
      (2 * Real.pi) * ‖deriv f z‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * R / (R - r) ^ 2) * (M - (f (circleMap z₀ R θ)).re) := by
    rw [← hnorm_lhs, hcomb]
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on h2pi_pos.le ?_ ?_ fun θ _ => ?_
    · exact ((hcont_kern.mul (𝒽.comp_continuousOn                        
        (continuousOn_const.mul ((𝒹.comp_continuousOn                     hcont_f).sub
          continuousOn_const)))).norm).intervalIntegrable
    · exact (continuousOn_const.mul (continuousOn_const.sub
        (𝒹.comp_continuousOn                     hcont_f))).intervalIntegrable
    · have hmem : circleMap z₀ R θ ∈ Metric.closedBall z₀ R :=
        Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ)
      have hMge : 0 ≤ M - (f (circleMap z₀ R θ)).re := sub_nonneg.mpr (hre _ hmem)
      have hdist : R - r ≤ ‖circleMap z₀ R θ - z‖ := by
        have htri : ‖circleMap z₀ R θ - z₀‖ ≤ ‖circleMap z₀ R θ - z‖ + ‖z - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap z₀ R θ - z) (z - z₀)
        have hnormR : ‖circleMap z₀ R θ - z₀‖ = R := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
        linarith
      have hd_norm : ‖deriv (circleMap z₀ R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, 𝔫             , mul_one]
        simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere (0 : ℂ) hR.le θ)
      rw [norm_mul, norm_mul, norm_pow, norm_inv, hd_norm, 𝒬                , 𝓪               ,
        abs_mul, abs_of_pos two_pos, abs_sub_comm, abs_of_nonneg hMge]
      have hinv_le : (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 ≤ ((R - r) ^ 2)⁻¹ := by
        rw [← inv_pow]
        simpa [inv_pow] using inv_anti₀ (sq_pos_of_pos hRr_pos) (pow_le_pow_left₀ hRr_pos.le hdist 2)
      calc R * (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 * (2 * (M - (f (circleMap z₀ R θ)).re))
          ≤ R * ((R - r) ^ 2)⁻¹ * (2 * (M - (f (circleMap z₀ R θ)).re)) := by
            gcongr
        _ = 2 * R / (R - r) ^ 2 * (M - (f (circleMap z₀ R θ)).re) := by ring
  rw [intervalIntegral.integral_const_mul, hmean_re] at hnorm_bound
  have hfinal : (2 * Real.pi) * ‖deriv f z‖ ≤
      (2 * Real.pi) * ((2 * R / (R - r) ^ 2) * (M - (f z₀).re)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal h2pi_pos

def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, 𝒬                , 𝒩                   hR.le, norm_mul, 𝕍                ] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← 𝓈                        , ← 𝓈                        ]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : 𝓜              w = R ^ 2 := by
      rw [𝓈                        , hz]
    rw [hzr, map_mul, 𝔴                    ]
    have h1 : 𝓜              (w - a) = 𝓜              w - 2 * (w * starRingEnd ℂ a).re + 𝓜              a := by
      rw [𝕊                 , 𝓻                   , 𝓻                   ]
      simp [𝓐             ]; ring
    have h2 : 𝓜              ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + 𝓜              a * 𝓜              w := by
      rw [𝕊                 , map_pow, 𝔴                    , map_mul, 𝖃                  ]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, 𝔛                ]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, 𝓷                    ]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := 𝕝               (a * starRingEnd ℂ w)
          rw [map_mul, 𝔛                , mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, 𝒬                ,
    𝒩                   hR.le]

theorem blaschkeFactor_hasDerivAt_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (blaschkeFactor s₀ R ρ)
      (1 / (R : ℂ) - (ρ - s₀) * starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 3) s₀ := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).fun_sub h1
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hRne]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_logDeriv_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀ =
      1 / (s₀ - ρ) - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
  rw [(blaschkeFactor_hasDerivAt_center hR).deriv, blaschkeFactor_eval_center hR]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub' : ρ - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hneg : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
    rw [← map_neg]; congr 1; ring
  rw [hneg]
  field_simp [hRne, hsub, hsub']
  ring

theorem blaschkeFactor_logDeriv_center_re {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  rw [blaschkeFactor_logDeriv_center hR hne, 𝓊             , one_div, 𝕡             ,
    𝓈                        ]
  have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hR2, 𝔵                    , 𝕝              ]
  ring

lemma blaschkeFactor_logDeriv_center_re_nonneg {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re := by
  rw [blaschkeFactor_logDeriv_center_re hR hne]
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_lt : ‖s₀ - ρ‖ < R := by rwa [norm_sub_rev]
  have h1 : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hnorm_lt.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)

set_option maxHeartbeats 2000000 in
theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := 𝔅                                              Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      · 
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          𝔅                                              Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      · 
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (𝓴                               hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases 𝕬.mp             hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, 𝔉            , 𝔮             ]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      Ď                 (𝔒.mpr            ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := 𝔒.mp            (č.mp                     h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

set_option maxHeartbeats 2000000 in
theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, 𝒬                ,
      𝒩                   hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (𝒶        0 1) := by
        rw [𝒳              zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (𝒽.continuousOn.mul                         continuousOn_const)
      exact (hcw.mono 𝕒                   ).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (𝒶        0 1) := by
        rw [𝒳              zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (𝒽.continuousOn.mul                         continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (𝒶        0 1) := by
        rw [𝒳              zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (𝒽.continuousOn.mul                         continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (𝒽.continuousOn.mul                        
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono 𝕒                   ).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [𝓨              zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, 𝒬                , 𝒩                   hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [𝓨              zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ 𝒶        (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [𝒳              zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (𝒶        0 1) := by
      rw [𝒳              zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (𝒽.continuousOn.mul                         continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (𝒽.continuousOn.mul                        
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← 𝔐              , neg_add_cancel, 𝕙               , mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (𝓰                  ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (𝓰                  ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (𝓙                    a hρ))
      (fun ρ hρ => hnz ρ (𝓙                    a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [𝔉            , 𝔮             , 𝔳            ]
    field_simp [ha_nz]

set_option maxHeartbeats 2000000 in
theorem landau_negLogDeriv_full {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L : List ℂ,
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      (-deriv g s₀ / g s₀).re ≤
        (2 / r) * 𝒜        M -
          (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, h, hL, hL_cov, hh_an, hh_nz, hh_eq, hh_M⟩ :=
    exists_blaschke_factorization hr hrR hg hg0
      (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))
  
  have hprod_le_one : ‖(L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, ‖ρ - s₀‖ ≤ R) →
        ‖(l.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [𝔉            , 𝔮             , norm_mul]
        have ha : ‖blaschkeFactor s₀ R a s₀‖ ≤ 1 := by
          rw [blaschkeFactor_norm_center hR]
          exact (div_le_one hR).mpr (hl a (𝓰                  ..))
        have ht := ih (fun ρ hρ => hl ρ (𝓙                    a hρ))
        nlinarith [norm_nonneg (blaschkeFactor s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1 := congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le_one
  have hh0_ne : h s₀ ≠ 0 := hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have hh0_pos : 0 < ‖h s₀‖ := norm_pos_iff.mpr hh0_ne
  
  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
    exists_holomorphic_log_ball hr hh_diff (fun z hz => hh_nz z (Metric.ball_subset_closedBall hz))
  have hLog_diff : DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz => (hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re : ∀ z ∈ Metric.ball s₀ r, (Log z).re ≤ 𝒜        M := by
    intro z hz
    have h1 : 𝒦        (Log z).re = ‖h z / h s₀‖ := by
      rw [← 𝕘               , hLog_exp z hz]
    have h2 : ‖h z / h s₀‖ ≤ M := by
      rw [norm_div, div_le_iff₀ hh0_pos]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0 : 0 ≤ M := by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3 : (Log z).re = 𝒜        ‖h z / h s₀‖ := by
      rw [← h1, 𝓵           ]
    rw [h3]
    have hpos : 0 < ‖h z / h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) hh0_pos
    exact 𝒱               hpos h2
  have hbc_h : ‖deriv h s₀ / h s₀‖ ≤ (2 / r) * 𝒜        M := by
    have h1 := borelCaratheodory_deriv_at_center hr hLog_diff hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv, hLog0, 𝔏              , sub_zero] at h1
    exact h1
  
  have hB_nz : ∀ ρ ∈ L, blaschkeFactor s₀ R ρ s₀ ≠ 0 := by
    intro ρ hρ
    rw [blaschkeFactor_eval_center hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d := hasDerivAt_logDeriv_list_prod (s₀ := s₀) (L := L)
    (F := fun ρ z => blaschkeFactor s₀ R ρ z)
    (F' := fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀)
    (fun ρ _ => (blaschkeFactor_hasDerivAt_center hR).congr_deriv
      (blaschkeFactor_hasDerivAt_center hR).deriv.symm)
    hB_nz
  have hh_at : HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d := hh_at.fun_mul hP_d
  have hEq_nhds : g =ᶠ[𝓝 s₀] fun z => h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod := by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d : deriv g s₀ =
      deriv h s₀ * (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod +
      h s₀ * ((L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum) := by
    rw [hEq_nhds.deriv_eq, hmul_d.deriv]
  have hP_ne : (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod ≠ 0 :=
    Č                 (by
      intro hmem
      obtain ⟨ρ, hρL, h0⟩ := 𝔒.mp            hmem
      exact hB_nz ρ hρL h0)
  have hlogd : deriv g s₀ / g s₀ =
      deriv h s₀ / h s₀ +
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum := by
    rw [hg_d, hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hh0_ne, hP_ne]
  have hre_sum :
      ((L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    have hmap_re : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ ≠ s₀) →
        ((l.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [𝔉            , 𝔳            , 𝔓             ]
        rw [blaschkeFactor_logDeriv_center_re hR (hl a (𝓰                  ..)),
          ih (fun ρ hρ => hl ρ (𝓙                    a hρ))]
    exact hmap_re L (fun ρ hρ => (hL ρ hρ).2.1)
  have hneg_le : (-(deriv h s₀ / h s₀)).re ≤ (2 / r) * 𝒜        M := by
    rw [𝓿             ]
    have h1 := (abs_le.mp (𝓃                      (deriv h s₀ / h s₀))).1
    linarith
  refine ⟨L, hL, hL_cov, ?_⟩
  have hneg_eq : -deriv g s₀ / g s₀ = -(deriv g s₀ / g s₀) := by ring
  rw [hneg_eq, hlogd, neg_add, 𝔓             , 𝓿             , 𝓿             , hre_sum]
  rw [𝓿             ] at hneg_le
  linarith

theorem landau_negLogDeriv_le {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re) :
    (-deriv g s₀ / g s₀).re ≤ (2 / r) * 𝒜        M := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, _, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0 ≤ (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    refine 𝕪               ?_
    intro x hx
    obtain ⟨ρ, hρL, rfl⟩ := 𝔒.mp            hx
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith

theorem landau_negLogDeriv_le_one_zero {g : ℂ → ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₀_mem : ρ₀ ∈ Metric.closedBall s₀ r) (hρ₀_zero : g ρ₀ = 0) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * 𝒜        M + (s₀ - ρ₀).re / R ^ 2 - (1 / (s₀ - ρ₀)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀ ∈ L := hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nonneg : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀ ≤ (L.map φ).sum := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₀ ∈ l → φ ρ₀ ≤ (l.map φ).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro hl hmem
        simp only [𝔉            , 𝔳            ]
        rcases 𝕬.mp             hmem with rfl | ht
        · have ht_nn : 0 ≤ (t.map φ).sum := 𝕪               fun x hx => by
            obtain ⟨ρ, hρt, rfl⟩ := 𝔒.mp            hx
            exact hl ρ (𝓙                    _ hρt)
          linarith
        · have ha_nn : 0 ≤ φ a := hl a (𝓰                  ..)
          have hih := ih (fun ρ hρ => hl ρ (𝓙                    a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀ = (1 / (s₀ - ρ₀)).re - (s₀ - ρ₀).re / R ^ 2 := by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ₀)).re = (s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2 := by
      rw [one_div, 𝕡             , 𝓈                        ]
    rw [hre1]
    ring
  linarith

def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)

lemma fractNat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (𝔧            ht)

lemma fractNat_lt_one (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [𝓽                    t]

lemma norm_fractNat_le_one {t : ℝ} (ht : 0 ≤ t) : ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [𝒬                , 𝒩                   (fractNat_nonneg ht)]
  exact (fractNat_lt_one t).le

lemma measurable_fractNat : Measurable fractNat :=
  measurable_id.sub (measurable_from_top.comp 𝔗                   )

private lemma stepSum_const_one (t : ℝ) :
    Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
  unfold Stage3RealAnalyticLandau.stepSum
  simp

private lemma isPreconnected_re_pos_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    intro h; have := congrArg 𝒯          h; norm_num at this
  have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
      JoinedIn U a b := by
    intro a b ha hb hmem
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => hmem t t.2⟩
  have hjoin2 : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine hseg z 2 hz h2U fun t ht => ?_
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = (1 - t) * z.re + 2 * t := by
          simp [𝓐             ]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re by rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
        intro h1
        have h1' : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = 1 := by
          rw [𝓔                    ] at h1; rw [h1, 𝓾             ]
        rw [hre] at h1'
        have hnn : 0 ≤ (1 - t) * (z.re - 1) := mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      · 
        have hlt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          hz_ne (𝓮           heq (by simpa using him))
        have hzI : z + I ∈ U := by
          refine ⟨by simpa using hz_re, ?_⟩
          intro h1; have := congrArg 𝓖          h1; simp [him] at this
        have h2I : (2 : ℂ) + I ∈ U := by
          refine ⟨by norm_num, ?_⟩
          intro h1; have := congrArg 𝓖          h1; simp at this
        have h1 : JoinedIn U z (z + I) := hseg z (z + I) hz hzI fun t ht => by
          have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re = z.re := by
            simp [𝓐             ]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re by rw [hre]; exact hz_re, ?_⟩
          intro h1; rw [𝓔                    ] at h1
          have := congrArg 𝒯          h1; rw [hre, 𝓾             ] at this; linarith
        have h2 : JoinedIn U (z + I) (2 + I) := hseg (z + I) (2 + I) hzI h2I fun t ht => by
          have hre : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re = (1 - t) * z.re + 2 * t := by
            simp [𝓐             ]; ring
          have him' : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).im = 1 := by
            simp [𝕠             , him]
          refine ⟨show 0 < ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re by
            rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
          intro h1; rw [𝓔                    ] at h1
          have := congrArg 𝓖          h1; rw [him', 𝓛             ] at this; norm_num at this
        have h3 : JoinedIn U (2 + I) 2 := hseg (2 + I) 2 h2I h2U fun t ht => by
          have hre : ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re = 2 := by
            simp [𝓐             ]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
          intro h1; rw [𝓔                    ] at h1
          have := congrArg 𝒯          h1; rw [hre, 𝓾             ] at this; norm_num at this
        exact (h1.trans h2).trans h3
    · 
      set w : ℂ := (2 : ℂ) + I * (z.im : ℂ)
      have hw : w ∈ U := by
        refine ⟨by simp [w], ?_⟩
        intro h1; have := congrArg 𝒯          h1; simp [w] at this
      have h1 : JoinedIn U z w := hseg z w hz hw fun t ht => by
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * w).re = (1 - t) * z.re + 2 * t := by
          simp [w, 𝓐             ]; ring
        have him' : ((1 - (t : ℂ)) * z + (t : ℂ) * w).im = z.im := by
          simp [w, 𝕠             ]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2], ?_⟩
        intro h1; rw [𝓔                    ] at h1
        have := congrArg 𝓖          h1; rw [him', 𝓛             ] at this; exact him this
      have h2 : JoinedIn U w 2 := hseg w 2 hw h2U fun t ht => by
        have hre : ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re = 2 := by
          simp [w, 𝓐             ]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
        intro h1; rw [𝓔                    ] at h1
        have := congrArg 𝒯          h1; rw [hre, 𝓾             ] at this; norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz => (hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected

theorem riemannZeta_sub_pole_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const 𝒹                    ).sdiff isClosed_singleton
  have hLHS_an : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hE_meas : Measurable (fun t : ℝ => -((fractNat t : ℝ) : ℂ)) :=
    (𝓁.comp                         measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖-((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, 𝓶             , mul_one]
    exact norm_fractNat_le_one (zero_le_one.trans ht)
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U := by
    have h1 := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
    have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ), (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
      funext z
      have hneg : (fun t : ℝ => (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
          fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by funext t; ring
      rw [hneg, integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz => hz.1)
  have hEq_gt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta z - 1 / (z - 1) =
        1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro z hz
    have hL_eq : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have h1 := 𝓇                                              hz
      rw [𝕦                                 ] at h1
      exact h1
    have hsum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z := by
      have h1 := 𝓒.mpr                                           hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, 𝓓                            ]
    have hbd_step : ∀ t : ℝ, 1 ≤ t → ‖Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t := by
      intro t ht
      rw [stepSum_const_one, one_mul, 𝖂                   ]
      exact 𝔧            (zero_le_one.trans ht)
    have hmel := Stage3RealAnalyticLandau.LSeries_sub_pole_eq_mellin_error hbd_step hz hsum
    rw [hL_eq] at hmel
    rw [hmel]
    have hpt : (fun t : ℝ => (Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t - (t : ℂ)) *
          (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      rw [stepSum_const_one]
      unfold fractNat
      push_cast
      ring
    rw [hpt, integral_neg]
    ring
  have hEv : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const 𝒹                    
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, fun h => by
    have := congrArg 𝒯          h; norm_num at this⟩
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_re_pos_sdiff_one
    h2U hEv ⟨hs, hs1⟩

lemma norm_eulerMaclaurin_tail_le {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hre : -s.re - 1 < -1 := by linarith
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have hint_val : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun t ht => ?_
        · have hint_full : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
            Stage3RealAnalyticLandau.integrableOn_mellin_of_rpow_bound
              (𝓁.comp                         measurable_fractNat)
              (fun u hu => by simpa [𝓶             ] using norm_fractNat_le_one (zero_le_one.trans hu)) hs
          exact (hint_full.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0 : 0 < t := ha0.trans ht
          rw [norm_mul, 𝒴                                   ht0]
          have hre' : (-s - 1).re = -s.re - 1 := by simp
          rw [hre']
          exact mul_le_of_le_one_left (𝒥                ht0.le _) (norm_fractNat_le_one ht0.le)
    _ = a ^ (-s.re) / s.re := hint_val

theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs hs1
  have hzeta : riemannZeta s =
      1 / (s - 1) + 1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    linear_combination hem
  have htail := norm_eulerMaclaurin_tail_le le_rfl hs
  rw [𝔙            ] at htail
  rw [hzeta]
  calc ‖1 / (s - 1) + 1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ‖1 / (s - 1) + 1‖ + ‖s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖1 / (s - 1)‖ + ‖(1 : ℂ)‖) + ‖s‖ * ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ := by
        rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ ≤ (1 / ‖s - 1‖ + 1) + ‖s‖ * (1 / s.re) := by
        rw [norm_div, norm_one]; gcongr
    _ = 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by ring

theorem norm_riemannZeta_strip_le {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 * (|s.im| + 2) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h, 𝓛             , abs_zero] at him; linarith
  have hbd := norm_riemannZeta_le_of_re_pos hs0 hs1
  have hsub_ge : 1 ≤ ‖s - 1‖ := by
    have h1 := 𝒲                      (s - 1)
    simp only [𝓏             , 𝓛             , sub_zero] at h1
    linarith
  have hinv_le : 1 / ‖s - 1‖ ≤ 1 := (div_le_one (by linarith)).mpr hsub_ge
  have hnorm_s : ‖s‖ ≤ |s.im| + 2 := by
    have h1 := 𝔘                                 s
    rw [abs_of_pos hs0] at h1
    linarith
  have hdiv_le : ‖s‖ / s.re ≤ 2 * (|s.im| + 2) := by
    rw [div_le_iff₀ hs0]
    nlinarith [abs_nonneg s.im]
  linarith

theorem riemannZeta_real_bounds {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg 𝒯          h; simp at this; linarith
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs0 hs1
  have hreal_int : ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
      (((∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← 𝒿                   ht0.le, 𝓑                 ]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact 𝔚.integral_comp_comm                 (by
      have hre : -σ - 1 < -1 := by linarith
      refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
        ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [𝒩                   (mul_nonneg (fractNat_nonneg ht0.le) (𝒥                ht0.le _))]
      exact mul_le_of_le_one_left (𝒥                ht0.le _) (fractNat_lt_one t).le)
  have hzeta_real : riemannZeta (σ : ℂ) =
      (((1 / (σ - 1) + 1 - σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have h1 : riemannZeta (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + 1 - (σ : ℂ) * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) := by
      linear_combination hem
    rw [h1, hreal_int]
    push_cast; rfl
  have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (fractNat_nonneg ht0.le) (𝒥                ht0.le _)
  have hint_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
    have hre : -σ - 1 < -1 := by linarith
    have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hre zero_lt_one
    have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
      refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [𝒩                   (mul_nonneg (fractNat_nonneg ht0.le) (𝒥                ht0.le _))]
      exact mul_le_of_le_one_left (𝒥                ht0.le _) (fractNat_lt_one t).le
    have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
      rw [integral_Ioi_rpow_of_lt hre zero_lt_one, 𝔙            ]
      have h1 : -σ - 1 + 1 = -σ := by ring
      rw [h1]; field_simp [(by linarith : σ ≠ 0)]
    rw [← hval]
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_le_of_le_one_left (𝒥                ht0.le _) (fractNat_lt_one t).le
  rw [hzeta_real, 𝕌                , 𝓀                ]
  have hσ_pos : 0 < σ := by linarith
  have hσ1_ne : σ - 1 ≠ 0 := by linarith
  have hupper : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [hσ1_ne]; ring
  have hmul_le : σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hint_le hσ_pos.le
    rw [mul_one_div_cancel hσ_pos.ne'] at h1
    exact h1
  refine ⟨rfl, ?_, ?_⟩
  · linarith
  · linarith [mul_nonneg hσ_pos.le hint_nn]

private lemma norm_LSeries_le_riemannZeta_real {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (𝓒.mpr                                           hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, 𝓓                            , if_neg hn, 𝕲           ,
        norm_div, norm_one, 𝒸                                (𝒾                  hn),
        𝓀                , if_neg hn, one_div, 𝓚             (𝓘               n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        𝒸                                (𝒾                  hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        𝓚             (𝓘               n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (𝒥                (𝓘               n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← 𝓇                                              hsσ]
    unfold LSeries
    have hsumZ := 𝓒.mpr                                           hsσ
    rw [← 𝓋                  , 𝓺.map_tsum             hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := 𝓫.mpr            (𝒾                  hn)
      simp only [LSeries.term, hn, ↓reduceIte, 𝓓                            , 𝕲           ,
        𝓋                  ]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← 𝓌                     , 𝒿                   hn0.le]
      rw [hcpow, ← 𝔀                 , ← 𝓭                 , 𝓀                , one_div,
        𝓚             hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      𝒸                                (𝒾                  hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      𝓚             (𝓘               n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (𝒥                (𝓘               n) σ)) (hf n)

private lemma norm_moebius_le_one (n : ℕ) : ‖(𝓳                          n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [𝕤                                              h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [𝓳                         , h]

theorem norm_riemannZeta_and_inv_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have h1 : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← 𝓇                                              hs]
    refine norm_LSeries_le_riemannZeta_real (fun n => ?_) hσ t
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [𝓓                            , hn]
  have h2 : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have hmul := 𝕥                                                   hs
    rw [𝓇                                              hs] at hmul
    have hinv : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (fun n => (𝓳                          n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have hne : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re hs.le
      rw [div_eq_iff hne, mul_comm, hmul]
    rw [hinv]
    exact norm_LSeries_le_riemannZeta_real norm_moebius_le_one hσ t
  exact ⟨h1, h2, (riemannZeta_real_bounds hσ).2.2⟩

set_option maxHeartbeats 2000000 in
theorem negLogDerivZeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg 𝒯          h; simp at this; linarith
  have hE_meas : Measurable (fun t : ℝ => ((fractNat t : ℝ) : ℂ)) :=
    𝓁.comp                         measurable_fractNat
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht; simpa [𝓶             ] using norm_fractNat_le_one (zero_le_one.trans ht)
  
  have hI_d := Stage3RealAnalyticLandau.hasDerivAt_mellin_of_rpow_bound hE_meas zero_le_one hE_bd hs0
  have hEq : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z : ℂ =>
      1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const 𝒹                    ).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with z hz
    linear_combination riemannZeta_sub_pole_eq_eulerMaclaurin hz.1 hz.2
  have hpole_d : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) := by
    have h1 := ((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (sub_ne_zero.mpr hs1)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [one_div])).congr_deriv ?_
    ring
  have hzeta_d : deriv riemannZeta (σ : ℂ) =
      -1 / ((σ : ℂ) - 1) ^ 2 -
        (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
        (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
          (-(𝒜        t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [hEq.deriv_eq]
    have h1 := (hpole_d.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul hI_d)
    rw [h1.deriv]
    ring
  
  have hint_real1 : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
    have hre : -σ - 1 < -1 := by linarith
    refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
      ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [𝒩                   (mul_nonneg (fractNat_nonneg ht0.le) (𝒥                ht0.le _))]
    exact mul_le_of_le_one_left (𝒥                ht0.le _) (fractNat_lt_one t).le
  have hreal1 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re =
      ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← 𝒿                   ht0.le, 𝓑                 ]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := 𝔚.integral_comp_comm                 hint_real1
    simpa [𝔯                      ] using congrArg 𝒯          hcomm
  have hint_real2 : IntegrableOn (fun t : ℝ => -(fractNat t * 𝒜        t * t ^ (-σ - 1))) (Ioi (1 : ℝ)) := by
    set e : ℝ := (σ - 1) / 2
    have he0 : 0 < e := by dsimp only [e]; linarith
    have hre : e - σ - 1 < -1 := by dsimp only [e]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul e⁻¹).mono'
      (((measurable_fractNat.mul 𝕕                  ).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_neg, 𝒩                   (mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le)
      (𝓢               ht1.le)) (𝒥                ht0.le _))]
    have hlog : 𝒜        t ≤ e⁻¹ * t ^ e := by
      have := 𝔖                    ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    have hcomb : t ^ e * t ^ (-σ - 1) = t ^ (e - σ - 1) := by
      rw [← 𝓎             ht0]; congr 1; ring
    have h1 : fractNat t * 𝒜        t ≤ 1 * (e⁻¹ * t ^ e) :=
      mul_le_mul (fractNat_lt_one t).le hlog (𝓢               ht1.le) zero_le_one
    calc fractNat t * 𝒜        t * t ^ (-σ - 1)
        ≤ (1 * (e⁻¹ * t ^ e)) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right h1 (𝒥                ht0.le _)
      _ = e⁻¹ * (t ^ e * t ^ (-σ - 1)) := by ring
      _ = e⁻¹ * t ^ (e - σ - 1) := by rw [hcomb]
  have hreal2 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
        (-(𝒜        t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re =
      -(∫ t in Ioi (1 : ℝ), fractNat t * 𝒜        t * t ^ (-σ - 1)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) *
          (-(𝒜        t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)))
        (fun t : ℝ => (((-(fractNat t * 𝒜        t * t ^ (-σ - 1)) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← 𝒿                   ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := 𝔚.integral_comp_comm                 hint_real2
    simpa [𝔯                      , integral_neg] using congrArg 𝒯          hcomm
  have hneg_deriv_re : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have h1 : (-deriv riemannZeta (σ : ℂ)).re =
        1 / (σ - 1) ^ 2 +
          (∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1)) -
          σ * (∫ t in Ioi (1 : ℝ), fractNat t * 𝒜        t * t ^ (-σ - 1)) := by
      rw [hzeta_d]
      have hp : (1 / ((σ : ℂ) - 1) ^ 2).re = 1 / (σ - 1) ^ 2 := by
        have hcast : ((σ : ℂ) - 1) ^ 2 = ((((σ - 1) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, ← 𝔀                 , ← 𝓭                 , 𝓀                ]
      simp only [neg_sub, 𝓊             , 𝓷                    , hreal1, hreal2]
      have hp' : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
        rw [neg_div, 𝓿             , hp]
      rw [hp']
      ring
    rw [h1]
    have hint1_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
      have hre : -σ - 1 < -1 := by linarith
      have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt hre zero_lt_one
      have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
        refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
        rw [𝒩                   (mul_nonneg (fractNat_nonneg ht0.le) (𝒥                ht0.le _))]
        exact mul_le_of_le_one_left (𝒥                ht0.le _) (fractNat_lt_one t).le
      have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
        rw [integral_Ioi_rpow_of_lt hre zero_lt_one, 𝔙            ]
        have h2 : -σ - 1 + 1 = -σ := by ring
        rw [h2]; field_simp [(by linarith : σ ≠ 0)]
      rw [← hval]
      refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_le_of_le_one_left (𝒥                ht0.le _) (fractNat_lt_one t).le
    have hint2_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * 𝒜        t * t ^ (-σ - 1) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      exact mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (𝓢               ht1.le))
        (𝒥                ht0.le _)
    nlinarith
  
  obtain ⟨hz_im, hz_ge, _⟩ := riemannZeta_real_bounds hσ
  have hz_pos : 0 < (riemannZeta (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hz_ge
  have hz_eq : riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    𝓮           (by simp) (by simp [hz_im])
  unfold Stage3ZeroFreeRegion.negLogDerivZeta
  rw [hz_eq, 𝔵                    ]
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hσ_pos : 0 < σ := by linarith
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := by
        refine div_le_div₀ (by positivity) hneg_deriv_re (by positivity) hz_ge
    _ = 1 / (σ - 1) + (σ - 1) / σ := by
        field_simp [hσ1_pos.ne', hσ_pos.ne']
    _ ≤ 1 / (σ - 1) + 1 := by
        have hfrac : (σ - 1) / σ ≤ 1 := (div_le_one hσ_pos).mpr (by linarith)
        linarith

theorem norm_negLogDerivZeta_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖Stage3ZeroFreeRegion.negLogDerivZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤
      (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ∧
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  refine ⟨?_, negLogDerivZeta_real_le hσ⟩
  rw [Stage3ZeroFreeRegion.negLogDerivZeta_eq_LSeries hs,
    Stage3ZeroFreeRegion.negLogDerivZeta_eq_LSeries hsσ]
  have hsumσ := 𝒵                                              hsσ
  have hsumt := 𝒵                                              hs
  unfold LSeries
  rw [← 𝓋                  , 𝓺.map_tsum             hsumσ]
  refine (norm_tsum_le_tsum_norm hsumt.norm).trans ?_
  refine hsumt.norm.tsum_le_tsum (fun n => ?_) (𝓺.summable             hsumσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0 : ℝ) < (n : ℝ) := 𝓫.mpr            (𝒾                  hn)
    simp only [LSeries.term, hn, ↓reduceIte, 𝓋                  , norm_div, 𝒬                ,
      𝒩                   𝒢                                    ,
      𝒸                                (𝒾                  hn),
      𝔓             , 𝓀                , 𝓐             , 𝖑           , zero_mul,
      𝖒           , 𝕌                , mul_zero, sub_zero, add_zero]
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← 𝓌                     , 𝒿                   hn0.le]
    rw [hcpow, ← 𝓭                 , 𝓀                ]

private lemma numerical_dlvp_closing : 87 + 40 * 𝒜        (48000 : ℝ) < 1000 := by
  have hpow : (48000 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
  have hlog : 𝒜        (48000 : ℝ) ≤ 16 * 𝒜        2 := by
    have h1 := 𝒱               (by norm_num : (0 : ℝ) < 48000) hpow
    rw [𝓩           ] at h1
    simpa using h1
  have hlog2 : 𝒜        2 < 1 := by linarith [𝔂                 ]
  linarith

set_option maxHeartbeats 2000000 in
theorem riemannZeta_zeroFree_large_im {s : ℂ} (him : 4 ≤ |s.im|)
    (hre : 1 - 1 / (14000 * 𝒜        (|s.im| + 2)) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  intro hz
  
  have hlt1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hz
  set γ : ℝ := s.im
  set β : ℝ := s.re
  set L : ℝ := 𝒜        (|γ| + 2)
  have hL_gt1 : 1 < L := by
    have h6 : 𝒦        1 < |γ| + 2 := by linarith [𝔜                 ]
    exact (𝓵            1).symm.trans_lt (𝕨               (𝓗            1) h6)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  set δ : ℝ := 1 / (2000 * L)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hβ_gt : 7 / 8 < β := by
    have h1 : 1 / (14000 * L) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ_le : σ ≤ 5 / 4 := by linarith
  
  set s₁ : ℂ := (σ : ℂ) + I * (γ : ℂ)
  have hs₁_re : s₁.re = σ := by simp [s₁]
  have hs₁_im : s₁.im = γ := by simp [s₁]
  have hs₁_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall s₁ (1 / 2)) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton (x := (1 : ℂ)))).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    intro h1
    rw [h1] at hz
    have him_diff := 𝒲                      (1 - s₁)
    rw [𝓏             , 𝓛             , hs₁_im] at him_diff
    have hge4 : 4 ≤ |0 - γ| := by simpa [abs_neg] using him
    linarith
  have hs₁_nz : riemannZeta s₁ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₁_re]; linarith)
  set M₁ : ℝ := 12 * (|γ| + 2) / δ
  have hM₁_ge1 : 1 ≤ M₁ := by
    dsimp only [M₁]
    rw [le_div_iff₀ hδ_pos]
    linarith [abs_nonneg γ]
  have hs₁_bd : ∀ z ∈ Metric.closedBall s₁ (1 / 2), ‖riemannZeta z‖ ≤ M₁ * ‖riemannZeta s₁‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := (abs_le.mp ((𝓃                      (z - s₁)).trans hz))
    have him_diff := (abs_le.mp ((𝒲                      (z - s₁)).trans hz))
    rw [𝓊             , hs₁_re] at hre_diff
    rw [𝓏             , hs₁_im] at him_diff
    have hz_re_lo : 1 / 2 ≤ z.re := by linarith
    have hz_re_hi : z.re ≤ 2 := by linarith
    have hz_im_lo : 1 ≤ |z.im| := by
      have : |γ| - 1 / 2 ≤ |z.im| := by
        have htri : |γ| ≤ |z.im| + |z.im - γ| := by
          have := abs_sub_le γ z.im 0
          linarith [abs_sub_comm γ z.im, show |γ - 0| = |γ| by simp, show |z.im - 0| = |z.im| by simp]
        linarith [(abs_le.mpr him_diff)]
      linarith
    have hz_im_hi : |z.im| ≤ |γ| + 1 / 2 := by
      have htri : |z.im| ≤ |γ| + |z.im - γ| := by
        simpa [add_sub_cancel] using abs_add_le γ (z.im - γ)
      linarith [(abs_le.mpr him_diff)]
    have hz_strip : ‖riemannZeta z‖ ≤ 6 * (|γ| + 2) := by
      have h := norm_riemannZeta_strip_le hz_re_lo hz_re_hi hz_im_lo
      linarith
    have hinv_s₁ : ‖1 / riemannZeta s₁‖ ≤ 2 / δ := by
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 γ
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      have hle : σ / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact (h.2.1.trans h.2.2).trans hle
    have h1 : ‖riemannZeta z‖ / ‖riemannZeta s₁‖ ≤ M₁ := by
      rw [← norm_div, show riemannZeta z / riemannZeta s₁ = riemannZeta z * (1 / riemannZeta s₁) by ring,
        norm_mul]
      calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₁‖
          ≤ (6 * (|γ| + 2)) * (2 / δ) :=
            mul_le_mul hz_strip hinv_s₁ (norm_nonneg _) (by positivity)
        _ = M₁ := by dsimp only [M₁]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₁_nz)).mp h1
  have hs₁_zeros : ∀ ρ ∈ Metric.closedBall s₁ (1 / 4), riemannZeta ρ = 0 → ρ.re ≤ s₁.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hs₁_re] at hgt; linarith) hρ0
  have hs_mem : s ∈ Metric.closedBall s₁ (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - s₁ = (((β - σ : ℝ) : ℂ)) := 𝓮           (by simp [s₁, β]) (by simp [s₁, γ])
    rw [hdiff, 𝒬                , 𝓪               , abs_of_neg (by linarith)]
    linarith
  have hlandau₁ := landau_negLogDeriv_le_one_zero (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM₁_ge1 hs₁_an hs₁_nz hs₁_bd hs₁_zeros hs_mem hz
  have hs₁_sub_s : s₁ - s = (((σ - β : ℝ) : ℂ)) := 𝓮           (by simp [s₁, β]) (by simp [s₁, γ])
  have hre_inv : (1 / (s₁ - s)).re = 1 / (σ - β) := by
    rw [hs₁_sub_s, ← 𝔀                 , ← 𝓭                 , 𝓀                ]
  have hre_err : (s₁ - s).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [hs₁_sub_s, 𝓀                , show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have hle : σ - β ≤ 1 / 4 := by dsimp only [σ]; linarith
    linarith
  have hbound₁ : (Stage3ZeroFreeRegion.negLogDerivZeta s₁).re ≤
      8 * 𝒜        M₁ + 1 - 1 / (σ - β) := by
    unfold Stage3ZeroFreeRegion.negLogDerivZeta
    rw [hre_inv] at hlandau₁
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at hlandau₁
    linarith
  
  set s₂ : ℂ := (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ)
  have hs₂_re : s₂.re = σ := by simp [s₂]
  have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
  have hs₂_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall s₂ (1 / 2)) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton (x := (1 : ℂ)))).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    intro h1
    rw [h1] at hz
    have him_diff := 𝒲                      (1 - s₂)
    rw [𝓏             , 𝓛             , hs₂_im] at him_diff
    have hge8 : 8 ≤ |0 - 2 * γ| := by
      rw [zero_sub, abs_neg, abs_mul, abs_of_pos two_pos]; linarith
    linarith
  have hs₂_nz : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re]; linarith)
  set M₂ : ℝ := 24 * (|γ| + 2) / δ
  have hM₂_ge1 : 1 ≤ M₂ := by
    dsimp only [M₂]
    rw [le_div_iff₀ hδ_pos]
    linarith [abs_nonneg γ]
  have hs₂_bd : ∀ z ∈ Metric.closedBall s₂ (1 / 2), ‖riemannZeta z‖ ≤ M₂ * ‖riemannZeta s₂‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := (abs_le.mp ((𝓃                      (z - s₂)).trans hz))
    have him_diff := (abs_le.mp ((𝒲                      (z - s₂)).trans hz))
    rw [𝓊             , hs₂_re] at hre_diff
    rw [𝓏             , hs₂_im] at him_diff
    have hz_re_lo : 1 / 2 ≤ z.re := by linarith
    have hz_re_hi : z.re ≤ 2 := by linarith
    have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos two_pos]
    have hz_im_lo : 1 ≤ |z.im| := by
      have htri : |2 * γ| ≤ |z.im| + |z.im - 2 * γ| := by
        have := abs_sub_le (2 * γ) z.im 0
        linarith [abs_sub_comm (2 * γ) z.im, show |2 * γ - 0| = |2 * γ| by simp,
          show |z.im - 0| = |z.im| by simp]
      linarith [(abs_le.mpr him_diff)]
    have hz_im_hi : |z.im| ≤ 2 * |γ| + 1 / 2 := by
      have htri : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by
        simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      linarith [(abs_le.mpr him_diff)]
    have hz_strip : ‖riemannZeta z‖ ≤ 12 * (|γ| + 2) := by
      have h := norm_riemannZeta_strip_le hz_re_lo hz_re_hi hz_im_lo
      linarith
    have hinv_s₂ : ‖1 / riemannZeta s₂‖ ≤ 2 / δ := by
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 (2 * γ)
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      have hle : σ / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact (h.2.1.trans h.2.2).trans hle
    have h1 : ‖riemannZeta z‖ / ‖riemannZeta s₂‖ ≤ M₂ := by
      rw [← norm_div, show riemannZeta z / riemannZeta s₂ = riemannZeta z * (1 / riemannZeta s₂) by ring,
        norm_mul]
      calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₂‖
          ≤ (12 * (|γ| + 2)) * (2 / δ) :=
            mul_le_mul hz_strip hinv_s₂ (norm_nonneg _) (by positivity)
        _ = M₂ := by dsimp only [M₂]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₂_nz)).mp h1
  have hs₂_zeros : ∀ ρ ∈ Metric.closedBall s₂ (1 / 4), riemannZeta ρ = 0 → ρ.re ≤ s₂.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re] at hgt; linarith) hρ0
  have hbound₂ : (Stage3ZeroFreeRegion.negLogDerivZeta s₂).re ≤ 8 * 𝒜        M₂ := by
    have h := landau_negLogDeriv_le (r := 1 / 4) (R := 1 / 2)
      (by norm_num) (by norm_num) hM₂_ge1 hs₂_an hs₂_nz hs₂_bd hs₂_zeros
    unfold Stage3ZeroFreeRegion.negLogDerivZeta
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at h
    exact h
  
  have hbound₀ : (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hσ_sub] at h
  
  have h341 := Stage3ZeroFreeRegion.three_four_one_zeta_re_nonneg hσ1 γ
  have h2it : (σ : ℂ) + 2 * I * (γ : ℂ) = s₂ := by dsimp only [s₂]; push_cast; ring
  rw [h2it] at h341
  
  have hM₁_le_M₂ : M₁ ≤ M₂ := by
    dsimp only [M₁, M₂]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg γ]) hδ_pos.le
  have hlogM₁ : 𝒜        M₁ ≤ 𝒜        M₂ := 𝒱               (by linarith) hM₁_le_M₂
  have hlogM₂ : 𝒜        M₂ ≤ 𝒜        (48000 : ℝ) + 2 * L := by
    have hL_le : L ≤ |γ| + 2 := (𝔃                          (by linarith [abs_nonneg γ])).trans (by linarith)
    have hM₂_le : M₂ ≤ 48000 * (|γ| + 2) ^ 2 := by
      have hM₂_eq : M₂ = 48000 * (|γ| + 2) * L := by
        dsimp only [M₂, δ]; field_simp [hL_pos.ne']; ring
      rw [hM₂_eq]
      nlinarith [abs_nonneg γ]
    calc 𝒜        M₂ ≤ 𝒜        (48000 * (|γ| + 2) ^ 2) := 𝒱               (by linarith) hM₂_le
      _ = 𝒜        (48000 : ℝ) + 𝒜        ((|γ| + 2) ^ 2) :=
          𝔷            (by norm_num) (by positivity)
      _ = 𝒜        (48000 : ℝ) + 2 * L := by rw [𝓩           ]; push_cast; rfl
  
  have herr_strict : 7 + 32 * 𝒜        M₁ + 8 * 𝒜        M₂ < 1 / (2 * δ) := by
    have h1000 : 1000 * L = 1 / (2 * δ) := by
      dsimp only [δ]; field_simp [hL_pos.ne']; ring
    have hcomb : 7 + 32 * 𝒜        M₁ + 8 * 𝒜        M₂ ≤ (87 + 40 * 𝒜        (48000 : ℝ)) * L := by
      nlinarith [hlogM₁, hlogM₂, hL_gt1, 𝓢               (by norm_num : (1 : ℝ) ≤ 48000)]
    have h2 : (87 + 40 * 𝒜        (48000 : ℝ)) * L < 1000 * L :=
      mul_lt_mul_of_pos_right numerical_dlvp_closing hL_pos
    linarith
  have hineq_strict : 4 / (σ - β) < 7 / (2 * δ) := by
    have h1 : 4 / (σ - β) < 3 / δ + 1 / (2 * δ) := by
      have h4 : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
      have h3 : 3 * (1 / δ) = 3 / δ := by ring
      linarith
    have h2 : 3 / δ + 1 / (2 * δ) = 7 / (2 * δ) := by field_simp [hδ_pos.ne']; ring
    linarith
  have hσβ_pos : 0 < σ - β := by linarith
  have hmul_strict : 8 * δ < 7 * (σ - β) := by
    have h := (div_lt_div_iff₀ hσβ_pos (by positivity : (0 : ℝ) < 2 * δ)).mp hineq_strict
    linarith
  have hβ_strict : β < 1 - δ / 7 := by dsimp only [σ] at hmul_strict; linarith
  have hδ7 : δ / 7 = 1 / (14000 * L) := by
    dsimp only [δ]; field_simp [hL_pos.ne']; ring
  linarith

theorem riemannZeta_zeroFree_bounded_im :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ s : ℂ, |s.im| ≤ 4 → 1 - ε₀ ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  set K : Set ℂ := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ 4}
  have hK_comp : IsCompact K := by
    have hsub : K = 𝓬.symm                        '' (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-4 : ℝ) 4) := by
      ext z
      simp only [K, 𝕣                , 𝕭            , 𝕯           , 𝕷          , abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by
          apply 𝓮           <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_Icc).image 𝓬.symm.continuous                       
  have hfin : (K ∩ riemannZetaZeros).Finite := hK_comp.inter_riemannZetaZeros_finite
  set F : Finset ℂ := hfin.toFinset
  
  have hall_pos : ∀ z ∈ F, 0 < 1 - z.re := by
    intro z hz
    have hmem : z ∈ K ∩ riemannZetaZeros := hfin.mem_toFinset.mp hz
    have hz0 : riemannZeta z = 0 := mem_riemannZetaZeros.mp hmem.2
    have hlt : z.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz0
    linarith
  by_cases hF : F.Nonempty
  · set m : ℝ := F.inf' hF (fun z => 1 - z.re)
    have hm_pos : 0 < m := (𝖙                  hF).mpr hall_pos
    refine ⟨min (1 / 4) (m / 2), by positivity, fun s him hre _ hz => ?_⟩
    have hlt1 : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz
    have hsK : s ∈ K := ⟨by linarith [min_le_left (1 / 4 : ℝ) (m / 2)], hlt1.le, him⟩
    have hsF : s ∈ F := hfin.mem_toFinset.mpr ⟨hsK, mem_riemannZetaZeros.mpr hz⟩
    have hm_le : m ≤ 1 - s.re := 𝖚              (fun z => 1 - z.re) hsF
    linarith [min_le_right (1 / 4 : ℝ) (m / 2)]
  · refine ⟨1 / 4, by norm_num, fun s him hre _ hz => ?_⟩
    have hlt1 : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz
    have hsK : s ∈ K := ⟨by linarith, hlt1.le, him⟩
    have hsF : s ∈ F := hfin.mem_toFinset.mpr ⟨hsK, mem_riemannZetaZeros.mpr hz⟩
    exact hF ⟨s, hsF⟩

theorem riemannZeta_deLaValleePoussin_zeroFree :
    ∃ c : ℝ, 0 < c ∧
      ∀ s : ℂ, 1 - c / 𝒜        (|s.im| + 2) ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  obtain ⟨ε₀, hε₀, hbdd⟩ := riemannZeta_zeroFree_bounded_im
  set c : ℝ := min (1 / 14000) (ε₀ * 𝒜        2)
  have hlog2 : 0 < 𝒜        2 := 𝓍            (by norm_num)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun s hre hs1 => ?_⟩
  have hlog_ge : 𝒜        2 ≤ 𝒜        (|s.im| + 2) :=
    𝒱               (by norm_num) (by linarith [abs_nonneg s.im])
  have hlog_pos : 0 < 𝒜        (|s.im| + 2) := lt_of_lt_of_le hlog2 hlog_ge
  by_cases him : 4 ≤ |s.im|
  · refine riemannZeta_zeroFree_large_im him ?_
    have hc1 : c ≤ 1 / 14000 := min_le_left _ _
    have hdiv : c / 𝒜        (|s.im| + 2) ≤ 1 / (14000 * 𝒜        (|s.im| + 2)) := by
      have h1 := div_le_div_of_nonneg_right hc1 hlog_pos.le
      linarith [show (1 / 14000 : ℝ) / 𝒜        (|s.im| + 2) =
          1 / (14000 * 𝒜        (|s.im| + 2)) by ring]
    linarith
  · push Not at him
    refine hbdd s him.le ?_ hs1
    have hc2 : c ≤ ε₀ * 𝒜        2 := min_le_right _ _
    have hdiv : c / 𝒜        (|s.im| + 2) ≤ ε₀ := by
      rw [div_le_iff₀ hlog_pos]
      exact hc2.trans (mul_le_mul_of_nonneg_left hlog_ge hε₀.le)
    linarith

end RHDirect.Stage5ZetaZeroFree

end

/- ## From RHDirect/Stage6EffectivePNT.lean -/
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage6EffectivePNT

def zetaReg (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))

def negLogDerivZetaReg (z : ℂ) : ℂ :=
  -deriv zetaReg z / zetaReg z

theorem zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]

theorem zetaReg_eq_mul_riemannZeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    zetaReg z = (z - 1) * riemannZeta z := by
  unfold zetaReg
  rw [← Stage5ZetaZeroFree.riemannZeta_sub_pole_eq_eulerMaclaurin hz hz1]
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hne]
  ring

theorem differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re} := by
  have hE_meas : Measurable (fun t : ℝ => -((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) :=
    (𝓁.comp                         Stage5ZetaZeroFree.measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t →
      ‖-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, 𝓶             , mul_one]
    exact Stage5ZetaZeroFree.norm_fractNat_le_one (zero_le_one.trans ht)
  have hH_an := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
  have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ),
        (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
      fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    funext z
    have hneg : (fun t : ℝ => (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t; ring
    rw [hneg, integral_neg]; ring
  rw [hEq] at hH_an
  have hH_diff : DifferentiableOn ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) {z : ℂ | 0 < z.re} :=
    hH_an.differentiableOn
  unfold zetaReg
  exact (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul hH_diff)

theorem negLogDerivZetaReg_eq_sub_pole {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hnz : riemannZeta z ≠ 0) :
    negLogDerivZetaReg z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const 𝒹                    ).sdiff isClosed_singleton
  have hev : zetaReg =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hz, hz1⟩] with w hw
    exact zetaReg_eq_mul_riemannZeta hw.1 hw.2
  have hdz : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  have hderiv_eq : deriv zetaReg z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [hev.deriv_eq, hdz.deriv, one_mul]
  unfold negLogDerivZetaReg
  rw [hderiv_eq, zetaReg_eq_mul_riemannZeta hz hz1]
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hsub_ne, hnz]
  ring

theorem isOpen_re_pos_zetaReg_ne_zero :
    IsOpen {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const 𝒹                    
  have hcont : ContinuousOn zetaReg {z : ℂ | 0 < z.re} := differentiableOn_zetaReg.continuousOn
  have hset : {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} =
      {z : ℂ | 0 < z.re} ∩ zetaReg ⁻¹' ({(0 : ℂ)}ᶜ) := by
    ext z; simp
  rw [hset]
  exact hcont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl

theorem differentiableOn_negLogDerivZetaReg :
    DifferentiableOn ℂ negLogDerivZetaReg {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
  have hU := isOpen_re_pos_zetaReg_ne_zero
  have hsub : {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} ⊆ {z : ℂ | 0 < z.re} := fun _ hz => hz.1
  have hdiff : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} :=
    differentiableOn_zetaReg.mono hsub
  unfold negLogDerivZetaReg
  exact (hdiff.deriv hU).neg.div hdiff fun _ hz => hz.2

set_option maxHeartbeats 2000000 in
theorem negLogDerivZeta_zeroFree_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ s : ℂ, 1 - c₁ / 𝒜        (|s.im| + 2) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
        ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C₁ * (𝒜        (|s.im| + 2)) ^ 2 := by
  obtain ⟨c₀, hc₀_pos, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  set c : ℝ := min c₀ (1 / 4) with hc_def
  have hc_pos : 0 < c := lt_min hc₀_pos (by norm_num)
  have hc_le_c₀ : c ≤ c₀ := min_le_left _ _
  have hc_le_qtr : c ≤ 1 / 4 := min_le_right _ _
  set c₁ : ℝ := c / 16 with hc₁_def
  have hc₁_pos : 0 < c₁ := by positivity
  set C_right : ℝ := 1 / c₁ + 1
  set C_left : ℝ := (16 / c) * (𝒜        (112 / c) + 2)
  have h112_gt1 : (1 : ℝ) < 112 / c := by
    rw [one_lt_div hc_pos]; linarith
  have hC_left_pos : 0 < C_left := by
    have hlog_pos : 0 < 𝒜        (112 / c) := 𝓍            h112_gt1
    positivity
  set C₁ : ℝ := max C_right C_left
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC_left_pos (le_max_right _ _)
  refine ⟨c₁, hc₁_pos, C₁, hC₁_pos, fun s hre_lo hre_hi him => ?_⟩
  set t : ℝ := s.im
  set L : ℝ := 𝒜        (|t| + 2) with hL_def
  have ht2_ge3 : (3 : ℝ) ≤ |t| + 2 := by linarith
  have ht2_pos : 0 < |t| + 2 := by linarith
  have hL_gt1 : 1 < L := by
    have h3 : 𝒦        1 < |t| + 2 := by linarith [𝔜                 ]
    exact (𝓵            1).symm.trans_lt (𝕨               (𝓗            1) h3)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  by_cases hright : 1 + c₁ / L ≤ s.re
  · 
    have hs_re_gt1 : 1 < s.re := by
      have : 0 < c₁ / L := div_pos hc₁_pos hL_pos
      linarith
    have hs_eq : s = (s.re : ℂ) + I * (t : ℂ) := by
      apply 𝓮           <;> simp [t]
    have hbd := Stage5ZetaZeroFree.norm_negLogDerivZeta_of_one_lt_re hs_re_gt1 t
    have hnorm_le : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + 1 := by
      have h1 := hbd.1.trans hbd.2
      unfold Stage3ZeroFreeRegion.negLogDerivZeta at h1
      rwa [← hs_eq] at h1
    have hinv_le : 1 / (s.re - 1) ≤ L / c₁ := by
      rw [div_le_div_iff₀ (by linarith) hc₁_pos, one_mul]
      have h1 : c₁ / L ≤ s.re - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      rw [div_mul_cancel₀ _ hL_pos.ne'] at h2
      linarith
    have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
    have h1_le_L2 : 1 ≤ L ^ 2 := by nlinarith
    have hC_right_le : C_right ≤ C₁ := le_max_left _ _
    calc ‖-deriv riemannZeta s / riemannZeta s‖
        ≤ 1 / (s.re - 1) + 1 := hnorm_le
      _ ≤ (1 / c₁) * L + 1 := by linarith [show L / c₁ = (1 / c₁) * L by ring]
      _ ≤ (1 / c₁) * L ^ 2 + 1 * L ^ 2 := by
          have h1 : (1 / c₁) * L ≤ (1 / c₁) * L ^ 2 :=
            mul_le_mul_of_nonneg_left hL_le_L2 (by positivity)
          linarith
      _ = C_right * L ^ 2 := by dsimp only [C_right]; ring
      _ ≤ C₁ * L ^ 2 := mul_le_mul_of_nonneg_right hC_right_le (sq_nonneg L)
  · 
    push Not at hright
    set η : ℝ := c / (8 * L) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 32 := by
      dsimp only [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set R_open : ℝ := 5 * η
    set R : ℝ := 4 * η
    set r : ℝ := 2 * η
    have hR_open_pos : 0 < R_open := by positivity
    have hR_pos : 0 < R := by positivity
    have hrR : r < R := by dsimp only [r, R]; linarith
    set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + I * (t : ℂ) with hs₀_def
    have hs₀_re : s₀.re = 1 + η := by simp [s₀]
    have hs₀_im : s₀.im = t := by simp [s₀]
    
    have hball_ne1 : ∀ z ∈ Metric.ball s₀ R_open, z ≠ 1 := by
      intro z hz h1
      subst h1
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have him_diff := (𝒲                      ((1 : ℂ) - s₀)).trans_lt hz
      rw [𝓏             , 𝓛             , hs₀_im, zero_sub, abs_neg] at him_diff
      have hR_lt : R_open < 1 := by dsimp only [R_open]; linarith
      linarith
    have hball_nz : ∀ z ∈ Metric.ball s₀ R_open, riemannZeta z ≠ 0 := by
      intro z hz
      have hz1 : z ≠ 1 := hball_ne1 z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_diff := abs_le.mp ((𝓃                      (z - s₀)).trans hz.le)
      have him_diff := abs_le.mp ((𝒲                      (z - s₀)).trans hz.le)
      rw [𝓊             , hs₀_re] at hre_diff
      rw [𝓏             , hs₀_im] at him_diff
      have hz_im_le : |z.im| ≤ |t| + 1 / 2 := by
        have htri : |z.im| ≤ |t| + |z.im - t| := by
          simpa [add_sub_cancel] using abs_add_le t (z.im - t)
        have hR_le_half : R_open ≤ 1 / 2 := by dsimp only [R_open]; linarith
        linarith [abs_le.mpr him_diff]
      have hlog_le : 𝒜        (|z.im| + 2) ≤ 2 * L := by
        have hsq : |z.im| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith
        have h1 := 𝒱               (by linarith [abs_nonneg z.im]) hsq
        rw [𝓩           ] at h1
        simpa [L] using h1
      have hlogz_pos : 0 < 𝒜        (|z.im| + 2) :=
        𝓍            (by linarith [abs_nonneg z.im])
      have hdiv_ge : c / (2 * L) ≤ c₀ / 𝒜        (|z.im| + 2) := by
        calc c / (2 * L) ≤ c / 𝒜        (|z.im| + 2) :=
              div_le_div_of_nonneg_left hc_pos.le hlogz_pos hlog_le
          _ ≤ c₀ / 𝒜        (|z.im| + 2) :=
              div_le_div_of_nonneg_right hc_le_c₀ hlogz_pos.le
      have h4η : 4 * η = c / (2 * L) := by dsimp only [η]; ring
      have hz_re_ge : 1 - c₀ / 𝒜        (|z.im| + 2) ≤ z.re := by
        dsimp only [R_open] at hre_diff
        linarith
      exact hzf₀ z hz_re_ge hz1
    have hball_diff : DifferentiableOn ℂ riemannZeta (Metric.ball s₀ R_open) := fun z hz =>
      (differentiableAt_riemannZeta (hball_ne1 z hz)).differentiableWithinAt
    
    obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
      Stage5ZetaZeroFree.exists_holomorphic_log_ball hR_open_pos hball_diff hball_nz
    have hcb_sub : Metric.closedBall s₀ R ⊆ Metric.ball s₀ R_open :=
      Metric.closedBall_subset_ball (by dsimp only [R, R_open]; linarith)
    have hLog_diff_cb : DifferentiableOn ℂ Log (Metric.closedBall s₀ R) := fun z hz =>
      (hLog_d z (hcb_sub hz)).differentiableAt.differentiableWithinAt
    
    set M : ℝ := (𝒜        (112 / c) + 2) * L with hM_def
    have hLog_re_le : ∀ z ∈ Metric.closedBall s₀ R, (Log z).re ≤ M := by
      intro z hz
      have hz_ball : z ∈ Metric.ball s₀ R_open := hcb_sub hz
      have hz1 : z ≠ 1 := hball_ne1 z hz_ball
      have hznz : riemannZeta z ≠ 0 := hball_nz z hz_ball
      have hs₀_nz : riemannZeta s₀ ≠ 0 := hball_nz s₀ (Metric.mem_ball_self hR_open_pos)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre_diff := abs_le.mp ((𝓃                      (z - s₀)).trans hz)
      have him_diff := abs_le.mp ((𝒲                      (z - s₀)).trans hz)
      rw [𝓊             , hs₀_re] at hre_diff
      rw [𝓏             , hs₀_im] at him_diff
      have hR_le_8 : R ≤ 1 / 8 := by dsimp only [R]; linarith
      have hz_re_lo : 1 / 2 ≤ z.re := by linarith
      have hz_re_hi : z.re ≤ 2 := by linarith
      have hz_im_lo : 1 / 2 ≤ |z.im| := by
        have htri : |t| ≤ |z.im| + |z.im - t| := by
          have := abs_sub_le t z.im 0
          linarith [abs_sub_comm t z.im, show |t - 0| = |t| by simp, show |z.im - 0| = |z.im| by simp]
        linarith [abs_le.mpr him_diff]
      have hz_im_hi : |z.im| ≤ |t| + 1 / 8 := by
        have htri : |z.im| ≤ |t| + |z.im - t| := by
          simpa [add_sub_cancel] using abs_add_le t (z.im - t)
        linarith [abs_le.mpr him_diff]
      have hz_bd : ‖riemannZeta z‖ ≤ 7 * (|t| + 2) := by
        have h1 := Stage5ZetaZeroFree.norm_riemannZeta_le_of_re_pos (by linarith : 0 < z.re) hz1
        have hsub_ge : 1 / 2 ≤ ‖z - 1‖ := by
          have := 𝒲                      (z - 1)
          simp only [𝓏             , 𝓛             , sub_zero] at this
          linarith
        have hinv_le : 1 / ‖z - 1‖ ≤ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < ‖z - 1‖)]; linarith
        have hnorm_z : ‖z‖ ≤ 2 * (|t| + 2) := by
          have := 𝔘                                 z
          rw [abs_of_pos (by linarith : 0 < z.re)] at this
          linarith
        have hdiv_le : ‖z‖ / z.re ≤ 4 * (|t| + 2) := by
          rw [div_le_iff₀ (by linarith : 0 < z.re)]
          nlinarith
        linarith
      have hinv_s₀ : ‖1 / riemannZeta s₀‖ ≤ 16 * L / c := by
        have h := Stage5ZetaZeroFree.norm_riemannZeta_and_inv_of_one_lt_re (by linarith : 1 < 1 + η) t
        have h1 := h.2.1.trans h.2.2
        have hsub : (1 + η) - 1 = η := by ring
        rw [hsub] at h1
        have hs₀_eq' : ((1 + η : ℝ) : ℂ) + I * (t : ℂ) = s₀ := rfl
        rw [hs₀_eq'] at h1
        have h2 : (1 + η) / η ≤ 2 / η := div_le_div_of_nonneg_right (by linarith) hη_pos.le
        have h3 : 2 / η = 16 * L / c := by dsimp only [η]; field_simp [hc_pos.ne', hL_pos.ne']; ring
        linarith
      have hratio_le : ‖riemannZeta z / riemannZeta s₀‖ ≤ (112 / c) * (|t| + 2) ^ 2 := by
        have hL_le_t2 : L ≤ |t| + 2 :=
          (𝔃                          ht2_pos).trans (by linarith)
        rw [show riemannZeta z / riemannZeta s₀ = riemannZeta z * (1 / riemannZeta s₀) by ring,
          norm_mul]
        calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₀‖
            ≤ (7 * (|t| + 2)) * (16 * L / c) :=
              mul_le_mul hz_bd hinv_s₀ (norm_nonneg _) (by positivity)
          _ = (112 / c) * ((|t| + 2) * L) := by ring
          _ ≤ (112 / c) * ((|t| + 2) * (|t| + 2)) := by
              gcongr
          _ = (112 / c) * (|t| + 2) ^ 2 := by ring
      have hre_eq : (Log z).re = 𝒜        ‖riemannZeta z / riemannZeta s₀‖ := by
        have hexp : 𝒦        (Log z).re = ‖riemannZeta z / riemannZeta s₀‖ := by
          rw [← 𝕘               , hLog_exp z hz_ball]
        rw [← hexp, 𝓵           ]
      have hratio_pos : 0 < ‖riemannZeta z / riemannZeta s₀‖ :=
        norm_pos_iff.mpr (div_ne_zero hznz hs₀_nz)
      rw [hre_eq]
      calc 𝒜        ‖riemannZeta z / riemannZeta s₀‖
          ≤ 𝒜        ((112 / c) * (|t| + 2) ^ 2) := 𝒱               hratio_pos hratio_le
        _ = 𝒜        (112 / c) + 𝒜        ((|t| + 2) ^ 2) :=
            𝔷            (by positivity) (by positivity)
        _ = 𝒜        (112 / c) + 2 * L := by rw [𝓩           ]; push_cast; rfl
        _ ≤ (𝒜        (112 / c) + 2) * L := by
            nlinarith [𝓍            h112_gt1]
    
    have hs_dist : ‖s - s₀‖ ≤ r := by
      have hdiff : s - s₀ = (((s.re - (1 + η) : ℝ) : ℂ)) :=
        𝓮           (by simp [s₀]) (by simp [s₀, t])
      rw [hdiff, 𝒬                , 𝓪               , abs_le]
      have hc₁_eq : c₁ / L = η / 2 := by dsimp only [c₁, η]; ring
      dsimp only [r]
      constructor <;> linarith
    have hbc := Stage5ZetaZeroFree.borelCaratheodory_deriv_le hR_pos hrR hLog_diff_cb hLog_re_le hs_dist
    have hs_ball : s ∈ Metric.ball s₀ R_open :=
      hcb_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hs_dist.trans hrR.le))
    rw [(hLog_d s hs_ball).deriv, hLog0, 𝔏              , sub_zero] at hbc
    have hcoeff : 2 * R / (R - r) ^ 2 = 16 * L / c := by
      dsimp only [R, r, η]
      field_simp [hc_pos.ne', hL_pos.ne']
      ring
    rw [hcoeff] at hbc
    have hneg_norm : ‖-deriv riemannZeta s / riemannZeta s‖ = ‖deriv riemannZeta s / riemannZeta s‖ := by
      rw [neg_div, norm_neg]
    rw [hneg_norm]
    calc ‖deriv riemannZeta s / riemannZeta s‖
        ≤ (16 * L / c) * M := hbc
      _ = C_left * L ^ 2 := by dsimp only [C_left, M]; ring
      _ ≤ C₁ * L ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L)

theorem negLogDerivZeta_sub_pole_bounded_near_one :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      (∀ s : ℂ, 1 - c₂ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 →
        zetaReg s ≠ 0 ∧ ‖negLogDerivZetaReg s‖ ≤ C₂) ∧
      (∀ s : ℂ, 1 - c₂ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 → s ≠ 1 →
        ‖(-deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)‖ ≤ C₂) := by
  obtain ⟨c₀, hc₀_pos, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  have hlog3_pos : 0 < 𝒜        3 := 𝓍            (by norm_num)
  set c₂ : ℝ := min (1 / 4) (c₀ / (2 * 𝒜        3)) with hc₂_def
  have hc₂_pos : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hc₂_le_qtr : c₂ ≤ 1 / 4 := min_le_left _ _
  have hc₂_le_log : c₂ ≤ c₀ / (2 * 𝒜        3) := min_le_right _ _
  set K : Set ℂ := {z : ℂ | 1 - c₂ ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1}
  have hK_comp : IsCompact K := by
    have hsub : K = 𝓬.symm                        '' (Set.Icc (1 - c₂) 2 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext z
      simp only [K, 𝕣                , 𝕭            , 𝕯           , 𝕷          , abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, 𝓮           (by simp) (by simp)⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_Icc).image 𝓬.symm.continuous                       
  have hK_sub : K ⊆ {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
    intro z hz
    have hz_re : 0 < z.re := by linarith [hz.1]
    refine ⟨hz_re, ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [zetaReg_one]; exact one_ne_zero
    · rw [zetaReg_eq_mul_riemannZeta hz_re hz1]
      refine mul_ne_zero (sub_ne_zero.mpr hz1) ?_
      have hlog_le : 𝒜        (|z.im| + 2) ≤ 𝒜        3 :=
        𝒱               (by linarith [abs_nonneg z.im]) (by linarith [hz.2.2])
      have hlog_pos : 0 < 𝒜        (|z.im| + 2) :=
        𝓍            (by linarith [abs_nonneg z.im])
      have hdiv : c₂ ≤ c₀ / 𝒜        (|z.im| + 2) := by
        calc c₂ ≤ c₀ / (2 * 𝒜        3) := hc₂_le_log
          _ ≤ c₀ / 𝒜        3 := div_le_div_of_nonneg_left hc₀_pos.le hlog3_pos (by linarith)
          _ ≤ c₀ / 𝒜        (|z.im| + 2) := div_le_div_of_nonneg_left hc₀_pos.le hlog_pos hlog_le
      exact hzf₀ z (by linarith [hz.1]) hz1
  have hcont_K : ContinuousOn negLogDerivZetaReg K :=
    (differentiableOn_negLogDerivZetaReg.mono hK_sub).continuousOn
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_K
  set C₂ : ℝ := max M 1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c₂, hc₂_pos, C₂, hC₂_pos, ?_, ?_⟩
  · intro s hlo hhi him
    have hsK : s ∈ K := ⟨hlo, hhi, him⟩
    exact ⟨(hK_sub hsK).2, (hM s hsK).trans (le_max_left _ _)⟩
  · intro s hlo hhi him hs1
    have hsK : s ∈ K := ⟨hlo, hhi, him⟩
    have hs_re : 0 < s.re := (hK_sub hsK).1
    have hsnz : riemannZeta s ≠ 0 := by
      have hreg := (hK_sub hsK).2
      rw [zetaReg_eq_mul_riemannZeta hs_re hs1] at hreg
      exact (mul_ne_zero_iff.mp hreg).2
    rw [← negLogDerivZetaReg_eq_sub_pole hs_re hs1 hsnz]
    exact (hM s hsK).trans (le_max_left _ _)

def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒻            (⌊x⌋₊ + 1), Λ n * max (x - (n : ℝ)) 0

theorem psi1_nonneg (x : ℝ) : 0 ≤ psi1 x :=
  𝔞                 fun _ _ => mul_nonneg 𝒢                                     (le_max_right _ _)

theorem psi1_eq_psi1Char_one (x : ℝ) :
    (psi1 x : ℂ) = Stage4ExplicitFormula.psi1Char (1 : DirichletCharacter ℂ 1) x := by
  unfold psi1 Stage4ExplicitFormula.psi1Char
  rw [𝕃                 ]
  refine 𝓠                rfl fun n _ => ?_
  rw [Stage2DirichletAP.principal_char_apply_nat (q := 1) n]
  simp

lemma negLogDerivL_one_eq_negLogDerivZeta (s : ℂ) :
    Stage3ZeroFreeRegion.negLogDerivL (1 : DirichletCharacter ℂ 1) s =
      Stage3ZeroFreeRegion.negLogDerivZeta s := by
  unfold Stage3ZeroFreeRegion.negLogDerivL Stage3ZeroFreeRegion.negLogDerivZeta
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  rw [hL]

set_option maxHeartbeats 2000000 in
theorem integral_boundary_rect_inv_sub_one {σ c T : ℝ} (hσ : σ < 1) (hc : 1 < c) (hT : 0 < T) :
    ((∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)) +
      I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) -
      I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * Real.pi * I := by
  set a : ℝ := c - 1
  set b : ℝ := 1 - σ
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  
  have hright : I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * I * (𝒷           (T / a) : ℂ) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_r : ℝ → ℂ := fun t =>
      ((𝒜        (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + I * (𝒷           (t / a) : ℂ)
    have hderiv : ∀ t ∈ 𝒶        (-T) T,
        HasDerivAt F_r (I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have hden_pos : 0 < a ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => 𝒜        (a ^ 2 + u ^ 2) / 2) (t / (a ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => a ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log hden_pos.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => 𝒷           (u / a)) (a / (a ^ 2 + t ^ 2)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / a) (1 / a) t := by
          simpa using (hasDerivAt_id t).div_const a
        refine (hlin.arctan).congr_deriv ?_
        field_simp [ha.ne', hden_pos.ne']
      have h3 := h1.ofReal_comp.add (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hca : (c : ℂ) + (t : ℂ) * I - 1 = (a : ℂ) + (t : ℂ) * I := by
        dsimp only [a]; push_cast; ring
      rw [hca]
      have hne1 : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg 𝒯          h0; simp at this; linarith
      have hdenC : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff hne1, ← mul_div_assoc, ← add_div, div_mul_eq_mul_div,
        div_eq_iff hdenC]
      linear_combination ((t : ℂ) * (a : ℂ)) * 𝔰           
    have hcont : ContinuousOn (fun t : ℝ => I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) (𝒶        (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg 𝒯          h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_r]
    have hneg_sq : (-T) ^ 2 = T ^ 2 := by ring
    have hneg_div : -T / a = -(T / a) := neg_div a T
    rw [hneg_sq, hneg_div, 𝔬              ]
    push_cast; ring
  
  have hleft : I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      -(2 * I * (𝒷           (T / b) : ℂ)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_l : ℝ → ℂ := fun t =>
      ((𝒜        (b ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) - I * (𝒷           (t / b) : ℂ)
    have hderiv : ∀ t ∈ 𝒶        (-T) T,
        HasDerivAt F_l (I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have hden_pos : 0 < b ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => 𝒜        (b ^ 2 + u ^ 2) / 2) (t / (b ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => b ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (b ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log hden_pos.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => 𝒷           (u / b)) (b / (b ^ 2 + t ^ 2)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / b) (1 / b) t := by
          simpa using (hasDerivAt_id t).div_const b
        refine (hlin.arctan).congr_deriv ?_
        field_simp [hb.ne', hden_pos.ne']
      have h3 := h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hσb : (σ : ℂ) + (t : ℂ) * I - 1 = -(b : ℂ) + (t : ℂ) * I := by
        dsimp only [b]; push_cast; ring
      rw [hσb]
      have hne1 : -(b : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg 𝒯          h0; simp at this; linarith
      have hdenC : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff hne1, ← mul_div_assoc, ← sub_div, div_mul_eq_mul_div,
        div_eq_iff hdenC]
      linear_combination (-(t : ℂ) * (b : ℂ)) * 𝔰           
    have hcont : ContinuousOn (fun t : ℝ => I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) (𝒶        (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg 𝒯          h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_l]
    have hneg_sq : (-T) ^ 2 = T ^ 2 := by ring
    have hneg_div : -T / b = -(T / b) := neg_div b T
    rw [hneg_sq, hneg_div, 𝔬              ]
    push_cast; ring
  
  have hhoriz : (∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) =
      2 * I * ((𝒷           (a / T) : ℂ) + (𝒷           (b / T) : ℂ)) := by
    have hcont_bot : ContinuousOn (fun u : ℝ => ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) (𝒶        σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg 𝓖          h0; simp at this; linarith
    have hcont_top : ContinuousOn (fun u : ℝ => ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) (𝒶        σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg 𝓖          h0; simp at this; linarith
    rw [← intervalIntegral.integral_sub hcont_bot.intervalIntegrable hcont_top.intervalIntegrable]
    set F_h : ℝ → ℂ := fun u => 2 * I * (𝒷           ((u - 1) / T) : ℂ)
    have hderiv : ∀ u ∈ 𝒶        σ c,
        HasDerivAt F_h (((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ - ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) u := by
      intro u _
      have hden_pos : 0 < (u - 1) ^ 2 + T ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => 𝒷           ((x - 1) / T))
          (T / ((u - 1) ^ 2 + T ^ 2)) u := by
        have hlin : HasDerivAt (fun x : ℝ => (x - 1) / T) (1 / T) u := by
          simpa using ((hasDerivAt_id u).sub_const 1).div_const T
        refine (hlin.arctan).congr_deriv ?_
        field_simp [hT.ne', hden_pos.ne']
        ring
      refine (h1.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
      have hne1 : (u : ℂ) + ((-T : ℝ) : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg 𝓖          h0; simp at this; linarith
      have hne2 : (u : ℂ) + (T : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg 𝓖          h0; simp at this; linarith
      have hprod : ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1) * ((u : ℂ) + (T : ℂ) * I - 1) =
          ((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2 := by
        push_cast
        linear_combination -((T : ℂ) ^ 2) * 𝔰           
      rw [inv_sub_inv hne1 hne2, hprod]
      push_cast
      rw [← mul_div_assoc]
      congr 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_bot.sub hcont_top).intervalIntegrable]
    dsimp only [F_h]
    have hσ1 : (σ - 1) / T = -(b / T) := by dsimp only [b]; ring
    have hc1 : (c - 1) / T = a / T := rfl
    rw [hc1, hσ1, 𝔬              ]
    push_cast; ring
  
  rw [hhoriz, hright, hleft]
  have hpi_a : 𝒷           (T / a) + 𝒷           (a / T) = Real.pi / 2 := by
    have h := 𝔾                      (div_pos hT ha)
    rw [inv_div] at h
    linarith
  have hpi_b : 𝒷           (T / b) + 𝒷           (b / T) = Real.pi / 2 := by
    have h := 𝔾                      (div_pos hT hb)
    rw [inv_div] at h
    linarith
  have hpiC : ((𝒷           (T / a) : ℂ) + (𝒷           (a / T) : ℂ)) +
      ((𝒷           (T / b) : ℂ) + (𝒷           (b / T) : ℂ)) = (Real.pi : ℂ) := by
    norm_cast
    linarith
  calc 2 * I * ((𝒷           (a / T) : ℂ) + (𝒷           (b / T) : ℂ)) +
          2 * I * (𝒷           (T / a) : ℂ) - -(2 * I * (𝒷           (T / b) : ℂ))
      = 2 * I * (((𝒷           (T / a) : ℂ) + (𝒷           (a / T) : ℂ)) +
          ((𝒷           (T / b) : ℂ) + (𝒷           (b / T) : ℂ))) := by ring
    _ = 2 * I * (Real.pi : ℂ) := by rw [hpiC]
    _ = 2 * Real.pi * I := by ring

set_option maxHeartbeats 2000000 in
theorem perron_contour_shift_psi1 {x σ c T : ℝ} (hx : 0 < x)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hc1 : 1 < c) (hT : 0 < T)
    (hzf : ∀ z : ℂ, σ ≤ z.re → z.re ≤ c → |z.im| ≤ T → z ≠ 1 → riemannZeta z ≠ 0) :
    let F : ℂ → ℂ := fun s =>
      Stage3ZeroFreeRegion.negLogDerivZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1))
    Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T -
        ((x : ℂ) ^ 2 / 2) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
      ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
      ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
  intro F
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set W : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))
  have hW_one : W 1 = (x : ℂ) ^ 2 / 2 := by
    dsimp only [W]
    rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, 𝖉                   ]
    ring
  have hW_diff : DifferentiableOn ℂ W {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs_re : 0 < s.re := hs
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s := by
      have hEq : (fun z : ℂ => (x : ℂ) ^ (z + 1)) =
          fun z : ℂ => cexp (𝔤           (x : ℂ) * (z + 1)) :=
        funext fun z => 𝒪                           hxC _
      rw [hEq]; fun_prop
    have hs0 : s ≠ 0 := fun h => by rw [h, 𝔏              ] at hs_re; exact lt_irrefl 0 hs_re
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg 𝒯          h; simp at this; linarith
    exact (hpow.div (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
      (mul_ne_zero hs0 hs1)).differentiableWithinAt
  set H₁ : ℂ → ℂ := fun s => negLogDerivZetaReg s * W s + dslope W 1 s
  
  set U : Set ℂ := {s : ℂ | 0 < s.re ∧ zetaReg s ≠ 0}
  have hrect_sub : 𝒶        σ c ×ℂ 𝒶        (-T) T ⊆ U := by
    intro z hz
    rw [𝓅                   , 𝒳              (by linarith : σ ≤ c),
      𝒳              (by linarith : -T ≤ T)] at hz
    have hz_re : 0 < z.re := lt_of_lt_of_le hσ0 hz.1.1
    refine ⟨hz_re, ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [zetaReg_one]; exact one_ne_zero
    · rw [zetaReg_eq_mul_riemannZeta hz_re hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1)
        (hzf z hz.1.1 hz.1.2 (abs_le.mpr hz.2) hz1)
  have hH₁_diff : DifferentiableOn ℂ H₁ (𝒶        σ c ×ℂ 𝒶        (-T) T) := by
    have hds_diff : DifferentiableOn ℂ (dslope W 1) {s : ℂ | 0 < s.re} :=
      (𝓴                              
        ((isOpen_lt continuous_const 𝒹                    ).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mpr hW_diff
    have h1 : DifferentiableOn ℂ H₁ U :=
      (differentiableOn_negLogDerivZetaReg.mul (hW_diff.mono fun _ h => h.1)).add
        (hds_diff.mono fun _ h => h.1)
    exact h1.mono hrect_sub
  
  set z₀ : ℂ := (σ : ℂ) + ((-T : ℝ) : ℂ) * I
  set w₀ : ℂ := (c : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = σ := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = c := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  have hcauchy := 𝖄                                                          H₁ z₀ w₀
    (by simpa [hz₀_re, hz₀_im, hw₀_re, hw₀_im] using hH₁_diff)
  simp only [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hcauchy
  
  have hdecomp : ∀ s ∈ U, s ≠ 1 → F s = H₁ s + ((x : ℂ) ^ 2 / 2) * (s - 1)⁻¹ := by
    intro s hs hs1
    have hsnz : riemannZeta s ≠ 0 := by
      have hreg := hs.2
      rw [zetaReg_eq_mul_riemannZeta hs.1 hs1] at hreg
      exact (mul_ne_zero_iff.mp hreg).2
    have hreg_eq := negLogDerivZetaReg_eq_sub_pole hs.1 hs1 hsnz
    dsimp only [F, H₁, Stage3ZeroFreeRegion.negLogDerivZeta]
    rw [hreg_eq, dslope_of_ne W hs1, slope_def_field, hW_one]
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    dsimp only [W]
    field_simp [hsub_ne]
    ring
  
  have hH₁_cont : ContinuousOn H₁ (𝒶        σ c ×ℂ 𝒶        (-T) T) := hH₁_diff.continuousOn
  have hbot_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) volume σ c := by
    refine (hH₁_cont.comp (by fun_prop) fun u hu => ?_).intervalIntegrable
    rw [𝓅                   ]; simp [hu, 𝔊                ]
  have htop_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + (T : ℂ) * I)) volume σ c := by
    refine (hH₁_cont.comp (by fun_prop) fun u hu => ?_).intervalIntegrable
    rw [𝓅                   ]; simp [hu, 𝔄                 ]
  have hright_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((c : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine (hH₁_cont.comp (by fun_prop) fun t ht => ?_).intervalIntegrable
    rw [𝓅                   ]; simp [ht, 𝔄                 ]
  have hleft_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((σ : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine (hH₁_cont.comp (by fun_prop) fun t ht => ?_).intervalIntegrable
    rw [𝓅                   ]; simp [ht, 𝔊                ]
  have hbot_inv : IntervalIntegrable (fun u : ℝ => ((x : ℂ) ^ 2 / 2) * ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹)
      volume σ c :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
      have := congrArg 𝓖          h0; simp at this; linarith)).intervalIntegrable
  have htop_inv : IntervalIntegrable (fun u : ℝ => ((x : ℂ) ^ 2 / 2) * ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)
      volume σ c :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
      have := congrArg 𝓖          h0; simp at this; linarith)).intervalIntegrable
  have hright_inv : IntervalIntegrable (fun t : ℝ => ((x : ℂ) ^ 2 / 2) * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹)
      volume (-T) T :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
      have := congrArg 𝒯          h0; simp at this; linarith)).intervalIntegrable
  have hleft_inv : IntervalIntegrable (fun t : ℝ => ((x : ℂ) ^ 2 / 2) * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹)
      volume (-T) T :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
      have := congrArg 𝒯          h0; simp at this; linarith)).intervalIntegrable
  
  have hbot_F : ∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) =
      (∫ u in σ..c, H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hbot_H₁ hbot_inv]
    refine intervalIntegral.integral_congr fun u hu => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [𝓅                   ]; simp [hu, 𝔊                ]
    · have := congrArg 𝓖          h1; simp at this; linarith
  have htop_F : ∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I) =
      (∫ u in σ..c, H₁ ((u : ℂ) + (T : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add htop_H₁ htop_inv]
    refine intervalIntegral.integral_congr fun u hu => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [𝓅                   ]; simp [hu, 𝔄                 ]
    · have := congrArg 𝓖          h1; simp at this; linarith
  have hright_F : ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H₁ ((c : ℂ) + (t : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hright_H₁ hright_inv]
    refine intervalIntegral.integral_congr fun t ht => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [𝓅                   ]; simp [ht, 𝔄                 ]
    · have := congrArg 𝒯          h1; simp at this; linarith
  have hleft_F : ∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H₁ ((σ : ℂ) + (t : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hleft_H₁ hleft_inv]
    refine intervalIntegral.integral_congr fun t ht => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [𝓅                   ]; simp [ht, 𝔊                ]
    · have := congrArg 𝒯          h1; simp at this; linarith
  
  have hres := integral_boundary_rect_inv_sub_one hσ1 hc1 hT
  have hrect_F :
      ((∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I))) +
      I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) =
      (2 * Real.pi * I) * ((x : ℂ) ^ 2 / 2) := by
    rw [hbot_F, htop_F, hright_F, hleft_F]
    simp only [smul_eq_mul] at hcauchy hres
    linear_combination hcauchy + ((x : ℂ) ^ 2 / 2) * hres
  
  have htrunc_eq :
      Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) := by
    unfold Stage4ExplicitFormula.truncatedPerronPsi1
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [F]
    rw [negLogDerivL_one_eq_negLogDerivZeta, mul_comm I (t : ℂ)]
    have hadd : (c : ℂ) + 1 + (t : ℂ) * I = (c : ℂ) + (t : ℂ) * I + 1 := by ring
    rw [hadd]
  rw [htrunc_eq]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2piI_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    have : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    exact mul_ne_zero h2pi_ne hI_ne
  
  apply mul_left_cancel₀ h2piI_ne
  have h2pi_cast : (2 * Real.pi * I : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ = I := by
    have : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, mul_comm _ I, mul_assoc, mul_inv_cancel₀ h2pi_ne, mul_one]
  calc (2 * Real.pi * I : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) - (x : ℂ) ^ 2 / 2)
      = I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) - (2 * Real.pi * I : ℂ) * ((x : ℂ) ^ 2 / 2) := by
        rw [mul_sub, ← mul_assoc, h2pi_cast]
    _ = I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
        (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
        (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
        linear_combination hrect_F
    _ = (2 * Real.pi * I : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
          (2 * Real.pi * I : ℂ)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
          (2 * Real.pi * I : ℂ)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) := by
        rw [mul_sub, mul_add, ← mul_assoc, h2pi_cast, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ h2piI_ne, one_mul, one_mul]

private lemma mul_exp_neg_le_one (u : ℝ) : u * 𝒦        (-u) ≤ 1 := by
  have h1 : u ≤ 𝒦        u := by linarith [ċ                   u]
  rw [𝔸           , ← div_eq_mul_inv]
  exact (div_le_one (𝓗            u)).mpr h1

private lemma sq_mul_exp_neg_two_le_one {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * 𝒦        (-2 * u) ≤ 1 := by
  have h1 := mul_exp_neg_le_one u
  have h2 : u ^ 2 * 𝒦        (-2 * u) = (u * 𝒦        (-u)) ^ 2 := by
    rw [mul_pow, ← 𝔎               ]; congr 2; push_cast; ring
  rw [h2]
  nlinarith [mul_nonneg hu (𝓗            (-u)).le]

set_option maxHeartbeats 2000000 in
theorem effective_pnt_psi1 :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |psi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * 𝒦        (-c * 𝒞         (𝒜        x)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := negLogDerivZeta_zeroFree_bound
  obtain ⟨c₂, hc₂, C₂, hC₂, hbd₂, hbd₂'⟩ := negLogDerivZeta_sub_pole_bounded_near_one
  obtain ⟨c₀, hc₀, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  have hlog2_pos : 0 < 𝒜        2 := 𝓍            (by norm_num)
  
  set c_star : ℝ := min (min c₀ c₁) (min (c₂ * 𝒜        2) (1 / 4)) with hc_star_def
  have hc_star_pos : 0 < c_star := by positivity
  have hc_star_le_c₀ : c_star ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_star_le_c₁ : c_star ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_star_le_c₂ : c_star ≤ c₂ * 𝒜        2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_star_le_qtr : c_star ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  
  set α : ℝ := 𝒞         (c_star / 2) with hα_def
  have hα_pos : 0 < α := 𝔱.mpr             (by positivity)
  have hα_sq : α ^ 2 = c_star / 2 := 𝔁            (by positivity)
  set c_fin : ℝ := α / 2 with hc_fin_def
  have hc_fin_pos : 0 < c_fin := by positivity
  
  set x₀ : ℝ := max 2 (𝒦        (1 / α ^ 2)) with hx₀_def
  have hx₀_ge2 : 2 ≤ x₀ := le_max_left _ _
  
  set K_left : ℝ := C₁ + 2 * (C₂ + 1 / c_star)
  have hK_left_pos : 0 < K_left := by positivity
  set K_large : ℝ :=
    (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) * (16 / α ^ 2)
  have hK_large_pos : 0 < K_large := by positivity
  
  have hlarge : ∀ x : ℝ, x₀ ≤ x →
      |psi1 x - x ^ 2 / 2| ≤ K_large * x ^ 2 * 𝒦        (-c_fin * 𝒞         (𝒜        x)) := by
    intro x hx
    have hx2 : 2 ≤ x := hx₀_ge2.trans hx
    have hx0 : 0 < x := by linarith
    set Lx : ℝ := 𝒜        x with hLx_def
    have hLx_ge_log2 : 𝒜        2 ≤ Lx := 𝒱               (by norm_num) hx2
    have hLx_pos : 0 < Lx := hlog2_pos.trans_le hLx_ge_log2
    have hLx_ge_inv : 1 / α ^ 2 ≤ Lx := by
      have hexp : 𝒦        (1 / α ^ 2) ≤ x := (le_max_right _ _).trans hx
      exact (𝓵            (1 / α ^ 2)).symm.trans_le (𝒱               (𝓗            _) hexp)
    have hα_sqrt_ge1 : 1 ≤ α * 𝒞         Lx := by
      have hsq : 1 ^ 2 ≤ (α * 𝒞         Lx) ^ 2 := by
        rw [mul_pow, 𝔁            hLx_pos.le, one_pow]
        have h := mul_le_mul_of_nonneg_left hLx_ge_inv (sq_nonneg α)
        rwa [mul_one_div_cancel (sq_pos_of_pos hα_pos).ne'] at h
      nlinarith [mul_nonneg hα_pos.le (𝔩                Lx)]
    set T : ℝ := 𝒦        (α * 𝒞         Lx) with hT_def
    have hT_pos : 0 < T := 𝓗            _
    have hT_ge_e : 𝒦        1 ≤ T := 𝓣.mpr               hα_sqrt_ge1
    have hT_ge2 : 2 ≤ T := by linarith [Ć                 ]
    have hlogT : 𝒜        T = α * 𝒞         Lx := 𝓵            _
    set LT : ℝ := 𝒜        (T + 2) with hLT_def
    have hLT_ge1 : 1 ≤ LT := by
      have h : 𝒦        1 ≤ T + 2 := by linarith
      exact (𝓵            1).symm.trans_le (𝒱               (𝓗            1) h)
    have hLT_pos : 0 < LT := zero_lt_one.trans_le hLT_ge1
    have hLT_le : LT ≤ 2 * (α * 𝒞         Lx) := by
      have hle2T : T + 2 ≤ 2 * T := by linarith
      have h1 : LT ≤ 𝒜        (2 * T) := 𝒱               (by linarith) hle2T
      rw [𝔷            (by norm_num) hT_pos.ne', hlogT] at h1
      have hlog2_le1 : 𝒜        2 ≤ 1 := by linarith [𝔂                 ]
      linarith
    
    set c : ℝ := 1 + 1 / (2 * Lx) with hc_def
    have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < 2 * Lx)]
    have hc_le2 : c ≤ 2 := by
      have h2Lx : 1 ≤ 2 * Lx := by linarith [Ā                 ]
      have : 1 / (2 * Lx) ≤ 1 := (div_le_one (by linarith)).mpr h2Lx
      dsimp only [c]; linarith
    have hx_pow_c : x ^ (c + 1) ≤ 2 * x ^ 2 := by
      have h1 : x ^ (c + 1) = x ^ 2 * x ^ (1 / (2 * Lx)) := by
        rw [show c + 1 = (2 : ℝ) + 1 / (2 * Lx) by dsimp only [c]; ring,
          𝓎             hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
      have h2 : x ^ (1 / (2 * Lx)) = 𝒦        (1 / 2) := by
        rw [𝓼                    hx0, ← hLx_def]
        congr 1; field_simp [hLx_pos.ne']
      have h3 : 𝒦        (1 / 2) ≤ 2 := by
        have hsq : (𝒦        (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
          rw [← 𝔎               ]; norm_num
          linarith [𝔜                 ]
        nlinarith [𝓗            (1 / 2)]
      rw [h1, h2]
      nlinarith [sq_nonneg x]
    set σ_T : ℝ := 1 - c_star / LT with hσ_def
    have hσ_lt1 : σ_T < 1 := by dsimp only [σ_T]; linarith [div_pos hc_star_pos hLT_pos]
    have hσ_ge_half : 1 / 2 ≤ σ_T := by
      have h1 : c_star / LT ≤ 1 / 4 := by
        calc c_star / LT ≤ c_star / 1 := div_le_div_of_nonneg_left hc_star_pos.le zero_lt_one hLT_ge1
          _ = c_star := div_one _
          _ ≤ 1 / 4 := hc_star_le_qtr
      dsimp only [σ_T]; linarith
    have hσ_pos : 0 < σ_T := by linarith
    have hσ_ge_c₂ : 1 - c₂ ≤ σ_T := by
      have hlog2_le_LT : 𝒜        2 ≤ LT := 𝒱               (by norm_num) (by linarith)
      have h1 : c_star / LT ≤ c₂ := by
        rw [div_le_iff₀ hLT_pos]
        exact hc_star_le_c₂.trans (mul_le_mul_of_nonneg_left hlog2_le_LT hc₂.le)
      dsimp only [σ_T]; linarith
    
    have hzf_rect : ∀ z : ℂ, σ_T ≤ z.re → z.re ≤ c → |z.im| ≤ T → z ≠ 1 → riemannZeta z ≠ 0 := by
      intro z hlo _ him hz1
      have hlog_le : 𝒜        (|z.im| + 2) ≤ LT :=
        𝒱               (by linarith [abs_nonneg z.im]) (by linarith)
      have hlog_pos : 0 < 𝒜        (|z.im| + 2) := 𝓍            (by linarith [abs_nonneg z.im])
      have h1 : c_star / LT ≤ c₀ / 𝒜        (|z.im| + 2) := by
        calc c_star / LT ≤ c_star / 𝒜        (|z.im| + 2) :=
              div_le_div_of_nonneg_left hc_star_pos.le hlog_pos hlog_le
          _ ≤ c₀ / 𝒜        (|z.im| + 2) :=
              div_le_div_of_nonneg_right hc_star_le_c₀ hlog_pos.le
      exact hzf₀ z (by linarith) hz1
    
    set F : ℂ → ℂ := fun s =>
      Stage3ZeroFreeRegion.negLogDerivZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1))
    
    have htrunc_err :
        ‖(psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖ ≤
          (48 / Real.pi) * x ^ 2 * Lx / T := by
      rw [psi1_eq_psi1Char_one]
      have h0 := Stage4ExplicitFormula.norm_psi1Char_sub_truncatedPerron_le
        (1 : DirichletCharacter ℂ 1) hx0 hc_gt1 hT_pos
      have hc_sub : c - 1 = 1 / (2 * Lx) := by dsimp only [c]; ring
      rw [hc_sub] at h0
      calc ‖Stage4ExplicitFormula.psi1Char (1 : DirichletCharacter ℂ 1) x -
              Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖
          ≤ (6 * c / Real.pi) * x ^ (c + 1) / (1 / (2 * Lx) * T) := h0
        _ ≤ (6 * 2 / Real.pi) * (2 * x ^ 2) / (1 / (2 * Lx) * T) := by
            gcongr
        _ = (48 / Real.pi) * x ^ 2 * Lx / T := by
            field_simp [Real.pi_ne_zero, hLx_pos.ne', hT_pos.ne']; ring
    
    have hshift := perron_contour_shift_psi1 hx0 hσ_pos hσ_lt1 hc_gt1 hT_pos hzf_rect
    
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ u in σ_T..c, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      intro sgn hsgn
      have hle : σ_T ≤ c := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2) fun u hu => ?_).trans ?_
      · rw [𝓨              hle] at hu
        set z : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
        have hz_re : z.re = u := by simp [z]
        have hz_im : z.im = sgn * T := by simp [z]
        have hz_abs_im : |z.im| = T := by
          rw [hz_im, abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
        have hz_re_lo : 1 - c₁ / 𝒜        (|z.im| + 2) ≤ z.re := by
          rw [hz_re, hz_abs_im]
          have : c_star / LT ≤ c₁ / LT := div_le_div_of_nonneg_right hc_star_le_c₁ hLT_pos.le
          dsimp only [σ_T] at hu; linarith [hu.1]
        have hz_re_hi : z.re ≤ 2 := by rw [hz_re]; linarith [hu.2]
        have hnd := hbd₁ z hz_re_lo hz_re_hi (by rw [hz_abs_im]; linarith)
        rw [hz_abs_im] at hnd
        have hpow_norm : ‖(x : ℂ) ^ (z + 1)‖ ≤ x ^ (c + 1) := by
          rw [𝒴                                   hx0]
          have hre1 : (z + 1).re = u + 1 := by simp [hz_re]
          rw [hre1]
          exact 𝓸                                (by linarith) (by linarith [hu.2])
        have hden_ge : T ^ 2 ≤ ‖z * (z + 1)‖ := by
          rw [norm_mul]
          have h1 : T ≤ ‖z‖ := by rw [← hz_abs_im]; exact 𝒲                      z
          have h2 : T ≤ ‖z + 1‖ := by
            have := 𝒲                      (z + 1)
            simpa [hz_abs_im] using this
          nlinarith
        dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [norm_div, norm_mul]
        calc ‖-deriv riemannZeta z / riemannZeta z‖ * ‖(x : ℂ) ^ (z + 1)‖ / ‖z * (z + 1)‖
            ≤ (C₁ * LT ^ 2) * x ^ (c + 1) / T ^ 2 := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul hnd hpow_norm (norm_nonneg _) (by positivity))
                (sq_pos_of_pos hT_pos) hden_ge
          _ = C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hlen : c - σ_T ≤ 2 := by linarith
        calc C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 * (c - σ_T)
            ≤ C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = 2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by ring
    have htop_bd : ‖∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)‖ ≤
        2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      simpa using hhoriz_bd 1 (by norm_num)
    have hbot_bd : ‖∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
        2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      simpa using hhoriz_bd (-1) (by norm_num)
    
    have hleft_cont : ContinuousOn (fun t : ℝ => F ((σ_T : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
      have hopen := isOpen_re_pos_zetaReg_ne_zero
      have hmap : Continuous (fun t : ℝ => (σ_T : ℂ) + (t : ℂ) * I) := by fun_prop
      have hmem : ∀ t ∈ Set.Icc (-T) T, (σ_T : ℂ) + (t : ℂ) * I ∈ {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
        intro t ht
        refine ⟨by simp [hσ_pos], ?_⟩
        have hne1 : (σ_T : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
          have := congrArg 𝒯          h1; simp at this; linarith
        rw [zetaReg_eq_mul_riemannZeta (by simp [hσ_pos]) hne1]
        exact mul_ne_zero (sub_ne_zero.mpr hne1)
          (hzf_rect _ (by simp) (by simp; linarith) (by simp [abs_le, ht.1, ht.2]) hne1)
      have hnd_cont : ContinuousOn (fun t : ℝ => Stage3ZeroFreeRegion.negLogDerivZeta ((σ_T : ℂ) + (t : ℂ) * I))
          (Set.Icc (-T) T) := by
        have hreg_cont : ContinuousOn (fun t : ℝ => negLogDerivZetaReg ((σ_T : ℂ) + (t : ℂ) * I) +
            1 / ((σ_T : ℂ) + (t : ℂ) * I - 1)) (Set.Icc (-T) T) := by
          refine (differentiableOn_negLogDerivZetaReg.continuousOn.comp hmap.continuousOn hmem).add ?_
          refine continuousOn_const.div (by fun_prop) fun t _ h0 => ?_
          have := congrArg 𝒯          h0; simp at this; linarith
        refine hreg_cont.congr fun t ht => ?_
        have hne1 : (σ_T : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
          have := congrArg 𝒯          h1; simp at this; linarith
        have hnz : riemannZeta ((σ_T : ℂ) + (t : ℂ) * I) ≠ 0 :=
          hzf_rect _ (by simp) (by simp; linarith) (by simp [abs_le, ht.1, ht.2]) hne1
        dsimp only [Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [negLogDerivZetaReg_eq_sub_pole (by simp [hσ_pos]) hne1 hnz]
        ring
      have hpow_cont : Continuous (fun t : ℝ => (x : ℂ) ^ (((σ_T : ℂ) + (t : ℂ) * I) + 1)) := by
        have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
        have hEq : (fun t : ℝ => (x : ℂ) ^ (((σ_T : ℂ) + (t : ℂ) * I) + 1)) =
            fun t : ℝ => cexp (𝔤           (x : ℂ) * (((σ_T : ℂ) + (t : ℂ) * I) + 1)) :=
          funext fun t => 𝒪                           hxC _
        rw [hEq]; fun_prop
      refine (hnd_cont.mul hpow_cont.continuousOn).div (by fun_prop) fun t _ => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg 𝒯          h0; simp at this; linarith
      · intro h0; have := congrArg 𝒯          h0; simp at this; linarith
    have hint_seg : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ T →
        IntervalIntegrable (fun t : ℝ => F ((σ_T : ℂ) + (t : ℂ) * I)) volume a b := by
      intro a b ha hab hb
      refine (hleft_cont.mono ?_).intervalIntegrable
      rw [𝒳              hab]
      exact fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
    
    have hsplit_left :
        ∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I) =
          (∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_seg (-T) (-1) le_rfl (by linarith) (by linarith))
        (hint_seg (-1) 1 (by linarith) (by norm_num) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_seg (-T) 1 le_rfl (by linarith) (by linarith))
        (hint_seg 1 T (by linarith) (by linarith) le_rfl)
      rw [h1, h2]
    
    have hleft_tail_pt : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T →
        ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) / t ^ 2 := by
      intro t ht1 htT
      set z : ℂ := (σ_T : ℂ) + (t : ℂ) * I
      have hz_re : z.re = σ_T := by simp [z]
      have hz_im : z.im = t := by simp [z]
      have hlog_le : 𝒜        (|t| + 2) ≤ LT := 𝒱               (by linarith [abs_nonneg t]) (by linarith)
      have hlog_pos : 0 < 𝒜        (|t| + 2) := 𝓍            (by linarith [abs_nonneg t])
      have hz_re_lo : 1 - c₁ / 𝒜        (|z.im| + 2) ≤ z.re := by
        rw [hz_re, hz_im]
        have h1 : c_star / LT ≤ c₁ / 𝒜        (|t| + 2) := by
          calc c_star / LT ≤ c_star / 𝒜        (|t| + 2) :=
                div_le_div_of_nonneg_left hc_star_pos.le hlog_pos hlog_le
            _ ≤ c₁ / 𝒜        (|t| + 2) :=
                div_le_div_of_nonneg_right hc_star_le_c₁ hlog_pos.le
        dsimp only [σ_T]; linarith
      have hnd := hbd₁ z hz_re_lo (by rw [hz_re]; linarith) (by rw [hz_im]; exact ht1)
      have hnd' : ‖-deriv riemannZeta z / riemannZeta z‖ ≤ C₁ * LT ^ 2 := by
        rw [hz_im] at hnd
        exact hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_le 2) hC₁.le)
      have hpow : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (σ_T + 1) := by
        rw [𝒴                                   hx0]
        simp [hz_re]
      have hden : t ^ 2 ≤ ‖z * (z + 1)‖ := by
        rw [norm_mul]
        have h1 : |t| ≤ ‖z‖ := by rw [← hz_im]; exact 𝒲                      z
        have h2 : |t| ≤ ‖z + 1‖ := by
          have := 𝒲                      (z + 1); simpa [hz_im] using this
        have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        rw [hsq]
        exact mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
      have ht2_pos : 0 < t ^ 2 := by
        have : t ≠ 0 := fun h => by rw [h, abs_zero] at ht1; linarith
        positivity
      dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
      rw [norm_div, norm_mul, hpow]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnd' (𝒥                hx0.le _))
        ht2_pos hden
    have hinv_sq_1T : ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ ≤ 1 := by
      have hd : ∀ t ∈ 𝒶        (1 : ℝ) T, HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [𝒳              (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
      have hc_inv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (𝒶        (1 : ℝ) T) := by
        rw [𝒳              (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv.intervalIntegrable]
      have : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
      linarith
    have hinv_sq_neg : ∫ t in (-T)..(-1 : ℝ), (t ^ 2)⁻¹ ≤ 1 := by
      have hd : ∀ t ∈ 𝒶        (-T) (-1 : ℝ), HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [𝒳              (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.2]
        exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
      have hc_inv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (𝒶        (-T) (-1 : ℝ)) := by
        rw [𝒳              (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv.intervalIntegrable]
      have : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
      simp only [inv_neg, neg_neg, inv_one]
      linarith
    have hleft_pos_bd : ‖∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * LT ^ 2 * x ^ (σ_T + 1) := by
      have hint_dom : IntervalIntegrable (fun t : ℝ => C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹)
          volume (1 : ℝ) T := by
        refine (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)).intervalIntegrable
        rw [𝒳              (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.1])
      calc ‖∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in (1 : ℝ)..T, ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (1 : ℝ)..T, C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hint_seg 1 T (by linarith) (by linarith) le_rfl).norm hint_dom fun t ht => ?_
            rw [← div_eq_mul_inv]
            exact hleft_tail_pt t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
              (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) * ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) * 1 :=
            mul_le_mul_of_nonneg_left hinv_sq_1T (by positivity)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) := mul_one _
    have hleft_neg_bd : ‖∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * LT ^ 2 * x ^ (σ_T + 1) := by
      have hint_dom : IntervalIntegrable (fun t : ℝ => C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹)
          volume (-T) (-1 : ℝ) := by
        refine (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)).intervalIntegrable
        rw [𝒳              (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.2])
      calc ‖∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in (-T)..(-1 : ℝ), ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (-T)..(-1 : ℝ), C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hint_seg (-T) (-1) le_rfl (by linarith) (by linarith)).norm hint_dom fun t ht => ?_
            rw [← div_eq_mul_inv]
            exact hleft_tail_pt t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
              (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) * ∫ t in (-T)..(-1 : ℝ), (t ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) * 1 :=
            mul_le_mul_of_nonneg_left hinv_sq_neg (by positivity)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) := mul_one _
    
    have hleft_mid_bd : ‖∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        4 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1)) fun t ht => ?_).trans ?_
      · rw [𝓨              (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        set z : ℂ := (σ_T : ℂ) + (t : ℂ) * I
        have hz_re : z.re = σ_T := by simp [z]
        have hz_im : z.im = t := by simp [z]
        have hz1 : z ≠ 1 := fun h => by have := congrArg 𝒯          h; rw [hz_re] at this; simp at this; linarith
        have hreg := hbd₂' z (by rw [hz_re]; exact hσ_ge_c₂) (by rw [hz_re]; linarith)
          (by rw [hz_im, abs_le]; exact ⟨ht.1.le, ht.2⟩) hz1
        have hpole_bd : ‖(1 : ℂ) / (z - 1)‖ ≤ LT / c_star := by
          rw [norm_div, norm_one]
          have hre_sub : c_star / LT ≤ ‖z - 1‖ := by
            have := 𝓃                      (z - 1)
            rw [𝓊             , hz_re, 𝓾             , show σ_T - 1 = -(c_star / LT) by dsimp only [σ_T]; ring,
              abs_neg, abs_of_pos (div_pos hc_star_pos hLT_pos)] at this
            exact this
          have h1 : 1 / ‖z - 1‖ ≤ 1 / (c_star / LT) :=
            div_le_div_of_nonneg_left zero_le_one (div_pos hc_star_pos hLT_pos) hre_sub
          simpa [one_div_div] using h1
        have hnd_bd : ‖-deriv riemannZeta z / riemannZeta z‖ ≤ (C₂ + 1 / c_star) * LT ^ 2 := by
          have htri : ‖-deriv riemannZeta z / riemannZeta z‖ ≤
              ‖(-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)‖ + ‖(1 : ℂ) / (z - 1)‖ := by
            simpa [sub_add_cancel] using
              norm_add_le ((-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)) (1 / (z - 1))
          have hLT_le_sq : LT ≤ LT ^ 2 := by nlinarith
          have h1_le_sq : 1 ≤ LT ^ 2 := by nlinarith
          calc ‖-deriv riemannZeta z / riemannZeta z‖
              ≤ C₂ + LT / c_star := by linarith
            _ = C₂ * 1 + (1 / c_star) * LT := by ring
            _ ≤ C₂ * LT ^ 2 + (1 / c_star) * LT ^ 2 := by
                have h1 : C₂ * 1 ≤ C₂ * LT ^ 2 := mul_le_mul_of_nonneg_left h1_le_sq hC₂.le
                have h2 : (1 / c_star) * LT ≤ (1 / c_star) * LT ^ 2 :=
                  mul_le_mul_of_nonneg_left hLT_le_sq (by positivity)
                linarith
            _ = (C₂ + 1 / c_star) * LT ^ 2 := by ring
        have hpow : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (σ_T + 1) := by
          rw [𝒴                                   hx0]; simp [hz_re]
        have hden : 1 / 2 ≤ ‖z * (z + 1)‖ := by
          rw [norm_mul]
          have h1 : 1 / 2 ≤ ‖z‖ := by
            have := 𝓃                      z; rw [hz_re, abs_of_pos hσ_pos] at this; linarith
          have h2 : 1 ≤ ‖z + 1‖ := by
            have := 𝓃                      (z + 1)
            have hre1 : (z + 1).re = σ_T + 1 := by simp [hz_re]
            rw [hre1, abs_of_pos (by linarith)] at this; linarith
          nlinarith
        dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [norm_div, norm_mul, hpow]
        calc ‖-deriv riemannZeta z / riemannZeta z‖ * x ^ (σ_T + 1) / ‖z * (z + 1)‖
            ≤ ((C₂ + 1 / c_star) * LT ^ 2) * x ^ (σ_T + 1) / (1 / 2) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hnd_bd (𝒥                hx0.le _)) (by norm_num) hden
          _ = 2 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1) := by ring
      · norm_num
        linarith
    have hleft_bd : ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        2 * K_left * LT ^ 2 * x ^ (σ_T + 1) := by
      rw [hsplit_left]
      have htri1 := norm_add_le
        ((∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)))
        (∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I))
      have htri2 := norm_add_le
        (∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I))
        (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I))
      dsimp only [K_left]
      linarith
    
    have hshift_bd :
        ‖Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2)‖ ≤
          (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) +
          (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
      rw [hshift]
      have hnorm_2pi : ‖(((2 * Real.pi : ℝ) : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, 𝒬                , 𝒩                   (by positivity)]
      have hnorm_2piI : ‖((2 * Real.pi * I : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, 𝕆                 , 𝒬                ,
          𝒩                   𝕰.le          , 𝔫             , mul_one]
      have htri :
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)) -
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤
          (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ +
          (2 * Real.pi)⁻¹ * ‖∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)‖ +
          (2 * Real.pi)⁻¹ * ‖∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := by
        have h1 := norm_sub_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)))
          (((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)))
        have h2 := norm_add_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)))
          (((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)))
        simp only [norm_mul, hnorm_2pi, hnorm_2piI] at h1 h2
        linarith
      have hterm_left : (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
          (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) := by
        calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * K_left * LT ^ 2 * x ^ (σ_T + 1)) :=
              mul_le_mul_of_nonneg_left hleft_bd (by positivity)
          _ = (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) := by field_simp [Real.pi_ne_zero]
      have hterm_horiz : ∀ Ival : ℂ, ‖Ival‖ ≤ 2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 →
          (2 * Real.pi)⁻¹ * ‖Ival‖ ≤ (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
        intro Ival hIval
        have hxc_div : x ^ (c + 1) / T ^ 2 ≤ x ^ 2 / T := by
          have h1 : x ^ (c + 1) / T ^ 2 ≤ (2 * x ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right hx_pow_c (sq_nonneg T)
          have h2 : 2 * x ^ 2 / T ^ 2 ≤ x ^ 2 / T := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hT_pos) hT_pos]
            have hT2 : 2 * T ≤ T ^ 2 := by nlinarith
            nlinarith [sq_nonneg x]
          linarith
        calc (2 * Real.pi)⁻¹ * ‖Ival‖
            ≤ (2 * Real.pi)⁻¹ * (2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2) :=
              mul_le_mul_of_nonneg_left hIval (by positivity)
          _ = (C₁ / Real.pi) * LT ^ 2 * (x ^ (c + 1) / T ^ 2) := by
              field_simp [Real.pi_ne_zero, hT_pos.ne']
          _ ≤ (C₁ / Real.pi) * LT ^ 2 * (x ^ 2 / T) :=
              mul_le_mul_of_nonneg_left hxc_div (by positivity)
          _ = (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by ring
      have htop_h := hterm_horiz _ htop_bd
      have hbot_h := hterm_horiz _ hbot_bd
      change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
          ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)) -
          ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤ _
      have hsum2 : (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T + (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T =
          (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by ring
      linarith
    
    have htotal : |psi1 x - x ^ 2 / 2| ≤
        (48 / Real.pi) * x ^ 2 * Lx / T +
        (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) +
        (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
      have hcast : |psi1 x - x ^ 2 / 2| = ‖(psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2)‖ := by
        have h : (psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2) = (((psi1 x - x ^ 2 / 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [h, 𝒬                , 𝓪               ]
      rw [hcast]
      have htri : ‖(psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2)‖ ≤
          ‖(psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖ +
          ‖Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2)‖ := by
        have h1 := norm_add_le
          ((psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T)
          (Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2))
        rwa [sub_add_sub_cancel] at h1
      linarith
    
    have hx_left_exp : x ^ (σ_T + 1) ≤ x ^ 2 * 𝒦        (-α * 𝒞         Lx) := by
      have h1 : x ^ (σ_T + 1) = x ^ 2 * x ^ (-(c_star / LT)) := by
        rw [show σ_T + 1 = (2 : ℝ) + (-(c_star / LT)) by dsimp only [σ_T]; ring,
          𝓎             hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
      have h2 : x ^ (-(c_star / LT)) = 𝒦        (-(c_star * Lx / LT)) := by
        rw [𝓼                    hx0, ← hLx_def]; congr 1; ring
      have hexp_le : -(c_star * Lx / LT) ≤ -α * 𝒞         Lx := by
        have hsqrt_pos : 0 < 𝒞         Lx := 𝔱.mpr             hLx_pos
        have hdiv : α * 𝒞         Lx ≤ c_star * Lx / LT := by
          rw [le_div_iff₀ hLT_pos]
          calc α * 𝒞         Lx * LT
              ≤ α * 𝒞         Lx * (2 * (α * 𝒞         Lx)) :=
                mul_le_mul_of_nonneg_left hLT_le (by positivity)
            _ = 2 * α ^ 2 * (𝒞         Lx) ^ 2 := by ring
            _ = 2 * (c_star / 2) * Lx := by rw [hα_sq, 𝔁            hLx_pos.le]
            _ = c_star * Lx := by ring
        linarith
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (𝓣.mpr               hexp_le) (sq_nonneg x)
    have hinvT : (1 : ℝ) / T = 𝒦        (-α * 𝒞         Lx) := by
      rw [hT_def, one_div, ← 𝔸           ]; congr 1; ring
    have hLT_sq : LT ^ 2 ≤ (4 * α ^ 2) * Lx := by
      have h1 := pow_le_pow_left₀ hLT_pos.le hLT_le 2
      have h2 : (2 * (α * 𝒞         Lx)) ^ 2 = (4 * α ^ 2) * Lx := by
        rw [mul_pow, mul_pow, 𝔁            hLx_pos.le]; ring
      linarith
    
    have habsorb : Lx * 𝒦        (-α * 𝒞         Lx) ≤ (16 / α ^ 2) * 𝒦        (-c_fin * 𝒞         Lx) := by
      have hsplit : 𝒦        (-α * 𝒞         Lx) =
          𝒦        (-2 * ((α / 4) * 𝒞         Lx)) * 𝒦        (-c_fin * 𝒞         Lx) := by
        rw [← 𝔑           ]; congr 1; dsimp only [c_fin]; ring
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (𝓗            _).le
      have hu_nn : 0 ≤ (α / 4) * 𝒞         Lx := by positivity
      have hsq_id : Lx * 𝒦        (-2 * ((α / 4) * 𝒞         Lx)) =
          (16 / α ^ 2) * (((α / 4) * 𝒞         Lx) ^ 2 * 𝒦        (-2 * ((α / 4) * 𝒞         Lx))) := by
        have h1 : Lx = (16 / α ^ 2) * ((α / 4) * 𝒞         Lx) ^ 2 := by
          rw [mul_pow, 𝔁            hLx_pos.le]
          field_simp [hα_pos.ne']; ring
        have h2 := congrArg (· * 𝒦        (-2 * ((α / 4) * 𝒞         Lx))) h1
        simpa only [mul_assoc] using h2
      calc Lx * 𝒦        (-2 * ((α / 4) * 𝒞         Lx))
          = (16 / α ^ 2) * (((α / 4) * 𝒞         Lx) ^ 2 * 𝒦        (-2 * ((α / 4) * 𝒞         Lx))) := hsq_id
        _ ≤ (16 / α ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (sq_mul_exp_neg_two_le_one hu_nn) (by positivity)
        _ = 16 / α ^ 2 := mul_one _
    
    have hterm1 : (48 / Real.pi) * x ^ 2 * Lx / T =
        (48 / Real.pi) * x ^ 2 * (Lx * 𝒦        (-α * 𝒞         Lx)) := by
      rw [div_eq_mul_inv, ← one_div, hinvT]; ring
    have hterm2 : (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) ≤
        ((K_left / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * 𝒦        (-α * 𝒞         Lx)) := by
      calc (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1)
          ≤ (K_left / Real.pi) * ((4 * α ^ 2) * Lx) * (x ^ 2 * 𝒦        (-α * 𝒞         Lx)) := by
            gcongr
        _ = ((K_left / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * 𝒦        (-α * 𝒞         Lx)) := by ring
    have hterm3 : (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T ≤
        ((2 * C₁ / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * 𝒦        (-α * 𝒞         Lx)) := by
      rw [div_eq_mul_inv, ← one_div, hinvT]
      calc (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 * 𝒦        (-α * 𝒞         Lx)
          ≤ (2 * C₁ / Real.pi) * ((4 * α ^ 2) * Lx) * x ^ 2 * 𝒦        (-α * 𝒞         Lx) := by
            gcongr
        _ = ((2 * C₁ / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * 𝒦        (-α * 𝒞         Lx)) := by ring
    calc |psi1 x - x ^ 2 / 2|
        ≤ (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) *
            x ^ 2 * (Lx * 𝒦        (-α * 𝒞         Lx)) := by linarith
      _ ≤ (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) *
            x ^ 2 * ((16 / α ^ 2) * 𝒦        (-c_fin * 𝒞         Lx)) := by
          gcongr
      _ = K_large * x ^ 2 * 𝒦        (-c_fin * 𝒞         Lx) := by dsimp only [K_large]; ring
  
  set C_small : ℝ := (13 / 2) * 𝒦        (c_fin * 𝒞         (𝒜        x₀))
  set C_fin : ℝ := max K_large C_small
  have hC_fin_pos : 0 < C_fin := lt_of_lt_of_le hK_large_pos (le_max_left _ _)
  refine ⟨c_fin, hc_fin_pos, C_fin, hC_fin_pos, fun x hx2 => ?_⟩
  by_cases hge : x₀ ≤ x
  · exact (hlarge x hge).trans (by gcongr; exact le_max_left _ _)
  · push Not at hge
    have hpsi1_le : psi1 x ≤ 6 * x ^ 2 := by
      have h1 : psi1 x ≤ x * RHDirect.chebyshevPsi x := by
        unfold psi1 RHDirect.chebyshevPsi
        rw [𝔭             ]
        refine 𝕗                 fun n _ => ?_
        have hmax : max (x - (n : ℝ)) 0 ≤ x := max_le (by linarith [𝓘               (α := ℝ) n]) (by linarith)
        nlinarith [𝒢                                     (n := n)]
      have h2 := Stage4ExplicitFormula.chebyshevPsi_le_six_mul (by linarith : 1 ≤ x)
      nlinarith
    have habs_le : |psi1 x - x ^ 2 / 2| ≤ (13 / 2) * x ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [psi1_nonneg x]
    have hexp_ge : 𝒦        (-c_fin * 𝒞         (𝒜        x₀)) ≤ 𝒦        (-c_fin * 𝒞         (𝒜        x)) := by
      apply 𝓣.mpr              
      have hlog : 𝒜        x ≤ 𝒜        x₀ := 𝒱               (by linarith) hge.le
      have hsqrt : 𝒞         (𝒜        x) ≤ 𝒞         (𝒜        x₀) := 𝔥                 hlog
      nlinarith
    have hcancel : C_small * 𝒦        (-c_fin * 𝒞         (𝒜        x₀)) = 13 / 2 := by
      dsimp only [C_small]
      rw [mul_assoc, ← 𝔑           ]
      have : c_fin * 𝒞         (𝒜        x₀) + -c_fin * 𝒞         (𝒜        x₀) = 0 := by ring
      rw [this, 𝔲            , mul_one]
    calc |psi1 x - x ^ 2 / 2|
        ≤ (13 / 2) * x ^ 2 := habs_le
      _ = C_small * x ^ 2 * 𝒦        (-c_fin * 𝒞         (𝒜        x₀)) := by
          rw [← hcancel]; ring
      _ ≤ C_small * x ^ 2 * 𝒦        (-c_fin * 𝒞         (𝒜        x)) := by
          gcongr
      _ ≤ C_fin * x ^ 2 * 𝒦        (-c_fin * 𝒞         (𝒜        x)) := by
          gcongr; exact le_max_right _ _

theorem psi1_diff_sandwich {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * Chebyshev.psi x ≤ psi1 (x + h) - psi1 x ∧
    psi1 (x + h) - psi1 x ≤ h * Chebyshev.psi (x + h) := by
  have hpsi_eq : ∀ y : ℝ, Chebyshev.psi y = RHDirect.chebyshevPsi y := fun y =>
    (Stage3RealAnalyticLandau.chebyshevPsi_eq_mathlib_psi y).symm
  rw [hpsi_eq x, hpsi_eq (x + h)]
  have hfl_le : ⌊x⌋₊ + 1 ≤ ⌊x + h⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
  have hsub : 𝒻            (⌊x⌋₊ + 1) ⊆ 𝒻            (⌊x + h⌋₊ + 1) := 𝖗                 hfl_le
  
  have hpsi1_ext : psi1 x = ∑ n ∈ 𝒻            (⌊x + h⌋₊ + 1), Λ n * max (x - (n : ℝ)) 0 := by
    unfold psi1
    refine 𝖓                 hsub fun n _ hn => ?_
    have hgt : ⌊x⌋₊ + 1 ≤ n := by simpa [𝓧               ] using hn
    have hnx : x < (n : ℝ) := lt_of_lt_of_le (𝓽                    x) (by exact_mod_cast hgt)
    rw [max_eq_right (by linarith), mul_zero]
  have hdiff : psi1 (x + h) - psi1 x =
      ∑ n ∈ 𝒻            (⌊x + h⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
    rw [hpsi1_ext]
    unfold psi1
    rw [← 𝖔                     ]
    refine 𝓠                rfl fun n _ => by ring
  rw [hdiff]
  constructor
  · 
    unfold RHDirect.chebyshevPsi
    rw [𝔭             ]
    calc ∑ n ∈ 𝒻            (⌊x⌋₊ + 1), h * Λ n
        = ∑ n ∈ 𝒻            (⌊x⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
          refine 𝓠                rfl fun n hn => ?_
          have hn_le : (n : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (𝓧.mp                hn))
            (𝔧            hx)
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      _ ≤ ∑ n ∈ 𝒻            (⌊x + h⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
          refine 𝖕                                     hsub fun n _ _ => ?_
          refine mul_nonneg 𝒢                                     ?_
          rw [sub_nonneg]
          exact max_le_max (by linarith) le_rfl
  · 
    unfold RHDirect.chebyshevPsi
    rw [𝔭             ]
    refine 𝕗                 fun n _ => ?_
    have hstep : max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0 ≤ h := by
      rcases le_or_gt (n : ℝ) x with hle | hgt
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith : x - (n : ℝ) ≤ 0), sub_zero]
        exact max_le (by linarith) hh
    have h1 := mul_le_mul_of_nonneg_left hstep (𝒢                                     (n := n))
    linarith

set_option maxHeartbeats 2000000 in
theorem effective_pnt_psi :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |Chebyshev.psi x - x| ≤ C * x * 𝒦        (-c * 𝒞         (𝒜        x)) := by
  obtain ⟨c, hc, C, hC, hpsi1⟩ := effective_pnt_psi1
  set c' : ℝ := c / 4 with hc'_def
  have hc'_pos : 0 < c' := by positivity
  set K_large : ℝ := 1 / 4 + 20 * C
  have hK_large_pos : 0 < K_large := by positivity
  
  have hge4 : ∀ x : ℝ, 4 ≤ x →
      |Chebyshev.psi x - x| ≤ K_large * x * 𝒦        (-c' * 𝒞         (𝒜        x)) := by
    intro x hx4
    have hx2 : 2 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    set Lx : ℝ := 𝒜        x with hLx_def
    have hLx_pos : 0 < Lx := 𝓍            (by linarith)
    set E_val : ℝ := 𝒦        (-c' * 𝒞         Lx) with hE_def
    have hE_pos : 0 < E_val := 𝓗            _
    have hE_le1 : E_val ≤ 1 := Ĉ.mpr                   (by nlinarith [𝔩                Lx])
    set h : ℝ := (x / 2) * E_val with hh_def
    have hh_pos : 0 < h := by positivity
    have hh_le_half : h ≤ x / 2 := by nlinarith
    have hxh_ge2 : 2 ≤ x - h := by linarith
    have hxh_le : x - h ≤ x := by linarith
    have hxph_ge2 : 2 ≤ x + h := by linarith
    have hxph_le2x : x + h ≤ 2 * x := by linarith
    
    have hexp_half : 𝒦        (-c * 𝒞         (𝒜        (x - h))) ≤ E_val ^ 2 := by
      have hlog_ge : Lx / 2 ≤ 𝒜        (x - h) := by
        have h1 : x / 2 ≤ x - h := by linarith
        have h2 : 𝒜        (x / 2) ≤ 𝒜        (x - h) := 𝒱               (by linarith) h1
        rw [𝕮            hx0.ne' two_ne_zero] at h2
        have hlog4 : 2 * 𝒜        2 ≤ Lx := by
          have := 𝒱               (by norm_num : (0 : ℝ) < 4) hx4
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝓩           ] at this
          simpa [Lx] using this
        linarith
      have hsqrt_ge : 𝒞         Lx / 2 ≤ 𝒞         (𝒜        (x - h)) := by
        have hsq : (𝒞         Lx / 2) ^ 2 ≤ 𝒜        (x - h) := by
          rw [div_pow, 𝔁            hLx_pos.le]; norm_num; linarith
        exact ă                     hsq
      have hE2 : E_val ^ 2 = 𝒦        (-(c / 2) * 𝒞         Lx) := by
        rw [hE_def, ← 𝔎               ]; congr 1; dsimp only [c']; push_cast; ring
      rw [hE2]
      apply 𝓣.mpr              
      nlinarith
    have hexp_x : 𝒦        (-c * 𝒞         Lx) ≤ E_val ^ 2 := by
      have hE2 : E_val ^ 2 = 𝒦        (-(c / 2) * 𝒞         Lx) := by
        rw [hE_def, ← 𝔎               ]; congr 1; dsimp only [c']; push_cast; ring
      rw [hE2]
      apply 𝓣.mpr              
      nlinarith [𝔩                Lx]
    have hexp_plus : 𝒦        (-c * 𝒞         (𝒜        (x + h))) ≤ E_val ^ 2 := by
      have hlog_ge : Lx ≤ 𝒜        (x + h) := 𝒱               hx0 (by linarith)
      have h1 : 𝒦        (-c * 𝒞         (𝒜        (x + h))) ≤ 𝒦        (-c * 𝒞         Lx) := by
        apply 𝓣.mpr              
        nlinarith [𝔥                 hlog_ge]
      exact h1.trans hexp_x
    have hE_sub : |psi1 (x - h) - (x - h) ^ 2 / 2| ≤ C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 (x - h) - (x - h) ^ 2 / 2|
          ≤ C * (x - h) ^ 2 * 𝒦        (-c * 𝒞         (𝒜        (x - h))) := hpsi1 (x - h) hxh_ge2
        _ ≤ C * x ^ 2 * E_val ^ 2 := by
            have hsq : (x - h) ^ 2 ≤ x ^ 2 := by nlinarith
            gcongr
    have hE_cur : |psi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 x - x ^ 2 / 2|
          ≤ C * x ^ 2 * 𝒦        (-c * 𝒞         Lx) := hpsi1 x hx2
        _ ≤ C * x ^ 2 * E_val ^ 2 := by gcongr
    have hE_add : |psi1 (x + h) - (x + h) ^ 2 / 2| ≤ 4 * C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 (x + h) - (x + h) ^ 2 / 2|
          ≤ C * (x + h) ^ 2 * 𝒦        (-c * 𝒞         (𝒜        (x + h))) := hpsi1 (x + h) hxph_ge2
        _ ≤ C * (2 * x) ^ 2 * E_val ^ 2 := by
            have hsq : (x + h) ^ 2 ≤ (2 * x) ^ 2 := by nlinarith
            gcongr
        _ = 4 * C * x ^ 2 * E_val ^ 2 := by ring
    
    have hup_sand := (psi1_diff_sandwich hx0.le hh_pos.le).1
    have hlo_sand := (psi1_diff_sandwich (by linarith : 0 ≤ x - h) hh_pos.le).2
    rw [sub_add_cancel] at hlo_sand
    rw [abs_le]
    constructor
    · 
      have h1 : h * Chebyshev.psi x ≥ h * x - h ^ 2 / 2 +
          (psi1 x - x ^ 2 / 2) - (psi1 (x - h) - (x - h) ^ 2 / 2) := by
        linarith [show x ^ 2 / 2 - (x - h) ^ 2 / 2 = h * x - h ^ 2 / 2 by ring]
      have h2 : -(2 * C * x ^ 2 * E_val ^ 2) ≤
          (psi1 x - x ^ 2 / 2) - (psi1 (x - h) - (x - h) ^ 2 / 2) := by
        linarith [(abs_le.mp hE_cur).1, (abs_le.mp hE_sub).2]
      have h3 : h * (Chebyshev.psi x - x) ≥ -h ^ 2 / 2 - 2 * C * x ^ 2 * E_val ^ 2 := by linarith
      have h4 : -((1 / 4 + 4 * C) * x * E_val) ≤ Chebyshev.psi x - x := by
        have hrhs : h * (-((1 / 4 + 4 * C) * x * E_val)) = -h ^ 2 / 2 - 2 * C * x ^ 2 * E_val ^ 2 := by
          dsimp only [h]; ring
        have : h * (-((1 / 4 + 4 * C) * x * E_val)) ≤ h * (Chebyshev.psi x - x) := by linarith
        exact le_of_mul_le_mul_left this hh_pos
      have hC_nn : 0 ≤ C * x * E_val := by positivity
      dsimp only [K_large]
      linarith
    · 
      have h1 : h * Chebyshev.psi x ≤ h * x + h ^ 2 / 2 +
          (psi1 (x + h) - (x + h) ^ 2 / 2) - (psi1 x - x ^ 2 / 2) := by
        linarith [show (x + h) ^ 2 / 2 - x ^ 2 / 2 = h * x + h ^ 2 / 2 by ring]
      have h2 : (psi1 (x + h) - (x + h) ^ 2 / 2) - (psi1 x - x ^ 2 / 2) ≤
          5 * C * x ^ 2 * E_val ^ 2 := by
        linarith [(abs_le.mp hE_add).2, (abs_le.mp hE_cur).1]
      have h3 : h * (Chebyshev.psi x - x) ≤ h ^ 2 / 2 + 5 * C * x ^ 2 * E_val ^ 2 := by linarith
      have h4 : Chebyshev.psi x - x ≤ (1 / 4 + 10 * C) * x * E_val := by
        have hrhs : h * ((1 / 4 + 10 * C) * x * E_val) = h ^ 2 / 2 + 5 * C * x ^ 2 * E_val ^ 2 := by
          dsimp only [h]; ring
        have : h * (Chebyshev.psi x - x) ≤ h * ((1 / 4 + 10 * C) * x * E_val) := by linarith
        exact le_of_mul_le_mul_left this hh_pos
      have hC_nn : 0 ≤ C * x * E_val := by positivity
      dsimp only [K_large]
      linarith
  
  set C_small : ℝ := 7 * 𝒦        (c' * 𝒞         (𝒜        4))
  set C_fin : ℝ := max K_large C_small
  have hC_fin_pos : 0 < C_fin := lt_of_lt_of_le hK_large_pos (le_max_left _ _)
  refine ⟨c', hc'_pos, C_fin, hC_fin_pos, fun x hx2 => ?_⟩
  by_cases hx4 : 4 ≤ x
  · exact (hge4 x hx4).trans (by gcongr; exact le_max_left _ _)
  · push Not at hx4
    have hpsi_le : Chebyshev.psi x ≤ 6 * x := by
      rw [← Stage3RealAnalyticLandau.chebyshevPsi_eq_mathlib_psi]
      exact Stage4ExplicitFormula.chebyshevPsi_le_six_mul (by linarith)
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have habs : |Chebyshev.psi x - x| ≤ 7 * x := by
      rw [abs_le]; constructor <;> linarith
    have hexp_ge : 𝒦        (-c' * 𝒞         (𝒜        4)) ≤ 𝒦        (-c' * 𝒞         (𝒜        x)) := by
      apply 𝓣.mpr              
      have hsqrt := 𝔥                 (𝒱               (by linarith) hx4.le)
      nlinarith
    have hcancel : C_small * 𝒦        (-c' * 𝒞         (𝒜        4)) = 7 := by
      dsimp only [C_small]
      rw [mul_assoc, ← 𝔑           ]
      have : c' * 𝒞         (𝒜        4) + -c' * 𝒞         (𝒜        4) = 0 := by ring
      rw [this, 𝔲            , mul_one]
    calc |Chebyshev.psi x - x|
        ≤ 7 * x := habs
      _ = C_small * x * 𝒦        (-c' * 𝒞         (𝒜        4)) := by rw [← hcancel]; ring
      _ ≤ C_small * x * 𝒦        (-c' * 𝒞         (𝒜        x)) := by gcongr
      _ ≤ C_fin * x * 𝒦        (-c' * 𝒞         (𝒜        x)) := by gcongr; exact le_max_right _ _

end RHDirect.Stage6EffectivePNT

end

section
namespace KnownAnalysis.LagariasPrimePower

open Nat hiding log
open Finset ArithmeticFunction

/-- Sum the logarithmic von Mangoldt weight by its unique prime base and positive exponent,
using the finite partition from `Chebyshev.psi_eq_sum_mul_log_prime`. -/
theorem primePowerSum_eq_sum_Ioc (N : ℕ) :
    (∑ p ∈ 𝕱            N, ∑ k ∈ 𝒻            (Nat.log p N),
      ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)) =
      ∑ n ∈ 𝔍          0 N, ((n : ℝ) * 𝒜        n)⁻¹ * 𝒰                              n := by
  classical
  let w (n : ℕ) : ℝ := ((n : ℝ) * 𝒜        n)⁻¹ * vonMangoldt n
  symm
  calc
    _ = ∑ n ∈ Icc 1 N, w n := by rw [← Icc_add_one_left_eq_Ioc]; rfl
    _ = ∑ n ∈ ((Icc 1 N).filter Nat.Prime).biUnion
          (fun p ↦ image (p ^ ·) (Icc 1 (p.log N))), w n := by
      refine (sum_subset (fun q hq ↦ ?_) (fun x hx hmiss ↦ ?_)).symm
      · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image] at hq ⊢
        obtain ⟨p, _, k, ⟨_, hk⟩, rfl⟩ := hq
        exact ⟨by grind, pow_le_of_le_log (by linarith) hk⟩
      · suffices vonMangoldt x = 0 by simp [w, this]
        rw [vonMangoldt_eq_zero_iff, isPrimePow_nat_iff]
        rintro ⟨p, k, hp, hk, rfl⟩
        apply hmiss
        simp only [mem_biUnion, mem_filter, mem_Icc, mem_image]
        obtain ⟨hpos, hN⟩ := mem_Icc.mp hx
        have hpn : p ≤ N := (le_of_dvd (by lia) (dvd_pow_self p hk.ne')).trans hN
        exact ⟨p, ⟨⟨hp.one_le, hpn⟩, hp⟩, k, ⟨by lia, le_log_of_pow_le hp.one_lt hN⟩, rfl⟩
    _ = ∑ p ∈ Icc 1 N with p.Prime, ∑ n ∈ image (p ^ ·) (Icc 1 (p.log N)), w n := by
      rw [sum_biUnion <| by rw [pairwiseDisjoint_iff]; grind [Nat.Prime.pow_inj']]
    _ = ∑ p ∈ primesLE N, ∑ k ∈ Icc 1 (p.log N), w (p ^ k) := by
      refine sum_congr (primesLE_eq_filter_Icc_one N).symm fun p hp ↦ ?_
      exact sum_image fun _ _ _ _ h ↦ Nat.pow_right_injective (two_le_of_mem_primesLE hp) h
    _ = _ := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_comm 1]
      refine sum_congr rfl fun k _ ↦ ?_
      have hprime := prime_of_mem_primesLE hp
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
      have hlog : 𝒜        (p : ℝ) ≠ 0 := (𝓍            (by exact_mod_cast hprime.one_lt)).ne'
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [w, Nat.cast_pow, 𝓩           , vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        vonMangoldt_apply_prime hprime, Nat.cast_add_one, one_div, inv_pow]
      field_simp

end KnownAnalysis.LagariasPrimePower

end

section
open Filter MeasureTheory Real Set
open scoped Topology

namespace KnownAnalysis.LagariasPNTBridge

/-- An effective prime number theorem bound gives absolute integrability of the psi tail. -/
theorem tail_integrable_of_effective_psi
    (effective : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x * exp (-c * sqrt (log x))) :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) *
      ((1 / log t + 1 / (log t)^2) / t^2)) (Ioi 3) := by
  obtain ⟨c, hc, C, hC, hpsi⟩ := effective
  have hdecay : Tendsto (fun t : ℝ => log t * exp (-c * sqrt (log t))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp
      (tendsto_sqrt_atTop.comp tendsto_log_atTop)
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [Function.comp_apply, rpow_two, sq_sqrt (log_nonneg ht)]
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hdecay.eventually_lt_const one_pos)
  let B := max 3 T
  let M := max 1 (log B)
  have hbound {t : ℝ} (ht : 3 < t) : |Chebyshev.psi t - t| ≤ (C * M) * (t / log t) := by
    have ht0 : 0 < t := by linarith
    have hlog : 0 < log t := log_pos (by linarith)
    have hle : log t * exp (-c * sqrt (log t)) ≤ M := by
      by_cases hBt : B ≤ t
      · exact (hT t ((le_max_right _ _).trans hBt)).le.trans (le_max_left _ _)
      · have hExp : exp (-c * sqrt (log t)) ≤ 1 :=
          exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _))
        exact (mul_le_of_le_one_right hlog.le hExp).trans
          ((log_le_log ht0 (le_of_not_ge hBt)).trans (le_max_right _ _))
    calc
      _ ≤ C * t * exp (-c * sqrt (log t)) := hpsi t (by linarith)
      _ = (C * (t / log t)) * (log t * exp (-c * sqrt (log t))) := by field_simp [hlog.ne']
      _ ≤ (C * (t / log t)) * M := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (C * M) * (t / log t) := by ring
  have hmajor : IntegrableOn (fun t : ℝ => 1 / (t * (log t)^2)) (Ioi 3) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ => -(log t)⁻¹) (l := 0)
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) ht
      have hl : 0 < log t := log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) ht)
      have hd := ((𝕖                   ht0.ne').inv hl.ne').neg
      change HasDerivAt (fun y : ℝ => -(log y)⁻¹) (1 / (t * log t ^ 2)) t
      rw [show 1 / (t * log t ^ 2) = -(-t⁻¹ / log t ^ 2) by field_simp]
      exact hd
    · intro t ht
      have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 3) ht
      positivity
    · simpa using (tendsto_inv_atTop_zero.comp tendsto_log_atTop).neg
  let K (t : ℝ) := (1 / log t + 1 / (log t)^2) / t^2
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  apply Integrable.mono' (g := fun t : ℝ => ((C * M) * (1 + 1 / log 3)) *
    (1 / (t * (log t)^2))) (hmajor.const_mul _) ?_ ?_
  · have hK : Measurable K := by dsimp [K]; measurability
    exact ((Chebyshev.psi_mono.measurable.sub measurable_id).mul hK).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 3) ht
    have hl3 : 0 < log 3 := log_pos (by norm_num)
    have hlt : log 3 ≤ log t := log_le_log (by norm_num) ht.le
    have hl : 0 < log t := hl3.trans_le hlt
    have hK : 0 ≤ K t := by dsimp [K]; positivity
    change ‖(Chebyshev.psi t - t) * K t‖ ≤ _
    rw [𝓪               , abs_mul, abs_of_nonneg hK]
    calc
      _ ≤ ((C * M) * (t / log t)) * K t := mul_le_mul_of_nonneg_right (hbound ht) hK
      _ = ((C * M) * (1 + 1 / log t)) * (1 / (t * (log t)^2)) := by
        dsimp [K]
        field_simp [ht0.ne', hl.ne']
      _ ≤ _ := by gcongr

/-- The endpoint term vanishes by Chebyshev's linear bound for psi. -/
theorem endpoint_tendsto_zero :
    Tendsto (fun t : ℝ => (Chebyshev.psi t - t) / (t * log t)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t : ℝ => (log 4 + 5) / log t) ?_
    (tendsto_log_atTop.const_div_atTop (log 4 + 5))
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := one_pos.trans ht
  have hl : 0 < log t := log_pos ht
  have hbound : |Chebyshev.psi t - t| ≤ (log 4 + 5) * t := by
    have hCoeff : 0 ≤ log 4 + 4 := by positivity
    have hProduct := mul_nonneg hCoeff ht0.le
    rw [abs_le]
    constructor
    · linarith [Chebyshev.psi_nonneg t]
    · linarith [Chebyshev.psi_le_const_mul_self ht0.le]
  rw [𝓪               , abs_div, abs_of_pos (mul_pos ht0 hl)]
  calc
    _ ≤ ((log 4 + 5) * t) / (t * log t) :=
      div_le_div_of_nonneg_right hbound (mul_nonneg ht0.le hl.le)
    _ = (log 4 + 5) / log t := by field_simp [ht0.ne', hl.ne']

end KnownAnalysis.LagariasPNTBridge

end

section
/-
# Finite Abel summation for the Nicolas prime-power sum

The weight and logarithmic baseline follow the partial-summation argument in
the merged Lagarias comparison proof. Here the coefficients are the von
Mangoldt function, so the endpoint and integral use `Chebyshev.psi`.
-/

open Finset MeasureTheory Real Set
open scoped ArithmeticFunction.vonMangoldt

namespace KnownAnalysis.LagariasAbel

noncomputable def abelWeight (t : ℝ) : ℝ := (t * log t)⁻¹

noncomputable def abelKernel (t : ℝ) : ℝ := (1 / log t + 1 / (log t) ^ 2) / t ^ 2

noncomputable def errorIntegrand (t : ℝ) : ℝ := (Chebyshev.psi t - t) * abelKernel t

noncomputable def endpoint (x : ℝ) : ℝ := (Chebyshev.psi x - x) / (x * log x)

private theorem hasDerivAt_abelWeight {t : ℝ} (ht : 1 < t) :
    HasDerivAt abelWeight (-abelKernel t) t := by
  have ht0 := (one_pos.trans ht).ne'
  have hlog := (log_pos ht).ne'
  convert ((hasDerivAt_id t).mul (hasDerivAt_log ht0)).inv (mul_ne_zero ht0 hlog) using 1 <;>
    first | rfl | simp [abelKernel, Pi.mul_apply, id_eq, field]

private theorem hasDerivAt_baseline {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => log (log u) - (log u)⁻¹) (t * abelKernel t) t := by
  have ht0 := (one_pos.trans ht).ne'
  have hlog := (log_pos ht).ne'
  have derivative := hasDerivAt_log ht0
  convert (derivative.log hlog).sub (derivative.inv hlog) using 1 <;>
    first
    | rfl
    | unfold abelKernel
      field_simp
      ring

private theorem endpoint_eq {t : ℝ} (ht : 1 < t) :
    endpoint t = abelWeight t * Chebyshev.psi t - (log t)⁻¹ := by
  have ht0 := (one_pos.trans ht).ne'
  have hlog := (log_pos ht).ne'
  unfold endpoint abelWeight
  field_simp

theorem signed_mangoldt_increment {x y : ℝ} (hx : 3 ≤ x) (hy : x ≤ y) :
    (∑ n ∈ 𝔍          ⌊x⌋₊ ⌊y⌋₊, abelWeight n * Λ n) -
      (log (log y) - log (log x)) =
      endpoint y - endpoint x + ∫ t in x..y, errorIntegrand t := by
  have hx0 : 0 ≤ x := by linarith
  have hdom (t : ℝ) (ht : t ∈ Set.Icc x y) : 1 < t := by linarith [ht.1]
  have kernelContinuous : ContinuousOn abelKernel (Set.Icc x y) := by
    intro t ht
    have ht0 := (one_pos.trans (hdom t ht)).ne'
    have hlog := (log_pos (hdom t ht)).ne'
    exact (by
      unfold abelKernel
      fun_prop (disch := norm_num [ht0, hlog]) : ContinuousAt abelKernel t).continuousWithinAt
  have weightDeriv (t : ℝ) (ht : t ∈ Set.Icc x y) :
      deriv abelWeight t = -abelKernel t := (hasDerivAt_abelWeight (hdom t ht)).deriv
  have partialSum := sum_mul_eq_sub_sub_integral_mul (fun n => Λ n) (f := abelWeight)
    hx0 hy (fun t ht => (hasDerivAt_abelWeight (hdom t ht)).differentiableAt)
    ((kernelContinuous.neg.congr weightDeriv).integrableOn_Icc)
  simp only [← Chebyshev.psi_eq_sum_Icc] at partialSum
  have derivativeIntegral :
      (∫ t in Set.Ioc x y, deriv abelWeight t * Chebyshev.psi t) =
        -(∫ t in x..y, Chebyshev.psi t * abelKernel t) := by
    rw [← intervalIntegral.integral_of_le hy, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    change deriv abelWeight t * Chebyshev.psi t = -(Chebyshev.psi t * abelKernel t)
    rw [weightDeriv t (𝒳              hy ▸ ht)]
    ring
  rw [derivativeIntegral] at partialSum
  have psiIntegrable : IntervalIntegrable (fun t => Chebyshev.psi t * abelKernel t) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
    apply (integrableOn_mul_sum_Icc (m := 0) (fun n => Λ n) hx0 kernelContinuous.integrableOn_Icc)
      |>.congr_fun _ measurableSet_Icc
    intro t _
    change abelKernel t * (∑ n ∈ 𝓆          0 ⌊t⌋₊, Λ n) = _
    rw [← Chebyshev.psi_eq_sum_Icc, mul_comm]
  have linearIntegrable : IntervalIntegrable (fun t => t * abelKernel t) volume x y :=
    (continuousOn_id.mul kernelContinuous).intervalIntegrable_of_Icc hy
  have baselineIntegral :
      (∫ t in x..y, t * abelKernel t) =
        (log (log y) - (log y)⁻¹) - (log (log x) - (log x)⁻¹) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_baseline (hdom t (𝒳              hy ▸ ht))) linearIntegrable
  have integrandDifference :
      (∫ t in x..y, errorIntegrand t) =
        (∫ t in x..y, Chebyshev.psi t * abelKernel t) - (∫ t in x..y, t * abelKernel t) := by
    rw [← intervalIntegral.integral_sub psiIntegrable linearIntegrable]
    exact intervalIntegral.integral_congr fun t _ => sub_mul _ _ _
  rw [partialSum, integrandDifference, baselineIntegral, endpoint_eq (by linarith), endpoint_eq (by linarith)]
  ring


end KnownAnalysis.LagariasAbel

end

section
open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace KnownAnalysis.LagariasAbel

noncomputable def primePowerSum (x : ℝ) : ℝ :=
  ∑ p ∈ 𝕱            ⌊x⌋₊, ∑ k ∈ 𝒻            (Nat.log p ⌊x⌋₊),
    ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)

theorem registered_from_finite_increment
    (hfinite : ∀ x y : ℝ, 3 ≤ x → x ≤ y →
      primePowerSum y - primePowerSum x - (log (log y) - log (log x)) =
        endpoint y - endpoint x + ∫ t in x..y, errorIntegrand t)
    (hintegrable : IntegrableOn errorIntegrand (Ioi 3))
    (hendpoint : Tendsto endpoint atTop (𝓝 0)) :
    OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  change ∀ᶠ x : ℝ in atTop,
    Tendsto (fun y : ℝ => primePowerSum y - primePowerSum x - (log (log y) - log (log x)))
      atTop (𝓝 ((∫ t in Ioi x, errorIntegrand t) - endpoint x))
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have intervalLimit := intervalIntegral_tendsto_integral_Ioi x
    (hintegrable.mono_set (Ioi_subset_Ioi hx))
    (tendsto_id : Tendsto (fun y : ℝ => y) atTop atTop)
  have limit := (hendpoint.sub (tendsto_const_nhds (x := endpoint x))).add intervalLimit
  have limitValue : 0 - endpoint x + (∫ t in Ioi x, errorIntegrand t) =
      (∫ t in Ioi x, errorIntegrand t) - endpoint x := by ring
  rw [limitValue] at limit
  exact limit.congr' (by
    filter_upwards [eventually_ge_atTop x] with y hy using (hfinite x y hx hy).symm)


end KnownAnalysis.LagariasAbel

end

section
open Filter Finset MeasureTheory Real Set
open scoped ArithmeticFunction.vonMangoldt Topology

namespace KnownAnalysis.LagariasAbel

theorem primePowerSum_diff {x y : ℝ} (hxy : x ≤ y) :
    primePowerSum y - primePowerSum x =
      ∑ n ∈ 𝔍          ⌊x⌋₊ ⌊y⌋₊, abelWeight n * Λ n := by
  have reindex (t : ℝ) :
      primePowerSum t = ∑ n ∈ 𝔍          0 ⌊t⌋₊, abelWeight n * Λ n :=
    LagariasPrimePower.primePowerSum_eq_sum_Ioc ⌊t⌋₊
  have consecutive :=
    𝖖                          (fun n : ℕ => abelWeight n * Λ n)
      (𝕸           ⌊x⌋₊) (Nat.floor_le_floor hxy)
  rw [reindex y, reindex x]
  linarith only [consecutive]

theorem finite_prime_power_increment {x y : ℝ} (hx : 3 ≤ x) (hy : x ≤ y) :
    primePowerSum y - primePowerSum x - (log (log y) - log (log x)) =
      endpoint y - endpoint x + ∫ t in x..y, errorIntegrand t := by
  rw [primePowerSum_diff hy]
  exact signed_mangoldt_increment hx hy

theorem exact_from_effective_psi
    (effective : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x * exp (-c * sqrt (log x))) :
    OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  registered_from_finite_increment
    (fun _ _ hx hy => finite_prime_power_increment hx hy)
    (LagariasPNTBridge.tail_integrable_of_effective_psi effective)
    LagariasPNTBridge.endpoint_tendsto_zero

end KnownAnalysis.LagariasAbel

end

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  KnownAnalysis.LagariasAbel.exact_from_effective_psi
    RHDirect.Stage6EffectivePNT.effective_pnt_psi
