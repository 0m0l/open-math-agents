import OMAReductions.R_Erdos67_erdos_67_variants_complex_R3
import Mathlib
-- Problem: Erdős Problem 67 (the Erdős discrepancy problem), complex variant
-- Proof of the step Erdos67.erdos_67.variants.complex.R3.H2
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/c105b9ba5ecb2fb4a274f29894cdea056c3da215 (files named below)
/-!
# Proof of the step Erdos67.erdos_67.variants.complex.R3.H2

What is proved, in the order of the statement:
* Large-values cardinality bound `|𝒯_L| ≤ exp((log X)^(1/40))` for 1-well-spaced `𝒯_L ⊆ 𝒰_L`.
* Classical de la Vallée Poussin PNT `|ψ(x) - x| ≤ C * x / (log x)^45`.
* Integral Halász bound for multiplicative functions supported on `gcd(n, 6) = 1`: `∫_{e^2}^x ‖S(y)‖ / y^2 dy ≤ C * log
  x * (exp (-M) * (M + 1) + 1 / T)`.
* **Prime reciprocal density and Green–Tao/Selberg `L⁴` restriction for primes** (Lemma 3.5 of Tao 2016): on `P_H = {p
  prime : δ H / 2 ≤ p ≤ δ H}`, the reciprocal sum `∑_{p ∈ P_H} 1 / p` is comparable to `1 / log H` and the discrete `L⁴`
  moment `∑_{k < H} ‖∑_{p ∈ P_H} (1/p) e(-k p / H)‖⁴ ≪_δ 1 / (log H)⁴`.
* (assumed for what follows) the exponential sum bound behind the Richert type bound.
* (assumed for what follows) Euler–Maclaurin summation for the zeta function.
* a Richert type bound for the Riemann zeta function near the line `Re s = 1`.

Most of this file is not new. It repeats accepted files of this repository for Erdős Problem 67 (the Erdős discrepancy
problem), because a proof for one problem cannot import the files of another. With `E` for
`Erdos67.erdos_67.R2.H2.R1.H1` the repeated files are the reductions
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1 and the proofs
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2, E.R1.H3.

Changes: merged into one file, one copy of repeated lemmas, unused lemmas dropped, shorter names and layout, named
hypotheses in slow `nlinarith` calls.

Origin of parts of these files:
* `E.R1.H3` contains a proof of θ(x) ~ x from the PrimeNumberTheoremAnd project
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit 55270df807, Alex Kontorovich, Terence Tao and
  contributors, Apache License 2.0; via proofs/Erdos971.erdos_971.variants.infinite_sequence.R1.H3.lean) and the Selberg
  sieve: Copyright (c) 2023 Arend Mellendijk, Apache License 2.0, from the same project, with parts by Jake Mallen
  (Jayyhk/erdos-lean; via proofs/Erdos884.erdos_884_false_of_hardy_littlewood.lean).
-/
noncomputable section
open AnalyticAt renaming comp→ph,div_const→RQ,div→RR,fun_comp→RP
open AnalyticOn renaming differentiableOn→RO
open AnalyticOnNhd renaming analyticOn→MB,analyticOrderAt_ne_top_of_isPreconnected→MA,div→Mz,eqOn_of_preconnected_of_eventuallyEq→My,eqOn_zero_of_preconnected_of_mem_closure→Mx,fun_pow→Mw,mul→tg,sub→Mv
open ArithmeticFunction renaming IsMultiplicative→dd,LSeriesSummable_vonMangoldt→ gL,LSeries_vonMangoldt_eq_deriv_riemannZeta_div→dV,cardDistinctFactors_apply→BT,cardDistinctFactors→BU,id_apply→fq,moebius_sq_eq_one_of_squarefree→tf,natCoe_apply→ef,pdiv_apply→eV,pmul_apply→BS,prodPrimeFactors_apply→ů,prodPrimeFactors→BR,sum_eq_iff_sum_mul_moebius_eq_on→BQ,sum_eq_iff_sum_smul_moebius_eq_on→BP,vonMangoldt_apply_pow→iE,vonMangoldt_apply_prime→ai,vonMangoldt_apply→BO,vonMangoldt_eq_zero_iff→BN,vonMangoldt_le_log→BM,vonMangoldt_nonneg→ī,vonMangoldt_sum→BL,vonMangoldt→ϛ
open Asymptotics renaming IsBigO→uc,isBigO_iff→j6
open BddAbove renaming union→Vx
open BoundingSieve renaming IsUpperMoebius→wL,errSum→Qb,mainSum→sS,multSum→q0,nu_pos_of_dvd_prodPrimes→Ϟ,prodPrimes_ne_zero→bm,siftedSum→a4,squarefree_of_mem_divisors_prodPrimes→qn
open CStarRing renaming norm_of_mem_unitary→Ux
open Chebyshev renaming psi_eq_sum_Icc→Uw,psi_le_const_mul_self→Uv,psi_nonneg→Uu,psi→a3,theta→Ut
open CompactIccSpace renaming isCompact_Icc→qZ
open Complex renaming I_im→iB,I_re→iA,I_sq→ua,I→Á,Rectangle→ĵ,abs_im_le_norm→lu,abs_re_le_norm→bA,add_im→jk,add_re→ag,conjCLE→yV,conj_I→sh,conj_ofReal→cq,continuous_ofReal→Š,continuous_re→uo,cpow_add→d6,cpow_def_of_ne_zero→ý,cpow_eq_zero_iff→eQ,cpow_neg→d5,exp_add→ŕ,exp_conj→kM,exp_nat_mul→nm,exp_zero→ gA,exp→È,ext_iff→qF,horizontalSegment_eq→DE,im→IA,log→EL,measurable_ofReal→Jg,mem_reProdIm→mP,mul_conj→kL,mul_cpow_ofReal_nonneg→cE,mul_im→sg,mul_re→dU,ne_zero_of_re_pos→sr,neg_re→bR,normSq_add_mul_I→Mu,normSq_apply→bb,normSq_eq_norm_sq→ĺ,normSq→mO,norm_I→jj,norm_conj→cf,norm_cpow_eq_rpow_re_of_pos→Ď,norm_exp_ofReal_mul_I→ò,norm_exp→kK,norm_natCast_cpow_of_pos→pc,norm_natCast_cpow_of_re_ne_zero→lX,norm_natCast→mN,norm_neg'→xA,norm_ofNat→ji,norm_real→Ô,ofReal_add→jh,ofReal_cpow→nl,ofReal_exp→bQ,ofReal_im→ce,ofReal_inv→jg,ofReal_log→Ļ,ofReal_mul→Ϭ,ofReal_natCast→ls,ofReal_ne_zero→t',ofReal_neg→jf,ofReal_ofNat→Bx,ofReal_one→cY,ofReal_pow→n_,ofReal_re→bf,ofReal_sum→n9,ofReal_tsum→vv,ofReal_zero→ϕ,one_cpow→Qa,one_im→je,one_re→cD,re_le_norm→wK,real_smul→xz,re→se,sub_im→P',sub_re→t_,summable_one_div_nat_cpow→xy,verticalSegment_eq→Iz,zero_cpow→Mt
open ContMDiff renaming contDiff→Us
open Continuous renaming const_cpow→sQ,div_const→RL,div→qm,fourierInv_fourier_eq→RK,integrableOn_Ioc→p0,intervalIntegrable→pb,inv₀→ay,mul→fc,neg→RJ,smul→wJ,tendsto'→RI
open ContinuousLinearMap renaming hasDerivAt→Bw,toSpanSingleton_zero→Bv
open ContinuousNeg renaming continuous_neg→P_
open ContinuousOn renaming abs→Nn,div→un,integrableOn_Icc→n8,intervalIntegrable→Nm,mul→Nl,pow→Nk,rpow→Nj
open ContinuousWithinAt renaming cpow→BK
open Decidable renaming not_not→vu,not_or_of_imp→Ur
open DifferentiableAt renaming const_cpow→nk,cpow→EK,differentiableWithinAt→EJ,div→EI,fun_finsetProd→lQ,mul→EH
open DifferentiableOn renaming analyticAt→nj,analyticOnNhd→EG,diffContOnCl→EF,div→qk,isExactOn_ball→EE,sub→qj
open DifferentiableWithinAt renaming div→xx
open ENNReal renaming continuous_ofReal→sp,measurable_ofReal→jD,ofReal_le_ofReal→eP,ofReal_lt_top→f8,ofReal_ne_top→lP,ofReal_tsum_of_nonneg→ g3,ofReal→ō,toReal_mono→vt,toReal_ofReal→f7,tsum_le_tsum→mM
open EmbeddingLike renaming map_eq_zero_iff→Ms
open Equiv renaming Perm→jC
open Filter renaming Tendsto→ĳ,atTop→ó,eventually_atTop→Ŝ,eventually_ge_atTop→fL,eventually_gt_atTop→so,liminf_le_of_frequently_le'→ ol,liminf→ g2,mem_atTop→Mr,tendsto_add_atTop_nat→iu,tendsto_atTop_add_const_right→nx,tendsto_id→Iy,tendsto_neg_atTop_atBot→yU,tendsto_pow_atTop→Jf
open Filter.Eventually renaming of_forall→Ä
open Filter.EventuallyEq renaming deriv_eq→Ni
open Filter.Frequently renaming of_forall→m7
open Filter.Tendsto renaming const_mul→xw,sub→ED
open Finset renaming Icc_eq_empty→wI,Icc→Ã,Ico→Į,Ioc→æ,abs_sum_le_sum_abs→jN,card_bij→qY,card_filter_add_card_filter_not→m6,card_insert_of_notMem→qX,card_le_card_of_injOn→it,card_le_card→Ū,card_union_of_disjoint→qE,card_univ→yT,disjoint_filter_filter→qD,disjoint_filter→fR,disjoint_left→ g6,dvd_prod_of_mem→um,filter_congr→ey,filter_filter→m5,filter_subset_filter→sd,filter_subset→vs,filter→te,induction_on→nw,le_sup→td,mem_Icc→Ç,mem_Ico→aO,mem_Ioc→ĩ,mem_biUnion→js,mem_coe→ah,mem_erase→ gK,mem_filter→Æ,mem_image→bG,mem_insert_of_mem→Ĩ,mem_insert_self→Ť,mem_insert→ė,mem_of_mem_filter→tc,mem_powerset→ex,mem_product→c0,mem_range→ċ,mem_sdiff→kU,mem_singleton→bc,mem_union→ gJ,mem_univ→dc,mul_sum→à,notMem_empty→nv,prod_congr→aN,prod_const_one→u_,prod_const→fQ,prod_cons→yS,prod_div_distrib→fn,prod_eq_zero_iff→t8,prod_insert→cZ,prod_inv_distrib→kT,prod_le_one→ oj,prod_le_prod→Ϛ,prod_mul_distrib→kS,prod_ne_zero_iff→t7,prod_nonneg→ oi,prod_pos→qW,prod_pow→qV,prod_primes_dvd→ul,prod_singleton→u9,range→õ,sum_add_distrib→Ŕ,sum_biUnion→xv,sum_bij→m4,sum_boole→qi,sum_coe_sort→wH,sum_comm→İ,sum_congr→É,sum_const→ļ,sum_div→sn,sum_empty→ gI,sum_eq_single→m3,sum_eq_zero→Ō,sum_erase_add→vr,sum_fiberwise_of_maps_to→f6,sum_filter_add_sum_filter_not→nt,sum_filter→ď,sum_image→ee,sum_insert→Ğ,sum_ite_eq'→xt,sum_ite_eq_of_mem'→ gz,sum_le_sum_of_subset_of_nonneg→Õ,sum_le_sum→Ò,sum_mul_sum→ oh,sum_mul→ř,sum_nbij'→qh,sum_nonneg→ĝ,sum_product→jr,sum_range_add_sum_Ico→qU,sum_range_one→vq,sum_range_succ'→fP,sum_range_succ→ gy,sum_sub_distrib→bD,sum_union→ed,univ→ab
open Finsupp renaming add_apply→cd,single_eq_same→ţ
open Fintype renaming card_fin→yC,prod_sum→yB
open Function renaming Injective→iD,comp_apply→bn,mem_support→Θ,onFun→yR,support_subset_iff→Vv,support→Vw,uncurry→Vu,update→Vt
open HasCompactSupport renaming of_support_subset_isCompact→DD
open HasDerivAt renaming add_const→RH,comp→wG,const_cpow→sN,fun_sum→uk,mul_const→RE,mul→RG,neg→RD
open Int renaming cast_one→Mq,fract→RC,measurable_floor→n7
open IntervalIntegrable renaming continuousOn_mul→BJ
open IsClosed renaming union→Vs
open IsCompact renaming bddAbove_image→Uq,diff→Up,reProdIm→Uo
open IsOpen renaming mem_nhds→qT
open LSeries renaming term_nonneg→vp
open List renaming Perm→jB,count_cons→DC,count_finRange→yA,count→ g5,finRange→uj,map_cons→Ix,mem_ofFn→ui,ofFn_eq_map→BI,ofFn_succ→tb,ofFn→al,perm_iff_count→ og,prod_ofFn→EC
open List.Perm renaming cons_inv→Um,map→Ul
open Measurable renaming comp→pg,ite→xs,of_discrete→RB
open MeasurableEquiv renaming prodComm→Iw
open MeasureTheory renaming AEStronglyMeasurable→cO,IntegrableOn→Ð,Integrable→ö,Ioi_ae_eq_Ici→Ry,IsFiniteMeasure→Nd,Measure→vo,ae_of_all→qf,ae_restrict_iff'→Ϗ,ae_restrict_mem→ŝ,ae_restrict_of_ae_restrict_of_subset→qC,aestronglyMeasurable_const→e8,integrableOn_const→ħ,integrableOn_univ→Je,integrable_finset_sum→BH,integrable_indicator_iff→yz,integral_Icc_eq_integral_Ioc→Ű,integral_Ici_eq_integral_Ioi→j5,integral_Ioc_eq_integral_Ioo→cn,integral_add_compl→ gx,integral_add→dT,integral_biUnion_finset→Mp,integral_congr_ae→Ł,integral_const_mul→Ù,integral_div→Uk,integral_finset_sum→fK,integral_image_eq_integral_abs_deriv_smul→Mo,integral_indicator→ci,integral_integral_swap→ba,integral_mono_ae→t6,integral_mono→yy,integral_mul_const→bk,integral_nonneg→bP,integral_sub_right_eq_self→wF,integral_tsum→yx,intervalIntegral_tendsto_integral_Ioi→Mn,intervalIntegral_tendsto_integral→sm,lintegral_liminf_le→EB,norm_integral_le_integral_norm→ı,ofReal_integral_eq_lintegral_ofReal→ś,self_mem_ae_restrict→pZ,setIntegral_congr_fun→ð,setIntegral_const→cN,setIntegral_indicator→er,setIntegral_le_integral→dq,setIntegral_mono_on→ú,setIntegral_mono_set→Ĺ,setIntegral_nonneg→dS,setIntegral_union→ő,setIntegral_univ→Mm,tendsto_integral_of_dominated_convergence→a0
open MeasureTheory.Integrable renaming bdd_mul→jq,const_mul→RA,of_bound→Rz
open MeasureTheory.IntegrableOn renaming congr_fun→Ng,mono_set→Nf,of_bound→aM
open MeasureTheory.LocallyIntegrableOn renaming integrableOn_of_isBigO_atTop→Bu
open MeasureTheory.Measure renaming integral_comp_mul_left→cC,measurePreserving_neg→qg,prod_restrict→jp,volume_eq_prod→bz
open MeasureTheory.MeasureSpace renaming volume→Þ
open Metric renaming ball_subset_closedBall→qB,ball→vn,closedBall_subset_ball→qA,closedBall_subset_closedBall→n6,closedBall→yw,closure_closedBall→sM,isOpen_ball→ of,mem_ball_self→vm,mem_ball→lO,mem_closedBall→lW,sphere→ta
open MulZeroClass renaming mul_zero→aP,zero_mul→ă
open Nat renaming Coprime→Û,Prime→Ü,add_le_add_right→yv,add_sub_cancel→dp,card_Icc→dn,cast_div_le→EA,cast_le→ϟ,cast_mul→cm,cast_ne_zero→DB,cast_nonneg'→Bt,cast_nonneg→Č,cast_one→ϔ,cast_pow→Ϣ,cast_prod→is,cast_sub→eO,cast_sum→qz,cast_zero→pf,cast→Uh,ceil_le→fO,ceil_pos→Ml,ceil→n5,coprime_comm→il,coprime_of_dvd→Bs,coprime_of_squarefree_mul→cB,div_add_mod→sK,div_dvd_of_dvd→Br,div_le_div_right→ep,div_le_self→m1,div_mul_cancel→b6,div_pos→fN,divisors_filter_dvd_of_dvd→ik,divisors→ġ,dvd_gcd→yu,dvd_mul_right→BG,dvd_of_mem_divisors→û,dvd_of_mem_primeFactors→Ĉ,dvd_one→Nc,eq_of_mul_eq_mul_left→eU,eq_zero_or_pos→dm,factorial→dA,factorization_eq_zero_of_not_dvd→œ,factorization_mul→a5,floor_le_floor→Bq,floor_le→Ċ,floor_lt→Mk,floor_mono→j4,floor_natCast→qy,floor→eN,gcd_dvd_left→Δ,gcd_dvd_right→bt,gcd_eq_zero_iff→yQ,gcd_mul_left→DA,gcd→č,lcm_dvd_iff→Ez,lcm→wE,le_floor_iff→eM,le_floor→aW,le_induction→sc,le_log_of_pow_le→ys,le_of_dvd→ũ,le_sqrt→Nb,log→wD,lt_floor_add_one→bj,lt_pow_succ_log_self→fm,lt_succ_iff→m0,lt_two_pow_self→cS,measurable_floor→cl,mem_divisors→ķ,mem_primeFactors→Ă,minFac_dvd→Iv,minFac_prime→Dz,modEq_zero_iff_dvd→ gw,mod_eq_of_lt→Dy,mod_lt→t5,mod_modEq→Jd,mul_div_cancel'→ĉ,mul_div_cancel_left→vk,mul_le_mul→Iu,mul_ne_zero→Ey,mul_pos→kR,ne_of_lt→wC,not_dvd_ordCompl→n4,odd_iff→Na,one_le_iff_ne_zero→é,one_le_two_pow→j3,ordProj_dvd→bx,pos_of_dvd_of_pos→xq,pos_of_mem_divisors→vj,pos_of_ne_zero→b0,pow_le_pow_left→yP,pow_le_pow_right→ϒ,pow_log_le_self→jo,primeFactorsList_unique→s_,primeFactors_mono→xp,primeFactors→Dx,prime_dvd_prime_iff_eq→Ķ,prime_iff→Jc,prime_of_mem_primeFactors→ù,prime_two→u8,prod_primeFactors_dvd→uh,prod_primeFactors_of_squarefree→Ŗ,sqrt_le'→Mj,sqrt→Ϯ,squarefree_iff_prime_squarefree→pe,squarefree_mul_iff→mK,succ_eq_add_one→pa,succ_ne_zero→Dw,sum_divisorsAntidiagonal'→db,sum_divisorsAntidiagonal→sJ,totient_pos→mZ,totient→ľ,zero_le→kQ,zero_mod→Mi
open Nat.Coprime renaming coprime_dvd_left→cM,coprime_dvd_right→sl,disjoint_primeFactors→P8,gcd_eq_one→P7,mul_dvd_of_dvd_of_dvd→m2,mul_left→sL,primeFactors_mul→P6
open Nat.Prime renaming coprime_iff_not_dvd→Uj,dvd_mul→vl,ne_zero→Ui,prime→xr
open Neg renaming neg→Vr
open NormOneClass renaming norm_one→ni
open Pi renaming add_apply→qS,div_apply→qR,neg_apply→M',one_apply→M_,sub_apply→xo
open Prod.mk renaming injEq→j2
open RCLike renaming continuous_ofReal→s9
open Real renaming abs_rpow_of_nonneg→u7,add_one_le_exp→Ú,arctan_inv_of_neg→Jb,arctan_inv_of_pos→Ja,continuous_fourierChar→jn,exp_add→ě,exp_le_exp→þ,exp_le_one_iff→eT,exp_log→Ϸ,exp_nat_mul→bV,exp_neg→ϵ,exp_nonneg→Dv,exp_one_lt_d9→au,exp_pos→Ý,exp_sum→vi,exp_zero→Is,exp→Â,fourier_real_eq_integral_exp_smul→Ē,le_log_iff_exp_le→vh,le_sqrt→qe,log_div→Ů,log_exp→ā,log_le_log→ß,log_le_rpow_div→ns,log_le_sub_one_of_pos→Ī,log_lt_iff_lt_exp→vg,log_lt_log→mJ,log_mul→ap,log_natCast_nonneg→u6,log_nonneg→ä,log_one→f5,log_pos→Ŧ,log_pow→Ĵ,log_rpow→ug,log_two_gt_d9→da,log_two_lt_d9→pd,log→À,lt_log_iff_exp_lt→lU,measurable_exp→ oe,measurable_log→eS,mul_self_sqrt→jM,norm_eq_abs→ew,norm_of_nonneg→Ê,one_le_exp→sk,one_le_rpow→eu,one_le_sqrt→qQ,one_rpow→kP,pi_gt_three→qP,pi_lt_four→sj,pi_pos→fJ,pi→Ì,rpow_add→Ω,rpow_def_of_pos→Ė,rpow_eq_pow→Vq,rpow_le_one_of_one_le_of_nonpos→ od,rpow_le_rpow_of_exponent_le→Ę,rpow_le_rpow_of_nonpos→jm,rpow_le_rpow→dR,rpow_mul→am,rpow_natCast→ŋ,rpow_neg_one→Ξ,rpow_neg→Ĳ,rpow_nonneg→ g4,rpow_one→kO,rpow_pos_of_pos→ϑ,rpow_two→cp,sq_sqrt→ϴ,sqrt_div→ o',sqrt_eq_rpow→ϡ,sqrt_le_left→Bp,sqrt_le_sqrt→ck,sqrt_mul→co,sqrt_nonneg→Ě,sqrt_one→uf,sqrt_pos→kN,sqrt_sq→I',sqrt→Ø,summable_nat_rpow_inv→jL,tendsto_log_atTop→aT,tendsto_sqrt_atTop→u5,volume_real_Ioc_of_le→bW,zero_rpow→Ew
open SelbergSieve renaming level→Đ,toBoundingSieve→ç
open Set renaming EqOn→ gv,Icc_subset_Icc→pY,Icc→Ó,Ico_subset_Icc_self→vf,Ico→bs,Iic_union_Ioi→yr,Iio→ oc,InjOn→sa,Ioc_disjoint_Ioc_of_le→Γ,Ioc_subset_Icc_self→aC,Ioc_union_Ioc_eq_Ioc→bd,Ioc_union_Ioi_eq_Ioi→Du,Ioc→ô,Ioi→eK,Ioo→bO,MapsTo→pX,compl_Ioi→Mh,disjoint_left→aV,disjoint_singleton_right→mI,disjoint_union_right→lo,indicator_nonneg→yq,indicator_of_mem→iz,indicator_of_notMem→fM,indicator→į,inter_eq_right→fI,left_mem_uIcc→Rx,mapsTo_image→ r',mem_Icc→Ŏ,mem_Ici→eo,mem_Ico→yp,mem_Iic→yo,mem_Iio→iy,mem_Ioc→M9,mem_Ioi→aB,mem_iUnion→Ir,mem_ofPred_eq→qx,mem_setOf_eq→Dt,mem_union→dz,notMem_ofPred_iff→I_,range→Rw,right_mem_uIcc→P5,sdiff_subset_sdiff_left→yO,subset_sdiff→Ug,uIcc_of_le→ņ,uIoc_of_le→wB,uIoo_of_le→wA,uIoo→P4
open Set.Finite renaming mem_toFinset→eL
open Squarefree renaming squarefree_of_dvd→Ň
open Subtype renaming val→Ev
open Summable renaming hasSum_iff_tendsto_nat→Vp,tsum_add→fp,tsum_eq_add_tsum_ite→Vo,tsum_le_tsum→lA,tsum_mono→Vn,tsum_mul_tsum→fo,tsum_strict_mono→Vm
open SummationFilter renaming unconditional_filter→Iq
open VectorFourier renaming fourierIntegral_continuous→cL
open ZMod renaming natCast_eq_zero_iff→fb,natCast_rightInverse→t4,val_cast_of_lt→yn
open _root_ renaming AnalyticOnNhd→RN,ArithmeticFunction→Ģ,BddAbove→Qc,BoundingSieve→q1,CompleteSpace→RM,ContDiff→sR,ContinuousAt→sP,Continuous→Ĥ,DifferentiableOn→t9,Disjoint→jE,Fin→ ok,HasCompactSupport→sO,HasDerivAt→lr,IntervalIntegrable→bl,IsPreconnected→P9,IsPrimePow→lq,LSeries→Un,MeasurableSet→mL,MeasurableSpace→Nh,Measurable→ao,NeZero→It,NormedAddCommGroup→sb,NormedSpace→lV,Set→s8,Squarefree→í,Summable→ë,ZMod→ r_,abs_eq_self→Vl,abs_le→ij,abs_mul→ii,abs_neg→ve,abs_nonneg→ln,abs_of_neg→Ip,abs_of_nonneg→Œ,abs_of_nonpos→Rv,abs_of_pos→ϙ,abs_pos→Uf,abs_sub_abs_le_abs_sub→Bo,abs_sub_comm→Ϙ,abs_zero→Ds,add_assoc→ gH,add_comm→Dr,add_le_add_iff_left→qw,add_le_add_iff_right→Dq,add_left_injective→lm,add_mul→I9,add_nonneg→Io,add_sub_cancel_left→qv,add_zero→ax,aestronglyMeasurable_of_tendsto_ae→ r9,analyticAt_const→Mg,analyticAt_id→jl,analyticOnNhd_const→Eu,analyticOrderAt_eq_zero→nh,analyticOrderAt→ ob,analyticOrderNatAt→Ġ,and_comm→P3,and_true→P2,congrArg→pW,continuousAt_const→ll,continuousAt_id→j1,continuousOn_const→Ϻ,continuousOn_id→cF,continuousOn_inv₀→qu,continuous_const→Ő,continuous_finset_sum→ o_,continuous_id→ec,continuous_iff_continuousAt→vd,convex_halfSpace_re_gt→Bn,deriv_const'→Ue,deriv_div_const→M8,deriv_fun_sub→Ru,deriv→I7,differentiableAt_const→n3,differentiableAt_fun_id→ng,differentiableAt_id→Et,differentiableAt_riemannZeta→u4,differentiableOn_const→Bm,dist_eq_norm→Bl,div_div→Bk,div_eq_div_iff→P1,div_eq_iff→ r8,div_eq_inv_mul→ch,div_eq_mul_inv→aw,div_le_div_iff₀→ģ,div_le_div_of_nonneg_left→ą,div_le_div_of_nonneg_right→ñ,div_le_div₀→mH,div_le_iff₀→Ņ,div_le_one→ϗ,div_le_self→lT,div_lt_iff₀→eb,div_lt_one→Ŋ,div_mul_cancel₀→I6,div_mul_div_comm→Mf,div_mul_eq_mul_div→lk,div_ne_zero→Vk,div_nonneg→bi,div_one→Bj,div_pos→vc,div_pow→fl,div_sub_div→Dp,dvd_mul_left→Ud,dvd_mul_right→Rt,dvd_pow_self→Uc,eq_comm→I5,eq_neg_of_add_eq_zero_left→lj,eq_or_eq_neg_of_abs_eq→Bi,eq_or_ne→Do,exists_nat_gt→ym,geom_sum_eq→Vj,gt_mem_nhds→Vi,hasDerivAt_const→Me,hasDerivAt_id→yl,hasDerivAt_iff_tendsto_slope→j0,hasDerivAt_neg'→M7,if_congr→P0,if_ctx_congr→kJ,if_neg→κ,if_pos→ŉ,iff_false→Md,inf_le_left→Vh,integrableOn_Ioi_rpow_of_lt→et,integrableOn_exp_mul_Ioi→br,integrableOn_exp_mul_complex_Iic→sI,integrableOn_exp_mul_complex_Ioi→sH,integrable_inv_one_add_sq→Ľ,integral_Ioi_rpow_of_lt→ gG,integral_exp_mul_Ioi→e7,integral_exp_mul_complex_Iic→u3,integral_exp_mul_complex_Ioi→jZ,integral_inv_of_pos→j8,integral_rpow→ea,integral_univ_inv_one_add_sq→u2,intervalIntegrable_const→fZ,intervalIntegrable_iff_integrableOn_Ioc_of_le→mY,inv_anti₀→pV,inv_div→Ub,inv_inv→I4,inv_le_comm₀→li,inv_le_one_of_one_le₀→dl,inv_lt_one_of_one_lt₀→yN,inv_lt_zero→Vg,inv_mul_cancel₀→ig,inv_mul_eq_div→PZ,inv_ne_zero→dy,inv_nonneg→ gu,inv_pos→qd,inv_pow→Ua,isCompact_singleton→qt,isCompact_uIcc→PY,isLittleO_log_rpow_atTop→yk,isOpen_compl_iff→Mc,isOpen_ne→Mb,isPrimePow_nat_iff→ gt,ite_and→n0,ite_eq_right_iff→fk,ite_zero_mul_ite_zero→BF,ite_zero_mul→fj,le_antisymm→Dn,le_div_iff₀→ń,le_max_left→cK,le_max_of_le_left→I3,le_max_right→aA,le_min→en,le_mul_of_one_le_right→Bh,le_of_eq→cJ,le_of_lt→fY,le_of_not_ge→T',le_of_tendsto→yj,le_or_gt→PX,le_rfl→ϫ,le_total→Dl,le_trans→Ŀ,logDeriv_fun_pow→Ma,logDeriv_pow→Bg,logDeriv_prod→Rs,logDeriv→Dk,lt_add_iff_pos_right→Dj,lt_div_iff₀→qO,lt_max_of_lt_left→I0,lt_of_le_of_lt→dk,lt_of_le_of_ne→pU,lt_of_lt_of_le→è,lt_of_not_ge→Bf,lt_or_gt_of_ne→pT,lt_self_iff_false→IZ,lt_top_iff_ne_top→sG,lt_trans→lh,lt_trichotomy→Rr,map_mul→nZ,map_natCast→Vf,map_sum→T_,max_eq_left→Ve,max_eq_right→T9,measurableEmbedding_neg→yM,measurableSet_Icc→ã,measurableSet_Ici→bF,measurableSet_Ico→ie,measurableSet_Iic→ic,measurableSet_Iio→sF,measurableSet_Ioc→ï,measurableSet_Ioi→Ĕ,measurableSet_Ioo→IY,measurableSet_le→t3,measurable_const→ü,measurable_fst→ib,measurable_id→ŭ,measurable_of_countable→bE,measurable_snd→dj,measure_Icc_lt_top→ş,measure_Ioc_lt_top→aK,mem_closedBall_iff_norm→yL,mem_nhds_iff→Be,min_eq_left→ gE,min_eq_right→fi,min_le_left→a7,min_le_right→Ũ,mul_add→T8,mul_assoc→ŏ,mul_comm_div→T7,mul_comm→ak,mul_div_assoc→mE,mul_div_cancel₀→IW,mul_div→IX,mul_eq_left₀→PW,mul_eq_mul_left_iff→Ek,mul_eq_zero→Di,mul_inv_cancel₀→ia,mul_ite_zero→dQ,mul_le_mul_iff_right₀→yK,mul_le_mul_of_nonneg_left→Å,mul_le_mul_of_nonneg_right→Ï,mul_le_mul→ĸ,mul_le_of_le_one_right→Bd,mul_lt_mul''→T6,mul_lt_mul_of_pos_left→Bc,mul_ne_zero→Dh,mul_neg→Bb,mul_nonneg→Ř,mul_one_div_cancel→ r7,mul_one_div→jA,mul_one→ϳ,mul_pos→kI,mul_pow→az,ne_eq→lS,ne_of_gt→wz,ne_of_mem_of_not_mem→Dg,ne_zero_of_dvd_ne_zero→Ba,neg_add→T5,neg_div_neg_eq→PV,neg_le_sub_iff_le_add→BE,neg_mul→qc,neg_ne_zero→Vd,neg_zero→PT,nhdsWithin_le_nhds→In,nhdsWithin→ r5,nhds→pS,norm_add_le_of_le→IV,norm_add_le→a6,norm_div→lg,norm_inv→jz,norm_le_norm_sub_add→pR,norm_mul→ê,norm_ne_zero_iff→L',norm_neg→nf,norm_nonneg→ì,norm_pos_iff→h_,norm_pow→sE,norm_prod→qb,norm_sub_le→e6,norm_sub_norm_le→fh,norm_sum_le→ŧ,norm_toNNReal→Rq,norm_tsum_le_tsum_norm→ŗ,norm_zero→L_,not_and→IU,not_le→ r2,not_lt→A',not_or→wy,nsmul_eq_mul→ϖ,ofReal_norm_eq_enorm→Df,one_add_one_eq_two→Im,one_div_le_one_div_of_le→đ,one_div_mul_eq_div→ gs,one_div_mul_one_div→j7,one_div_pos→Vc,one_div_pow→š,one_div→aS,one_le_div→jc,one_le_inv₀→Rp,one_le_pow₀→mD,one_lt_div→Il,one_mul→ŀ,one_ne_zero→Vb,one_pos→T4,one_pow→vb,pow_add→nY,pow_eq_zero_iff'→L9,pow_le_pow_left₀→ē,pow_lt_pow_left₀→Ik,pow_mul→sD,pow_ne_zero→pQ,pow_nonneg→ gr,pow_one→va,pow_pos→ť,pow_succ→pP,primorial→fg,reduceDIte→Ij,riemannZeta_eulerProduct_tprod→t0,riemannZeta_ne_zero_of_one_le_re→sC,riemannZeta_ne_zero_of_one_lt_re→sB,riemannZeta→b8,self_mem_nhdsWithin→Ej,slope_def_field→u1,smul_eq_mul→ğ,smul_zero→yJ,sq_abs→Ii,sq_le_sq'→ι,sq_nonneg→ÿ,sq_pos_of_pos→d_,squeeze_zero_norm'→ r0,starRingEnd→Ą,star_ne_zero→T3,sub_add_cancel→PS,sub_eq_add_neg→pO,sub_eq_zero→Va,sub_lt_self→U',sub_ne_zero_of_ne→IT,sub_ne_zero→U_,sub_neg_eq_add→pN,sub_nonneg→an,sub_pos→u',sub_self→wx,sub_zero→pM,summable_geometric_of_lt_one→Ā,summable_nat_add_iff→e5,summable_of_ne_finset_zero→ww,summable_zero→Ro,tendsto_const_nhds→aJ,tendsto_inv_atTop_zero→h9,tendsto_natCast_atTop_atTop→aR,tendsto_nhds_unique→Ei,tendsto_order→Rn,tendsto_zero_iff_norm_tendsto_zero→ rZ,true_and→h8,tsum_congr→dP,tsum_eq_sum→U9,tsum_eq_tsum_of_ne_zero_bij→kH,tsum_eq_zero_add'→IS,tsum_geometric_of_lt_one→av,tsum_mul_left→Ś,tsum_nonneg→dx,two_mul→T2,two_ne_zero→U8,zero_add→h7,zero_le_one→ň,zero_lt_one→ gD,zero_lt_two→ue,zero_pow→De,zpow_neg→PR,zpow_two→PQ
open circleIntegral renaming norm_two_pi_i_inv_smul_integral_le_of_norm_le_const→I8
open intervalIntegral renaming integral_add_adjacent_intervals→ gF,integral_add→cc,integral_comp_mul_left→Es,integral_comp_neg→Er,integral_comp_sub_right→Ep,integral_congr→lN,integral_const_mul→a_,integral_const→bN,integral_eq_sub_of_hasDerivAt→Eo,integral_mono_on→dW,integral_mul_deriv_eq_deriv_mul→En,integral_neg→mG,integral_nonneg→Em,integral_of_le→î,integral_sub→mF,integral_symm→El,intervalIntegrable_rpow'→jd,norm_integral_le_integral_norm→bC,norm_integral_le_of_norm_le_const→f4
section
open Filter Finset Complex
open scoped Topology Classical BigOperators
def PP:Prop:=∀η:ℝ,0<η→∃pL:ℕ,2≤pL∧∀wu:ℕ,pL≤wu→∃A:ℝ,1≤A∧∀X:ℕ,A≤(X:ℝ)→∀H∈Ã pL wu,∀z:ℕ→ta (0:ℂ) 1,let g:ℕ→ℂ:=fun n=>if n=0 then 0 else n.factorization.prod fun p e=>(z p).1^e;(∀(q:ℕ)(χ:DirichletCharacter ℂ q)(t:ℝ),1≤q→(q:ℝ)≤A→|t|≤A*(X:ℝ)→A<∑p∈(Ã 1 X).filter Ü,(1-(g p*star (χ (p:r_ q))*È (-Á*t*À (p:ℝ))).re)/(p:ℝ))→∀α:ℝ,∑n∈Ã (Ϯ X+1) X,(1/((H:ℝ)*(n:ℝ)))*‖∑j∈Ã 1 H,g (n+j)*È (2*Ì*Á*α*(j:ℂ))‖≤η*À (X:ℝ)
def PN:Prop:=∀(h:ℕ),1≤h→∀(δ η:ℝ),0<δ→δ≤1/4→0<η→∀pL:ℕ,2≤pL→∃(wu:ℕ)(A:ℝ),pL≤wu∧1≤A∧∀X:ℕ,A≤(X:ℝ)→∀g:ℕ→ℂ,(∀n:ℕ,‖g n‖≤1)→∃H∈Ã pL wu,let Dc:Finset ℕ:=(Ã (n5 (δ*(H:ℝ)/2)) (eN (δ*(H:ℝ)))).filter Ü;let L:ℝ:=∑n∈Ã (Ϯ X+1) X,(1:ℝ)/(n:ℝ);‖(1/(L:ℂ))*∑n∈Ã (Ϯ X+1) X,(1/(n:ℂ))*∑p∈Dc,∑j∈Ã 1 H,if j+p*h≤H then((if p∣n+j then(1:ℂ)else 0)-1/(p:ℂ))*g (n+j)*star (g (n+j+p*h))else 0‖≤η*(H:ℝ)/À (H:ℝ)
def H':Prop:=∀δ:ℝ,0<δ→δ≤1/4→∃(C:ℝ)(pL:ℕ),0<C∧2≤pL∧∀H:ℕ,pL≤H→let Dc:Finset ℕ:=(Ã (n5 (δ*(H:ℝ)/2)) (eN (δ*(H:ℝ)))).filter Ü;1/(4*À (H:ℝ))≤(∑p∈Dc,(1:ℝ)/(p:ℝ))∧(∑p∈Dc,(1:ℝ)/(p:ℝ))≤2/À (H:ℝ)∧∑k∈õ H,‖∑p∈Dc,((1:ℂ)/(p:ℂ))*È (-2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ)))‖^4≤C/À (H:ℝ)^4
end
section
open Finset Real
open scoped Classical BigOperators
lemma gi(m:ℕ):∏p∈(æ m (2*m)).filter Ü,p∣Nat.choose (2*m) m:=by
 have iW:∀p∈(æ m (2*m)).filter Ü,p∣Nat.choose (2*m) m:=by
  intro p hp;simp only[Æ,ĩ]at hp;have h1:p∣(2*m).factorial:=hp.2.dvd_factorial.2 hp.1.2;have h2:¬p∣m.factorial:=fun h=>by have:=hp.2.dvd_factorial.1 h;omega
  have h3:Nat.choose (2*m) m*(m.factorial*m.factorial)=(2*m).factorial:=by
   have:=Nat.choose_mul_factorial_mul_factorial (show m≤2*m by omega);have ϰ:2*m-m=m:=by omega
   rw[ϰ]at this;linarith
  rw[←h3]at h1;rcases hp.2.dvd_mul.1 h1 with h|h;·exact h
  ·exfalso;rcases hp.2.dvd_mul.1 h with h'|h'<;>exact h2 h'
 exact ul _ (fun p hp=>(Æ.mp hp).2.prime) iW
lemma d8(m:ℕ):∑p∈(æ m (2*m)).filter Ü,À (p:ℝ)≤(2*m:ℝ)*À 2:=by
 by_cases hm:m=0;·subst hm;simp
 ·have uI:0<Nat.choose (2*m) m:=Nat.choose_pos (by omega);have CB:∏p∈(æ m (2*m)).filter Ü,p≤Nat.choose (2*m) m:=ũ uI (gi m);have wl:Nat.choose (2*m) m≤2^(2*m):=by have h:=Nat.sum_range_choose (2*m);have mu:m∈õ (2*m+1):=ċ.2 (by omega);exact(Finset.single_le_sum (fun _ _=>kQ _) mu).trans h.le
  have rx:((∏p∈(æ m (2*m)).filter Ü,p:ℕ):ℝ)≤(2:ℝ)^(2*m):=by exact_mod_cast CB.trans wl
  have xQ:(0:ℝ)<((∏p∈(æ m (2*m)).filter Ü,p:ℕ):ℝ):=by rw[is];exact qW fun p hp=>by have:=(Æ.mp hp).2.pos;positivity
  have uN:=ß xQ rx;rw[is,Real.log_prod (fun p hp=>by have:=(Æ.mp hp).2.pos;positivity),Ĵ]at uN;simpa[cm]using uN
end
section
open Finset MeasureTheory Set
open scoped Classical
def Ig:Prop:=∃PL:ℝ,∀X T:ℝ,PL≤X→1≤T→T≤X/2→let PU:=Â (À X^(9799/10000:ℝ));let QU:=Â (À X/À (À X));let HU:=À X^(201/10000:ℝ);∀f:ℕ→ℂ,(∀n,‖f n‖≤1)→∀v∈Ã ⌊HU*À PU⌋₊ ⌊HU*À QU⌋₊,∀cG:Finset ℝ,(∀t∈cG,t∈Ó (-T) T∧1/À X^(100:ℕ)≤‖∑p∈(Ã ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ü,f p*(p:ℂ)^(-(1+Á*t))‖)→(∀st∈cG,∀ss∈cG,st≠ss→1≤|st-ss|)→(cG.card:ℝ)≤Â (À X^(1/40:ℝ))
end
section
open Finset Real MeasureTheory
open scoped Classical BigOperators
def PO:Prop:=∃C:ℝ,0<C∧∀u h:ℝ,2≤u→2≤h→(((Ã 1 ⌊u+h⌋₊).filter (fun p=>Ü p∧u<(p:ℝ))).card:ℝ)≤C*h/À h
lemma cX(N:ℕ):∑p∈(Ã 1 N).filter Ü,À (p:ℝ)≤4*(N:ℝ):=by
 have IH:0<À 2:=Ŧ (by norm_num);have KK:À 2≤1:=by linarith[Ī (by norm_num:(0:ℝ)<2)]
 suffices∀n:ℕ,∑p∈(Ã 1 n).filter Ü,À (p:ℝ)≤4*À 2*(n:ℝ)by have h:=this N;have hN:(0:ℝ)≤N:=Č N;nlinarith
 intro n;induction n using Nat.strong_induction_on with
 |_ n ih=>
  by_cases hn:n≤1
  ·have wj:(Ã 1 n).filter Ü=∅:=by ext p;simp only[Æ,Ç,nv,Md,IU];intro _ hp;have:=hp.two_le;omega
   rw[wj,gI];positivity
  ·push_neg at hn;set m:=n/2 with GV;have Kz:m<n:=by omega
   have p7:∀p:ℕ,0≤À (p:ℝ):=fun p=>by
    by_cases w2:p=0;·subst w2;simp
    ·exact ä (by exact_mod_cast(by omega:1≤p))
   by_cases iY:Even n
   ·have Ol:n=2*m:=by rcases iY with⟨k,rfl⟩;omega
    have ϰ:(Ã 1 n).filter Ü⊆(Ã 1 m).filter Ü∪(æ m (2*m)).filter Ü:=by
     intro p hp;simp only[Æ,Ç,gJ,ĩ]at hp⊢;by_cases Kc:p≤ m;·left;exact⟨⟨hp.1.1,Kc⟩,hp.2⟩
     ·right;exact⟨⟨by omega,by omega⟩,hp.2⟩
    have h1:=Õ ϰ (fun p _ _=>p7 p);have h2:∑p∈(Ã 1 m).filter Ü∪(æ m (2*m)).filter Ü,À (p:ℝ)=(∑p∈(Ã 1 m).filter Ü,À (p:ℝ))+(∑p∈(æ m (2*m)).filter Ü,À (p:ℝ)):=ed (g6.2 fun p h1 h2=>by simp only[Æ,Ç,ĩ]at h1 h2;omega);have QM:=ih m Kz;have KT:=d8 m;have dt:(n:ℝ)=2*(m:ℝ):=by exact_mod_cast Ol
    nlinarith
   ·have Kr:n=2*m+1:=by rw[Nat.not_even_iff_odd,Na]at iY;omega
    have ϰ:(Ã 1 n).filter Ü⊆(Ã 1 (m+1)).filter Ü∪(æ (m+1) (2*(m+1))).filter Ü:=by
     intro p hp;simp only[Æ,Ç,gJ,ĩ]at hp⊢;by_cases Kc:p≤ m+1;·left;exact⟨⟨hp.1.1,Kc⟩,hp.2⟩
     ·right;exact⟨⟨by omega,by omega⟩,hp.2⟩
    have GW:m+1<n:=by omega
    have h1:=Õ ϰ (fun p _ _=>p7 p);have h2:∑p∈(Ã 1 (m+1)).filter Ü∪(æ (m+1) (2*(m+1))).filter Ü,À (p:ℝ)=(∑p∈(Ã 1 (m+1)).filter Ü,À (p:ℝ))+(∑p∈(æ (m+1) (2*(m+1))).filter Ü,À (p:ℝ)):=ed (g6.2 fun p h1 h2=>by simp only[Æ,Ç,ĩ]at h1 h2;omega);have QM:=ih (m+1) GW;have KT:=d8 (m+1);have dt:(n:ℝ)=2*(m:ℝ)+1:=by exact_mod_cast Kr
    push_cast at QM KT;have yH:(1:ℝ)≤(m:ℝ):=by exact_mod_cast(by omega:1≤ m)
    nlinarith
end
section
open Finset Real
open scoped ArithmeticFunction.vonMangoldt Classical
def If:Prop:=∃C:ℝ,0<C∧∀x:ℝ,3≤x→|∑n∈Ã 1 ⌊x⌋₊,Λ n-x|≤C*x/À x^(45:ℕ)
end
section
open Finset Real MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt
def Ib:Prop:=∃C x₀:ℝ,0<C∧∀x T M:ℝ,x₀≤x→1≤T→T≤À x→0≤M→∀h:ℕ→ℂ,h 1=1→(∀m n:ℕ,Û m n→h (m*n)=h m*h n)→(∀n:ℕ,‖h n‖≤1)→(∀n:ℕ,2∣n∨3∣n→h n=0)→(∀τ:ℝ,|τ|≤T→M≤∑p∈(Ã 1 ⌊x⌋₊).filter Ü,(1-(h p*È (-Á*τ*À (p:ℝ))).re)/(p:ℝ))→∫y in Ó (Â 2) x,‖∑n∈Ã 1 ⌊y⌋₊,h n‖/y^2≤C*À x*(Â (-M)*(M+1)+1/T)
end
def Ie:Prop:=∃B C:ℝ,0<B∧0<C∧∀σ τ:ℝ,1/2≤σ→σ≤2→3≤|τ|→‖b8 (σ+Á*τ)‖≤C*|τ|^(B*(max (1-σ) 0)^(3/2:ℝ))*À |τ|
section
open Finset Real
open scoped BigOperators
def Ic:Prop:=∃c C:ℝ,0<c∧0<C∧∀(τ:ℝ)(N M:ℕ),3≤|τ|→2≤N→N≤M→M≤2*N→(N:ℝ)≤|τ|^2→‖∑n∈æ N M,(n:ℂ)^(-Á*(τ:ℂ))‖≤C*(N:ℝ)*Â (-c*(À (N:ℝ))^3/(À |τ|)^2)
def Ia:Prop:=∃C:ℝ,0<C∧∀σ τ:ℝ,1/2≤σ→σ≤2→3≤|τ|→‖b8 (σ+Á*τ)-∑n∈Ã 1 ⌊|τ|^2⌋₊,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖≤C
lemma pK(N M:ℕ)(CY:N≤M)(w:ℕ→ℝ)(a:ℕ→ℂ):∑n∈æ N M,(w n:ℂ)*a n=(w M:ℂ)*(∑n∈æ N M,a n)+∑m∈Į N M,((w m-w (m+1):ℝ):ℂ)*(∑n∈æ N m,a n):=by
 induction M,CY using sc with
 |base=>simp
 |succ k Tw ih=>
  have HR:æ N (k+1)=insert (k+1) (æ N k):=by ext x;simp only[ĩ,ė];omega
  have HS:Į N (k+1)=insert k (Į N k):=by ext x;simp only[aO,ė];omega
  have DU:k+1∉æ N k:=by simp only[ĩ];omega
  have Kn:k∉Į N k:=by simp only[aO];omega
  rw[HR,Ğ DU,Ğ DU,HS,Ğ Kn,ih];push_cast;ring
lemma oG(N M:ℕ)(CY:N≤M)(w:ℕ→ℝ):w M+∑m∈Į N M,(w m-w (m+1))=w N:=by
 induction M,CY using sc with
 |base=>simp
 |succ k Tw ih=>
  have HS:Į N (k+1)=insert k (Į N k):=by ext x;simp only[aO,ė];omega
  have v':k∉Į N k:=by simp only[aO];omega
  rw[HS,Ğ v'];linarith
lemma kF(N M:ℕ)(CY:N≤M)(w:ℕ→ℝ)(a:ℕ→ℂ)(B:ℝ)(sV:0≤w M)(B7:∀m∈Į N M,w (m+1)≤w m)(hS:∀m∈Ã N M,‖∑n∈æ N m,a n‖≤B):‖∑n∈æ N M,(w n:ℂ)*a n‖≤w N*B:=by
 rw[pK N M CY w a];have h1:‖(w M:ℂ)*(∑n∈æ N M,a n)‖≤w M*B:=by rw[ê,Ô,Ê sV];exact Å (hS M (Ç.mpr ⟨CY,ϫ⟩)) sV
 have h2:‖∑m∈Į N M,((w m-w (m+1):ℝ):ℂ)*(∑n∈æ N m,a n)‖≤∑m∈Į N M,(w m-w (m+1))*B:=by
  calc‖∑m∈Į N M,((w m-w (m+1):ℝ):ℂ)*(∑n∈æ N m,a n)‖≤∑m∈Į N M,‖((w m-w (m+1):ℝ):ℂ)*(∑n∈æ N m,a n)‖:=ŧ _ _
  _≤∑m∈Į N M,(w m-w (m+1))*B:=by
   refine Ò fun m hm=>?_;have oY:0≤w m-w (m+1):=an.mpr (B7 m hm);rw[ê,Ô,Ê oY];have GU:m∈Ã N M:=by have:=aO.mp hm;exact Ç.mpr ⟨this.1,this.2.le⟩
   exact Å (hS m GU) oY
 calc‖(w M:ℂ)*(∑n∈æ N M,a n)+∑m∈Į N M,((w m-w (m+1):ℝ):ℂ)*(∑n∈æ N m,a n)‖≤‖(w M:ℂ)*(∑n∈æ N M,a n)‖+‖∑m∈Į N M,((w m-w (m+1):ℝ):ℂ)*(∑n∈æ N m,a n)‖:=a6 _ _
 _≤w M*B+∑m∈Į N M,(w m-w (m+1))*B:=add_le_add h1 h2
 _=(w M+∑m∈Į N M,(w m-w (m+1)))*B:=by rw[←ř,I9]
 _=w N*B:=by rw[oG N M CY w]
lemma m8(c θ u L:ℝ)(hc:0<c)(MD:0≤θ)(hu:0≤u)(hL:0<L):θ*u-c*u^3/L^2≤(1/Ø c)*θ^(3/2:ℝ)*L:=by
 have Gk:0<Ø c:=kN.mpr hc;have MO:0≤(1/Ø c)*θ^(3/2:ℝ)*L:=by positivity
 by_cases nq:u≤Ø (θ/c)*L
 ·have M0:0≤c*u^3/L^2:=by positivity
  have Ct:θ*Ø (θ/c)=(1/Ø c)*θ^(3/2:ℝ):=by
   rw[o' MD];by_cases Jx:θ=0;·subst Jx;simp
   ·have B1:0<θ:=pU MD (Ne.symm Jx);have TS:θ^(3/2:ℝ)=θ*Ø θ:=by rw[ϡ,show(3/2:ℝ)=1+1/2 by norm_num,Ω B1,kO]
    rw[TS];ring
  calc θ*u-c*u^3/L^2≤θ*u:=by linarith
  _≤θ*(Ø (θ/c)*L):=Å nq MD
  _=(θ*Ø (θ/c))*L:=by ring
  _=(1/Ø c)*θ^(3/2:ℝ)*L:=by rw[Ct]
 ·push_neg at nq;have mm:0<u:=dk (by positivity) nq;have iW:(Ø (θ/c)*L)^2<u^2:=Ik nq (by positivity) (by norm_num);rw[az,ϴ (bi MD hc.le)]at iW;have S':θ*L^2<c*u^2:=by
   have h1:=Bc iW hc;have h2:c*(θ/c*L^2)=θ*L^2:=by field_simp[hc.ne']
   linarith
  have S_:θ*u<c*u^3/L^2:=by rw[qO (by positivity:0<L^2)];nlinarith
  linarith
lemma nV(n:ℕ)(hn:1≤n)(σ τ:ℝ):(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))=(((n:ℝ)^(-σ):ℝ):ℂ)*(n:ℂ)^(-Á*(τ:ℂ)):=by
 have Ć:(0:ℝ)<(n:ℝ):=by positivity
 have h1:(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))=(n:ℂ)^(-(σ:ℂ))*(n:ℂ)^(-Á*(τ:ℂ)):=by rw[←d6 _ _ (by exact_mod_cast Ć.ne')];congr 1;ring
 rw[h1];congr 1;rw[show(-(σ:ℂ))=((-σ:ℝ):ℂ)by push_cast;ring];exact(nl Ć.le (-σ)).symm
lemma main_R26:Ic→Ia→Ie:=by
 rintro⟨c,lM,hc,Eh,To⟩⟨A9,Rb,TK⟩;refine⟨1/Ø c,A9+2+4*lM,by positivity,by positivity,?_⟩;intro σ τ FY FZ NC;have BY:0< |τ|:=by linarith
 have HP:1<À |τ|:=by have he:Â 1< |τ|:=è (by linarith[au]) NC;have:=mJ (Ý 1) he;rwa[ā]at this
 have bZ:0<À |τ|:=by linarith
 set θ:ℝ:=max (1-σ) 0;have F3:0≤θ:=aA _ _;have H3:1-σ≤θ:=cK _ _;set B:ℝ:=1/Ø c;have Pp:0<B:=by positivity
 have zP:1≤|τ|^(B*θ^(3/2:ℝ)):=eu (by linarith) (by positivity);set nW:ℕ:=⌊|τ|^2⌋₊;have IN:3≤nW:=aW (by push_cast;nlinarith);set K:ℕ:=wD 2 nW;have UZ:1≤K:=ys (by norm_num) (by omega);have A4:2^K≤nW:=jo 2 (by omega);have LH:nW<2^(K+1):=fm (by norm_num) nW;let A8:ℕ→Finset ℕ:=fun k=>æ (2^k) (min (2^(k+1)) nW);have x5:Set.PairwiseDisjoint (↑(Ã 1 K):s8 ℕ) A8:=by
  intro a ha b hb tS;dsimp only[yR];rw[g6];intro n SN SM;simp only[A8,ĩ]at SN SM;rcases pT tS with w4|KW;·have:2^(a+1)≤2^b:=ϒ (by norm_num) w4;omega
  ·have:2^(b+1)≤2^a:=ϒ (by norm_num) KW;omega
 have Ay:jE (Ã 1 2) ((Ã 1 K).biUnion A8):=by
  rw[g6];intro n es s1;rw[Ç]at es;rw[js]at s1;rcases s1 with⟨k,hk,SK⟩;simp only[Ç,A8,ĩ]at hk SK;have:2≤2^k:=by
   calc 2=2^1:=by norm_num
   _≤2^k:=ϒ (by norm_num) hk.1
  omega
 have hZ:Ã 1 nW=Ã 1 2∪(Ã 1 K).biUnion A8:=by
  ext n;simp only[Ç,gJ,js,A8,ĩ];constructor
  ·rintro⟨es,SO⟩;by_cases s1:n≤2;·exact Or.inl ⟨es,s1⟩
   ·right;set k:=wD 2 (n-1);have CE:1≤k:=ys (by norm_num) (by omega);have OH:k≤K:=Nat.log_mono_right (by omega);have Bz:2^k≤n-1:=jo 2 (by omega);have BB:n-1<2^(k+1):=fm (by norm_num) (n-1);exact⟨k,⟨CE,OH⟩,by omega,en (by omega) SO⟩
  ·rintro(⟨h1,h2⟩|⟨k,⟨CE,_⟩,Bz,BB⟩);·exact⟨h1,by omega⟩
   ·exact⟨by omega,(le_min_iff.mp BB).2⟩
 have ye:‖∑n∈Ã (1:ℕ) 2,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖≤2:=by
  calc‖∑n∈Ã (1:ℕ) 2,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖≤∑n∈Ã (1:ℕ) 2,‖(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖:=ŧ _ _
  _≤∑_n∈Ã (1:ℕ) 2,(1:ℝ):=by
   refine Ò fun n hn=>?_;have es:1≤n:=(Ç.mp hn).1;rw[pc (by omega)];have sY:(-((σ:ℂ)+Á*(τ:ℂ))).re=-σ:=by simp
   rw[sY];exact od (by exact_mod_cast es) (by linarith)
  _=2:=by simp
 have wo:∀k∈Ã 1 K,‖∑n∈A8 k,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖≤lM*|τ|^(B*θ^(3/2:ℝ)):=by
  intro k hk;have CE:1≤k:=(Ç.mp hk).1;have OH:k≤K:=(Ç.mp hk).2;set N:ℕ:=2^k;set M:ℕ:=min (2^(k+1)) nW;have Tz:2≤N:=by
   calc 2=2^1:=by norm_num
   _≤2^k:=ϒ (by norm_num) CE
  have rP:N≤nW:=(ϒ (by norm_num) OH).trans A4;have CY:N≤M:=en (ϒ (by norm_num) (by omega)) rP;have AU:M≤2*N:=(a7 _ _).trans (by rw[pow_succ']);have AS:(N:ℝ)≤|τ|^2:=(ϟ.mpr rP).trans (Ċ (by positivity));have oT:∑n∈A8 k,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))=∑n∈æ N M,(((n:ℝ)^(-σ):ℝ):ℂ)*(n:ℂ)^(-Á*(τ:ℂ)):=by
   refine É rfl fun n hn=>?_;have es:1≤n:=by have:=(ĩ.mp hn).1;omega
   exact nV n es σ τ
  rw[oT];have AK:=kF N M CY (fun n=>(n:ℝ)^(-σ)) (fun n=>(n:ℂ)^(-Á*(τ:ℂ))) (lM*(N:ℝ)*Â (-c*(À (N:ℝ))^3/(À |τ|)^2)) (g4 (Č M) _) (fun m hm=>by
   have cW:(0:ℝ)<(m:ℝ):=by have:=(aO.mp hm).1;exact_mod_cast(by omega:0< m)
   exact jm cW (by exact_mod_cast Nat.le_succ m) (by linarith)) (fun m hm=>by have QG:=Ç.mp hm;exact To τ N m NC Tz QG.1 (QG.2.trans AU) AS);have tV:(0:ℝ)<(N:ℝ):=by positivity
  have AT:(1:ℝ)≤(N:ℝ):=by exact_mod_cast(by omega:1≤N)
  have HN:(N:ℝ)^(-σ)*(N:ℝ)=(N:ℝ)^(1-σ):=by
   conv_lhs=>rhs;rw[←kO (N:ℝ)]
   rw[←Ω tV];congr 1;ring
  have wr:(N:ℝ)^(1-σ)≤Â (θ*À (N:ℝ)):=by rw[Ė tV];exact þ.mpr (by have KH:0≤À (N:ℝ):=ä AT;nlinarith)
  have Au:Â (θ*À (N:ℝ)-c*(À (N:ℝ))^3/(À |τ|)^2)≤|τ|^(B*θ^(3/2:ℝ)):=by rw[Ė BY];exact þ.mpr (by have h1:=m8 c θ (À (N:ℝ)) (À |τ|) hc F3 (ä AT) bZ;linarith)
  calc‖∑n∈æ N M,(((n:ℝ)^(-σ):ℝ):ℂ)*(n:ℂ)^(-Á*(τ:ℂ))‖≤(N:ℝ)^(-σ)*(lM*(N:ℝ)*Â (-c*(À (N:ℝ))^3/(À |τ|)^2)):=AK
  _=lM*((N:ℝ)^(-σ)*(N:ℝ))*Â (-c*(À (N:ℝ))^3/(À |τ|)^2):=by ring
  _=lM*((N:ℝ)^(1-σ)*Â (-c*(À (N:ℝ))^3/(À |τ|)^2)):=by rw[HN];ring
  _≤lM*(Â (θ*À (N:ℝ))*Â (-c*(À (N:ℝ))^3/(À |τ|)^2)):=by apply Å _ Eh.le;exact Ï wr (Ý _).le
  _=lM*Â (θ*À (N:ℝ)-c*(À (N:ℝ))^3/(À |τ|)^2):=by rw[←ě];congr 2;ring
  _≤lM*|τ|^(B*θ^(3/2:ℝ)):=Å Au Eh.le
 have LN:(K:ℝ)≤4*À |τ|:=by
  have h1:(2:ℝ)^K≤|τ|^2:=by have:((2^K:ℕ):ℝ)≤(nW:ℝ):=ϟ.mpr A4;have h2:(nW:ℝ)≤|τ|^2:=Ċ (by positivity);simpa using this.trans h2
  have h2:(K:ℝ)*À 2≤2*À |τ|:=by have:=ß (by positivity) h1;rw[Ĵ,Ĵ]at this;simpa using this
  have z_:(1/2:ℝ)≤À 2:=by linarith[da]
  nlinarith[show(0:ℝ)≤(K:ℝ)from Č K]
 have Gf:‖∑n∈Ã 1 nW,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖≤2+4*lM*|τ|^(B*θ^(3/2:ℝ))*À |τ|:=by
  rw[hZ,ed Ay,xv x5];have Lw:‖∑k∈Ã 1 K,∑n∈A8 k,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖≤4*lM*|τ|^(B*θ^(3/2:ℝ))*À |τ|:=by
   calc‖∑k∈Ã 1 K,∑n∈A8 k,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖≤∑k∈Ã 1 K,‖∑n∈A8 k,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖:=ŧ _ _
   _≤∑_k∈Ã 1 K,(lM*|τ|^(B*θ^(3/2:ℝ))):=Ò wo
   _=(K:ℝ)*(lM*|τ|^(B*θ^(3/2:ℝ))):=by simp[dn]
   _≤(4*À |τ|)*(lM*|τ|^(B*θ^(3/2:ℝ))):=Ï LN (by positivity)
   _=4*lM*|τ|^(B*θ^(3/2:ℝ))*À |τ|:=by ring
  exact(a6 _ _).trans (add_le_add ye Lw)
 have yd:=TK σ τ FY FZ NC;have pu:‖b8 (σ+Á*τ)‖≤A9+‖∑n∈Ã 1 nW,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ)))‖:=by
  have bh:b8 (σ+Á*τ)=(b8 (σ+Á*τ)-∑n∈Ã 1 nW,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ))))+∑n∈Ã 1 nW,(n:ℂ)^(-((σ:ℂ)+Á*(τ:ℂ))):=by ring
  rw[bh];exact(a6 _ _).trans (add_le_add yd ϫ)
 have IF:1≤|τ|^(B*θ^(3/2:ℝ))*À |τ|:=one_le_mul_of_one_le_of_one_le zP HP.le;calc‖b8 (σ+Á*τ)‖≤A9+(2+4*lM*|τ|^(B*θ^(3/2:ℝ))*À |τ|):=by linarith
 _≤(A9+2)*(|τ|^(B*θ^(3/2:ℝ))*À |τ|)+4*lM*|τ|^(B*θ^(3/2:ℝ))*À |τ|:=by nlinarith
 _=(A9+2+4*lM)*|τ|^(B*θ^(3/2:ℝ))*À |τ|:=by ring
end
section
noncomputable section
lemma ei:type_of%@h_:=@h_
lemma dg:type_of%@ĸ:=@ĸ
lemma df:type_of%@ŏ:=@ŏ
lemma dF:type_of%@lh:=@lh
lemma dE:type_of%@ŀ:=@ŀ
lemma g8:type_of%@U_:=@U_
lemma pn:type_of%@lW:=@lW
lemma eh:type_of%@ê:=@ê
lemma eg:type_of%@Ŀ:=@Ŀ
lemma iN:type_of%@mP:=@mP
lemma iM:type_of%@Vb:=@Vb
lemma iL:type_of%@Dh:=@Dh
lemma pm:type_of%@t7:=@t7
lemma g7:type_of%@gH:=@gH
lemma de:type_of%@ij:=@ij
lemma f_:type_of%@lg:=@lg
lemma f9:type_of%@ak:=@ak
lemma nB:type_of%@è:=@è
lemma jQ:type_of%@pM:=@pM
lemma me:type_of%@ì:=@ì
lemma pl:type_of%@DB:=@DB
lemma jP:type_of%@ϳ:=@ϳ
lemma iK:type_of%@vc:=@vc
lemma nA:type_of%@Va:=@Va
lemma nz:type_of%@pQ:=@pQ
lemma ny:type_of%@cK:=@cK
lemma pk:type_of%@aA:=@aA
lemma md:type_of%@fY:=@fY
lemma pj:type_of%@gD:=@gD
lemma oD:type_of%@L':=@L'
abbrev Ö:=À
abbrev bX:type_of%@RN:=@RN
abbrev ć:type_of%@I7:=@I7
abbrev Ϧ:type_of%@yw:=@yw
abbrev Ń:type_of%@Ġ:=@Ġ
abbrev â:=b8
abbrev dX:=õ
abbrev fu:type_of%@bl:=@bl
abbrev eR:type_of%@DifferentiableAt:=@DifferentiableAt
abbrev dr:type_of%@lr:=@lr
abbrev gC:type_of%@Ą:=@Ą
abbrev ti:=LSeries.term
abbrev mS:=Real.arctan
abbrev wM:=a3
abbrev oF:=se
abbrev gB:type_of%@ĳ:=@ĳ
abbrev kV:type_of%@AnalyticAt:=@AnalyticAt
abbrev oE:type_of%@P9:=@P9
abbrev qG:=IA
abbrev th:=ō
abbrev mQ:type_of%@gv:=@gv
abbrev Ħ:=Â
abbrev Ş:=ϛ
abbrev Ϝ:=Ø
abbrev aE:type_of%@vn:=@vn
lemma Ϥ:type_of%@Å:=@Å
lemma bK:type_of%@sB:=@sB
lemma eB:type_of%@ī:=@ī
lemma cr:type_of%@Ï:=@Ï
lemma bJ:type_of%@Ô:=@Ô
lemma c7:type_of%@n3:=@n3
lemma bq:type_of%@g4:=@g4
lemma ar:type_of%@Ŧ:=@Ŧ
lemma bp:type_of%@ß:=@ß
lemma dD:type_of%@lu:=@lu
lemma gQ:type_of%@Ď:=@Ď
lemma aq:type_of%@ϙ:=@ϙ
lemma b9:type_of%@aw:=@aw
lemma c6:type_of%@sr:=@sr
lemma c5:type_of%@ä:=@ä
lemma iJ:type_of%@qB:=@qB
lemma kt:type_of%@n6:=@n6
lemma a8:type_of%@Ř:=@Ř
lemma dC:type_of%@ew:=@ew
lemma mc:type_of%@gL:=@gL
lemma ū:type_of%@Or.inl:=@Or.inl
lemma ks:type_of%@sC:=@sC
lemma iI:type_of%@ą:=@ą
lemma eA:type_of%@Mg:=@Mg
lemma bo:type_of%@ÿ:=@ÿ
lemma kr:type_of%@u4:=@u4
lemma kq:type_of%@nk:=@nk
lemma oC:type_of%@f4:=@f4
lemma gP:type_of%@pO:=@pO
lemma dB:type_of%@bi:=@bi
lemma c4:type_of%@congr_arg:=@congr_arg
lemma bI:type_of%@aS:=@aS
lemma oB:type_of%@lX:=@lX
lemma bH:type_of%@Ő:=@Ő
lemma kp:type_of%@Ej:=@Ej
lemma ko:type_of%@lN:=@lN
lemma kl:type_of%@In:=@In
lemma mb:type_of%@eL:=@eL
lemma kk:type_of%@IV:=@IV
lemma kj:type_of%@Ĕ:=@Ĕ
lemma ki:type_of%@ϡ:=@ϡ
lemma oA:type_of%@Ę:=@Ę
lemma q8:type_of%@dV:=@dV
lemma kh:type_of%@yl:=@yl
lemma ma:type_of%@uo:=@uo
lemma kg:type_of%@so:=@so
lemma oz:type_of%@cc:=@cc
lemma kf:type_of%@Dv:=@Dv
lemma ke:type_of%@Č:=@Č
lemma iH:type_of%@xo:=@xo
lemma l':type_of%@Ê:=@Ê
lemma iG:type_of%@ň:=@ň
lemma fs:type_of%@nf:=@nf
lemma kd:type_of%@cp:=@cp
lemma kc:type_of%@Ω:=@Ω
lemma l_:type_of%@É:=@É
lemma oy:type_of%@yL:=@yL
lemma fr:type_of%@neg_div:=@neg_div
lemma l9:type_of%@I6:=@I6
lemma ox:type_of%@Bn:=@Bn
lemma gO:type_of%@ii:=@ii
lemma kb:type_of%@a6:=@a6
lemma iF:type_of%@pV:=@pV
lemma ka:type_of%@Ņ:=@Ņ
lemma ez:type_of%@Or.inr:=@Or.inr
lemma ow:type_of%@sQ:=@sQ
lemma l8:type_of%@à:=@à
lemma ov:type_of%@Ei:=@Ei
lemma aX:type_of%@Et:=@Et
lemma ou:type_of%@Eu:=@Eu
lemma l7:type_of%@Œ:=@Œ
lemma l5:type_of%@Ĳ:=@Ĳ
lemma gN:type_of%@aJ:=@aJ
lemma ot:type_of%@Im:=@Im
lemma q7:type_of%@a_:=@a_
lemma j_:type_of%@ll:=@ll
lemma os:type_of%@wK:=@wK
lemma kG:type_of%@isOpen_lt:=@isOpen_lt
lemma oq:type_of%@ĝ:=@ĝ
lemma oo:type_of%@ē:=@ē
lemma gM:type_of%@ϫ:=@ϫ
lemma q6:type_of%@î:=@î
lemma om:type_of%@r':=@r'
lemma q5:type_of%@lQ:=@lQ
lemma q4:type_of%@t0:=@t0
lemma q3:type_of%@eQ:=@eQ
lemma j9:type_of%@Do:=@Do
lemma l0:type_of%@qx:=@qx
lemma lZ:type_of%@subset_rfl:=@subset_rfl
lemma lY:type_of%@ln:=@ln
lemma q2:type_of%@qU:=@qU
lemma DifferentiableAt.qr{e:ℂ→ℂ}{z:ℝ}(ű:eR ℂ e z):eR ℝ (λx:ℝ↦e x) z:=ű.hasDerivAt.comp_ofReal.differentiableAt
section
open Complex Set Topology
open scoped Interval
variable{z w:ℂ}{c:ℝ}
def dG(z w:ℂ):s8 ℂ:=[[z.re,w.re]]×ℂ{z.im}∪{z.re}×ℂ[[z.im,w.im]]∪[[z.re,w.re]]×ℂ{w.im}∪{w.re}×ℂ[[z.im,w.im]]
lemma lF{a b:ℝ}:a∉P4 a b:=λ⟨h1,h2⟩↦(left_lt_sup.mp h2) (T' (inf_lt_left.mp h1))
lemma kX{a b:ℝ}:b∉P4 a b:=λ⟨h1,h2⟩↦(right_lt_sup.mp h2) (T' (inf_lt_right.mp h1))
lemma e_{a b c:ℝ}(ű:c∈P4 a b):c≠a:=λh↦lF (h▸ű)
lemma eE{a b c:ℝ}(ű:c∈P4 a b):c≠b:=λh↦kX (h▸ű)
lemma vO(z w:ℂ):dG z w⊆ĵ z w:=by
 intro x ű;obtain⟨⟨h|h⟩|h⟩|h:=ű;·exact⟨h.1,h.2▸Rx⟩
 ·exact⟨h.1▸Rx,h.2⟩
 ·exact⟨h.1,h.2▸P5⟩
 ·exact⟨h.1▸P5,h.2⟩
lemma FU{z w p:ℂ}(h:p.re≠z.re∧p.re≠w.re∧p.im≠z.im∧p.im≠w.im):jE (dG z w) {p}:=by refine mI.mpr ?_;simp_rw[dG,dz,wy];exact⟨⟨⟨λű↦h.2.2.1 ű.2,λű↦h.1 ű.1⟩,λű↦h.2.2.2 ű.2⟩,λű↦h.2.1 ű.1⟩
lemma vN{z w p:ℂ}:ĵ z w∈𝓝 p↔p∈(P4 z.re w.re)×ℂ(P4 z.im w.im):=by simp_rw[←mem_interior_iff_mem_nhds,ĵ,interior_reProdIm,P4,uIcc,interior_Icc]
lemma FT(z w:ℂ):pX (λ(y:ℝ)↦↑z.re+↑y*Á) [[z.im,w.im]] (dG z w):=(om _ _).mono lZ λ_↦by simp_all[Iz,dG]
lemma FS(z w:ℂ):pX (λ(y:ℝ)↦↑w.re+↑y*Á) [[z.im,w.im]] (dG z w):=(om _ _).mono lZ λ_↦by simp_all[Iz,dG]
lemma FR(z w:ℂ):pX (λ(x:ℝ)↦↑x+z.im*Á) [[z.re,w.re]] (dG z w):=(om _ _).mono lZ λ_↦by simp_all[DE,dG]
lemma FQ(z w:ℂ):pX (λ(x:ℝ)↦↑x+w.im*Á) [[z.re,w.re]] (dG z w):=(om _ _).mono lZ λ_↦by simp_all[DE,dG]
lemma zl{z w p:ℂ}(Ų:ĵ z w∈𝓝 p):p∉dG z w:=by refine disjoint_right.mp (FU ?_) rfl;have ű:=vN.mp Ų;exact⟨e_ ű.1,eE ű.1,e_ ű.2,eE ű.2⟩
end
section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable{E:Type*}[sb E][lV ℂ E]{f g:ℂ→E}{z w p c A:ℂ}{x Ŷ ŵ y Ŵ ų σ:ℝ}
def nG(f:ℂ→E)(fd nH y:ℝ):E:=∫x in fd..nH,f (x+y*Á)
def nF(f:ℂ→E)(x zn zm:ℝ):E:=Á•∫y in zn..zm,f (x+y*Á)
def Ë(f:ℂ→E)(z w:ℂ):E:=nG f z.re w.re z.im-nG f z.re w.re w.im+nF f w.re z.im w.im-nF f z.re z.im w.im
abbrev cT(f:ℂ→E)(z w:ℂ):E:=(1/(2*π*Á))•Ë f z w
abbrev Í(f:ℂ→E)(s:s8 ℂ):Prop:=t9 ℂ f s
lemma FP[RM E]{s:s8 ℂ}{c:ℂ}(ų:s∈pS c)(Ų:Í f (s\{c}))(Ŵ:Qc (norm∘f ''(s\{c}))):∃(g:ℂ→E),Í g s∧mQ f g (s\{c}):=⟨Vt f c (limUnder (𝓝[{c}ᶜ]c) f),differentiableOn_update_limUnder_of_bddAbove ų Ų Ŵ,λz ű↦if h:z=c then(ű.2 h).elim else by simp[h]⟩
lemma Í.cs[RM E]{U:s8 ℂ}(H_:Í f U)(hU:ĵ z w⊆U):Ë f z w=0:=integral_boundary_rect_eq_zero_of_differentiableOn f z w (H_.mono hU)
lemma FO(h:mQ f g (dG z w)):Ë f z w=Ë g z w:=by
 congrm ?_-?_+Á•?_-Á•?_;all_goals refine ko λ_ _↦h ?_
 ·exact ū<|ū<|ū ⟨by simpa,by simp⟩
 ·exact ū<|ez ⟨by simpa,by simp⟩
 ·exact ez ⟨by simp,by simpa⟩
 ·exact ū<|ū<|ez ⟨by simp,by simpa⟩
lemma FN(h:mQ f g (dG z w)):cT f z w=cT g z w:=by rw[cT,FO h]
def Ñ(f:ℂ→E)(z w:ℂ):Prop:=fu (λx↦f (x+z.im*Á)) Þ z.re w.re∧fu (λx↦f (x+w.im*Á)) Þ z.re w.re∧fu (λy↦f (w.re+y*Á)) Þ z.im w.im∧fu (λy↦f (z.re+y*Á)) Þ z.im w.im
lemma Ñ.Db{f g:ℂ→E}(hf:Ñ f z w)(hg:Ñ g z w):Ë (f+g) z w=Ë f z w+Ë g z w:=by dsimp[Ë,nG,nF];have hW:=oz hf.1 hg.1;have h₂:=oz hf.2.1 hg.2.1;have xE:=oz hf.2.2.1 hg.2.2.1;have xD:=oz hf.2.2.2 hg.2.2.2;rw[hW,h₂,xE,xD];all_goals(simp;abel)
omit[lV ℂ E]in lemma ContinuousOn.cv(ű:ContinuousOn f (dG z w)):Ñ f z w:=⟨(ű.comp (by fun_prop) (FR z w)).intervalIntegrable,(ű.comp (by fun_prop) (FQ z w)).intervalIntegrable,(ű.comp (by fun_prop) (FS z w)).intervalIntegrable,(ű.comp (by fun_prop) (FT z w)).intervalIntegrable⟩
omit[lV ℂ E]in lemma ContinuousOn.a9(ű:ContinuousOn f (ĵ z w)):Ñ f z w:=ContinuousOn.cv (ű.mono (vO z w))
omit[lV ℂ E]in lemma ContinuousOn.fz(Ų:ContinuousOn f (ĵ z w\{p}))(ű:p∉dG z w):Ñ f z w:=by refine ContinuousOn.cv (Ų.mono (Ug.mpr ?_));exact⟨vO z w,mI.mpr ű⟩
lemma Í.gg(Ų:Í f (ĵ z w\{p}))(ű:ĵ z w∈pS p):Ñ f z w:=Ų.continuousOn.fz (zl ű)
lemma Í.a9(ű:Í f (ĵ z w)):Ñ f z w:=ű.continuousOn.a9
lemma Ë.su(f:ℂ→E)(z w p:ℂ):Ë (λs↦f (s-p)) z w=Ë f (z-p) (w-p):=by simp_rw[Ë,nG,nF,t_,P',←Ep];congr<;>ext<;>congr 1<;>simp[qF]
lemma Ë.rc(f:ℂ→E)(z w p:ℂ):cT (λs↦f (s-p)) z w=cT f (z-p) (w-p):=by simp_rw[cT,Ë.su]
lemma oO:(x+y*Á)⁻¹=(x-Á*y)/(x^2+y^2):=by rw[inv_def,b9];congr<;>simp[cq,mO]<;>ring
lemma vM(ű:y≠0):x^2+y^2≠0:=by grind[bo x,sq_pos_iff.mpr ű]
lemma zk(ű:y≠0):Ĥ λx↦x/(x^2+y^2):=ec.div (ec.pow 2|>.add bH) (λ_↦vM ű)
lemma FM{fd nH:ℝ}(Ų:y≠0):∫x in fd..nH,x/(x^2+y^2)=Ö (nH^2+y^2)/2-Ö (fd^2+y^2)/2:=by
 let f(x:ℝ):ℝ:=Ö (x^2+y^2)/2;have ŵ{x}:=RH (y^2) (by simpa using hasDerivAt_pow 2 x);have ű{x}:dr f (x/(x^2+y^2)) x:=by convert!(ŵ.log (vM Ų)).div_const 2 using 1;field_simp
 have Ŵ:ć f=λx↦x/(x^2+y^2):=funext (λ_↦ű.deriv);have ų:Ĥ (ć f):=by simpa only[Ŵ]using zk Ų
 simp_rw[←ű.deriv];exact integral_deriv_eq_sub (λ_ _↦ű.differentiableAt) (ų.intervalIntegrable _ _)
lemma FL{fd nH:ℝ}(ű:y≠0):∫x in fd..nH,y/(x^2+y^2)=mS (nH/y)-mS (fd/y):=by nth_rewrite 1[←l9 fd ű,←l9 nH ű];simp_rw[←mul_integral_comp_mul_right,←q7,←integral_one_div_one_add_sq];exact ko λx _↦by field_simp;ring
lemma vL{fd nH:ℝ}(ű:y≠0):∫x:ℝ in fd..nH,A/(x+y*Á)=A*(Ö (nH^2+y^2)/2-Ö (fd^2+y^2)/2)-A*Á*(mS (nH/y)-mS (fd/y)):=by
 have Ŵ{x:ℝ}:A/(x+y*Á)=A*x/(x^2+y^2)-A*Á*y/(x^2+y^2):=by ring;simp_rw[oO];ring
 have ų:fu (λx↦A*x/(x^2+y^2)) Þ fd nH:=by apply pb;simp_rw[mE];norm_cast;exact bH.mul (Š.comp (zk ű))
 have Ų:fu (λx↦A*Á*y/(x^2+y^2)) Þ fd nH:=by apply pb;refine bH.div (by fun_prop) (λx↦?_);norm_cast;exact vM ű
 simp_rw[ko (λ_ _↦Ŵ),integral_sub ų Ų,mE];norm_cast;simp_rw[q7,integral_ofReal,FM ű,FL ű]
lemma zj{zn zm:ℝ}(ű:x≠0):∫y:ℝ in zn..zm,A/(x+y*Á)=A/Á*(Ö (zm^2+(-x)^2)/2-Ö (zn^2+(-x)^2)/2)-A/Á*Á*(mS (zm/ -x)-mS (zn/ -x)):=by
 have ų{y:ℝ}:A/(x+y*Á)=A/Á/(y+↑(-x)*Á):=by
  have ŵ:x+y*Á≠0:=by contrapose! ű;simpa using c4 re ű
  have Ŵ:y+Á*↑(-x)≠0:=by contrapose! ű;simpa using c4 IA ű
  field_simp[*];push_cast;ring;simp
 have Ų:-x≠0:=by rwa[Vd]
 simp_rw[ų,vL Ų]
lemma FK{z w c:ℂ}(Ų:z.re<0)(h2:z.im<0)(h3:0<w.re)(ű:0<w.im):Ë (λs↦c/s) z w=2*Á*π*c:=by
 simp[Ë,nG,nF];rw[zj Ų.ne,zj h3.ne.symm];rw[vL h2.ne,vL ű.ne.symm];have l1:z.im*w.re⁻¹=(w.re*z.im⁻¹)⁻¹:=by group
 have l3:=Jb<|mul_neg_of_pos_of_neg h3<|Vg.mpr h2;have l4:w.im*z.re⁻¹=(z.re*w.im⁻¹)⁻¹:=by group
 have l6:=Jb<|mul_neg_of_neg_of_pos Ų<|qd.mpr ű;have r1:z.im*z.re⁻¹=(z.re*z.im⁻¹)⁻¹:=by group
 have r3:=Ja<|mul_pos_of_neg_of_neg Ų<|Vg.mpr h2;have r4:w.im*w.re⁻¹=(w.re*w.im⁻¹)⁻¹:=by group
 have r6:=Ja<|kI h3<|qd.mpr ű;ring;simp only[bI,inv_I,Bb,qc,ua,neg_neg,arctan_neg,jf,pN];rw[l1,l3,l4,l6,r1,r3,r4,r6];ring;simp;ring
lemma FJ(Ų:z.re≤w.re)(ų:z.im≤w.im)(ű:ĵ z w∈𝓝 p):cT (λs↦c/(s-p)) z w=c:=by
 simp[vN,wA Ų,wA ų,iN]at ű;rw[Ë.rc,cT];have:1/(2*↑π*Á)*(2*Á*↑π*c)=c:=by field_simp
 rwa[FK];all_goals simp[*]
lemma FI{f g:ℂ→ℂ}{z w p A:ℂ}(ų:z.re≤w.re)(Ŵ:z.im≤w.im)(ű:ĵ z w∈𝓝 p)(ŵ:Í g (ĵ z w))(Ų:mQ (f-λs↦A/(s-p)) g (ĵ z w\{p})):cT f z w=A:=by
 have rg:mQ f (g+(λs↦A/(s-p))) (ĵ z w\{p}):=λs Ŷ↦by rw[qS,←Ų Ŷ,iH,PS]
 have:mQ f (g+(λs↦A/(s-p))) (dG z w):=rg.mono<|Ug.mpr ⟨vO z w,mI.mpr (zl ű)⟩;rw[FN this];have Ź:=ŵ.a9;have Ÿ:Í (λs↦A/(s-p)) (ĵ z w\{p}):=by
  apply DifferentiableOn.mono (t:={p}ᶜ)
  ·apply qk;·exact Bm _
   ·exact qj differentiableOn_id (Bm _)
   ·exactλx ź↦by rw[g8];exact ź
  ·rintro s⟨_,Ŷ⟩;exact Ŷ
 have ŷ:=Í.gg Ÿ ű;rw[cT,Ñ.Db Ź ŷ,smul_add];rw[ŵ.cs (by rfl),yJ,h7];exact FJ ų Ŵ ű
lemma FH{f:ℂ→ℂ}{p:ℂ}(ű:f=O[𝓝[≠]p](1:ℂ→ℂ)):∃U∈𝓝 p,Qc (norm∘f ''(U\{p})):=by
 simp[j6,one_mem,Ux]at ű;obtain⟨c,Ŷ⟩:=ű;dsimp[Filter.Eventually,r5]at Ŷ;rw[mem_inf_principal']at Ŷ;obtain⟨U,Ź,⟨Ų,ŵ⟩⟩:=Be.mp Ŷ;use U;constructor;·exact qT Ų ŵ
 ·refine bddAbove_def.mpr ?_;use c;intro y Ÿ;simp at Ÿ;obtain⟨x,⟨Ŵ,ų⟩,ŷ⟩:=Ÿ;rw[←ŷ];simpa[ų]using Ź Ŵ
lemma FG{z w p:ℂ}{f:ℂ→ℂ}(ŵ:ContinuousOn f (ĵ z w\{p}))(ų:f=O[𝓝[≠]p](1:ℂ→ℂ)):Qc (norm∘f ''(ĵ z w\{p})):=by
 obtain⟨V,ű,ŷ⟩:=FH ų;rw[Be]at ű;obtain⟨W,Ŵ,Ŷ,Ų⟩:=ű;set U:=ĵ z w;have:U\{p}=(U\W)∪((U∩W)\{p}):=by
  ext x;simp;constructor;·intro⟨xu,MC⟩;tauto
  ·intro h;rcases h with⟨Ź,Ÿ⟩|⟨⟨Ź,Ÿ⟩,h3⟩;·refine⟨Ź,?_⟩;intro h;rw[←h]at Ų;exact Ÿ Ų
   ·tauto
 rw[this,image_union];apply Vx
 ·apply Uq;·apply Up _ Ŷ;exact Uo PY PY
  ·apply ŵ.norm.mono;apply sdiff_subset_sdiff_right;simpa
 ·exact ŷ.mono (image_mono<|yO<|subset_trans inter_subset_right Ŵ)
lemma vK{f:ℂ→ℂ}{z w p A:ℂ}(Ų:z.re≤w.re)(ų:z.im≤w.im)(ű:ĵ z w∈𝓝 p)(ŷ:Í f (ĵ z w\{p}))(ŵ:(f-(λs↦A/(s-p)))=O[𝓝[≠]p](1:ℂ→ℂ)):cT f z w=A:=by
 set g:=f-(λs↦A/(s-p));have Ŵ:Í g (ĵ z w\{p}):=by apply qj ŷ;intro s Ź;have:s-p≠0:=g8.mpr Ź.2;exact xx (by fun_prop) (by fun_prop) this
 have:=FG Ŵ.continuousOn ŵ;obtain⟨h,⟨Ŷ,Ÿ⟩⟩:=FP ű Ŵ this;exact FI Ų ų ű Ŷ Ÿ
end
section
open Finset Interval MeasureTheory
variable{𝕜:Type*}[RCLike 𝕜]{f:ℝ→𝕜}{a b:ℝ}
def fv(x:ℝ):ℝ:=x-⌊x⌋₊-1/2
lemma FF:cO fv:=by unfold fv;fun_prop
lemma FE{x:ℝ}(ű:0≤x):|fv x|≤1/2:=by
 unfold fv;refine de.mpr ⟨?_,?_⟩;·grind[Ċ ű]
 ·grind[Nat.lt_succ_floor x]
lemma FD(c:𝕜)(ų:a≤b)(Ų:fu (ć f) Þ a b)(ű:∀t∈Ó a b,eR ℝ f t):∫t in a..b,(t+c)*ć f t=(b+c)*f b-(a+c)*f a-∫t in a..b,f t:=by
 rw[←ņ ų]at ű;have:∀t∈[[a,b]],dr (λ(t:ℝ)↦t+c) 1 t:=by intro t Ŵ;simp;convert! Bw (RCLike.ofRealCLM (K:=𝕜))using 1;simp
 replace ű:=λt Ŵ↦(ű t Ŵ).hasDerivAt;rw[En this ű (by simp) Ų];simp
lemma FC(ha:0≤a)(Ų:a≤b)(ű:ContinuousOn (ć f) [[a,b]]):fu (λt↦ć f t*fv t) Þ a b:=by refine BJ ?_ ű;rw[intervalIntegrable_iff'];apply Measure.integrableOn_of_bounded (by simp) (by have:=FF;fun_prop) (M:=1/2);filter_upwards[pZ (by measurability)]with x ų;rw[ņ Ų,Ŏ]at ų;norm_cast;exact FE (by grind)
lemma FB(ha:0≤a)(ų:a≤b)(Ų:∀t∈Ó a b,eR ℝ f t)(ű:ContinuousOn (ć f) [[a,b]]):∫t in a..b,ć f t*(⌊t⌋₊+1)=(b+1/2)*f b-(a+1/2)*f a-(∫t in a..b,f t)-∫t in a..b,ć f t*fv t:=by
 calc _=∫t in a..b,(ć f t*(t+1/2)-ć f t*fv t):=by congr;ext;simp[fv];push_cast;ring
 _=(∫t in a..b,ć f t*(t+1/2))-∫t in a..b,ć f t*fv t:=mF (Nm (by fun_prop)) (FC ha ų ű)
 _=_:=by
  conv=>lhs;arg 1;arg 1;ext;rw[f9]
  rw[FD _ ų ű.intervalIntegrable Ų]
lemma FA(ha:0≤a)(ų:a≤b)(ű:∀t∈Ó a b,eR ℝ f t)(Ų:ContinuousOn (ć f) [[a,b]]):∑k∈Ioc ⌊a⌋₊ ⌊b⌋₊,f k=f a*fv a-f b*fv b+(∫t in a..b,f t)+∫t in a..b,ć f t*fv t:=by have:=sum_mul_eq_sub_sub_integral_mul (λ_↦1) ha ų ű (ņ ų▸Ų).integrableOn_Icc;simp at this;rw[this,←q6 ų];rw[FB ha ų ű Ų];unfold fv;push_cast;ring
end
section
open Complex Topology Filter Interval Set Asymptotics
lemma zi(a x s:ℂ):a/x^s=a*x^(-s):=by rw[b9,d5]
lemma rb{s:ℂ}(zp:s≠1):kV ℂ â s:=by apply analyticAt_iff_eventually_differentiableAt.mpr;filter_upwards[eventually_ne_nhds zp]with z hz using kr hz
lemma zh{s:ℂ}(ű:s≠1):eR ℂ (ć â) s:=by exact(rb ű).deriv.differentiableAt
lemma Fz{f g:ℂ→ℂ}{p:ℂ}{U:s8 ℂ}(Ų:Í g U)(ű:U∈𝓝 p){A:ℂ}(ų:(f-(λs↦A*(s-p)⁻¹))=O[𝓝[≠]p](1:ℂ→ℂ)):(f*g-(λs↦A*g p*(s-p)⁻¹))=O[𝓝[≠]p](1:ℂ→ℂ):=by
 have ŵ:(f*g-λs↦A*g p*(s-p)⁻¹)=(f-λs↦A*(s-p)⁻¹)*g+λs↦A*slope g p s:=by ext s;simp[u1];ring
 rw[ŵ];have ŷ:g=O[𝓝[≠]p](1:ℂ→ℂ):=((Ų.continuousOn.continuousWithinAt (mem_of_mem_nhds ű)).continuousAt ű).norm.isBoundedUnder_le.isBigO_one ℂ|>.mono Vh;have Ŷ:slope g p=O[𝓝[≠]p](1:ℂ→ℂ):=((j0.mp (Ų.differentiableAt ű).hasDerivAt).norm.isBoundedUnder_le).isBigO_one ℂ;have Ŵ:((f-λs↦A*(s-p)⁻¹)*g)=O[𝓝[≠]p](1:ℂ→ℂ):=by rw[←jP (1:ℂ→ℂ)];exact ų.mul ŷ
 exact Ŵ.add (Ŷ.const_mul_left A)
def nE(N:ℕ)(s:ℂ):ℂ:=(∑n∈dX (N+1),1/(n:ℂ)^s)+(-N^(1-s))/(1-s)+(-N^(-s))/2+s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)
lemma zg(N:ℕ)(s:ℂ):(nE) N s=(∑n∈dX (N+1),1/(n:ℂ)^s)+((-N^(1-s))/(1-s)+(-N^(-s))/2+s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))):=by simp_rw[nE,zi];ring
lemma d4(s:ℂ){x:ℝ}(ű:0<x):eR ℝ (λ(x:ℝ)↦(x:ℂ)^s) x:=by apply DifferentiableAt.qr (e:=λz↦z^s);apply EK (by simp) (by simp) (by simp[ű])
lemma m9{s:ℂ}{x:ℝ}(ű:x≠0):1/(x:ℂ)^s=(x:ℂ)^(-s):=by refine(eq_one_div_of_mul_eq_one_left ?_).symm;rw[←d6 _ _<|mod_cast ű,neg_add_cancel,cpow_zero]
lemma Fy{φ:ℝ→ℂ}{a b:ℝ}(Ŵ:0≤a)(ű:a<b)(ų:∀x∈[[a,b]],dr φ (ć φ x) x)(Ų:ContinuousOn (ć φ) [[a,b]]):∑n∈æ ⌊a⌋₊ ⌊b⌋₊,φ n=(∫x in a..b,φ x)+(⌊b⌋₊+1/2-b)*φ b-(⌊a⌋₊+1/2-a)*φ a-∫x in a..b,(⌊x⌋+1/2-x)*ć φ x:=by
 rw[ņ ű.le]at ų;convert FA Ŵ ű.le (λt Ŷ↦(ų t Ŷ).differentiableAt) Ų using 1;unfold fv;push_cast;suffices∫(x:ℝ)in a..b,(↑⌊x⌋+1/2-↑x)*ć φ x=-∫(t:ℝ)in a..b,ć φ t*(↑t-↑⌊t⌋₊-1/2)by rw[this];ring!
 rw[←mG];refine ko λx ŵ↦?_;rw[ņ ű.le,Ŏ]at ŵ;rw[←Int.natCast_floor_eq_floor (by grind)];norm_cast;push_cast;ring
lemma ra{a b:ℕ}(ha:a∈bO 0 b){x:ℝ}(ű:x∈[[(a:ℝ),b]]):0<x:=by rw[ņ (by exact_mod_cast ha.2.le),Ŏ]at ű;grind[(by exact_mod_cast ha.1:(0:ℝ)<a)]
lemma Fx{a b:ℕ}{s:ℂ}(ű:s≠1)(ha:a∈bO 0 b):(∫(x:ℝ)in a..b,1/(x:ℂ)^s)=(b^(1-s)-a^(1-s))/(1-s):=by
 convert integral_cpow (a:=a) (b:=b) (r:=-s) ?_ using 1;·refine ko λx Ų↦m9 ?_;exact(ra ha Ų).ne'
 ·norm_cast;ring
 ·right;refine⟨(by grind),?_⟩;exactλŲ↦(IZ 0).mp<|ra ha Ų
lemma Fw{s:ℂ}{x:ℝ}(ű:0<x):dr (λ(t:ℝ)↦1/(t:ℂ)^s) (ć (λ(t:ℝ)↦1/(t:ℂ)^s) x) x:=by exact hasDerivAt_deriv_iff.mpr<|EI (n3 _) (d4 s ű) (by simp[eQ,ű.ne'])
lemma zf{s:ℂ}(Ų:s≠0){x:ℝ}(Ŷ:0<x):ć (λ(t:ℝ)↦1/(t:ℂ)^s) x=(λ(x:ℝ)↦-s*(x:ℂ)^(-(s+1))) x:=by
 let r:=-s-1;have ű:r+1≠0:=λŷ↦by simp[Vd.mpr Ų,r]at ŷ
 have Ŵ:r≠-1:=λŷ↦(ŷ▸ű)<|by grind
 have ų:=hasDerivAt_ofReal_cpow_const' Ŷ.ne' Ŵ;have:=ų.deriv▸deriv_const_mul (-s) (ų).differentiableAt;convert! this using 2
 ·ext y;by_cases ŵ:(y:ℂ)=0;·simp[ŵ,Ų,Mt,ű]
  ·have:(y:ℂ)^s≠0:=λŸ↦ŵ ((q3 _ _).mp Ÿ).1;simp[d5,r];field_simp
 ·simp[r];ring
lemma Fv{s:ℂ}(ű:s≠0){a b:ℕ}(ha:a∈bO 0 b):ContinuousOn (ć (λ(t:ℝ)↦1/(t:ℂ)^s)) [[a,b]]:=by have:gv _ (λ(t:ℝ)↦-s*(t:ℂ)^(-(s+1))) [[a,b]]:=λx Ų↦zf ű<|ra ha Ų;refine Š.continuousOn.cpow_const ?_|>.const_smul (c:=-s)|>.congr this;exactλx Ų↦ofReal_mem_slitPlane.mpr<|ra ha Ų
lemma Fu{a b:ℕ}{s:ℂ}(Ŵ:s≠1)(ű:s≠0)(ha:a∈bO 0 b):∑n∈æ a b,1/(n:ℂ)^s=(b^(1-s)-a^(1-s))/(1-s)+1/2*(1/b^(s))-1/2*(1/a^s)+s*∫x in a..b,(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)):=by
 let φ:=λ(x:ℝ)↦1/(x:ℂ)^s;let Qd:=λ(x:ℝ)↦-s*(x:ℂ)^(-(s+1));have ŵ:∀x∈[[(a:ℝ),b]],0<x:=λx ŷ↦ra ha ŷ;have Ŷ:∀x∈[[(a:ℝ),b]],dr φ (ć φ x) x:=λx ŷ↦Fw (ŵ x ŷ);have ų:∀x∈[[(a:ℝ),b]],ć φ x=Qd x:=fun x ŷ↦zf ű (ŵ x ŷ);have Ų:=Fv ű ha;convert Fy (by grind) (by exact_mod_cast ha.2) Ŷ Ų using 1;·congr<;>simp[qy]
 ·rw[qy,qy,←q7];simp_rw[IX,←IX,φ,Fx Ŵ ha];conv=>rhs;rw[gP]
  congr;any_goals norm_cast;simp only[bI,qv]
  rw[←mG,ko];simp only[φ,bI]at ų;intro x ŷ;simp_rw[ų x ŷ,Qd];ring
lemma ze(x:ℝ):‖(⌊x⌋+1/2-x)‖≤1/2:=de.mpr ⟨(by grind[Int.lt_floor_add_one x]),(by grind[Int.floor_le x])⟩
open MeasureTheory in lemma Finset.rY(M N:ℕ):æ N M=Į (N+1) (M+1):=by ext a;simp only[ĩ,aO];constructor<;>intro⟨hW,h₂⟩<;>omega
lemma Ft{N:ℕ}{f:ℕ→ℂ}(Ų:ë f):gB (λ(k:ℕ)↦∑n∈Į N k,f n) ó (𝓝 (∑'(n:ℕ),f (n+N))):=by have:=Vp Ų (m:=∑'(n:ℕ),f n)|>.mp Ų.hasSum;have ű:=gN (α:=ℕ) (x:=∑i∈dX N,f i) (f:=ó);have:=ED this ű;rw[←Ų.sum_add_tsum_nat_add N,Dr,add_sub_cancel_right]at this;apply this.congr';filter_upwards[Mr (N+1)];intro M ų;rw[Finset.sum_Ico_eq_sub];grind
lemma pI{s:ℂ}(Ų:1<s.re):ĳ (λ(x:ℕ)↦(x:ℂ)^(1-s)) ó (𝓝 0):=by
 have ű:(1-s).re≠0:=by simp;grind
 rw[rZ];simp_rw[oB _ (ű)];rw[(by simp:(1-s).re=-(s-1).re)];apply(tendsto_rpow_neg_atTop _).comp aR;simp[Ų]
lemma mC{s:ℂ}(ű:0<s.re):ĳ (λ(x:ℕ)↦((x:ℂ)^s)⁻¹) ó (𝓝 0):=by rw[rZ];simp_rw[jz,oB _<|wz ű];apply Tendsto.inv_tendsto_atTop;exact(tendsto_rpow_atTop ű).comp aR
lemma zd:∃C,∀(x:ℝ),‖⌊x⌋+1/2-x‖≤C:=by use 1/2;exact ze
lemma Fs{N:ℕ}{s:ℂ}(ű:1<s.re):gB (λk↦∑n∈æ N k,1/(n:ℂ)^s) ó (𝓝 (∑'(n:ℕ),1/(n+N+1:ℂ)^s)):=by
 let f:=λ(n:ℕ)↦1/(n:ℂ)^s;have Ų:=xy.mpr ű;simp_rw[Finset.rY];convert Ft (f:=λn↦f (n+1)) (N:=N) ?_ using 1;·ext k;rw[Finset.sum_Ico_add']
 ·congr;ext n;simp[f]
 ·rwa[e5 (k:=1)]
lemma vJ{N:ℕ}(Ų:0<N){s:ℂ}(ű:0<s.re):Ð (λ(x:ℝ)↦(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))) (Ioi N) Þ:=by
 obtain⟨c,ų⟩:=zd;apply jq (c:=c) ?_ ?_;·apply qf;convert ų;simp only[←bJ];simp
 ·apply integrableOn_Ioi_cpow_iff (by positivity)|>.mpr (by simp[ű])
 ·refine Measurable.add ?_ ü|>.sub (by fun_prop)|>.aestronglyMeasurable;exact pg (by exactλ_ _↦trivial) n7
lemma Fr{N:ℕ}(Ŵ:0<N){s:ℂ}(ű:1<s.re):∑'(n:ℕ),1/(n+N+1:ℂ)^s=(-N^(1-s))/(1-s)-N^(-s)/2+s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)):=by
 have Ų:s≠0:=λŵ↦by grind[zero_re▸ŵ▸ű]
 have ų:s≠1:=λŵ↦(IZ _).mp<|cD▸ŵ▸ű;apply ov (X:=ℂ) (Y:=ℕ) (l:=ó) (f:=λk↦((k:ℂ)^(1-s)-(N:ℂ)^(1-s))/(1-s)+1/2*(1/↑k^s)-1/2*(1/↑N^s)+s*∫(x:ℝ)in(N:ℝ)..k,(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))) (b:=(-N^(1-s))/(1-s)-N^(-s)/2+s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)))
 ·apply Tendsto.congr' (f₁:=λ(k:ℕ)↦∑n∈æ N k,1/(n:ℂ)^s) (l₁:=ó);·apply Ŝ.mpr;use N+1;intro k Ŷ;exact Fu (a:=N) (b:=k) ų Ų ⟨Ŵ,Ŷ⟩
  ·exact Fs ű
 ·apply(ED ?_ ?_).add (xw _ ?_);·rw[(by ring:-↑N^(1-s)/(1-s)=(0-↑N^(1-s))/(1-s)+0)];apply pI ű|>.sub_const _|>.div_const _|>.add;simp_rw[T7,dE,bI,(by congr;ring:𝓝 (0:ℂ)=𝓝 ((0:ℂ)/2))];apply Tendsto.div_const<|mC (by grind)
  ·simp_rw[T7,dE,bI,d5];exact gN
  ·exact Mn (a:=N) (b:=(λ(n:ℕ)↦(n:ℝ))) (vJ Ŵ<|by grind) aR
open MeasureTheory in lemma Fq:IsOpen {z:ℂ|z≠1∧0<z.re}:=by refine IsOpen.inter Mb ?_;exact kG (g:=λ(z:ℂ)↦z.re) (by continuity) (by continuity)
open MeasureTheory in lemma zc{r:ℝ}(Ŵ:r<0){N:ℕ}(ű:0<N):Ð (λ(x:ℝ)↦‖x^(r-1)‖*‖Ö x‖)<|Ioi N:=by
 apply Nf (hst:=Ioi_subset_Ici<|le_refl (N:ℝ));apply Bu (g:=λx↦x^(r/2-1))
 ·apply Nn ?_|>.mul ?_|>.locallyIntegrableOn (by simp);·apply Nj (by fun_prop) (by fun_prop);intro x ŵ;left;contrapose! ű with h;exact_mod_cast h▸mem_Ici.mp ŵ
  ·apply ec.continuousOn.log ?_|>.abs;intro x ŵ;simp;contrapose! ű with h;exact_mod_cast h▸mem_Ici.mp ŵ
 ·have:=yk (r:=-r/2) (by grind)|>.isBigO;rw[isBigO_iff_eventually,Ŝ]at this;obtain⟨C,ź⟩:=this;have Ź:=ź C (by simp);rw[isBigO_atTop_iff_eventually_exists];have:=Ŝ.mp Ź;obtain⟨x₀,ŷ⟩:=this;filter_upwards[Ź,Mr x₀,Mr 1];intro x ŵ Ÿ Ŷ;use C;intro y Ż;simp;simp at ŵ;have Ų:0<y:=by grind
  have:y^(r/2-1)=y^(r-1)*y^(-r/2):=by rw[←kc Ų];ring
  rw[this,gO];have ų:y≥x₀:=by grind
  have:=ŷ y ų;simp at this;rw[←df,f9 C,df];exact Ϥ (hbc:=this) (a:=|y^(r-1)|) (ha:=by simp)
 ·have:=integrableOn_Ioi_rpow_iff (s:=r/2-1) (t:=N) (by simp[ű])|>.mpr (by linarith[Ŵ]);exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this|>.1
open MeasureTheory in lemma Fo{N:ℕ}(ų:0<N){s:ℂ}(Ų:0<s.re):Ð (λ(x:ℝ)↦(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))*(-Ö x)) (Ioi N) Þ:=by
 simp_rw[df];obtain⟨c,Ŵ⟩:=zd;apply jq (c:=c) ?_ ?_ ?_
 ·simp only[neg_add_rev,Bb,Dr,←gP];apply integrable_norm_iff ?_|>.mp ?_|>.neg
  ·apply Nl ?_ ?_|>.aestronglyMeasurable (by simp)
   ·intro x hx;apply BK ?_ bH.continuousWithinAt ?_;·exact s9.continuousWithinAt
    ·simp;grind[mem_Ioi.mp hx]
   ·apply s9.continuousOn.comp ?_ (r' _ _);refine ec.continuousOn.log ?_;intro x hx;simp;grind[mem_Ioi.mp hx]
  ·simp;have:=zc (r:=-s.re) (by grind) ų;apply Ng this ?_ (by simp);intro x hx;simp;left;have ű:0<x:=by grind[mem_Ioi.mp hx]
   simp[gQ ű,u7 ű.le,Vl.mpr ű.le]
 ·apply Measurable.add ?_ ü|>.sub (by fun_prop)|>.aestronglyMeasurable;exact pg (λ_ _↦trivial) n7
 ·apply qf;convert Ŵ with _ x;simp only[←bJ];simp
open MeasureTheory in lemma zb{N:ℕ}(ŵ:0<N){s:ℂ}(ž:s∈{s|0<s.re}):dr (λz↦∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-z-1)) (∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-s-1)*(-Ö x)) s:=by
 simp at ž;set f:ℝ→ℂ:=λx↦(⌊x⌋:ℂ)+1/2-x;set F:ℂ→ℝ→ℂ:=λs x↦(x:ℂ)^(-s-1)*f x;set F':ℂ→ℝ→ℂ:=λs x↦(x:ℂ)^(-s-1)*(-Ö x)*f x;set ε:=s.re/2;have Ż:0<ε:=by aesop
 set bound:ℝ→ℝ:=λx↦|x^(-s.re/2-1)| *|Ö x|;let μ:vo ℝ:=Þ.restrict (Ioi (N:ℝ));have Ÿ:∀ᶠ(z:ℂ)in 𝓝 s,cO (F z) μ:=by
  have:{z:ℂ|0<z.re}∈𝓝 s:=by rw[Be];refine⟨{z|0<z.re},λ⦃a⦄a↦a,kG bH ma,ž⟩
  filter_upwards[this]with z ż;convert! vJ ŵ ż|>.aestronglyMeasurable using 1;simp[F,f];ext x;ring
 have ź:ö (F s) μ:=by convert! vJ ŵ ž|>.integrable using 1;simp[F,f];ext x;ring
 have Ŷ:cO (F' s) μ:=by convert! Fo ŵ ž|>.aestronglyMeasurable using 1;simp only[F',f];ext x;ring
 have ų:(Ioi (N:ℝ))⊆{x|1<x}:=λx ſ↦dk (by simp only[Nat.one_le_cast];omega)<|mem_Ioi.mp ſ;have ű:mL {x:ℝ|1<x}:=(isOpen_lt' 1).measurableSet;have Ŵ:∀ᵐ(x:ℝ)∂Þ.restrict {x|1<x},∀z∈aE s ε,‖F' z x‖≤bound x:=by
  filter_upwards[pZ ű]with x ſ;intro z ż;simp only[F',f,bound];calc _=‖(x:ℂ)^(-z-1)‖*‖-(Ö x)‖*‖(⌊x⌋+1/2-x)‖:=by simp only[Bb,bI,qc,fs,eh,Ô,dC,←(by simp:(((⌊x⌋+2⁻¹-x):ℝ):ℂ)=(⌊x⌋:ℂ)+2⁻¹-↑x),Ô]
  _=‖x^(-z.re-1)‖*‖-(Ö x)‖*‖(⌊x⌋+1/2-x)‖:=?_
  _=|x^(-z.re-1)| *|(Ö x)| *|(⌊x⌋+1/2-x)|:=by simp
  _≤_:=?_;·congr! 2;simp[gQ (by linarith)];apply Vl.mpr ?_|>.symm;positivity
  ·rw[f9,←df];apply cr ?_<|lY _;simp[ε,dist_eq]at ż;apply eg (b:=1*|x^(-z.re-1)|);·apply cr (eg (ze _) (by grind))<|lY _
   ·simp_rw[dE,u7 (by grind:0≤x)];apply oA<|le_abs.mpr (by left;exact ſ.le);have:=de.mp<|eg (bA (z-s)) ż.le;simp[BE]at this;grind[this.1]
 have ŷ:∀ᵐx∂μ,∀z∈aE s ε,‖F' z x‖≤bound x:=by apply qC ų;exact Ŵ
 have Ų:ö bound μ:=by simp[bound];convert! zc (r:=-s.re/2) (by grind) ŵ using 0
 have Ź:∀ᵐx∂μ,∀z∈aE s ε,dr (λw↦F w x) (F' z x) z:=by
  simp only[F,F',f];apply qC ų;filter_upwards[Ŵ,pZ ű]with x _ Ž;intro z ż;convert! RE (c:=λ(w:ℂ)↦(x:ℂ)^(-w-1)) (c':=(x:ℂ)^(-z-1)*-Ö x) (d:=(⌊x⌋:ℝ)+1/2-x) ?_ using 1;convert! wG (h:=λw↦-w-1) (h':=-1) (h₂:=λw↦x^w) (h₂':=x^(-z-1)*Ö x) (x:=z) ?_ ?_ using 0;·simp;congr! 2
  ·convert! sN (c:=(x:ℂ)) (f:=λw↦w) (f':=1) (x:=-z-1) (yl _) ?_ using 1;·simp[Ek,eQ];left;rw[Ļ];grind
   ·right;intro h;simp[ε,dist_eq,neg_eq_iff_eq_neg.mp<|nA.mp h]at ż;have:=(de.mp<|eg (bA (-1-s)) ż.le).1;simp[BE,le_neg_add_iff_add_le]at this;grind
  ·apply kh _|>.neg|>.sub_const
 convert!(hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=s) (s:=aE s ε) (bound:=bound) (μ:=μ) (Metric.ball_mem_nhds s Ż) Ÿ ź Ŷ ŷ Ų Ź).2 using 3;·ext a;simp[F,f];ring
 ·simp[F',f];ring
def Fn(N:ℕ)(s:ℂ):ℂ:=∑n∈dX (N+1),-1/(n:ℂ)^s*Ö n+(-N^(1-s)/(1-s)^2+Ö N*N^(1-s)/(1-s))+Ö N*N^(-s)/2+(1*(∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-s-1))+s*∫x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-s-1)*(-Ö x))
lemma Fm{N:ℕ}(ű:0<N)(s:ℂ):dr (λx↦-(N:ℂ)^(-x)/2) (-((-Ö N)*(N:ℂ)^(-s))/2) s:=by convert! M7 s|>.const_cpow (c:=N) (by aesop)|>.neg|>.div_const _ using 1;simp[f9]
lemma Fl(N:ℕ){z:ℂ}(ű:z≠0):dr (λz↦-(N:ℂ)^z/z) (((N:ℂ)^z/z^2)-(Ö N*N^z/z)) z:=by
 simp_rw[b9];convert! RG (c:=λz↦-(N:ℂ)^z) (d:=λz↦z⁻¹) (c':=-(N:ℂ)^z*Ö N) (d':=-(z^2)⁻¹) ?_ ?_ using 1;·simp;ring
 ·simp;apply RD;convert! sN (c:=(N:ℂ)) (f:=id) (f':=1) (x:=z) (kh z) (by simp[ű])using 1;simp
 ·exact hasDerivAt_inv ű
lemma Fk{N:ℕ}(ų:0<N){s:ℂ}(Ų:0<s.re)(ű:s≠1):dr ((nE) N) (Fn N s) s:=by
 apply uk ?_|>.add ?_|>.add ?_|>.add ?_;·intro n _;convert! M7 s|>.const_cpow (c:=n) (by aesop)using 1;all_goals(ring;simp[d5])
 ·convert! wG (h₂:=λz↦-(N:ℂ)^z/z) (h:=λz↦1-z) (h':=-1) (h₂':=((N:ℂ)^(1-s)/(1-s)^2-Ö (N:ℝ)*(N:ℂ)^(1-s)/(1-s))) (x:=s) ?_ ?_ using 1;·ring
  ·exact Fl N (by rw[g8];exact ű.symm)
  ·convert! Me s _|>.sub (kh _)using 1;simp
 ·convert! Fm ų s using 1;simp
 ·simp_rw[zi,T5,←gP];convert! kh s|>.mul<|zb ų Ų using 1
lemma Fj{N:ℕ}(ű:0<N):Í ((nE) N) {s:ℂ|s≠1∧0<s.re}:=λ_⟨JT,JS⟩↦(Fk ű JS JT).differentiableAt.differentiableWithinAt
lemma Fi:Í (â) {s:ℂ|s≠1}:=by intro z ű;simp at ű;exact(kr ű).differentiableWithinAt
lemma za{N:ℕ}(Ŵ:0<N){s:ℂ}(Ų:0<s.re)(ű:s≠1):(nE) N s=â s:=by
 let U:={z:ℂ|z≠1∧0<z.re};have ź:bX ℂ â U:=(Fi.analyticOnNhd Mb).mono λ_ h↦h.1;have Ź:bX ℂ (nE N) U:=(Fj Ŵ).analyticOnNhd Fq;have Α(p:ℂ→Prop)(h:Convex ℝ {z|p z}):oE {z|p z}:=h.isPreconnected;have ſ:oE ({z:ℂ|1<z.re}∪{z:ℂ|0<z.re∧0<z.im}):=(ox 1).isPreconnected.union (2+Á) (by simp) (by simp) ((ox 0).inter (convex_halfSpace_im_gt 0)).isPreconnected;have ž:oE (({z:ℂ|1<z.re}∪{z:ℂ|0<z.re∧0<z.im})∪{z:ℂ|0<z.re∧z.im<0}):=ſ.union (2-Á) (ū (by simp)) (by simp) ((ox 0).inter (convex_halfSpace_im_lt 0)).isPreconnected;have Ž:oE ((({z:ℂ|1<z.re}∪{z:ℂ|0<z.re∧0<z.im})∪{z:ℂ|0<z.re∧z.im<0})∪{z:ℂ|0<z.re∧z.re<1}):=ž.union (1/2+Á) (ū (ez (by simp))) (by norm_num) ((ox 0).inter (convex_halfSpace_re_lt 1)).isPreconnected;have Ÿ:U=((({z:ℂ|1<z.re}∪{z:ℂ|0<z.re∧0<z.im})∪{z:ℂ|0<z.re∧z.im<0})∪{z:ℂ|0<z.re∧z.re<1}):=by
  ext z;simp[U,dz,qF];constructor
  ·rintro⟨mo,sY⟩;rcases Rr z.re 1 with h|h|h;·exact ez ⟨sY,h⟩
   ·rcases pT (mo h)with ŷ|ŷ;·exact ū (ez ⟨sY,ŷ⟩)
    ·exact ū (ū (ez ⟨sY,ŷ⟩))
   ·exact ū (ū (ū h))
  ·rintro(((h|⟨sY,ŷ⟩)|⟨sY,ŷ⟩)|⟨sY,w4⟩);·exact⟨λh'↦by grind,by grind⟩
   ·exact⟨λ_↦by grind,sY⟩
   ·exact⟨λ_↦by grind,sY⟩
   ·exact⟨λh'↦by grind,sY⟩
 have ų:oE U:=Ÿ▸Ž;have ż:(2:ℂ)∈U:=by simp[U]
 have Ŷ:s∈U:=⟨ű,Ų⟩;refine(My ź Ź ų ż ?_ Ŷ).symm;have ŵ:{z:ℂ|1<z.re}∈𝓝 (2:ℂ):=(kG bH ma).mem_nhds (by simp);filter_upwards[ŵ]with z Ż;simp only[zeta_eq_tsum_one_div_nat_cpow Ż,zg];nth_rewrite 2[fr];rw[←gP,←Fr Ŵ Ż,←(xy.mpr Ż).sum_add_tsum_nat_add (N+1)];norm_cast
lemma y':(-(I7 â)/(â)-λz↦(z-1)⁻¹)=O[r5 1 {1}ᶜ](1:ℂ→ℂ):=by
 let g:ℂ→ℂ:=λs↦1/2+s*∫x in Ioi ((1:ℕ):ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-s-1);have Ų:bX ℂ g {s:ℂ|0<s.re}:=by refine EG (λs Ŵ↦?_) (kG bH ma);exact((Me s (1/2:ℂ)).fun_add ((kh s).fun_mul (zb T4 Ŵ))).differentiableAt.differentiableWithinAt
 have ų:∀s:ℂ,0<s.re→s≠1→â s=(s-1)⁻¹+g s:=λs Ŵ ű↦by
  have ž:s≠0:=λh↦by rw[h]at Ŵ;simp at Ŵ
  rw[←za T4 Ŵ ű,zg,gy,vq];simp only[pf,ϔ,Mt ž,div_zero,Qa,Bj,h7,T5,←gP,g];have Α:=g8.mpr ű.symm;have oa:=g8.mpr ű;field_simp[Α,oa];ring
 have Β:{s:ℂ|0<s.re}∈𝓝 (1:ℂ):=(kG bH ma).mem_nhds (by simp);have ŵ:â=ᶠ[𝓝[≠](1:ℂ)]λs↦(s-1)⁻¹+g s:=by filter_upwards[kl Β,kp]with s Ŵ ű using ų s Ŵ ű
 have Ŷ:I7 â=ᶠ[𝓝[≠](1:ℂ)]λs↦-1/(s-1)^2+I7 g s:=by
  filter_upwards[kl Β,kp]with s Ŵ ű;have Ź:({z:ℂ|0<z.re}∩{(1:ℂ)}ᶜ)∈𝓝 s:=((kG bH ma).inter isOpen_compl_singleton).mem_nhds ⟨Ŵ,ű⟩;have ź:â=ᶠ[𝓝 s]λz↦(z-1)⁻¹+g z:=by filter_upwards[Ź]with z⟨Ε,Ÿ⟩using ų z Ε Ÿ
  have ſ:dr (λz↦(z-1)⁻¹) (-1/(s-1)^2) s:=((kh s).sub_const 1).inv (g8.mpr ű);rw[ź.deriv_eq,(ſ.fun_add (Ų s Ŵ).differentiableAt.hasDerivAt).deriv]
 have ŷ:sP (λs↦-(g s+(s-1)*I7 g s)/(1+(s-1)*g s)) 1:=by have Ż:=(Ų 1 (by simp)).continuousAt;have ż:=(Ų 1 (by simp)).deriv.continuousAt;refine((Ż.add ((j1.sub j_).mul ż)).neg).div (j_.add ((j1.sub j_).mul Ż)) (by simp)
 have Ζ:=(ŷ.norm.isBoundedUnder_le.isBigO_one ℂ).mono (kl (s:={(1:ℂ)}ᶜ));refine Ζ.congr' ?_ EventuallyEq.rfl;have Ž:∀ᶠs in 𝓝 (1:ℂ),(1:ℂ)+(s-1)*g s≠0:=(j_.add ((j1.sub j_).mul (Ų 1 (by simp)).continuousAt)).eventually_ne (by simp);filter_upwards[ŵ,Ŷ,kl Ž,kp]with s IC hd QD ű;have oa:=g8.mpr ű;simp only[iH,qR,M',IC,hd];have h1:(s-1)*((s-1)⁻¹+g s)=1+(s-1)*g s:=by rw[T8,ia oa]
 have Jy:(s-1)⁻¹+g s≠0:=λh↦QD (by rw[←h1,h,aP]);rw[r8 QD,←h1];symm;rw[sub_mul,←df (s-1)⁻¹,ig oa,dE,f9 (s-1) ((s-1)⁻¹+g s),←df,l9 _ Jy];field_simp[oa];ring
lemma tq{t:ℝ}(ű:3≤t):1<Ö t:=(lU (by grind)).mpr (by grind[au])
open MeasureTheory in lemma Fh(T:ℝ):∃(σ:ℝ)(_:σ<1),∀(t:ℝ)(_:|t|≤T)(Ŷ:ℝ)(_:Ŷ≥σ),(â) (Ŷ+t*Á)≠0:=by
 by_contra! h;choose t ſ Ŷ ź ž usingλn:ℕ↦h (1-1/(n+1)) (U' _ (by positivity));have ŵ(n:ℕ):Ŷ n≤1:=by by_contra! ż;exact bK (by simpa using ż) (ž n)
 have ŷ:gB Ŷ ó (𝓝 1):=by refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=λn:ℕ↦(1:ℝ)-1/(n+1)) (h:=λ_↦1) ?_ gN ź ŵ;simpa using gN.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
 obtain⟨Ź,_,ű,ų,Ŵ⟩:=qZ.isSeqCompact (λn↦de.1 (ſ n));have EQ:=ŷ.comp ų.tendsto_atTop;have F5(n:ℕ):â (Ŷ (ű n)+Á*t (ű n))=0:=by convert ž (ű n)using 3;ring
 have Ų:ĳ (λn↦(Ŷ (ű n):ℂ)+Á*t (ű n)) ó (𝓝[≠](1+Á*Ź)):=by rw[tendsto_nhdsWithin_iff];refine⟨by simpa using EQ.ofReal.add (Ŵ.ofReal.const_mul Á),.of_forall λn ż↦?_⟩;exact ks (by simp) (ż▸F5 n)
 by_cases Ÿ:Ź=0;·have Ż:∀ᶠs in 𝓝[≠](1:ℂ),â s≠0:=(riemannZeta_residue_one.eventually_ne iM).mono λs Α Ž↦Α (by simp[Ž]);rw[Ÿ,ϕ,aP,ax]at Ų;obtain⟨n,Β⟩:=(Ų.eventually Ż).exists;exact Β (F5 n)
 ·have Ž:â (1+Á*Ź)=0:=isClosed_singleton.isSeqClosed F5 ((kr (λh↦Ÿ (by have:=c4 qG h;simpa using this))).continuousAt.tendsto.comp (Ų.mono_right Vh));exact ks (by simp) Ž
lemma vI{S:s8 ℂ}(ű:1∉S)(Ų:∀s∈S,(â) s≠0):Í (λs↦(ć â) s/(â) s) S:=by
 apply qk _ _ Ų<;>intro s ų<;>apply EJ;·apply zh;exact Dg ų ű
 ·apply kr;exact Dg ų ű
lemma Fg(f:ℕ→ℂ)(h:ë f):ë (λn↦(f n).re):=by rcases h with⟨s,hs⟩;exact⟨s.re,hasSum_re hs⟩
open ArithmeticFunction(vonMangoldt)
open scoped ComplexOrder in lemma Ff(cP Ŷ t:ℝ)(kW:1<cP)(ŵ:cP≤Ŷ):‖(-(ć â) (Ŷ+t*Á)/(â) (Ŷ+t*Á))‖≤‖(ć â) cP/(â) cP‖:=by
 let ŷ:=Ŷ+t*Á;have Ų:ŷ.re=Ŷ:=by rw[ag,bf,mul_I_re,ce];ring
 have ų:(↑cP:ℂ).re=cP:=by rw[bf]
 let Ÿ:=cP;have Ŵ:1<Ŷ:=lt_of_le_of_lt' ŵ kW;have ur:1<(↑cP:ℂ).re:=kW;have lv:=lt_of_lt_of_eq Ŵ (id (Eq.symm Ų));rw[←(q8 lv)];have ct:ë (λi↦ti (λn↦↑((Ş) n)) cP i):=mc kW;have ű:ë (λi↦(ti (λn↦↑((Ş) n)) cP i).re):=by exact Fg (ti (λn↦↑((Ş) n)) cP) ct
 have iQ:ë (λi↦‖LSeries.term (λn↦↑((Ş) n)) ŷ i‖):=by rw[summable_norm_iff];exact mc lv
 apply eg<|ŗ iQ;rw[←fs,←fr,←q8 ur];unfold Un;rw[←re_eq_norm.mpr,re_tsum ct]
 ·apply Vn iQ ű;intro n;beta_reduce;apply eg<|LSeries.norm_term_le_of_re_le_re (s:=cP) _ _ _;·rw[re_eq_norm.mpr];apply vp;exact_mod_cast eB
  ·rwa[Ų,ų]
 ·apply dx;intro n;apply vp;exact_mod_cast eB
lemma vH:∃C≥0,∀(cP t:ℝ),1<cP→‖-(ć â) (cP+t*Á)/(â) (cP+t*Á)‖≤(cP-1)⁻¹+C:=by
 obtain⟨Ÿ,Ŷ⟩:=j6.mp y';obtain⟨δ,Ź,Ų⟩:=Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp Ŷ);set B:=max Ÿ 0;refine⟨(δ/2)⁻¹+B,by positivity,λcP t Ŵ↦?_⟩;set σ:=min cP (1+δ/2)with ű;have ŵ:1<σ:=lt_min Ŵ (by grind);have ź:‖-(ć â) σ/â σ-((σ:ℂ)-1)⁻¹‖≤B:=by have ŷ:=Ų (by rw[Bl,←cY,←ofReal_sub,bJ,dC,aq (by linarith)];linarith[Ũ cP (1+δ/2)]) (λh↦by have:=ofReal_eq_one.mp h;linarith);simp only[iH,qR,M',M_,ni,jP]at ŷ;exact ŷ.trans (ny Ÿ 0)
 have ų:‖((σ:ℂ)-1)⁻¹‖=(σ-1)⁻¹:=by rw[←cY,←ofReal_sub,←jg,bJ,dC,aq (qd.mpr (by grind))]
 have ŷ:‖-(ć â) (cP+t*Á)/â (cP+t*Á)‖≤(σ-1)⁻¹+B:=by refine(Ff σ cP t ŵ (a7 _ _)).trans ?_;rw[←fs,←fr];exact(pR _ ((σ:ℂ)-1)⁻¹).trans (by rw[ų];grind)
 have Ż:(σ-1)⁻¹≤(cP-1)⁻¹+(δ/2)⁻¹:=by
  rcases Dl cP (1+δ/2)with h|h;·rw[ű,gE h];grind[gu.mpr (by grind:(0:ℝ)≤δ/2)]
  ·rw[ű,fi h,qv];grind[gu.mpr (by grind:(0:ℝ)≤cP-1)]
 grind
end
section
open Complex Set Filter MeasureTheory ArithmeticFunction
open ArithmeticFunction(vonMangoldt)
lemma tp(s:ℂ)(ű:1<s.re):-ć â s/â s=∑' n,(Ş) n/(n:ℂ)^s:=by
 rw[←q8 ű];dsimp[Un,LSeries.term];nth_rewrite 2[Vo (b:=0) ?_];·simp
 ·have:=mc ű;dsimp[LSeriesSummable]at this;convert! this;rename ℕ=>n;by_cases h:n=0<;>simp[LSeries.term,h]
end
section
open Nat Filter Topology Set Function Complex Real ComplexConjugate MeasureTheory
open ArithmeticFunction(vonMangoldt)
lemma AnalyticOn.fB{C r R:ℝ}{f:ℂ→ℂ}{w:ℂ}(Ų:r≤R)(ű:AnalyticOn ℂ f (Ϧ 0 R))(Ŵ:∀z∈ta 0 r,‖f z‖≤C)(ų:w∈Ϧ 0 r):‖f w‖≤C:=by
 apply norm_le_of_forall_mem_frontier_norm_le (U:=Ϧ 0 r) Metric.isBounded_closedBall;·apply EF;rw[sM];exact RO (AnalyticOn.mono ű (kt Ų))
 ·rw[frontier_closedBall'];exact Ŵ
 ·rw[sM];exact ų
lemma Fe{M r R:ℝ}{f:ℂ→ℂ}{z:ℂ}(Ź:0<M)(Ÿ:0<R)(ŷ:r<R)(Ŷ:AnalyticOn ℂ f (aE 0 R))(Ŵ:f 0=0)(Ų:∀z∈aE 0 R,(f z).re≤M)(ŵ:z∈Ϧ 0 r):‖f z‖≤(2*M*r)/(R-r):=by
 have ű:∀ε>0,‖f z‖≤(2*(M+ε)*‖z‖)/(R-‖z‖):=by intro ε ź;apply borelCaratheodory_zero;exacts[by grind,Ŷ.differentiableOn,λz ż↦by rw[qx];grind[Ų z ż],Ÿ,by exact lO.mpr (dk (pn.mp ŵ) ŷ),Ŵ]
 have ų:‖f z‖≤(2*M*‖z‖)/(R-‖z‖):=by
  have ų:ĳ (λε↦(2*(M+ε)*‖z‖)/(R-‖z‖)) (r5 0 (Ioi 0)) (pS ((2*M*‖z‖)/(R-‖z‖))):=by refine tendsto_nhdsWithin_of_tendsto_nhds (RI ?_ _ _ (by ring));exact RL ((bH.mul (bH.add ec)).mul bH) _
  refine le_of_tendsto_of_tendsto gN ų ?_;exact eventually_of_mem kp λε Ż↦ű ε Ż
 rw[oy,jQ]at ŵ;refine eg ų ?_;gcongr;exact a8 (a8 (zero_le_two) (md Ź)) (eg (me z) ŵ)
lemma Fd{r ŵ R:ℝ}{f:ℂ→ℂ}{z:ℂ}(ų:r<ŵ)(Ŵ:ŵ<R)(Ų:t9 ℂ f (aE 0 R))(Ŷ:z∈Ϧ 0 r):ć f z=(1/(2*Ì*Á))•∮w in C(0,ŵ),(w-z)⁻¹^2•f w:=by have ű:=lO.mpr<|(pn.mp Ŷ).trans_lt ų;simp[←two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable of (qA Ŵ) Ų ű]
lemma Fc{M r ŷ R:ℝ}{f:ℂ→ℂ}{z:ℂ}(Ź:0<M)(Ż:0<r)(Ŷ:r<ŷ)(ų:ŷ<R)(ű:AnalyticOn ℂ f (aE 0 R))(Ų:f 0=0)(Ŵ:∀z∈aE 0 R,(f z).re≤M)(ŵ:z∈Ϧ 0 r):‖(ć f) z‖≤2*M*(ŷ)^2/((R-ŷ)*(ŷ-r)^2):=by
 rw[Fd Ŷ ų ű.differentiableOn ŵ,bI];grw[I8 (by grind) (C:=2*M*ŷ/((R-ŷ)*(ŷ-r)^2))];·exact cJ (by ring)
 ·intro ź Ÿ;rw[ğ,eh];grw[Fe Ź (by grind) ų ű Ų Ŵ (Metric.sphere_subset_closedBall Ÿ)];suffices‖(ź-z)⁻¹^2‖≤1/(ŷ-r)^2 by
   grw[this];·exact cJ (by field)
   ·refine a8 (a8 ?_ ?_) (gu.mpr ?_)<;>grind
  have ż:ŷ-r≤‖ź-z‖:=by simp at Ÿ ŵ;rw[←Ÿ];exact eg (by grind) (fh ź z)
  rw[sE,jz,bI,Ua];gcongr
lemma Fb{M r R:ℝ}{f:ℂ→ℂ}{z:ℂ}(Ŷ:0<M)(ŵ:0<r)(ŷ:r<R)(ų:AnalyticOn ℂ f (aE 0 R))(Ų:f 0=0)(ű:∀z∈aE 0 R,(f z).re≤M)(Ŵ:z∈Ϧ 0 r):‖ć f z‖≤16*M*R^2/(R-r)^3:=by
 have SA:2*M*((R+r)/2)^2/((R-(R+r)/2)*((R+r)/2-r)^2)=4*M*(R+r)^2/(R-r)^3:=by field_simp;ring
 calc‖ć f z‖
 _≤4*M*(R+r)^2/(R-r)^3:=SA▸Fc Ŷ ŵ (by grind) (by grind) ų Ų ű Ŵ
 _≤16*M*R^2/(R-r)^3:=by
  have:16*M*R^2=4*M*(2*R)^2:=by ring
  rw[this];bound
lemma Fa{r R:ℝ}{B:ℂ→ℂ}(ż:0<r)(ź:r<R)(ű:bX ℂ B (Ϧ (0:ℂ) R))(Ų:∀z∈Ϧ (0:ℂ) R,B z≠0):∃(Ŵ:ℂ→ℂ),(bX ℂ Ŵ (aE 0 R))∧(Ŵ 0=0)∧(∀z∈Ϧ 0 r,(ć Ŵ) z=(ć B) z/(B z))∧(∀z∈aE 0 R,Ö ‖B z‖-Ö ‖B 0‖=(Ŵ z).re):=by
 obtain⟨Ŵ,Ż⟩:∃Ŵ:ℂ→ℂ,(∀z∈aE 0 R,(dr Ŵ (ć B z/B z) z))∧Ŵ 0=0∧(∀z∈aE 0 R,Ö ‖B z‖-Ö ‖B 0‖=(Ŵ z).re):=by
  set f:=λz↦ć B z/B z;have Η:=(ű.deriv.mono iJ).div (ű.mono iJ) (λz ų↦Ų z<|iJ ų);obtain⟨J,Ε⟩:=EE Η.differentiableOn;refine⟨λz↦J z-J 0,λz ų↦(Ε z ų).sub_const _,by simp,?_⟩;set H:=λz↦exp (J z-J 0)/B z;have Ŷ:∀z∈aE 0 R,dr (λz↦J z-J 0) (f z) z:=λz ų↦(Ε z ų).sub_const _;have ŵ:∀z∈aE 0 R,dr H 0 z:=by intro z ų;have:=(Complex.hasDerivAt_exp _).comp z (Ŷ z ų);convert! this.div (ű.differentiableOn.differentiableAt (Metric.closedBall_mem_nhds_of_mem ų)|>.hasDerivAt) (Ų z<|iJ ų)using 1;ring!;grind
  have Ź:∀z∈aE 0 R,H z=H 0:=by intro z ų;have Ÿ:t9 ℂ H (aE 0 R):=λz ų↦(ŵ z ų).differentiableAt.differentiableWithinAt;refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 R) Ÿ ?_ ų (vm (Metric.pos_of_mem_ball ų));intro x Α;rw[fderivWithin_of_isOpen of Α,←Bv];exact(ŵ x Α).hasFDerivAt.fderiv
  have ŷ:∀z∈vn 0 R,Â (J z-J 0).re=‖B z‖/‖B 0‖:=by intro z ų;have Ž:=Ź z ų;simp[H,gA]at Ž;rw[r8 (Ų z (iJ ų)),f9]at Ž;rw[←kK,←f_,b9];exact enorm_eq_iff_norm_eq.mp (pW enorm Ž)
  intro z ų;have ž:=Ų z (iJ ų);have ſ:=Ų 0 (by norm_num;linarith);rw[←Ů (oD.mpr ž) (oD.mpr ſ),←ŷ z ų,ā]
 have Β:∀z,z∈aE (0:ℂ) r→z∈Ϧ (0:ℂ) R:=by intro z ų;apply pn.mpr;rw[lO]at ų;grind
 refine⟨Ŵ,λz ų↦?_,Ż.2.1,λz ų↦?_,Ż.2.2⟩;·exact nj (λw Ζ↦(Ż.1 w Ζ).differentiableAt.differentiableWithinAt) (qT of ų)
 ·exact(Ż.1 z (qA ź ų)).deriv
lemma vG{Ÿ r R:ℝ}{B:ℂ→ℂ}(Ŷ:0<Ÿ)(Ŵ:Ÿ<r)(ŵ:r<R)(Ų:bX ℂ B (Ϧ (0:ℂ) R))(ų:∀z∈Ϧ (0:ℂ) r,B z≠0):∃(ŷ:ℂ→ℂ),(bX ℂ ŷ (aE 0 r))∧(ŷ 0=0)∧(∀z∈Ϧ 0 Ÿ,(ć ŷ) z=(ć B) z/(B z))∧(∀z∈aE 0 r,Ö ‖B z‖-Ö ‖B 0‖=(ŷ z).re):=by have ű:bX ℂ B (Ϧ (0:ℂ) r):=Ų.mono (kt ŵ.le);exact Fa Ŷ Ŵ ű ų
def Ϡ(R:ℝ)(f:ℂ→ℂ):s8 ℂ:={ρ:ℂ|‖ρ‖≤R∧f ρ=0}
lemma eY{r:ℝ}{f:ℂ→ℂ}(Ų:r<1)(ű:(Ϡ 1 f).Finite):(Ϡ r f).Finite:=by apply Finite.subset ű;refine ofPred_subset_ofPred.mpr ?_;intro z ų;exact⟨by grind,ų.2⟩
open Classical
def q_(f:ℂ→ℂ)(z:ℂ):ℂ:=if h1:kV ℂ f z then if h2:ob f z≠⊤then(h1.analyticOrderAt_ne_top.mp h2).choose z else 0 else 0
lemma y_{R:ℝ}{f:ℂ→ℂ}{ρ:ℂ}(Ż:R<1)(Ÿ:bX ℂ f (Ϧ (0:ℂ) 1))(Ŷ:f 0≠0)(ż:ρ∈Ϡ R f):∃Ź:ℂ→ℂ,kV ℂ Ź ρ∧Ź ρ≠0∧q_ f ρ=Ź ρ∧f=ᶠ[pS ρ]λz↦(z-ρ)^Ń f ρ*Ź z:=by
 have ŵ:0∈Ϧ (0:ℂ) 1:=by rw[oy,jQ,L_];exact iG
 have ű:ρ∈Ϧ (0:ℂ) 1:=by rw[oy,jQ];grind[ż.1]
 have ŷ:ob f 0=0:=by rw[nh];exact Or.symm (Ur λa Ž↦Ŷ a)
 have ų:=by refine MA Ÿ (Metric.isPreconnected_closedBall) ŵ ű (sG.mp ?_);rw[ŷ];exact ENat.top_pos
 have Ų:=(Ÿ ρ ű);obtain⟨Ź,Ŵ,ź⟩:=(Ų.analyticOrderAt_ne_top.mp ų).choose_spec;set g:=(Ų.analyticOrderAt_ne_top.mp ų).choose;refine⟨g,Ź,Ŵ,?_,ź⟩;simp[q_,Ų,ų,g]
def nD(r:ℝ)(f:ℂ→ℂ)(z:ℂ):ℂ:=if du:(Ϡ r f).Finite then if _:z∈Ϡ r f then q_ f z/∏ρ∈(du.toFinset\{z}),(z-ρ)^(Ń f ρ)else f z/∏ρ∈(du.toFinset),(z-ρ)^(Ń f ρ)else 1
lemma y9(s:Finset ℂ)(g:ℂ→ℕ)(w:ℂ):kV ℂ (λz↦∏ρ∈s,(z-ρ)^g ρ) w:=by induction s using Finset.induction with|empty=>simp;exact eA|@insert a s' mo ih=>have:(λz↦∏ρ∈insert a s',(z-ρ)^g ρ)=λz↦(z-a)^g a*∏ρ∈s',(z-ρ)^g ρ:=funext λz↦cZ mo;rw[this];exact((jl.sub eA).pow _).mul ih
lemma E'{r R:ℝ}{f:ℂ→ℂ}(vP:r<R)(R_lt_one:R<1)(rH:bX ℂ f (Ϧ (0:ℂ) 1))(vw:f 0≠0):bX ℂ (nD r f) (Ϧ (0:ℂ) R):=by
 intro w hw;unfold nD;by_cases ű:(Ϡ r f).Finite
 ·simp[ű];by_cases Ų:w∈Ϡ r f
  ·obtain⟨ſ,ų,Ŵ,Ŷ⟩:=y_ (by grind) (rH.mono (kt (by grind))) vw Ų;have Ž:∀ᶠz in pS w,(if h:z∈Ϡ r f then q_ f z/∏ρ∈ű.toFinset\{z},(z-ρ)^Ń f ρ else f z/∏ρ∈ű.toFinset,(z-ρ)^Ń f ρ)=ſ z/∏ρ∈ű.toFinset\{w},(z-ρ)^Ń f ρ:=by
    filter_upwards[Ŷ.2,ų.continuousAt.eventually_ne Ŵ]with z ź ž;by_cases h:z=w;·subst h;rw[dif_pos Ų];congr 1;exact Ŷ.1
    ·have ŵ:z∉Ϡ r f:=by intro Ż;have ż:=Ż.2;rw[ź]at ż;exact absurd ż (iL (nz _ (IT h)) ž)
     rw[dif_neg ŵ,ź];have ŷ:=ű.mem_toFinset.mpr Ų;rw[Finset.prod_eq_prod_sdiff_singleton_mul ŷ (λρ↦(z-ρ)^Ń f ρ)];rw[f9 ((z-w)^Ń f w) (ſ z)];rw[mul_div_mul_right _ _ (nz _ (IT h))]
   apply ų.div _ _|>λh↦h.congr _;·useλz↦∏ρ∈ű.toFinset\{w},(z-ρ)^Ń f ρ
   ·exact y9 _ _ _
   ·simp[t8,L9,kU,bc,not_exists,vu];intro x _ Ÿ;exactλŹ↦absurd (nA.mp Ź).symm Ÿ
   ·filter_upwards[Ž]with z ź using ź.symm
  ·apply AnalyticAt.congr _ _;·exactλz↦f z/∏ρ∈ű.toFinset,(z-ρ)^Ń f ρ
   ·refine RR ?_ ?_ ?_;·exact rH w (pn.mpr<|eg hw.out<|by grind)
    ·exact y9 _ _ _
    ·simp[lS,t8,eL,L9,nA,↓existsAndEq,h8,IU,vu];exactλh↦absurd h Ų
   ·filter_upwards[qT (Mc.mpr ű.isClosed) Ų]with z ź;split_ifs with h;·exact absurd h ź
    ·rfl
 ·simp[ű];exact eA
def eX(r R:ℝ)(f:ℂ→ℂ)(z:ℂ):ℂ:=if du:(Ϡ r f).Finite then(nD r f) z*(∏ρ∈du.toFinset,(R-z*(conj ρ)/R)^(Ń f ρ))else 1
lemma tn{r R:ℝ}{f:ℂ→ℂ}(Ÿ:0<r)(Ŵ:r<R)(ų:R<1)(ŵ:(Ϡ 1 f).Finite)(Ŷ:bX ℂ f (Ϧ (0:ℂ) 1))(Ų:f 0≠0):bX ℂ (eX r R f) (Ϧ (0:ℂ) R):=by
 have R_pos:=dF Ÿ Ŵ;have ŷ:=dF Ŵ ų;unfold eX;by_cases ű:(Ϡ r f).Finite;·simp[ű];refine tg (E' Ŵ ų Ŷ Ų) (Finset.analyticOnNhd_fun_prod (eY ŷ ŵ).toFinset ?_);intro w Ź;refine Mw (Mv ou (Mz (tg analyticOnNhd_id ou) ou ?_)) _;intro w' UC;exact_mod_cast wz R_pos
 ·simp[ű];exact ou
lemma y8{r R:ℝ}{f:ℂ→ℂ}(ŵ:0<r)(ų:r<1)(Ŵ:r<R)(ű:(Ϡ 1 f).Finite)(vw:f 0≠0):‖eX r R f 0‖=‖f 0‖*(∏ρ∈(eY ų ű).toFinset,(R/‖ρ‖)^(Ń f ρ)):=by
 have Ų:¬(0∈Ϡ r f):=by apply I_.mpr;simp;intro r;exact Θ.mp vw
 unfold eX nD;simp[eY ų ű,Ų,qb];rw[b9,df,aq (by grind)];refine(mul_right_inj' (oD.mpr vw)).mpr ?_;rw[←kT,←kS];simp[ch,az,Ua]
lemma E_{r R:ℝ}{f:ℂ→ℂ}(oJ:0<r)(vP:r<R)(ű:R<1)(jJ:(Ϡ 1 f).Finite)(vw:f 0≠0):‖f 0‖≤‖eX r R f 0‖:=by
 have us:=dF vP ű;rw[y8 oJ us vP jJ vw,←jP ‖f 0‖];refine dg (by rw[jP]) ?_ (iG) (a8 (me (f 0)) iG);rw[←u_ (s:=(eY us jJ).toFinset)];apply Ϛ;·intro ρ xH;exact iG
 ·intro ρ xH;simp[Ϡ]at xH;apply mD;rw[jc];·grind
  ·rw[ei];by_contra h;rw[h]at xH;exact vw xH.2
lemma y7{B r R:ℝ}{f:ℂ→ℂ}{z:ℂ}(ż:0<r)(Ŷ:r<R)(ŵ:R<1)(Ų:(Ϡ 1 f).Finite)(Ÿ:bX ℂ f (Ϧ (0:ℂ) 1))(ű:f 0≠0)(Ż:∀(z:ℂ),‖z‖≤R→‖f z‖≤B)(Ε:z∈Ϧ (0:ℂ) R):‖eX r R f z‖≤B:=by
 have ź:=dF Ŷ ŵ;have ž:=dF ż Ŷ;refine AnalyticOn.fB (le_refl R) (MB (tn ż Ŷ ŵ Ų Ÿ ű)) ?_ Ε;intro w ſ;rw[mem_sphere_iff_norm,jQ]at ſ;have ų:¬(w∈Ϡ r f):=by apply I_.mpr;intro Β;grind
 have Ŵ:‖eX r R f w‖=‖f w‖:=by
  unfold eX nD;simp[eY ź Ų,ų,qb];rw[b9,df,mul_right_eq_self₀];by_cases ŷ:‖f w‖=0;·exact ez ŷ
  ·apply ū;rw[←kT,←kS];apply Finset.prod_eq_one;intro Α Ź;have Ž:(R:ℂ)-w*gC ℂ Α/R=(conj w-conj Α)*w/R:=by rw[sub_mul,←normSq_eq_conj_mul_self,ĺ,ſ,n_];field_simp
   rw[Ž,f_,eh,←map_sub,cf,bJ,ſ,l' (md ž)];field_simp;rw[←fl,div_self,vb];rw[mb]at Ź;exact oD.mpr (g8.mpr (λh↦ų (h▸Ź)))
 rw[Ŵ];exact Ż w (cJ ſ)
lemma vF{r R:ℝ}{f:ℂ→ℂ}(Ź:0<r)(Ŵ:r<R)(Ÿ:R<1)(ŵ:(Ϡ 1 f).Finite)(Ŷ:bX ℂ f (Ϧ (0:ℂ) 1))(ű:f 0≠0):∀z∈Ϧ (0:ℂ) r,eX r R f z≠0:=by
 have ŷ:=dF Ŵ Ÿ;have ź:=dF Ź Ŵ;intro z Ž;have ų:‖z‖≤r:=by rwa[oy,jQ]at Ž
 have Ų:‖z‖<R:=by grind
 let C5:=eY ŷ ŵ;have A2:∏ρ∈C5.toFinset,(↑R-z*(gC ℂ) ρ/↑R)^Ń f ρ≠0:=by
  apply pm.mpr;intro ρ xH;apply nz;norm_num[nA,qF];simp[Ϡ]at xH;rw[eq_div_iff]<;>norm_num[mO,norm_def]at*;·rw[sqrt_lt' (by linarith)]at Ų;rw[Real.sqrt_le_iff]at xH;refineλh↦absurd h ?_;nlinarith[bo (z.re-ρ.re),bo (z.im-ρ.im),Bc Ŵ ź]
  ·grind
 unfold eX nD;by_cases iO:z∈Ϡ r f;·simp only[C5,iO,↓Ij];obtain⟨_,_,mo,ż⟩:=y_ (by grind) (Ŷ.mono (kt (by grind))) ű iO;rw[ż.1];refine iL (Vk mo (pm.mpr λρ xH=>nz _ (g8.mpr λh=>(kU.mp xH).2 (bc.mpr h.symm)))) A2
 ·simp only[C5,iO,↓Ij];refine iL (Vk (λŻ↦iO ⟨ų,Ż⟩) (pm.mpr λρ xH=>nz _ (g8.mpr λh↦iO (h▸C5.mem_toFinset.mp xH)))) A2
lemma y6{B r R:ℝ}{f:ℂ→ℂ}(oJ:0<r)(Ų:r<1)(Ŷ:r<R)(ź:R<1)(ŷ:bX ℂ f (Ϧ (0:ℂ) 1))(ŵ:f 0=1)(ű:(Ϡ 1 f).Finite)(Ź:∀z:ℂ,‖z‖≤R→‖f z‖≤B):∑ρ∈(eY Ų ű).toFinset,Ń f ρ≤1/Ö (R/r)*Ö B:=by
 have R_pos:=dF oJ Ŷ;have ų:f 0≠0:=by rw[ŵ];exact iM
 have Ŵ:=y8 oJ Ų Ŷ ű ų;rw[ŵ,ni,dE]at Ŵ;rw[bI,PZ,ń (ar (by simp[qO oJ,Ŷ])),←Ĵ];refine bp (ť (iK R_pos oJ) _) ?_;calc(R/r)^∑ρ∈(eY Ų ű).toFinset,Ń f ρ=∏ρ∈(eY Ų ű).toFinset,(R/r)^Ń f ρ:=by rw[Finset.prod_pow_eq_pow_sum]
 _≤∏ρ∈(eY Ų ű).toFinset,(R/‖ρ‖)^Ń f ρ:=by
  apply Ϛ;·intro ρ _;exact gr (dB (md R_pos) (md oJ)) _
  ·intro ρ Ż;have Ÿ:=(eY Ų ű).mem_toFinset.mp Ż;refine oo (dB (md R_pos) (md oJ)) ?_ _;refine iI (md R_pos) (ei.mpr ?_) (Ÿ.1);rintro rfl;exact ų Ÿ.2
 _≤B:=by rw[←Ŵ];exact y7 oJ Ŷ ź ű ŷ ų Ź (Metric.mem_closedBall_self (md R_pos))
def tm{Ź r R:ℝ}{f:ℂ→ℂ}(Ÿ:0<Ź)(ŷ:Ź<r)(Ŷ:0<r)(ŵ:r<R)(Ŵ:R<1)(Ų:bX ℂ f (Ϧ (0:ℂ) 1))(ų:f 0=1)(ű:(Ϡ 1 f).Finite)(z:ℂ):ℂ:=(vG Ÿ ŷ ŵ (tn Ŷ ŵ Ŵ ű Ų (ų▸iM)) (vF Ŷ ŵ Ŵ ű Ų (ų▸iM))).choose z
lemma E9{B Η r R:ℝ}{f:ℂ→ℂ}{z:ℂ}(Α:1<B)(ź:0<Η)(ŷ:Η<r)(Ź:0<r)(ŵ:r<R)(Ŵ:R<1)(ų:bX ℂ f (Ϧ (0:ℂ) 1))(ű:f 0=1)(Ų:(Ϡ 1 f).Finite)(Β:∀z:ℂ,‖z‖≤R→‖f z‖≤B)(Μ:z∈Ϧ (0:ℂ) Η):‖ć (tm ź ŷ Ź ŵ Ŵ ų ű Ų) z‖≤16*Ö (B)*r^2/(r-Η)^3:=by
 have Ź:=dF ź ŷ;let Ż:=tn Ź ŵ Ŵ Ų ų (ű▸iM);let Ŷ:=vF Ź ŵ Ŵ Ų ų (ű▸iM);let Ÿ:=vG ź ŷ ŵ Ż Ŷ;set Ν:=Ÿ.choose with ſ;obtain⟨ż,Ž,ž,Ε⟩:=Ÿ.choose_spec;rw[←ſ]at ż Ž ž Ε;have Dd:Ν=(tm ź ŷ Ź ŵ Ŵ ų ű Ų):=by unfold tm;rw[←ſ]
 rw[←Dd];refine Fb (ar Α) ź ŷ (ż.analyticOn) Ž ?_ Μ;intro w Ι;rw[←Ε w Ι];have Ζ:w∈Ϧ (0:ℂ) r:=iJ Ι;have Κ:0≤Ö ‖eX r R f 0‖:=by rw[←f5];apply bp pj;rw[←ni (α:=ℂ),←ű];exact E_ Ź ŵ Ŵ Ų (ű▸iM)
 suffices h:Ö ‖eX r R f w‖≤Ö B by grind
 exact bp (ei.mpr (Ŷ w Ζ)) (y7 Ź ŵ Ŵ Ų ų (ű▸iM) Β (kt ŵ.le Ζ))
lemma E8{B Χ r Ζ R:ℝ}{f:ℂ→ℂ}{z:ℂ}(Α:1<B)(ž:0<Χ)(Ŵ:Χ<r)(ź:r<1)(Ź:r<Ζ)(ż:Ζ<R)(ŷ:R<1)(Ų:bX ℂ f (Ϧ (0:ℂ) 1))(ų:f 0=1)(ű:(Ϡ 1 f).Finite)(Β:∀z:ℂ,‖z‖≤R→‖f z‖≤B)(ύ:z∈Ϧ (0:ℂ) Χ\Ϡ Ζ f):‖(ć f z/f z)-∑ρ∈(eY ź ű).toFinset,Ń f ρ/(z-ρ)‖≤(16*r^2/(r-Χ)^3+1/((R^2/Ζ-Ζ)*Ö (R/Ζ)))*Ö B:=by
 have Ν:Χ<1:=dF Ŵ ź;have Ÿ:0<r:=dF ž Ŵ;have Ż:0<Ζ:=dF Ÿ Ź;have Ŷ:0<R:=dF Ż ż;have ŵ:r<R:=dF Ź ż;have Ρ:Χ<R:=dF Ŵ ŵ;have Ο:=eY ź ű;let S:=Ο.toFinset;let BV:=tm ž Ŵ Ÿ ŵ ŷ Ų ų ű;have Μ:z∉Ϡ r f:=λh↦ύ.2 ⟨h.1.trans Ź.le,h.2⟩;have Ε:‖z‖≤Χ:=by simpa[pn]using ύ.1
 have Κ:∀ρ∈S,‖ρ‖≤r∧f ρ=0:=λρ Η↦Ο.mem_toFinset.mp Η;have Ι:∀ρ∈S,ρ≠0:=λρ Η h↦iM (ų▸h▸(Κ ρ Η).2);have ſ:∀ρ∈S,(↑R:ℂ)-z*(gC ℂ) ρ/↑R≠0:=λρ Η h↦by
  have:‖z*(gC ℂ) ρ/(↑R:ℂ)‖<R:=by rw[f_,bJ,dC,aq Ŷ,eb Ŷ,eh,cf];exact mul_lt_mul (Ε.trans_lt Ρ) ((Κ ρ Η).1.trans_lt ŵ).le (ei.mpr (Ι ρ Η)) Ŷ.le
  rw[←nA.mp h]at this;simp[Ô,ϙ Ŷ]at this
 have Υ:f z≠0:=λh↦Μ ⟨Ε.trans Ŵ.le,h⟩;have Ž:∀ρ∈S,((↑R:ℂ)-z*(gC ℂ) ρ/↑R)^Ń f ρ≠0:=λρ Η↦nz _ (ſ ρ Η);have ϊ:∀ρ∈S,eR ℂ (λw↦((↑R:ℂ)-w*(gC ℂ) ρ/↑R)^Ń f ρ) z:=λρ _↦((c7 _).sub ((aX.mul_const _).div_const _)).pow _;have BW:∀ρ∈S,eR ℂ (λw↦(w-(ρ:ℂ))^Ń f ρ) z:=λρ _↦(aX.sub (c7 _)).pow _;have ς:0<R^2/Ζ-Ζ:=by rw[u',qO Ż,←sq];exact Ik ż Ż.le U8
 have cG:=E9 Α ž Ŵ Ÿ ŵ ŷ Ų ų ű Β ύ.1;have Jn:↑(∑ρ∈S,Ń f ρ)≤1/Ö (R/Ζ)*Ö B:=by
  refine(y6 Ÿ ź ŵ ŷ Ų ų ű Β).trans (cr (đ ?_ ?_) (c5 Α.le));·rw[←f5,Real.log_lt_log_iff pj (iK Ŷ Ż),Il Ż];exact ż
  ·rw[Real.log_le_log_iff (iK Ŷ Ż) (iK Ŷ Ÿ)];exact iI Ŷ.le Ÿ Ź.le
 have Jl:ć (eX r R f) z/eX r R f z=ć f z/f z+∑ρ∈S,↑(Ń f ρ)/(z-R^2/conj ρ)-∑ρ∈S,↑(Ń f ρ)/(z-ρ):=by
  have ό:∑ρ∈S,Dk (λw↦(R-w*conj ρ/R)^↑(Ń f ρ)) z=∑ρ∈S,↑(Ń f ρ)/(z-R^2/conj ρ):=l_ rfl λρ Η↦by
   rw[←Bg,Ma,Ma,logDeriv_id',Ek];·left;simp only[Dk,qR];rw[Ru (c7 _) (by fun_prop),M8,deriv_mul_const ng];simp only[Ue,deriv_id'',dE,zero_sub];have Τ:(gC ℂ) ρ≠0:=T3.mpr (Ι ρ Η);have EO:(↑R:ℂ)≠0:=t'.mpr Ŷ.ne';have EP:z-(↑R:ℂ)^2/conj ρ≠0:=λh↦ſ ρ Η (by rw[nA.mp h,l9 _ Τ,sq,mul_div_cancel_right₀ _ EO,wx]);rw[P1 (ſ ρ Η) EP];field_simp[Τ,EO];ring
   ·exact ng
   ·fun_prop
  have ϋ:∑ρ∈S,Dk (λw↦(w-ρ)^↑(Ń f ρ)) z=∑ρ∈S,↑(Ń f ρ)/(z-ρ):=l_ rfl λρ _↦by have:(λw↦(w-ρ)^Ń f ρ)=(λx↦x^Ń f ρ)∘(λw↦w-ρ):=rfl;rw[←Bg,this,logDeriv_comp (by fun_prop) (by fun_prop)];simp only[Bg,ng,c7,Ru,deriv_id'',Ue,jQ,jP]
  unfold eX nD;simp[Ο,↓Ij,dite_eq_ite,ite_mul,←logDeriv_apply,←ό,←ϋ];have ο:∀ρ∈S,(z-ρ)^Ń f ρ≠0:=λρ Η↦nz _ (g8.mpr λh↦Μ (by rw[h];exact Ο.mem_toFinset.mp Η));have ώ:=(Ų z (kt Ν.le ύ.1)).differentiableAt;rw[←Rs Ž ϊ,←Rs ο BW,←logDeriv_mul _ Υ (pm.mpr Ž) ώ (q5 ϊ),←logDeriv_div _ ?_ ?_ ?_ (q5 BW)];swap;·exact iL Υ (pm.mpr Ž)
  swap;·exact pm.mpr ο
  swap;·exact EH ώ (q5 ϊ)
  have υ:∀ᶠw in 𝓝 z,(if w∈Ϡ r f then(q_ f w/∏ρ∈S\{w},(w-ρ)^Ń f ρ)*∏ρ∈S,(R-w*(gC ℂ) ρ/R)^Ń f ρ else(f w/∏ρ∈S,(w-ρ)^Ń f ρ)*∏ρ∈S,(R-w*(gC ℂ) ρ/R)^Ń f ρ)=(f w*∏ρ∈S,(R-w*(gC ℂ) ρ/R)^Ń f ρ)/∏ρ∈S,(w-ρ)^Ń f ρ:=by filter_upwards[(Mc.mpr Ο.isClosed).mem_nhds Μ]with w Jm using by rw[κ Jm];ring
  simp[Dk,qR];exact congrArg₂ (·/·) (Ni υ) υ.self_of_nhds
 have Jk:ć f z/f z-∑ρ∈S,↑(Ń f ρ)/(z-ρ)=ć BV z-∑ρ∈S,↑(Ń f ρ)/(z-R^2/conj ρ):=by have Jo:=(vG ž Ŵ ŵ (tn Ÿ ŵ ŷ ű Ų (ų▸iM)) (vF Ÿ ŵ ŷ ű Ų (ų▸iM))).choose_spec.2.2.1 z ύ.1;rw[eq_sub_iff_add_eq,sub_add_eq_add_sub,←Jl,I5];exact Jo
 have EN:‖ć f z/f z-∑ρ∈S,↑(Ń f ρ)/(z-ρ)‖≤‖ć BV z‖+1/(R^2/Ζ-Ζ)*↑(∑ρ∈S,Ń f ρ):=by
  rw[Jk,gP];refine kk gM ?_;simp only[fs,qz,l8,gs];refine(ŧ _ _).trans (Ò λρ Η↦?_);rw[f_,RCLike.norm_natCast];refine iI (ke _) ς ?_;rw[norm_sub_rev];calc R^2/Ζ-Ζ≤‖↑R^2/conj ρ‖-‖z‖:=by refine sub_le_sub ?_ (Ε.trans (Ŵ.le.trans Ź.le));rw[f_,sE,Ô,ew,aq Ŷ];exact iI (bo R) (ei.mpr (T3.mpr (Ι ρ Η))) (by rw[cf];grind[(Κ ρ Η).1])
  _≤‖↑R^2/conj ρ-z‖:=fh _ _
 calc _≤‖ć BV z‖+1/(R^2/Ζ-Ζ)*↑(∑ρ∈S,Ń f ρ):=EN
 _≤16*Ö B*r^2/(r-Χ)^3+1/(R^2/Ζ-Ζ)*(1/Ö (R/Ζ)*Ö B):=by grind[Ϥ Jn (dB iG ς.le)]
 _=_:=by field_simp
variable{α R:Type*}[SeminormedCommRing R][NormMulClass R][NormOneClass R]{f:α→R}{x:R}
lemma HasProd.dK(ű:HasProd f x):HasProd (‖f ·‖₊) ‖x‖₊:=by simp[HasProd,←nnnorm_prod,Iq]at⊢ű;exact ű.nnnorm
lemma Multipliable.dK(ű:Multipliable f):Multipliable (‖f ·‖₊):=let⟨x,hx⟩:=ű;⟨‖x‖₊,hx.dK⟩
lemma Multipliable.gk(ű:Multipliable f):‖∏' i,f i‖₊=∏' i,‖f i‖₊:=ű.hasProd.dK.tprod_eq.symm
lemma E7(t:ℝ):‖(b8) (3/2+Á*t)‖₊≥‖(b8) 3/(b8) (3/2)‖₊:=by
 have mp:∀{s:ℂ},1<s.re→Multipliable λp:Primes↦(1-(p:ℂ)^(-s))⁻¹:=by intro s ŵ;exact⟨(b8) s,riemannZeta_eulerProduct_hasProd ŵ⟩
 have Ŵ:1<((3:ℂ)/2).re:=by norm_num
 have h₂:1<(3:ℂ).re:=by norm_num
 have ų:1<(3/2+Á*(t:ℂ)).re:=by norm_num
 rw[nnnorm_div,ge_iff_le,ka (nnnorm_pos.mpr (ks (by grind))),←q4 Ŵ,←q4 h₂,←q4 ų,(mp Ŵ).gk,(mp h₂).gk,(mp ų).gk,←(mp ų).dK.tprod_mul (mp Ŵ).dK];refine(mp h₂).dK.tprod_le_tprod (λp↦?_) ((mp ų).dK.mul (mp Ŵ).dK);simp only[nnnorm_inv,←mul_inv];have Ų:‖1-(p:ℂ)^(-3:ℂ)‖₊=‖1+(p:ℂ)^((-3:ℂ)/2)‖₊*‖1-(p:ℂ)^(-((3:ℂ)/2))‖₊:=by rw[←nnnorm_mul];congr 1;ring;rw[←cpow_nat_mul];ring
 have ű:∀{s:ℂ},1<s.re→(1-(p:ℂ)^(-s))≠0:=λŵ↦one_sub_prime_cpow_ne_zero p.2 ŵ;rw[inv_le_inv₀,Ų]
 ·apply _root_.mul_le_mul_left;rw[←Rq,←Rq];apply toNNReal_le_toNNReal;calc‖1-(p:ℂ)^(-(3/2+Á*↑t))‖≤1+‖(p:ℂ)^(-(3/2+Á*↑t))‖:=by rw[←Complex.norm_of_nonneg iG];exact e6 _ _
  _=‖1+(p:ℂ)^(-(3:ℂ)/2)‖:=by
   have:0≤1+(p:ℝ)^(-(3:ℝ)/2):=by grind[bq (Bt ↑p) (-3/2)]
   simp[pc (Prime.pos p.2),neg_div'];rw[←l' this,←bJ,jh,nl (Bt ↑p)];push_cast;rfl
 ·exact ei.mpr (ű h₂)
 ·exact kI (ei.mpr (ű ų)) (ei.mpr (ű Ŵ))
lemma E6{s:ℂ}(ſ:‖s‖≤1){t:ℝ}(Η:|t|≥2):‖(â) (s+3/2+Á*t)‖≤7+2*|t|:=by
 have ž:-1≤ s.re:=by grind[de.mp ((bA s).trans ſ)]
 have Ŵ:=(dD s).trans ſ;let w:=s+3/2+Á*t;have Ε:w.re=s.re+3/2:=by simp[w]
 have Ÿ:w.im=s.im+t:=by simp[w]
 have ű:0<w.re:=by grind
 have Ų:w≠1:=λh↦by have:=c4 qG h;simp[w]at this;cases abs_cases t<;>grind[de.mp Ŵ]
 rw[←za pj ű Ų,nE];have Ź:(∑n∈dX 2,(1:ℂ)/(n:ℂ)^w)=1:=by simp[gy,Mt (c6 ű)]
 have Β:‖(-(1:ℂ)^(1-w))/(1-w)‖≤1:=by rw[Qa,f_,fs,ni,ϗ (ei.mpr (g8.mpr Ų.symm))];have:=dD (1-w);simp only[P',je,Ÿ,zero_sub,ve]at this;cases abs_cases t<;>grind[de.mp Ŵ,de.mp (show|s.im+t|≤‖1-w‖from this)]
 have ŵ:Ð (λx:ℝ↦x^(-w.re-1)) (Ioi 1):=et (by grind) pj;have ź:∀x∈Ioi (1:ℝ),‖((⌊x⌋:ℂ)+1/2-x)/(x:ℂ)^(w+1)‖≤(1/2:ℝ)*x^(-w.re-1):=λx Ŷ↦by
  rw[f_,gQ (pj.trans Ŷ),ag,cD,b9,←l5 (by grind[Ŷ.out]),T5,←gP];have Α:‖((⌊x⌋:ℂ)+1/2-x)‖≤1/2:=by
   have:((⌊x⌋:ℂ)+1/2-x)=(((1/2-RC x:ℝ):ℂ)):=by rw[RC];push_cast;ring
   rw[this,bJ,dC,de];exact⟨by grind[Int.fract_lt_one x],by grind[Int.fract_nonneg x]⟩
  exact cr Α (bq (by grind[Ŷ.out]) _)
 have Ž:‖∫x in Ioi (1:ℝ),((⌊x⌋:ℂ)+1/2-x)/(x:ℂ)^(w+1)‖≤(1/2)*(1/w.re):=by
  refine(ı _).trans ?_;have Ζ:=gG (a:=-w.re-1) (by grind) T4;simp only[PS,kP,PV]at Ζ;rw[←Ζ,←Ù];refine t6 ((ŵ.const_mul (1/2)).mono' ?_ ?_) (ŵ.const_mul (1/2)) (by filter_upwards[ŝ kj]with x Ŷ using ź x Ŷ);·exact(((RB.comp n7).add ü).sub Jg|>.div (Jg.pow_const _)).norm.aestronglyMeasurable
  ·filter_upwards[ŝ kj]with x Ŷ;simpa using ź x Ŷ
 have ų:‖w‖≤5/2+|t|:=by have:‖w‖≤1+3/2+|t|:=kk (kk ſ (by norm_num)) (by simp);linarith
 have ż:(1/2)*(1/w.re)≤1:=by rw[j7,ϗ (by grind)];grind
 have Ż:‖w*∫x in Ioi (1:ℝ),((⌊x⌋:ℂ)+1/2-x)/(x:ℂ)^(w+1)‖≤5/2+|t|:=by rw[eh];exact(dg ų (Ž.trans ż) (me _) (by grind[lY t])).trans (by grind)
 rw[Ź];simp only[ϔ];have ŷ:‖(-(1:ℂ)^(-w))/2‖≤1/2:=by rw[Qa];norm_num
 refine(kk (kk (kk (by simp:‖(1:ℂ)‖≤1) Β) ŷ) Ż).trans ?_;grind
lemma y5{a b:ℝ}(Ŵ:1<b)(ų:b<a):‖(â) a‖<‖(â) b‖:=by
 have ű{c:ℝ}(ŵ:1<c):(b8) c=((∑'(n:ℕ),(1:ℝ)/(n+1:ℝ).rpow c):ℝ):=by simp only[Vq];rw[zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num[ŵ])];push_cast;congr;funext n;rw[nl (by grind)];push_cast;rfl
 have Ų{c:ℝ}(ŵ:1<c):ë (λn:ℕ↦((n+2:ℝ)^c)⁻¹):=by exact_mod_cast(e5 2).2 (jL.2 ŵ)
 simp[ű (Ŵ.trans ų),Vq,ű Ŵ];repeat rw[l7]
 ·rw[IS (f:=λn↦(_^a)⁻¹),IS (f:=λn:ℕ↦(_^b)⁻¹)];·simp[add_lt_add_iff_left,g7,ot];have h:∀n:ℕ,((n+2:ℝ)^a)⁻¹<((n+2:ℝ)^b)⁻¹:=λ_=>inv_strictAnti₀ (ϑ (by grind) b) (rpow_lt_rpow_of_exponent_lt (by grind) ų);exact Vm (Ų (Ŵ.trans ų)) (Ų Ŵ) (Pi.lt_def.mpr ⟨λn↦(h n).le,0,h 0⟩)
  ·push_cast;simpa[g7,ot]using Ų Ŵ
  ·push_cast;simpa[g7,ot]using Ų (Ŵ.trans ų)
 all_goals exact dx λn↦gu.mpr (g4 (by grind) _)
lemma y4{c z:ℂ}{f:ℂ→ℂ}(Ų:c≠0)(ű:kV ℂ f z):Ġ (λz↦f z/c) z=Ġ f z:=by simp[Ġ,ch,←Pi.mul_def];rw[analyticOrderAt_mul eA ű,nh.mpr,h7];exact .inr (dy Ų)
lemma y3{t:ℝ}(ź:|t|≥2){f:ℂ→ℂ}(Ŷ:f=λz↦(â) (z+3/2+Á*t)):(Ϡ 1 f).Finite:=by
 by_contra ű;rw[Set.not_finite]at ű;obtain⟨x,Ŵ,ų⟩:=ű.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) λ_ Ÿ↦by simpa using Ÿ.1
 have ŵ:bX ℂ f (aE (0:ℂ) 2):=λz ŷ↦by simp[lO,_root_.dist_zero_right]at ŷ;simp[Ŷ,g7];refine RP (rb λh↦?_) (jl.fun_add eA);have:=dD z;have Ź:=c4 qG h;simp at Ź;rw[show z.im=-t by grind,ve]at this;grind
 have Ų:=Mx ŵ Metric.isPreconnected_ball (z₀:=x) (by simp at Ŵ⊢;linarith) (by simp[mem_closure_iff_clusterPt,←accPt_principal_iff_clusterPt];exact ų.mono (principal_mono.mpr λ_ h↦h.2));exact bK (s:=3/2+Á*t) (by norm_num) (by simpa[Ŷ]using Ų (vm (by norm_num)))
def ga(t:ℝ):s8 ℂ:={ρ:ℂ|(â) ρ=0∧‖ρ-(3/2+Á*t)‖≤3/4}
lemma y2(g:ℂ→ℂ)(c z:ℂ):Ġ (λz↦g (z+c)) z=Ġ g (z+c):=by have ű:ob (g∘λz↦z+c) z=ob g (z+c):=analyticOrderAt_comp_of_deriv_ne_zero (AnalyticAt.add jl eA) (by simp);simp[Ġ,←ű,comp_def]
lemma y1{t:ℝ}(ų:|t|≥2):let g:=λz↦â (z+3/2+Á*t)/â (3/2+Á*t);bX ℂ g (Ϧ (0:ℂ) 1)∧g 0=1∧(Ϡ 1 g).Finite∧∀z:ℂ,‖z‖≤1→‖g z‖≤(7+2*|t|)*(‖â (3/2)‖/‖â 3‖):=by
 intro g;have ű:â (3/2+Á*t)≠0:=bK (by norm_num);refine⟨λz Ų↦?_,by simp[g,ű],?_,λz Ų↦?_⟩;·simp[lW,_root_.dist_zero_right]at Ų;refine RQ (ph (rb λh↦?_) (AnalyticAt.add (AnalyticAt.add jl eA) eA));have:=dD z;have Ŷ:=c4 qG h;simp at Ŷ;rw[show z.im=-t by grind,ve]at this;grind
 ·have h:=y3 ų (f:=λz↦â (z+3/2+Á*t)) rfl;simpa[Ϡ,g,or_iff_left ű]using h
 ·simp only[g,f_];rw[div_eq_mul_one_div];refine dg (E6 Ų ų) ?_ (by positivity) (by linarith);have Ŵ:0<‖â 3‖/‖â (3/2)‖:=iK (ei.mpr (bK (by norm_num))) (ei.mpr (bK (by norm_num)));rw[one_div_le (ei.mpr ű) (iK (ei.mpr (bK (by norm_num))) (ei.mpr (bK (by norm_num)))),bI,Ub];have ŵ:=E7 t;simp[nnnorm_div]at ŵ;exact_mod_cast ŵ
lemma yZ:∃C>0,∀t:ℝ,|t|≥2→∀z:ℂ,z.im=t→z.re∈Ó (3/2-2/3) (3/2+2/3)→â z≠0→∀(ű:(ga t).Finite),‖ć â z/â z-∑ρ∈ű.toFinset,Ġ â ρ/(z-ρ)‖≤C*Ö |t|:=by
 have ż:(1:ℝ)<‖â (3/2)‖/‖â 3‖:=by rw[Il (ei.mpr (bK (by norm_num)))];simpa using y5 (a:=3) (b:=3/2) (by norm_num) (by norm_num)
 let Ρ:=16*(3/4:ℝ)^2/(3/4-2/3)^3+1/(((5/6:ℝ)^2/(4/5)-4/5)*Ö ((5/6)/(4/5)));have ſ:0<Ρ:=by
  have Μ:0<Ö ((5/6:ℝ)/(4/5)):=ar (by grind);have Κ:0<(5/6:ℝ)^2/(4/5)-4/5:=by norm_num
  positivity
 let Ż:=1+Ö (11*(‖â (3/2)‖/‖â 3‖))/Ö 2;have Υ:0<Ż:=by
  have:1<11*(‖â (3/2)‖/‖â 3‖):=by linarith
  have:=ar this;have:=ar one_lt_two;positivity
 refine⟨Ρ*Ż,by positivity,λt Ι z ź ŵ Ź Ο↦?_⟩;obtain⟨Η,ο,Ŷ,Ζ⟩:=y1 Ι;let g:ℂ→ℂ:=λw↦â (w+3/2+Á*t)/â (3/2+Á*t);have Ŵ:â (3/2+Á*t)≠0:=bK (by norm_num);let B:=(7+2*|t|)*(‖â (3/2)‖/‖â 3‖);have Β:1<B:=one_lt_mul (by grind) ż;let Z:ℂ:=((z.re-3/2:ℝ):ℂ);have Ų:Z+3/2+Á*t=z:=ext (by simp[Z]) (by simp[Z,ź]);have Ÿ:Z∈Ϧ (0:ℂ) (2/3)\Ϡ (4/5) g:=by refine⟨?_,λh↦Ź (by simpa[g,Ų,Ŵ]using h.2)⟩;simp only[pn,_root_.dist_zero_right,Z,bJ,dC,de];exact⟨by grind[ŵ.1],by grind[ŵ.2]⟩
 have Α:=E8 Β (by grind:(0:ℝ)<2/3) (by grind:(2/3:ℝ)<3/4) (by grind) (by grind:(3/4:ℝ)<4/5) (by grind:(4/5:ℝ)<5/6) (by grind) Η ο Ŷ (λw Τ↦Ζ w (Τ.trans (by grind))) Ÿ;have ŷ:Ö B≤Ż*Ö |t|:=by
  have Ν:Ö B≤Ö |t|+Ö (11*(‖â (3/2)‖/‖â 3‖)):=by rw[←ap (by grind) (by grind)];exact bp (by grind) (by simp[B,←df];exact cr (by grind) (by grind))
  have Ε:1≤Ö |t|/Ö 2:=(jc (ar one_lt_two)).mpr (bp ue Ι);have Χ:0≤Ö (11*(‖â (3/2)‖/‖â 3‖)):=c5 (by grind);calc Ö B≤Ö |t|+Ö (11*(‖â (3/2)‖/‖â 3‖))*(Ö |t|/Ö 2):=by grind[Bh Χ Ε]
  _=Ż*Ö |t|:=by simp[Ż];ring
 have Ž:ć â z/â z-∑ρ∈Ο.toFinset,↑(Ġ â ρ)/(z-ρ)=ć g Z/g Z-∑ρ∈(eY (by grind:(3/4:ℝ)<1) Ŷ).toFinset,↑(Ġ g ρ)/(Z-ρ):=by
  congr 1;·simp[g,M8,div_div_div_cancel_right₀ Ŵ];rw[show(λw↦â (w+3/2+Á*t))=(λw↦â (w+(3/2+Á*t)))by ext w;ring,deriv_comp_add_const,←g7,Ų]
  ·refine qh (λρ↦ρ-(3/2+Á*t)) (λρ↦ρ+(3/2+Á*t)) (λρ ų↦by simp only[mb,Ϡ,ga,l0]at ų⊢;exact⟨ų.2,by simp[g7,ų.1]⟩) (λρ ų↦by simp only[mb,Ϡ,ga,l0]at ų⊢;exact⟨by simpa[g7,Ŵ]using ų.2,by simpa using ų.1⟩) (λ_ _↦by ring) (λ_ _↦by ring) λρ ų↦?_;have ž:kV ℂ (λw↦â (w+3/2+Á*t)) (ρ-(3/2+Á*t)):=by
    simp[g7];refine ph (rb λh↦?_) (jl.add eA);have Ν:ρ=1:=by linear_combination h
    have Ε:=(Ο.mem_toFinset.mp ų).2;rw[Ν]at Ε;have:=dD (1-(3/2+Á*t));simp at this;grind
   rw[y4 Ŵ ž,show(λw↦â (w+3/2+Á*t))=(λw↦â (w+(3/2+Á*t)))by ext w;ring,y2];congr 1;·congr 2;ring
   ·rw[←Ų];ring
 rw[Ž];exact Α.trans (by rw[df];exact Ϥ ŷ ſ.le)
lemma yY:∃(C:ℝ),C>0∧∀(δ:ℝ),δ∈bO 0 1→∀(t:ℝ),|t|≥2→∀(ű:(ga t).Finite),‖(ć (â)) (1+δ+Á*t)/(â) (1+δ+Á*t)-∑ρ∈ű.toFinset,Ń (â) ρ/(1+δ+Á*t-ρ)‖≤C*Ö |t|:=by obtain⟨C,ŵ,Ŵ⟩:=yZ;exact⟨C,ŵ,λδ Ų t ų Ŷ↦Ŵ t ų (1+δ+Á*t) (by simp) ⟨by simp;grind[Ų.1],by simp;grind[Ų.2]⟩ (bK (by simp[Ų.1])) Ŷ⟩
lemma E5:∃(C:ℝ),C>0∧∀(δ:ℝ),δ∈bO 0 1→∀(t:ℝ),|t|≥2→(ga (2*t)).Finite→-((ć (â)) (1+δ+2*Á*t)/(â) (1+δ+2*Á*t)).re≤C*log |t|:=by
 obtain⟨C,hC,o9⟩:=yY;refine⟨C*2,by grind,?_⟩;intro δ hd t ht jJ;suffices h1:-((ć (â)) (1+δ+2*Á*t)/(â) (1+δ+2*Á*t)).re≤C*log |2*t|by refine eg h1 ?_;rw[df C,gO,ap (by norm_num) (by linarith[ht]),T2];exact dg (by rfl) (add_le_add (ß (by norm_num) (by norm_num[ht])) (by rfl)) (Io (c5 (by norm_num)) (c5 (by linarith[ht]))) hC.le
 have So:|2*t|≥2:=by simp[ii,le_mul_iff_one_le_right];grind
 have o9:=o9 δ hd _ So jJ;rw[←xA,neg_sub]at o9;refine eg ?_ (eg (os _) o9);simp only[Ϭ,Bx,t_,re_sum,←df,f9];rw[gP,le_add_iff_nonneg_left];refine oq (λρ ų↦?_);simp only[ga,Ϭ,Bx,eL,l0]at ų;have Ų:ρ.re≤1:=by by_contra ű;simp at ű;exact bK ű ų.1
 simp[div_re,←sq,bb];exact dB (a8 (Bt _) (by grind[hd.1])) (Io (bo _) (bo _))
lemma E4:∃(C:ℝ),C>0∧∀(δ:ℝ),δ∈bO 0 1→∀(t:ℝ),|t|≥2→(ga t).Finite→∀(ρ:ℂ),(â) ρ=0→t=ρ.im→-((ć (â)) (1+δ+Á*t)/(â) (1+δ+Á*t)).re≤C*Ö |t|-1/(1+δ-ρ.re):=by
 obtain⟨C,Υ,Ŷ⟩:=yY;refine⟨7+C,by grind,λδ Β t Μ ű ρ ų ź↦?_⟩;have Ÿ:=Ŷ δ Β t Μ ű;rw[←xA,neg_sub]at Ÿ;replace Ÿ:=(os _).trans Ÿ;have Ź:=Bf λh↦ks h ų;have Ų:∀Ŵ∈ű.toFinset,0≤((Ń â Ŵ:ℂ)/(1+↑δ+Á*↑t-Ŵ)).re:=λŴ Ž↦by
  have Sz:Ŵ.re≤1:=by by_contra! h;exact ks h.le (ű.mem_toFinset.mp Ž).1
  rw[div_re];simp;exact dB (a8 (ke _) (by grind[Β.1])) (normSq_nonneg _)
 by_cases Ż:ρ∈ű.toFinset
 ·have ŵ:(∑Ŵ∈ű.toFinset,((Ń â Ŵ:ℂ)/(1+↑δ+Á*↑t-Ŵ))).re=((Ń â ρ:ℂ)/(1+↑δ+Á*↑t-ρ)).re+∑Ŵ∈ű.toFinset.erase ρ,((Ń â Ŵ:ℂ)/(1+↑δ+Á*↑t-Ŵ)).re:=by rw[←Finset.add_sum_erase _ _ Ż,ag,re_sum]
  have Α:1≤(Ń â ρ:ℝ):=by
   have ż:ρ≠1:=λh↦by rw[h]at Ź;simp at Ź
   have Ε:bX ℂ â {z:ℂ|z≠1}:=λz Ρ=>nj (λ_ h↦(kr h).differentiableWithinAt) (Mb.mem_nhds Ρ);have Τ:Ġ â ρ≠0:=by simp only[Ġ,lS,ENat.toNat_eq_zero,nh,analyticOrderAt_eq_top,wy,not_not];exact⟨⟨Ε ρ ż,ų⟩,λh↦ks (s:=2) (by norm_num) (Ε.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected ż h (by norm_num))⟩
   exact_mod_cast é.mpr Τ
  have ž:1/(1+δ-ρ.re)≤((Ń â ρ:ℂ)/(1+↑δ+Á*↑t-ρ)).re:=by rw[div_re];simp only[natCast_re,natCast_im,ag,jk,cD,je,bf,ce,dU,sg,iA,iB,t_,P',aP,ă,dE,wx,ax,h7,zero_div,bb,←ź];rw[mE,div_self_mul_self',←b9];exact ñ Α (by grind[Β.1])
  have Η:0≤∑Ŵ∈ű.toFinset.erase ρ,((Ń â Ŵ:ℂ)/(1+↑δ+Á*↑t-Ŵ)).re:=oq λŴ Ž↦Ų Ŵ (Finset.mem_of_mem_erase Ž);rw[t_,ŵ]at Ÿ;have Ν:0≤Ö |t|:=c5 (by grind);grind
 ·have ſ:0≤(∑Ŵ∈ű.toFinset,((Ń â Ŵ:ℂ)/(1+↑δ+Á*↑t-Ŵ))).re:=by rw[re_sum];exact oq Ų
  rw[t_]at Ÿ;have ŷ:3/4<‖ρ-(3/2+Á*t)‖:=by by_contra! Ι;exact Ż (ű.mem_toFinset.mpr ⟨ų,Ι⟩)
  have Ζ:ρ.re<3/4:=by
   have Κ:ρ-(3/2+Á*t)=((ρ.re-3/2:ℝ):ℂ):=by apply Complex.ext<;>simp[ź]
   rw[Κ,bJ,dC]at ŷ;rcases lt_abs.mp ŷ with _|_<;>grind
  have Ο:1/(1+δ-ρ.re)≤4:=by rw[ka (by grind[Β.1])];grind[Β.1]
  have Χ:4≤7*Ö |t|:=by grind[bp ue Μ,da]
  grind
lemma E3:∃(C:ℝ),C≥1∧∀(δ:ℝ),δ∈bO 0 1→-((ć (â)) (1+δ)/(â) (1+δ)).re≤1/δ+C:=by obtain⟨C,ų,h⟩:=vH;refine⟨C+1,by grind,λδ ű↦?_⟩;have Ų:=(os _).trans (h (1+δ) 0 (by grind[ű.1]));simp only[jh,cY,ϕ,ă,ax,qv,fr,bR,bI]at Ų⊢;grind
lemma E2{s:ℂ}(Ų:1<s.re):ë (λn↦((Ş) n:ℂ)/(n:ℂ)^s):=by refine(mc Ų).congr (λn↦?_);by_cases ű:n=0<;>simp[LSeries.term,ű]
lemma vE{t:ℝ}(Ų:|t|≥2):(ga t).Finite:=by
 have h:=(y3 Ų (f:=λz↦â (z+3/2+Á*t)) rfl).image (·+(3/2+Á*t));refine h.subset λρ ű↦⟨ρ-(3/2+Á*t),⟨?_,?_⟩,by ring⟩;·simpa using ű.2.trans (by grind)
 ·simp[g7,ű.1]
lemma vD:∃(E:ℝ),E∈bO (0:ℝ) (1/14:ℝ)∧∀(ρ:ℂ),(â) ρ=0→∀(σ:ℝ),σ=ρ.re→∀(t:ℝ),t=ρ.im→|t|≥2→σ≤1-E/log |t|:=by
 obtain⟨A,Τ,Ų⟩:=E3;obtain⟨B,Ι,Ŷ⟩:=E4;obtain⟨C,Η,ŵ⟩:=E5;let D:=5*A+4*B+C;have Υ:1≤D:=by linarith
 refine⟨(14*D)⁻¹,⟨by positivity,by rw[bI,inv_lt_inv₀ (by linarith) (by norm_num)];linarith⟩,λρ ų σ Ž t Β Α↦?_⟩;have Ε:0.6<Ö |t|:=by grind[bp ue Α,da]
 let δ:ℝ:=1/(2*D*Ö |t|);have Ź:δ∈bO 0 1:=⟨by positivity,(Ŋ (by positivity)).mpr (by nlinarith)⟩;have ź(k:ℝ):ë (λn↦(Ş n:ℂ)/(n:ℂ)^(1+(δ:ℂ)+k*Á*t)):=E2 (by simp[Ź.1]);have ű(k:ℝ)(n:ℕ):(Ş n:ℂ)/(n:ℂ)^(1+(δ:ℂ)+k*Á*t)=(Ş n:ℂ)*(n:ℂ)^(-(1:ℂ)-δ)*(n:ℂ)^(-k*Á*t):=by
  rcases j9 n 0 with rfl|ż;·simp
  ·rw[b9,←d5,show-(1+(δ:ℂ)+k*Á*t)=(-(1:ℂ)-δ)+(-k*Á*t)by ring,d6 _ _ (pl.mpr ż),←df]
 have ŷ(n:ℕ):3*((Ş n:ℂ)/(n:ℂ)^(1+(δ:ℂ)+(0:ℝ)*Á*t))+4*((Ş n:ℂ)/(n:ℂ)^(1+(δ:ℂ)+(1:ℝ)*Á*t))+(Ş n:ℂ)/(n:ℂ)^(1+(δ:ℂ)+(2:ℝ)*Á*t)=(Ş n:ℂ)*(n:ℂ)^(-(1:ℂ)-δ)*(3+4*(n:ℂ)^(-Á*t)+(n:ℂ)^(-2*Á*t)):=by rw[ű 0 n,ű 1 n,ű 2 n];simp;ring
 have Ŵ:=(((ź 0).mul_left 3).add ((ź 1).mul_left 4)).add (ź 2)|>.congr ŷ;have Ÿ:3*(-(ć â) (1+δ)/â (1+δ))+4*(-(ć â) (1+δ+Á*t)/â (1+δ+Á*t))+(-(ć â) (1+δ+2*Á*t)/â (1+δ+2*Á*t))=∑' n:ℕ,(Ş n:ℂ)*(n:ℂ)^(-(1:ℂ)-δ)*(3+4*(n:ℂ)^(-Á*t)+(n:ℂ)^(-2*Á*t)):=by rw[tp (1+δ) (by simp[Ź.1]),tp (1+δ+Á*t) (by simp[Ź.1]),tp (1+δ+2*Á*t) (by simp[Ź.1]),←Ś,←Ś];have ż:=((ź 0).mul_left 3).tsum_add ((ź 1).mul_left 4);have ſ:=(((ź 0).mul_left 3).add ((ź 1).mul_left 4)).tsum_add (ź 2);simp[ϕ,ă,ax,cY,ŀ,Bx]at ż ſ;rw[←ż,←ſ];exact dP λn↦by simpa using ŷ n
 have Κ:0≤3*-((ć â) (1+δ)/â (1+δ)).re+4*-((ć â) (1+δ+Á*t)/â (1+δ+Á*t)).re+-((ć â) (1+δ+2*Á*t)/â (1+δ+2*Á*t)).re:=by
  have ſ:=c4 re Ÿ;simp only[ag,dU,re_ofNat,im_ofNat,ă,jQ,fr,bR]at ſ;rw[ſ,re_tsum Ŵ];refine dx λn↦?_;rcases j9 n 0 with rfl|ż;·simp
  ·repeat rw[ý (pl.mpr ż)]
   rw[←natCast_log];have Ż:(((Ş n:ℂ)*cexp (↑(Ö n)*(-1-↑δ))*(3+4*cexp (↑(Ö n)*(-Á*↑t))+cexp (↑(Ö n)*(-2*Á*↑t)))).re)=2*Ş n*Ħ (Ö n*(-1-δ))*(1+Real.cos (Ö n*t))^2:=by simp only[ag,dU,bf,ce,exp_re,exp_im,t_,P',bR,neg_im,cD,je,re_ofNat,im_ofNat,iA,iB,aP,ă,jP,dE,wx,jQ,ax,h7,PT,Real.cos_zero,Real.sin_zero,Is,Real.cos_neg,Real.sin_neg,sg,jk,qc,Bb];rw[show Ö n*(2*t)=2*(Ö n*t)by ring,Real.cos_two_mul];ring
   rw[Ż];exact a8 (a8 (a8 (by grind) eB) (kf _)) (bo _)
 have Ν:=Ų δ Ź;have Ζ:=Ŷ δ Ź t Α (vE Α) ρ ų Β;have Μ:=ŵ δ Ź t Α (vE (by rw[gO,abs_ofNat];grind));rw[←Ž]at Ζ;have ž:0<1+δ-σ:=by
  have:σ≤1:=by by_contra! h;exact bK (Ž▸h) ų
  grind[Ź.1]
 have Ρ:4/(1+δ-σ)≤3/δ+D*Ö |t|:=by
  have:3*A≤5*A*Ö |t|:=by nlinarith
  have:D*Ö |t|=5*A*Ö |t|+4*B*Ö |t|+C*Ö |t|:=by simp[D];ring
  linarith[show 3*(1/δ)=3/δ by ring,show 4*(1/(1+δ-σ))=4/(1+δ-σ)by ring]
 rw[ka ž,show 3/δ=6*D*Ö |t|by simp only[δ];field_simp;ring]at Ρ;have Ο:7*D*Ö |t| *δ=7/2:=by simp only[δ];field_simp
 rw[le_sub_comm,ka (by grind),inv_le_iff_one_le_mul₀ (by grind)];nlinarith[show 7*D*Ö |t| *(1+δ-σ)=7*D*Ö |t| *(1-σ)+7*D*Ö |t| *δ by ring]
def lz:ℝ:=vD.choose
lemma g9:lz∈bO (0:ℝ) (1/14:ℝ):=vD.choose_spec.1
lemma vC:∀(ρ:ℂ),(â) ρ=0→∀(σ:ℝ),σ=ρ.re→∀(t:ℝ),t=ρ.im→|t|≥2→σ≤1-lz/log |t|:=vD.choose_spec.2
def bY(t:ℝ):ℝ:=lz/log |t|
lemma E1:∀(t:ℝ),|t|≥2→bY t<(1:ℝ)/9:=by intro t ű;rw[bY,div_lt_div_iff₀ (ar (by grind)) (ofNat_pos'),dE];exact nB (by grind[g9.2,da]) (bp ue ű)
lemma E0:∃(C:ℝ),C>0∧∀(t:ℝ),|t|≥2→∀(z:ℂ),(ų:t=z.im)→(Ų:z.re∈Ó (1-bY t/3) (3/2))→∀(ű:(ga t).Finite),‖(ć (â)) (z)/(â) (z)-∑ρ∈ű.toFinset,Ń (â) ρ/(z-ρ)‖≤C*Ö |t|:=by
 obtain⟨C,Ÿ,ŷ⟩:=yZ;refine⟨C,Ÿ,λt ŵ z ų Ų Ź↦ŷ t ŵ z ų.symm ⟨by grind[Ų.1,E1 t ŵ],by grind[Ų.2]⟩ (λŴ↦?_) Ź⟩;have Ŷ:1-lz/Ö |t|<1-bY t/3:=by simp only[bY,sub_lt_sub_iff_left];exact div_lt_self (iK g9.1 (ar (by grind))) one_lt_ofNat
 grind[Ų.1,vC z Ŵ z.re rfl t ų ŵ]
lemma EZ(t:ℝ)(Ÿ:|t|≥3)(z:ℂ)(Ŷ:z.re∈Ó (1-bY t/3) (3/2))(ρ:ℂ)(ŷ:ρ∈ga t):‖z-ρ‖≥bY t/6:=by
 simp[ga]at ŷ;have:=Bo t ρ.im;rw[Ϙ]at this;have Ŵ:=by have h:=dD (ρ-(3/2+Á*t));simp at h;exact h.trans ŷ.2
 have ű:Ö |ρ.im|≤2*Ö |t|:=by
  have Ų:Ö (2*|t|)≤2*Ö |t|:=by rw[←ug (by grind)];have:=cr Ÿ (lY t);rw[←sq,←kd]at this;exact bp (by grind) (by grind)
  refine eg (bp (by grind) ?_) Ų;grind[Bo ρ.im t]
 have ų:bY t≤2*(bY ρ.im):=by simp only[bY,IX,f9];rw[ģ (ar (by grind)) (ar (by grind)),df];nlinarith[g9.1,g9.2]
 have ŵ:=vC ρ ŷ.1 ρ.re rfl ρ.im rfl (by grind);rw[←bY]at ŵ;calc bY t/6≤(1-bY t/3)-(1-bY ρ.im):=by linarith
 _≤z.re-ρ.re:=by linarith[Ŷ.1,ŵ]
 _=(z-ρ).re:=by rw[t_]
 _≤‖z-ρ‖:=os _
lemma vB:∃(F:ℝ)(_:F=lz/3)(C:ℝ)(_:0<C),∀(t:ℝ),3≤|t|→∀(σ:ℝ),σ∈Ó (1-F/Ö |t|) (3/2)→‖(ć (â)) (σ+t*Á)/(â) (σ+t*Á)‖≤C*(Ö |t|)^2:=by
 obtain⟨C,Ź,Ÿ⟩:=E0;let d:ℝ:=5*(‖â (3/2)‖/‖â 3‖);have Ε:(1:ℝ)<‖â (3/2)‖/‖â 3‖:=by rw[Il (ei.mpr (bK (by norm_num)))];simpa using y5 (a:=3) (b:=3/2) (by norm_num) (by norm_num)
 have ŷ:1<d:=by simp[d];grind
 let D:ℝ:=(1+Ö d/Ö 3)/Ö (10/9);have Μ:0<D:=iK (add_pos pj (iK (ar ŷ) (ar (by norm_num)))) (ar (by norm_num));refine⟨lz/3,rfl,6*D/lz+C,by have:=g9.1;positivity,λt ź σ Β↦?_⟩;obtain⟨Α,Κ,ų,ſ⟩:=y1 (by linarith:|t|≥2);let g:ℂ→ℂ:=λz↦â (z+3/2+Á*t)/â (3/2+Á*t);have Ŷ:â (3/2+Á*t)≠0:=bK (by norm_num);have ű:=vE (by linarith:|t|≥2);have ž:=y6 (by grind:(0:ℝ)<3/4) (by grind) (by grind:(3/4:ℝ)<5/6) (by grind) Α Κ ų (B:=d*|t|) λw Ζ↦(ſ w (Ζ.trans (by grind))).trans (by rw[show d*|t|=(5*|t|)*(‖â (3/2)‖/‖â 3‖)by simp[d];ring];exact cr (by grind) (by grind));have Ŵ:∑ρ∈ű.toFinset,(Ġ â ρ:ℝ)≤Ö |t| *D:=by
  rw[qh (t:=(eY (by grind:(3/4:ℝ)<1) ų).toFinset) (g:=λρ↦(Ġ g ρ:ℝ)) (λρ↦ρ-(3/2+Á*t)) (λρ↦ρ+(3/2+Á*t)) (λρ Ų↦by simp only[mb,Ϡ,ga,l0]at Ų⊢;exact⟨Ų.2,by simp[g7,Ų.1]⟩) (λρ Ų↦by simp only[mb,Ϡ,ga,l0]at Ų⊢;exact⟨by simpa[g7,Ŷ]using Ų.2,by simpa using Ų.1⟩) (λ_ _↦by ring) (λ_ _↦by ring) λρ Ų↦by
   have Ž:kV ℂ (λw↦â (w+3/2+Á*t)) (ρ-(3/2+Á*t)):=by
    simp[g7];refine ph (rb λh↦?_) (jl.add eA);have Ι:ρ=1:=by linear_combination h
    have Η:=(ű.mem_toFinset.mp Ų).2;rw[Ι]at Η;have:=dD (1-(3/2+Á*t));simp at this;grind
   rw[Nat.cast_inj,y4 Ŷ Ž,show(λw↦â (w+3/2+Á*t))=(λw↦â (w+(3/2+Á*t)))by ext w;ring,y2];congr 1;ring];rw[←qz];refine ž.trans ?_;dsimp only[Ö];rw[show(5/6:ℝ)/(3/4)=10/9 by grind,ap (by grind) (by grind),gs];have Ż:Ö d≤Ö d/Ö 3*Ö |t|:=by rw[lk,ń (ar (by grind))];exact Ϥ (bp (by grind) ź) (c5 ŷ.le)
  calc(Ö d+Ö |t|)/Ö (10/9)≤(Ö d/Ö 3*Ö |t|+Ö |t|)/Ö (10/9):=ñ (by grind) (ar (by grind)).le
  _=Ö |t| *D:=by simp[D];ring
 let z:ℂ:=σ+t*Á;have ŵ:z.re∈Ó (1-bY t/3) (3/2):=by simpa[z,bY,div_right_comm]using Β
 have ż:1≤Ö |t|:=(tq ź).le;calc‖ć â z/â z‖≤‖ć â z/â z-∑ρ∈ű.toFinset,↑(Ġ â ρ)/(z-ρ)‖+‖∑ρ∈ű.toFinset,↑(Ġ â ρ)/(z-ρ)‖:=pR _ _
 _≤C*Ö |t|+∑ρ∈ű.toFinset,(Ġ â ρ:ℝ)/‖z-ρ‖:=add_le_add (Ÿ t (by grind) z (by simp[z]) ŵ ű) ((ŧ _ _).trans (by simp))
 _≤C*Ö |t|+(6/bY t)*∑ρ∈ű.toFinset,(Ġ â ρ:ℝ):=by rw[qw,l8];exact Ò λρ Ų↦by rw[f9,IX,←div_div_eq_mul_div];exact iI (ke _) (by simp only[bY];exact _root_.div_pos (_root_.div_pos g9.1 (ar (by grind:(1:ℝ)< |t|))) (by grind)) (EZ t ź z ŵ ρ (ű.mem_toFinset.mp Ų))
 _≤C*Ö |t|+6*D/lz*Ö |t|^2:=by have:=Ϥ Ŵ (show 0≤6/bY t by simp only[bY];exact dB (by grind) (dB g9.1.le (c5 (by grind:(1:ℝ)≤|t|))));rw[show 6/bY t*(Ö |t| *D)=6*D/lz*Ö |t|^2 by simp only[bY];field_simp[g9.1.ne']]at this;grind
 _≤(6*D/lz+C)*Ö |t|^2:=by nlinarith[Ϥ (show Ö |t|≤Ö |t|^2 by nlinarith) Ź.le]
def cb:ℝ:=vB.choose
lemma yX:cb=lz/3:=vB.choose_spec.1
lemma nC:cb∈bO (0:ℝ) (1/42:ℝ):=by simp[yX,g9.1,div_pos_iff_of_pos_left];grind[g9.2]
lemma EY:∃(C:ℝ)(_:0<C),∀(t:ℝ),3≤|t|→∀(σ:ℝ),σ∈Ó (1-cb/Ö |t|) (3/2)→‖(ć (â)) (σ+t*Á)/(â) (σ+t*Á)‖≤C*(Ö |t|)^2:=vB.choose_spec.2
lemma EX:∃C,∀(s:ℂ),3/2≤ s.re→‖ć â s/â s‖≤C:=by
 obtain⟨C,_,h⟩:=vH;refine⟨2+C,λs Ų↦?_⟩;have ű:=h s.re s.im (by grind);rw[re_add_im,fr,fs]at ű;have ų:(s.re-1)⁻¹≤2:=by rw[li (by grind) two_pos];grind
 grind
lemma EW:∃(C:ℝ)(_:0<C),∀(σ t:ℝ),3< |t|→σ∈Ici (1-cb/Ö |t|)→‖(ć (â)) (σ+t*Á)/(â) (σ+t*Á)‖≤C*Ö |t|^(2:ℝ):=by
 obtain⟨Ŷ,Ų⟩:=EY;obtain⟨ŵ,ű⟩:=EX;have ų:=(me _).trans (ű 2 (by norm_num));use max Ŷ ŵ,I0 Ų.1;intro σ t Ÿ ŷ;by_cases Ŵ:σ≤3/2
 ·apply(Ų.2 t (by grind) σ ⟨ŷ,Ŵ⟩).trans;gcongr;·exact ny _ _
  ·simp
 ·refine(ű _ ?_).trans ?_;·norm_num;linarith
  ·nth_rewrite 1[←jP ŵ,←jP 1,←sq];refine dg (pk _ _) ?_ (bo _) ?_;·rw[vb,rpow_ofNat,one_le_sq_iff_one_le_abs,aq (ar (by grind)),vh (by grind)];grind[au]
   ·grind[pk Ŷ ŵ]
end
section
open Complex Real Filter Topology Set Function MeasureTheory Nat ArithmeticFunction
open ArithmeticFunction(vonMangoldt)
open scoped Chebyshev
lemma EV{x u v:ℝ}(ű:0≤x)(ų:0≤u)(Ų:0≤v)(ŵ:x≤u^2)(Ŵ:x≤v^2):x≤u*v:=le_of_sq_le_sq (by have:=dg ŵ Ŵ ű (bo u);grind) (a8 ų Ų)
lemma tl{a:ℝ}(ha:0<a):ö (λt↦(a^2+t^2)⁻¹):=by
 have ű:(λt↦(a^2+t^2)⁻¹)=λt↦a^(-2:ℤ)*(1+(t/a)^2)⁻¹:=by ext t;rw[PR,PQ,fl];field_simp
 rw[ű];exact(Ľ.comp_div ha.ne').const_mul _
lemma EU{a:ℝ}(ha:0<a):∫t:ℝ,(a^2+t^2)⁻¹=π/a:=by
 have ű:(λt↦(a^2+t^2)⁻¹)=λt↦a^(-2:ℤ)*(1+(t/a)^2)⁻¹:=by ext t;rw[PR,PQ,fl];field_simp
 rw[ű,Ù,Measure.integral_comp_div (λu↦(1+u^2)⁻¹) a,u2,ğ,aq ha,PR,PQ];field_simp
lemma q9{σ a t:ℝ}(ha:0≤a)(Ų:a≤|σ|)(ű:a≤|σ+1|):a^2+t^2≤‖(σ:ℂ)+t*Á‖*‖(σ:ℂ)+t*Á+1‖:=by
 have Ŵ:a^2+t^2≤‖(σ:ℂ)+t*Á‖^2:=by rw[←ĺ,Mu];have:=oo ha Ų 2;rw[Ii]at this;grind
 have ų:a^2+t^2≤‖(σ:ℂ)+t*Á+1‖^2:=by rw[show(σ:ℂ)+t*Á+1=((σ+1:ℝ):ℂ)+t*Á by push_cast;ring,←ĺ,Mu];have:=oo ha ű 2;rw[Ii]at this;linarith
 exact EV (by positivity) (me _) (me _) Ŵ ų
lemma vA{y σ:ℝ}(ű:0<y)(ų:σ≠0)(Ų:σ≠-1):ö (λt:ℝ↦(y:ℂ)^(σ+t*Á)/((σ+t*Á)*(σ+t*Á+1))):=by
 let a:=min |σ| |σ+1|;have ha:0<a:=lt_min (Uf.mpr ų) (Uf.mpr λh↦Ų (by grind));refine((tl ha).const_mul (y^σ)).mono' ?_ (.of_forall λt↦?_);·refine(qm (ow (by fun_prop) (ū (by exact_mod_cast ű.ne'))) (by fun_prop) λt↦iL (λh↦ų (by simpa using c4 oF h)) (λh↦Ų (by have:=c4 oF h;simp at this;grind))).aestronglyMeasurable
 ·rw[f_,eh,gQ ű,show((σ:ℂ)+t*Á).re=σ by simp,b9];exact Ϥ (iF (by positivity) (q9 ha.le (a7 _ _) (Ũ _ _))) (bq ű.le _)
lemma yW{y σ a:ℝ}(ŵ:0<y)(ha:0<a)(Ŵ:a≤|σ|)(ű:a≤|σ+1|)(ų:y^σ≤1):‖(1/(2*π*Á))*(Á*∫t:ℝ,(y:ℂ)^(σ+t*Á)/((σ+t*Á)*(σ+t*Á+1)))‖≤1/(2*a):=by
 rw[eh,eh,jj,dE,bI,jz,eh,eh,ji,bJ,dC,l7 pi_nonneg,jj,jP];have Ų:‖∫t:ℝ,(y:ℂ)^(σ+t*Á)/((σ+t*Á)*(σ+t*Á+1))‖≤π/a:=by refine(ı _).trans ?_;rw[←EU ha];refine yy (vA ŵ (Uf.mp (nB ha Ŵ)) (λh↦by rw[h]at ű;norm_num at ű;linarith)).norm (tl ha) λt↦?_;rw[f_,eh,gQ ŵ,show((σ:ℂ)+t*Á).re=σ by simp];exact(mH iG ų (by positivity) (q9 ha.le Ŵ ű)).trans_eq (bI _)
 calc(2*π)⁻¹*_≤(2*π)⁻¹*(π/a):=Ϥ Ų (by positivity)
 _=1/(2*a):=by field_simp
lemma tk{a b T:ℝ}{s:ℂ}(ű:a≤b)(Ŷ:0≤T):s∈ĵ (a-T*Á) (b+T*Á)↔s.re∈Ó a b∧s.im∈Ó (-T) T:=by
 have ŵ:((a:ℂ)-T*Á).re=a:=by simp
 have Ŵ:((b:ℂ)+T*Á).re=b:=by simp
 have ų:((a:ℂ)-T*Á).im=-T:=by simp
 have Ų:((b:ℂ)+T*Á).im=T:=by simp
 rw[ĵ,iN,ŵ,Ŵ,ų,Ų,ņ ű,ņ (by grind:-T≤T)]
lemma vz{a b T:ℝ}{p:ℂ}(ű:a≤b)(Ŷ:0≤T):ĵ (a-T*Á) (b+T*Á)∈𝓝 p↔p.re∈bO a b∧p.im∈bO (-T) T:=by
 have ŵ:((a:ℂ)-T*Á).re=a:=by simp
 have Ŵ:((b:ℂ)+T*Á).re=b:=by simp
 have ų:((a:ℂ)-T*Á).im=-T:=by simp
 have Ų:((b:ℂ)+T*Á).im=T:=by simp
 rw[vN,iN,ŵ,Ŵ,ų,Ų,wA ű,wA (by grind:-T≤T)]
lemma vy{y a b:ℝ}(ŵ:0<y)(ż:a<b)(ž:a≠0)(Ž:a≠-1)(Ż:b≠0)(ź:b≠-1)(A:ℂ)(Ŷ:∀T:ℝ,1≤T→cT (λs↦(y:ℂ)^s/(s*(s+1))) (a-T*Á) (b+T*Á)=A):(1/(2*π*Á))*(Á*∫t:ℝ,(y:ℂ)^(b+t*Á)/((b+t*Á)*(b+t*Á+1)))-(1/(2*π*Á))*(Á*∫t:ℝ,(y:ℂ)^(a+t*Á)/((a+t*Á)*(a+t*Á+1)))=A:=by
 let g:ℂ→ℂ:=λs↦(y:ℂ)^s/(s*(s+1));have Ε:∀ű:ℝ,|ű|=1→ gB (λT↦nG g a b (ű*T)) ó (𝓝 0):=λű ų↦by
  refine r0 (a:=λT:ℝ↦max (y^a) (y^b)/T^2*|b-a|) ?_ ?_
  ·filter_upwards[fL (1:ℝ)]with T hT;refine oC λσ IB↦?_;rw[wB ż.le]at IB;rw[show‖g (σ+↑(ű*T)*Á)‖=y^σ/(‖(σ:ℂ)+↑(ű*T)*Á‖*‖(σ:ℂ)+↑(ű*T)*Á+1‖)by simp[g,gQ ŵ]];have Ų:y^σ≤ max (y^a) (y^b):=by
    rcases Dl 1 y with Β|Β;·exact(oA Β IB.2).trans (pk _ _)
    ·exact(rpow_le_rpow_of_exponent_ge ŵ Β IB.1.le).trans (ny _ _)
   have Η:T≤‖(σ:ℂ)+↑(ű*T)*Á‖:=by simpa[gO,ų,aq (by grind:0<T)]using dD ((σ:ℂ)+↑(ű*T)*Á)
   have Ζ:T≤‖(σ:ℂ)+↑(ű*T)*Á+1‖:=by simpa[gO,ų,aq (by linarith:0<T)]using dD ((σ:ℂ)+↑(ű*T)*Á+1)
   exact mH (eg (bq ŵ.le _) Ų) Ų (by positivity) (by nlinarith)
  ·simpa[b9]using((h9.comp (Jf (by norm_num:2≠0))).const_mul (max (y^a) (y^b))).mul_const |b-a|
 have ſ:=(sm (vA ŵ Ż ź) yU Iy).const_mul Á;have Α:=(sm (vA ŵ ž Ž) yU Iy).const_mul Á;have Ŵ:gB (λT:ℝ↦cT g (a-T*Á) (b+T*Á)) ó (𝓝 ((1/(2*π*Á))*(((0-0)+Á*∫t:ℝ,g (b+t*Á))-Á*∫t:ℝ,g (a+t*Á)))):=by
  refine(((((Ε (-1) (by grind)).sub (Ε 1 (by grind))).add ſ).sub Α).const_mul (1/(2*π*Á))).congr λT↦?_;have O5:((a:ℂ)-T*Á).re=a:=by simp
  have O3:((b:ℂ)+T*Á).re=b:=by simp
  have Ÿ:((a:ℂ)-T*Á).im=-T:=by simp
  have ŷ:((b:ℂ)+T*Á).im=T:=by simp
  simp[g,cT,Ë,nF,O5,O3,Ÿ,ŷ,ŀ]
 have Ź:=ov Ŵ (gN.congr' (by filter_upwards[fL (1:ℝ)]with T hT using(Ŷ T hT).symm));linear_combination Ź
lemma ET{c y:ℝ}(Ŷ:0<c)(ų:0<y):(1/(2*π*Á))*(Á*∫t:ℝ,(y:ℂ)^(c+t*Á)/((c+t*Á)*(c+t*Á+1)))=((max (1-1/y) 0:ℝ):ℂ):=by
 let g:ℂ→ℂ:=λs↦(y:ℂ)^s/(s*(s+1));let L:ℂ:=(1/(2*π*Á))*(Á*∫t:ℝ,g (c+t*Á));have ű:∀s:ℂ,s≠0→s≠-1→eR ℂ g s:=λs Ÿ h1=>(kq aX (ū (by exact_mod_cast ų.ne'))).div (aX.mul (aX.add (c7 1))) (iL Ÿ λh↦h1 (lj h));rcases PX y 1 with si|si
 ·rw[T9 (by rw[sub_nonpos,jc ų];exact si),ϕ];have ru:∀R:ℝ,c<R→L=(1/(2*π*Á))*(Á*∫t:ℝ,g (R+t*Á)):=λR hR↦by
   have Ÿ:=vy ų hR Ŷ.ne' (by grind) (by grind) (by grind) 0 λT _↦by
    rw[cT,ğ,Í.cs (U:={s:ℂ|0<s.re})];·ring
    ·exactλs hs↦(ű s (c6 hs) λh↦by rw[h]at hs;simp at hs;grind).differentiableWithinAt
    ·intro s hs;simp[ĵ,mP,t_,ag,bf,dU,iA,iB,ce,aP,ϳ,wx,pM,ax,ņ hR.le,Ŏ]at hs;exact nB Ŷ hs.1.1
   linear_combination-Ÿ
  have Ų:gB (λR:ℝ↦(1/(2*π*Á))*(Á*∫t:ℝ,g (R+t*Á))) ó (𝓝 0):=r0 (a:=λR:ℝ↦1/(2*R)) (by filter_upwards[kg (max c 1)]with R hR;have Ż:=dk (pk _ _) hR;exact yW ų (by grind) (by rw[aq (by grind)]) (by rw[aq (by grind)];grind) (rpow_le_one ų.le si (by grind))) (by simpa using(h9.const_mul (1/2:ℝ)).congr λR↦by field_simp);exact ov (gN.congr' (by filter_upwards[kg c]with R hR using ru R hR)) Ų
 ·rw[Ve (by rw[an,ϗ ų];exact si.le)];have J5:∀T:ℝ,1≤T→cT g ((-1/2:ℝ)-T*Á) (c+T*Á)=1:=λT ź↦by
   have hp:ĵ ((-1/2:ℝ)-T*Á) (c+T*Á)∈𝓝 (0:ℂ):=by rw[vz (by grind) (by grind)];exact⟨⟨by simp;grind,by simp[Ŷ]⟩,⟨by simp;grind,by simp;grind⟩⟩
   have An:Í g (ĵ ((-1/2:ℝ)-T*Á) (c+T*Á)\{0}):=λs hs=>(ű s hs.2 λh↦by have h1:=((tk (by grind) (by grind)).mp hs.1).1;rw[h]at h1;simp at h1;grind).differentiableWithinAt;have zQ:(g-λs↦(1:ℂ)*(s-0)⁻¹)=O[𝓝[≠](0:ℂ)](1:ℂ→ℂ):=by have ŷ:eR ℂ (λs↦(y:ℂ)^s/(s+1)) 0:=(kq aX (ū (by exact_mod_cast ų.ne'))).div (aX.add (c7 1)) (by grind);refine((j0.mp ŷ.hasDerivAt).norm.isBoundedUnder_le.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl;have Oj:∀ᶠs in 𝓝[≠](0:ℂ),s+1≠0:=kl ((j1.add j_).eventually_ne (by norm_num));filter_upwards[kp,Oj]with s DL oa;simp only[g,u1,iH,jQ,h7,cpow_zero,Bj,dE];field_simp[DL,oa]
   simpa using vK (by simp;grind) (by simp;grind) hp An zQ
  have tC:=vy ų (by grind:(-1/2:ℝ)<c) (by grind) (by grind) Ŷ.ne' (by grind) 1 J5;have J4:∀R:ℝ,2<R→∀T:ℝ,1≤T→cT g ((-R:ℝ)-T*Á) ((-1/2:ℝ)+T*Á)=-(1/(y:ℂ)):=λR hR T ź↦by
   have hp:ĵ ((-R:ℝ)-T*Á) ((-1/2:ℝ)+T*Á)∈𝓝 (-1:ℂ):=by rw[vz (by grind) (by grind)];exact⟨⟨by simp;grind,by simp;grind⟩,⟨by simp;grind,by simp;grind⟩⟩
   have An:Í g (ĵ ((-R:ℝ)-T*Á) ((-1/2:ℝ)+T*Á)\{-1}):=λs hs=>(ű s (λh↦by have h1:=((tk (by grind) (by grind)).mp hs.1).1;rw[h]at h1;simp at h1;grind) hs.2).differentiableWithinAt;have zQ:(g-λs↦(-(1/(y:ℂ)))*(s-(-1:ℂ))⁻¹)=O[𝓝[≠](-1:ℂ)](1:ℂ→ℂ):=by have ŷ:eR ℂ (λs↦(y:ℂ)^s/s) (-1):=(kq aX (ū (by exact_mod_cast ų.ne'))).div aX (by grind);refine((j0.mp ŷ.hasDerivAt).norm.isBoundedUnder_le.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl;have ŵ:∀ᶠs in 𝓝[≠](-1:ℂ),s≠0:=kl (j1.eventually_ne (by grind));filter_upwards[kp,ŵ]with s hs DL;have oa:=λh↦hs (lj h);simp only[g,u1,iH,pN,cpow_neg_one];field_simp[DL,oa]
   simpa using vK (by simp;grind) (by simp;grind) hp An zQ
  have Ŵ:∀R:ℝ,2<R→L-((1-1/y:ℝ):ℂ)=(1/(2*π*Á))*(Á*∫t:ℝ,g ((-R:ℝ)+t*Á)):=λR hR↦by have h1:=vy ų (by grind:(-R:ℝ)< -1/2) (by grind) (by grind) (by grind) (by grind) (-(1/(y:ℂ))) (J4 R hR);simp only[L,g]at tC h1⊢;push_cast at tC h1⊢;linear_combination tC+h1
  have Ų:gB (λR↦(1/(2*π*Á))*(Á*∫t:ℝ,g ((-R:ℝ)+t*Á))) ó (𝓝 0):=r0 (a:=λR↦1/(2*(R-1))) (by filter_upwards[kg (2:ℝ)]with R hR;refine yW ų (by grind) (by rw[Ip (by grind:(-R:ℝ)<0)];grind) (by rw[Ip (by grind:(-R:ℝ)+1<0)];grind) ?_;rw[l5 ų.le];exact dl (eu si.le (by grind))) (by have Ź:=(h9.comp (nx _ (-1) Iy)).const_mul (1/2:ℝ);rw[aP]at Ź;exact Ź.congr λR↦by simp[pO,f9]);exact nA.mp (ov (gN.congr' (by filter_upwards[kg (2:ℝ)]with R hR using Ŵ R hR)) Ų)
def eW(x:ℝ):ℝ:=∑n∈dX (⌊x⌋₊+1),Ş n*(x-n)
lemma ES{x:ℝ}(ſ:3<x):let c:ℝ:=1+(Ö x)⁻¹;(eW x:ℂ)=(1/(2*π*Á))*(Á*∫t:ℝ,-(ć â (c+t*Á)/â (c+t*Á))*(x:ℂ)^(c+t*Á+1)/((c+t*Á)*(c+t*Á+1))):=by
 intro c;have Ž:1<Ö x:=tq ſ.le;have Ÿ:1<c:=by simp[c,Dj,qd];grind
 have ű:0<c:=by grind
 have ų:∀t:ℝ,-(ć â (c+t*Á)/â (c+t*Á))*(x:ℂ)^(c+t*Á+1)/((c+t*Á)*(c+t*Á+1))=∑' n:ℕ,(Ş n:ℂ)/(n:ℂ)^(c+t*Á)*((x:ℂ)^(c+t*Á+1)/((c+t*Á)*(c+t*Á+1))):=λt↦by rw[←fr,tp (c+t*Á) (by simp[Ÿ]),mE,←tsum_mul_right]
 simp_rw[ų];rw[yx]
 ·have Ŵ:∀n:ℕ,(1/(2*π*Á))*(Á*∫t:ℝ,(Ş n:ℂ)/(n:ℂ)^(c+t*Á)*((x:ℂ)^(c+t*Á+1)/((c+t*Á)*(c+t*Á+1))))=((Ş n*max (x-n) 0:ℝ):ℂ):=λn↦by
   rcases j9 n 0 with rfl|Ų;·simp
   have Ż:(0:ℝ)<n:=cast_pos.mpr (pos_of_ne_zero Ų);have Ŷ:∀t:ℝ,(Ş n:ℂ)/(n:ℂ)^(c+t*Á)*((x:ℂ)^(c+t*Á+1)/((c+t*Á)*(c+t*Á+1)))=((Ş n:ℂ)*x)*(((x/n:ℝ):ℂ)^(c+t*Á)/((c+t*Á)*(c+t*Á+1))):=λt↦by
    have ž:((x/n:ℝ):ℂ)^(c+t*Á)*(n:ℂ)^(c+t*Á)=(x:ℂ)^(c+t*Á):=by have:=cE (a:=x/n) (b:=n) (r:=c+t*Á) (by positivity) (by positivity);push_cast at this⊢;rw[←this,l9 _ (pl.mpr Ų)]
    have ŷ:(x:ℂ)^(c+t*Á+1)=(x:ℂ)^(c+t*Á)*x:=by rw[d6 _ _ (by exact_mod_cast(by grind:x≠0)),cpow_one]
    have Β:(n:ℂ)^(c+t*Á)≠0:=by rw[lS,q3];exactλh↦(pl.mpr Ų) h.1
    rw[ŷ,←ž];field_simp
   simp_rw[Ŷ,Ù];have ź:=ET ű (iK (by grind:0<x) Ż);rw[show(1/(2*π*Á))*(Á*((Ş n:ℂ)*x*∫t:ℝ,_))=(Ş n:ℂ)*x*((1/(2*π*Á))*(Á*∫t:ℝ,_))by ring,ź];push_cast;rw[df,←Ϭ,mul_max_of_nonneg _ _ (by grind:0≤x),aP,show x*(1-1/(x/n))=x-n by field_simp]
  rw[←Ś,←Ś];simp_rw[Ŵ];rw[U9 (s:=dX (⌊x⌋₊+1))];·rw[eW,n9];exact l_ rfl λn ż↦by rw[Ve (an.mpr ((ϟ.mpr (m0.mp (ċ.mp ż))).trans (Ċ (by grind))))]
  ·intro n ż;have Ε:x<n:=(bj x).trans_le (by exact_mod_cast A'.mp (ċ.not.mp ż));rw[T9 (by grind),aP,ϕ]
 ·intro n;rcases j9 n 0 with rfl|Ų;·simpa using e8
  refine((bH.div (ow (by fun_prop) (ū (pl.mpr Ų))) λt↦by rw[lS,q3];exactλh↦pl.mpr Ų h.1).mul ((ow (by fun_prop) (ū (by exact_mod_cast(by grind:x≠0)))).div (by fun_prop) λt↦iL (c6 (by simp;grind)) (c6 (by simp;grind)))).aestronglyMeasurable
 ·rw[←sG];have Ź:∀n:ℕ,∀t:ℝ,‖(Ş n:ℂ)/(n:ℂ)^(c+t*Á)*((x:ℂ)^(c+t*Á+1)/((c+t*Á)*(c+t*Á+1)))‖ₑ≤th (Ş n/(n:ℝ)^c)*th (x^(c+1)*(c^2+t^2)⁻¹):=λn t↦by
   rw[←ENNReal.ofReal_mul (dB eB (bq (ke _) _)),←ofReal_norm];refine eP ?_;rcases j9 n 0 with rfl|Ų;·simp
   rw[eh,f_,f_,eh,bJ,l' eB,oB _ (by simp;grind),gQ (by grind:0<x),show((c:ℂ)+t*Á).re=c by simp,show((c:ℂ)+t*Á+1).re=c+1 by simp,b9 (x^(c+1))];have Α:=q9 ű.le (by rw[aq ű]) (by rw[aq (by linarith)];linarith) (t:=t);exact Ϥ (Ϥ (iF (by positivity) Α) (bq (by linarith) _)) (dB eB (bq (ke _) _))
  refine dk (mM λn↦lintegral_mono (Ź n)) ?_;have ŵ:ao (λt↦th (x^(c+1)*(c^2+t^2)⁻¹)):=jD.comp ((bH.mul ((bH.add (continuous_pow 2)).inv₀ λt↦(add_pos_of_pos_of_nonneg (d_ ű) (bo t)).ne')).measurable);simp_rw[lintegral_const_mul _ ŵ,ENNReal.tsum_mul_right];refine ENNReal.mul_lt_top ?_ ?_
  ·rw[sG,←g3 (λn↦dB eB (bq (ke _) _))];·exact lP
   ·refine((mc (s:=c) (by simp[Ÿ])).norm).congr λn↦?_;rcases j9 n 0 with rfl|Ų;·simp[Ew ű.ne']
    ·rw[LSeries.term_of_ne_zero Ų,f_,bJ,l' eB,oB n (by simp[ű.ne']),bf]
  ·rw[←ś ((tl ű).const_mul _) (.of_forall λt↦by positivity)];exact f8
lemma tj(σ t:ℝ):|t|^2≤‖(σ:ℂ)+t*Á‖*‖(σ:ℂ)+t*Á+1‖:=by
 have Ų:|t|≤‖(σ:ℂ)+t*Á‖:=by simpa using dD ((σ:ℂ)+t*Á)
 have ű:|t|≤‖(σ:ℂ)+t*Á+1‖:=by simpa using dD ((σ:ℂ)+t*Á+1)
 rw[sq];exact dg Ų ű (lY t) (me _)
set_option maxHeartbeats 600000 in lemma ER:∃eJ>0,∃C>0,∀ᶠx:ℝ in ó,|eW x-x^2/2|≤C*x^2*Ħ (-eJ*(Ö x)^((1:ℝ)/2)):=by
 obtain⟨ό,xG,Cn⟩:=Fh 3;let as:=max ό (1/2);have iV:0<as:=nB (by norm_num) (pk _ _);have mT:as<1:=max_lt xG (by norm_num);have mV:∀s:ℂ,as≤ s.re→|s.im|≤3→â s≠0:=λs Ŵ Ŷ↦by have:=Cn s.im Ŷ s.re ((ny _ _).trans Ŵ);rwa[re_add_im]at this
 obtain⟨nX,Nv,uz⟩:=EW;obtain⟨No,RV,Χ⟩:=vH;let K:=2*(No+1);have AE:IsCompact ((Ó as 1×ℂ{-3,3})∪({as}×ℂ Ó (-3) 3)):=(qZ.reProdIm (qt.union qt)).union (qt.reProdIm qZ);have wf:Í (λs↦-(ć â s/â s)) ((Ó as 1×ℂ{-3,3})∪({as}×ℂ Ó (-3) 3)):=by
  refine(vI ?_ ?_).neg
  ·rintro(⟨_,Ŷ⟩|⟨Ŵ,_⟩);·rcases Ŷ with h|h<;>norm_num at h
   ·change(1:ℂ).re=as at Ŵ;simp at Ŵ;linarith
  ·rintro s (⟨Ŵ,Ŷ⟩|⟨Ŵ,Ŷ⟩);·refine mV s Ŵ.1 ?_;rcases Ŷ with h|h<;>change s.im=_ at h<;>rw[h]<;>norm_num
   ·change s.re=as at Ŵ;exact mV s Ŵ.ge (de.mpr Ŷ)
 obtain⟨EM,ο⟩:=AE.exists_bound_of_continuousOn wf.continuousOn;let B:=max EM 0+1;have Jj:0<B:=by positivity
 let eJ:=Ϝ cb/2;have s4:0<eJ:=by have:=nC.1;positivity
 let A_:=2*K*Ħ 1+4*nX*Ħ 1+64*nX+2*B+6*B/as^2;refine⟨eJ,s4,A_,by positivity,?_⟩;let Tx:ℝ→ℝ:=λx↦Ħ (Ϝ (cb*Ö x));have tU:gB Tx ó ó:=tendsto_exp_atTop.comp (u5.comp (aT.const_mul_atTop nC.1));have xF:∀ᶠx:ℝ in ó,as<1-cb/Ö (Tx x):=by have ht:gB (λx↦1-cb/Ö (Tx x)) ó (𝓝 (1-cb*0)):=aJ.sub (xw cb (h9.comp (aT.comp tU)));rw[aP,jQ]at ht;exact(Rn.mp ht).1 _ mT
 have CA:∀ᶠx:ℝ in ó,Ö x≤Ħ (eJ*Ϝ (Ö x)):=by
  filter_upwards[aT.eventually_ge_atTop ((4/eJ)^4+2)]with x ς;have ϊ:1<Ö x:=by linarith[show(0:ℝ)≤(4/eJ)^4 by positivity]
  have Ji:=ns (by linarith:0≤Ö x) (by norm_num:(0:ℝ)<1/4);have Κ:(Ö x^(1/4:ℝ))^4=Ö x:=by rw[←ŋ,←am (by linarith)];norm_num
  have Ν:4/eJ≤Ö x^(1/4:ℝ):=le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (bq (by linarith) _) (by rw[Κ];linarith);have iW:Ö x^(1/4:ℝ)*Ö x^(1/4:ℝ)=Ø (Ö x):=by rw[←kc (by linarith),show(1/4:ℝ)+1/4=1/2 by norm_num,ki]
  have Ź:=Ϥ (cr Ν (bq (by linarith:0≤Ö x) (1/4))) s4.le;rw[←df,IW _ s4.ne',iW]at Ź;exact(Real.log_le_iff_le_exp (by linarith)).mp (by linarith)
 have Gm:∀ᶠx:ℝ in ó,Ö (Tx x)^2≤Tx x:=by
  filter_upwards[tU.eventually_ge_atTop (256:ℝ)]with x RT;have ϋ:=ns (by linarith:0≤Tx x) (by norm_num:(0:ℝ)<1/4);have Jh:(Tx x^(1/4:ℝ))^2=Ø (Tx x):=by rw[←ŋ,←am (by linarith),show(1/4:ℝ)*(2:ℕ)=1/2 by norm_num,ki]
  have Nq:16≤Ϝ (Tx x):=by rw[le_sqrt (by norm_num) (by linarith)];linarith
  have Ji:=ϴ (by linarith:0≤Tx x);have ϊ:=c5 (by linarith:1≤Tx x);nlinarith[bo (Ö (Tx x)),Ě (Tx x)]
 have vT:∀ᶠx:ℝ in ó,x^(as-1)≤Ħ (-eJ*Ϝ (Ö x)):=by
  filter_upwards[aT.eventually_ge_atTop ((eJ/(1-as))^2+1),kg (3:ℝ)]with x ς Nq;have ϊ:=ar (by linarith:1<x);have ϋ:eJ/(1-as)≤Ϝ (Ö x):=by rw[le_sqrt (dB s4.le (an.mpr mT.le)) ϊ.le];linarith
  have Jh:=Ϥ (cr ϋ (Ě (Ö x))) (u'.mpr mT).le;rw[←df,IW _ (u'.mpr mT).ne',jM ϊ.le]at Jh;rw[Ė (by linarith)];exact þ.mpr (by linarith)
 filter_upwards[kg (3:ℝ),tU.eventually_gt_atTop 3,xF,CA,Gm,vT]with x ς O8 oQ G0 JV BZ;let c:=1+(Ö x)⁻¹;let T:=Tx x;let ϐ:=1-cb/Ö T;have DZ:=tq ς.le;have Υ:1<c:=by simp[c,Dj,qd];linarith
 have RW:c<2:=by linarith[yN DZ]
 have KG:Ö T=Ϝ (cb*Ö x):=log_exp _;have υ:=tq O8.le;have uy:ϐ<1:=U' _ (iK nC.1 (by linarith));have sU:0<ϐ:=dF iV oQ;let Φ:ℂ→ℂ:=λs↦-(ć â s/â s)*(x:ℂ)^(s+1)/(s*(s+1));let Ex:=Ħ (-eJ*Ϝ (Ö x));have xJ:∀σ t:ℝ,‖Φ (σ+t*Á)‖=‖ć â (σ+t*Á)/â (σ+t*Á)‖*x^(σ+1)*(‖(σ:ℂ)+t*Á‖*‖(σ:ℂ)+t*Á+1‖)⁻¹:=λσ t↦by simp[Φ,gQ (by linarith:0<x),b9]
 have Qi:x^(c+1)=Ħ 1*x^2:=by rw[show c+1=2+(Ö x)⁻¹by simp[c];ring,kc (by linarith),kd,rpow_inv_log (by linarith) (by linarith),f9]
 have wP:x^(ϐ+1)=x^2*Ħ (-Ϝ (cb*Ö x)):=by rw[show ϐ+1=2+(-cb/Ö T)by simp[ϐ];ring,kc (by linarith),kd,Ė (by linarith)];congr 2;rw[KG];have iW:=ϴ (a8 nC.1.le (by linarith:0≤Ö x));have Μ:=kN.mpr (kI nC.1 (by linarith:0<Ö x));rw[show Ö x*(-cb/Ø (cb*Ö x))=-(cb*Ö x)/Ø (cb*Ö x)by ring,r8 Μ.ne'];linarith
 have p4:Ø (cb*Ö x)=2*(eJ*Ø (Ö x)):=by rw[co nC.1.le];simp[eJ];ring
 have pz:Â (-Ø (cb*Ö x))≤Ex:=þ.mpr (by rw[p4];nlinarith[Ě (Ö x)]);have ml:Í Φ ((Ó ϐ 2×ℂ Ó (-T) T)\{1}):=by
  have ώ:Í (λs↦-(ć â s/â s)) ((Ó ϐ 2×ℂ Ó (-T) T)\{1}):=by
   refine(vI (λh↦h.2 rfl) λs ű↦?_).neg;have Ž:=(iN.mp ű.1).1;have Ι:=(iN.mp ű.1).2;by_cases ht:|s.im|≤3;·exact mV s (oQ.le.trans Ž.1) ht
   ·push Not at ht;intro Np;have RU:=vC s Np s.re rfl s.im rfl (by linarith);have RS:cb/Ö T<lz/Ö |s.im|:=by rw[yX,Bk];exact(div_lt_div_of_pos_left g9.1 (by positivity) (by linarith)).trans_le (iI g9.1.le (ar (by linarith)) (bp (by linarith) (de.mpr Ι)))
    linarith[Ž.1]
  refine(ώ.mul λs _↦(kq (aX.add (c7 1)) (ū (by exact_mod_cast(by linarith:x≠0)))).differentiableWithinAt).div (λs _↦(aX.mul (aX.add (c7 1))).differentiableWithinAt) λs ű↦iL (c6 (nB sU (iN.mp ű.1).1.1)) (c6 (by have:=(iN.mp ű.1).1.1;simp;linarith))
 have rm:Í Φ (ĵ (as-3*Á) (ϐ+3*Á)):=by
  have Ų:ĵ (as-3*Á) (ϐ+3*Á)⊆(Ó as 2×ℂ Ó (-3) 3)\{1}:=λs ű↦by
   have J1:s∈ĵ (as-(3:ℝ)*Á) (ϐ+(3:ℝ)*Á):=by simpa using ű
   rw[tk oQ.le (by norm_num)]at J1;have ű:=J1;exact⟨⟨⟨ű.1.1,by linarith[ű.1.2]⟩,ű.2⟩,λh↦by rw[h]at ű;simp at ű;linarith⟩
  have ώ:Í (λs↦-(ć â s/â s)) ((Ó as 2×ℂ Ó (-3) 3)\{1}):=(vI (λh↦h.2 rfl) λs ű↦mV s (iN.mp ű.1).1.1 (de.mpr (iN.mp ű.1).2)).neg;refine((ώ.mono Ų).mul λs _↦(kq (aX.add (c7 1)) (ū (by exact_mod_cast(by linarith:x≠0)))).differentiableWithinAt).div (λs _↦(aX.mul (aX.add (c7 1))).differentiableWithinAt) λs ű↦iL (c6 (nB iV (iN.mp (Ų ű).1).1.1)) (c6 (by have:=(iN.mp (Ų ű).1).1.1;simp;linarith))
 have DG:∀t:ℝ,‖ć â (c+t*Á)/â (c+t*Á)‖≤K*Ö x:=λt↦by have ϋ:=Χ c t Υ;rw[fr,fs,show(c-1)⁻¹=Ö x by simp[c]]at ϋ;nlinarith
 have ds:ö (λt:ℝ↦Φ (c+t*Á)):=by
  have Α:Ĥ (λt:ℝ↦Φ (c+t*Á)):=by
   refine qm (fc ?_ (ow (by fun_prop) (ū (by exact_mod_cast(by linarith:x≠0))))) (by fun_prop) λt↦iL (c6 (by simp;linarith)) (c6 (by simp;linarith));refine RJ (qm ?_ ?_ λt↦bK (by simp;linarith));·exact vd.mpr λt↦(zh (λh↦by have:=c4 oF h;simp at this;linarith)).continuousAt.comp (by fun_prop)
   ·exact vd.mpr λt↦(kr (λh↦by have:=c4 oF h;simp at this;linarith)).continuousAt.comp (by fun_prop)
  refine((tl (by linarith:0<c)).const_mul (K*Ö x*x^(c+1))).mono' Α.aestronglyMeasurable (.of_forall λt↦?_);rw[xJ];have hp:=q9 (by linarith:0≤c) (by rw[aq (by linarith:0<c)]) (by rw[aq (by linarith:0<c+1)];linarith) (t:=t);exact dg (cr (DG t) (bq (by linarith) _)) (iF (by positivity) hp) (by positivity) (by positivity)
 have zD:∫t:ℝ,Φ (c+t*Á)=(∫t in Iic (-T),Φ (c+t*Á))+(∫t in(-T)..T,Φ (c+t*Á))+(∫t in Ioi T,Φ (c+t*Á)):=by rw[←Mm,←yr (a:=T),ő (Iic_disjoint_Ioi gM) kj ds.integrableOn ds.integrableOn,←Iic_union_Ioc_eq_Iic (by linarith:-T≤T),ő (Iic_disjoint_Ioc gM) ï ds.integrableOn ds.integrableOn,q6 (by linarith)]
 have v5:cT Φ (ϐ-T*Á) (c+T*Á)=(x:ℂ)^2/2:=by
  have hp:ĵ (ϐ-T*Á) (c+T*Á)∈𝓝 (1:ℂ):=by rw[vz (by linarith) (by linarith)];exact⟨⟨by simp[uy],by simp[Υ]⟩,⟨by simp;linarith,by simp;linarith⟩⟩
  have Ų:ĵ (ϐ-T*Á) (c+T*Á)⊆Ó ϐ 2×ℂ Ó (-T) T:=λs ű↦by rw[tk (by linarith) (by linarith)]at ű;exact⟨⟨ű.1.1,by linarith[ű.1.2]⟩,ű.2⟩
  have Nu:Í (λs↦(x:ℂ)^(s+1)/(s*(s+1))) (ĵ (ϐ-T*Á) (c+T*Á)):=λs ű↦((kq (aX.add (c7 1)) (ū (by exact_mod_cast(by linarith:x≠0)))).div (aX.mul (aX.add (c7 1))) (iL (c6 (nB sU (Ų ű).1.1)) (c6 (by have:=(Ų ű).1.1;simp;linarith)))).differentiableWithinAt;have Nt:((λs↦-(ć â s/â s))-λs↦1*(s-1)⁻¹)=O[r5 1 {1}ᶜ](1:ℂ→ℂ):=by convert y' using 1;ext s;simp[fr]
  have ž:(Φ-λs↦((x:ℂ)^2/2)*(s-1)⁻¹)=O[r5 1 {1}ᶜ](1:ℂ→ℂ):=by convert Fz Nu hp Nt using 1;ext s;simp only[Φ,iH,Pi.mul_apply,ot,cpow_two,dE];ring
  exact vK (by simp;linarith) (by simp;linarith) hp (ml.mono (yO Ų)) ž
 have v4:Ë Φ (as-3*Á) (ϐ+3*Á)=0:=Í.cs rm lZ;have g0:ContinuousOn (λt:ℝ↦Φ (ϐ+t*Á)) (Ó (-T) T):=ml.continuousOn.comp (by fun_prop) λt ht↦⟨⟨by simp;linarith,by simp[ht]⟩,λh↦by have:=c4 oF h;simp at this;linarith⟩;have tA:∫t in(-T)..T,Φ (ϐ+t*Á)=(∫t in(-T)..(-3),Φ (ϐ+t*Á))+(∫t in(-3)..3,Φ (ϐ+t*Á))+(∫t in(3:ℝ)..T,Φ (ϐ+t*Á)):=by have Ÿ:fu (λt↦Φ (ϐ+t*Á)) Þ (-T) (-3):=(g0.mono (by rw[ņ (by linarith)];exact pY gM (by linarith))).intervalIntegrable;have BA:fu (λt↦Φ (ϐ+t*Á)) Þ (-3) 3:=(g0.mono (by rw[ņ (by norm_num)];exact pY (by linarith) (by linarith))).intervalIntegrable;have EN:fu (λt:ℝ↦Φ (ϐ+t*Á)) Þ 3 T:=(g0.mono (by rw[ņ (by linarith)];exact pY (by linarith) gM)).intervalIntegrable;rw[gF Ÿ BA,gF (Ÿ.trans BA) EN]
 let i1:=∫t in Iic (-T),Φ (c+t*Á);let i2:=∫t in Ioi T,Φ (c+t*Á);let i3:=∫σ in ϐ..c,Φ (σ+(-T:ℝ)*Á);let i4:=∫σ in ϐ..c,Φ (σ+T*Á);let i5:=∫t in(-T)..(-3),Φ (ϐ+t*Á);let i6:=∫t in(3:ℝ)..T,Φ (ϐ+t*Á);let i7:=∫σ in as..ϐ,Φ (σ+(-3:ℝ)*Á);let i8:=∫σ in as..ϐ,Φ (σ+(3:ℝ)*Á);let i9:=∫t in(-3)..3,Φ (as+t*Á);have DR:=ES ς;change(eW x:ℂ)=(1/(2*π*Á))*(Á*∫t:ℝ,Φ (c+t*Á))at DR;have N8:((ϐ:ℂ)-T*Á).re=ϐ:=by simp
 have N7:((c:ℂ)+T*Á).re=c:=by simp
 have Τ:((ϐ:ℂ)-T*Á).im=-T:=by simp
 have Ρ:((c:ℂ)+T*Á).im=T:=by simp
 have N6:((as:ℂ)-3*Á).re=as:=by simp
 have N5:((ϐ:ℂ)+3*Á).re=ϐ:=by simp
 have Ο:((as:ℂ)-3*Á).im=-3:=by simp
 have OK:((ϐ:ℂ)+3*Á).im=3:=by simp
 simp only[cT,Ë,nG,nF,N8,N7,Τ,Ρ,N6,N5,Ο,OK,ğ]at v5 v4;have Az:((eW x-x^2/2:ℝ):ℂ)=(1/(2*π*Á))*(Á*i1+Á*i2-i3+i4+Á*i5+Á*i6-i7+i8+Á*i9):=by dsimp only[i1,i2,i3,i4,i5,i6,i7,i8,i9];push_cast at v5 v4⊢;rw[DR,zD];linear_combination v5+(1/(2*π*Á))*v4+(1/(2*π*Á))*Á*tA
 have Cp:‖(1:ℂ)/(2*π*Á)‖≤1:=by simp only[bI,jz,eh,ji,bJ,dC,l7 pi_nonneg,jj,jP];exact dl (by linarith[qP])
 have ly:∀oI:ℝ,|oI|=1→‖∫t in Ioi T,Φ (c+↑(oI*t)*Á)‖≤K*Ħ 1*x^2*Ex:=λoI ų↦by
  refine(ı _).trans ?_;have Ÿ:Ð (λt:ℝ↦‖Φ (c+↑(oI*t)*Á)‖) (Ioi T):=by
   rcases Bi ų with rfl|rfl;·simpa using ds.norm.integrableOn
   ·simpa using ds.norm.comp_neg.integrableOn
  have BA:Ð (λt:ℝ↦(K*Ö x*(Ħ 1*x^2))*t^(-2:ℝ)) (Ioi T):=(et (by norm_num) (by linarith)).const_mul _;have BW:∫t in Ioi T,‖Φ (c+↑(oI*t)*Á)‖≤∫t in Ioi T,(K*Ö x*(Ħ 1*x^2))*t^(-2:ℝ):=t6 Ÿ BA (by
   filter_upwards[ŝ kj]with t ht;have ŵ:|oI*t|=t:=by rw[gO,ų,dE,aq (dF (by linarith) ht)]
   rw[xJ,Qi,show t^(-2:ℝ)=(t^2)⁻¹by rw[l5 (by linarith[ht.out]),kd]];exact dg (cr (DG _) (by positivity)) (iF (d_ (by linarith[ht.out])) (by simpa[ŵ]using tj c (oI*t))) (by positivity) (by positivity));have Ζ:∫t in Ioi T,t^(-2:ℝ)=T⁻¹:=by rw[gG (by norm_num) (by linarith)];norm_num;rw[Ξ]
  have ź:Ö x*T⁻¹≤Ex:=by
   rw[show T⁻¹=Ħ (-(2*(eJ*Ϝ (Ö x))))by simp[T,Tx,←ϵ,p4]];calc Ö x*_≤Ħ (eJ*Ϝ (Ö x))*Ħ (-(2*(eJ*Ϝ (Ö x)))):=cr G0 (kf _)
   _=Ex:=by rw[←ě];congr 1;ring
  rw[Ù,Ζ]at BW;have Ź:=Ϥ ź (by positivity:0≤K*Ħ 1*x^2);linarith[show K*Ö x*(Ħ 1*x^2)*T⁻¹=K*Ħ 1*x^2*(Ö x*T⁻¹)by ring]
 have cG:‖i2‖≤K*Ħ 1*x^2*Ex:=by simpa[i2]using ly 1 (by norm_num)
 have RZ:‖i1‖≤K*Ħ 1*x^2*Ex:=by
  have AF:i1=∫t in Ioi T,Φ (c+↑((-1:ℝ)*t)*Á):=by simpa[i1]using(integral_comp_neg_Ioi (c:=T) (f:=λt↦Φ (c+t*Á))).symm
  rw[AF];exact ly (-1) (by norm_num)
 have Am:∀oI:ℝ,|oI|=1→‖∫σ in ϐ..c,Φ (σ+↑(oI*T)*Á)‖≤2*nX*Ħ 1*x^2*Ex:=λoI ų↦by
  refine(oC (C:=nX*Ħ 1*x^2*T⁻¹) λσ ż↦?_).trans ?_
  ·rw[wB (by linarith)]at ż;rw[xJ];have ŷ:|oI*T|=T:=by rw[gO,ų,dE,aq (by linarith)]
   have vU:‖ć â (σ+↑(oI*T)*Á)/â (σ+↑(oI*T)*Á)‖≤nX*Ö T^2:=by simpa[ŷ]using uz σ (oI*T) (by linarith) (by rw[mem_Ici,ŷ];exact ż.1.le)
   have zr:x^(σ+1)≤Ħ 1*x^2:=by rw[←Qi];exact oA (by linarith) (by linarith[ż.2])
   calc _≤(nX*Ö T^2)*(Ħ 1*x^2)*(T^2)⁻¹:=dg (dg vU zr (bq (by linarith) _) (by positivity)) (iF (by positivity) (by simpa[ŷ]using tj σ (oI*T))) (by positivity) (by positivity)
   _=nX*Ħ 1*x^2*(Ö T^2*(T^2)⁻¹):=by ring
   _≤nX*Ħ 1*x^2*T⁻¹:=Ϥ (by rw[←b9,ka (by positivity)];exact JV.trans_eq (by rw[sq,←df,ig (by linarith:T≠0),dE])) (by positivity)
  ·rw[l7 (by linarith)];have Ε:T⁻¹≤Ex:=by rw[show T⁻¹=Ħ (-Ϝ (cb*Ö x))by simp[T,Tx,←ϵ]];exact pz
   have Ź:=Ϥ (dg Ε (show c-ϐ≤2 by linarith) (by linarith) (kf _)) (by positivity:0≤nX*Ħ 1*x^2);linarith[show nX*Ħ 1*x^2*T⁻¹*(c-ϐ)=nX*Ħ 1*x^2*(T⁻¹*(c-ϐ))by ring,show nX*Ħ 1*x^2*(Ex*2)=2*nX*Ħ 1*x^2*Ex by ring]
 have Jk:‖i3‖≤2*nX*Ħ 1*x^2*Ex:=by simpa[i3]using Am (-1) (by norm_num)
 have Jl:‖i4‖≤2*nX*Ħ 1*x^2*Ex:=by simpa[i4]using Am 1 (by norm_num)
 have JJ:∀oI:ℝ,|oI|=1→‖∫t in(3:ℝ)..T,Φ (ϐ+↑(oI*t)*Á)‖≤32*nX*x^2*Ex:=λoI ų↦by
  refine(bC O8.le).trans ?_;rw[q6 O8.le];have Ÿ:Ð (λt↦‖Φ (ϐ+↑(oI*t)*Á)‖) (Ioc 3 T):=by
   have Td:ContinuousOn (λt:ℝ↦‖Φ (ϐ+↑(oI*t)*Á)‖) (Ó 3 T):=by
    rcases Bi ų with rfl|rfl;·simpa using(g0.mono (pY (by linarith) gM)).norm
    ·simpa using(g0.comp P_.continuousOn λt ht↦⟨by linarith[ht.2],by linarith[ht.1]⟩).norm
   exact Td.integrableOn_Icc.mono_set aC
  have BA:Ð (λt↦(16*nX*(x^2*Ħ (-Ϝ (cb*Ö x))))*t^(-3/2:ℝ)) (Ioi 3):=(et (by norm_num) (by norm_num)).const_mul _;have Ż:∫t in Ioi (3:ℝ),t^(-3/2:ℝ)≤2:=by rw[gG (by norm_num) (by norm_num),show(-3/2:ℝ)+1=-(1/2:ℝ)by norm_num,l5 (by norm_num),←ki,show-(Ϝ 3)⁻¹/ -(1/2)=2/Ϝ 3 by field_simp,ka (by positivity)];linarith[show(1:ℝ)≤Ϝ 3 by rw[le_sqrt (by norm_num) (by norm_num)];norm_num]
  calc
  ∫t in Ioc 3 T,‖Φ (ϐ+↑(oI*t)*Á)‖≤∫t in Ioc 3 T,(16*nX*(x^2*Ħ (-Ϝ (cb*Ö x))))*t^(-3/2:ℝ):=by
   rw[cn,cn];refine t6 (Ÿ.mono_set Ioo_subset_Ioc_self) (BA.mono_set Ioo_subset_Ioi_self) ?_;filter_upwards[ŝ IY]with t ht;have ŵ:|oI*t|=t:=by rw[gO,ų,dE,aq (by linarith[ht.1])]
   rw[xJ,wP];have ύ:ϐ∈Ici (1-cb/Ö |oI*t|):=by rw[mem_Ici,ŵ];exact sub_le_sub_left (iI nC.1.le (ar (by linarith[ht.1])) (bp (by linarith[ht.1]) ht.2.le)) 1
   have vU:‖ć â (ϐ+↑(oI*t)*Á)/â (ϐ+↑(oI*t)*Á)‖≤nX*Ö t^2:=by simpa[ŵ]using uz ϐ (oI*t) (by linarith[ht.1]) ύ
   have ſ:Ö t^2≤16*t^(1/2:ℝ):=by
    have Ji:=ns (by linarith[ht.1]:0≤t) (by norm_num:(0:ℝ)<1/4);have Η:(t^(1/4:ℝ))^2=t^(1/2:ℝ):=by rw[←ŋ,←am (by linarith[ht.1])];norm_num
    calc Ö t^2≤(4*t^(1/4:ℝ))^2:=oo (c5 (by linarith[ht.1])) (by linarith) 2
    _=16*t^(1/2:ℝ):=by rw[az,Η];ring
   have EP:0≤t:=by linarith[ht.1]
   have Β:t^(1/2:ℝ)*(t^2)⁻¹=t^(-3/2:ℝ):=by rw[←kd,←l5 EP,←kc (by linarith[ht.1])];norm_num
   calc _≤(nX*(16*t^(1/2:ℝ)))*(x^2*Ħ (-Ϝ (cb*Ö x)))*(t^2)⁻¹:=dg (cr (vU.trans (Ϥ ſ Nv.le)) (by positivity)) (iF (d_ (by linarith[ht.1])) (by simpa[ŵ]using tj ϐ (oI*t))) (by positivity) (by positivity)
   _=(16*nX*(x^2*Ħ (-Ϝ (cb*Ö x))))*(t^(1/2:ℝ)*(t^2)⁻¹):=by ring
   _=_:=by rw[Β]
  _≤∫t in Ioi 3,(16*nX*(x^2*Ħ (-Ϝ (cb*Ö x))))*t^(-3/2:ℝ):=Ĺ BA (by filter_upwards[ŝ kj]with t ht using a8 (a8 (by positivity) (a8 (bo x) (kf _))) (bq (by linarith[ht.out]) _)) (LE.le.eventuallyLE Ioc_subset_Ioi_self)
  _=(16*nX*(x^2*Ħ (-Ϝ (cb*Ö x))))*∫t in Ioi 3,t^(-3/2:ℝ):=Ù _ _
  _≤(16*nX*(x^2*Ex))*2:=dg (Ϥ (Ϥ pz (bo _)) (by positivity)) Ż (dS kj λt ht↦bq (by linarith[ht.out]) _) (by positivity)
  _=32*nX*x^2*Ex:=by ring
 have Jn:‖i6‖≤32*nX*x^2*Ex:=by simpa[i6]using JJ 1 (by norm_num)
 have Jm:‖i5‖≤32*nX*x^2*Ex:=by
  have AF:i5=∫t in(3:ℝ)..T,Φ (ϐ+↑((-1:ℝ)*t)*Á):=by simpa[i5]using(Er (a:=(3:ℝ)) (b:=T) (f:=λt↦Φ (ϐ+t*Á))).symm
  rw[AF];exact JJ (-1) (by norm_num)
 have z5:∀y0:ℝ,y0∈({-3,3}:s8 ℝ)→‖∫σ in as..ϐ,Φ (σ+(y0:ℂ)*Á)‖≤B*x^2*Ex:=λy0 MG↦by
  refine(oC (C:=B*x^2*Ex) λσ ż↦?_).trans ?_
  ·rw[wB oQ.le]at ż;rw[xJ];have vU:‖ć â (σ+(y0:ℂ)*Á)/â (σ+(y0:ℂ)*Á)‖≤B:=by have:=ο (σ+(y0:ℂ)*Á) (ū ⟨by simp;exact⟨ż.1.le,ż.2.trans uy.le⟩,by simpa using MG⟩);rw[fs]at this;linarith[ny EM 0]
   have zr:x^(σ+1)≤x^2*Ex:=((oA (by linarith) (by linarith[ż.2])).trans_eq wP).trans (Ϥ pz (bo _));have hp:1≤‖(σ:ℂ)+(y0:ℂ)*Á‖*‖(σ:ℂ)+(y0:ℂ)*Á+1‖:=by
    have Nr:(1:ℝ)≤|y0|^2:=by rcases MG with rfl|rfl<;>norm_num
    exact Nr.trans (tj σ y0)
   exact(Bd (by positivity) (dl hp)).trans ((dg vU zr (bq (by linarith) _) Jj.le).trans_eq (by ring))
  ·rw[l7 (by linarith)];exact Bd (by positivity) (by linarith)
 have EO:‖i7‖≤B*x^2*Ex:=by simpa[i7]using z5 (-3) (ū rfl)
 have BV:‖i8‖≤B*x^2*Ex:=by simpa[i8]using z5 3 (ez rfl)
 have Jo:‖i9‖≤6*B/as^2*x^2*Ex:=by
  refine(oC (C:=B/as^2*x^2*Ex) λt ht↦?_).trans ?_
  ·rw[wB (by norm_num)]at ht;rw[xJ];have vU:‖ć â (as+t*Á)/â (as+t*Á)‖≤B:=by have:=ο (as+t*Á) (ez ⟨by simp,by simp;exact⟨ht.1.le,ht.2⟩⟩);rw[fs]at this;linarith[ny EM 0]
   have zr:x^(as+1)≤x^2*Ex:=by rw[show as+1=2+(as-1)by ring,kc (by linarith),kd];exact Ϥ BZ (bo _)
   have hp:as^2≤‖(as:ℂ)+t*Á‖*‖(as:ℂ)+t*Á+1‖:=eg (by linarith[bo t]) (q9 iV.le (by rw[aq iV]) (by rw[aq (by linarith)];linarith) (t:=t));calc _≤B*(x^2*Ex)*(as^2)⁻¹:=dg (dg vU zr (bq (by linarith) _) Jj.le) (iF (d_ iV) hp) (by positivity) (by positivity)
   _=B/as^2*x^2*Ex:=by ring
  ·rw[show|(3:ℝ)- -3|=6 by norm_num];exact cJ (by ring)
 rw[←dC,←bJ,Az,eh,←ki];refine(mul_le_of_le_one_left (me _) Cp).trans ?_;have Ns:∀z:ℂ,‖Á*z‖=‖z‖:=λz↦by rw[eh,jj,dE]
 have RY:‖Á*i1+Á*i2-i3+i4+Á*i5+Á*i6-i7+i8+Á*i9‖≤‖i1‖+‖i2‖+‖i3‖+‖i4‖+‖i5‖+‖i6‖+‖i7‖+‖i8‖+‖i9‖:=by have:=kb (Á*i1+Á*i2-i3+i4+Á*i5+Á*i6-i7+i8) (Á*i9);have:=kb (Á*i1+Á*i2-i3+i4+Á*i5+Á*i6-i7) i8;have:=e6 (Á*i1+Á*i2-i3+i4+Á*i5+Á*i6) i7;have:=kb (Á*i1+Á*i2-i3+i4+Á*i5) (Á*i6);have:=kb (Á*i1+Á*i2-i3+i4) (Á*i5);have:=kb (Á*i1+Á*i2-i3) i4;have:=e6 (Á*i1+Á*i2) i3;have:=kb (Á*i1) (Á*i2);simp only[Ns]at*;linarith
 have RX:A_*x^2*Ex=K*Ħ 1*x^2*Ex+K*Ħ 1*x^2*Ex+2*nX*Ħ 1*x^2*Ex+2*nX*Ħ 1*x^2*Ex+32*nX*x^2*Ex+32*nX*x^2*Ex+B*x^2*Ex+B*x^2*Ex+6*B/as^2*x^2*Ex:=by simp[A_];ring
 linarith
lemma zo:∃c>0,uc ó (a3-id) (fun x:ℝ↦x*Â (-c*(À x)^((1:ℝ)/2))):=by
 obtain⟨Ι,ϊ,C,ϋ,Ŷ⟩:=ER;obtain⟨Ρ,Ζ⟩:=Ŝ.mp Ŷ;let c:=Ι/4;have Ο:0<c:=by positivity
 refine⟨c,Ο,j6.mpr ⟨1/2+8*C,?_⟩⟩;have Η:∀ᶠx:ℝ in ó,Ħ (-c*Ϝ (Ö x))≤1/2:=by have ο:gB (λx↦Ħ (-c*Ϝ (Ö x))) ó (𝓝 0):=Real.tendsto_exp_atBot.comp (by simpa[qc]using tendsto_neg_atBot_iff.mpr ((u5.comp aT).const_mul_atTop Ο));exact((Rn.mp ο).2 (1/2) (by norm_num)).mono λ_ h↦h.le
 filter_upwards[fL (max (2*Ρ) 16),Η]with x Ν ŷ;have Μ:16≤x:=(pk _ _).trans Ν;have Κ:2*Ρ≤x:=(ny _ _).trans Ν;let h:=x*Ħ (-c*Ϝ (Ö x));have Ŵ:0<h:=kI (by linarith) (Ý _);have Ε:h≤x/2:=by have:=Ϥ ŷ (by linarith:0≤x);linarith
 have Ų:Ϝ (Ö x)/2≤Ϝ (Ö (x-h)):=by
  have Α:Ö 2≤Ö x/2:=by have:Ö 4≤Ö x:=bp (by norm_num) (by linarith);dsimp only[Ö]at this;rw[show(4:ℝ)=2*2 by norm_num,ap (by norm_num) (by norm_num)]at this;linarith
  have ſ:Ö x/2≤Ö (x-h):=by have:=bp (by linarith:0<x/2) (by linarith:x/2≤x-h);rw[Ů (by linarith) (by norm_num)]at this;linarith
  rw[qe (by positivity) (c5 (by linarith)),fl,ϴ (c5 (by linarith))];linarith[c5 (by linarith:(1:ℝ)≤x)]
 have Ž:x^2*Â (-2*c*Ø (Ö x))=h^2:=by simp only[h];rw[show-2*c*Ø (Ö x)=(-c*Ø (Ö x))+(-c*Ø (Ö x))by ring,ě];ring
 have ų:∀y:ℝ,x-h≤y→y≤x+h→|eW y-y^2/2|≤4*C*h^2:=λy Ÿ ς↦by
  have Ź:Ħ (-Ι*(Ö y)^((1:ℝ)/2))≤Ħ (-2*c*Ϝ (Ö x)):=by rw[←ki];apply þ.mpr;have:=Ų.trans (ck (bp (by linarith) Ÿ));simp[c];nlinarith
  have ź:y^2≤4*x^2:=by nlinarith
  calc|eW y-y^2/2|≤C*y^2*Ħ (-Ι*(Ö y)^((1:ℝ)/2)):=Ζ y (by linarith)
  _≤C*(4*x^2)*Ħ (-2*c*Ϝ (Ö x)):=dg (Ϥ ź ϋ.le) Ź (kf _) (by positivity)
  _=4*C*h^2:=by linear_combination 4*C*Ž
 have ű:∀y:ℝ,a3 y=∑n∈õ (⌊y⌋₊+1),Ş n:=λy↦by rw[Uw,Nat.range_succ_eq_Icc_zero]
 have Ż:h*a3 x≤eW (x+h)-eW x:=by
  have ŵ:⌊x⌋₊+1≤⌊x+h⌋₊+1:=yv (j4 (by linarith)) 1;rw[eW,eW,←q2 _ ŵ,ű,l8];have Η:∑n∈dX (⌊x⌋₊+1),Ş n*(x+h-n)-∑n∈dX (⌊x⌋₊+1),Ş n*(x-n)=∑n∈dX (⌊x⌋₊+1),h*Ş n:=by rw[←bD];exact l_ rfl λn _↦by ring
  have ό:0≤∑n∈Į (⌊x⌋₊+1) (⌊x+h⌋₊+1),Ş n*(x+h-n):=oq λn ž↦a8 eB (an.mpr ((ϟ.mpr (m0.mp (aO.mp ž).2)).trans (Ċ (by linarith))));linarith
 have Β:eW x-eW (x-h)≤h*a3 x:=by
  have ŵ:⌊x-h⌋₊+1≤⌊x⌋₊+1:=yv (j4 (by linarith)) 1;rw[eW,eW,←q2 _ ŵ,ű,←q2 _ ŵ,T8,l8,l8];have Η:∑n∈dX (⌊x-h⌋₊+1),Ş n*(x-n)-∑n∈dX (⌊x-h⌋₊+1),Ş n*(x-h-n)=∑n∈dX (⌊x-h⌋₊+1),h*Ş n:=by rw[←bD];exact l_ rfl λn _↦by ring
  have ό:∑n∈Į (⌊x-h⌋₊+1) (⌊x⌋₊+1),Ş n*(x-n)≤∑n∈Į (⌊x-h⌋₊+1) (⌊x⌋₊+1),h*Ş n:=Ò λn ž↦by have υ:x-h<n:=(bj (x-h)).trans_le (by exact_mod_cast(aO.mp ž).1);rw[f9 h];exact Ϥ (by linarith) eB
  linarith
 have Χ:=de.mp (ų x (by linarith) (by linarith));have Υ:=de.mp (ų (x+h) (by linarith) gM);have Τ:=de.mp (ų (x-h) gM (by linarith));have ż:h*(wM x-x)≤h*((1/2+8*C)*h):=by nlinarith
 have Ÿ:-(h*((1/2+8*C)*h))≤h*(wM x-x):=by nlinarith
 rw[iH,id_eq,dC,l' (a8 (by linarith) (kf _)),←ki];exact de.mpr ⟨(yK Ŵ).mp (by linarith),(yK Ŵ).mp ż⟩
end
end
open Finset Real
open scoped ArithmeticFunction.vonMangoldt
lemma lc(c y:ℝ)(hc:0<c)(hy:0≤y):Â (-(c*y))*y^90≤(dA 90:ℝ)/c^90:=by
 have h1:=Real.pow_div_factorial_le_exp (c*y) (Ř hc.le hy) 90;have hf:(0:ℝ)<(dA 90:ℝ):=by exact_mod_cast Nat.factorial_pos 90
 have O0:(0:ℝ)<c^90:=ť hc 90;rw[az,Ņ hf]at h1;rw[ń O0];have he:Â (-(c*y))*Â (c*y)=1:=by rw[←ě];simp
 have uI:0≤Â (-(c*y)):=(Ý _).le;calc Â (-(c*y))*y^90*c^90=Â (-(c*y))*(c^90*y^90):=by ring
 _≤Â (-(c*y))*(Â (c*y)*(dA 90:ℝ)):=Å h1 uI
 _=(dA 90:ℝ):=by rw[←ŏ,he,ŀ]
lemma rf(x:ℝ):∑n∈Ã 1 ⌊x⌋₊,Λ n=a3 x:=by rw[a3,show Ã 1 ⌊x⌋₊=æ 0 ⌊x⌋₊from by ext n;simp only[Ç,ĩ];omega]
lemma oK(R0:∃c>0,uc ó (a3-id) (fun x:ℝ↦x*Â (-c*(À x)^((1:ℝ)/2)))):∃C:ℝ,0<C∧∀x:ℝ,3≤x→|∑n∈Ã 1 ⌊x⌋₊,Λ n-x|≤C*x/À x^(45:ℕ):=by
 obtain⟨c,hc,hO⟩:=R0;obtain⟨K,hK⟩:=hO.bound;obtain⟨x₀,JD⟩:=Ŝ.mp hK;set fd:ℝ:=max x₀ 3 with JC;have NL:3≤fd:=aA _ _;have D3:0<À 3:=Ŧ (by norm_num);have GX:0<À fd:=Ŧ (by linarith);set A:ℝ:=|K| *((dA 90:ℝ)/c^90)+1 with hA;set B:ℝ:=(À 4+5)*À fd^(45:ℕ)+1 with hB;have LU:0<A:=by positivity
 have Rc:0<B:=by positivity
 refine⟨max A B,I0 LU,?_⟩;intro x hx;have zs:0<x:=by linarith
 have KB:0<À x:=Ŧ (by linarith);have HQ:0<À x^(45:ℕ):=ť KB 45;rw[rf];by_cases CV:fd≤x
 ·have vY:x₀≤x:=Ŀ (cK _ _) CV;have h:=JD x vY;simp only[xo,id,ew]at h;set y:ℝ:=À x^((1:ℝ)/2)with hy;have MG:0≤y:=g4 KB.le _;have MF:y^90=À x^(45:ℕ):=by rw[hy,←ϡ];rw[show(90:ℕ)=2*45 by norm_num,sD,ϴ KB.le]
  have hE:=lc c y hc MG;rw[MF]at hE;have Q_:Â (-c*y)≤((dA 90:ℝ)/c^90)/À x^(45:ℕ):=by rw[ń HQ];simpa[qc]using hE
  have HB:|x*Â (-c*y)|=x*Â (-c*y):=Œ (Ř zs.le (Ý _).le);rw[HB]at h;calc|a3 x-x|≤K*(x*Â (-c*y)):=h
  _≤|K| *(x*Â (-c*y)):=Ï (le_abs_self K) (Ř zs.le (Ý _).le)
  _≤|K| *(x*(((dA 90:ℝ)/c^90)/À x^(45:ℕ))):=by gcongr
  _=(|K| *((dA 90:ℝ)/c^90))*x/À x^(45:ℕ):=by ring
  _≤ max A B*x/À x^(45:ℕ):=by gcongr;exact Ŀ (by rw[hA];linarith) (cK A B)
 ·replace CV:x<fd:=Bf CV;have QC:=Uu x;have SD:=Uv zs.le;have h1:|a3 x-x|≤(À 4+5)*x:=by rw[ij];constructor<;>nlinarith
  have SV:À x≤À fd:=ß zs CV.le;have h2:À x^(45:ℕ)≤À fd^(45:ℕ):=by gcongr
  have UI:0≤À 4+5:=by have:=ä (show(1:ℝ)≤4 by norm_num);linarith
  rw[ń HQ];calc|a3 x-x| *À x^(45:ℕ)≤((À 4+5)*x)*À fd^(45:ℕ):=by apply ĸ h1 h2 HQ.le (by positivity)
  _≤B*x:=by rw[hB];nlinarith[ť GX 45]
  _≤ max A B*x:=by gcongr;exact aA A B
lemma sol_L28:If:=oK zo
end
section
section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap BigOperators
open scoped ContDiff
variable{E:Type*}[sb E][lV ℝ E]{n:ℕ}
structure CS(n:ℕ)(E:Type*)[sb E][lV ℝ E]where
 toFun:ℝ→E
 h1:sR ℝ n toFun
 h2:sO toFun
structure trunc extends(CS 2 ℝ)where
 h3:(Ó (-1) (1)).indicator 1≤toFun
 h4:toFun≤į (bO (-2) (2)) 1
namespace CS
variable{f:CS n E}{R x v:ℝ}
instance:CoeFun (CS n E) (fun _=>ℝ→E)where coe:=CS.toFun
end CS
namespace trunc
instance:CoeFun trunc (fun _=>ℝ→ℝ)where coe f:=f.toFun
instance:Coe trunc (CS 2 ℝ)where coe:=trunc.toCS
end trunc
end
section
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap VectorFourier BigOperators
local instance{E:Type*}:Coe (E→ℝ) (E→ℂ):=⟨fun f n=>f n⟩
end
section
open MeasureTheory Set Real
open scoped ContDiff
lemma gb{a b c d:ℝ}(h1:a<b)(h3:c<d):∃Ψ:ℝ→ℝ,(sR ℝ ∞ Ψ)∧(sO Ψ)∧į (Ó b c) 1≤Ψ∧Ψ≤į (bO a d) 1∧(Vw Ψ=bO a d):=by
 have:=exists_contMDiff_zero_iff_one_iff_of_isClosed (n:=⊤) (modelWithCornersSelf ℝ ℝ) (s:=Set.Iic a∪Set.Ici d) (t:=Ó b c) (Vs isClosed_Iic isClosed_Ici) isClosed_Icc (by simp_rw[Set.disjoint_union_left,Set.disjoint_iff,Set.subset_def,Set.mem_inter_iff,yo,Ŏ,Set.mem_empty_iff_false,and_imp,imp_false,r2,eo];constructor<;>intros<;>linarith);obtain⟨Ψ,xI,rl,F6,NH⟩:=this;simp only[dz,yo,eo,Ŏ]at*;use Ψ;simp only[range_subset_iff,Ŏ]at rl;refine⟨Us xI,?_,?_,?_,?_⟩;·apply DD (K:=Ó a d) qZ;simp only[Vv,lS,Ŏ,←F6,wy];bound
 ·apply Set.indicator_le';·intro x hx;rw[NH x|>.mp,M_];simpa using hx
  ·exact fun x _↦(rl x).1
 ·intro x;apply Set.le_indicator_apply;·exact fun _↦(rl x).2
  ·intro hx;rw[←F6 x|>.mp];simpa[-IU,mem_Ioo,not_and_or,A']using hx
 ·ext x;simp only[Θ,lS,mem_Ioo,←F6,wy,r2]
end
section
open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate
variable{n:ℕ}{A a b c d u x y t σ':ℝ}{ψ Ψ:ℝ→ℂ}{F G:ℂ→ℂ}{f:ℕ→ℂ}{𝕜:Type}[RCLike 𝕜]
instance sT:Nh Circle:=inferInstanceAs<|Nh<|Subtype _
instance vQ:BorelSpace Circle:=inferInstanceAs<|BorelSpace<|Subtype (·∈ta (0:ℂ) 1)
lemma nK(a b c d:ℝ)(h1:a<b)(h3:c<d):∃Ψ:ℝ→ℝ,(sR ℝ ∞ Ψ)∧(sO Ψ)∧į (Ó b c) 1≤Ψ∧Ψ≤į (bO a d) 1:=by obtain⟨ψ,l1,l2,l3,l4,-⟩:=gb h1 h3;refine⟨ψ,l1,l2,l3,l4⟩
def yh:trunc:=by choose ψ h1 h2 h3 h4 using nK (-2) (-1) (1) (2) (by linarith) (by linarith);exact⟨⟨ψ,h1.of_le (by norm_cast),h2⟩,h3,h4⟩
local instance{E:Type*}:Coe (E→ℝ) (E→ℂ):=⟨fun f n=>f n⟩
end
lemma Real.po(x:ℝ)(hx:1≤x):Ø x≤x:=(Bp (by linarith)).2 (by nlinarith)
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
namespace Aux
lemma _root_.Aux.dI{α:Type _}[Ring α]{P:ℕ}(hP:P≠0){n:ℕ}(hn:n∣P){f:ℕ→α}:∑d∈n.divisors,f d=∑d∈P.divisors,if d∣n then f d else 0:=by rw[←ď,ik hP hn]
lemma _root_.Aux.cR(f:ℕ→ℕ→ℕ→ℝ)(n:ℕ):(∑d∈n.divisors,∑d1∈d.divisors,∑d2∈d.divisors,if d=wE d1 d2 then f d1 d2 d else 0)=∑d∈n.divisors,∑d1∈n.divisors,∑d2∈n.divisors,if d=wE d1 d2 then f d1 d2 d else 0:=by apply É rfl;intro d hd;rw[ķ]at hd;simp_rw[←ik hd.2 hd.1,ď,←n0,ite_sum_zero,←n0];congr with d1;congr with d2;congr;rw[eq_iff_iff];refine⟨fun⟨_,_,h⟩↦h,?_⟩;rintro rfl;exact⟨Nat.dvd_lcm_left d1 d2,Nat.dvd_lcm_right d1 d2,rfl⟩
lemma _root_.Aux.fW(l m:ℕ)(hm:í m):(∑d∈m.divisors,if l∣d then(μ d:ℤ)else 0)=if l=m then(μ l:ℤ)else 0:=by
 have cW:0< m:=b0 hm.ne_zero;revert hm;revert m;apply(BP {n|í n} (fun _ _=>Ň)).mpr;intro m cW hm;rw[db (f:=fun x y=>μ x•if l=y then μ l else 0)];by_cases hl:l∣m
 ·rw[ŉ hl,m3 l];·have bv:m/l*l=m:=b6 hl;rw[ŉ rfl,ğ,←isMultiplicative_moebius.map_mul_of_coprime,bv];apply cB;rw[bv];exact hm
  ·intro d _ Lj;rw[κ Lj.symm,yJ]
  ·intro h;rw[ķ]at h;exfalso;exact h ⟨hl,(wC cW).symm⟩
 ·rw[κ hl,Ō];intro d hd;rw[κ,yJ];by_contra h;rw[←h]at hd;exact hl (û hd)
lemma _root_.Aux.fC{P:ℕ}(hP:í P)(l m:ℕ)(hm:m∣P):(∑d∈P.divisors,if l∣d∧d∣m then μ d else 0)=if l=m then μ l else 0:=by rw[←Aux.fW _ _ (Ň hm hP),Aux.dI hP.ne_zero hm];simp_rw[n0,←ď,filter_comm]
lemma _root_.Aux.ej{P:ℕ}(hP:í P)(l m:ℕ)(hm:m∣P):(∑d∈P.divisors,if l∣d∧d∣m then(μ d:ℝ)else 0)=if l=m then(μ l:ℝ)else 0:=by norm_cast;apply Aux.fC hP l m hm
lemma _root_.Aux.eF(f:ArithmeticFunction ℝ)(wp:dd f){m n:ℕ}(HG:í n)(yG:m∣n)(HF:f m=0):f n=0:=by rcases yG with⟨k,rfl⟩;simp only[ă,wp.map_mul_of_coprime (cB HG),HF]
lemma _root_.Aux.cz(f:ArithmeticFunction ℝ)(wp:dd f)(l d:ℕ)(Lj:d∣l)(hl:í l)(hd:f d≠0):f l/f d=f (l/d):=by apply div_eq_of_eq_mul hd;rw[←wp.right,b6 Lj];apply cB;convert hl;exact b6 Lj
end Aux
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset Real Nat Aux BoundingSieve
namespace SelbergSieve
open SelbergSieve
variable(s:BoundingSieve)
def _root_.SelbergSieve.á:ArithmeticFunction ℝ:=s.nu.pmul (.prodPrimeFactors fun p=>1/(1-s.nu p))
lemma _root_.SelbergSieve.cU(d:ℕ):(SelbergSieve.á s) d=s.nu d*∏p∈d.primeFactors,1/(1-s.nu p):=by
 unfold SelbergSieve.á;by_cases h:d=0;·rw[h];simp
 rw[BS,ů h]
structure _root_.SelbergSieve.UpperBoundSieve where mk::
 jO:ℕ→ℝ
 B0:wL jO
instance _root_.SelbergSieve.ubToμPlus_L01:CoeFun SelbergSieve.UpperBoundSieve fun _=>ℕ→ℝ where coe ub:=ub.jO
lemma _root_.SelbergSieve.Ţ(l:ℕ)(hl:l∣s.prodPrimes):0<(SelbergSieve.á s) l:=by
 rw[SelbergSieve.cU];apply kI;·exact Ϟ hl
 apply qW;intro p hp;rw[Vc];have zW:p.Prime:=ù hp;have rC:p∣s.prodPrimes:=(Ĉ hp).trans hl;linarith only[s.nu_lt_one_of_prime p zW rC]
lemma _root_.SelbergSieve.bT:dd (SelbergSieve.á s):=by unfold SelbergSieve.á;arith_mult
lemma _root_.SelbergSieve.cH(l:ℕ)(hl:í l)(uJ:s.nu l≠0):1/(SelbergSieve.á s) l=∑d∈l.divisors,(μ<|l/d)*(s.nu d)⁻¹:=by
 rw[SelbergSieve.cU];simp only[aS,kT,mul_inv,I4];rw[(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl];rw[à];apply symm;rw[←db fun d e:ℕ=>↑(μ d)*(s.nu e)⁻¹];rw[sJ fun d e:ℕ=>↑(μ d)*(s.nu e)⁻¹];apply É rfl;intro d hd;have Ho:d∣l:=û hd;rw[←Aux.cz s.nu s.nu_mult l d (û hd) hl,Ub];·ring
 revert uJ;contrapose!;exact Aux.eF s.nu s.nu_mult hl Ho
lemma _root_.SelbergSieve.bB(d:ℕ)(tR:d∣s.prodPrimes):(s.nu d)⁻¹=∑l∈ġ s.prodPrimes,if l∣d then 1/(SelbergSieve.á s) l else 0:=by apply symm;rw[←ď,ik bm tR];have tQ:0<d:=b0<|Ba bm tR;revert tR;revert d;apply(BQ _ (fun _ _=>Nat.dvd_trans)).mpr;intro l _ QK;rw[db (f:=fun x y=>(μ<|x)*(s.nu y)⁻¹) (n:=l)];apply symm;exact SelbergSieve.cH _ l (Ň QK s.prodPrimes_squarefree) (_root_.ne_of_gt<|Ϟ QK)
lemma _root_.SelbergSieve.cA{d:ℕ}(hd:d∣s.prodPrimes):(∑l∈ġ s.prodPrimes,if l∣d then(SelbergSieve.á s) l else 0)=(SelbergSieve.á s) d*(s.nu d)⁻¹:=by
 calc(∑l∈ġ s.prodPrimes,if l∣d then(SelbergSieve.á s) l else 0)=∑l∈ġ s.prodPrimes,if l∣d then(SelbergSieve.á s) (d/l)else 0:=by rw[←Aux.dI bm hd,←sJ fun x _=>(SelbergSieve.á s) x,db fun x _=>(SelbergSieve.á s) x,Aux.dI bm hd]
 _=(SelbergSieve.á s) d*∑l∈ġ s.prodPrimes,if l∣d then 1/(SelbergSieve.á s) l else 0:=by
  rw[à];apply É rfl;intro l hl;rw[dQ];apply kJ Iff.rfl _ (fun _=>rfl);intro h;rw[←Aux.cz (SelbergSieve.á s) (SelbergSieve.bT s) d l h];·ring
  ·apply Ň hd s.prodPrimes_squarefree
  ·apply _root_.ne_of_gt;rw[ķ]at hl;apply SelbergSieve.Ţ;exact hl.left
 _=(SelbergSieve.á s) d*(s.nu d)⁻¹:=by rw[←SelbergSieve.bB s d hd]
lemma _root_.SelbergSieve.bL(jO:SelbergSieve.UpperBoundSieve):a4 (s:=s)≤ s.totalMass*sS (s:=s) jO+Qb (s:=s) jO:=by apply siftedSum_le_mainSum_errSum_of_upperMoebius _ jO.B0
def _root_.SelbergSieve.ϝ(weights:ℕ→ℝ):ℕ→ℝ:=fun d=>∑d1∈d.divisors,∑d2∈d.divisors,if d=wE d1 d2 then weights d1*weights d2 else 0
lemma _root_.SelbergSieve.aQ{w:ℕ→ℝ}{y:ℝ}(hw:∀(d:ℕ),¬d^2≤y→w d=0){d:ℕ}(hd:¬↑d≤y)(d1:ℕ)(d2:ℕ)(h:d=wE d1 d2)(gZ:d1≤d2):w d1*w d2=0:=by
 rw[hw d2,aP];by_contra hyp;apply hd;apply Ŀ _ hyp;norm_cast;calc _≤(d1.lcm d2):=by rw[h]
 _≤(d1*d2):=m1 _ _
 _≤_:=?_;·rw[sq];gcongr
lemma _root_.SelbergSieve.ek(w:ℕ→ℝ)(y:ℝ)(hw:∀d:ℕ,¬d^2≤y→w d=0)(d:ℕ)(hd:¬d≤y):SelbergSieve.ϝ w d=0:=by
 dsimp only[SelbergSieve.ϝ];by_cases hy:0≤y;swap
 ·push Not at hd hy;have:∀d':ℕ,w d'=0:=by
   intro d';apply hw;have:(0:ℝ)≤(d')^2:=by norm_num
   linarith
  apply Ō;intro d1 _;apply Ō;intro d2 _;rw[this d1,this d2];simp only[aP,ite_self]
 apply Ō;intro d1 _;apply Ō;intro d2 _;split_ifs with h;swap;·rfl
 rcases Nat.le_or_le d1 d2 with gZ|gZ;·apply SelbergSieve.aQ hw hd d1 d2 h gZ
 ·rw[ak];apply SelbergSieve.aQ hw hd d2 d1 (Nat.lcm_comm d1 d2▸h) gZ
lemma _root_.SelbergSieve.gR(weights:ℕ→ℝ)(hw:weights 1=1):wL<|SelbergSieve.ϝ weights:=by
 dsimp[wL,SelbergSieve.ϝ];intro n;have HG:(∑d∈n.divisors,∑d1∈d.divisors,∑d2∈d.divisors,if d=wE d1 d2 then weights d1*weights d2 else 0)=(∑d∈n.divisors,weights d)^2:=by
  rw[sq,à,Aux.cR _ n,İ];apply É rfl;intro d1 CR;rw[ř,İ];apply É rfl;intro d2 Hp;rw[gz];·ring
  rw[ķ,Ez];exact⟨⟨û CR,û Hp⟩,(ķ.mp CR).2⟩
 rw[HG];split_ifs with hn;·rw[hn];simp[hw]
 ·apply ÿ
lemma _root_.SelbergSieve.dL(w:ℕ→ℝ):sS (s:=s) (SelbergSieve.ϝ w)=∑d1∈ġ s.prodPrimes,∑d2∈ġ s.prodPrimes,s.nu d1*w d1*s.nu d2*w d2*(s.nu (d1.gcd d2))⁻¹:=by
 dsimp only[sS,SelbergSieve.ϝ];trans(∑d∈ġ s.prodPrimes,∑d1∈ġ d,∑d2∈ġ d,if d=d1.lcm d2 then w d1*w d2*s.nu d else 0);·rw[É rfl];intro d _;rw[ř,É rfl];intro d1 _;rw[ř,É rfl];intro d2 _;rw[fj]
 trans(∑d∈ġ s.prodPrimes,∑d1∈ġ s.prodPrimes,∑d2∈ġ s.prodPrimes,if d=d1.lcm d2 then w d1*w d2*s.nu d else 0);·apply Aux.cR
 rw[İ,É rfl];intro d1 CR;rw[İ,É rfl];intro d2 Hp;have h:d1.lcm d2∣s.prodPrimes:=Ez.mpr ⟨û CR,û Hp⟩;rw[gz (ġ s.prodPrimes) (d1.lcm d2) _ (ķ.mpr ⟨h,bm⟩)];rw[s.nu_mult.map_lcm];·ring
 refine _root_.ne_of_gt (Ϟ ?_);trans d1;·exact Δ d1 d2
 ·exact û CR
lemma _root_.SelbergSieve.cI(w:ℕ→ℝ):sS (s:=s) (SelbergSieve.ϝ w)=∑l∈ġ s.prodPrimes,1/(SelbergSieve.á s) l*(∑d∈ġ s.prodPrimes,if l∣d then s.nu d*w d else 0)^2:=by
 rw[SelbergSieve.dL s w];trans(∑d1∈ġ s.prodPrimes,∑d2∈ġ s.prodPrimes,(∑l∈ġ s.prodPrimes,if l∣d1.gcd d2 then 1/(SelbergSieve.á s) l*(s.nu d1*w d1)*(s.nu d2*w d2)else 0));·apply É rfl;intro d1 CR;apply É rfl;intro d2 _;have Ap:d1.gcd d2∣s.prodPrimes:=Trans.trans (Δ d1 d2) (û CR);rw[SelbergSieve.bB s _ Ap,à];apply É rfl;intro l _;rw[dQ];apply P0 Iff.rfl _ rfl;ring
 trans(∑l∈ġ s.prodPrimes,∑d1∈ġ s.prodPrimes,∑d2∈ġ s.prodPrimes,if l∣č d1 d2 then 1/SelbergSieve.á s l*(s.nu d1*w d1)*(s.nu d2*w d2)else 0);·apply symm;rw[İ,É rfl];intro d1 _;rw[İ]
 apply É rfl;intro l _;rw[sq,ř,à,É rfl];intro d1 _;rw[à,à,É rfl];intro d2 _;rw[BF,dQ];apply P0 (Nat.dvd_gcd_iff) _ rfl;ring
end SelbergSieve
noncomputable section
open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega
open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
namespace SelbergSieve
variable(s:SelbergSieve)
@[simp]def _root_.SelbergSieve.å:ℝ:=∑l∈ġ s.prodPrimes,if l^2≤(Đ (self:=s))then(SelbergSieve.á (ç (self:=s))) l else 0
lemma _root_.SelbergSieve.ϧ:0<(SelbergSieve.å s):=by
 dsimp only[SelbergSieve.å];rw[←ď];apply sum_pos;·intro l hl;rw[Æ,ķ]at hl;·apply SelbergSieve.Ţ _ _ (hl.1.1)
 ·simp_rw[Finset.Nonempty,Æ];use 1;constructor;·apply one_mem_divisors.mpr bm
  rw[ϔ,vb];exact s.one_le_level
lemma _root_.SelbergSieve.gf:(SelbergSieve.å s)≠0:=by apply _root_.ne_of_gt;exact s.ϧ
lemma _root_.SelbergSieve.gT:0≤(SelbergSieve.å s):=_root_.le_of_lt s.ϧ
def _root_.SelbergSieve.ø:ℕ→ℝ:=fun d=>if d∣s.prodPrimes then(s.nu d)⁻¹*(SelbergSieve.á (ç (self:=s))) d*μ d*(SelbergSieve.å s)⁻¹*∑m∈ġ s.prodPrimes,if(d*m)^2≤(Đ (self:=s))∧m.Coprime d then(SelbergSieve.á (ç (self:=s))) m else 0 else 0
lemma _root_.SelbergSieve.dY{d:ℕ}(hd:¬d∣s.prodPrimes):(SelbergSieve.ø s) d=0:=by rw[SelbergSieve.ø,κ hd]
lemma _root_.SelbergSieve.iS(d:ℕ)(hd:¬d^2≤(Đ (self:=s))):(SelbergSieve.ø s) d=0:=by
 dsimp only[SelbergSieve.ø];split_ifs with h
 ·rw[mul_eq_zero_of_right _];apply Ō;refine fun m hm=>κ ?_;intro hyp;have:(d^2:ℝ)≤(d*m)^2:=by norm_cast;refine yP ?h 2;exact Nat.le_mul_of_pos_right _ (vj hm)
  linarith[hyp.1]
 ·rfl
lemma _root_.SelbergSieve.fx(d:ℕ)(tR:d∣s.prodPrimes):0≤(SelbergSieve.ø s) d*μ d:=by
 dsimp only[SelbergSieve.ø];rw[ŉ tR,ŏ];trans((μ d:ℝ)^2*(s.nu d)⁻¹*(SelbergSieve.á (ç (self:=s))) d*(SelbergSieve.å s)⁻¹*∑m∈ġ s.prodPrimes,if(d*m)^2≤(Đ (self:=s))∧Û m d then(SelbergSieve.á (ç (self:=s))) m else 0);swap;·apply cJ;ring
 refine Ř (bi (Ř (Ř ?_ ?_) ?_) ?_) ?_;·apply ÿ
 ·rw[gu];exact fY<|Ϟ tR
 ·exact fY<|SelbergSieve.Ţ _ d tR
 ·exact s.gT
 apply ĝ;intro m hm;split_ifs with h;·exact fY<|SelbergSieve.Ţ _ m (û hm)
 ·rfl
lemma _root_.SelbergSieve.jF(k n:ℕ){f:ℕ→ℝ}(h:∀l,l∣n→¬k∣l→f l=0):∑l∈n.divisors,f l=∑m∈n.divisors,if k*m∣n then f (k*m)else 0:=by
 by_cases hn:n=0;·simp[hn]
 by_cases OD:k∣n;swap
 ·rw[Ō,Ō];·rintro m _;rw[κ];rintro h;apply OD;exact(BG k m).trans h
  ·intro l hl;apply h l (û hl);apply fun x0=>OD<|x0.trans (û hl)
 trans(∑l∈n.divisors,∑m∈n.divisors,if l=k*m then f l else 0)
 ·rw[É rfl];intro l hl;by_cases x0:k∣l;swap;·rw[h l (û hl) x0,Ō];intro m _;rw[ite_id]
  rw[m3 (l/k)];·rw[ŉ];rw[ĉ x0]
  ·intro m _ Op;apply κ;revert Op;contrapose!;intro OB;rw[OB,ak,Nat.mul_div_cancel];apply xq OD (b0 hn)
  ·contrapose!;intro _;rw[ķ];exact⟨Trans.trans (Br x0) (û hl),hn⟩
 ·rw[İ,É rfl];intro m _;split_ifs with ix;·rw[gz];simp only[ķ,ix,lS,hn,not_false_eq_true,and_self]
  ·apply Ō;intro l hl;apply κ;rintro rfl;simp only[ķ,lS]at hl;exact ix hl.1
lemma _root_.SelbergSieve.gd(d:ℕ):s.nu d*(SelbergSieve.ø s) d=(SelbergSieve.å s)⁻¹*μ d*∑l∈ġ s.prodPrimes,if d∣l∧l^2≤(Đ (self:=s))then(SelbergSieve.á (ç (self:=s))) l else 0:=by
 by_cases o0:d∣s.prodPrimes;swap
 ·dsimp only[SelbergSieve.ø];rw[κ o0];rw[Ō];·ring
  intro l hl;rw[ķ]at hl;rw[κ];push Not;intro h;exfalso;exact o0 (dvd_trans h hl.left)
 dsimp only[SelbergSieve.ø];rw[ŉ o0];repeat rw[à]
 apply symm;rw[SelbergSieve.jF d s.prodPrimes]
 ·apply É rfl;intro m hm;rw[dQ,←n0,dQ,dQ];apply kJ _ _ fun _=>rfl
  ·rw[il];constructor;·intro h;push_cast at h;exact⟨h.2.2,cB<|Ň h.1 s.prodPrimes_squarefree⟩
   ·intro h;push_cast;exact⟨m2 h.2 o0 (û hm),BG d m,h.1⟩
  ·intro h;trans((s.nu d)⁻¹*(s.nu d)*(SelbergSieve.á (ç (self:=s))) d*μ d/(SelbergSieve.å s)*(SelbergSieve.á (ç (self:=s))) m);·rw[ig (nu_ne_zero o0),(SelbergSieve.bT _).map_mul_of_coprime<|il.mp h.2];ring
   ring
 ·intro l _ Lj;rw[κ,aP];push Not;intro h;contradiction
lemma _root_.SelbergSieve.eZ(l:ℕ)(hl:l∈ġ s.prodPrimes):(∑d∈ġ s.prodPrimes,if l∣d then s.nu d*(SelbergSieve.ø s) d else 0)=if l^2≤(Đ (self:=s))then(SelbergSieve.á (ç (self:=s))) l*μ l*(SelbergSieve.å s)⁻¹else 0:=by
 calc(∑d∈ġ s.prodPrimes,if l∣d then s.nu d*(SelbergSieve.ø s) d else 0)=∑d∈ġ s.prodPrimes,∑k∈ġ s.prodPrimes,if l∣d∧d∣k∧k^2≤(Đ (self:=s))then(SelbergSieve.á (ç (self:=s))) k*(SelbergSieve.å s)⁻¹*(μ d:ℝ)else 0:=by apply É rfl;intro d _;rw[SelbergSieve.gd,←boole_mul,à,à];apply É rfl;intro k _;rw[dQ,BF];apply kJ Iff.rfl _ (fun _=>rfl);intro _;ring
 _=∑k∈ġ s.prodPrimes,if k^2≤(Đ (self:=s))then(∑d∈ġ s.prodPrimes,if l∣d∧d∣k then(μ d:ℝ)else 0)*(SelbergSieve.á (ç (self:=s))) k*(SelbergSieve.å s)⁻¹else 0:=by
  rw[İ];apply É rfl;intro k _;apply symm;rw[←boole_mul,ř,ř,à,É rfl];intro d _;rw[fj,fj,fj,ŀ,←n0];apply kJ _ _ (fun _=>rfl);·tauto
  intro _;ring
 _=if l^2≤(Đ (self:=s))then(SelbergSieve.á (ç (self:=s))) l*μ l*(SelbergSieve.å s)⁻¹else 0:=by
  rw[←gz (ġ s.prodPrimes) l (fun _=>if l^2≤(Đ (self:=s))then(SelbergSieve.á (ç (self:=s))) l*μ l*(SelbergSieve.å s)⁻¹else 0) hl];apply É rfl;intro k hk;rw[Aux.ej s.prodPrimes_squarefree l _ (û hk),←n0,fj,fj,←n0];apply kJ _ _ fun _=>rfl;·rw[P3,I5];apply and_congr_right;intro aD;rw[aD]
  ·intro h;rw[h.1];ring
def _root_.SelbergSieve.aF:ℕ→ℝ:=SelbergSieve.ϝ (SelbergSieve.ø s)
lemma _root_.SelbergSieve.jt:(SelbergSieve.ø s) 1=1:=by dsimp only[SelbergSieve.ø];rw[ŉ (one_dvd s.prodPrimes),s.nu_mult.left,(SelbergSieve.bT _).map_one];simp only[inv_one,ϳ,isUnit_one,IsUnit.squarefree,moebius_apply_of_squarefree,cardFactors_one,_root_.pow_zero,Mq,SelbergSieve.å,ŀ,coprime_one_right_eq_true,P2,ϔ];rw[ig];convert! s.gf
lemma _root_.SelbergSieve.jw(d:ℕ)(hd:¬d≤(Đ (self:=s))):(SelbergSieve.aF s) d=0:=by apply SelbergSieve.ek _ (Đ (self:=s)) _ d hd;apply s.iS
def _root_.SelbergSieve.nL:SelbergSieve.UpperBoundSieve:=⟨(SelbergSieve.aF s),SelbergSieve.gR (SelbergSieve.ø s) (s.jt)⟩
lemma _root_.SelbergSieve.gX:sS (s:=s.toBoundingSieve) (SelbergSieve.aF s)=∑l∈ġ s.prodPrimes,1/(SelbergSieve.á (ç (self:=s))) l*(∑d∈ġ s.prodPrimes,if l∣d then s.nu d*(SelbergSieve.ø s) d else 0)^2:=by apply SelbergSieve.cI
lemma _root_.SelbergSieve.fw:sS (s:=s.toBoundingSieve) (SelbergSieve.aF s)=(SelbergSieve.å s)⁻¹:=by
 rw[SelbergSieve.gX];trans(∑l∈ġ s.prodPrimes,(if l^2≤(Đ (self:=s))then(SelbergSieve.á (ç (self:=s))) l*((SelbergSieve.å s)⁻¹)^2 else 0))
 ·apply É rfl;intro l hl;rw[s.eZ l hl,ite_pow,De U8,dQ];apply P0 Iff.rfl _ rfl;trans(1/(SelbergSieve.á (ç (self:=s))) l*(SelbergSieve.á (ç (self:=s))) l*(SelbergSieve.á (ç (self:=s))) l*(μ l:ℝ)^2*((SelbergSieve.å s)⁻¹)^2);·ring
  norm_cast;rw[tf<|qn hl];rw[one_div_mul_cancel<|_root_.ne_of_gt<|SelbergSieve.Ţ _ l<|û hl];ring
 conv=>{lhs;congr;{skip};{ext i;rw[←fj]}};dsimp only[SelbergSieve.å];rw[←ř,sq,←ŏ,ia];·ring
 ·apply _root_.ne_of_gt;apply SelbergSieve.ϧ
lemma _root_.SelbergSieve.fF{k d m:ℕ}(x1:k∣d)(SR:Û m d)(hk:k≠0):k=d.gcd (k*m):=by
 obtain⟨r,hr⟩:=x1;have J6:r∣d:=by use k;rw[ak];exact hr
 apply symm;rw[hr,DA,PW hk,Nat.gcd_comm];apply sl J6 SR
lemma _root_.SelbergSieve.u0{k m d:ℕ}(x1:k∣d)(hk:k∈ġ s.prodPrimes)(hm:m∈ġ s.prodPrimes):k*m∣s.prodPrimes∧k=č d (k*m)∧(k*m)^2≤(Đ (self:=s))↔(k*m)^2≤(Đ (self:=s))∧Û m d:=by
 constructor
 ·intro h;constructor;·exact h.2.2
  ·obtain⟨r,hr⟩:=x1;rw[hr,DA,I5,PW (by rintro rfl;simp at hk⊢)]at h;rw[hr,il];apply sL;·apply cB<|Ň h.1 s.prodPrimes_squarefree
   ·exact h.2.1
 ·intro h;constructor
  ·apply m2;·rw[il];exact sl x1 h.2
   ·exact û hk
   ·exact û hm
  constructor;·exact SelbergSieve.fF x1 h.2 (by rintro rfl;simp at hk⊢)
  ·exact h.1
lemma _root_.SelbergSieve.jx{d:ℕ}(tR:d∣s.prodPrimes):(SelbergSieve.å s)≥(SelbergSieve.ø s) d*↑(μ d)*(SelbergSieve.å s):=by
 calc _=(∑k∈ġ s.prodPrimes,∑l∈ġ s.prodPrimes,if k=d.gcd l∧l^2≤(Đ (self:=s))then(SelbergSieve.á (ç (self:=s))) l else 0):=by dsimp only[SelbergSieve.å];rw[İ,É rfl];intro l _;simp_rw[n0];rw[gz];·rw[ķ];exact⟨(Δ d l).trans (tR),bm⟩
 _=(∑k∈ġ s.prodPrimes,if k∣d then(SelbergSieve.á (ç (self:=s))) k*∑m∈ġ s.prodPrimes,if(k*m)^2≤(Đ (self:=s))∧m.Coprime d then(SelbergSieve.á (ç (self:=s))) m else 0 else 0):=by
  apply É rfl;intro k hk;rw[à];split_ifs with x1;swap;·rw[Ō];intro l _;rw[κ];push Not;intro h;exfalso;rw[h]at x1;exact x1<|Δ d l
  rw[SelbergSieve.jF k s.prodPrimes,É rfl]
  ·intro m hm;rw[dQ,←n0];apply kJ _ _ fun _=>rfl;·exact_mod_cast s.u0 x1 hk hm
   ·intro h;apply(SelbergSieve.bT _).map_mul_of_coprime;rw[gcd_comm];apply h.2.coprime_dvd_right x1
  ·intro l _ x0;apply κ;push Not;intro h;exfalso;rw[h]at x0;exact x0 (bt d l)
 _≥(∑k∈ġ s.prodPrimes,if k∣d then(SelbergSieve.á (ç (self:=s))) k*∑m∈ġ s.prodPrimes,if(d*m)^2≤(Đ (self:=s))∧m.Coprime d then(SelbergSieve.á (ç (self:=s))) m else 0 else 0):=by
  apply Ò;intro k _;split_ifs with x1;swap;·rfl
  apply ĸ ϫ _ _ (fY<|SelbergSieve.Ţ _ k<|x1.trans tR)
  ·apply Ò;intro m hm;split_ifs with h h' h';·rfl
   ·exfalso;apply h';refine⟨?_,h.2⟩
    ·trans((d*m)^2:ℝ);·norm_cast;gcongr;refine ũ ?_ x1;apply b0;apply Ba bm tR
     exact h.1
   ·refine fY<|SelbergSieve.Ţ _ m<|û hm
   ·rfl
  apply ĝ;intro m hm;split_ifs;·apply fY<|SelbergSieve.Ţ _ m<|û hm
  ·rfl
 _=_:=by
  conv=>enter[1,2,k];rw[←fj]
  rw[←ř,SelbergSieve.cA _ tR];trans((SelbergSieve.å s)*(SelbergSieve.å s)⁻¹*(μ d:ℝ)^2*(s.nu d)⁻¹*(SelbergSieve.á (ç (self:=s))) d*(∑m∈ġ s.prodPrimes,if(d*m)^2≤(Đ (self:=s))∧Û m d then(SelbergSieve.á (ç (self:=s))) m else 0))
  ·rw[ia,←Int.cast_pow,tf];·ring
   ·exact Ň tR s.prodPrimes_squarefree
   ·exact _root_.ne_of_gt<|s.ϧ
  dsimp only[SelbergSieve.ø];rw[ŉ tR];ring
lemma _root_.SelbergSieve.d9(d:ℕ):|(SelbergSieve.ø s) d|≤1:=by
 by_cases tR:d∣s.prodPrimes;swap;·rw[s.dY tR];simp only[ň,Ds]
 have:1*(SelbergSieve.å s)≥(SelbergSieve.ø s) d*↑(μ d)*(SelbergSieve.å s):=by rw[ŀ];exact s.jx tR
 replace this:(SelbergSieve.ø s) d*μ d≤1:=by apply le_of_mul_le_mul_of_pos_right this (s.ϧ)
 convert this using 1;rw[←Œ<|s.fx d tR,ii,←Int.cast_abs,abs_moebius_eq_one_of_squarefree<|(s.prodPrimes_squarefree.squarefree_of_dvd tR),Mq,ϳ]
lemma _root_.SelbergSieve.jS(n:ℕ)(hn:n∈ġ s.prodPrimes):|(SelbergSieve.aF s) n|≤(3:ℝ)^ω n:=by
 let f:ℕ→ℕ→ℝ:=fun x z:ℕ=>if n=x.lcm z then 1 else 0;dsimp only[SelbergSieve.aF,SelbergSieve.ϝ];calc|∑d1∈n.divisors,∑d2∈n.divisors,if n=d1.lcm d2 then(SelbergSieve.ø s) d1*(SelbergSieve.ø s) d2 else 0|≤∑d1∈n.divisors,|∑d2∈n.divisors,if n=d1.lcm d2 then(SelbergSieve.ø s) d1*(SelbergSieve.ø s) d2 else 0|:=?_
 _≤∑d1∈n.divisors,∑d2∈n.divisors,|if n=d1.lcm d2 then(SelbergSieve.ø s) d1*(SelbergSieve.ø s) d2 else 0|:=?_
 _≤∑d1∈n.divisors,∑d2∈n.divisors,f d1 d2:=?_
 _=(n.divisors×ˢn.divisors).sum fun p=>f p.fst p.snd:=?_
 _=Finset.card ((n.divisors×ˢn.divisors).filter fun p:ℕ×ℕ=>n=p.fst.lcm p.snd):=?_
 _=(3:ℕ)^ω n:=?_
 _=(3:ℝ)^ω n:=?_;·apply jN
 ·gcongr;apply jN
 ·gcongr with d1 _ d2;rw[apply_ite abs,Ds,ii];simp only[f];by_cases h:n=d1.lcm d2;·rw[ŉ h,ŉ h];apply mul_le_one₀ (s.d9 d1) (ln<|(SelbergSieve.ø s) d2) (s.d9 d2)
  rw[κ h,κ h]
 ·rw[←Finset.sum_product']
 ·rw[←ď,ļ,smul_one_eq_cast]
 ·norm_cast;simp[←card_pair_lcm_eq (qn hn),I5]
 norm_num
lemma _root_.SelbergSieve.fS:Qb (s:=s.toBoundingSieve) (SelbergSieve.aF s)≤∑d∈ġ s.prodPrimes,if(d:ℝ)≤(Đ (self:=s))then(3:ℝ)^ω d*|s.rem d|else 0:=by
 dsimp only[Qb];gcongr with d hd;split_ifs with h
 ·apply ĸ _ ϫ (ln<|s.rem d) (gr _<|ω d);·apply s.jS d hd
  ·norm_num
 ·rw[s.jw d h,Ds,ă]
lemma _root_.SelbergSieve.jR:a4 (s:=s.toBoundingSieve)≤ s.totalMass/(SelbergSieve.å s)+∑d∈ġ s.prodPrimes,if(d:ℝ)≤(Đ (self:=s))then(3:ℝ)^ω d*|s.rem d|else 0:=by
 let jO:=SelbergSieve.nL s;calc a4≤ s.totalMass*sS jO+Qb jO:=SelbergSieve.bL _ jO
 _≤_:=?_;gcongr;·erw[s.fw,aw]
 ·apply s.fS
end SelbergSieve
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta ArithmeticFunction.omega
open BoundingSieve SelbergSieve
noncomputable section
namespace Sieve
lemma _root_.Sieve.fe(s:Finset ℕ)(h:∀p∈s,p.Prime):í (∏p∈s,p):=by
 refine Iff.mpr pe ?_;intro p hp;by_contra o0;by_cases N':p∈s;·rw[←Finset.mul_prod_erase (a:=p) (h:=N'),mul_dvd_mul_iff_left (Ui hp)]at o0;obtain⟨q,hq⟩:=hp.prime.exists_mem_finset_dvd o0;rw[gK]at hq;exact hq.1.1<|symm<|(Ķ hp (h q hq.1.2)).mp hq.2
 ·have:p∣∏p∈s,p:=Trans.trans (Rt p p) o0;obtain⟨q,hq⟩:=hp.prime.exists_mem_finset_dvd this;have aD:p=q:=by rw[←Ķ hp (h q hq.1)];exact hq.2
  rw[aD]at N';exact N' hq.1
lemma _root_.Sieve.cg(n:ℕ):í (fg n):=by apply Sieve.fe;simp_rw[Æ];exact fun _ h=>h.2
lemma _root_.Sieve.bu(n p:ℕ)(hp:p.Prime):p∣fg n↔p≤n:=by
 unfold fg;constructor;·intro h;obtain⟨q,hq⟩:∃i,i∈te Ü (õ (n+1))∧p∣i:=hp.prime.exists_mem_finset_dvd h;rw[Æ,ċ]at hq;rw[prime_dvd_prime_iff_eq (xr hp) (xr hq.1.2)]at hq;rw[hq.2];exact m0.mp hq.1.1
 ·intro h;apply um;rw[Æ,ċ];exact⟨m0.mpr h,hp⟩
lemma _root_.Sieve.pq(s:SelbergSieve)(hw:∀i∈s.support,s.weights i=1)(z:ℝ)(hz:1≤z)(hP:s.prodPrimes=fg (eN z)):a4 (s:=s.toBoundingSieve)=(s.support.filter (fun d=>∀p:ℕ,p.Prime→p≤z→¬p∣d)).card:=by
 dsimp only[a4];rw[Finset.card_eq_sum_ones,←ď,qz];apply É
 ·rw[hP];ext d;constructor
  ·intro hd;rw[Æ]at*;constructor;·exact hd.1
   ·intro p tG QB;rw[←Uj tG];apply cM _ hd.2;rw[Sieve.bu _ _ tG];apply aW QB
  ·intro h;rw[Æ]at*;constructor;·exact h.1
   refine Bs ?_;intro p hp;erw[Sieve.bu _ _ hp];intro QB;apply h.2 p hp;trans↑(eN z);·norm_cast
   ·apply Ċ;linarith only[hz]
 simp_rw[ϔ];intro x hx;simp only[Æ]at hx;apply hw x hx.1
lemma _root_.Sieve.iT(P:ℕ){s:Finset ℕ}(h:∀p∈s,p∣P)(h':∀p∈s,p.Prime):∏p∈s,p∣P:=by simp_rw[Jc]at h';apply ul _ h' h
end Sieve
end
end
end
end
lemma lB(M:ℕ)(hM:1≤M):∑n∈Ã 2 M,2/(((n:ℝ)-1)^2)≤4-4/(M:ℝ):=by
 induction M,hM using sc with
 |base=>rw[wI (by omega)];norm_num
 |succ M hM ih=>
  rw[Finset.sum_Icc_succ_top (by omega:2≤M+1)];have UX:(1:ℝ)≤(M:ℝ):=by exact_mod_cast hM
  have HO:(0:ℝ)<(M:ℝ):=by linarith
  have Q5:(0:ℝ)<(M:ℝ)+1:=by linarith
  have By:2/((M:ℝ))^2≤4/(M:ℝ)-4/((M:ℝ)+1):=by rw[Dp _ _ HO.ne' Q5.ne'];rw[ģ (by positivity) (by positivity)];nlinarith[ÿ ((M:ℝ)-1)]
  push_cast;have e1:(M:ℝ)+1-1=(M:ℝ):=by ring
  rw[e1];linarith[ih]
def Ĭ(p:ℕ):ℝ:=(2*(p:ℝ)-1)/((p:ℝ)-1)^2
lemma eC{p:ℕ}(hp:2≤p):0≤Ĭ p:=by
 have h2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp
 unfold Ĭ;apply bi;·linarith
 ·positivity
lemma cw(P:Finset ℕ)(g:ℕ→ℝ):∏p∈P,(1+g p)=∑S∈P.powerset,∏p∈S,g p:=by
 classical
  calc∏p∈P,(1+g p)=∏p∈P,(g p+1):=aN rfl fun p _=>Dr 1 (g p)
  _=∑S∈P.powerset,(∏p∈S,g p)*∏p∈P\S,1:=Finset.prod_add _ _ _
  _=∑S∈P.powerset,∏p∈S,g p:=by simp
lemma c8{h:ℕ}(hh:1≤h):((h:ℝ)/(ľ h))^2=∏p∈h.primeFactors,(1+Ĭ p):=by
 have FW:0<ľ h:=mZ.mpr (by omega);have NB:(0:ℝ)<(ľ h:ℝ):=by exact_mod_cast FW
 have uT:∀p∈h.primeFactors,(2:ℝ)≤(p:ℝ):=fun p hp=>by exact_mod_cast(ù hp).two_le
 have zM:(0:ℝ)<∏p∈h.primeFactors,((p:ℝ)-1):=by apply qW;intro p hp;have:=uT p hp;linarith
 have KQ:(ľ h:ℝ)*∏p∈h.primeFactors,(p:ℝ)=(h:ℝ)*∏p∈h.primeFactors,((p:ℝ)-1):=by
  have dt:∏p∈h.primeFactors,((p:ℝ)-1)=((∏p∈h.primeFactors,(p-1):ℕ):ℝ):=by push_cast;refine aN rfl fun p hp=>?_;rw[Nat.cast_pred (ù hp).pos]
  have Hu:∏p∈h.primeFactors,(p:ℝ)=((∏p∈h.primeFactors,p:ℕ):ℝ):=by push_cast;rfl
  rw[dt,Hu];exact_mod_cast pW (Uh (R:=ℝ)) (Nat.totient_mul_prod_primeFactors h)
 have nN:(h:ℝ)/(ľ h:ℝ)=∏p∈h.primeFactors,((p:ℝ)/((p:ℝ)-1)):=by rw[fn];rw[P1 NB.ne' zM.ne'];linear_combination-KQ
 rw[nN,←qV];refine aN rfl fun p hp=>?_;have h2:=uT p hp;have mo:(p:ℝ)-1≠0:=by linarith
 unfold Ĭ;field_simp;ring
lemma jv(N:ℕ)(g:Finset ℕ→ℝ):∑h∈Ã 1 N,∑S∈h.primeFactors.powerset,g S=∑S∈((Ã 1 N).filter Ü).powerset,∑_h∈(Ã 1 N).filter (fun h=>(∏p∈S,p)∣h),g S:=by
 classical
  apply Finset.sum_comm';intro h S;simp only[Ç,ex,Æ];constructor
  ·rintro⟨⟨h1,h2⟩,hS⟩;refine⟨⟨⟨h1,h2⟩,?_⟩,?_⟩;·exact(Finset.prod_dvd_prod_of_subset S h.primeFactors (fun p=>p) hS).trans (uh h)
   ·intro p hp;have Cl:=hS hp;rw[Ă]at Cl;obtain⟨tG,MT,-⟩:=Cl;rw[Æ,Ç];exact⟨⟨tG.one_lt.le,(ũ (by omega) MT).trans h2⟩,tG⟩
  ·rintro⟨⟨⟨h1,h2⟩,ix⟩,hS⟩;refine⟨⟨h1,h2⟩,?_⟩;intro p hp;have Kh:=hS hp;rw[Æ]at Kh;rw[Ă];exact⟨Kh.2,dvd_trans (um (fun p=>p) hp) ix,by omega⟩
section
open Finset
lemma di{α β:Type*}[DecidableEq β]{s:Finset α}{t:Finset β}(e:α→β)(f:α→ℝ)(g:β→ℝ)(uL:∀a∈s,e a∈t)(we:sa e ↑s)(tw:∀a∈s,f a≤g (e a))(hg:∀b∈t,0≤g b):∑a∈s,f a≤∑b∈t,g b:=by
 calc∑a∈s,f a≤∑a∈s,g (e a):=Ò tw
 _=∑b∈s.image e,g b:=(ee we).symm
 _≤∑b∈t,g b:=Õ (Finset.image_subset_iff.mpr uL) (fun b hb _=>hg b hb)
lemma jK(m n q:ℕ):((Į n (n+q*m)).filter (fun a=>Û a m)).card=q*m.totient:=by
 induction q with
 |zero=>simp
 |succ k ih=>
  have Hx:((Į (n+k*m) (n+k*m+m)).filter (fun a=>Û a m)).card=m.totient:=by rw[show(te (fun a=>Û a m) (Į (n+k*m) (n+k*m+m)))=(te (fun x=>Û m x) (Į (n+k*m) (n+k*m+m)))from ey (fun x _=>il)];exact Nat.filter_coprime_Ico_eq_totient m (n+k*m)
  have k4:n+(k+1)*m=(n+k*m)+m:=by ring
  rw[k4,←Finset.Ico_union_Ico_eq_Ico (a:=n) (b:=n+k*m) (c:=n+k*m+m) (by omega) (by omega),Finset.filter_union,qE (qD (Finset.Ico_disjoint_Ico_consecutive _ _ _)),ih,Hx];ring
lemma pG(m:ℕ)(hm:0< m)(n L:ℕ):((Į n (n+L)).filter (fun a=>Û a m)).card≤(L/m+1)*m.totient:=by
 have hL:L<(L/m+1)*m:=by
  have h1:=sK L m;have h2:L%m< m:=t5 L hm;calc L=m*(L/m)+L%m:=h1.symm
  _< m*(L/m)+m:=by omega
  _=(L/m+1)*m:=by ring
 have ϰ:Į n (n+L)⊆Į n (n+(L/m+1)*m):=Finset.Ico_subset_Ico ϫ (by omega);exact le_of_le_of_eq (Ū (sd _ ϰ)) (jK m n (L/m+1))
lemma pH(m v:ℕ):(v/m)*m.totient≤((æ v (2*v)).filter (fun a=>Û a m)).card:=by
 have ϰ:Į (v+1) (v+1+(v/m)*m)⊆æ v (2*v):=by intro a ha;simp only[aO]at ha;simp only[ĩ];have:=Nat.div_mul_le_self v m;omega
 calc(v/m)*m.totient=((Į (v+1) (v+1+(v/m)*m)).filter (fun a=>Û a m)).card:=(jK m (v+1) (v/m)).symm
 _≤_:=Ū (sd _ ϰ)
lemma lJ(A c:ℕ)(hc:0<c):2*A/c≤2*(A/c)+1:=by rw[T2,Nat.add_div hc];split<;>omega
lemma o8(m:ℕ)(hm:0< m)(v p:ℕ)(hp:0<p):((æ v (2*v)).filter (fun a=>p*p∣a∧Û a m)).card≤(v/(p*p)/m+2)*m.totient:=by
 set c:=p*p with Lv;have QV:0<c:=kR hp hp;have gZ:v/c≤2*v/c:=ep (by omega);have mx:((æ v (2*v)).filter (fun a=>c∣a∧Û a m)).card≤((æ (v/c) (2*v/c)).filter (fun b=>Û b m)).card:=by
  apply it (fun a=>a/c)
  ·intro a ha;simp only[ah,Æ,ĩ]at ha⊢;obtain⟨⟨NU,HE⟩,ix,d0⟩:=ha;refine⟨⟨?_,ep HE⟩,?_⟩;·rw[Nat.div_lt_iff_lt_mul QV,b6 ix];exact NU
   ·exact cM ⟨c,(b6 ix).symm⟩ d0
  ·intro L7 hW L6 h₂ aD;simp only[ah,Æ,ĩ]at hW h₂;have PH:c*(L7/c)=L7:=ĉ hW.2.1;have PG:c*(L6/c)=L6:=ĉ h₂.2.1;simp only at aD;rw[←PH,←PG,aD]
 have HR:æ (v/c) (2*v/c)=Į (v/c+1) ((v/c+1)+(2*v/c-v/c)):=by ext y;simp only[ĩ,aO];omega
 have h2:((æ (v/c) (2*v/c)).filter (fun b=>Û b m)).card≤((2*v/c-v/c)/m+1)*m.totient:=by rw[HR];exact pG m hm _ _
 have h3:(2*v/c-v/c)/m+1≤v/c/m+2:=by
  have Ac:2*v/c-v/c≤v/c+1:=by have:=lJ v c QV;omega
  have:(2*v/c-v/c)/m≤(v/c+1)/m:=ep Ac;have h4:(v/c+1)/m≤(v/c+m)/m:=ep (by omega);rw[Nat.add_div_right _ hm]at h4;omega
 calc((æ v (2*v)).filter (fun a=>c∣a∧Û a m)).card≤((2*v/c-v/c)/m+1)*m.totient:=Ŀ mx h2
 _≤(v/c/m+2)*m.totient:=Nat.mul_le_mul_right _ h3
lemma ir(B:ℕ)(f:ℕ→ℝ)(UP:0≤f B):∑i∈õ B,(f i-f (i+1))≤f 0:=by rw[Finset.sum_range_sub' f B];linarith
lemma o6(x:ℝ)(hx:0≤x):1/((x+3)*(x+3))≤1/(x+2)-1/(x+1+2):=by
 have h1:(0:ℝ)<x+2:=by linarith
 have h2:(0:ℝ)<x+3:=by linarith
 have By:1/(x+2)-1/(x+1+2)=1/((x+2)*(x+3)):=by rw[show x+1+2=x+3 by ring];field_simp;ring
 rw[By];apply đ;·positivity
 ·nlinarith
lemma o5(x:ℝ)(hx:0≤x):1/((2*x+3)*(2*x+3))≤1/(4*(x+1))-1/(4*(x+1+1)):=by
 have By:1/(4*(x+1))-1/(4*(x+1+1))=1/(4*((x+1)*(x+2))):=by rw[show x+1+1=x+2 by ring];field_simp;ring
 rw[By];apply đ;·positivity
 ·nlinarith
lemma f3(Q:Finset ℕ)(hQ:∀g∈Q,3≤g):∑g∈Q,(1:ℝ)/((g:ℝ)*g)≤1/2:=by
 set B:=Q.sup id+1 with hB;set F:ℕ→ℝ:=fun i=>(1:ℝ)/((i:ℝ)+2)with hF;have wm:∑g∈Q,(1:ℝ)/((g:ℝ)*g)≤∑i∈õ B,(F i-F (i+1)):=by
  apply di (fun g=>g-3);·intro g hg;simp only[ċ];have:=td (f:=id) hg;simp only[id_eq]at this;omega
  ·intro H9 hW H8 h₂ aD;simp only[ah]at hW h₂;have:=hQ H9 hW;have:=hQ H8 h₂;simp only at aD;omega
  ·intro g hg;obtain⟨d,rfl⟩:∃d,g=d+3:=⟨g-3,by have:=hQ g hg;omega⟩;simp only[dp,hF];push_cast;exact o6 (d:ℝ) (Č d)
  ·intro b _;simp only[hF,an];apply đ;·positivity
   ·push_cast;linarith
 have Hi:∑i∈õ B,(F i-F (i+1))≤F 0:=ir B F (by simp only[hF];positivity);have Pn:F 0=1/2:=by simp only[hF];norm_num
 exact wm.trans (Hi.trans Pn.le)
lemma f2(Q:Finset ℕ)(hQ:∀g∈Q,3≤g∧g%2=1):∑g∈Q,(1:ℝ)/((g:ℝ)*g)≤1/4:=by
 set B:=Q.sup id+1 with hB;set F:ℕ→ℝ:=fun i=>(1:ℝ)/(4*((i:ℝ)+1))with hF;have wm:∑g∈Q,(1:ℝ)/((g:ℝ)*g)≤∑i∈õ B,(F i-F (i+1)):=by
  apply di (fun g=>(g-3)/2);·intro g hg;simp only[ċ];have:=td (f:=id) hg;simp only[id_eq]at this;omega
  ·intro H9 hW H8 h₂ aD;simp only[ah]at hW h₂;have:=hQ H9 hW;have:=hQ H8 h₂;simp only at aD;omega
  ·intro g hg;obtain⟨d,rfl⟩:∃d,g=2*d+3:=⟨(g-3)/2,by have:=hQ g hg;omega⟩;have OL:(2*d+3-3)/2=d:=by omega
   rw[OL];simp only[hF];push_cast;exact o5 (d:ℝ) (Č d)
  ·intro b _;simp only[hF,an];apply đ;·positivity
   ·push_cast;linarith
 have Hi:∑i∈õ B,(F i-F (i+1))≤F 0:=ir B F (by simp only[hF];positivity);have Pn:F 0=1/4:=by simp only[hF];norm_num
 exact wm.trans (Hi.trans Pn.le)
lemma kD(P:Finset ℕ)(hP:∀p∈P,Ü p):∑p∈P,(1:ℝ)/((p:ℝ)*p)≤1/2:=by
 have Km:∀p∈P.erase 2,3≤p∧p%2=1:=by intro p hp;obtain⟨mo,Cl⟩:=gK.mp hp;have tF:=hP p Cl;have h1:p%2=1:=Na.mp (tF.odd_of_ne_two mo);have h2:=tF.two_le;omega
 by_cases h2:2∈P
 ·rw[←vr P _ h2];have Hg:=f2 _ Km;have tw:(1:ℝ)/(((2:ℕ):ℝ)*((2:ℕ):ℝ))=1/4:=by norm_num
  rw[tw];linarith
 ·have HA:∀p∈P,3≤p∧p%2=1:=fun p hp=>Km p (gK.mpr ⟨fun e=>h2 (e▸hp),hp⟩);have:=f2 P HA;linarith
lemma lK(Q:Finset ℕ)(hQ:∀g∈Q,2≤g):∑g∈Q,(1:ℝ)/((g:ℝ)*g)≤3/4:=by
 have KY:∀g∈Q.erase 2,3≤g:=by intro g hg;obtain⟨mo,hg'⟩:=gK.mp hg;have:=hQ g hg';omega
 by_cases h2:2∈Q
 ·rw[←vr Q _ h2];have Hg:=f3 _ KY;have tw:(1:ℝ)/(((2:ℕ):ℝ)*((2:ℕ):ℝ))=1/4:=by norm_num
  rw[tw];linarith
 ·have HA:∀g∈Q,3≤g:=fun g hg=>KY g (gK.mpr ⟨fun e=>h2 (e▸hg),hg⟩);have:=f3 Q HA;linarith
lemma nb(m v:ℕ):(æ v (2*v)).filter (fun a=>¬í a∧Û a m)⊆((Ã 2 (Ϯ (2*v))).filter Ü).biUnion (fun p=>(æ v (2*v)).filter (fun a=>p*p∣a∧Û a m)):=by intro a ha;simp only[Æ,ĩ]at ha;obtain⟨⟨NU,HE⟩,GO,d0⟩:=ha;rw[pe]at GO;push Not at GO;obtain⟨p,hp,MT⟩:=GO;have UF:p*p≤a:=ũ (by omega) MT;simp only[js,Æ,Ç,ĩ];exact⟨p,⟨⟨hp.two_le,Nb.mpr (by omega)⟩,hp⟩,⟨NU,HE⟩,MT,d0⟩
lemma o7(m v:ℕ)(hm:0< m):(((æ v (2*v)).filter (fun a=>¬í a∧Û a m)).card:ℝ)≤(v:ℝ)*m.totient/(2*m)+2*(Ϯ (2*v):ℝ)*m.totient:=by
 set P:=(Ã 2 (Ϯ (2*v))).filter Ü with LD;have MV:(0:ℝ)< m:=by exact_mod_cast hm
 have Hv:((æ v (2*v)).filter (fun a=>¬í a∧Û a m)).card≤∑p∈P,((æ v (2*v)).filter (fun a=>p*p∣a∧Û a m)).card:=Ŀ (Ū (nb m v)) Finset.card_biUnion_le;have fD:∀p∈P,(((æ v (2*v)).filter (fun a=>p*p∣a∧Û a m)).card:ℝ)≤(v:ℝ)*m.totient/m*(1/((p:ℝ)*p))+2*m.totient:=by
  intro p hp;have tF:Ü p:=(Æ.mp hp).2;have w2:0<p:=tF.pos;have UG:(0:ℝ)<p:=by exact_mod_cast w2
  have h1:=o8 m hm v p w2;have Rh:(((æ v (2*v)).filter (fun a=>p*p∣a∧Û a m)).card:ℝ)≤(((v/(p*p)/m:ℕ):ℝ)+2)*(m.totient:ℝ):=by exact_mod_cast h1
  have h2:((v/(p*p)/m:ℕ):ℝ)≤(v:ℝ)/((p:ℝ)*p*m):=by
   rw[Nat.div_div_eq_div_mul];calc((v/(p*p*m):ℕ):ℝ)≤(v:ℝ)/((p*p*m:ℕ):ℝ):=EA
   _=(v:ℝ)/((p:ℝ)*p*m):=by push_cast;ring
  calc(((æ v (2*v)).filter (fun a=>p*p∣a∧Û a m)).card:ℝ)≤(((v/(p*p)/m:ℕ):ℝ)+2)*(m.totient:ℝ):=Rh
  _≤((v:ℝ)/((p:ℝ)*p*m)+2)*(m.totient:ℝ):=Ï (by linarith) (by positivity)
  _=(v:ℝ)*m.totient/m*(1/((p:ℝ)*p))+2*m.totient:=by field_simp
 have HM:(P.card:ℝ)≤(Ϯ (2*v):ℝ):=by
  have h1:P.card≤(Ã 2 (Ϯ (2*v))).card:=Ū (vs _ _);rw[dn]at h1;have:P.card≤Ϯ (2*v):=by omega
  exact_mod_cast this
 have rs:=kD P (fun p hp=>(Æ.mp hp).2);calc(((æ v (2*v)).filter (fun a=>¬í a∧Û a m)).card:ℝ)≤∑p∈P,(((æ v (2*v)).filter (fun a=>p*p∣a∧Û a m)).card:ℝ):=by exact_mod_cast Hv
 _≤∑p∈P,((v:ℝ)*m.totient/m*(1/((p:ℝ)*p))+2*m.totient):=Ò fD
 _=(v:ℝ)*m.totient/m*(∑p∈P,1/((p:ℝ)*p))+P.card*(2*m.totient):=by rw[Ŕ,←à,ļ,ϖ]
 _≤(v:ℝ)*m.totient/m*(1/2)+(Ϯ (2*v):ℝ)*(2*m.totient):=by
  have rD:(0:ℝ)≤(v:ℝ)*m.totient/m:=by positivity
  have h1:=Å rs rD;have h2:=Ï HM (show(0:ℝ)≤2*m.totient by positivity);linarith
 _=(v:ℝ)*m.totient/(2*m)+2*(Ϯ (2*v):ℝ)*m.totient:=by ring
lemma ld(mR vR D s:ℝ)(hm:1≤ mR)(hv:256*mR^2≤vR)(hD:vR-mR≤D*mR)(hs:s≤Ø 2*Ø vR):vR/(4*mR)+vR/(2*mR)+2*s≤D:=by
 have yI:(0:ℝ)< mR:=by linarith
 have MH:(0:ℝ)≤vR:=by nlinarith
 set x:=Ø vR with hx;have JE:(0:ℝ)≤x:=Ě vR;have ID:x*x=vR:=jM MH;have NQ:16*mR≤x:=by rw[hx];rw[show vR=vR from rfl];refine(qe (by positivity) MH).mpr ?_;nlinarith
 have Gl:Ø 2≤3/2:=by nlinarith[ϴ (show(0:ℝ)≤2 by norm_num),Ě 2]
 have J1:s≤(3/2)*x:=by
  calc s≤Ø 2*x:=hs
  _≤(3/2)*x:=Ï Gl JE
 set u:=vR/(4*mR)with hu;have TR:4*x≤u:=by rw[hu,ń (by positivity)];nlinarith[Ř (an.mpr NQ) JE]
 have yD:(1:ℝ)≤x:=by nlinarith
 have e2:vR/(2*mR)=2*u:=by rw[hu];field_simp;ring
 have Q':4*u-1≤D:=by
  have h5:(vR-mR)/mR≤D:=(Ņ yI).mpr hD;have e4:(vR-mR)/mR=4*u-1:=by rw[hu];field_simp
  linarith[e4▸h5]
 have k4:1+2*s≤u:=by
  calc 1+2*s≤1+3*x:=by linarith
  _≤4*x:=by linarith
  _≤u:=TR
 linarith
lemma nU(m v:ℕ)(hm:1≤ m)(hv:256*m^2≤v):(v:ℝ)*m.totient/(4*m)≤(((æ v (2*v)).filter (fun a=>í a∧Û a m)).card:ℝ):=by
 have yI:0< m:=hm;have MV:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm
 have NB:0< m.totient:=mZ.mpr yI;have NA:(0:ℝ)<(m.totient:ℝ):=by exact_mod_cast NB
 have e1:(æ v (2*v)).filter (fun a=>í a∧Û a m)=((æ v (2*v)).filter (fun a=>Û a m)).filter í:=by rw[m5];exact ey (fun x _=>P3)
 have e2:(æ v (2*v)).filter (fun a=>¬í a∧Û a m)=((æ v (2*v)).filter (fun a=>Û a m)).filter (fun a=>¬í a):=by rw[m5];exact ey (fun x _=>P3)
 have zV:((æ v (2*v)).filter (fun a=>í a∧Û a m)).card+((æ v (2*v)).filter (fun a=>¬í a∧Û a m)).card=((æ v (2*v)).filter (fun a=>Û a m)).card:=by rw[e1,e2];exact m6 _
 have dt:(((æ v (2*v)).filter (fun a=>í a∧Û a m)).card:ℝ)=(((æ v (2*v)).filter (fun a=>Û a m)).card:ℝ)-(((æ v (2*v)).filter (fun a=>¬í a∧Û a m)).card:ℝ):=by have h:=pW (Uh:ℕ→ℝ) zV;push_cast at h;linarith
 have TL:((v/m:ℕ):ℝ)*(m.totient:ℝ)≤(((æ v (2*v)).filter (fun a=>Û a m)).card:ℝ):=by exact_mod_cast pH m v
 have Ty:=o7 m v yI;have TM:(v:ℝ)-m≤((v/m:ℕ):ℝ)*m:=by
  have h1:=sK v m;have h2:v%m< m:=t5 v yI;have h3:(m:ℝ)*((v/m:ℕ):ℝ)+((v%m:ℕ):ℝ)=(v:ℝ):=by exact_mod_cast h1
  have h4:((v%m:ℕ):ℝ)< m:=by exact_mod_cast h2
  nlinarith[ak ((v/m:ℕ):ℝ) ((m:ℕ):ℝ)]
 have J1:((Ϯ (2*v):ℕ):ℝ)≤Ø 2*Ø v:=by
  have h1:(Ϯ (2*v))^2≤2*v:=Mj (2*v);have h2:((Ϯ (2*v):ℕ):ℝ)≤Ø ((2*v:ℕ):ℝ):=by refine(qe (by positivity) (by positivity)).mpr ?_;exact_mod_cast h1
  have h3:Ø ((2*v:ℕ):ℝ)=Ø 2*Ø v:=by rw[show((2*v:ℕ):ℝ)=2*(v:ℝ)by push_cast;ring];exact co (by norm_num) _
  linarith[h3▸h2]
 have Sd:256*(m:ℝ)^2≤(v:ℝ):=by exact_mod_cast hv
 have Lq:=ld (m:ℝ) (v:ℝ) ((v/m:ℕ):ℝ) ((Ϯ (2*v):ℕ):ℝ) MV Sd TM J1;have bv:=Ï Lq NA.le;have r1:((v:ℝ)/(4*(m:ℝ))+(v:ℝ)/(2*(m:ℝ))+2*((Ϯ (2*v):ℕ):ℝ))*(m.totient:ℝ)=(v:ℝ)*m.totient/(4*m)+(v:ℝ)*m.totient/(2*m)+2*((Ϯ (2*v):ℕ):ℝ)*m.totient:=by ring
 linarith[bv,r1,dt,TL,Ty]
lemma lL(m j:ℕ)(hm:1≤ m)(hv:256*m^2≤2^j):(m.totient:ℝ)/(8*m)≤∑a∈(æ (2^j) (2^(j+1))).filter (fun a=>í a∧Û a m),(1:ℝ)/a:=by
 have MV:(0:ℝ)< m:=by exact_mod_cast hm
 have lH:(2:ℕ)^(j+1)=2*2^j:=by rw[pP];ring
 have jX:=nU m (2^j) hm hv;rw[show(2:ℕ)*2^j=2^(j+1)from lH.symm]at jX;have fD:∀a∈(æ (2^j) (2^(j+1))).filter (fun a=>í a∧Û a m),(1:ℝ)/((2^(j+1):ℕ):ℝ)≤(1:ℝ)/(a:ℝ):=by
  intro a ha;obtain⟨mu,-⟩:=Æ.mp ha;obtain⟨h1,h2⟩:=ĩ.mp mu;have rN:0<a:=by have:=ť (show 0<2 by norm_num) j;omega
  apply đ;·exact_mod_cast rN
  ·exact_mod_cast h2
 have h5:((((æ (2^j) (2^(j+1))).filter (fun a=>í a∧Û a m)).card:ℝ))*(1/((2^(j+1):ℕ):ℝ))≤∑a∈(æ (2^j) (2^(j+1))).filter (fun a=>í a∧Û a m),(1:ℝ)/a:=by rw[←ϖ,←ļ];exact Ò fD
 have aD:((2^j:ℕ):ℝ)*m.totient/(4*m)*(1/((2^(j+1):ℕ):ℝ))=(m.totient:ℝ)/(8*m):=by
  have c1:((2^j:ℕ):ℝ)=(2:ℝ)^j:=by push_cast;ring
  have c2:((2^(j+1):ℕ):ℝ)=2*(2:ℝ)^j:=by rw[lH];push_cast;ring
  rw[c1,c2];have mo:((2:ℝ))^j≠0:=by positivity
  have Kw:((m:ℕ):ℝ)≠0:=wz MV;field_simp;ring
 have h6:=Ï jX (show(0:ℝ)≤1/((2^(j+1):ℕ):ℝ)by positivity);calc(m.totient:ℝ)/(8*m)=((2^j:ℕ):ℝ)*m.totient/(4*m)*(1/((2^(j+1):ℕ):ℝ)):=aD.symm
 _≤_:=h6
 _≤_:=h5
lemma sA(m x:ℕ)(hm:1≤ m)(jV jU:ℕ)(hj:jV≤jU)(Nz:256*m^2≤2^jV)(hW:2^(jU+1)≤x):((jU-jV+1:ℕ):ℝ)*m.totient/(8*m)≤∑a∈(Ã 1 x).filter (fun a=>í a∧Û a m),(1:ℝ)/a:=by
 have kA:(↑(Ã jV jU):s8 ℕ).PairwiseDisjoint (fun j=>(æ (2^j) (2^(j+1))).filter (fun a=>í a∧Û a m)):=by
  have By:∀i' j':ℕ,i'<j'→jE ((æ (2^i') (2^(i'+1))).filter (fun a=>í a∧Û a m)) ((æ (2^j') (2^(j'+1))).filter (fun a=>í a∧Û a m)):=by
   intro i' j' UL;apply qD;rw[Finset.Ioc_disjoint_Ioc];calc min (2^(i'+1)) (2^(j'+1))≤2^(i'+1):=a7 _ _
   _≤2^j':=ϒ (by norm_num) (by omega)
   _≤ max (2^i') (2^j'):=aA _ _
  intro i _ j _ mo;rcases pT mo with h|h;·exact By i j h
  ·exact(By j i h).symm
 have ϰ:(Ã jV jU).biUnion (fun j=>(æ (2^j) (2^(j+1))).filter (fun a=>í a∧Û a m))⊆(Ã 1 x).filter (fun a=>í a∧Û a m):=by
  intro a ha;simp only[js,Æ,ĩ,Ç]at ha⊢;obtain⟨j,⟨_,SZ⟩,⟨UK,Ti⟩,Gy⟩:=ha;refine⟨⟨?_,?_⟩,Gy⟩;·have:=ť (show 0<2 by norm_num) j;omega
  ·calc a≤2^(j+1):=Ti
   _≤2^(jU+1):=ϒ (by norm_num) (by omega)
   _≤x:=hW
 calc((jU-jV+1:ℕ):ℝ)*m.totient/(8*m)=∑_j∈Ã jV jU,(m.totient:ℝ)/(8*m):=by rw[ļ,ϖ,dn,show jU+1-jV=jU-jV+1 from by omega];ring
 _≤∑j∈Ã jV jU,∑a∈(æ (2^j) (2^(j+1))).filter (fun a=>í a∧Û a m),(1:ℝ)/a:=by apply Ò;intro j KS;have S0:jV≤j:=(Ç.mp KS).1;exact lL m j hm (Ŀ Nz (ϒ (by norm_num) S0))
 _=∑a∈(Ã jV jU).biUnion (fun j=>(æ (2^j) (2^(j+1))).filter (fun a=>í a∧Û a m)),(1:ℝ)/a:=(xv kA).symm
 _≤∑a∈(Ã 1 x).filter (fun a=>í a∧Û a m),(1:ℝ)/a:=by apply Õ ϰ;intro a _ _;positivity
lemma na(m x w:ℕ)(ID:x*x≤w):∑q∈(((Ã 1 x).filter (fun a=>í a∧Û a m))×ˢ((Ã 1 x).filter (fun a=>í a∧Û a m))).filter (fun q=>Û q.1 q.2),(1:ℝ)/((q.1:ℝ)*q.2)≤∑ϲ∈(Ã 1 w).filter (fun ϲ=>í ϲ∧Û ϲ m),(2:ℝ)^(ϲ.primeFactors.card)/ϲ:=by
 classical
  set T:=(Ã 1 x).filter (fun a=>í a∧Û a m)with hT;set Q:=(T×ˢT).filter (fun q:ℕ×ℕ=>Û q.1 q.2)with hQ;have mu:∀q∈Q,(1≤q.1∧q.1≤x∧í q.1∧Û q.1 m)∧(1≤q.2∧q.2≤x∧í q.2∧Û q.2 m)∧Û q.1 q.2:=by intro q hq;simp only[hQ,hT,Æ,c0,Ç]at hq;tauto
  have G7:Q.image (fun q:ℕ×ℕ=>q.1*q.2)⊆(Ã 1 w).filter (fun ϲ=>í ϲ∧Û ϲ m):=by
   intro ϲ oP;obtain⟨q,hq,rfl⟩:=bG.mp oP;obtain⟨⟨BD,M5,A5,Py⟩,⟨L0,Ps,H1,LX⟩,M6⟩:=mu q hq;simp only[Æ,Ç];refine⟨⟨?_,?_⟩,?_,?_⟩;·exact é.mpr (Ey (by omega) (by omega))
   ·exact Ŀ (Iu M5 Ps) ID
   ·exact(Nat.squarefree_mul M6).mpr ⟨A5,H1⟩
   ·exact sL Py LX
  have wh:∀ϲ∈Q.image (fun q:ℕ×ℕ=>q.1*q.2),((Q.filter (fun q:ℕ×ℕ=>q.1*q.2=ϲ)).card:ℝ)≤(2:ℝ)^(ϲ.primeFactors.card):=by
   intro ϲ oP;have Jq:ϲ≠0:=by obtain⟨q,hq,rfl⟩:=bG.mp oP;obtain⟨⟨BD,_,_,_⟩,⟨L0,_,_,_⟩,_⟩:=mu q hq;exact Ey (by omega) (by omega)
   have mx:(Q.filter (fun q:ℕ×ℕ=>q.1*q.2=ϲ)).card≤(ϲ.primeFactors.powerset).card:=by
    apply it (fun q:ℕ×ℕ=>q.1.primeFactors);·intro q hq;simp only[ah,Æ]at hq;obtain⟨MP,zI⟩:=hq;simp only[ah,ex];exact xp ⟨q.2,zI.symm⟩ Jq
    ·intro q hq q' J_ aD;simp only[ah,Æ]at hq J_;obtain⟨MP,zI⟩:=hq;obtain⟨N_,Gw⟩:=J_;obtain⟨⟨BD,_,A5,_⟩,⟨L0,_,_,_⟩,_⟩:=mu q MP;obtain⟨⟨PC,_,L4,_⟩,⟨Pw,_,_,_⟩,_⟩:=mu q' N_;have e1:q.1=q'.1:=by have p1:=Ŗ A5;have p2:=Ŗ L4;rw[←p1,←p2];exact aN aD (fun _ _=>rfl)
     have e2:q.2=q'.2:=by have h:=zI.trans Gw.symm;rw[e1]at h;exact eU (by omega) h
     exact Prod.ext e1 e2
   rw[Finset.card_powerset]at mx;calc((Q.filter (fun q:ℕ×ℕ=>q.1*q.2=ϲ)).card:ℝ)≤((2^(ϲ.primeFactors.card):ℕ):ℝ):=by exact_mod_cast mx
   _=(2:ℝ)^(ϲ.primeFactors.card):=by push_cast;ring
  calc∑q∈Q,(1:ℝ)/((q.1:ℝ)*q.2)=∑q∈Q,(fun ϲ:ℕ=>(1:ℝ)/(ϲ:ℝ)) (q.1*q.2):=by apply É rfl;intro q _;push_cast;ring
  _=∑ϲ∈Q.image (fun q:ℕ×ℕ=>q.1*q.2),(Q.filter (fun q:ℕ×ℕ=>q.1*q.2=ϲ)).card•((1:ℝ)/(ϲ:ℝ)):=Finset.sum_comp (fun ϲ:ℕ=>(1:ℝ)/(ϲ:ℝ)) (fun q:ℕ×ℕ=>q.1*q.2)
  _≤∑ϲ∈Q.image (fun q:ℕ×ℕ=>q.1*q.2),(2:ℝ)^(ϲ.primeFactors.card)/ϲ:=by
   apply Ò;intro ϲ oP;rw[ϖ];have h1:=wh ϲ oP;have h2:(0:ℝ)≤1/(ϲ:ℝ):=by positivity
   calc((Q.filter (fun q:ℕ×ℕ=>q.1*q.2=ϲ)).card:ℝ)*((1:ℝ)/(ϲ:ℝ))≤(2:ℝ)^(ϲ.primeFactors.card)*((1:ℝ)/(ϲ:ℝ)):=Ï h1 h2
   _=(2:ℝ)^(ϲ.primeFactors.card)/ϲ:=by rw[jA]
  _≤∑ϲ∈(Ã 1 w).filter (fun ϲ=>í ϲ∧Û ϲ m),(2:ℝ)^(ϲ.primeFactors.card)/ϲ:=by apply Õ G7;intro ϲ _ _;positivity
lemma nc(m x:ℕ):∑q∈(((Ã 1 x).filter (fun a=>í a∧Û a m))×ˢ((Ã 1 x).filter (fun a=>í a∧Û a m))).filter (fun q=>¬Û q.1 q.2),(1:ℝ)/((q.1:ℝ)*q.2)≤3/4*((∑a∈(Ã 1 x).filter (fun a=>í a∧Û a m),(1:ℝ)/a)*(∑a∈(Ã 1 x).filter (fun a=>í a∧Û a m),(1:ℝ)/a)):=by
 classical
  set T:=(Ã 1 x).filter (fun a=>í a∧Û a m)with hT;set S:=∑a∈T,(1:ℝ)/a with hS;have Hw:∑q∈(T×ˢT).filter (fun q:ℕ×ℕ=>¬Û q.1 q.2),(1:ℝ)/((q.1:ℝ)*q.2)≤∑r∈(Ã 2 x)×ˢ(T×ˢT),(1:ℝ)/((r.1:ℝ)*r.1)*((1:ℝ)/((r.2.1:ℝ))*((1:ℝ)/(r.2.2:ℝ))):=by
   apply di (fun q:ℕ×ℕ=>(č q.1 q.2,(q.1/č q.1 q.2,q.2/č q.1 q.2)))
   ·intro q hq;simp only[hT,Æ,c0,Ç]at hq;obtain⟨⟨⟨⟨BD,M5⟩,A5,Py⟩,⟨L0,Ps⟩,H1,LX⟩,Kq⟩:=hq;have CT:0<č q.1 q.2:=by
     rcases dm (č q.1 q.2)with h|h;·rw[yQ]at h;omega
     ·exact h
    have Hp:2≤č q.1 q.2:=by
     rcases Nat.lt_or_ge (č q.1 q.2) 2 with h|h
     ·have h1:č q.1 q.2=1:=by omega
      exact absurd h1 Kq
     ·exact h
    have S6:č q.1 q.2≤x:=Ŀ (ũ (by omega) (Δ _ _)) M5;have IM:q.1/č q.1 q.2∣q.1:=⟨č q.1 q.2,(b6 (Δ _ _)).symm⟩;have QX:q.2/č q.1 q.2∣q.2:=⟨č q.1 q.2,(b6 (bt _ _)).symm⟩;simp only[hT,c0,Æ,Ç];refine⟨⟨Hp,S6⟩,⟨⟨?_,?_⟩,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩;·exact fN (ũ (by omega) (Δ _ _)) CT
    ·exact Ŀ (m1 _ _) M5
    ·exact Ň IM A5
    ·exact cM IM Py
    ·exact fN (ũ (by omega) (bt _ _)) CT
    ·exact Ŀ (m1 _ _) Ps
    ·exact Ň QX H1
    ·exact cM QX LX
   ·intro q hq q' J_ aD;simp only[ah,hT,Æ,c0,Ç]at hq J_;obtain⟨⟨⟨⟨BD,_⟩,_,_⟩,⟨L0,_⟩,_,_⟩,_⟩:=hq;obtain⟨⟨⟨⟨PC,_⟩,_,_⟩,⟨Pw,_⟩,_,_⟩,_⟩:=J_;simp only[j2]at aD;obtain⟨hd,h1,h2⟩:=aD;have a1:č q.1 q.2*(q.1/č q.1 q.2)=q.1:=ĉ (Δ _ _);have a2:č q'.1 q'.2*(q'.1/č q'.1 q'.2)=q'.1:=ĉ (Δ _ _);have b1:č q.1 q.2*(q.2/č q.1 q.2)=q.2:=ĉ (bt _ _);have b2:č q'.1 q'.2*(q'.2/č q'.1 q'.2)=q'.2:=ĉ (bt _ _);have e1:q.1=q'.1:=by
     calc q.1=č q.1 q.2*(q.1/č q.1 q.2):=a1.symm
     _=č q'.1 q'.2*(q'.1/č q'.1 q'.2):=by rw[h1,hd]
     _=q'.1:=a2
    have e2:q.2=q'.2:=by
     calc q.2=č q.1 q.2*(q.2/č q.1 q.2):=b1.symm
     _=č q'.1 q'.2*(q'.2/č q'.1 q'.2):=by rw[h2,hd]
     _=q'.2:=b2
    exact Prod.ext e1 e2
   ·intro q hq;simp only[hT,Æ,c0,Ç]at hq;obtain⟨⟨⟨⟨BD,_⟩,_,_⟩,⟨L0,_⟩,_,_⟩,_⟩:=hq;have CT:0<č q.1 q.2:=by
     rcases dm (č q.1 q.2)with h|h;·rw[yQ]at h;omega
     ·exact h
    have ha:č q.1 q.2*(q.1/č q.1 q.2)=q.1:=ĉ (Δ _ _);have hb:č q.1 q.2*(q.2/č q.1 q.2)=q.2:=ĉ (bt _ _);have rN:0<q.1/č q.1 q.2:=fN (ũ (by omega) (Δ _ _)) CT;have QY:0<q.2/č q.1 q.2:=fN (ũ (by omega) (bt _ _)) CT;have QZ:(q.1:ℝ)=(č q.1 q.2:ℝ)*((q.1/č q.1 q.2:ℕ):ℝ):=by exact_mod_cast ha.symm
    have QW:(q.2:ℝ)=(č q.1 q.2:ℝ)*((q.2/č q.1 q.2:ℕ):ℝ):=by exact_mod_cast hb.symm
    have OW:(0:ℝ)<(č q.1 q.2:ℝ):=by exact_mod_cast CT
    have Tl:(0:ℝ)<((q.1/č q.1 q.2:ℕ):ℝ):=by exact_mod_cast rN
    have Tg:(0:ℝ)<((q.2/č q.1 q.2:ℕ):ℝ):=by exact_mod_cast QY
    apply cJ;rw[QZ,QW];field_simp
   ·intro r _;positivity
  have tL:∑p∈T×ˢT,((1:ℝ)/(p.1:ℝ))*((1:ℝ)/(p.2:ℝ))=S*S:=by
   calc∑p∈T×ˢT,((1:ℝ)/(p.1:ℝ))*((1:ℝ)/(p.2:ℝ))=∑a∈T,∑b∈T,((1:ℝ)/(a:ℝ))*((1:ℝ)/(b:ℝ)):=jr _ _ _
   _=S*S:=(oh T T (fun a=>(1:ℝ)/(a:ℝ)) (fun b=>(1:ℝ)/(b:ℝ))).symm
  have Ga:∑r∈(Ã 2 x)×ˢ(T×ˢT),(1:ℝ)/((r.1:ℝ)*r.1)*((1:ℝ)/((r.2.1:ℝ))*((1:ℝ)/(r.2.2:ℝ)))=(∑d∈Ã 2 x,(1:ℝ)/((d:ℝ)*d))*(S*S):=by
   calc∑r∈(Ã 2 x)×ˢ(T×ˢT),(1:ℝ)/((r.1:ℝ)*r.1)*((1:ℝ)/((r.2.1:ℝ))*((1:ℝ)/(r.2.2:ℝ)))=∑d∈Ã 2 x,∑p∈T×ˢT,(1:ℝ)/((d:ℝ)*d)*(((1:ℝ)/(p.1:ℝ))*((1:ℝ)/(p.2:ℝ))):=jr _ _ _
   _=∑d∈Ã 2 x,(1:ℝ)/((d:ℝ)*d)*(S*S):=by apply É rfl;intro d _;rw[←à,tL]
   _=(∑d∈Ã 2 x,(1:ℝ)/((d:ℝ)*d))*(S*S):=(ř (Ã 2 x) (fun d=>(1:ℝ)/((d:ℝ)*d)) (S*S)).symm
  have OX:=lK (Ã 2 x) (fun d hd=>(Ç.mp hd).1);have Tq:(0:ℝ)≤S*S:=mul_self_nonneg S;calc∑q∈(T×ˢT).filter (fun q:ℕ×ℕ=>¬Û q.1 q.2),(1:ℝ)/((q.1:ℝ)*q.2)≤∑r∈(Ã 2 x)×ˢ(T×ˢT),(1:ℝ)/((r.1:ℝ)*r.1)*((1:ℝ)/((r.2.1:ℝ))*((1:ℝ)/(r.2.2:ℝ))):=Hw
  _=(∑d∈Ã 2 x,(1:ℝ)/((d:ℝ)*d))*(S*S):=Ga
  _≤3/4*(S*S):=Ï OX Tq
lemma jb(m x:ℕ):(∑a∈(Ã 1 x).filter (fun a=>í a∧Û a m),(1:ℝ)/a)*(∑a∈(Ã 1 x).filter (fun a=>í a∧Û a m),(1:ℝ)/a)/4≤∑q∈(((Ã 1 x).filter (fun a=>í a∧Û a m))×ˢ((Ã 1 x).filter (fun a=>í a∧Û a m))).filter (fun q=>Û q.1 q.2),(1:ℝ)/((q.1:ℝ)*q.2):=by
 classical
  set T:=(Ã 1 x).filter (fun a=>í a∧Û a m)with hT;set S:=∑a∈T,(1:ℝ)/a with hS;have F_:∑q∈T×ˢT,(1:ℝ)/((q.1:ℝ)*q.2)=S*S:=by
   calc∑q∈T×ˢT,(1:ℝ)/((q.1:ℝ)*q.2)=∑a∈T,∑b∈T,(1:ℝ)/((a:ℝ)*b):=jr _ _ _
   _=∑a∈T,∑b∈T,((1:ℝ)/(a:ℝ))*((1:ℝ)/(b:ℝ)):=by apply É rfl;intro a _;apply É rfl;intro b _;rw[Mf,ŀ]
   _=S*S:=(oh T T (fun a=>(1:ℝ)/(a:ℝ)) (fun b=>(1:ℝ)/(b:ℝ))).symm
  have bh:=nt (T×ˢT) (fun q:ℕ×ℕ=>Û q.1 q.2) (fun q:ℕ×ℕ=>(1:ℝ)/((q.1:ℝ)*q.2));have Ko:=nc m x;rw[←hT,←hS]at Ko;linarith[bh,F_,Ko]
lemma lf(y:ℝ)(hy:0<y):À y≤2*Ø y-2:=by have h1:À (Ø y)≤Ø y-1:=Ī (kN.mpr hy);have h2:À (Ø y)=À y/2:=Real.log_sqrt hy.le;linarith
lemma sz(w m:ℕ)(hw:2^15000≤w)(hm:1≤ m)(Om:(m:ℝ)≤(À w)^3):∃jV jU:ℕ,jV≤jU∧256*m^2≤2^jV∧2^(jU+1)≤Ϯ w∧À w/8≤((jU-jV+1:ℕ):ℝ):=by
 set x:=Ϯ w with wQ;set a:=wD 2 (256*m^2)with AJ;set b:=wD 2 x with D8;set L:=À w with Ec;have NT:1≤w:=Ŀ j3 hw;have UA:(1:ℝ)≤(w:ℝ):=by exact_mod_cast NT
 have NS:(0:ℝ)<(w:ℝ):=by linarith
 have yD:1≤x:=by rw[wQ];exact Nb.mpr (by omega)
 have JF:(0:ℝ)<(x:ℝ):=by exact_mod_cast yD
 have SS:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm
 have uM:(0:ℝ)<À 2:=by linarith[da]
 have Pv:0<256*m^2:=kR (by norm_num) (ť hm 2);have hL:10397≤L:=by
  have h1:((2:ℝ))^(15000:ℕ)≤(w:ℝ):=by exact_mod_cast hw
  have h2:À ((2:ℝ)^(15000:ℕ))≤L:=ß (by positivity) h1;rw[Ĵ]at h2;push_cast at h2;linarith[da]
 have Ed:(0:ℝ)<L:=by linarith
 have Q0:L/2-À 2<À x:=by
  have h1:=Nat.lt_succ_sqrt w;simp only[pa]at h1;rw[←wQ]at h1;have ID:w<4*(x*x):=by
   calc w<(x+1)*(x+1):=h1
   _≤(2*x)*(2*x):=Iu (by omega) (by omega)
   _=4*(x*x):=by ring
  have dt:(w:ℝ)<4*((x:ℝ)*(x:ℝ)):=by exact_mod_cast ID
  have B5:(x:ℝ)≠0:=wz JF;have h3:L<À (4*((x:ℝ)*(x:ℝ))):=mJ NS dt;rw[ap (by norm_num) (Dh B5 B5),ap B5 B5]at h3;have h4:À 4=2*À 2:=by rw[show(4:ℝ)=2^(2:ℕ)by norm_num,Ĵ];push_cast;ring
  linarith
 have QZ:(a:ℝ)*À 2≤8*À 2+6*À L:=by
  have h1:(2:ℕ)^(wD 2 (256*m^2))≤256*m^2:=jo 2 Pv.ne';rw[←AJ]at h1;have h2:((2:ℝ))^a≤((256*m^2:ℕ):ℝ):=by exact_mod_cast h1
  have h3:À ((2:ℝ)^a)≤À ((256*m^2:ℕ):ℝ):=ß (by positivity) h2;rw[Ĵ]at h3;have Kw:(m:ℝ)≠0:=by linarith
  have h4:À ((256*m^2:ℕ):ℝ)=8*À 2+2*À m:=by
   have hc:((256*m^2:ℕ):ℝ)=256*(m:ℝ)^2:=by push_cast;ring
   rw[hc,ap (by norm_num) (pQ 2 Kw),Ĵ,show(256:ℝ)=2^(8:ℕ)by norm_num,Ĵ];push_cast;ring
  have h5:À (m:ℝ)≤3*À L:=by have h6:À (m:ℝ)≤À (L^(3:ℕ)):=ß (by linarith) Om;rwa[Ĵ,show((3:ℕ):ℝ)=3 by norm_num]at h6
  linarith
 have QW:À x<(b:ℝ)*À 2+À 2:=by
  have h1:=fm (show(1:ℕ)<2 by norm_num) x;simp only[pa]at h1;rw[←D8]at h1;have h2:(x:ℝ)<(2:ℝ)^(b+1):=by exact_mod_cast h1
  have h3:À x<À ((2:ℝ)^(b+1)):=mJ JF h2;rw[Ĵ]at h3;push_cast at h3;linarith
 have iW:Ø L*Ø L=L:=jM Ed.le;have Gn:(101:ℝ)≤Ø L:=by refine(qe (by norm_num) Ed.le).mpr ?_;norm_num;linarith
 have Sq:Ø L≤L/101:=by rw[ń (by norm_num)];nlinarith[iW,Gn,Ě L]
 have QI:À L≤2*Ø L-2:=lf L Ed;have Pe:L*À 2≤0.6931471808*L:=by have:=Å (fY pd) Ed.le;linarith
 have Tf:(a:ℝ)+3<(b:ℝ):=by
  by_contra AD;push Not at AD;have h1:(b:ℝ)*À 2≤((a:ℝ)+3)*À 2:=Ï AD uM.le;have h2:((a:ℝ)+3)*À 2=(a:ℝ)*À 2+3*À 2:=by ring
  linarith[pd]
 have Te:a+3<b:=by exact_mod_cast Tf
 have Ht:L/8+1≤(b:ℝ)-a:=by
  by_contra AD;push Not at AD;have h1:((b:ℝ)-a)*À 2≤(L/8+1)*À 2:=Ï (fY AD) uM.le;have h2:((b:ℝ)-a)*À 2=(b:ℝ)*À 2-(a:ℝ)*À 2:=by ring
  have h3:(L/8+1)*À 2=L*À 2/8+À 2:=by ring
  linarith[pd]
 refine⟨a+1,b-1,by omega,?_,?_,?_⟩;·have h1:=fm (show(1:ℕ)<2 by norm_num) (256*m^2);simp only[pa]at h1;rw[←AJ]at h1;exact h1.le
 ·rw[show b-1+1=b from by omega,D8];exact jo 2 (by omega)
 ·rw[show(b-1)-(a+1)+1=b-a-1 from by omega];have hc:((b-a-1:ℕ):ℝ)=(b:ℝ)-a-1:=by rw[show b-a-1=b-(a+1)from by omega,eO (by omega:a+1≤b)];push_cast;ring
  rw[hc];linarith
lemma fG:∃eJ:ℝ,0<eJ∧∃uq:ℕ,∀w:ℕ,uq≤w→∀m:ℕ,1≤ m→(m:ℝ)≤(À w)^3→eJ*((ľ m:ℝ)/m)^2*(À w)^2≤∑ϲ∈(Ã 1 w).filter (fun ϲ=>í ϲ∧ϲ.Coprime m),(2:ℝ)^(ϲ.primeFactors.card)/ϲ:=by
 refine⟨1/16384,by norm_num,2^15000,?_⟩;intro w hw m hm Om;obtain⟨jV,jU,hj,h0,h1,jX⟩:=sz w m hw hm Om;have ID:Ϯ w*Ϯ w≤w:=by have:=Mj w;rwa[pow_two]at this
 have hS:=sA m (Ϯ w) hm jV jU hj h0 h1;have Kf:=jb m (Ϯ w);have rs:=na m (Ϯ w) w ID;set S:=∑a∈(Ã 1 (Ϯ w)).filter (fun a=>í a∧Û a m),(1:ℝ)/a with LB;set L:=À w with Ec;set φ:=(m.totient:ℝ)with FX;set M:=(m:ℝ)with LJ;have Q5:(1:ℝ)≤M:=by rw[LJ];exact_mod_cast hm
 have HO:(0:ℝ)<M:=by linarith
 have TA:M≠0:=wz HO;have Jt:(0:ℝ)<φ:=by rw[FX];exact_mod_cast mZ.mpr hm
 have Ed:(0:ℝ)≤L:=by rw[Ec];apply ä;have NT:1≤w:=Ŀ j3 hw;exact_mod_cast NT
 have hS0:(0:ℝ)≤S:=by rw[LB];exact ĝ (fun a _=>by positivity)
 have Js:(0:ℝ)≤φ/(8*M):=bi Jt.le (by linarith);have Tc:L/8*(φ/(8*M))≤((jU-jV+1:ℕ):ℝ)*(φ/(8*M)):=Ï jX Js;have he:((jU-jV+1:ℕ):ℝ)*(φ/(8*M))=((jU-jV+1:ℕ):ℝ)*φ/(8*M):=by ring
 have Ea:L/8*(φ/(8*M))≤S:=by linarith[hS,Tc,he]
 have HK:(0:ℝ)≤L/8*(φ/(8*M)):=Ř (bi Ed (by norm_num)) Js;have iW:=mul_self_le_mul_self HK Ea;have aD:1/16384*(φ/M)^2*L^2=(L/8*(φ/(8*M)))*(L/8*(φ/(8*M)))/4:=by field_simp;ring
 calc 1/16384*(φ/M)^2*L^2=(L/8*(φ/(8*M)))*(L/8*(φ/(8*M)))/4:=aD
 _≤S*S/4:=by linarith[iW]
 _≤_:=Kf
 _≤_:=rs
end
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.omega
def bM(h:ℕ):ArithmeticFunction ℝ:=BR (fun p=>if p∣2*h then(1:ℝ)else 2)
lemma fy{p:ℕ}(hp:p.Prime)(h:ℕ):bM h p=if p∣2*h then(1:ℝ)else 2:=by rw[bM,ů hp.ne_zero,hp.primeFactors,u9]
def Ϩ(h:ℕ):ArithmeticFunction ℝ:=(bM h).pdiv .id
lemma kv(h d:ℕ):Ϩ h d=bM h d/d:=by simp[Ϩ,eV,ef,fq]
def Ĝ(M h:ℕ)(z:ℝ)(hz:1≤z):SelbergSieve where
 support:=(Ã 1 M).image (fun n=>n*(n+h));prodPrimes:=fg ⌊z⌋₊;prodPrimes_squarefree:=Sieve.cg _;weights:=fun _=>1;weights_nonneg:=fun _=>ň;totalMass:=(M:ℝ);nu:=Ϩ h;nu_mult:=by unfold Ϩ bM;arith_mult
 nu_pos_of_prime:=fun p hp _=>by
  simp only[Ϩ,eV,fy hp,ef,fq];have w2:(0:ℝ)<p:=by exact_mod_cast hp.pos
  split_ifs<;>positivity
 nu_lt_one_of_prime:=fun p hp _=>by
  simp only[Ϩ,eV,fy hp,ef,fq];have w2:(0:ℝ)<p:=by exact_mod_cast hp.pos
  rw[Ŋ w2];split_ifs with ix;·exact_mod_cast hp.one_lt
  ·have Ck:p≠2:=fun h2=>ix (h2▸⟨h,rfl⟩);have h3:3≤p:=by have:=hp.two_le;omega
   exact_mod_cast(by omega:2<p)
 level:=z;one_le_level:=hz
@[simp]lemma eD(M h:ℕ)(z:ℝ)(hz:1≤z):(Ĝ M h z hz).prodPrimes=fg ⌊z⌋₊:=rfl
@[simp]lemma io(M h:ℕ)(z:ℝ)(hz:1≤z):(Ĝ M h z hz).level=z:=rfl
@[simp]lemma dZ(M h:ℕ)(z:ℝ)(hz:1≤z):(Ĝ M h z hz).nu=Ϩ h:=rfl
@[simp]lemma e9(M h:ℕ)(z:ℝ)(hz:1≤z):(Ĝ M h z hz).totalMass=(M:ℝ):=rfl
def ϩ(h d:ℕ):ℕ:=((õ d).filter (fun r=>d∣r*(r+h))).card
lemma hJ(h:ℕ):ϩ h 0=0:=by simp[ϩ]
lemma iU(h:ℕ):ϩ h 1=1:=by simp[ϩ]
lemma f1(d h n:ℕ):d∣n*(n+h)↔d∣(n%d)*(n%d+h):=by
 have h1:(n%d)*(n%d+h)≡n*(n+h)[MOD d]:=(Jd n d).mul ((Jd n d).add_right h);constructor;·intro ix;exact gw.mp (h1.trans (gw.mpr ix))
 ·intro ix;exact gw.mp (h1.symm.trans (gw.mpr ix))
lemma be(h d:ℕ)[It d]:ϩ h d=(ab.filter (fun x:r_ d=>x*(x+(h:r_ d))=0)).card:=by
 unfold ϩ;apply qY (fun(r:ℕ)_=>(r:r_ d));·intro r hr;simp only[Æ,ċ]at hr;simp only[Æ,dc,h8];have hc:((r*(r+h):ℕ):r_ d)=0:=(fb _ _).mpr hr.2;push_cast at hc;exact hc
 ·intro R2 DN R1 DM aD;simp only[Æ,ċ]at DN DM;have:=pW ZMod.val aD;rwa[yn DN.1,yn DM.1]at this
 ·intro x hx;simp only[Æ,dc,h8]at hx;have tw:x.val∈(õ d).filter (fun r=>d∣r*(r+h)):=by simp only[Æ,ċ];refine⟨ZMod.val_lt x,(fb _ _).mp ?_⟩;push_cast;rw[t4 x];exact hx
  exact⟨x.val,tw,t4 x⟩
lemma rh(h:ℕ){m n:ℕ}(d0:Û m n):ϩ h (m*n)=ϩ h m*ϩ h n:=by
 rcases dm m with rfl|hm
 ·have es:n=1:=by simpa using d0
  subst es;simp[hJ,iU]
 rcases dm n with rfl|hn
 ·have yH:m=1:=by simpa using d0
  subst yH;simp[hJ,iU]
 haveI:It m:=⟨hm.ne'⟩;haveI:It n:=⟨hn.ne'⟩;haveI:It (m*n):=⟨by positivity⟩;rw[be,be,be,←Finset.card_product,←Finset.filter_product,Finset.univ_product_univ];have A7:=ZMod.chineseRemainder d0;have KU:∀x:r_ (m*n),(x*(x+(h:r_ (m*n)))=0)↔((A7 x).1*((A7 x).1+(h:r_ m))=0∧(A7 x).2*((A7 x).2+(h:r_ n))=0):=by intro x;rw[←Ms (f:=A7),nZ,map_add,Vf,Prod.ext_iff];simp[Prod.fst_mul,Prod.fst_add,Prod.snd_mul,Prod.snd_add]
 apply qY (fun x _=>A7 x);·intro x DI;simp only[Æ,dc,h8]at DI⊢;exact(KU x).mp DI
 ·intro fd _ nH _ aD;exact A7.injective aD
 ·intro y hy;simp only[Æ,dc,h8]at hy;refine⟨A7.symm y,?_,A7.apply_symm_apply y⟩;simp only[Æ,dc,h8];rw[KU (A7.symm y),A7.apply_symm_apply y];exact hy
lemma ps{p:ℕ}(hp:p.Prime){h:ℕ}(iY:2∣h):ϩ h p=if p∣2*h then 1 else 2:=by
 haveI:It p:=⟨hp.ne_zero⟩;haveI:Fact p.Prime:=⟨hp⟩;rw[be];have Gp:(ab.filter (fun x:r_ p=>x*(x+(h:r_ p))=0))={0,-(h:r_ p)}:=by
  ext x;simp only[Æ,dc,h8,ė,bc];constructor
  ·intro hx;rcases Di.mp hx with h0|h1;·exact Or.inl h0
   ·exact Or.inr (lj h1)
  ·rintro(rfl|rfl);·simp
   ·simp
 rw[Gp];by_cases Kd:p∣h;·have h0:(h:r_ p)=0:=(fb _ _).mpr Kd;rw[ŉ (Kd.mul_left 2),h0,PT];simp
 ·have h0:(h:r_ p)≠0:=fun hc=>Kd ((fb _ _).mp hc);have GP:¬p∣2*h:=by
   intro hc;rcases(vl hp).mp hc with h2|hh;·have Ck:p=2:=(Ķ hp u8).mp h2;exact Kd (Ck▸iY)
   ·exact Kd hh
  rw[κ GP];have mo:(0:r_ p)∉({-(h:r_ p)}:Finset (r_ p)):=by simp only[bc];intro hc;exact h0 (neg_eq_zero.mp hc.symm)
  rw[qX mo,Finset.card_singleton]
def p3(h:ℕ):ArithmeticFunction ℕ:=⟨ϩ h,hJ h⟩
@[simp]lemma oM(h d:ℕ):p3 h d=ϩ h d:=rfl
lemma hV(h:ℕ):(p3 h).IsMultiplicative:=by
 constructor;·exact iU h
 ·intro m n d0;exact rh h d0
lemma fV(h:ℕ){d:ℕ}(hd:í d):ϩ h d=∏p∈d.primeFactors,ϩ h p:=by
 have Kx:=(hV h).map_prod_of_subset_primeFactors d d.primeFactors Finset.Subset.rfl;simp only[oM]at Kx;conv_lhs=>rw[←Ŗ hd]
 exact Kx
lemma gU{h:ℕ}(iY:2∣h){d:ℕ}(hd:í d):bM h d=(ϩ h d:ℝ):=by rw[bM,ů hd.ne_zero,fV h hd];push_cast;apply aN rfl;intro p hp;rw[ps (ù hp) iY];split_ifs<;>norm_num
lemma lC(h:ℕ){d:ℕ}(hd:d≠0):bM h d≤2^d.primeFactors.card:=by
 rw[bM,ů hd];calc
 ∏p∈d.primeFactors,(if p∣2*h then(1:ℝ)else 2)≤∏p∈d.primeFactors,(2:ℝ):=by
  apply Ϛ;·intro p _;split_ifs<;>norm_num
  ·intro p _;split_ifs<;>norm_num
 _=2^d.primeFactors.card:=by rw[fQ]
lemma g_(M:ℕ):õ (M+1)=insert 0 (Ã 1 M):=by ext n;simp only[ċ,ė,Ç];omega
lemma kE(M:ℕ){d r:ℕ}(hd:0<d)(hr:r<d):|(((Ã 1 M).filter (fun n=>n%d=r)).card:ℝ)-M/d|≤1:=by
 have jX:((õ (M+1)).filter (fun n=>n%d=r)).card=(M+1)/d+if r<(M+1)%d then 1 else 0:=by
  have h1:(õ (M+1)).filter (fun n=>n%d=r)=(õ (M+1)).filter (fun x=>x≡r[MOD d]):=by apply ey;intro n _;simp[Nat.ModEq,Dy hr]
  rw[h1,←Nat.count_eq_card_filter_range,Nat.count_modEq_card _ hd r,Dy hr]
 have bh:((õ (M+1)).filter (fun n=>n%d=r)).card=((Ã 1 M).filter (fun n=>n%d=r)).card+if r=0 then 1 else 0:=by
  rw[g_,Finset.filter_insert];by_cases yE:r=0;·rw[ŉ (show(0:ℕ)%d=r by rw[Mi,yE]),ŉ yE,qX (by simp)]
  ·rw[κ (show¬(0:ℕ)%d=r by rw[Mi];exact fun hc=>yE hc.symm),κ yE,ax]
 have k4:((Ã 1 M).filter (fun n=>n%d=r)).card+(if r=0 then 1 else 0)=(M+1)/d+if r<(M+1)%d then 1 else 0:=by rw[←bh,jX]
 have S8:d*((M+1)/d)+(M+1)%d=M+1:=sK (M+1) d;have Sw:(M+1)%d<d:=t5 _ hd;set c:=((Ã 1 M).filter (fun n=>n%d=r)).card with Lv;set a:=(M+1)/d with AJ;set s:=(M+1)%d with Qy;have OW:(0:ℝ)<d:=by exact_mod_cast hd
 have S7:(d:ℝ)*a+s=M+1:=by exact_mod_cast S8
 have Sv:(s:ℝ)+1≤d:=by exact_mod_cast Sw
 have DL:(0:ℝ)≤ s:=by positivity
 have UD:(M:ℝ)/d≤c+1:=by
  rw[Ņ OW];rcases Do r 0 with yE|yE
  ·rw[ŉ yE]at k4;by_cases ud:r<s
   ·rw[ŉ ud]at k4;have xd:(c:ℝ)=a:=by exact_mod_cast(by omega:c=a)
    rw[xd];nlinarith
   ·rw[κ ud]at k4;have N2:s=0:=by omega
    have xd:(c:ℝ)+1=a:=by exact_mod_cast k4
    have:(s:ℝ)=0:=by exact_mod_cast N2
    nlinarith
  ·rw[κ yE]at k4;by_cases ud:r<s
   ·rw[ŉ ud]at k4;have xd:(c:ℝ)=a+1:=by exact_mod_cast k4
    rw[xd];nlinarith
   ·rw[κ ud]at k4;have xd:(c:ℝ)=a:=by exact_mod_cast(by omega:c=a)
    rw[xd];nlinarith
 have UH:(c:ℝ)-1≤M/d:=by
  rw[ń OW];rcases Do r 0 with yE|yE
  ·rw[ŉ yE]at k4;by_cases ud:r<s
   ·rw[ŉ ud]at k4;have oa:(1:ℝ)≤ s:=by exact_mod_cast(by omega:1≤ s)
    have xd:(c:ℝ)=a:=by exact_mod_cast(by omega:c=a)
    rw[xd];nlinarith
   ·rw[κ ud]at k4;have xd:(c:ℝ)+1=a:=by exact_mod_cast k4
    nlinarith
  ·rw[κ yE]at k4;by_cases ud:r<s
   ·rw[ŉ ud]at k4;have oa:(1:ℝ)≤ s:=by exact_mod_cast(by omega:1≤ s)
    have xd:(c:ℝ)=a+1:=by exact_mod_cast k4
    rw[xd];nlinarith
   ·rw[κ ud]at k4;have xd:(c:ℝ)=a:=by exact_mod_cast(by omega:c=a)
    rw[xd];nlinarith
 rw[ij];constructor<;>linarith
@[simp]lemma f0(M h:ℕ)(z:ℝ)(hz:1≤z):(Ĝ M h z hz).support=(Ã 1 M).image (fun n=>n*(n+h)):=rfl
@[simp]lemma lD(M h:ℕ)(z:ℝ)(hz:1≤z):(Ĝ M h z hz).weights=fun _=>1:=rfl
lemma ip(h M:ℕ):sa (fun n=>n*(n+h)) ((Ã 1 M:Finset ℕ):s8 ℕ):=by
 intro a ha b hb aD;simp only[Finset.coe_Icc,Ŏ]at ha hb;dsimp only at aD;rcases Nat.lt_trichotomy a b with tS|tS|tS;·exact absurd aD (wC (T6 tS (by omega) (kQ _) (kQ _)))
 ·exact tS
 ·exact absurd aD.symm (wC (T6 tS (by omega) (kQ _) (kQ _)))
lemma lE(M h:ℕ)(z:ℝ)(hz:1≤z)(d:ℕ):q0 (s:=(Ĝ M h z hz).toBoundingSieve) d=(((Ã 1 M).filter (fun n=>d∣n*(n+h))).card:ℝ):=by unfold q0;simp only[f0,lD];rw[ee (ip h M)];simp only[qi]
lemma jT(M h:ℕ)(z:ℝ)(hz:1≤z)(iY:2∣h){d:ℕ}(hd:í d):|BoundingSieve.rem (s:=(Ĝ M h z hz).toBoundingSieve) d|≤2^d.primeFactors.card:=by
 have CT:0<d:=b0 hd.ne_zero;have uL:pX (fun n=>n%d) (((Ã 1 M).filter (fun n=>d∣n*(n+h)):Finset ℕ):s8 ℕ) (((õ d).filter (fun r=>d∣r*(r+h)):Finset ℕ):s8 ℕ):=by intro n hn;rw[ah,Æ]at hn;rw[ah,Æ,ċ];exact⟨t5 n CT,(f1 d h n).mp hn.2⟩
 have CQ:=Finset.card_eq_sum_card_fiberwise uL;have OT:∀r∈(õ d).filter (fun r=>d∣r*(r+h)),(((Ã 1 M).filter (fun n=>d∣n*(n+h))).filter (fun n=>n%d=r))=(Ã 1 M).filter (fun n=>n%d=r):=by
  intro r hr;rw[Æ,ċ]at hr;rw[m5];apply ey;intro n _;constructor;·exact fun hx=>hx.2
  ·intro hx;exact⟨(f1 d h n).mpr (by rw[hx];exact hr.2),hx⟩
 have AA:(((Ã 1 M).filter (fun n=>d∣n*(n+h))).card:ℝ)=∑r∈(õ d).filter (fun r=>d∣r*(r+h)),(((Ã 1 M).filter (fun n=>n%d=r)).card:ℝ):=by rw[CQ,qz];apply É rfl;intro r hr;rw[OT r hr]
 have SJ:Ϩ h d*(M:ℝ)=∑_r∈(õ d).filter (fun r=>d∣r*(r+h)),(M:ℝ)/d:=by rw[ļ,ϖ,kv,gU iY hd];have mx:(((õ d).filter (fun r=>d∣r*(r+h))).card:ℝ)=(ϩ h d:ℝ):=rfl;rw[mx];ring
 unfold BoundingSieve.rem;rw[lE,dZ,e9];calc|(((Ã 1 M).filter (fun n=>d∣n*(n+h))).card:ℝ)-Ϩ h d*(M:ℝ)|=|∑r∈(õ d).filter (fun r=>d∣r*(r+h)),((((Ã 1 M).filter (fun n=>n%d=r)).card:ℝ)-(M:ℝ)/d)|:=by rw[AA,SJ,bD]
 _≤∑r∈(õ d).filter (fun r=>d∣r*(r+h)),|(((Ã 1 M).filter (fun n=>n%d=r)).card:ℝ)-(M:ℝ)/d|:=jN _ _
 _≤∑_r∈(õ d).filter (fun r=>d∣r*(r+h)),(1:ℝ):=by apply Ò;intro r hr;rw[Æ,ċ]at hr;exact kE M CT hr.1
 _=(ϩ h d:ℝ):=by rw[ļ,ϖ,ϳ];rfl
 _=bM h d:=(gU iY hd).symm
 _≤2^d.primeFactors.card:=lC h hd.ne_zero
lemma gj(d:ℕ):BU d=d.primeFactors.card:=by rw[BT,←List.card_toFinset];rfl
open scoped Classical in lemma fU(M h:ℕ)(z:ℝ)(hz:1≤z)(hh:0<h)(U7:1≤M):(((Ã 1 M).filter (fun n=>Ü n∧Ü (n+h))).card:ℝ)≤a4 (s:=(Ĝ M h z hz).toBoundingSieve)+(z+1):=by
 have JW:=Sieve.pq (Ĝ M h z hz) (fun _ _=>rfl) z hz rfl;set A:=(Ã 1 M).filter (fun n=>Ü n∧Ü (n+h))with hA;have bh:A.card=(A.filter (fun n:ℕ=>(n:ℝ)≤z)).card+(A.filter (fun n:ℕ=>¬((n:ℝ)≤z))).card:=(m6 (fun n:ℕ=>(n:ℝ)≤z)).symm;have h1:(A.filter (fun n:ℕ=>(n:ℝ)≤z)).card≤⌊z⌋₊:=by
  have ϰ:A.filter (fun n:ℕ=>(n:ℝ)≤z)⊆Ã 1 ⌊z⌋₊:=by intro n hn;rw[Æ,hA,Æ,Ç]at hn;rw[Ç];exact⟨hn.1.1.1,aW hn.2⟩
  calc(A.filter (fun n:ℕ=>(n:ℝ)≤z)).card≤(Ã 1 ⌊z⌋₊).card:=Ū ϰ
  _=⌊z⌋₊:=by rw[dn];omega
 have h2:(A.filter (fun n:ℕ=>¬((n:ℝ)≤z))).card≤(((Ĝ M h z hz).support).filter (fun d=>∀p:ℕ,p.Prime→(p:ℝ)≤z→¬p∣d)).card:=by
  apply it (fun n=>n*(n+h))
  ·intro n hn;have IG:n∈A.filter (fun n:ℕ=>¬((n:ℝ)≤z)):=hn;rw[Æ,hA,Æ,Ç]at IG;obtain⟨⟨⟨es,SP⟩,hp,hq⟩,Qg⟩:=IG;have KX:n*(n+h)∈((Ĝ M h z hz).support).filter (fun d=>∀p:ℕ,p.Prime→(p:ℝ)≤z→¬p∣d):=by
    rw[Æ];constructor;·rw[f0];exact Finset.mem_image_of_mem _ (Ç.mpr ⟨es,SP⟩)
    ·intro p tG QA zU;rcases(vl tG).mp zU with hd|hd;·rcases(Ķ tG hp).mp hd with rfl;exact Qg QA
     ·have Oc:p=n+h:=(Ķ tG hq).mp hd;apply Qg;have gZ:((n+h:ℕ):ℝ)≤z:=by rw[←Oc];exact QA
      push_cast at gZ;have IJ:(0:ℝ)≤h:=by positivity
      linarith
   exact KX
  ·apply(ip h M).mono;intro n hn;have IG:n∈A.filter (fun n:ℕ=>¬((n:ℝ)≤z)):=hn;have QF:n∈A:=tc _ IG;rw[hA]at QF;exact ah.mpr (tc _ QF)
 rw[JW];have Ha:((⌊z⌋₊:ℕ):ℝ)≤z:=Ċ (by linarith);have Rh:((A.filter (fun n:ℕ=>(n:ℝ)≤z)).card:ℝ)≤z:=Ŀ (by exact_mod_cast h1) Ha;have U4:((A.filter (fun n:ℕ=>¬((n:ℝ)≤z))).card:ℝ)≤((((Ĝ M h z hz).support).filter (fun d=>∀p:ℕ,p.Prime→(p:ℝ)≤z→¬p∣d)).card:ℝ):=by exact_mod_cast h2
 have TP:(A.card:ℝ)=((A.filter (fun n:ℕ=>(n:ℝ)≤z)).card:ℝ)+((A.filter (fun n:ℕ=>¬((n:ℝ)≤z))).card:ℝ):=by exact_mod_cast bh
 rw[TP];linarith
lemma kY(M h:ℕ)(z:ℝ)(hz:1≤z)(iY:2∣h)(hh:0<h)(hM:1≤M):(((Ã 1 M).filter (fun n=>Ü n∧Ü (n+h))).card:ℝ)≤(M:ℝ)/(Ĝ M h z hz).å+∑d∈Ã 1 ⌊z⌋₊,(6:ℝ)^(d.primeFactors.card)+(z+1):=by
 have GH:=fU M h z hz hh hM;refine GH.trans ?_;have hb:=SelbergSieve.jR (Ĝ M h z hz);simp only[e9,eD,io]at hb;refine((Dq (z+1)).mpr hb).trans ?_;refine(Dq (z+1)).mpr ?_;refine(qw _).mpr ?_;refine Ŀ (Ò (g:=fun d:ℕ=>if(d:ℝ)≤z then(6:ℝ)^d.primeFactors.card else 0) ?_) ?_
 ·intro d hd;have iW:í d:=(Sieve.cg _).squarefree_of_dvd (û hd);change(if(d:ℝ)≤z then(3:ℝ)^(ω d)*|(Ĝ M h z hz).toBoundingSieve.rem d|else 0)≤(if(d:ℝ)≤z then(6:ℝ)^d.primeFactors.card else 0);by_cases OV:(d:ℝ)≤z
  ·rw[ŉ OV,ŉ OV];calc(3:ℝ)^(ω d)*|BoundingSieve.rem (s:=(Ĝ M h z hz).toBoundingSieve) d|≤(3:ℝ)^(ω d)*2^d.primeFactors.card:=by apply Å (jT M h z hz iY iW);positivity
   _=(6:ℝ)^d.primeFactors.card:=by rw[gj,←az];norm_num
  ·simp[OV]
 ·rw[←ď];apply Õ;·intro d hd;rw[Æ]at hd;rw[Ç];exact⟨vj hd.1,aW hd.2⟩
  ·intro d _ _;positivity
lemma g'(M h:ℕ)(z:ℝ)(hz:1≤z)(PK:2∣h)(U6:0<h):∑ϲ∈(Ã 1 ⌊Ø z⌋₊).filter (fun ϲ=>í ϲ∧ϲ.Coprime (2*h)),(2:ℝ)^(ϲ.primeFactors.card)/ϲ≤(Ĝ M h z hz).å:=by
 have R8:(0:ℝ)≤z:=by linarith
 have mu:∀ϲ∈(Ã 1 ⌊Ø z⌋₊).filter (fun ϲ=>í ϲ∧ϲ.Coprime (2*h)),ϲ∈(fg ⌊z⌋₊).divisors.filter (fun l:ℕ=>(l:ℝ)^2≤z):=by
  intro ϲ oP;rw[Æ,Ç]at oP;obtain⟨⟨Jp,uu⟩,vS,wN⟩:=oP;have Qf:(ϲ:ℝ)≤Ø z:=Ŀ (ϟ.mpr uu) (Ċ (Ě z));have iW:((ϲ:ℝ))^2≤z:=by
   calc((ϲ:ℝ))^2≤(Ø z)^2:=by gcongr
   _=z:=ϴ R8
  have ix:ϲ∣fg ⌊z⌋₊:=by
   rw[←Ŗ vS];apply Sieve.iT;·intro p hp;rw[Sieve.bu _ _ (ù hp)];have GA:p≤ϲ:=ũ (by omega) (Ĉ hp);have Sp:Ø z≤z:=Real.po z hz;exact Ŀ GA (Ŀ uu (j4 Sp))
   ·intro p hp;exact ù hp
  rw[Æ,ķ];exact⟨⟨ix,(Sieve.cg _).ne_zero⟩,iW⟩
 have fD:∀ϲ∈(Ã 1 ⌊Ø z⌋₊).filter (fun ϲ=>í ϲ∧ϲ.Coprime (2*h)),(2:ℝ)^(ϲ.primeFactors.card)/ϲ≤SelbergSieve.á (Ĝ M h z hz).toBoundingSieve ϲ:=by
  intro ϲ oP;have BX:ϲ∣fg ⌊z⌋₊:=by have hm:=mu ϲ oP;rw[Æ,ķ]at hm;exact hm.1.1
  rw[Æ,Ç]at oP;obtain⟨⟨Jp,_⟩,vS,wN⟩:=oP;have zZ:Ϩ h ϲ=(2:ℝ)^(ϲ.primeFactors.card)/ϲ:=by
   rw[kv,bM,ů vS.ne_zero];congr 1;calc(∏p∈ϲ.primeFactors,if p∣2*h then(1:ℝ)else 2)=∏_p∈ϲ.primeFactors,(2:ℝ):=by apply aN rfl;intro p hp;rw[κ];intro zU;have tG:=ù hp;have Og:p∣1:=wN▸yu (Ĉ hp) zU;exact tG.ne_one (Nc.mp Og)
   _=(2:ℝ)^ϲ.primeFactors.card:=by rw[fQ]
  rw[SelbergSieve.cU,dZ,←zZ];have R6:0≤Ϩ h ϲ:=by rw[zZ];positivity
  have uT:∀p∈ϲ.primeFactors,(1:ℝ)≤1/(1-Ϩ h p):=by
   intro p hp;have tG:=ù hp;have Kh:p∣fg ⌊z⌋₊:=(Ĉ hp).trans BX;have h1:0<Ϩ h p:=by have uI:=Ϟ (s:=(Ĝ M h z hz).toBoundingSieve) (d:=p) Kh;simpa[dZ]using uI
   have h2:Ϩ h p<1:=by have w4:=(Ĝ M h z hz).nu_lt_one_of_prime p tG Kh;simpa[dZ]using w4
   have uI:0<1-Ϩ h p:=by linarith
   rw[ń uI,ŀ];linarith
  have rz:(1:ℝ)≤∏p∈ϲ.primeFactors,1/(1-Ϩ h p):=by
   have gZ:∏_p∈ϲ.primeFactors,(1:ℝ)≤∏p∈ϲ.primeFactors,1/(1-Ϩ h p):=by
    apply Ϛ;·intro p _;norm_num
    ·intro p hp;exact uT p hp
   simpa using gZ
  linarith[Å rz R6]
 calc∑ϲ∈(Ã 1 ⌊Ø z⌋₊).filter (fun ϲ=>í ϲ∧ϲ.Coprime (2*h)),(2:ℝ)^(ϲ.primeFactors.card)/ϲ≤∑ϲ∈(Ã 1 ⌊Ø z⌋₊).filter (fun ϲ=>í ϲ∧ϲ.Coprime (2*h)),SelbergSieve.á (Ĝ M h z hz).toBoundingSieve ϲ:=Ò fD
 _≤∑l∈(fg ⌊z⌋₊).divisors.filter (fun l:ℕ=>(l:ℝ)^2≤z),SelbergSieve.á (Ĝ M h z hz).toBoundingSieve l:=by apply Õ (fun ϲ oP=>mu ϲ oP);intro l hl _;apply fY;apply SelbergSieve.Ţ;rw[Æ,ķ]at hl;exact hl.1.1
 _=(Ĝ M h z hz).å:=by rw[ď];simp only[SelbergSieve.å,eD,io];apply É rfl;intro l _;by_cases hl:(l:ℝ)^2≤z<;>simp[hl]
end
section
open Finset Real Filter Asymptotics
open scoped Chebyshev
section
open Real Chebyshev Filter Topology
open scoped ArithmeticFunction.vonMangoldt Chebyshev
lemma nI(hP:∃C:ℝ,0<C∧∀x:ℝ,3≤x→|∑n∈Ã 1 ⌊x⌋₊,Λ n-x|≤C*x/À x^(45:ℕ))(ε:ℝ)(ud:0<ε):∃rX:ℝ,1≤rX∧∀Y:ℝ,rX≤Y→|θ Y-Y|≤ε*Y:=by
 obtain⟨C,hC,h⟩:=hP;have t1:ĳ (fun x:ℝ=>C/À x^(45:ℕ)) ó (𝓝 0):=((Jf (by norm_num)).comp aT).const_div_atTop C;have t2:ĳ (fun x:ℝ=>2*(À x/x^(1/2:ℝ))) ó (𝓝 0):=by simpa using((yk (by norm_num:(0:ℝ)<1/2)).tendsto_div_nhds_zero).const_mul 2
 obtain⟨aH,h1⟩:=Ŝ.mp ((t1.eventually (Vi (half_pos ud))).and (t2.eventually (Vi (half_pos ud))));refine⟨max aH 3,Ŀ (by norm_num) (aA _ _),fun Y hY=>?_⟩;have Tn:3≤Y:=(aA _ _).trans hY;obtain⟨a1,a2⟩:=h1 Y ((cK _ _).trans hY);have x_:0<Y:=by linarith
 have b1:=h Y Tn;have b2:∑n∈Ã 1 ⌊Y⌋₊,Λ n=ψ Y:=rfl;have b3:=abs_psi_sub_theta_le_sqrt_mul_log (x:=Y) (by linarith);have b4:C*Y/À Y^(45:ℕ)≤ε/2*Y:=by rw[mul_div_right_comm];exact Ï a1.le x_.le
 have b5:2*√Y*À Y≤ε/2*Y:=by
  have c1:√Y*√Y=Y:=jM x_.le;have c2:0<√Y:=kN.mpr x_;rw[←ϡ]at a2;have c3:2*√Y*À Y=2*(À Y/√Y)*Y:=by field_simp;rw[ϴ x_.le];ring
  rw[c3];exact Ï a2.le x_.le
 rw[b2]at b1;calc|θ Y-Y|≤|ψ Y-Y|+|ψ Y-θ Y|:=by have:=abs_sub_le (θ Y) (ψ Y) Y;rw[Ϙ (θ Y) (ψ Y)]at this;linarith
 _≤ε*Y:=by linarith
end
lemma rd(ε:ℝ)(ud:0<ε):∃rX:ℝ,1≤rX∧∀Y:ℝ,rX≤Y→|θ Y-Y|≤ε*Y:=nI sol_L28 ε ud
lemma no(a b:ℝ)(h:⌊a⌋₊≤⌊b⌋₊):θ b-θ a=∑i∈æ ⌊a⌋₊ ⌊b⌋₊,if i.Prime then À i else 0:=by simp only[Ut,ď];rw[←Finset.sum_Ioc_consecutive _ (kQ _) h];ring
lemma pr:∃rX:ℝ,4≤rX∧∀Y:ℝ,rX≤Y→(35/100:ℝ)/À Y≤∑p∈(Ã (n5 (Y/2)) (eN Y)).filter Ü,(1:ℝ)/(p:ℝ)∧∑p∈(Ã (n5 (Y/2)) (eN Y)).filter Ü,(1:ℝ)/(p:ℝ)≤(14/10:ℝ)/À (Y/2):=by
 obtain⟨aH,O6,nr⟩:=rd (1/20) (by norm_num);refine⟨2*aH+40,by linarith,fun Y hY=>?_⟩;set P:=(Ã (n5 (Y/2)) (eN Y)).filter Ü with hP;have x_:0≤Y:=by linarith
 have mu:∀p∈P,p.Prime∧Y/2≤(p:ℝ)∧(p:ℝ)≤Y:=by intro p hp;rw[hP,Æ,Ç]at hp;exact⟨hp.2,fO.mp hp.1.1,(eM x_).mp hp.1.2⟩
 have Jw:=nr Y (by linarith);have Jv:=nr (Y/2) (by linarith);have F4:=nr (Y/2-1) (by linarith);set S:=∑p∈P,À p with hS;have OQ:⌊Y/2⌋₊≤⌊Y⌋₊:=Bq (by linarith);have OP:⌊Y/2-1⌋₊≤⌊Y⌋₊:=Bq (by linarith);have Ea:θ Y-θ (Y/2)≤S:=by
  rw[no _ _ OQ,←ď];apply Õ;·intro i hi;rw[Æ,ĩ]at hi;rw[hP,Æ,Ç];refine⟨⟨?_,hi.1.2⟩,hi.2⟩;have:Y/2<(i:ℝ):=(Mk (by linarith)).mp hi.1.1;exact fO.mpr this.le
  ·intro i _ _;exact u6 i
 have Tp:S≤θ Y-θ (Y/2-1):=by
  rw[no _ _ OP,←ď];apply Õ;·intro i hi;obtain⟨MQ,Bz,BB⟩:=mu i hi;rw[Æ,ĩ];refine⟨⟨?_,aW BB⟩,MQ⟩;exact(Mk (by linarith)).mpr (by linarith)
  ·intro i _ _;exact u6 i
 have D1:0<À Y:=Ŧ (by linarith);have hL:0<À (Y/2):=Ŧ (by linarith);have AO:0<Y:=by linarith
 constructor
 ·have fD:∀p∈P,À p/(Y*À Y)≤(1:ℝ)/p:=by
   intro p hp;obtain⟨MQ,Bz,BB⟩:=mu p hp;have GM:(1:ℝ)<p:=by exact_mod_cast MQ.one_lt
   have Ov:À p≤À Y:=ß (by linarith) BB;have Ou:0≤À p:=ä GM.le;rw[ģ (by positivity) (by linarith)];nlinarith[Å BB Ou,Å Ov x_]
  have rs:S/(Y*À Y)≤∑p∈P,(1:ℝ)/p:=by rw[hS,sn];exact Ò fD
  have Pa:(17/40)*Y≤S:=by have h1:=(ij.mp Jw).1;have h2:=(ij.mp Jv).2;linarith
  calc(35/100:ℝ)/À Y≤((17/40)*Y)/(Y*À Y):=by rw[ģ D1 (by positivity)];nlinarith[kI AO D1]
  _≤S/(Y*À Y):=ñ Pa (by positivity)
  _≤_:=rs
 ·have fD:∀p∈P,(1:ℝ)/p≤2/(Y*À (Y/2))*À p:=by
   intro p hp;obtain⟨MQ,Bz,BB⟩:=mu p hp;have w2:(0:ℝ)<p:=by linarith
   have Ov:À (Y/2)≤À p:=ß (by linarith) Bz;have e:(2:ℝ)/(Y*À (Y/2))*À p=(2/Y)*(À p/À (Y/2)):=by field_simp
   rw[e];calc(1:ℝ)/p≤2/Y:=by rw[ģ w2 AO];linarith
   _=2/Y*1:=(ϳ _).symm
   _≤2/Y*(À p/À (Y/2)):=Å ((jc hL).mpr Ov) (by positivity)
  have Pa:S≤(23/40)*Y+1:=by have h1:=(ij.mp Jw).2;have h2:=(ij.mp F4).1;linarith
  calc∑p∈P,(1:ℝ)/p≤∑p∈P,2/(Y*À (Y/2))*À p:=Ò fD
  _=2/(Y*À (Y/2))*S:=by rw[hS,à]
  _≤2/(Y*À (Y/2))*((23/40)*Y+1):=Å Pa (by positivity)
  _≤(14/10:ℝ)/À (Y/2):=by rw[lk,ģ (by positivity) hL];nlinarith[kI AO hL]
lemma tY(H:ℕ)(hH:0<H)(m:ℤ)(hm:|m|<H):∑k∈õ H,È (-2*Ì*Á*((k:ℂ)*(m:ℂ)/(H:ℂ)))=if m=0 then(H:ℂ)else 0:=by
 have TI:(H:ℂ)≠0:=by exact_mod_cast hH.ne'
 set ζ:=È (-2*Ì*Á*((m:ℂ)/(H:ℂ)))with IC;have lH:∀k:ℕ,È (-2*Ì*Á*((k:ℂ)*(m:ℂ)/(H:ℂ)))=ζ^k:=by intro k;rw[IC,←nm];congr 1;ring
 simp_rw[lH];split_ifs with h0;·subst h0;simp[IC]
 ·have NF:ζ≠1:=by
   intro h1;rw[IC,Complex.exp_eq_one_iff]at h1;obtain⟨n,hn⟩:=h1;have Od:(2*(Ì:ℂ)*Á)≠0:=by simp[Real.pi_ne_zero,Complex.I_ne_zero]
   have h2:(m:ℂ)/H=-(n:ℂ):=by apply mul_left_cancel₀ Od;linear_combination-hn
   rw[r8 TI]at h2;have h3:m=-n*H:=by exact_mod_cast h2
   have w3:n≠0:=by rintro rfl;simp at h3;exact h0 h3
   have h4:|m|=|n| *H:=by rw[h3,ii,ve,Œ (Int.natCast_nonneg H)]
   have h5:1≤|n|:=Int.one_le_abs w3;have h6:(0:ℤ)<H:=by exact_mod_cast hH
   nlinarith
  have NE:ζ^H=1:=by
   rw[IC,←nm];have e:(H:ℂ)*(-2*Ì*Á*((m:ℂ)/(H:ℂ)))=((-m:ℤ):ℂ)*(2*Ì*Á):=by push_cast;field_simp
   rw[e,Complex.exp_int_mul_two_pi_mul_I]
  rw[Vj NF,NE,wx,zero_div]
lemma pJ(H k p:ℕ):(Ą ℂ) (È (-2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ))))=È (2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ))):=by rw[←kM];congr 1;simp only[nZ,map_neg,map_div₀,Vf,map_ofNat,cq,sh];ring
lemma sv{f:ℕ→ℕ→ℕ→ℕ→ℕ→ℂ}(K P:Finset ℕ):∑k∈K,∑a∈P,∑b∈P,∑c∈P,∑d∈P,f k a b c d=∑a∈P,∑b∈P,∑c∈P,∑d∈P,∑k∈K,f k a b c d:=by rw[İ];refine É rfl (fun a _=>?_);rw[İ];refine É rfl (fun b _=>?_);rw[İ];refine É rfl (fun c _=>?_);rw[İ]
lemma oN(z:ℂ):((‖z‖^4:ℝ):ℂ)=z*z*(Ą ℂ) z*(Ą ℂ) z:=by
 have h:(‖z‖^2:ℝ)=mO z:=(ĺ z).symm;calc((‖z‖^4:ℝ):ℂ)=(((‖z‖^2:ℝ)):ℂ)^2:=by push_cast;ring
 _=((mO z:ℝ):ℂ)^2:=by rw[h]
 _=(z*(Ą ℂ) z)^2:=by rw[kL]
 _=_:=by ring
lemma mB(H:ℕ)(hH:0<H)(P:Finset ℕ)(hP:∀p∈P,4*p≤H)(a:ℕ→ℝ):∑k∈õ H,‖∑p∈P,((a p:ℝ):ℂ)*È (-2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ)))‖^4=(H:ℝ)*∑fA∈P,∑fT∈P,∑gh∈P,∑gV∈P,if fA+fT=gh+gV then a fA*a fT*a gh*a gV else 0:=by
 rw[←Complex.ofReal_inj,n9];simp_rw[oN];have jW:∀k:ℕ,(∑p∈P,((a p:ℝ):ℂ)*È (-2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ))))*(∑p∈P,((a p:ℝ):ℂ)*È (-2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ))))*(Ą ℂ) (∑p∈P,((a p:ℝ):ℂ)*È (-2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ))))*(Ą ℂ) (∑p∈P,((a p:ℝ):ℂ)*È (-2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ))))=∑fA∈P,∑fT∈P,∑gh∈P,∑gV∈P,((a fA*a fT*a gh*a gV:ℝ):ℂ)*È (-2*Ì*Á*((k:ℂ)*((((gh+gV:ℕ):ℤ)-((fA+fT:ℕ):ℤ):ℤ):ℂ)/(H:ℂ))):=by
  intro k;simp only[T_,nZ,cq,pJ,ř,à];refine É rfl (fun fA _=>É rfl (fun fT _=>É rfl (fun gh _=>É rfl (fun gV _=>?_))));have e:È (-2*Ì*Á*((k:ℂ)*((((gh+gV:ℕ):ℤ)-((fA+fT:ℕ):ℤ):ℤ):ℂ)/(H:ℂ)))=È (-2*Ì*Á*((k:ℂ)*(gh:ℂ)/(H:ℂ)))*È (-2*Ì*Á*((k:ℂ)*(gV:ℂ)/(H:ℂ)))*È (2*Ì*Á*((k:ℂ)*(fA:ℂ)/(H:ℂ)))*È (2*Ì*Á*((k:ℂ)*(fT:ℂ)/(H:ℂ))):=by rw[←ŕ,←ŕ,←ŕ];congr 1;push_cast;ring
  rw[e];simp only[Ϭ];ring
 simp_rw[jW];refine(sv (õ H) P).trans ?_;simp only[Ϭ,ls,n9];rw[à];refine É rfl (fun fA hW=>?_);rw[à];refine É rfl (fun fT h₂=>?_);rw[à];refine É rfl (fun gh xE=>?_);rw[à];refine É rfl (fun gV xD=>?_);have T1:=hP _ hW;have T0:=hP _ h₂;have TZ:=hP _ xE;have TY:=hP _ xD;have hm:|(((gh+gV:ℕ):ℤ)-((fA+fT:ℕ):ℤ):ℤ)|<H:=by rw[abs_lt];constructor<;>push_cast<;>omega
 rw[←à,tY H hH _ hm];by_cases h:fA+fT=gh+gV
 ·have h':(((gh+gV:ℕ):ℤ)-((fA+fT:ℕ):ℤ):ℤ)=0:=by rw[h];ring
  rw[ŉ h',ŉ h];push_cast;ring
 ·have h':(((gh+gV:ℕ):ℤ)-((fA+fT:ℕ):ℤ):ℤ)≠0:=by
   intro Rk;apply h;have:((fA+fT:ℕ):ℤ)=((gh+gV:ℕ):ℤ):=by linarith
   exact_mod_cast this
  rw[κ h',κ h];simp
def ϱ(x:ℕ):Finset ℕ:=(Ã 1 x).filter Ü
def dO(x:ℕ):ℝ:=∑a∈ϱ x,∑b∈ϱ x,∑c∈ϱ x,∑d∈ϱ x,if a+b=c+d then(1:ℝ)else 0
def R_L01(x h:ℕ):ℕ:=((ϱ x).filter (fun d=>d+h∈ϱ x)).card
def qa(x h:ℕ):ℕ:=((Ã 1 x).filter (fun n=>Ü n∧Ü (n+h))).card
lemma lx(x a c:ℕ)(Tk:a≤c):(∑b∈ϱ x,∑d∈ϱ x,if a+b=c+d then(1:ℝ)else 0)=R_L01 x (c-a):=by
 rw[İ];have h1:∀d,(∑b∈ϱ x,if a+b=c+d then(1:ℝ)else 0)=if d+(c-a)∈ϱ x then 1 else 0:=by
  intro d;have e:∀b,(a+b=c+d)↔(b=d+(c-a)):=by intro b;omega
  simp_rw[e];rw[xt]
 simp_rw[h1];rw[qi];rfl
lemma qp(x a c:ℕ)(xd:c≤a):(∑b∈ϱ x,∑d∈ϱ x,if a+b=c+d then(1:ℝ)else 0)=R_L01 x (a-c):=by
 have h1:∀b,(∑d∈ϱ x,if a+b=c+d then(1:ℝ)else 0)=if b+(a-c)∈ϱ x then 1 else 0:=by
  intro b;have e:∀d,(a+b=c+d)↔(d=b+(a-c)):=by intro d;omega
  simp_rw[e];rw[xt]
 simp_rw[h1];rw[qi];rfl
lemma R_zero_L01(x:ℕ):R_L01 x 0=(ϱ x).card:=by unfold R_L01;congr 1;apply Finset.filter_true_of_mem;intro d hd;simpa using hd
lemma oL(x:ℕ):∑a∈ϱ x,∑c∈ϱ x,(if a<c then(R_L01 x (c-a):ℝ)else 0)=∑h∈Ã 1 x,(R_L01 x h:ℝ)^2:=by
 have hQ:∀c∈ϱ x,1≤c∧c≤x:=by intro c hc;unfold ϱ at hc;rw[Æ,Ç]at hc;exact hc.1
 have Nw:∀a∈ϱ x,∑c∈ϱ x,(if a<c then(R_L01 x (c-a):ℝ)else 0)=∑h∈Ã 1 x,(if a+h∈ϱ x then(R_L01 x h:ℝ)else 0):=by
  intro a _;rw[←ď,←ď];apply qh (fun c=>c-a) (fun h=>a+h)
  ·intro c hc;simp only[Æ]at hc⊢;obtain⟨QT,Tk⟩:=hc;have:=hQ c QT;refine⟨Ç.mpr ⟨by omega,by omega⟩,?_⟩;have e:a+(c-a)=c:=by omega
   rw[e];exact QT
  ·intro h hh;simp only[Æ,Ç]at hh⊢;exact⟨hh.2,by omega⟩
  ·intro c hc;simp only[Æ]at hc;omega
  ·intro h hh;omega
  ·intro c _;rfl
 rw[É rfl Nw,İ];refine É rfl (fun h _=>?_);rw[←ď,ļ,ϖ];unfold R_L01;ring
lemma sy(x:ℕ):dO x=((ϱ x).card:ℝ)^2+2*∑h∈Ã 1 x,(R_L01 x h:ℝ)^2:=by
 unfold dO;have ro:∀a∈ϱ x,(∑b∈ϱ x,∑c∈ϱ x,∑d∈ϱ x,if a+b=c+d then(1:ℝ)else 0)=∑c∈ϱ x,((if a=c then((ϱ x).card:ℝ)else 0)+(if a<c then(R_L01 x (c-a):ℝ)else 0)+(if c<a then(R_L01 x (a-c):ℝ)else 0)):=by
  intro a _;rw[İ];refine É rfl (fun c _=>?_);rcases Rr a c with h|h|h;·rw[lx x a c h.le,κ h.ne,ŉ h,κ (by omega)];ring
  ·subst h;rw[lx x a a ϫ,Nat.sub_self,R_zero_L01];simp
  ·rw[qp x a c h.le,κ (by omega),κ (by omega),ŉ h];ring
 rw[É rfl ro];simp only[Ŕ];have h1:∑a∈ϱ x,∑c∈ϱ x,(if a=c then((ϱ x).card:ℝ)else 0)=((ϱ x).card:ℝ)^2:=by rw[É rfl (fun a ha=>by rw[Finset.sum_ite_eq,ŉ ha])];rw[ļ,ϖ];ring
 have h3:∑a∈ϱ x,∑c∈ϱ x,(if c<a then(R_L01 x (a-c):ℝ)else 0)=∑h∈Ã 1 x,(R_L01 x h:ℝ)^2:=by rw[İ];exact oL x
 rw[h1,oL x,h3];ring
lemma R_le_D_L01(x h:ℕ):R_L01 x h≤qa x h:=by unfold R_L01 qa;apply Ū;intro d hd;unfold ϱ at hd;simp only[Æ,Ç]at hd⊢;exact⟨hd.1.1,hd.1.2,hd.2.2⟩
lemma yi(x h:ℕ)(hh:¬2∣h):qa x h≤1:=by
 unfold qa;have ϰ:(Ã 1 x).filter (fun n=>Ü n∧Ü (n+h))⊆{2}:=by
  intro n hn;simp only[Æ]at hn;obtain⟨_,hp,hq⟩:=hn;have h2:=hp.two_le;rcases hp.eq_two_or_odd with h'|h';·simp[h']
  ·rcases hq.eq_two_or_odd with Rk|Rk;·omega
   ·omega
 calc _≤({2}:Finset ℕ).card:=Ū ϰ
 _=1:=rfl
lemma nJ(N:ℕ):∑d∈Ã 1 N,(6:ℝ)^(d.primeFactors.card)≤(N:ℝ)^4:=by
 calc
 ∑d∈Ã 1 N,(6:ℝ)^(d.primeFactors.card)≤∑_d∈Ã 1 N,(N:ℝ)^3:=by
  apply Ò;intro d hd;rw[Ç]at hd;have h2:2^d.primeFactors.card≤d:=(Finset.pow_card_le_prod _ _ _ (fun p hp=>(ù hp).two_le)).trans (ũ (by omega) (uh d));have L2:(2:ℝ)^d.primeFactors.card≤(d:ℝ):=by exact_mod_cast h2
  have S9:(d:ℝ)≤N:=by exact_mod_cast hd.2
  calc(6:ℝ)^d.primeFactors.card≤(8:ℝ)^d.primeFactors.card:=ē (by norm_num) (by norm_num) _
  _=((2:ℝ)^d.primeFactors.card)^3:=by rw[←sD,ak,sD];norm_num
  _≤(d:ℝ)^3:=ē (by positivity) L2 3
  _≤(N:ℝ)^3:=ē (by positivity) S9 3
 _=(N:ℝ)^4:=by rw[ļ,dn,ϖ];push_cast;ring
def aa(ϲ:ℕ):ℝ:=(2:ℝ)^(ϲ.primeFactors.card)/ϲ
lemma ja(ϲ:ℕ):0≤aa ϲ:=by unfold aa;positivity
lemma uY{k l:ℕ}(x0:Û k l):aa (k*l)=aa k*aa l:=by unfold aa;rw[P6 x0,qE (P8 x0),nY];push_cast;rw[mul_div_mul_comm]
lemma nT{k:ℕ}(hk:í k):aa k=∏p∈k.primeFactors,(2:ℝ)/p:=by
 unfold aa;rw[fn,fQ];congr 1;conv_lhs=>rw[←Ŗ hk]
 push_cast;rfl
lemma iR(m:ℕ)(hm:m≠0):∑k∈m.divisors.filter í,aa k≤∏p∈m.primeFactors,(1+(2:ℝ)/p):=by
 rw[cw];have we:sa Dx ↑(m.divisors.filter í):=by intro k hk l hl x0;simp only[Finset.coe_filter,Dt]at hk hl;rw[←Ŗ hk.2,←Ŗ hl.2,x0]
 calc∑k∈m.divisors.filter í,aa k=∑k∈m.divisors.filter í,∏p∈k.primeFactors,(2:ℝ)/p:=by refine É rfl (fun k hk=>?_);rw[Æ]at hk;exact nT hk.2
 _=∑S∈(m.divisors.filter í).image Dx,∏p∈S,(2:ℝ)/p:=(ee (f:=fun S:Finset ℕ=>∏p∈S,(2:ℝ)/(p:ℝ)) we).symm
 _≤∑S∈m.primeFactors.powerset,∏p∈S,(2:ℝ)/p:=by
  apply Õ;·intro S hS;rw[bG]at hS;obtain⟨k,hk,rfl⟩:=hS;rw[Æ,ķ]at hk;rw[ex];exact xp hk.1.1 hm
  ·intro S _ _;apply oi;intro p _;positivity
lemma tZ(w m:ℕ)(hm:1≤ m):∑ϲ∈(Ã 1 w).filter (fun ϲ=>í ϲ∧ϲ.Coprime 1),aa ϲ≤((m:ℝ)/(ľ m))^2*∑ϲ∈(Ã 1 w).filter (fun ϲ=>í ϲ∧ϲ.Coprime m),aa ϲ:=by
 set S1:=(Ã 1 w).filter (fun ϲ=>í ϲ∧ϲ.Coprime 1)with hS1;set Sm:=(Ã 1 w).filter (fun ϲ=>í ϲ∧ϲ.Coprime m)with O9;set Dm:=m.divisors.filter í with Q';let φ:ℕ→ℕ×ℕ:=fun n=>(č n m,n/č n m);have tM:∀n∈S1,č n m*(n/č n m)=n∧Û (č n m) (n/č n m)∧φ n∈Dm×ˢSm:=by
  intro n hn;rw[hS1,Æ,Ç]at hn;obtain⟨⟨es,SI⟩,iW,_⟩:=hn;have bv:č n m*(n/č n m)=n:=ĉ (Δ n m);have Go:í (č n m*(n/č n m)):=by rw[bv];exact iW
  have d0:Û (č n m) (n/č n m):=(mK.mp Go).1;have G3:0<n/č n m:=by
   rcases dm (n/č n m)with h0|h0;·rw[h0,aP]at bv;omega
   ·exact h0
  refine⟨bv,d0,?_⟩;rw[c0];refine⟨?_,?_⟩;·rw[Q',Æ,ķ];exact⟨⟨bt n m,by omega⟩,(mK.mp Go).2.1⟩
  ·rw[O9,Æ,Ç];refine⟨⟨G3,(m1 n _).trans SI⟩,(mK.mp Go).2.2,?_⟩;apply Bs;intro p hp GA Kc;have Oc:p∣n:=GA.trans (Br (Δ n m));have SF:p∣č n m:=yu Oc Kc;have h1:p∣č (č n m) (n/č n m):=yu SF GA;rw[P7 d0,Nc]at h1;exact hp.one_lt.ne' h1
 have we:sa φ ↑S1:=by
  intro n hn n' IG h;have e1:=(tM n hn).1;have e2:=(tM n' IG).1;simp only[φ,j2]at h;calc n=č n m*(n/č n m):=e1.symm
  _=č n' m*(n'/č n' m):=by rw[h.2,h.1]
  _=n':=e2
 calc
 ∑ϲ∈S1,aa ϲ=∑n∈S1,aa (φ n).1*aa (φ n).2:=by
  refine É rfl (fun n hn=>?_);obtain⟨bv,d0,_⟩:=tM n hn;conv_lhs=>rw[←bv]
  exact uY d0
 _=∑y∈S1.image φ,aa y.1*aa y.2:=(ee (f:=fun y:ℕ×ℕ=>aa y.1*aa y.2) we).symm
 _≤∑y∈Dm×ˢSm,aa y.1*aa y.2:=by
  apply Õ;·intro y hy;rw[bG]at hy;obtain⟨n,hn,rfl⟩:=hy;exact(tM n hn).2.2
  ·intro y _ _;exact Ř (ja _) (ja _)
 _=(∑k∈Dm,aa k)*∑l∈Sm,aa l:=by rw[jr,oh]
 _≤((m:ℝ)/(ľ m))^2*∑l∈Sm,aa l:=by
  apply Ï _ (ĝ (fun l _=>ja l));calc∑k∈Dm,aa k≤∏p∈m.primeFactors,(1+(2:ℝ)/p):=iR m (by omega)
  _≤∏p∈m.primeFactors,(1+Ĭ p):=by
   apply Ϛ
   ·intro p hp;have:(0:ℝ)≤2/p:=by positivity
    linarith
   ·intro p hp;have Ck:(2:ℝ)≤p:=by exact_mod_cast(ù hp).two_le
    have GM:(0:ℝ)<(p:ℝ)-1:=by linarith
    unfold Ĭ;rw[qw,ģ (by linarith) (by positivity)];nlinarith
  _=((m:ℝ)/(ľ m))^2:=(c8 hm).symm
def bg(p:ℕ):ℝ:=Ĭ p*(2+Ĭ p)
lemma iP{p:ℕ}(hp:2≤p):Ĭ p≤3:=by
 have h2:(2:ℝ)≤p:=by exact_mod_cast hp
 unfold Ĭ;rw[Ņ (by nlinarith)];nlinarith
lemma gS(N:ℕ):∑h∈Ã 1 N,((h:ℝ)/(ľ h))^4≤10^9*N:=by
 classical
  rcases dm N with rfl|hN;·simp
  have Q3:(0:ℝ)≤(N:ℝ):=Č N;set P:=(Ã 1 N).filter Ü with LD;have k9:∀p∈P,Ü p:=fun p hp=>(Æ.mp hp).2;have Ql:∀p∈P,0≤bg p:=fun p hp=>by have:=eC (k9 p hp).two_le;unfold bg;positivity
  have M1:∀S∈P.powerset,∀p∈S,Ü p:=fun S hS p hp=>k9 p (ex.mp hS hp);have NR:∀S∈P.powerset,0≤∏p∈S,bg p:=fun S hS=>oi fun p hp=>Ql p (ex.mp hS hp);have jW:∑p∈P,bg p/(p:ℝ)≤20:=by
   have uF:∀p∈P,bg p/(p:ℝ)≤5*(2/(((p:ℝ)-1)^2)):=by
    intro p hp;have h2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast(k9 p hp).two_le
    have GM:(0:ℝ)<(p:ℝ)-1:=by linarith
    have w2:(0:ℝ)<(p:ℝ):=by linarith
    have Qv:=eC (k9 p hp).two_le;have Sk:=iP (k9 p hp).two_le;have Si:Ĭ p/(p:ℝ)≤2/(((p:ℝ)-1)^2):=by unfold Ĭ;rw[Bk,ģ (kI (ť GM 2) w2) (ť GM 2)];nlinarith[ÿ ((p:ℝ)-1)]
    calc bg p/(p:ℝ)=(2+Ĭ p)*(Ĭ p/(p:ℝ)):=by unfold bg;ring
    _≤5*(Ĭ p/(p:ℝ)):=Ï (by linarith) (by positivity)
    _≤5*(2/(((p:ℝ)-1)^2)):=Å Si (by norm_num)
   calc∑p∈P,bg p/(p:ℝ)≤∑p∈P,5*(2/(((p:ℝ)-1)^2)):=Ò uF
   _=5*∑p∈P,2/(((p:ℝ)-1)^2):=by rw[à]
   _≤5*∑n∈Ã 2 N,2/(((n:ℝ)-1)^2):=by
    apply Å _ (by norm_num);apply Õ;·intro p hp;rw[Ç];exact⟨(k9 p hp).two_le,(Ç.mp (Æ.mp hp).1).2⟩
    ·intro n _ _;positivity
   _≤5*(4-4/(N:ℝ)):=Å (lB N hN) (by norm_num)
   _≤20:=by
    have:(0:ℝ)≤4/(N:ℝ):=by positivity
    linarith
  have Cj:∀h∈Ã 1 N,((h:ℝ)/(ľ h))^4=∏p∈h.primeFactors,(1+bg p):=by
   intro h hh;have e:=c8 (Ç.mp hh).1;calc((h:ℝ)/(ľ h))^4=(((h:ℝ)/(ľ h))^2)^2:=by ring
   _=(∏p∈h.primeFactors,(1+Ĭ p))^2:=by rw[e]
   _=∏p∈h.primeFactors,(1+bg p):=by rw[←qV];refine aN rfl (fun p _=>?_);unfold bg;ring
  have rt:∑h∈Ã 1 N,((h:ℝ)/(ľ h))^4=∑S∈P.powerset,∑h∈(Ã 1 N).filter (fun h=>(∏p∈S,p)∣h),∏p∈S,bg p:=by rw[←jv N (fun S=>∏p∈S,bg p)];refine É rfl fun h hh=>?_;rw[Cj h hh,cw]
  have jX:∀S∈P.powerset,∑h∈(Ã 1 N).filter (fun h=>(∏p∈S,p)∣h),∏p∈S,bg p=((N/∏p∈S,p:ℕ):ℝ)*∏p∈S,bg p:=by intro S _;rw[ļ];rw[show Ã 1 N=æ 0 N from rfl,Nat.Ioc_filter_dvd_card_eq_div];rw[ϖ]
  rw[rt,É rfl jX];calc
  ∑S∈P.powerset,((N/∏p∈S,p:ℕ):ℝ)*∏p∈S,bg p≤∑S∈P.powerset,(N:ℝ)*∏p∈S,(bg p/(p:ℝ)):=by
   apply Ò;intro S hS;have h1:((N/∏p∈S,p:ℕ):ℝ)≤(N:ℝ)/((∏p∈S,p:ℕ):ℝ):=EA;calc((N/∏p∈S,p:ℕ):ℝ)*∏p∈S,bg p≤(N:ℝ)/((∏p∈S,p:ℕ):ℝ)*∏p∈S,bg p:=Ï h1 (NR S hS)
   _=(N:ℝ)*∏p∈S,(bg p/(p:ℝ)):=by rw[is,fn];ring
  _=(N:ℝ)*∑S∈P.powerset,∏p∈S,(bg p/(p:ℝ)):=by rw[à]
  _=(N:ℝ)*∏p∈P,(1+bg p/(p:ℝ)):=by rw[cw]
  _≤(N:ℝ)*∏p∈P,Â (bg p/(p:ℝ)):=by
   apply Å _ Q3;apply Ϛ
   ·intro p hp;have hw:=Ql p hp;have w2:(0:ℝ)<(p:ℝ):=by exact_mod_cast(k9 p hp).pos
    positivity
   ·intro p _;have:=Ú (bg p/(p:ℝ));linarith
  _=(N:ℝ)*Â (∑p∈P,bg p/(p:ℝ)):=by rw[vi]
  _≤(N:ℝ)*Â 20:=Å (þ.mpr jW) Q3
  _≤10^9*(N:ℝ):=by
   have L1:Â 20≤10^9:=by
    have h1:Â 1≤2.7182818286:=au.le;have h4:Â 20=Â 1^20:=by rw[Real.exp_one_pow];norm_num
    rw[h4];calc Â 1^20≤(2.7182818286:ℝ)^20:=ē (Ý 1).le h1 20
    _≤10^9:=by norm_num
   nlinarith[Ý (20:ℝ)]
set_option maxHeartbeats 1000000 in lemma wv:∃A:ℝ,0<A∧∃fd:ℕ,1≤fd∧∀x:ℕ,fd≤x→∀h:ℕ,2≤h→2∣h→(qa x h:ℝ)≤A*x*((h:ℝ)/(ľ h))^2/À x^2+3*Ø x:=by
 obtain⟨eJ,s4,uq,JH⟩:=fG;refine⟨1024/eJ,by positivity,max (2^32) ((2*(uq+3))^16),I3 j3,fun x hx h UM iY=>?_⟩;have Qj:2^32≤x:=(cK _ _).trans hx;have JG:(2:ℝ)^32≤x:=by exact_mod_cast Qj
 have R9:((2*(uq+3):ℕ):ℝ)^16≤x:=by exact_mod_cast(aA _ _).trans hx
 have yD:(1:ℝ)≤x:=Ŀ (by norm_num) JG;have zs:(0:ℝ)<x:=by linarith
 have NP:1≤x:=Ŀ j3 Qj;set z:ℝ:=(x:ℝ)^((1:ℝ)/8)with hz;have NJ:1≤z:=eu yD (by norm_num);set t:ℝ:=(x:ℝ)^((1:ℝ)/16)with ht;clear_value z t;have Gj:Ø z=t:=by rw[hz,ht,ϡ,←am zs.le];norm_num
 obtain⟨w,hw⟩:∃w:ℕ,w=⌊t⌋₊:=⟨_,rfl⟩;have DZ:32*À 2≤À x:=by have h1:=ß (by positivity) JG;rwa[Ĵ]at h1
 have Sl:2*((uq:ℝ)+3)≤t:=by have h1:=dR (by positivity) R9 (by norm_num:(0:ℝ)≤1/16);rw[←ŋ,←am (by positivity),show((16:ℕ):ℝ)*(1/16:ℝ)=1 by norm_num,kO]at h1;push_cast at h1;rw[ht];exact h1
 have UU:(0:ℝ)≤uq:=Č uq;have Qv:0<t:=by linarith
 have Qk:uq+3≤w:=by rw[hw];apply aW;push_cast;linarith
 have Sb:t/2≤(w:ℝ):=by have:=bj t;rw[←hw]at this;linarith
 have w5:À t=À x/16:=by rw[ht,ug zs];ring
 have KC:À x/32≤À w:=by have h1:=ß (by positivity) Sb;rw[Ů Qv.ne' (by norm_num),w5]at h1;linarith
 have UB:(3:ℝ)≤w:=by exact_mod_cast(Ŀ (by omega) Qk:3≤w)
 have GZ:1≤À w:=by rw[vh (by linarith)];have:=au;linarith
 have By:=kY x h z NJ iY (by omega) NP;have hG:=g' x h z NJ iY (by omega);obtain⟨G,Ef⟩:∃G,G=(Ĝ x h z NJ).å:=⟨_,rfl⟩;rw[←Ef]at hG By;clear Ef;rw[Gj]at hG;have D3:((1:ℕ):ℝ)≤À (w:ℝ)^3:=by rw[ϔ];exact mD GZ
 have Q9:=JH w (Ŀ (Nat.le_add_right _ _) Qk) 1 ϫ D3;have Hn:=tZ w (2*h) (by omega);simp only[aa]at Hn;simp only[Nat.totient_one,ϔ,Bj,vb,ϳ]at Q9;rw[←hw]at hG;have B_:ľ (2*h)=2*ľ h:=Nat.totient_mul_of_prime_of_dvd u8 iY;have Jt:(0:ℝ)<ľ h:=by exact_mod_cast mZ.mpr (by omega)
 have nN:((2*h:ℕ):ℝ)/(ľ (2*h))=(h:ℝ)/(ľ h):=by rw[B_];push_cast;field_simp
 rw[nN]at Hn;set ρ:ℝ:=(h:ℝ)/(ľ h)with xH;have R5:0<ρ:=by
  rw[xH];have:(0:ℝ)<h:=by exact_mod_cast(by omega:0<h)
  positivity
 set L:=À (x:ℝ)with hL;clear_value ρ L;have Ed:0<L:=by have:0<À 2:=Ŧ (by norm_num);linarith
 have Ee:eJ*L^2/(1024*ρ^2)≤G:=by
  have h1:eJ*(L/32)^2≤eJ*À w^2:=by apply Å _ s4.le;exact ē (by positivity) KC 2
  have h2:eJ*À w^2≤ρ^2*G:=Ŀ Q9 (Ŀ Hn (Å hG (by positivity)));rw[Ņ (by positivity)];calc eJ*L^2=1024*(eJ*(L/32)^2):=by ring
  _≤1024*(ρ^2*G):=by linarith
  _=G*(1024*ρ^2):=by ring
 have Q8:0<G:=è (by positivity) Ee;have DX:(x:ℝ)/G≤1024/eJ*x*ρ^2/L^2:=by
  calc(x:ℝ)/G≤(x:ℝ)/(eJ*L^2/(1024*ρ^2)):=ą zs.le (by positivity) Ee
  _=1024/eJ*x*ρ^2/L^2:=by field_simp
 have Su:=nJ ⌊z⌋₊;have Uz:((⌊z⌋₊:ℕ):ℝ)^4≤Ø x:=by
  have h1:((⌊z⌋₊:ℕ):ℝ)≤z:=Ċ (by linarith);calc((⌊z⌋₊:ℕ):ℝ)^4≤z^4:=ē (by positivity) h1 4
  _=Ø x:=by rw[hz,ϡ,←ŋ,←am zs.le];norm_num
 have Uy:z≤Ø x:=by rw[hz,ϡ];exact Ę yD (by norm_num)
 have oa:1≤Ø x:=by rw[qQ];exact yD
 calc(qa x h:ℝ)≤(x:ℝ)/G+∑d∈Ã 1 ⌊z⌋₊,(6:ℝ)^(d.primeFactors.card)+(z+1):=By
 _≤1024/eJ*x*ρ^2/L^2+3*Ø x:=by linarith
lemma pF:∃K:ℝ,0<K∧∃x₀:ℕ,2≤x₀∧∀x:ℕ,x₀≤x→dO x≤K*(x:ℝ)^3/À (x:ℝ)^4:=by
 obtain⟨A,hA,fd,JC,hD⟩:=wv;have Ld:∀ᶠy:ℝ in ó,À y^4≤(1/65)*y:=by have h1:=(isLittleO_pow_log_id_atTop (n:=4)).bound (by norm_num:(0:ℝ)<1/65);filter_upwards[h1,fL (1:ℝ)]with y hy si;have hl:0≤À y:=ä si;rw[ew,ew,Œ (gr hl 4),id,Œ (by linarith)]at hy;exact hy
 obtain⟨L8,Lz⟩:=Ŝ.mp Ld;refine⟨4*A^2*10^9+1,by positivity,max (max fd 3) ⌈L8⌉₊,I3 (le_max_of_le_right (by norm_num)),fun x hx=>?_⟩;have F7:fd≤x:=Ŀ (cK _ _) (Ŀ (cK _ _) hx);have R':3≤x:=Ŀ (aA _ _) (Ŀ (cK _ _) hx);have NO:L8≤(x:ℝ):=by have:=Ŀ (aA _ _) hx;exact(fO.mp this)
 have R_:(3:ℝ)≤x:=by exact_mod_cast R'
 have zs:(0:ℝ)<x:=by linarith
 set L:=À (x:ℝ)with hL;have Ed:0<L:=Ŧ (by linarith);have UY:L^4≤(1/65)*x:=Lz x NO;have oa:1≤Ø x:=by rw[qQ];linarith
 set b:ℝ:=3*Ø x+1 with hb;have QY:0≤b:=by positivity
 have Th:b^2≤16*x:=by have iW:Ø x^2=x:=ϴ zs.le;nlinarith
 have Tr:∀h∈Ã 1 x,(R_L01 x h:ℝ)^2≤2*(A^2*(x:ℝ)^2/L^4)*((h:ℝ)/(ľ h))^4+2*b^2:=by
  intro h hh;rw[Ç]at hh;set a:ℝ:=A*x*((h:ℝ)/(ľ h))^2/L^2 with ha;have rN:0≤a:=by rw[ha];positivity
  have Ts:(R_L01 x h:ℝ)≤a+b:=by
   have h1:(R_L01 x h:ℝ)≤qa x h:=by exact_mod_cast R_le_D_L01 x h
   by_cases h2:2∣h;·have:=hD x F7 h (by omega) h2;linarith
   ·have:=yi x h h2;have h3:(qa x h:ℝ)≤1:=by exact_mod_cast this
    linarith
  have Tt:(0:ℝ)≤R_L01 x h:=Č _;have iW:(R_L01 x h:ℝ)^2≤(a+b)^2:=ē Tt Ts 2;have tS:(a+b)^2≤2*a^2+2*b^2:=by nlinarith[ÿ (a-b)]
  have UR:a^2=A^2*(x:ℝ)^2/L^4*((h:ℝ)/(ľ h))^4:=by rw[ha];field_simp
  linarith
 have Qw:∑h∈Ã 1 x,(R_L01 x h:ℝ)^2≤2*(A^2*(x:ℝ)^2/L^4)*(10^9*x)+2*b^2*x:=by
  calc∑h∈Ã 1 x,(R_L01 x h:ℝ)^2≤∑h∈Ã 1 x,(2*(A^2*(x:ℝ)^2/L^4)*((h:ℝ)/(ľ h))^4+2*b^2):=Ò Tr
  _=2*(A^2*(x:ℝ)^2/L^4)*∑h∈Ã 1 x,((h:ℝ)/(ľ h))^4+2*b^2*x:=by rw[Ŕ,à,ļ,dn,ϖ];push_cast;ring
  _≤2*(A^2*(x:ℝ)^2/L^4)*(10^9*x)+2*b^2*x:=by gcongr;exact gS x
 have hQ:((ϱ x).card:ℝ)≤x:=by
  have:(ϱ x).card≤x:=by
   unfold ϱ;calc _≤(Ã 1 x).card:=Finset.card_filter_le _ _
   _=x:=by simp
  exact_mod_cast this
 rw[sy,ń (by positivity)];have UW:((ϱ x).card:ℝ)^2≤(x:ℝ)^2:=ē (Č _) hQ 2;have DX:((ϱ x).card:ℝ)^2+2*∑h∈Ã 1 x,(R_L01 x h:ℝ)^2≤4*A^2*10^9*(x:ℝ)^3/L^4+65*(x:ℝ)^2:=by
  have e:2*(2*(A^2*(x:ℝ)^2/L^4)*(10^9*x))=4*A^2*10^9*(x:ℝ)^3/L^4:=by ring
  nlinarith
 have bv:(4*A^2*10^9*(x:ℝ)^3/L^4+65*(x:ℝ)^2)*L^4=4*A^2*10^9*(x:ℝ)^3+65*(x:ℝ)^2*L^4:=by field_simp
 have Sa:65*(x:ℝ)^2*L^4≤(x:ℝ)^3:=by
  have:65*L^4≤x:=by linarith
  nlinarith[ÿ (x:ℝ)]
 calc(((ϱ x).card:ℝ)^2+2*∑h∈Ã 1 x,(R_L01 x h:ℝ)^2)*L^4≤(4*A^2*10^9*(x:ℝ)^3/L^4+65*(x:ℝ)^2)*L^4:=Ï DX (by positivity)
 _≤(4*A^2*10^9+1)*(x:ℝ)^3:=by rw[bv];linarith
lemma bS{s t:Finset ℕ}{F G:ℕ→ℝ}(hst:s⊆t)(TJ:∀a∈s,F a≤G a)(hG:∀a∈t,0≤G a):∑a∈s,F a≤∑a∈t,G a:=(Ò TJ).trans (Õ hst (fun a ha _=>hG a ha))
lemma ut(P S:Finset ℕ)(M2:P⊆S)(f:ℕ→ℝ)(M:ℝ)(La:∀p∈P,0≤f p)(K_:∀p∈P,f p≤M):∑fA∈P,∑fT∈P,∑gh∈P,∑gV∈P,(if fA+fT=gh+gV then f fA*f fT*f gh*f gV else 0)≤M^4*∑a∈S,∑b∈S,∑c∈S,∑d∈S,(if a+b=c+d then(1:ℝ)else 0):=by
 have hM:∀p∈P,0≤M:=fun p hp=>(La p hp).trans (K_ p hp);by_cases Q2:P=∅
 ·subst Q2;simp only[gI];apply Ř
  ·rcases PX 0 M with h|h;·positivity
   ·positivity
  ·repeat(apply ĝ;intro _ _)
   split_ifs<;>norm_num
 obtain⟨p₀,J'⟩:=Finset.nonempty_iff_ne_empty.mpr Q2;have HO:=hM p₀ J';simp only[à,mul_ite,ϳ,aP];have hG:∀(a b c d:ℕ),0≤(if a+b=c+d then M^4 else(0:ℝ)):=by intro a b c d;split_ifs<;>positivity
 refine bS M2 (fun fA hW=>?_) (fun a _=>ĝ (fun b _=>ĝ (fun c _=>ĝ (fun d _=>hG a b c d))));refine bS M2 (fun fT h₂=>?_) (fun b _=>ĝ (fun c _=>ĝ (fun d _=>hG fA b c d)));refine bS M2 (fun gh xE=>?_) (fun c _=>ĝ (fun d _=>hG fA fT c d));refine bS M2 (fun gV xD=>?_) (fun d _=>hG fA fT gh d);split_ifs
 ·have e:M^4=M*M*M*M:=by ring
  rw[e];have:=La fA hW;have:=La fT h₂;have:=La gh xE;have:=La gV xD;gcongr;·exact K_ fA hW
  ·exact K_ fT h₂
  ·exact K_ gh xE
  ·exact K_ gV xD
 ·exact ϫ
lemma zq(δ:ℝ)(DH:0<δ)(Jz:δ≤1/4):∃(C:ℝ)(pL:ℕ),0<C∧2≤pL∧∀H:ℕ,pL≤H→let Dc:Finset ℕ:=(Ã (n5 (δ*(H:ℝ)/2)) (eN (δ*(H:ℝ)))).filter Ü;1/(4*À (H:ℝ))≤(∑p∈Dc,(1:ℝ)/(p:ℝ))∧(∑p∈Dc,(1:ℝ)/(p:ℝ))≤2/À (H:ℝ)∧∑k∈õ H,‖∑p∈Dc,((1:ℂ)/(p:ℂ))*È (-2*Ì*Á*((k:ℂ)*(p:ℂ)/(H:ℂ)))‖^4≤C/À (H:ℝ)^4:=by
 obtain⟨rX,O7,Gu⟩:=pr;obtain⟨K,hK,x₀,NM,hE⟩:=pF;have R7:δ<1:=by linarith
 have ev:∀ᶠH:ℕ in ó,rX≤δ*H∧(x₀:ℝ)+1≤δ*H∧4≤δ*H∧(7/10)*À H≤À (δ*H/2)∧2≤H:=by
  have t1:ĳ (fun H:ℕ=>δ*(H:ℝ)) ó ó:=Tendsto.const_mul_atTop DH aR;have t2:ĳ (fun H:ℕ=>À (H:ℝ)) ó ó:=aT.comp aR;filter_upwards[t1.eventually_ge_atTop rX,t1.eventually_ge_atTop ((x₀:ℝ)+1),t1.eventually_ge_atTop 4,t2.eventually_ge_atTop (-(10/3)*À (δ/2)),fL 2]with H h1 h2 h3 h4 h5;refine⟨h1,h2,h3,?_,h5⟩;have Pm:(0:ℝ)<H:=by exact_mod_cast(by omega:0<H)
  rw[show δ*(H:ℝ)/2=(H:ℝ)*(δ/2)by ring,ap Pm.ne' (by positivity)];linarith
 obtain⟨wu,LP⟩:=Ŝ.mp ev;refine⟨256*K/δ,max wu 2,by positivity,aA _ _,fun H hH=>?_⟩;obtain⟨hY,US,UT,D2,U0⟩:=LP H (Ŀ (cK _ _) hH);dsimp only;set Y:=δ*(H:ℝ)with AP;set P:=(Ã (n5 (Y/2)) (eN Y)).filter Ü with hP;obtain⟨Ow,NV⟩:=Gu Y hY;have Pm:(0:ℝ)<H:=by exact_mod_cast(by omega:0<H)
 have TH:(1:ℝ)<H:=by exact_mod_cast(by omega:1<H)
 have Tm:Y≤H:=by rw[AP];nlinarith
 have x_:0<Y:=by linarith
 have TC:0<À H:=Ŧ TH;have TB:0<À Y:=Ŧ (by linarith);have Pf:À Y≤À H:=ß x_ Tm;refine⟨?_,?_,?_⟩
 ·calc 1/(4*À H)=(1/4)/À H:=by ring
  _≤(35/100)/À H:=ñ (by norm_num) TC.le
  _≤(35/100)/À Y:=ą (by norm_num) TB Pf
  _≤_:=Ow
 ·calc _≤(14/10:ℝ)/À (Y/2):=NV
  _≤(14/10:ℝ)/((7/10)*À H):=ą (by norm_num) (by positivity) D2
  _=2/À H:=by field_simp;ring
 ·have DW:∀p∈P,p.Prime∧Y/2≤(p:ℝ)∧(p:ℝ)≤Y:=by intro p hp;rw[hP,Æ,Ç]at hp;exact⟨hp.2,fO.mp hp.1.1,(eM x_.le).mp hp.1.2⟩
  have Tv:∀p∈P,4*p≤H:=by
   intro p hp;have h1:=(DW p hp).2.2;have h2:(4*p:ℝ)≤H:=by rw[AP]at h1;nlinarith
   exact_mod_cast h2
  have hF:=mB H (by omega) P Tv (fun p=>(1:ℝ)/p);push_cast at hF;rw[hF];set x:ℕ:=⌊Y⌋₊with wQ;have Tu:P⊆ϱ x:=by intro p hp;have Cl:=hp;rw[hP,Æ,Ç]at Cl;unfold ϱ;rw[Æ,Ç];exact⟨⟨Cl.2.one_lt.le,Cl.1.2⟩,Cl.2⟩
  have hq:=ut P (ϱ x) Tu (fun p=>(1:ℝ)/p) (2/Y) (fun p _=>by positivity) (fun p hp=>by
   obtain⟨_,Bz,_⟩:=DW p hp;have w2:(0:ℝ)<p:=by linarith
   rw[ģ w2 x_];linarith);have vY:x₀≤x:=aW (by linarith);have NO:(x:ℝ)≤Y:=Ċ x_.le;have NN:Y/2≤(x:ℝ):=by have:=bj Y;rw[←wQ]at this;linarith
  have KB:(7/10)*À H≤À x:=Ŀ D2 (ß (by linarith) NN);have Q_:=hE x vY;have Po:dO x≤K*Y^3/((7/10)*À H)^4:=by
   calc dO x≤K*(x:ℝ)^3/À (x:ℝ)^4:=Q_
   _≤K*Y^3/À (x:ℝ)^4:=by apply ñ _ (by positivity);apply Å _ hK.le;exact ē (Č _) NO 3
   _≤K*Y^3/((7/10)*À H)^4:=by apply ą (by positivity) (by positivity);exact ē (by positivity) KB 4
  have U1:0≤dO x:=by
   unfold dO;repeat(apply ĝ;intro _ _)
   split_ifs<;>norm_num
  have rs:∑fA∈P,∑fT∈P,∑gh∈P,∑gV∈P,(if fA+fT=gh+gV then 1/(fA:ℝ)*(1/fT)*(1/gh)*(1/gV)else 0)≤(2/Y)^4*(K*Y^3/((7/10)*À H)^4):=by
   calc _≤(2/Y)^4*dO x:=hq
   _≤_:=Å Po (by positivity)
  calc(H:ℝ)*∑fA∈P,∑fT∈P,∑gh∈P,∑gV∈P,(if fA+fT=gh+gV then 1/(fA:ℝ)*(1/fT)*(1/gh)*(1/gV)else 0)≤(H:ℝ)*((2/Y)^4*(K*Y^3/((7/10)*À H)^4)):=Å rs Pm.le
  _=(16*(10/7)^4*K/δ)/À H^4:=by rw[AP];field_simp;ring
  _≤256*K/δ/À H^4:=by apply ñ _ (by positivity);apply ñ _ DH.le;nlinarith
end
lemma sol_L01:H':=fun δ DH Jz=>zq δ DH Jz
end
section
open MeasureTheory Set Complex
open scoped FourierTransform
def e3:ℝ→ℂ:=fun x=>((Â (-|x|):ℝ):ℂ)
lemma uZ:Ĥ e3:=by unfold e3;fun_prop
lemma rV(x:ℝ)(hx:0<x):e3 x=È ((-1:ℂ)*x):=by simp[e3,ϙ hx,bQ]
lemma rW(x:ℝ)(hx:x≤0):e3 x=È ((1:ℂ)*x):=by simp[e3,Rv hx,bQ]
lemma dv:ö e3:=by
 have h1:Ð e3 (Ioi 0):=by have:=sH (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(rV x hx).symm) Ĕ
 have h2:Ð e3 (Iic 0):=by have:=sI (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(rW x hx).symm) ic
 have:=h2.union h1;rwa[yr,Je]at this
lemma mh(c:ℝ):(1:ℂ)+c*Á≠0:=by intro h;have:=pW se h;simp at this
lemma mg(c:ℝ):(1:ℂ)-c*Á≠0:=by intro h;have:=pW se h;simp at this
lemma rU(ξ:ℝ):𝓕 e3 ξ=((2/(1+(2*Ì*ξ)^2):ℝ):ℂ):=by
 rw[Ē];set g:ℝ→ℂ:=fun v=>È (↑(-2*Ì*v*ξ)*Á)•e3 v with hg;have wg:ö g:=by
  refine dv.norm.mono' ?_ (Ä fun v=>?_);·exact(wJ (by fun_prop:Ĥ fun v:ℝ=>È (↑(-2*Ì*v*ξ)*Á)) uZ).aestronglyMeasurable
  ·simp only[hg,ğ,ê];rw[ò,ŀ]
 rw[←gx (Ĕ (a:=(0:ℝ))) wg,Mh];set c:ℝ:=2*Ì*ξ with hc;have e1:∫v in Ioi (0:ℝ),g v=∫v in Ioi (0:ℝ),È ((-1-c*Á)*v):=by refine ð Ĕ fun v hv=>?_;simp only[hg,ğ,rV v hv,←ŕ];congr 1;rw[hc];push_cast;ring
 have e2:∫v in Iic (0:ℝ),g v=∫v in Iic (0:ℝ),È ((1-c*Á)*v):=by refine ð ic fun v hv=>?_;simp only[hg,ğ,rW v hv,←ŕ];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,jZ (by simp) 0,u3 (by simp) 0];have h1:=mh c;have h2:=mg c;have h3:(-1:ℂ)-c*Á≠0:=by intro h;apply h1;linear_combination-h
 have rJ:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have Lm:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast rJ
 have OZ:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[OZ];simp only[ϕ,aP,gA];field_simp;linear_combination(-2*(c:ℂ)^2)*ua
lemma p':Ĥ (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)):=by fun_prop
lemma rS(x:ℝ)(hx:0<x):(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) x=È ((-1:ℂ)*x):=by simp[ϙ hx,bQ]
lemma rT(x:ℝ)(hx:x≤0):(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) x=È ((1:ℂ)*x):=by simp[Rv hx,bQ]
lemma jI:ö (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)):=by
 have h1:Ð (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) (Ioi 0):=by have:=sH (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(rS x hx).symm) Ĕ
 have h2:Ð (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) (Iic 0):=by have:=sI (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(rT x hx).symm) ic
 have:=h2.union h1;rwa[yr,Je]at this
lemma mA(ξ:ℝ):𝓕 (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) ξ=((2/(1+(2*Ì*ξ)^2):ℝ):ℂ):=by
 rw[Ē];set g:ℝ→ℂ:=fun v=>È (↑(-2*Ì*v*ξ)*Á)•(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) v with hg;have wg:ö g:=by
  refine jI.norm.mono' ?_ (Ä fun v=>?_);·exact(wJ (by fun_prop:Ĥ fun v:ℝ=>È (↑(-2*Ì*v*ξ)*Á)) p').aestronglyMeasurable
  ·simp only[hg,ğ,ê];rw[ò,ŀ]
 rw[←gx (Ĕ (a:=(0:ℝ))) wg,Mh];set c:ℝ:=2*Ì*ξ with hc;have e1:∫v in Ioi (0:ℝ),g v=∫v in Ioi (0:ℝ),È ((-1-c*Á)*v):=by refine ð Ĕ fun v hv=>?_;simp only[hg,ğ,rS v hv,←ŕ];congr 1;rw[hc];push_cast;ring
 have e2:∫v in Iic (0:ℝ),g v=∫v in Iic (0:ℝ),È ((1-c*Á)*v):=by refine ð ic fun v hv=>?_;simp only[hg,ğ,rT v hv,←ŕ];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,jZ (by simp) 0,u3 (by simp) 0];have h1:=mh c;have h2:=mg c;have h3:(-1:ℂ)-c*Á≠0:=by intro h;apply h1;linear_combination-h
 have rJ:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have Lm:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast rJ
 have OZ:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[OZ];simp only[ϕ,aP,gA];field_simp;linear_combination(-2*(c:ℂ)^2)*ua
lemma jy:ö (𝓕 (fun x:ℝ=>((Â (-|x|):ℝ):ℂ))):=by
 have h:ö fun ξ:ℝ=>((2*(1+(2*Ì*ξ)^2)⁻¹:ℝ):ℂ):=by have:=(Ľ.comp_mul_left' (by positivity:(2*Ì)≠0));exact(this.const_mul 2).ofReal
 refine h.congr (Ä fun ξ=>?_);rw[mA];push_cast;ring
lemma nd(x:ℝ):∫t:ℝ,È (↑(t*x)*Á)*((1+t^2:ℝ):ℂ)⁻¹=Ì*Â (-|x|):=by
 have k5:=congrFun (RK p' jI jy) x;rw[Real.fourierInv_eq_fourier_neg,Ē]at k5;simp only[mA,ğ]at k5;set G:ℝ→ℂ:=fun t=>È (↑(t*x)*Á)*((1+t^2:ℝ):ℂ)⁻¹with hG;have ϰ:(fun v:ℝ=>È (↑(-2*Ì*v*-x)*Á)*((2/(1+(2*Ì*v)^2):ℝ):ℂ))=fun v=>2*G (2*Ì*v):=by funext v;simp only[hG];push_cast;ring_nf
 rw[ϰ,Ù,cC G (2*Ì)]at k5;have Od:0<Ì:=fJ;rw[ϙ (qd.2 (by positivity:(0:ℝ)<2*Ì))]at k5;rw[xz]at k5;have mo:((2*Ì)⁻¹:ℝ)≠0:=by positivity
 have:(2:ℂ)*(((2*Ì)⁻¹:ℝ):ℂ)=((Ì:ℝ):ℂ)⁻¹:=by push_cast;field_simp
 calc∫t,G t=(Ì:ℂ)*(2*((((2*Ì)⁻¹:ℝ):ℂ)*∫t,G t)):=by rw[←ŏ,←ŏ,ŏ (Ì:ℂ),this,ia (by exact_mod_cast Od.ne'),ŀ]
 _=_:=by rw[k5]
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform
lemma Ŭ(T x:ℝ)(hT:0<T):∫t:ℝ,È (↑(t*x)*Á)*((1+(t/T)^2:ℝ):ℂ)⁻¹=(T:ℂ)*Ì*Â (-(T*|x|)):=by
 have ϰ:=cC (fun u:ℝ=>È (↑(u*(T*x))*Á)*((1+u^2:ℝ):ℂ)⁻¹) T⁻¹;have zF:(fun t:ℝ=>È (↑(T⁻¹*t*(T*x))*Á)*((1+(T⁻¹*t)^2:ℝ):ℂ)⁻¹)=fun t:ℝ=>È (↑(t*x)*Á)*((1+(t/T)^2:ℝ):ℂ)⁻¹:=by
  funext t;have h1:T⁻¹*t*(T*x)=t*x:=by field_simp
  have h2:T⁻¹*t=t/T:=by ring
  rw[h1,h2]
 rw[zF]at ϰ;rw[ϰ,I4,ϙ hT,nd (T*x),ii,ϙ hT,xz];push_cast;ring
lemma c_(m:ℕ)(hm:0< m)(t:ℝ):(m:ℂ)^(-(1+Á*t))=(m:ℂ)⁻¹*È (↑(-(t*À m))*Á):=by
 have yI:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 have z4:(0:ℝ)< m:=by exact_mod_cast hm
 rw[ý yI,←ls,←Ļ z4.le];have he:(À m:ℂ)*-(1+Á*t)=(-(À m:ℝ):ℂ)+↑(-(t*À m))*Á:=by push_cast;ring
 rw[he,ŕ,←jf,←bQ,ϵ,Ϸ z4,jg]
lemma pE(α:ℝ)(b_:0<α)(N:ℕ):∑k∈õ N,Â (-(α*k))≤1+1/α:=by
 have wZ:0≤Â (-α):=(Ý _).le;have zH:Â (-α)<1:=by rw[Real.exp_lt_one_iff];linarith
 have fD:∀k∈õ N,Â (-(α*k))=(Â (-α))^k:=by intro k _;rw[←bV];congr 1;ring
 rw[É rfl fD,Vj zH.ne];have Co:(Â (-α))^N-1≥-1:=by have:0≤(Â (-α))^N:=gr wZ N;linarith
 have Ll:0<1-Â (-α):=by linarith
 have gZ:((Â (-α))^N-1)/(Â (-α)-1)≤1/(1-Â (-α)):=by
  have aD:((Â (-α))^N-1)/(Â (-α)-1)=(1-(Â (-α))^N)/(1-Â (-α)):=by rw[←PV];congr 1<;>ring
  rw[aD];have:0≤(Â (-α))^N:=gr wZ N;gcongr;linarith
 refine gZ.trans ?_;have jW:1+α≤Â α:=by linarith[Ú α]
 have k5:Â (-α)≤1/(1+α):=by rw[ϵ,aS];exact pV (by positivity) jW
 have L3:α/(1+α)≤1-Â (-α):=by
  have:1-1/(1+α)=α/(1+α):=by field_simp;ring
  linarith
 calc 1/(1-Â (-α))≤1/(α/(1+α)):=đ (by positivity) L3
 _=1+1/α:=by field_simp;ring
lemma iq(Á:Finset ℕ)(m:ℕ)(α:ℝ)(b_:0<α):∑n∈Á,Â (-(α*|(n:ℝ)-m|))≤2*(1+1/α):=by
 set I1:=Á.filter (fun n=>m≤n);set I2:=Á.filter (fun n=>n< m);have kA:jE I1 I2:=fR.2 fun _ _ h1 h2=>A'.2 h1 h2;have hZ:Á=I1∪I2:=by
  ext n;simp only[I1,I2,gJ,Æ];constructor;·intro hn;rcases PX m n with h|h;exact Or.inl ⟨hn,h⟩;exact Or.inr ⟨hn,h⟩
  ·rintro(⟨hn,_⟩|⟨hn,_⟩)<;>exact hn
 rw[hZ,ed kA];set N:=(Á.sup id)+m+1;have h1:∑n∈I1,Â (-(α*|(n:ℝ)-m|))≤∑k∈õ N,Â (-(α*k)):=by
  refine Ŀ ?_ (Õ (s:=I1.image (fun n:ℕ=>n-m)) (t:=õ N) (f:=fun k:ℕ=>Â (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(Ý _).le))
  ·rw[ee]
   ·refine cJ (É rfl fun n hn=>?_);have yG:m≤n:=(Æ.1 hn).2;have Oo:(m:ℝ)≤n:=by exact_mod_cast yG
    rw[Œ (an.2 Oo),eO yG]
   ·intro a ha b hb tS;dsimp only at tS;have O5:m≤a:=(Æ.1 ha).2;have O3:m≤b:=(Æ.1 hb).2;omega
  ·intro k hk;rcases bG.1 hk with⟨n,hn,rfl⟩;rw[ċ];have SQ:n∈Á:=(Æ.1 hn).1;have gZ:n≤Á.sup id:=td (f:=id) SQ;omega
 have h2:∑n∈I2,Â (-(α*|(n:ℝ)-m|))≤∑k∈õ N,Â (-(α*k)):=by
  refine Ŀ ?_ (Õ (s:=I2.image (fun n:ℕ=>m-n)) (t:=õ N) (f:=fun k:ℕ=>Â (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(Ý _).le))
  ·rw[ee]
   ·refine cJ (É rfl fun n hn=>?_);have Kp:n< m:=(Æ.1 hn).2;have Oi:(n:ℝ)≤ m:=by exact_mod_cast Kp.le
    rw[Ϙ,Œ (an.2 Oi),eO Kp.le]
   ·intro a ha b hb tS;dsimp only at tS;have O5:a< m:=(Æ.1 ha).2;have O3:b< m:=(Æ.1 hb).2;omega
  ·intro k hk;rcases bG.1 hk with⟨n,hn,rfl⟩;rw[ċ];omega
 linarith[pE α b_ N]
lemma qo{A B:ℝ}(hA:0<A)(hB:0<B){m n:ℕ}(yH:A≤ m)(KA:(m:ℝ)≤B)(es:A≤n)(s1:(n:ℝ)≤B):|(n:ℝ)-m|/B≤|À n-À m|:=by
 wlog yG:(m:ℝ)≤n generalizing m n;·push_neg at yG;have:=this es s1 yH KA yG.le;rwa[Ϙ (m:ℝ) n,Ϙ (À m) (À n)]at this
 rw[Œ (an.2 yG)];have yI:(0:ℝ)< m:=by linarith
 have w3:(0:ℝ)<n:=by linarith
 have k3:À m≤À n:=ß yI yG;rw[Œ (an.2 k3)];have h1:((n:ℝ)-m)/(n:ℝ)≤À ((n:ℝ)/m):=by
  have k5:=Ī (show 0<(m:ℝ)/n by positivity);have z2:-À ((m:ℝ)/n)=À ((n:ℝ)/m):=by rw[Ů yI.ne' w3.ne',Ů w3.ne' yI.ne'];ring
  have ϰ:1-(m:ℝ)/n=((n:ℝ)-m)/n:=by field_simp
  linarith
 rw[Ů w3.ne' yI.ne']at h1;calc((n:ℝ)-m)/B≤((n:ℝ)-m)/(n:ℝ):=by gcongr
 _≤À n-À m:=h1
lemma rj(J:Finset ℕ)(A B T:ℝ)(hA:0<A)(hB:0<B)(hT:0<T)(hI:∀m∈J,A≤(m:ℝ)∧(m:ℝ)≤B)(c:ℕ→ℂ):∫t in(-T)..T,‖∑n∈J,c n*(n:ℂ)^(-(1+Á*t))‖^2≤16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
 have p_:∀m∈J,0< m:=fun m hm=>by have:(0:ℝ)< m:=è hA (hI m hm).1;exact_mod_cast this
 set D:ℝ→ℂ:=fun t=>∑n∈J,c n*(n:ℂ)^(-(1+Á*t))with Ra;set w:ℝ→ℝ:=fun t=>(1+(t/T)^2)⁻¹with zt;have wR:∀t,0≤w t:=fun t=>by positivity
 have JI:∀t∈ô (-T) T,(1:ℝ)/2≤w t:=by
  intro t ht;have Sn:(t/T)^2≤1:=by
   have:|t/T|≤1:=by rw[abs_div,ϙ hT,ϗ hT,ij];exact⟨ht.1.le,ht.2⟩
   nlinarith only[Ii (t/T),ln (t/T),this]
  rw[zt,aS];exact pV (by positivity) (by linarith)
 have jH:Ĥ D:=by apply o_;intro m hm;apply fc Ő;have:(fun t:ℝ=>(m:ℂ)^(-(1+Á*t)))=fun t=>(m:ℂ)⁻¹*È (↑(-(t*À m))*Á):=funext (c_ m (p_ m hm));rw[this];fun_prop
 set PM:ℝ:=∑n∈J,‖c n‖/(n:ℝ);have LS:∀t:ℝ,‖D t‖≤PM:=fun t=>by
  calc‖D t‖≤∑n∈J,‖c n*(n:ℂ)^(-(1+Á*t))‖:=ŧ _ _
  _=PM:=by refine É rfl fun n hn=>?_;rw[c_ n (p_ n hn),ê,ê,ò,ϳ,jz,mN,aw]
 have B6:Ĥ w:=ay (Ő.add ((ec.div_const T).pow 2)) (fun t=>by positivity);have zu:ö w:=by simpa[zt,ch]using Ľ.comp_mul_left' (dy hT.ne')
 have wS:ö (fun t=>w t*‖D t‖^2):=by refine(zu.const_mul (PM^2)).mono' ((B6.mul (jH.norm.pow 2)).aestronglyMeasurable) (Ä fun t=>?_);rw[Ê (Ř (wR t) (ÿ _)),ak (w t)];exact Ï (ē (ì _) (LS t) 2) (wR t)
 have rt:∫t in(-T)..T,‖D t‖^2≤2*∫t:ℝ,w t*‖D t‖^2:=by
  rw[î (by linarith)];have h1:∫t in ô (-T) T,‖D t‖^2≤∫t in ô (-T) T,2*(w t*‖D t‖^2):=by refine ú ((jH.norm.pow 2).continuousOn.integrableOn_Icc.mono_set aC) ((wS.const_mul 2).integrableOn) ï fun t ht=>?_;have:=JI t ht;nlinarith only[ÿ ‖D t‖,this]
  rw[Ù]at h1;refine h1.trans (Å ?_ (by norm_num));exact dq wS (Ä fun t=>Ř (wR t) (ÿ _))
 have tN:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(Ą ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*Ì*Â (-(T*|À n-À m|))):=by
  have GN:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∫t:ℝ,((w t*‖D t‖^2:ℝ):ℂ):=(integral_ofReal (f:=fun t=>w t*‖D t‖^2)).symm;rw[GN];have p5:∀t:ℝ,((w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(Ą ℂ (c n)*(n:ℂ)⁻¹))*(È (↑(t*(À n-À m))*Á)*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by
   intro t;have LR:D t=∑m∈J,(c m*(m:ℂ)⁻¹)*È (↑(-(t*À m))*Á):=by refine É rfl fun m hm=>?_;rw[c_ m (p_ m hm)];ring
   have z1:((‖D t‖^2:ℝ):ℂ)=D t*Ą ℂ (D t):=by rw[kL,ĺ,n_]
   rw[Ϭ,z1,LR,T_,ř,à];refine É rfl fun m _=>?_;rw[à,à];refine É rfl fun n _=>?_;rw[nZ,nZ,map_inv₀,Complex.conj_natCast,←kM];have uW:Ą ℂ (↑(-(t*À n))*Á)=↑(t*À n)*Á:=by rw[nZ,cq,sh];push_cast;ring
   rw[uW];have Av:È (↑(-(t*À m))*Á)*È (↑(t*À n)*Á)=È (↑(t*(À n-À m))*Á):=by rw[←ŕ];congr 1;push_cast;ring
   have Sc:(w t:ℂ)=((1+(t/T)^2:ℝ):ℂ)⁻¹:=by simp[zt]
   rw[Sc];calc((1+(t/T)^2:ℝ):ℂ)⁻¹*(c m*(m:ℂ)⁻¹*È (↑(-(t*À m))*Á)*(Ą ℂ (c n)*(n:ℂ)⁻¹*È (↑(t*À n)*Á)))=(c m*(m:ℂ)⁻¹*(Ą ℂ (c n)*(n:ℂ)⁻¹))*((È (↑(-(t*À m))*Á)*È (↑(t*À n)*Á))*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by ring
   _=_:=by rw[Av]
  simp_rw[p5];have mU:∀m∈J,∀n∈J,ö (fun t:ℝ=>(c m*(m:ℂ)⁻¹*(Ą ℂ (c n)*(n:ℂ)⁻¹))*(È (↑(t*(À n-À m))*Á)*((1+(t/T)^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _;refine RA ?_ _;have Ta:Ĥ (fun t:ℝ=>È (↑(t*(À n-À m))*Á)):=by fun_prop
   have x2:Ĥ (fun t:ℝ=>((1+(t/T)^2:ℝ):ℂ)⁻¹):=ay (Š.comp (Ő.add ((ec.div_const T).pow 2))) (fun t=>by exact_mod_cast(by positivity:(1+(t/T)^2:ℝ)≠0));refine zu.mono' ?_ (Ä fun t=>?_);·exact(Ta.mul x2).aestronglyMeasurable
   ·rw[ê,ò,ŀ,jz,Ô,Ê (by positivity)]
  rw[fK J fun m hm=>BH J (mU m hm)];refine É rfl fun m hm=>?_;rw[fK J (mU m hm)];refine É rfl fun n hn=>?_;rw[Ù,Ŭ T (À n-À m) hT]
 have Gi:∫t:ℝ,w t*‖D t‖^2≤Ì*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T)):=by
  have rD:0≤∫t:ℝ,w t*‖D t‖^2:=bP fun t=>Ř (wR t) (ÿ _);have xT:∫t:ℝ,w t*‖D t‖^2≤Ì*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|)):=by
   calc∫t:ℝ,w t*‖D t‖^2=‖((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)‖:=by rw[Ô,Ê rD]
   _≤∑m∈J,∑n∈J,‖(c m*(m:ℂ)⁻¹*(Ą ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*Ì*Â (-(T*|À n-À m|)))‖:=by rw[tN];exact(ŧ _ _).trans (Ò fun m _=>ŧ _ _)
   _≤∑m∈J,∑n∈J,Ì*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|))):=by
    refine Ò fun m hm=>Ò fun n hn=>?_;obtain⟨yH,KA⟩:=hI m hm;obtain⟨es,s1⟩:=hI n hn;rw[ê,ê,ê,ê,ê,ê,cf,jz,jz,mN,mN,Ô,Ô,Ô,Ê hT.le,Ê fJ.le,Ê (Ý _).le];have s5:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)≤(‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2:=by
     have iW:0≤(‖c m‖/(m:ℝ)-‖c n‖/(n:ℝ))^2:=ÿ _;have S5:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)=(‖c m‖/(m:ℝ))*(‖c n‖/(n:ℝ)):=by ring
     have QR:‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2=(‖c m‖/(m:ℝ))^2+(‖c n‖/(n:ℝ))^2:=by ring
     rw[S5,QR];nlinarith
    have w9:Â (-(T*|À n-À m|))≤Â (-(T/B*|(n:ℝ)-m|)):=by
     apply þ.2;have SY:=qo hA hB yH KA es s1;have:T/B*|(n:ℝ)-m|=T*(|(n:ℝ)-m|/B):=by ring
     rw[this];nlinarith only[hT,SY]
    calc‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)*(T*Ì*Â (-(T*|À n-À m|)))≤((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*(T*Ì*Â (-(T/B*|(n:ℝ)-m|))):=by gcongr
    _=Ì*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|))):=by ring
   _=Ì*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|)):=by simp_rw[←à]
  refine xT.trans (Å ?_ (by positivity));have Ge:∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|))=∑m∈J,(‖c m‖^2/(m:ℝ)^2)*∑n∈J,Â (-(T/B*|(n:ℝ)-m|)):=by
   have St:∀m∈J,∀n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|))=(1/2)*(‖c m‖^2/(m:ℝ)^2*Â (-(T/B*|(n:ℝ)-m|)))+(1/2)*(‖c n‖^2/(n:ℝ)^2*Â (-(T/B*|(m:ℝ)-n|))):=by intro m _ n _;rw[Ϙ (m:ℝ) n];ring
   rw[É rfl fun m hm=>É rfl fun n hn=>St m hm n hn];simp_rw[Ŕ];rw[İ (s:=J) (t:=J) (f:=fun m n=>(1/2)*(‖c n‖^2/(n:ℝ)^2*Â (-(T/B*|(m:ℝ)-n|))))];simp_rw[←à];ring
  rw[Ge];refine Ò fun m _=>Å ?_ (by positivity);have h1:=iq J m (T/B) (by positivity);have h2:1/(T/B)=B/T:=by field_simp
  rwa[h2]at h1
 have SE:Ì≤4:=by have:=sj;linarith only[this]
 have wU:0≤∑n∈J,‖c n‖^2/(n:ℝ)^2:=ĝ fun _ _=>by positivity
 calc∫t in(-T)..T,‖D t‖^2≤2*(Ì*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T))):=rt.trans (Å Gi (by norm_num))
 _=4*Ì*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by rw[←ř];field_simp;ring
 _≤4*4*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by gcongr
 _=16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by ring
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical
lemma ff(ϭ:Finset ℕ)(hP:∀p∈ϭ,p.Prime)(ϲ d:ℕ):(((ab:Finset (ok ϲ→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d)).card:ℝ)≤(ϲ.factorial:ℝ):=by
 classical
  set S:=(ab:Finset (ok ϲ→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d);by_cases mo:S.Nonempty
  ·obtain⟨nn,F0⟩:=mo;have zL:∏i,(nn i:ℕ)=d:=(Æ.1 F0).2;have Aw:∀π∈S,∃σ:jC (ok ϲ),π=nn∘σ:=by
    intro π F2;have rz:∏i,(π i:ℕ)=d:=(Æ.1 F2).2;have Ke:jB (al (fun i=>(π i:ℕ))) (al (fun i=>(nn i:ℕ))):=by have h1:jB (al (fun i=>(π i:ℕ))) d.primeFactorsList:=s_ (by rw[EC];exact rz) (fun p hp=>by rcases ui.1 hp with⟨i,rfl⟩;exact hP _ (π i).2);have h2:jB (al (fun i=>(nn i:ℕ))) d.primeFactorsList:=s_ (by rw[EC];exact zL) (fun p hp=>by rcases ui.1 hp with⟨i,rfl⟩;exact hP _ (nn i).2);exact h1.trans h2.symm
    have wk:∀(x:ϭ)(l:List ϭ),g5 (x:ℕ) (l.map Ev)=g5 x l:=by
     intro x l;induction l with
     |nil=>simp
     |cons b t ih=>
      simp only[Ix,DC,ih];by_cases h:b=x;·subst h;simp
      ·have mo:(b:ℕ)≠(x:ℕ):=fun aD=>h (Subtype.ext aD);simp[h,mo]
    have xS:jB (al π) (al nn):=by
     rw[og];intro x;have hc:=og.1 Ke (x:ℕ);have Ht:∀f:ok ϲ→ϭ,g5 x (al f)=g5 (x:ℕ) (al (fun i=>(f i:ℕ))):=by intro f;rw[show al (fun i=>(f i:ℕ))=(al f).map Ev by rw[List.map_ofFn];rfl,wk x (al f)]
     rw[Ht π,Ht nn];exact hc
    have p8:∀{n:ℕ}(f g:ok n→ϭ),jB (al f) (al g)→∃σ:jC (ok n),∀i,f i=g (σ i):=by
     intro n;induction n with
     |zero=>intro f g _;exact⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
     |succ n ih=>
      intro f g hp;have mu:f 0∈al g:=hp.subset (by rw[tb];exact List.mem_cons_self ..);rcases ui.1 mu with⟨j,hj⟩;let τ:jC (ok (n+1)):=Equiv.swap 0 j;have Ju:g (τ 0)=f 0:=by simp[τ,hj]
      have x6:∀(a:ok (n+1))(l:List (ok (n+1))),g5 (τ a) (l.map τ)=g5 a l:=by
       intro a l;induction l with
       |nil=>simp
       |cons b t R4=>
        simp only[Ix,DC,R4];by_cases h:b=a;·subst h;simp
        ·have mo:τ b≠τ a:=fun aD=>h (τ.injective aD);simp[h,mo]
      have zT:jB (al (g∘τ)) (al g):=by
       rw[BI,BI,←List.map_map];refine Ul g ?_;rw[og];intro k;have h1:g5 k ((uj (n+1)).map τ)=g5 (τ.symm k) (uj (n+1)):=by
        have k5:k=τ (τ.symm k):=(τ.apply_symm_apply k).symm;conv_lhs=>rw[k5]
        exact x6 (τ.symm k) (uj (n+1))
       rw[h1,yA,yA]
      have Ck:jB (al f) (al (g∘τ)):=hp.trans zT.symm;rw[tb,tb]at Ck;simp only[bn,Ju]at Ck;have ly:jB (al (fun i:ok n=>f i.succ)) (al (fun i:ok n=>g (τ i.succ))):=Um Ck;obtain⟨σ',hσ'⟩:=ih _ _ ly;let vx:jC (ok (n+1)):={toFun:=Fin.cases 0 (fun i=>(σ' i).succ),invFun:=Fin.cases 0 (fun i=>(σ'.symm i).succ),left_inv:=fun i=>Fin.cases (by simp) (fun k=>by simp) i,right_inv:=fun i=>Fin.cases (by simp) (fun k=>by simp) i};refine⟨vx.trans τ,fun i=>?_⟩;refine Fin.cases ?_ (fun k=>?_) i;·simp[vx,Ju]
      ·simp[vx,hσ' k]
    obtain⟨σ,IB⟩:=p8 π nn xS;exact⟨σ,funext IB⟩
   have ϰ:S⊆ab.image (fun σ:jC (ok ϲ)=>nn∘σ):=by intro π F2;rcases Aw π F2 with⟨σ,rfl⟩;exact bG.2 ⟨σ,dc _,rfl⟩
   have mx:S.card≤ϲ.factorial:=by
    calc S.card≤(ab.image (fun σ:jC (ok ϲ)=>nn∘σ)).card:=Ū ϰ
    _≤(ab:Finset (jC (ok ϲ))).card:=Finset.card_image_le
    _=ϲ.factorial:=by simp[Fintype.card_perm]
   exact_mod_cast mx
  ·rw[Finset.not_nonempty_iff_eq_empty.1 mo,Finset.card_empty,pf];positivity
lemma pp{D D':ℝ→ℂ}(Hl:∀x:ℝ,lr D (D' x) x)(jH:Ĥ D)(g1:Ĥ D')(t:ℝ):‖D t‖^2≤2*(∫u in(t-1/2)..(t+1/2),‖D u‖^2)+2*(∫u in(t-1/2)..(t+1/2),‖D' u‖^2):=by
 set a:=t-1/2;set b:=t+1/2;have tS:a≤b:=by simp only[a,b];linarith
 have Ac:b-a=1:=by simp only[a,b];ring
 have UQ:(∫u in a..b,‖D' u‖)^2≤∫u in a..b,‖D' u‖^2:=by
  set m:=∫u in a..b,‖D' u‖;have rD:0≤∫u in a..b,(‖D' u‖-m)^2:=Em tS fun u _=>ÿ _;have jW:∫u in a..b,(‖D' u‖-m)^2=(∫u in a..b,‖D' u‖^2)-2*m*(∫u in a..b,‖D' u‖)+m^2*(b-a):=by
   have MY:bl (fun u=>‖D' u‖^2) Þ a b:=(g1.norm.pow 2).intervalIntegrable a b;have BA:bl (fun u=>2*m*‖D' u‖) Þ a b:=(Ő.mul g1.norm).intervalIntegrable a b;have S3:bl (fun _=>m^2) Þ a b:=fZ;have ϰ:(fun u=>(‖D' u‖-m)^2)=fun u=>(‖D' u‖^2-2*m*‖D' u‖)+m^2:=by funext u;ring
   rw[ϰ,cc (MY.sub BA) S3,mF MY BA,a_,bN,ğ,ak (b-a)]
  rw[jW,Ac,ϳ]at rD;nlinarith only[rD]
 have p5:∀u∈Ó a b,‖D t‖^2≤2*‖D u‖^2+2*(∫x in a..b,‖D' x‖)^2:=by
  intro u hu;have OO:∫x in u..t,D' x=D t-D u:=Eo (fun x _=>Hl x) (g1.intervalIntegrable u t);have jG:‖D t-D u‖≤∫x in a..b,‖D' x‖:=by
   rw[←OO];rcases Dl u t with Qr|Qt
   ·calc‖∫x in u..t,D' x‖≤∫x in u..t,‖D' x‖:=bC Qr
    _≤∫x in a..b,‖D' x‖:=by rw[î Qr,î tS];exact Ĺ (g1.norm.integrableOn_Ioc) (Ä fun _=>ì _) (Ä fun x hx=>⟨dk hu.1 hx.1,hx.2.trans (by simp only[b];linarith)⟩)
   ·rw[El,nf];calc‖∫x in t..u,D' x‖≤∫x in t..u,‖D' x‖:=bC Qt
    _≤∫x in a..b,‖D' x‖:=by rw[î Qt,î tS];exact Ĺ (g1.norm.integrableOn_Ioc) (Ä fun _=>ì _) (Ä fun x hx=>⟨dk (by simp only[a];linarith) hx.1,hx.2.trans hu.2⟩)
  have pu:‖D t‖≤‖D u‖+∫x in a..b,‖D' x‖:=by have:=pR (D t) (D u);linarith
  nlinarith only[ÿ (‖D u‖-∫x in a..b,‖D' x‖),ì (D t),pu]
 have wc:∫_u in a..b,‖D t‖^2=‖D t‖^2:=by rw[bN,Ac,ğ,ŀ]
 have Af:∫u in a..b,(2*‖D u‖^2+2*(∫x in a..b,‖D' x‖)^2)=2*(∫u in a..b,‖D u‖^2)+2*(∫x in a..b,‖D' x‖)^2:=by have MY:bl (fun u=>2*‖D u‖^2) Þ a b:=(Ő.mul (jH.norm.pow 2)).intervalIntegrable a b;rw[cc MY fZ,a_,bN,Ac,ğ,ŀ]
 have G8:bl (fun u=>2*‖D u‖^2+2*(∫x in a..b,‖D' x‖)^2) Þ a b:=((Ő.mul (jH.norm.pow 2)).add Ő).intervalIntegrable a b;have gZ:=dW tS (fZ (μ:=Þ)) G8 p5;rw[wc,Af]at gZ;linarith
lemma m'(J:Finset ℕ)(A B T:ℝ)(hA:1≤A)(hB:1≤B)(hT:1≤T)(hI:∀m∈J,A≤(m:ℝ)∧(m:ℝ)≤B)(c:ℕ→ℂ)(cG:Finset ℝ)(pt:∀t∈cG,t∈Ó (-T) T)(mj:∀st∈cG,∀ss∈cG,st≠ss→1≤|st-ss|):∑t∈cG,‖∑n∈J,c n*(n:ℂ)^(-(1+Á*t))‖^2≤32*(T+1+B)*(1+(À B)^2)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
 have p_:∀m∈J,0< m:=fun m hm=>by have:(0:ℝ)<(m:ℝ):=è (by linarith) (hI m hm).1;exact_mod_cast this
 let D:ℝ→ℂ:=fun t=>∑n∈J,c n*(n:ℂ)^(-(1+Á*t));let D':ℝ→ℂ:=fun t=>∑n∈J,(-Á*À (n:ℝ)*c n)*(n:ℂ)^(-(1+Á*t));have A0:∀t:ℝ,lr D (D' t) t:=by
  intro t;have fD:∀n∈J,lr (fun s:ℝ=>c n*(n:ℂ)^(-(1+Á*s))) ((-Á*À (n:ℝ)*c n)*(n:ℂ)^(-(1+Á*t))) t:=by
   intro n hn;have Lr:(fun s:ℝ=>c n*(n:ℂ)^(-(1+Á*s)))=fun s=>c n*((n:ℂ)⁻¹*È (↑(-(s*À n))*Á)):=by funext s;rw[c_ n (p_ n hn)]
   rw[Lr];have h1:lr (fun s:ℝ=>(↑(-(s*À (n:ℝ))):ℂ)*Á) ((↑(-À (n:ℝ)):ℂ)*Á) t:=by
    have hr:lr (fun s:ℝ=>-(s*À (n:ℝ))) (-À (n:ℝ)) t:=by rw[show(-À (n:ℝ))=-(1*À (n:ℝ))by ring];exact((hasDerivAt_id' t).mul_const (À (n:ℝ))).neg
    exact(hr.ofReal_comp).mul_const Á
   have h2:=(h1.cexp.const_mul (n:ℂ)⁻¹).const_mul (c n);have tw:c n*((n:ℂ)⁻¹*(È ((↑(-(t*À (n:ℝ))):ℂ)*Á)*((↑(-À (n:ℝ)):ℂ)*Á)))=-Á*À (n:ℝ)*c n*(n:ℂ)^(-(1+Á*t)):=by rw[c_ n (p_ n hn)];push_cast;ring
   rw[←tw];exact h2
  exact uk fD
 have uV:∀a:ℕ→ℂ,Ĥ (fun t:ℝ=>∑n∈J,a n*(n:ℂ)^(-(1+Á*t))):=by intro a;apply o_;intro n hn;apply fc Ő;have:(fun t:ℝ=>(n:ℂ)^(-(1+Á*t)))=fun t=>(n:ℂ)⁻¹*È (↑(-(t*À n))*Á):=funext (c_ n (p_ n hn));rw[this];fun_prop
 have jH:Ĥ D:=uV c;have g1:Ĥ D':=uV (fun n=>-Á*À (n:ℝ)*c n);have kA:(cG:s8 ℝ).PairwiseDisjoint (fun t=>bO (t-1/2) (t+1/2)):=by
  intro st JP ss JO mo;rw[yR,aV];intro x yD F8;have G9:=mj st JP ss JO mo;rcases pT mo with w4|KW;·rw[Ip (sub_neg.2 w4)]at G9;linarith only[yD.2,F8.1,G9,yD,F8]
  ·rw[ϙ (u'.2 KW)]at G9;linarith[F8.2,yD.1]
 have uC:∀(g:ℝ→ℝ),Ĥ g→(∀x,0≤g x)→∑t∈cG,∫u in(t-1/2)..(t+1/2),g u≤∫u in(-(T+1))..(T+1),g u:=by
  intro g w6 uR;have h1:∑t∈cG,∫u in(t-1/2)..(t+1/2),g u=∑t∈cG,∫u in bO (t-1/2) (t+1/2),g u:=by refine É rfl fun t _=>?_;rw[î (by linarith),cn]
  rw[h1,←Mp cG (fun _ _=>IY) kA (fun t _=>w6.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)];rw[î (by linarith),←Ű];refine Ĺ w6.continuousOn.integrableOn_Icc (Ä uR) (Ä ?_);intro x hx;rcases Ir.1 hx with⟨t,ht⟩;rcases Ir.1 ht with⟨ht,yD,F8⟩;have MM:=pt t ht;exact⟨by linarith only[MM.1,yD,MM],by linarith only[MM.2,F8,MM]⟩
 have zE:∑t∈cG,‖D t‖^2≤2*(∫u in(-(T+1))..(T+1),‖D u‖^2)+2*(∫u in(-(T+1))..(T+1),‖D' u‖^2):=by
  calc∑t∈cG,‖D t‖^2≤∑t∈cG,(2*(∫u in(t-1/2)..(t+1/2),‖D u‖^2)+2*(∫u in(t-1/2)..(t+1/2),‖D' u‖^2)):=Ò fun t _=>pp A0 jH g1 t
  _=2*(∑t∈cG,∫u in(t-1/2)..(t+1/2),‖D u‖^2)+2*(∑t∈cG,∫u in(t-1/2)..(t+1/2),‖D' u‖^2):=by rw[Ŕ,←à,←à]
  _≤2*(∫u in(-(T+1))..(T+1),‖D u‖^2)+2*(∫u in(-(T+1))..(T+1),‖D' u‖^2):=add_le_add (Å (uC _ (jH.norm.pow 2) fun _=>ÿ _) (by norm_num)) (Å (uC _ (g1.norm.pow 2) fun _=>ÿ _) (by norm_num))
 have Kt:=rj J A B (T+1) (by linarith) (by linarith) (by linarith) hI c;have Ks:=rj J A B (T+1) (by linarith) (by linarith) (by linarith only[hT]) hI (fun n=>-Á*À (n:ℝ)*c n);have Cd:∑n∈J,‖-Á*À (n:ℝ)*c n‖^2/(n:ℝ)^2≤(À B)^2*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
  rw[à];refine Ò fun n hn=>?_;have k3:À (n:ℝ)≤À B:=ß (by exact_mod_cast p_ n hn) (hI n hn).2;have bU:0≤À (n:ℝ):=ä (Ŀ hA (hI n hn).1);have z1:‖-Á*À (n:ℝ)*c n‖=À (n:ℝ)*‖c n‖:=by rw[ê,ê,nf,jj,ŀ,Ô,Ê bU]
  rw[z1,az,show(À B)^2*(‖c n‖^2/(n:ℝ)^2)=(À B)^2*‖c n‖^2/(n:ℝ)^2 by ring];gcongr
 calc∑t∈cG,‖D t‖^2≤2*(16*(T+1+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2)+2*(16*(T+1+B)*((À B)^2*∑n∈J,‖c n‖^2/(n:ℝ)^2)):=by have h2:∫u in(-(T+1))..(T+1),‖D' u‖^2≤16*(T+1+B)*((À B)^2*∑n∈J,‖c n‖^2/(n:ℝ)^2):=Ks.trans (Å Cd (by positivity));linarith only[zE,Kt,h2]
 _=32*(T+1+B)*(1+(À B)^2)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by ring
lemma gW{T aH:ℝ}(hT:1≤T)(nr:2≤aH){k:ℕ}(hk:1≤k)(ϭ:Finset ℕ)(AR:∀p∈ϭ,p.Prime)(mz:∀p∈ϭ,aH≤(p:ℝ)∧(p:ℝ)≤2*aH)(f:ℕ→ℂ)(hf:∀p,‖f p‖≤1)(cG:Finset ℝ)(pt:∀t∈cG,t∈Ó (-T) T)(mj:∀st∈cG,∀ss∈cG,st≠ss→1≤|st-ss|):∑t∈cG,‖∑p∈ϭ,f p*(p:ℂ)^(-(1+Á*t))‖^(2*k)≤32*(1+((k:ℝ)*À (2*aH))^2)*(k.factorial:ℝ)*(2:ℝ)^k*((T+1)/aH^k+(2:ℝ)^k):=by
 set A:ℝ:=aH^k;set B:ℝ:=(2*aH)^k;set D:=Ã ⌈A⌉₊ ⌊B⌋₊;let a:ℕ→ℂ:=fun d=>∑π∈(ab:Finset (ok k→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d),∏i,f (π i).1;have w1:∀π:ok k→ϭ,∏i,(π i:ℕ)∈D:=by
  intro π;set d:=∏i,(π i:ℕ);have Ln:A≤(d:ℝ):=by
   have:(d:ℝ)=∏i:ok k,((π i:ℕ):ℝ):=by simp only[d,is]
   rw[this];calc aH^k=∏_i:ok k,aH:=by simp
   _≤∏i:ok k,((π i:ℕ):ℝ):=Ϛ (fun _ _=>by linarith only[nr]) (fun i _=>(mz _ (π i).2).1)
  have Lo:(d:ℝ)≤B:=by
   have:(d:ℝ)=∏i:ok k,((π i:ℕ):ℝ):=by simp only[d,is]
   rw[this];calc∏i:ok k,((π i:ℕ):ℝ)≤∏_i:ok k,(2*aH):=Ϛ (fun i _=>Č _) (fun i _=>(mz _ (π i).2).2)
   _=(2*aH)^k:=by simp
  exact Ç.2 ⟨fO.2 Ln,(eM (by positivity)).2 Lo⟩
 have HL:∀t:ℝ,(∑p∈ϭ,f p*(p:ℂ)^(-(1+Á*t)))^k=∑d∈D,a d*(d:ℂ)^(-(1+Á*t)):=by
  intro t;have h1:(∑p∈ϭ,f p*(p:ℂ)^(-(1+Á*t)))^k=∏_i:ok k,∑p:ϭ,f p.1*(p.1:ℂ)^(-(1+Á*t)):=by rw[fQ,yT,yC,←wH ϭ]
  rw[h1,yB];have fD:∀π:ok k→ϭ,∏i:ok k,(f (π i).1*((π i).1:ℂ)^(-(1+Á*t)))=(∏i:ok k,f (π i).1)*((∏i:ok k,(π i:ℕ):ℕ):ℂ)^(-(1+Á*t)):=by
   intro π;rw[kS];congr 1;have AB:∀s:Finset (ok k),∏i∈s,((π i:ℕ):ℂ)^(-(1+Á*t))=((∏i∈s,(π i:ℕ):ℕ):ℂ)^(-(1+Á*t)):=by
    intro s;induction s using Finset.cons_induction with
    |empty=>simp
    |cons i s hi ih=>
     rw[yS,yS,ih,cm];have h1:(((π i:ℕ):ℂ))=(((π i:ℕ):ℝ):ℂ):=by push_cast;rfl
     have h2:(((∏x∈s,(π x:ℕ):ℕ):ℂ))=(((∏x∈s,(π x:ℕ):ℕ):ℝ):ℂ):=by push_cast;rfl
     rw[h1,h2,←cE (Č _) (Č _)]
   exact AB ab
  simp_rw[fD];rw[←f6 (g:=fun π:ok k→ϭ=>∏i,(π i:ℕ)) (fun π _=>w1 π)];refine É rfl fun d _=>?_;rw[ř];exact É rfl fun π F2=>by rw[(Æ.1 F2).2]
 have Ly:∀d,‖a d‖≤(k.factorial:ℝ):=by
  intro d;calc‖a d‖≤∑π∈(ab:Finset (ok k→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d),‖∏i,f (π i).1‖:=ŧ _ _
  _≤∑Rl∈(ab:Finset (ok k→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d),(1:ℝ):=Ò fun π _=>by rw[qb];exact oj (fun _ _=>ì _) (fun _ _=>hf _)
  _=(((ab:Finset (ok k→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d)).card:ℝ):=by simp
  _≤(k.factorial:ℝ):=ff ϭ AR k d
 have Gg:∑d∈D,‖a d‖^2/(d:ℝ)^2≤(k.factorial:ℝ)*(2/aH)^k:=by
  have h1:∑d∈D,‖a d‖^2/(d:ℝ)^2≤(k.factorial:ℝ)*∑d∈D,‖a d‖/(d:ℝ)^2:=by rw[à];refine Ò fun d _=>?_;rw[sq,show(k.factorial:ℝ)*(‖a d‖/(d:ℝ)^2)=(k.factorial:ℝ)*‖a d‖/(d:ℝ)^2 by ring];gcongr;exact Ly d
  refine h1.trans (Å ?_ (by positivity));have L2:∑d∈D,‖a d‖/(d:ℝ)^2≤(∑p∈ϭ,(1:ℝ)/(p:ℝ)^2)^k:=by
   have rz:(∑p∈ϭ,(1:ℝ)/(p:ℝ)^2)^k=∑π:ok k→ϭ,(1:ℝ)/((∏i,(π i:ℕ):ℕ):ℝ)^2:=by rw[←wH ϭ,show(∑p:ϭ,(1:ℝ)/(p.1:ℝ)^2)^k=∏_i:ok k,∑p:ϭ,(1:ℝ)/(p.1:ℝ)^2 by rw[fQ,yT,yC],yB];refine É rfl fun π _=>?_;rw[fn,u_,qV,is]
   rw[rz,←f6 (g:=fun π:ok k→ϭ=>∏i,(π i:ℕ)) (fun π _=>w1 π)];refine Ò fun d _=>?_;have kx:∑π∈(ab:Finset (ok k→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d),(1:ℝ)/((∏i,(π i:ℕ):ℕ):ℝ)^2=∑Rl∈(ab:Finset (ok k→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d),(1:ℝ)/(d:ℝ)^2:=É rfl fun π F2=>by rw[(Æ.1 F2).2]
   rw[kx,←sn];apply ñ _ (ÿ _);calc‖a d‖≤∑π∈(ab:Finset (ok k→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d),‖∏i,f (π i).1‖:=ŧ _ _
   _≤∑Rl∈(ab:Finset (ok k→ϭ)).filter (fun π=>∏i,(π i:ℕ)=d),(1:ℝ):=Ò fun π _=>by rw[qb];exact oj (fun _ _=>ì _) (fun _ _=>hf _)
  have LF:∑p∈ϭ,(1:ℝ)/(p:ℝ)^2≤2/aH:=by
   have ϰ:ϭ⊆Ã ⌈aH⌉₊ ⌊2*aH⌋₊:=fun p hp=>Ç.2 ⟨fO.2 (mz p hp).1,(eM (by linarith only[nr])).2 (mz p hp).2⟩;calc∑p∈ϭ,(1:ℝ)/(p:ℝ)^2≤∑_p∈ϭ,(1:ℝ)/aH^2:=Ò fun p hp=>đ (d_ (by linarith only[nr])) (ē (by linarith only[nr]) (mz p hp).1 2)
   _=(ϭ.card:ℝ)/aH^2:=by rw[ļ,ϖ,jA]
   _≤(2*aH)/aH^2:=by
    gcongr;have h1:ϭ.card≤(Ã ⌈aH⌉₊ ⌊2*aH⌋₊).card:=Ū ϰ;have h2:(Ã ⌈aH⌉₊ ⌊2*aH⌋₊).card≤⌊2*aH⌋₊:=by rw[dn];have:1≤⌈aH⌉₊:=Ml.2 (by linarith only[nr]);omega
    exact(ϟ.2 (Ŀ h1 h2)).trans (Ċ (by linarith only[nr]))
   _=2/aH:=by field_simp
  exact L2.trans (ē (ĝ fun _ _=>by positivity) LF k)
 have TQ:1≤A:=mD (by linarith);have Re:1≤B:=mD (by linarith);have Li:=m' D A B T TQ Re hT (fun m hm=>⟨fO.1 (Ç.1 hm).1,(eM (by linarith only[Re])).1 (Ç.1 hm).2⟩) a cG pt mj;have C2:∑t∈cG,‖∑p∈ϭ,f p*(p:ℂ)^(-(1+Á*t))‖^(2*k)=∑t∈cG,‖∑d∈D,a d*(d:ℂ)^(-(1+Á*t))‖^2:=by refine É rfl fun t _=>?_;rw[ak 2 k,sD,←sE,HL t]
 rw[C2];have KJ:À B=(k:ℝ)*À (2*aH):=Ĵ (2*aH) k;calc∑t∈cG,‖∑d∈D,a d*(d:ℂ)^(-(1+Á*t))‖^2≤32*(T+1+B)*(1+(À B)^2)*((k.factorial:ℝ)*(2/aH)^k):=Li.trans (Å Gg (by positivity))
 _=32*(1+((k:ℝ)*À (2*aH))^2)*(k.factorial:ℝ)*(2:ℝ)^k*((T+1)/aH^k+(2:ℝ)^k):=by rw[KJ,fl];simp only[B,az];field_simp
set_option maxHeartbeats 800000 in lemma mi:Ig:=by
 refine⟨Â (Â 1000000),?_⟩;intro X T hX HJ UV PU QU HU f S4 v hv cG DF mj;have kz:Â 1000000≤À X:=by rw[←ā (Â 1000000)];exact ß (Ý _) hX
 have MW:(1000000:ℝ)≤À (À X):=by rw[←ā 1000000];exact ß (Ý _) kz
 have b7:0<À X:=è (Ý _) kz;have C4:2≤HU:=by
  have h1:Â 100≤HU:=by
   have:Â 100≤(Â 1000000)^(201/10000:ℝ):=by rw[Ė (Ý _),ā];apply þ.2;norm_num
   exact this.trans (dR (Ý _).le kz (by norm_num))
  linarith[Ú (100:ℝ)]
 have o3:0<HU:=by linarith
 set aH:ℝ:=Â ((v:ℝ)/HU);have JK:(1/2:ℝ)*À X^(9799/10000:ℝ)≤(v:ℝ)/HU:=by
  have xh:À PU=À X^(9799/10000:ℝ):=ā _;have h1:HU*À PU-1<(v:ℝ):=by
   have:=bj (HU*À PU);have Qq:(⌊HU*À PU⌋₊:ℝ)≤(v:ℝ):=by exact_mod_cast(Ç.1 hv).1
   linarith
  have h2:À PU-1/HU≤(v:ℝ)/HU:=by rw[ń o3];field_simp[o3.ne'];linarith
  have h3:(100:ℝ)≤À PU:=by
   rw[xh];have:Â 100≤À X^(9799/10000:ℝ):=by
    calc Â 100≤(Â 1000000)^(9799/10000:ℝ):=by rw[Ė (Ý _),ā];apply þ.2;norm_num
    _≤À X^(9799/10000:ℝ):=dR (Ý _).le kz (by norm_num)
   linarith[Ú (100:ℝ)]
  have h4:1/HU≤1:=(ϗ o3).2 (by linarith);rw[xh]at h2 h3;linarith
 have x9:2≤aH:=by
  have h1:1≤(v:ℝ)/HU:=by
   have:Â 100≤À X^(9799/10000:ℝ):=by
    calc Â 100≤(Â 1000000)^(9799/10000:ℝ):=by rw[Ė (Ý _),ā];apply þ.2;norm_num
    _≤À X^(9799/10000:ℝ):=dR (Ý _).le kz (by norm_num)
   linarith[Ú (100:ℝ)]
  calc(2:ℝ)≤Â 1:=by linarith[Ú (1:ℝ)]
  _≤aH:=þ.2 h1
 set k:ℕ:=⌈À (T+1)/((v:ℝ)/HU)⌉₊;have uA:0<(v:ℝ)/HU:=by have:(0:ℝ)<À aH:=Ŧ (by linarith);rwa[ā]at this
 have CE:1≤k:=Ml.2 (vc (Ŧ (by linarith)) uA);have HH:T+1≤aH^k:=by
  have h1:À (T+1)≤(k:ℝ)*((v:ℝ)/HU):=(Ņ uA).1 (Nat.le_ceil _);calc T+1=Â (À (T+1)):=(Ϸ (by linarith)).symm
  _≤Â ((k:ℝ)*((v:ℝ)/HU)):=þ.2 h1
  _=aH^k:=by simp only[aH,bV]
 set ϭ:=(Ã ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ü;have uX:∀p∈ϭ,aH≤(p:ℝ)∧(p:ℝ)≤2*aH:=by
  intro p hp;have yc:=Ç.1 (Æ.1 hp).1;refine⟨Ŀ (aA _ _) (fO.1 yc.1),?_⟩;have h1:(p:ℝ)≤Â (((v+1:ℕ):ℝ)/HU):=Ŀ ((eM (by positivity)).1 yc.2) (Ũ _ _);have h2:Â (((v+1:ℕ):ℝ)/HU)=aH*Â (1/HU):=by simp only[aH,←ě];congr 1;push_cast;ring
  have QR:Â (1/HU)≤2:=by have IQ:=Real.exp_bound (x:=1/HU) (n:=1) (by rw[Œ (by positivity)];exact(ϗ o3).2 (by linarith)) (by norm_num);simp only[vq,pow_zero,Nat.factorial_zero,ϔ,Bj,va,Nat.factorial_one,Œ (by positivity:(0:ℝ)≤1/HU)]at IQ;rw[ij]at IQ;have:1/HU≤1/2:=đ (by norm_num) C4;linarith
  nlinarith[Ý ((v:ℝ)/HU)]
 have On:=gW HJ x9 CE ϭ (fun p hp=>(Æ.1 hp).2) uX f S4 cG (fun t ht=>(DF t ht).1) mj;have C1:(cG.card:ℝ)*(1/À X^(100:ℕ))^(2*k)≤∑t∈cG,‖∑p∈ϭ,f p*(p:ℂ)^(-(1+Á*t))‖^(2*k):=by
  calc(cG.card:ℝ)*(1/À X^(100:ℕ))^(2*k)=∑_t∈cG,(1/À X^(100:ℕ))^(2*k):=by rw[ļ,ϖ]
  _≤∑t∈cG,‖∑p∈ϭ,f p*(p:ℂ)^(-(1+Á*t))‖^(2*k):=Ò fun t ht=>ē (by positivity) (DF t ht).2 (2*k)
 have np:(k:ℝ)≤3*À X^(201/10000:ℝ):=by
  have G1:À (T+1)≤À X:=ß (by linarith) (by linarith);have h1:À (T+1)/((v:ℝ)/HU)≤2*À X^(201/10000:ℝ):=by
   calc À (T+1)/((v:ℝ)/HU)≤À X/((1/2:ℝ)*À X^(9799/10000:ℝ)):=mH b7.le G1 (by positivity) JK
   _=2*(À X/À X^(9799/10000:ℝ)):=by ring
   _=2*À X^(201/10000:ℝ):=by congr 1;rw[r8 (ϑ b7 _).ne',←Ω b7];norm_num
  have h2:(k:ℝ)≤À (T+1)/((v:ℝ)/HU)+1:=(Nat.ceil_lt_add_one (bi (ä (by linarith)) (by positivity))).le;have h3:(1:ℝ)≤À X^(201/10000:ℝ):=by linarith
  linarith
 have AG:(cG.card:ℝ)≤64*(1+((k:ℝ)*À (2*aH))^2)*(k.factorial:ℝ)*(4:ℝ)^k*(À X^(200:ℕ))^k:=by
  have tP:=C1.trans On;have HI:(T+1)/aH^k+(2:ℝ)^k≤2*(2:ℝ)^k:=by have h1:(T+1)/aH^k≤1:=(ϗ (by positivity)).2 HH;have h2:(1:ℝ)≤(2:ℝ)^k:=mD (by norm_num);linarith
  have rt:(cG.card:ℝ)*(1/À X^(100:ℕ))^(2*k)≤64*(1+((k:ℝ)*À (2*aH))^2)*(k.factorial:ℝ)*(4:ℝ)^k:=by
   calc _≤32*(1+((k:ℝ)*À (2*aH))^2)*(k.factorial:ℝ)*(2:ℝ)^k*(2*(2:ℝ)^k):=tP.trans (Å HI (by positivity))
   _=64*(1+((k:ℝ)*À (2*aH))^2)*(k.factorial:ℝ)*((2:ℝ)*2)^k:=by rw[show((2:ℝ)*2)^k=(2:ℝ)^k*(2:ℝ)^k from az 2 2 k];ring
   _=64*(1+((k:ℝ)*À (2*aH))^2)*(k.factorial:ℝ)*(4:ℝ)^k:=by norm_num
  have k5:(1/À X^(100:ℕ))^(2*k)*(À X^(200:ℕ))^k=1:=by rw[aS,Ua,←sD,show 100*(2*k)=200*k by ring,←sD];exact ig (ť b7 _).ne'
  have bv:=Ï rt (by positivity:0≤(À X^(200:ℕ))^k);rw[ŏ,k5,ϳ]at bv;exact bv
 refine AG.trans ?_;have Oz:À (2*aH)≤2*À X:=by
  have Qo:(v:ℝ)/HU≤À X:=by
   rw[Ņ o3];have Qp:(v:ℝ)≤(⌊HU*À QU⌋₊:ℝ):=by exact_mod_cast(Ç.1 hv).2
   have Oy:À QU≤À X:=by simp only[QU,ā];exact lT b7.le (by linarith)
   have UO:=Ċ (by simp only[QU,ā];positivity:0≤HU*À QU);nlinarith
  rw[ap (by norm_num) (Ý _).ne',ā];have:À 2≤1:=by linarith[Ī (by norm_num:(0:ℝ)<2)]
  linarith[Ú (1000000:ℝ)]
 have OF:(k:ℝ)≤À X:=np.trans (by
  have h1:À X^(201/10000:ℝ)≤À X^(1/2:ℝ):=Ę (by linarith[Ú (1000000:ℝ)]) (by norm_num);have iW:À X^(1/2:ℝ)*À X^(1/2:ℝ)=À X:=by rw[←Ω b7];norm_num
  have h3:(3:ℝ)≤À X^(1/2:ℝ):=by
   have:(9:ℝ)≤À X:=by linarith[Ú (1000000:ℝ)]
   calc(3:ℝ)=(9:ℝ)^(1/2:ℝ):=by rw[show(9:ℝ)=3^2 by norm_num,←ŋ,←am (by norm_num)];norm_num
   _≤À X^(1/2:ℝ):=dR (by norm_num) this (by norm_num)
  nlinarith);have KF:(1000:ℝ)≤À X:=by linarith[Ú (1000000:ℝ)]
 have As:64*(1+((k:ℝ)*À (2*aH))^2)≤(À X)^5:=by have xZ:0≤À (2*aH):=ä (by linarith[sk (show(0:ℝ)≤(v:ℝ)/HU by positivity)]);have h2:((k:ℝ)*À (2*aH))^2≤(2*(À X)^2)^2:=ē (Ř (Č k) xZ) (by nlinarith) 2;nlinarith[ÿ (À X),gr b7.le 3]
 have uS:(k.factorial:ℝ)*(4:ℝ)^k*(À X^(200:ℕ))^k≤(À X^(202:ℕ))^k:=by
  have UJ:(k.factorial:ℝ)≤(k:ℝ)^k:=by exact_mod_cast Nat.factorial_le_pow k
  have U3:(k:ℝ)*4≤(À X)^2:=by nlinarith
  calc(k.factorial:ℝ)*(4:ℝ)^k*(À X^(200:ℕ))^k≤((k:ℝ)^k*(4:ℝ)^k)*(À X^(200:ℕ))^k:=by gcongr
  _=((k:ℝ)*4*À X^(200:ℕ))^k:=by rw[←az,←az]
  _≤((À X)^2*À X^(200:ℕ))^k:=by gcongr
  _=(À X^(202:ℕ))^k:=by congr 1;ring
 have B_:(À X)^5*(À X^(202:ℕ))^k=Â ((202*(k:ℝ)+5)*À (À X)):=by rw[←sD,←nY,←Ϸ (ť b7 _),Ĵ];congr 1;push_cast;ring
 have w9:(202*(k:ℝ)+5)*À (À X)≤À X^(1/40:ℝ):=by
  have OA:611*À (À X)≤À X^(49/10000:ℝ):=by
   set u:=À X^(49/20000:ℝ);have mm:0<u:=ϑ b7 _;have JN:u*u=À X^(49/10000:ℝ):=by simp only[u,←Ω b7];norm_num
   have QH:À u≤u:=by have:=Ú (À u);rw[Ϸ mm]at this;linarith
   have KD:À u=(49/20000:ℝ)*À (À X):=by simp only[u,ug b7]
   have Qs:(10^6:ℝ)≤u:=by
    have h1:Â 1000≤u:=by
     calc Â 1000≤(Â 1000000)^(49/20000:ℝ):=by rw[Ė (Ý _),ā];apply þ.2;norm_num
     _≤À X^(49/20000:ℝ):=dR (Ý _).le kz (by norm_num)
    have TV:(2:ℝ)≤Â 1:=by linarith[Ú (1:ℝ)]
    have Ri:(10^6:ℝ)≤Â 1000:=by
     calc(10^6:ℝ)≤(2:ℝ)^20:=by norm_num
     _≤(2:ℝ)^1000:=pow_le_pow_right₀ (by norm_num) (by norm_num)
     _≤(Â 1)^1000:=ē (by norm_num) TV 1000
     _=Â 1000:=by rw[←bV];norm_num
    linarith
   rw[←JN];nlinarith
  have rz:À X^(201/10000:ℝ)*À X^(49/10000:ℝ)=À X^(1/40:ℝ):=by rw[←Ω b7];norm_num
  have Rf:202*(k:ℝ)+5≤611*À X^(201/10000:ℝ):=by
   have:(1:ℝ)≤À X^(201/10000:ℝ):=by linarith
   linarith
  calc(202*(k:ℝ)+5)*À (À X)≤(611*À X^(201/10000:ℝ))*À (À X):=by gcongr
  _=À X^(201/10000:ℝ)*(611*À (À X)):=by ring
  _≤À X^(201/10000:ℝ)*À X^(49/10000:ℝ):=by gcongr
  _=À X^(1/40:ℝ):=rz
 calc 64*(1+((k:ℝ)*À (2*aH))^2)*(k.factorial:ℝ)*(4:ℝ)^k*(À X^(200:ℕ))^k=(64*(1+((k:ℝ)*À (2*aH))^2))*((k.factorial:ℝ)*(4:ℝ)^k*(À X^(200:ℕ))^k):=by ring
 _≤(À X)^5*(À X^(202:ℕ))^k:=ĸ As uS (by positivity) (by positivity)
 _=Â ((202*(k:ℝ)+5)*À (À X)):=B_
 _≤Â (À X^(1/40:ℝ)):=þ.2 w9
end
section
open Finset Real MeasureTheory Set Complex
open scoped Classical FourierTransform ArithmeticFunction.vonMangoldt
lemma cj(R:ℝ)(hR:0<R):∫t:ℝ,R*Ì*Â (-(2*Ì*R*|t|))=1:=by
 have h0:∫t:ℝ,Â (-|t|)=2:=by
  have h:=rU 0;rw[Ē]at h;simp only[aP,ϕ,ă,gA,one_smul,e3,De (by norm_num:2≠0),ax,Bj]at h;have h1:((∫t:ℝ,Â (-|t|):ℝ):ℂ)=2:=by exact(integral_ofReal (𝕜:=ℂ)).symm.trans h
  exact_mod_cast h1
 have ϰ:=cC (fun u:ℝ=>Â (-|u|)) (2*Ì*R);have zF:(fun t:ℝ=>Â (-|(2*Ì*R)*t|))=fun t:ℝ=>Â (-(2*Ì*R*|t|)):=by funext t;rw[ii,ϙ (by positivity:(0:ℝ)<2*Ì*R)]
 rw[zF,h0,ğ,ϙ (qd.2 (by positivity:(0:ℝ)<2*Ì*R))]at ϰ;rw[Ù,ϰ];field_simp[hR.ne',fJ.ne']
set_option maxHeartbeats 800000 in lemma dJ(φ:ℝ→ℂ)(m_:ö φ)(ts:ö (fun u:ℝ=>‖φ u‖^2)):ö (fun w:ℝ=>‖𝓕 φ w‖^2)∧∫w:ℝ,‖𝓕 φ w‖^2≤∫u:ℝ,‖φ u‖^2:=by
 have lb:Ĥ (𝓕 φ):=cL jn (by fun_prop) m_;have AQ:∀R:ℝ,0<R→∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2≤∫u:ℝ,‖φ u‖^2:=by
  intro R hR;have aU:ö (fun w:ℝ=>(1+(w/R)^2)⁻¹):=by have h:=Ľ.comp_mul_left' (dy hR.ne');exact h.congr (Ä fun w=>by simp[ch])
  have x':ö (fun t:ℝ=>R*Ì*Â (-(2*Ì*R*|t|))):=by have h:=dv.norm.comp_mul_left' (by positivity:(2*Ì*R)≠0);refine(h.const_mul (R*Ì)).congr (Ä fun t=>?_);simp only[e3,Ô,Ê (Ý _).le,ii,ϙ (by positivity:(0:ℝ)<2*Ì*R)]
  have HY:ö (fun p:ℝ×(ℝ×ℝ)=>(((1+(p.1/R)^2)⁻¹:ℝ):ℂ)*(È (↑(2*Ì*p.1*(p.2.2-p.2.1))*Á)*(φ p.2.1*Ą ℂ (φ p.2.2)))):=by
   have ry:ö (fun p:ℝ×ℝ=>φ p.1*Ą ℂ (φ p.2)):=m_.mul_prod (yV.toContinuousLinearMap.integrable_comp m_);have tE:ö (fun p:ℝ×(ℝ×ℝ)=>(((1+(p.1/R)^2)⁻¹:ℝ):ℂ)*(φ p.2.1*Ą ℂ (φ p.2.2))):=aU.ofReal.mul_prod ry;refine tE.norm.mono' ?_ (Ä fun p=>?_);·exact(aU.ofReal.aestronglyMeasurable.comp_fst.mul ((by fun_prop:Ĥ fun p:ℝ×(ℝ×ℝ)=>È (↑(2*Ì*p.1*(p.2.2-p.2.1))*Á)).aestronglyMeasurable.mul ry.aestronglyMeasurable.comp_snd))
   ·rw[ê,ê,ò,ŀ,←ê]
  have qL:((∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:ℝ):ℂ)=∫w:ℝ,∫uv:ℝ×ℝ,(((1+(w/R)^2)⁻¹:ℝ):ℂ)*(È (↑(2*Ì*w*(uv.2-uv.1))*Á)*(φ uv.1*Ą ℂ (φ uv.2))):=by
   have Lu:((∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:ℝ):ℂ)=∫w:ℝ,(((1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:ℝ):ℂ):=(integral_ofReal (𝕜:=ℂ)).symm;rw[Lu];refine Ł (Ä fun w=>?_);have iW:((‖𝓕 φ w‖^2:ℝ):ℂ)=𝓕 φ w*Ą ℂ (𝓕 φ w):=by rw[kL,ĺ]
   dsimp only;rw[Ϭ,iW,Ù];congr 1;rw[Ē];have uW:Ą ℂ (∫v:ℝ,È (↑(-2*Ì*v*w)*Á)•φ v)=∫v:ℝ,È (↑(2*Ì*v*w)*Á)*Ą ℂ (φ v):=by rw[←integral_conj];refine Ł (Ä fun v=>?_);dsimp only;rw[ğ,nZ,←kM];congr 1;congr 1;push_cast;simp[cq,map_ofNat]
   rw[uW,←integral_prod_mul];refine Ł (Ä fun uv=>?_);dsimp only;rw[ğ];have jW:È (↑(-2*Ì*uv.1*w)*Á)*È (↑(2*Ì*uv.2*w)*Á)=È (↑(2*Ì*w*(uv.2-uv.1))*Á):=by rw[←ŕ];congr 1;push_cast;ring
   calc È (↑(-2*Ì*uv.1*w)*Á)*φ uv.1*(È (↑(2*Ì*uv.2*w)*Á)*Ą ℂ (φ uv.2))=(È (↑(-2*Ì*uv.1*w)*Á)*È (↑(2*Ì*uv.2*w)*Á))*(φ uv.1*Ą ℂ (φ uv.2)):=by ring
   _=È (↑(2*Ì*w*(uv.2-uv.1))*Á)*(φ uv.1*Ą ℂ (φ uv.2)):=by rw[jW]
  rw[ba HY]at qL;have xO:∫uv:ℝ×ℝ,∫w:ℝ,(((1+(w/R)^2)⁻¹:ℝ):ℂ)*(È (↑(2*Ì*w*(uv.2-uv.1))*Á)*(φ uv.1*Ą ℂ (φ uv.2)))=∫uv:ℝ×ℝ,((R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)):ℝ):ℂ)*(φ uv.1*Ą ℂ (φ uv.2)):=by
   refine Ł (Ä fun uv=>?_);have zK:(fun w:ℝ=>(((1+(w/R)^2)⁻¹:ℝ):ℂ)*(È (↑(2*Ì*w*(uv.2-uv.1))*Á)*(φ uv.1*Ą ℂ (φ uv.2))))=fun w=>(È (↑(w*(2*Ì*(uv.2-uv.1)))*Á)*((1+(w/R)^2:ℝ):ℂ)⁻¹)*(φ uv.1*Ą ℂ (φ uv.2)):=by
    funext w;have aD:(↑(2*Ì*w*(uv.2-uv.1)):ℂ)*Á=↑(w*(2*Ì*(uv.2-uv.1)))*Á:=by push_cast;ring
    rw[aD];push_cast;ring
   dsimp only;rw[zK,bk,Ŭ R (2*Ì*(uv.2-uv.1)) hR];rw[ii,ϙ (by positivity:(0:ℝ)<2*Ì)];push_cast;ring_nf
  rw[xO]at qL;have rQ:∀u:ℝ,∫v:ℝ,R*Ì*Â (-(2*Ì*R*|v-u|))=1:=fun u=>by rw[wF (fun t=>R*Ì*Â (-(2*Ì*R*|t|))) u];exact cj R hR
  have k0:ö (fun uv:ℝ×ℝ=>(R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*(‖φ uv.1‖^2/2)):=by
   have Cw:cO (fun uv:ℝ×ℝ=>(R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*(‖φ uv.1‖^2/2)) ((Þ:vo ℝ).prod (Þ:vo ℝ)):=bz (α:=ℝ) (β:=ℝ)▸((by fun_prop:Ĥ fun uv:ℝ×ℝ=>R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|))).aestronglyMeasurable.mul (ts.div_const 2).aestronglyMeasurable.comp_fst);rw[bz,integrable_prod_iff Cw];refine⟨Ä fun u=>?_,?_⟩;·dsimp only;exact(x'.comp_sub_right u).mul_const _
   ·have aD:(fun u:ℝ=>∫v:ℝ,‖(R*Ì*Â (-(2*Ì*R*|v-u|)))*(‖φ u‖^2/2)‖)=fun u=>‖φ u‖^2/2:=by funext u;have rD:∀v,‖(R*Ì*Â (-(2*Ì*R*|v-u|)))*(‖φ u‖^2/2)‖=(R*Ì*Â (-(2*Ì*R*|v-u|)))*(‖φ u‖^2/2):=fun v=>Ê (by positivity);simp_rw[rD,bk,rQ u,ŀ]
    rw[aD];exact ts.div_const 2
  have nO:ö (fun uv:ℝ×ℝ=>(R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*(‖φ uv.2‖^2/2)):=by have h:=(Measure.measurePreserving_swap (μ:=Þ) (ν:=Þ)).integrable_comp_emb Iw.measurableEmbedding|>.2 k0;refine h.congr (Ä fun uv=>?_);simp[Ϙ]
  have uU:ö (fun uv:ℝ×ℝ=>(R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*((‖φ uv.1‖^2+‖φ uv.2‖^2)/2)):=by refine(k0.add nO).congr (Ä fun uv=>?_);simp only[qS];ring
  have gl:ö (fun uv:ℝ×ℝ=>‖((R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)):ℝ):ℂ)*(φ uv.1*Ą ℂ (φ uv.2))‖):=by
   refine uU.mono' ?_ (Ä fun uv=>?_);·exact(((by fun_prop:Ĥ fun uv:ℝ×ℝ=>((R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)):ℝ):ℂ)).aestronglyMeasurable.mul (m_.mul_prod (yV.toContinuousLinearMap.integrable_comp m_)).aestronglyMeasurable).norm)
   ·rw[Ê (ì _),ê,Ô,Ê (by positivity),ê,cf];have s5:‖φ uv.1‖*‖φ uv.2‖≤(‖φ uv.1‖^2+‖φ uv.2‖^2)/2:=by nlinarith[ÿ (‖φ uv.1‖-‖φ uv.2‖)]
    exact Å s5 (by positivity)
  have v9:∫uv:ℝ×ℝ,(R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*(‖φ uv.1‖^2/2)=(∫u:ℝ,‖φ u‖^2)/2:=by rw[bz,integral_prod _ (bz (α:=ℝ) (β:=ℝ)▸k0)];simp_rw[bk,rQ,ŀ,Uk]
  have v8:∫uv:ℝ×ℝ,(R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*(‖φ uv.2‖^2/2)=(∫u:ℝ,‖φ u‖^2)/2:=by
   rw[bz,integral_prod_symm _ (bz (α:=ℝ) (β:=ℝ)▸nO)];have ya:∀v:ℝ,∫u:ℝ,R*Ì*Â (-(2*Ì*R*|v-u|))=1:=fun v=>by simp_rw[Ϙ v];exact rQ v
   simp_rw[bk,ya,ŀ,Uk]
  have rD:0≤∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:=bP fun w=>by positivity
  calc∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2=‖((∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:ℝ):ℂ)‖:=by rw[Ô,Ê rD]
  _=‖∫uv:ℝ×ℝ,((R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)):ℝ):ℂ)*(φ uv.1*Ą ℂ (φ uv.2))‖:=by rw[qL]
  _≤∫uv:ℝ×ℝ,‖((R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)):ℝ):ℂ)*(φ uv.1*Ą ℂ (φ uv.2))‖:=ı _
  _≤∫uv:ℝ×ℝ,(R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*((‖φ uv.1‖^2+‖φ uv.2‖^2)/2):=by
   refine yy gl uU fun uv=>?_;rw[ê,Ô,Ê (by positivity),ê,cf];have s5:‖φ uv.1‖*‖φ uv.2‖≤(‖φ uv.1‖^2+‖φ uv.2‖^2)/2:=by nlinarith[ÿ (‖φ uv.1‖-‖φ uv.2‖)]
   exact Å s5 (by positivity)
  _=∫uv:ℝ×ℝ,((R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*(‖φ uv.1‖^2/2)+(R*Ì*Â (-(2*Ì*R*|uv.2-uv.1|)))*(‖φ uv.2‖^2/2)):=by refine Ł (Ä fun uv=>by ring)
  _=(∫u:ℝ,‖φ u‖^2)/2+(∫u:ℝ,‖φ u‖^2)/2:=by rw[dT k0 nO,v9,v8]
  _=∫u:ℝ,‖φ u‖^2:=by ring
 have xl:∫⁻w:ℝ,ō (‖𝓕 φ w‖^2)≤ō (∫u:ℝ,‖φ u‖^2):=by
  let g:ℕ→ℝ→ENNReal:=fun n w=>ō ((1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖^2);have mv:∀n:ℕ,ao (g n):=fun n=>jD.comp ((ay (by fun_prop) (fun w=>by positivity)).measurable.mul (lb.norm.pow 2).measurable);have nQ:∀w:ℝ,ĳ (fun n:ℕ=>g n w) ó (pS (ō (‖𝓕 φ w‖^2))):=by intro w;refine sp.continuousAt.tendsto.comp ?_;have h1:ĳ (fun n:ℕ=>w/((n:ℝ)+1)) ó (pS 0):=aJ.div_atTop (nx _ 1 aR);have h2:ĳ (fun n:ℕ=>(1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖^2) ó (pS ((1+(0:ℝ)^2)⁻¹*‖𝓕 φ w‖^2)):=(((aJ.add (h1.pow 2)).inv₀ (by norm_num)).mul_const _);simpa using h2
  have wi:∫⁻w:ℝ,ō (‖𝓕 φ w‖^2)≤g2 (fun n:ℕ=>∫⁻w:ℝ,g n w) ó:=by
   have h1:∫⁻w:ℝ,g2 (fun n=>g n w) ó≤g2 (fun n=>∫⁻w:ℝ,g n w) ó:=EB mv;have aD:(fun w=>g2 (fun n=>g n w) ó)=fun w=>ō (‖𝓕 φ w‖^2):=by funext w;exact(nQ w).liminf_eq
   rwa[aD]at h1
  refine wi.trans (ol (m7 fun n=>?_));have Ć:(0:ℝ)<(n:ℝ)+1:=by positivity
  have aU:ö (fun w:ℝ=>(1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖^2):=by
   have hK:ö (fun w:ℝ=>(1+(w/((n:ℝ)+1))^2)⁻¹):=by have h:=Ľ.comp_mul_left' (dy Ć.ne');exact h.congr (Ä fun w=>by simp[ch])
   have O2:∀w:ℝ,‖𝓕 φ w‖≤∫u:ℝ,‖φ u‖:=fun w=>by
    rw[Ē];calc‖∫u:ℝ,È (↑(-2*Ì*u*w)*Á)•φ u‖≤∫u:ℝ,‖È (↑(-2*Ì*u*w)*Á)•φ u‖:=ı _
    _=∫u:ℝ,‖φ u‖:=Ł (Ä fun u=>by dsimp only;rw[ğ,ê,ò,ŀ])
   refine(hK.mul_const ((∫u:ℝ,‖φ u‖)^2)).mono' ?_ (Ä fun w=>?_);·exact((ay (by fun_prop) (fun w=>by positivity)).mul (lb.norm.pow 2)).aestronglyMeasurable
   ·rw[Ê (by positivity)];have MX:0≤∫u:ℝ,‖φ u‖:=bP fun u=>ì (φ u);exact Å (ι (by linarith[ì (𝓕 φ w)]) (O2 w)) (by positivity)
  rw[←ś aU (Ä fun w=>by positivity)];exact eP (AQ ((n:ℝ)+1) Ć)
 have la:ö (fun w:ℝ=>‖𝓕 φ w‖^2):=by refine⟨(lb.norm.pow 2).aestronglyMeasurable,?_⟩;rw[hasFiniteIntegral_iff_ofReal (Ä fun w=>by positivity)];exact xl.trans_lt f8
 refine⟨la,?_⟩;have h1:=vt lP xl;rw[←ś la (Ä fun w=>by positivity),f7 (bP fun w=>by positivity),f7 (bP fun u=>by positivity)]at h1;exact h1
lemma mf(φ:ℝ→ℂ)(m_:ö φ)(ts:ö (fun u:ℝ=>‖φ u‖^2))(tr:∃M:ℝ,∀u:ℝ,‖φ u‖≤M)(rk:∀ᵐu:ℝ,sP φ u):∫u:ℝ,‖φ u‖^2≤∫w:ℝ,‖𝓕 φ w‖^2:=by
 rcases tr with⟨M,hM⟩;have LK:0≤M:=(ì (φ 0)).trans (hM 0);have la:=(dJ φ m_ ts).1;have lb:Ĥ (𝓕 φ):=cL jn (by fun_prop) m_;have xm:∀w:ℝ,‖𝓕 φ w‖≤∫u:ℝ,‖φ u‖:=fun w=>by
  rw[Ē];calc‖∫u:ℝ,È (↑(-2*Ì*u*w)*Á)•φ u‖≤∫u:ℝ,‖È (↑(-2*Ì*u*w)*Á)•φ u‖:=ı _
  _=∫u:ℝ,‖φ u‖:=Ł (Ä fun u=>by dsimp only;rw[ğ,ê,ò,ŀ])
 let ψ:ℕ→ℝ→ℂ:=fun n w=>(((1+(w/((n:ℝ)+1))^2)⁻¹:ℝ):ℂ)*𝓕 φ w;let conv:ℕ→ℝ→ℂ:=fun n u=>∫v:ℝ,φ v*((((n:ℝ)+1)*Ì*Â (-(2*Ì*((n:ℝ)+1)*|u-v|)):ℝ):ℂ);have rL:∀n:ℕ,∀u:ℝ,conv n u=𝓕 (ψ n) (-u):=by
  intro n u;set R:ℝ:=(n:ℝ)+1;have hR:0<R:=by positivity
  rw[Ē];have aU:ö (fun w:ℝ=>(1+(w/R)^2)⁻¹):=by have h:=Ľ.comp_mul_left' (dy hR.ne');exact h.congr (Ä fun w=>by simp[ch])
  have gl:ö (fun p:ℝ×ℝ=>È (↑(2*Ì*p.1*(u-p.2))*Á)*(((1+(p.1/R)^2)⁻¹:ℝ):ℂ)*φ p.2):=by
   have yb:Ĥ (fun p:ℝ×ℝ=>È (↑(2*Ì*p.1*(u-p.2))*Á)*(((1+(p.1/R)^2)⁻¹:ℝ):ℂ)):=fc (by fun_prop) (Š.comp (ay (by fun_prop) (fun p=>by positivity)));refine(aU.ofReal.mul_prod m_).norm.mono' ?_ (Ä fun p=>?_);·exact yb.aestronglyMeasurable.mul m_.aestronglyMeasurable.comp_snd
   ·exact cJ (by rw[ê,ê,ò,ŀ,←ê];rfl)
  have h1:∫w:ℝ,È (↑(-2*Ì*w*-u)*Á)•ψ n w=∫w:ℝ,∫v:ℝ,È (↑(2*Ì*w*(u-v))*Á)*(((1+(w/R)^2)⁻¹:ℝ):ℂ)*φ v:=by
   refine Ł (Ä fun w=>?_);simp only[ψ,ğ,Ē];rw[←Ù,←Ù];refine Ł (Ä fun v=>?_);have jW:È (↑(-2*Ì*w*-u)*Á)*È (↑(-2*Ì*v*w)*Á)=È (↑(2*Ì*w*(u-v))*Á):=by rw[←ŕ];congr 1;push_cast;ring
   calc È (↑(-2*Ì*w*-u)*Á)*((((1+(w/R)^2)⁻¹:ℝ):ℂ)*(È (↑(-2*Ì*v*w)*Á)*φ v))=(È (↑(-2*Ì*w*-u)*Á)*È (↑(-2*Ì*v*w)*Á))*(((1+(w/R)^2)⁻¹:ℝ):ℂ)*φ v:=by ring
   _=È (↑(2*Ì*w*(u-v))*Á)*(((1+(w/R)^2)⁻¹:ℝ):ℂ)*φ v:=by rw[jW]
  rw[h1,ba gl];refine Ł (Ä fun v=>?_);have zK:(fun w:ℝ=>È (↑(2*Ì*w*(u-v))*Á)*(((1+(w/R)^2)⁻¹:ℝ):ℂ)*φ v)=fun w=>(È (↑(w*(2*Ì*(u-v)))*Á)*((1+(w/R)^2:ℝ):ℂ)⁻¹)*φ v:=by funext w;push_cast;ring_nf
  dsimp only;rw[zK,bk,Ŭ R (2*Ì*(u-v)) hR,ii,ϙ (by positivity:(0:ℝ)<2*Ì)];simp only[R];push_cast;ring_nf
 have x7:∀u:ℝ,sP φ u→ĳ (fun n:ℕ=>conv n u) ó (pS (φ u)):=by
  intro u hu;rw[Metric.tendsto_atTop];intro ε ud;rcases Metric.continuousAt_iff.1 hu (ε/2) (by linarith)with⟨δ,oR,DH⟩;obtain⟨N,hN⟩:=ym (À (4*(M+1)/ε)/(2*Ì*δ));refine⟨N,fun n hn=>?_⟩;set R:ℝ:=(n:ℝ)+1;have hR:0<R:=by positivity
  have aU:ö (fun v:ℝ=>R*Ì*Â (-(2*Ì*R*|u-v|))):=by have h:=dv.norm.comp_mul_left' (by positivity:(2*Ì*R)≠0);have h2:=(h.const_mul (R*Ì)).comp_sub_right u;refine h2.congr (Ä fun v=>?_);simp only[e3,Ô,Ê (Ý _).le,ii,ϙ (by positivity:(0:ℝ)<2*Ì*R),Ϙ u v]
  have AW:∫v:ℝ,R*Ì*Â (-(2*Ì*R*|u-v|))=1:=by simp_rw[Ϙ u];rw[wF (fun t=>R*Ì*Â (-(2*Ì*R*|t|))) u];exact cj R hR
  have jG:conv n u-φ u=∫v:ℝ,(φ v-φ u)*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ):=by
   have h1:φ u=∫v:ℝ,φ u*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ):=by have Lu:(∫v:ℝ,((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ))=((∫v:ℝ,R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ):=integral_ofReal (𝕜:=ℂ);rw[Ù,Lu,AW,cY,ϳ]
   have Al:ö (fun v:ℝ=>φ v*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)):=by
    refine(aU.const_mul M).mono' ?_ (Ä fun v=>?_);·exact m_.aestronglyMeasurable.mul aU.ofReal.aestronglyMeasurable
    ·rw[ê,Ô,Ê (by positivity)];exact Ï (hM v) (by positivity)
   have Ak:ö (fun v:ℝ=>φ u*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)):=aU.ofReal.const_mul (φ u);conv_lhs=>rw[h1]
   simp only[conv];rw[←integral_sub Al Ak];refine Ł (Ä fun v=>by ring)
  rw[Bl,jG];set S_in:={v:ℝ| |u-v|<δ};have fa:mL S_in:=measurableSet_lt (by fun_prop) ü;have pA:ö (fun v:ℝ=>(φ v-φ u)*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)):=by
   refine(aU.const_mul (2*M)).mono' ?_ (Ä fun v=>?_);·exact(m_.aestronglyMeasurable.sub e8).mul aU.ofReal.aestronglyMeasurable
   ·rw[ê,Ô,Ê (by positivity)];have pu:‖φ v-φ u‖≤2*M:=(e6 _ _).trans (by linarith[hM v,hM u]);exact Ï pu (by positivity)
  calc‖∫v:ℝ,(φ v-φ u)*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)‖≤∫v:ℝ,‖(φ v-φ u)*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)‖:=ı _
  _=(∫v in S_in,‖(φ v-φ u)*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)‖)+(∫v in S_inᶜ,‖(φ v-φ u)*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)‖):=by rw[gx fa pA.norm]
  _≤(ε/2)*1+(2*(M+1))*Â (-(2*Ì*R*δ)):=by
   gcongr
   ·calc
    ∫v in S_in,‖(φ v-φ u)*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)‖≤∫v in S_in,(ε/2)*(R*Ì*Â (-(2*Ì*R*|u-v|))):=by
     refine ú pA.norm.integrableOn (aU.const_mul (ε/2)).integrableOn fa fun v hv=>?_;rw[ê,Ô,Ê (by positivity)];have w4:dist v u<δ:=by rwa[Real.dist_eq,Ϙ]
     exact Ï (fY (by simpa[Bl]using DH w4)) (by positivity)
    _≤∫v:ℝ,(ε/2)*(R*Ì*Â (-(2*Ì*R*|u-v|))):=dq (aU.const_mul (ε/2)) (Ä fun v=>by positivity)
    _=(ε/2)*1:=by rw[Ù,AW]
   ·have zx:∫v in S_inᶜ,R*Ì*Â (-(2*Ì*R*|u-v|))=Â (-(2*Ì*R*δ)):=by
     have xc:∫v in S_inᶜ,R*Ì*Â (-(2*Ì*R*|u-v|))=∫t in{t:ℝ|δ≤|t|},R*Ì*Â (-(2*Ì*R*|t|)):=by
      have mv:MeasurePreserving (fun v:ℝ=>v-u) Þ Þ:=measurePreserving_sub_right Þ u;have Gp:(fun v:ℝ=>v-u)⁻¹'{t:ℝ|δ≤|t|}=S_inᶜ:=by ext v;simp[S_in,Ϙ]
      have oW:=mv.setIntegral_preimage_emb (measurableEmbedding_subRight u) (fun t:ℝ=>R*Ì*Â (-(2*Ì*R*|t|))) {t:ℝ|δ≤|t|};rw[Gp]at oW;rw[←oW];exact ð fa.compl fun v _=>by rw[Ϙ]
     rw[xc];have hZ:{t:ℝ|δ≤|t|}=Iic (-δ)∪Ici δ:=by ext t;simp only[Dt,dz,yo,eo,le_abs,le_neg];tauto
     have kA:jE (Iic (-δ)) (Ici δ):=by rw[aV];intro t h1 h2;linarith[mem_Iic.1 h1,mem_Ici.1 h2]
     have xj:ö (fun t:ℝ=>R*Ì*Â (-(2*Ì*R*|t|))):=by have h:=dv.norm.comp_mul_left' (by positivity:(2*Ì*R)≠0);refine(h.const_mul (R*Ì)).congr (Ä fun t=>?_);simp only[e3,Ô,Ê (Ý _).le,ii,ϙ (by positivity:(0:ℝ)<2*Ì*R)]
     rw[hZ,ő kA bF xj.integrableOn xj.integrableOn];have LO:∫t in Ici δ,R*Ì*Â (-(2*Ì*R*|t|))=(1/2)*Â (-(2*Ì*R*δ)):=by
      rw[ð bF (fun t ht=>by rw[ϙ (è oR ht)]),Ù,j5];have h1:=e7 (a:=-(2*Ì*R)) (neg_lt_zero.2 (by positivity)) δ;have cV:(fun t:ℝ=>Â (-(2*Ì*R*t)))=fun t=>Â (-(2*Ì*R)*t):=by funext t;ring_nf
      rw[cV,h1];field_simp[hR.ne',fJ.ne']
     have Pj:∫t in Iic (-δ),R*Ì*Â (-(2*Ì*R*|t|))=(1/2)*Â (-(2*Ì*R*δ)):=by
      have z2:∫t in Iic (-δ),R*Ì*Â (-(2*Ì*R*|t|))=∫t in Ici δ,R*Ì*Â (-(2*Ì*R*|t|)):=by
       have z4:=qg (Þ:vo ℝ);have xR:Vr⁻¹'(Ici δ)=Iic (-δ):=by ext t;simp[le_neg]
       have oW:=z4.setIntegral_preimage_emb yM (fun t:ℝ=>R*Ì*Â (-(2*Ì*R*|t|))) (Ici δ);rw[xR]at oW;rw[←oW];exact ð ic fun t _=>by simp[ve]
      rw[z2,LO]
     rw[Pj,LO];ring
    calc∫v in S_inᶜ,‖(φ v-φ u)*((R*Ì*Â (-(2*Ì*R*|u-v|)):ℝ):ℂ)‖≤∫v in S_inᶜ,(2*(M+1))*(R*Ì*Â (-(2*Ì*R*|u-v|))):=by refine ú pA.norm.integrableOn (aU.const_mul (2*(M+1))).integrableOn fa.compl fun v _=>?_;rw[ê,Ô,Ê (by positivity)];have pu:‖φ v-φ u‖≤2*(M+1):=(e6 _ _).trans (by linarith[hM v,hM u]);exact Ï pu (by positivity)
    _=(2*(M+1))*Â (-(2*Ì*R*δ)):=by rw[Ù,zx]
  _<ε:=by
   have h1:À (4*(M+1)/ε)<2*Ì*R*δ:=by
    have LI:(N:ℝ)≤R:=by
     have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
     linarith
    have h2:=(eb (by positivity:0<2*Ì*δ)).1 hN;have h3:(N:ℝ)*(2*Ì*δ)≤R*(2*Ì*δ):=Ï LI (by positivity);linarith[show R*(2*Ì*δ)=2*Ì*R*δ by ring]
   have h2:4*(M+1)/ε<Â (2*Ì*R*δ):=by have:=Real.exp_lt_exp.2 h1;rwa[Ϸ (by positivity)]at this
   have h3:(2*(M+1))*Â (-(2*Ì*R*δ))<ε/2:=by rw[ϵ,←aw,eb (Ý _)];have h4:=(eb ud).1 h2;linarith
   linarith
 have KM:∫⁻u:ℝ,ō (‖φ u‖^2)≤ō (∫w:ℝ,‖𝓕 φ w‖^2):=by
  have wi:∫⁻u:ℝ,ō (‖φ u‖^2)≤g2 (fun n:ℕ=>∫⁻u:ℝ,ō (‖conv n u‖^2)) ó:=by
   have mv:∀n:ℕ,ao (fun u:ℝ=>ō (‖conv n u‖^2)):=fun n=>by
    have FV:ö (ψ n):=by
     set R:ℝ:=(n:ℝ)+1;have hK:ö (fun w:ℝ=>(1+(w/R)^2)⁻¹):=by have h:=Ľ.comp_mul_left' (dy (by positivity:R≠0));exact h.congr (Ä fun w=>by simp[ch])
     have k_:Ĥ fun w:ℝ=>(((1+(w/R)^2)⁻¹:ℝ):ℂ):=Š.comp (ay (by fun_prop) (fun w=>by positivity));refine(hK.mul_const (∫u:ℝ,‖φ u‖)).mono' ?_ (Ä fun w=>?_);·exact(k_.mul lb).aestronglyMeasurable
     ·simp only[ψ,R,ê,Ô,Ê (by positivity:0≤(1+(w/((n:ℝ)+1))^2)⁻¹)];exact Å (xm w) (by positivity)
    have oZ:Ĥ (conv n):=by have:conv n=fun u=>𝓕 (ψ n) (-u):=funext (rL n);rw[this];exact(cL jn (by fun_prop) FV).comp P_
    exact jD.comp (oZ.norm.pow 2).measurable
   have Tj:(fun u:ℝ=>ō (‖φ u‖^2))=ᵐ[Þ]fun u=>g2 (fun n=>ō (‖conv n u‖^2)) ó:=by filter_upwards[rk]with u hu;have nQ:ĳ (fun n=>ō (‖conv n u‖^2)) ó (pS (ō (‖φ u‖^2))):=sp.continuousAt.tendsto.comp (((x7 u hu).norm).pow 2);exact nQ.liminf_eq.symm
   rw[lintegral_congr_ae Tj];exact EB mv
  refine wi.trans (ol (m7 fun n=>?_));set R:ℝ:=(n:ℝ)+1;have hR:0<R:=by positivity
  have hK:ö (fun w:ℝ=>(1+(w/R)^2)⁻¹):=by have h:=Ľ.comp_mul_left' (dy hR.ne');exact h.congr (Ä fun w=>by simp[ch])
  have k_:Ĥ fun w:ℝ=>(((1+(w/R)^2)⁻¹:ℝ):ℂ):=Š.comp (ay (by fun_prop) (fun w=>by positivity));have FV:ö (ψ n):=by
   refine(hK.mul_const (∫u:ℝ,‖φ u‖)).mono' ?_ (Ä fun w=>?_);·exact(k_.mul lb).aestronglyMeasurable
   ·simp only[ψ,R,ê,Ô,Ê (by positivity:0≤(1+(w/((n:ℝ)+1))^2)⁻¹)];exact Å (xm w) (by positivity)
  have Jr:ö (fun w:ℝ=>‖ψ n w‖^2):=by
   refine la.mono' ?_ (Ä fun w=>?_);·exact((k_.mul lb).norm.pow 2).aestronglyMeasurable
   ·rw[Ê (ÿ _)];simp only[ψ,R,ê,Ô,Ê (by positivity:0≤(1+(w/((n:ℝ)+1))^2)⁻¹)];have h1:(1+(w/((n:ℝ)+1))^2)⁻¹≤1:=dl (by linarith[ÿ (w/((n:ℝ)+1))]);calc((1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖)^2≤(1*‖𝓕 φ w‖)^2:=by gcongr
    _=‖𝓕 φ w‖^2:=by ring
  have JL:=dJ (ψ n) FV Jr;have x8:ö (fun u:ℝ=>‖conv n u‖^2):=by
   have aD:(fun u:ℝ=>‖conv n u‖^2)=fun u=>‖𝓕 (ψ n) (-u)‖^2:=by funext u;rw[rL n u]
   rw[aD];exact JL.1.comp_neg
  rw[←ś x8 (Ä fun u=>by positivity)];refine eP ?_;have z2:∫u:ℝ,‖conv n u‖^2=∫u:ℝ,‖𝓕 (ψ n) u‖^2:=by
   have aD:(fun u:ℝ=>‖conv n u‖^2)=fun u=>‖𝓕 (ψ n) (-u)‖^2:=by funext u;rw[rL n u]
   rw[aD,integral_neg_eq_self (fun u:ℝ=>‖𝓕 (ψ n) u‖^2)]
  rw[z2];refine JL.2.trans (yy Jr la fun w=>?_);simp only[ψ,R,ê,Ô,Ê (by positivity:0≤(1+(w/((n:ℝ)+1))^2)⁻¹)];have h1:(1+(w/((n:ℝ)+1))^2)⁻¹≤1:=dl (by linarith[ÿ (w/((n:ℝ)+1))]);calc((1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖)^2≤(1*‖𝓕 φ w‖)^2:=by gcongr
  _=‖𝓕 φ w‖^2:=by ring
 have h1:=vt lP KM;rw[←ś ts (Ä fun u=>by positivity),f7 (bP fun u=>by positivity),f7 (bP fun w=>by positivity)]at h1;exact h1
lemma ku(N m:ℕ)(hm:1≤ m)(T:ℝ)(hT:1≤T):∑n∈Ã 1 N,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤2+4*(m:ℝ)/T:=by
 have cW:(0:ℝ)<(m:ℝ):=by positivity
 set S_lo:=(Ã 1 N).filter (fun n=>2*n< m);set S_mid:=(Ã 1 N).filter (fun n=>m≤2*n∧n≤2*m);set S_hi:=(Ã 1 N).filter (fun n=>2*m<n);have bh:∑n∈Ã 1 N,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))=(∑n∈S_lo,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))+(∑n∈S_mid,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))+(∑n∈S_hi,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by
  have CR:jE S_lo S_mid:=fR.2 fun _ _ h1 h2=>by omega
  have Hp:jE (S_lo∪S_mid) S_hi:=Finset.disjoint_union_left.2 ⟨fR.2 fun _ _ h1 h2=>by omega,fR.2 fun _ _ h1 h2=>by omega⟩;rw[←ed CR,←ed Hp];congr 1;ext n;simp only[S_lo,S_mid,S_hi,gJ,Æ];constructor
  ·intro h;by_cases h1:2*n< m;·exact Or.inl (Or.inl ⟨h,h1⟩)
   ·by_cases h2:n≤2*m;·exact Or.inl (Or.inr ⟨h,by omega,h2⟩)
    ·exact Or.inr ⟨h,by omega⟩
  ·rintro((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩)<;>exact h
 rw[bh];have Oq:∑n∈S_mid,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤2*(1+(m:ℝ)/T):=by
  calc
  ∑n∈S_mid,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤∑n∈S_mid,Â (-((T/(m:ℝ))*|(n:ℝ)-(m:ℝ)|)):=by
   refine Ò fun n hn=>þ.2 ?_;simp only[S_mid,Æ,Ç]at hn;have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have Lk:|(n:ℝ)-(m:ℝ)|/(2*(m:ℝ))≤|À (n:ℝ)-À (m:ℝ)|:=by
    rcases Dl (m:ℝ) (n:ℝ)with yG|Kp
    ·rw[Œ (an.2 yG),Œ (an.2 (ß cW yG))];have h1:=Ī (vc cW Ć);rw[Ů cW.ne' Ć.ne']at h1;have h2:1-(m:ℝ)/(n:ℝ)=((n:ℝ)-(m:ℝ))/(n:ℝ):=by field_simp[Ć.ne']
     have p6:(n:ℝ)≤2*(m:ℝ):=by exact_mod_cast hn.2.2
     calc((n:ℝ)-(m:ℝ))/(2*(m:ℝ))≤((n:ℝ)-(m:ℝ))/(n:ℝ):=by gcongr
     _≤À (n:ℝ)-À (m:ℝ):=by linarith
    ·rw[Ϙ (n:ℝ),Œ (an.2 Kp),Ϙ (À (n:ℝ)),Œ (an.2 (ß Ć Kp))];have h1:=Ī (vc Ć cW);rw[Ů Ć.ne' cW.ne']at h1;have h2:1-(n:ℝ)/(m:ℝ)=((m:ℝ)-(n:ℝ))/(m:ℝ):=by field_simp[cW.ne']
     calc((m:ℝ)-(n:ℝ))/(2*(m:ℝ))≤((m:ℝ)-(n:ℝ))/(m:ℝ):=by gcongr;linarith
     _≤À (m:ℝ)-À (n:ℝ):=by linarith
   have bv:=Å Lk (by linarith:0≤2*T);have cV:2*T*(|(n:ℝ)-(m:ℝ)|/(2*(m:ℝ)))=(T/(m:ℝ))*|(n:ℝ)-(m:ℝ)|:=by field_simp[cW.ne']
   linarith
  _≤2*(1+1/(T/(m:ℝ))):=iq S_mid m (T/(m:ℝ)) (by positivity)
  _=2*(1+(m:ℝ)/T):=by field_simp[cW.ne',(by linarith:T≠0)]
 have Bz:∑n∈S_lo,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤(m:ℝ)/T:=by
  have TW:2*T≤Â (2*T*À 2):=by
   have z_:(1/2:ℝ)≤À 2:=by have:=Ī (by norm_num:(0:ℝ)<1/2);rw[Ů (by norm_num) (by norm_num),f5]at this;linarith
   have h1:1+2*T*À 2≤Â (2*T*À 2):=by linarith[Ú (2*T*À 2)]
   have h2:1+T/2≤Â (T*À 2):=by have:=Ú (T*À 2);nlinarith
   have iW:Â (2*T*À 2)=(Â (T*À 2))^2:=by rw[sq,←ě];congr 1;ring
   have N0:(1+T/2)^2≤(Â (T*À 2))^2:=ē (by linarith) h2 2;rw[iW];nlinarith[ÿ (T-2)]
  calc
  ∑n∈S_lo,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤∑_n∈S_lo,(1/(2*T)):=by
   refine Ò fun n hn=>?_;simp only[S_lo,Æ,Ç]at hn;have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have Pu:2*(n:ℝ)≤(m:ℝ):=by exact_mod_cast hn.2.le
   have Cz:À 2≤|À (n:ℝ)-À (m:ℝ)|:=by
    have Cr:(n:ℝ)≤(m:ℝ):=by linarith
    rw[Ϙ,Œ (an.2 (ß Ć Cr)),←Ů cW.ne' Ć.ne'];exact ß (by norm_num) (by rw[ń Ć];linarith)
   calc Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤Â (-(2*T*À 2)):=þ.2 (by nlinarith)
   _=1/Â (2*T*À 2):=by rw[ϵ,aS]
   _≤1/(2*T):=đ (by positivity) TW
  _=(S_lo.card:ℝ)*(1/(2*T)):=by rw[ļ,ϖ]
  _≤(m:ℝ)*(1/(2*T)):=by
   have ϰ:S_lo⊆Ã 1 m:=fun n hn=>by simp only[S_lo,Æ,Ç]at hn⊢;omega
   have mx:(S_lo.card:ℝ)≤(m:ℝ):=by simpa using(ϟ.2 (Ū ϰ):(S_lo.card:ℝ)≤((Ã 1 m).card:ℝ))
   gcongr
  _≤(m:ℝ)/T:=by rw[jA];gcongr;linarith
 have BB:∑n∈S_hi,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤(m:ℝ)/T:=by
  have LY:T≤Â (2*(T-1)*À 2):=by
   have z_:(1/2:ℝ)≤À 2:=by have:=Ī (by norm_num:(0:ℝ)<1/2);rw[Ů (by norm_num) (by norm_num),f5]at this;linarith
   have h1:1+2*(T-1)*À 2≤Â (2*(T-1)*À 2):=by linarith[Ú (2*(T-1)*À 2)]
   nlinarith
  calc
  ∑n∈S_hi,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤∑n∈S_hi,(1/T)*((m:ℝ)^2*(1/((n-1:ℕ):ℝ)-1/(n:ℝ))):=by
   refine Ò fun n hn=>?_;simp only[S_hi,Æ,Ç]at hn;have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have s1:2≤n:=by omega
   have eH:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
   have tJ:|À (n:ℝ)-À (m:ℝ)|=À ((n:ℝ)/(m:ℝ)):=by rw[Œ (an.2 (ß cW (by exact_mod_cast(by omega:m≤n)))),←Ů Ć.ne' cW.ne']
   rw[tJ];have v3:-(2*T*À ((n:ℝ)/(m:ℝ)))=-(2*(T-1)*À ((n:ℝ)/(m:ℝ)))+-(2*À ((n:ℝ)/(m:ℝ))):=by ring
   rw[v3,ě];have As:Â (-(2*(T-1)*À ((n:ℝ)/(m:ℝ))))≤1/T:=by
    have Cz:À 2≤À ((n:ℝ)/(m:ℝ)):=ß (by norm_num) (by rw[ń cW];exact_mod_cast(by omega:2*m≤n));calc Â (-(2*(T-1)*À ((n:ℝ)/(m:ℝ))))≤Â (-(2*(T-1)*À 2)):=þ.2 (by nlinarith)
    _=1/Â (2*(T-1)*À 2):=by rw[ϵ,aS]
    _≤1/T:=đ (by linarith) LY
   have uS:Â (-(2*À ((n:ℝ)/(m:ℝ))))≤(m:ℝ)^2*(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
    have OU:Â (-(2*À ((n:ℝ)/(m:ℝ))))=(m:ℝ)^2/(n:ℝ)^2:=by rw[ϵ,show 2*À ((n:ℝ)/(m:ℝ))=À (((n:ℝ)/(m:ℝ))^2)by rw[Ĵ];ring,Ϸ (by positivity),fl,Ub]
    rw[OU];have jG:1/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ)):=by
     have dt:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[eO (by omega:1≤n),ϔ]
     field_simp[Ć.ne',eH.ne'];linarith[dt]
    rw[jG,jA];refine ą (ÿ _) (kI eH Ć) ?_;have dt:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[eO (by omega:1≤n),ϔ]
    rw[dt];nlinarith
   exact ĸ As uS (Ý _).le (by positivity)
  _=((m:ℝ)^2/T)*∑n∈S_hi,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by rw[à];refine É rfl fun n _=>by ring
  _≤((m:ℝ)^2/T)*(1/(2*(m:ℝ))):=by
   gcongr;have ϰ:S_hi⊆Ã (2*m+1) (max N (2*m+1)):=fun n hn=>by simp only[S_hi,Æ,Ç]at hn⊢;omega
   have rD:∀n∈Ã (2*m+1) (max N (2*m+1)),0≤1/((n-1:ℕ):ℝ)-1/(n:ℝ):=fun n hn=>by
    simp only[Ç]at hn;have h1:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
    have h2:((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast(Nat.sub_le n 1)
    linarith[đ h1 h2]
   refine(Õ ϰ (fun n hn _=>rD n hn)).trans ?_;have vZ:∀k:ℕ,2*m≤k→∑n∈Ã (2*m+1) k,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))=1/((2*m:ℕ):ℝ)-1/(k:ℝ):=by
    intro k hk;induction k with
    |zero=>omega
    |succ j ih=>
     by_cases hj:j<2*m
     ·have:j+1=2*m:=by omega
      have wj:Ã (2*m+1) (j+1)=∅:=by ext r;simp only[Ç,nv,Md];omega
      rw[wj,gI,this];ring
     ·have hI:Ã (2*m+1) (j+1)=insert (j+1) (Ã (2*m+1) j):=by ext r;simp only[Ç,ė];omega
      rw[hI,Ğ (by simp only[Ç];omega),ih (by omega)];simp only[dp];ring
   rw[vZ (max N (2*m+1)) (by omega)];have LX:((2*m:ℕ):ℝ)=2*(m:ℝ):=by push_cast;rfl
   have MU:0≤1/((max N (2*m+1):ℕ):ℝ):=by positivity
   rw[LX];linarith
  _=(m:ℝ)/(2*T):=by field_simp[cW.ne',(by linarith:T≠0)]
  _≤(m:ℝ)/T:=by
   have:0≤(m:ℝ)/T:=by positivity
   linarith[show(m:ℝ)/(2*T)=((m:ℝ)/T)/2 by ring]
 have Cc:2*(1+(m:ℝ)/T)+(m:ℝ)/T+(m:ℝ)/T=2+4*(m:ℝ)/T:=by ring
 linarith[Oq,Bz,BB,Cc]
lemma ri(ju T:ℝ)(hT:1≤T)(N:ℕ)(a:ℕ→ℂ):∫y in Ó (ju-T) (ju+T),‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2≤80*∑n∈Ã 1 N,(T+(n:ℝ))*‖a n‖^2:=by
 have aZ:0<T:=by linarith
 let a':ℕ→ℂ:=fun n=>a n*È (↑(-(ju*À (n:ℝ)))*Á);have AM:∀n,‖a' n‖=‖a n‖:=fun n=>by simp only[a',ê,ò,ϳ]
 have ru:∫y in Ó (ju-T) (ju+T),‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2=∫t in Ó (-T) T,‖∑n∈Ã 1 N,a' n*È (↑(-(t*À (n:ℝ)))*Á)‖^2:=by
  have z4:=measurePreserving_add_left (Þ:vo ℝ) ju;have xR:(fun t:ℝ=>ju+t)⁻¹' Ó (ju-T) (ju+T)=Ó (-T) T:=by ext t;simp only[Set.mem_preimage,Ŏ];constructor<;>intro⟨h1,h2⟩<;>constructor<;>linarith
  rw[←xR,←z4.setIntegral_preimage_emb (measurableEmbedding_addLeft ju),xR];refine ð ã fun t _=>?_;congr 2;refine É rfl fun n _=>?_;simp only[a',ŏ,←ŕ];congr 2;push_cast;ring
 rw[ru];set P:ℝ→ℂ:=fun t=>∑n∈Ã 1 N,a' n*È (↑(-(t*À (n:ℝ)))*Á);have xg:Ĥ P:=o_ (Ã 1 N) fun n _=>Ő.mul (by fun_prop);have LG:∃M:ℝ,∀t:ℝ,‖P t‖^2≤M:=by
  refine⟨(∑n∈Ã 1 N,‖a' n‖)^2,fun t=>?_⟩;have h1:‖P t‖≤∑n∈Ã 1 N,‖a' n‖:=by refine(ŧ _ _).trans (Ò fun n _=>?_);rw[ê,ò,ϳ]
  exact ι (by linarith[ì (P t),ĝ (s:=Ã 1 N) (fun n _=>ì (a' n))]) h1
 have aU:ö (fun t:ℝ=>(1+(t/(2*T))^2)⁻¹):=by have h:=Ľ.comp_mul_left' (dy (by positivity:2*T≠0));exact h.congr (Ä fun t=>by simp[ch])
 have xi:ö (fun t:ℝ=>(1+(t/(2*T))^2)⁻¹*‖P t‖^2):=by
  rcases LG with⟨M,hM⟩;refine(aU.mul_const M).mono' ?_ (Ä fun t=>?_);·exact((ay (by fun_prop) (fun t=>by positivity)).mul (xg.norm.pow 2)).aestronglyMeasurable
  ·rw[Ê (by positivity)];exact Å (hM t) (by positivity)
 have Ot:∫t in Ó (-T) T,‖P t‖^2≤(5/4:ℝ)*∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:=by
  rw[←Ù];calc
  ∫t in Ó (-T) T,‖P t‖^2≤∫t in Ó (-T) T,(5/4:ℝ)*((1+(t/(2*T))^2)⁻¹*‖P t‖^2):=by
   refine ú (xg.norm.pow 2).integrableOn_Icc (xi.const_mul _).integrableOn ã fun t ht=>?_;have Sj:(t/(2*T))^2≤1/4:=by
    have tS:|t|≤T:=ij.2 ht;have h1:|t/(2*T)|≤1/2:=by rw[abs_div,ϙ (by positivity:0<2*T),Ņ (by positivity)];linarith
    calc(t/(2*T))^2=|t/(2*T)|^2:=(Ii _).symm
    _≤(1/2)^2:=ι (by linarith[ln (t/(2*T))]) h1
    _=1/4:=by norm_num
   have k5:(4/5:ℝ)≤(1+(t/(2*T))^2)⁻¹:=by rw[inv_eq_one_div,ń (by positivity)];linarith
   nlinarith[ÿ ‖P t‖]
  _≤∫t:ℝ,(5/4:ℝ)*((1+(t/(2*T))^2)⁻¹*‖P t‖^2):=dq (xi.const_mul _) (Ä fun t=>by positivity)
 have tN:((∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ)=∑m∈Ã 1 N,∑n∈Ã 1 N,a' m*Ą ℂ (a' n)*(((2*T:ℝ):ℂ)*Ì*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by
  have Lu:((∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ)=∫t:ℝ,(((1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ):=(integral_ofReal (𝕜:=ℂ)).symm;rw[Lu];have cV:(fun t:ℝ=>(((1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ))=fun t=>∑m∈Ã 1 N,∑n∈Ã 1 N,(a' m*Ą ℂ (a' n))*(È (↑(t*(À (n:ℝ)-À (m:ℝ)))*Á)*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹):=by
   funext t;have iW:((‖P t‖^2:ℝ):ℂ)=P t*Ą ℂ (P t):=by rw[kL,ĺ]
   rw[Ϭ,iW];simp only[P,T_];rw[ř,à];refine É rfl fun m _=>?_;rw[à,à];refine É rfl fun n _=>?_;rw[nZ,←kM];have uW:Ą ℂ (↑(-(t*À (n:ℝ)))*Á)=↑(t*À (n:ℝ))*Á:=by simp only[nZ,cq,sh,jf,qc,Bb,map_neg,neg_neg]
   rw[uW];have jW:È (↑(-(t*À (m:ℝ)))*Á)*È (↑(t*À (n:ℝ))*Á)=È (↑(t*(À (n:ℝ)-À (m:ℝ)))*Á):=by rw[←ŕ];congr 1;push_cast;ring
   rw[jg];calc((1+(t/(2*T))^2:ℝ):ℂ)⁻¹*(a' m*È (↑(-(t*À (m:ℝ)))*Á)*(Ą ℂ (a' n)*È (↑(t*À (n:ℝ))*Á)))=(a' m*Ą ℂ (a' n))*((È (↑(-(t*À (m:ℝ)))*Á)*È (↑(t*À (n:ℝ))*Á))*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹):=by ring
   _=(a' m*Ą ℂ (a' n))*(È (↑(t*(À (n:ℝ)-À (m:ℝ)))*Á)*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹):=by rw[jW]
  rw[cV];have s2:∀m∈Ã 1 N,∀n∈Ã 1 N,ö (fun t:ℝ=>(a' m*Ą ℂ (a' n))*(È (↑(t*(À (n:ℝ)-À (m:ℝ)))*Á)*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _;refine(aU.const_mul ‖a' m*Ą ℂ (a' n)‖).mono' ?_ (Ä fun t=>?_);·exact(fc Ő (fc (by fun_prop) (ay (Š.comp (by fun_prop)) (fun t=>t'.2 (by positivity:(0:ℝ)<1+(t/(2*T))^2).ne')))).aestronglyMeasurable
   ·have h1:‖È (↑(t*(À (n:ℝ)-À (m:ℝ)))*Á)*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹‖=(1+(t/(2*T))^2)⁻¹:=by rw[ê,ò,ŀ,jz,Ô,Ê (by positivity)]
    rw[ê,h1]
  rw[fK _ (fun m hm=>BH _ (fun n hn=>s2 m hm n hn))];refine É rfl fun m hm=>?_;rw[fK _ (fun n hn=>s2 m hm n hn)];refine É rfl fun n _=>?_;rw[Ù,Ŭ (2*T) (À (n:ℝ)-À (m:ℝ)) (by positivity)]
 have wa:∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2≤2*T*Ì*∑m∈Ã 1 N,‖a' m‖^2*(2+4*(m:ℝ)/T):=by
  have rD:0≤∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:=bP fun t=>by positivity
  calc∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2=‖((∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ)‖:=by rw[Ô,Ê rD]
  _≤∑m∈Ã 1 N,∑n∈Ã 1 N,‖a' m‖*‖a' n‖*(2*T*Ì*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by rw[tN];refine(ŧ _ _).trans (Ò fun m _=>(ŧ _ _).trans (Ò fun n _=>?_));simp only[ê,cf,Ô,Ê (by positivity:0≤2*T),Ê fJ.le,Ê (Ý _).le];exact ϫ
  _≤∑m∈Ã 1 N,∑n∈Ã 1 N,((‖a' m‖^2+‖a' n‖^2)/2)*(2*T*Ì*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by
   refine Ò fun m _=>Ò fun n _=>?_;have s5:‖a' m‖*‖a' n‖≤(‖a' m‖^2+‖a' n‖^2)/2:=by nlinarith[ÿ (‖a' m‖-‖a' n‖)]
   exact Ï s5 (by positivity)
  _=2*T*Ì*∑m∈Ã 1 N,‖a' m‖^2*∑n∈Ã 1 N,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)):=by
   have h1:∑m∈Ã 1 N,∑n∈Ã 1 N,((‖a' m‖^2+‖a' n‖^2)/2)*(2*T*Ì*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))=(∑m∈Ã 1 N,∑n∈Ã 1 N,(‖a' m‖^2/2)*(2*T*Ì*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))))+(∑m∈Ã 1 N,∑n∈Ã 1 N,(‖a' n‖^2/2)*(2*T*Ì*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))):=by rw[←Ŕ];refine É rfl fun m _=>?_;rw[←Ŕ];refine É rfl fun n _=>by ring
   rw[h1];have Ge:∑m∈Ã 1 N,∑n∈Ã 1 N,(‖a' n‖^2/2)*(2*T*Ì*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))=∑m∈Ã 1 N,∑n∈Ã 1 N,(‖a' m‖^2/2)*(2*T*Ì*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by rw[İ];refine É rfl fun m _=>É rfl fun n _=>by rw[Ϙ (À (m:ℝ))]
   rw[Ge,←T2,à,à];refine É rfl fun m _=>?_;rw[à,à,à];refine É rfl fun n _=>by ring
  _≤2*T*Ì*∑m∈Ã 1 N,‖a' m‖^2*(2+4*(m:ℝ)/T):=by gcongr with m hm;exact ku N m (Ç.mp hm).1 T hT
 have GC:Ì≤4:=sj.le;calc∫t in Ó (-T) T,‖P t‖^2≤(5/4:ℝ)*(2*T*Ì*∑m∈Ã 1 N,‖a' m‖^2*(2+4*(m:ℝ)/T)):=Ot.trans (Å wa (by norm_num))
 _=(5/2*Ì)*∑m∈Ã 1 N,(2*T+4*(m:ℝ))*‖a m‖^2:=by rw[à,à,à];refine É rfl fun m _=>?_;rw[AM m];field_simp[aZ.ne'];ring
 _≤80*∑m∈Ã 1 N,(T+(m:ℝ))*‖a m‖^2:=by
  rw[à,à];refine Ò fun m _=>?_;have h1:(5/2*Ì)*(2*T+4*(m:ℝ))≤80*(T+(m:ℝ)):=by have:0≤(m:ℝ):=Č m;nlinarith[fJ,GC]
  rw[←ŏ,←ŏ];exact Ï h1 (ÿ ‖a m‖)
lemma eI(σ C:ℝ)(IB:1<σ)(hC:0≤C)(a:ℕ→ℂ)(rN:a 0=0)(D_:∀n:ℕ,1≤n→‖a n‖≤C*(1+À (n:ℝ))):ö (fun y:ℝ=>‖(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(σ+Á*y)))/(σ+Á*y)‖^2)∧∫u in Ioi (0:ℝ),‖∑n∈Ã 1 ⌊Â u⌋₊,a n‖^2*Â (-2*σ*u)=(1/(2*Ì))*∫y:ℝ,‖(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(σ+Á*y)))/(σ+Á*y)‖^2:=by
 have tt:0<σ:=by linarith
 have oR:0<σ-1:=by linarith
 let φ:ℝ→ℂ:=fun u=>if 0≤u then(∑n∈Ã 1 ⌊Â u⌋₊,a n)*È (-(σ:ℂ)*u)else 0;have uw:∀u:ℝ,0≤u→‖φ u‖≤C*(1+u)*Â (-(σ-1)*u):=by
  intro u hu;simp only[φ,ŉ hu,ê];have x3:‖È (-(σ:ℂ)*u)‖=Â (-σ*u):=by rw[kK];simp[ak]
  rw[x3];have MN:‖∑n∈Ã 1 ⌊Â u⌋₊,a n‖≤C*(1+u)*Â u:=by
   calc‖∑n∈Ã 1 ⌊Â u⌋₊,a n‖≤∑n∈Ã 1 ⌊Â u⌋₊,‖a n‖:=ŧ _ _
   _≤∑_n∈Ã 1 ⌊Â u⌋₊,(C*(1+u)):=by
    refine Ò fun n hn=>?_;have es:1≤n:=(Ç.mp hn).1;have p6:(n:ℝ)≤Â u:=(ϟ.2 (Ç.mp hn).2).trans (Ċ (Ý u).le);have k3:À (n:ℝ)≤u:=by have:=ß (by positivity) p6;rwa[ā]at this
    exact(D_ n es).trans (Å (by linarith) hC)
   _=(⌊Â u⌋₊:ℝ)*(C*(1+u)):=by rw[ļ,ϖ];simp
   _≤Â u*(C*(1+u)):=by gcongr;exact Ċ (Ý u).le
   _=C*(1+u)*Â u:=by ring
  calc‖∑n∈Ã 1 ⌊Â u⌋₊,a n‖*Â (-σ*u)≤(C*(1+u)*Â u)*Â (-σ*u):=by gcongr
  _=C*(1+u)*Â (-(σ-1)*u):=by rw[ŏ,←ě];congr 2;ring
 have pv:∀(δ u:ℝ),0<δ→0≤u→(1+u)*Â (-δ*u)≤(1+2/δ)*Â (-(δ/2)*u):=by
  intro δ u DH hu;have h1:(δ/2)*u≤Â ((δ/2)*u):=by linarith[Ú ((δ/2)*u)]
  have h2:u*Â (-(δ/2)*u)≤2/δ:=by
   rw[show-(δ/2)*u=-((δ/2)*u)by ring,ϵ,←aw,Ņ (Ý _)];calc u=(2/δ)*((δ/2)*u):=by field_simp[DH.ne']
   _≤(2/δ)*Â ((δ/2)*u):=Å h1 (by positivity)
  have h3:(1+u)*Â (-(δ/2)*u)≤1+2/δ:=by have QP:Â (-(δ/2)*u)≤1:=eT.2 (by nlinarith);rw[I9,ŀ];linarith
  have bh:Â (-δ*u)=Â (-(δ/2)*u)*Â (-(δ/2)*u):=by rw[←ě];congr 1;ring
  rw[bh,←ŏ];exact Ï h3 (Ý _).le
 have ux:ao φ:=by have h1:ao (fun u:ℝ=>∑n∈Ã 1 ⌊Â u⌋₊,a n):=((bE (fun N:ℕ=>∑n∈Ã 1 N,a n)).comp cl).comp oe;exact xs bF (h1.mul (by fun_prop)) ü
 have m_:ö φ:=by
  have Lg:ö (fun u:ℝ=>į (Ici 0) (fun u=>C*(1+2/(σ-1))*Â (-((σ-1)/2)*u)) u):=by rw[yz bF];exact((br (a:=-((σ-1)/2)) (by linarith) 0).congr_set_ae Ry.symm).const_mul _
  refine Lg.mono' ux.aestronglyMeasurable (Ä fun u=>?_);by_cases hu:0≤u
  ·simp only[iz (eo.2 hu)];calc‖φ u‖≤C*(1+u)*Â (-(σ-1)*u):=uw u hu
   _=C*((1+u)*Â (-(σ-1)*u)):=by ring
   _≤C*((1+2/(σ-1))*Â (-((σ-1)/2)*u)):=Å (pv (σ-1) u oR hu) hC
   _=C*(1+2/(σ-1))*Â (-((σ-1)/2)*u):=by ring
  ·simp[φ,hu,fM (show u∉Ici (0:ℝ)from hu)]
 have tr:∃M:ℝ,∀u:ℝ,‖φ u‖≤M:=by
  refine⟨C*(1+2/(σ-1)),fun u=>?_⟩;by_cases hu:0≤u
  ·calc‖φ u‖≤C*(1+u)*Â (-(σ-1)*u):=uw u hu
   _=C*((1+u)*Â (-(σ-1)*u)):=by ring
   _≤C*((1+2/(σ-1))*Â (-((σ-1)/2)*u)):=Å (pv (σ-1) u oR hu) hC
   _≤C*((1+2/(σ-1))*1):=by gcongr;exact eT.2 (by nlinarith)
   _=C*(1+2/(σ-1)):=by ring
  ·simp only[φ,κ hu,L_];positivity
 have ts:ö (fun u:ℝ=>‖φ u‖^2):=by rcases tr with⟨M,hM⟩;refine(m_.norm.const_mul M).mono' (ux.norm.pow_const 2).aestronglyMeasurable (Ä fun u=>?_);rw[Ê (ÿ _),sq];exact Ï (hM u) (ì _)
 have rk:∀ᵐu:ℝ,sP φ u:=by
  have jX:(Rw (fun n:ℕ=>À (n:ℝ))∪{0}).Countable:=(Set.countable_range _).union (Set.countable_singleton 0);have GT:Þ (Rw (fun n:ℕ=>À (n:ℝ))∪{0})=0:=jX.measure_zero Þ;rw[ae_iff];refine measure_mono_null (fun u hu=>?_) GT;by_contra v';simp only[dz,Set.mem_range,Set.mem_singleton_iff,wy,not_exists]at v';apply hu;by_cases MI:u<0
  ·have Ld:φ=ᶠ[pS u]fun _=>0:=by filter_upwards[Iio_mem_nhds MI]with v hv;simp[φ,r2.2 (iy.1 hv)]
   exact ll.congr Ld.symm
  ·have mm:0<u:=pU (A'.1 MI) (Ne.symm v'.2);set k:=⌊Â u⌋₊with OG;have KR:(k:ℝ)<Â u:=by refine pU (Ċ (Ý u).le) ?_;intro aD;apply v'.1 k;rw[aD,ā]
   have G4:Â u<(k:ℝ)+1:=bj _;have Ld:φ=ᶠ[pS u]fun v=>(∑n∈Ã 1 k,a n)*È (-(σ:ℂ)*v):=by
    have Kl:bO (À (k:ℝ)) (À ((k:ℝ)+1))∩eK 0∈pS u:=by
     refine Filter.inter_mem (Ioo_mem_nhds ?_ ?_) (Ioi_mem_nhds mm)
     ·by_cases OJ:k=0;·rw[OJ];simp[mm]
      ·exact(vg (by positivity)).2 KR
     ·exact(lU (by positivity)).2 G4
    filter_upwards[Kl]with v⟨⟨Qq,Qp⟩,MH⟩;have K5:⌊Â v⌋₊=k:=by
     rw[Nat.floor_eq_iff (Ý v).le];constructor
     ·by_cases OJ:k=0;·rw[OJ];simp[(Ý v).le]
      ·exact((vg (by positivity)).1 Qq).le
     ·exact(lU (by positivity)).1 Qp
    simp only[φ,ŉ (aB.1 MH).le,K5]
   exact(ll.mul (by fun_prop)).congr Ld.symm
 have C8:∀w:ℝ,𝓕 φ w=(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(σ+Á*(2*Ì*w))))/(σ+Á*(2*Ì*w)):=by
  intro w;rw[Ē];set s:ℂ:=σ+Á*(2*Ì*w)with tD;have wY:0<s.re:=by simp[tD,tt]
  have JX:s≠0:=fun h=>by have:=pW se h;simp[tD]at this;linarith
  let term:ℕ→ℝ→ℂ:=fun n u=>if 1≤n∧À (n:ℝ)≤u then a n*È (-s*u)else 0;have p5:∀u:ℝ,È (↑(-2*Ì*u*w)*Á)•φ u=∑' n:ℕ,term n u:=by
   intro u;by_cases hu:0≤u
   ·simp only[φ,ŉ hu,ğ];have OS:∑' n:ℕ,term n u=∑n∈Ã 1 ⌊Â u⌋₊,a n*È (-s*u):=by
     rw[U9 (s:=Ã 1 ⌊Â u⌋₊)]
     ·refine É rfl fun n hn=>?_;have es:1≤n:=(Ç.mp hn).1;have gZ:À (n:ℝ)≤u:=by have h1:(n:ℝ)≤Â u:=(ϟ.2 (Ç.mp hn).2).trans (Ċ (Ý u).le);have:=ß (by positivity) h1;rwa[ā]at this
      simp[term,es,gZ]
     ·intro n hn;simp only[Ç,not_and_or,r2]at hn;rcases hn with w3|KW;·simp[term,show¬1≤n by omega]
      ·have KV:Â u<(n:ℝ):=by
        have h1:(⌊Â u⌋₊:ℝ)+1≤(n:ℝ):=by exact_mod_cast KW
        linarith[bj (Â u)]
       have Cy:u<À (n:ℝ):=by have:=mJ (Ý u) KV;rwa[ā]at this
       simp[term,r2.2 Cy]
    rw[OS,ř,à];refine É rfl fun n _=>?_;have jW:È (↑(-2*Ì*u*w)*Á)*È (-(σ:ℂ)*u)=È (-s*u):=by rw[←ŕ];congr 1;simp only[tD];push_cast;ring
    calc È (↑(-2*Ì*u*w)*Á)*(a n*È (-(σ:ℂ)*u))=a n*(È (↑(-2*Ì*u*w)*Á)*È (-(σ:ℂ)*u)):=by ring
    _=a n*È (-s*u):=by rw[jW]
   ·simp only[φ,κ hu,yJ];have oS:(fun n:ℕ=>term n u)=fun _=>0:=funext fun n=>by
     by_cases es:1≤n;·have bU:0≤À (n:ℝ):=ä (by exact_mod_cast es);simp[term,show¬À (n:ℝ)≤u by linarith]
     ·simp[term,es]
    rw[oS,tsum_zero]
  simp_rw[p5];have mU:∀n:ℕ,∫u:ℝ,term n u=a n*((n:ℝ):ℂ)^(-s)/s:=by
   intro n;by_cases es:1≤n
   ·have Ć:(0:ℝ)<(n:ℝ):=by positivity
    have aD:term n=į (Ici (À (n:ℝ))) (fun u=>a n*È (-s*u)):=by funext u;simp only[term,į,eo,es,h8]
    rw[aD,ci bF,j5,Ù,jZ (a:=-s) (by simp[wY]) (À (n:ℝ))];have AB:((n:ℝ):ℂ)^(-s)=È (-s*À (n:ℝ)):=by rw[ý (by exact_mod_cast Ć.ne'),←Ļ Ć.le,ak]
    rw[AB];field_simp[JX]
   ·have w3:n=0:=by omega
    subst w3;simp[term,rN]
  have xL:ë (fun n:ℕ=>‖a n‖*(n:ℝ)^(-σ)/σ):=by
   have Ca:ë (fun n:ℕ=>(n:ℝ)^(-(1+(σ-1)/2))):=jL.2 (show 1<1+(σ-1)/2 by linarith)|>fun h=>by simpa[Ĳ (Č _)]using h
   refine(Ca.mul_left (C*(1+2/(σ-1))/σ)).of_nonneg_of_le (fun _=>by positivity) fun n=>?_;by_cases es:1≤n
   ·have Ć:(0:ℝ)<(n:ℝ):=by positivity
    have bU:0≤À (n:ℝ):=ä (by exact_mod_cast es);have h1:=pv (σ-1) (À (n:ℝ)) oR bU;have Gt:(n:ℝ)^(-(σ-1))=Â (-(σ-1)*À (n:ℝ)):=by rw[Ė Ć];congr 1;ring
    have Gs:(n:ℝ)^(-((σ-1)/2))=Â (-((σ-1)/2)*À (n:ℝ)):=by rw[Ė Ć];congr 1;ring
    have Kv:(n:ℝ)^(-σ)=(n:ℝ)^(-1:ℝ)*(n:ℝ)^(-(σ-1)):=by rw[←Ω Ć];congr 1;ring
    have Ku:(n:ℝ)^(-(1+(σ-1)/2))=(n:ℝ)^(-1:ℝ)*(n:ℝ)^(-((σ-1)/2)):=by rw[←Ω Ć];congr 1;ring
    rw[Kv,Ku,Gt,Gs];have h2:=Ï (D_ n es) (by positivity:0≤(n:ℝ)^(-1:ℝ)*Â (-(σ-1)*À (n:ℝ)));have h3:C*(1+À (n:ℝ))*((n:ℝ)^(-1:ℝ)*Â (-(σ-1)*À (n:ℝ)))≤C*(1+2/(σ-1))*((n:ℝ)^(-1:ℝ)*Â (-((σ-1)/2)*À (n:ℝ))):=by have:=Å h1 (by positivity:0≤C*(n:ℝ)^(-1:ℝ));linarith
    exact ñ (h2.trans h3) tt.le|>fun h=>by linarith[show C*(1+2/(σ-1))/σ*((n:ℝ)^(-1:ℝ)*Â (-((σ-1)/2)*À (n:ℝ)))=C*(1+2/(σ-1))*((n:ℝ)^(-1:ℝ)*Â (-((σ-1)/2)*À (n:ℝ)))/σ by ring]
   ·have w3:n=0:=by omega
    subst w3;simp[rN];positivity
  rw[yx];·simp_rw[mU,tsum_div_const]
  ·intro n;by_cases es:1≤n
   ·have aD:term n=į (Ici (À (n:ℝ))) (fun u=>a n*È (-s*u)):=by funext u;simp only[term,į,eo,es,h8]
    rw[aD];exact((by fun_prop:Ĥ fun u:ℝ=>a n*È (-s*u)).aestronglyMeasurable).indicator bF
   ·have w3:n=0:=by omega
    subst w3;simp[term];exact e8
  ·have gZ:∀n:ℕ,∫⁻u:ℝ,‖term n u‖ₑ≤ō (‖a n‖*(n:ℝ)^(-σ)/σ):=by
    intro n;by_cases es:1≤n
    ·have Ć:(0:ℝ)<(n:ℝ):=by positivity
     have aD:∀u:ℝ,‖term n u‖=į (Ici (À (n:ℝ))) (fun u=>‖a n‖*Â (-σ*u)) u:=fun u=>by
      by_cases CD:À (n:ℝ)≤u;·simp only[term,es,CD,and_self,if_true,iz (eo.2 CD),ê,kK];congr 2;simp[tD]
      ·simp[term,es,CD,fM (show u∉Ici (À (n:ℝ))from CD)]
     simp_rw[←Df,aD];have wb:ö (į (Ici (À (n:ℝ))) (fun u=>‖a n‖*Â (-σ*u))):=by rw[yz bF];exact((br (a:=-σ) (by linarith) (À (n:ℝ))).congr_set_ae Ry.symm).const_mul _
     rw[←ś wb (Ä fun u=>by by_cases h:u∈Ici (À (n:ℝ))<;>simp[į,h];positivity),ci bF,j5,Ù,e7 (a:=-σ) (by linarith) (À (n:ℝ))];have N3:Â (-σ*À (n:ℝ))=(n:ℝ)^(-σ):=by rw[Ė Ć];congr 1;ring
     rw[N3];refine eP (cJ ?_);field_simp[tt.ne']
    ·have w3:n=0:=by omega
     subst w3;simp[term,rN]
   refine ne_of_lt ((mM gZ).trans_lt ?_);rw[←g3 (fun _=>by positivity) xL];exact f8
 have JL:=dJ φ m_ ts;have Bz:=mf φ m_ ts tr rk;have QQ:∫u:ℝ,‖φ u‖^2=∫w:ℝ,‖𝓕 φ w‖^2:=Dn Bz JL.2;have qL:∫u:ℝ,‖φ u‖^2=∫u in Ioi (0:ℝ),‖∑n∈Ã 1 ⌊Â u⌋₊,a n‖^2*Â (-2*σ*u):=by
  have bh:∫u:ℝ,‖φ u‖^2=(∫u in Ioi (0:ℝ),‖φ u‖^2)+(∫u in(Ioi (0:ℝ))ᶜ,‖φ u‖^2):=(gx Ĕ ts).symm;have oS:∫u in(Ioi (0:ℝ))ᶜ,‖φ u‖^2=0:=by rw[Mh,integral_Iic_eq_integral_Iio];refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_;simp[φ,r2.2 (iy.1 hu)]
  rw[bh,oS,ax];refine ð Ĕ fun u hu=>?_;simp only[φ,ŉ (aB.1 hu).le,ê,az,kK];have sY:(-(σ:ℂ)*u).re=-σ*u:=by simp
  rw[sY,←bV];congr 2;ring
 set IR:ℝ→ℝ:=fun y=>‖(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(σ+Á*y)))/(σ+Á*y)‖^2;have xk:(fun w:ℝ=>‖𝓕 φ w‖^2)=fun w=>IR (2*Ì*w):=by funext w;simp only[IR,C8 w];push_cast;rfl
 have HT:ö IR:=by
  have h1:ö (fun w:ℝ=>IR (2*Ì*w)):=xk▸JL.1;have xn:(2*Ì:ℝ)≠0:=by positivity
  have h2:=h1.comp_mul_left' (dy xn);exact h2.congr (Ä fun y=>by simp only[bn];congr 1;field_simp[xn])
 have Eg:∫w:ℝ,‖𝓕 φ w‖^2=(1/(2*Ì))*∫y:ℝ,IR y:=by rw[xk,cC IR (2*Ì),ϙ (qd.2 (by positivity:(0:ℝ)<2*Ì)),ğ,aS]
 exact⟨HT,by linarith⟩
lemma cu(N:ℕ)(hN:1≤N):∑p∈(Ã 1 N).filter Ü,À (p:ℝ)/(p:ℝ)≤À (N:ℝ)+4:=by
 have tV:(0:ℝ)<(N:ℝ):=by positivity
 have h1:∑p∈(Ã 1 N).filter Ü,À (p:ℝ)*((N/p:ℕ):ℝ)≤(N:ℝ)*À (N:ℝ):=by
  have tJ:∑n∈Ã 1 N,À (n:ℝ)=∑d∈Ã 1 N,Λ d*((N/d:ℕ):ℝ):=by
   have ha:∑n∈Ã 1 N,À (n:ℝ)=∑n∈Ã 1 N,∑d∈Ã 1 N,if d∣n then Λ d else 0:=by refine É rfl fun n hn=>?_;have Ć:0<n:=(Ç.mp hn).1;have p6:n≤N:=(Ç.mp hn).2;rw[←BL,←ď];refine É ?_ fun _ _=>rfl;ext d;simp only[ķ,Æ,Ç];exact⟨fun⟨Lh,_⟩=>⟨⟨xq Lh Ć,(ũ Ć Lh).trans p6⟩,Lh⟩,fun⟨_,Lh⟩=>⟨Lh,Ć.ne'⟩⟩
   rw[ha,İ];refine É rfl fun d hd=>?_;have tQ:0<d:=(Ç.mp hd).1;rw[←ď,ļ,ϖ,ak];congr 1;exact_mod_cast(by
    have O1:((Ã 1 N).filter (fun n=>d∣n)).card=(Ã 1 (N/d)).card:=by
     refine qY (fun n _=>n/d) ?_ ?_ ?_;·intro n hn;simp only[Æ,Ç]at hn⊢;exact⟨fN (ũ hn.1.1 hn.2) tQ,ep hn.1.2⟩
     ·intro xC DT xB DS aD;simp only[Æ]at DT DS;rw[←ĉ DT.2,←ĉ DS.2,aD]
     ·intro m hm;simp only[Ç]at hm;refine⟨d*m,?_,vk m tQ⟩;simp only[Æ,Ç];exact⟨⟨kR tQ hm.1,(Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le N d)⟩,Rt d m⟩
    simpa using O1:((Ã 1 N).filter (fun n=>d∣n)).card=N/d)
  calc∑p∈(Ã 1 N).filter Ü,À (p:ℝ)*((N/p:ℕ):ℝ)=∑p∈(Ã 1 N).filter Ü,Λ p*((N/p:ℕ):ℝ):=by refine É rfl fun p hp=>by rw[ai (Æ.mp hp).2]
  _≤∑d∈Ã 1 N,Λ d*((N/d:ℕ):ℝ):=Õ (vs _ _) (fun _ _ _=>Ř ī (Č _))
  _=∑n∈Ã 1 N,À (n:ℝ):=tJ.symm
  _≤∑_n∈Ã 1 N,À (N:ℝ):=Ò fun n hn=>ß (by have:=(Ç.mp hn).1;positivity) (by exact_mod_cast(Ç.mp hn).2)
  _=(N:ℝ)*À (N:ℝ):=by simp
 have h2:(N:ℝ)*∑p∈(Ã 1 N).filter Ü,À (p:ℝ)/(p:ℝ)≤(∑p∈(Ã 1 N).filter Ü,À (p:ℝ)*((N/p:ℕ):ℝ))+(∑p∈(Ã 1 N).filter Ü,À (p:ℝ)):=by
  rw[à,←Ŕ];refine Ò fun p hp=>?_;have ĭ:=(Æ.mp hp).2;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast ĭ.pos
  have bU:0≤À (p:ℝ):=ä (by exact_mod_cast ĭ.one_le);have tP:(N:ℝ)/(p:ℝ)≤((N/p:ℕ):ℝ)+1:=by
   rw[Ņ ĕ];have:=Nat.lt_div_mul_add (a:=N) ĭ.pos;have dt:(N:ℝ)<((N/p*p+p:ℕ):ℝ):=by exact_mod_cast this
   push_cast at dt;linarith
  have bv:=Å tP bU;linarith[show(N:ℝ)*(À (p:ℝ)/(p:ℝ))=À (p:ℝ)*((N:ℝ)/(p:ℝ))by ring]
 have NX:=cX N;have Lt:(N:ℝ)*∑p∈(Ã 1 N).filter Ü,À (p:ℝ)/(p:ℝ)≤(N:ℝ)*(À (N:ℝ)+4):=by linarith
 exact le_of_mul_le_mul_left Lt tV
lemma eG(N:ℕ)(hN:3≤N):∑p∈(Ã 1 N).filter Ü,(1:ℝ)/(p:ℝ)≤À (À (N:ℝ))+20:=by
 let a:ℕ→ℝ:=fun n=>if Ü n then À (n:ℝ)/(n:ℝ)else 0;let S:ℕ→ℝ:=fun k=>∑n∈Ã 1 k,a n;have Eb:∀k:ℕ,S k=∑p∈(Ã 1 k).filter Ü,À (p:ℝ)/(p:ℝ):=fun k=>by simp only[S,a,ď]
 have my:∀k:ℕ,1≤k→S k≤À (k:ℝ)+4:=fun k hk=>by rw[Eb];exact cu k hk
 have hS1:S 1=0:=by
  rw[Eb];have:(Ã 1 1).filter Ü=∅:=by ext p;simp only[Æ,Ç,nv,Md,IU];intro h1 hp;have:=hp.two_le;omega
  rw[this,gI]
 have oT:∑p∈(Ã 1 N).filter Ü,(1:ℝ)/(p:ℝ)=∑n∈Ã 2 N,a n/À (n:ℝ):=by
  have ϰ:(Ã 1 N).filter Ü=(Ã 2 N).filter Ü:=by
   ext p;simp only[Æ,Ç];constructor;·intro⟨h1,hp⟩;exact⟨⟨hp.two_le,h1.2⟩,hp⟩
   ·intro⟨h1,hp⟩;exact⟨⟨by omega,h1.2⟩,hp⟩
  rw[ϰ,ď];refine É rfl fun n hn=>?_;simp only[a];split_ifs with hp;·have Cx:À (n:ℝ)≠0:=(Ŧ (by exact_mod_cast hp.one_lt)).ne';field_simp[Cx]
  ·simp
 have AK:∀M:ℕ,2≤M→∑n∈Ã 2 M,a n/À (n:ℝ)=S M/À (M:ℝ)+∑n∈Ã 2 (M-1),S n*(1/À (n:ℝ)-1/À ((n:ℝ)+1)):=by
  intro M hM;induction M with
  |zero=>omega
  |succ m ih=>
   by_cases hm:m=1
   ·subst hm;have Pl:Ã 1 2={1,2}:=by decide
    have Pk:Ã 2 2={2}:=by decide
    simp only[S,dp,Pl,Pk,Finset.sum_pair (by norm_num:(1:ℕ)≠2),Finset.sum_singleton,wI (by norm_num:¬(2≤1)),gI,ax];simp[a,Nat.not_prime_one]
   ·have KA:2≤ m:=by omega
    have M4:Ã 2 (m+1)=insert (m+1) (Ã 2 m):=by ext k;simp only[Ç,ė];omega
    have M3:Ã 2 m=insert m (Ã 2 (m-1)):=by ext k;simp only[Ç,ė];omega
    rw[M4,Ğ (by simp only[Ç];omega),ih KA];have O9:S (m+1)=S m+a (m+1):=by
     simp only[S];have hI:Ã 1 (m+1)=insert (m+1) (Ã 1 m):=by ext k;simp only[Ç,ė];omega
     rw[hI,Ğ (by simp only[Ç];omega)];ring
    have ϰ:m+1-1=m:=by omega
    rw[ϰ,M3,Ğ (by simp only[Ç];omega),O9];push_cast;ring
 rw[oT,AK N (by omega)];have z9:(1/2:ℝ)≤À 2:=by have:=Ī (by norm_num:(0:ℝ)<1/2);rw[Ů (by norm_num) (by norm_num),f5]at this;linarith
 have KI:(1:ℝ)≤À (N:ℝ):=by
  have h1:À 3≤À (N:ℝ):=ß (by norm_num) (by exact_mod_cast hN);have h2:(1:ℝ)≤À 3:=by have:Â 1≤3:=au.le.trans (by norm_num);have:=ß (Ý 1) this;rwa[ā]at this
  linarith
 have Gc:S N/À (N:ℝ)≤5:=by rw[Ņ (by linarith)];linarith[my N (by omega)]
 have Gb:∑n∈Ã 2 (N-1),S n*(1/À (n:ℝ)-1/À ((n:ℝ)+1))≤À (À (N:ℝ))+15:=by
  have uF:∀n∈Ã 2 (N-1),S n*(1/À (n:ℝ)-1/À ((n:ℝ)+1))≤À (À ((n:ℝ)+1))-À (À (n:ℝ))+4*(1/À (n:ℝ)-1/À ((n:ℝ)+1)):=by
   intro n hn;have s1:2≤n:=(Ç.mp hn).1;have mW:0<À (n:ℝ):=Ŧ (by exact_mod_cast(by omega:1<n));have nP:0<À ((n:ℝ)+1):=Ŧ (by exact_mod_cast(by omega:1<n+1));have k3:À (n:ℝ)≤À ((n:ℝ)+1):=ß (by positivity) (by linarith);have oY:0≤1/À (n:ℝ)-1/À ((n:ℝ)+1):=by linarith[đ mW k3]
   have h1:=Ï (my n (by omega)) oY;have h2:À (n:ℝ)*(1/À (n:ℝ)-1/À ((n:ℝ)+1))≤À (À ((n:ℝ)+1))-À (À (n:ℝ)):=by
    have SX:=Ī (vc mW nP);rw[Ů mW.ne' nP.ne']at SX;have cV:À (n:ℝ)*(1/À (n:ℝ)-1/À ((n:ℝ)+1))=1-À (n:ℝ)/À ((n:ℝ)+1):=by field_simp[mW.ne',nP.ne']
    linarith
   linarith
  calc∑n∈Ã 2 (N-1),S n*(1/À (n:ℝ)-1/À ((n:ℝ)+1))≤∑n∈Ã 2 (N-1),((À (À ((n:ℝ)+1))-À (À (n:ℝ)))+4*(1/À (n:ℝ)-1/À ((n:ℝ)+1))):=Ò uF
  _=(∑n∈Ã 2 (N-1),(À (À ((n:ℝ)+1))-À (À (n:ℝ))))+4*∑n∈Ã 2 (N-1),(1/À (n:ℝ)-1/À ((n:ℝ)+1)):=by rw[Ŕ,←à]
  _=(À (À (N:ℝ))-À (À 2))+4*(1/À 2-1/À (N:ℝ)):=by
   have JR:∀M:ℕ,2≤M→∑n∈Ã 2 (M-1),(À (À ((n:ℝ)+1))-À (À (n:ℝ)))=À (À (M:ℝ))-À (À 2):=by
    intro M hM;induction M with
    |zero=>omega
    |succ m ih=>
     by_cases hm:m=1;·subst hm;simp
     ·have ϰ:m+1-1=m:=by omega
      have hI:Ã 2 m=insert m (Ã 2 (m-1)):=by ext k;simp only[Ç,ė];omega
      rw[ϰ,hI,Ğ (by simp only[Ç];omega),ih (by omega)];push_cast;ring
   have JQ:∀M:ℕ,2≤M→∑n∈Ã 2 (M-1),(1/À (n:ℝ)-1/À ((n:ℝ)+1))=1/À 2-1/À (M:ℝ):=by
    intro M hM;induction M with
    |zero=>omega
    |succ m ih=>
     by_cases hm:m=1;·subst hm;simp
     ·have ϰ:m+1-1=m:=by omega
      have hI:Ã 2 m=insert m (Ã 2 (m-1)):=by ext k;simp only[Ç,ė];omega
      rw[ϰ,hI,Ğ (by simp only[Ç];omega),ih (by omega)];push_cast;ring
   rw[JR N (by omega),JQ N (by omega)]
  _≤À (À (N:ℝ))+15:=by
   have SW:-1≤À (À 2):=by
    have h1:À (1/2)≤À (À 2):=ß (by norm_num) z9;have h2:À (1/2)=-À 2:=by rw[Ů (by norm_num) (by norm_num),f5];ring
    have h3:À 2≤1:=by linarith[Ī (by norm_num:(0:ℝ)<2)]
    linarith
   have PA:1/À 2≤2:=by rw[Ņ (by linarith)];linarith
   have Pz:0≤1/À (N:ℝ):=by positivity
   linarith
 linarith
def Î(P:Finset ℕ)(n:ℕ):Prop:=1≤n∧∀p∈n.primeFactors,p∈P
lemma ę(n:ℕ):Î ∅ n↔n=1:=by
 constructor;·rintro⟨es,SG⟩;by_contra mo;have Os:=Dz mo;have:=SG n.minFac (Ă.2 ⟨Os,Iv n,by omega⟩);simp at this
 ·rintro rfl;exact⟨ϫ,fun p hp=>by simp at hp⟩
lemma bw(P:Finset ℕ)(hP:∀p∈P,Ü p)(a:ℕ→ℂ)(IM:a 1=1)(gn:∀m n:ℕ,Û m n→a (m*n)=a m*a n)(pC:∀p∈P,ë (fun k:ℕ=>‖a (p^k)‖)):ë (fun n:ℕ=>if Î P n then‖a n‖else 0)∧∏p∈P,(∑' k:ℕ,a (p^k))=∑' n:ℕ,if Î P n then a n else 0:=by
 induction P using nw with
 |empty=>
  have h1:(fun n:ℕ=>if Î ∅ n then‖a n‖else 0)=fun n=>if n=1 then‖a 1‖else 0:=by funext n;by_cases hn:n=1<;>simp[ę,hn]
  have h2:(fun n:ℕ=>if Î ∅ n then a n else 0)=fun n=>if n=1 then a 1 else 0:=by funext n;by_cases hn:n=1<;>simp[ę,hn]
  refine⟨?_,?_⟩;·rw[h1];exact ww (s:={1}) (fun n hn=>by simp[bc.not.1 hn])
  ·rw[Finset.prod_empty,h2,tsum_ite_eq,IM]
 |insert p P cx ih=>
  have ĭ:Ü p:=hP p (Ť p P);have af:∀q∈P,Ü q:=fun q hq=>hP q (Ĩ hq);rcases ih af (fun q hq=>pC q (Ĩ hq))with⟨rp,Ax⟩;have zy:ë (fun k:ℕ=>‖a (p^k)‖):=pC p (Ť p P);have sZ:ë (fun km:ℕ×ℕ=>if Î P km.2 then‖a (p^km.1)‖*‖a km.2‖else 0):=by have:=zy.mul_of_nonneg rp (fun _=>ì _) (fun _=>by split_ifs<;>positivity);refine this.congr fun km=>by split_ifs<;>ring
  have iZ:∀n:ℕ,Î (insert p P) n→Î P (n/p^(n.factorization p))∧Û (p^(n.factorization p)) (n/p^(n.factorization p))∧p^(n.factorization p)*(n/p^(n.factorization p))=n:=by
   intro n hn;have ms:n≠0:=é.1 hn.1;have ix:p^(n.factorization p)∣n:=bx n p;set m:=n/p^(n.factorization p)with GV;have bv:p^(n.factorization p)*m=n:=ĉ ix;have yH:1≤ m:=fN (ũ hn.1 ix) (ť ĭ.pos _);have ky:¬p∣m:=n4 ĭ ms;have d0:Û (p^(n.factorization p)) m:=(ĭ.coprime_iff_not_dvd.2 ky).pow_left _;have ϻ:Î P m:=by
    refine⟨yH,fun q hq=>?_⟩;have cQ:=ù hq;have zJ:q∣n:=(Ĉ hq).trans (by rw[←bv];exact Ud _ _);have rv:=hn.2 q (Ă.2 ⟨cQ,zJ,ms⟩);rcases ė.1 rv with rfl|N9;·exact absurd (Ĉ hq) ky
    ·exact N9
   exact⟨ϻ,d0,bv⟩
  let e:ℕ→ℕ×ℕ:=fun n=>(n.factorization p,n/p^(n.factorization p));have rI:iD e:=by intro xC xB aD;simp only[e,j2]at aD;have h1:=ĉ (bx xC p);have h2:=ĉ (bx xB p);rw[←h1,←h2,aD.2,aD.1]
  have zz:ë (fun n:ℕ=>if Î (insert p P) n then‖a n‖else 0):=by
   refine(sZ.comp_injective rI).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) fun n=>?_;by_cases hn:Î (insert p P) n
   ·rcases iZ n hn with⟨ϻ,d0,bv⟩;simp only[bn,e,ŉ hn,ŉ ϻ];conv_lhs=>rw[←bv]
    rw[gn _ _ d0,ê]
   ·simp only[bn,e,κ hn];split_ifs<;>positivity
  refine⟨zz,?_⟩;rw[cZ cx,Ax];have Cb:ë (fun k:ℕ=>a (p^k)):=zy.of_norm;have Ce:ë (fun m:ℕ=>if Î P m then a m else 0):=by refine rp.of_norm_bounded (fun m=>by split_ifs<;>simp)
  have v0:ë (fun km:ℕ×ℕ=>a (p^km.1)*(if Î P km.2 then a km.2 else 0)):=by refine sZ.of_norm_bounded fun km=>?_;split_ifs<;>simp
  rw[fo Cb Ce v0];symm;refine kH (fun km=>p^km.1.1*km.1.2) ?_ ?_ ?_
  ·rintro⟨⟨k₁,m₁⟩,hW⟩⟨⟨k₂,m₂⟩,h₂⟩aD;simp only[Θ,lS,Di,fk,wy]at hW h₂;have dN:Î P m₁:=by by_contra h;exact hW.2 (fun h'=>absurd h' h)
   have dM:Î P m₂:=by by_contra h;exact h₂.2 (fun h'=>absurd h' h)
   have mr:¬p∣m₁:=fun h=>cx (dN.2 p (Ă.2 ⟨ĭ,h,é.1 dN.1⟩));have mq:¬p∣m₂:=fun h=>cx (dM.2 p (Ă.2 ⟨ĭ,h,é.1 dM.1⟩));dsimp only at aD;have p9:k₁=k₂:=by
    have K':(p^k₁*m₁).factorization p=k₁:=by rw[a5 (ť ĭ.pos _).ne' (é.1 dN.1),cd,ĭ.factorization_pow,ţ,œ mr,ax]
    have D6:(p^k₂*m₂).factorization p=k₂:=by rw[a5 (ť ĭ.pos _).ne' (é.1 dM.1),cd,ĭ.factorization_pow,ţ,œ mq,ax]
    rw[←K',←D6,aD]
   have z7:m₁=m₂:=eU (ť ĭ.pos k₁) (p9▸aD);exact Subtype.ext (Prod.ext p9 z7)
  ·intro n hn;simp only[Θ,lS,fk]at hn;have uK:Î (insert p P) n:=by by_contra h;exact hn (fun h'=>absurd h' h)
   rcases iZ n uK with⟨ϻ,d0,bv⟩;refine⟨⟨(n.factorization p,n/p^(n.factorization p)),?_⟩,bv⟩;simp only[Θ,lS,ŉ ϻ];intro oS;apply hn;intro _;rw[←bv,gn _ _ d0,oS]
  ·rintro⟨⟨k,m⟩,II⟩;simp only[Θ,lS,Di,fk,wy]at II;have ϻ:Î P m:=by by_contra h;exact II.2 (fun h'=>absurd h' h)
   have ky:¬p∣m:=fun h=>cx (ϻ.2 p (Ă.2 ⟨ĭ,h,é.1 ϻ.1⟩));have d0:Û (p^k) m:=(ĭ.coprime_iff_not_dvd.2 ky).pow_left k;have rA:Î (insert p P) (p^k*m):=by
    refine⟨kR (ť ĭ.pos k) ϻ.1,fun q hq=>?_⟩;have cQ:=ù hq;rcases cQ.dvd_mul.1 (Ĉ hq)with h1|h2;·exact Ť p P|>fun h=>by rwa[(Ķ cQ ĭ).1 (cQ.dvd_of_dvd_pow h1)]
    ·exact Ĩ (ϻ.2 q (Ă.2 ⟨cQ,h2,é.1 ϻ.1⟩))
   simp only[ŉ ϻ,ŉ rA,gn _ _ d0]
lemma ca(P:Finset ℕ)(hP:∀p∈P,Ü p)(a:ℕ→ℂ)(IM:a 1=1)(gn:∀m n:ℕ,Û m n→a (m*n)=a m*a n)(pC:∀p∈P,ë (fun k:ℕ=>‖a (p^k)‖))(xe:∀p∈P,ë (fun k:ℕ=>(k:ℝ)*À (p:ℝ)*‖a (p^k)‖))(D9:∀p∈P,∑' k:ℕ,a (p^k)≠0):ë (fun n:ℕ=>if Î P n then‖a n‖*À (n:ℝ)else 0)∧(∑' n:ℕ,if Î P n then a n*(À (n:ℝ):ℂ)else 0)=(∏p∈P,∑' k:ℕ,a (p^k))*∑p∈P,(∑' k:ℕ,a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,a (p^k)):=by
 induction P using nw with
 |empty=>
  have h1:(fun n:ℕ=>if Î ∅ n then‖a n‖*À (n:ℝ)else 0)=fun _=>0:=by
   funext n;by_cases hn:Î ∅ n;·rw[ę]at hn;subst hn;simp[ę]
   ·simp[hn]
  have h2:(fun n:ℕ=>if Î ∅ n then a n*(À (n:ℝ):ℂ)else 0)=fun _=>0:=by
   funext n;by_cases hn:Î ∅ n;·rw[ę]at hn;subst hn;simp[ę]
   ·simp[hn]
  rw[h1,h2];simp
 |insert p P cx ih=>
  have ĭ:Ü p:=hP p (Ť p P);have af:∀q∈P,Ü q:=fun q hq=>hP q (Ĩ hq);have rB:=pC p (Ť p P);have qK:=xe p (Ť p P);have zX:=D9 p (Ť p P);rcases ih af (fun q hq=>pC q (Ĩ hq)) (fun q hq=>xe q (Ĩ hq)) (fun q hq=>D9 q (Ĩ hq))with⟨xb,Hm⟩;rcases bw P af a IM gn (fun q hq=>pC q (Ĩ hq))with⟨rp,Ax⟩;have ry:ë (fun km:ℕ×ℕ=>if Î P km.2 then((km.1:ℝ)*À (p:ℝ)*‖a (p^km.1)‖)*‖a km.2‖else 0):=by have:=qK.mul_of_nonneg rp (fun k=>by have:0≤À (p:ℝ):=ä (by exact_mod_cast ĭ.one_le);positivity) (fun _=>by split_ifs<;>positivity);refine this.congr fun km=>by split_ifs<;>ring
  have tE:ë (fun km:ℕ×ℕ=>if Î P km.2 then‖a (p^km.1)‖*(‖a km.2‖*À (km.2:ℝ))else 0):=by
   have:=rB.mul_of_nonneg xb (fun _=>ì _) (fun m=>by
    split_ifs with hm;·have:0≤À (m:ℝ):=ä (by exact_mod_cast hm.1);positivity
    ·exact ϫ);refine this.congr fun km=>by split_ifs<;>ring
  let e:ℕ→ℕ×ℕ:=fun n=>(n.factorization p,n/p^(n.factorization p));have rI:iD e:=by intro xC xB aD;simp only[e,j2]at aD;rw[←ĉ (bx xC p),←ĉ (bx xB p),aD.2,aD.1]
  have iZ:∀n:ℕ,Î (insert p P) n→Î P (n/p^(n.factorization p))∧Û (p^(n.factorization p)) (n/p^(n.factorization p))∧p^(n.factorization p)*(n/p^(n.factorization p))=n:=by
   intro n hn;have ms:n≠0:=é.1 hn.1;have ix:p^(n.factorization p)∣n:=bx n p;set m:=n/p^(n.factorization p);have bv:p^(n.factorization p)*m=n:=ĉ ix;have yH:1≤ m:=fN (ũ hn.1 ix) (ť ĭ.pos _);have ky:¬p∣m:=n4 ĭ ms;have d0:Û (p^(n.factorization p)) m:=(ĭ.coprime_iff_not_dvd.2 ky).pow_left _;have ϻ:Î P m:=by
    refine⟨yH,fun q hq=>?_⟩;have cQ:=ù hq;have rv:=hn.2 q (Ă.2 ⟨cQ,(Ĉ hq).trans (by rw[←bv];exact Ud _ _),ms⟩);rcases ė.1 rv with rfl|N9;·exact absurd (Ĉ hq) ky
    ·exact N9
   exact⟨ϻ,d0,bv⟩
  have x4:ë (fun n:ℕ=>if Î (insert p P) n then‖a n‖*À (n:ℝ)else 0):=by
   refine((ry.add tE).comp_injective rI).of_nonneg_of_le (fun n=>by
    split_ifs with hn;·have:0≤À (n:ℝ):=ä (by exact_mod_cast hn.1);positivity
    ·exact ϫ) fun n=>?_;by_cases hn:Î (insert p P) n
   ·rcases iZ n hn with⟨ϻ,d0,bv⟩;simp only[bn,qS,e,ŉ hn,ŉ ϻ];have mw:À (n:ℝ)=(n.factorization p:ℝ)*À (p:ℝ)+À ((n/p^(n.factorization p):ℕ):ℝ):=by
     conv_lhs=>rw[←bv]
     rw[cm,ap (by exact_mod_cast(ť ĭ.pos _).ne') (by exact_mod_cast é.1 ϻ.1),Ϣ,Ĵ]
    have xU:‖a n‖=‖a (p^(n.factorization p))‖*‖a (n/p^(n.factorization p))‖:=by
     conv_lhs=>rw[←bv]
     rw[gn _ _ d0,ê]
    rw[mw,xU];linarith
   ·simp only[bn,qS,e,κ hn];split_ifs with hm;·have h1:0≤À (p:ℝ):=ä (by exact_mod_cast ĭ.one_le);have h2:0≤À ((n/p^(n.factorization p):ℕ):ℝ):=ä (by exact_mod_cast hm.1);positivity
    ·norm_num
  refine⟨x4,?_⟩;have uB:(∑' n:ℕ,if Î (insert p P) n then a n*(À (n:ℝ):ℂ)else 0)=(∑' k:ℕ,a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))*(∑' m:ℕ,if Î P m then a m else 0)+(∑' k:ℕ,a (p^k))*(∑' m:ℕ,if Î P m then a m*(À (m:ℝ):ℂ)else 0):=by
   have oa:ë (fun k:ℕ=>a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ)):=by refine qK.of_norm_bounded fun k=>?_;rw[ê,Ô,Ê (by have:0≤À (p:ℝ):=ä (by exact_mod_cast ĭ.one_le);positivity)];linarith
   have J0:ë (fun m:ℕ=>if Î P m then a m else 0):=rp.of_norm_bounded (fun m=>by split_ifs<;>simp);have Sy:ë (fun k:ℕ=>a (p^k)):=rB.of_norm;have Sx:ë (fun m:ℕ=>if Î P m then a m*(À (m:ℝ):ℂ)else 0):=by
    refine xb.of_norm_bounded fun m=>?_;split_ifs with hm;·rw[ê,Ô,Ê (ä (by exact_mod_cast hm.1))]
    ·simp
   have Kj:ë (fun km:ℕ×ℕ=>(a (p^km.1)*(((km.1:ℝ)*À (p:ℝ):ℝ):ℂ))*(if Î P km.2 then a km.2 else 0)):=by
    refine ry.of_norm_bounded fun km=>?_;split_ifs with hm;·rw[ê,ê,Ô,Ê (by have:0≤À (p:ℝ):=ä (by exact_mod_cast ĭ.one_le);positivity)];linarith
    ·simp
   have Ki:ë (fun km:ℕ×ℕ=>a (p^km.1)*(if Î P km.2 then a km.2*(À (km.2:ℝ):ℂ)else 0)):=by
    refine tE.of_norm_bounded fun km=>?_;split_ifs with hm;·rw[ê,ê,Ô,Ê (ä (by exact_mod_cast hm.1))]
    ·simp
   rw[fo oa J0 Kj,fo Sy Sx Ki,←fp Kj Ki];refine kH (fun km=>p^km.1.1*km.1.2) ?_ ?_ ?_
   ·rintro⟨⟨k₁,m₁⟩,hW⟩⟨⟨k₂,m₂⟩,h₂⟩aD;have dN:Î P m₁:=by by_contra h;simp[h]at hW
    have dM:Î P m₂:=by by_contra h;simp[h]at h₂
    have mr:¬p∣m₁:=fun h=>cx (dN.2 p (Ă.2 ⟨ĭ,h,é.1 dN.1⟩));have mq:¬p∣m₂:=fun h=>cx (dM.2 p (Ă.2 ⟨ĭ,h,é.1 dM.1⟩));dsimp only at aD;have p9:k₁=k₂:=by
     have K':(p^k₁*m₁).factorization p=k₁:=by rw[a5 (ť ĭ.pos _).ne' (é.1 dN.1),cd,ĭ.factorization_pow,ţ,œ mr,ax]
     have D6:(p^k₂*m₂).factorization p=k₂:=by rw[a5 (ť ĭ.pos _).ne' (é.1 dM.1),cd,ĭ.factorization_pow,ţ,œ mq,ax]
     rw[←K',←D6,aD]
    have z7:m₁=m₂:=eU (ť ĭ.pos k₁) (p9▸aD);exact Subtype.ext (Prod.ext p9 z7)
   ·intro n hn;simp only[Θ,lS,fk]at hn;have uK:Î (insert p P) n:=by by_contra h;exact hn (fun h'=>absurd h' h)
    rcases iZ n uK with⟨ϻ,d0,bv⟩;refine⟨⟨(n.factorization p,n/p^(n.factorization p)),?_⟩,bv⟩;simp only[Θ,lS,ŉ ϻ];intro oS;apply hn;intro _;set kn:=n.factorization p;set mn:=n/p^kn;have mw:(À (n:ℝ):ℂ)=(((kn:ℝ)*À (p:ℝ):ℝ):ℂ)+(À (mn:ℝ):ℂ):=by
     conv_lhs=>rw[←bv]
     rw[cm,ap (by exact_mod_cast(ť ĭ.pos _).ne') (by exact_mod_cast é.1 ϻ.1),Ϣ,Ĵ];push_cast;ring
    rw[mw,←bv,gn _ _ d0];have J2:a (p^kn)*a mn*((((kn:ℝ)*À (p:ℝ):ℝ):ℂ)+(À (mn:ℝ):ℂ))=(a (p^kn)*(((kn:ℝ)*À (p:ℝ):ℝ):ℂ))*a mn+a (p^kn)*(a mn*(À (mn:ℝ):ℂ)):=by ring
    rw[J2];exact oS
   ·rintro⟨⟨k,m⟩,II⟩;have ϻ:Î P m:=by by_contra h;simp[h]at II
    have ky:¬p∣m:=fun h=>cx (ϻ.2 p (Ă.2 ⟨ĭ,h,é.1 ϻ.1⟩));have d0:Û (p^k) m:=(ĭ.coprime_iff_not_dvd.2 ky).pow_left k;have rA:Î (insert p P) (p^k*m):=by
     refine⟨kR (ť ĭ.pos k) ϻ.1,fun q hq=>?_⟩;have cQ:=ù hq;rcases cQ.dvd_mul.1 (Ĉ hq)with h1|h2;·exact Ť p P|>fun h=>by rwa[(Ķ cQ ĭ).1 (cQ.dvd_of_dvd_pow h1)]
     ·exact Ĩ (ϻ.2 q (Ă.2 ⟨cQ,h2,é.1 ϻ.1⟩))
    simp only[ŉ ϻ,ŉ rA,gn _ _ d0];have mw:(À ((p^k*m:ℕ):ℝ):ℂ)=(((k:ℝ)*À (p:ℝ):ℝ):ℂ)+(À (m:ℝ):ℂ):=by rw[cm,ap (by exact_mod_cast(ť ĭ.pos _).ne') (by exact_mod_cast é.1 ϻ.1),Ϣ,Ĵ];push_cast;ring
    rw[mw];ring
  rw[uB,←Ax,Hm,cZ cx,Ğ cx];field_simp[zX];have Ls:(∑' k:ℕ,a (p^k)*((À (p:ℝ)*(k:ℝ):ℝ):ℂ))=∑' k:ℕ,a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ):=dP fun k=>by rw[ak (À (p:ℝ)) (k:ℝ)]
  rw[Ls]
lemma dH(p:ℝ)(hp:5≤p):(∑' k:ℕ,(1/p)^(k+2))≤2/p^2∧(∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p)^(k+2))≤4/p^2:=by
 have ĕ:0<p:=by linarith
 have wZ:0≤1/p:=by positivity
 have Gv:1/p<1:=by rw[Ŋ ĕ];linarith
 have Qz:1/p≤1/5:=by rw[ģ ĕ (by norm_num)];linarith
 have rG:∑' k:ℕ,(1/p)^k=(1-1/p)⁻¹:=av wZ Gv;have h1:∑' k:ℕ,(1/p)^(k+2)≤2/p^2:=by
  have cV:(fun k:ℕ=>(1/p)^(k+2))=fun k=>(1/p)^2*(1/p)^k:=by funext k;rw[nY,ak]
  rw[cV,Ś,rG,š];have k5:(1-1/p)⁻¹≤2:=by rw[li (by linarith) (by norm_num)];linarith
  calc(1/p^2)*(1-1/p)⁻¹≤(1/p^2)*2:=Å k5 (by positivity)
  _=2/p^2:=by ring
 have h2:∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p)^(k+2)≤4/p^2:=by
  have o4:2/p<1:=by rw[Ŋ ĕ];linarith
  have uD:ë (fun k:ℕ=>(2/p^2)*(2/p)^k):=(Ā (by positivity) o4).mul_left _;have gZ:∀k:ℕ,((k+2:ℕ):ℝ)*(1/p)^(k+2)≤(2/p^2)*(2/p)^k:=fun k=>by
   have np:((k+2:ℕ):ℝ)≤2*(2:ℝ)^k:=by
    have z3:k+2≤2*2^k:=by induction k with|zero=>norm_num|succ m ih=>rw[pP];omega
    exact_mod_cast z3
   have lH:(1/p)^(k+2)=(1/p^2)*(1/p)^k:=by rw[nY,š];ring
   rw[lH];calc((k+2:ℕ):ℝ)*((1/p^2)*(1/p)^k)≤(2*(2:ℝ)^k)*((1/p^2)*(1/p)^k):=by gcongr
   _=(2/p^2)*((2:ℝ)*(1/p))^k:=by rw[az];ring
   _=(2/p^2)*(2/p)^k:=by congr 2;ring
  have v1:ë (fun k:ℕ=>((k+2:ℕ):ℝ)*(1/p)^(k+2)):=uD.of_nonneg_of_le (fun _=>by positivity) gZ;calc∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p)^(k+2)≤∑' k:ℕ,(2/p^2)*(2/p)^k:=v1.tsum_le_tsum gZ uD
  _=(2/p^2)*(1-2/p)⁻¹:=by rw[Ś,av (by positivity) o4]
  _≤(2/p^2)*2:=by
   have k5:(1-2/p)⁻¹≤2:=by
    have Pt:2/p≤2/5:=by rw[ģ ĕ (by norm_num)];linarith
    rw[li (by linarith) (by norm_num)];linarith
   exact Å k5 (by positivity)
  _=4/p^2:=by ring
 exact⟨h1,h2⟩
lemma kC(p:ℕ)(hp:Ü p)(yF:5≤p)(h:ℕ→ℂ)(BC:h 1=1)(c9:∀n,‖h n‖≤1)(s:ℂ)(hs:1≤ s.re):let Fp:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s);let Ih:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ);let z:=h p*((p:ℝ):ℂ)^(-s);(3/4:ℝ)≤‖Fp‖∧‖Ih/Fp-(z*(À (p:ℝ):ℂ))/(1-z)‖≤14*À (p:ℝ)/((p:ℝ)^2)∧(1≤ s.re→‖Fp‖≤Â (z.re+4/((p:ℝ)^2))):=by
 have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
 have s0:(5:ℝ)≤(p:ℝ):=by exact_mod_cast yF
 have b':0≤À (p:ℝ):=ä (by linarith);have rK:∀k:ℕ,‖((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤(1/(p:ℝ))^k:=fun k=>by
  rw[Ď ĕ];have sY:(-(k:ℂ)*s).re=-(k:ℝ)*s.re:=by simp
  rw[sY,š,←ŋ (p:ℝ) k,aS,←Ĳ ĕ.le];exact Ę (by linarith) (by nlinarith)
 have γ:∀k:ℕ,‖h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤(1/(p:ℝ))^k:=fun k=>by
  rw[ê];calc‖h (p^k)‖*‖((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤1*(1/(p:ℝ))^k:=ĸ (c9 _) (rK k) (ì _) ň
  _=(1/(p:ℝ))^k:=ŀ _
 have iC:ë (fun k:ℕ=>(1/(p:ℝ))^k):=Ā (by positivity) (by rw[Ŋ ĕ];linarith);have rr:ë (fun k:ℕ=>h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)):=iC.of_norm_bounded γ;have oU:ë (fun k:ℕ=>h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ)):=by
  have LW:ë (fun k:ℕ=>(2*À (p:ℝ))*(2/(p:ℝ))^k):=(Ā (by positivity) (by rw[Ŋ ĕ];linarith)).mul_left _;refine LW.of_norm_bounded fun k=>?_;rw[ê,Ô,Ê (by positivity)];have np:(k:ℝ)≤2*(2:ℝ)^k:=by
   have:k≤2*2^k:=by linarith[cS (n:=k)]
   exact_mod_cast this
  calc‖h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖*((k:ℝ)*À (p:ℝ))≤(1/(p:ℝ))^k*((2*(2:ℝ)^k)*À (p:ℝ)):=ĸ (γ k) (Ï np b') (by positivity) (by positivity)
  _=(2*À (p:ℝ))*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[az];ring
  _=(2*À (p:ℝ))*(2/(p:ℝ))^k:=by congr 2;ring
 dsimp only;set z:ℂ:=h p*((p:ℝ):ℂ)^(-s)with rn;have iw:‖z‖≤1/(p:ℝ):=by have:=γ 1;simp only[va,ϔ,qc,ŀ]at this;exact this
 have vX:‖z‖≤1/5:=iw.trans (by rw[ģ ĕ (by norm_num)];linarith);set RF:ℂ:=∑' k:ℕ,h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s);set qs:ℂ:=∑' k:ℕ,h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)*((((k+2:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ);have gp:(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s))=1+z+RF:=by have tz:ë (fun k:ℕ=>h (p^(k+1))*((p:ℝ):ℂ)^(-((k+1:ℕ):ℂ)*s)):=rr.comp_injective (fun _ _ h=>Nat.succ.inj h);rw[rr.tsum_eq_zero_add,tz.tsum_eq_zero_add];simp[BC,rn,RF,gH]
 have nS:(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))=z*(À (p:ℝ):ℂ)+qs:=by have rq:ë (fun k:ℕ=>h (p^(k+1))*((p:ℝ):ℂ)^(-((k+1:ℕ):ℂ)*s)*((((k+1:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)):=oU.comp_injective (fun _ _ h=>Nat.succ.inj h);rw[oU.tsum_eq_zero_add,rq.tsum_eq_zero_add];simp[rn,qs,gH]
 have ly:=dH (p:ℝ) s0;have rO:‖RF‖≤2/(p:ℝ)^2:=by have oa:ë (fun k:ℕ=>(1/(p:ℝ))^(k+2)):=iC.comp_injective (lm 2);have h1:‖RF‖≤∑' k:ℕ,(1/(p:ℝ))^(k+2):=(ŗ (oa.of_nonneg_of_le (fun _=>ì _) (fun k=>γ (k+2)))).trans ((oa.of_nonneg_of_le (fun _=>ì _) (fun k=>γ (k+2))).tsum_le_tsum (fun k=>γ (k+2)) oa);exact h1.trans ly.1
 have pD:‖qs‖≤4*À (p:ℝ)/(p:ℝ)^2:=by
  have ty:ë (fun k:ℕ=>((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2)):=by
   have k6:ë (fun k:ℕ=>(2/(p:ℝ)^2)*(2/(p:ℝ))^k):=(Ā (by positivity) (by rw[Ŋ ĕ];linarith)).mul_left _;refine k6.of_nonneg_of_le (fun _=>by positivity) fun k=>?_;have np:((k+2:ℕ):ℝ)≤2*(2:ℝ)^k:=by
    have:k+2≤2*2^k:=by induction k with|zero=>norm_num|succ m ih=>rw[pP];omega
    exact_mod_cast this
   have lH:(1/(p:ℝ))^(k+2)=(1/(p:ℝ)^2)*(1/(p:ℝ))^k:=by rw[nY,š];ring
   rw[lH];calc((k+2:ℕ):ℝ)*((1/(p:ℝ)^2)*(1/(p:ℝ))^k)≤(2*(2:ℝ)^k)*((1/(p:ℝ)^2)*(1/(p:ℝ))^k):=by gcongr
   _=(2/(p:ℝ)^2)*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[az];ring
   _=(2/(p:ℝ)^2)*(2/(p:ℝ))^k:=by congr 2;ring
  have p5:∀k:ℕ,‖h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)*((((k+2:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)‖≤À (p:ℝ)*(((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2)):=fun k=>by rw[ê,Ô,Ê (by positivity)];have h1:=γ (k+2);nlinarith[Ï h1 (by positivity:0≤((k+2:ℕ):ℝ)*À (p:ℝ))]
  have nM:=ty.mul_left (À (p:ℝ));have h1:‖qs‖≤À (p:ℝ)*∑' k:ℕ,((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2):=by rw[←Ś];exact(ŗ (nM.of_nonneg_of_le (fun _=>ì _) p5)).trans ((nM.of_nonneg_of_le (fun _=>ì _) p5).tsum_le_tsum p5 nM)
  calc‖qs‖≤À (p:ℝ)*(4/(p:ℝ)^2):=h1.trans (Å ly.2 b')
  _=4*À (p:ℝ)/(p:ℝ)^2:=by ring
 have wt:(3/4:ℝ)≤‖∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖:=by
  rw[gp];have Pb:‖RF‖≤1/20:=by
   have rG:(∑' k:ℕ,(1/(p:ℝ))^(k+2))=(1/(p:ℝ))^2*(1-1/(p:ℝ))⁻¹:=by
    have cV:(fun k:ℕ=>(1/(p:ℝ))^(k+2))=fun k=>(1/(p:ℝ))^2*(1/(p:ℝ))^k:=by funext k;rw[nY];ring
    rw[cV,Ś,av (by positivity) (by rw[Ŋ ĕ];linarith)]
   have oa:ë (fun k:ℕ=>(1/(p:ℝ))^(k+2)):=(e5 2).2 iC;have h1:‖RF‖≤∑' k:ℕ,(1/(p:ℝ))^(k+2):=(ŗ (oa.of_nonneg_of_le (fun _=>ì _) (fun k=>γ (k+2)))).trans ((oa.of_nonneg_of_le (fun _=>ì _) (fun k=>γ (k+2))).tsum_le_tsum (fun k=>γ (k+2)) oa);rw[rG]at h1;have GM:(1/(p:ℝ))^2≤(1/5:ℝ)^2:=by gcongr
   have Ck:(1-1/(p:ℝ))⁻¹≤(4/5:ℝ)⁻¹:=by
    refine pV (by norm_num) ?_;have:1/(p:ℝ)≤1/5:=by gcongr
    linarith
   have GK:0≤(1-1/(p:ℝ))⁻¹:=gu.2 (by
    have:1/(p:ℝ)≤1/5:=by gcongr
    linarith);calc‖RF‖≤(1/5:ℝ)^2*(4/5:ℝ)⁻¹:=h1.trans (ĸ GM Ck GK (by positivity))
   _=1/20:=by norm_num
  have h1:‖z+RF‖≤1/5+1/20:=(a6 z RF).trans (by linarith);have h2:(1:ℝ)-‖z+RF‖≤‖(1:ℂ)+(z+RF)‖:=by have:=fh (1:ℂ) (-(z+RF));rw[ni,pN,nf]at this;linarith
  rw[gH];linarith
 have Da:(4/5:ℝ)≤‖(1:ℂ)-z‖:=by have:=fh (1:ℂ) z;simp only[ni]at this;linarith
 refine⟨wt,?_,?_⟩
 ·set Fp:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s);set Ih:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ);have ws:Fp≠0:=h_.1 (by linarith);have tX:(1:ℂ)-z≠0:=h_.1 (by linarith);have jG:Ih/Fp-z*(À (p:ℝ):ℂ)/(1-z)=(-2*z^2*(À (p:ℝ):ℂ)+qs*(1-z)-RF*z*(À (p:ℝ):ℂ))/(Fp*(1-z)):=by rw[Dp _ _ ws tX];congr 1;rw[gp,nS];ring
  rw[jG,lg,ê];have Co:‖-2*z^2*(À (p:ℝ):ℂ)+qs*(1-z)-RF*z*(À (p:ℝ):ℂ)‖≤8*À (p:ℝ)/(p:ℝ)^2:=by
   have h1:‖-2*z^2*(À (p:ℝ):ℂ)‖≤2*À (p:ℝ)/(p:ℝ)^2:=by
    rw[ê,ê,nf,ji,sE,Ô,Ê b'];have:‖z‖^2≤1/(p:ℝ)^2:=by
     calc‖z‖^2≤(1/(p:ℝ))^2:=ι (by linarith[ì z]) iw
     _=1/(p:ℝ)^2:=by rw[š]
    calc 2*‖z‖^2*À (p:ℝ)≤2*(1/(p:ℝ)^2)*À (p:ℝ):=by gcongr
    _=2*À (p:ℝ)/(p:ℝ)^2:=by ring
   have h2:‖qs*(1-z)‖≤5*À (p:ℝ)/(p:ℝ)^2:=by
    rw[ê];have Px:‖(1:ℂ)-z‖≤6/5:=(e6 1 z).trans (by simp;linarith);calc‖qs‖*‖(1:ℂ)-z‖≤(4*À (p:ℝ)/(p:ℝ)^2)*(6/5):=ĸ pD Px (ì _) (by positivity)
    _≤5*À (p:ℝ)/(p:ℝ)^2:=by
     have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
     linarith[show(4*À (p:ℝ)/(p:ℝ)^2)*(6/5)=(24/5)*(À (p:ℝ)/(p:ℝ)^2)by ring,show 5*À (p:ℝ)/(p:ℝ)^2=5*(À (p:ℝ)/(p:ℝ)^2)by ring]
   have h3:‖RF*z*(À (p:ℝ):ℂ)‖≤À (p:ℝ)/(p:ℝ)^2:=by
    rw[ê,ê,Ô,Ê b'];calc‖RF‖*‖z‖*À (p:ℝ)≤(2/(p:ℝ)^2)*(1/5)*À (p:ℝ):=by gcongr
    _≤À (p:ℝ)/(p:ℝ)^2:=by
     have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
     linarith[show(2/(p:ℝ)^2)*(1/5)*À (p:ℝ)=(2/5)*(À (p:ℝ)/(p:ℝ)^2)by ring]
   have pu:‖-2*z^2*(À (p:ℝ):ℂ)+qs*(1-z)-RF*z*(À (p:ℝ):ℂ)‖≤‖-2*z^2*(À (p:ℝ):ℂ)‖+‖qs*(1-z)‖+‖RF*z*(À (p:ℝ):ℂ)‖:=(e6 _ _).trans (add_le_add (a6 _ _) ϫ);have Qx:2*À (p:ℝ)/(p:ℝ)^2+5*À (p:ℝ)/(p:ℝ)^2+À (p:ℝ)/(p:ℝ)^2=8*À (p:ℝ)/(p:ℝ)^2:=by ring
   linarith
  have rJ:(3/5:ℝ)≤‖Fp‖*‖(1:ℂ)-z‖:=by nlinarith
  calc‖-2*z^2*(À (p:ℝ):ℂ)+qs*(1-z)-RF*z*(À (p:ℝ):ℂ)‖/(‖Fp‖*‖(1:ℂ)-z‖)≤(8*À (p:ℝ)/(p:ℝ)^2)/(3/5):=mH (by positivity) Co (by norm_num) rJ
  _≤14*À (p:ℝ)/(p:ℝ)^2:=by
   have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
   linarith[show(8*À (p:ℝ)/(p:ℝ)^2)/(3/5)=(40/3)*(À (p:ℝ)/(p:ℝ)^2)by ring,show 14*À (p:ℝ)/(p:ℝ)^2=14*(À (p:ℝ)/(p:ℝ)^2)by ring]
 ·intro _;rw[gp];have C':‖(1:ℂ)+z‖^2≤Â (2*z.re+‖z‖^2):=by
   have aD:‖(1:ℂ)+z‖^2=1+2*z.re+‖z‖^2:=by rw[←ĺ,bb];simp only[ag,cD,jk,je,h7];rw[←ĺ,bb];ring
   rw[aD];exact Ú (2*z.re+‖z‖^2)|>fun h=>by linarith
  have H4:‖(1:ℂ)+z‖≤Â (z.re+‖z‖^2/2):=by
   have iW:(Â (z.re+‖z‖^2/2))^2=Â (2*z.re+‖z‖^2):=by rw[sq,←ě];congr 1;ring
   nlinarith[Ý (z.re+‖z‖^2/2),ì ((1:ℂ)+z)]
  have B4:-(1/5:ℝ)≤z.re:=by linarith[(ij.1 (bA z|>.trans vX)).1]
  have CM:(4/5:ℝ)≤Â (z.re+‖z‖^2/2):=by
   have h1:(4/5:ℝ)≤Â (-(1/5:ℝ)):=by linarith[Ú (-(1/5:ℝ))]
   exact h1.trans (þ.2 (by linarith[ÿ ‖z‖]))
  have B3:‖z‖^2≤1/(p:ℝ)^2:=by
   calc‖z‖^2≤(1/(p:ℝ))^2:=ι (by linarith[ì z]) iw
   _=1/(p:ℝ)^2:=by rw[š]
  calc‖1+z+RF‖≤‖(1:ℂ)+z‖+‖RF‖:=a6 _ _
  _≤Â (z.re+‖z‖^2/2)+2/(p:ℝ)^2:=add_le_add H4 rO
  _≤Â (z.re+‖z‖^2/2)*(1+(5/2)/(p:ℝ)^2):=by
   have:2/(p:ℝ)^2≤Â (z.re+‖z‖^2/2)*((5/2)/(p:ℝ)^2):=by
    have:0≤1/(p:ℝ)^2:=by positivity
    nlinarith[show 2/(p:ℝ)^2=2*(1/(p:ℝ)^2)by ring,show(5/2)/(p:ℝ)^2=(5/2)*(1/(p:ℝ)^2)by ring]
   linarith
  _≤Â (z.re+‖z‖^2/2)*Â ((5/2)/(p:ℝ)^2):=Å (by linarith[Ú ((5/2)/(p:ℝ)^2)]) (Ý _).le
  _=Â (z.re+‖z‖^2/2+(5/2)/(p:ℝ)^2):=(ě _ _).symm
  _≤Â (z.re+4/(p:ℝ)^2):=þ.2 (by
   have:0≤1/(p:ℝ)^2:=by positivity
   linarith[show(5/2)/(p:ℝ)^2=(5/2)*(1/(p:ℝ)^2)by ring,show 4/(p:ℝ)^2=4*(1/(p:ℝ)^2)by ring])
lemma lI(h:ℕ→ℂ)(c9:∀n,‖h n‖≤1)(x:ℝ)(hx:Â 4≤x):∫y in Ó (Â 2) x,‖∑n∈Ã 1 ⌊y⌋₊,h n‖/y^2≤2*(∫y in Ó (Â 2) x,‖∑n∈Ã 1 ⌊y⌋₊,h n*(À (n:ℝ):ℂ)‖/(y^2*À y))+16:=by
 have ł:0<Â 2:=Ý 2;have fE:Â 2≤x:=(þ.2 (by norm_num:(2:ℝ)≤4)).trans hx;have CO:Â 2≤8:=by
  have h1:Â 1≤2.72:=au.le.trans (by norm_num);have h2:Â 2=Â 1*Â 1:=by rw[←ě];norm_num
  nlinarith[Ý 1]
 let S:ℝ→ℂ:=fun t=>∑n∈Ã 1 ⌊t⌋₊,h n;let L:ℝ→ℂ:=fun t=>∑n∈Ã 1 ⌊t⌋₊,h n*(À (n:ℝ):ℂ);have o2:ao (fun t:ℝ=>‖S t‖):=((bE (fun k:ℕ=>‖∑n∈Ã 1 k,h n‖)).comp cl);have C0:ao (fun t:ℝ=>‖L t‖):=((bE (fun k:ℕ=>‖∑n∈Ã 1 k,h n*(À (n:ℝ):ℂ)‖)).comp cl);have my:∀t:ℝ,0≤t→‖S t‖≤t:=fun t ht=>by
  calc‖S t‖≤∑n∈Ã 1 ⌊t⌋₊,‖h n‖:=ŧ _ _
  _≤∑_n∈Ã 1 ⌊t⌋₊,(1:ℝ):=Ò fun n _=>c9 n
  _=(⌊t⌋₊:ℝ):=by simp
  _≤t:=Ċ ht
 have LL:∀t:ℝ,1≤t→‖L t‖≤t*À t:=fun t ht=>by
  calc‖L t‖≤∑n∈Ã 1 ⌊t⌋₊,‖h n*(À (n:ℝ):ℂ)‖:=ŧ _ _
  _≤∑_n∈Ã 1 ⌊t⌋₊,À t:=by
   refine Ò fun n hn=>?_;have es:1≤n:=(Ç.mp hn).1;have bU:0≤À (n:ℝ):=ä (by exact_mod_cast es);rw[ê,Ô,Ê bU];calc‖h n‖*À (n:ℝ)≤1*À t:=ĸ (c9 n) (ß (by positivity) ((ϟ.2 (Ç.mp hn).2).trans (Ċ (by linarith)))) bU ň
   _=À t:=ŀ _
  _=(⌊t⌋₊:ℝ)*À t:=by simp
  _≤t*À t:=Ï (Ċ (by linarith)) (ä ht)
 have Gx:∀y:ℝ,Â 2≤y→‖S y‖/y^2≤‖L y‖/(y^2*À y)+(1/(y^2*À y))*∫t in Ó (1:ℝ) y,‖S t‖/t:=by
  intro y hy;have ϓ:0<y:=è ł hy;have pw:2≤À y:=by have:=ß ł hy;rwa[ā]at this
  have gm:0<À y:=by linarith
  have tO:S y*(À y:ℂ)-L y=∫t in Ó (1:ℝ) y,S t/(t:ℂ):=by
   have cV:S y*(À y:ℂ)-L y=∑n∈Ã 1 ⌊y⌋₊,h n*((À (y/(n:ℝ)):ℝ):ℂ):=by
    simp only[S,L,ř,←bD];refine É rfl fun n hn=>?_;have Ć:(0:ℝ)<(n:ℝ):=by have:=(Ç.mp hn).1;positivity
    rw[Ů ϓ.ne' Ć.ne'];push_cast;ring
   have wb:∀n∈Ã 1 ⌊y⌋₊,h n*((À (y/(n:ℝ)):ℝ):ℂ)=∫t in Ó (1:ℝ) y,į (Ó (n:ℝ) y) (fun t=>h n/(t:ℂ)) t:=by
    intro n hn;have es:1≤n:=(Ç.mp hn).1;have Ć:(0:ℝ)<(n:ℝ):=by positivity
    have Cq:(n:ℝ)≤y:=(ϟ.2 (Ç.mp hn).2).trans (Ċ ϓ.le);have ϰ:Ó (n:ℝ) y⊆Ó (1:ℝ) y:=fun t ht=>⟨(by exact_mod_cast es:(1:ℝ)≤n).trans ht.1,ht.2⟩;rw[er ã,fI.2 ϰ];have CP:(fun t:ℝ=>h n/(t:ℂ))=fun t=>h n*(((t⁻¹:ℝ):ℂ)):=by funext t;rw[aw,jg]
    rw[CP,Ù];congr 1;have GN:(∫a in Ó (n:ℝ) y,((a⁻¹:ℝ):ℂ))=((∫a in Ó (n:ℝ) y,a⁻¹:ℝ):ℂ):=integral_ofReal;rw[GN];congr 1;rw[Ű,←î Cq,j8 Ć ϓ]
   have qq:∀n∈Ã 1 ⌊y⌋₊,Ð (į (Ó (n:ℝ) y) (fun t:ℝ=>h n/(t:ℂ))) (Ó (1:ℝ) y):=by
    intro n hn;rw[integrableOn_indicator_iff ã];refine aM ((measure_mono Set.inter_subset_left).trans_lt ş) ?_ 1 ?_;·exact(Ϻ.div (Š.continuousOn) (fun t ht=>by have:(1:ℝ)≤t:=ht.2.1;exact_mod_cast(by linarith:t≠0))).aestronglyMeasurable (ã.inter ã)
    ·filter_upwards[ŝ (ã.inter ã)]with t ht;have Qu:1≤t:=ht.2.1;rw[lg,Ô,Ê (by linarith)];exact(ϗ (by linarith)).2 ((c9 n).trans Qu)
   rw[cV,É rfl wb,←fK _ qq];refine ð ã fun t ht=>?_;have e0:0<t:=è gD ht.1;have O_:S t=∑n∈(Ã 1 ⌊y⌋₊).filter (fun n:ℕ=>(n:ℝ)≤t),h n:=by
    refine É ?_ (fun _ _=>rfl);ext n;simp only[Ç,Æ];constructor;·intro⟨h1,h2⟩;exact⟨⟨h1,h2.trans (j4 ht.2)⟩,(ϟ.2 h2).trans (Ċ e0.le)⟩
    ·intro⟨⟨h1,_⟩,gZ⟩;exact⟨h1,aW gZ⟩
   rw[O_,sn,ď];refine É rfl fun n _=>?_;by_cases QE:(n:ℝ)≤t;·simp[į,Ŏ,QE,ht.2]
   ·simp[į,Ŏ,QE]
  have z0:‖S y‖*À y≤‖L y‖+∫t in Ó (1:ℝ) y,‖S t‖/t:=by
   have pu:‖S y*(À y:ℂ)‖≤‖L y‖+‖S y*(À y:ℂ)-L y‖:=by
    have:S y*(À y:ℂ)=L y+(S y*(À y:ℂ)-L y):=by ring
    conv_lhs=>rw[this]
    exact a6 _ _
   rw[ê,Ô,Ê gm.le,tO]at pu;have h2:‖∫t in Ó (1:ℝ) y,S t/(t:ℂ)‖≤∫t in Ó (1:ℝ) y,‖S t‖/t:=by
    calc‖∫t in Ó (1:ℝ) y,S t/(t:ℂ)‖≤∫t in Ó (1:ℝ) y,‖S t/(t:ℂ)‖:=ı _
    _=∫t in Ó (1:ℝ) y,‖S t‖/t:=by refine ð ã fun t ht=>?_;rw[lg,Ô,Ê (by linarith[ht.1])]
   linarith
  have tP:=ñ z0 (by positivity:0≤y^2*À y);have G2:‖S y‖*À y/(y^2*À y)=‖S y‖/y^2:=by field_simp[ϓ.ne',gm.ne']
  rw[G2,add_div]at tP;linarith[show(∫t in Ó (1:ℝ) y,‖S t‖/t)/(y^2*À y)=(1/(y^2*À y))*∫t in Ó (1:ℝ) y,‖S t‖/t by ring]
 have Ah:Ð (fun y:ℝ=>‖S y‖/y^2) (Ó (Â 2) x):=by
  refine aM ş (o2.div (ŭ.pow_const 2)).aestronglyMeasurable 1 ?_;filter_upwards[ŝ ã]with y hy;have ϓ:0<y:=è ł hy.1;rw[Ê (by positivity)];calc‖S y‖/y^2≤y/y^2:=by gcongr;exact my y ϓ.le
  _=1/y:=by field_simp[ϓ.ne']
  _≤1:=(ϗ ϓ).2 (by linarith[Ú 2,hy.1])
 have Ai:Ð (fun y:ℝ=>‖L y‖/(y^2*À y)) (Ó (Â 2) x):=by
  refine aM ş (C0.div ((ŭ.pow_const 2).mul eS)).aestronglyMeasurable 1 ?_;filter_upwards[ŝ ã]with y hy;have ϓ:0<y:=è ł hy.1;have si:1≤y:=by linarith[Ú 2,hy.1]
  have gm:0<À y:=by have:=ß ł hy.1;rw[ā]at this;linarith
  rw[Ê (by positivity)];calc‖L y‖/(y^2*À y)≤(y*À y)/(y^2*À y):=by gcongr;exact LL y si
  _=1/y:=by field_simp[ϓ.ne',gm.ne']
  _≤1:=(ϗ ϓ).2 si
 have wd:Ð (fun y:ℝ=>(1/(y^2*À y))*∫t in Ó (1:ℝ) y,‖S t‖/t) (Ó (Â 2) x):=by
  have hm:ao (fun y:ℝ=>∫t in Ó (1:ℝ) y,‖S t‖/t):=by
   have aD:(fun y:ℝ=>∫t in Ó (1:ℝ) y,‖S t‖/t)=fun y=>∫t:ℝ,į {p:ℝ×ℝ|1≤p.2∧p.2≤p.1} (fun p=>‖S p.2‖/p.2) (y,t):=by funext y;rw[←ci ã];refine Ł (Ä fun t=>?_);simp[į,Ŏ]
   rw[aD];have xW:mL {p:ℝ×ℝ|1≤p.2∧p.2≤p.1}:=(t3 ü dj).inter (t3 dj ib);have lG:StronglyMeasurable (Vu fun y t:ℝ=>į {p:ℝ×ℝ|1≤p.2∧p.2≤p.1} (fun p=>‖S p.2‖/p.2) (y,t)):=((o2.comp dj).div dj|>.indicator xW).stronglyMeasurable;exact lG.integral_prod_right.measurable
  refine aM ş (((ü.div ((ŭ.pow_const 2).mul eS)).mul hm)).aestronglyMeasurable x ?_;filter_upwards[ŝ ã]with y hy;have ϓ:0<y:=è ł hy.1;have pw:2≤À y:=by have:=ß ł hy.1;rwa[ā]at this
  have rD:0≤∫t in Ó (1:ℝ) y,‖S t‖/t:=dS ã fun t ht=>by have:0<t:=è gD ht.1;positivity
  rw[Ê (by positivity)];have tL:∫t in Ó (1:ℝ) y,‖S t‖/t≤y:=by
   calc
   ∫t in Ó (1:ℝ) y,‖S t‖/t≤∫_t in Ó (1:ℝ) y,(1:ℝ):=by
    refine ú ?_ (ħ (by simp)) ã fun t ht=>?_;·refine aM ş (o2.div ŭ).aestronglyMeasurable 1 ?_;filter_upwards[ŝ ã]with t ht;rw[Ê (by have:0<t:=è gD ht.1;positivity)];exact(ϗ (è gD ht.1)).2 (my t (by linarith[ht.1]))
    ·exact(ϗ (è gD ht.1)).2 (my t (by linarith[ht.1]))
   _=y-1:=by rw[cN,ğ,Real.volume_real_Icc_of_le (by linarith[Ú 2,hy.1])];ring
   _≤y:=by linarith
  calc(1/(y^2*À y))*∫t in Ó (1:ℝ) y,‖S t‖/t≤(1/(y^2*2))*y:=ĸ (đ (by positivity) (by nlinarith)) tL rD (by positivity)
  _≤x:=by
   have:1≤y:=by linarith[Ú 2,hy.1]
   have:(1/(y^2*2))*y≤1:=by rw[gs,ϗ (by positivity)];nlinarith
   linarith[Ú 4]
 have Q7:∫y in Ó (Â 2) x,‖S y‖/y^2≤(∫y in Ó (Â 2) x,‖L y‖/(y^2*À y))+(∫y in Ó (Â 2) x,(1/(y^2*À y))*∫t in Ó (1:ℝ) y,‖S t‖/t):=by rw[←dT Ai wd];exact ú Ah (Ai.add wd) ã fun y hy=>Gx y hy.1
 have LA:∫y in Ó (Â 2) x,(1/(y^2*À y))*∫t in Ó (1:ℝ) y,‖S t‖/t≤8+(1/2:ℝ)*∫y in Ó (Â 2) x,‖S y‖/y^2:=by
  have tB:∀y∈Ó (Â 2) x,(1/(y^2*À y))*∫t in Ó (1:ℝ) y,‖S t‖/t≤8/y^2+(1/(y^2*À y))*∫t in Ó (Â 2) y,‖S t‖/t:=by
   intro y hy;have ϓ:0<y:=è ł hy.1;have pw:2≤À y:=by have:=ß ł hy.1;rwa[ā]at this
   have hZ:Ó (1:ℝ) y=bs (1:ℝ) (Â 2)∪Ó (Â 2) y:=by
    ext t;simp only[Ŏ,dz,yp];constructor
    ·intro⟨h1,h2⟩;by_cases ht:t<Â 2;·exact Or.inl ⟨h1,ht⟩
     ·exact Or.inr ⟨A'.1 ht,h2⟩
    ·rintro(⟨h1,h2⟩|⟨h1,h2⟩);·exact⟨h1,h2.le.trans hy.1⟩
     ·exact⟨(by linarith[Ú 2]:(1:ℝ)≤Â 2).trans h1,h2⟩
   have kA:jE (bs (1:ℝ) (Â 2)) (Ó (Â 2) y):=by rw[aV];intro t h1 h2;linarith[h1.2,h2.1]
   have tK:∀a b:ℝ,1≤a→Ð (fun t:ℝ=>‖S t‖/t) (Ó a b):=fun a b ha=>by
    refine aM ş (o2.div ŭ).aestronglyMeasurable 1 ?_;filter_upwards[ŝ ã]with t ht;have e0:0<t:=by linarith[ht.1]
    rw[Ê (by positivity)];exact(ϗ e0).2 (my t e0.le)
   rw[hZ,ő kA ã ((tK 1 (Â 2) ϫ).mono_set vf) (tK (Â 2) y (by linarith[Ú 2])),T8];have OR:(1/(y^2*À y))*∫t in bs (1:ℝ) (Â 2),‖S t‖/t≤8/y^2:=by
    have h1:∫t in bs (1:ℝ) (Â 2),‖S t‖/t≤Â 2:=by
     calc∫t in bs (1:ℝ) (Â 2),‖S t‖/t≤∫_t in bs (1:ℝ) (Â 2),(1:ℝ):=by refine ú ((tK 1 (Â 2) ϫ).mono_set vf) (ħ (by simp)) ie fun t ht=>(ϗ (by linarith[ht.1])).2 (my t (by linarith[ht.1]))
     _=Â 2-1:=by rw[cN,ğ,Real.volume_real_Ico_of_le (by linarith[Ú 2])];ring
     _≤Â 2:=by linarith
    have rD:0≤∫t in bs (1:ℝ) (Â 2),‖S t‖/t:=dS ie fun t ht=>bi (ì _) (by linarith[ht.1]);calc(1/(y^2*À y))*∫t in bs (1:ℝ) (Â 2),‖S t‖/t≤(1/(y^2*1))*8:=ĸ (đ (by positivity) (by nlinarith)) (h1.trans CO) rD (by positivity)
    _=8/y^2:=by ring
   linarith
  set K:=Ó (Â 2) x;have d3:mL K:=ã;let F:ℝ×ℝ→ℝ:=fun yt=>if yt.2≤yt.1 then(1/(yt.1^2*À yt.1))*(‖S yt.2‖/yt.2)else 0;have la:ö F ((Þ.restrict K).prod (Þ.restrict K)):=by
   have Cv:ao F:=xs (t3 dj ib) ((ü.div ((ib.pow_const 2).mul (eS.comp ib))).mul ((o2.comp dj).div dj)) ü;refine Rz Cv.aestronglyMeasurable 1 ?_;rw[jp];filter_upwards[ŝ (d3.prod d3)]with yt ME;simp only[F];split_ifs
   ·have ϓ:0<yt.1:=è ł ME.1.1;have e0:0<yt.2:=è ł ME.2.1;have DY:2≤À yt.1:=by have:=ß ł ME.1.1;rwa[ā]at this
    rw[Ê (by positivity)];have h1:1/(yt.1^2*À yt.1)≤1:=by rw[ϗ (by positivity)];nlinarith[Ú 2,ME.1.1]
    have h2:‖S yt.2‖/yt.2≤1:=(ϗ e0).2 (my yt.2 e0.le);nlinarith[bi (ì (S yt.2)) e0.le]
   ·simp
  have ro:∫y in K,(1/(y^2*À y))*∫t in Ó (Â 2) y,‖S t‖/t=∫t in K,(‖S t‖/t)*∫y in Ó t x,1/(y^2*À y):=by
   have Aa:∫y in K,(1/(y^2*À y))*∫t in Ó (Â 2) y,‖S t‖/t=∫y in K,∫t in K,F (y,t):=by refine ð d3 fun y hy=>?_;have ϰ:Ó (Â 2) y⊆K:=fun t ht=>⟨ht.1,ht.2.trans hy.2⟩;rw[←Ù,←fI.2 ϰ,←er ã];refine ð d3 fun t ht=>?_;simp only[F,į,Ŏ,ht.1,h8]
   have N4:∫t in K,(‖S t‖/t)*∫y in Ó t x,1/(y^2*À y)=∫t in K,∫y in K,F (y,t):=by refine ð d3 fun t ht=>?_;have ϰ:Ó t x⊆K:=fun y hy=>⟨ht.1.trans hy.1,hy.2⟩;rw[←Ù,←fI.2 ϰ,←er ã];refine ð d3 fun y hy=>?_;simp only[F,į,Ŏ,hy.2,P2];split_ifs<;>ring
   rw[Aa,N4,ba la]
  have B':∀t∈K,∫y in Ó t x,1/(y^2*À y)≤1/(2*t):=by
   intro t ht;have e0:0<t:=è ł ht.1;have w5:2≤À t:=by have:=ß ł ht.1;rwa[ā]at this
   calc
   ∫y in Ó t x,1/(y^2*À y)≤∫y in Ó t x,(1/2)*y^(-2:ℝ):=by
    refine ú ?_ ?_ ã fun y hy=>?_;·refine aM ş (ü.div ((ŭ.pow_const 2).mul eS)).aestronglyMeasurable 1 ?_;filter_upwards[ŝ ã]with y hy;have ϓ:0<y:=è e0 hy.1;have DY:2≤À y:=w5.trans (ß e0 hy.1);rw[Ê (by positivity),ϗ (by positivity)];nlinarith[Ú 2,ht.1,hy.1]
    ·exact n8 (Ϻ.mul (cF.rpow_const fun y hy=>Or.inl (è e0 hy.1).ne'))
    ·have ϓ:0<y:=è e0 hy.1;have DY:2≤À y:=w5.trans (ß e0 hy.1);rw[Ĳ ϓ.le,cp,show(1/2:ℝ)*(y^2)⁻¹=1/(y^2*2)by ring];exact đ (by positivity) (by nlinarith)
   _=(1/2)*(1/t-1/x):=by rw[Ù,Ű,←î ht.2,ea (Or.inr ⟨by norm_num,fun h=>by rw[ņ ht.2]at h;linarith[h.1]⟩)];norm_num;rw[Ξ,Ξ];ring
   _≤1/(2*t):=by
    have dh:0<x:=ł.trans_le fE;have:0≤1/x:=by positivity
    linarith[show(1/2)*(1/t)=1/(2*t)by ring]
  have HZ:∫y in K,8/y^2≤8:=by
   calc∫y in K,8/y^2=8*∫y in K,y^(-2:ℝ):=by rw[←Ù];refine ð d3 fun y hy=>?_;have ϓ:0<y:=è ł hy.1;rw[Ĳ ϓ.le,cp,aw]
   _=8*(1/Â 2-1/x):=by rw[Ű,←î fE,ea (Or.inr ⟨by norm_num,fun h=>by rw[ņ fE]at h;linarith[h.1]⟩)];norm_num;rw[Ξ,Ξ];ring
   _≤8:=by
    have dh:0<x:=ł.trans_le fE;have h1:1/Â 2≤1:=(ϗ ł).2 (by linarith[Ú 2]);have h2:0≤1/x:=by positivity
    linarith
  have Aj:Ð (fun y:ℝ=>8/y^2) K:=(n8 (Ϻ.div (cF.pow 2) (fun y hy=>(ť (è ł hy.1) 2).ne')));have uQ:Ð (fun y:ℝ=>(1/(y^2*À y))*∫t in Ó (Â 2) y,‖S t‖/t) K:=by refine(la.integral_prod_left).congr ?_;filter_upwards[ŝ d3]with y hy;have ϰ:Ó (Â 2) y⊆K:=fun t ht=>⟨ht.1,ht.2.trans hy.2⟩;symm;rw[←Ù,←fI.2 ϰ,←er ã];refine ð d3 fun t ht=>?_;simp only[F,į,Ŏ,ht.1,h8]
  calc∫y in K,(1/(y^2*À y))*∫t in Ó (1:ℝ) y,‖S t‖/t≤∫y in K,(8/y^2+(1/(y^2*À y))*∫t in Ó (Â 2) y,‖S t‖/t):=ú wd (Aj.add uQ) d3 tB
  _=(∫y in K,8/y^2)+∫t in K,(‖S t‖/t)*∫y in Ó t x,1/(y^2*À y):=by rw[dT Aj uQ,ro]
  _≤8+∫t in K,(1/2:ℝ)*(‖S t‖/t^2):=by
   refine add_le_add HZ (ú ?_ (Ah.const_mul _) d3 fun t ht=>?_);·refine(la.integral_prod_right).congr ?_;filter_upwards[ŝ d3]with t ht;have ϰ:Ó t x⊆K:=fun y hy=>⟨ht.1.trans hy.1,hy.2⟩;symm;rw[←Ù,←fI.2 ϰ,←er ã];refine ð d3 fun y hy=>?_;simp only[F,į,Ŏ,hy.2,P2];split_ifs<;>ring
   ·have e0:0<t:=è ł ht.1;calc(‖S t‖/t)*∫y in Ó t x,1/(y^2*À y)≤(‖S t‖/t)*(1/(2*t)):=Å (B' t ht) (by positivity)
    _=(1/2:ℝ)*(‖S t‖/t^2):=by ring
  _=8+(1/2:ℝ)*∫y in K,‖S y‖/y^2:=by rw[Ù]
 linarith
lemma aj(α:ℝ)(b_:0<α)(tu:α≤1):ë (fun n:ℕ=>if 1≤n then(n:ℝ)^(-(1+α))else 0)∧(∑' n:ℕ,if 1≤n then(n:ℝ)^(-(1+α))else 0)≤2/α:=by
 have JU:ë (fun n:ℕ=>(n:ℝ)^(-(1+α))):=by have:=jL.2 (by linarith:1<1+α);simpa[Ĳ (Č _)]using this
 have sW:ë (fun n:ℕ=>if 1≤n then(n:ℝ)^(-(1+α))else 0):=JU.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun n=>by split_ifs<;>[exact ϫ;positivity]);refine⟨sW,?_⟩;have zV:∀N:ℕ,1≤N→∑n∈Ã 1 N,(n:ℝ)^(-(1+α))≤1+1/α:=by
  intro N hN;have bh:∑n∈Ã 1 N,(n:ℝ)^(-(1+α))=1+∑n∈Ã 2 N,(n:ℝ)^(-(1+α)):=by
   have hI:Ã 1 N=insert 1 (Ã 2 N):=by ext k;simp only[Ç,ė];omega
   rw[hI,Ğ (by simp only[Ç];omega)];simp
  rw[bh];have uF:∀n:ℕ,2≤n→(n:ℝ)^(-(1+α))≤(((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α))/α:=by
   intro n hn;have Ć:(0:ℝ)<(n:ℝ):=by positivity
   have eH:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
   have dt:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[eO (by omega:1≤n),ϔ]
   have hint:∫t in((n-1:ℕ):ℝ)..(n:ℝ),t^(-(1+α))=(((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α))/α:=by
    rw[ea (Or.inr ⟨by linarith,fun h=>by rw[ņ (by rw[dt];linarith)]at h;linarith[h.1]⟩)];have aD:-(1+α)+1=-α:=by ring
    rw[aD];ring
   rw[←hint];have DV:∫_t in((n-1:ℕ):ℝ)..(n:ℝ),(n:ℝ)^(-(1+α))≤∫t in((n-1:ℕ):ℝ)..(n:ℝ),t^(-(1+α)):=by
    refine dW (by rw[dt];linarith) fZ ?_ fun t ht=>?_
    ·exact(cF.rpow_const fun t ht=>Or.inl (by
      have:((n-1:ℕ):ℝ)≤t:=by rw[ņ (by rw[dt];linarith)]at ht;exact ht.1
      change t≠0;linarith)).intervalIntegrable
    ·exact jm (è eH ht.1) ht.2 (by linarith)
   rw[bN,ğ,show(n:ℝ)-((n-1:ℕ):ℝ)=1 by rw[dt];ring,ŀ]at DV;exact DV
  have uE:∑n∈Ã 2 N,(n:ℝ)^(-(1+α))≤1/α:=by
   calc∑n∈Ã 2 N,(n:ℝ)^(-(1+α))≤∑n∈Ã 2 N,((((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α))/α):=Ò fun n hn=>uF n (Ç.mp hn).1
   _=(1/α)*∑n∈Ã 2 N,(((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α)):=by rw[à];refine É rfl fun n _=>by ring
   _=(1/α)*(1-(N:ℝ)^(-α)):=by
    congr 1;have vZ:∀k:ℕ,1≤k→∑n∈Ã 2 k,(((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α))=1-(k:ℝ)^(-α):=by
     intro k hk;induction k with
     |zero=>omega
     |succ j ih=>
      by_cases hj:j=0;·subst hj;simp
      ·have hI:Ã 2 (j+1)=insert (j+1) (Ã 2 j):=by ext r;simp only[Ç,ė];omega
       rw[hI,Ğ (by simp only[Ç];omega),ih (by omega)];simp only[dp];ring
    exact vZ N hN
   _≤1/α:=by
    have:0≤(N:ℝ)^(-α):=by positivity
    nlinarith[Vc.2 b_]
  linarith
 have h1:(∑' n:ℕ,if 1≤n then(n:ℝ)^(-(1+α))else 0)≤1+1/α:=by
  refine sW.tsum_le_of_sum_range_le fun M=>?_;calc∑n∈õ M,(if 1≤n then(n:ℝ)^(-(1+α))else 0)≤∑n∈Ã 1 (max M 1),(n:ℝ)^(-(1+α)):=by rw[←ď];refine Õ ?_ (fun _ _ _=>by positivity);intro n hn;simp only[Æ,ċ,Ç]at hn⊢;omega
  _≤1+1/α:=zV (max M 1) (aA M 1)
 have Rg:1≤1/α:=(jc b_).2 tu;linarith[show(2:ℝ)/α=1/α+1/α by ring]
set_option maxHeartbeats 800000 in lemma gc(x:ℝ)(hx:Â 16≤x):let aI:=(Ã 5 ⌊x⌋₊).filter Ü;(ë (fun n:ℕ=>if Î aI n then(1:ℝ)/(n:ℝ)else 0)∧(∑' n:ℕ,if Î aI n then(1:ℝ)/(n:ℝ)else 0)≤Â 24*À x)∧(∀α:ℝ,0<α→α≤1→ë (fun n:ℕ=>if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)∧(∑' n:ℕ,if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)≤64*Â 24*(min (À x) (1/α))^3):=by
 have dh:0<x:=è (Ý 16) hx;have z8:16≤À x:=by have:=ß (Ý 16) hx;rwa[ā]at this
 have Pc:3≤⌊x⌋₊:=aW (by norm_num;linarith[Ú 16]);set aI:=(Ã 5 ⌊x⌋₊).filter Ü;have af:∀p∈aI,Ü p:=fun p hp=>(Æ.mp hp).2;have go:∀p∈aI,5≤p:=fun p hp=>(Ç.mp (Æ.mp hp).1).1;have s7:=bw aI af (fun n=>((1/(n:ℝ):ℝ):ℂ)) (by simp) (fun m n _=>by push_cast;ring) (fun p hp=>by
  have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
  have h1:(fun k:ℕ=>‖((1/((p^k:ℕ):ℝ):ℝ):ℂ)‖)=fun k=>(1/(p:ℝ))^k:=by funext k;rw[Ô,Ê (by positivity),Ϣ,š]
  rw[h1];exact Ā (by positivity) (by rw[Ŋ ĕ];exact_mod_cast(af p hp).one_lt));have o1:ë (fun n:ℕ=>if Î aI n then(1:ℝ)/(n:ℝ)else 0):=by refine s7.1.congr fun n=>?_;split_ifs<;>simp[Ô,Ê (by positivity:(0:ℝ)≤1/(n:ℝ))]
 have tT:(∑' n:ℕ,if Î aI n then(1:ℝ)/(n:ℝ)else 0)≤Â 24*À x:=by
  have zN:((∏p∈aI,(1-1/(p:ℝ))⁻¹:ℝ):ℂ)=((∑' n:ℕ,if Î aI n then(1:ℝ)/(n:ℝ)else 0:ℝ):ℂ):=by
   rw[Complex.ofReal_prod,vv];have h1:∀p∈aI,(((1-1/(p:ℝ))⁻¹:ℝ):ℂ)=∑' k:ℕ,((1/((p^k:ℕ):ℝ):ℝ):ℂ):=by
    intro p hp;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
    have zH:1/(p:ℝ)<1:=by rw[Ŋ ĕ];exact_mod_cast(af p hp).one_lt
    rw[←av (by positivity) zH,vv];refine dP fun k=>by simp[š]
   rw[aN rfl h1,s7.2];refine dP fun n=>by split_ifs<;>simp
  have zG:∑' n:ℕ,(if Î aI n then(1:ℝ)/(n:ℝ)else 0)=∏p∈aI,(1-1/(p:ℝ))⁻¹:=(Complex.ofReal_injective zN).symm;rw[zG];have uT:∀p∈aI,(1-1/(p:ℝ))⁻¹≤Â (1/(p:ℝ)+2/(p:ℝ)^2):=by
   intro p hp;have yF:(5:ℝ)≤(p:ℝ):=by exact_mod_cast go p hp
   have cV:(1-1/(p:ℝ))⁻¹=1+1/((p:ℝ)-1):=by field_simp[(by linarith:(p:ℝ)≠0),(by linarith:(p:ℝ)-1≠0)];ring
   rw[cV];have gZ:1/((p:ℝ)-1)≤1/(p:ℝ)+2/(p:ℝ)^2:=by rw[div_add_div _ _ (by linarith) (by positivity),ģ (by linarith) (by positivity)];nlinarith
   have jW:=Ú (1/(p:ℝ)+2/(p:ℝ)^2);linarith
  calc
  ∏p∈aI,(1-1/(p:ℝ))⁻¹≤∏p∈aI,Â (1/(p:ℝ)+2/(p:ℝ)^2):=Ϛ (fun p hp=>by
   have yF:(5:ℝ)≤(p:ℝ):=by exact_mod_cast go p hp
   have:1/(p:ℝ)<1:=by rw[Ŋ (by linarith)];linarith
   exact gu.2 (by linarith)) uT
  _=Â (∑p∈aI,(1/(p:ℝ)+2/(p:ℝ)^2)):=(vi _ _).symm
  _≤Â (À (À x)+24):=by
   refine þ.2 ?_;rw[Ŕ];have h1:∑p∈aI,(1:ℝ)/(p:ℝ)≤À (À x)+20:=by
    have ϰ:aI⊆(Ã 1 ⌊x⌋₊).filter Ü:=fun p hp=>by simp only[aI,Æ,Ç]at hp⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
    have ha:=Õ (f:=fun p:ℕ=>(1:ℝ)/(p:ℝ)) ϰ (fun _ _ _=>by positivity);have hb:=eG ⌊x⌋₊ Pc;have hc:À (À (⌊x⌋₊:ℝ))≤À (À x):=ß (Ŧ (by exact_mod_cast(by omega:1<⌊x⌋₊))) (ß (by exact_mod_cast(by omega:0<⌊x⌋₊)) (Ċ dh.le));linarith
   have h2:∑p∈aI,2/(p:ℝ)^2≤4:=by
    have ϰ:aI⊆Ã 2 ⌊x⌋₊:=fun p hp=>by simp only[aI,Æ,Ç]at hp⊢;omega
    have QJ:∑p∈aI,2/(p:ℝ)^2≤2*∑n∈Ã 2 ⌊x⌋₊,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
     rw[à];refine(Õ ϰ (fun _ _ _=>by positivity)).trans (Ò fun n hn=>?_);have s1:2≤n:=(Ç.mp hn).1;have Ć:(0:ℝ)<(n:ℝ):=by positivity
     have eH:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
     have dt:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[eO (by omega:1≤n),ϔ]
     have jG:1/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ)):=by field_simp[Ć.ne',eH.ne'];linarith[dt]
     rw[jG,jA];exact ą (by norm_num) (kI eH Ć) (by rw[dt];nlinarith)
    have vZ:∑n∈Ã 2 ⌊x⌋₊,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))≤1:=by
     have h:∀k:ℕ,1≤k→∑n∈Ã 2 k,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))=1-1/(k:ℝ):=by
      intro k hk;induction k with
      |zero=>omega
      |succ j ih=>
       by_cases hj:j=0;·subst hj;simp
       ·have hI:Ã 2 (j+1)=insert (j+1) (Ã 2 j):=by ext r;simp only[Ç,ė];omega
        rw[hI,Ğ (by simp only[Ç];omega),ih (by omega)];simp only[dp];ring
     rw[h ⌊x⌋₊ (by omega)];linarith[show(0:ℝ)≤1/(⌊x⌋₊:ℝ)by positivity]
    linarith
   linarith
  _=Â 24*À x:=by rw[ě,Ϸ (by linarith)];ring
 refine⟨⟨o1,tT⟩,fun α b_ tu=>?_⟩;by_cases nq:1/À x≤α
 ·have GQ:min (À x) (1/α)=1/α:=fi (by rw[Ņ b_];have:=(Ņ (by linarith)).1 nq;linarith);rw[GQ];rcases aj α b_ tu with⟨wX,Ad⟩;have p5:∀n:ℕ,(if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)≤(4/α^2)*(if 1≤n then(n:ℝ)^(-(1+α))else 0):=fun n=>by
   split_ifs with es s1
   ·have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast es.1
    have bU:0≤À (n:ℝ):=ä (by exact_mod_cast es.1);have h1:(α/2)*À (n:ℝ)≤Â ((α/2)*À (n:ℝ)):=by linarith[Ú ((α/2)*À (n:ℝ))]
    have iW:(α^2/4)*(À (n:ℝ))^2≤(n:ℝ)^α:=by
     have Lb:(Â ((α/2)*À (n:ℝ)))^2=(n:ℝ)^α:=by rw[sq,←ě,Ė Ć];congr 1;ring
     have rD:0≤(α/2)*À (n:ℝ):=by positivity
     calc(α^2/4)*(À (n:ℝ))^2=((α/2)*À (n:ℝ))^2:=by ring
     _≤(Â ((α/2)*À (n:ℝ)))^2:=ι (by linarith[Ý ((α/2)*À (n:ℝ))]) h1
     _=(n:ℝ)^α:=Lb
    have bh:(n:ℝ)^(1+2*α)=(n:ℝ)^α*(n:ℝ)^(1+α):=by rw[←Ω Ć];congr 1;ring
    rw[bh,Ĳ Ć.le,Ņ (by positivity)];have CU:(n:ℝ)^(1+α)*((n:ℝ)^(1+α))⁻¹=1:=ia (ϑ Ć _).ne';have cV:(4/α^2)*((n:ℝ)^(1+α))⁻¹*((n:ℝ)^α*(n:ℝ)^(1+α))=(4/α^2)*(n:ℝ)^α:=by
     calc(4/α^2)*((n:ℝ)^(1+α))⁻¹*((n:ℝ)^α*(n:ℝ)^(1+α))=(4/α^2)*(n:ℝ)^α*((n:ℝ)^(1+α)*((n:ℝ)^(1+α))⁻¹):=by ring
     _=(4/α^2)*(n:ℝ)^α:=by rw[CU,ϳ]
    rw[cV];have bv:=Å iW (by positivity:0≤4/α^2);have DO:(4/α^2)*((α^2/4)*(À (n:ℝ))^2)=(À (n:ℝ))^2:=by field_simp[b_.ne']
    linarith
   ·exact absurd es.1 s1
   ·positivity
   ·positivity
  have uG:ë (fun n:ℕ=>if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0):=(wX.mul_left (4/α^2)).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) p5;refine⟨uG,?_⟩;calc∑' n:ℕ,(if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)≤∑' n:ℕ,(4/α^2)*(if 1≤n then(n:ℝ)^(-(1+α))else 0):=uG.tsum_le_tsum p5 (wX.mul_left _)
  _=(4/α^2)*∑' n:ℕ,(if 1≤n then(n:ℝ)^(-(1+α))else 0):=Ś
  _≤(4/α^2)*(2/α):=Å Ad (by positivity)
  _=8*(1/α)^3:=by rw[š];ring
  _≤64*Â 24*(1/α)^3:=by
   have:(1:ℝ)≤Â 24:=sk (by norm_num);have:0≤(1/α)^3:=by positivity
   nlinarith
 ·push_neg at nq;have GQ:min (À x) (1/α)=À x:=gE (by rw[ń b_];have:=(qO (by linarith)).1 nq;linarith);rw[GQ];have D0:=ca aI af (fun n=>((1/(n:ℝ):ℝ):ℂ)) (by simp) (fun m n _=>by push_cast;ring) (fun p hp=>by
   have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
   have h1:(fun k:ℕ=>‖((1/((p^k:ℕ):ℝ):ℝ):ℂ)‖)=fun k=>(1/(p:ℝ))^k:=by funext k;rw[Ô,Ê (by positivity),Ϣ,š]
   rw[h1];exact Ā (by positivity) (by rw[Ŋ ĕ];exact_mod_cast(af p hp).one_lt)) (fun p hp=>by
   have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
   have yF:(5:ℝ)≤(p:ℝ):=by exact_mod_cast go p hp
   have LW:ë (fun k:ℕ=>(2*À (p:ℝ))*(2/(p:ℝ))^k):=(Ā (by positivity) (by rw[Ŋ ĕ];linarith)).mul_left _;refine LW.of_nonneg_of_le (fun _=>by have:0≤À (p:ℝ):=ä (by linarith);positivity) fun k=>?_;rw[Ô,Ê (by positivity),Ϣ];have np:(k:ℝ)≤2*(2:ℝ)^k:=by exact_mod_cast(show k≤2*2^k by linarith[cS (n:=k)])
   have bU:0≤À (p:ℝ):=ä (by linarith);calc(k:ℝ)*À (p:ℝ)*(1/(p:ℝ)^k)≤(2*(2:ℝ)^k)*À (p:ℝ)*(1/(p:ℝ)^k):=by gcongr
   _=(2*À (p:ℝ))*(2/(p:ℝ))^k:=by rw[fl];ring) (fun p hp=>by
   have h:=(kC p (af p hp) (go p hp) (fun _=>1) rfl (fun _=>by simp) 1 (by simp)).1;have aD:(∑' k:ℕ,((1/((p^k:ℕ):ℝ):ℝ):ℂ))=∑' k:ℕ,(1:ℂ)*((p:ℝ):ℂ)^(-(k:ℂ)*1):=by refine dP fun k=>?_;rw[ŀ,ϳ,d5,Complex.cpow_natCast];push_cast;rw[aS]
   rw[aD];exact h_.1 (by linarith));have iX:ë (fun n:ℕ=>if Î aI n then(À (n:ℝ))^2/(n:ℝ)else 0)∧(∑' n:ℕ,if Î aI n then(À (n:ℝ))^2/(n:ℝ)else 0)≤64*Â 24*(À x)^3:=by
   suffices∀Q:Finset ℕ,(∀p∈Q,Ü p∧5≤p)→ë (fun n:ℕ=>if Î Q n then(1:ℝ)/(n:ℝ)else 0)∧ë (fun n:ℕ=>if Î Q n then À (n:ℝ)/(n:ℝ)else 0)∧ë (fun n:ℕ=>if Î Q n then(À (n:ℝ))^2/(n:ℝ)else 0)∧(∑' n:ℕ,if Î Q n then(1:ℝ)/(n:ℝ)else 0)=∏p∈Q,(1-1/(p:ℝ))⁻¹∧(∑' n:ℕ,if Î Q n then À (n:ℝ)/(n:ℝ)else 0)≤(∏p∈Q,(1-1/(p:ℝ))⁻¹)*∑p∈Q,2*À (p:ℝ)/(p:ℝ)∧(∑' n:ℕ,if Î Q n then(À (n:ℝ))^2/(n:ℝ)else 0)≤(∏p∈Q,(1-1/(p:ℝ))⁻¹)*((∑p∈Q,2*À (p:ℝ)/(p:ℝ))^2+∑p∈Q,4*(À (p:ℝ))^2/(p:ℝ))by
    rcases this aI (fun p hp=>⟨af p hp,go p hp⟩)with⟨_,_,J0,AN,_,Hy⟩;refine⟨J0,Hy.trans ?_⟩;have rx:∏p∈aI,(1-1/(p:ℝ))⁻¹≤Â 24*À x:=by rw[←AN];exact tT
    have hS1:∑p∈aI,2*À (p:ℝ)/(p:ℝ)≤4*À x:=by
     have ϰ:aI⊆(Ã 1 ⌊x⌋₊).filter Ü:=fun p hp=>by simp only[aI,Æ,Ç]at hp⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
     have h1:∑p∈aI,À (p:ℝ)/(p:ℝ)≤À x+4:=by refine(Õ ϰ (fun p hp _=>by have:0≤À (p:ℝ):=ä (by exact_mod_cast(Æ.mp hp).2.one_le);positivity)).trans ((cu ⌊x⌋₊ (by omega)).trans ?_);linarith[ß (by exact_mod_cast(by omega:0<⌊x⌋₊)) (Ċ dh.le)]
     have cV:∑p∈aI,2*À (p:ℝ)/(p:ℝ)=2*∑p∈aI,À (p:ℝ)/(p:ℝ):=by rw[à];refine É rfl fun p _=>by ring
     rw[cV];linarith
    have hS2:∑p∈aI,4*(À (p:ℝ))^2/(p:ℝ)≤8*(À x)^2:=by
     calc
     ∑p∈aI,4*(À (p:ℝ))^2/(p:ℝ)≤∑p∈aI,(2*À x)*(2*À (p:ℝ)/(p:ℝ)):=by
      refine Ò fun p hp=>?_;have ĭ:=af p hp;have b':0≤À (p:ℝ):=ä (by exact_mod_cast ĭ.one_le);have KE:À (p:ℝ)≤À x:=ß (by exact_mod_cast ĭ.pos) ((ϟ.2 (Ç.mp (Æ.mp hp).1).2).trans (Ċ dh.le));have cV:(2*À x)*(2*À (p:ℝ)/(p:ℝ))=4*À x*À (p:ℝ)/(p:ℝ):=by ring
      have DO:4*(À (p:ℝ))^2/(p:ℝ)=4*À (p:ℝ)*À (p:ℝ)/(p:ℝ):=by ring
      rw[cV,DO];gcongr
     _=(2*À x)*∑p∈aI,2*À (p:ℝ)/(p:ℝ):=by rw[←à]
     _≤(2*À x)*(4*À x):=Å hS1 (by linarith)
     _=8*(À x)^2:=by ring
    have wU:0≤(∑p∈aI,2*À (p:ℝ)/(p:ℝ))^2+∑p∈aI,4*(À (p:ℝ))^2/(p:ℝ):=Io (ÿ _) (ĝ fun p hp=>by have:0≤À (p:ℝ):=ä (by exact_mod_cast(af p hp).one_le);positivity);have wq:0≤∑p∈aI,2*À (p:ℝ)/(p:ℝ):=ĝ fun p hp=>by have:0≤À (p:ℝ):=ä (by exact_mod_cast(af p hp).one_le);positivity
    have Ss:(∑p∈aI,2*À (p:ℝ)/(p:ℝ))^2≤(4*À x)^2:=ι (by linarith) hS1;calc(∏p∈aI,(1-1/(p:ℝ))⁻¹)*((∑p∈aI,2*À (p:ℝ)/(p:ℝ))^2+∑p∈aI,4*(À (p:ℝ))^2/(p:ℝ))≤(Â 24*À x)*(24*(À x)^2):=ĸ rx (by linarith) wU (by positivity)
    _=24*Â 24*(À x)^3:=by ring
    _≤64*Â 24*(À x)^3:=by
     have:0≤Â 24*(À x)^3:=by positivity
     nlinarith
   intro Q hQ;induction Q using nw with
   |empty=>
    have h0:(fun n:ℕ=>if Î ∅ n then(1:ℝ)/(n:ℝ)else 0)=fun n=>if n=1 then 1 else 0:=by
     funext n;by_cases hn:Î ∅ n;·rw[ę]at hn;subst hn;simp[ę]
     ·simp[hn,(ę n).not.1 hn]
    have h1:(fun n:ℕ=>if Î ∅ n then À (n:ℝ)/(n:ℝ)else 0)=fun _=>0:=by
     funext n;by_cases hn:Î ∅ n;·rw[ę]at hn;subst hn;simp[ę]
     ·simp[hn]
    have h2:(fun n:ℕ=>if Î ∅ n then(À (n:ℝ))^2/(n:ℝ)else 0)=fun _=>0:=by
     funext n;by_cases hn:Î ∅ n;·rw[ę]at hn;subst hn;simp[ę]
     ·simp[hn]
    rw[h0,h1,h2];refine⟨ww (s:={1}) (fun n hn=>by simp[bc.not.1 hn]),Ro,Ro,by simp,by simp,by simp⟩
   |insert p Q cx ih=>
    rcases hQ p (Ť p Q)with⟨ĭ,yF⟩;have s0:(5:ℝ)≤(p:ℝ):=by exact_mod_cast yF
    have ĕ:(0:ℝ)<(p:ℝ):=by linarith
    have b':0≤À (p:ℝ):=ä (by linarith);rcases ih (fun q hq=>hQ q (Ĩ hq))with⟨DL,oa,J0,AN,Lx,Hy⟩;have tx:ë (fun k:ℕ=>(1/(p:ℝ))^k):=Ā (by positivity) (by rw[Ŋ ĕ];linarith);have tv:∑' k:ℕ,(1/(p:ℝ))^k=(1-1/(p:ℝ))⁻¹:=av (by positivity) (by rw[Ŋ ĕ];linarith);have qI:ë (fun k:ℕ=>((k:ℝ)^2)*(1/(p:ℝ))^k):=by
     have k6:ë (fun k:ℕ=>(4:ℝ)*(2/(p:ℝ))^k):=(Ā (by positivity) (by rw[Ŋ ĕ];linarith)).mul_left _;refine k6.of_nonneg_of_le (fun _=>by positivity) fun k=>?_;have OI:(k:ℝ)^2≤4*(2:ℝ)^k:=by
      have z3:k^2≤4*2^k:=by
       induction k with
       |zero=>norm_num
       |succ m ih=>
        by_cases hm:m≤2;·interval_cases m<;>norm_num
        ·rw[pP 2 m];have w4:=cS (n:=m);have iW:(m+1)^2=m^2+2*m+1:=by ring
         omega
      exact_mod_cast z3
     calc(k:ℝ)^2*(1/(p:ℝ))^k≤(4*(2:ℝ)^k)*(1/(p:ℝ))^k:=by gcongr
     _=4*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[az];ring
     _=4*(2/(p:ℝ))^k:=by congr 2;ring
    have qJ:ë (fun k:ℕ=>(k:ℝ)*(1/(p:ℝ))^k):=qI.of_nonneg_of_le (fun _=>by positivity) fun k=>by
     by_cases hk:k=0;·subst hk;simp
     ·have CE:(1:ℝ)≤(k:ℝ):=by exact_mod_cast(by omega:1≤k)
      have gZ:(k:ℝ)≤(k:ℝ)^2:=by nlinarith
      exact Ï gZ (by positivity)
    have wT:∑' k:ℕ,(k:ℝ)*(1/(p:ℝ))^k≤(1-1/(p:ℝ))⁻¹*(2/(p:ℝ)):=by
     rw[qJ.tsum_eq_zero_add,((e5 1).2 qJ).tsum_eq_zero_add];simp only[pf,ă,h7,ϔ,ŀ,va];have ly:=(dH (p:ℝ) s0).2;have ru:(∑' k:ℕ,((k+1+1:ℕ):ℝ)*(1/(p:ℝ))^(k+1+1))≤4/(p:ℝ)^2:=by simpa only[gH]using ly
     have Ae:(1:ℝ)≤(1-1/(p:ℝ))⁻¹:=(Rp (by rw[u',Ŋ ĕ];linarith)).2 (by linarith[show(0:ℝ)≤1/(p:ℝ)by positivity]);have U2:4/(p:ℝ)^2≤1/(p:ℝ):=by rw[ģ (d_ ĕ) ĕ];nlinarith
     have:1/(p:ℝ)+4/(p:ℝ)^2≤2/(p:ℝ):=by linarith[show 2/(p:ℝ)=1/(p:ℝ)+1/(p:ℝ)by ring]
     nlinarith[show(0:ℝ)≤2/(p:ℝ)by positivity]
    have B8:∑' k:ℕ,(k:ℝ)^2*(1/(p:ℝ))^k≤(1-1/(p:ℝ))⁻¹*(4/(p:ℝ)):=by
     rw[qI.tsum_eq_zero_add,((e5 1).2 qI).tsum_eq_zero_add];simp only[pf,De (by norm_num:2≠0),ă,h7,ϔ,vb,ŀ,va];have Gd:∑' k:ℕ,((k+2:ℕ):ℝ)^2*(1/(p:ℝ))^(k+2)≤3/(p:ℝ):=by
      have o4:2/(p:ℝ)<1:=by rw[Ŋ ĕ];linarith
      have k6:ë (fun k:ℕ=>(5/(p:ℝ)^2)*(2/(p:ℝ))^k):=(Ā (by positivity) o4).mul_left _;have gZ:∀k:ℕ,((k+2:ℕ):ℝ)^2*(1/(p:ℝ))^(k+2)≤(5/(p:ℝ)^2)*(2/(p:ℝ))^k:=fun k=>by
       have z3:(k+2)^2≤5*2^k:=by
        induction k with
        |zero=>norm_num
        |succ m ih=>
         by_cases hm:m≤2;·interval_cases m<;>norm_num
         ·rw[pP 2 m];have w4:=cS (n:=m);have iW:(m+1+2)^2=(m+2)^2+2*m+5:=by ring
          omega
       have OI:((k+2:ℕ):ℝ)^2≤5*(2:ℝ)^k:=by exact_mod_cast z3
       have lH:(1/(p:ℝ))^(k+2)=(1/(p:ℝ)^2)*(1/(p:ℝ))^k:=by rw[nY,š];ring
       rw[lH];calc((k+2:ℕ):ℝ)^2*((1/(p:ℝ)^2)*(1/(p:ℝ))^k)≤(5*(2:ℝ)^k)*((1/(p:ℝ)^2)*(1/(p:ℝ))^k):=by gcongr
       _=(5/(p:ℝ)^2)*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[az];ring
       _=(5/(p:ℝ)^2)*(2/(p:ℝ))^k:=by congr 2;ring
      have v1:ë (fun k:ℕ=>((k+2:ℕ):ℝ)^2*(1/(p:ℝ))^(k+2)):=k6.of_nonneg_of_le (fun _=>by positivity) gZ;calc∑' k:ℕ,((k+2:ℕ):ℝ)^2*(1/(p:ℝ))^(k+2)≤∑' k:ℕ,(5/(p:ℝ)^2)*(2/(p:ℝ))^k:=v1.tsum_le_tsum gZ k6
      _=(5/(p:ℝ)^2)*(1-2/(p:ℝ))⁻¹:=by rw[Ś,av (by positivity) o4]
      _≤(5/(p:ℝ)^2)*2:=by
       have k5:(1-2/(p:ℝ))⁻¹≤2:=by
        have:2/(p:ℝ)≤2/5:=by rw[ģ ĕ (by norm_num)];linarith
        rw[li (by linarith) (by norm_num)];linarith
       exact Å k5 (by positivity)
      _=10/(p:ℝ)^2:=by ring
      _≤3/(p:ℝ):=by rw[ģ (d_ ĕ) ĕ];nlinarith
     have Ae:(1:ℝ)≤(1-1/(p:ℝ))⁻¹:=(Rp (by rw[u',Ŋ ĕ];linarith)).2 (by linarith[show(0:ℝ)≤1/(p:ℝ)by positivity]);have ru:(∑' k:ℕ,((k+1+1:ℕ):ℝ)^2*(1/(p:ℝ))^(k+1+1))≤3/(p:ℝ):=by simpa only[gH]using Gd
     nlinarith[show 1/(p:ℝ)+3/(p:ℝ)=4/(p:ℝ)by ring,show(0:ℝ)≤4/(p:ℝ)by positivity]
    let e:ℕ→ℕ×ℕ:=fun n=>(n.factorization p,n/p^(n.factorization p));have rI:iD e:=by intro xC xB aD;simp only[e,j2]at aD;rw[←ĉ (bx xC p),←ĉ (bx xB p),aD.2,aD.1]
    have iZ:∀n:ℕ,Î (insert p Q) n→Î Q (n/p^(n.factorization p))∧p^(n.factorization p)*(n/p^(n.factorization p))=n:=by
     intro n hn;have ms:n≠0:=é.1 hn.1;have ix:p^(n.factorization p)∣n:=bx n p;have bv:p^(n.factorization p)*(n/p^(n.factorization p))=n:=ĉ ix;have yH:1≤n/p^(n.factorization p):=fN (ũ hn.1 ix) (ť ĭ.pos _);have ky:¬p∣n/p^(n.factorization p):=n4 ĭ ms;refine⟨⟨yH,fun q hq=>?_⟩,bv⟩;have cQ:=ù hq;have Hk:n/p^n.factorization p∣n:=⟨p^n.factorization p,by rw[ak];exact bv.symm⟩;have Hj:q∣n:=(Ĉ hq).trans Hk;have rv:=hn.2 q (Ă.2 ⟨cQ,Hj,ms⟩);rcases ė.1 rv with rfl|MP;·exact absurd (Ĉ hq) ky
     ·exact MP
    have p8:∀(f:ℕ→ℝ)(g:ℕ→ℝ),(∀k,0≤f k)→(∀m,0≤g m)→ë f→ë (fun m=>if Î Q m then g m else 0)→ë (fun n:ℕ=>if Î (insert p Q) n then f (n.factorization p)*g (n/p^(n.factorization p))else 0)∧(∑' n:ℕ,if Î (insert p Q) n then f (n.factorization p)*g (n/p^(n.factorization p))else 0)=(∑' k:ℕ,f k)*(∑' m:ℕ,if Î Q m then g m else 0):=by
     intro f g At uR K9 K1;have w0:ë (fun km:ℕ×ℕ=>f km.1*(if Î Q km.2 then g km.2 else 0)):=K9.mul_of_nonneg K1 (fun k=>At k) (fun m=>by dsimp only;split_ifs<;>[exact uR m;exact ϫ]);have Gq:ë (fun n:ℕ=>if Î (insert p Q) n then f (n.factorization p)*g (n/p^(n.factorization p))else 0):=by
      refine(w0.comp_injective rI).of_nonneg_of_le (fun n=>by split_ifs<;>[exact Ř (At _) (uR _);exact ϫ]) fun n=>?_;by_cases hn:Î (insert p Q) n;·rcases iZ n hn with⟨ϻ,_⟩;simp[e,hn,ϻ]
      ·simp only[bn,e,κ hn];split_ifs<;>[exact Ř (At _) (uR _);simp]
     refine⟨Gq,?_⟩;rw[fo K9 K1 w0];refine kH (fun km=>p^km.1.1*km.1.2) ?_ ?_ ?_
     ·rintro⟨⟨k₁,m₁⟩,hW⟩⟨⟨k₂,m₂⟩,h₂⟩aD;have dN:Î Q m₁:=by by_contra h;simp[h]at hW
      have dM:Î Q m₂:=by by_contra h;simp[h]at h₂
      have mr:¬p∣m₁:=fun h=>cx (dN.2 p (Ă.2 ⟨ĭ,h,é.1 dN.1⟩));have mq:¬p∣m₂:=fun h=>cx (dM.2 p (Ă.2 ⟨ĭ,h,é.1 dM.1⟩));dsimp only at aD;have p9:k₁=k₂:=by
       have K':(p^k₁*m₁).factorization p=k₁:=by rw[a5 (ť ĭ.pos _).ne' (é.1 dN.1),cd,ĭ.factorization_pow,ţ,œ mr,ax]
       have D6:(p^k₂*m₂).factorization p=k₂:=by rw[a5 (ť ĭ.pos _).ne' (é.1 dM.1),cd,ĭ.factorization_pow,ţ,œ mq,ax]
       rw[←K',←D6,aD]
      exact Subtype.ext (Prod.ext p9 (eU (ť ĭ.pos k₁) (p9▸aD)))
     ·intro n hn;simp only[Θ,lS,fk]at hn;have uK:Î (insert p Q) n:=by by_contra h;exact hn (fun h'=>absurd h' h)
      rcases iZ n uK with⟨ϻ,bv⟩;refine⟨⟨(n.factorization p,n/p^(n.factorization p)),?_⟩,bv⟩;simp only[Θ,lS,ŉ ϻ];intro oS;exact hn (fun _=>oS)
     ·rintro⟨⟨k,m⟩,II⟩;have ϻ:Î Q m:=by by_contra h;simp[h]at II
      have ky:¬p∣m:=fun h=>cx (ϻ.2 p (Ă.2 ⟨ĭ,h,é.1 ϻ.1⟩));have rA:Î (insert p Q) (p^k*m):=by
       refine⟨kR (ť ĭ.pos k) ϻ.1,fun q hq=>?_⟩;have cQ:=ù hq;rcases cQ.dvd_mul.1 (Ĉ hq)with h1|h2;·exact Ť p Q|>fun h=>by rwa[(Ķ cQ ĭ).1 (cQ.dvd_of_dvd_pow h1)]
       ·exact Ĩ (ϻ.2 q (Ă.2 ⟨cQ,h2,é.1 ϻ.1⟩))
      have uT:(p^k*m).factorization p=k:=by rw[a5 (ť ĭ.pos _).ne' (é.1 ϻ.1),cd,ĭ.factorization_pow,ţ,œ ky,ax]
      have tP:p^k*m/p^k=m:=vk m (ť ĭ.pos k);simp only[ŉ ϻ,ŉ rA,uT,tP]
    have Rj:=p8 (fun k=>(1/(p:ℝ))^k) (fun m=>(1:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun _=>by positivity) tx DL;have PD:=p8 (fun k=>(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k) (fun m=>(1:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun _=>by positivity) (by simpa[ŏ]using qJ.mul_left (À (p:ℝ))|>.congr fun k=>by ring) DL;have PF:=p8 (fun k=>(1/(p:ℝ))^k) (fun m=>À (m:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun m=>by
     by_cases hm:m=0;·subst hm;simp
     ·have:0≤À (m:ℝ):=ä (by exact_mod_cast(by omega:1≤ m));positivity) tx oa;have L1:=p8 (fun k=>((k:ℝ)*À (p:ℝ))^2*(1/(p:ℝ))^k) (fun m=>(1:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun _=>by positivity) (by simpa[az,ŏ]using qI.mul_left ((À (p:ℝ))^2)|>.congr fun k=>by ring) DL;have BD:=p8 (fun k=>2*(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k) (fun m=>À (m:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun m=>by
     by_cases hm:m=0;·subst hm;simp
     ·have:0≤À (m:ℝ):=ä (by exact_mod_cast(by omega:1≤ m));positivity) (by simpa[ŏ]using qJ.mul_left (2*À (p:ℝ))|>.congr fun k=>by ring) oa;have PE:=p8 (fun k=>(1/(p:ℝ))^k) (fun m=>(À (m:ℝ))^2/(m:ℝ)) (fun _=>by positivity) (fun _=>by positivity) tx J0;have K4:(fun n:ℕ=>if Î (insert p Q) n then(1:ℝ)/(n:ℝ)else 0)=fun n=>if Î (insert p Q) n then(1/(p:ℝ))^(n.factorization p)*((1:ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0:=by
     funext n;split_ifs with hn
     ·rcases iZ n hn with⟨_,bv⟩;conv_lhs=>rw[←bv]
      rw[cm,Ϣ,š];ring
     ·rfl
    have K3:(fun n:ℕ=>if Î (insert p Q) n then À (n:ℝ)/(n:ℝ)else 0)=fun n=>(if Î (insert p Q) n then(n.factorization p:ℝ)*À (p:ℝ)*(1/(p:ℝ))^(n.factorization p)*((1:ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0)+(if Î (insert p Q) n then(1/(p:ℝ))^(n.factorization p)*(À ((n/p^(n.factorization p):ℕ):ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0):=by
     funext n;split_ifs with hn
     ·rcases iZ n hn with⟨ϻ,bv⟩;conv_lhs=>rw[←bv]
      rw[cm,ap (by positivity) (by exact_mod_cast(é.1 ϻ.1)),Ϣ,Ĵ,š];ring
     ·simp
    have K2:(fun n:ℕ=>if Î (insert p Q) n then(À (n:ℝ))^2/(n:ℝ)else 0)=fun n=>(if Î (insert p Q) n then((n.factorization p:ℝ)*À (p:ℝ))^2*(1/(p:ℝ))^(n.factorization p)*((1:ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0)+(if Î (insert p Q) n then 2*(n.factorization p:ℝ)*À (p:ℝ)*(1/(p:ℝ))^(n.factorization p)*(À ((n/p^(n.factorization p):ℕ):ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0)+(if Î (insert p Q) n then(1/(p:ℝ))^(n.factorization p)*((À ((n/p^(n.factorization p):ℕ):ℝ))^2/((n/p^(n.factorization p):ℕ):ℝ))else 0):=by
     funext n;split_ifs with hn
     ·rcases iZ n hn with⟨ϻ,bv⟩;conv_lhs=>rw[←bv]
      rw[cm,ap (by positivity) (by exact_mod_cast(é.1 ϻ.1)),Ϣ,Ĵ,š];ring
     ·simp
    have Ch:ë (fun n:ℕ=>if Î (insert p Q) n then(1:ℝ)/(n:ℝ)else 0):=K4▸Rj.1;have Cg:ë (fun n:ℕ=>if Î (insert p Q) n then À (n:ℝ)/(n:ℝ)else 0):=K3▸(PD.1.add PF.1);have Cf:ë (fun n:ℕ=>if Î (insert p Q) n then(À (n:ℝ))^2/(n:ℝ)else 0):=K2▸((L1.1.add BD.1).add PE.1);have uH:0≤∏q∈Q,(1-1/(q:ℝ))⁻¹:=oi fun q hq=>by
     have UE:(5:ℝ)≤(q:ℝ):=by exact_mod_cast(hQ q (Ĩ hq)).2
     have:1/(q:ℝ)<1:=by rw[Ŋ (by linarith)];linarith
     exact gu.2 (by linarith)
    have uO:0≤(1-1/(p:ℝ))⁻¹:=gu.2 (by linarith[show 1/(p:ℝ)<1 by rw[Ŋ ĕ];linarith]);have O':0≤∑q∈Q,2*À (q:ℝ)/(q:ℝ):=ĝ fun q hq=>by have:0≤À (q:ℝ):=ä (by exact_mod_cast(hQ q (Ĩ hq)).1.one_le);positivity
    refine⟨Ch,Cg,Cf,?_,?_,?_⟩;·rw[K4,Rj.2,tv,AN,cZ cx]
    ·rw[K3,fp PD.1 PF.1,PD.2,PF.2,tv,AN,cZ cx,Ğ cx];have H7:(∑' k:ℕ,(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k)≤(1-1/(p:ℝ))⁻¹*(2*À (p:ℝ)/(p:ℝ)):=by
      have cV:(fun k:ℕ=>(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k)=fun k:ℕ=>À (p:ℝ)*((k:ℝ)*(1/(p:ℝ))^k):=by funext k;ring
      rw[cV,Ś];calc À (p:ℝ)*∑' k:ℕ,(k:ℝ)*(1/(p:ℝ))^k≤À (p:ℝ)*((1-1/(p:ℝ))⁻¹*(2/(p:ℝ))):=Å wT b'
      _=(1-1/(p:ℝ))⁻¹*(2*À (p:ℝ)/(p:ℝ)):=by ring
     nlinarith[Ï H7 uH,Å Lx uO]
    ·rw[K2,fp (L1.1.add BD.1) PE.1,fp L1.1 BD.1,L1.2,BD.2,PE.2,tv,AN,cZ cx,Ğ cx,Ğ cx];have H2:(∑' k:ℕ,((k:ℝ)*À (p:ℝ))^2*(1/(p:ℝ))^k)≤(1-1/(p:ℝ))⁻¹*(4*(À (p:ℝ))^2/(p:ℝ)):=by
      have cV:(fun k:ℕ=>((k:ℝ)*À (p:ℝ))^2*(1/(p:ℝ))^k)=fun k:ℕ=>(À (p:ℝ))^2*((k:ℝ)^2*(1/(p:ℝ))^k):=by funext k;ring
      rw[cV,Ś];calc(À (p:ℝ))^2*∑' k:ℕ,(k:ℝ)^2*(1/(p:ℝ))^k≤(À (p:ℝ))^2*((1-1/(p:ℝ))⁻¹*(4/(p:ℝ))):=Å B8 (ÿ _)
      _=(1-1/(p:ℝ))⁻¹*(4*(À (p:ℝ))^2/(p:ℝ)):=by ring
     have H6:(∑' k:ℕ,2*(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k)≤(1-1/(p:ℝ))⁻¹*(2*(2*À (p:ℝ)/(p:ℝ))):=by
      have cV:(fun k:ℕ=>2*(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k)=fun k:ℕ=>(2*À (p:ℝ))*((k:ℝ)*(1/(p:ℝ))^k):=by funext k;ring
      rw[cV,Ś];calc(2*À (p:ℝ))*∑' k:ℕ,(k:ℝ)*(1/(p:ℝ))^k≤(2*À (p:ℝ))*((1-1/(p:ℝ))⁻¹*(2/(p:ℝ))):=Å wT (by positivity)
      _=(1-1/(p:ℝ))⁻¹*(2*(2*À (p:ℝ)/(p:ℝ))):=by ring
     have MJ:=Ï H2 uH;have MK:=ĸ H6 Lx (dx fun m=>by
      split_ifs with hm;·have:0≤À (m:ℝ):=ä (by exact_mod_cast hm.1);positivity
      ·exact ϫ) (by positivity);have ML:=Å Hy uO;have CL:(2*À (p:ℝ)/(p:ℝ)+∑q∈Q,2*À (q:ℝ)/(q:ℝ))^2=(2*À (p:ℝ)/(p:ℝ))^2+2*(2*À (p:ℝ)/(p:ℝ))*(∑q∈Q,2*À (q:ℝ)/(q:ℝ))+(∑q∈Q,2*À (q:ℝ)/(q:ℝ))^2:=by ring
     rw[CL];have NZ:0≤(1-1/(p:ℝ))⁻¹*(∏q∈Q,(1-1/(q:ℝ))⁻¹)*(2*À (p:ℝ)/(p:ℝ))^2:=by positivity
     nlinarith
  have p5:∀n:ℕ,(if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)≤ if Î aI n then(À (n:ℝ))^2/(n:ℝ)else 0:=fun n=>by
   split_ifs with hn
   ·have es:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn.1
    refine ą (ÿ _) (by positivity) ?_;calc(n:ℝ)=(n:ℝ)^(1:ℝ):=(kO _).symm
    _≤(n:ℝ)^(1+2*α):=Ę es (by linarith)
   ·exact ϫ
  have uG:ë (fun n:ℕ=>if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0):=iX.1.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) p5;exact⟨uG,(uG.tsum_le_tsum p5 iX.1).trans iX.2⟩
lemma d7:ë (fun n:ℕ=>if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0)∧(∑' n:ℕ,if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0)≤64:=by
 rcases aj (1/2) (by norm_num) (by norm_num)with⟨hs,gZ⟩;have p5:∀n:ℕ,(if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0)≤16*(if 1≤n then(n:ℝ)^(-(1+(1/2:ℝ)))else 0):=fun n=>by
  split_ifs with hn
  ·have Ć:(0:ℝ)<(n:ℝ):=by positivity
   have h1:(1/4:ℝ)*À (n:ℝ)≤(n:ℝ)^(1/4:ℝ):=by rw[Ė Ć];linarith[Ú (À (n:ℝ)*(1/4))]
   have iW:(À (n:ℝ))^2≤16*(n:ℝ)^(1/2:ℝ):=by
    have N3:((n:ℝ)^(1/4:ℝ))^2=(n:ℝ)^(1/2:ℝ):=by rw[sq,←Ω Ć];norm_num
    have h2:((1/4:ℝ)*À (n:ℝ))^2≤((n:ℝ)^(1/4:ℝ))^2:=ι (by linarith[ϑ Ć (1/4:ℝ),ä (by exact_mod_cast hn:(1:ℝ)≤n)]) h1;rw[N3]at h2;nlinarith
   have tP:(n:ℝ)^(1/2:ℝ)/((n:ℝ)^2)=(n:ℝ)^(-(1+(1/2:ℝ))):=by rw[show((n:ℝ)^2)=(n:ℝ)^(2:ℝ)by norm_num,←Real.rpow_sub Ć];congr 1;norm_num
   calc(À (n:ℝ))^2/((n:ℝ)^2)≤(16*(n:ℝ)^(1/2:ℝ))/((n:ℝ)^2):=by gcongr
   _=16*((n:ℝ)^(1/2:ℝ)/((n:ℝ)^2)):=by ring
   _=16*(n:ℝ)^(-(1+(1/2:ℝ))):=by rw[tP]
  ·simp
 have JY:ë (fun n:ℕ=>if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0):=(hs.mul_left 16).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) p5;refine⟨JY,(JY.tsum_le_tsum p5 (hs.mul_left 16)).trans ?_⟩;rw[Ś];linarith
lemma i_(x α:ℝ)(hx:Â 16≤x)(b_:0<α)(tu:α≤1)(g:ℕ→ℂ)(w7:∀n,‖g n‖≤1)(KZ:∀n,¬Î ((Ã 5 ⌊x⌋₊).filter Ü) n→ g n=0):∫u in Ioi (0:ℝ),‖∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)≤4200*min (À x) (1/α):=by
 have dh:0<x:=è (Ý 16) hx;have z8:16≤À x:=by have:=ß (Ý 16) hx;rwa[ā]at this
 have z6:1≤ min (À x) (1/α):=en (by linarith) ((jc b_).2 tu);set aI:=(Ã 5 ⌊x⌋₊).filter Ü;have p5:∀u:ℝ,0<u→‖∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖≤4*min x (Â u)+8*u*Â (u/2):=by
  intro u hu;set N:=⌊Â u⌋₊;have wV:‖∑n∈Ã 1 N,g n*(Λ n:ℂ)‖≤(∑p∈(Ã 1 (min ⌊x⌋₊ N)).filter Ü,À (p:ℝ))+(∑d∈(Ã 1 N).filter (fun d=>lq d∧¬Ü d),Λ d):=by
   have h1:‖∑n∈Ã 1 N,g n*(Λ n:ℂ)‖≤∑n∈(Ã 1 N).filter (fun n=>Î aI n),Λ n:=by
    have K6:∑n∈Ã 1 N,g n*(Λ n:ℂ)=∑n∈(Ã 1 N).filter (fun n=>Î aI n),g n*(Λ n:ℂ):=by
     rw[ď];refine É rfl fun n _=>?_;split_ifs with hs;·rfl
     ·simp[KZ n hs]
    rw[K6];refine(ŧ _ _).trans (Ò fun n _=>?_);rw[ê,Ô,Ê ī];calc‖g n‖*Λ n≤1*Λ n:=Ï (w7 n) ī
    _=Λ n:=ŀ _
   refine h1.trans ?_;rw[←nt ((Ã 1 N).filter (fun n=>Î aI n)) Ü];refine add_le_add ?_ ?_
   ·have ϰ:((Ã 1 N).filter (fun n=>Î aI n)).filter Ü⊆(Ã 1 (min ⌊x⌋₊ N)).filter Ü:=by intro p hp;simp only[Æ,Ç]at hp⊢;have v_:p∈aI:=hp.1.2.2 p (Ă.2 ⟨hp.2,dvd_rfl,hp.2.ne_zero⟩);have GI:p≤⌊x⌋₊:=(Ç.mp (Æ.mp v_).1).2;exact⟨⟨hp.1.1.1,en GI hp.1.1.2⟩,hp.2⟩
    calc∑p∈((Ã 1 N).filter (fun n=>Î aI n)).filter Ü,Λ p=∑p∈((Ã 1 N).filter (fun n=>Î aI n)).filter Ü,À (p:ℝ):=É rfl fun p hp=>ai (Æ.mp hp).2
    _≤∑p∈(Ã 1 (min ⌊x⌋₊ N)).filter Ü,À (p:ℝ):=Õ ϰ (fun p hp _=>ä (by exact_mod_cast(Æ.mp hp).2.one_le))
   ·have Hc:∑d∈((Ã 1 N).filter (fun n=>Î aI n)).filter (fun n=>¬Ü n),Λ d=∑d∈(((Ã 1 N).filter (fun n=>Î aI n)).filter (fun n=>¬Ü n)).filter lq,Λ d:=by
     symm;rw[ď];refine É rfl fun d _=>?_;split_ifs with tG;·rfl
     ·exact(BN.2 tG).symm
    rw[Hc];refine Õ ?_ (fun _ _ _=>ī);intro d hd;simp only[Æ]at hd⊢;exact⟨hd.1.1.1,hd.2,hd.1.2⟩
  have Oa:∑p∈(Ã 1 (min ⌊x⌋₊ N)).filter Ü,À (p:ℝ)≤4*min x (Â u):=by
   calc∑p∈(Ã 1 (min ⌊x⌋₊ N)).filter Ü,À (p:ℝ)≤4*((min ⌊x⌋₊ N:ℕ):ℝ):=cX _
   _≤4*min x (Â u):=by gcongr;rw[Nat.cast_min];exact en ((a7 _ _).trans (Ċ dh.le)) ((Ũ _ _).trans (Ċ (Ý u).le))
  have Ob:∑d∈(Ã 1 N).filter (fun d=>lq d∧¬Ü d),Λ d≤8*u*Â (u/2):=by
   set M:=⌊Â (u/2)⌋₊;have gY:∀{q k:ℕ},Ü q→0<k→(q^k).minFac=q:=fun{q k}hq hk=>by have ON:q^k≠1:=(Nat.one_lt_pow hk.ne' hq.one_lt).ne';have z4:=Dz ON;exact(Ķ z4 hq).1 (z4.dvd_of_dvd_pow (Iv _))
   have wh:=f6 (s:=(Ã 1 N).filter (fun d=>lq d∧¬Ü d)) (t:=(Ã 1 M).filter Ü) (g:=Nat.minFac) (fun d hd=>by
    simp only[Æ,Ç]at hd⊢;rcases(gt d).1 hd.2.1 with⟨q,k,hq,rE,rfl⟩;have Os:(q^k).minFac=q:=gY hq rE;rw[Os];have OI:2≤k:=by
     by_contra w4;have CE:k=1:=by omega
     subst CE;simp only[va]at hd;exact hd.2.2 hq
    have SB:(q:ℝ)^2≤Â u:=by
     have h1:q^2≤q^k:=ϒ hq.pos OI;have h2:((q^2:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast(h1.trans hd.1.2)
     push_cast at h2;exact h2.trans (Ċ (Ý u).le)
    have J9:(q:ℝ)≤Â (u/2):=by
     have iW:(Â (u/2))^2=Â u:=by rw[sq,←ě];congr 1;ring
     nlinarith[Ý (u/2)]
    exact⟨⟨hq.pos,aW J9⟩,hq⟩) Λ;rw[←wh];have CJ:∀p∈(Ã 1 M).filter Ü,∑d∈((Ã 1 N).filter (fun d=>lq d∧¬Ü d)).filter (fun d=>d.minFac=p),Λ d≤(2*u)*À (p:ℝ):=by
    intro p hp;have ĭ:=(Æ.mp hp).2;set Fp:=((Ã 1 N).filter (fun d=>lq d∧¬Ü d)).filter (fun d=>d.minFac=p);have mx:(Fp.card:ℝ)≤2*u:=by
     have we:sa (fun d=>d.factorization p) (Fp:s8 ℕ):=by
      intro PJ xa PI w_ aD;rw[ah]at xa w_;simp only[Fp,Æ]at xa w_;rcases(gt PJ).1 xa.1.2.1 with⟨Ny,k₁,J8,KP,rfl⟩;rcases(gt PI).1 w_.1.2.1 with⟨Nx,k₂,J7,KO,rfl⟩;have h1:Ny=p:=by rw[←xa.2,gY J8 KP]
      have h2:Nx=p:=by rw[←w_.2,gY J7 KO]
      subst h1;subst h2;simp only[ĭ.factorization_pow,ţ]at aD;rw[aD]
     have uL:Fp.image (fun d=>d.factorization p)⊆Ã 1 ⌊2*u⌋₊:=by
      intro k hk;rcases bG.1 hk with⟨d,hd,rfl⟩;simp only[Fp,Æ,Ç]at hd⊢;rcases(gt d).1 hd.1.2.1 with⟨q,k',hq,QL,rfl⟩;have h1:q=p:=by rw[←hd.2,gY hq QL]
      subst h1;simp only[ĭ.factorization_pow,ţ];refine⟨QL,aW ?_⟩;have TU:(2:ℝ)^k'≤Â u:=by have ha:2^k'≤q^k':=yP hq.two_le k';exact(by exact_mod_cast(ha.trans hd.1.1.2):(2:ℝ)^k'≤(N:ℝ)).trans (Ċ (Ý u).le)
      have uN:=ß (by positivity) TU;rw[Ĵ,ā]at uN;have z_:(1/2:ℝ)≤À 2:=by have:=Ī (by norm_num:(0:ℝ)<1/2);rw[Ů (by norm_num) (by norm_num),f5]at this;linarith
      nlinarith
     have KN:Fp.card≤⌊2*u⌋₊:=by rw[←Finset.card_image_of_injOn we];simpa using Ū uL
     exact(ϟ.2 KN).trans (Ċ (by linarith))
    calc
    ∑d∈Fp,Λ d=∑_d∈Fp,À (p:ℝ):=by
     refine É rfl fun d hd=>?_;simp only[Fp,Æ]at hd;rcases(gt d).1 hd.1.2.1 with⟨q,k,hq,hk,rfl⟩;have h1:q=p:=by rw[←hd.2,gY hq hk]
     subst h1;rw[iE hk.ne',ai ĭ]
    _=(Fp.card:ℝ)*À (p:ℝ):=by rw[ļ,ϖ]
    _≤(2*u)*À (p:ℝ):=Ï mx (ä (by exact_mod_cast ĭ.one_le))
   calc∑p∈(Ã 1 M).filter Ü,_≤∑p∈(Ã 1 M).filter Ü,(2*u)*À (p:ℝ):=Ò CJ
   _=(2*u)*∑p∈(Ã 1 M).filter Ü,À (p:ℝ):=by rw[←à]
   _≤(2*u)*(4*(M:ℝ)):=Å (cX M) (by linarith)
   _≤(2*u)*(4*Â (u/2)):=by gcongr;exact Ċ (Ý _).le
   _=8*u*Â (u/2):=by ring
  linarith
 have zC:∀u∈Ioi (0:ℝ),‖∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)≤(if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))+2048*Â (-(1/2)*u):=by
  intro u hu;have h1:=p5 u hu;have iW:‖∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2≤32*(min x (Â u))^2+128*u^2*Â u:=by
   have ha:(4*min x (Â u)+8*u*Â (u/2))^2≤2*(4*min x (Â u))^2+2*(8*u*Â (u/2))^2:=by nlinarith[ÿ (4*min x (Â u)-8*u*Â (u/2))]
   have hb:(Â (u/2))^2=Â u:=by rw[sq,←ě];congr 1;ring
   have hc:‖∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2≤(4*min x (Â u)+8*u*Â (u/2))^2:=ι (by linarith[ì (∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ))]) h1;nlinarith
  have Gc:32*(min x (Â u))^2*Â (-2*(1+α)*u)≤ if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u):=by
   split_ifs with gZ
   ·have tH:min x (Â u)=Â u:=fi ((þ.2 gZ).trans (by rw[Ϸ dh]));rw[tH,sq,ŏ,ŏ,←ě,←ě];have:u+(u+-2*(1+α)*u)=-2*α*u:=by ring
    rw[this]
   ·have tH:min x (Â u)=x:=gE (by have:=þ.2 (r2.1 gZ).le;rwa[Ϸ dh]at this);rw[tH]
  have Gb:128*u^2*Â u*Â (-2*(1+α)*u)≤2048*Â (-(1/2)*u):=by
   have MI:0<u:=aB.1 hu;have Sg:u/4≤Â (u/4):=by linarith[Ú (u/4)]
   have Se:u^2≤16*Â (u/2):=by
    have IQ:(u/4)^2≤(Â (u/4))^2:=ι (by linarith[Ý (u/4)]) Sg;have L2:(Â (u/4))^2=Â (u/2):=by rw[sq,←ě];congr 1;ring
    rw[L2]at IQ;nlinarith
   calc 128*u^2*Â u*Â (-2*(1+α)*u)≤128*(16*Â (u/2))*Â u*Â (-2*(1+α)*u):=by gcongr
   _=2048*(Â (u/2)*Â u*Â (-2*(1+α)*u)):=by ring
   _=2048*Â (-(1/2+2*α)*u):=by rw[←ě,←ě];congr 2;ring
   _≤2048*Â (-(1/2)*u):=by gcongr;nlinarith[MI.le]
  nlinarith[Ï iW (Ý (-2*(1+α)*u)).le]
 have py:Ð (fun u:ℝ=>if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u)) (Ioi 0):=by have h1:Ð (fun u:ℝ=>32*Â (-2*α*u)) (Ioc 0 (À x)):=(p0 (by fun_prop));have h2:Ð (fun u:ℝ=>32*x^2*Â (-2*(1+α)*u)) (Ioi (À x)):=(br (a:=-2*(1+α)) (by linarith) (À x)).const_mul _;have hZ:Ioi (0:ℝ)=Ioc 0 (À x)∪Ioi (À x):=(Du (by linarith)).symm;rw[hZ];exact(h1.congr_fun (fun u hu=>by simp[hu.2]) ï).union (h2.congr_fun (fun u hu=>by simp[r2.2 (aB.1 hu)]) Ĕ)
 have px:Ð (fun u:ℝ=>2048*Â (-(1/2)*u)) (Ioi 0):=(br (a:=-(1/2)) (by norm_num) 0).const_mul _;have Ag:Ð (fun u:ℝ=>‖∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)) (Ioi 0):=by have hm:ao (fun u:ℝ=>‖∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)):=((((bE (fun k:ℕ=>‖∑n∈Ã 1 k,g n*(Λ n:ℂ)‖^2)).comp cl).comp oe).mul (by fun_prop));refine(py.add px).mono' hm.aestronglyMeasurable ?_;filter_upwards[ŝ Ĕ]with u hu;rw[Ê (by positivity)];exact zC u hu
 have Qn:∫u in Ioi (0:ℝ),(if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))≤48*min (À x) (1/α):=by
  have hZ:Ioi (0:ℝ)=Ioc 0 (À x)∪Ioi (À x):=(Du (by linarith)).symm;have kA:jE (Ioc 0 (À x)) (Ioi (À x)):=by rw[aV];intro u h1 h2;linarith[h1.2,mem_Ioi.1 h2]
  have rF:Ð (fun u:ℝ=>if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u)) (Ioc 0 (À x)∪Ioi (À x)):=by rwa[←hZ]
  rw[hZ,ő kA Ĕ (rF.mono_set Set.subset_union_left) (rF.mono_set Set.subset_union_right)];have ha:∫u in Ioc 0 (À x),(if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))≤32*min (À x) (1/α):=by
   rw[ð ï (fun u hu=>ŉ hu.2),Ù];have h1:∫u in Ioc 0 (À x),Â (-2*α*u)≤À x:=by
    calc∫u in Ioc 0 (À x),Â (-2*α*u)≤∫_u in Ioc 0 (À x),(1:ℝ):=ú (p0 (by fun_prop)) (ħ (by simp)) ï fun u hu=>eT.2 (by nlinarith[hu.1])
    _=À x:=by rw[cN,ğ,bW (by linarith)];ring
   have h2:∫u in Ioc 0 (À x),Â (-2*α*u)≤1/α:=by
    calc∫u in Ioc 0 (À x),Â (-2*α*u)≤∫u in Ioi (0:ℝ),Â (-2*α*u):=Ĺ (br (a:=-2*α) (by linarith) 0) (Ä fun _=>(Ý _).le) (Ä fun u hu=>hu.1)
    _=1/(2*α):=by rw[e7 (a:=-2*α) (by linarith) 0];simp[aw]
    _≤1/α:=by gcongr;linarith
   exact Å (en h1 h2) (by norm_num)
  have hb:∫u in Ioi (À x),(if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))≤16:=by
   rw[ð Ĕ (fun u hu=>κ (r2.2 (aB.1 hu))),Ù,e7 (a:=-2*(1+α)) (by linarith) (À x)];have CN:x^2*Â (-2*(1+α)*À x)=Â (-2*α*À x):=by
    have F8:x^2=Â (2*À x):=by
     conv_lhs=>rw[←Ϸ dh]
     rw[sq,←ě];congr 1;ring
    rw[F8,←ě];congr 1;ring
   have cV:32*x^2*(-Â (-2*(1+α)*À x)/(-2*(1+α)))=(16/(1+α))*(x^2*Â (-2*(1+α)*À x)):=by field_simp[(by linarith:(1+α)≠0)];ring
   rw[cV,CN];have h1:16/(1+α)≤16:=lT (by norm_num) (by linarith);have h2:Â (-2*α*À x)≤1:=eT.2 (by nlinarith);nlinarith[Ý (-2*α*À x)]
  linarith
 have Qm:∫u in Ioi (0:ℝ),2048*Â (-(1/2)*u)=4096:=by rw[Ù,e7 (a:=-(1/2)) (by norm_num) 0];norm_num
 have B_:∫u in Ioi (0:ℝ),‖∑n∈Ã 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)≤(∫u in Ioi (0:ℝ),if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))+(∫u in Ioi (0:ℝ),2048*Â (-(1/2)*u)):=by rw[←dT py px];exact ú Ag (py.add px) Ĕ zC
 linarith
lemma fX{a b:ℝ}{f g:ℝ→ℝ}(hf:Ð (fun y=>f y^2) (Ó a b))(hg:Ð (fun y=>g y^2) (Ó a b))(K7:Ð (fun y=>f y*g y) (Ó a b)):∫y in Ó a b,f y*g y≤Ø (∫y in Ó a b,f y^2)*Ø (∫y in Ó a b,g y^2):=by
 set A:=∫y in Ó a b,f y^2;set B:=∫y in Ó a b,g y^2;set C:=∫y in Ó a b,f y*g y;have hA:0≤A:=dS ã fun _ _=>ÿ _;have hB:0≤B:=dS ã fun _ _=>ÿ _;have DP:∀t:ℝ,0≤A*t^2-2*C*t+B:=by
  intro t;have rD:0≤∫y in Ó a b,(f y*t-g y)^2:=dS ã fun _ _=>ÿ _;have jW:∫y in Ó a b,(f y*t-g y)^2=A*t^2-2*C*t+B:=by
   have h1:(fun y:ℝ=>(f y*t-g y)^2)=fun y=>(t^2*f y^2-2*t*(f y*g y))+g y^2:=by funext y;ring
   have ϰ:Ð (fun y=>t^2*f y^2-2*t*(f y*g y)) (Ó a b):=(hf.const_mul (t^2)).sub (K7.const_mul (2*t));rw[h1,dT ϰ hg,integral_sub (hf.const_mul (t^2)) (K7.const_mul (2*t)),Ù,Ù];ring
  linarith
 have QS:C^2≤A*B:=by
  by_cases Pq:A=0
  ·have:∀t:ℝ,0≤-2*C*t+B:=fun t=>by have:=DP t;rw[Pq]at this;linarith
   have TO:C=0:=by
    by_contra mo;have:=this ((B+1)/(2*C));have cV:-2*C*((B+1)/(2*C))+B=-1:=by field_simp[mo];ring
    linarith
   rw[TO,Pq];norm_num
  ·have i0:0<A:=pU hA (Ne.symm Pq);have h:=DP (C/A);have cV:A*(C/A)^2-2*C*(C/A)+B=(A*B-C^2)/A:=by field_simp[i0.ne'];ring
   rw[cV,div_nonneg_iff]at h;rcases h with⟨h1,_⟩|⟨_,h2⟩<;>linarith
 have iW:(Ø A*Ø B)^2=A*B:=by rw[az,ϴ hA,ϴ hB]
 have Oh:0≤Ø A*Ø B:=Ř (Ě A) (Ě B);nlinarith
lemma lw(ju T:ℝ)(hT:1≤T)(a:ℕ→ℂ)(rN:a 0=0)(oV:ë (fun n:ℕ=>‖a n‖))(uE:ë (fun n:ℕ=>(T+(n:ℝ))*‖a n‖^2)):∫y in Ó (ju-T) (ju+T),‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2≤80*∑' n:ℕ,(T+(n:ℝ))*‖a n‖^2:=by
 have aZ:0<T:=by linarith
 set S1:=∑' n:ℕ,‖a n‖;set F:ℕ→ℝ→ℝ:=fun N y=>‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2;set G:ℝ→ℝ:=fun y=>‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2;have C7:∀N,cO (F N) (Þ.restrict (Ó (ju-T) (ju+T))):=fun N=>by
  have oZ:Ĥ (F N):=by unfold F;fun_prop
  exact oZ.aestronglyMeasurable
 have xm:∀N,∀ᵐy∂(Þ.restrict (Ó (ju-T) (ju+T))),‖F N y‖≤S1^2:=fun N=>Ä fun y=>by
  rw[Ê (ÿ _)];have h1:‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖≤S1:=by
   calc‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖≤∑n∈Ã 1 N,‖a n*È (↑(-(y*À (n:ℝ)))*Á)‖:=ŧ _ _
   _=∑n∈Ã 1 N,‖a n‖:=by refine É rfl fun n _=>by rw[ê,ò,ϳ]
   _≤S1:=oV.sum_le_tsum _ (fun _ _=>ì _)
  have wq:0≤S1:=dx fun n=>ì (a n);exact ι (by linarith[ì (∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á))]) h1
 have HV:∀ᵐy∂(Þ.restrict (Ó (ju-T) (ju+T))),ĳ (fun N=>F N y) ó (pS (G y)):=Ä fun y=>by
  have hs:ë (fun n:ℕ=>a n*È (↑(-(y*À (n:ℝ)))*Á)):=oV.of_norm_bounded fun n=>by rw[ê,ò,ϳ]
  have h1:=hs.hasSum.tendsto_sum_nat;have h2:ĳ (fun N=>∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)) ó (pS (∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á))):=by
   have aD:∀N:ℕ,∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)=∑n∈õ (N+1),a n*È (↑(-(y*À (n:ℝ)))*Á):=by
    intro N;rw[fP,rN,ă,ax];refine m4 (fun n _=>n-1) (fun n hn=>by simp only[Ç,ċ]at hn⊢;omega) (fun n1 es n2 s1 he=>by simp only[Ç]at es s1;omega) (fun k hk=>⟨k+1,by simp only[ċ,Ç]at hk⊢;omega,by omega⟩) (fun n hn=>by
     simp only[Ç]at hn;have mo:n-1+1=n:=by omega
     rw[mo])
   simp_rw[aD];exact h1.comp (iu 1)
  exact(h2.norm.pow 2)
 have z':=a0 (fun _=>S1^2) C7 (ħ (hs:=ş.ne)) xm HV;refine yj z' (Ä fun N=>?_);calc∫y in Ó (ju-T) (ju+T),F N y≤80*∑n∈Ã 1 N,(T+(n:ℝ))*‖a n‖^2:=ri ju T hT N a
 _≤80*∑' n:ℕ,(T+(n:ℝ))*‖a n‖^2:=by gcongr;exact uE.sum_le_tsum _ (fun n _=>by positivity)
lemma ho(α T:ℝ)(b_:0<α)(hT:1≤T)(a:ℕ→ℂ)(rN:a 0=0)(oV:ë (fun n:ℕ=>‖a n‖))(uE:ë (fun n:ℕ=>(T+(n:ℝ))*‖a n‖^2))(hint:ö (fun y:ℝ=>‖(∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á))/((1+α:ℝ)+Á*y)‖^2)):(∫y in oc (-(T/2)),‖(∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á))/((1+α:ℝ)+Á*y)‖^2)+(∫y in eK (T/2),‖(∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á))/((1+α:ℝ)+Á*y)‖^2)≤(800/T^2)*∑' n:ℕ,(T+(n:ℝ))*‖a n‖^2:=by
 have aZ:0<T:=by linarith
 set f:ℝ→ℝ:=fun y=>‖(∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á))/((1+α:ℝ)+Á*y)‖^2;set S:=∑' n:ℕ,(T+(n:ℝ))*‖a n‖^2;have Q1:0≤S:=dx fun n=>by positivity
 have uP:∀K:ℕ,∑k∈õ K,(1:ℝ)/(2*(k:ℝ)+1/2)^2≤5:=by
  intro K;have h1:∀k:ℕ,1≤k→(1:ℝ)/(2*(k:ℝ)+1/2)^2≤1/(k:ℝ)-1/((k:ℝ)+1):=by
   intro k hk;have rE:(0:ℝ)<(k:ℝ):=by positivity
   have jG:1/(k:ℝ)-1/((k:ℝ)+1)=1/((k:ℝ)*((k:ℝ)+1)):=by field_simp[rE.ne',(by linarith:(k:ℝ)+1≠0)];ring
   rw[jG];exact ą ň (by positivity) (by nlinarith)
  have vZ:∀m:ℕ,∑k∈Ã 1 m,((1:ℝ)/(k:ℝ)-1/((k:ℝ)+1))≤1:=by
   intro m;induction m with
   |zero=>simp
   |succ j ih=>
    have hI:Ã 1 (j+1)=insert (j+1) (Ã 1 j):=by ext r;simp only[Ç,ė];omega
    rw[hI,Ğ (by simp only[Ç];omega)];by_cases hj:j=0;·subst hj;simp
    ·have Gu:∀n:ℕ,1≤n→∑k∈Ã 1 n,((1:ℝ)/(k:ℝ)-1/((k:ℝ)+1))=1-1/((n:ℝ)+1):=by
      intro n hn;induction n with
      |zero=>omega
      |succ r R3=>
       by_cases hr:r=0;·subst hr;simp
       ·have TD:Ã 1 (r+1)=insert (r+1) (Ã 1 r):=by ext z;simp only[Ç,ė];omega
        rw[TD,Ğ (by simp only[Ç];omega),R3 (by omega)];push_cast;ring
     rw[Gu j (by omega)];push_cast;linarith[show(0:ℝ)≤1/((j:ℝ)+1+1)by positivity]
  cases K with
  |zero=>simp
  |succ M=>
   rw[fP];have h0:(1:ℝ)/(2*(0:ℕ)+1/2)^2=4:=by norm_num
   rw[h0];have h2:∑k∈õ M,(1:ℝ)/(2*((k+1:ℕ):ℝ)+1/2)^2=∑k∈Ã 1 M,(1:ℝ)/(2*(k:ℝ)+1/2)^2:=by refine m4 (fun k _=>k+1) (fun k hk=>by simp only[ċ,Ç]at hk⊢;omega) (fun _ _ _ _ h=>by omega) (fun r hr=>⟨r-1,by simp only[Ç,ċ]at hr⊢;omega,by have:=(Ç.1 hr).1;omega⟩) (fun _ _=>rfl)
   rw[h2];have h3:=(Ò fun k hk=>h1 k (Ç.mp hk).1).trans (vZ M);linarith
 have qM:∀y:ℝ,y^2≤‖((1+α:ℝ):ℂ)+Á*y‖^2:=fun y=>by
  have S2:(((1+α:ℝ):ℂ)+Á*y).im=y:=by simp
  calc y^2=|(((1+α:ℝ):ℂ)+Á*y).im|^2:=by rw[S2,Ii]
  _≤‖((1+α:ℝ):ℂ)+Á*y‖^2:=ι (by linarith[ln (((1+α:ℝ):ℂ)+Á*y).im,ì (((1+α:ℝ):ℂ)+Á*y)]) (lu _)
 have uI:∫y in eK (T/2),f y≤(400/T^2)*S:=by
  have AX:∀K:ℕ,∫y in ô (T/2) (T/2+2*(K:ℝ)*T),f y≤(400/T^2)*S:=by
   intro K;have bh:∫y in ô (T/2) (T/2+2*(K:ℝ)*T),f y=∑k∈õ K,∫y in ô (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y:=by
    induction K with
    |zero=>simp
    |succ m ih=>
     rw[gy,←ih];have NW:ô (T/2) (T/2+2*((m+1:ℕ):ℝ)*T)=ô (T/2) (T/2+2*(m:ℝ)*T)∪ô (T/2+2*(m:ℝ)*T) (T/2+2*((m+1:ℕ):ℝ)*T):=by rw[bd (by nlinarith) (by push_cast;nlinarith)]
     rw[NW,ő (Γ ϫ) ï hint.integrableOn hint.integrableOn]
   rw[bh];have fD:∀k∈õ K,∫y in ô (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤(80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2):=by
    intro k _;set oH:=T/2+(2*(k:ℝ)+1)*T;have yc:ô (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T)⊆Ó (oH-T) (oH+T):=by intro y hy;simp only[M9,Ŏ,oH]at hy⊢;push_cast at hy;constructor<;>linarith
    have h1:∫y in ô (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤∫y in Ó (oH-T) (oH+T),f y:=Ĺ hint.integrableOn (Ä fun y=>ÿ _) yc.eventuallyLE;have h2:∫y in Ó (oH-T) (oH+T),f y≤(1/((2*(k:ℝ)+1/2)*T)^2)*∫y in Ó (oH-T) (oH+T),‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2:=by
     rw[←Ù];have pB:Ð (fun y:ℝ=>‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2) (Ó (oH-T) (oH+T)):=by
      refine(ħ (hs:=ş.ne) (C:=(∑' n:ℕ,‖a n‖)^2)).mono' ?_ ?_
      ·have mv:cO (fun y:ℝ=>‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2) (Þ.restrict (Ó (oH-T) (oH+T))):=by
        have nQ:∀y:ℝ,ĳ (fun N=>‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2) ó (pS (‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2)):=by
         intro y;have hs:ë (fun n:ℕ=>a n*È (↑(-(y*À (n:ℝ)))*Á)):=oV.of_norm_bounded fun n=>by rw[ê,ò,ϳ]
         have aD:∀N:ℕ,∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)=∑n∈õ (N+1),a n*È (↑(-(y*À (n:ℝ)))*Á):=by
          intro N;rw[fP,rN,ă,ax];refine m4 (fun n _=>n-1) (fun n hn=>by simp only[Ç,ċ]at hn⊢;omega) (fun n1 es n2 s1 he=>by simp only[Ç]at es s1;omega) (fun r hr=>⟨r+1,by simp only[ċ,Ç]at hr⊢;omega,by omega⟩) (fun n hn=>by
           simp only[Ç]at hn;have mo:n-1+1=n:=by omega
           rw[mo])
         simp_rw[aD];exact((hs.hasSum.tendsto_sum_nat.comp (iu 1)).norm.pow 2)
        exact r9 ó (fun N=>(by fun_prop:Ĥ fun y:ℝ=>‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2).aestronglyMeasurable) (Ä nQ)
       exact mv
      ·refine Ä fun y=>?_;rw[Ê (ÿ _)];have gZ:‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖≤∑' n:ℕ,‖a n‖:=by
        have N1:ë (fun n:ℕ=>‖a n*È (↑(-(y*À (n:ℝ)))*Á)‖):=oV.congr fun n=>by rw[ê,ò,ϳ]
        refine(ŗ N1).trans ?_;exact cJ (dP fun n=>by rw[ê,ò,ϳ])
       have wq:0≤∑' n:ℕ,‖a n‖:=dx fun n=>ì (a n);exact ι (by linarith[ì (∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á))]) gZ
     refine ú hint.integrableOn (pB.const_mul _) ã fun y hy=>?_;have JB:(2*(k:ℝ)+1/2)*T≤y:=by dsimp only[oH]at hy;linarith[hy.1]
     have ϓ:0<(2*(k:ℝ)+1/2)*T:=by positivity
     have rJ:((2*(k:ℝ)+1/2)*T)^2≤‖((1+α:ℝ):ℂ)+Á*y‖^2:=(ι (by linarith) JB).trans (qM y);simp only[f,lg,fl];rw[gs];exact ą (ÿ _) (by positivity) rJ
    have h3:=lw oH T hT a rN oV uE;calc∫y in ô (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤(1/((2*(k:ℝ)+1/2)*T)^2)*(80*S):=h1.trans (h2.trans (Å h3 (by positivity)))
    _=(80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2):=by field_simp[(by positivity:(2*(k:ℝ)+1/2)≠0),aZ.ne']
   calc∑k∈õ K,∫y in ô (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤∑k∈õ K,((80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2)):=Ò fD
   _=(80/T^2)*S*∑k∈õ K,(1:ℝ)/(2*(k:ℝ)+1/2)^2:=by rw[←à]
   _≤(80/T^2)*S*5:=by gcongr;exact uP K
   _=(400/T^2)*S:=by ring
  have nQ:ĳ (fun K:ℕ=>∫y:ℝ,(ô (T/2) (T/2+2*(K:ℝ)*T)).indicator f y) ó (pS (∫y:ℝ,(eK (T/2)).indicator f y)):=by
   refine a0 f (fun K=>hint.aestronglyMeasurable.indicator ï) hint (fun K=>Ä fun y=>by
    rw[Ê (yq (fun _ _=>ÿ _) _)];by_cases hy:y∈ô (T/2) (T/2+2*(K:ℝ)*T);·rw[iz hy]
    ·rw[fM hy];exact ÿ _) (Ä fun y=>?_);by_cases hy:T/2<y
   ·obtain⟨K0,Ph⟩:=ym ((y-T/2)/(2*T));refine aJ.congr' (Ŝ.2 ⟨K0,fun K hK=>?_⟩);have gZ:y≤T/2+2*(K:ℝ)*T:=by have h1:(y-T/2)/(2*T)<(K:ℝ):=è Ph (ϟ.2 hK);rw[eb (by positivity)]at h1;linarith
    simp[M9.2 ⟨hy,gZ⟩,aB.2 hy]
   ·refine aJ.congr' (Ä fun K=>?_);have h1:y∉ô (T/2) (T/2+2*(K:ℝ)*T):=fun h=>hy h.1;have h2:y∉eK (T/2):=hy;simp[h1,h2]
  simp_rw[ci ï]at nQ;rw[ci Ĕ]at nQ;exact yj nQ (Ä AX)
 have z2:∫y in oc (-(T/2)),f y≤(400/T^2)*S:=by
  have AX:∀K:ℕ,∫y in bs (-(T/2)-2*(K:ℝ)*T) (-(T/2)),f y≤(400/T^2)*S:=by
   intro K;have bh:∫y in bs (-(T/2)-2*(K:ℝ)*T) (-(T/2)),f y=∑k∈õ K,∫y in bs (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y:=by
    induction K with
    |zero=>simp
    |succ m ih=>
     rw[gy,←ih];have NW:bs (-(T/2)-2*((m+1:ℕ):ℝ)*T) (-(T/2))=bs (-(T/2)-2*((m+1:ℕ):ℝ)*T) (-(T/2)-2*(m:ℝ)*T)∪bs (-(T/2)-2*(m:ℝ)*T) (-(T/2)):=by rw[Set.Ico_union_Ico_eq_Ico (by push_cast;nlinarith) (by nlinarith)]
     rw[NW,ő (aV.2 fun y h1 h2=>by linarith[h1.2,h2.1]) ie hint.integrableOn hint.integrableOn,Dr]
   rw[bh];have fD:∀k∈õ K,∫y in bs (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y≤(80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2):=by
    intro k _;set oH:=-(T/2)-(2*(k:ℝ)+1)*T;have yc:bs (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T)⊆Ó (oH-T) (oH+T):=by intro y hy;simp only[yp,Ŏ,oH]at hy⊢;push_cast at hy;constructor<;>linarith
    have h1:∫y in bs (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y≤∫y in Ó (oH-T) (oH+T),f y:=Ĺ hint.integrableOn (Ä fun y=>ÿ _) yc.eventuallyLE;have h2:∫y in Ó (oH-T) (oH+T),f y≤(1/((2*(k:ℝ)+1/2)*T)^2)*∫y in Ó (oH-T) (oH+T),‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2:=by
     rw[←Ù];have pB:Ð (fun y:ℝ=>‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2) (Ó (oH-T) (oH+T)):=by
      refine(ħ (hs:=ş.ne) (C:=(∑' n:ℕ,‖a n‖)^2)).mono' ?_ ?_
      ·have nQ:∀y:ℝ,ĳ (fun N=>‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2) ó (pS (‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2)):=by
        intro y;have hs:ë (fun n:ℕ=>a n*È (↑(-(y*À (n:ℝ)))*Á)):=oV.of_norm_bounded fun n=>by rw[ê,ò,ϳ]
        have aD:∀N:ℕ,∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)=∑n∈õ (N+1),a n*È (↑(-(y*À (n:ℝ)))*Á):=by
         intro N;rw[fP,rN,ă,ax];refine m4 (fun n _=>n-1) (fun n hn=>by simp only[Ç,ċ]at hn⊢;omega) (fun n1 es n2 s1 he=>by simp only[Ç]at es s1;omega) (fun r hr=>⟨r+1,by simp only[ċ,Ç]at hr⊢;omega,by omega⟩) (fun n hn=>by
          simp only[Ç]at hn;have mo:n-1+1=n:=by omega
          rw[mo])
        simp_rw[aD];exact((hs.hasSum.tendsto_sum_nat.comp (iu 1)).norm.pow 2)
       exact r9 ó (fun N=>(by fun_prop:Ĥ fun y:ℝ=>‖∑n∈Ã 1 N,a n*È (↑(-(y*À (n:ℝ)))*Á)‖^2).aestronglyMeasurable) (Ä nQ)
      ·refine Ä fun y=>?_;rw[Ê (ÿ _)];have gZ:‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á)‖≤∑' n:ℕ,‖a n‖:=by
        have N1:ë (fun n:ℕ=>‖a n*È (↑(-(y*À (n:ℝ)))*Á)‖):=oV.congr fun n=>by rw[ê,ò,ϳ]
        refine(ŗ N1).trans ?_;exact cJ (dP fun n=>by rw[ê,ò,ϳ])
       have wq:0≤∑' n:ℕ,‖a n‖:=dx fun n=>ì (a n);exact ι (by linarith[ì (∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*Á))]) gZ
     refine ú hint.integrableOn (pB.const_mul _) ã fun y hy=>?_;have Qh:y≤-((2*(k:ℝ)+1/2)*T):=by dsimp only[oH]at hy;linarith[hy.2]
     have ϓ:0<(2*(k:ℝ)+1/2)*T:=by positivity
     have rJ:((2*(k:ℝ)+1/2)*T)^2≤‖((1+α:ℝ):ℂ)+Á*y‖^2:=(by nlinarith:((2*(k:ℝ)+1/2)*T)^2≤y^2).trans (qM y);simp only[f,lg,fl];rw[gs];exact ą (ÿ _) (by positivity) rJ
    have h3:=lw oH T hT a rN oV uE;calc∫y in bs (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y≤(1/((2*(k:ℝ)+1/2)*T)^2)*(80*S):=h1.trans (h2.trans (Å h3 (by positivity)))
    _=(80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2):=by field_simp[(by positivity:(2*(k:ℝ)+1/2)≠0),aZ.ne']
   calc∑k∈õ K,∫y in bs (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y≤∑k∈õ K,((80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2)):=Ò fD
   _=(80/T^2)*S*∑k∈õ K,(1:ℝ)/(2*(k:ℝ)+1/2)^2:=by rw[←à]
   _≤(80/T^2)*S*5:=by gcongr;exact uP K
   _=(400/T^2)*S:=by ring
  have nQ:ĳ (fun K:ℕ=>∫y:ℝ,(bs (-(T/2)-2*(K:ℝ)*T) (-(T/2))).indicator f y) ó (pS (∫y:ℝ,(oc (-(T/2))).indicator f y)):=by
   refine a0 f (fun K=>hint.aestronglyMeasurable.indicator ie) hint (fun K=>Ä fun y=>by
    rw[Ê (yq (fun _ _=>ÿ _) _)];by_cases hy:y∈bs (-(T/2)-2*(K:ℝ)*T) (-(T/2));·rw[iz hy]
    ·rw[fM hy];exact ÿ _) (Ä fun y=>?_);by_cases hy:y< -(T/2)
   ·obtain⟨K0,Ph⟩:=ym ((-(T/2)-y)/(2*T));refine aJ.congr' (Ŝ.2 ⟨K0,fun K hK=>?_⟩);have gZ:-(T/2)-2*(K:ℝ)*T≤y:=by have h1:(-(T/2)-y)/(2*T)<(K:ℝ):=è Ph (ϟ.2 hK);rw[eb (by positivity)]at h1;linarith
    simp[yp.2 ⟨gZ,hy⟩,iy.2 hy]
   ·refine aJ.congr' (Ä fun K=>?_);have h1:y∉bs (-(T/2)-2*(K:ℝ)*T) (-(T/2)):=fun h=>hy h.2;have h2:y∉oc (-(T/2)):=hy;simp[h1,h2]
  simp_rw[ci ie]at nQ;rw[ci sF]at nQ;exact yj nQ (Ä AX)
 linarith[show 800/T^2*S=400/T^2*S+400/T^2*S by ring]
lemma gq(P:Finset ℕ)(hP:∀p∈P,Ü p)(h:ℕ→ℂ)(c9:∀n,‖h n‖≤1)(s:ℂ)(hs:1<s.re):let g:ℕ→ℂ:=fun n=>if Î P n then∏p∈n.primeFactors,(h p)^(n.factorization p)else 0;(∑' n:ℕ,(g n*(Λ n:ℂ))*((n:ℝ):ℂ)^(-s))=∑p∈P,(h p*((p:ℝ):ℂ)^(-s)*(À (p:ℝ):ℂ))/(1-h p*((p:ℝ):ℂ)^(-s)):=by
 intro g;let b:ℕ→ℕ→ℂ:=fun p n=>if∃k:ℕ,1≤k∧n=p^k then(g n*(Λ n:ℂ))*((n:ℝ):ℂ)^(-s)else 0;have AI:∀p∈P,ë (b p)∧(∑' n:ℕ,b p n)=(h p*((p:ℝ):ℂ)^(-s)*(À (p:ℝ):ℂ))/(1-h p*((p:ℝ):ℂ)^(-s)):=by
  intro p hp;have ĭ:=hP p hp;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast ĭ.pos
  have GJ:(1:ℝ)<(p:ℝ):=by exact_mod_cast ĭ.one_lt
  set z:=h p*((p:ℝ):ℂ)^(-s);have iw:‖z‖<1:=by
   rw[ê,Ď ĕ,bR,Ĳ ĕ.le];have h1:(p:ℝ)^s.re>1:=Real.one_lt_rpow GJ (by linarith);calc‖h p‖*((p:ℝ)^s.re)⁻¹≤1*((p:ℝ)^s.re)⁻¹:=Ï (c9 p) (by positivity)
   _=((p:ℝ)^s.re)⁻¹:=ŀ _
   _<1:=yN h1
  have zO:iD (fun k:ℕ=>p^(k+1)):=fun k1 k2 he=>by have:=Nat.pow_right_injective ĭ.two_le he;omega
  have Hz:∀k:ℕ,b p (p^(k+1))=z^(k+1)*(À (p:ℝ):ℂ):=by
   intro k;have Hd:∃j:ℕ,1≤j∧p^(k+1)=p^j:=⟨k+1,by omega,rfl⟩;simp only[b,ŉ Hd];have lG:Î P (p^(k+1)):=by refine⟨b0 (pQ _ ĭ.ne_zero),fun q hq=>?_⟩;have cQ:=ù hq;have v6:=Ĉ hq;have:=(cQ.dvd_of_dvd_pow v6);rw[(Ķ cQ ĭ).mp this];exact hp
   have G_:g (p^(k+1))=(h p)^(k+1):=by simp only[g,ŉ lG,Nat.primeFactors_pow _ (Dw k),ĭ.primeFactors,u9,ĭ.factorization_pow,ţ]
   have B2:Λ (p^(k+1))=À (p:ℝ):=by rw[iE (Dw k),ai ĭ]
   have AB:((p^(k+1):ℕ):ℂ)^(-s)=(((p:ℝ):ℂ)^(-s))^(k+1):=by rw[Ϣ,ý (pQ _ (by exact_mod_cast ĕ.ne')),ý (by exact_mod_cast ĕ.ne'),←nm];rw[←ls,←n_,←Ļ (by positivity),←Ļ ĕ.le,Ĵ];congr 1;push_cast;ring
   rw[G_,B2,show(((p^(k+1):ℕ):ℝ):ℂ)=((p^(k+1):ℕ):ℂ)by push_cast;rfl,AB,az];ring
  have rG:HasSum (fun k:ℕ=>z^(k+1)*(À (p:ℝ):ℂ)) ((z*(À (p:ℝ):ℂ))/(1-z)):=by have h1:=(hasSum_geometric_of_norm_lt_one iw).mul_left (z*(À (p:ℝ):ℂ));rw[aw];exact h1.congr_fun fun k=>by rw[pP];ring
  have xc:HasSum (b p) ((z*(À (p:ℝ):ℂ))/(1-z)):=by
   rw[←zO.hasSum_iff];·exact rG.congr_fun fun k=>Hz k
   ·intro n hn;simp only[b];split_ifs with Hd;·rcases Hd with⟨j,hj,rfl⟩;exfalso;exact hn ⟨j-1,by simp[Nat.sub_add_cancel hj]⟩
    ·rfl
  exact⟨xc.summable,xc.tsum_eq⟩
 have p5:∀n:ℕ,(g n*(Λ n:ℂ))*((n:ℝ):ℂ)^(-s)=∑p∈P,b p n:=by
  intro n;by_cases lG:Î P n
  ·by_cases tG:lq n
   ·rcases tG with⟨p,k,ĭ,rE,rfl⟩;have zY:Ü p:=Jc.mpr ĭ;have v_:p∈P:=lG.2 p (Ă.2 ⟨zY,Uc p (by omega),é.1 lG.1⟩);rw[m3 p];·simp only[b];rw[ŉ (show∃Qe,1≤Qe∧p^k=p^Qe from⟨k,rE,rfl⟩)]
    ·intro q hq SC;simp only[b];split_ifs with Hd
     ·rcases Hd with⟨j,hj,aD⟩;have cQ:=hP q hq;have v6:q∣p^k:=by rw[aD];exact Uc q (by omega)
      exact absurd ((Ķ cQ zY).mp (cQ.dvd_of_dvd_pow v6)) SC
     ·rfl
    ·intro v';exact absurd v_ v'
   ·have NI:Λ n=0:=by rw[BO,κ tG]
    rw[NI];simp only[ϕ,aP,ă];symm;refine Ō fun p hp=>?_;simp only[b];split_ifs with Hd;·rcases Hd with⟨k,hk,rfl⟩;exact absurd ((hP p hp).isPrimePow.pow (by omega)) tG
    ·rfl
  ·have QO:g n=0:=by simp[g,lG]
   rw[QO];simp only[ă];symm;refine Ō fun p _=>?_;simp only[b,QO,ă,ite_self]
 simp_rw[p5];rw[(hasSum_sum fun p hp=>(AI p hp).1.hasSum).tsum_eq];exact É rfl fun p hp=>(AI p hp).2
lemma iv(α T B:ℝ)(b_:0<α)(hT:1≤T)(hB:0≤B)(a:ℕ→ℂ)(rN:a 0=0)(rs:ë (fun n:ℕ=>‖a n‖/(n:ℝ)))(O2:∀u:ℝ,|u|≤T→‖∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+Á*u))‖≤B)(y:ℝ)(hy:|y|≤T/2):‖∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+α+Á*y))‖≤B+(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
 have kZ:0<Ì:=fJ;have aZ:0<T:=by linarith
 have zR:∀n:ℕ,1≤n→((n:ℝ):ℂ)^(-(α:ℂ))=((Ì:ℂ)⁻¹)*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*((n:ℝ):ℂ)^(-(Á*ξ)):=by
  intro n hn;have Ć:(0:ℝ)<(n:ℝ):=by positivity
  have bU:0≤À (n:ℝ):=ä (by exact_mod_cast hn);have h1:=Ŭ α (-(À (n:ℝ))) b_;rw[ve,Œ bU]at h1;have Aa:((n:ℝ):ℂ)^(-(α:ℂ))=((Â (-(α*À (n:ℝ))):ℝ):ℂ):=by rw[ý (by exact_mod_cast Ć.ne'),←Ļ Ć.le,bQ];congr 1;push_cast;ring
  have Ci:∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*((n:ℝ):ℂ)^(-(Á*ξ))=(α:ℂ)⁻¹*∫ξ:ℝ,È (↑(ξ*-(À (n:ℝ)))*Á)*((1+(ξ/α)^2:ℝ):ℂ)⁻¹:=by
   rw[←Ù];refine Ł (Ä fun ξ=>?_);have AB:((n:ℝ):ℂ)^(-(Á*ξ))=È (↑(ξ*-(À (n:ℝ)))*Á):=by rw[ý (by exact_mod_cast Ć.ne'),←Ļ Ć.le];congr 1;push_cast;ring
   have OE:((α/(α^2+ξ^2):ℝ):ℂ)=(α:ℂ)⁻¹*((1+(ξ/α)^2:ℝ):ℂ)⁻¹:=by
    have IQ:α/(α^2+ξ^2)=α⁻¹*(1+(ξ/α)^2)⁻¹:=by field_simp[b_.ne',(by positivity:α^2+ξ^2≠0)];try ring
    rw[IQ];push_cast;ring
   dsimp only;rw[AB,OE];ring
  rw[Aa,Ci,h1];have GB:(Ì:ℂ)≠0:=by exact_mod_cast kZ.ne'
  have vV:(α:ℂ)≠0:=by exact_mod_cast b_.ne'
  field_simp[GB,vV];try ring
 have aU:ö (fun ξ:ℝ=>α/(α^2+ξ^2)):=by
  have h:=Ľ.comp_mul_left' (dy b_.ne');refine(h.const_mul (α⁻¹)).congr (Ä fun ξ=>?_);have:α⁻¹*(1+(α⁻¹*ξ)^2)⁻¹=α/(α^2+ξ^2):=by field_simp[b_.ne',(by positivity:α^2+ξ^2≠0)];try ring
  exact this
 have k_:Ĥ (fun ξ:ℝ=>((α/(α^2+ξ^2):ℝ):ℂ)):=Š.comp (Ő.div (by fun_prop) (fun ξ=>by positivity));have AV:∫ξ:ℝ,α/(α^2+ξ^2)=Ì:=by
  have h1:=Ŭ α 0 b_;simp only[aP,ϕ,ă,gA,ŀ,Ds,PT,Is,cY,ϳ]at h1;have h2:((∫ξ:ℝ,α/(α^2+ξ^2):ℝ):ℂ)=(α:ℂ)⁻¹*∫ξ:ℝ,((1+(ξ/α)^2:ℝ):ℂ)⁻¹:=by
   have SH:((∫ξ:ℝ,α/(α^2+ξ^2):ℝ):ℂ)=∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ):=(integral_ofReal (f:=fun ξ:ℝ=>α/(α^2+ξ^2))).symm;rw[SH,←Ù];refine Ł (Ä fun ξ=>?_);dsimp only;have:α/(α^2+ξ^2)=α⁻¹*(1+(ξ/α)^2)⁻¹:=by field_simp[b_.ne',(by positivity:α^2+ξ^2≠0)];try ring
   rw[this];push_cast;ring
  rw[h1]at h2;have vV:(α:ℂ)≠0:=by exact_mod_cast b_.ne'
  have h3:((∫ξ:ℝ,α/(α^2+ξ^2):ℝ):ℂ)=(Ì:ℂ):=by rw[h2];field_simp[vV];try ring
  exact_mod_cast h3
 have k7:∀n:ℕ,1≤n→∀u:ℝ,‖((n:ℝ):ℂ)^(-(1+Á*u))‖=1/(n:ℝ):=by
  intro n hn u;have Ć:(0:ℝ)<(n:ℝ):=by positivity
  rw[Ď Ć];simp only[bR,ag,cD,dU,iA,ă,iB,ce,aP,pM,ax,Ξ,aS]
 have ro:∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+α+Á*y))=((Ì:ℂ)⁻¹)*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+Á*(y+ξ)))):=by
  have kx:∀n:ℕ,a n*((n:ℝ):ℂ)^(-(1+α+Á*y))=((Ì:ℂ)⁻¹)*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Á*(y+ξ)))):=by
   intro n;by_cases hn:n=0;·subst hn;simp[rN]
   ·have es:1≤n:=by omega
    have ms:((n:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(n:ℝ)≠0)
    have bh:((n:ℝ):ℂ)^(-(1+α+Á*y))=((n:ℝ):ℂ)^(-(1+Á*y))*((n:ℝ):ℂ)^(-(α:ℂ)):=by rw[←d6 _ _ ms];congr 1;ring
    rw[bh,zR n es];have Cs:a n*(((n:ℝ):ℂ)^(-(1+Á*y))*((Ì:ℂ)⁻¹*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*((n:ℝ):ℂ)^(-(Á*ξ))))=(Ì:ℂ)⁻¹*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Á*(y+ξ)))):=by
     rw[←ŏ,←ŏ,ak (a n*_) (Ì:ℂ)⁻¹,ŏ,←Ù];congr 1;refine Ł (Ä fun ξ=>?_);have OY:((n:ℝ):ℂ)^(-(1+Á*y))*((n:ℝ):ℂ)^(-(Á*ξ))=((n:ℝ):ℂ)^(-(1+Á*(y+ξ))):=by rw[←d6 _ _ ms];congr 1;push_cast;ring
     calc(a n*((n:ℝ):ℂ)^(-(1+Á*y)))*(((α/(α^2+ξ^2):ℝ):ℂ)*((n:ℝ):ℂ)^(-(Á*ξ)))=((α/(α^2+ξ^2):ℝ):ℂ)*(a n*(((n:ℝ):ℂ)^(-(1+Á*y))*((n:ℝ):ℂ)^(-(Á*ξ)))):=by ring
     _=((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Á*(y+ξ)))):=by rw[OY]
    exact Cs
  simp_rw[kx,Ś];congr 1;rw[←yx];·refine Ł (Ä fun ξ=>?_);dsimp only;rw[Ś]
  ·intro n;by_cases hn:n=0;·subst hn;simp[rN];exact e8
   ·have es:1≤n:=by omega
    have Ć:(0:ℝ)<(n:ℝ):=by positivity
    refine(aU.mul_const (‖a n‖/(n:ℝ))).aestronglyMeasurable|>fun _=>?_;have oZ:Ĥ (fun ξ:ℝ=>((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Á*(y+ξ))))):=by
     have Tb:Ĥ (fun ξ:ℝ=>((n:ℝ):ℂ)^(-(1+Á*(y+ξ)))):=by
      have aD:(fun ξ:ℝ=>((n:ℝ):ℂ)^(-(1+Á*(y+ξ))))=fun ξ:ℝ=>È (EL ((n:ℝ):ℂ)*(-(1+Á*((y:ℂ)+(ξ:ℂ))))):=by funext ξ;exact ý (by exact_mod_cast Ć.ne') _
      rw[aD];fun_prop
     exact(k_.mul (Ő.mul Tb))
    exact oZ.aestronglyMeasurable
  ·have gZ:∀n:ℕ,∫⁻ξ:ℝ,‖((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Á*(y+ξ))))‖ₑ≤ō (Ì*(‖a n‖/(n:ℝ))):=by
    intro n;by_cases hn:n=0;·subst hn;simp[rN]
    ·have es:1≤n:=by omega
     have aD:∀ξ:ℝ,‖((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Á*(y+ξ))))‖=(α/(α^2+ξ^2))*(‖a n‖/(n:ℝ)):=fun ξ=>by rw[ê,ê,Ô,Ê (by positivity),←jh,k7 n es];ring
     simp_rw[←Df,aD];rw[←ś (aU.mul_const _) (Ä fun _=>by positivity),bk,AV]
   refine ne_of_lt ((mM gZ).trans_lt ?_);rw[←g3 (fun n=>by positivity) (rs.mul_left Ì)];exact f8
 rw[ro,ê,jz,Ô,Ê kZ.le];set F1:ℝ→ℂ:=fun u=>∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+Á*u));have rR:∀u:ℝ,‖F1 u‖≤∑' n:ℕ,‖a n‖/(n:ℝ):=fun u=>by
  refine(ŗ ?_).trans (cJ (dP fun n=>?_))
  ·refine rs.of_nonneg_of_le (fun _=>ì _) fun n=>?_;by_cases hn:n=0;·subst hn;simp[rN]
   ·rw[ê,k7 n (by omega)];ring_nf;rfl
  ·by_cases hn:n=0;·subst hn;simp[rN]
   ·rw[ê,k7 n (by omega)];ring
 have tW:ö (fun ξ:ℝ=>((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)):=by
  have AC:Ĥ F1:=by
   refine continuous_tsum (fun n=>?_) rs fun n u=>?_
   ·by_cases hn:n=0;·subst hn;simp[rN];exact Ő
    ·have Ć:(0:ℝ)<(n:ℝ):=by positivity
     have aD:(fun u:ℝ=>a n*((n:ℝ):ℂ)^(-(1+Á*u)))=fun u:ℝ=>a n*È (EL ((n:ℝ):ℂ)*(-(1+Á*(u:ℂ)))):=by funext u;rw[ý (by exact_mod_cast Ć.ne')]
     rw[aD];fun_prop
   ·by_cases hn:n=0;·subst hn;simp[rN]
    ·rw[ê,k7 n (by omega)];ring_nf;rfl
  refine(aU.mul_const (∑' n:ℕ,‖a n‖/(n:ℝ))).mono' ?_ (Ä fun ξ=>?_);·exact(k_.mul (AC.comp (Ő.add ec))).aestronglyMeasurable
  ·rw[ê,Ô,Ê (by positivity)];exact Å (rR (y+ξ)) (by positivity)
 set S_in:=Ó (-(T/2)) (T/2);have fa:mL S_in:=ã;have v2:∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)=(∫ξ in S_in,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ))+(∫ξ in S_inᶜ,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)):=(gx fa tW).symm;have Hh:(fun ξ:ℝ=>((α/(α^2+ξ^2):ℝ):ℂ)*(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+Á*((y:ℂ)+(ξ:ℂ))))))=fun ξ=>((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ):=by funext ξ;simp only[F1,jh]
 rw[Hh,v2];have G6:‖∫ξ in S_in,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖≤Ì*B:=by
  calc‖∫ξ in S_in,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖≤∫ξ in S_in,‖((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖:=ı _
  _≤∫ξ in S_in,(α/(α^2+ξ^2))*B:=by refine ú tW.norm.integrableOn (aU.mul_const B).integrableOn fa fun ξ ND=>?_;rw[ê,Ô,Ê (by positivity)];have zA:|y+ξ|≤T:=(abs_add_le y ξ).trans (by linarith[ij.2 (Ŏ.1 ND)]);exact Å (O2 (y+ξ) zA) (by positivity)
  _≤∫ξ:ℝ,(α/(α^2+ξ^2))*B:=dq (aU.mul_const B) (Ä fun _=>by positivity)
  _=Ì*B:=by rw[bk,AV]
 have Cm:‖∫ξ in S_inᶜ,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖≤(4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
  have C3:∫ξ in S_inᶜ,α/(α^2+ξ^2)≤4*α/T:=by
   have Hs:S_inᶜ=Iio (-(T/2))∪Ioi (T/2):=by
    ext ξ;simp only[S_in,Set.mem_compl_iff,Ŏ,dz,iy,aB];constructor
    ·intro h;by_cases h1:ξ< -(T/2);·exact Or.inl h1
     ·exact Or.inr (Bf fun h2=>h ⟨A'.1 h1,h2⟩)
    ·rintro(h|h)⟨h1,h2⟩<;>linarith
   have kA:jE (Iio (-(T/2))) (Ioi (T/2)):=by rw[aV];intro ξ h1 h2;linarith[mem_Iio.1 h1,mem_Ioi.1 h2]
   rw[Hs,ő kA Ĕ aU.integrableOn aU.integrableOn];have TE:∫ξ in Ioi (T/2),α/(α^2+ξ^2)≤2*α/T:=by
    calc∫ξ in Ioi (T/2),α/(α^2+ξ^2)≤∫ξ in Ioi (T/2),α*ξ^(-2:ℝ):=by refine ú aU.integrableOn ((et (by norm_num:(-2:ℝ)< -1) (by positivity:(0:ℝ)<T/2)).const_mul α) Ĕ fun ξ ND=>?_;have wO:0<ξ:=lh (by positivity) (aB.1 ND);rw[show ξ^(-2:ℝ)=(ξ^2)⁻¹by rw[Ĳ wO.le,cp],←aw];exact ą b_.le (d_ wO) (by linarith[ÿ α])
    _=2*α/T:=by rw[Ù,gG (by norm_num:(-2:ℝ)< -1) (by positivity:(0:ℝ)<T/2)];norm_num;rw[Ξ];field_simp[aZ.ne'];try ring
   have TF:∫ξ in Iio (-(T/2)),α/(α^2+ξ^2)=∫ξ in Ioi (T/2),α/(α^2+ξ^2):=by
    have z4:=qg (Þ:vo ℝ);have xR:Vr⁻¹' Ioi (T/2)=Iio (-(T/2)):=by ext ξ;simp[lt_neg]
    have h1:=z4.setIntegral_preimage_emb yM (fun ξ:ℝ=>α/(α^2+ξ^2)) (Ioi (T/2));rw[xR]at h1;rw[←h1];refine ð sF fun ξ _=>by simp
   linarith[show 2*α/T+2*α/T=4*α/T by ring]
  calc‖∫ξ in S_inᶜ,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖≤∫ξ in S_inᶜ,‖((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖:=ı _
  _≤∫ξ in S_inᶜ,(α/(α^2+ξ^2))*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by refine ú tW.norm.integrableOn (aU.mul_const _).integrableOn fa.compl fun ξ _=>?_;rw[ê,Ô,Ê (by positivity)];exact Å (rR (y+ξ)) (by positivity)
  _=(∫ξ in S_inᶜ,α/(α^2+ξ^2))*(∑' n:ℕ,‖a n‖/(n:ℝ)):=bk _ _
  _≤(4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=Ï C3 (dx fun _=>by positivity)
 have MS:2≤Ì:=by linarith[qP]
 have pu:=(a6 _ _).trans (add_le_add G6 Cm);calc Ì⁻¹*‖(∫ξ in S_in,_)+(∫ξ in S_inᶜ,_)‖≤Ì⁻¹*(Ì*B+(4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ))):=Å pu (by positivity)
 _=B+(4/Ì)*(α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by field_simp[kZ.ne'];try ring
 _≤B+(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
  have Pr:4/Ì≤2:=by rw[Ņ kZ];linarith
  have rD:0≤(α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=Ř (by positivity) (dx fun _=>by positivity);have h1:=Ï Pr rD;linarith[show 2*((α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)))=(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ))by ring]
lemma cy(p:ℕ)(hp:Ü p)(yF:5≤p)(h:ℕ→ℂ)(BC:h 1=1)(c9:∀n,‖h n‖≤1)(s:ℂ)(hs:1≤ s.re):let Fp:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s);let Ih:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ);let z:=h p*((p:ℝ):ℂ)^(-s);(3/4:ℝ)≤‖Fp‖∧‖Ih/Fp-(z*(À (p:ℝ):ℂ))/(1-z)‖≤14*À (p:ℝ)/((p:ℝ)^2)∧(s.re=1→‖Fp‖≤Â (z.re+4/((p:ℝ)^2))):=by
 have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
 have s0:(5:ℝ)≤(p:ℝ):=by exact_mod_cast yF
 have b':0≤À (p:ℝ):=ä (by linarith);have rK:∀k:ℕ,‖((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤(1/(p:ℝ))^k:=fun k=>by
  rw[Ď ĕ];have sY:(-(k:ℂ)*s).re=-(k:ℝ)*s.re:=by simp
  rw[sY,š,aS,←ŋ,←Ĳ ĕ.le];exact Ę (by linarith) (by nlinarith)
 have γ:∀k:ℕ,‖h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤(1/(p:ℝ))^k:=fun k=>by
  rw[ê];calc‖h (p^k)‖*‖((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤1*(1/(p:ℝ))^k:=ĸ (c9 _) (rK k) (ì _) ň
  _=(1/(p:ℝ))^k:=ŀ _
 have iC:ë (fun k:ℕ=>(1/(p:ℝ))^k):=Ā (by positivity) (by rw[Ŋ ĕ];linarith);have rr:ë (fun k:ℕ=>h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)):=iC.of_norm_bounded γ;have oU:ë (fun k:ℕ=>h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ)):=by
  have LW:ë (fun k:ℕ=>(2*À (p:ℝ))*(2/(p:ℝ))^k):=(Ā (by positivity) (by rw[Ŋ ĕ];linarith)).mul_left _;refine LW.of_norm_bounded fun k=>?_;rw[ê,Ô,Ê (by positivity)];have np:(k:ℝ)≤2*(2:ℝ)^k:=by
   have:k≤2*2^k:=by linarith[cS (n:=k)]
   exact_mod_cast this
  calc‖h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖*((k:ℝ)*À (p:ℝ))≤(1/(p:ℝ))^k*((2*(2:ℝ)^k)*À (p:ℝ)):=ĸ (γ k) (Ï np b') (by positivity) (by positivity)
  _=(2*À (p:ℝ))*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[az];ring
  _=(2*À (p:ℝ))*(2/(p:ℝ))^k:=by congr 2;ring
 dsimp only;set z:ℂ:=h p*((p:ℝ):ℂ)^(-s)with rn;have iw:‖z‖≤1/(p:ℝ):=by have:=γ 1;simp only[va,ϔ,qc,ŀ]at this;exact this
 have vX:‖z‖≤1/5:=iw.trans (by rw[ģ ĕ (by norm_num)];linarith);set RF:ℂ:=∑' k:ℕ,h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s);set qs:ℂ:=∑' k:ℕ,h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)*((((k+2:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ);have gp:(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s))=1+z+RF:=by have tz:ë (fun b:ℕ=>h (p^(b+1))*((p:ℝ):ℂ)^(-((b+1:ℕ):ℂ)*s)):=rr.comp_injective (lm 1);rw[rr.tsum_eq_zero_add,tz.tsum_eq_zero_add];simp[BC,rn,RF,gH]
 have nS:(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))=z*(À (p:ℝ):ℂ)+qs:=by have rq:ë (fun b:ℕ=>h (p^(b+1))*((p:ℝ):ℂ)^(-((b+1:ℕ):ℂ)*s)*((((b+1:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)):=oU.comp_injective (lm 1);rw[oU.tsum_eq_zero_add,rq.tsum_eq_zero_add];simp[rn,qs,gH]
 have ly:=dH (p:ℝ) s0;have rO:‖RF‖≤2/(p:ℝ)^2:=by have oa:ë (fun k:ℕ=>(1/(p:ℝ))^(k+2)):=iC.comp_injective (lm 2);have h1:‖RF‖≤∑' k:ℕ,(1/(p:ℝ))^(k+2):=(ŗ (oa.of_nonneg_of_le (fun _=>ì _) (fun k=>γ (k+2)))).trans ((oa.of_nonneg_of_le (fun _=>ì _) (fun k=>γ (k+2))).tsum_le_tsum (fun k=>γ (k+2)) oa);exact h1.trans ly.1
 have pD:‖qs‖≤4*À (p:ℝ)/(p:ℝ)^2:=by
  have ty:ë (fun k:ℕ=>((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2)):=by
   have k6:ë (fun k:ℕ=>(2/(p:ℝ)^2)*(2/(p:ℝ))^k):=(Ā (by positivity) (by rw[Ŋ ĕ];linarith)).mul_left _;refine k6.of_nonneg_of_le (fun _=>by positivity) fun k=>?_;have np:((k+2:ℕ):ℝ)≤2*(2:ℝ)^k:=by
    have:k+2≤2*2^k:=by induction k with|zero=>norm_num|succ m ih=>rw[pP];omega
    exact_mod_cast this
   have lH:(1/(p:ℝ))^(k+2)=(1/(p:ℝ)^2)*(1/(p:ℝ))^k:=by rw[nY,š];ring
   rw[lH];calc((k+2:ℕ):ℝ)*((1/(p:ℝ)^2)*(1/(p:ℝ))^k)≤(2*(2:ℝ)^k)*((1/(p:ℝ)^2)*(1/(p:ℝ))^k):=by gcongr
   _=(2/(p:ℝ)^2)*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[az];ring
   _=(2/(p:ℝ)^2)*(2/(p:ℝ))^k:=by congr 2;ring
  have p5:∀k:ℕ,‖h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)*((((k+2:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)‖≤À (p:ℝ)*(((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2)):=fun k=>by rw[ê,Ô,Ê (by positivity)];have h1:=γ (k+2);nlinarith[Ï h1 (by positivity:0≤((k+2:ℕ):ℝ)*À (p:ℝ))]
  have nM:=ty.mul_left (À (p:ℝ));have h1:‖qs‖≤À (p:ℝ)*∑' k:ℕ,((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2):=by rw[←Ś];exact(ŗ (nM.of_nonneg_of_le (fun _=>ì _) p5)).trans ((nM.of_nonneg_of_le (fun _=>ì _) p5).tsum_le_tsum p5 nM)
  calc‖qs‖≤À (p:ℝ)*(4/(p:ℝ)^2):=h1.trans (Å ly.2 b')
  _=4*À (p:ℝ)/(p:ℝ)^2:=by ring
 have wt:(3/4:ℝ)≤‖∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖:=by
  rw[gp];have h1:‖z+RF‖≤1/5+1/20:=by
   have LC:‖RF‖≤1/20:=by
    have D7:ë (fun k:ℕ=>(1/25:ℝ)*(1/5:ℝ)^k):=(Ā (by norm_num) (by norm_num)).mul_left _;have Ka:∀k:ℕ,‖h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)‖≤(1/25:ℝ)*(1/5:ℝ)^k:=fun k=>by
     have TX:1/(p:ℝ)≤1/5:=by rw[ģ ĕ (by norm_num)];linarith
     calc‖h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)‖≤(1/(p:ℝ))^(k+2):=γ (k+2)
     _≤(1/5:ℝ)^(k+2):=ē (by positivity) TX _
     _=(1/25:ℝ)*(1/5:ℝ)^k:=by rw[nY];ring
    have DJ:ë (fun k:ℕ=>‖h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)‖):=D7.of_nonneg_of_le (fun _=>ì _) Ka;calc‖RF‖≤∑' k:ℕ,‖h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)‖:=ŗ DJ
    _≤∑' k:ℕ,(1/25:ℝ)*(1/5:ℝ)^k:=DJ.tsum_le_tsum Ka D7
    _=(1/25:ℝ)*(1-1/5:ℝ)⁻¹:=by rw[Ś,av (by norm_num) (by norm_num)]
    _=1/20:=by norm_num
   exact(a6 z RF).trans (by linarith)
  have h2:(1:ℝ)-‖z+RF‖≤‖(1:ℂ)+(z+RF)‖:=by have:=fh (1:ℂ) (-(z+RF));rw[ni,pN,nf]at this;exact this
  rw[gH];linarith
 have Da:(4/5:ℝ)≤‖(1:ℂ)-z‖:=by have:=fh (1:ℂ) z;simp only[ni]at this;linarith
 refine⟨wt,?_,?_⟩
 ·set Fp:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s);set Ih:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ);have ws:Fp≠0:=h_.1 (by linarith);have tX:(1:ℂ)-z≠0:=h_.1 (by linarith);have jG:Ih/Fp-z*(À (p:ℝ):ℂ)/(1-z)=(-2*z^2*(À (p:ℝ):ℂ)+qs*(1-z)-RF*z*(À (p:ℝ):ℂ))/(Fp*(1-z)):=by rw[Dp _ _ ws tX];congr 1;rw[gp,nS];ring
  rw[jG,lg,ê];have Co:‖-2*z^2*(À (p:ℝ):ℂ)+qs*(1-z)-RF*z*(À (p:ℝ):ℂ)‖≤8*À (p:ℝ)/(p:ℝ)^2:=by
   have h1:‖-2*z^2*(À (p:ℝ):ℂ)‖≤2*À (p:ℝ)/(p:ℝ)^2:=by
    rw[ê,ê,nf,ji,sE,Ô,Ê b'];have:‖z‖^2≤1/(p:ℝ)^2:=by
     calc‖z‖^2≤(1/(p:ℝ))^2:=ι (by linarith[ì z]) iw
     _=1/(p:ℝ)^2:=by rw[š]
    calc 2*‖z‖^2*À (p:ℝ)≤2*(1/(p:ℝ)^2)*À (p:ℝ):=by gcongr
    _=2*À (p:ℝ)/(p:ℝ)^2:=by ring
   have h2:‖qs*(1-z)‖≤5*À (p:ℝ)/(p:ℝ)^2:=by
    rw[ê];have Px:‖(1:ℂ)-z‖≤6/5:=(e6 1 z).trans (by simp;linarith);calc‖qs‖*‖(1:ℂ)-z‖≤(4*À (p:ℝ)/(p:ℝ)^2)*(6/5):=ĸ pD Px (ì _) (by positivity)
    _≤5*À (p:ℝ)/(p:ℝ)^2:=by
     have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
     linarith[show(4*À (p:ℝ)/(p:ℝ)^2)*(6/5)=(24/5)*(À (p:ℝ)/(p:ℝ)^2)by ring,show 5*À (p:ℝ)/(p:ℝ)^2=5*(À (p:ℝ)/(p:ℝ)^2)by ring]
   have h3:‖RF*z*(À (p:ℝ):ℂ)‖≤À (p:ℝ)/(p:ℝ)^2:=by
    rw[ê,ê,Ô,Ê b'];calc‖RF‖*‖z‖*À (p:ℝ)≤(2/(p:ℝ)^2)*(1/5)*À (p:ℝ):=by gcongr
    _≤À (p:ℝ)/(p:ℝ)^2:=by
     have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
     linarith[show(2/(p:ℝ)^2)*(1/5)*À (p:ℝ)=(2/5)*(À (p:ℝ)/(p:ℝ)^2)by ring]
   have pu:‖-2*z^2*(À (p:ℝ):ℂ)+qs*(1-z)-RF*z*(À (p:ℝ):ℂ)‖≤‖-2*z^2*(À (p:ℝ):ℂ)‖+‖qs*(1-z)‖+‖RF*z*(À (p:ℝ):ℂ)‖:=(e6 _ _).trans (add_le_add (a6 _ _) ϫ);linarith[show 2*À (p:ℝ)/(p:ℝ)^2+5*À (p:ℝ)/(p:ℝ)^2+À (p:ℝ)/(p:ℝ)^2=8*À (p:ℝ)/(p:ℝ)^2 by ring]
  have rJ:(3/5:ℝ)≤‖Fp‖*‖(1:ℂ)-z‖:=by nlinarith
  calc‖-2*z^2*(À (p:ℝ):ℂ)+qs*(1-z)-RF*z*(À (p:ℝ):ℂ)‖/(‖Fp‖*‖(1:ℂ)-z‖)≤(8*À (p:ℝ)/(p:ℝ)^2)/(3/5):=mH (by positivity) Co (by norm_num) rJ
  _≤14*À (p:ℝ)/(p:ℝ)^2:=by
   have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
   linarith[show(8*À (p:ℝ)/(p:ℝ)^2)/(3/5)=(40/3)*(À (p:ℝ)/(p:ℝ)^2)by ring,show 14*À (p:ℝ)/(p:ℝ)^2=14*(À (p:ℝ)/(p:ℝ)^2)by ring]
 ·intro _;rw[gp];have C':‖(1:ℂ)+z‖^2≤Â (2*z.re+‖z‖^2):=by
   have aD:‖(1:ℂ)+z‖^2=1+2*z.re+‖z‖^2:=by rw[←ĺ,bb];simp only[ag,cD,jk,je,h7];rw[←ĺ,bb];ring
   rw[aD];exact Ú (2*z.re+‖z‖^2)|>fun h=>by linarith
  have H4:‖(1:ℂ)+z‖≤Â (z.re+‖z‖^2/2):=by
   have iW:(Â (z.re+‖z‖^2/2))^2=Â (2*z.re+‖z‖^2):=by rw[sq,←ě];congr 1;ring
   nlinarith[Ý (z.re+‖z‖^2/2),ì ((1:ℂ)+z)]
  have B4:-(1/5:ℝ)≤z.re:=by linarith[(ij.1 (bA z|>.trans vX)).1]
  have CM:(4/5:ℝ)≤Â (z.re+‖z‖^2/2):=by
   have h1:(4/5:ℝ)≤Â (-(1/5:ℝ)):=by linarith[Ú (-(1/5:ℝ))]
   exact h1.trans (þ.2 (by linarith[ÿ ‖z‖]))
  have B3:‖z‖^2≤1/(p:ℝ)^2:=by
   calc‖z‖^2≤(1/(p:ℝ))^2:=ι (by linarith[ì z]) iw
   _=1/(p:ℝ)^2:=by rw[š]
  calc‖1+z+RF‖≤‖(1:ℂ)+z‖+‖RF‖:=a6 _ _
  _≤Â (z.re+‖z‖^2/2)+2/(p:ℝ)^2:=add_le_add H4 rO
  _≤Â (z.re+‖z‖^2/2)*(1+(5/2)/(p:ℝ)^2):=by
   have:2/(p:ℝ)^2≤Â (z.re+‖z‖^2/2)*((5/2)/(p:ℝ)^2):=by
    have:0≤1/(p:ℝ)^2:=by positivity
    nlinarith[show 2/(p:ℝ)^2=2*(1/(p:ℝ)^2)by ring,show(5/2)/(p:ℝ)^2=(5/2)*(1/(p:ℝ)^2)by ring]
   linarith
  _≤Â (z.re+‖z‖^2/2)*Â ((5/2)/(p:ℝ)^2):=Å (by linarith[Ú ((5/2)/(p:ℝ)^2)]) (Ý _).le
  _=Â (z.re+‖z‖^2/2+(5/2)/(p:ℝ)^2):=(ě _ _).symm
  _≤Â (z.re+4/(p:ℝ)^2):=þ.2 (by
   have:0≤1/(p:ℝ)^2:=by positivity
   linarith[show(5/2)/(p:ℝ)^2=(5/2)*(1/(p:ℝ)^2)by ring,show 4/(p:ℝ)^2=4*(1/(p:ℝ)^2)by ring])
set_option maxHeartbeats 1600000 in lemma jY(x T M:ℝ)(hx:Â 16≤x)(HJ:1≤T)(xf:T≤À x)(HO:0≤M):let L:=À x;let A:=Â 30*L*Â (-M);let D:=2*Â 24*L;let m:ℝ→ℝ:=fun α=>min L (1/α);(∫α in ô (0:ℝ) 1,min A (2/α)*m α)≤64*Â 30*L*Â (-M)*(M+1)∧(∫α in ô (0:ℝ) 1,(D*α/T)*m α)≤2*Â 24*L/T∧(∫α in ô (0:ℝ) 1,Ø (m α/T))≤2*L/T∧(∫α in ô (0:ℝ) 1,m α^2/T)≤2*L/T:=by
 have dh:0<x:=è (Ý 16) hx;set L:=À x;have Q6:16≤L:=by have:=ß (Ý 16) hx;rwa[ā]at this
 have bZ:0<L:=by linarith
 have aZ:0<T:=by linarith
 set A:=Â 30*L*Â (-M);set D:=2*Â 24*L;set m:ℝ→ℝ:=fun α=>min L (1/α);have i0:0<A:=by positivity
 have Ϲ:1/L<1:=by rw[Ŋ bZ];linarith
 have GD:∫α in ô (0:ℝ) 1,m α^2/T≤2*L/T:=by
  have bh:ô (0:ℝ) 1=ô 0 (1/L)∪ô (1/L) 1:=(bd (by positivity) Ϲ.le).symm;have Al:Ð (fun α:ℝ=>m α^2/T) (ô 0 (1/L)):=by
   have aD:gv (fun α:ℝ=>m α^2/T) (fun _=>L^2/T) (ô 0 (1/L)):=fun α b_=>by have h1:L≤1/α:=(ń b_.1).2 (by have:=(ń bZ).1 b_.2;linarith);dsimp only[m];rw[gE h1]
   exact(ħ (hs:=aK.ne)).congr_fun aD.symm ï
  have Ak:Ð (fun α:ℝ=>m α^2/T) (ô (1/L) 1):=by
   have aD:gv (fun α:ℝ=>m α^2/T) (fun α=>(1/α)^2/T) (ô (1/L) 1):=fun α b_=>by have ϣ:0<α:=lh (by positivity) b_.1;have h1:1/α≤L:=(Ņ ϣ).2 (by have:=(eb bZ).1 b_.1;linarith);dsimp only[m];rw[fi h1]
   have oZ:ContinuousOn (fun α:ℝ=>(1/α)^2/T) (Ó (1/L) 1):=by refine un (Nk (un Ϻ cF fun α b_=>(è (by positivity) b_.1).ne') 2) Ϻ (fun _ _=>aZ.ne')
   exact(oZ.integrableOn_Icc.mono_set aC).congr_fun aD.symm ï
  rw[bh,ő (Γ ϫ) ï Al Ak];have M4:∫α in ô (0:ℝ) (1/L),m α^2/T=L/T:=by
   have aD:gv (fun α:ℝ=>m α^2/T) (fun _=>L^2/T) (ô 0 (1/L)):=fun α b_=>by have h1:L≤1/α:=(ń b_.1).2 (by have:=(ń bZ).1 b_.2;linarith);dsimp only[m];rw[gE h1]
   rw[ð ï aD,cN,ğ,bW (by positivity),pM];field_simp[bZ.ne',aZ.ne']
  have M3:∫α in ô (1/L) 1,m α^2/T≤L/T:=by
   have aD:gv (fun α:ℝ=>m α^2/T) (fun α=>(1/T)*α^(-2:ℝ)) (ô (1/L) 1):=fun α b_=>by have ϣ:0<α:=lh (by positivity) b_.1;have h1:1/α≤L:=(Ņ ϣ).2 (by have:=(eb bZ).1 b_.1;linarith);dsimp only[m];rw[fi h1,Ĳ ϣ.le,cp,š];ring
   rw[ð ï aD,Ù,←î Ϲ.le,ea (Or.inr ⟨by norm_num,by intro h;rw[ņ Ϲ.le]at h;linarith[h.1,show(0:ℝ)<1/L by positivity]⟩)];have lH:(1/L)^((-2:ℝ)+1)=L:=by rw[show(-2:ℝ)+1=-1 by norm_num,Ξ,aS,I4]
   rw[kP,lH];have:(1/T)*((1-L)/(-2+1))=(L-1)/T:=by ring
   rw[this];exact ñ (by linarith) aZ.le
  linarith[show L/T+L/T=2*L/T by ring]
 have GE:∫α in ô (0:ℝ) 1,Ø (m α/T)≤2*L/T:=by
  have k6:Ð (fun α:ℝ=>(1/Ø T)*α^(-(1/2:ℝ))) (ô 0 1):=by have h1:bl (fun α:ℝ=>α^(-(1/2:ℝ))) Þ 0 1:=jd (by norm_num);exact(mY ň).1 (h1.const_mul _)
  have mv:Ð (fun α:ℝ=>Ø (m α/T)) (ô 0 1):=by
   refine k6.mono' ?_ ?_;·exact(((ü.min (ü.div ŭ)).div_const T).sqrt).aestronglyMeasurable
   ·refine(Ϗ ï).2 (Ä fun α b_=>?_);rw[Ê (Ě _)];have gZ:m α/T≤(1/α)/T:=ñ (Ũ _ _) aZ.le;calc Ø (m α/T)≤Ø ((1/α)/T):=ck gZ
    _=(1/Ø T)*α^(-(1/2:ℝ)):=by rw[Bk,ak α T,o' ň,uf,co aZ.le,←j7,Ĳ b_.1.le,←ϡ,←aS (Ø α)]
  have OC:∫α in ô (0:ℝ) 1,Ø (m α/T)≤∫α in ô (0:ℝ) 1,(1/Ø T)*α^(-(1/2:ℝ)):=by
   refine ú mv k6 ï fun α b_=>?_;have gZ:m α/T≤(1/α)/T:=ñ (Ũ _ _) aZ.le;calc Ø (m α/T)≤Ø ((1/α)/T):=ck gZ
   _=(1/Ø T)*α^(-(1/2:ℝ)):=by rw[Bk,ak α T,o' ň,uf,co aZ.le,←j7,Ĳ b_.1.le,←ϡ,←aS (Ø α)]
  have Lc:∫α in ô (0:ℝ) 1,(1/Ø T)*α^(-(1/2:ℝ))=2/Ø T:=by rw[Ù,←î ň,ea (Or.inl (by norm_num))];rw[kP,Ew (by norm_num)];ring
  have zB:2/Ø T≤2*L/T:=by
   rw[ģ (kN.2 aZ) aZ];have h1:T≤L*Ø T:=by have iW:Ø T≥1:=qQ.2 HJ;nlinarith[xf]
   linarith
  exact OC.trans (Lc.le.trans zB)
 have GF:∫α in ô (0:ℝ) 1,(D*α/T)*m α≤2*Â 24*L/T:=by
  have mv:Ð (fun α:ℝ=>(D*α/T)*m α) (ô 0 1):=by
   refine(ħ (hs:=aK.ne) (C:=D/T)).mono' ?_ ?_;·exact(((ü.mul ŭ).div_const T).mul (ü.min (ü.div ŭ))).aestronglyMeasurable
   ·refine(Ϗ ï).2 (Ä fun α b_=>?_);have Ky:0≤ m α:=en bZ.le (bi ň b_.1.le);have LQ:0≤D:=by positivity
    rw[Ê (Ř (bi (Ř LQ b_.1.le) aZ.le) Ky)];have h1:α*m α≤1:=by
     calc α*m α≤α*(1/α):=Å (Ũ _ _) b_.1.le
     _=1:=r7 b_.1.ne'
    calc(D*α/T)*m α=(D/T)*(α*m α):=by ring
    _≤(D/T)*1:=Å h1 (by positivity)
    _=D/T:=ϳ _
  calc
  ∫α in ô (0:ℝ) 1,(D*α/T)*m α≤∫Rm in ô (0:ℝ) 1,(D/T):=by
   refine ú mv (ħ (hs:=aK.ne)) ï fun α b_=>?_;have h1:α*m α≤1:=by
    calc α*m α≤α*(1/α):=Å (Ũ _ _) b_.1.le
    _=1:=r7 b_.1.ne'
   calc(D*α/T)*m α=(D/T)*(α*m α):=by ring
   _≤(D/T)*1:=Å h1 (by positivity)
   _=D/T:=ϳ _
  _=D/T:=by rw[cN,ğ,bW ň];ring
 have GG:∫α in ô (0:ℝ) 1,min A (2/α)*m α≤64*Â 30*L*Â (-M)*(M+1):=by
  have Cu:ao (fun α:ℝ=>min A (2/α)*m α):=(ü.min (ü.div ŭ)).mul (ü.min (ü.div ŭ));have AH:∀α∈ô (0:ℝ) 1,min A (2/α)*m α≤A*L:=fun α b_=>ĸ (a7 _ _) (a7 _ _) (en bZ.le (bi ň b_.1.le)) i0.le;have el:∀a b:ℝ,0≤a→a≤b→b≤1→Ð (fun α:ℝ=>min A (2/α)*m α) (ô a b):=by intro a b ha tS hb;have ϰ:ô a b⊆ô 0 1:=fun α b_=>⟨dk ha b_.1,b_.2.trans hb⟩;refine(ħ (hs:=aK.ne) (C:=A*L)).mono' Cu.aestronglyMeasurable ?_;refine(Ϗ ï).2 (Ä fun α b_=>?_);have tu:=ϰ b_;rw[Ê (Ř (en i0.le (bi (by norm_num) tu.1.le)) (en bZ.le (bi ň tu.1.le)))];exact AH α tu
  set ϯ:=1/L;set ϥ:=min 1 (2/A);have Ϫ:0<ϯ:=by positivity
  have ϸ:0<ϥ:=lt_min gD (by positivity);have aY:ϥ≤1:=a7 _ _;by_cases nR:ϥ≤ϯ
  ·have kw:ϥ=2/A:=by
    have w4:2/A≤1:=by by_contra h;push_neg at h;have:ϥ=1:=gE h.le;linarith
    exact fi w4
   have A3:2*L≤A:=by
    have h1:2/A≤1/L:=by linarith
    rw[ģ i0 bZ]at h1;linarith
   have F9:ô (0:ℝ) 1=ô 0 ϥ∪(ô ϥ ϯ∪ô ϯ 1):=by rw[bd nR Ϲ.le,bd ϸ.le (nR.trans Ϲ.le)]
   rw[F9,ő (lo.2 ⟨Γ ϫ,Γ nR⟩) (ï.union ï) (el 0 ϥ ϫ ϸ.le aY) ((el ϥ ϯ ϸ.le nR Ϲ.le).union (el ϯ 1 Ϫ.le Ϲ.le ϫ)),ő (Γ ϫ) ï (el ϥ ϯ ϸ.le nR Ϲ.le) (el ϯ 1 Ϫ.le Ϲ.le ϫ)];have M4:∫α in ô (0:ℝ) ϥ,min A (2/α)*m α≤2*L:=by
    calc∫α in ô (0:ℝ) ϥ,min A (2/α)*m α≤∫Rm in ô (0:ℝ) ϥ,A*L:=ú (el 0 ϥ ϫ ϸ.le aY) (ħ (hs:=aK.ne)) ï fun α b_=>AH α ⟨b_.1,b_.2.trans aY⟩
    _=A*L*ϥ:=by rw[cN,ğ,bW ϸ.le];ring
    _≤A*L*(2/A):=by gcongr;exact Ũ _ _
    _=2*L:=by field_simp[i0.ne']
   have M3:∫α in ô ϥ ϯ,min A (2/α)*m α≤60*L:=by
    have k8:ContinuousOn (fun α:ℝ=>2*L*α⁻¹) (Ó ϥ ϯ):=Ϻ.mul (qu.mono fun α b_=>(è ϸ b_.1).ne');calc∫α in ô ϥ ϯ,min A (2/α)*m α≤∫α in ô ϥ ϯ,2*L*α⁻¹:=by refine ú (el ϥ ϯ ϸ.le nR Ϲ.le) (k8.integrableOn_Icc.mono_set aC) ï fun α b_=>?_;have ϣ:0<α:=lh ϸ b_.1;have h1:=ĸ (Ũ A (2/α)) (a7 L (1/α)) (en bZ.le (by positivity)) (by positivity);linarith[show(2/α)*L=2*L*α⁻¹by ring]
    _=2*L*À (ϯ/ϥ):=by rw[Ù,←î nR,j8 ϸ Ϫ]
    _≤2*L*30:=by
     have nN:ϯ/ϥ≤Â 30:=by
      rw[kw];have h1:ϯ/(2/A)=Â 30*Â (-M)/2:=by simp only[ϯ,A];field_simp[bZ.ne',(Ý 30).ne',(Ý (-M)).ne']
      rw[h1];have h2:Â (-M)≤1:=eT.2 (by linarith);nlinarith[Ý 30]
     have uN:À (ϯ/ϥ)≤30:=by have:=ß (by positivity) nN;rwa[ā]at this
     nlinarith
    _=60*L:=by ring
   have TG:∫α in ô ϯ 1,min A (2/α)*m α≤2*L:=by
    have k8:ContinuousOn (fun α:ℝ=>2*α^(-2:ℝ)) (Ó ϯ 1):=Ϻ.mul (cF.rpow_const fun α b_=>Or.inl (è Ϫ b_.1).ne');calc
    ∫α in ô ϯ 1,min A (2/α)*m α≤∫α in ô ϯ 1,2*α^(-2:ℝ):=by
     refine ú (el ϯ 1 Ϫ.le Ϲ.le ϫ) (k8.integrableOn_Icc.mono_set aC) ï fun α b_=>?_;have ϣ:0<α:=lh Ϫ b_.1;have h1:=ĸ (Ũ A (2/α)) (Ũ L (1/α)) (by positivity) (by positivity);have h2:(2/α)*(1/α)=2*α^(-2:ℝ):=by rw[Ĳ ϣ.le,cp];ring
     linarith
    _=2*(L-1):=by
     rw[Ù,←î Ϲ.le,ea (Or.inr ⟨by norm_num,by intro h;rw[ņ Ϲ.le]at h;linarith[h.1]⟩)];have lH:ϯ^((-2:ℝ)+1)=L:=by simp only[ϯ];rw[show(-2:ℝ)+1=-1 by norm_num,Ξ,aS,I4]
     rw[kP,lH];ring
    _≤2*L:=by linarith
   have Hb:64*L≤64*Â 30*L*Â (-M)*(M+1):=by
    have:64*L≤32*A:=by linarith[A3]
    have:A≤A*(M+1):=Bh i0.le (by linarith);nlinarith[show 64*Â 30*L*Â (-M)*(M+1)=64*A*(M+1)by simp only[A];ring]
   linarith
  ·push_neg at nR;have F9:ô (0:ℝ) 1=ô 0 ϯ∪(ô ϯ ϥ∪ô ϥ 1):=by rw[bd nR.le aY,bd Ϫ.le (nR.le.trans aY)]
   rw[F9,ő (lo.2 ⟨Γ ϫ,Γ nR.le⟩) (ï.union ï) (el 0 ϯ ϫ Ϫ.le Ϲ.le) ((el ϯ ϥ Ϫ.le nR.le aY).union (el ϥ 1 ϸ.le aY ϫ)),ő (Γ ϫ) ï (el ϯ ϥ Ϫ.le nR.le aY) (el ϥ 1 ϸ.le aY ϫ)];have M4:∫α in ô (0:ℝ) ϯ,min A (2/α)*m α≤A:=by
    calc∫α in ô (0:ℝ) ϯ,min A (2/α)*m α≤∫Rm in ô (0:ℝ) ϯ,A*L:=ú (el 0 ϯ ϫ Ϫ.le Ϲ.le) (ħ (hs:=aK.ne)) ï fun α b_=>AH α ⟨b_.1,b_.2.trans Ϲ.le⟩
    _=A*L*ϯ:=by rw[cN,ğ,bW Ϫ.le];ring
    _=A:=by simp only[ϯ];field_simp[bZ.ne']
   have M3:∫α in ô ϯ ϥ,min A (2/α)*m α≤A*M:=by
    have k8:ContinuousOn (fun α:ℝ=>A*α⁻¹) (Ó ϯ ϥ):=Ϻ.mul (qu.mono fun α b_=>(è Ϫ b_.1).ne');calc∫α in ô ϯ ϥ,min A (2/α)*m α≤∫α in ô ϯ ϥ,A*α⁻¹:=by refine ú (el ϯ ϥ Ϫ.le nR.le aY) (k8.integrableOn_Icc.mono_set aC) ï fun α b_=>?_;have ϣ:0<α:=lh Ϫ b_.1;have h1:=ĸ (a7 A (2/α)) (Ũ L (1/α)) (by positivity) i0.le;linarith[show A*(1/α)=A*α⁻¹by ring]
    _=A*À (ϥ/ϯ):=by rw[Ù,←î nR.le,j8 Ϫ ϸ]
    _≤A*M:=by
     have nN:ϥ/ϯ≤Â M:=by
      calc ϥ/ϯ≤(2/A)/(1/L):=ñ (Ũ _ _) Ϫ.le
      _=2*Â (-30)*Â M:=by simp only[A];rw[ϵ,ϵ];field_simp[bZ.ne',(Ý 30).ne',(Ý M).ne']
      _≤1*Â M:=by
       have TT:2*Â (-30)≤1:=by rw[ϵ,mul_inv_le_iff₀ (Ý 30)];linarith[Ú 30]
       exact Ï TT (Ý M).le
      _=Â M:=ŀ _
     have uN:À (ϥ/ϯ)≤M:=by have:=ß (by positivity) nN;rwa[ā]at this
     exact Å uN i0.le
   have TG:∫α in ô ϥ 1,min A (2/α)*m α≤A:=by
    by_cases h1:1≤2/A;·have kw:ϥ=1:=gE h1;rw[kw,Set.Ioc_self,Measure.restrict_empty,integral_zero_measure];exact i0.le
    ·push_neg at h1;have kw:ϥ=2/A:=fi h1.le;have k8:ContinuousOn (fun α:ℝ=>2*α^(-2:ℝ)) (Ó ϥ 1):=Ϻ.mul (cF.rpow_const fun α b_=>Or.inl (è ϸ b_.1).ne');calc
     ∫α in ô ϥ 1,min A (2/α)*m α≤∫α in ô ϥ 1,2*α^(-2:ℝ):=by
      refine ú (el ϥ 1 ϸ.le aY ϫ) (k8.integrableOn_Icc.mono_set aC) ï fun α b_=>?_;have ϣ:0<α:=lh ϸ b_.1;have h2:=ĸ (Ũ A (2/α)) (Ũ L (1/α)) (by positivity) (by positivity);have h3:(2/α)*(1/α)=2*α^(-2:ℝ):=by rw[Ĳ ϣ.le,cp];ring
      linarith
     _=2*(ϥ⁻¹-1):=by rw[Ù,←î aY,ea (Or.inr ⟨by norm_num,by intro h;rw[ņ aY]at h;linarith[h.1]⟩)];rw[kP,show(-2:ℝ)+1=-1 by norm_num,Ξ];ring
     _≤2*ϥ⁻¹:=by linarith
     _=A:=by rw[kw];field_simp[i0.ne']
   have Hb:A+A*M+A≤64*Â 30*L*Â (-M)*(M+1):=by nlinarith[show 64*Â 30*L*Â (-M)*(M+1)=64*A*(M+1)by simp only[A];ring]
   linarith
 exact⟨GG,GF,GE,GD⟩
set_option maxHeartbeats 1600000 in lemma sol_L32:Ib:=by
 refine⟨10^21,Â 16,by positivity,?_⟩;intro x T M hx HJ xf HO h BC Ao c9 OM hM;have dh:0<x:=è (Ý 16) hx;have GY:16≤À x:=by have:=ß (Ý 16) hx;rwa[ā]at this
 have aZ:0<T:=by linarith
 have ł:0<Â 2:=Ý 2;have fE:Â 2≤x:=(þ.2 (by norm_num:(2:ℝ)≤16)).trans hx;set aI:=(Ã 5 ⌊x⌋₊).filter Ü with CX;have af:∀p∈aI,Ü p:=fun p hp=>(Æ.mp hp).2;have go:∀p∈aI,5≤p:=fun p hp=>(Ç.mp (Æ.mp hp).1).1;let ft:ℕ→ℂ:=fun n=>if Î aI n then h n else 0;let g:ℕ→ℂ:=fun n=>if Î aI n then∏p∈n.primeFactors,(h p)^(n.factorization p)else 0;have Aq:∀n∈Ã 1 ⌊x⌋₊,ft n=h n:=by
  intro n hn;by_cases LZ:2∣n∨3∣n
  ·simp only[ft,OM n LZ,fk];intro lG;exfalso;rcases LZ with h2|h3;·have:=go 2 (lG.2 2 (Ă.2 ⟨u8,h2,é.1 lG.1⟩));omega
   ·have:=go 3 (lG.2 3 (Ă.2 ⟨Nat.prime_three,h3,é.1 lG.1⟩));omega
  ·have lG:Î aI n:=by
    refine⟨(Ç.mp hn).1,fun p hp=>?_⟩;have ĭ:=ù hp;have rC:=Ĉ hp;have Kg:p≤⌊x⌋₊:=(ũ (Ç.mp hn).1 rC).trans (Ç.mp hn).2;have yF:5≤p:=by
     have:=ĭ.two_le;by_contra w4;have nq:p=2∨p=3∨p=4:=by omega
     rcases nq with rfl|rfl|rfl;·exact LZ (Or.inl rC)
     ·exact LZ (Or.inr rC)
     ·exact absurd ĭ (by norm_num)
    exact Æ.2 ⟨Ç.2 ⟨yF,Kg⟩,ĭ⟩
   simp[ft,lG]
 have Ar:∀n,‖ft n‖≤1:=fun n=>by
  simp only[ft];split_ifs;·exact c9 n
  ·simp
 have w7:∀n,‖g n‖≤1:=fun n=>by
  simp only[g];split_ifs;·rw[qb];exact oj (fun _ _=>by positivity) fun p _=>by rw[sE];exact pow_le_one₀ (ì _) (c9 p)
  ·simp
 have HB:=lI h c9 x ((þ.2 (by norm_num:(4:ℝ)≤16)).trans hx);set lR:ℝ→ℂ:=fun y=>∑n∈Ã 1 ⌊y⌋₊,h n*(À (n:ℝ):ℂ);have CZ:∀y:ℝ,y≤x→lR y=∑n∈Ã 1 ⌊y⌋₊,ft n*(À (n:ℝ):ℂ):=by intro y hy;refine É rfl fun n hn=>?_;have Ok:n∈Ã 1 ⌊x⌋₊:=Ç.2 ⟨(Ç.mp hn).1,(Ç.mp hn).2.trans (j4 hy)⟩;rw[Aq n Ok]
 have A6:∀y∈Ó (Â 2) x,‖lR y‖/(y^2*À y)≤4*∫α in ô (0:ℝ) 1,‖lR y‖/y^(2+2*α):=by
  intro y hy;have ϓ:0<y:=è ł hy.1;have pw:2≤À y:=by have:=ß ł hy.1;rwa[ā]at this
  have CF:∫α in ô (0:ℝ) 1,y^(-(2*α))=(1-y^(-2:ℝ))/(2*À y):=by
   have aD:(fun α:ℝ=>y^(-(2*α)))=fun α=>Â (-(2*À y)*α):=by funext α;rw[Ė ϓ];congr 1;ring
   rw[aD,←î (by norm_num:(0:ℝ)≤1),Es (f:=Â) (show-(2*À y)≠0 by linarith),integral_exp,ğ];have h1:Â (-(2*À y)*1)=y^(-2:ℝ):=by rw[Ė ϓ];congr 1;ring
   have h0:Â (-(2*À y)*0)=1:=by simp
   rw[h1,h0,inv_neg];ring
  have NK:y^(-2:ℝ)≤1/2:=by
   have h1:y^(-2:ℝ)≤(Â 2)^(-2:ℝ):=jm ł hy.1 (by norm_num);have h2:(Â 2)^(-2:ℝ)=Â (-4):=by rw[Ė ł,ā];ring_nf
   have h3:Â (-4)≤1/2:=by rw[ϵ,li (Ý 4) (by norm_num)];linarith[Ú 4]
   linarith
  have LV:1/À y≤4*∫α in ô (0:ℝ) 1,y^(-(2*α)):=by
   rw[CF];have gm:0<À y:=by linarith
   rw[Ņ gm];have cV:4*((1-y^(-2:ℝ))/(2*À y))*À y=2*(1-y^(-2:ℝ)):=by field_simp[gm.ne'];ring
   rw[cV];linarith
  have tO:∫α in ô (0:ℝ) 1,‖lR y‖/y^(2+2*α)=(‖lR y‖/y^2)*∫α in ô (0:ℝ) 1,y^(-(2*α)):=by rw[←Ù];refine ð ï fun α _=>?_;rw[Ω ϓ,cp,Ĳ ϓ.le];field_simp[ϓ.ne',(ϑ ϓ (2*α)).ne']
  rw[tO];have h1:‖lR y‖/(y^2*À y)=(‖lR y‖/y^2)*(1/À y):=by ring
  rw[h1,←ŏ,ak 4,ŏ];exact Å LV (by positivity)
 rcases gc x hx with⟨⟨o1,tT⟩,xY⟩;have C9:∀u:ℝ,|u|≤T→‖∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-(1+Á*u))‖≤Â 30*À x*Â (-M):=by
  intro u hu;have gn:∀m n:ℕ,Û m n→(h (m*n)*(((m*n:ℕ):ℝ):ℂ)^(-(1+Á*u)))=(h m*((m:ℝ):ℂ)^(-(1+Á*u)))*(h n*((n:ℝ):ℂ)^(-(1+Á*u))):=by
   intro m n d0;have IJ:h 0=0:=OM 0 (Or.inl (dvd_zero 2));by_cases hm:m=0;·subst hm;simp[IJ]
   ·by_cases hn:n=0;·subst hn;simp[IJ]
    ·rw[Ao m n d0,cm,Ϭ,cE (Č m) (Č n)];ring
  have He:=bw aI af (fun n=>h n*((n:ℝ):ℂ)^(-(1+Á*u))) (by simp[BC]) gn (fun p hp=>by
   have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
   have rG:=Ā (by positivity:0≤1/(p:ℝ)) (by rw[Ŋ ĕ];exact_mod_cast(af p hp).one_lt);refine rG.of_nonneg_of_le (fun _=>ì _) fun k=>?_;rw[ê,Ď (by exact_mod_cast ť (af p hp).pos k)];simp only[bR,ag,cD,dU,iA,ă,iB,ce,aP,pM,ax,Ξ,Ϣ,š];calc‖h (p^k)‖*((p:ℝ)^k)⁻¹≤1*((p:ℝ)^k)⁻¹:=by gcongr;exact c9 _
   _=1/(p:ℝ)^k:=by rw[ŀ,aS]);have zv:(∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-(1+Á*u)))=∏p∈aI,∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*(1+Á*u)):=by
   have h1:(fun n:ℕ=>ft n*((n:ℝ):ℂ)^(-(1+Á*u)))=fun n=>if Î aI n then h n*((n:ℝ):ℂ)^(-(1+Á*u))else 0:=by funext n;simp only[ft];split_ifs<;>simp
   rw[h1,←He.2];refine aN rfl fun p hp=>dP fun k=>?_;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
   congr 1;rw[Ϣ,ý (by exact_mod_cast(ť (af p hp).pos k).ne'),ý (by exact_mod_cast ĕ.ne'),←Ļ (gr ĕ.le k),←Ļ ĕ.le,Ĵ];congr 1;push_cast;ring
  rw[zv,qb];have CK:∀p∈aI,‖∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*(1+Á*u))‖≤Â ((h p*È (-Á*u*À (p:ℝ))).re/(p:ℝ)+4/(p:ℝ)^2):=by
   intro p hp;have ĭ:=af p hp;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast ĭ.pos
   have hb:=(cy p ĭ (go p hp) h BC c9 (1+Á*u) (by simp)).2.2 (by simp);have JA:(h p*((p:ℝ):ℂ)^(-(1+Á*u))).re=(h p*È (-Á*u*À (p:ℝ))).re/(p:ℝ):=by
    have AB:((p:ℝ):ℂ)^(-(1+Á*u))=((1/(p:ℝ):ℝ):ℂ)*È (-Á*u*À (p:ℝ)):=by
     rw[ý (by exact_mod_cast ĕ.ne'),←Ļ ĕ.le];have aD:(À (p:ℝ):ℂ)*-(1+Á*u)=(-(À (p:ℝ):ℝ):ℂ)+(-Á*u*À (p:ℝ)):=by push_cast;ring
     rw[aD,ŕ,←jf,←bQ,ϵ,Ϸ ĕ,aS]
    rw[AB,←ŏ,ak (h p),ŏ,Complex.re_ofReal_mul,aS,PZ]
   rwa[JA]at hb
  calc∏p∈aI,‖∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*(1+Á*u))‖≤∏p∈aI,Â ((h p*È (-Á*u*À (p:ℝ))).re/(p:ℝ)+4/(p:ℝ)^2):=Ϛ (fun _ _=>ì _) CK
  _=Â (∑p∈aI,((h p*È (-Á*u*À (p:ℝ))).re/(p:ℝ)+4/(p:ℝ)^2)):=(vi _ _).symm
  _≤Â (À (À x)+30-M):=by
   refine þ.2 ?_;rw[Ŕ];have Pd:=hM u hu;have wW:aI⊆(Ã 1 ⌊x⌋₊).filter Ü:=fun p hp=>by simp only[aI,Æ,Ç]at hp⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
   have Q4:M-2≤∑p∈aI,(1-(h p*È (-Á*u*À (p:ℝ))).re)/(p:ℝ):=by
    rw[←Finset.sum_sdiff wW]at Pd;have LZ:∑p∈(Ã 1 ⌊x⌋₊).filter Ü\aI,(1-(h p*È (-Á*u*À (p:ℝ))).re)/(p:ℝ)≤2:=by
     have Gh:(Ã 1 ⌊x⌋₊).filter Ü\aI⊆{2,3}:=by
      intro p hp;simp only[aI,kU,Æ,Ç,ė,bc]at hp⊢;have:=hp.1.2.two_le;have SU:p<5:=by by_contra UN;exact hp.2 ⟨⟨by omega,hp.1.1.2⟩,hp.1.2⟩
      have SL:p≠4:=fun h=>absurd (h▸hp.1.2) (by norm_num);omega
     calc
     ∑p∈(Ã 1 ⌊x⌋₊).filter Ü\aI,(1-(h p*È (-Á*u*À (p:ℝ))).re)/(p:ℝ)≤∑_p∈(Ã 1 ⌊x⌋₊).filter Ü\aI,(1:ℝ):=by
      refine Ò fun p hp=>?_;have ĭ:=(Æ.mp (kU.mp hp).1).2;have Oe:(2:ℝ)≤(p:ℝ):=by exact_mod_cast ĭ.two_le
      have sY:-1≤(h p*È (-Á*u*À (p:ℝ))).re:=by
       have h1:|(h p*È (-Á*u*À (p:ℝ))).re|≤1:=by
        calc|(h p*È (-Á*u*À (p:ℝ))).re|≤‖h p*È (-Á*u*À (p:ℝ))‖:=bA _
        _=‖h p‖*‖È ((-u*À (p:ℝ):ℝ)*Á)‖:=by rw[ê];congr 3;push_cast;ring
        _=‖h p‖*1:=by rw[ò]
        _≤1:=by linarith[c9 p]
       linarith[(ij.1 h1).1]
      rw[ϗ (by linarith)];linarith
     _≤∑_p∈({2,3}:Finset ℕ),(1:ℝ):=Õ Gh (fun _ _ _=>by norm_num)
     _=2:=by norm_num
    linarith
   have U5:∑p∈aI,(1:ℝ)/(p:ℝ)≤À (À x)+20:=by have Pc:3≤⌊x⌋₊:=aW (by norm_num;linarith[Ú 16]);have ha:=Õ (f:=fun p:ℕ=>(1:ℝ)/(p:ℝ)) wW (fun _ _ _=>by positivity);have hb:=eG ⌊x⌋₊ Pc;have hc:À (À (⌊x⌋₊:ℝ))≤À (À x):=ß (Ŧ (by exact_mod_cast(by omega:1<⌊x⌋₊))) (ß (by exact_mod_cast(by omega:0<⌊x⌋₊)) (Ċ dh.le));linarith
   have Sr:∑p∈aI,4/(p:ℝ)^2≤8:=by
    have ϰ:aI⊆Ã 2 ⌊x⌋₊:=fun p hp=>by simp only[aI,Æ,Ç]at hp⊢;omega
    have h1:∑p∈aI,4/(p:ℝ)^2≤4*∑n∈Ã 2 ⌊x⌋₊,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
     rw[à];refine(Õ ϰ (fun _ _ _=>by positivity)).trans (Ò fun n hn=>?_);have s1:2≤n:=(Ç.mp hn).1;have Ć:(0:ℝ)<(n:ℝ):=by positivity
     have eH:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
     have dt:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[eO (by omega:1≤n),ϔ]
     have jG:1/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ)):=by field_simp[Ć.ne',eH.ne'];linarith[dt]
     rw[jG,jA];exact ą (by norm_num) (kI eH Ć) (by rw[dt];nlinarith)
    have vZ:∑n∈Ã 2 ⌊x⌋₊,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))≤1:=by
     have h:∀k:ℕ,1≤k→∑n∈Ã 2 k,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))=1-1/(k:ℝ):=by
      intro k hk;induction k with
      |zero=>omega
      |succ j ih=>
       by_cases hj:j=0;·subst hj;simp
       ·have hI:Ã 2 (j+1)=insert (j+1) (Ã 2 j):=by ext r;simp only[Ç,ė];omega
        rw[hI,Ğ (by simp only[Ç];omega),ih (by omega)];simp only[dp];ring
     rw[h ⌊x⌋₊ (aW (by norm_num;linarith[Ú 16]))];linarith[show(0:ℝ)≤1/(⌊x⌋₊:ℝ)by positivity]
    linarith
   have cV:∑p∈aI,(h p*È (-Á*u*À (p:ℝ))).re/(p:ℝ)=(∑p∈aI,(1:ℝ)/(p:ℝ))-∑p∈aI,(1-(h p*È (-Á*u*À (p:ℝ))).re)/(p:ℝ):=by rw[←bD];refine É rfl fun p _=>by ring
   linarith
  _=Â 30*À x*Â (-M):=by rw[pO,ě,ě,Ϸ (by linarith)];ring
 set L:=À x;set A:=Â 30*L*Â (-M);set D:=2*Â 24*L;set m:ℝ→ℝ:=fun α=>min L (1/α);have bZ:0<L:=by linarith
 have G':ft 0=0:=by simp[ft,Î]
 have w8:ë (fun n:ℕ=>‖ft n‖/(n:ℝ)):=by
  refine o1.of_nonneg_of_le (fun _=>by positivity) fun n=>?_;simp only[ft];split_ifs;·exact ñ (c9 n) (Č n)
  ·simp
 have D4:(∑' n:ℕ,‖ft n‖/(n:ℝ))≤Â 24*L:=by
  refine(lA (fun n=>?_) w8 o1).trans tT;simp only[ft];split_ifs;·exact ñ (c9 n) (Č n)
  ·simp
 have mX:ao (fun y:ℝ=>‖lR y‖):=by have h1:(fun y:ℝ=>‖lR y‖)=(fun n:ℕ=>‖∑k∈Ã 1 n,h k*(À (k:ℝ):ℂ)‖)∘eN:=rfl;rw[h1];exact pg (bE _) cl
 have kB:∀y∈Ó (Â 2) x,‖lR y‖≤x*L:=by
  intro y hy;calc‖lR y‖≤∑n∈Ã 1 ⌊y⌋₊,‖h n*(À (n:ℝ):ℂ)‖:=ŧ _ _
  _≤∑_n∈Ã 1 ⌊y⌋₊,L:=by
   refine Ò fun n hn=>?_;have es:1≤n:=(Ç.mp hn).1;have p6:(n:ℝ)≤x:=(ϟ.2 (Ç.mp hn).2).trans ((Ċ (è ł hy.1).le).trans hy.2);rw[ê,Ô,Ê (ä (by exact_mod_cast es))];calc‖h n‖*À (n:ℝ)≤1*L:=ĸ (c9 n) (ß (by positivity) p6) (ä (by exact_mod_cast es)) ň
   _=L:=ŀ _
  _=(⌊y⌋₊:ℝ)*L:=by simp[dn]
  _≤x*L:=Ï ((Ċ (è ł hy.1).le).trans hy.2) bZ.le
 have v7:∀α∈ô (0:ℝ) 1,∫y in Ó (Â 2) x,‖lR y‖/y^(2+2*α)≤3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+300*Ø (m α/T)+300*Â 12*(m α^2/T):=by
  intro α b_;have ϣ:0<α:=b_.1;have qH:α≤1:=b_.2;have z6:1≤ m α:=en (by linarith) ((jc ϣ).2 qH);have cW:0< m α:=by linarith
  set fH:=min (A+D*α/T) (2/α);have Rd:0≤fH:=en (by positivity) (by positivity);have AY:∀y:ℝ,|y|≤T/2→‖∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-(1+α+Á*y))‖≤fH:=by
   intro y hy;refine en ?_ ?_
   ·have hp:=iv α T A ϣ HJ (by positivity) ft G' w8 C9 y hy;calc‖∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-(1+α+Á*y))‖≤A+(2*α/T)*(∑' n:ℕ,‖ft n‖/(n:ℝ)):=hp
    _≤A+(2*α/T)*(Â 24*L):=by gcongr
    _=A+D*α/T:=by simp only[D];ring
   ·have IE:=aj α ϣ qH;have DQ:∀n:ℕ,‖ft n*((n:ℝ):ℂ)^(-(1+α+Á*y))‖≤ if 1≤n then(n:ℝ)^(-(1+α))else 0:=fun n=>by
     by_cases hn:n=0;·subst hn;simp[G']
     ·have es:1≤n:=b0 hn;have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast es
      rw[ŉ es,ê,Ď Ć];have sY:(-(1+(α:ℂ)+Á*y)).re=-(1+α):=by simp
      rw[sY];calc‖ft n‖*(n:ℝ)^(-(1+α))≤1*(n:ℝ)^(-(1+α)):=Ï (Ar n) (by positivity)
      _=(n:ℝ)^(-(1+α)):=ŀ _
    have DK:ë (fun n:ℕ=>‖ft n*((n:ℝ):ℂ)^(-(1+α+Á*y))‖):=IE.1.of_nonneg_of_le (fun _=>ì _) DQ;calc‖∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-(1+α+Á*y))‖≤∑' n:ℕ,‖ft n*((n:ℝ):ℂ)^(-(1+α+Á*y))‖:=ŗ DK
    _≤∑' n:ℕ,(if 1≤n then(n:ℝ)^(-(1+α))else 0):=lA DQ DK IE.1
    _≤2/α:=IE.2
  let aL:ℕ→ℂ:=fun n=>ft n*(À (n:ℝ):ℂ);have HC:aL 0=0:=by simp[aL,G']
  have AL:∀n:ℕ,1≤n→‖aL n‖≤1*(1+À (n:ℝ)):=fun n hn=>by
   have bU:0≤À (n:ℝ):=ä (by exact_mod_cast hn:(1:ℝ)≤(n:ℝ));simp only[aL,ê,Ô,Ê bU];calc‖ft n‖*À (n:ℝ)≤1*À (n:ℝ):=Ï (Ar n) bU
   _≤1*(1+À (n:ℝ)):=by linarith
  have GA:=eI (1+α) 1 (by linarith) ň aL HC AL;set Φ:ℝ→ℝ:=fun y=>‖(∑' n:ℕ,aL n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))/((1+α:ℝ)+Á*y)‖^2;have ds:ö Φ:=GA.1;have xK:∫y:ℝ,Φ y=(∫y in Ó (-(T/2)) (T/2),Φ y)+((∫y in oc (-(T/2)),Φ y)+(∫y in eK (T/2),Φ y)):=by
   have JM:(Set.univ:s8 ℝ)=Ó (-(T/2)) (T/2)∪(oc (-(T/2))∪eK (T/2)):=by
    ext y;simp only[Set.mem_univ,dz,Ŏ,iy,aB,true_iff];by_cases h1:y< -(T/2);·exact Or.inr (Or.inl h1)
    ·by_cases h2:T/2<y;·exact Or.inr (Or.inr h2)
     ·exact Or.inl ⟨by linarith,by linarith⟩
   rw[←Mm,JM,ő (lo.2 ⟨aV.2 fun y h1 h2=>by linarith[h1.1,iy.1 h2],aV.2 fun y h1 h2=>by linarith[h1.2,aB.1 h2]⟩) (sF.union Ĕ) ds.integrableOn (ds.integrableOn.union ds.integrableOn),ő (aV.2 fun y h1 h2=>by linarith[iy.1 h1,aB.1 h2]) Ĕ ds.integrableOn ds.integrableOn]
  have tL:∫y in Ó (-(T/2)) (T/2),Φ y≤9000000*fH^2*m α:=by
   let aG:ℕ→ℂ:=fun n=>g n*(Λ n:ℂ);have O4:aG 0=0:=by simp[aG]
   have HD:∀n:ℕ,1≤n→‖aG n‖≤1*(1+À (n:ℝ)):=fun n hn=>by
    simp only[aG,ê,Ô,Ê ī];calc‖g n‖*Λ n≤1*À (n:ℝ):=ĸ (w7 n) BM ī ň
    _≤1*(1+À (n:ℝ)):=by linarith
   have Gz:=eI (1+α) 1 (by linarith) ň aG O4 HD;have IP:∫y:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))/((1+α:ℝ)+Á*y)‖^2≤2*Ì*(4200*m α):=by
    have h1:=i_ x α hx ϣ qH g w7 (fun n hn=>by simp[g,CX,hn]);have h2:=Gz.2;have kZ:0<2*Ì:=by positivity
    have bv:∫y:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))/((1+α:ℝ)+Á*y)‖^2=2*Ì*∫u in Ioi (0:ℝ),‖∑n∈Ã 1 ⌊Â u⌋₊,aG n‖^2*Â (-2*(1+α)*u):=by rw[h2];field_simp[kZ.ne']
    rw[bv];exact Å h1 kZ.le
   have AZ:ö (fun y:ℝ=>1/(1+y^2)):=by simpa[aS]using Ľ
   have xP:∀y∈Ó (-(T/2)) (T/2),Φ y≤fH^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))/((1+α:ℝ)+Á*y)‖^2+2*(900:ℝ)^2*(1/(1+y^2))):=by
    intro y hy;set s:ℂ:=((1+α:ℝ):ℂ)+Á*y;have wY:s.re=1+α:=by simp[s]
    have Gr:1<s.re:=by linarith
    have gn:∀m n:ℕ,Û m n→(h (m*n)*(((m*n:ℕ):ℝ):ℂ)^(-s))=(h m*((m:ℝ):ℂ)^(-s))*(h n*((n:ℝ):ℂ)^(-s)):=by
     intro m n d0;have IJ:h 0=0:=OM 0 (Or.inl (dvd_zero 2));by_cases hm:m=0;·subst hm;simp[IJ]
     ·by_cases hn:n=0;·subst hn;simp[IJ]
      ·rw[Ao m n d0,cm,Ϭ,cE (Č m) (Č n)];ring
    have rB:∀p∈aI,ë (fun k:ℕ=>‖h (p^k)*(((p^k:ℕ):ℝ):ℂ)^(-s)‖):=by
     intro p hp;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
     refine(Ā (by positivity:0≤1/(p:ℝ)) (by rw[Ŋ ĕ];exact_mod_cast(af p hp).one_lt)).of_nonneg_of_le (fun _=>ì _) fun k=>?_;rw[ê,Ď (by exact_mod_cast ť (af p hp).pos k),bR,wY];have h1:(((p^k:ℕ):ℝ))^(-(1+α))≤(1/(p:ℝ))^k:=by rw[Ϣ,š,aS,←ŋ,←am ĕ.le,←Ĳ ĕ.le];exact Ę (by exact_mod_cast(af p hp).one_lt.le) (by nlinarith)
     calc‖h (p^k)‖*((p^k:ℕ):ℝ)^(-(1+α))≤1*(1/(p:ℝ))^k:=ĸ (c9 _) h1 (by positivity) ň
     _=(1/(p:ℝ))^k:=ŀ _
    have qK:∀p∈aI,ë (fun k:ℕ=>(k:ℝ)*À (p:ℝ)*‖h (p^k)*(((p^k:ℕ):ℝ):ℂ)^(-s)‖):=by
     intro p hp;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
     have s0:(5:ℝ)≤(p:ℝ):=by exact_mod_cast go p hp
     have b':0≤À (p:ℝ):=ä (by linarith);refine((Ā (by positivity:0≤2/(p:ℝ)) (by rw[Ŋ ĕ];linarith)).mul_left (À (p:ℝ))).of_nonneg_of_le (fun _=>by positivity) fun k=>?_;have np:(k:ℝ)≤(2:ℝ)^k:=by exact_mod_cast cS.le
     rw[ê,Ď (by exact_mod_cast ť (af p hp).pos k),bR,wY];have h1:(((p^k:ℕ):ℝ))^(-(1+α))≤(1/(p:ℝ))^k:=by rw[Ϣ,š,aS,←ŋ,←am ĕ.le,←Ĳ ĕ.le];exact Ę (by linarith) (by nlinarith)
     have h2:(k:ℝ)*(1/(p:ℝ))^k≤(2/(p:ℝ))^k:=by
      calc(k:ℝ)*(1/(p:ℝ))^k≤(2:ℝ)^k*(1/(p:ℝ))^k:=by gcongr
      _=((2:ℝ)*(1/(p:ℝ)))^k:=(az _ _ _).symm
      _=(2/(p:ℝ))^k:=by congr 1;ring
     have h3:‖h (p^k)‖*((p^k:ℕ):ℝ)^(-(1+α))≤(1/(p:ℝ))^k:=by
      calc‖h (p^k)‖*((p^k:ℕ):ℝ)^(-(1+α))≤1*(1/(p:ℝ))^k:=ĸ (c9 _) h1 (by positivity) ň
      _=(1/(p:ℝ))^k:=ŀ _
     calc(k:ℝ)*À (p:ℝ)*(‖h (p^k)‖*((p^k:ℕ):ℝ)^(-(1+α)))≤(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k:=Å h3 (by positivity)
     _=À (p:ℝ)*((k:ℝ)*(1/(p:ℝ))^k):=by ring
     _≤À (p:ℝ)*(2/(p:ℝ))^k:=Å h2 b'
    have zX:∀p∈aI,∑' k:ℕ,h (p^k)*(((p^k:ℕ):ℝ):ℂ)^(-s)≠0:=by
     intro p hp;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
     have hb:=(cy p (af p hp) (go p hp) h BC c9 s (by linarith)).1;have cV:(∑' k:ℕ,h (p^k)*(((p^k:ℕ):ℝ):ℂ)^(-s))=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s):=by refine dP fun k=>?_;congr 1;rw[Ϣ,ý (by exact_mod_cast(ť (af p hp).pos k).ne'),ý (by exact_mod_cast ĕ.ne'),←Ļ (gr ĕ.le k),←Ļ ĕ.le,Ĵ];congr 1;push_cast;ring
     rw[cV];intro hz;rw[hz,L_]at hb;linarith
    have He:=bw aI af (fun n=>h n*((n:ℝ):ℂ)^(-s)) (by simp[BC]) gn rB;have Le:=ca aI af (fun n=>h n*((n:ℝ):ℂ)^(-s)) (by simp[BC]) gn rB qK zX;have HW:(∑' n:ℕ,aL n*((n:ℝ):ℂ)^(-s))=(∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-s))*∑p∈aI,(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)):=by
     have Aa:(fun n:ℕ=>aL n*((n:ℝ):ℂ)^(-s))=fun n=>if Î aI n then h n*((n:ℝ):ℂ)^(-s)*(À (n:ℝ):ℂ)else 0:=by funext n;simp only[aL,ft];split_ifs<;>ring
     have J3:(fun n:ℕ=>ft n*((n:ℝ):ℂ)^(-s))=fun n=>if Î aI n then h n*((n:ℝ):ℂ)^(-s)else 0:=by funext n;simp only[ft];split_ifs<;>simp
     rw[Aa,J3,Le.2,He.2];congr 1;refine É rfl fun p hp=>?_;have ĕ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(af p hp).pos
     have AB:∀k:ℕ,(((p^k:ℕ):ℝ):ℂ)^(-s)=((p:ℝ):ℂ)^(-(k:ℂ)*s):=fun k=>by rw[Ϣ,ý (by exact_mod_cast(ť (af p hp).pos k).ne'),ý (by exact_mod_cast ĕ.ne'),←Ļ (gr ĕ.le k),←Ļ ĕ.le,Ĵ];congr 1;push_cast;ring
     simp_rw[AB]
    have Eg:=gq aI af h c9 s Gr;set E:=(∑p∈aI,(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)))-(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s));have C_:‖E‖≤900:=by
     have HX:E=∑p∈aI,((∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s))-(h p*((p:ℝ):ℂ)^(-s)*(À (p:ℝ):ℂ))/(1-h p*((p:ℝ):ℂ)^(-s))):=by simp only[E,aG];rw[Eg,←bD]
     rw[HX];have IE:=d7;calc‖∑p∈aI,_‖≤∑p∈aI,14*À (p:ℝ)/((p:ℝ)^2):=(ŧ _ _).trans (Ò fun p hp=>(cy p (af p hp) (go p hp) h BC c9 s (by linarith)).2.1)
     _≤14*∑p∈aI,(À (p:ℝ))^2/((p:ℝ)^2):=by
      rw[à];refine Ò fun p hp=>?_;have yF:(5:ℝ)≤(p:ℝ):=by exact_mod_cast go p hp
      have KL:1≤À (p:ℝ):=by have:=ß (Ý 1) ((au.le.trans (by norm_num:(2.7182818286:ℝ)≤5)).trans yF);rwa[ā]at this
      rw[←mE];exact ñ (by nlinarith[KL]:14*À (p:ℝ)≤14*(À (p:ℝ))^2) (by positivity)
     _=14*∑p∈aI,(if 1≤p then(À (p:ℝ))^2/((p:ℝ)^2)else 0):=by congr 1;refine É rfl fun p hp=>by rw[ŉ (af p hp).one_le]
     _≤14*∑' n:ℕ,(if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0):=by gcongr;exact IE.1.sum_le_tsum aI (fun _ _=>by split_ifs<;>positivity)
     _≤14*64:=by gcongr;exact IE.2
     _≤900:=by norm_num
    have C6:‖∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-s)‖≤fH:=by
     have JZ:s=1+(α:ℂ)+Á*y:=by simp[s]
     rw[JZ];exact AY y (ij.2 hy)
    have qM:1+y^2≤‖s‖^2:=by rw[Complex.sq_norm,bb];simp only[s,ag,bf,dU,iA,ă,iB,ce,aP,pM,ax,jk,sg,ŀ,h7];nlinarith
    have oT:(∑' n:ℕ,aL n*((n:ℝ):ℂ)^(-s))/s=(∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-s))*((∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s+E/s):=by rw[HW];simp only[E];ring
    simp only[Φ];change‖(∑' n:ℕ,aL n*((n:ℝ):ℂ)^(-s))/s‖^2≤_;rw[oT,ê,az];have h1:‖∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-s)‖^2≤fH^2:=ι (by linarith[ì (∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-s))]) C6;have h2:‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s+E/s‖^2≤2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s‖^2+2*‖E/s‖^2:=by have pu:=a6 ((∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s) (E/s);nlinarith[ÿ (‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s‖-‖E/s‖),ì ((∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s+E/s)]
    have h3:‖E/s‖^2≤(900:ℝ)^2*(1/(1+y^2)):=by
     rw[lg,fl,jA];calc‖E‖^2/‖s‖^2≤(900:ℝ)^2/‖s‖^2:=ñ (ι (by linarith[ì E]) C_) (ÿ _)
     _≤(900:ℝ)^2/(1+y^2):=ą (by norm_num) (by positivity) qM
    calc‖∑' n:ℕ,ft n*((n:ℝ):ℂ)^(-s)‖^2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s+E/s‖^2≤fH^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s‖^2+2*((900:ℝ)^2*(1/(1+y^2)))):=ĸ h1 (by linarith) (ÿ _) (ÿ _)
    _=fH^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-s))/s‖^2+2*(900:ℝ)^2*(1/(1+y^2))):=by ring
   have oX:ö (fun y:ℝ=>fH^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))/((1+α:ℝ)+Á*y)‖^2+2*(900:ℝ)^2*(1/(1+y^2)))):=((Gz.1.const_mul 2).add (AZ.const_mul (2*(900:ℝ)^2))).const_mul (fH^2);calc∫y in Ó (-(T/2)) (T/2),Φ y≤∫y in Ó (-(T/2)) (T/2),fH^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))/((1+α:ℝ)+Á*y)‖^2+2*(900:ℝ)^2*(1/(1+y^2))):=ú ds.integrableOn oX.integrableOn ã xP
   _≤∫y:ℝ,fH^2*(2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))/((1+α:ℝ)+Á*y)‖^2+2*(900:ℝ)^2*(1/(1+y^2))):=dq oX (Ä fun y=>by positivity)
   _=fH^2*(2*(∫y:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))/((1+α:ℝ)+Á*y)‖^2)+2*(900:ℝ)^2*(∫y:ℝ,1/(1+y^2))):=by rw[Ù,dT (Gz.1.const_mul 2) (AZ.const_mul _),Ù,Ù]
   _≤fH^2*(2*(2*Ì*(4200*m α))+2*(900:ℝ)^2*Ì):=by
    have zS:∫y:ℝ,(1:ℝ)/(1+y^2)=Ì:=by simp[aS,u2]
    rw[zS];gcongr
   _≤9000000*fH^2*m α:=by
    have h1:2*(2*Ì*(4200*m α))+2*(900:ℝ)^2*Ì≤9000000*m α:=by nlinarith[sj,fJ,z6]
    calc fH^2*(2*(2*Ì*(4200*m α))+2*(900:ℝ)^2*Ì)≤fH^2*(9000000*m α):=Å h1 (ÿ fH)
    _=9000000*fH^2*m α:=by ring
  have Of:(∫y in oc (-(T/2)),Φ y)+(∫y in eK (T/2),Φ y)≤60000/T+60000*Â 24*m α^3/T^2:=by
   let dw:ℕ→ℂ:=fun n=>aL n*((n:ℝ):ℂ)^(-((1+α:ℝ):ℂ));have CW:dw 0=0:=by simp[dw,HC]
   have kx:∀y:ℝ,(∑' n:ℕ,aL n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Á*y)))=(∑' n:ℕ,dw n*È (↑(-(y*À (n:ℝ)))*Á)):=by
    intro y;refine dP fun n=>?_;by_cases hn:n=0;·subst hn;simp[dw,HC]
    ·have Ć:(0:ℝ)<(n:ℝ):=by positivity
     simp only[dw,ŏ];congr 1;rw[ý (by exact_mod_cast Ć.ne'),ý (by exact_mod_cast Ć.ne'),←ŕ,←Ļ Ć.le];congr 1;push_cast;ring
   have e':∀n:ℕ,‖dw n‖≤ if Î aI n then À (n:ℝ)/(n:ℝ)^(1+α)else 0:=by
    intro n;by_cases lG:Î aI n
    ·have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast lG.1
     have bU:0≤À (n:ℝ):=ä (by exact_mod_cast lG.1:(1:ℝ)≤(n:ℝ));simp only[dw,aL,ft,ŉ lG,ê,Ô,Ê bU,Ď Ć,bR,bf,Ĳ Ć.le];rw[aw];calc‖h n‖*À (n:ℝ)*((n:ℝ)^(1+α))⁻¹≤1*À (n:ℝ)*((n:ℝ)^(1+α))⁻¹:=by gcongr;exact c9 n
     _=À (n:ℝ)*((n:ℝ)^(1+α))⁻¹:=by ring
    ·simp[dw,aL,ft,lG]
   have tI:=xY α ϣ qH;have B9:=d7;have s6:∀n:ℕ,‖dw n‖^2≤ if 1≤n then(À (n:ℝ))^2/(n:ℝ)^2 else 0:=by
    intro n;by_cases lG:Î aI n
    ·rw[ŉ lG.1];have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast lG.1
     have es:(1:ℝ)≤(n:ℝ):=by exact_mod_cast lG.1
     have h1:=e' n;simp only[ŉ lG]at h1;have iW:‖dw n‖^2≤(À (n:ℝ)/(n:ℝ)^(1+α))^2:=ι (by linarith[ì (dw n),ä es]) h1;have lH:(n:ℝ)^2≤((n:ℝ)^(1+α))^2:=by rw[←ŋ,←ŋ ((n:ℝ)^(1+α)),←am Ć.le];exact Ę es (by push_cast;linarith)
     exact iW.trans (by rw[fl];exact ą (ÿ _) (by positivity) lH)
    ·have h1:=e' n;simp only[κ lG]at h1;have h0:‖dw n‖=0:=Dn h1 (ì _);rw[h0,De (by norm_num)];split_ifs<;>positivity
   have rM:∀n:ℕ,(n:ℝ)*‖dw n‖^2≤ if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0:=by
    intro n;by_cases lG:Î aI n
    ·simp only[ŉ lG];have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast lG.1
     have h1:=e' n;simp only[ŉ lG]at h1;have iW:‖dw n‖^2≤(À (n:ℝ)/(n:ℝ)^(1+α))^2:=ι (by linarith[ì (dw n),ä (by exact_mod_cast lG.1:(1:ℝ)≤(n:ℝ))]) h1;calc(n:ℝ)*‖dw n‖^2≤(n:ℝ)*(À (n:ℝ)/(n:ℝ)^(1+α))^2:=Å iW (Č n)
     _=(À (n:ℝ))^2/(n:ℝ)^(1+2*α):=by rw[fl,←ŋ ((n:ℝ)^(1+α)),←am Ć.le,show(1+α)*((2:ℕ):ℝ)=1+(1+2*α)by push_cast;ring,Ω Ć,kO];field_simp[Ć.ne',(ϑ Ć (1+2*α)).ne']
    ·simp only[κ lG];have h1:=e' n;simp only[κ lG]at h1;have h0:‖dw n‖=0:=Dn h1 (ì _);rw[h0];simp
   have xM:ë (fun n:ℕ=>‖dw n‖):=by
    have zw:=aj (α/2) (by linarith) (by linarith);refine(zw.1.mul_left (2/α)).of_nonneg_of_le (fun _=>ì _) fun n=>?_;by_cases lG:Î aI n
    ·rw[ŉ lG.1];have Ć:(0:ℝ)<(n:ℝ):=by exact_mod_cast lG.1
     have h1:=e' n;simp only[ŉ lG]at h1;have k3:À (n:ℝ)≤(2/α)*(n:ℝ)^(α/2):=by
      have gZ:=Ú ((α/2)*À (n:ℝ));have jW:Â ((α/2)*À (n:ℝ))=(n:ℝ)^(α/2):=by rw[Ė Ć,ak]
      rw[jW]at gZ;rw[lk,ń ϣ];linarith
     calc‖dw n‖≤À (n:ℝ)/(n:ℝ)^(1+α):=h1
     _≤((2/α)*(n:ℝ)^(α/2))/(n:ℝ)^(1+α):=ñ k3 (by positivity)
     _=(2/α)*(n:ℝ)^(-(1+α/2)):=by rw[Ĳ Ć.le,show 1+α=(α/2)+(1+α/2)by ring,Ω Ć];field_simp[(ϑ Ć (α/2)).ne',(ϑ Ć (1+α/2)).ne']
    ·have h1:=e' n;simp only[κ lG]at h1;exact h1.trans (by split_ifs<;>positivity)
   have sX:ë (fun n:ℕ=>(T+(n:ℝ))*‖dw n‖^2):=by have k6:ë (fun n:ℕ=>T*(if 1≤n then(À (n:ℝ))^2/(n:ℝ)^2 else 0)+(if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)):=(B9.1.mul_left T).add tI.1;refine k6.of_nonneg_of_le (fun _=>by positivity) fun n=>?_;rw[I9];exact add_le_add (Å (s6 n) aZ.le) (rM n)
   have Kk:=ho α T ϣ HJ dw CW xM sX (ds.congr (Ä fun y=>by simp only[Φ];rw[kx y]));have vW:∀y:ℝ,Φ y=‖(∑' n:ℕ,dw n*È (↑(-(y*À (n:ℝ)))*Á))/((1+α:ℝ)+Á*y)‖^2:=fun y=>by simp only[Φ];rw[kx y]
   simp_rw[←vW]at Kk;have my:∑' n:ℕ,(T+(n:ℝ))*‖dw n‖^2≤64*T+64*Â 24*m α^3:=by
    have k6:ë (fun n:ℕ=>T*(if 1≤n then(À (n:ℝ))^2/(n:ℝ)^2 else 0)+(if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)):=(B9.1.mul_left T).add tI.1;calc∑' n:ℕ,(T+(n:ℝ))*‖dw n‖^2≤∑' n:ℕ,(T*(if 1≤n then(À (n:ℝ))^2/(n:ℝ)^2 else 0)+(if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)):=by refine lA (fun n=>?_) sX k6;rw[I9];exact add_le_add (Å (s6 n) aZ.le) (rM n)
    _=T*(∑' n:ℕ,if 1≤n then(À (n:ℝ))^2/(n:ℝ)^2 else 0)+∑' n:ℕ,(if Î aI n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0):=by rw[fp (B9.1.mul_left T) tI.1,Ś]
    _≤T*64+64*Â 24*m α^3:=add_le_add (Å B9.2 aZ.le) tI.2
    _=64*T+64*Â 24*m α^3:=by ring
   calc(∫y in oc (-(T/2)),Φ y)+(∫y in eK (T/2),Φ y)≤(800/T^2)*(64*T+64*Â 24*m α^3):=Kk.trans (Å my (by positivity))
   _=51200/T+51200*Â 24*m α^3/T^2:=by field_simp[aZ.ne'];ring
   _≤60000/T+60000*Â 24*m α^3/T^2:=by gcongr<;>norm_num
  have LM:∫y in Ó (Â 2) x,‖lR y‖^2/y^(3+2*α)≤9000000*fH^2*m α+60000/T+60000*Â 24*m α^3/T^2:=by
   have AF:∫y in Ó (Â 2) x,‖lR y‖^2/y^(3+2*α)=∫u in Ó (2:ℝ) L,‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2*Â (-2*(1+α)*u):=by
    have G7:Â '' Ó (2:ℝ) L=Ó (Â 2) x:=by
     ext y;simp only[Set.mem_image,Ŏ];constructor;·rintro⟨u,⟨Sh,Sf⟩,rfl⟩;exact⟨þ.2 Sh,(þ.2 Sf).trans (cJ (Ϸ dh))⟩
     ·intro⟨si,MF⟩;have ϓ:0<y:=è ł si;refine⟨À y,⟨?_,ß ϓ MF⟩,Ϸ ϓ⟩;have:=ß ł si;rwa[ā]at this
    rw[←G7,Mo ã (fun u _=>(Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn];refine ð ã fun u hu=>?_;have Hf:Â u≤x:=(þ.2 hu.2).trans (cJ (Ϸ dh));rw[ğ,ϙ (Ý u),CZ (Â u) Hf,Ė (Ý u),ā];have aD:Â u*(‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2/Â (u*(3+2*α)))=‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2*Â (-2*(1+α)*u):=by rw[show Â (u*(3+2*α))=Â u*Â (2*(1+α)*u)by rw[←ě];congr 1;ring,show Â (-2*(1+α)*u)=(Â (2*(1+α)*u))⁻¹by rw[←ϵ];congr 1;ring];field_simp[(Ý u).ne',(Ý (2*(1+α)*u)).ne']
    exact aD
   have CC:∫u in Ó (2:ℝ) L,‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2*Â (-2*(1+α)*u)≤∫u in eK (0:ℝ),‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2*Â (-2*(1+α)*u):=by
    have G5:Ð (fun u:ℝ=>‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2*Â (-2*(1+α)*u)) (eK 0):=by
     have k6:Ð (fun u:ℝ=>(1+u)^2*Â (-(2*α)*u)) (eK 0):=by
      have h1:Ð (fun u:ℝ=>Â (-(α)*u)) (eK 0):=br (by linarith) 0;refine(h1.const_mul ((2/α+1)^2)).mono' ?_ ?_;·exact(by fun_prop:Ĥ fun u:ℝ=>(1+u)^2*Â (-(2*α)*u)).aestronglyMeasurable
      ·refine(Ϗ Ĕ).2 (Ä fun u hu=>?_);have mm:0<u:=hu;rw[Ê (by positivity)];have gZ:1+u≤(2/α+1)*Â ((α/2)*u):=by
        have h2:=Ú ((α/2)*u);have h3:u≤(2/α)*Â ((α/2)*u):=by rw[lk,ń ϣ];linarith
        have h4:1≤Â ((α/2)*u):=sk (by positivity);nlinarith
       have iW:(1+u)^2≤(2/α+1)^2*Â (α*u):=by have:=ι (by linarith[show(0:ℝ)≤(2/α+1)*Â ((α/2)*u)by positivity]) gZ;rw[az,←bV]at this;simpa[show(2:ℝ)*((α/2)*u)=α*u by ring]using this
       calc(1+u)^2*Â (-(2*α)*u)≤((2/α+1)^2*Â (α*u))*Â (-(2*α)*u):=Ï iW (by positivity)
       _=(2/α+1)^2*Â (-α*u):=by rw[ŏ,←ě];congr 2;ring
     refine k6.mono' ?_ ?_
     ·have xV:ao (fun u:ℝ=>‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2):=by have h1:(fun u:ℝ=>‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2)=(fun k:ℕ=>‖∑n∈Ã 1 k,aL n‖^2)∘eN∘Â:=rfl;rw[h1];exact(bE _).comp (cl.comp oe)
      exact(xV.mul (by fun_prop:ao fun u:ℝ=>Â (-2*(1+α)*u))).aestronglyMeasurable
     ·refine(Ϗ Ĕ).2 (Ä fun u hu=>?_);have mm:0<u:=hu;rw[Ê (by positivity)];have wV:‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖≤(1+u)*Â u:=by
       calc‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖≤∑n∈Ã 1 ⌊Â u⌋₊,‖aL n‖:=ŧ _ _
       _≤∑_n∈Ã 1 ⌊Â u⌋₊,(1+u):=by
        refine Ò fun n hn=>?_;have es:1≤n:=(Ç.mp hn).1;have p6:(n:ℝ)≤Â u:=(ϟ.2 (Ç.mp hn).2).trans (Ċ (Ý u).le);have uN:À (n:ℝ)≤u:=by have:=ß (by positivity) p6;rwa[ā]at this
        linarith[AL n es]
       _=(⌊Â u⌋₊:ℝ)*(1+u):=by simp[dn];ring
       _≤Â u*(1+u):=Ï (Ċ (Ý u).le) (by linarith[mm])
       _=(1+u)*Â u:=ak _ _
      have iW:=ι (by linarith[ì (∑n∈Ã 1 ⌊Â u⌋₊,aL n),show(0:ℝ)≤(1+u)*Â u by positivity]) wV;calc‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2*Â (-2*(1+α)*u)≤((1+u)*Â u)^2*Â (-2*(1+α)*u):=Ï iW (by positivity)
      _=(1+u)^2*Â (-(2*α)*u):=by rw[az,←bV,ŏ,←ě];congr 2;push_cast;ring
    have ϰ:Ó (2:ℝ) L⊆eK (0:ℝ):=fun u hu=>è (by norm_num:(0:ℝ)<2) hu.1;exact Ĺ G5 (Ä fun _=>by positivity) ϰ.eventuallyLE
   have L5:1/(2*Ì)≤1:=by rw[ϗ (by positivity)];linarith[qP]
   calc∫y in Ó (Â 2) x,‖lR y‖^2/y^(3+2*α)=∫u in Ó (2:ℝ) L,‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2*Â (-2*(1+α)*u):=AF
   _≤∫u in eK (0:ℝ),‖∑n∈Ã 1 ⌊Â u⌋₊,aL n‖^2*Â (-2*(1+α)*u):=CC
   _=(1/(2*Ì))*∫y:ℝ,Φ y:=GA.2
   _≤1*∫y:ℝ,Φ y:=Ï L5 (bP fun _=>ÿ _)
   _≤9000000*fH^2*m α+60000/T+60000*Â 24*m α^3/T^2:=by rw[ŀ,xK];linarith
  have uS:∫y in Ó (Â 2) x,1/y^(1+2*α)≤ m α:=by
   have Lf:gv (fun y:ℝ=>1/y^(1+2*α)) (fun y=>y^(-(1+2*α))) (Ó (Â 2) x):=fun y hy=>by dsimp only;rw[Ĳ (è ł hy.1).le,aS]
   rw[ð ã Lf,Ű,←î fE];refine en ?_ ?_
   ·have Hr:ContinuousOn (fun y:ℝ=>y^(-(1+2*α))) (Ó (Â 2) x):=cF.rpow_const fun y hy=>Or.inl (è ł hy.1).ne';have Hq:ContinuousOn (fun y:ℝ=>y⁻¹) (Ó (Â 2) x):=qu.mono fun y hy=>(è ł hy.1).ne';calc∫y in Â 2..x,y^(-(1+2*α))≤∫y in Â 2..x,y⁻¹:=by refine dW fE (Hr.intervalIntegrable_of_Icc fE) (Hq.intervalIntegrable_of_Icc fE) fun y hy=>?_;have si:1≤y:=(by linarith[Ú 2]:(1:ℝ)≤Â 2).trans hy.1;rw[←Ξ];exact Ę si (by linarith)
    _=À (x/Â 2):=j8 ł dh
    _=L-2:=by rw[Ů dh.ne' ł.ne',ā]
    _≤L:=by linarith
   ·rw[ea (Or.inr ⟨by linarith,by intro h;rcases Set.mem_uIcc.1 h with⟨h1,_⟩|⟨h1,_⟩<;>linarith[ł,dh]⟩)];have MR:0≤x^(-(1+2*α)+1):=by positivity
    have MZ:(Â 2)^(-(1+2*α)+1)≤1:=by rw[show-(1+2*α)+1=-(2*α)by ring];exact od (by linarith[Ú 2]) (by linarith)
    have cV:(x^(-(1+2*α)+1)-(Â 2)^(-(1+2*α)+1))/(-(1+2*α)+1)=((Â 2)^(-(1+2*α)+1)-x^(-(1+2*α)+1))/(2*α):=by field_simp[ϣ.ne'];ring
    rw[cV];calc((Â 2)^(-(1+2*α)+1)-x^(-(1+2*α)+1))/(2*α)≤1/(2*α):=ñ (by linarith) (by positivity)
    _≤1/α:=ą ň ϣ (by linarith)
  have TN:∫y in Ó (Â 2) x,‖lR y‖/y^(2+2*α)≤Ø (∫y in Ó (Â 2) x,‖lR y‖^2/y^(3+2*α))*Ø (∫y in Ó (Â 2) x,1/y^(1+2*α)):=by
   let yg:ℝ→ℝ:=fun y=>‖lR y‖/y^((3+2*α)/2);let yf:ℝ→ℝ:=fun y=>1/y^((1+2*α)/2);have K7:gv (fun y=>‖lR y‖/y^(2+2*α)) (fun y=>yg y*yf y) (Ó (Â 2) x):=fun y hy=>by have ϓ:0<y:=è ł hy.1;simp only[yg,yf,Mf,ϳ,←Ω ϓ];congr 2;ring
   have D6:gv (fun y=>yg y^2) (fun y=>‖lR y‖^2/y^(3+2*α)) (Ó (Â 2) x):=fun y hy=>by have ϓ:0<y:=è ł hy.1;dsimp only[yg];rw[fl,←ŋ (y^_),←am ϓ.le];congr 2;push_cast;ring
   have QN:gv (fun y=>yf y^2) (fun y=>1/y^(1+2*α)) (Ó (Â 2) x):=fun y hy=>by have ϓ:0<y:=è ł hy.1;dsimp only[yf];rw[fl,vb,←ŋ (y^_),←am ϓ.le];congr 2;push_cast;ring
   have CI:Ð (fun y=>yg y^2) (Ó (Â 2) x):=by
    refine(ħ (hs:=ş.ne) (C:=(x*L)^2)).mono' ?_ ?_;·exact(mX.div (by fun_prop:ao fun y:ℝ=>y^((3+2*α)/2))).pow_const 2|>.aestronglyMeasurable
    ·refine(Ϗ ã).2 (Ä fun y hy=>?_);have K8:=D6 hy;dsimp only at K8;rw[Ê (ÿ _),K8];have si:1≤y:=(by linarith[Ú 2]:(1:ℝ)≤Â 2).trans hy.1;have Kb:1≤y^(3+2*α):=eu si (by linarith);exact lT (ÿ _) Kb|>.trans (ι (by linarith[ì (lR y),kB y hy]) (kB y hy))
   have CG:Ð (fun y=>yf y^2) (Ó (Â 2) x):=by have oZ:ContinuousOn (fun y=>1/y^(1+2*α)) (Ó (Â 2) x):=Ϻ.div (cF.rpow_const fun y hy=>Or.inl (è ł hy.1).ne') (fun y hy=>(ϑ (è ł hy.1) _).ne');exact oZ.integrableOn_Icc.congr_fun QN.symm ã
   have CH:Ð (fun y=>yg y*yf y) (Ó (Â 2) x):=by
    refine(ħ (hs:=ş.ne) (C:=x*L)).mono' ?_ ?_;·exact((mX.div (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    ·refine(Ϗ ã).2 (Ä fun y hy=>?_);have si:1≤y:=(by linarith[Ú 2]:(1:ℝ)≤Â 2).trans hy.1;have D5:=K7 hy;dsimp only at D5;rw[←D5,Ê (by positivity)];exact(lT (ì _) (eu si (by linarith))).trans (kB y hy)
   rw[ð ã K7,←ð ã D6,←ð ã QN];exact fX CI CG CH
  have xN:∀a b c:ℝ,0≤a→0≤b→0≤c→Ø (a+b+c)≤Ø a+Ø b+Ø c:=by
   intro a b c ha hb hc;have h1:Ø (a+b+c)^2≤(Ø a+Ø b+Ø c)^2:=by rw[ϴ (by linarith)];nlinarith[ϴ ha,ϴ hb,ϴ hc,Ě a,Ě b,Ě c]
   nlinarith[Ě (a+b+c),Ě a,Ě b,Ě c]
  have A1:fH≤ min A (2/α)+D*α/T:=by
   by_cases h1:A≤2/α;·rw[gE h1];exact a7 _ _
   ·push Not at h1;rw[fi h1.le];linarith[Ũ (A+D*α/T) (2/α),show(0:ℝ)≤D*α/T by positivity]
  calc∫y in Ó (Â 2) x,‖lR y‖/y^(2+2*α)≤Ø (9000000*fH^2*m α+60000/T+60000*Â 24*m α^3/T^2)*Ø (m α):=TN.trans (ĸ (ck LM) (ck uS) (Ě _) (Ě _))
  _≤(Ø (9000000*fH^2*m α)+Ø (60000/T)+Ø (60000*Â 24*m α^3/T^2))*Ø (m α):=Ï (xN _ _ _ (by positivity) (by positivity) (by positivity)) (Ě _)
  _≤3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+300*Ø (m α/T)+300*Â 12*(m α^2/T):=by
   have Qu:Ø (9000000*fH^2*m α)*Ø (m α)=3000*fH*m α:=by
    rw[←co (by positivity)];have aD:9000000*fH^2*m α*m α=(3000*fH*m α)^2:=by ring
    rw[aD,I' (by positivity)]
   have Sn:Ø (60000/T)*Ø (m α)≤300*Ø (m α/T):=by
    rw[←co (by positivity),show 60000/T*m α=60000*(m α/T)by ring,co (by norm_num)];have H0:Ø 60000≤300:=by rw[Bp (by norm_num)];norm_num
    exact Ï H0 (Ě _)
   have Sk:Ø (60000*Â 24*m α^3/T^2)*Ø (m α)≤300*Â 12*(m α^2/T):=by
    rw[←co (by positivity)];have gZ:60000*Â 24*m α^3/T^2*m α≤(300*Â 12*(m α^2/T))^2:=by
     have jW:(Â 12)^2=Â 24:=by rw[←bV];norm_num
     have cV:(300*Â 12*(m α^2/T))^2=90000*Â 24*m α^4/T^2:=by rw[az,az,jW,fl];ring
     rw[cV,show 60000*Â 24*m α^3/T^2*m α=60000*Â 24*m α^4/T^2 by ring];refine ñ ?_ (ÿ T);have rD:(0:ℝ)≤Â 24*m α^4:=by positivity
     rw[ŏ,ŏ];linarith
    exact(ck gZ).trans (cJ (I' (by positivity)))
   have NY:3000*fH*m α≤3000*(min A (2/α)*m α)+3000*((D*α/T)*m α):=by nlinarith[A1]
   linarith
 have gl:ö (fun p:ℝ×ℝ=>‖lR p.1‖/p.1^(2+2*p.2)) ((Þ.restrict (Ó (Â 2) x)).prod (Þ.restrict (ô (0:ℝ) 1))):=by
  have:Nd (Þ.restrict (Ó (Â 2) x)):=⟨by simp⟩;have:Nd (Þ.restrict (ô (0:ℝ) 1)):=⟨by simp⟩;refine(integrable_const (x*L)).mono' ?_ ?_;·have GS:ao (fun p:ℝ×ℝ=>‖lR p.1‖):=mX.comp ib;have GR:ao (fun p:ℝ×ℝ=>p.1^(2+2*p.2)):=ib.pow (ü.add (ü.mul dj));exact(GS.div GR).aestronglyMeasurable
  ·rw[jp];refine(Ϗ (ã.prod ï)).2 (Ä fun p hp=>?_);have si:1≤p.1:=(by linarith[Ú 2]:(1:ℝ)≤Â 2).trans hp.1.1;rw[Ê (by positivity)];exact(lT (ì _) (eu si (by linarith[hp.2.1]))).trans (kB p.1 hp.1)
 have ro:∫y in Ó (Â 2) x,∫α in ô (0:ℝ) 1,‖lR y‖/y^(2+2*α)=∫α in ô (0:ℝ) 1,∫y in Ó (Â 2) x,‖lR y‖/y^(2+2*α):=ba gl;have sx:Ð (fun y:ℝ=>‖lR y‖/(y^2*À y)) (Ó (Â 2) x):=by
  refine(ħ (hs:=ş.ne) (C:=x*L)).mono' ?_ ?_;·exact(mX.div ((by fun_prop:ao fun y:ℝ=>y^2).mul eS)).aestronglyMeasurable
  ·refine(Ϗ ã).2 (Ä fun y hy=>?_);have ϓ:0<y:=è ł hy.1;have si:1≤y:=(by linarith[Ú 2]:(1:ℝ)≤Â 2).trans hy.1;have Ox:2≤À y:=by have:=ß ł hy.1;rwa[ā]at this
   have MF:1≤y^2:=by nlinarith
   rw[Ê (by positivity)];exact(lT (ì _) (by nlinarith)).trans (kB y hy)
 have sw:Ð (fun y:ℝ=>4*∫α in ô (0:ℝ) 1,‖lR y‖/y^(2+2*α)) (Ó (Â 2) x):=gl.integral_prod_left.const_mul 4;have qN:=jY x T M hx HJ xf HO;have wn:∫α in ô (0:ℝ) 1,∫y in Ó (Â 2) x,‖lR y‖/y^(2+2*α)≤3000*(64*Â 30*L*Â (-M)*(M+1))+3000*(2*Â 24*L/T)+300*(2*L/T)+300*Â 12*(2*L/T):=by
  have h1:Ð (fun α:ℝ=>min A (2/α)*m α) (ô 0 1):=by
   refine(ħ (hs:=aK.ne) (C:=A*L)).mono' ?_ ?_;·exact((ü.min (ü.div ŭ)).mul (ü.min (ü.div ŭ))).aestronglyMeasurable
   ·refine(Ϗ ï).2 (Ä fun α b_=>?_);have ϣ:0<α:=b_.1;rw[Ê (Ř (en (by positivity) (by positivity)) (en bZ.le (by positivity)))];exact ĸ (a7 _ _) (a7 _ _) (en bZ.le (by positivity)) (by positivity)
  have h2:Ð (fun α:ℝ=>(D*α/T)*m α) (ô 0 1):=by
   refine(ħ (hs:=aK.ne) (C:=D/T)).mono' ?_ ?_;·exact(((ü.mul ŭ).div_const T).mul (ü.min (ü.div ŭ))).aestronglyMeasurable
   ·refine(Ϗ ï).2 (Ä fun α b_=>?_);have ϣ:0<α:=b_.1;rw[Ê (Ř (by positivity) (en bZ.le (by positivity)))];have NG:α*m α≤1:=by
     calc α*m α≤α*(1/α):=Å (Ũ _ _) ϣ.le
     _=1:=r7 ϣ.ne'
    calc(D*α/T)*m α=(D/T)*(α*m α):=by ring
    _≤(D/T)*1:=Å NG (by positivity)
    _=D/T:=ϳ _
  have h3:Ð (fun α:ℝ=>Ø (m α/T)) (ô 0 1):=by
   have k6:Ð (fun α:ℝ=>(1/Ø T)*α^(-(1/2:ℝ))) (ô 0 1):=(mY ň).1 ((jd (by norm_num)).const_mul _);refine k6.mono' ?_ ?_;·exact(((ü.min (ü.div ŭ)).div_const T).sqrt).aestronglyMeasurable
   ·refine(Ϗ ï).2 (Ä fun α b_=>?_);have ϣ:0<α:=b_.1;rw[Ê (Ě _)];calc Ø (m α/T)≤Ø ((1/α)/T):=ck (ñ (Ũ _ _) aZ.le)
    _=(1/Ø T)*α^(-(1/2:ℝ)):=by rw[Bk,ak α T,o' ň,uf,co aZ.le,←j7,Ĳ ϣ.le,←ϡ,aS (Ø α)]
  have h4:Ð (fun α:ℝ=>m α^2/T) (ô 0 1):=by
   refine(ħ (hs:=aK.ne) (C:=L^2/T)).mono' ?_ ?_;·exact(((ü.min (ü.div ŭ)).pow_const 2).div_const T).aestronglyMeasurable
   ·refine(Ϗ ï).2 (Ä fun α b_=>?_);have ϣ:0<α:=b_.1;rw[Ê (by positivity)];exact ñ (ι (by linarith[en bZ.le (by positivity:0≤1/α)]) (a7 _ _)) aZ.le
  have oX:Ð (fun α:ℝ=>3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+300*Ø (m α/T)+300*Â 12*(m α^2/T)) (ô 0 1):=(((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add (h4.const_mul _);calc∫α in ô (0:ℝ) 1,∫y in Ó (Â 2) x,‖lR y‖/y^(2+2*α)≤∫α in ô (0:ℝ) 1,(3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+300*Ø (m α/T)+300*Â 12*(m α^2/T)):=ú gl.integral_prod_right oX ï v7
  _=3000*(∫α in ô (0:ℝ) 1,min A (2/α)*m α)+3000*(∫α in ô (0:ℝ) 1,(D*α/T)*m α)+300*(∫α in ô (0:ℝ) 1,Ø (m α/T))+300*Â 12*(∫α in ô (0:ℝ) 1,m α^2/T):=by have M6:Ð (fun α:ℝ=>3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)) (ô 0 1):=(h1.const_mul 3000).add (h2.const_mul 3000);have PB:Ð (fun α:ℝ=>3000*(min A (2/α)*m α)+3000*((D*α/T)*m α)+300*Ø (m α/T)) (ô 0 1):=M6.add (h3.const_mul 300);rw[dT PB (h4.const_mul (300*Â 12)),dT M6 (h3.const_mul 300),dT (h1.const_mul 3000) (h2.const_mul 3000),Ù,Ù,Ù,Ù]
  _≤3000*(64*Â 30*L*Â (-M)*(M+1))+3000*(2*Â 24*L/T)+300*(2*L/T)+300*Â 12*(2*L/T):=by
   gcongr;·exact qN.1
   ·exact qN.2.1
   ·exact qN.2.2.1
   ·exact qN.2.2.2
 have xX:∫y in Ó (Â 2) x,‖lR y‖/(y^2*À y)≤4*(3000*(64*Â 30*L*Â (-M)*(M+1))+3000*(2*Â 24*L/T)+300*(2*L/T)+300*Â 12*(2*L/T)):=by
  calc∫y in Ó (Â 2) x,‖lR y‖/(y^2*À y)≤∫y in Ó (Â 2) x,4*∫α in ô (0:ℝ) 1,‖lR y‖/y^(2+2*α):=ú sx sw ã A6
  _=4*∫y in Ó (Â 2) x,∫α in ô (0:ℝ) 1,‖lR y‖/y^(2+2*α):=Ù 4 _
  _=4*∫α in ô (0:ℝ) 1,∫y in Ó (Â 2) x,‖lR y‖/y^(2+2*α):=by rw[ro]
  _≤_:=Å wn (by norm_num)
 have s3:Â 30≤10^14:=by
  have h1:Â 1≤2.8:=au.le.trans (by norm_num);have h2:Â 30=(Â 1)^30:=by rw[←bV];norm_num
  rw[h2];calc(Â 1)^30≤(2.8:ℝ)^30:=ē (Ý 1).le h1 30
  _≤10^14:=by norm_num
 have IK:Â 24≤10^14:=(þ.2 (by norm_num:(24:ℝ)≤30)).trans s3;have IL:Â 12≤10^14:=(þ.2 (by norm_num:(12:ℝ)≤30)).trans s3;have H5:(16:ℝ)≤16*(L/T):=by have:1≤L/T:=(jc aZ).2 xf;linarith
 have LK:0≤L*Â (-M)*(M+1):=by positivity
 have Pg:0≤L/T:=by positivity
 calc∫y in Ó (Â 2) x,‖∑n∈Ã 1 ⌊y⌋₊,h n‖/y^2≤(2*∫y in Ó (Â 2) x,‖lR y‖/(y^2*À y))+16:=HB
 _≤8*(3000*(64*Â 30*L*Â (-M)*(M+1))+3000*(2*Â 24*L/T)+300*(2*L/T)+300*Â 12*(2*L/T))+16*(L/T):=by linarith[xX,H5]
 _=(1536000*Â 30)*(L*Â (-M)*(M+1))+(48000*Â 24+4800*Â 12+4816)*(L/T):=by ring
 _≤(10^21:ℝ)*(L*Â (-M)*(M+1))+(10^21:ℝ)*(L/T):=by
  gcongr;·linarith
  ·linarith
 _=(10^21:ℝ)*À x*(Â (-M)*(M+1)+1/T):=by simp only[L];ring
end
lemma sol_L22:type_of%@mi:=@mi
end
theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R3.H2 := by
  unfold OMA.R_Erdos67_erdos_67_variants_complex_R3.H2
  refine And.intro sol_L22 ?_
  refine And.intro sol_L28 ?_
  refine And.intro sol_L32 ?_
  refine And.intro sol_L01 ?_
  intro n_R28
  intro n_L35
  exact (main_R26 n_R28 n_L35)
