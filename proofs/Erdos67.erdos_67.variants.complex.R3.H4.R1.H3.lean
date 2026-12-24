import OMAReductions.R_Erdos67_erdos_67_variants_complex_R3_H4_R1
import Mathlib
-- Problem: Erdős Problem 67 (the Erdős discrepancy problem), complex variant
-- Proof of the step Erdos67.erdos_67.variants.complex.R3.H4.R1.H3
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/c105b9ba5ecb2fb4a274f29894cdea056c3da215 (files named below)
/-!
# Proof of the step Erdos67.erdos_67.variants.complex.R3.H4.R1.H3

What is proved, in the order of the statement:
* (assumed for what follows) Brun–Titchmarsh prime count in short intervals `(u, u + h]`: `#{p prime : u < p ≤ u + h} ≤
  C * h / log h` for `u ≥ 2`, `h ≥ 2`.
* **Near-peak pointwise bound (`T₀`)**: when `M₀ < (1/8) log log X` and `|t - t₁| ≤ (log X)^(1/16)`, `|F(1 + it)| ≪
  exp(-M₀ / 2) / (1 + |t - t₁|) + (log X)^(-1/16)`.

Most of this file is not new. It repeats accepted files of this repository for Erdős Problem 67 (the Erdős discrepancy
problem), because a proof for one problem cannot import the files of another. With `E` for
`Erdos67.erdos_67.R2.H2.R1.H1` the repeated files are the reductions E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1 and the proofs
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.

Changes: merged into one file, one copy of repeated lemmas, unused lemmas dropped, shorter names and layout, named
hypotheses in slow `nlinarith` calls.
-/
noncomputable section
open ArithmeticFunction renaming isMultiplicative_moebius→vE,moebius_apply_one→vD,moebius_apply_prime_pow→vB,moebius_apply_prime→vC,moebius_mul_coe_zeta→vA,mul_apply→vz,natCoe_apply→vy,one_apply→vx,vonMangoldt_apply_pow→eD,vonMangoldt_apply_prime→ņ,vonMangoldt_apply→vw,vonMangoldt_eq_zero_iff→vv,vonMangoldt_le_log→vu,vonMangoldt_nonneg→û,vonMangoldt_sum→fI,zeta_apply→vt
open Chebyshev renaming psi_le_const_mul_self→La,psi_sub_theta_eq_sum_not_prime→K',psi_sub_theta_le→K_,psi→l_,theta→K9
open Complex renaming I_im→jY,I_re→jX,I_sq→xt,I→Å,abs_re_le_norm→dg,add_im→ik,add_re→eW,conjCLE→sV,conj_ofReal→po,continuous_exp→nT,continuous_ofReal→Ś,cpow_add→f7,cpow_def_of_ne_zero→æ,exp_add→Ĳ,exp_conj→sI,exp_mul_I→jW,exp_nat_mul→pn,exp_zero→dN,exp→È,log→ij,mul_conj→sH,mul_cpow_ofReal_nonneg→ŧ,mul_im→ii,mul_re→df,neg_re→bk,normSq_apply→Ů,normSq_eq_norm_sq→ϧ,norm_conj→jV,norm_cpow_eq_rpow_re_of_pos→Ĕ,norm_exp_ofReal_mul_I→ç,norm_exp→f6,norm_natCast_cpow_of_pos→a0,norm_natCast→a2,norm_ofNat→qy,norm_real→Ø,ofReal_add→bF,ofReal_cos→qx,ofReal_exp→Η,ofReal_im→de,ofReal_inv→eV,ofReal_log→ā,ofReal_mul→cS,ofReal_natCast→Ć,ofReal_ne_zero→ľ,ofReal_one→jd,ofReal_re→bX,ofReal_sin→qw,ofReal_tsum→pm,ofReal_zero→cw,one_im→eU,one_re→dd,re_le_norm→aB,re_tsum→sU,real_smul→ ro,re→dM,sq_norm→cD,sub_im→vl,sub_re→l9,zero_cpow→fm
open Continuous renaming fourierInv_fourier_eq→Jo,integrableOn_Ioc→kB,inv₀→aN,mul→kV,smul→qv
open ContinuousOn renaming div→aj,integrableOn_Icc→jc,intervalIntegrable→Fk,inv₀→Fj,mul→Fi,pow→Fh,rpow_const→Fg,sqrt→nS
open ENNReal renaming continuous_ofReal→mf,measurable_ofReal→me,ofReal_le_ofReal→fG,ofReal_lt_top→ gV,ofReal_ne_top→n5,ofReal_tsum_of_nonneg→kU,ofReal→ŏ,toReal_mono→pl,toReal_ofReal→dA,tsum_le_tsum→pc
open Filter renaming Tendsto→Ϟ,atTop→ŝ,eventually_atTop→nR,liminf_le_of_frequently_le'→ji,liminf→d1,tendsto_add_atTop_nat→eo
open Filter.Eventually renaming of_forall→É
open Filter.Frequently renaming of_forall→ix
open Finset renaming Icc_eq_empty→qu,Icc_subset_Icc_right→eC,Icc→Á,Ico→ą,Ioc→ĉ,abs_sum_le_sum_abs→A4,biUnion_insert→pb,card_filter→ rn,card_image_of_injective→kT,card_le_card_of_injOn→en,card_le_card→Ť,disjoint_filter→Υ,disjoint_left→č,disjoint_union_left→md,filter_eq_empty_iff→e8,filter_insert→Jn,filter_subset→ϕ,induction_on→ao,le_max'→e7,mem_Icc→Ä,mem_Ico→Ő,mem_Ioc→Ċ,mem_biUnion→aH,mem_coe→Ϸ,mem_filter→Ã,mem_image→bn,mem_insert_of_mem→ø,mem_insert_self→ę,mem_insert→â,mem_powerset→ez,mem_product→e6,mem_range→Ħ,mem_sdiff→cp,mem_sigma→ϔ,mem_singleton→ϓ,mem_union_left→aJ,mem_union_right→bH,mem_union→Ğ,mul_sum→Þ,notMem_empty→ϡ,not_nonempty_iff_eq_empty→j2,prod_congr→ai,prod_const→sG,prod_empty→j1,prod_filter_mul_prod_filter_not→cg,prod_insert→Ŵ,prod_le_prod→ŉ,prod_mul_distrib→nQ,prod_nonneg→cX,prod_pos→cR,prod_primes_dvd→n4,range→ë,sum_add_distrib→Ā,sum_biUnion→e5,sum_bij→dk,sum_comm→Ι,sum_congr→Ì,sum_const→ĥ,sum_div→dj,sum_empty→ž,sum_eq_single→pk,sum_eq_zero→jh,sum_filter_add_sum_filter_not→an,sum_filter→Ě,sum_image→bm,sum_insert→å,sum_le_sum_of_subset_of_nonneg→Ë,sum_le_sum→Ð,sum_mul→bl,sum_nbij→vj,sum_nonneg→ó,sum_pair→vi,sum_range_succ'→bG,sum_range_succ→ŕ,sum_sdiff→kS,sum_sigma'→fF,sum_singleton→d2,sum_sub_distrib→ć,sum_subset→di,sum_union_inter→n3,sum_union→Ŏ
open Finsupp renaming add_apply→ϝ,mem_support_iff→mY,prod→ey,single_eq_same→ŋ
open Function renaming Injective→eB,comp_apply→bd,comp_def→LL,mem_support→ċ,onFun→LK,support→ rm,uncurry→LJ
open Function.Embedding renaming coeFn_mk→vs
open Int renaming cast_zero→BC
open Measurable renaming ite→ rl
open MeasurableEquiv renaming prodComm→A3
open MeasureTheory renaming AEStronglyMeasurable→kA,IntegrableOn→đ,Integrable→Ă,Ioi_ae_eq_Ici→Jl,Measure→mz,ae_restrict_iff'→c5,ae_restrict_mem→Β,aestronglyMeasurable_const→ gy,integrableOn_const→Ŧ,integrableOn_indicator_iff→qt,integrableOn_univ→BB,integrable_finset_sum→vr,integrable_indicator_iff→sE,integral_Icc_eq_integral_Ioc→Ū,integral_Ici_eq_integral_Ioi→fE,integral_add_compl→dL,integral_add→c4,integral_congr_ae→Ń,integral_const_mul→é,integral_div→K8,integral_finset_sum→fH,integral_image_eq_integral_abs_deriv_smul→El,integral_indicator→a8,integral_integral_swap→ϳ,integral_mono→Jk,integral_mul_const→ah,integral_nonneg→ck,integral_sub_right_eq_self→qs,integral_sub→K7,integral_tsum→Jj,lintegral_liminf_le→yh,norm_integral_le_integral_norm→ű,ofReal_integral_eq_lintegral_ofReal→ŵ,setIntegral_congr_fun→ð,setIntegral_const→eh,setIntegral_indicator→ba,setIntegral_le_integral→dQ,setIntegral_mono_on→Ą,setIntegral_mono_set→fg,setIntegral_nonneg→ag,setIntegral_union→ϒ,tendsto_integral_of_dominated_convergence→Ϭ
open MeasureTheory.Integrable renaming of_bound→Jm
open MeasureTheory.IntegrableOn renaming mono_set→Ff,of_bound→Ŷ
open MeasureTheory.Measure renaming integral_comp_mul_left→bj,measurePreserving_neg→kR,prod_prod→sF,prod_restrict→e4,volume_eq_prod→aq
open MeasureTheory.MeasureSpace renaming volume→ô
open MulZeroClass renaming mul_zero→Ϲ,zero_mul→ϸ
open Nat renaming Coprime→Ľ,Prime→Ê,add_sub_cancel→Đ,card_Icc→Ω,cast_le→Ņ,cast_mul→ź,cast_ne_zero→xs,cast_nonneg→ß,cast_ofNat→jb,cast_one→Ţ,cast_pos→la,cast_pow→Ĺ,cast_prod→aF,cast_sub→Ź,cast_zero→BA,ceil_pos→Ek,centralBinom→ gU,choose_mul_factorial_mul_factorial→ja,coprime_iff_gcd_eq_one→aU,coprime_of_dvd→fD,div_add_mod→yg,div_dvd_of_dvd→vh,div_le_div_right→ex,div_mul_cancel→kz,div_mul_le_self→bt,div_pos→cv,div_self→Ej,dvd_antisymm→ gT,dvd_of_mem_primeFactors→ò,eq_of_mul_eq_mul_left→ο,exists_prime_and_dvd→pa,factorial→ gx,factorization_eq_zero_of_not_dvd→Ď,factorization_mul→Ũ,factorization_prod_pow_eq_self→aT,floor_eq_iff→xr,floor_le→í,floor_mono→af,floor_natCast→k_,gcd_dvd_left→eg,gcd_dvd_right→bc,gcd→jg,le_ceil→Fe,le_div_iff_mul_le→aW,le_floor_iff→ş,le_floor→į,le_induction→bE,le_log_of_pow_le→i',le_of_dvd→Ī,le_of_lt→Ei,le_sqrt→Fd,le_succ→dh,log→k9,lt_div_mul_add→vg,lt_floor_add_one→ĸ,lt_pow_self→my,lt_pow_succ_log_self→ gw,lt_two_pow_self→e3,measurable_floor→ϛ,mem_divisors→ú,mem_primeFactors→è,minFac_dvd→Ϗ,minFac_prime→bD,minFac→fz,mod_lt→H5,mul_div_cancel'→ÿ,mul_div_cancel_left→Ϛ,mul_div_le→A2,mul_le_mul_left→sT,mul_pos→ab,not_dvd_ordCompl→i_,not_prime_one→k8,odd_iff→sD,one_le_iff_ne_zero→Ù,one_le_pow→A1,ordProj_dvd→ł,pos_of_dvd_of_pos→aV,pos_of_ne_zero→Ρ,pow_div→Fc,pow_le_pow_left→e0,pow_le_pow_right→bb,pow_log_le_self→jU,prime_dvd_prime_iff_eq→Ģ,prime_of_mem_primeFactors→Ú,prime_two→Bz,prod_factorization_pow_eq_self→Ϙ,sqrt_le→sC,sqrt→c3,strong_induction_on→pj,sub_add_cancel→aS,sub_le→ig,succ_ne_zero→l8,support_factorization→κ
open Nat.Coprime renaming gcd_mul→H7,prod_right→H6
open Nat.Prime renaming factorization_pos_of_dvd→iK
open Neg renaming neg→LI
open NormOneClass renaming norm_one→ef
open Pi renaming add_apply→lj
open Prime renaming dvd_finset_prod_iff→mX
open Prod.mk renaming injEq→mx
open Real renaming abs_sin_le_abs→sB,add_one_le_exp→Õ,continuousOn_log→d0,continuous_fourierChar→eZ,cos→Ji,exp_add→ñ,exp_le_exp→î,exp_le_one_iff→ϥ,exp_log→ĕ,exp_lt_exp→ie,exp_nat_mul→cy,exp_neg→ϑ,exp_one_lt_d9→aM,exp_pos→Ô,exp_sum→aw,exp_zero→jT,exp→Â,fourier_real_eq_integral_exp_smul→Ę,hasDerivAt_log→eT,le_sqrt→ g0,log_div→ù,log_exp→ì,log_inv→By,log_le_log→Ï,log_le_sub_one_of_pos→Ò,log_lt_iff_lt_exp→ph,log_lt_log→xq,log_mul→Χ,log_nonneg→Ö,log_one→dz,log_pos→Ĵ,log_pow→ı,log_prod→bZ,log_rpow→bY,log_sqrt→f_,log_two_gt_d9→j0,log→À,lt_log_iff_exp_lt→pg,measurable_exp→eS,measurable_log→bq,mul_self_sqrt→Μ,norm_eq_abs→vq,norm_of_nonneg→Î,one_le_exp→a7,one_le_rpow→Ϯ,one_lt_rpow→li,one_rpow→n0,pi_gt_three→vp,pi_lt_four→xp,pi_pos→f5,pi→Ó,rpow_add_one→vf,rpow_add→Į,rpow_def_of_pos→ė,rpow_le_rpow_of_exponent_le→ê,rpow_le_rpow_of_nonpos→eY,rpow_le_rpow→f4,rpow_mul→Ϡ,rpow_natCast→χ,rpow_neg_one→ļ,rpow_neg→Ł,rpow_nonneg→ϙ,rpow_one→cW,rpow_pos_of_pos→ü,rpow_sub→A0,rpow_two→cV,sin_sq_add_cos_sq→pf,sin→ gH,sq_sqrt→ϣ,sqrt_div→nZ,sqrt_eq_rpow→ŭ,sqrt_le_iff→vo,sqrt_le_left→ve,sqrt_le_sqrt→Š,sqrt_lt'→AZ,sqrt_mul→ϵ,sqrt_nonneg→ū,sqrt_pos→be,sqrt_sq→kQ,sqrt→Æ,sum_le_exp_of_nonneg→a3,summable_nat_rpow_inv→aL,volume_real_Icc_of_le→mW,volume_real_Ioc_of_le→mV
open Set renaming EqOn→cu,Icc→Ý,Ico_subset_Icc_self→pe,Ico→am,Iic_union_Ioi→Jh,Iio→ic,InjOn→xo,Ioc_disjoint_Ioc_of_le→nP,Ioc_subset_Icc_self→al,Ioc_union_Ioc_eq_Ioc→ gv,Ioc_union_Ioi_eq_Ioi→xn,Ioc→Ĥ,Ioi→f9,PairwiseDisjoint→sA,compl_Ioi→Eh,disjoint_left→Ϥ,indicator_nonneg→sz,indicator_of_mem→Ĭ,indicator_of_notMem→ĝ,indicator→ģ,inter_eq_right→bR,mem_Icc→Ο,mem_Ici→i9,mem_Ico→sy,mem_Iio→ew,mem_Ioc→sx,mem_Ioi→aE,mem_setOf_eq→l7,mem_union→el,range→Jg,uIcc_of_le→ĺ,uIcc→ gS,uIoc_of_le→AY,uIoc→K6
open Sigma renaming fst→vd
open Sigma.mk renaming inj_iff→ rk
open Summable renaming mul_of_nonneg→LH,of_norm_bounded→ż,of_norm→ rj,sum_le_tsum→nY,tsum_add→c7,tsum_le_of_sum_le→LG,tsum_le_tsum→ gG,tsum_mul_tsum→c6
open VectorFourier renaming fourierIntegral_continuous→bp
open _root_ renaming ContinuousAt→vk,ContinuousOn→ce,Continuous→Ų,Disjoint→ϊ,Finset→Ŭ,HasDerivAt→cQ,IntervalIntegrable→ gA,IsPrimePow→ gz,MeasurableSet→lk,Measurable→a9,Set→sS,Summable→ï,abs_add_le→ gu,abs_div→vc,abs_le→cP,abs_mul→c2,abs_neg→Bx,abs_nonneg→cd,abs_of_nonneg→Ŝ,abs_of_nonpos→Jf,abs_of_pos→Ψ,abs_sub_comm→υ,add_assoc→kP,add_div→Bw,add_le_add→ώ,add_nonneg→AX,add_zero→ϫ,aestronglyMeasurable_of_tendsto_ae→l6,and_true→H4,congrArg→dp,congr_arg→Eg,continuousAt_const→AW,continuousOn_const→İ,continuousOn_id→ι,continuous_const→bQ,dist_eq_norm→K5,div_eq_inv_mul→ee,div_eq_mul_inv→bP,div_le_div_iff₀→Ŗ,div_le_div_of_nonneg_left→Ļ,div_le_div_of_nonneg_right→õ,div_le_div₀→lh,div_le_iff₀→Ė,div_le_one_of_le₀→dc,div_le_one→Ű,div_le_self→nX,div_lt_iff₀→bC,div_lt_one→ř,div_mul_eq_mul_div→ gt,div_nonneg→ń,div_one→Bv,div_pos→Ϫ,div_pow→kO,dvd_mul_left→K4,dvd_mul_of_dvd_left→k7,dvd_mul_of_dvd_right→bo,dvd_mul_right→bB,dvd_pow_self→K3,dvd_rfl→K2,dvd_trans→Ef,eq_or_lt_of_le→ gs,exists_nat_gt→sw,geom_sum_eq→ gZ,hasSum_coe_mul_geometric_of_norm_lt_one→jZ,if_neg→ĭ,if_pos→ğ,iff_false→kN,integrableOn_exp_mul_Ioi→ak,integrableOn_exp_mul_complex_Iic→mw,integrableOn_exp_mul_complex_Ioi→mv,integrable_inv_one_add_sq→Ž,integral_exp_mul_Ioi→cO,integral_exp_mul_complex_Iic→ o',integral_exp_mul_complex_Ioi→fy,integral_ofReal→dy,integral_rpow→bA,intervalIntegrable_const→ib,inv_anti₀→nW,inv_inv→K1,inv_le_comm₀→ky,inv_le_iff_one_le_mul₀'→ ri,inv_le_inv₀→Je,inv_le_one_of_one_le₀→sR,inv_lt_one_of_one_lt₀→sQ,inv_ne_zero→cN,inv_nonneg→qr,inv_pos→KZ,inv_pow→KY,isPrimePow_nat_iff→dK,ite_eq_right_iff→c1,ite_false→f8,le_div_iff₀→ă,le_max_left→ϭ,le_max_right→aQ,le_min→qq,le_of_eq→iJ,le_of_lt→H3,le_of_mul_le_mul_left→jS,le_of_tendsto→sv,le_rfl→aA,le_trans→Ř,lt_div_iff₀→su,lt_mem_nhds→LF,lt_of_le_of_ne→ed,lt_of_lt_of_le→à,lt_of_not_ge→ec,lt_or_gt_of_ne→kx,lt_trans→iI,map_mul→KX,measurableEmbedding_neg→sP,measurableSet_Icc→á,measurableSet_Ici→av,measurableSet_Ico→eb,measurableSet_Iic→ea,measurableSet_Iio→ gY,measurableSet_Ioc→Ĩ,measurableSet_Ioi→ħ,measurableSet_le→nO,measurable_const→ς,measurable_fst→d',measurable_id→ϗ,measurable_of_countable→Τ,measurable_snd→bO,measure_Icc_lt_top→Ķ,min_eq_left→xm,min_eq_right→vb,min_le_left→xl,min_le_right→mu,mul_add→kM,mul_assoc→ķ,mul_comm→Ş,mul_div_assoc'→H2,mul_div_assoc→dn,mul_eq_zero→ gX,mul_inv_cancel₀→Bu,mul_le_mul_of_nonneg_left→Ç,mul_le_mul_of_nonneg_right→Ñ,mul_le_mul→Ĝ,mul_le_of_le_one_left→ct,mul_left_cancel₀→l5,mul_ne_zero→kw,mul_nonneg→š,mul_one_div→ϐ,mul_one→Ō,mul_pos→ gW,mul_pow→aP,mul_sub→va,ne_eq→dP,ne_of_lt→H1,ne_zero_of_dvd_ne_zero→i8,neg_div_neg_eq→kv,nhds→ms,norm_add_le→ϟ,norm_div→d_,norm_inv→mr,norm_mul→ä,norm_neg→xk,norm_nonneg→Û,norm_pos_iff→u',norm_pow→xj,norm_prod→eR,norm_sub_le→ap,norm_sub_norm_le→eQ,norm_sub_rev→KW,norm_sum_le→ĩ,norm_tsum_le_tsum_norm→Α,norm_zero→aZ,not_le→i7,not_lt→H0,not_or→qp,nsmul_eq_mul→ś,ofReal_norm_eq_enorm→xi,one_div_le_one_div_of_le→ã,one_div_mul_eq_div→l4,one_div_mul_one_div_rev→sO,one_div_pow→Ň,one_div→ϴ,one_le_div→cM,one_le_inv₀→Jd,one_le_pow₀→st,one_mul→ĳ,one_ne_zero→LD,one_pow→Bt,pow_add→mq,pow_le_pow_left₀→ě,pow_le_pow_right₀→ύ,pow_ne_zero→b0,pow_nonneg→l3,pow_one→mo,pow_pos→Ŋ,pow_succ'→kL,pow_succ→ql,pow_zero→xh,smul_eq_mul→œ,sq_abs→HZ,sq_le_sq'→au,sq_nonneg→Ĉ,sq_pos_of_pos→ia,starRingEnd→ŀ,sub_add_cancel→HY,sub_eq_add_neg→qo,sub_le_iff_le_add→Bs,sub_ne_zero→LC,sub_nonneg→az,sub_zero→qn,summable_geometric_of_lt_one→ē,summable_nat_add_iff→ku,summable_of_ne_finset_zero→ gq,summable_zero→Jc,tendsto_const_nhds→cc,true_and→xg,tsum_congr→ό,tsum_eq_tsum_of_ne_zero_bij→Ϣ,tsum_geometric_of_lt_one→Γ,tsum_geometric_of_norm_lt_one→nV,tsum_ite_eq→LB,tsum_mul_left→η,tsum_mul_tsum_of_summable_norm→nN,tsum_nonneg→dO,zero_add→iH,zero_le_one→Œ,zero_lt_one→kt,zero_sub→xf
open intervalIntegral renaming integral_add→yf,integral_const_mul→f3,integral_const→cx,integral_eq_sub_of_hasDerivAt→Κ,integral_mono_on→ gr,integral_of_le→ī,integral_sub→ye,intervalIntegrable_rpow→eX,norm_integral_le_of_norm_le_const→dx
section
open Finset MeasureTheory Set
def HW:Prop:=∃C:ℝ,0<C∧∀X T:ℝ,1≤X→1≤T→∀a:ℕ→ℂ,(∀n:ℕ,‖a n‖≤1)→∫t in(-T)..T,‖∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,a n*(n:ℂ)^(-(1+Å*t))‖^2≤C*(T/X+1)
def HV:Prop:=∃C i5 ks:ℝ,0<C∧∀X P₁ Č T:ℝ,ks≤X→i5≤P₁→À Č^(480:ℕ)≤P₁→P₁≤Č→Č≤Â (Æ (À X))→1≤T→T≤X/2→let S:sS ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤p∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀ň:ℝ,|ň|≤X→(∀t:ℝ,|t|≤X→∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ)≤∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(f p*È (-Å*t*À (p:ℝ))).re)/(p:ℝ))→let ĵ:ℝ:=∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ);let HU:sS ℝ:=if(1/8:ℝ)*À (À X)≤ĵ then Ý (-T) T else{t∈Ý (-T) T|À X^(1/16:ℝ)< |t-ň|};∫t in HU,‖∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Å*t))‖^2≤C*(T/(X/Č)+1)*(À Č^(1/3:ℝ)/P₁^(1/12:ℝ)+1/À X^(1/50:ℝ))
def AU:Prop:=∃C i5 ks:ℝ,0<C∧∀X P₁ Č:ℝ,ks≤X→i5≤P₁→À Č^(480:ℕ)≤P₁→P₁≤Č→Č≤Â (Æ (À X))→let S:sS ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤p∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀ň:ℝ,|ň|≤X→let ĵ:ℝ:=∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ);ĵ<(1/8:ℝ)*À (À X)→(∀t:ℝ,|t|≤X→ĵ≤∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(f p*È (-Å*t*À (p:ℝ))).re)/(p:ℝ))→∀t:ℝ,|t|≤X/2→|t-ň|≤À X^(1/16:ℝ)→‖∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Å*t))‖≤C*(Â (-ĵ/2)/(1+|t-ň|)+1/À X^(1/16:ℝ))
end
section
open Finset
open scoped Classical
def u_:Prop:=∃C i5 ks:ℝ,0<C∧∀X P₁ Č u:ℝ,ks≤X→i5≤P₁→À Č^(480:ℕ)≤P₁→P₁≤Č→Č≤Â (Æ (À X))→X/2≤u→u≤2*X→∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀ň:ℝ,|ň|≤X→let ĵ:ℝ:=∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ);ĵ<(1/8:ℝ)*À (À X)→∀t:ℝ,|t|≤X/2→|t-ň|≤À X^(1/16:ℝ)→let ŗ:Ŭ ℕ:=(Á 1 ⌊Æ (À X)⌋₊).filter (fun j=>(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)));∀Ϝ:Ŭ ℕ,Ϝ⊆ŗ→let cK:ℕ→ℂ:=fun n=>if∀j∈Ϝ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j)))then 1 else 0;‖(∑n∈Á 1 ⌊u⌋₊,cK n*f n*(n:ℂ)^(-Å*t))-((u:ℂ)^(Å*(ň-t))/(1+Å*(ň-t)))*(∑n∈Á 1 ⌊u⌋₊,cK n*f n*(n:ℂ)^(-Å*ň))‖≤C*u/À X^(2/25:ℝ)
def u8:Prop:=∃C i5 ks:ℝ,0<C∧∀X P₁ Č u:ℝ,ks≤X→i5≤P₁→À Č^(480:ℕ)≤P₁→P₁≤Č→Č≤Â (Æ (À X))→X/2≤u→u≤2*X→let Ē:sS ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀ň:ℝ,|ň|≤3*X/4→let ĵ:ℝ:=∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ);ĵ<(1/8:ℝ)*À (À X)→(∀t:ℝ,|t|≤X→ĵ≤∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(f p*È (-Å*t*À (p:ℝ))).re)/(p:ℝ))→‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator f n*(n:ℂ)^(-Å*ň)‖≤C*u*(Â (-ĵ/2)+1/À X^(1/16:ℝ))
lemma cj{X Č:ℝ}(hX:Â 16≤X)(xO:1≤À Č)(j:ℕ):j∈(Á (1:ℕ) ⌊Æ (À X)⌋₊).filter (fun j:ℕ=>(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)))↔1≤j∧(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)):=by
 have ue:16≤À X:=by rw[←ì 16];exact Ï (Ô 16) hX
 have JC:4≤Æ (À X):=by rw[show(4:ℝ)=Æ 16 by norm_num];exact Š ue
 simp only[Ã,Ä];constructor;·rintro⟨⟨k0,_⟩,hQ⟩;exact⟨k0,hQ⟩
 ·rintro⟨k0,hQ⟩;refine⟨⟨k0,?_⟩,hQ⟩;rw[ş (by linarith)];by_cases hj:j=1;·subst hj;norm_num;linarith
  ·have CV:2≤j:=by omega
   have Ku:Â ((j:ℝ)^(4*j+2)*À Č^j)≤Â (Æ (À X)):=by simpa[hj]using hQ
   have d8:=î.1 Ku;have IG:(j:ℝ)≤(j:ℝ)^(4*j+2):=by
    have GB:(1:ℝ)≤j:=by exact_mod_cast k0
    calc(j:ℝ)=(j:ℝ)^1:=(mo _).symm
    _≤(j:ℝ)^(4*j+2):=ύ GB (by omega)
   have kE:(1:ℝ)≤À Č^j:=st xO;nlinarith
lemma fn{X Č:ℝ}(hX:Â 16≤X)(xO:1≤À Č):((2:ℝ)^((Á (1:ℕ) ⌊Æ (À X)⌋₊).filter (fun j:ℕ=>(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)))).card)≤(2:ℝ)^256*À X^(1/64:ℝ):=by
 set ŗ:Ŭ ℕ:=(Á (1:ℕ) ⌊Æ (À X)⌋₊).filter (fun j:ℕ=>(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)));have ue:16≤À X:=by rw[←ì 16];exact Ï (Ô 16) hX
 have Lx:(1:ℝ)≤À X^(1/64:ℝ):=Ϯ (by linarith) (by norm_num);by_cases bJ:ŗ.card≤256
 ·calc(2:ℝ)^ŗ.card≤(2:ℝ)^256:=ύ (by norm_num) bJ
  _≤(2:ℝ)^256*À X^(1/64:ℝ):=by nlinarith
 ·push_neg at bJ;have d7:ŗ.Nonempty:=Finset.card_pos.1 (by omega);set M:=ŗ.max' d7;have An:M∈ŗ:=Finset.max'_mem _ d7;have ő:ŗ⊆Á 1 M:=fun j hj=>by rw[Ä];exact⟨((cj hX xO j).1 hj).1,e7 _ _ hj⟩
  have fW:ŗ.card≤M:=by simpa using Ť ő
  have IV:256≤M:=by omega
  have DP:M≠1:=by omega
  have Ks:Â ((M:ℝ)^(4*M+2)*À Č^M)≤Â (Æ (À X)):=by have:=((cj hX xO M).1 An).2;simpa[DP]using this
  have d8:=î.1 Ks;have kE:(1:ℝ)≤À Č^M:=st xO;have I_:(256:ℝ)^(4*M)≤(M:ℝ)^(4*M+2):=by
   have HI:(256:ℝ)≤M:=by exact_mod_cast(by omega:256≤M)
   calc(256:ℝ)^(4*M)≤(M:ℝ)^(4*M):=ě (by norm_num) HI _
   _≤(M:ℝ)^(4*M+2):=ύ (by linarith) (by omega)
  have AL:((2:ℝ)^M)^32≤Æ (À X):=by
   have ũ:((2:ℝ)^M)^32=(256:ℝ)^(4*M):=by rw[←pow_mul,show(256:ℝ)=2^8 by norm_num,←pow_mul];ring
   rw[ũ];nlinarith[l3 (by norm_num:(0:ℝ)≤256) (4*M)]
  have AM:(2:ℝ)^M≤À X^(1/64:ℝ):=by
   have hr:À X^(1/64:ℝ)=(Æ (À X))^(1/32:ℝ):=by rw[ŭ,←Ϡ (by linarith)];norm_num
   rw[hr];have h1:(((2:ℝ)^M)^(32:ℝ))^(1/32:ℝ)≤(Æ (À X))^(1/32:ℝ):=f4 (by positivity) (by simpa[χ]using AL) (by norm_num);rw[←Ϡ (by positivity)]at h1;simpa using h1
  calc(2:ℝ)^ŗ.card≤(2:ℝ)^M:=ύ (by norm_num) fW
  _≤À X^(1/64:ℝ):=AM
  _≤(2:ℝ)^256*À X^(1/64:ℝ):=by nlinarith
lemma iy{X P₁ Č:ℝ}(hX:Â 16≤X)(xO:1≤À Č)(n:ℕ):let ŗ:Ŭ ℕ:=(Á 1 ⌊Æ (À X)⌋₊).filter (fun j=>(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)));let Ē:sS ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*(if∀j∈Ϝ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j)))then(1:ℂ)else 0)=Ē.indicator (fun _=>(1:ℂ)) n:=by
 classical
  dsimp only;set ŗ:Ŭ ℕ:=(Á 1 ⌊Æ (À X)⌋₊).filter (fun j=>(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)));set Ē:sS ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};set B:Ŭ ℕ:=ŗ.filter (fun j=>∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))))with x';have hg:∀Ϝ∈ŗ.powerset,(if∀j∈Ϝ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j)))then(1:ℂ)else 0)=if Ϝ⊆B then(1:ℂ)else 0:=by
   intro Ϝ jk;have sW:Ϝ⊆ŗ:=ez.1 jk;simp only[x',Finset.subset_iff,Ã];by_cases h:∀j∈Ϝ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j)));·rw[ğ h,ğ (fun j hj=>⟨sW hj,h j hj⟩)]
   ·rw[ĭ h,ĭ (fun h'=>h (fun j hj=>(h' hj).2))]
  rw[Ì rfl fun Ϝ jk=>by rw[hg Ϝ jk]];have BV:B.powerset⊆ŗ.powerset:=Finset.powerset_mono.2 (ϕ _ _);have gP:∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*(if Ϝ⊆B then(1:ℂ)else 0)=∑Ϝ∈B.powerset,(-1:ℂ)^Ϝ.card:=by
   rw[←di BV];·refine Ì rfl fun Ϝ jk=>by rw[ğ (ez.1 jk),Ō]
   ·intro Ϝ _ sX;rw[ez]at sX;rw[ĭ sX,Ϲ]
  rw[gP];have o8:B=∅↔n∈Ē:=by
   simp only[x',e8,Ē,l7];constructor;·intro h j k0 hQ;have CT:j∈ŗ:=(cj hX xO j).2 ⟨k0,hQ⟩;have:=h CT;push_neg at this;exact this
   ·intro h j hj;obtain⟨k0,hQ⟩:=(cj hX xO j).1 hj;push_neg;exact h j k0 hQ
  by_cases E7:B=∅;·rw[E7,Finset.powerset_empty,d2,Finset.card_empty,xh];rw[Ĭ (o8.1 E7)]
  ·rw[ĝ (fun hn=>E7 (o8.2 hn))];have d6:=Finset.sum_powerset_neg_one_pow_card (x:=B);have ζ:(∑Ϝ∈B.powerset,(-1:ℤ)^Ϝ.card:ℤ)=0:=by simpa[E7]using d6
   have:(∑Ϝ∈B.powerset,(-1:ℂ)^Ϝ.card)=((∑Ϝ∈B.powerset,(-1:ℤ)^Ϝ.card:ℤ):ℂ):=by push_cast;rfl
   rw[this,ζ,BC]
lemma kr(a:ℕ→ℂ)(A B:ℕ)(hA:1≤A)(HA:A≤B)(E8:B≤2*A)(K:ℝ)(hK:0≤K)(hS:∀m:ℕ,A-1≤ m→m≤B→‖∑n∈Á 1 m,a n‖≤K*m):‖∑n∈Á A B,a n*(n:ℂ)⁻¹‖≤4*K:=by
 let S:ℕ→ℂ:=fun m=>∑n∈Á 1 m,a n;have jG:∀n:ℕ,1≤n→a n=S n-S (n-1):=by
  intro n hn;simp only[S];have Ε:Á 1 n=insert n (Á 1 (n-1)):=by ext k;simp only[Ä,â];omega
  rw[Ε,å (by simp;omega)];ring
 have gc:∑n∈Á A B,a n*(n:ℂ)⁻¹=S B*(B:ℂ)⁻¹-S (A-1)*(A:ℂ)⁻¹+∑n∈ą A B,S n*((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹):=by
  clear E8 hS;induction B,HA using bE with
  |base=>simp[jG A hA,sub_mul]
  |succ k Lt ih=>
   have iY:1≤k+1:=by omega
   have cA:Á A (k+1)=insert (k+1) (Á A k):=by ext x;simp only[Ä,â];omega
   have qj:ą A (k+1)=insert k (ą A k):=by ext x;simp only[Ő,â];omega
   rw[cA,å (by simp),ih,qj,å (by simp),jG (k+1) iY,Đ];ring
 rw[gc];have Ls:(0:ℝ)<B:=by exact_mod_cast(by omega:0<B)
 have D6:(0:ℝ)<A:=by exact_mod_cast(by omega:0<A)
 have h1:‖S B*(B:ℂ)⁻¹‖≤K:=by
  rw[ä,mr,a2];calc‖S B‖*(B:ℝ)⁻¹≤(K*B)*(B:ℝ)⁻¹:=by gcongr;exact hS B (by omega) aA
  _=K:=by field_simp
 have h2:‖S (A-1)*(A:ℂ)⁻¹‖≤K:=by
  rw[ä,mr,a2];have I8:((A-1:ℕ):ℝ)≤A:=by exact_mod_cast ig A 1
  calc‖S (A-1)‖*(A:ℝ)⁻¹≤(K*(A-1:ℕ))*(A:ℝ)⁻¹:=by gcongr;exact hS (A-1) aA (by omega)
  _≤(K*A)*(A:ℝ)⁻¹:=by gcongr
  _=K:=by field_simp
 have h3:‖∑n∈ą A B,S n*((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹)‖≤2*K:=by
  have cl:∀n∈ą A B,‖S n*((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹)‖≤K*(1/(n:ℝ)):=by
   intro n hn;rw[Ő]at hn;have b6:(0:ℝ)<n:=by exact_mod_cast(by omega:0<n)
   have cn:((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹)=((1/(n:ℝ)-1/((n+1:ℕ):ℝ):ℝ):ℂ):=by push_cast;simp[ϴ]
   have gh:0≤1/(n:ℝ)-1/((n+1:ℕ):ℝ):=by have:1/((n+1:ℕ):ℝ)≤1/(n:ℝ):=ã b6 (by exact_mod_cast dh n);linarith
   rw[ä,cn,Ø,Î gh];have Lk:=hS n (by omega) (by omega);have ũ:(1/(n:ℝ)-1/((n+1:ℕ):ℝ))*n=1/((n+1:ℕ):ℝ):=by push_cast;field_simp;ring
   have bV:1/((n+1:ℕ):ℝ)≤1/(n:ℝ):=ã b6 (by exact_mod_cast dh n);calc‖S n‖*(1/(n:ℝ)-1/((n+1:ℕ):ℝ))≤(K*n)*(1/(n:ℝ)-1/((n+1:ℕ):ℝ)):=by gcongr
   _=K*((1/(n:ℝ)-1/((n+1:ℕ):ℝ))*n):=by ring
   _=K*(1/((n+1:ℕ):ℝ)):=by rw[ũ]
   _≤K*(1/(n:ℝ)):=by gcongr
  have xY:∑n∈ą A B,(1:ℝ)/(n:ℝ)≤2:=by
   have KM:(B:ℝ)≤2*A:=by exact_mod_cast E8
   calc∑n∈ą A B,(1:ℝ)/(n:ℝ)≤∑_n∈ą A B,(1:ℝ)/(A:ℝ):=by refine Ð fun n hn=>ã D6 (by exact_mod_cast(Ő.1 hn).1)
   _=((ą A B).card:ℝ)*(1/(A:ℝ)):=by simp
   _≤(B:ℝ)*(1/(A:ℝ)):=by
    have:(ą A B).card≤B:=by simp
    gcongr
   _≤(2*A)*(1/(A:ℝ)):=by gcongr
   _=2:=by field_simp
  calc‖∑n∈ą A B,S n*((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹)‖≤∑n∈ą A B,‖S n*((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹)‖:=ĩ _ _
  _≤∑n∈ą A B,K*(1/(n:ℝ)):=Ð cl
  _=K*∑n∈ą A B,(1:ℝ)/(n:ℝ):=(Þ _ _ _).symm
  _≤K*2:=by gcongr
  _=2*K:=by ring
 calc‖S B*(B:ℂ)⁻¹-S (A-1)*(A:ℂ)⁻¹+∑n∈ą A B,S n*((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹)‖≤‖S B*(B:ℂ)⁻¹-S (A-1)*(A:ℂ)⁻¹‖+‖∑n∈ą A B,S n*((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹)‖:=ϟ _ _
 _≤‖S B*(B:ℂ)⁻¹‖+‖S (A-1)*(A:ℂ)⁻¹‖+‖∑n∈ą A B,S n*((n:ℂ)⁻¹-((n+1:ℕ):ℂ)⁻¹)‖:=by linarith[ap (S B*(B:ℂ)⁻¹) (S (A-1)*(A:ℂ)⁻¹)]
 _≤K+K+2*K:=by linarith
 _=4*K:=by ring
lemma l2(n:ℕ)(hn:0<n)(t:ℝ):(n:ℂ)^(-(1+Å*t))=(n:ℂ)^(-Å*t)*(n:ℂ)⁻¹:=by
 have b6:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
 rw[æ b6,æ b6];have he:ij (n:ℂ)*-(1+Å*t)=ij (n:ℂ)*(-Å*t)+(-ij (n:ℂ)):=by ring
 rw[he,Ĳ,Complex.exp_neg,Complex.exp_log b6]
lemma gL(u:ℝ)(hu:0<u)(s:ℝ):‖(u:ℂ)^(Å*s)/(1+Å*s)‖≤2/(1+|s|):=by
 have A6:(u:ℂ)≠0:=by exact_mod_cast hu.ne'
 have jv:‖(u:ℂ)^(Å*s)‖=1:=by
  rw[æ A6,←ā hu.le];have:(À u:ℂ)*(Å*s)=↑(À u*s)*Å:=by push_cast;ring
  rw[this,ç]
 have iB:(1+|s|)/2≤‖(1:ℂ)+Å*s‖:=by
  have gQ:‖(1:ℂ)+Å*s‖^2=1+s^2:=by rw[cD,Ů];simp[sq]
  have gh:0≤‖(1:ℂ)+Å*s‖:=Û _;have bV:((1+|s|)/2)^2≤1+s^2:=by have:|s|^2=s^2:=HZ s;nlinarith[Ĉ (1-|s|)]
  nlinarith[Ĉ ((1+|s|)/2-‖(1:ℂ)+Å*s‖)]
 rw[d_,jv];calc 1/‖(1:ℂ)+Å*s‖≤1/((1+|s|)/2):=ã (by positivity) iB
 _=2/(1+|s|):=by field_simp
set_option maxHeartbeats 800000 in lemma main_R08:u_→u8→AU:=by
 rintro⟨Θ,jQ,jO,mT,G'⟩⟨iG,jP,jN,I5,Hs⟩;set C:ℝ:=4*(2*iG+Θ*(2:ℝ)^256)with D5;refine⟨C,max (max jQ jP) 3,max (max jO jN) (Â 16),by positivity,fun X P₁ Č hX q8 iN EY Hd=>?_⟩;intro S f ki EP Dc ň qD ĵ nH rq t m_ m9;have G6:jO≤X:=Ř (Ř (ϭ _ _) (ϭ _ _)) hX;have G5:jN≤X:=Ř (Ř (aQ _ _) (ϭ _ _)) hX;have o4:Â 16≤X:=Ř (aQ _ _) hX;have EX:0<X:=à (Ô 16) o4;have Lj:4≤X:=Ř (by have:=Õ (16:ℝ);linarith) o4;have Hf:jQ≤P₁:=Ř (Ř (ϭ _ _) (ϭ _ _)) q8;have He:jP≤P₁:=Ř (Ř (aQ _ _) (ϭ _ _)) q8;have Kv:3≤P₁:=Ř (aQ _ _) q8;have Kt:3≤Č:=Ř Kv EY;have CN:1≤À Č:=by
  have Kd:Â 1≤3:=by have:=aM;linarith
  rw[←ì 1];exact Ï (Ô 1) (Ř Kd Kt)
 have ue:16≤À X:=by rw[←ì 16];exact Ï (Ô 16) o4
 set ŗ:Ŭ ℕ:=(Á 1 ⌊Æ (À X)⌋₊).filter (fun j=>(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)));set Ē:sS ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};have q7:∀n∈Á ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Å*t))=(Ē.indicator f n*(n:ℂ)^(-Å*t))*(n:ℂ)⁻¹:=by
  intro n hn;rw[Ä]at hn;have aI:X≤(n:ℝ):=Nat.ceil_le.1 hn.1;have lz:(n:ℝ)≤2*X:=(ş (by linarith)).1 hn.2;have b6:0<n:=à (Ek.2 EX) hn.1;rw[l2 n b6 t];have cZ:n∈S↔n∈Ē:=by simp only[S,Ē,l7];exact⟨fun h=>h.2.2,fun h=>⟨aI,lz,h⟩⟩
  by_cases h:n∈Ē;·rw[Ĭ (cZ.2 h),Ĭ h];ring
  ·rw[ĝ (fun hs=>h (cZ.1 hs)),ĝ h];simp
 rw[Ì rfl q7];set K:ℝ:=(2*iG+Θ*(2:ℝ)^256)*(Â (-ĵ/2)/(1+|t-ň|)+1/À X^(1/16:ℝ))with x8;have DU:0≤K:=by positivity
 have I9:1≤⌈X⌉₊:=Ek.2 EX;have HA:⌈X⌉₊≤⌊2*X⌋₊:=by
  have h1:(⌈X⌉₊:ℝ)≤X+1:=(Nat.ceil_lt_add_one EX.le).le;have h2:2*X-1≤(⌊2*X⌋₊:ℝ):=by linarith[ĸ (2*X)]
  exact_mod_cast(by linarith:(⌈X⌉₊:ℝ)≤(⌊2*X⌋₊:ℝ))
 have E8:⌊2*X⌋₊≤2*⌈X⌉₊:=by
  have h1:(⌊2*X⌋₊:ℝ)≤2*X:=í (by linarith);have h2:X≤(⌈X⌉₊:ℝ):=Fe X;have h3:(⌊2*X⌋₊:ℝ)≤((2*⌈X⌉₊:ℕ):ℝ):=by push_cast;linarith
  exact_mod_cast h3
 refine(kr (fun n=>Ē.indicator f n*(n:ℂ)^(-Å*t)) ⌈X⌉₊ ⌊2*X⌋₊ I9 HA E8 K DU ?_).trans (iJ (by rw[D5,x8];ring));intro m gD ze;have xI:X/2≤(m:ℝ):=by
  have h1:((⌈X⌉₊-1:ℕ):ℝ)≤ m:=by exact_mod_cast gD
  have h2:X-1≤((⌈X⌉₊-1:ℕ):ℝ):=by
   have:(⌈X⌉₊:ℝ)=((⌈X⌉₊-1:ℕ):ℝ)+1:=by exact_mod_cast(aS I9).symm
   linarith[Fe X]
  linarith
 have xJ:(m:ℝ)≤2*X:=Ř (by exact_mod_cast ze) (í (by linarith));have vm:(0:ℝ)< m:=by linarith
 have GM:⌊(m:ℝ)⌋₊=m:=k_ m;let cK:Ŭ ℕ→ℕ→ℂ:=fun Ϝ n=>if∀j∈Ϝ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j)))then 1 else 0;have IZ:∀s:ℝ,∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*s)=∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*∑n∈Á 1 m,cK Ϝ n*f n*(n:ℂ)^(-Å*s):=by
  intro s;simp_rw[Þ];rw[Ι];refine Ì rfl fun n _=>?_;have cl:∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*(cK Ϝ n*f n*(n:ℂ)^(-Å*s))=(∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*cK Ϝ n)*(f n*(n:ℂ)^(-Å*s)):=by rw[bl];refine Ì rfl fun Ϝ _=>by ring
  have DY:=iy (P₁:=P₁) o4 CN n;dsimp only at DY;rw[cl];change Ē.indicator f n*(n:ℂ)^(-Å*s)=(∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*cK Ϝ n)*(f n*(n:ℂ)^(-Å*s));rw[show(∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*cK Ϝ n)=Ē.indicator (fun _=>(1:ℂ)) n from DY];by_cases hn:n∈Ē<;>simp[ģ,hn]
 set α:ℂ:=((m:ℝ):ℂ)^(Å*(ň-t))/(1+Å*(ň-t))with s0;have lJ:(∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*t))-α*(∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*ň))=∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*((∑n∈Á 1 m,cK Ϝ n*f n*(n:ℂ)^(-Å*t))-α*(∑n∈Á 1 m,cK Ϝ n*f n*(n:ℂ)^(-Å*ň))):=by rw[IZ t,IZ ň,Þ,←ć];refine Ì rfl fun Ϝ _=>by ring
 have Dq:‖(∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*t))-α*(∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*ň))‖≤Θ*(2:ℝ)^256*(1/À X^(1/16:ℝ))*m:=by
  rw[lJ];have bT:‖∑Ϝ∈ŗ.powerset,(-1:ℂ)^Ϝ.card*((∑n∈Á 1 m,cK Ϝ n*f n*(n:ℂ)^(-Å*t))-α*(∑n∈Á 1 m,cK Ϝ n*f n*(n:ℂ)^(-Å*ň)))‖≤∑Jb∈ŗ.powerset,(Θ*(m:ℝ)/À X^(2/25:ℝ)):=by refine(ĩ _ _).trans (Ð fun Ϝ jk=>?_);rw[ä,xj,xk,ef,Bt,ĳ];have h1:=G' X P₁ Č (m:ℝ) G6 Hf iN EY Hd xI xJ f ki EP Dc ň qD nH t m_ m9 Ϝ (ez.1 jk);simpa[GM,s0,cK]using h1
  refine bT.trans ?_;rw[ĥ,Finset.card_powerset,ś,Ĺ,jb];have d6:=fn o4 CN;have Di:À X^(1/64:ℝ)/À X^(2/25:ℝ)≤1/À X^(1/16:ℝ):=by
   have J3:0<À X:=by linarith
   rw[Ŗ (by positivity) (by positivity),ĳ,←Į J3];exact ê (by linarith) (by norm_num)
  calc(2:ℝ)^ŗ.card*(Θ*m/À X^(2/25:ℝ))≤((2:ℝ)^256*À X^(1/64:ℝ))*(Θ*m/À X^(2/25:ℝ)):=by gcongr
  _=Θ*(2:ℝ)^256*(À X^(1/64:ℝ)/À X^(2/25:ℝ))*m:=by ring
  _≤Θ*(2:ℝ)^256*(1/À X^(1/16:ℝ))*m:=by gcongr
 have Cx:‖α*(∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*ň))‖≤2*iG*(Â (-ĵ/2)/(1+|t-ň|)+1/À X^(1/16:ℝ))*m:=by
  rw[ä];have Fs:‖α‖≤2/(1+|t-ň|):=by simpa[s0,υ]using gL (m:ℝ) vm (ň-t)
  have s8:|ň|≤3*X/4:=by
   have bv:À X^(1/16:ℝ)≤X/4:=by
    have JZ:(1:ℝ)≤À X:=by linarith
    have h1:À X^(1/16:ℝ)≤À X:=by have:=ê JZ (by norm_num:(1/16:ℝ)≤1);simpa using this
    have h2:4*À X≤X:=by have h4:=a3 (by linarith:(0:ℝ)≤À X) 3;simp[ŕ,gx]at h4;rw[ĕ EX]at h4;nlinarith[Ĉ (À X)]
    linarith
   have xx:|ň|≤|t|+|t-ň|:=by
    have:|ň|=|t-(t-ň)|:=by ring_nf
    rw[this];exact abs_sub t (t-ň)
   linarith
  have h2:=Hs X P₁ Č (m:ℝ) G5 He iN EY Hd xI xJ f ki EP Dc ň s8 nH rq;rw[GM]at h2;calc‖α‖*‖∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*ň)‖≤(2/(1+|t-ň|))*(iG*m*(Â (-ĵ/2)+1/À X^(1/16:ℝ))):=by gcongr
  _=2*iG*(Â (-ĵ/2)/(1+|t-ň|)+(1/(1+|t-ň|))*(1/À X^(1/16:ℝ)))*m:=by ring
  _≤2*iG*(Â (-ĵ/2)/(1+|t-ň|)+1/À X^(1/16:ℝ))*m:=by
   have Lw:1/(1+|t-ň|)≤1:=dc (by linarith[cd (t-ň)]) (by positivity);have xM:0≤1/À X^(1/16:ℝ):=by positivity
   have:(1/(1+|t-ň|))*(1/À X^(1/16:ℝ))≤1*(1/À X^(1/16:ℝ)):=by gcongr
   rw[ĳ]at this;gcongr
 have iT:=norm_le_norm_sub_add (∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*t)) (α*(∑n∈Á 1 m,Ē.indicator f n*(n:ℂ)^(-Å*ň)));have xX:Θ*(2:ℝ)^256*(1/À X^(1/16:ℝ))*m+2*iG*(Â (-ĵ/2)/(1+|t-ň|)+1/À X^(1/16:ℝ))*m≤K*m:=by
  rw[x8];have y8:0≤Â (-ĵ/2)/(1+|t-ň|):=by positivity
  nlinarith[š y8 vm.le]
 linarith
end
section
open Finset Real
open scoped Classical BigOperators
def u9:Prop:=∃C i5 ks:ℝ,1≤C∧∀X P₁ Č:ℝ,ks≤X→i5≤P₁→À Č^(480:ℕ)≤P₁→P₁≤Č→Č≤Â (Æ (À X))→let Y:ℝ:=Â (Æ (À X));let Ē:sS ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Y→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};∀h:ℕ→ℂ,h 1=1→(∀m n:ℕ,h (m*n)=h m*h n)→(∀n:ℕ,‖h n‖≤1)→∀σ τ:ℝ,1+1/(2*À X)≤σ→σ≤1+1/(10*Æ (À X))→|τ|≤X/4→let Ϩ:ℝ:=∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1-(h p*È (-Å*τ*À (p:ℝ))).re)/(p:ℝ);‖∑' a:ℕ,if 1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē then h a*(a:ℂ)^(-((σ:ℂ)+Å*(τ:ℂ)))else 0‖≤C*À Y*Â (-Ϩ/2)
def u7:Prop:=∃C i5 ks:ℝ,0<C∧∀X P₁ Č u:ℝ,ks≤X→i5≤P₁→À Č^(480:ℕ)≤P₁→P₁≤Č→Č≤Â (Æ (À X))→X/2≤u→u≤2*X→let Y:ℝ:=Â (Æ (À X));let Ē:sS ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Y→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};∀h:ℕ→ℂ,h 1=1→(∀m n:ℕ,h (m*n)=h m*h n)→(∀n:ℕ,‖h n‖≤1)→∀Θ:ℝ,1≤Θ→(∀σ τ:ℝ,1+1/(2*À X)≤σ→σ≤1+1/(10*Æ (À X))→|τ|≤X/4→let Ϩ:ℝ:=∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1-(h p*È (-Å*τ*À (p:ℝ))).re)/(p:ℝ);‖∑' a:ℕ,if 1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē then h a*(a:ℂ)^(-((σ:ℂ)+Å*(τ:ℂ)))else 0‖≤Θ*À Y*Â (-Ϩ/2))→let ĵ:ℝ:=∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(h p).re)/(p:ℝ);ĵ<(1/8:ℝ)*À (À X)→(∀τ:ℝ,|τ|≤X/4→ĵ≤∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(h p*È (-Å*τ*À (p:ℝ))).re)/(p:ℝ))→‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤C*Θ*u*À u*(Â (-ĵ/2)+1/À X^(1/16:ℝ))
lemma dD(m:ℕ):∏p∈(ĉ m (2*m)).filter Ê,p∣Nat.choose (2*m) m:=by
 have gQ:∀p∈(ĉ m (2*m)).filter Ê,p∣Nat.choose (2*m) m:=by
  intro p hp;simp only[Ã,Ċ]at hp;have h1:p∣(2*m).factorial:=hp.2.dvd_factorial.2 hp.1.2;have h2:¬p∣m.factorial:=fun h=>by have:=hp.2.dvd_factorial.1 h;omega
  have h3:Nat.choose (2*m) m*(m.factorial*m.factorial)=(2*m).factorial:=by
   have:=ja (show m≤2*m by omega);have ő:2*m-m=m:=by omega
   rw[ő]at this;linarith
  rw[←h3]at h1;rcases hp.2.dvd_mul.1 h1 with h|h;·exact h
  ·exfalso;rcases hp.2.dvd_mul.1 h with h'|h'<;>exact h2 h'
 exact n4 _ (fun p hp=>(Ã.mp hp).2.prime) gQ
lemma aO(m:ℕ):∑p∈(ĉ m (2*m)).filter Ê,À (p:ℝ)≤(2*m:ℝ)*À 2:=by
 by_cases hm:m=0;·subst hm;simp
 ·have pK:0<Nat.choose (2*m) m:=Nat.choose_pos (by omega);have wr:∏p∈(ĉ m (2*m)).filter Ê,p≤Nat.choose (2*m) m:=Ī pK (dD m);have qf:Nat.choose (2*m) m≤2^(2*m):=by have h:=Nat.sum_range_choose (2*m);have cZ:m∈ë (2*m+1):=Ħ.2 (by omega);exact(Finset.single_le_sum (fun _ _=>Nat.zero_le _) cZ).trans h.le
  have g':((∏p∈(ĉ m (2*m)).filter Ê,p:ℕ):ℝ)≤(2:ℝ)^(2*m):=by exact_mod_cast wr.trans qf
  have j8:(0:ℝ)<((∏p∈(ĉ m (2*m)).filter Ê,p:ℕ):ℝ):=by rw[aF];exact cR fun p hp=>by have:=(Ã.mp hp).2.pos;positivity
  have d8:=Ï j8 g';rw[aF,bZ (fun p hp=>by have:=(Ã.mp hp).2.pos;positivity),ı]at d8;simpa[ź]using d8
lemma fq(Y:ℝ)(hY:2≤Y):∑p∈(Á 1 ⌊Y⌋₊).filter Ê,À (p:ℝ)/(p:ℝ)≤8*À Y:=by
 set N:ℕ:=⌊Y⌋₊;have vn:2≤N:=į (by exact_mod_cast hY);set K:ℕ:=k9 2 N;have Lo:1≤K:=i' (by norm_num) (by simpa using vn);have AN:2^K≤N:=jU 2 (by omega);have IS:N<2^(K+1):=gw (by norm_num) N;have ő:(Á 1 N).filter Ê⊆(ë (K+1)).biUnion (fun k=>(ĉ (2^k) (2*2^k)).filter Ê):=by
  intro p hp;simp only[Ã,Ä]at hp;have iA:2≤p:=hp.2.two_le;have hk:k9 2 (p-1)<K+1:=by
   have A':p≤N:=hp.1.2;have h1:p-1<2^(K+1):=by omega
   exact(Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr h1
  refine aH.mpr ⟨k9 2 (p-1),Ħ.mpr hk,?_⟩;simp only[Ã,Ċ];refine⟨⟨?_,?_⟩,hp.2⟩;·have:=jU 2 (show p-1≠0 by omega);omega
  ·have:=gw (show 1<2 by norm_num) (p-1);rw[kL]at this;omega
 have bT:∑p∈(Á 1 N).filter Ê,À (p:ℝ)/(p:ℝ)≤∑k∈ë (K+1),∑p∈(ĉ (2^k) (2*2^k)).filter Ê,À (p:ℝ)/(p:ℝ):=by
  calc
  ∑p∈(Á 1 N).filter Ê,À (p:ℝ)/(p:ℝ)≤∑p∈(ë (K+1)).biUnion (fun k=>(ĉ (2^k) (2*2^k)).filter Ê),À (p:ℝ)/(p:ℝ):=Ë ő fun p hp _=>by
   have iA:(1:ℝ)≤(p:ℝ):=by rw[aH]at hp;rcases hp with⟨_,_,xB⟩;exact_mod_cast(Ã.mp xB).2.one_lt.le
   exact ń (Ö iA) (by linarith)
  _=∑k∈ë (K+1),∑p∈(ĉ (2^k) (2*2^k)).filter Ê,À (p:ℝ)/(p:ℝ):=by
   refine e5 fun a _ b _ je=>?_;dsimp only[LK];rw[č];intro p gC ka;simp only[Ã,Ċ]at gC ka;rcases kx je with kc|rT
   ·have bV:2*2^a≤2^b:=by rw[←kL];exact bb (by norm_num) kc
    omega
   ·have bV:2*2^b≤2^a:=by rw[←kL];exact bb (by norm_num) rT
    omega
 have z5:∀k:ℕ,∑p∈(ĉ (2^k) (2*2^k)).filter Ê,À (p:ℝ)/(p:ℝ)≤2*À 2:=by
  intro k;have nL:(0:ℝ)<((2^k:ℕ):ℝ):=by positivity
  calc
  ∑p∈(ĉ (2^k) (2*2^k)).filter Ê,À (p:ℝ)/(p:ℝ)≤∑p∈(ĉ (2^k) (2*2^k)).filter Ê,À (p:ℝ)/((2^k:ℕ):ℝ):=by
   refine Ð fun p hp=>?_;simp only[Ã,Ċ]at hp;have tV:((2^k:ℕ):ℝ)≤(p:ℝ):=by exact_mod_cast hp.1.1.le
   exact Ļ (Ö (by exact_mod_cast hp.2.one_lt.le)) nL tV
  _=(∑p∈(ĉ (2^k) (2*2^k)).filter Ê,À (p:ℝ))/((2^k:ℕ):ℝ):=by rw[←dj]
  _≤((2*(2^k):ℕ):ℝ)*À 2/((2^k:ℕ):ℝ):=by apply õ _ nL.le;simpa[ź]using aO (2^k)
  _=2*À 2:=by push_cast;field_simp[nL.ne']
 have As:((K+1:ℕ):ℝ)*À 2≤2*À Y:=by
  have h1:(2:ℝ)^K≤Y:=by
   calc(2:ℝ)^K=((2^K:ℕ):ℝ):=by push_cast;rfl
   _≤(N:ℝ):=by exact_mod_cast AN
   _≤Y:=í (by linarith)
  have h2:(K:ℝ)*À 2≤À Y:=by have:=Ï (by positivity) h1;rwa[ı]at this
  have h3:À 2≤À Y:=Ï (by norm_num) hY;push_cast;linarith
 calc∑p∈(Á 1 N).filter Ê,À (p:ℝ)/(p:ℝ)≤∑_k∈ë (K+1),(2*À 2):=bT.trans (Ð fun k _=>z5 k)
 _=((K+1:ℕ):ℝ)*(2*À 2):=by simp
 _=2*(((K+1:ℕ):ℝ)*À 2):=by ring
 _≤2*(2*À Y):=Ç As (by norm_num)
 _≤8*À Y:=by linarith[Ö (by linarith:(1:ℝ)≤Y)]
lemma d5(n:ℕ)(hn:1≤n):À (n:ℝ)=∑p∈n.primeFactors,(n.factorization p:ℝ)*À (p:ℝ):=by
 have fR:=aT (show n≠0 by omega);have ζ:(n:ℝ)=∏p∈n.primeFactors,(p:ℝ)^(n.factorization p):=by
  conv_lhs=>rw[←fR]
  rw[ey,aF];refine ai rfl fun p _=>?_;rw[Ĺ]
 rw[ζ,bZ (fun p hp=>by have:=(è.mp hp).1.pos;positivity)];refine Ì rfl fun p _=>ı (p:ℝ) (n.factorization p)
lemma fr(N p:ℕ)(hp:p.Prime):(∑n∈Á 1 N,(n.factorization p:ℝ))≤2*(N:ℝ)/(p:ℝ):=by
 have iA:2≤p:=hp.two_le;have wH:∀n∈Á 1 N,n.factorization p=((Á 1 N).filter (fun k=>p^k∣n)).card:=by
  intro n hn;have b6:n≠0:=by simp only[Ä]at hn;omega
  have Gv:n.factorization p≤N:=by have h1:p^n.factorization p≤n:=Ī (Ρ b6) (ł n p);have h2:n.factorization p<p^n.factorization p:=my hp.one_lt;simp only[Ä]at hn;omega
  have yI:(Á 1 N).filter (fun k=>p^k∣n)=Á 1 (n.factorization p):=by
   ext k;simp only[Ã,Ä];constructor;·rintro⟨⟨iY,_⟩,c0⟩;exact⟨iY,(hp.pow_dvd_iff_le_factorization b6).mp c0⟩
   ·rintro⟨iY,wu⟩;exact⟨⟨iY,wu.trans Gv⟩,(hp.pow_dvd_iff_le_factorization b6).mpr wu⟩
  rw[yI,Ω];omega
 have fP:(∑n∈Á 1 N,(n.factorization p:ℝ))=∑k∈Á 1 N,(((Á 1 N).filter (fun n=>p^k∣n)).card:ℝ):=by
  have nr:∑n∈Á 1 N,n.factorization p=∑k∈Á 1 N,((Á 1 N).filter (fun n=>p^k∣n)).card:=by
   calc∑n∈Á 1 N,n.factorization p=∑n∈Á 1 N,((Á 1 N).filter (fun k=>p^k∣n)).card:=Ì rfl wH
   _=∑n∈Á 1 N,∑k∈Á 1 N,(if p^k∣n then 1 else 0):=by refine Ì rfl fun n _=>?_;rw[rn]
   _=∑k∈Á 1 N,∑n∈Á 1 N,(if p^k∣n then 1 else 0):=Ι
   _=∑k∈Á 1 N,((Á 1 N).filter (fun n=>p^k∣n)).card:=by refine Ì rfl fun k _=>?_;rw[rn]
  exact_mod_cast nr
 rw[fP];have fW:∀k∈Á 1 N,(((Á 1 N).filter (fun n=>p^k∣n)).card:ℝ)≤(N:ℝ)/((p:ℝ)^k):=by
  intro k _;have il:0<p^k:=Ŋ hp.pos k;have nr:((Á 1 N).filter (fun n=>p^k∣n)).card≤N/p^k:=by
   have ul:∀n∈(Á 1 N).filter (fun n=>p^k∣n),n/p^k∈Á 1 (N/p^k):=by
    intro n hn;simp only[Ã,Ä]at hn⊢;rcases hn.2 with⟨m,rfl⟩;have gD:1≤ m:=by by_contra vm;push Not at vm;interval_cases m;simp at hn
    rw[Ϛ m il];exact⟨gD,(aW il).mpr (by rw[Ş];exact hn.1.2)⟩
   have bJ:=en (fun n=>n/p^k) ul (by intro a ha b hb je;simp only[Ϸ,Ã]at ha hb;rcases ha.2 with⟨ma,rfl⟩;rcases hb.2 with⟨mb,rfl⟩;dsimp only at je;rw[Ϛ ma il,Ϛ mb il]at je;exact Eg (p^k*·) je);have r9:(Á 1 (N/p^k)).card=N/p^k:=by simp only[Ω,Đ]
   rwa[r9]at bJ
  calc(((Á 1 N).filter (fun n=>p^k∣n)).card:ℝ)≤((N/p^k:ℕ):ℝ):=by exact_mod_cast nr
  _≤(N:ℝ)/((p^k:ℕ):ℝ):=Nat.cast_div_le
  _=(N:ℝ)/(p:ℝ)^k:=by push_cast;rfl
 have cm:∑k∈Á 1 N,(1/(p:ℝ))^k≤2/(p:ℝ):=by
  have l':(1:ℝ)/(p:ℝ)≤1/2:=by apply ã (by norm_num) (by exact_mod_cast iA)
  have px:∑k∈Á 1 N,(1/(p:ℝ))^k=(1/(p:ℝ))*∑j∈ë N,(1/(p:ℝ))^j:=by
   rw[Þ];refine dk (fun k _=>k-1) ?_ ?_ ?_ ?_;·intro k hk;simp only[Ä,Ħ]at hk⊢;omega
   ·intro a ha b hb je;simp only[Ä]at ha hb;omega
   ·intro j hj;simp only[Ħ]at hj;exact⟨j+1,Ä.mpr ⟨by omega,by omega⟩,by omega⟩
   ·intro k hk;simp only[Ä]at hk;rw[←kL,aS hk.1]
  rw[px,gZ (by
   have:(2:ℝ)≤(p:ℝ):=by exact_mod_cast iA
   exact H1 (by rw[ř (by positivity)];linarith))];have fi:1/2≤1-1/(p:ℝ):=by linarith
  have qT:1-(1/(p:ℝ))^N≤1:=by
   have:0≤(1/(p:ℝ))^N:=by positivity
   linarith
  have C5:((1/(p:ℝ))^N-1)/(1/(p:ℝ)-1)≤2:=by
   have ũ:((1/(p:ℝ))^N-1)/(1/(p:ℝ)-1)=(1-(1/(p:ℝ))^N)/(1-1/(p:ℝ)):=by rw[←kv];ring_nf
   rw[ũ];calc(1-(1/(p:ℝ))^N)/(1-1/(p:ℝ))≤1/(1/2):=lh Œ qT (by norm_num) fi
   _=2:=by norm_num
  calc(1/(p:ℝ))*(((1/(p:ℝ))^N-1)/(1/(p:ℝ)-1))≤(1/(p:ℝ))*2:=Ç C5 (by positivity)
  _=2/(p:ℝ):=by ring
 calc∑k∈Á 1 N,(((Á 1 N).filter (fun n=>p^k∣n)).card:ℝ)≤∑k∈Á 1 N,(N:ℝ)/(p:ℝ)^k:=Ð fW
 _=(N:ℝ)*∑k∈Á 1 N,(1/(p:ℝ))^k:=by rw[Þ];refine Ì rfl fun k _=>by rw[Ň,ϐ]
 _≤(N:ℝ)*(2/(p:ℝ)):=Ç cm (ß N)
 _=2*(N:ℝ)/(p:ℝ):=by ring
lemma gI(N:ℕ)(Y:ℝ)(hY:2≤Y):∑n∈Á 1 N,∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ)≤16*(N:ℝ)*À Y:=by
 let cb:=(Á 1 ⌊Y⌋₊).filter Ê;have fP:∑n∈Á 1 N,∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ)=∑p∈cb,À (p:ℝ)*∑n∈Á 1 N,(n.factorization p:ℝ):=by
  have kh:∀n∈Á 1 N,∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ)=∑p∈cb,(n.factorization p:ℝ)*À (p:ℝ):=by
   intro n hn;have b6:n≠0:=by simp only[Ä]at hn;omega
   refine di ?_ fun p hp bh=>?_;·intro p hp;have F8:=Ã.mp hp;have xB:=è.mp F8.1;exact Ã.mpr ⟨Ä.mpr ⟨xB.1.pos,į F8.2⟩,xB.1⟩
   ·have ho:=Ã.mp hp;have np:(p:ℝ)≤Y:=(ş (by linarith)).mp (Ä.mp ho.1).2;have dU:¬p∣n:=fun hd=>bh (Ã.mpr ⟨è.mpr ⟨ho.2,hd,b6⟩,np⟩);rw[Ď dU];simp
  rw[Ì rfl kh,Ι];refine Ì rfl fun p _=>?_;rw[Þ];refine Ì rfl fun n _=>Ş _ _
 rw[fP];calc∑p∈cb,À (p:ℝ)*∑n∈Á 1 N,(n.factorization p:ℝ)≤∑p∈cb,À (p:ℝ)*(2*(N:ℝ)/(p:ℝ)):=by refine Ð fun p hp=>?_;have hh:p.Prime:=(Ã.mp hp).2;exact Ç (fr N p hh) (Ö (by exact_mod_cast hh.one_lt.le))
 _=2*(N:ℝ)*∑p∈cb,À (p:ℝ)/(p:ℝ):=by rw[Þ];refine Ì rfl fun p _=>by ring
 _≤2*(N:ℝ)*(8*À Y):=Ç (fq Y hY) (by positivity)
 _=16*(N:ℝ)*À Y:=by ring
lemma h_(u:ℝ)(hu:1≤u)(a:ℕ→ℂ)(ha:∀n,‖a n‖≤1):‖(∑n∈Á 1 ⌊u⌋₊,a n)*(À u:ℂ)-∑n∈Á 1 ⌊u⌋₊,a n*(À (n:ℝ):ℂ)‖≤2*u:=by
 have h1:(∑n∈Á 1 ⌊u⌋₊,a n)*(À u:ℂ)-∑n∈Á 1 ⌊u⌋₊,a n*(À (n:ℝ):ℂ)=∑n∈Á 1 ⌊u⌋₊,a n*((À u-À (n:ℝ):ℝ):ℂ):=by rw[bl,←ć];refine Ì rfl fun n _=>by push_cast;ring
 rw[h1];have iT:‖∑n∈Á 1 ⌊u⌋₊,a n*((À u-À (n:ℝ):ℝ):ℂ)‖≤∑n∈Á 1 ⌊u⌋₊,(À u-À (n:ℝ)):=by
  calc‖∑n∈Á 1 ⌊u⌋₊,a n*((À u-À (n:ℝ):ℝ):ℂ)‖≤∑n∈Á 1 ⌊u⌋₊,‖a n*((À u-À (n:ℝ):ℝ):ℂ)‖:=ĩ _ _
  _≤∑n∈Á 1 ⌊u⌋₊,(À u-À (n:ℝ)):=by
   refine Ð fun n hn=>?_;simp only[Ä]at hn;have þ:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn.1
   have Ga:(n:ℝ)≤u:=(ş (by linarith)).mp hn.2;have gh:0≤À u-À (n:ℝ):=az.mpr (Ï þ Ga);rw[ä,Ø,Î gh];exact ct gh (ha n)
 set N:ℕ:=⌊u⌋₊;have Ak:1≤N:=į (by exact_mod_cast hu);have Ln:(N:ℝ)≤u:=í (by linarith);have Jw:u<(N:ℝ)+1:=ĸ u;have nd:∀M:ℕ,1≤M→(M:ℝ)*À (M:ℝ)-(M:ℝ)≤∑n∈Á 1 M,À (n:ℝ):=by
  intro M;induction M with
  |zero=>intro h0;omega
  |succ m ih=>
   intro _;by_cases hm:m=0;·subst hm;simp
   ·have gD:1≤ m:=by omega
    have a6:(0:ℝ)<(m:ℝ):=by exact_mod_cast gD
    have fh:((m+1:ℕ):ℝ)*À ((m+1:ℕ):ℝ)-((m+1:ℕ):ℝ)-((m:ℝ)*À (m:ℝ)-(m:ℝ))≤À ((m+1:ℕ):ℝ):=by
     have CH:À (((m+1:ℕ):ℝ)/(m:ℝ))≤1/(m:ℝ):=by
      have:=Ò (show 0<((m+1:ℕ):ℝ)/(m:ℝ)by positivity);have ũ:((m+1:ℕ):ℝ)/(m:ℝ)-1=1/(m:ℝ):=by push_cast;field_simp[a6.ne'];ring
      linarith
     have ů:=Ç CH a6.le;rw[ù (by positivity) a6.ne']at ů;have h1:(m:ℝ)*(1/(m:ℝ))=1:=by field_simp[a6.ne']
     push_cast at ů⊢;linarith
    have cA:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext x;simp only[Ä,â];omega
    rw[cA,å (by simp)];linarith[ih gD]
 have BR:(N:ℝ)*À (N:ℝ)-(N:ℝ)≤∑n∈Á 1 N,À (n:ℝ):=nd N Ak;have EG:(N:ℝ)*(À u-À (N:ℝ))≤1:=by
  have bx:(0:ℝ)<(N:ℝ):=by exact_mod_cast Ak
  have h1:À (u/(N:ℝ))≤u/(N:ℝ)-1:=Ò (by positivity);rw[ù (by linarith) bx.ne']at h1;have h2:=Ç h1 bx.le;have h3:(N:ℝ)*(u/(N:ℝ)-1)=u-(N:ℝ):=by field_simp[bx.ne']
  linarith
 have th:∑n∈Á 1 N,(À u-À (n:ℝ))=(N:ℝ)*À u-∑n∈Á 1 N,À (n:ℝ):=by rw[ć,ĥ,Ω];simp[show N+1-1=N by omega]
 rw[th]at iT;linarith
lemma main_R11:u9→u7→u8:=by
 intro h1 h2;obtain⟨Θ,jQ,jO,sn,KE⟩:=h1;obtain⟨iG,jP,jN,Bo,KD⟩:=h2;refine⟨4*(iG*Θ)+64,max (max jQ jP) 2,max (max jO jN) (Â 16),by positivity,?_⟩;intro X P₁ Č u hX gF iN as mR g7 iL Ē f ki C9 Db ň qD ĵ lQ dH;have Af:jO≤X:=((ϭ _ _).trans (ϭ _ _)).trans hX;have Ae:jN≤X:=((aQ _ _).trans (ϭ _ _)).trans hX;have uQ:Â 16≤X:=(aQ _ _).trans hX;have sg:jQ≤P₁:=((ϭ _ _).trans (ϭ _ _)).trans gF;have se:jP≤P₁:=((aQ _ _).trans (ϭ _ _)).trans gF;have p0:16≤À X:=by rw[←ì 16];exact Ï (Ô 16) uQ
 have Ŕ:0<À X:=by linarith
 have ϖ:0<X:=à (Ô 16) uQ;have ϯ:0<u:=by linarith
 have ys:1≤u:=by
  have:(16:ℝ)≤X:=by linarith[Õ (16:ℝ)]
  linarith
 have oB:(1/2:ℝ)*À X≤À u:=by
  have h1:À (X/2)≤À u:=Ï (by linarith) g7;rw[ù ϖ.ne' (by norm_num)]at h1;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have hV:À u≤2*À X:=by
  have h1:À u≤À (2*X):=Ï ϯ iL;rw[Χ (by norm_num) ϖ.ne']at h1;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have fT:0<À u:=by linarith
 let h:ℕ→ℂ:=fun n=>if n=0 then 0 else f n*(n:ℂ)^(-Å*(ň:ℂ));have ei:h 1=1:=by simp[h,ki]
 have ϰ:∀m n:ℕ,h (m*n)=h m*h n:=by
  intro m n;by_cases hm:m=0;·simp[h,hm]
  by_cases hn:n=0;·simp[h,hn]
  have t1:m*n≠0:=kw hm hn;simp only[h,ĭ hm,ĭ hn,ĭ t1,C9,ź];rw[←Ć m,←Ć n,ŧ (ß m) (ß n)];ring
 have ų:∀n:ℕ,‖h n‖≤1:=by
  intro n;by_cases hn:n=0;·simp[h,hn]
  simp only[h,ĭ hn,ä];have JS:‖(n:ℂ)^(-Å*(ň:ℂ))‖=1:=by rw[a0 (Ρ hn)];simp
  rw[JS,Ō];exact Db n
 have um:∀p:ℕ,p.Prime→h p=f p*È (-Å*(ň:ℂ)*À (p:ℝ)):=by intro p hp;simp only[h,ĭ hp.ne_zero];congr 1;rw[æ (xs.mpr hp.ne_zero),←Ć p,←ā (ß p)];congr 1;ring
 have lR:(∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(h p).re)/(p:ℝ))=ĵ:=by refine Ì rfl fun p hp=>?_;rw[um p (Ã.mp hp).2]
 have o5:∀τ:ℝ,|τ|≤X/4→ĵ≤∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(h p*È (-Å*τ*À (p:ℝ))).re)/(p:ℝ):=by
  intro τ Em;have BO:|ň+τ|≤X:=by
   calc|ň+τ|≤|ň|+|τ|:=gu ň τ
   _≤3*X/4+X/4:=ώ qD Em
   _=X:=by ring
  have pW:=dH (ň+τ) BO;refine pW.trans_eq (Ì rfl fun p hp=>?_);have fv:È (-Å*((ň+τ:ℝ):ℂ)*(À (p:ℝ):ℂ))=È (-Å*(ň:ℂ)*(À (p:ℝ):ℂ))*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ)):=by rw[←Ĳ];congr 1;rw[bF];ring
  rw[um p (Ã.mp hp).2];congr 3;rw[ķ (f p),←fv]
 have AC:=KE X P₁ Č Af sg iN as mR h ei ϰ ų;have tG:=KD X P₁ Č u Ae se iN as mR g7 iL h ei ϰ ų Θ sn AC (by rwa[lR]) (fun τ Em=>by rw[lR];exact o5 τ Em);rw[lR]at tG;set Y:ℝ:=Â (Æ (À X));have Ad:2≤Y:=by
  have gQ:4≤Æ (À X):=by rw[show(4:ℝ)=Æ 16 by norm_num];exact Š p0
  have:(4:ℝ)≤Â (Æ (À X)):=by linarith[Õ (Æ (À X))]
  linarith
 have du:À Y=Æ (À X):=ì _;have ny:∀n∈Á 1 ⌊u⌋₊,Ē.indicator f n*(n:ℂ)^(-Å*(ň:ℂ))=Ē.indicator h n:=by
  intro n hn;have b6:n≠0:=by simp only[Ä]at hn;omega
  by_cases hS:n∈Ē;·simp[Ĭ hS,h,b6]
  ·simp[ĝ hS]
 rw[Ì rfl ny];have Ε:∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*(À (n:ℝ):ℂ)=(∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ))+(∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)):=by rw[←Ā];refine Ì rfl fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;rw[d5 n aI];have mG:=(an n.primeFactors (fun p:ℕ=>(p:ℝ)≤Y) (fun p=>(n.factorization p:ℝ)*À (p:ℝ))).symm;simp only[i7]at mG;rw[mG,bF,kM]
 have ol:‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤16*u*À Y:=by
  calc‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤∑n∈Á 1 ⌊u⌋₊,‖Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖:=ĩ _ _
  _≤∑n∈Á 1 ⌊u⌋₊,∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):=by
   refine Ð fun n _=>?_;have gh:0≤∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):=ó fun p hp=>š (ß _) (Ö (by exact_mod_cast(è.mp (Ã.mp hp).1).1.one_lt.le));rw[ä,Ø,Î gh];have wy:‖Ē.indicator h n‖≤1:=by
    by_cases hS:n∈Ē;·rw[Ĭ hS];exact ų n
    ·rw[ĝ hS,aZ];exact Œ
   exact ct gh wy
  _≤16*(⌊u⌋₊:ℝ)*À Y:=gI ⌊u⌋₊ Y Ad
  _≤16*u*À Y:=by have GM:(⌊u⌋₊:ℝ)≤u:=í ϯ.le;have oF:0≤À Y:=Ö (by linarith);nlinarith
 have iO:=h_ u ys (Ē.indicator h) (fun n=>by
  by_cases hS:n∈Ē;·rw[Ĭ hS];exact ų n
  ·rw[ĝ hS,aZ];exact Œ);have oc:‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n‖*À u≤ iG*Θ*u*À u*(Â (-ĵ/2)+1/À X^(1/16:ℝ))+16*u*À Y+2*u:=by
  have kb:‖(∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n)*(À u:ℂ)‖=‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n‖*À u:=by rw[ä,Ø,Î fT.le]
  rw[←kb];have xx:‖(∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n)*(À u:ℂ)‖≤‖(∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n)*(À u:ℂ)-∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*(À (n:ℝ):ℂ)‖+‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*(À (n:ℝ):ℂ)‖:=by simpa[HY]using ϟ ((∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n)*(À u:ℂ)-∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*(À (n:ℝ):ℂ)) (∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*(À (n:ℝ):ℂ))
  have BM:‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*(À (n:ℝ):ℂ)‖≤16*u*À Y+iG*Θ*u*À u*(Â (-ĵ/2)+1/À X^(1/16:ℝ)):=by rw[Ε];exact(ϟ _ _).trans (ώ ol tG)
  linarith
 rw[←ă fT]at oc;have ER:(16*u*À Y+2*u)/À u≤64*u*(1/À X^(1/16:ℝ)):=by
  have ge:Æ (À X)≤À X/À X^(1/16:ℝ):=by
   rw[ŭ,ă (ü Ŕ _),←Į Ŕ];conv_rhs=>rw[←cW (À X)]
   exact ê (by linarith) (by norm_num)
  have yb:1≤Æ (À X):=by rw[show(1:ℝ)=Æ 1 by norm_num];exact Š (by linarith)
  have jv:16*u*À Y+2*u≤32*u*(À X/À X^(1/16:ℝ)):=by
   rw[du];have:16*u*Æ (À X)+2*u≤32*u*Æ (À X):=by nlinarith
   calc 16*u*Æ (À X)+2*u≤32*u*Æ (À X):=this
   _≤32*u*(À X/À X^(1/16:ℝ)):=Ç ge (by positivity)
  calc(16*u*À Y+2*u)/À u≤(32*u*(À X/À X^(1/16:ℝ)))/((1/2:ℝ)*À X):=lh (by positivity) jv (by positivity) oB
  _=64*u*(1/À X^(1/16:ℝ)):=by field_simp[Ŕ.ne',(ü Ŕ _).ne'];ring
 have rN:(iG*Θ*u*À u*(Â (-ĵ/2)+1/À X^(1/16:ℝ))+16*u*À Y+2*u)/À u=iG*Θ*u*(Â (-ĵ/2)+1/À X^(1/16:ℝ))+(16*u*À Y+2*u)/À u:=by field_simp[fT.ne'];ring
 rw[rN]at oc;have wL:0≤Â (-ĵ/2):=(Ô _).le;have v5:0≤1/À X^(1/16:ℝ):=by positivity
 have xa:0≤ iG*Θ*u:=by positivity
 calc‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n‖≤ iG*Θ*u*(Â (-ĵ/2)+1/À X^(1/16:ℝ))+64*u*(1/À X^(1/16:ℝ)):=by linarith
 _≤(4*(iG*Θ)+64)*u*(Â (-ĵ/2)+1/À X^(1/16:ℝ)):=by nlinarith[xa,ϯ,wL,v5]
end
section
open Finset Real MeasureTheory
open scoped Classical BigOperators
def AV:Prop:=∃C:ℝ,0<C∧∀u h:ℝ,2≤u→2≤h→(((Á 1 ⌊u+h⌋₊).filter (fun p=>Ê p∧u<(p:ℝ))).card:ℝ)≤C*h/À h
def u6:Prop:=∃C i5 ks:ℝ,0<C∧∀X P₁ Č u:ℝ,ks≤X→i5≤P₁→À Č^(480:ℕ)≤P₁→P₁≤Č→Č≤Â (Æ (À X))→X/2≤u→u≤2*X→let Y:ℝ:=Â (Æ (À X));let Ē:sS ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Y→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))};∀h:ℕ→ℂ,h 1=1→(∀m n:ℕ,h (m*n)=h m*h n)→(∀n:ℕ,‖h n‖≤1)→∀Θ:ℝ,1≤Θ→(∀σ τ:ℝ,1+1/(2*À X)≤σ→σ≤1+1/(10*Æ (À X))→|τ|≤X/4→let Ϩ:ℝ:=∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1-(h p*È (-Å*τ*À (p:ℝ))).re)/(p:ℝ);‖∑' a:ℕ,if 1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē then h a*(a:ℂ)^(-((σ:ℂ)+Å*(τ:ℂ)))else 0‖≤Θ*À Y*Â (-Ϩ/2))→let ĵ:ℝ:=∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(h p).re)/(p:ℝ);ĵ<(1/8:ℝ)*À (À X)→(∀τ:ℝ,|τ|≤X/4→ĵ≤∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(h p*È (-Å*τ*À (p:ℝ))).re)/(p:ℝ))→∫y in Ý (Â 2) u,‖∑n∈Á 1 ⌊y⌋₊,Ē.indicator h n‖/y^2≤C*Θ*À u*(Â (-ĵ/2)+1/À X^(1/16:ℝ))
lemma Ξ(N:ℕ):∑p∈(Á 1 N).filter Ê,À (p:ℝ)≤4*(N:ℝ):=by
 have dE:0<À 2:=Ĵ (by norm_num);have t':À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
 suffices∀n:ℕ,∑p∈(Á 1 n).filter Ê,À (p:ℝ)≤4*À 2*(n:ℝ)by have h:=this N;have hN:(0:ℝ)≤N:=ß N;nlinarith
 intro n;induction n using pj with
 |_ n ih=>
  by_cases hn:n≤1
  ·have i0:(Á 1 n).filter Ê=∅:=by ext p;simp only[Ã,Ä,ϡ,kN,not_and];intro _ hp;have:=hp.two_le;omega
   rw[i0,ž];positivity
  ·push_neg at hn;set m:=n/2 with zd;have Cy:m<n:=by omega
   have kG:∀p:ℕ,0≤À (p:ℝ):=fun p=>by
    by_cases xD:p=0;·subst xD;simp
    ·exact Ö (by exact_mod_cast(by omega:1≤p))
   by_cases xU:Even n
   ·have Gf:n=2*m:=by rcases xU with⟨k,rfl⟩;omega
    have ő:(Á 1 n).filter Ê⊆(Á 1 m).filter Ê∪(ĉ m (2*m)).filter Ê:=by
     intro p hp;simp only[Ã,Ä,Ğ,Ċ]at hp⊢;by_cases pL:p≤ m;·left;exact⟨⟨hp.1.1,pL⟩,hp.2⟩
     ·right;exact⟨⟨by omega,by omega⟩,hp.2⟩
    have h1:=Ë ő (fun p _ _=>kG p);have h2:∑p∈(Á 1 m).filter Ê∪(ĉ m (2*m)).filter Ê,À (p:ℝ)=(∑p∈(Á 1 m).filter Ê,À (p:ℝ))+(∑p∈(ĉ m (2*m)).filter Ê,À (p:ℝ)):=Ŏ (č.2 fun p h1 h2=>by simp only[Ã,Ä,Ċ]at h1 h2;omega);have EM:=ih m Cy;have CW:=aO m;have ζ:(n:ℝ)=2*(m:ℝ):=by exact_mod_cast Gf
    nlinarith
   ·have Cq:n=2*m+1:=by rw[Nat.not_even_iff_odd,sD]at xU;omega
    have ő:(Á 1 n).filter Ê⊆(Á 1 (m+1)).filter Ê∪(ĉ (m+1) (2*(m+1))).filter Ê:=by
     intro p hp;simp only[Ã,Ä,Ğ,Ċ]at hp⊢;by_cases pL:p≤ m+1;·left;exact⟨⟨hp.1.1,pL⟩,hp.2⟩
     ·right;exact⟨⟨by omega,by omega⟩,hp.2⟩
    have zf:m+1<n:=by omega
    have h1:=Ë ő (fun p _ _=>kG p);have h2:∑p∈(Á 1 (m+1)).filter Ê∪(ĉ (m+1) (2*(m+1))).filter Ê,À (p:ℝ)=(∑p∈(Á 1 (m+1)).filter Ê,À (p:ℝ))+(∑p∈(ĉ (m+1) (2*(m+1))).filter Ê,À (p:ℝ)):=Ŏ (č.2 fun p h1 h2=>by simp only[Ã,Ä,Ċ]at h1 h2;omega);have EM:=ih (m+1) zf;have CW:=aO (m+1);have ζ:(n:ℝ)=2*(m:ℝ)+1:=by exact_mod_cast Cq
    push_cast at EM CW;have gD:(1:ℝ)≤(m:ℝ):=by exact_mod_cast(by omega:1≤ m)
    nlinarith
lemma eu(N:ℕ)(hN:1≤N):∑n∈Á 1 N,(1:ℝ)/(n:ℝ)≤À (N:ℝ)+1:=by
 induction N with
 |zero=>omega
 |succ m ih=>
  by_cases hm:m=0;·subst hm;simp
  ·have gD:1≤ m:=by omega
   have cA:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext k;simp only[Ä,â];omega
   rw[cA,å (by simp only[Ä];omega)];have EM:=ih gD;have a6:(0:ℝ)<(m:ℝ):=by positivity
   have nt:(0:ℝ)<(m:ℝ)+1:=by positivity
   have d8:À ((m:ℝ)/((m:ℝ)+1))≤(m:ℝ)/((m:ℝ)+1)-1:=Ò (Ϫ a6 nt);rw[ù a6.ne' nt.ne']at d8;have cn:(m:ℝ)/((m:ℝ)+1)-1=-(1/((m:ℝ)+1)):=by field_simp[nt.ne'];ring
   push_cast;linarith
lemma fp(N:ℕ)(hN:1≤N):∑p∈(Á 1 N).filter Ê,À (p:ℝ)/(p:ℝ)≤4*(À (N:ℝ)+2):=by
 let a:ℕ→ℝ:=fun n=>if Ê n then À (n:ℝ)else 0;let A:ℕ→ℝ:=fun k=>∑n∈Á 1 k,a n;have lV:∀k:ℕ,A k=∑p∈(Á 1 k).filter Ê,À (p:ℝ):=by intro k;simp only[A,a,Ě]
 have o9:∀k:ℕ,A k≤4*(k:ℝ):=fun k=>by rw[lV];exact Ξ k
 have c9:∑p∈(Á 1 N).filter Ê,À (p:ℝ)/(p:ℝ)=∑n∈Á 1 N,a n/(n:ℝ):=by rw[Ě];refine Ì rfl fun n _=>?_;simp only[a];split_ifs<;>simp
 rw[c9];have iO:∀M:ℕ,1≤M→∑n∈Á 1 M,a n/(n:ℝ)=A M/(M:ℝ)+∑n∈Á 1 (M-1),A n*(1/(n:ℝ)-1/((n:ℝ)+1)):=by
  intro M hM;induction M with
  |zero=>omega
  |succ m ih=>
   by_cases hm:m=0;·subst hm;simp[A]
   ·have gD:1≤ m:=by omega
    have x9:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext k;simp only[Ä,â];omega
    have DW:Á 1 m=insert m (Á 1 (m-1)):=by ext k;simp only[Ä,â];omega
    rw[x9,å (by simp only[Ä];omega),ih gD];have I8:A (m+1)=A m+a (m+1):=by simp only[A];rw[x9,å (by simp only[Ä];omega)];ring
    have ő:m+1-1=m:=by omega
    rw[ő,DW,å (by simp only[Ä];omega),I8];push_cast;ring
 rw[iO N hN];have h1:A N/(N:ℝ)≤4:=by rw[Ė (by positivity:(0:ℝ)<N)];exact o9 N
 have h2:∑n∈Á 1 (N-1),A n*(1/(n:ℝ)-1/((n:ℝ)+1))≤4*∑n∈Á 1 N,(1:ℝ)/(n:ℝ):=by
  calc
  ∑n∈Á 1 (N-1),A n*(1/(n:ℝ)-1/((n:ℝ)+1))≤∑n∈Á 1 (N-1),(4*(n:ℝ))*(1/((n:ℝ)*((n:ℝ)+1))):=by
   refine Ð fun n hn=>?_;have aI:(0:ℝ)<(n:ℝ):=by have:=(Ä.mp hn).1;positivity
   have cn:1/(n:ℝ)-1/((n:ℝ)+1)=1/((n:ℝ)*((n:ℝ)+1)):=by field_simp[aI.ne',(by positivity:(n:ℝ)+1≠0)];ring
   rw[cn];exact Ñ (o9 n) (by positivity)
  _≤∑n∈Á 1 (N-1),4*(1/(n:ℝ)):=by
   refine Ð fun n hn=>?_;have aI:(0:ℝ)<(n:ℝ):=by have:=(Ä.mp hn).1;positivity
   have ů:(4*(n:ℝ))*(1/((n:ℝ)*((n:ℝ)+1)))=4/((n:ℝ)+1):=by field_simp[aI.ne',(by positivity:(n:ℝ)+1≠0)]
   rw[ů];have:4/((n:ℝ)+1)≤4/(n:ℝ):=by gcongr;linarith
   rwa[ϐ]
  _≤∑n∈Á 1 N,4*(1/(n:ℝ)):=by refine Ë ?_ (fun _ _ _=>by positivity);intro n hn;simp only[Ä]at hn⊢;omega
  _=4*∑n∈Á 1 N,(1:ℝ)/(n:ℝ):=by rw[←Þ]
 have oR:=eu N hN;linarith
lemma gJ(N:ℕ):∑n∈Á 2 N,À (n:ℝ)/((n:ℝ)^2)≤4:=by
 have cl:∀n:ℕ,2≤n→À (n:ℝ)/((n:ℝ)^2)≤4*(1/Æ ((n-1:ℕ):ℝ)-1/Æ (n:ℝ)):=by
  intro n hn;have þ:(0:ℝ)<(n:ℝ):=by positivity
  have aX:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
  have gd:0<Æ (n:ℝ):=be.2 þ;have rE:0<Æ ((n-1:ℕ):ℝ):=be.2 aX;have bv:À (n:ℝ)≤2*Æ (n:ℝ):=by
   have h1:À (Æ (n:ℝ))≤Æ (n:ℝ)-1:=Ò gd;have h2:À (n:ℝ)=2*À (Æ (n:ℝ)):=by
    conv_lhs=>rw[←ϣ þ.le]
    rw[ı];ring
   linarith
  have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[Ź (by omega:1≤n),Ţ]
  have Dp:1/(2*(n:ℝ)*Æ (n:ℝ))≤1/Æ ((n-1:ℕ):ℝ)-1/Æ (n:ℝ):=by
   have jv:Æ (n:ℝ)-Æ ((n-1:ℕ):ℝ)=1/(Æ (n:ℝ)+Æ ((n-1:ℕ):ℝ)):=by
    rw[eq_div_iff (by positivity)];have tA:Æ (n:ℝ)^2=(n:ℝ):=ϣ þ.le;have tz:Æ ((n-1:ℕ):ℝ)^2=(n:ℝ)-1:=by rw[ϣ aX.le,ζ]
    nlinarith
   have lJ:1/Æ ((n-1:ℕ):ℝ)-1/Æ (n:ℝ)=(Æ (n:ℝ)-Æ ((n-1:ℕ):ℝ))/(Æ ((n-1:ℕ):ℝ)*Æ (n:ℝ)):=by field_simp[gd.ne',rE.ne']
   rw[lJ,jv,div_div];refine ã (by positivity) ?_;have ge:Æ ((n-1:ℕ):ℝ)≤Æ (n:ℝ):=Š (by exact_mod_cast(by omega:n-1≤n));have tw:Æ (n:ℝ)*Æ (n:ℝ)=(n:ℝ):=Μ þ.le;have h1:Æ (n:ℝ)+Æ ((n-1:ℕ):ℝ)≤2*Æ (n:ℝ):=by linarith
   have h2:Æ ((n-1:ℕ):ℝ)*Æ (n:ℝ)≤(n:ℝ):=by
    calc Æ ((n-1:ℕ):ℝ)*Æ (n:ℝ)≤Æ (n:ℝ)*Æ (n:ℝ):=by gcongr
    _=(n:ℝ):=tw
   calc(Æ (n:ℝ)+Æ ((n-1:ℕ):ℝ))*(Æ ((n-1:ℕ):ℝ)*Æ (n:ℝ))≤(2*Æ (n:ℝ))*(n:ℝ):=Ĝ h1 h2 (by positivity) (by positivity)
   _=2*(n:ℝ)*Æ (n:ℝ):=by ring
  calc À (n:ℝ)/((n:ℝ)^2)≤(2*Æ (n:ℝ))/((n:ℝ)^2):=by gcongr
  _=4*(1/(2*(n:ℝ)*Æ (n:ℝ))):=by have tw:Æ (n:ℝ)*Æ (n:ℝ)=(n:ℝ):=Μ þ.le;field_simp[þ.ne',gd.ne'];nlinarith
  _≤4*(1/Æ ((n-1:ℕ):ℝ)-1/Æ (n:ℝ)):=by gcongr
 calc∑n∈Á 2 N,À (n:ℝ)/((n:ℝ)^2)≤∑n∈Á 2 N,4*(1/Æ ((n-1:ℕ):ℝ)-1/Æ (n:ℝ)):=Ð fun n hn=>cl n (Ä.mp hn).1
 _=4*∑n∈Á 2 N,(1/Æ ((n-1:ℕ):ℝ)-1/Æ (n:ℝ)):=by rw[←Þ]
 _≤4*1:=by
  gcongr;clear cl;induction N with
  |zero=>simp
  |succ m ih=>
   by_cases hm:m<1
   ·have:m=0:=by omega
    subst this;simp
   ·by_cases gD:m=1;·subst gD;norm_num
    ·have ze:2≤ m:=by omega
     have cA:Á 2 (m+1)=insert (m+1) (Á 2 m):=by ext k;simp only[Ä,â];omega
     have jo:∀M:ℕ,1≤M→∑n∈Á 2 M,(1/Æ ((n-1:ℕ):ℝ)-1/Æ (n:ℝ))=1-1/Æ (M:ℝ):=by
      intro M hM;induction M with
      |zero=>omega
      |succ k BD=>
       by_cases hk:k=0;·subst hk;simp
       ·have iY:1≤k:=by omega
        have hI:Á 2 (k+1)=insert (k+1) (Á 2 k):=by ext j;simp only[Ä,â];omega
        rw[hI,å (by simp only[Ä];omega),BD iY];simp only[Đ];ring
     rw[jo (m+1) (by omega)];have:0≤1/Æ ((m+1:ℕ):ℝ):=by positivity
     linarith
 _=4:=by ring
lemma ch(g:ℕ→ℂ)(ar:∀n,‖g n‖≤1)(v:ℝ)(hv:0≤v):‖∑n∈Á 1 ⌊v⌋₊,g n‖≤v:=by
 calc‖∑n∈Á 1 ⌊v⌋₊,g n‖≤∑n∈Á 1 ⌊v⌋₊,‖g n‖:=ĩ _ _
 _≤∑_n∈Á 1 ⌊v⌋₊,(1:ℝ):=Ð fun n _=>ar n
 _=(⌊v⌋₊:ℝ):=by simp
 _≤v:=í hv
lemma g6(g:ℕ→ℂ)(ar:∀n,‖g n‖≤1){w v:ℝ}(hw:0≤w)(Fy:w≤v):‖∑n∈Á 1 ⌊w⌋₊,g n‖-‖∑n∈Á 1 ⌊v⌋₊,g n‖≤v-w+1:=by
 have ő:Á 1 ⌊w⌋₊⊆Á 1 ⌊v⌋₊:=eC (af Fy);have cn:(∑n∈Á 1 ⌊v⌋₊,g n)-(∑n∈Á 1 ⌊w⌋₊,g n)=∑n∈Á 1 ⌊v⌋₊\Á 1 ⌊w⌋₊,g n:=by rw[←kS ő];ring
 have h1:‖∑n∈Á 1 ⌊w⌋₊,g n‖-‖∑n∈Á 1 ⌊v⌋₊,g n‖≤‖(∑n∈Á 1 ⌊v⌋₊,g n)-(∑n∈Á 1 ⌊w⌋₊,g n)‖:=by rw[KW];exact eQ _ _
 have bJ:(Á 1 ⌊v⌋₊\Á 1 ⌊w⌋₊).card=⌊v⌋₊-⌊w⌋₊:=by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr ő,Ω,Ω];omega
 have h2:‖∑n∈Á 1 ⌊v⌋₊\Á 1 ⌊w⌋₊,g n‖≤((⌊v⌋₊-⌊w⌋₊:ℕ):ℝ):=by
  calc‖∑n∈Á 1 ⌊v⌋₊\Á 1 ⌊w⌋₊,g n‖≤∑n∈Á 1 ⌊v⌋₊\Á 1 ⌊w⌋₊,‖g n‖:=ĩ _ _
  _≤∑_n∈Á 1 ⌊v⌋₊\Á 1 ⌊w⌋₊,(1:ℝ):=Ð fun n _=>ar n
  _=((⌊v⌋₊-⌊w⌋₊:ℕ):ℝ):=by rw[ĥ,bJ,ś,Ō]
 have h3:((⌊v⌋₊-⌊w⌋₊:ℕ):ℝ)≤v-w+1:=by rw[Ź (af Fy)];have:=í (hw.trans Fy);have:=ĸ w;linarith
 rw[cn]at h1;linarith
lemma cz(g:ℕ→ℂ):a9 (fun v:ℝ=>‖(∑n∈Á 1 ⌊v⌋₊,g n)‖):=by have hf:(fun v:ℝ=>‖(∑n∈Á 1 ⌊v⌋₊,g n)‖)=(fun k:ℕ=>‖∑n∈Á 1 k,g n‖)∘Nat.floor:=rfl;rw[hf];exact(Τ _).comp ϛ
lemma b5(g:ℕ→ℂ)(ar:∀n,‖g n‖≤1)(a b:ℝ)(ha:0≤a):đ (fun v:ℝ=>‖(∑n∈Á 1 ⌊v⌋₊,g n)‖) (Ý a b):=by refine Ŷ (Ķ) (cz g).aestronglyMeasurable (max 0 b) ?_;filter_upwards[Β á]with v hv;rw[Î (Û _)];exact(ch g ar v (ha.trans hv.1)).trans (hv.2.trans (aQ 0 b))
lemma Ż(g:ℕ→ℂ)(ar:∀n,‖g n‖≤1)(a b:ℝ)(ha:0<a):đ (fun v:ℝ=>‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2) (Ý a b):=by
 have hm:a9 (fun v:ℝ=>‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2):=(cz g).div (ϗ.pow_const 2);refine Ŷ (Ķ) hm.aestronglyMeasurable (1/a) ?_;filter_upwards[Β á]with v hv;have cE:0<v:=à ha hv.1;rw[Î (by positivity)];calc‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2≤v/v^2:=by gcongr;exact ch g ar v cE.le
 _=1/v:=by field_simp[cE.ne']
 _≤1/a:=ã ha hv.1
set_option maxHeartbeats 800000 in lemma fK{aa:ℝ}(x_:0<aa)(Hz:∀u h:ℝ,2≤u→2≤h→(((Á 1 ⌊u+h⌋₊).filter (fun p=>Ê p∧u<(p:ℝ))).card:ℝ)≤aa*h/À h)(g:ℕ→ℂ)(ar:∀n,‖g n‖≤1){y δ:ℝ}(hy:Â 4≤y)(aC:0<δ)(sZ:δ≤1/2)(F7:(2/δ)^2≤y/Â 2):∑p∈(Á 1 ⌊y⌋₊).filter (fun p=>Ê p∧(2/δ)^2<(p:ℝ)),À (p:ℝ)*‖(∑n∈Á 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤(24*aa)*y*(∫v in Ý (Â 2) y,‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2)+(24*aa+8)*δ*y*À y+36*y:=by
 set fN:=(2/δ)^2 with qS;have Cj:16≤fN:=by
  have:4≤2/δ:=by rw[ă aC];linarith
  nlinarith
 have ġ:0<y:=à (Ô 4) hy;have Cz:4≤À y:=by have:=Ï (Ô 4) hy;rwa[ì]at this
 have ď:0<Â 2:=Ô 2;have zP:Â 2≤8:=by
  have h1:Â 1≤2.72:=aM.le.trans (by norm_num);have h2:Â 2=Â 1*Â 1:=by rw[←ñ];norm_num
  nlinarith[Ô 1]
 set S_mid:=(Á 1 ⌊y⌋₊).filter (fun p=>Ê p∧fN<(p:ℝ)∧(p:ℝ)≤y/Â 2);set S_hi:=(Á 1 ⌊y⌋₊).filter (fun p=>Ê p∧fN<(p:ℝ)∧y/Â 2<(p:ℝ));have tB:∑p∈(Á 1 ⌊y⌋₊).filter (fun p=>Ê p∧fN<(p:ℝ)),À (p:ℝ)*‖(∑n∈Á 1 ⌊(y/(p:ℝ))⌋₊,g n)‖=(∑p∈S_mid,À (p:ℝ)*‖(∑n∈Á 1 ⌊(y/(p:ℝ))⌋₊,g n)‖)+(∑p∈S_hi,À (p:ℝ)*‖(∑n∈Á 1 ⌊(y/(p:ℝ))⌋₊,g n)‖):=by
  rw[←Ŏ]
  ·congr 1;ext p;simp only[S_mid,S_hi,Ğ,Ã];constructor
   ·intro⟨h1,h2,h3⟩;by_cases h4:(p:ℝ)≤y/Â 2;·exact Or.inl ⟨h1,h2,h3,h4⟩
    ·exact Or.inr ⟨h1,h2,h3,ec h4⟩
   ·rintro(⟨h1,h2,h3,_⟩|⟨h1,h2,h3,_⟩)<;>exact⟨h1,h2,h3⟩
  ·refine Υ.2 fun p _ h1 h2=>by linarith
 rw[tB];have GF:∑p∈S_hi,À (p:ℝ)*‖(∑n∈Á 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤32*y:=by
  calc
  ∑p∈S_hi,À (p:ℝ)*‖(∑n∈Á 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤∑p∈S_hi,À (p:ℝ)*8:=by
   refine Ð fun p hp=>?_;simp only[S_hi,Ã]at hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.2.1.pos
   have aD:0≤À (p:ℝ):=Ö (by exact_mod_cast hp.2.1.one_le);refine Ç ?_ aD;have wQ:y/(p:ℝ)≤Â 2:=by
    rw[Ė ý];have:y<(p:ℝ)*Â 2:=by have:=(bC ď).1 hp.2.2.2;linarith
    linarith
   exact(ch g ar (y/(p:ℝ)) (by positivity)).trans (wQ.trans zP)
  _=8*∑p∈S_hi,À (p:ℝ):=by rw[Þ];refine Ì rfl fun _ _=>by ring
  _≤8*∑p∈(Á 1 ⌊y⌋₊).filter Ê,À (p:ℝ):=by gcongr;intro p hp;simp only[S_hi,Ã]at hp⊢;exact⟨hp.1,hp.2.1⟩
  _≤8*(4*(⌊y⌋₊:ℝ)):=by gcongr;exact Ξ ⌊y⌋₊
  _≤32*y:=by linarith[í ġ.le]
 have wi:∀p∈S_mid,À (p:ℝ)*‖(∑n∈Á 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤(∫v in Ý (Â 2) ((1+δ)*y),ģ (Ý (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ)))) (fun v=>(À (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖) v)+δ*y*(À (p:ℝ)/(p:ℝ))+À (p:ℝ):=by
  intro p hp;simp only[S_mid,Ã]at hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.2.1.pos
  have aD:0≤À (p:ℝ):=Ö (by exact_mod_cast hp.2.1.one_le);set w:=y/(p:ℝ)with pv;have xv:Â 2≤w:=by rw[pv,ă ý];have:=(ă ď).1 hp.2.2.2;linarith
  have pu:0<w:=à ď xv;have ts:Ý w ((1+δ)*w)⊆Ý (Â 2) ((1+δ)*y):=by
   intro v hv;refine⟨xv.trans hv.1,hv.2.trans ?_⟩;have Eu:w≤y:=by
    rw[pv,Ė ý];have:(1:ℝ)≤(p:ℝ):=by exact_mod_cast hp.2.1.one_le
    nlinarith
   gcongr
  have wx:(δ*w)*‖(∑n∈Á 1 ⌊w⌋₊,g n)‖≤(∫v in Ý w ((1+δ)*w),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖)+(δ*w)*(δ*w+1):=by
   have lL:∫_v in Ý w ((1+δ)*w),(‖(∑n∈Á 1 ⌊w⌋₊,g n)‖-(δ*w+1))=(δ*w)*(‖(∑n∈Á 1 ⌊w⌋₊,g n)‖-(δ*w+1)):=by rw[eh,œ,mW (by nlinarith)];ring
   have qU:∫_v in Ý w ((1+δ)*w),(‖(∑n∈Á 1 ⌊w⌋₊,g n)‖-(δ*w+1))≤∫v in Ý w ((1+δ)*w),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖:=by refine Ą (Ŧ (by simp)) (b5 g ar w ((1+δ)*w) pu.le) á ?_;intro v hv;have:=g6 g ar pu.le hv.1;linarith[hv.2]
   rw[lL]at qU;linarith
  have GZ:‖(∑n∈Á 1 ⌊w⌋₊,g n)‖≤(1/(δ*w))*(∫v in Ý w ((1+δ)*w),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖)+δ*w+1:=by have IL:0<δ*w:=gW aC pu;have h1:=(le_div_iff₀' IL).2 wx;rw[Bw,mul_div_cancel_left₀ _ IL.ne']at h1;linarith[show(∫v in Ý w ((1+δ)*w),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖)/(δ*w)=(1/(δ*w))*(∫v in Ý w ((1+δ)*w),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖)by ring]
  have ny:(À (p:ℝ)/(δ*w))*(∫v in Ý w ((1+δ)*w),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖)=∫v in Ý (Â 2) ((1+δ)*y),ģ (Ý w ((1+δ)*w)) (fun v=>(À (p:ℝ)/(δ*w))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖) v:=by rw[ba á,bR.2 ts,é]
  have ů:=Ç GZ aD;have B0:À (p:ℝ)*((1/(δ*w))*(∫v in Ý w ((1+δ)*w),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖))=(À (p:ℝ)/(δ*w))*(∫v in Ý w ((1+δ)*w),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖):=by ring
  have qJ:À (p:ℝ)*(δ*w)=δ*y*(À (p:ℝ)/(p:ℝ)):=by rw[pv];ring
  linarith[ny,B0,qJ]
 have oz:=Ð wi;rw[Ā,Ā]at oz;have oO:∀p∈S_mid,đ (fun v=>ģ (Ý (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ)))) (fun v=>(À (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖) v) (Ý (Â 2) ((1+δ)*y)):=by
  intro p hp;rw[qt á];have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast(Ã.mp hp).2.1.pos
  exact Ff ((b5 g ar (Â 2) ((1+δ)*y) ď.le).const_mul _) Set.inter_subset_right
 rw[←fH S_mid oO]at oz;have xc:∀v∈Ý (Â 2) ((1+δ)*y),(∑p∈S_mid,ģ (Ý (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ)))) (fun v=>(À (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖) v)≤(24*aa)*y*(‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2):=by
  intro v hv;have cE:0<v:=à ď hv.1;set Av:Ŭ ℕ:=S_mid.filter (fun p:ℕ=>v∈Ý (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ))));have c9:(∑p∈S_mid,ģ (Ý (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ)))) (fun v=>(À (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖) v)=∑p∈Av,(À (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖:=by
   conv_rhs=>rw[Ě]
   refine Ì rfl fun p _=>?_;simp only[ģ]
  rw[c9];by_cases mU:Av=∅;·rw[mU,ž];positivity
  ·set Mv:=max fN (y/v)with E0;have Am:fN≤Mv:=ϭ _ _;set eE:=(1-δ/2)*Mv with Ev;set ay:=2*δ*Mv with wA;have vI:2≤eE:=by nlinarith
   have wz:2≤ay:=by
    have h1:2*δ*fN=8/δ:=by rw[qS];field_simp[aC.ne'];ring
    have h2:8/δ≥16:=by rw[ge_iff_le,ă aC];linarith
    nlinarith[Ç Am (by linarith:0≤2*δ)]
   have rd:Av⊆(Á 1 ⌊eE+ay⌋₊).filter (fun p=>Ê p∧eE<(p:ℝ)):=by
    intro p hp;simp only[Av,S_mid,Ã,Ä,Ο]at hp⊢;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.1.2.1.pos
    have tW:y/v≤(p:ℝ):=by rw[Ė cE];have:=(Ė ý).1 hp.2.1;linarith
    have ou:(p:ℝ)≤(1+δ)*(y/v):=by
     have h1:v*(p:ℝ)≤(1+δ)*y:=by
      have h2:v≤(1+δ)*y/(p:ℝ):=by rw[dn];exact hp.2.2
      exact(ă ý).1 h2
     rw[←dn,ă cE];linarith
    have Ce:Mv≤(p:ℝ):=max_le hp.1.2.2.1.le tW;have s7:eE<(p:ℝ):=by
     have:0<δ/2*Mv:=by positivity
     nlinarith
    have rJ:(p:ℝ)≤eE+ay:=by
     have c9:eE+ay=(1+3*δ/2)*Mv:=by simp only[eE,ay];ring
     rw[c9];have BG:y/v≤Mv:=aQ _ _;nlinarith
    exact⟨⟨hp.1.1.1,į rJ⟩,hp.1.2.1,s7⟩
   rcases Finset.nonempty_iff_ne_empty.2 mU with⟨qz,nn⟩;have si:Mv≤(1+δ)*(y/v):=by
    simp only[Av,S_mid,Ã,Ο]at nn;have ý:(0:ℝ)<(qz:ℝ):=by exact_mod_cast nn.1.2.1.pos
    have ou:(qz:ℝ)≤(1+δ)*(y/v):=by
     have h1:v*(qz:ℝ)≤(1+δ)*y:=by
      have h2:v≤(1+δ)*y/(qz:ℝ):=by rw[dn];exact nn.2.2
      exact(ă ý).1 h2
     rw[←dn,ă cE];linarith
    exact max_le (nn.1.2.2.1.le.trans ou) (by nlinarith[Ϫ ġ cE])
   have pZ:À (eE+ay)≤2*À ay:=by
    have zz:eE+ay≤ay^2:=by
     have h1:ay^2=4*δ^2*Mv^2:=by simp only[ay];ring
     have h2:4*δ^2*fN=16:=by rw[qS];field_simp[aC.ne'];ring
     have h3:16*Mv≤4*δ^2*Mv^2:=by
      calc 16*Mv=(4*δ^2*fN)*Mv:=by rw[h2]
      _≤(4*δ^2*Mv)*Mv:=by gcongr
      _=4*δ^2*Mv^2:=by ring
     have h4:eE+ay≤2*Mv:=by
      have:eE+ay=(1+3*δ/2)*Mv:=by simp only[eE,ay];ring
      nlinarith
     nlinarith
    have hl:0<eE+ay:=by linarith
    have bv:=Ï hl zz;rwa[ı]at bv
   have pY:0<À ay:=Ĵ (by linarith);have fW:(Av.card:ℝ)≤aa*ay/À ay:=by
    have h1:(Av.card:ℝ)≤(((Á 1 ⌊eE+ay⌋₊).filter (fun p=>Ê p∧eE<(p:ℝ))).card:ℝ):=by exact_mod_cast Ť rd
    exact h1.trans (Hz eE ay vI wz)
   calc
   ∑p∈Av,(À (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖≤∑_p∈Av,(À (eE+ay)*((1+δ)/(δ*v)))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖:=by
    refine Ð fun p hp=>?_;have pQ:=rd hp;simp only[Ã,Ä]at pQ;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast pQ.2.1.pos
    have oC:À (p:ℝ)≤À (eE+ay):=Ï ý ((í (by linarith)).trans' (by exact_mod_cast pQ.1.2));have ho:=(Ã.mp hp).2;have jB:1/(δ*(y/(p:ℝ)))≤(1+δ)/(δ*v):=by rw[Ŗ (gW aC (Ϫ ġ ý)) (gW aC cE)];have:v≤(1+δ)*(y/(p:ℝ)):=ho.2;nlinarith
    have aD:0≤À (eE+ay):=Ö (by linarith);have h1:À (p:ℝ)/(δ*(y/(p:ℝ)))≤À (eE+ay)*((1+δ)/(δ*v)):=by
     calc À (p:ℝ)/(δ*(y/(p:ℝ)))=À (p:ℝ)*(1/(δ*(y/(p:ℝ)))):=by ring
     _≤À (eE+ay)*((1+δ)/(δ*v)):=Ĝ oC jB (by positivity) aD
    exact Ñ h1 (Û _)
   _=(Av.card:ℝ)*(À (eE+ay)*((1+δ)/(δ*v)))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖:=by rw[ĥ,ś];ring
   _≤(aa*ay/À ay)*((2*À ay)*((1+δ)/(δ*v)))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖:=by have aD:0≤À (eE+ay):=Ö (by linarith);gcongr
   _=(2*aa*(1+δ)*(ay/(δ*v)))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖:=by field_simp[pY.ne',aC.ne',cE.ne']
   _≤(24*aa)*y*(‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2):=by
    have EN:ay/(δ*v)≤2*(1+δ)*y/v^2:=by
     rw[wA,Ŗ (gW aC cE) (ia cE)];have DO:Mv*v≤(1+δ)*y:=(ă cE).1 (by rwa[←dn]at si);calc 2*δ*Mv*v^2=(2*δ*v)*(Mv*v):=by ring
     _≤(2*δ*v)*((1+δ)*y):=Ç DO (by positivity)
     _=2*(1+δ)*y*(δ*v):=by ring
    have qe:2*aa*(1+δ)*(ay/(δ*v))≤(24*aa)*y/v^2:=by
     calc 2*aa*(1+δ)*(ay/(δ*v))≤2*aa*(1+δ)*(2*(1+δ)*y/v^2):=by gcongr
     _=4*(1+δ)^2*aa*y/v^2:=by ring
     _≤(24*aa)*y/v^2:=by
      gcongr;have:(1+δ)^2≤9/4:=by nlinarith
      nlinarith
    calc(2*aa*(1+δ)*(ay/(δ*v)))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖≤((24*aa)*y/v^2)*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖:=Ñ qe (Û _)
    _=(24*aa)*y*(‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2):=by ring
 have p5:(∫v in Ý (Â 2) ((1+δ)*y),∑p∈S_mid,ģ (Ý (y/(p:ℝ)) ((1+δ)*(y/(p:ℝ)))) (fun v=>(À (p:ℝ)/(δ*(y/(p:ℝ))))*‖(∑n∈Á 1 ⌊v⌋₊,g n)‖) v)≤(24*aa)*y*(∫v in Ý (Â 2) ((1+δ)*y),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2):=by rw[←é];refine Ą (vr S_mid oO) ((Ż g ar (Â 2) ((1+δ)*y) ď).const_mul _) á xc
 have p3:(∫v in Ý (Â 2) ((1+δ)*y),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2)≤(∫v in Ý (Â 2) y,‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2)+δ:=by
  have uu:Â 2≤y:=(î.2 (by norm_num:(2:ℝ)≤4)).trans hy;have n':y≤(1+δ)*y:=by nlinarith
  have bu:Ý (Â 2) ((1+δ)*y)=Ý (Â 2) y∪Ĥ y ((1+δ)*y):=by
   ext v;simp only[Ο,el,sx];constructor
   ·intro⟨h1,h2⟩;by_cases Ic:v≤y;·exact Or.inl ⟨h1,Ic⟩
    ·exact Or.inr ⟨ec Ic,h2⟩
   ·rintro(⟨h1,h2⟩|⟨h1,h2⟩);·exact⟨h1,h2.trans n'⟩
    ·exact⟨uu.trans h1.le,h2⟩
  have b':ϊ (Ý (Â 2) y) (Ĥ y ((1+δ)*y)):=by rw[Ϥ];intro v h1 h2;linarith[h1.2,h2.1]
  rw[bu,ϒ b' Ĩ (Ż g ar (Â 2) y ď) ((Ż g ar y ((1+δ)*y) ġ).mono_set al)];have kC:∫v in Ĥ y ((1+δ)*y),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2≤δ:=by
   calc
   ∫v in Ĥ y ((1+δ)*y),‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2≤∫_v in Ĥ y ((1+δ)*y),(1/y):=by
    refine Ą ((Ż g ar y ((1+δ)*y) ġ).mono_set al) (Ŧ (by simp)) Ĩ fun v hv=>?_;have cE:0<v:=iI ġ hv.1;calc‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2≤v/v^2:=by gcongr;exact ch g ar v cE.le
    _=1/v:=by field_simp[cE.ne']
    _≤1/y:=ã ġ hv.1.le
   _=δ:=by rw[eh,œ,mV n'];field_simp[ġ.ne'];ring
  linarith
 have Ak:1≤⌊y⌋₊:=į (by norm_num;linarith[Õ 4]);have BT:∑p∈S_mid,δ*y*(À (p:ℝ)/(p:ℝ))≤8*δ*y*À y:=by
  rw[←Þ];have ő:S_mid⊆(Á 1 ⌊y⌋₊).filter Ê:=fun p hp=>by simp only[S_mid,Ã]at hp⊢;exact⟨hp.1,hp.2.1⟩
  have h1:=Ë (f:=fun p:ℕ=>À (p:ℝ)/(p:ℝ)) ő (fun p hp _=>by have:=(Ã.mp hp).2.one_le;have:0≤À (p:ℝ):=Ö (by exact_mod_cast this);positivity);have h2:=fp ⌊y⌋₊ Ak;have h3:À (⌊y⌋₊:ℝ)≤À y:=Ï (by exact_mod_cast Ak) (í ġ.le);have h4:4*(À (⌊y⌋₊:ℝ)+2)≤8*À y:=by linarith
  calc δ*y*∑p∈S_mid,À (p:ℝ)/(p:ℝ)≤δ*y*(8*À y):=Ç (h1.trans (h2.trans h4)) (by positivity)
  _=8*δ*y*À y:=by ring
 have BS:∑p∈S_mid,À (p:ℝ)≤4*y:=by
  have ő:S_mid⊆(Á 1 ⌊y⌋₊).filter Ê:=fun p hp=>by simp only[S_mid,Ã]at hp⊢;exact⟨hp.1,hp.2.1⟩
  have h1:=Ë (f:=fun p:ℕ=>À (p:ℝ)) ő (fun p hp _=>Ö (by exact_mod_cast(Ã.mp hp).2.one_le));exact h1.trans ((Ξ ⌊y⌋₊).trans (by linarith[í ġ.le]))
 have En:(24*aa)*y*δ≤(24*aa)*δ*y*À y:=by
  have:0≤(24*aa)*δ*y:=by positivity
  nlinarith
 have zb:∑p∈S_mid,À (p:ℝ)*‖(∑n∈Á 1 ⌊(y/(p:ℝ))⌋₊,g n)‖≤(24*aa)*y*(∫v in Ý (Â 2) y,‖(∑n∈Á 1 ⌊v⌋₊,g n)‖/v^2)+(24*aa+8)*δ*y*À y+4*y:=by have h1:=p5.trans (Ç p3 (by positivity));linarith
 linarith
lemma fw(u:ℝ)(hu:0≤u)(d:ℕ)(hd:0<d):⌊u/(d:ℝ)⌋₊=⌊u⌋₊/d:=by
 have cH:(0:ℝ)<(d:ℝ):=by positivity
 rw[xr (by positivity)];constructor
 ·rw[ă cH];have h1:((⌊u⌋₊/d:ℕ):ℝ)*(d:ℝ)≤(⌊u⌋₊:ℝ):=by exact_mod_cast bt ⌊u⌋₊ d
  exact h1.trans (í hu)
 ·rw[bC cH];have h1:⌊u⌋₊<(⌊u⌋₊/d+1)*d:=by have:=vg (a:=⌊u⌋₊) hd;linarith
  have h2:(⌊u⌋₊:ℝ)+1≤(((⌊u⌋₊/d+1)*d:ℕ):ℝ):=by exact_mod_cast h1
  push_cast at h2;linarith[ĸ u]
lemma fL(u Y:ℝ)(hu:2≤u)(hY:0≤Y)(h:ℕ→ℂ)(ϰ:∀m n:ℕ,h (m*n)=h m*h n)(ų:∀n:ℕ,‖h n‖≤1)(Ē:sS ℕ)(gl:∀p m:ℕ,p.Prime→Y<(p:ℝ)→(p*m∈Ē↔m∈Ē)):‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤(∑p∈(Á 1 ⌊u⌋₊).filter (fun p=>Ê p∧Y<(p:ℝ)),À (p:ℝ)*‖∑m∈Á 1 ⌊u/(p:ℝ)⌋₊,Ē.indicator h m‖)+8*u:=by
 set N:=⌊u⌋₊;set g:ℕ→ℂ:=Ē.indicator h;have ar:∀n,‖g n‖≤1:=fun n=>by
  by_cases hn:n∈Ē;·simp only[g,Ĭ hn];exact ų n
  ·simp only[g,ĝ hn,aZ];norm_num
 have p7:∀p m:ℕ,p.Prime→Y<(p:ℝ)→ g (p*m)=h p*g m:=by
  intro p m hp np;by_cases hm:m∈Ē;·have pL:p*m∈Ē:=(gl p m hp np).2 hm;simp only[g,Ĭ hm,Ĭ pL,ϰ]
  ·have pL:p*m∉Ē:=fun h1=>hm ((gl p m hp np).1 h1);simp only[g,ĝ hm,ĝ pL,Ϲ]
 have tC:∀n∈Á 1 N,(∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ))=(∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),À (p:ℝ))+(∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),((n.factorization p-1:ℕ):ℝ)*À (p:ℝ)):=by intro n _;rw[←Ā];refine Ì rfl fun p hp=>?_;have cZ:p∈n.primeFactors:=(Ã.mp hp).1;have pK:1≤n.factorization p:=Ρ (mY.mp cZ);rw[Ź pK,Ţ];ring
 have cG:(∑n∈Á 1 N,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ))=(∑n∈Á 1 N,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),À (p:ℝ):ℝ):ℂ))+(∑n∈Á 1 N,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),((n.factorization p-1:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)):=by rw[←Ā];refine Ì rfl fun n hn=>?_;rw[tC n hn,bF,kM]
 rw[cG];refine(ϟ _ _).trans (ώ ?_ ?_)
 ·have fP:(∑n∈Á 1 N,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),À (p:ℝ):ℝ):ℂ))=∑p∈(Á 1 N).filter (fun p=>Ê p∧Y<(p:ℝ)),(À (p:ℝ):ℂ)*h p*(∑m∈Á 1 ⌊u/(p:ℝ)⌋₊,g m):=by
   have h1:∀n∈Á 1 N,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),À (p:ℝ):ℝ):ℂ)=∑p∈(Á 1 N).filter (fun p=>Ê p∧Y<(p:ℝ)),if p∣n then g n*(À (p:ℝ):ℂ)else 0:=by
    intro n hn;have þ:0<n:=(Ä.mp hn).1;have eI:n≤N:=(Ä.mp hn).2;rw[Complex.ofReal_sum,Þ,←Ě];refine Ì ?_ (fun _ _=>rfl);ext p;simp only[Ã,è,Ä];constructor;·rintro⟨⟨hp,sL,_⟩,np⟩;exact⟨⟨⟨hp.pos,(Ī þ sL).trans eI⟩,hp,np⟩,sL⟩
    ·rintro⟨⟨_,hp,np⟩,sL⟩;exact⟨⟨hp,sL,þ.ne'⟩,np⟩
   rw[Ì rfl h1,Ι];refine Ì rfl fun p hp=>?_;have ö:p.Prime:=(Ã.mp hp).2.1;have np:Y<(p:ℝ):=(Ã.mp hp).2.2;rw[←Ě,fw u (by linarith) p ö.pos,Þ];refine dk (fun n _=>n/p) ?_ ?_ ?_ ?_;·intro n hn;simp only[Ã,Ä]at hn⊢;exact⟨cv (Ī hn.1.1 hn.2) ö.pos,ex hn.1.2⟩
   ·intro m1 hE m0 hD ũ;simp only[Ã]at hE hD;rw[←ÿ hE.2,←ÿ hD.2,ũ]
   ·intro m hm;simp only[Ä]at hm;refine⟨p*m,?_,Ϛ m ö.pos⟩;simp only[Ã,Ä];exact⟨⟨ab ö.pos hm.1,(sT p hm.2).trans (A2 N p)⟩,bB p m⟩
   ·intro n hn;simp only[Ã]at hn;conv_lhs=>rw[←ÿ hn.2]
    rw[p7 p (n/p) ö np];ring
  rw[fP];refine(ĩ _ _).trans (Ð fun p hp=>?_);have ö:p.Prime:=(Ã.mp hp).2.1;rw[ä,ä,Ø,Î (Ö (by exact_mod_cast ö.one_le))];calc À (p:ℝ)*‖h p‖*‖∑m∈Á 1 ⌊u/(p:ℝ)⌋₊,g m‖≤À (p:ℝ)*1*‖∑m∈Á 1 ⌊u/(p:ℝ)⌋₊,g m‖:=by gcongr;exact ų p
  _=À (p:ℝ)*‖∑m∈Á 1 ⌊u/(p:ℝ)⌋₊,g m‖:=by ring
 ·set K:=k9 2 N+2;have g_:∀n∈Á 1 N,‖g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),((n.factorization p-1:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)‖≤∑p∈(Á 2 N).filter Ê,À (p:ℝ)*(∑k∈Á 2 K,if p^k∣n then(1:ℝ)else 0):=by
   intro n hn;have þ:0<n:=(Ä.mp hn).1;have eI:n≤N:=(Ä.mp hn).2;rw[ä,Ø,Î (ó fun p hp=>š (ß _) (Ö (by exact_mod_cast(Ú (Ã.mp hp).1).one_le)))];calc‖g n‖*∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),((n.factorization p-1:ℕ):ℝ)*À (p:ℝ)≤1*∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),((n.factorization p-1:ℕ):ℝ)*À (p:ℝ):=by gcongr;exact ar n
   _=∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),((n.factorization p-1:ℕ):ℝ)*À (p:ℝ):=ĳ _
   _≤∑p∈(Á 2 N).filter Ê,((n.factorization p-1:ℕ):ℝ)*À (p:ℝ):=by refine Ë ?_ (fun p hp _=>š (ß _) (Ö (by exact_mod_cast(Ã.mp hp).2.one_le)));intro p hp;have cZ:=(Ã.mp hp).1;have ö:=Ú cZ;have sL:=ò cZ;exact Ã.mpr ⟨Ä.mpr ⟨ö.two_le,(Ī þ sL).trans eI⟩,ö⟩
   _≤∑p∈(Á 2 N).filter Ê,À (p:ℝ)*(∑k∈Á 2 K,if p^k∣n then(1:ℝ)else 0):=by
    refine Ð fun p hp=>?_;have ö:=(Ã.mp hp).2;rw[Ş];refine Ç ?_ (Ö (by exact_mod_cast ö.one_le));have rV:n.factorization p≤K:=by
     have D7:2^(n.factorization p)≤N:=by
      calc 2^(n.factorization p)≤p^(n.factorization p):=e0 ö.two_le _
      _≤n:=Ī þ (ł n p)
      _≤N:=eI
     have d8:=i' (by norm_num:1<2) D7;omega
    have pA:Á 2 (n.factorization p)⊆(Á 2 K).filter (fun k=>p^k∣n):=by intro k hk;simp only[Ä,Ã]at hk⊢;exact⟨⟨hk.1,hk.2.trans rV⟩,(ö.pow_dvd_iff_le_factorization þ.ne').2 hk.2⟩
    rw[←Ě,ĥ,ś,Ō];have fW:n.factorization p-1≤((Á 2 K).filter (fun k=>p^k∣n)).card:=by
     calc n.factorization p-1=(Á 2 (n.factorization p)).card:=by rw[Ω];omega
     _≤((Á 2 K).filter (fun k=>p^k∣n)).card:=Ť pA
    exact_mod_cast fW
  calc‖∑n∈Á 1 N,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),((n.factorization p-1:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)‖≤∑n∈Á 1 N,‖g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),((n.factorization p-1:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)‖:=ĩ _ _
  _≤∑n∈Á 1 N,∑p∈(Á 2 N).filter Ê,À (p:ℝ)*(∑k∈Á 2 K,if p^k∣n then(1:ℝ)else 0):=Ð g_
  _=∑p∈(Á 2 N).filter Ê,À (p:ℝ)*(∑k∈Á 2 K,∑n∈Á 1 N,if p^k∣n then(1:ℝ)else 0):=by rw[Ι];refine Ì rfl fun p _=>?_;rw[←Þ,Ι]
  _≤∑p∈(Á 2 N).filter Ê,À (p:ℝ)*(2*u/(p:ℝ)^2):=by
   refine Ð fun p hp=>?_;have ö:=(Ã.mp hp).2;have iA:(2:ℝ)≤(p:ℝ):=by exact_mod_cast ö.two_le
   refine Ç ?_ (Ö (by linarith));have qa:∀k∈Á 2 K,(∑n∈Á 1 N,if p^k∣n then(1:ℝ)else 0)≤u/(p:ℝ)^k:=by
    intro k _;rw[←Ě,ĥ,ś,Ō];have bJ:((Á 1 N).filter (fun n=>p^k∣n)).card≤N/p^k:=by
     have il:0<p^k:=Ŋ ö.pos k;have qg:((Á 1 N).filter (fun n=>p^k∣n)).card≤(Á 1 (N/p^k)).card:=by
      refine en (fun n=>n/p^k) ?_ ?_;·intro n hn;simp only[Ϸ,Ã,Ä]at hn⊢;exact⟨cv (Ī hn.1.1 hn.2) il,ex hn.1.2⟩
      ·intro m1 hE m0 hD ũ;simp only[Ϸ,Ã]at hE hD;dsimp only at ũ;rw[←ÿ hE.2,←ÿ hD.2,ũ]
     simpa using qg
    have ml:(((Á 1 N).filter (fun n=>p^k∣n)).card:ℝ)≤((N/p^k:ℕ):ℝ):=by exact_mod_cast bJ
    have ud:((N/p^k:ℕ):ℝ)≤u/(p:ℝ)^k:=by
     rw[ă (by positivity)];have h1:((N/p^k:ℕ):ℝ)*((p^k:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast bt N (p^k)
     push_cast at h1;exact h1.trans (í (by linarith))
    exact ml.trans ud
   calc∑k∈Á 2 K,∑n∈Á 1 N,(if p^k∣n then(1:ℝ)else 0)≤∑k∈Á 2 K,u/(p:ℝ)^k:=Ð qa
   _=u*∑k∈Á 2 K,((1:ℝ)/(p:ℝ))^k:=by rw[Þ];refine Ì rfl fun k _=>by rw[Ň];ring
   _≤u*(2/(p:ℝ)^2):=by
    gcongr;have cm:∑k∈Á 2 K,((1:ℝ)/(p:ℝ))^k≤2/(p:ℝ)^2:=by
     have ő:Á 2 K⊆(ë (K+1)).image (fun j=>j+2):=by intro k hk;simp only[Ä,bn,Ħ]at hk⊢;exact⟨k-2,by omega,by omega⟩
     have h1:∑k∈Á 2 K,((1:ℝ)/(p:ℝ))^k≤∑j∈ë (K+1),((1:ℝ)/(p:ℝ))^(j+2):=by
      calc∑k∈Á 2 K,((1:ℝ)/(p:ℝ))^k≤∑k∈(ë (K+1)).image (fun j=>j+2),((1:ℝ)/(p:ℝ))^k:=Ë ő (fun _ _ _=>by positivity)
      _=∑j∈ë (K+1),((1:ℝ)/(p:ℝ))^(j+2):=bm (fun _ _ _ _ h=>by omega)
     have h2:∑j∈ë (K+1),((1:ℝ)/(p:ℝ))^(j+2)=((1:ℝ)/(p:ℝ))^2*∑j∈ë (K+1),((1:ℝ)/(p:ℝ))^j:=by rw[Þ];refine Ì rfl fun j _=>by rw[mq];ring
     have h3:∑j∈ë (K+1),((1:ℝ)/(p:ℝ))^j≤2:=by
      rw[gZ (by
       intro ũ;have:(1:ℝ)=(p:ℝ):=by field_simp[(by linarith:(p:ℝ)≠0)]at ũ;linarith
       linarith)];have hl:(0:ℝ)<1-1/(p:ℝ):=by have:1/(p:ℝ)≤1/2:=ã (by norm_num) iA;linarith
      have jv:((1:ℝ)/(p:ℝ))^(K+1)-1=-(1-((1:ℝ)/(p:ℝ))^(K+1)):=by ring
      have iB:(1:ℝ)/(p:ℝ)-1=-(1-1/(p:ℝ)):=by ring
      rw[jv,iB,kv,Ė hl];have:0≤((1:ℝ)/(p:ℝ))^(K+1):=by positivity
      have:1/(p:ℝ)≤1/2:=ã (by norm_num) iA;linarith
     calc∑k∈Á 2 K,((1:ℝ)/(p:ℝ))^k≤((1:ℝ)/(p:ℝ))^2*∑j∈ë (K+1),((1:ℝ)/(p:ℝ))^j:=h1.trans h2.le
     _≤((1:ℝ)/(p:ℝ))^2*2:=by gcongr
     _=2/(p:ℝ)^2:=by rw[Ň];ring
    exact cm
   _=2*u/(p:ℝ)^2:=by ring
  _=2*u*∑p∈(Á 2 N).filter Ê,À (p:ℝ)/(p:ℝ)^2:=by rw[Þ];refine Ì rfl fun p _=>by ring
  _≤2*u*∑n∈Á 2 N,À (n:ℝ)/(n:ℝ)^2:=Ç (Ë (f:=fun n:ℕ=>À (n:ℝ)/(n:ℝ)^2) (ϕ Ê (Á 2 N)) (fun n hn _=>by
   have:(1:ℝ)≤(n:ℝ):=by exact_mod_cast(by have:=(Ä.mp hn).1;omega:1≤n)
   exact ń (Ö this) (by positivity))) (by positivity)
  _≤2*u*4:=by gcongr;exact gJ N
  _=8*u:=by ring
set_option maxHeartbeats 800000 in lemma main_R16:AV→u6→u7:=by
 intro h1 h2;rcases h1 with⟨aa,x_,Hz⟩;rcases h2 with⟨iQ,i5,X₂,Hw,Hn⟩;refine⟨24*aa*iQ+24*aa+100,i5,max X₂ (Â 10000),by positivity,?_⟩;intro X P₁ Č u hX gF iN as mR g7 iL Y Ē h ei ϰ ų Θ mT nF ĵ lQ dH;have qh:X₂≤X:=(ϭ _ _).trans hX;have jH:Â 10000≤X:=(aQ _ _).trans hX;have ϖ:0<X:=à (Ô 10000) jH;have dW:10000≤À X:=by rw[←ì 10000];exact Ï (Ô 10000) jH
 have Ŕ:0<À X:=by linarith
 have bN:100≤Æ (À X):=by rw[show(100:ℝ)=Æ 10000 by norm_num];exact Š dW
 have ϯ:0<u:=by linarith
 have oB:5000≤À u:=by
  have h1:À (X/2)≤À u:=Ï (by linarith) g7;rw[ù ϖ.ne' (by norm_num)]at h1;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have mi:(1/2:ℝ)*À X≤À u:=by
  have h1:À (X/2)≤À u:=Ï (by linarith) g7;rw[ù ϖ.ne' (by norm_num)]at h1;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have jn:Â 4≤u:=by have:=î.2 (show(4:ℝ)≤À u by linarith);rwa[ĕ ϯ]at this
 have yr:2≤u:=by linarith[Õ (4:ℝ)]
 set δ:ℝ:=Â (-ĵ/2)+1/À X^(1/16:ℝ)with Eo;have aC:0<δ:=by positivity
 by_cases mB:1/2≤δ
 ·have Ii:‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤u*À u:=by
   calc
   ‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤∑n∈Á 1 ⌊u⌋₊,À u:=by
    refine(ĩ _ _).trans (Ð fun n hn=>?_);have þ:0<n:=(Ä.mp hn).1;have eI:(n:ℝ)≤u:=(Ņ.2 (Ä.mp hn).2).trans (í ϯ.le);rw[ä,Ø,Î (ó fun p hp=>š (ß _) (Ö (by exact_mod_cast(Ú (Ã.mp hp).1).one_le)))];have C4:‖Ē.indicator h n‖≤1:=by
     by_cases cZ:n∈Ē;·rw[Ĭ cZ];exact ų n
     ·rw[ĝ cZ,aZ];norm_num
    have bv:∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ)≤À (n:ℝ):=by
     calc∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ)≤∑p∈n.primeFactors,(n.factorization p:ℝ)*À (p:ℝ):=Ë (ϕ _ _) fun p hp _=>š (ß _) (Ö (by exact_mod_cast(Ú hp).one_le))
     _=À (n:ℝ):=by
      have fR:(n:ℝ)=∏p∈n.primeFactors,(p:ℝ)^(n.factorization p):=by
       conv_lhs=>rw[←aT þ.ne']
       rw[ey,κ,aF];exact ai rfl fun p _=>by simp
      conv_rhs=>rw[fR]
      rw[bZ fun p hp=>by have:=(Ú hp).pos;positivity];exact Ì rfl fun p _=>by rw[ı]
    have zi:À (n:ℝ)≤À u:=Ï (by exact_mod_cast þ) eI;calc‖Ē.indicator h n‖*∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ)≤1*À u:=Ĝ C4 (bv.trans zi) (ó fun p hp=>š (ß _) (Ö (by exact_mod_cast(Ú (Ã.mp hp).1).one_le))) Œ
    _=À u:=ĳ _
   _=(⌊u⌋₊:ℝ)*À u:=by simp
   _≤u*À u:=Ñ (í ϯ.le) (by linarith)
  have qe:1≤(24*aa*iQ+24*aa+100)*Θ*δ:=by
   have h1:2≤24*aa*iQ+24*aa+100:=by linarith[show 0≤24*aa*iQ+24*aa by positivity]
   have h2:2*1*(1/2:ℝ)≤(24*aa*iQ+24*aa+100)*Θ*δ:=by gcongr
   linarith
  calc‖∑n∈Á 1 ⌊u⌋₊,Ē.indicator h n*((∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤1*(u*À u):=by linarith
  _≤((24*aa*iQ+24*aa+100)*Θ*δ)*(u*À u):=Ñ qe (by positivity)
  _=(24*aa*iQ+24*aa+100)*Θ*u*À u*δ:=by ring
 ·push_neg at mB;have sZ:δ≤1/2:=mB.le;have gl:∀p m:ℕ,p.Prime→Y<(p:ℝ)→(p*m∈Ē↔m∈Ē):=by
   intro p m hp np;constructor
   ·intro pL j hj iC;obtain⟨q,hq,tM,nv,oQ⟩:=pL j hj iC;have rH:q≠p:=fun ũ=>by subst ũ;linarith
    have FM:q∣m:=(hq.dvd_mul.1 tM).resolve_left fun v4=>rH ((Ģ hq hp).1 v4);exact⟨q,hq,FM,nv,oQ⟩
   ·intro hm j hj iC;obtain⟨q,hq,FM,nv,oQ⟩:=hm j hj iC;exact⟨q,hq,bo FM p,nv,oQ⟩
  have jE:=fL u Y yr (Ô _).le h ϰ ų Ē gl;have ow:(2/δ)^2≤Y:=by
   have pq:1/À X^(1/16:ℝ)≤δ:=by have:0≤Â (-ĵ/2):=(Ô _).le;linarith
   have jB:2/δ≤2*À X^(1/16:ℝ):=by rw[Ė aC];have h1:=(Ė (ü Ŕ (1/16:ℝ))).1 pq;nlinarith
   have ge:(2/δ)^2≤4*À X^(1/8:ℝ):=by
    have h1:(2/δ)^2≤(2*À X^(1/16:ℝ))^2:=au (by linarith[show 0<2/δ by positivity]) jB;have h2:(2*À X^(1/16:ℝ))^2=4*À X^(1/8:ℝ):=by
     have hr:(À X^(1/16:ℝ))^2=À X^(1/8:ℝ):=by rw[sq,←Į Ŕ];norm_num
     rw[aP,hr];norm_num
    linarith
   have js:À X^(1/8:ℝ)≤Æ (À X):=by rw[ŭ];exact ê (by linarith) (by norm_num)
   have Bp:4*Æ (À X)≤Y:=by
    set t:=Æ (À X);have Im:100≤t:=bN;have h1:1+t/2≤Â (t/2):=by linarith[Õ (t/2)]
    have h2:Â t=Â (t/2)*Â (t/2):=by rw[←ñ];congr 1;ring
    have h3:(1+t/2)*(1+t/2)≤Â t:=by rw[h2];exact Ĝ h1 h1 (by positivity) (Ô _).le
    nlinarith
   linarith
  have sa:Y≤u/Â 2:=by
   rw[ă (Ô 2)];have ok:Æ (À X)+2≤À u:=by
    have ge:Æ (À X)≤(1/100:ℝ)*À X:=by have h1:Æ (À X)*Æ (À X)=À X:=Μ Ŕ.le;nlinarith
    linarith
   have fv:=î.2 ok;rw[ñ,ĕ ϯ]at fv;exact fv
  have pT:(2/δ)^2≤u/Â 2:=ow.trans sa;set g:ℕ→ℂ:=Ē.indicator h;have ar:∀n,‖g n‖≤1:=fun n=>by
   by_cases hn:n∈Ē;·simp only[g,Ĭ hn];exact ų n
   ·simp only[g,ĝ hn,aZ];norm_num
  have yD:∑p∈(Á 1 ⌊u⌋₊).filter (fun p=>Ê p∧Y<(p:ℝ)),À (p:ℝ)*‖∑m∈Á 1 ⌊u/(p:ℝ)⌋₊,g m‖≤∑p∈(Á 1 ⌊u⌋₊).filter (fun p=>Ê p∧(2/δ)^2<(p:ℝ)),À (p:ℝ)*‖∑m∈Á 1 ⌊u/(p:ℝ)⌋₊,g m‖:=by refine Ë ?_ (fun p hp _=>š (Ö (by exact_mod_cast(Ã.mp hp).2.1.one_le)) (Û _));intro p hp;simp only[Ã]at hp⊢;exact⟨hp.1,hp.2.1,lt_of_le_of_lt ow hp.2.2⟩
  have eA:=fK x_ Hz g ar jn aC sZ pT;have Aw:=Hn X P₁ Č u qh gF iN as mR g7 iL h ei ϰ ų Θ mT nF lQ dH;have xe:1≤δ*À u:=by
   have pq:1/À X^(1/16:ℝ)≤δ:=by have:0≤Â (-ĵ/2):=(Ô _).le;linarith
   have nl:À X^(1/16:ℝ)≤À u:=by
    have h1:À X^(1/16:ℝ)≤Æ (À X):=by rw[ŭ];exact ê (by linarith) (by norm_num)
    have h2:Æ (À X)≤(1/100:ℝ)*À X:=by have:Æ (À X)*Æ (À X)=À X:=Μ Ŕ.le;nlinarith
    linarith
   have fu:1/À u≤1/À X^(1/16:ℝ):=ã (ü Ŕ _) nl;exact(Ė (by linarith)).1 (fu.trans pq)
  have HC:44*u≤44*Θ*u*À u*δ:=by
   have h1:u≤u*(δ*À u):=by nlinarith
   have h2:u*(δ*À u)≤Θ*(u*(δ*À u)):=by nlinarith
   nlinarith
  have lq:(24*aa)*u*(∫v in Ý (Â 2) u,‖∑n∈Á 1 ⌊v⌋₊,g n‖/v^2)≤(24*aa*iQ)*Θ*u*À u*δ:=by have:=Ç Aw (by positivity:0≤(24*aa)*u);linarith[show(24*aa)*u*(iQ*Θ*À u*δ)=(24*aa*iQ)*Θ*u*À u*δ by ring]
  have lo:(24*aa+8)*δ*u*À u≤(24*aa+8)*Θ*u*À u*δ:=by
   have pK:0≤(24*aa+8)*u*À u*δ:=by positivity
   have:=Ñ mT pK;linarith[show(24*aa+8)*δ*u*À u=1*((24*aa+8)*u*À u*δ)by ring,show Θ*((24*aa+8)*u*À u*δ)=(24*aa+8)*Θ*u*À u*δ by ring]
  have B1:0≤48*Θ*u*À u*δ:=by positivity
  linarith[jE,yD,eA,lq,lo,HC,B1]
end
section
open Finset Real MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt
lemma iR(N:ℕ)(hN:1≤N):∑n∈Á 1 N,À ((N:ℝ)/(n:ℝ))≤(N:ℝ):=by
 have fh:∀k:ℕ,1≤k→((k:ℝ)*À (k:ℝ)-(k:ℝ))-(((k-1:ℕ):ℝ)*À ((k-1:ℕ):ℝ)-((k-1:ℕ):ℝ))≤À (k:ℝ):=by
  intro k hk;rcases gs hk with rfl|uf;·simp
  ·have b_:(0:ℝ)<(k:ℝ):=by positivity
   have c':(0:ℝ)<((k-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<k-1)
   have ζ:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw[Ź (by omega:1≤k),Ţ]
   have d8:À ((k:ℝ)/((k-1:ℕ):ℝ))≤(k:ℝ)/((k-1:ℕ):ℝ)-1:=Ò (Ϫ b_ c');have ů:((k-1:ℕ):ℝ)*À ((k:ℝ)/((k-1:ℕ):ℝ))≤1:=by
    have h1:=Ç d8 c'.le;have h2:((k-1:ℕ):ℝ)*((k:ℝ)/((k-1:ℕ):ℝ)-1)=1:=by field_simp[c'.ne'];linarith only[ζ]
    linarith only[h1,h2]
   rw[ù b_.ne' c'.ne']at ů;rw[ζ]at ů⊢;linarith
 have gc:(N:ℝ)*À (N:ℝ)-(N:ℝ)≤∑n∈Á 1 N,À (n:ℝ):=by
  have gP:=Ð (s:=Á 1 N) fun k hk=>fh k (Ä.mp hk).1;have CK:∀M:ℕ,∑k∈Á 1 M,(((k:ℝ)*À (k:ℝ)-(k:ℝ))-(((k-1:ℕ):ℝ)*À ((k-1:ℕ):ℝ)-((k-1:ℕ):ℝ)))=(M:ℝ)*À (M:ℝ)-(M:ℝ):=by
   intro M;induction M with
   |zero=>simp
   |succ m ih=>
    have hI:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext r;simp only[Ä,â];omega
    rw[hI,å (by simp only[Ä];omega),ih];simp only[Đ];ring
  rw[CK N]at gP;exact gP
 have bf:∑n∈Á 1 N,À ((N:ℝ)/(n:ℝ))=(N:ℝ)*À (N:ℝ)-∑n∈Á 1 N,À (n:ℝ):=by
  have bx:(0:ℝ)<(N:ℝ):=by positivity
  calc∑n∈Á 1 N,À ((N:ℝ)/(n:ℝ))=∑n∈Á 1 N,(À (N:ℝ)-À (n:ℝ)):=Ì rfl fun n hn=>ù bx.ne' (by have:=(Ä.mp hn).1;positivity)
  _=(Á 1 N).card*À (N:ℝ)-∑n∈Á 1 N,À (n:ℝ):=by rw[ć,ĥ,ś]
  _=(N:ℝ)*À (N:ℝ)-∑n∈Á 1 N,À (n:ℝ):=by simp
 linarith
end
section
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
lemma g2(bS:ℕ→ℝ)(tF:∀k:ℕ,bS k=(k:ℝ)*log (k:ℝ)-(k:ℝ))(k:ℕ)(hk:1≤k):bS k-bS (k-1)≤log (k:ℝ):=by
 rcases gs hk with rfl|uf;·simp[tF]
 ·have iY:(1:ℝ)≤(k-1:ℕ):=by exact_mod_cast(show 1≤k-1 by omega)
  have b_:(0:ℝ)<(k:ℝ):=by positivity
  have c':(0:ℝ)<((k-1:ℕ):ℝ):=by positivity
  have ζ:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw[Ź (by omega:1≤k),Ţ]
  have d8:log ((k:ℝ)/((k-1:ℕ):ℝ))≤(k:ℝ)/((k-1:ℕ):ℝ)-1:=Ò (Ϫ b_ c');have ů:((k-1:ℕ):ℝ)*log ((k:ℝ)/((k-1:ℕ):ℝ))≤1:=by
   have h1:=Ç d8 c'.le;have h2:((k-1:ℕ):ℝ)*((k:ℝ)/((k-1:ℕ):ℝ)-1)=1:=by field_simp[c'.ne'];linarith[ζ]
   linarith
  rw[ù b_.ne' c'.ne']at ů;simp only[tF];rw[ζ]at ů⊢;linarith
lemma g1(bS:ℕ→ℝ)(tF:∀k:ℕ,bS k=(k:ℝ)*log (k:ℝ)-(k:ℝ))(k:ℕ)(hk:1≤k):log (k:ℝ)≤bS (k+1)-bS k:=by
 have b_:(0:ℝ)<(k:ℝ):=by positivity
 have jA:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
 have d8:log ((k:ℝ)/((k+1:ℕ):ℝ))≤(k:ℝ)/((k+1:ℕ):ℝ)-1:=Ò (Ϫ b_ jA);have ů:((k+1:ℕ):ℝ)*log ((k:ℝ)/((k+1:ℕ):ℝ))≤-1:=by
  have h1:=Ç d8 jA.le;have h2:((k+1:ℕ):ℝ)*((k:ℝ)/((k+1:ℕ):ℝ)-1)=-1:=by field_simp[jA.ne'];push_cast;ring
  linarith
 rw[ù b_.ne' jA.ne']at ů;simp only[tF];push_cast at ů⊢;linarith
lemma iS(N:ℕ)(hN:1≤N):(N:ℝ)*log (N:ℝ)-(N:ℝ)≤∑n∈Á 1 N,log (n:ℝ)∧∑n∈Á 1 N,log (n:ℝ)≤(N:ℝ)*log (N:ℝ)-(N:ℝ)+log (N:ℝ)+2:=by
 obtain⟨bS,tF⟩:∃s:ℕ→ℝ,∀k:ℕ,s k=(k:ℝ)*log (k:ℝ)-(k:ℝ):=⟨_,fun _=>rfl⟩;have t4:∑n∈Á 1 N,(bS n-bS (n-1))≤∑n∈Á 1 N,log (n:ℝ):=Ð fun k hk=>g2 bS tF k (Ä.mp hk).1;have qW:∑n∈Á 1 N,log (n:ℝ)≤∑n∈Á 1 N,(bS (n+1)-bS n):=Ð fun k hk=>g1 bS tF k (Ä.mp hk).1;have rx:∀M:ℕ,∑n∈Á 1 M,(bS n-bS (n-1))=bS M-bS 0:=by
  intro M;induction M with
  |zero=>simp
  |succ m ih=>
   have cA:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext k;simp only[Ä,â];omega
   rw[cA,å (by simp only[Ä];omega),ih];simp only[Đ];ring
 have rv:∀M:ℕ,∑n∈Á 1 M,(bS (n+1)-bS n)=bS (M+1)-bS 1:=by
  intro M;induction M with
  |zero=>simp
  |succ m ih=>
   have cA:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext k;simp only[Ä,â];omega
   rw[cA,å (by simp only[Ä];omega),ih];ring
 have td:=rx N;have tc:=rv N;have KG:bS 0=0:=by simp[tF]
 have KF:bS 1=-1:=by simp[tF]
 constructor;·rw[td,KG,qn]at t4;rw[←tF];exact t4
 ·rw[tc,KF]at qW;have bx:(0:ℝ)<(N:ℝ):=by positivity
  have rO:log ((N:ℝ)+1)-log (N:ℝ)≤1/(N:ℝ):=by
   rw[←ù (by positivity) bx.ne'];have:=Ò (Ϫ (by positivity:(0:ℝ)<(N:ℝ)+1) bx);have lI:((N:ℝ)+1)/(N:ℝ)-1=1/(N:ℝ):=by field_simp[bx.ne'];ring
   linarith
  have Hg:(N:ℝ)*(log ((N:ℝ)+1)-log (N:ℝ))≤1:=by have:=Ç rO bx.le;rwa[mul_one_div_cancel bx.ne']at this
  have Ly:(1:ℝ)/(N:ℝ)≤1:=by rw[Ű bx];exact_mod_cast hN
  simp only[tF]at qW;push_cast at qW;nlinarith
lemma b2(N:ℕ):∑n∈Á 1 N,log (n:ℝ)=∑d∈Á 1 N,Λ d*((N/d:ℕ):ℝ):=by
 have h1:∑n∈Á 1 N,log (n:ℝ)=∑n∈Á 1 N,∑d∈Á 1 N,if d∣n then Λ d else 0:=by
  refine Ì rfl fun n hn=>?_;have þ:0<n:=(Ä.mp hn).1;have eI:n≤N:=(Ä.mp hn).2;rw[←fI,←Ě];refine Ì ?_ fun _ _=>rfl;ext d;simp only[ú,Ã,Ä];constructor;·rintro⟨mN,-⟩;exact⟨⟨aV mN þ,Ř (Ī þ mN) eI⟩,mN⟩
  ·rintro⟨-,mN⟩;exact⟨mN,þ.ne'⟩
 rw[h1,Ι];refine Ì rfl fun d hd=>?_;rw[←Ě,ĥ,ś,Ş];congr 1;norm_cast;have cH:0<d:=(Ä.mp hd).1;have bJ:((Á 1 N).filter (fun n=>d∣n)).card=N/d:=by
  have qg:((Á 1 N).filter (fun n=>d∣n))=(Á 1 (N/d)).image (fun k=>d*k):=by
   ext n;simp only[Ã,Ä,bn];constructor
   ·rintro⟨⟨aI,mh⟩,k,rfl⟩;refine⟨k,⟨?_,?_⟩,rfl⟩;·by_contra qV;push Not at qV;interval_cases k;simp at aI
    ·exact(aW cH).mpr (by rw[Ş];exact mh)
   ·rintro⟨k,⟨iY,CR⟩,rfl⟩;exact⟨⟨ab cH iY,by rw[Ş];exact(aW cH).mp CR⟩,bB d k⟩
  rw[qg,kT _ (mul_right_injective₀ cH.ne'),Ω];exact Đ (N/d) 1
 exact bJ
lemma br(N:ℕ)(hN:1≤N):|∑d∈Á 1 N,Λ d/(d:ℝ)-log (N:ℝ)|≤12:=by
 have bx:(0:ℝ)<(N:ℝ):=by positivity
 have gP:=b2 N;have jF:=iS N hN;have FR:∑d∈Á 1 N,Λ d≤(log 4+4)*(N:ℝ):=by
  have KH:∑d∈Á 1 N,Λ d=l_ (N:ℝ):=by rw[l_,k_];refine Ì ?_ fun _ _=>rfl;ext d;simp only[Ä,Ċ];omega
  rw[KH];exact La bx.le
 have oJ:log 4≤2:=by
  have h4:(4:ℝ)=(2:ℝ)^2:=by norm_num
  rw[h4,ı];push_cast;have h2:log 2≤1:=by have:=Ò (by norm_num:(0:ℝ)<2);linarith
  linarith
 have yp:∑d∈Á 1 N,Λ d*((N/d:ℕ):ℝ)≤(N:ℝ)*∑d∈Á 1 N,Λ d/(d:ℝ):=by
  rw[Þ];refine Ð fun d hd=>?_;have cH:(0:ℝ)<(d:ℝ):=by have:=(Ä.mp hd).1;positivity
  have nB:((N/d:ℕ):ℝ)≤(N:ℝ)/(d:ℝ):=by rw[ă cH];exact_mod_cast bt N d
  have Fv:0≤Λ d:=û;calc Λ d*((N/d:ℕ):ℝ)≤Λ d*((N:ℝ)/(d:ℝ)):=Ç nB Fv
  _=(N:ℝ)*(Λ d/(d:ℝ)):=by ring
 have zg:(N:ℝ)*∑d∈Á 1 N,Λ d/(d:ℝ)-∑d∈Á 1 N,Λ d≤∑d∈Á 1 N,Λ d*((N/d:ℕ):ℝ):=by
  rw[Þ,←ć];refine Ð fun d hd=>?_;have cH:(0:ℝ)<(d:ℝ):=by have:=(Ä.mp hd).1;positivity
  have wR:(N:ℝ)/(d:ℝ)-1≤((N/d:ℕ):ℝ):=by
   have h1:N<(N/d+1)*d:=by have:=yg N d;have Gg:N%d<d:=H5 N (Ä.mp hd).1;nlinarith
   have h2:(N:ℝ)<(((N/d:ℕ):ℝ)+1)*(d:ℝ):=by exact_mod_cast h1
   have h3:(N:ℝ)/(d:ℝ)<((N/d:ℕ):ℝ)+1:=(bC cH).mpr h2;linarith
  have Fv:0≤Λ d:=û;calc(N:ℝ)*(Λ d/(d:ℝ))-Λ d=Λ d*((N:ℝ)/(d:ℝ)-1):=by ring
  _≤Λ d*((N/d:ℕ):ℝ):=Ç wR Fv
 have oH:log (N:ℝ)≤(N:ℝ):=by have:=Ò bx;linarith
 have h1:(N:ℝ)*log (N:ℝ)-(N:ℝ)≤(N:ℝ)*∑d∈Á 1 N,Λ d/(d:ℝ):=by linarith[jF.1,gP,yp]
 have h2:(N:ℝ)*∑d∈Á 1 N,Λ d/(d:ℝ)≤(N:ℝ)*log (N:ℝ)+10*(N:ℝ):=by
  have KU:(2:ℝ)≤2*(N:ℝ):=by
   have:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
   linarith
  nlinarith[jF.2,gP,zg,FR,oJ,oH,KU]
 rw[cP];constructor
 ·have:(N:ℝ)*(-12)≤(N:ℝ)*(∑d∈Á 1 N,Λ d/(d:ℝ)-log (N:ℝ)):=by nlinarith
  exact jS this bx
 ·have:(N:ℝ)*(∑d∈Á 1 N,Λ d/(d:ℝ)-log (N:ℝ))≤(N:ℝ)*12:=by nlinarith
  exact jS this bx
lemma cq(N:ℕ):∑d∈(Á 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤40:=by
 have z0:(Á 1 N).filter (fun d=>¬d.Prime)⊆(ë (N+1)).biUnion fun k=>(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime):=by intro d hd;simp only[Ã,Ä]at hd;simp only[aH,Ħ,Ã,Ő];refine⟨k9 2 d,?_,⟨jU 2 (by omega),gw (by norm_num) d⟩,hd.2⟩;have kc:k9 2 d<d:=Nat.log_lt_self 2 (by omega);omega
 have b':sA (ë (N+1):sS ℕ) fun k=>(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime):=by
  intro a _ b _ je;change ϊ _ _;rw[č];intro d Kf Ke;simp only[Ã,Ő]at Kf Ke;rcases kx je with kc|kc;·have:2^(a+1)≤2^b:=bb (by norm_num) kc;omega
  ·have:2^(b+1)≤2^a:=bb (by norm_num) kc;omega
 have h1:∑d∈(Á 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤∑k∈ë (N+1),∑d∈(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ):=by rw[←e5 b'];exact Ë z0 fun d _ _=>ń û (ß d)
 have fh:∀k:ℕ,∑d∈(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤2*Æ 2*((k+1:ℝ)*(Æ 2)⁻¹^k):=by
  intro k;have lx:(0:ℝ)<((2^k:ℕ):ℝ):=by positivity
  have ws:∑d∈(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤(∑d∈(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d)/((2^k:ℕ):ℝ):=by rw[dj];refine Ð fun d hd=>?_;have Dt:2^k≤d:=(Ő.mp (Ã.mp hd).1).1;exact Ļ û lx (by exact_mod_cast Dt)
  have tr:∑d∈(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d≤l_ ((2^(k+1):ℕ):ℝ)-K9 ((2^(k+1):ℕ):ℝ):=by rw[K',k_];refine Ë ?_ fun _ _ _=>û;intro d hd;simp only[Ã,Ő,Ċ]at hd⊢;have E9:0<2^k:=Nat.two_pow_pos k;exact⟨⟨by omega,H3 hd.1.2⟩,hd.2⟩
  have cn:=K_ (x:=((2^(k+1):ℕ):ℝ)) (by have:1≤2^(k+1):=A1 _ _ (by norm_num);exact_mod_cast this);have dX:log 2≤1:=by have:=Ò (by norm_num:(0:ℝ)<2);linarith
  have mg:∀j:ℕ,Æ ((2:ℝ)^j)=(Æ 2)^j:=by intro j;induction j with|zero=>simp|succ m ih=>rw[ql,ϵ (by positivity),ih,ql]
  have rC:Æ ((2^(k+1):ℕ):ℝ)=Æ 2*(Æ 2)^k:=by rw[Ĺ,jb,kL,ϵ (by norm_num),mg]
  have qN:((2^k:ℕ):ℝ)=(Æ 2)^k*(Æ 2)^k:=by rw[←aP,Μ (by norm_num)];norm_cast
  have CC:log ((2^(k+1):ℕ):ℝ)≤(k+1:ℝ):=by rw[Ĺ,jb,ı];push_cast;nlinarith
  have jv:2*Æ ((2^(k+1):ℕ):ℝ)*log ((2^(k+1):ℕ):ℝ)≤2*Æ 2*(Æ 2)^k*(k+1:ℝ):=by
   rw[rC];have hl:0≤2*(Æ 2*(Æ 2)^k):=by positivity
   nlinarith
  calc∑d∈(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤(2*Æ ((2^(k+1):ℕ):ℝ)*log ((2^(k+1):ℕ):ℝ))/((2^k:ℕ):ℝ):=by exact Ř ws (õ (Ř tr cn) lx.le)
  _≤(2*Æ 2*(Æ 2)^k*(k+1:ℝ))/((2^k:ℕ):ℝ):=õ jv lx.le
  _=2*Æ 2*((k+1:ℝ)*(Æ 2)⁻¹^k):=by
   rw[qN,KY];have jr:(Æ 2)^k≠0:=by positivity
   field_simp[jr]
 set r:ℝ:=(Æ 2)⁻¹;have FG:(7:ℝ)/5<Æ 2:=(lt_sqrt (by norm_num)).mpr (by norm_num);have FF:Æ 2<(3:ℝ)/2:=(AZ (by norm_num)).mpr (by norm_num);have FL:0<r:=by positivity
 have qL:r<5/7:=by rw[show r=(Æ 2)⁻¹from rfl,inv_lt_comm₀ (by positivity) (by norm_num)];linarith
 have Fa:(2:ℝ)/7<1-r:=by linarith
 have lW:0<1-r:=by linarith
 have zy:∀M:ℕ,(1-r)*∑k∈ë M,((k+1:ℝ)*r^k)=(∑k∈ë M,r^k)-(M:ℝ)*r^M:=by intro M;induction M with|zero=>simp|succ m ih=>rw[ŕ,ŕ,kM,ih];push_cast;rw[ql];ring
 have zB:∀M:ℕ,(1-r)*∑k∈ë M,r^k=1-r^M:=by intro M;induction M with|zero=>simp|succ m ih=>rw[ŕ,kM,ih,ql];ring
 have cm:∑k∈ë (N+1),((k+1:ℝ)*r^k)≤1/(1-r)^2:=by
  rw[ă (Ŋ lW 2)];have hA:(1-r)*∑k∈ë (N+1),((k+1:ℝ)*r^k)≤∑k∈ë (N+1),r^k:=by
   rw[zy];have:(0:ℝ)≤((N+1:ℕ):ℝ)*r^(N+1):=by positivity
   linarith
  have hB:(1-r)*∑k∈ë (N+1),r^k≤1:=by
   rw[zB];have:(0:ℝ)≤r^(N+1):=by positivity
   linarith
  have ů:=Ç hA lW.le;calc(∑k∈ë (N+1),((k+1:ℝ)*r^k))*(1-r)^2=(1-r)*((1-r)*∑k∈ë (N+1),((k+1:ℝ)*r^k)):=by ring
  _≤(1-r)*∑k∈ë (N+1),r^k:=ů
  _≤1:=hB
 have ry:∑k∈ë (N+1),∑d∈(ą (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤2*Æ 2*(1/(1-r)^2):=by
  calc _≤∑k∈ë (N+1),(2*Æ 2*((k+1:ℝ)*r^k)):=Ð fun k _=>fh k
  _=2*Æ 2*∑k∈ë (N+1),((k+1:ℝ)*r^k):=by rw[Þ]
  _≤2*Æ 2*(1/(1-r)^2):=Ç cm (by positivity)
 have zF:2*Æ 2*(1/(1-r)^2)≤40:=by
  have gQ:(4:ℝ)/49≤(1-r)^2:=by nlinarith
  have fu:1/(1-r)^2≤49/4:=by rw[Ė (Ŋ lW 2)];nlinarith
  nlinarith
 exact Ř (Ř h1 ry) zF
lemma gN(N:ℕ)(hN:1≤N):|∑p∈(Á 1 N).filter Ê,log (p:ℝ)/(p:ℝ)-log (N:ℝ)|≤52:=by
 have Ε:∑d∈Á 1 N,Λ d/(d:ℝ)=(∑p∈(Á 1 N).filter Ê,log (p:ℝ)/(p:ℝ))+(∑d∈(Á 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)):=by rw[←an (Á 1 N) Ê (fun d=>Λ d/(d:ℝ))];congr 1;refine Ì rfl fun p hp=>?_;rw[ņ (Ã.mp hp).2]
 have h1:=br N hN;have h2:=cq N;have h3:0≤∑d∈(Á 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ):=ó fun d _=>ń û (ß d);rw[Ε]at h1;rw[cP]at h1⊢;constructor<;>linarith
lemma ax{a b:ℕ}(ha:2≤a)(je:a≤b):|∑p∈(Ioc a b).filter Ê,(1:ℝ)/(p:ℝ)-log (log (b:ℝ)/log (a:ℝ))|≤160/log (a:ℝ):=by
 have bw:(0:ℝ)<(a:ℝ):=by positivity
 have bL:0<log (a:ℝ):=Ĵ (by exact_mod_cast(by omega:1<a));rcases gs je with rfl|kc;·simp[div_self bL.ne'];positivity
 let A:ℕ→ℝ:=fun n=>∑p∈(Á 1 n).filter Ê,log (p:ℝ)/(p:ℝ);let R:ℕ→ℝ:=fun n=>A n-log (n:ℝ);have hR:∀n:ℕ,1≤n→|R n|≤52:=fun n hn=>gN n hn;have cn:∀n:ℕ,2≤n→(if n.Prime then(1:ℝ)/(n:ℝ)else 0)=(A n-A (n-1))/log (n:ℝ):=by
  intro n hn;have t7:log (n:ℝ)≠0:=(Ĵ (by exact_mod_cast(by omega:1<n))).ne';have cA:Á 1 n=insert n (Á 1 (n-1)):=by ext k;simp only[Ä,â];omega
  have wa:n∉Á 1 (n-1):=by simp only[Ä];omega
  have AG:A n-A (n-1)=if n.Prime then log (n:ℝ)/(n:ℝ)else 0:=by
   simp only[A,cA];by_cases hp:n.Prime
   ·rw[Jn,ğ hp,å];·simp[hp]
    ·intro h;exact wa (Ã.mp h).1
   ·rw[Jn,ĭ hp];simp[hp]
  rw[AG];split_ifs with hp;·field_simp[t7]
  ·simp
 have c9:∑p∈(Ioc a b).filter Ê,(1:ℝ)/(p:ℝ)=∑n∈Á (a+1) b,(A n-A (n-1))/log (n:ℝ):=by
  rw[Ě];have o7:Ioc a b=Á (a+1) b:=by ext k;simp only[Ċ,Ä];omega
  rw[o7];refine Ì rfl fun n hn=>?_;exact cn n (by have:=(Ä.mp hn).1;omega)
 have r_:∀m:ℕ,∑n∈Á (a+1) (a+1+m),(A n-A (n-1))/log (n:ℝ)=A (a+1+m)/log ((a+1+m:ℕ):ℝ)-A a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (a+m),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  intro m;induction m with
  |zero=>
   simp only[ϫ,Icc_self,d2,Đ];have qk:Á (a+1) a=∅:=by ext k;simp only[Ä,ϡ,kN];omega
   rw[qk,ž,ϫ];ring
  |succ m ih=>
   have h1:Á (a+1) (a+1+(m+1))=insert (a+1+(m+1)) (Á (a+1) (a+1+m)):=by ext k;simp only[Ä,â];omega
   have h2:Á (a+1) (a+(m+1))=insert (a+1+m) (Á (a+1) (a+m)):=by ext k;simp only[Ä,â];omega
   rw[h1,å (by simp only[Ä];omega),ih];rw[h2,å (by simp only[Ä];omega)];have oj:a+1+(m+1)-1=a+1+m:=by omega
   have kI:a+1+m+1=a+1+(m+1):=by omega
   rw[oj,kI];ring
 have iO:∑n∈Á (a+1) b,(A n-A (n-1))/log (n:ℝ)=A b/log (b:ℝ)-A a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  have hm:=r_ (b-(a+1));have Dy:a+1+(b-(a+1))=b:=by omega
  have uE:a+(b-(a+1))=b-1:=by omega
  rwa[Dy,uE]at hm
 have lV:∀n,A n=log (n:ℝ)+R n:=fun n=>by simp[R]
 have ir:0<log (b:ℝ):=Ĵ (by exact_mod_cast(by omega:1<b));have b9:0<log ((a+1:ℕ):ℝ):=Ĵ (by exact_mod_cast(by omega:1<a+1));have mE:∀n∈Á (a+1) (b-1),0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
  intro n hn;have lz:2≤n:=by have:=(Ä.mp hn).1;omega
  have JW:0<log (n:ℝ):=Ĵ (by exact_mod_cast(by omega:1<n));have bV:log (n:ℝ)≤log ((n+1:ℕ):ℝ):=Ï (by positivity) (by exact_mod_cast(by omega:n≤n+1));exact az.mpr (ã JW bV)
 have m8:∀m:ℕ,∑n∈Á (a+1) (a+m),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1/log ((a+1:ℕ):ℝ)-1/log ((a+1+m:ℕ):ℝ):=by
  intro m;induction m with
  |zero=>
   have:Á (a+1) (a+0)=∅:=by ext k;simp only[Ä,ϡ,kN];omega
   rw[this,ž];simp
  |succ m ih=>
   have h2:Á (a+1) (a+(m+1))=insert (a+1+m) (Á (a+1) (a+m)):=by ext k;simp only[Ä,â];omega
   rw[h2,å (by simp only[Ä];omega),ih];have kI:a+1+m+1=a+1+(m+1):=by omega
   rw[kI];ring
 have of:∑n∈Á (a+1) (b-1),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ):=by
  have hm:=m8 (b-(a+1));have Dy:a+1+(b-(a+1))=b:=by omega
  have uE:a+(b-(a+1))=b-1:=by omega
  rwa[Dy,uE]at hm
 have oe:∀m:ℕ,∑n∈Á (a+1) (a+m),(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))=log (log ((a+1+m:ℕ):ℝ))-log (log ((a+1:ℕ):ℝ)):=by
  intro m;induction m with
  |zero=>
   have:Á (a+1) (a+0)=∅:=by ext k;simp only[Ä,ϡ,kN];omega
   rw[this,ž];simp
  |succ m ih=>
   have h2:Á (a+1) (a+(m+1))=insert (a+1+m) (Á (a+1) (a+m)):=by ext k;simp only[Ä,â];omega
   rw[h2,å (by simp only[Ä];omega),ih];have kI:a+1+m+1=a+1+(m+1):=by omega
   rw[kI];ring
 have vJ:∑n∈Á (a+1) (b-1),(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))=log (log (b:ℝ))-log (log ((a+1:ℕ):ℝ)):=by
  have hm:=oe (b-(a+1));have Dy:a+1+(b-(a+1))=b:=by omega
  have uE:a+(b-(a+1))=b-1:=by omega
  rwa[Dy,uE]at hm
 have ru:∀n∈Á (a+1) (b-1),|log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))|≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
  intro n hn;have lz:2≤n:=by have:=(Ä.mp hn).1;omega
  have et:0<log (n:ℝ):=Ĵ (by exact_mod_cast(by omega:1<n));have dY:0<log ((n+1:ℕ):ℝ):=Ĵ (by exact_mod_cast(by omega:1<n+1));have zm:log (n:ℝ)≤log ((n+1:ℕ):ℝ):=Ï (by positivity) (by exact_mod_cast(by omega:n≤n+1));have t4:1-log (n:ℝ)/log ((n+1:ℕ):ℝ)≤log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)):=by rw[←ù dY.ne' et.ne'];have h1:=Ò (Ϫ et dY);rw[ù et.ne' dY.ne']at h1;rw[ù dY.ne' et.ne'];linarith
  have qW:log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))≤log ((n+1:ℕ):ℝ)/log (n:ℝ)-1:=by rw[←ù dY.ne' et.ne'];exact Ò (Ϫ dY et)
  have DR:log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1-log (n:ℝ)/log ((n+1:ℕ):ℝ):=by field_simp[et.ne',dY.ne']
  have C1:log ((n+1:ℕ):ℝ)-log (n:ℝ)≤1:=by
   rw[←ù (by positivity:((n+1:ℕ):ℝ)≠0) (by positivity:(n:ℝ)≠0)];have h1:=Ò (Ϫ (by positivity:(0:ℝ)<((n+1:ℕ):ℝ)) (by positivity:(0:ℝ)<(n:ℝ)));have h2:((n+1:ℕ):ℝ)/(n:ℝ)-1≤1:=by rw[Bs,Ė (by positivity:(0:ℝ)<(n:ℝ))];push_cast;linarith[show(2:ℝ)≤(n:ℝ)by exact_mod_cast lz]
   linarith
  have xV:(log ((n+1:ℕ):ℝ)/log (n:ℝ)-1)-(1-log (n:ℝ)/log ((n+1:ℕ):ℝ))≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
   have J6:(log ((n+1:ℕ):ℝ)/log (n:ℝ)-1)-(1-log (n:ℝ)/log ((n+1:ℕ):ℝ))=(log ((n+1:ℕ):ℝ)-log (n:ℝ))*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by field_simp[et.ne',dY.ne']
   rw[J6];have ED:0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=az.mpr (ã et zm);nlinarith
  rw[DR,cP];constructor<;>linarith
 have kF:log ((a+1:ℕ):ℝ)-log (a:ℝ)≤1:=by
  rw[←ù (by positivity:((a+1:ℕ):ℝ)≠0) bw.ne'];have h1:=Ò (Ϫ (by positivity:(0:ℝ)<((a+1:ℕ):ℝ)) bw);have h2:((a+1:ℕ):ℝ)/(a:ℝ)-1≤1:=by rw[Bs,Ė bw];push_cast;linarith[show(2:ℝ)≤(a:ℝ)by exact_mod_cast ha]
  linarith
 have xN:0≤log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))∧log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))≤1/log (a:ℝ):=by
  have bV:log (a:ℝ)≤log ((a+1:ℕ):ℝ):=Ï bw (by exact_mod_cast(by omega:a≤a+1));constructor;·exact az.mpr (Ï bL bV)
  ·rw[←ù b9.ne' bL.ne'];have h1:=Ò (Ϫ b9 bL);have h2:log ((a+1:ℕ):ℝ)/log (a:ℝ)-1=(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log (a:ℝ):=by field_simp[bL.ne']
   rw[h2]at h1;exact Ř h1 (õ kF bL.le)
 have xZ:0≤1-log (a:ℝ)/log ((a+1:ℕ):ℝ)∧1-log (a:ℝ)/log ((a+1:ℕ):ℝ)≤1/log (a:ℝ):=by
  have bV:log (a:ℝ)≤log ((a+1:ℕ):ℝ):=Ï bw (by exact_mod_cast(by omega:a≤a+1));constructor;·rw[az,Ű b9];exact bV
  ·have h1:1-log (a:ℝ)/log ((a+1:ℕ):ℝ)=(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log ((a+1:ℕ):ℝ):=by field_simp[b9.ne']
   rw[h1];calc(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log ((a+1:ℕ):ℝ)≤1/log ((a+1:ℕ):ℝ):=õ kF b9.le
   _≤1/log (a:ℝ):=ã bL bV
 have jz:log (log (b:ℝ)/log (a:ℝ))=log (log (b:ℝ))-log (log (a:ℝ)):=ù ir.ne' bL.ne';rw[c9,iO,jz];have jE:A b/log (b:ℝ)-A a/log ((a+1:ℕ):ℝ)+(∑n∈Á (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))-(log (log (b:ℝ))-log (log (a:ℝ)))=(R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))))+∑n∈Á (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))):=by
  have pB:∑n∈Á (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=(∑n∈Á (a+1) (b-1),log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+(∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))):=by rw[←Ā];refine Ì rfl fun n _=>?_;rw[lV n];ring
  rw[pB,ć,vJ,lV b,lV a];have Ki:(log (b:ℝ)+R b)/log (b:ℝ)=1+R b/log (b:ℝ):=by field_simp[ir.ne']
  have Km:(log (a:ℝ)+R a)/log ((a+1:ℕ):ℝ)=log (a:ℝ)/log ((a+1:ℕ):ℝ)+R a/log ((a+1:ℕ):ℝ):=by ring
  rw[Ki,Km];ring
 rw[jE];have jB:1/log (b:ℝ)≤1/log (a:ℝ):=ã bL (Ï bw (by exact_mod_cast je));have xQ:1/log ((a+1:ℕ):ℝ)≤1/log (a:ℝ):=ã bL (Ï bw (by exact_mod_cast(by omega:a≤a+1)));have Ha:|∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|≤52/log (a:ℝ):=by
  calc _≤∑n∈Á (a+1) (b-1),|R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|:=A4 _ _
  _≤∑n∈Á (a+1) (b-1),52*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by refine Ð fun n hn=>?_;rw[c2,Ŝ (mE n hn)];exact Ñ (hR n (by have:=(Ä.mp hn).1;omega)) (mE n hn)
  _=52*(1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ)):=by rw[←Þ,of]
  _≤52/log (a:ℝ):=by
   have:0≤1/log (b:ℝ):=by positivity
   linarith[show 52*(1/log ((a+1:ℕ):ℝ))≤52*(1/log (a:ℝ))by linarith,show 52*(1/log (a:ℝ))=52/log (a:ℝ)by ring]
 have Ba:|∑n∈Á (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))))|≤1/log (a:ℝ):=by
  calc _≤∑n∈Á (a+1) (b-1),|log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))|:=A4 _ _
  _≤∑n∈Á (a+1) (b-1),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=Ð ru
  _=1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ):=of
  _≤1/log (a:ℝ):=by
   have:0≤1/log (b:ℝ):=by positivity
   linarith
 have Ll:|R b/log (b:ℝ)|≤52/log (a:ℝ):=by
  rw[vc,Ψ ir];calc|R b|/log (b:ℝ)≤52/log (b:ℝ):=õ (hR b (by omega)) ir.le
  _≤52/log (a:ℝ):=by
   have:52/log (b:ℝ)=52*(1/log (b:ℝ)):=by ring
   have:52/log (a:ℝ)=52*(1/log (a:ℝ)):=by ring
   linarith
 have Lm:|R a/log ((a+1:ℕ):ℝ)|≤52/log (a:ℝ):=by
  rw[vc,Ψ b9];calc|R a|/log ((a+1:ℕ):ℝ)≤52/log ((a+1:ℕ):ℝ):=õ (hR a (by omega)) b9.le
  _≤52/log (a:ℝ):=by
   have:52/log ((a+1:ℕ):ℝ)=52*(1/log ((a+1:ℕ):ℝ)):=by ring
   have:52/log (a:ℝ)=52*(1/log (a:ℝ)):=by ring
   linarith
 have Cv:|(1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ)))|≤1/log (a:ℝ):=by rw[cP];constructor<;>linarith[xZ.1,xZ.2,xN.1,xN.2]
 have xx:=gu ((R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))))) (∑n∈Á (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))));have BM:=gu (R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))) ((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))));have Il:=gu (R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)) (∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)));have Ik:=abs_sub (R b/log (b:ℝ)) (R a/log ((a+1:ℕ):ℝ));have Eb:52/log (a:ℝ)+52/log (a:ℝ)+52/log (a:ℝ)+1/log (a:ℝ)+1/log (a:ℝ)≤160/log (a:ℝ):=by
  have:0≤(log (a:ℝ))⁻¹:=by positivity
  ring_nf;linarith
 linarith
lemma ds(N:ℕ)(hN:3≤N):∑p∈(Á 1 N).filter Ê,(1:ℝ)/(p:ℝ)≤log (log (N:ℝ))+400:=by
 have Ε:(Á 1 N).filter Ê=insert 2 ((Ioc 2 N).filter Ê):=by
  ext p;simp only[Ã,Ä,â,Ċ];constructor
  ·rintro⟨⟨l',A'⟩,hp⟩;rcases gs hp.two_le with rfl|rT;·left;rfl
   ·right;exact⟨⟨rT,A'⟩,hp⟩
  ·rintro(rfl|⟨⟨rT,A'⟩,hp⟩);·exact⟨⟨by omega,by omega⟩,Bz⟩
   ·exact⟨⟨by omega,A'⟩,hp⟩
 rw[Ε,å (by simp)];have hm:=ax (a:=2) (b:=N) aA (by omega);rw[cP]at hm;have dE:0<log (2:ℝ):=Ĵ (by norm_num);have lD:(1:ℝ)/2≤log (2:ℝ):=by have h:=Ò (by norm_num:(0:ℝ)<(1:ℝ)/2);rw[ù (by norm_num) (by norm_num),dz,xf]at h;linarith
 have t':log (2:ℝ)≤1:=by have:=Ò (by norm_num:(0:ℝ)<2);linarith
 have is:0<log (N:ℝ):=Ĵ (by exact_mod_cast(by omega:1<N));have CI:-log (log (2:ℝ))≤1:=by
  have:=Ò (Ϫ one_pos dE);rw[ù LD dE.ne',dz,xf]at this;have fu:1/log (2:ℝ)≤2:=by rw[Ė dE];linarith
  linarith
 have wT:160/log (2:ℝ)≤320:=by rw[Ė dE];linarith
 have jz:log (log (N:ℝ)/log (2:ℝ))=log (log (N:ℝ))-log (log (2:ℝ)):=ù is.ne' dE.ne';push_cast at hm⊢;linarith[hm.2,jz,CI,wT]
end
section
open MeasureTheory Set Complex
open scoped FourierTransform
def cL:ℝ→ℂ:=fun x=>((Â (-|x|):ℝ):ℂ)
lemma o_:Ų cL:=by unfold cL;fun_prop
lemma l0(x:ℝ)(hx:0<x):cL x=È ((-1:ℂ)*x):=by simp[cL,Ψ hx,Η]
lemma l1(x:ℝ)(hx:x≤0):cL x=È ((1:ℂ)*x):=by simp[cL,Jf hx,Η]
lemma bW:Ă cL:=by
 have h1:đ cL (Ioi 0):=by have:=mv (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(l0 x hx).symm) ħ
 have h2:đ cL (Iic 0):=by have:=mw (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(l1 x hx).symm) ea
 have:=h2.union h1;rwa[Jh,BB]at this
lemma g5(c:ℝ):(1:ℂ)+c*I≠0:=by intro h;have:=dp dM h;simp at this
lemma g4(c:ℝ):(1:ℂ)-c*I≠0:=by intro h;have:=dp dM h;simp at this
lemma lZ(ξ:ℝ):𝓕 cL ξ=((2/(1+(2*Ó*ξ)^2):ℝ):ℂ):=by
 rw[Ę];set g:ℝ→ℂ:=fun v=>È (↑(-2*Ó*v*ξ)*Å)•cL v with hg;have p8:Ă g:=by
  refine bW.norm.mono' ?_ (É fun v=>?_);·exact(qv (by fun_prop:Ų fun v:ℝ=>È (↑(-2*Ó*v*ξ)*Å)) o_).aestronglyMeasurable
  ·simp only[hg,œ,ä];rw[ç,ĳ]
 rw[←dL (ħ (a:=(0:ℝ))) p8,Eh];set c:ℝ:=2*Ó*ξ with hc;have e1:∫v in Ioi (0:ℝ),g v=∫v in Ioi (0:ℝ),È ((-1-c*I)*v):=by refine ð ħ fun v hv=>?_;simp only[hg,œ,l0 v hv,←Ĳ];congr 1;rw[hc];push_cast;ring
 have e2:∫v in Iic (0:ℝ),g v=∫v in Iic (0:ℝ),È ((1-c*I)*v):=by refine ð ea fun v hv=>?_;simp only[hg,œ,l1 v hv,←Ĳ];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,fy (by simp) 0,o' (by simp) 0];have h1:=g5 c;have h2:=g4 c;have h3:(-1:ℂ)-c*I≠0:=by intro h;apply h1;linear_combination-h
 have iB:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have Ds:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast iB
 have GU:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[GU];simp only[cw,Ϲ,dN];field_simp;linear_combination(-2*(c:ℂ)^2)*xt
lemma kK:Ų (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)):=by fun_prop
lemma lX(x:ℝ)(hx:0<x):(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) x=È ((-1:ℂ)*x):=by simp[Ψ hx,Η]
lemma lY(x:ℝ)(hx:x≤0):(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) x=È ((1:ℂ)*x):=by simp[Jf hx,Η]
lemma fl:Ă (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)):=by
 have h1:đ (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) (Ioi 0):=by have:=mv (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(lX x hx).symm) ħ
 have h2:đ (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) (Iic 0):=by have:=mw (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(lY x hx).symm) ea
 have:=h2.union h1;rwa[Jh,BB]at this
lemma h9(ξ:ℝ):𝓕 (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) ξ=((2/(1+(2*Ó*ξ)^2):ℝ):ℂ):=by
 rw[Ę];set g:ℝ→ℂ:=fun v=>È (↑(-2*Ó*v*ξ)*Å)•(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) v with hg;have p8:Ă g:=by
  refine fl.norm.mono' ?_ (É fun v=>?_);·exact(qv (by fun_prop:Ų fun v:ℝ=>È (↑(-2*Ó*v*ξ)*Å)) kK).aestronglyMeasurable
  ·simp only[hg,œ,ä];rw[ç,ĳ]
 rw[←dL (ħ (a:=(0:ℝ))) p8,Eh];set c:ℝ:=2*Ó*ξ with hc;have e1:∫v in Ioi (0:ℝ),g v=∫v in Ioi (0:ℝ),È ((-1-c*I)*v):=by refine ð ħ fun v hv=>?_;simp only[hg,œ,lX v hv,←Ĳ];congr 1;rw[hc];push_cast;ring
 have e2:∫v in Iic (0:ℝ),g v=∫v in Iic (0:ℝ),È ((1-c*I)*v):=by refine ð ea fun v hv=>?_;simp only[hg,œ,lY v hv,←Ĳ];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,fy (by simp) 0,o' (by simp) 0];have h1:=g5 c;have h2:=g4 c;have h3:(-1:ℂ)-c*I≠0:=by intro h;apply h1;linear_combination-h
 have iB:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have Ds:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast iB
 have GU:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[GU];simp only[cw,Ϲ,dN];field_simp;linear_combination(-2*(c:ℂ)^2)*xt
lemma fe:Ă (𝓕 (fun x:ℝ=>((Â (-|x|):ℝ):ℂ))):=by
 have h:Ă fun ξ:ℝ=>((2*(1+(2*Ó*ξ)^2)⁻¹:ℝ):ℂ):=by have:=(Ž.comp_mul_left' (by positivity:(2*Ó)≠0));exact(this.const_mul 2).ofReal
 refine h.congr (É fun ξ=>?_);rw[h9];push_cast;ring
lemma iE(x:ℝ):∫t:ℝ,È (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹=Ó*Â (-|x|):=by
 have fu:=congrFun (Jo kK fl fe) x;rw[Real.fourierInv_eq_fourier_neg,Ę]at fu;simp only[h9,œ]at fu;set G:ℝ→ℂ:=fun t=>È (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹with hG;have ő:(fun v:ℝ=>È (↑(-2*Ó*v*-x)*I)*((2/(1+(2*Ó*v)^2):ℝ):ℂ))=fun v=>2*G (2*Ó*v):=by funext v;simp only[hG];push_cast;ring_nf
 rw[ő,é,bj G (2*Ó)]at fu;have It:0<Ó:=f5;rw[Ψ (KZ.2 (by positivity:(0:ℝ)<2*Ó))]at fu;rw[ro]at fu;have d7:((2*Ó)⁻¹:ℝ)≠0:=by positivity
 have:(2:ℂ)*(((2*Ó)⁻¹:ℝ):ℂ)=((Ó:ℝ):ℂ)⁻¹:=by push_cast;field_simp
 calc∫t,G t=(Ó:ℂ)*(2*((((2*Ó)⁻¹:ℝ):ℂ)*∫t,G t)):=by rw[←ķ,←ķ,ķ (Ó:ℂ),this,Bu (by exact_mod_cast It.ne'),ĳ]
 _=_:=by rw[fu]
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform
lemma Ζ(T x:ℝ)(hT:0<T):∫t:ℝ,È (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹=(T:ℂ)*Ó*Â (-(T*|x|)):=by
 have ő:=bj (fun u:ℝ=>È (↑(u*(T*x))*I)*((1+u^2:ℝ):ℂ)⁻¹) T⁻¹;have tD:(fun t:ℝ=>È (↑(T⁻¹*t*(T*x))*I)*((1+(T⁻¹*t)^2:ℝ):ℂ)⁻¹)=fun t:ℝ=>È (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹:=by
  funext t;have h1:T⁻¹*t*(T*x)=t*x:=by field_simp
  have h2:T⁻¹*t=t/T:=by ring
  rw[h1,h2]
 rw[tD]at ő;rw[ő,K1,Ψ hT,iE (T*x),c2,Ψ hT,ro];push_cast;ring
lemma kq(α:ℝ)(cf:0<α)(N:ℕ):∑k∈ë N,Â (-(α*k))≤1+1/α:=by
 have qK:0≤Â (-α):=(Ô _).le;have qL:Â (-α)<1:=by rw[Real.exp_lt_one_iff];linarith
 have cl:∀k∈ë N,Â (-(α*k))=(Â (-α))^k:=by intro k _;rw[←cy];congr 1;ring
 rw[Ì rfl cl,gZ qL.ne];have jv:(Â (-α))^N-1≥-1:=by have:0≤(Â (-α))^N:=l3 qK N;linarith
 have Dr:0<1-Â (-α):=by linarith
 have bV:((Â (-α))^N-1)/(Â (-α)-1)≤1/(1-Â (-α)):=by
  have ũ:((Â (-α))^N-1)/(Â (-α)-1)=(1-(Â (-α))^N)/(1-Â (-α)):=by rw[←kv];congr 1<;>ring
  rw[ũ];have:0≤(Â (-α))^N:=l3 qK N;gcongr;linarith
 refine bV.trans ?_;have fv:1+α≤Â α:=by linarith[Õ α]
 have fu:Â (-α)≤1/(1+α):=by rw[ϑ,ϴ];exact nW (by positivity) fv
 have D_:α/(1+α)≤1-Â (-α):=by
  have:1-1/(1+α)=α/(1+α):=by field_simp;ring
  linarith
 calc 1/(1-Â (-α))≤1/(α/(1+α)):=ã (by positivity) D_
 _=1+1/α:=by field_simp;ring
lemma iD(I:Ŭ ℕ)(m:ℕ)(α:ℝ)(cf:0<α):∑n∈I,Â (-(α*|(n:ℝ)-m|))≤2*(1+1/α):=by
 set I1:=I.filter (fun n=>m≤n);set I2:=I.filter (fun n=>n< m);have b':ϊ I1 I2:=Υ.2 fun _ _ h1 h2=>H0.2 h1 h2;have bu:I=I1∪I2:=by
  ext n;simp only[I1,I2,Ğ,Ã];constructor;·intro hn;rcases le_or_gt m n with h|h;exact Or.inl ⟨hn,h⟩;exact Or.inr ⟨hn,h⟩
  ·rintro(⟨hn,_⟩|⟨hn,_⟩)<;>exact hn
 rw[bu,Ŏ b'];set N:=(I.sup id)+m+1;have h1:∑n∈I1,Â (-(α*|(n:ℝ)-m|))≤∑k∈ë N,Â (-(α*k)):=by
  refine Ř ?_ (Ë (s:=I1.image (fun n:ℕ=>n-m)) (t:=ë N) (f:=fun k:ℕ=>Â (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(Ô _).le))
  ·rw[bm]
   ·refine iJ (Ì rfl fun n hn=>?_);have t1:m≤n:=(Ã.1 hn).2;have Gh:(m:ℝ)≤n:=by exact_mod_cast t1
    rw[Ŝ (az.2 Gh),Ź t1]
   ·intro a ha b hb je;dsimp only at je;have Ko:m≤a:=(Ã.1 ha).2;have Kj:m≤b:=(Ã.1 hb).2;omega
  ·intro k hk;rcases bn.1 hk with⟨n,hn,rfl⟩;rw[Ħ];have JU:n∈I:=(Ã.1 hn).1;have bV:n≤I.sup id:=Finset.le_sup (f:=id) JU;omega
 have h2:∑n∈I2,Â (-(α*|(n:ℝ)-m|))≤∑k∈ë N,Â (-(α*k)):=by
  refine Ř ?_ (Ë (s:=I2.image (fun n:ℕ=>m-n)) (t:=ë N) (f:=fun k:ℕ=>Â (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(Ô _).le))
  ·rw[bm]
   ·refine iJ (Ì rfl fun n hn=>?_);have Co:n< m:=(Ã.1 hn).2;have Gd:(n:ℝ)≤ m:=by exact_mod_cast Co.le
    rw[υ,Ŝ (az.2 Gd),Ź Co.le]
   ·intro a ha b hb je;dsimp only at je;have Ko:a< m:=(Ã.1 ha).2;have Kj:b< m:=(Ã.1 hb).2;omega
  ·intro k hk;rcases bn.1 hk with⟨n,hn,rfl⟩;rw[Ħ];omega
 linarith[kq α cf N]
end
section
open Finset Real MeasureTheory
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius Classical
lemma db(n:ℕ)(LA:1≤n):∏p∈(Ioc n (2*n)).filter Ê,p∣gU n:=by
 refine n4 _ (fun p hp=>(Ã.1 hp).2.prime) fun p hp=>?_;have ju:p.Prime:=(Ã.1 hp).2;have Iu:n<p:=(Ċ.1 (Ã.1 hp).1).1;have Cc:p≤2*n:=(Ċ.1 (Ã.1 hp).1).2;rw[Nat.centralBinom_eq_two_mul_choose];have oT:p∣(2*n).factorial:=ju.dvd_factorial.2 Cc;have rL:¬p∣n.factorial:=by rw[ju.dvd_factorial];omega
 have pV:¬p∣n.factorial*n.factorial:=by intro h;rcases ju.dvd_mul.1 h with h1|h1<;>exact rL h1
 have ů:(2*n).choose n*(n.factorial*n.factorial)=(2*n).factorial:=by have:=ja (show n≤2*n by omega);rw[show 2*n-n=n by omega]at this;linarith[ķ ((2*n).choose n) n.factorial n.factorial]
 rw[←ů]at oT;rcases ju.dvd_mul.1 oT with h1|h2;·exact h1
 ·exact absurd h2 pV
lemma j3(n:ℕ)(hn:1≤n):∑p∈(Ioc n (2*n)).filter Ê,log (p:ℝ)≤(n:ℝ)*log 4:=by
 have j8:0<∏p∈(Ioc n (2*n)).filter Ê,p:=cR fun p hp=>(Ã.1 hp).2.pos;have c0:=db n hn;have wW:0<gU n:=Nat.centralBinom_pos n;have zq:∏p∈(Ioc n (2*n)).filter Ê,p≤gU n:=Ī wW c0;have z3:gU n≤4^n:=Nat.centralBinom_le_four_pow n;have CM:((∏p∈(Ioc n (2*n)).filter Ê,p:ℕ):ℝ)≤(4:ℝ)^n:=by exact_mod_cast Ř zq z3
 have jy:∑p∈(Ioc n (2*n)).filter Ê,log (p:ℝ)=log ((∏p∈(Ioc n (2*n)).filter Ê,p:ℕ):ℝ):=by rw[aF,bZ fun p hp=>by exact_mod_cast(Ã.1 hp).2.pos.ne']
 rw[jy];calc log ((∏p∈(Ioc n (2*n)).filter Ê,p:ℕ):ℝ)≤log ((4:ℝ)^n):=Ï (by exact_mod_cast j8) CM
 _=(n:ℝ)*log 4:=ı 4 n
lemma mZ(z:ℕ):∑p∈(Á 1 z).filter Ê,log (p:ℝ)≤3*(z:ℝ):=by
 induction z using pj with
 |h z ih=>
  by_cases hz:z≤1
  ·have i0:(Á 1 z).filter Ê=∅:=by rw[e8];intro p hp;have:=Ä.1 hp;intro fd;have:=fd.two_le;omega
   rw[i0,ž];positivity
  ·push_neg at hz;set m:=z/2;have gD:1≤ m:=by omega
   have JV:m<z:=by omega
   have mG:(Á 1 z).filter Ê⊆(Á 1 m).filter Ê∪(Ioc m (2*m)).filter Ê∪(if Odd z∧z.Prime then{z}else∅):=by
    intro p hp;rw[Ã,Ä]at hp;rw[Ğ,Ğ];by_cases pL:p≤ m;·left;left;exact Ã.2 ⟨Ä.2 ⟨hp.1.1,pL⟩,hp.2⟩
    ·by_cases F5:p≤2*m;·left;right;exact Ã.2 ⟨Ċ.2 ⟨by omega,F5⟩,hp.2⟩
     ·right;have EA:p=z:=by omega
      subst EA;have rK:Odd p:=by rw[sD];omega
      simp[rK,hp.2]
   have oJ:log (4:ℝ)≤14/10:=by
    have h1:(4:ℝ)≤Â (14/10:ℝ):=by have h2:=a3 (by norm_num:(0:ℝ)≤14/10) 6;simp[ŕ,gx]at h2;linarith
    rw[←ì (14/10:ℝ)];exact Ï (by norm_num) h1
   have wU:ϊ ((Á 1 m).filter Ê) ((Ioc m (2*m)).filter Ê):=by rw[č];intro p l' iA;have h1:=(Ä.1 (Ã.1 l').1).2;have h2:=(Ċ.1 (Ã.1 iA).1).1;omega
   have zW:ϊ ((Á 1 m).filter Ê∪(Ioc m (2*m)).filter Ê) (if Odd z∧z.Prime then{z}else∅):=by
    rw[č];intro p l' iA;split_ifs at iA with h
    ·have EA:=ϓ.1 iA;subst EA;have rK:p%2=1:=sD.1 h.1;rw[Ğ]at l';rcases l' with h1|h2;·have:=(Ä.1 (Ã.1 h1).1).2;omega
     ·have:=(Ċ.1 (Ã.1 h2).1).2;omega
    ·simp at iA
   have bT:∑p∈(Á 1 z).filter Ê,log (p:ℝ)≤(∑p∈(Á 1 m).filter Ê,log (p:ℝ))+(∑p∈(Ioc m (2*m)).filter Ê,log (p:ℝ))+(if Odd z∧z.Prime then log (z:ℝ)else 0):=by
    calc
    ∑p∈(Á 1 z).filter Ê,log (p:ℝ)≤∑p∈((Á 1 m).filter Ê∪(Ioc m (2*m)).filter Ê∪(if Odd z∧z.Prime then{z}else∅)),log (p:ℝ):=Ë mG fun p hp _=>by
     apply Ö;rw[Ğ,Ğ]at hp;rcases hp with(h1|h2)|h3;·exact_mod_cast(Ä.1 (Ã.1 h1).1).1
     ·exact_mod_cast(by have:=(Ċ.1 (Ã.1 h2).1).1;omega:1≤p)
     ·split_ifs at h3 with h;·rw[ϓ.1 h3];exact_mod_cast(by omega:1≤z)
      ·simp at h3
    _=(∑p∈(Á 1 m).filter Ê,log (p:ℝ))+(∑p∈(Ioc m (2*m)).filter Ê,log (p:ℝ))+(if Odd z∧z.Prime then log (z:ℝ)else 0):=by rw[Ŏ zW,Ŏ wU];congr 1;split_ifs<;>simp
   have EM:=ih m JV;have o7:=j3 m gD;have HG:(2*m:ℝ)≤(z:ℝ):=by exact_mod_cast(show 2*m≤z by omega)
   by_cases rK:Odd z∧z.Prime
   ·rw[ğ rK]at bT;have Ix:log (z:ℝ)≤0.8*(z:ℝ)+1:=by
     have:=Ò (show(0:ℝ)<0.8*(z:ℝ)by positivity);have he:log (0.8*(z:ℝ))=log (0.8:ℝ)+log (z:ℝ):=Χ (by norm_num) (by positivity);have J0:-1≤log (0.8:ℝ):=by
      have:=Ò (show(0:ℝ)<(10/8:ℝ)by norm_num);have fu:-log (0.8:ℝ)=log (10/8:ℝ):=by rw[show(0.8:ℝ)=(10/8:ℝ)⁻¹by norm_num,By];ring
      linarith
     linarith
    have Lb:(z:ℝ)=2*(m:ℝ)+1:=by
     have:z=2*m+1:=by rcases rK.1 with⟨k,hk⟩;omega
     exact_mod_cast this
    have Gm:(1:ℝ)≤ m:=by exact_mod_cast gD
    nlinarith
   ·rw[ĭ rK]at bT;have Gm:(0:ℝ)≤ m:=by positivity
    nlinarith
def Ü(h:ℕ→ℂ)(n:ℕ):ℂ:=∑d∈n.divisors,h d*(μ (n/d):ℂ)
lemma iP(h:ℕ→ℂ)(ei:h 1=1):Ü h 1=1:=by simp[Ü,ei]
lemma ej(h:ℕ→ℂ)(ei:h 1=1)(ů:∀m n,h (m*n)=h m*h n)(p:ℕ)(hp:p.Prime)(k:ℕ)(hk:1≤k):Ü h (p^k)=h (p^(k-1))*(h p-1):=by
 rw[Ü,Nat.divisors_prime_pow hp,Finset.sum_map];have gP:∑i∈ë (k+1),h (p^i)*(μ (p^k/p^i):ℂ)=h (p^k)*(μ 1:ℂ)+h (p^(k-1))*(μ p:ℂ):=by
  have ő:({k,k-1}:Ŭ ℕ)⊆ë (k+1):=by intro i hi;rw[â,ϓ]at hi;rw[Ħ];omega
  rw[←di ő]
  ·have d7:k≠k-1:=by omega
   rw[vi d7];have h1:p^k/p^k=1:=Ej (Ŋ hp.pos k);have h2:p^k/p^(k-1)=p:=by rw[Fc (by omega) hp.pos,show k-(k-1)=1 by omega,mo]
   rw[h1,h2]
  ·intro i hi J8;rw[Ħ]at hi;rw[â,ϓ]at J8;have II:2≤k-i:=by omega
   rw[Fc (by omega) hp.pos];have za:μ (p^(k-i))=0:=by rw[vB hp (by omega)];simp[show k-i≠1 by omega]
   simp[za]
 have h1:∑x∈ë (k+1),h (p^x)*(μ (p^k/p^x):ℂ)=h (p^k)*(μ 1:ℂ)+h (p^(k-1))*(μ p:ℂ):=gP;simp only[vs]at h1⊢;rw[h1,vD,vC hp];have yX:h (p^k)=h (p^(k-1))*h p:=by rw[←ů,←ql,aS hk]
 rw[yX];push_cast;ring
lemma dv(h:ℕ→ℂ)(ů:∀m n,h (m*n)=h m*h n){a b:ℕ}(d9:Ľ a b):Ü h (a*b)=Ü h a*Ü h b:=by
 simp only[Ü];rw[bl];simp_rw[Þ];rw[←Finset.sum_product'];have qg:∑x∈a.divisors×ˢb.divisors,h x.1*(μ (a/x.1):ℂ)*(h x.2*(μ (b/x.2):ℂ))=∑d∈(a*b).divisors,h d*(μ (a*b/d):ℂ):=by
  refine vj (fun x=>x.1*x.2) ?_ ?_ ?_ ?_;·intro x hx;rw[e6]at hx;exact ú.2 ⟨mul_dvd_mul (ú.1 hx.1).1 (ú.1 hx.2).1,kw (ú.1 hx.1).2 (ú.1 hx.2).2⟩
  ·intro x hx y hy pt;simp only[Ϸ,e6]at hx hy;have h1:x.1=y.1:=by have A5:x.1∣a:=(ú.1 hx.1).1;have Et:y.1∣a:=(ú.1 hy.1).1;have xu:x.2∣b:=(ú.1 hx.2).1;have Fx:y.2∣b:=(ú.1 hy.2).1;have GW:Ľ x.1 y.2:=d9.coprime_dvd_left A5|>.coprime_dvd_right Fx;have GV:Ľ y.1 x.2:=d9.coprime_dvd_left Et|>.coprime_dvd_right xu;have nU:x.1∣y.1:=GW.dvd_of_dvd_mul_right ⟨x.2,pt.symm⟩;have zZ:y.1∣x.1:=GV.dvd_of_dvd_mul_right ⟨y.2,pt⟩;exact gT nU zZ
   have h2:x.2=y.2:=by have A5:x.1≠0:=i8 (ú.1 hx.1).2 (ú.1 hx.1).1;dsimp only at pt;rw[h1]at pt;exact l5 (h1▸A5) pt
   exact Prod.ext h1 h2
  ·intro d hd;rcases ú.1 hd with⟨c0,DD⟩;have mc:a≠0:=left_ne_zero_of_mul DD;have Bh:b≠0:=right_ne_zero_of_mul DD;refine⟨(jg d a,jg d b),e6.2 ⟨ú.2 ⟨bc d a,mc⟩,ú.2 ⟨bc d b,Bh⟩⟩,?_⟩;exact(H7 d d9).symm.trans (Nat.gcd_eq_left c0)
  ·intro x hx;rw[e6]at hx;have A5:x.1∣a:=(ú.1 hx.1).1;have xu:x.2∣b:=(ú.1 hx.2).1;have lI:a*b/(x.1*x.2)=(a/x.1)*(b/x.2):=Nat.mul_div_mul_comm A5 xu;have Du:Ľ (a/x.1) (b/x.2):=(d9.coprime_dvd_left (vh A5)).coprime_dvd_right (vh xu);rw[ů,lI,vE.map_mul_of_coprime Du];push_cast;ring
 exact qg.symm
lemma f'(h:ℕ→ℂ)(n:ℕ)(hn:1≤n):∑d∈n.divisors,Ü h d=h n:=by
 have h1:∑d∈n.divisors,Ü h d=∑k∈n.divisors,h k*∑m∈(n/k).divisors,(μ m:ℂ):=by
  simp only[Ü];have Ca:∑d∈n.divisors,∑k∈d.divisors,h k*(μ (d/k):ℂ)=∑k∈n.divisors,∑m∈(n/k).divisors,h k*(μ m:ℂ):=by
   rw[fF,fF];refine vj (fun x=>⟨x.2,x.1/x.2⟩) ?_ ?_ ?_ ?_
   ·intro x hx;rw[ϔ]at hx⊢;have mN:=ú.1 hx.1;have sM:=ú.1 hx.2;have uw:x.1/x.2∣n/x.2:=by
     rcases mN.1 with⟨c,hc⟩;refine⟨c,?_⟩;have qV:0<x.2:=Ρ (i8 sM.2 sM.1);have h1:x.2*(x.1/x.2*c)=x.2*(n/x.2):=by rw[←ķ,ÿ sM.1,←hc,ÿ (Ef sM.1 mN.1)]
     exact(l5 qV.ne' h1).symm
    refine⟨ú.2 ⟨Ef sM.1 mN.1,mN.2⟩,ú.2 ⟨uw,?_⟩⟩;have qV:x.2≠0:=i8 sM.2 sM.1;exact(cv (Ī (by omega) (Ef sM.1 mN.1)) (Ρ qV)).ne'
   ·intro x hx y hy pt;simp only[Ϸ,ϔ]at hx hy;have h2:x.2=y.2:=dp vd pt;have h1:x.1/x.2=y.1/y.2:=by simpa[h2]using dp Sigma.snd pt
    have Gy:x.2∣x.1:=(ú.1 hx.2).1;have Gx:y.2∣y.1:=(ú.1 hy.2).1;have GI:x.1=y.1:=by rw[←ÿ Gy,←ÿ Gx,h1,h2]
    exact Sigma.ext GI (heq_of_eq h2)
   ·intro y hy;simp only[Ϸ,ϔ]at hy;have CQ:y.1∣n:=(ú.1 hy.1).1;have Ct:y.2∣n/y.1:=(ú.1 hy.2).1;have qV:0<y.1:=aV CQ (by omega);have vm:0<y.2:=aV Ct (cv (Ī (by omega) CQ) qV);refine⟨⟨y.1*y.2,y.1⟩,ϔ.2 ⟨ú.2 ⟨?_,by omega⟩,ú.2 ⟨bB y.1 y.2,(ab qV vm).ne'⟩⟩,?_⟩;·rcases Ct with⟨c,hc⟩;refine⟨c,?_⟩;have:=ÿ CQ;rw[hc]at this;linarith
    ·simp[Ϛ y.2 qV]
   ·intro x _;rfl
  rw[Ca];refine Ì rfl fun k _=>(Þ _ _ _).symm
 rw[h1];rw[pk n];·rw[Ej (by omega)];simp
 ·intro k hk CQ;have sM:k∣n:=(ú.1 hk).1;have ET:1<n/k:=by have qV:0<k:=aV sM (by omega);have kc:k<n:=ed (Ī (by omega) sM) CQ;have ů:k*(n/k)=n:=ÿ sM;nlinarith
  have za:∑m∈(n/k).divisors,(μ m:ℤ)=0:=by
   have h:=vA;have kZ:=congr_fun (Eg DFunLike.coe h) (n/k);simp only[vz,vy,vt,vx,show n/k≠1 by omega,f8]at kZ;have gP:∑x∈(n/k).divisorsAntidiagonal,μ x.1*↑(if x.2=0 then(0:ℕ)else 1)=∑m∈(n/k).divisors,μ m:=by
    rw[←Nat.sum_divisorsAntidiagonal (f:=fun a _=>μ a)];refine Ì rfl fun x hx=>?_;have xu:x.2≠0:=by intro h0;have:=(Nat.mem_divisorsAntidiagonal.1 hx).1;rw[h0,Ϲ]at this;omega
    simp[xu]
   rw[←gP];exact kZ
  have ζ:(∑m∈(n/k).divisors,(μ m:ℂ))=((∑m∈(n/k).divisors,(μ m:ℤ):ℤ):ℂ):=by push_cast;rfl
  rw[ζ,za,BC,Ϲ]
 ·intro h;exact absurd (ú.2 ⟨K2,by omega⟩) h
lemma bI(h:ℕ→ℂ)(N:ℕ):∑n∈Á 1 N,h n=∑d∈Á 1 N,Ü h d*((N/d:ℕ):ℂ):=by
 have h1:∑n∈Á 1 N,h n=∑n∈Á 1 N,∑d∈n.divisors,Ü h d:=Ì rfl fun n hn=>(f' h n (Ä.1 hn).1).symm;rw[h1];have fP:∑n∈Á 1 N,∑d∈n.divisors,Ü h d=∑d∈Á 1 N,∑n∈(Á 1 N).filter (fun n=>d∣n),Ü h d:=by
  have hL:∑n∈Á 1 N,∑d∈n.divisors,Ü h d=∑n∈Á 1 N,∑d∈Á 1 N,if d∣n then Ü h d else 0:=by
   refine Ì rfl fun n hn=>?_;have aI:1≤n:=(Ä.1 hn).1;have mh:n≤N:=(Ä.1 hn).2;have ő:n.divisors⊆Á 1 N:=fun d hd=>by rcases ú.1 hd with⟨mN,b6⟩;exact Ä.2 ⟨aV mN (by omega),Ř (Ī (by omega) mN) mh⟩
   rw[←di ő];·refine Ì rfl fun d hd=>by rw[ğ (ú.1 hd).1]
   ·intro d _ Kg;have dU:¬d∣n:=fun h=>Kg (ú.2 ⟨h,by omega⟩);rw[ĭ dU]
  rw[hL,Ι];refine Ì rfl fun d _=>by rw[Ě]
 rw[fP];refine Ì rfl fun d hd=>?_;rw[ĥ,ś,Ş];congr 1;have oX:0<d:=(Ä.1 hd).1;have bJ:((Á 1 N).filter (fun n=>d∣n)).card=N/d:=by
  have ũ:(Á 1 N).filter (fun n=>d∣n)=(Á 1 (N/d)).image (fun k=>d*k):=by
   ext n;simp only[Ã,Ä,bn];constructor;·rintro⟨⟨aI,mh⟩,k,rfl⟩;exact⟨k,⟨Nat.pos_of_mul_pos_left (by omega:0<d*k),(aW oX).2 (by linarith)⟩,rfl⟩
   ·rintro⟨k,⟨iY,GA⟩,rfl⟩;exact⟨⟨ab oX iY,by have:=(aW oX).1 GA;linarith⟩,bB d k⟩
  rw[ũ,kT _ (fun a b je=>l5 oX.ne' je),Ω];exact Đ _ _
 exact_mod_cast bJ
lemma fa(h:ℕ→ℂ)(ei:h 1=1)(ů:∀m n,h (m*n)=h m*h n)(hb:∀n,‖h n‖≤1)(N:ℕ):∑m∈Á 1 N,‖Ü h m‖/(m:ℝ)≤Â (2+∑p∈(Á 1 N).filter Ê,‖1-h p‖/(p:ℝ)):=by
 set P:=(Á 1 N).filter Ê;set K:=N+1;let mA:ℕ→(P→Fin K):=fun m p=>⟨min (m.factorization p.1) (K-1),by omega⟩;have j':∀m∈Á 1 N,∏p:P,(p.1:ℕ)^(mA m p).1=m:=by
  intro m hm;have gD:1≤ m:=(Ä.1 hm).1;have Gl:m≤N:=(Ä.1 hm).2;have wF:∀p:P,m.factorization p.1≤K-1:=fun p=>by have hp:p.1.Prime:=(Ã.1 p.2).2;have ID:m.factorization p.1≤ m:=Ř (my hp.one_lt).le (Ī (by omega) (ł m p.1));omega
  have ũ:∏p:P,(p.1:ℕ)^(mA m p).1=∏p∈P,p^m.factorization p:=by rw[←Finset.prod_coe_sort P (fun p=>p^m.factorization p)];refine ai rfl fun p _=>by simp[mA,Nat.min_eq_left (wF p)]
  rw[ũ];have ő:m.primeFactors⊆P:=fun p hp=>by have fd:=Ú hp;have c0:=ò hp;exact Ã.2 ⟨Ä.2 ⟨fd.pos,Ř (Ī (by omega) c0) Gl⟩,fd⟩
  rw[←Finset.prod_subset ő];·have fR:=aT (by omega:m≠0);rw[ey,κ]at fR;exact fR
  ·intro p _ F8;have h0:m.factorization p=0:=Finsupp.notMem_support_iff.1 (by rwa[κ]);rw[h0,xh]
 have tT:xo mA (Á 1 N):=fun a ha b hb je=>by rw[←j' a ha,←j' b hb,je]
 have wC:∀m∈Á 1 N,‖Ü h m‖/(m:ℝ)≤∏p:P,(if(mA m p).1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^(mA m p).1):=by
  intro m hm;have dT:Ü h (∏p:P,p.1^(mA m p).1)=∏p:P,Ü h (p.1^(mA m p).1):=by
   have d9:Pairwise fun a b:P=>Ľ (a.1^(mA m a).1) (b.1^(mA m b).1):=by intro a b je;have d7:a.1≠b.1:=fun ũ=>je (Subtype.ext ũ);exact((Nat.coprime_primes (Ã.1 a.2).2 (Ã.1 b.2).2).2 d7).pow _ _
   have GC:∀s:Ŭ P,Ü h (∏p∈s,p.1^(mA m p).1)=∏p∈s,Ü h (p.1^(mA m p).1):=by intro s;induction s using ao with|empty=>simp[iP h ei]|@insert q s hq ih=>rw[Ŵ hq,Ŵ hq,←ih];refine dv h ů (H6 fun r hr=>?_);exact d9 (fun ũ=>hq (ũ▸hr))
   exact GC Finset.univ
  conv_lhs=>rw[←j' m hm,dT,eR,aF,←Finset.prod_div_distrib]
  refine ŉ (fun p _=>by positivity) fun p _=>?_;by_cases hk:(mA m p).1=0;·rw[hk,xh,iP h ei,ef,Ţ,Bv,ğ rfl]
  ·rw[ĭ hk];have iY:1≤(mA m p).1:=by omega
   have fd:p.1.Prime:=(Ã.1 p.2).2;rw[ej h ei ů p.1 fd (mA m p).1 iY,ä,KW];have h1:‖h (p.1^((mA m p).1-1))‖≤1:=hb _;have h2:‖h (p.1^((mA m p).1-1))‖*‖1-h p.1‖≤‖1-h p.1‖:=by nlinarith[Û (1-h p.1)]
   push_cast;gcongr
 have j7:∑m∈Á 1 N,‖Ü h m‖/(m:ℝ)≤∑a:P→Fin K,∏p:P,(if(a p).1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^(a p).1):=by
  calc∑m∈Á 1 N,‖Ü h m‖/(m:ℝ)≤∑m∈Á 1 N,∏p:P,(if(mA m p).1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^(mA m p).1):=Ð wC
  _=∑a∈(Á 1 N).image mA,∏p:P,(if(a p).1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^(a p).1):=by rw[bm (fun x hx y hy pt=>tT hx hy pt)]
  _≤∑a:P→Fin K,∏p:P,(if(a p).1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^(a p).1):=Finset.sum_le_univ_sum_of_nonneg fun a=>cX fun p _=>by split_ifs<;>positivity
 have FS:(∑a:P→Fin K,∏p:P,(if(a p).1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^(a p).1))=∏p:P,∑k:Fin K,(if k.1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^k.1):=(Fintype.prod_sum (fun(p:P)(k:Fin K)=>if k.1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^k.1)).symm;rw[FS]at j7;refine j7.trans ?_;have vY:∀p:P,∑k:Fin K,(if k.1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^k.1)≤Â (‖1-h p.1‖/(p.1:ℝ)+2/((p.1:ℝ)*((p.1:ℝ)-1))):=by
  intro p;have fd:p.1.Prime:=(Ã.1 p.2).2;have iA:(2:ℝ)≤p.1:=by exact_mod_cast fd.two_le
  have h1:∑k:Fin K,(if k.1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^k.1)=∑k∈ë K,(if k=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^k):=Fin.sum_univ_eq_sum_range (fun k:ℕ=>if k=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^k) K;rw[h1,bG];simp only[ite_true,l8,f8];have cm:∑k∈ë N,‖1-h p.1‖/(p.1:ℝ)^(k+1)≤‖1-h p.1‖/((p.1:ℝ)-1):=by
   have cl:∀k∈ë N,‖1-h p.1‖/(p.1:ℝ)^(k+1)=(‖1-h p.1‖/(p.1:ℝ))*((1/(p.1:ℝ))^k):=by intro k _;rw[kL,ϴ,KY];ring
   rw[Ì rfl cl,←Þ];have hr:(1/(p.1:ℝ))≠1:=by
    intro ũ;have:(1:ℝ)=(p.1:ℝ):=by field_simp at ũ;linarith
    linarith
   rw[gZ hr];have iB:(1:ℝ)-1/(p.1:ℝ)=((p.1:ℝ)-1)/(p.1:ℝ):=by field_simp
   have ml:((1/(p.1:ℝ))^N-1)/(1/(p.1:ℝ)-1)≤1/(1-1/(p.1:ℝ)):=by
    have ũ:((1/(p.1:ℝ))^N-1)/(1/(p.1:ℝ)-1)=(1-(1/(p.1:ℝ))^N)/(1-1/(p.1:ℝ)):=by rw[←kv];congr 1<;>ring
    rw[ũ];have pK:0<1-1/(p.1:ℝ):=by rw[iB];exact Ϫ (by linarith) (by linarith)
    have gh:0≤(1/(p.1:ℝ))^N:=by positivity
    gcongr;linarith
   calc(‖1-h p.1‖/(p.1:ℝ))*(((1/(p.1:ℝ))^N-1)/(1/(p.1:ℝ)-1))≤(‖1-h p.1‖/(p.1:ℝ))*(1/(1-1/(p.1:ℝ))):=by gcongr
   _=‖1-h p.1‖/((p.1:ℝ)-1):=by rw[iB];field_simp
  have Ε:‖1-h p.1‖/((p.1:ℝ)-1)=‖1-h p.1‖/(p.1:ℝ)+‖1-h p.1‖/((p.1:ℝ)*((p.1:ℝ)-1)):=by
   have xD:(p.1:ℝ)≠0:=by linarith
   have l':(p.1:ℝ)-1≠0:=by linarith
   field_simp;ring
  have Gb:‖1-h p.1‖≤2:=(ap _ _).trans (by rw[ef];linarith[hb p.1]);have EI:1+∑k∈ë N,‖1-h p.1‖/(p.1:ℝ)^(k+1)≤1+(‖1-h p.1‖/(p.1:ℝ)+2/((p.1:ℝ)*((p.1:ℝ)-1))):=by
   have:‖1-h p.1‖/((p.1:ℝ)*((p.1:ℝ)-1))≤2/((p.1:ℝ)*((p.1:ℝ)-1)):=by
    have:0<(p.1:ℝ)*((p.1:ℝ)-1):=by nlinarith
    gcongr
   linarith
  have iu:=Õ (‖1-h p.1‖/(p.1:ℝ)+2/((p.1:ℝ)*((p.1:ℝ)-1)));linarith
 calc∏p:P,∑k:Fin K,(if k.1=0 then(1:ℝ)else‖1-h p.1‖/(p.1:ℝ)^k.1)≤∏p:P,Â (‖1-h p.1‖/(p.1:ℝ)+2/((p.1:ℝ)*((p.1:ℝ)-1))):=ŉ (fun p _=>ó fun _ _=>by split_ifs<;>positivity) fun p _=>vY p
 _=Â (∑p∈P,(‖1-h p‖/(p:ℝ)+2/((p:ℝ)*((p:ℝ)-1)))):=by rw[←aw,←Finset.sum_coe_sort P]
 _≤Â (2+∑p∈P,‖1-h p‖/(p:ℝ)):=by
  apply î.2;rw[Ā];have kC:∑p∈P,(2:ℝ)/((p:ℝ)*((p:ℝ)-1))≤2:=by
   have ő:P⊆Á 2 N:=fun p hp=>Ä.2 ⟨(Ã.1 hp).2.two_le,(Ä.1 (Ã.1 hp).1).2⟩;calc
   ∑p∈P,(2:ℝ)/((p:ℝ)*((p:ℝ)-1))≤∑n∈Á 2 N,(2:ℝ)/((n:ℝ)*((n:ℝ)-1)):=Ë ő fun n hn _=>by
    have lz:(2:ℝ)≤n:=by exact_mod_cast(Ä.1 hn).1
    have:0<(n:ℝ)*((n:ℝ)-1):=by nlinarith
    positivity
   _=2*∑n∈Á 2 N,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
    rw[Þ];refine Ì rfl fun n hn=>?_;have lz:2≤n:=(Ä.1 hn).1;have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by exact_mod_cast Ź (by omega:1≤n)
    rw[ζ];have b6:(n:ℝ)≠0:=by exact_mod_cast(by omega:n≠0)
    have aI:(n:ℝ)-1≠0:=by
     have:(2:ℝ)≤n:=by exact_mod_cast lz
     linarith
    field_simp;ring
   _≤2*1:=by
    gcongr;by_cases vn:2≤N
    ·have gc:∀m:ℕ,2≤ m→∑n∈Á 2 m,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))=1-1/(m:ℝ):=by
      intro m hm;induction m,hm using bE with
      |base=>norm_num
      |succ k hk ih=>
       have cA:Á 2 (k+1)=insert (k+1) (Á 2 k):=by ext x;simp only[Ä,â];omega
       rw[cA,å (by simp),ih,Đ];ring
     rw[gc N vn];linarith[show(0:ℝ)≤1/(N:ℝ)by positivity]
    ·rw[qu (by omega),ž];norm_num
   _=2:=Ō 2
  linarith
lemma er(h:ℕ→ℂ)(ei:h 1=1)(ů:∀m n,h (m*n)=h m*h n)(hb:∀n,‖h n‖≤1){p k:ℕ}(hp:p.Prime)(hk:1≤k):‖Ü h (p^k)‖≤2:=by
 rw[ej h ei ů p hp k hk,ä];have h1:‖h (p^(k-1))‖≤1:=hb _;have h2:‖h p-1‖≤2:=by
  calc‖h p-1‖≤‖h p‖+‖(1:ℂ)‖:=ap _ _
  _≤1+1:=ώ (hb p) (by simp)
  _=2:=by norm_num
 nlinarith[Û (h (p^(k-1))),Û (h p-1)]
lemma d4{x:ℝ}(hx:1≤x):À x≤4*x^(1/4:ℝ):=by
 have kY:0<x:=by linarith
 have h1:À (x^(1/4:ℝ))≤x^(1/4:ℝ):=by have:=Õ (À (x^(1/4:ℝ)));rw[ĕ (ü kY _)]at this;linarith
 rw[bY kY]at h1;linarith
lemma fo(z:ℕ):∑p∈(Á 1 z).filter Ê,∑k∈(Á 1 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)≤35*(z:ℝ):=by
 by_cases hz:z≤1
 ·have i0:(Á 1 z).filter Ê=∅:=by rw[e8];intro p hp fd;have:=(Ä.1 hp).2;have:=fd.two_le;omega
  rw[i0,ž];positivity
 ·push_neg at hz;have Fw:(1:ℝ)≤(z:ℝ):=by exact_mod_cast(by omega:1≤z)
  have H_:(0:ℝ)<(z:ℝ):=by linarith
  have Ε:∀p∈(Á 1 z).filter Ê,∑k∈(Á 1 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)≤À (p:ℝ)+∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ):=by
   intro p hp;have EA:p≤z:=(Ä.1 (Ã.1 hp).1).2;have ő:(Á 1 z).filter (fun k=>p^k≤z)⊆insert 1 ((Á 2 z).filter (fun k=>p^k≤z)):=by
    intro k hk;simp only[Ã,Ä,â]at hk⊢;rcases gs hk.1.1 with rfl|uf;·left;rfl
    ·right;exact⟨⟨uf,hk.1.2⟩,hk.2⟩
   calc
   ∑k∈(Á 1 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)≤∑k∈insert 1 ((Á 2 z).filter (fun k=>p^k≤z)),(k:ℝ)*À (p:ℝ):=Ë ő fun k _ _=>by
    have fd:=(Ã.1 hp).2;have l':(1:ℝ)≤p:=by exact_mod_cast fd.one_lt.le
    exact š (ß k) (Ö l')
   _=À (p:ℝ)+∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ):=by rw[å (by simp)];simp
  calc∑p∈(Á 1 z).filter Ê,∑k∈(Á 1 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)≤∑p∈(Á 1 z).filter Ê,(À (p:ℝ)+∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)):=Ð Ε
  _=(∑p∈(Á 1 z).filter Ê,À (p:ℝ))+∑p∈(Á 1 z).filter Ê,∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ):=Ā
  _≤3*(z:ℝ)+32*(z:ℝ):=by
   apply ώ (mZ z);have eH:∀p∈(Á 1 z).filter Ê,p∉Á 1 (c3 z)→∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)=0:=by intro p hp bh;rw[jh];intro k hk;exfalso;have uf:2≤k:=(Ä.1 (Ã.1 hk).1).1;have yX:p^k≤z:=(Ã.1 hk).2;have l':1≤p:=(Ä.1 (Ã.1 hp).1).1;have FQ:p*p≤z:=Ř (by rw[←sq];exact bb l' uf) yX;have FW:p≤c3 z:=Fd.2 FQ;exact bh (Ä.2 ⟨l',FW⟩)
   have vV:((Á 1 z).filter Ê).filter (fun p=>p∈Á 1 (c3 z))⊆Á 1 (c3 z):=fun p hp=>(Ã.1 hp).2;have c9:∑p∈(Á 1 z).filter Ê,∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)=∑p∈((Á 1 z).filter Ê).filter (fun p=>p∈Á 1 (c3 z)),∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ):=by symm;exact di (ϕ _ _) fun p hp bh=>eH p hp (fun cZ=>bh (Ã.2 ⟨hp,cZ⟩))
   rw[c9];have kh:∀p∈((Á 1 z).filter Ê).filter (fun p=>p∈Á 1 (c3 z)),∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)≤2*(À (z:ℝ))^2:=by
    intro p hp;have fd:p.Prime:=(Ã.1 (Ã.1 hp).1).2;have iA:2≤p:=fd.two_le;have cl:∀k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)≤À (z:ℝ):=by
     intro k hk;have yX:((p^k:ℕ):ℝ)≤(z:ℝ):=by exact_mod_cast(Ã.1 hk).2
     have FX:(0:ℝ)<((p^k:ℕ):ℝ):=by positivity
     calc(k:ℝ)*À (p:ℝ)=À (((p^k:ℕ):ℝ)):=by rw[Ĺ,ı]
     _≤À (z:ℝ):=Ï FX yX
    have bJ:(((Á 2 z).filter (fun k=>p^k≤z)).card:ℝ)≤2*À (z:ℝ):=by
     have BU:(Á 2 z).filter (fun k=>p^k≤z)⊆Á 1 ⌊2*À (z:ℝ)⌋₊:=by
      intro k hk;have iY:1≤k:=by have:=(Ä.1 (Ã.1 hk).1).1;omega
      have E9:(2:ℝ)^k≤(z:ℝ):=by have h1:2^k≤p^k:=e0 iA k;exact_mod_cast Ř h1 (Ã.1 hk).2
      have Gq:(k:ℝ)*À 2≤À (z:ℝ):=by rw[←ı];exact Ï (by positivity) E9
      have dX:(1/2:ℝ)≤À 2:=by linarith[j0]
      have wu:(k:ℝ)≤2*À (z:ℝ):=by nlinarith
      exact Ä.2 ⟨iY,(ş (by positivity)).2 wu⟩
     have GW:((Á 2 z).filter (fun k=>p^k≤z)).card≤⌊2*À (z:ℝ)⌋₊:=by have:=Ť BU;simpa[Ω]using this
     exact(Ņ.2 GW).trans (í (by positivity))
    calc∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)≤∑_k∈(Á 2 z).filter (fun k=>p^k≤z),À (z:ℝ):=Ð cl
    _=(((Á 2 z).filter (fun k=>p^k≤z)).card:ℝ)*À (z:ℝ):=by rw[ĥ,ś]
    _≤(2*À (z:ℝ))*À (z:ℝ):=Ñ bJ (Ö Fw)
    _=2*(À (z:ℝ))^2:=by ring
   have EW:((((Á 1 z).filter Ê).filter (fun p=>p∈Á 1 (c3 z))).card:ℝ)≤Æ (z:ℝ):=by
    have hc:=Ť vV;simp only[Ω,Đ]at hc;have ge:((c3 z:ℕ):ℝ)≤Æ (z:ℝ):=by rw[g0 (ß _) (ß _),sq];exact_mod_cast sC z
    exact(Ņ.2 hc).trans ge
   have oJ:=d4 Fw;have wl:(À (z:ℝ))^2≤16*Æ (z:ℝ):=by
    have Iq:((z:ℝ)^(1/4:ℝ))^2=Æ (z:ℝ):=by rw[ŭ,←χ,←Ϡ H_.le];norm_num
    have gh:0≤À (z:ℝ):=Ö Fw;nlinarith[Ĉ (4*(z:ℝ)^(1/4:ℝ)-À (z:ℝ))]
   calc∑p∈((Á 1 z).filter Ê).filter (fun p=>p∈Á 1 (c3 z)),∑k∈(Á 2 z).filter (fun k=>p^k≤z),(k:ℝ)*À (p:ℝ)≤∑_p∈((Á 1 z).filter Ê).filter (fun p=>p∈Á 1 (c3 z)),(2*(À (z:ℝ))^2):=Ð kh
   _=((((Á 1 z).filter Ê).filter (fun p=>p∈Á 1 (c3 z))).card:ℝ)*(2*(À (z:ℝ))^2):=by rw[ĥ,ś]
   _≤Æ (z:ℝ)*(2*(16*Æ (z:ℝ))):=by gcongr
   _=32*(Æ (z:ℝ)*Æ (z:ℝ)):=by ring
   _=32*(z:ℝ):=by rw[Μ H_.le]
  _=35*(z:ℝ):=by ring
lemma e'(h:ℕ→ℂ)(ei:h 1=1)(ů:∀m n,h (m*n)=h m*h n)(hb:∀n,‖h n‖≤1)(N:ℕ):∑d∈Á 1 N,‖Ü h d‖*À (d:ℝ)≤70*(N:ℝ)*∑m∈Á 1 N,‖Ü h m‖/(m:ℝ):=by
 have zj:∀d∈Á 1 N,‖Ü h d‖*À (d:ℝ)=∑p∈d.primeFactors,‖Ü h (p^d.factorization p)‖*‖Ü h (d/p^d.factorization p)‖*((d.factorization p:ℝ)*À (p:ℝ)):=by
  intro d hd;have oX:d≠0:=by have:=(Ä.1 hd).1;omega
  have fR:d=∏p∈d.primeFactors,p^d.factorization p:=(aT oX).symm;have d8:À (d:ℝ)=∑p∈d.primeFactors,(d.factorization p:ℝ)*À (p:ℝ):=by
   conv_lhs=>rw[fR]
   rw[aF,bZ];·refine Ì rfl fun p _=>by rw[Ĺ,ı]
   ·intro p hp;have fd:=Ú hp;exact_mod_cast b0 _ fd.ne_zero
  rw[d8,Þ];refine Ì rfl fun p hp=>?_;have fd:p.Prime:=Ú hp;have c0:p^d.factorization p∣d:=ł d p;have d9:Ľ (p^d.factorization p) (d/p^d.factorization p):=(Nat.coprime_ordCompl fd oX).pow_left _;have y':d=p^d.factorization p*(d/p^d.factorization p):=(ÿ c0).symm;have hg:Ü h d=Ü h (p^d.factorization p)*Ü h (d/p^d.factorization p):=by
   conv_lhs=>rw[y']
   exact dv h ů d9
  rw[hg,ä]
 rw[Ì rfl zj];have j7:∑d∈Á 1 N,∑p∈d.primeFactors,‖Ü h (p^d.factorization p)‖*‖Ü h (d/p^d.factorization p)‖*((d.factorization p:ℝ)*À (p:ℝ))≤∑m∈Á 1 N,‖Ü h m‖*∑p∈(Á 1 (N/m)).filter Ê,∑k∈(Á 1 (N/m)).filter (fun k=>p^k≤N/m),2*((k:ℝ)*À (p:ℝ)):=by
  let SL:=(Á 1 N).sigma (fun d=>d.primeFactors);let SR:=(Á 1 N).sigma (fun m=>((Á 1 (N/m)).filter Ê).sigma (fun p=>(Á 1 (N/m)).filter (fun k=>p^k≤N/m)));have w6:∑d∈Á 1 N,∑p∈d.primeFactors,‖Ü h (p^d.factorization p)‖*‖Ü h (d/p^d.factorization p)‖*((d.factorization p:ℝ)*À (p:ℝ))=∑x∈SL,‖Ü h (x.2^x.1.factorization x.2)‖*‖Ü h (x.1/x.2^x.1.factorization x.2)‖*((x.1.factorization x.2:ℝ)*À (x.2:ℝ)):=fF (Á 1 N) (fun d=>d.primeFactors) (fun d p=>‖Ü h (p^d.factorization p)‖*‖Ü h (d/p^d.factorization p)‖*((d.factorization p:ℝ)*À (p:ℝ)));rw[w6];have w4:∑m∈Á 1 N,‖Ü h m‖*∑p∈(Á 1 (N/m)).filter Ê,∑k∈(Á 1 (N/m)).filter (fun k=>p^k≤N/m),2*((k:ℝ)*À (p:ℝ))=∑x∈SR,‖Ü h x.1‖*(2*((x.2.2:ℝ)*À (x.2.1:ℝ))):=by simp only[SR,fF,Þ]
  rw[w4];let f:(Σ_:ℕ,ℕ)→(Σ_:ℕ,Σ_:ℕ,ℕ):=fun x=>⟨x.1/x.2^x.1.factorization x.2,⟨x.2,x.1.factorization x.2⟩⟩;have wI:∀x∈SL,f x∈SR:=by
   intro x hx;rcases ϔ.1 hx with⟨hd,hp⟩;have nU:1≤x.1:=(Ä.1 hd).1;have EU:x.1≤N:=(Ä.1 hd).2;have fd:x.2.Prime:=Ú hp;have iY:1≤x.1.factorization x.2:=iK fd (by omega) (ò hp);have c0:x.2^x.1.factorization x.2∣x.1:=ł x.1 x.2;have t3:x.1/x.2^x.1.factorization x.2*x.2^x.1.factorization x.2=x.1:=kz c0;have gD:1≤x.1/x.2^x.1.factorization x.2:=by rw[Nat.succ_le_iff,Nat.pos_iff_ne_zero];intro h0;rw[h0,ϸ]at t3;omega
   have Gl:x.1/x.2^x.1.factorization x.2≤N:=Ř (Nat.div_le_self _ _) EU;have pM:x.2^x.1.factorization x.2≤N/(x.1/x.2^x.1.factorization x.2):=(aW gD).2 (by rw[Ş,t3];exact EU);have ov:x.2≤N/(x.1/x.2^x.1.factorization x.2):=Ř (le_self_pow₀ fd.one_lt.le (by omega)) pM;have mJ:x.1.factorization x.2≤N/(x.1/x.2^x.1.factorization x.2):=Ř (Ř (my fd.one_lt).le pM) aA;refine ϔ.2 ⟨Ä.2 ⟨gD,Gl⟩,?_⟩;refine ϔ.2 ⟨Ã.2 ⟨Ä.2 ⟨fd.one_lt.le,ov⟩,fd⟩,?_⟩;exact Ã.2 ⟨Ä.2 ⟨iY,mJ⟩,pM⟩
  have zI:∀x∈SL,∀y∈SL,f x=f y→x=y:=by
   intro x hx y hy pt;have oA:x.1/x.2^x.1.factorization x.2=y.1/y.2^y.1.factorization y.2:=dp vd pt;have ya:(⟨x.2,x.1.factorization x.2⟩:Σ_:ℕ,ℕ)=⟨y.2,y.1.factorization y.2⟩:=by have:=eq_of_heq (rk.1 pt).2;exact this
   have tX:x.2=y.2:=dp vd ya;have gE:x.1.factorization x.2=y.1.factorization y.2:=by exact eq_of_heq (rk.1 ya).2
   have nU:x.1=x.1/x.2^x.1.factorization x.2*x.2^x.1.factorization x.2:=(kz (ł x.1 x.2)).symm;have zZ:y.1=y.1/y.2^y.1.factorization y.2*y.2^y.1.factorization y.2:=(kz (ł y.1 y.2)).symm;have xW:x.1=y.1:=by rw[nU,zZ,oA,gE,tX]
   cases x;cases y;simp only at xW tX;subst xW;subst tX;rfl
  have p1:∀x∈SL,‖Ü h (x.2^x.1.factorization x.2)‖*‖Ü h (x.1/x.2^x.1.factorization x.2)‖*((x.1.factorization x.2:ℝ)*À (x.2:ℝ))≤‖Ü h (f x).1‖*(2*(((f x).2.2:ℝ)*À ((f x).2.1:ℝ))):=by
   intro x hx;rcases ϔ.1 hx with⟨hd,hp⟩;have nU:1≤x.1:=(Ä.1 hd).1;have fd:x.2.Prime:=Ú hp;have iY:1≤x.1.factorization x.2:=iK fd (by omega) (ò hp);have J':‖Ü h (x.2^x.1.factorization x.2)‖≤2:=er h ei ů hb fd iY;have xM:0≤À (x.2:ℝ):=Ö (by exact_mod_cast fd.one_lt.le);have gh:0≤‖Ü h (x.1/x.2^x.1.factorization x.2)‖*((x.1.factorization x.2:ℝ)*À (x.2:ℝ)):=by positivity
   dsimp only[f];calc‖Ü h (x.2^x.1.factorization x.2)‖*‖Ü h (x.1/x.2^x.1.factorization x.2)‖*((x.1.factorization x.2:ℝ)*À (x.2:ℝ))=‖Ü h (x.2^x.1.factorization x.2)‖*(‖Ü h (x.1/x.2^x.1.factorization x.2)‖*((x.1.factorization x.2:ℝ)*À (x.2:ℝ))):=by ring
   _≤2*(‖Ü h (x.1/x.2^x.1.factorization x.2)‖*((x.1.factorization x.2:ℝ)*À (x.2:ℝ))):=Ñ J' gh
   _=‖Ü h (x.1/x.2^x.1.factorization x.2)‖*(2*((x.1.factorization x.2:ℝ)*À (x.2:ℝ))):=by ring
  calc∑x∈SL,‖Ü h (x.2^x.1.factorization x.2)‖*‖Ü h (x.1/x.2^x.1.factorization x.2)‖*((x.1.factorization x.2:ℝ)*À (x.2:ℝ))≤∑x∈SL,‖Ü h (f x).1‖*(2*(((f x).2.2:ℝ)*À ((f x).2.1:ℝ))):=Ð p1
  _=∑y∈SL.image f,‖Ü h y.1‖*(2*((y.2.2:ℝ)*À (y.2.1:ℝ))):=(bm (f:=fun y:(Σ_:ℕ,Σ_:ℕ,ℕ)=>‖Ü h y.1‖*(2*((y.2.2:ℝ)*À (y.2.1:ℝ)))) zI).symm
  _≤∑y∈SR,‖Ü h y.1‖*(2*((y.2.2:ℝ)*À (y.2.1:ℝ))):=Ë (Finset.image_subset_iff.2 wI) fun y hy _=>by rcases ϔ.1 hy with⟨_,Fx⟩;rcases ϔ.1 Fx with⟨hp,_⟩;have fd:y.2.1.Prime:=(Ã.1 hp).2;have xM:0≤À (y.2.1:ℝ):=Ö (by exact_mod_cast fd.one_lt.le);positivity
 refine j7.trans ?_;calc
 ∑m∈Á 1 N,‖Ü h m‖*∑p∈(Á 1 (N/m)).filter Ê,∑k∈(Á 1 (N/m)).filter (fun k=>p^k≤N/m),2*((k:ℝ)*À (p:ℝ))≤∑m∈Á 1 N,‖Ü h m‖*(70*((N/m:ℕ):ℝ)):=by
  refine Ð fun m _=>?_;apply Ç _ (Û _);have os:∑p∈(Á 1 (N/m)).filter Ê,∑k∈(Á 1 (N/m)).filter (fun k=>p^k≤N/m),2*((k:ℝ)*À (p:ℝ))=2*∑p∈(Á 1 (N/m)).filter Ê,∑k∈(Á 1 (N/m)).filter (fun k=>p^k≤N/m),(k:ℝ)*À (p:ℝ):=by rw[Þ];refine Ì rfl fun p _=>(Þ ..).symm
  rw[os];linarith[fo (N/m)]
 _≤∑m∈Á 1 N,70*(N:ℝ)*(‖Ü h m‖/(m:ℝ)):=by
  refine Ð fun m hm=>?_;have vm:(0:ℝ)<(m:ℝ):=by exact_mod_cast(Ä.1 hm).1
  have lI:((N/m:ℕ):ℝ)≤(N:ℝ)/(m:ℝ):=by rw[ă vm];exact_mod_cast bt N m
  have h1:‖Ü h m‖*(70*((N/m:ℕ):ℝ))≤‖Ü h m‖*(70*((N:ℝ)/(m:ℝ))):=by gcongr
  linarith[show‖Ü h m‖*(70*((N:ℝ)/(m:ℝ)))=70*(N:ℝ)*(‖Ü h m‖/(m:ℝ))by ring]
 _=70*(N:ℝ)*∑m∈Á 1 N,‖Ü h m‖/(m:ℝ):=(Þ ..).symm
lemma bM(h:ℕ→ℂ)(ei:h 1=1)(ů:∀m n,h (m*n)=h m*h n)(hb:∀n,‖h n‖≤1){N:ℕ}(hN:2≤N):∑d∈Á 1 N,‖Ü h d‖≤(142*(N:ℝ)/À (N:ℝ))*∑m∈Á 1 N,‖Ü h m‖/(m:ℝ):=by
 have pd:(0:ℝ)<(N:ℝ):=by exact_mod_cast(by omega:0<N)
 have lC:0<À (N:ℝ):=Ĵ (by exact_mod_cast(by omega:1<N));set E:=∑m∈Á 1 N,‖Ü h m‖/(m:ℝ);have E4:0≤E:=ó fun m _=>ń (Û _) (ß _);have Ε:∑d∈Á 1 N,‖Ü h d‖≤∑d∈Á 1 N,(Æ (N:ℝ)*(‖Ü h d‖/(d:ℝ))+(2/À (N:ℝ))*(‖Ü h d‖*À (d:ℝ))):=by
  refine Ð fun d hd=>?_;have nU:(1:ℝ)≤(d:ℝ):=by exact_mod_cast(Ä.1 hd).1
  have oX:(0:ℝ)<(d:ℝ):=by linarith
  have Gp:0≤À (d:ℝ):=Ö nU;by_cases zV:(d:ℝ)≤Æ (N:ℝ)
  ·have h1:‖Ü h d‖≤Æ (N:ℝ)*(‖Ü h d‖/(d:ℝ)):=by rw[H2,ă oX,Ş];exact Ñ zV (Û (Ü h d))
   have h2:0≤(2/À (N:ℝ))*(‖Ü h d‖*À (d:ℝ)):=by positivity
   linarith
  ·push_neg at zV;have Iz:(1/2:ℝ)*À (N:ℝ)≤À (d:ℝ):=by rw[show(1/2:ℝ)*À (N:ℝ)=À (N:ℝ)/2 by ring,←f_ pd.le];exact Ï (be.2 pd) zV.le
   have h1:0≤Æ (N:ℝ)*(‖Ü h d‖/(d:ℝ)):=by positivity
   have h2:‖Ü h d‖≤(2/À (N:ℝ))*(‖Ü h d‖*À (d:ℝ)):=by
    have ũ:(2/À (N:ℝ))*(‖Ü h d‖*À (d:ℝ))=‖Ü h d‖*((2*À (d:ℝ))/À (N:ℝ)):=by ring
    rw[ũ];have GH:1≤(2*À (d:ℝ))/À (N:ℝ):=by rw[cM lC];linarith
    nlinarith[Û (Ü h d)]
   linarith
 have tu:Æ (N:ℝ)≤2*(N:ℝ)/À (N:ℝ):=by
  rw[ă lC];have h1:À (Æ (N:ℝ))≤Æ (N:ℝ):=by have:=Õ (À (Æ (N:ℝ)));rw[ĕ (be.2 pd)]at this;linarith
  rw[f_ pd.le]at h1;have ů:=Ç h1 (ū (N:ℝ));rw[Μ pd.le]at ů;linarith
 calc∑d∈Á 1 N,‖Ü h d‖≤∑d∈Á 1 N,(Æ (N:ℝ)*(‖Ü h d‖/(d:ℝ))+(2/À (N:ℝ))*(‖Ü h d‖*À (d:ℝ))):=Ε
 _=Æ (N:ℝ)*E+(2/À (N:ℝ))*∑d∈Á 1 N,‖Ü h d‖*À (d:ℝ):=by rw[Ā,←Þ,←Þ]
 _≤(2*(N:ℝ)/À (N:ℝ))*E+(2/À (N:ℝ))*(70*(N:ℝ)*E):=by
  apply ώ;·exact Ñ tu E4
  ·exact Ç (e' h ei ů hb N) (by positivity)
 _=(142*(N:ℝ)/À (N:ℝ))*E:=by ring
lemma dB(h:ℕ→ℂ)(ei:h 1=1)(ů:∀m n,h (m*n)=h m*h n)(hb:∀n,‖h n‖≤1){n N:ℕ}(hn:2≤n)(mh:n≤N):∑d∈ĉ n N,‖Ü h d‖/(d:ℝ)≤(142*(∑m∈Á 1 N,‖Ü h m‖/(m:ℝ))/À (n:ℝ))*(1+À ((N:ℝ)/(n:ℝ))):=by
 set E:=∑m∈Á 1 N,‖Ü h m‖/(m:ℝ);have E4:0≤E:=ó fun m _=>ń (Û _) (ß _);have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
 have pd:(0:ℝ)<(N:ℝ):=by exact_mod_cast(by omega:0<N)
 have oE:0<À (n:ℝ):=Ĵ (by exact_mod_cast(by omega:1<n));let A:ℕ→ℝ:=fun k=>∑d∈Á 1 k,‖Ü h d‖;have o9:∀k,n≤k→k≤N→A k≤(142*(k:ℝ)/À (n:ℝ))*E:=by
  intro k Ge GA;have uf:2≤k:=by omega
  have Iy:À (n:ℝ)≤À (k:ℝ):=Ï b6 (by exact_mod_cast Ge);have Lq:∑m∈Á 1 k,‖Ü h m‖/(m:ℝ)≤E:=Ë (eC GA) fun _ _ _=>ń (Û _) (ß _);calc A k≤(142*(k:ℝ)/À (k:ℝ))*∑m∈Á 1 k,‖Ü h m‖/(m:ℝ):=bM h ei ů hb uf
  _≤(142*(k:ℝ)/À (n:ℝ))*E:=by gcongr
 have iO:∀N':ℕ,n≤N'→∑d∈ĉ n N',‖Ü h d‖/(d:ℝ)=A N'/(N':ℝ)-A n/(n:ℝ)+∑d∈ą n N',A d*(1/(d:ℝ)-1/((d+1:ℕ):ℝ)):=by
  intro N' Al;induction N',Al using bE with
  |base=>simp
  |succ k Ge ih=>
   have o7:ĉ n (k+1)=insert (k+1) (ĉ n k):=by ext x;simp only[Ċ,â];omega
   have qj:ą n (k+1)=insert k (ą n k):=by ext x;simp only[Ő,â];omega
   have xd:A (k+1)=A k+‖Ü h (k+1)‖:=by
    have cA:Á 1 (k+1)=insert (k+1) (Á 1 k):=by ext x;simp only[Ä,â];omega
    simp only[A];rw[cA,å (by simp)];ring
   rw[o7,å (by simp),ih,qj,å (by simp),xd];ring
 rw[iO N mh];have KO:0≤A n/(n:ℝ):=ń (ó fun _ _=>Û _) b6.le;have lq:A N/(N:ℝ)≤142*E/À (n:ℝ):=by
  have h1:=o9 N mh aA;rw[Ė pd];have:142*E/À (n:ℝ)*(N:ℝ)=(142*(N:ℝ)/À (n:ℝ))*E:=by ring
  linarith
 have lo:∑d∈ą n N,A d*(1/(d:ℝ)-1/((d+1:ℕ):ℝ))≤(142*E/À (n:ℝ))*À ((N:ℝ)/(n:ℝ)):=by
  calc
  ∑d∈ą n N,A d*(1/(d:ℝ)-1/((d+1:ℕ):ℝ))≤∑d∈ą n N,((142*(d:ℝ)/À (n:ℝ))*E)*(1/(d:ℝ)-1/((d+1:ℕ):ℝ)):=by
   refine Ð fun d hd=>?_;have JT:n≤d:=(Ő.1 hd).1;have EU:d≤N:=(Ő.1 hd).2.le;have oX:(0:ℝ)<(d:ℝ):=by exact_mod_cast(by omega:0<d)
   have zX:0≤1/(d:ℝ)-1/((d+1:ℕ):ℝ):=by
    have:(d:ℝ)≤((d+1:ℕ):ℝ):=by exact_mod_cast dh d
    have:1/((d+1:ℕ):ℝ)≤1/(d:ℝ):=ã oX this;linarith
   exact Ñ (o9 d JT EU) zX
  _=(142*E/À (n:ℝ))*∑d∈ą n N,(1:ℝ)/((d+1:ℕ):ℝ):=by
   rw[Þ];refine Ì rfl fun d hd=>?_;have oX:(d:ℝ)≠0:=by exact_mod_cast(by have:=(Ő.1 hd).1;omega:d≠0)
   have nU:((d+1:ℕ):ℝ)≠0:=by positivity
   have ζ:((d+1:ℕ):ℝ)=(d:ℝ)+1:=by push_cast;ring
   rw[ζ]at nU⊢;field_simp;ring
  _≤(142*E/À (n:ℝ))*À ((N:ℝ)/(n:ℝ)):=by
   apply Ç _ (by positivity);have fh:∀d∈ą n N,(1:ℝ)/((d+1:ℕ):ℝ)≤À ((d+1:ℕ):ℝ)-À (d:ℝ):=by
    intro d hd;have oX:(0:ℝ)<(d:ℝ):=by exact_mod_cast(by have:=(Ő.1 hd).1;omega:0<d)
    have nU:(0:ℝ)<((d+1:ℕ):ℝ):=by positivity
    have ζ:((d+1:ℕ):ℝ)=(d:ℝ)+1:=by push_cast;ring
    have bV:=Ò (Ϫ oX nU);rw[ù oX.ne' nU.ne']at bV;have ő:1-(d:ℝ)/((d+1:ℕ):ℝ)=1/((d+1:ℕ):ℝ):=by rw[ζ];field_simp;ring
    linarith
   have gc:∀N':ℕ,n≤N'→∑d∈ą n N',(À ((d+1:ℕ):ℝ)-À (d:ℝ))=À (N':ℝ)-À (n:ℝ):=by
    intro N' Al;induction N',Al using bE with
    |base=>simp
    |succ k Ge ih=>
     have qj:ą n (k+1)=insert k (ą n k):=by ext x;simp only[Ő,â];omega
     rw[qj,å (by simp),ih];ring
   have tb:∑d∈ą n N,(À ((d+1:ℕ):ℝ)-À (d:ℝ))=À ((N:ℝ)/(n:ℝ)):=by rw[ù pd.ne' b6.ne'];exact gc N mh
   exact(Ð fh).trans tb.le
 linarith
lemma j4(h:ℕ→ℂ)(ei:h 1=1)(ů:∀m n,h (m*n)=h m*h n)(hb:∀n,‖h n‖≤1){n N:ℕ}(hn:2≤n)(mh:n≤N):‖(∑m∈Á 1 n,h m)/(n:ℂ)-(∑m∈Á 1 N,h m)/(N:ℂ)‖≤(426*(∑m∈Á 1 N,‖Ü h m‖/(m:ℝ))/À (n:ℝ))*(1+À ((N:ℝ)/(n:ℝ))):=by
 set E:=∑m∈Á 1 N,‖Ü h m‖/(m:ℝ);have E4:0≤E:=ó fun m _=>ń (Û _) (ß _);have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
 have pd:(0:ℝ)<(N:ℝ):=by exact_mod_cast(by omega:0<N)
 have oE:0<À (n:ℝ):=Ĵ (by exact_mod_cast(by omega:1<n));have vn:2≤N:=by omega
 have oI:À (n:ℝ)≤À (N:ℝ):=Ï b6 (by exact_mod_cast mh);have y9:(n:ℂ)≠0:=by exact_mod_cast b6.ne'
 have Hh:(N:ℂ)≠0:=by exact_mod_cast pd.ne'
 rw[bI h n,bI h N,dj,dj];have vW:Á 1 N=Á 1 n∪ĉ n N:=by ext d;simp only[Ä,Ğ,Ċ];omega
 have b':ϊ (Á 1 n) (ĉ n N):=č.2 fun d nU zZ=>by have:=(Ä.1 nU).2;have:=(Ċ.1 zZ).1;omega
 have jE:(∑d∈Á 1 n,Ü h d*((n/d:ℕ):ℂ)/(n:ℂ))-(∑d∈Á 1 N,Ü h d*((N/d:ℕ):ℂ)/(N:ℂ))=(∑d∈Á 1 n,Ü h d*(((n/d:ℕ):ℂ)/(n:ℂ)-1/(d:ℂ)))-(∑d∈Á 1 N,Ü h d*(((N/d:ℕ):ℂ)/(N:ℂ)-1/(d:ℂ)))-(∑d∈ĉ n N,Ü h d/(d:ℂ)):=by
  have h1:∑d∈Á 1 n,Ü h d*(((n/d:ℕ):ℂ)/(n:ℂ)-1/(d:ℂ))=(∑d∈Á 1 n,Ü h d*((n/d:ℕ):ℂ)/(n:ℂ))-(∑d∈Á 1 n,Ü h d/(d:ℂ)):=by rw[←ć];refine Ì rfl fun d _=>by ring
  have h2:∑d∈Á 1 N,Ü h d*(((N/d:ℕ):ℂ)/(N:ℂ)-1/(d:ℂ))=(∑d∈Á 1 N,Ü h d*((N/d:ℕ):ℂ)/(N:ℂ))-(∑d∈Á 1 N,Ü h d/(d:ℂ)):=by rw[←ć];refine Ì rfl fun d _=>by ring
  have h3:∑d∈Á 1 N,Ü h d/(d:ℂ)=(∑d∈Á 1 n,Ü h d/(d:ℂ))+(∑d∈ĉ n N,Ü h d/(d:ℂ)):=by rw[vW,Ŏ b']
  rw[h1,h2,h3];ring
 rw[jE];have mM:∀(M d:ℕ),1≤M→1≤d→‖((M/d:ℕ):ℂ)/(M:ℂ)-1/(d:ℂ)‖≤1/(M:ℝ):=by
  intro M d x5 nU;have IW:(0:ℝ)<(M:ℝ):=by exact_mod_cast x5
  have oX:(0:ℝ)<(d:ℝ):=by exact_mod_cast nU
  have ζ:((M/d:ℕ):ℂ)/(M:ℂ)-1/(d:ℂ)=((((M/d:ℕ):ℝ)/(M:ℝ)-1/(d:ℝ):ℝ):ℂ):=by push_cast;ring
  rw[ζ,Ø,vq,cP];have ml:((M/d:ℕ):ℝ)*(d:ℝ)≤(M:ℝ):=by exact_mod_cast bt M d
  have GH:(M:ℝ)<(((M/d:ℕ):ℝ)+1)*(d:ℝ):=by
   have:M<(M/d+1)*d:=by have Gg:=yg M d;have kc:=H5 M (by omega:0<d);nlinarith
   exact_mod_cast this
  constructor;·rw[le_sub_iff_add_le];rw[show-(1/(M:ℝ))+1/(d:ℝ)=((M:ℝ)-(d:ℝ))/((M:ℝ)*(d:ℝ))by field_simp;ring];rw[Ŗ (by positivity) IW];nlinarith
  ·have h1:((M/d:ℕ):ℝ)/(M:ℝ)≤1/(d:ℝ):=by rw[Ŗ IW oX];linarith
   linarith[show(0:ℝ)≤1/(M:ℝ)by positivity]
 have uH:‖∑d∈Á 1 n,Ü h d*(((n/d:ℕ):ℂ)/(n:ℂ)-1/(d:ℂ))‖≤142*E/À (n:ℝ):=by
  calc‖∑d∈Á 1 n,Ü h d*(((n/d:ℕ):ℂ)/(n:ℂ)-1/(d:ℂ))‖≤∑d∈Á 1 n,‖Ü h d‖*(1/(n:ℝ)):=by refine(ĩ ..).trans (Ð fun d hd=>?_);rw[ä];exact Ç (mM n d (by omega) (Ä.1 hd).1) (Û _)
  _=(∑d∈Á 1 n,‖Ü h d‖)/(n:ℝ):=by rw[←bl,ϐ]
  _≤((142*(n:ℝ)/À (n:ℝ))*E)/(n:ℝ):=by
   gcongr;calc∑d∈Á 1 n,‖Ü h d‖≤(142*(n:ℝ)/À (n:ℝ))*∑m∈Á 1 n,‖Ü h m‖/(m:ℝ):=bM h ei ů hb hn
   _≤(142*(n:ℝ)/À (n:ℝ))*E:=by gcongr;exact Ë (eC mh) fun _ _ _=>ń (Û _) (ß _)
  _=142*E/À (n:ℝ):=by field_simp
 have GY:‖∑d∈Á 1 N,Ü h d*(((N/d:ℕ):ℂ)/(N:ℂ)-1/(d:ℂ))‖≤142*E/À (n:ℝ):=by
  calc‖∑d∈Á 1 N,Ü h d*(((N/d:ℕ):ℂ)/(N:ℂ)-1/(d:ℂ))‖≤∑d∈Á 1 N,‖Ü h d‖*(1/(N:ℝ)):=by refine(ĩ ..).trans (Ð fun d hd=>?_);rw[ä];exact Ç (mM N d (by omega) (Ä.1 hd).1) (Û _)
  _=(∑d∈Á 1 N,‖Ü h d‖)/(N:ℝ):=by rw[←bl,ϐ]
  _≤((142*(N:ℝ)/À (N:ℝ))*E)/(N:ℝ):=by gcongr;exact bM h ei ů hb vn
  _=142*E/À (N:ℝ):=by field_simp
  _≤142*E/À (n:ℝ):=by gcongr
 have Li:‖∑d∈ĉ n N,Ü h d/(d:ℂ)‖≤(142*E/À (n:ℝ))*(1+À ((N:ℝ)/(n:ℝ))):=by
  calc‖∑d∈ĉ n N,Ü h d/(d:ℂ)‖≤∑d∈ĉ n N,‖Ü h d‖/(d:ℝ):=by refine(ĩ ..).trans (Ð fun d _=>?_);rw[d_,a2]
  _≤(142*E/À (n:ℝ))*(1+À ((N:ℝ)/(n:ℝ))):=dB h ei ů hb hn mh
 have zk:0≤À ((N:ℝ)/(n:ℝ)):=Ö ((cM b6).2 (by exact_mod_cast mh));have iT:‖(∑d∈Á 1 n,Ü h d*(((n/d:ℕ):ℂ)/(n:ℂ)-1/(d:ℂ)))-(∑d∈Á 1 N,Ü h d*(((N/d:ℕ):ℂ)/(N:ℂ)-1/(d:ℂ)))-(∑d∈ĉ n N,Ü h d/(d:ℂ))‖≤‖∑d∈Á 1 n,Ü h d*(((n/d:ℕ):ℂ)/(n:ℂ)-1/(d:ℂ))‖+‖∑d∈Á 1 N,Ü h d*(((N/d:ℕ):ℂ)/(N:ℂ)-1/(d:ℂ))‖+‖∑d∈ĉ n N,Ü h d/(d:ℂ)‖:=(ap _ _).trans (ώ (ap _ _) aA);have I3:0≤142*E/À (n:ℝ):=by positivity
 have KR:426*E/À (n:ℝ)=3*(142*E/À (n:ℝ)):=by ring
 nlinarith
lemma c8(α:ℝ){x y:ℝ}(hx:0<x)(hy:0<y)(pt:x≤y):‖(x:ℂ)^(Å*α)-(y:ℂ)^(Å*α)‖≤|α| *(y-x)/x:=by
 have ũ:(x:ℂ)^(Å*α)-(y:ℂ)^(Å*α)=È (Å*(α*À x:ℝ))-È (Å*(α*À y:ℝ)):=by rw[æ (ľ.2 hx.ne'),æ (ľ.2 hy.ne'),←ā hx.le,←ā hy.le];congr 2<;>push_cast<;>ring
 rw[ũ];have h1:‖È (Å*(α*À x:ℝ))-È (Å*(α*À y:ℝ))‖≤|(α*À x)-(α*À y)|:=by
  have hZ:È (Å*(α*À x:ℝ))-È (Å*(α*À y:ℝ))=È (Å*(α*À y:ℝ))*(È (Å*((α*À x-α*À y:ℝ):ℂ))-1):=by rw[va,Ō,←Ĳ];congr 2;push_cast;ring
  rw[hZ,ä,Complex.norm_exp_I_mul_ofReal,ĳ];set θ:=α*À x-α*À y;have Cm:‖È (Å*θ)-1‖=|2*gH (θ/2)|:=by
   have gQ:‖È (Å*θ)-1‖^2=(2*gH (θ/2))^2:=by
    rw[Ş Å _,jW,cD,Ů];simp only[l9,eW,Complex.cos_ofReal_re,df,Complex.sin_ofReal_re,jX,Complex.sin_ofReal_im,jY,dd,vl,ik,Complex.cos_ofReal_im,ii,eU,Ϲ,Ō,ϸ,qn,ϫ,sub_self];have Kh:Ji θ=1-2*gH (θ/2)^2:=by have:=Real.cos_two_mul (θ/2);have Ld:=pf (θ/2);rw[show 2*(θ/2)=θ by ring]at this;linarith
    have Ip:gH θ^2+Ji θ^2=1:=pf θ;nlinarith
   have:=(sq_eq_sq_iff_abs_eq_abs _ _).1 gQ;rwa[Ŝ (Û _)]at this
  rw[Cm,c2,Ŝ (by norm_num:(0:ℝ)≤2)];have yH:|gH (θ/2)|≤|θ/2|:=sB;rw[vc,Ŝ (by norm_num:(0:ℝ)≤2)]at yH;linarith
 have d8:|À x-À y|≤(y-x)/x:=by
  rw[υ,Ŝ (az.2 (Ï hx pt)),←ù hy.ne' hx.ne'];have:=Ò (Ϫ hy hx);have Dl:y/x-1=(y-x)/x:=by field_simp
  linarith
 calc‖È (Å*(α*À x:ℝ))-È (Å*(α*À y:ℝ))‖≤|α*À x-α*À y|:=h1
 _=|α| *|À x-À y|:=by rw[←va,c2]
 _≤|α| *((y-x)/x):=Ç d8 (cd α)
 _=|α| *(y-x)/x:=by ring
lemma k4(h:ℕ→ℂ)(ei:h 1=1)(ů:∀m n,h (m*n)=h m*h n)(hb:∀n,‖h n‖≤1)(α:ℝ){N:ℕ}(hN:16≤N):‖(∑n∈Á 1 N,h n*(n:ℂ)^(Å*α))-((∑n∈Á 1 N,h n)/(N:ℂ))*(∑n∈Á 1 N,(n:ℂ)^(Å*α))‖≤4*Æ (N:ℝ)+1704*|α| *(N:ℝ)*(∑m∈Á 1 N,‖Ü h m‖/(m:ℝ))/À (N:ℝ):=by
 set bK:ℂ:=∑n∈Á 1 N,h n;set E:ℝ:=∑m∈Á 1 N,‖Ü h m‖/(m:ℝ);have E4:0≤E:=ó fun m _=>ń (Û _) (ß _);have pd:(0:ℝ)<(N:ℝ):=by exact_mod_cast(by omega:0<N)
 have lC:0<À (N:ℝ):=Ĵ (by exact_mod_cast(by omega:1<N));have ko:‖bK/(N:ℂ)‖≤1:=by
  rw[d_,a2,Ű pd];calc‖bK‖≤∑n∈Á 1 N,‖h n‖:=ĩ _ _
  _≤∑_n∈Á 1 N,(1:ℝ):=Ð fun n _=>hb n
  _=(N:ℝ):=by simp
 let a:ℕ→ℂ:=fun n=>h n-bK/(N:ℂ);have x2:∀n,‖a n‖≤2:=fun n=>(ap _ _).trans (by linarith[hb n,ko]);have mH:∀n:ℕ,1≤n→‖(n:ℂ)^(Å*α)‖=1:=by
  intro n hn;have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
  have y9:(n:ℂ)≠0:=by exact_mod_cast b6.ne'
  rw[æ y9,←Ć,←ā b6.le];have:(À (n:ℝ):ℂ)*(Å*α)=↑(À (n:ℝ)*α)*Å:=by push_cast;ring
  rw[this,ç]
 have tI:(∑n∈Á 1 N,h n*(n:ℂ)^(Å*α))-(bK/(N:ℂ))*(∑n∈Á 1 N,(n:ℂ)^(Å*α))=∑n∈Á 1 N,a n*(n:ℂ)^(Å*α):=by rw[Þ,←ć];refine Ì rfl fun n _=>by simp only[a];ring
 rw[tI];set M:ℕ:=c3 N;have Hk:2≤M:=by have:4≤M:=Fd.2 (by omega);omega
 have IU:M<N:=by have gQ:M*M≤N:=sC N;nlinarith
 have Ao:(M:ℝ)≤Æ (N:ℝ):=by rw[g0 (ß _) pd.le,sq];exact_mod_cast sC N
 have Ε:Á 1 N=Á 1 M∪ĉ M N:=by ext n;simp only[Ä,Ğ,Ċ];omega
 have b':ϊ (Á 1 M) (ĉ M N):=č.2 fun n h1 h2=>by have:=(Ä.1 h1).2;have:=(Ċ.1 h2).1;omega
 rw[Ε,Ŏ b'];have y1:‖∑n∈Á 1 M,a n*(n:ℂ)^(Å*α)‖≤2*Æ (N:ℝ):=by
  calc‖∑n∈Á 1 M,a n*(n:ℂ)^(Å*α)‖≤∑n∈Á 1 M,‖a n*(n:ℂ)^(Å*α)‖:=ĩ _ _
  _≤∑_n∈Á 1 M,(2:ℝ):=by refine Ð fun n hn=>?_;rw[ä,mH n (Ä.1 hn).1,Ō];exact x2 n
  _=2*(M:ℝ):=by simp[Ş]
  _≤2*Æ (N:ℝ):=by linarith
 let A:ℕ→ℂ:=fun k=>∑m∈Á 1 k,a m;have KP:A N=0:=by
  simp only[A,a,ć,ĥ,Ω,Đ,ś];have Hh:(N:ℂ)≠0:=by exact_mod_cast pd.ne'
  field_simp;simp[bK]
 have AI:‖A M‖≤2*Æ (N:ℝ):=by
  calc‖A M‖≤∑m∈Á 1 M,‖a m‖:=ĩ _ _
  _≤∑_m∈Á 1 M,(2:ℝ):=Ð fun m _=>x2 m
  _=2*(M:ℝ):=by simp[Ş]
  _≤2*Æ (N:ℝ):=by linarith
 have z9:∀K,M+1≤K→∑n∈ĉ M K,a n*(n:ℂ)^(Å*α)=A K*(K:ℂ)^(Å*α)-A M*((M+1:ℕ):ℂ)^(Å*α)+∑n∈ą (M+1) K,A n*((n:ℂ)^(Å*α)-((n+1:ℕ):ℂ)^(Å*α)):=by
  intro K Kz;induction K,Kz using bE with
  |base=>
   have o7:ĉ M (M+1)={M+1}:=by ext x;simp only[Ċ,ϓ];omega
   have nK:A (M+1)=A M+a (M+1):=by
    have cA:Á 1 (M+1)=insert (M+1) (Á 1 M):=by ext x;simp only[Ä,â];omega
    simp only[A];rw[cA,å (by simp)];ring
   rw[o7,d2,Finset.Ico_self,ž,ϫ,nK];ring
  |succ k hk ih=>
   have o7:ĉ M (k+1)=insert (k+1) (ĉ M k):=by ext x;simp only[Ċ,â];omega
   have qj:ą (M+1) (k+1)=insert k (ą (M+1) k):=by ext x;simp only[Ő,â];omega
   have nK:A (k+1)=A k+a (k+1):=by
    have cA:Á 1 (k+1)=insert (k+1) (Á 1 k):=by ext x;simp only[Ä,â];omega
    simp only[A];rw[cA,å (by simp)];ring
   rw[o7,å (by simp),ih,qj,å (by simp),nK];ring
 have y0:‖∑n∈ĉ M N,a n*(n:ℂ)^(Å*α)‖≤2*Æ (N:ℝ)+1704*|α| *(N:ℝ)*E/À (N:ℝ):=by
  rw[z9 N (by omega),KP,ϸ,xf];have h1:‖-(A M*((M+1:ℕ):ℂ)^(Å*α))‖≤2*Æ (N:ℝ):=by rw[xk,ä,mH (M+1) (by omega),Ō];exact AI
  have h2:‖∑n∈ą (M+1) N,A n*((n:ℂ)^(Å*α)-((n+1:ℕ):ℂ)^(Å*α))‖≤1704*|α| *(N:ℝ)*E/À (N:ℝ):=by
   have cl:∀n∈ą (M+1) N,‖A n*((n:ℂ)^(Å*α)-((n+1:ℕ):ℂ)^(Å*α))‖≤(852*|α| *E/À (N:ℝ))*(1+À ((N:ℝ)/(n:ℝ))):=by
    intro n hn;have Iw:M+1≤n:=(Ő.1 hn).1;have mh:n≤N:=(Ő.1 hn).2.le;have lz:2≤n:=by omega
    have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
    have y9:(n:ℂ)≠0:=by exact_mod_cast b6.ne'
    have un:Æ (N:ℝ)<(n:ℝ):=by
     have h1:N<(M+1)*(M+1):=Nat.lt_succ_sqrt N;have h2:N<n*n:=à h1 (Nat.mul_le_mul Iw Iw);have h3:(N:ℝ)<(n:ℝ)^2:=by rw[sq];exact_mod_cast h2
     rw[AZ b6];exact h3
    have CB:(1/2:ℝ)*À (N:ℝ)≤À (n:ℝ):=by rw[show(1/2:ℝ)*À (N:ℝ)=À (N:ℝ)/2 by ring,←f_ pd.le];exact Ï (be.2 pd) un.le
    have oE:0<À (n:ℝ):=by linarith
    have lV:A n=(n:ℂ)*((∑m∈Á 1 n,h m)/(n:ℂ)-bK/(N:ℂ)):=by simp only[A,a,ć,ĥ,Ω,Đ,ś];field_simp
    have AF:‖A n‖≤(n:ℝ)*((852*E/À (N:ℝ))*(1+À ((N:ℝ)/(n:ℝ)))):=by
     rw[lV,ä,a2];apply Ç _ b6.le;have Gs:=j4 h ei ů hb lz mh;have zk:0≤À ((N:ℝ)/(n:ℝ)):=Ö ((cM b6).2 (by exact_mod_cast mh));have nB:426*E/À (n:ℝ)≤852*E/À (N:ℝ):=by rw[Ŗ oE lC];nlinarith
     exact Gs.trans (Ñ nB (by linarith))
    have oW:‖(n:ℂ)^(Å*α)-((n+1:ℕ):ℂ)^(Å*α)‖≤|α|/(n:ℝ):=by
     have h:=c8 α b6 (by positivity:(0:ℝ)<((n+1:ℕ):ℝ)) (by exact_mod_cast dh n);have ő:((n+1:ℕ):ℝ)-(n:ℝ)=1:=by push_cast;ring
     rw[ő,Ō]at h;simpa only[Ć]using h
    rw[ä];calc‖A n‖*‖(n:ℂ)^(Å*α)-((n+1:ℕ):ℂ)^(Å*α)‖≤((n:ℝ)*((852*E/À (N:ℝ))*(1+À ((N:ℝ)/(n:ℝ)))))*(|α|/(n:ℝ)):=Ĝ AF oW (Û _) (by have:0≤À ((N:ℝ)/(n:ℝ)):=Ö ((cM b6).2 (by exact_mod_cast mh));positivity)
    _=(852*|α| *E/À (N:ℝ))*(1+À ((N:ℝ)/(n:ℝ))):=by field_simp
   calc‖∑n∈ą (M+1) N,A n*((n:ℂ)^(Å*α)-((n+1:ℕ):ℂ)^(Å*α))‖≤∑n∈ą (M+1) N,‖A n*((n:ℂ)^(Å*α)-((n+1:ℕ):ℂ)^(Å*α))‖:=ĩ _ _
   _≤∑n∈ą (M+1) N,(852*|α| *E/À (N:ℝ))*(1+À ((N:ℝ)/(n:ℝ))):=Ð cl
   _=(852*|α| *E/À (N:ℝ))*∑n∈ą (M+1) N,(1+À ((N:ℝ)/(n:ℝ))):=(Þ ..).symm
   _≤(852*|α| *E/À (N:ℝ))*∑n∈Á 1 N,(1+À ((N:ℝ)/(n:ℝ))):=by
    apply Ç _ (by positivity);refine Ë ?_ fun n hn _=>?_;·intro n hn;simp only[Ő,Ä]at hn⊢;omega
    ·have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast(Ä.1 hn).1
     have:0≤À ((N:ℝ)/(n:ℝ)):=Ö ((cM b6).2 (by exact_mod_cast(Ä.1 hn).2));linarith
   _≤(852*|α| *E/À (N:ℝ))*(2*(N:ℝ)):=by apply Ç _ (by positivity);rw[Ā,ĥ,Ω,Đ,ś,Ō];linarith[iR N (by omega)]
   _=1704*|α| *(N:ℝ)*E/À (N:ℝ):=by ring
  exact(ϟ _ _).trans (ώ h1 h2)
 exact(ϟ _ _).trans (by linarith[y1,y0])
lemma f1(α:ℝ){u:ℝ}(hu:2≤u):‖(∑n∈Á 1 ⌊u⌋₊,(n:ℂ)^(Å*α))-(u:ℂ)^(1+Å*α)/(1+Å*α)‖≤(2+4*|α|)*(À u+2):=by
 set N:ℕ:=⌊u⌋₊;have vn:2≤N:=(ş (by linarith)).2 hu;have uY:(N:ℝ)≤u:=í (by linarith);have Ig:u<(N:ℝ)+1:=ĸ u;have uz:(1:ℂ)+Å*α≠0:=by intro h;have pG:=dp dM h;simp at pG
 have fi:(1:ℝ)≤‖(1:ℂ)+Å*α‖:=by
  have gQ:1≤‖(1:ℂ)+Å*α‖^2:=by rw[cD,Ů];simp only[eW,dd,df,jX,bX,jY,de,ik,eU,ii,Ϲ,ϸ,qn,ϫ,ĳ,iH];nlinarith
  nlinarith[Û ((1:ℂ)+Å*α)]
 have rB:∀n∈Á 1 N,‖(n:ℂ)^(Å*α)-(((n+1:ℕ):ℂ)^(1+Å*α)-(n:ℂ)^(1+Å*α))/(1+Å*α)‖≤|α|/(n:ℝ):=by
  intro n hn;have aI:1≤n:=(Ä.1 hn).1;have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast aI
  have i1:∀x∈gS (n:ℝ) ((n+1:ℕ):ℝ),cQ (fun t:ℝ=>(t:ℂ)^(1+Å*α)/(1+Å*α)) ((x:ℂ)^(Å*α)) x:=by
   intro x hx;have kY:0<x:=by rw[ĺ (by exact_mod_cast dh n)]at hx;linarith[hx.1]
   have h1:cQ (fun t:ℝ=>(t:ℂ)^(1+Å*α)) ((1+Å*α)*(x:ℂ)^(Å*α)) x:=by
    have d8:cQ (fun t:ℝ=>((À t:ℝ):ℂ)) (((x⁻¹:ℝ):ℂ)) x:=(eT kY.ne').ofReal_comp;have fv:cQ (fun t:ℝ=>È ((À t:ℂ)*(1+Å*α))) (È ((À x:ℂ)*(1+Å*α))*(((x⁻¹:ℝ):ℂ)*(1+Å*α))) x:=(d8.mul_const (1+Å*α)).cexp;have zM:(fun t:ℝ=>(t:ℂ)^(1+Å*α))=ᶠ[ms x](fun t:ℝ=>È ((À t:ℂ)*(1+Å*α))):=by filter_upwards[LF kY]with t ht;rw[æ (ľ.2 ht.ne'),←ā ht.le]
    refine(fv.congr_of_eventuallyEq zM).congr_deriv ?_;have yo:(x:ℂ)≠0:=ľ.2 kY.ne';rw[æ yo,←ā kY.le];have jw:È ((À x:ℂ)*(1+Å*α))=(x:ℂ)*È ((À x:ℂ)*(Å*α)):=by rw[kM,Ō,Ĳ,←Η,ĕ kY]
    rw[jw,eV];field_simp[yo]
   refine(h1.div_const (1+Å*α)).congr_deriv ?_;field_simp[uz]
  have bs:ce (fun t:ℝ=>(t:ℂ)^(Å*α)) (gS (n:ℝ) ((n+1:ℕ):ℝ)):=by
   have qd:cu (fun t:ℝ=>(t:ℂ)^(Å*α)) (fun t:ℝ=>È ((À t:ℂ)*(Å*α))) (gS (n:ℝ) ((n+1:ℕ):ℝ)):=by
    intro x hx;have kY:0<x:=by rw[ĺ (by exact_mod_cast dh n)]at hx;linarith[hx.1]
    dsimp only;rw[æ (ľ.2 kY.ne'),←ā kY.le]
   refine ContinuousOn.congr ?_ qd;refine nT.comp_continuousOn ((Ś.comp_continuousOn (d0.mono ?_)).mul İ);intro x hx;rw[ĺ (by exact_mod_cast dh n)]at hx;exact(by linarith[hx.1]:x≠0)
  have zE:∫x in(n:ℝ)..((n+1:ℕ):ℝ),(x:ℂ)^(Å*α)=(((n+1:ℕ):ℂ)^(1+Å*α)-(n:ℂ)^(1+Å*α))/(1+Å*α):=by rw[Κ i1 (bs.intervalIntegrable)];simp only[sub_div,Ć]
  rw[←zE];have lL:(n:ℂ)^(Å*α)=∫_x in(n:ℝ)..((n+1:ℕ):ℝ),(n:ℂ)^(Å*α):=by
   rw[cx];have wp:((n+1:ℕ):ℝ)-(n:ℝ)=1:=by push_cast;ring
   rw[wp,one_smul]
  conv_lhs=>rw[lL]
  rw[←ye ib (bs.intervalIntegrable)];have wq:∀x∈K6 (n:ℝ) ((n+1:ℕ):ℝ),‖(n:ℂ)^(Å*α)-(x:ℂ)^(Å*α)‖≤|α|/(n:ℝ):=by
   intro x hx;rw[AY (by exact_mod_cast dh n)]at hx;have kY:0<x:=iI b6 hx.1;have h:=c8 α b6 kY hx.1.le;have Lc:x-(n:ℝ)≤1:=by
    have ζ:((n+1:ℕ):ℝ)=(n:ℝ)+1:=by push_cast;ring
    linarith[hx.2]
   calc‖(n:ℂ)^(Å*α)-(x:ℂ)^(Å*α)‖≤|α| *(x-(n:ℝ))/(n:ℝ):=by simpa only[Ć]using h
   _≤|α| *1/(n:ℝ):=by gcongr
   _=|α|/(n:ℝ):=by ring
  have lM:=dx wq;have wp:|((n+1:ℕ):ℝ)-(n:ℝ)|=1:=by
   have:((n+1:ℕ):ℝ)-(n:ℝ)=1:=by push_cast;ring
   rw[this,abs_one]
  simpa[wp]using lM
 have gc:∀N':ℕ,1≤N'→∑n∈Á 1 N',(((n+1:ℕ):ℂ)^(1+Å*α)-(n:ℂ)^(1+Å*α))/(1+Å*α)=(((N'+1:ℕ):ℂ)^(1+Å*α)-1)/(1+Å*α):=by
  intro N' Al;induction N',Al using bE with
  |base=>simp;norm_num
  |succ k hk ih=>
   have cA:Á 1 (k+1)=insert (k+1) (Á 1 k):=by ext x;simp only[Ä,â];omega
   rw[cA,å (by simp),ih];ring
 have tb:=gc N (by omega);have oR:∑n∈Á 1 N,(1:ℝ)/(n:ℝ)≤À u+1:=by
  have h1:Á 1 N=insert 1 (Á 2 N):=by ext x;simp only[Ä,â];omega
  rw[h1,å (by simp),Ţ,Bv];have fh:∀n∈Á 2 N,(1:ℝ)/(n:ℝ)≤À (n:ℝ)-À ((n-1:ℕ):ℝ):=by
   intro n hn;have lz:2≤n:=(Ä.1 hn).1;have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have Cn:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
   have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by exact_mod_cast Ź (by omega:1≤n)
   have bV:=Ò (Ϫ Cn b6);rw[ù Cn.ne' b6.ne']at bV;have ő:1-((n-1:ℕ):ℝ)/(n:ℝ)=1/(n:ℝ):=by rw[ζ];field_simp;ring
   linarith
  have ta:∀N':ℕ,2≤N'→∑n∈Á 2 N',(À (n:ℝ)-À ((n-1:ℕ):ℝ))=À (N':ℝ):=by
   intro N' Al;induction N',Al using bE with
   |base=>simp
   |succ k hk ih=>
    have cA:Á 2 (k+1)=insert (k+1) (Á 2 k):=by ext x;simp only[Ä,â];omega
    rw[cA,å (by simp),ih,Đ];ring
  have oH:À (N:ℝ)≤À u:=Ï (by exact_mod_cast(by omega:0<N)) uY;linarith[(Ð fh).trans (ta N vn).le]
 have kC:‖(((N+1:ℕ):ℂ)^(1+Å*α)-1)/(1+Å*α)-(u:ℂ)^(1+Å*α)/(1+Å*α)‖≤2+|α|:=by
  have bU:(((N+1:ℕ):ℂ)^(1+Å*α)-1)/(1+Å*α)-(u:ℂ)^(1+Å*α)/(1+Å*α)=((((N+1:ℕ):ℂ)^(1+Å*α)-(u:ℂ)^(1+Å*α))-1)/(1+Å*α):=by ring
  rw[bU,d_];have i1:∀x∈gS u ((N+1:ℕ):ℝ),cQ (fun t:ℝ=>(t:ℂ)^(1+Å*α)) ((1+Å*α)*(x:ℂ)^(Å*α)) x:=by
   intro x hx;have kY:0<x:=by rw[ĺ (by push_cast;linarith)]at hx;linarith[hx.1]
   have d8:cQ (fun t:ℝ=>((À t:ℝ):ℂ)) (((x⁻¹:ℝ):ℂ)) x:=(eT kY.ne').ofReal_comp;have fv:cQ (fun t:ℝ=>È ((À t:ℂ)*(1+Å*α))) (È ((À x:ℂ)*(1+Å*α))*(((x⁻¹:ℝ):ℂ)*(1+Å*α))) x:=(d8.mul_const (1+Å*α)).cexp;have zM:(fun t:ℝ=>(t:ℂ)^(1+Å*α))=ᶠ[ms x](fun t:ℝ=>È ((À t:ℂ)*(1+Å*α))):=by filter_upwards[LF kY]with t ht;rw[æ (ľ.2 ht.ne'),←ā ht.le]
   refine(fv.congr_of_eventuallyEq zM).congr_deriv ?_;have yo:(x:ℂ)≠0:=ľ.2 kY.ne';rw[æ yo,←ā kY.le];have jw:È ((À x:ℂ)*(1+Å*α))=(x:ℂ)*È ((À x:ℂ)*(Å*α)):=by rw[kM,Ō,Ĳ,←Η,ĕ kY]
   rw[jw,eV];field_simp[yo]
  have bs:ce (fun t:ℝ=>(1+Å*α)*(t:ℂ)^(Å*α)) (gS u ((N+1:ℕ):ℝ)):=by
   have qd:cu (fun t:ℝ=>(1+Å*α)*(t:ℂ)^(Å*α)) (fun t:ℝ=>(1+Å*α)*È ((À t:ℂ)*(Å*α))) (gS u ((N+1:ℕ):ℝ)):=by
    intro x hx;have kY:0<x:=by rw[ĺ (by push_cast;linarith)]at hx;linarith[hx.1]
    dsimp only;rw[æ (ľ.2 kY.ne'),←ā kY.le]
   refine ContinuousOn.congr ?_ qd;refine İ.mul (nT.comp_continuousOn ((Ś.comp_continuousOn (d0.mono ?_)).mul İ));intro x hx;rw[ĺ (by push_cast;linarith)]at hx;exact(by linarith[hx.1]:x≠0)
  have zE:∫x in u..((N+1:ℕ):ℝ),(1+Å*α)*(x:ℂ)^(Å*α)=((N+1:ℕ):ℂ)^(1+Å*α)-(u:ℂ)^(1+Å*α):=by rw[Κ i1 (bs.intervalIntegrable)];simp only[Ć]
  have oW:‖((N+1:ℕ):ℂ)^(1+Å*α)-(u:ℂ)^(1+Å*α)‖≤‖(1:ℂ)+Å*α‖:=by
   rw[←zE];have p1:∀x∈K6 u ((N+1:ℕ):ℝ),‖(1+Å*α)*(x:ℂ)^(Å*α)‖≤‖(1:ℂ)+Å*α‖:=by
    intro x hx;rw[AY (by push_cast;linarith)]at hx;have kY:0<x:=by linarith[hx.1]
    have yo:(x:ℂ)≠0:=ľ.2 kY.ne';have h1:‖(x:ℂ)^(Å*α)‖=1:=by
     rw[æ yo,←ā kY.le];have:(À x:ℂ)*(Å*α)=↑(À x*α)*Å:=by push_cast;ring
     rw[this,ç]
    rw[ä,h1,Ō]
   have hb:=dx p1;have wp:|((N+1:ℕ):ℝ)-u|≤1:=by
    have h1:(0:ℝ)≤((N+1:ℕ):ℝ)-u:=by push_cast;linarith
    rw[Ŝ h1];push_cast;linarith
   calc‖∫x in u..((N+1:ℕ):ℝ),(1+Å*α)*(x:ℂ)^(Å*α)‖≤‖(1:ℂ)+Å*α‖*|((N+1:ℕ):ℝ)-u|:=hb
   _≤‖(1:ℂ)+Å*α‖*1:=by gcongr
   _=‖(1:ℂ)+Å*α‖:=Ō _
  have qT:‖(((N+1:ℕ):ℂ)^(1+Å*α)-(u:ℂ)^(1+Å*α))-1‖≤‖(1:ℂ)+Å*α‖+1:=(ap _ _).trans (by rw[ef];linarith);calc‖(((N+1:ℕ):ℂ)^(1+Å*α)-(u:ℂ)^(1+Å*α))-1‖/‖(1:ℂ)+Å*α‖≤(‖(1:ℂ)+Å*α‖+1)/‖(1:ℂ)+Å*α‖:=by gcongr
  _=1+1/‖(1:ℂ)+Å*α‖:=by
   have:‖(1:ℂ)+Å*α‖≠0:=by linarith
   field_simp
  _≤1+1:=by gcongr;exact(Ű (by linarith)).2 fi
  _≤2+|α|:=by linarith[cd α]
 have pX:(∑n∈Á 1 N,(n:ℂ)^(Å*α))-(u:ℂ)^(1+Å*α)/(1+Å*α)=(∑n∈Á 1 N,((n:ℂ)^(Å*α)-(((n+1:ℕ):ℂ)^(1+Å*α)-(n:ℂ)^(1+Å*α))/(1+Å*α)))+((((N+1:ℕ):ℂ)^(1+Å*α)-1)/(1+Å*α)-(u:ℂ)^(1+Å*α)/(1+Å*α)):=by rw[ć,tb];ring
 rw[pX];have tl:‖∑n∈Á 1 N,((n:ℂ)^(Å*α)-(((n+1:ℕ):ℂ)^(1+Å*α)-(n:ℂ)^(1+Å*α))/(1+Å*α))‖≤|α| *(À u+1):=by
  calc _≤∑n∈Á 1 N,|α|/(n:ℝ):=(ĩ ..).trans (Ð rB)
  _=|α| *∑n∈Á 1 N,(1:ℝ)/(n:ℝ):=by rw[Þ];refine Ì rfl fun n _=>by ring
  _≤|α| *(À u+1):=Ç oR (cd α)
 have Go:0≤À u:=Ö (by linarith);have iT:=(ϟ _ _).trans (ώ tl kC);nlinarith[cd α]
lemma ga{S_in S_out L:ℝ}(hL:0<L)(J4:0≤S_in)(Lh:S_in≤L/2)(xE:0≤S_out)(gP:S_in+S_out≤L):S_in+(1/2:ℝ)*Æ (L*S_out)≤(855/1000:ℝ)*L:=by
 by_cases oY:S_out≤L/2
 ·have gQ:Æ (L*S_out)≤(71/100:ℝ)*L:=by
   rw[vo];constructor;·positivity
   ·nlinarith[Ĉ L]
  nlinarith
 ·push_neg at oY;set x:ℝ:=Æ (S_out/L);have BI:x^2=S_out/L:=ϣ (ń xE hL.le);have Ib:(707/1000:ℝ)≤x:=by rw[g0 (by norm_num) (ń xE hL.le)];have:(1/2:ℝ)<S_out/L:=(su hL).2 (by linarith);nlinarith
  have tv:Æ (L*S_out)=L*x:=by rw[show L*S_out=L^2*(S_out/L)by field_simp,ϵ (Ĉ L),kQ hL.le]
  have tL:1-x^2+(1/2:ℝ)*x≤855/1000:=by nlinarith[Ĉ (x-707/1000)]
  have uS:S_in≤L*(1-x^2):=by
   have:L*x^2=S_out:=by rw[BI];field_simp
   nlinarith
  rw[tv];nlinarith
set_option maxHeartbeats 1200000 in lemma sol_L11:u_:=by
 refine⟨10^8,10,Â (Â 1000000),by positivity,?_⟩;intro X P₁ Č u hX q8 iN EY Hd Ih FB f ki EP Dc ň qD ĵ nH t m_ m9 ŗ Ϝ jk cK;have dW:Â 1000000≤À X:=by rw[←ì (Â 1000000)];exact Ï (Ô _) hX
 have EH:(1000000:ℝ)≤À (À X):=by rw[←ì 1000000];exact Ï (Ô _) dW
 have Ŕ:0<À X:=à (Ô _) dW;have nu:(100:ℝ)≤À X:=by
  have:(100:ℝ)≤Â 1000000:=by have:=Õ (1000000:ℝ);linarith
  linarith
 have Bj:(100:ℝ)≤X:=by have:=Õ (À X);rw[ĕ (by linarith[Ô (Â 1000000)])]at this;linarith
 have ϖ:0<X:=by linarith
 have s6:(50:ℝ)≤u:=by linarith
 have ϯ:0<u:=by linarith
 set N:ℕ:=⌊u⌋₊;have DN:50≤N:=(ş ϯ.le).2 s6;have EZ:(N:ℝ)≤u:=í ϯ.le;have BL:u<(N:ℝ)+1:=ĸ u;have uZ:X/4≤(N:ℝ):=by linarith
 have DM:(N:ℝ)≤2*X:=by linarith
 let h:ℕ→ℂ:=fun n=>cK n*f n*(n:ℂ)^(-Å*ň);set α:ℝ:=ň-t;have ym:|α|≤À X^(1/16:ℝ):=by simpa only[α,υ]using m9
 let h0:ℕ→ℂ:=fun n=>if n=0 then 0 else cK n*f n*(n:ℂ)^(-Å*ň);have xR:h0 1=1:=by simp only[h0,LD,f8,ki,Ţ,Complex.one_cpow,Ō];simp only[cK];rw[ğ];intro j _ p hp c0;exact absurd (Ī one_pos c0) (i7.2 hp.one_lt)
 have qX:∀m n:ℕ,h0 (m*n)=h0 m*h0 n:=by
  intro m n;by_cases hm:m=0;·subst hm;simp[h0]
  by_cases hn:n=0;·subst hn;simp[h0]
  have t1:m*n≠0:=kw hm hn;simp only[h0,hm,hn,t1,f8];have p7:cK (m*n)=cK m*cK n:=by
   simp only[cK];by_cases h1:∀j∈Ϝ,∀p:ℕ,p.Prime→p∣m→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j)))
   ·by_cases h2:∀j∈Ϝ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j)))
    ·rw[ğ h1,ğ h2,Ō,ğ];intro j hj p hp c0;rcases hp.dvd_mul.1 c0 with pL|sL;·exact h1 j hj p hp pL
     ·exact h2 j hj p hp sL
    ·rw[ğ h1,ĭ h2,Ϲ,ĭ];intro Ec;exact h2 (fun j hj p hp sL=>Ec j hj p hp (bo sL m))
   ·rw[ĭ h1,ϸ,ĭ];intro Ec;exact h1 (fun j hj p hp pL=>Ec j hj p hp (k7 pL n))
  have r4:((m*n:ℕ):ℂ)^(-Å*ň)=(m:ℂ)^(-Å*ň)*(n:ℂ)^(-Å*ň):=by
   have vm:(0:ℝ)<(m:ℝ):=by exact_mod_cast Ρ hm
   have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast Ρ hn
   rw[ź,←Ć m,←Ć n,ŧ vm.le b6.le]
  rw[p7,EP m n,r4];ring
 have oS:∀n:ℕ,‖h0 n‖≤1:=by
  intro n;by_cases hn:n=0;·simp[h0,hn]
  ·simp only[h0,hn,f8,ä];have C4:‖cK n‖≤1:=by simp only[cK];split_ifs<;>simp
   have b6:(0:ℝ)<(n:ℝ):=by exact_mod_cast Ρ hn
   have y9:(n:ℂ)≠0:=by exact_mod_cast b6.ne'
   have GS:‖(n:ℂ)^(-Å*ň)‖=1:=by
    rw[æ y9,←Ć,←ā b6.le];have:(À (n:ℝ):ℂ)*(-Å*ň)=↑(-(À (n:ℝ)*ň))*Å:=by push_cast;ring
    rw[this,ç]
   rw[GS,Ō];calc‖cK n‖*‖f n‖≤1*1:=Ĝ C4 (Dc n) (Û _) Œ
   _=1:=ĳ 1
 have yA:∑n∈Á 1 N,cK n*f n*(n:ℂ)^(-Å*t)=∑n∈Á 1 N,h0 n*(n:ℂ)^(Å*α):=by
  refine Ì rfl fun n hn=>?_;have b6:n≠0:=by have:=(Ä.1 hn).1;omega
  have y9:(n:ℂ)≠0:=by exact_mod_cast b6
  simp only[h0,b6,f8];rw[ķ (cK n*f n),←f7 _ _ y9];congr 2;simp only[α];push_cast;ring
 have vM:∑n∈Á 1 N,cK n*f n*(n:ℂ)^(-Å*ň)=∑n∈Á 1 N,h0 n:=by
  refine Ì rfl fun n hn=>?_;have b6:n≠0:=by have:=(Ä.1 hn).1;omega
  simp only[h0,b6,f8]
 rw[yA,vM];set bK:ℂ:=∑n∈Á 1 N,h0 n;have ko:‖bK‖≤(N:ℝ):=by
  calc‖bK‖≤∑n∈Á 1 N,‖h0 n‖:=ĩ _ _
  _≤∑_n∈Á 1 N,(1:ℝ):=Ð fun n _=>oS n
  _=(N:ℝ):=by simp
 set E:ℝ:=∑m∈Á 1 N,‖Ü h0 m‖/(m:ℝ);have D2:E≤Â ((857/1000:ℝ)*À (À X)):=by
  have zN:=fa h0 xR qX oS N;refine zN.trans (î.2 ?_);let yd:=(Á 1 N).filter Ê;let AT:=(Á 1 ⌊X⌋₊).filter Ê;let n6:ℕ→Prop:=fun p=>∃j∈Ϝ,(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j));let i6:=AT.filter n6;let Ŀ:=AT.filter (fun p=>¬n6 p);let k5:=(ĉ ⌊X⌋₊ N).filter Ê;have Aj:yd⊆i6∪Ŀ∪k5:=by
   intro p hp;have l':=(Ä.1 (Ã.1 hp).1).1;have A':=(Ä.1 (Ã.1 hp).1).2;have fd:=(Ã.1 hp).2;by_cases F3:p≤⌊X⌋₊
   ·have qP:p∈AT:=Ã.2 ⟨Ä.2 ⟨l',F3⟩,fd⟩;by_cases hb:n6 p;·exact aJ _ (aJ _ (Ã.2 ⟨qP,hb⟩))
    ·exact aJ _ (bH _ (Ã.2 ⟨qP,hb⟩))
   ·push_neg at F3;exact bH _ (Ã.2 ⟨Ċ.2 ⟨F3,A'⟩,fd⟩)
  have cG:∑p∈yd,‖1-h0 p‖/(p:ℝ)≤(∑p∈i6,‖1-h0 p‖/(p:ℝ))+(∑p∈Ŀ,‖1-h0 p‖/(p:ℝ))+(∑p∈k5,‖1-h0 p‖/(p:ℝ)):=by
   have h1:=Ë (f:=fun p:ℕ=>‖1-h0 p‖/(p:ℝ)) Aj fun p _ _=>ń (Û _) (ß _);have h2:∑p∈i6∪Ŀ∪k5,‖1-h0 p‖/(p:ℝ)≤(∑p∈i6∪Ŀ,‖1-h0 p‖/(p:ℝ))+(∑p∈k5,‖1-h0 p‖/(p:ℝ)):=by have hi:=n3 (s₁:=i6∪Ŀ) (s₂:=k5) (f:=fun p:ℕ=>‖1-h0 p‖/(p:ℝ));have gh:0≤∑p∈(i6∪Ŀ)∩k5,‖1-h0 p‖/(p:ℝ):=ó fun p _=>ń (Û _) (ß _);linarith
   have h3:∑p∈i6∪Ŀ,‖1-h0 p‖/(p:ℝ)≤(∑p∈i6,‖1-h0 p‖/(p:ℝ))+(∑p∈Ŀ,‖1-h0 p‖/(p:ℝ)):=by have hi:=n3 (s₁:=i6) (s₂:=Ŀ) (f:=fun p:ℕ=>‖1-h0 p‖/(p:ℝ));have gh:0≤∑p∈i6∩Ŀ,‖1-h0 p‖/(p:ℝ):=ó fun p _=>ń (Û _) (ß _);linarith
   linarith
  set S_in:ℝ:=∑p∈i6,(1:ℝ)/(p:ℝ);set S_out:ℝ:=∑p∈Ŀ,(1:ℝ)/(p:ℝ);have uW:∑p∈i6,‖1-h0 p‖/(p:ℝ)=S_in:=by
   refine Ì rfl fun p hp=>?_;have fd:p.Prime:=(Ã.1 (Ã.1 hp).1).2;have GX:n6 p:=(Ã.1 hp).2;have EO:cK p=0:=by simp only[cK];rw[ĭ];intro h;rcases GX with⟨j,hj,h1,h2⟩;exact h j hj p fd K2 ⟨h1,h2⟩
   simp[h0,fd.ne_zero,EO]
  have uS:S_in≤(1/2:ℝ)*À (À X)+400:=by
   set B:=⌊Â (Æ (À X))⌋₊;have KN:3≤B:=by
    rw[ş (Ô _).le];have gQ:(10:ℝ)≤Æ (À X):=by rw[g0 (by norm_num) Ŕ.le];norm_num;linarith
    have:=Õ (Æ (À X));push_cast;linarith
   have yF:i6⊆(Á 1 B).filter Ê:=by intro p hp;have fd:p.Prime:=(Ã.1 (Ã.1 hp).1).2;rcases(Ã.1 hp).2 with⟨j,hj,_,Gu⟩;have CU:=jk hj;have DI:(if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j))≤Â (Æ (À X)):=(Ã.1 CU).2;exact Ã.2 ⟨Ä.2 ⟨fd.one_lt.le,(ş (Ô _).le).2 (Gu.trans DI)⟩,fd⟩
   calc S_in≤∑p∈(Á 1 B).filter Ê,(1:ℝ)/(p:ℝ):=Ë yF fun _ _ _=>by positivity
   _≤À (À (B:ℝ))+400:=ds B KN
   _≤À (À (Â (Æ (À X))))+400:=by
    have I7:(B:ℝ)≤Â (Æ (À X)):=í (Ô _).le;have Hy:(0:ℝ)<(B:ℝ):=by exact_mod_cast(by omega:0<B)
    have Bc:0<À (B:ℝ):=Ĵ (by exact_mod_cast(by omega:1<B));gcongr
   _=(1/2:ℝ)*À (À X)+400:=by rw[ì,f_ Ŕ.le];ring
  have Bl:S_in+S_out≤À (À X)+400:=by
   have b':ϊ i6 Ŀ:=Υ.2 fun p _ h1 h2=>h2 h1;have bu:i6∪Ŀ=AT:=Finset.filter_union_filter_not_eq _ _;rw[show S_in+S_out=∑p∈AT,(1:ℝ)/(p:ℝ)by rw[←bu,Ŏ b']];have GK:3≤⌊X⌋₊:=(ş ϖ.le).2 (by
    have h1:(3:ℝ)≤Â 1000000:=by linarith[Õ (1000000:ℝ)]
    have h2:Â 1000000+1≤Â (Â 1000000):=Õ _;norm_num;linarith);calc∑p∈AT,(1:ℝ)/(p:ℝ)≤À (À ((⌊X⌋₊:ℕ):ℝ))+400:=ds ⌊X⌋₊ GK
   _≤À (À X)+400:=by
    have GJ:((⌊X⌋₊:ℕ):ℝ)≤X:=í ϖ.le;have EQ:(0:ℝ)<((⌊X⌋₊:ℕ):ℝ):=by exact_mod_cast(by omega:0<⌊X⌋₊)
    have CD:0<À ((⌊X⌋₊:ℕ):ℝ):=Ĵ (by exact_mod_cast(by omega:1<⌊X⌋₊));gcongr
  have sh:∑p∈Ŀ,‖1-h0 p‖/(p:ℝ)≤(1/2:ℝ)*Æ ((À (À X)+800)*S_out):=by
   have cl:∀p∈Ŀ,‖1-h0 p‖/(p:ℝ)≤Æ (1/(p:ℝ))*Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)):=by
    intro p hp;have fd:p.Prime:=(Ã.1 (Ã.1 hp).1).2;have Cp:¬n6 p:=(Ã.1 hp).2;have xD:(0:ℝ)<(p:ℝ):=by exact_mod_cast fd.pos
    have C4:cK p=1:=by simp only[cK];rw[ğ];intro j hj q hq c0 yP;have rH:q=p:=(Ģ hq fd).1 c0;subst rH;exact Cp ⟨j,hj,yP⟩
    have CZ:h0 p=f p*È (-Å*ň*À (p:ℝ)):=by
     simp only[h0,fd.ne_zero,f8,C4,ĳ];congr 1;have JO:(p:ℂ)≠0:=by exact_mod_cast xD.ne'
     rw[æ JO,←Ć,←ā xD.le];congr 1;ring
    have BF:‖h0 p‖≤1:=oS p;have u4:‖1-h0 p‖^2≤2*(1-(h0 p).re):=by
     rw[cD,Ů];simp only[l9,dd,vl,eU,xf,neg_mul_neg];have JR:(h0 p).re^2+(h0 p).im^2≤1:=by
      calc(h0 p).re^2+(h0 p).im^2=‖h0 p‖^2:=by rw[cD,Ů];ring
      _≤1^2:=ě (Û _) BF 2
      _=1:=Bt 2
     nlinarith
    have g9:(h0 p).re=(f p*È (-Å*ň*À (p:ℝ))).re:=dp dM CZ;have yN:0≤2*(1-(f p*È (-Å*ň*À (p:ℝ))).re):=by rw[←g9];nlinarith[Ĉ ‖1-h0 p‖,u4]
    have HK:‖1-h0 p‖≤Æ (2*(1-(f p*È (-Å*ň*À (p:ℝ))).re)):=by rw[←g9,g0 (Û _) (by nlinarith[Ĉ ‖1-h0 p‖])];exact u4
    calc‖1-h0 p‖/(p:ℝ)≤Æ (2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ):=by gcongr
    _=Æ (1/(p:ℝ))*Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)):=by
     rw[←ϵ (by positivity)];have ũ:1/(p:ℝ)*(2*(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ))=(2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)^2:=by ring
     rw[ũ,nZ yN,kQ xD.le]
   have EV:=Finset.sum_mul_sq_le_sq_mul_sq Ŀ (fun p=>Æ (1/(p:ℝ))) (fun p=>Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)));have tA:∑p∈Ŀ,(Æ (1/(p:ℝ)))^2=S_out:=Ì rfl fun p _=>ϣ (by positivity);have tz:∑p∈Ŀ,(Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)))^2≤2*ĵ:=by
    have od:∀p∈AT,0≤(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ):=by
     intro p hp;have fd:p.Prime:=(Ã.1 hp).2;have xD:(0:ℝ)<(p:ℝ):=by exact_mod_cast fd.pos
     have hF:‖f p*È (-Å*ň*À (p:ℝ))‖≤1:=by
      rw[ä];have xT:‖È (-Å*ň*À (p:ℝ))‖=1:=by
       have:-Å*ň*À (p:ℝ)=↑(-(ň*À (p:ℝ)))*Å:=by push_cast;ring
       rw[this,ç]
      rw[xT,Ō];exact Dc p
     have pF:(f p*È (-Å*ň*À (p:ℝ))).re≤1:=(aB _).trans hF;exact ń (by linarith) xD.le
    have yG:∑p∈Ŀ,(Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)))^2=2*∑p∈Ŀ,(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ):=by rw[Þ];refine Ì rfl fun p hp=>?_;have gh:=od p (Ã.1 hp).1;rw[ϣ (by linarith[show 2*(1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ)=2*((1-(f p*È (-Å*ň*À (p:ℝ))).re)/(p:ℝ))by ring])];ring
    rw[yG];exact Ç (Ë (ϕ _ _) fun p hp _=>od p hp) (by norm_num)
   have q6:0≤S_out:=ó fun _ _=>by positivity
   have Hj:0≤2*ĵ:=by linarith[tz,ó (s:=Ŀ) fun p _=>Ĉ (Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)))]
   have vN:(∑p∈Ŀ,‖1-h0 p‖/(p:ℝ))^2≤S_out*((1/4:ℝ)*(À (À X)+800)):=by
    have ml:∑p∈Ŀ,‖1-h0 p‖/(p:ℝ)≤∑p∈Ŀ,Æ (1/(p:ℝ))*Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)):=Ð cl;have y8:0≤∑p∈Ŀ,‖1-h0 p‖/(p:ℝ):=ó fun _ _=>ń (Û _) (ß _);calc(∑p∈Ŀ,‖1-h0 p‖/(p:ℝ))^2≤(∑p∈Ŀ,Æ (1/(p:ℝ))*Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)))^2:=ě y8 ml 2
    _≤(∑p∈Ŀ,(Æ (1/(p:ℝ)))^2)*(∑p∈Ŀ,(Æ ((2*(1-(f p*È (-Å*ň*À (p:ℝ))).re))/(p:ℝ)))^2):=EV
    _≤S_out*(2*ĵ):=by rw[tA];exact Ç tz q6
    _≤S_out*((1/4:ℝ)*(À (À X)+800)):=by apply Ç _ q6;linarith
   have Bf:(∑p∈Ŀ,‖1-h0 p‖/(p:ℝ))^2≤((1/2:ℝ)*Æ ((À (À X)+800)*S_out))^2:=by rw[aP,ϣ (by positivity)];linarith
   nlinarith[ó (s:=Ŀ) fun p _=>ń (Û (1-h0 p)) (ß p),ū ((À (À X)+800)*S_out)]
  have uX:∑p∈k5,‖1-h0 p‖/(p:ℝ)≤4:=by
   have cl:∀p∈k5,‖1-h0 p‖/(p:ℝ)≤2/X:=by
    intro p hp;have tV:⌊X⌋₊<p:=(Ċ.1 (Ã.1 hp).1).1;have Kq:X<(p:ℝ):=à (ĸ X) (by exact_mod_cast tV);have h2:‖1-h0 p‖≤2:=(ap _ _).trans (by rw[ef];linarith[oS p]);calc‖1-h0 p‖/(p:ℝ)≤2/(p:ℝ):=by gcongr
    _≤2/X:=Ļ (by norm_num) ϖ Kq.le
   calc∑p∈k5,‖1-h0 p‖/(p:ℝ)≤∑_p∈k5,(2/X):=Ð cl
   _=(k5.card:ℝ)*(2/X):=by rw[ĥ,ś]
   _≤(N:ℝ)*(2/X):=by gcongr;have ő:k5⊆Á 1 N:=fun p hp=>Ä.2 ⟨(Ã.1 hp).2.one_lt.le,(Ċ.1 (Ã.1 hp).1).2⟩;have hc:=Ť ő;simp only[Ω,Đ]at hc;exact_mod_cast hc
   _≤(2*X)*(2/X):=by gcongr
   _=4:=by field_simp;ring
  have uR:0≤S_in:=ó fun _ _=>by positivity
  have sc:0≤S_out:=ó fun _ _=>by positivity
  have G0:=ga (L:=À (À X)+800) (by linarith) uR (by linarith) sc (by linarith);linarith[cG,uW,sh,uX,G0]
 have iO:=k4 h0 xR qX oS α (by omega:16≤N);have Ka:=f1 α (by linarith:2≤u);have uz:(1:ℂ)+Å*α≠0:=by intro h;have pG:=dp dM h;simp at pG
 have fi:(1:ℝ)≤‖(1:ℂ)+Å*α‖:=by
  have gQ:1≤‖(1:ℂ)+Å*α‖^2:=by rw[cD,Ů];simp only[eW,dd,df,jX,bX,jY,de,ik,eU,ii,Ϲ,ϸ,qn,ϫ,ĳ,iH];nlinarith
  nlinarith[Û ((1:ℂ)+Å*α)]
 have m7:(u:ℂ)^(1+Å*α)=(u:ℂ)*(u:ℂ)^(Å*α):=by rw[f7 _ _ (ľ.2 ϯ.ne'),Complex.cpow_one]
 have ox:‖(u:ℂ)^(Å*α)‖=1:=by
  rw[æ (ľ.2 ϯ.ne'),←ā ϯ.le];have:(À u:ℂ)*(Å*α)=↑(À u*α)*Å:=by push_cast;ring
  rw[this,ç]
 have vX:(∑n∈Á 1 N,h0 n*(n:ℂ)^(Å*α))-((u:ℂ)^(Å*α)/(1+Å*α))*bK=((∑n∈Á 1 N,h0 n*(n:ℂ)^(Å*α))-(bK/(N:ℂ))*(∑n∈Á 1 N,(n:ℂ)^(Å*α)))+(bK/(N:ℂ))*((∑n∈Á 1 N,(n:ℂ)^(Å*α))-(u:ℂ)^(1+Å*α)/(1+Å*α))+(bK/(N:ℂ))*((u:ℂ)-(N:ℂ))*((u:ℂ)^(Å*α)/(1+Å*α)):=by
  have Hh:(N:ℂ)≠0:=by exact_mod_cast(by omega:N≠0)
  rw[m7];field_simp[Hh,uz];ring
 have Ft:((ň:ℂ)-(t:ℂ))=(α:ℂ):=by simp only[α];push_cast;rfl
 rw[Ft,vX];have lP:‖bK/(N:ℂ)‖≤1:=by rw[d_,a2,Ű (by exact_mod_cast(by omega:0<N))];exact ko
 have v8:‖(bK/(N:ℂ))*((∑n∈Á 1 N,(n:ℂ)^(Å*α))-(u:ℂ)^(1+Å*α)/(1+Å*α))‖≤(2+4*|α|)*(À u+2):=by
  rw[ä];calc‖bK/(N:ℂ)‖*‖(∑n∈Á 1 N,(n:ℂ)^(Å*α))-(u:ℂ)^(1+Å*α)/(1+Å*α)‖≤1*((2+4*|α|)*(À u+2)):=Ĝ lP Ka (Û _) Œ
  _=(2+4*|α|)*(À u+2):=ĳ _
 have v7:‖(bK/(N:ℂ))*((u:ℂ)-(N:ℂ))*((u:ℂ)^(Å*α)/(1+Å*α))‖≤1:=by
  rw[ä,ä,d_ ((u:ℂ)^(Å*α)),ox];have Jx:‖(u:ℂ)-(N:ℂ)‖≤1:=by
   have:(u:ℂ)-(N:ℂ)=((u-(N:ℝ):ℝ):ℂ):=by push_cast;ring
   rw[this,Ø,Î (by linarith)];linarith
  have fu:1/‖(1:ℂ)+Å*α‖≤1:=(Ű (by linarith)).2 fi;calc‖bK/(N:ℂ)‖*‖(u:ℂ)-(N:ℂ)‖*(1/‖(1:ℂ)+Å*α‖)≤1*1*1:=Ĝ (Ĝ lP Jx (Û _) Œ) fu (by positivity) (by norm_num)
  _=1:=by norm_num
 have oI:(1/2:ℝ)*À X≤À (N:ℝ):=by
  have h4:À 4≤(1/2:ℝ)*À X:=by
   have:À 4≤4:=by linarith[Ò (by norm_num:(0:ℝ)<4)]
   linarith
  have h1:À (X/4)=À X-À 4:=ù ϖ.ne' (by norm_num);have h2:À (X/4)≤À (N:ℝ):=Ï (by positivity) uZ;linarith
 have c_:0<À X^(2/25:ℝ):=ü Ŕ _;have yx:1704*|α| *(N:ℝ)*E/À (N:ℝ)≤10000*u/À X^(2/25:ℝ):=by
  have E3:E≤À X^(857/1000:ℝ):=by
   calc E≤Â ((857/1000:ℝ)*À (À X)):=D2
   _=À X^(857/1000:ℝ):=by rw[ė Ŕ,Ş]
  have yV:À X^(1/16:ℝ)*À X^(857/1000:ℝ)*À X^(2/25:ℝ)≤À X:=by rw[←Į Ŕ,←Į Ŕ];have h1:À X^((1/16:ℝ)+857/1000+2/25)≤À X^(1:ℝ):=ê (by linarith) (by norm_num);simpa using h1
  have r3:0<À (N:ℝ):=by linarith
  rw[Ŗ r3 c_];calc 1704*|α| *(N:ℝ)*E*À X^(2/25:ℝ)≤1704*À X^(1/16:ℝ)*u*À X^(857/1000:ℝ)*À X^(2/25:ℝ):=by gcongr
  _=1704*u*(À X^(1/16:ℝ)*À X^(857/1000:ℝ)*À X^(2/25:ℝ)):=by ring
  _≤1704*u*À X:=by gcongr
  _≤10000*u*À (N:ℝ):=by nlinarith
 have yw:4*Æ (N:ℝ)≤1000*u/À X^(2/25:ℝ):=by
  rw[ă c_];have js:À X^(2/25:ℝ)≤À X:=by have:=ê (by linarith:(1:ℝ)≤À X) (by norm_num:(2/25:ℝ)≤1);simpa using this
  have mj:À X≤2*Æ X:=by
   have h1:À (Æ X)≤Æ X:=by have:=Õ (À (Æ X));rw[ĕ (be.2 ϖ)]at this;linarith
   rw[f_ ϖ.le]at h1;linarith
  have A9:Æ (N:ℝ)≤2*Æ X:=by
   have h1:(N:ℝ)≤4*X:=by linarith
   have h2:=Š h1;rw[ϵ (by norm_num),show Æ 4=2 by norm_num]at h2;exact h2
  calc 4*Æ (N:ℝ)*À X^(2/25:ℝ)≤4*(2*Æ X)*(2*Æ X):=by gcongr;exact js.trans mj
  _=16*(Æ X*Æ X):=by ring
  _=16*X:=by rw[Μ ϖ.le]
  _≤1000*u:=by linarith
 have yv:(2+4*|α|)*(À u+2)+1≤1000*u/À X^(2/25:ℝ):=by
  rw[ă c_];have yl:|α|≤À X:=ym.trans (by have:=ê (by linarith:(1:ℝ)≤À X) (by norm_num:(1/16:ℝ)≤1);simpa using this);have hV:À u≤2*À X:=by
   have h1:À u≤À (2*X):=Ï ϯ FB;rw[Χ (by norm_num) ϖ.ne']at h1;have:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
   linarith
  have js:À X^(2/25:ℝ)≤À X:=by have:=ê (by linarith:(1:ℝ)≤À X) (by norm_num:(2/25:ℝ)≤1);simpa using this
  have zl:(À X)^3≤X:=by
   have h1:À (X^(1/4:ℝ))≤X^(1/4:ℝ):=by have:=Õ (À (X^(1/4:ℝ)));rw[ĕ (ü ϖ _)]at this;linarith
   rw[bY ϖ]at h1;have oJ:À X≤4*X^(1/4:ℝ):=by linarith
   have Lu:(64:ℝ)≤X^(1/4:ℝ):=by
    have:(64:ℝ)^4≤X:=by
     have:(64:ℝ)^4≤Â 100:=by
      have h2:(2:ℝ)≤Â 1:=by linarith[Õ (1:ℝ)]
      calc(64:ℝ)^4=(2:ℝ)^24:=by norm_num
      _≤(2:ℝ)^100:=ύ (by norm_num) (by norm_num)
      _≤(Â 1)^100:=ě (by norm_num) h2 100
      _=Â 100:=by rw[←cy];norm_num
     have Ed:Â 100≤X:=by rw[←ĕ ϖ];exact î.2 nu
     linarith
    calc(64:ℝ)=((64:ℝ)^4)^(1/4:ℝ):=by rw[←χ,←Ϡ (by norm_num)];norm_num
    _≤X^(1/4:ℝ):=f4 (by positivity) this (by norm_num)
   calc(À X)^3≤(4*X^(1/4:ℝ))^3:=ě Ŕ.le oJ 3
   _=64*(X^(1/4:ℝ))^3:=by ring
   _≤X^(1/4:ℝ)*(X^(1/4:ℝ))^3:=by gcongr
   _=(X^(1/4:ℝ))^4:=by ring
   _=X:=by rw[←χ,←Ϡ ϖ.le];norm_num
  have DR:((2+4*|α|)*(À u+2)+1)*À X^(2/25:ℝ)≤20*(À X)^3:=by
   have h1:(2+4*|α|)*(À u+2)+1≤20*(À X)^2:=by nlinarith[cd α,Ö (by linarith:(1:ℝ)≤u)]
   calc((2+4*|α|)*(À u+2)+1)*À X^(2/25:ℝ)≤(20*(À X)^2)*À X:=Ĝ h1 js c_.le (by positivity)
   _=20*(À X)^3:=by ring
  linarith
 have iT:‖((∑n∈Á 1 N,h0 n*(n:ℂ)^(Å*α))-(bK/(N:ℂ))*(∑n∈Á 1 N,(n:ℂ)^(Å*α)))+(bK/(N:ℂ))*((∑n∈Á 1 N,(n:ℂ)^(Å*α))-(u:ℂ)^(1+Å*α)/(1+Å*α))+(bK/(N:ℂ))*((u:ℂ)-(N:ℂ))*((u:ℂ)^(Å*α)/(1+Å*α))‖≤‖(∑n∈Á 1 N,h0 n*(n:ℂ)^(Å*α))-(bK/(N:ℂ))*(∑n∈Á 1 N,(n:ℂ)^(Å*α))‖+‖(bK/(N:ℂ))*((∑n∈Á 1 N,(n:ℂ)^(Å*α))-(u:ℂ)^(1+Å*α)/(1+Å*α))‖+‖(bK/(N:ℂ))*((u:ℂ)-(N:ℂ))*((u:ℂ)^(Å*α)/(1+Å*α))‖:=(ϟ _ _).trans (ώ (ϟ _ _) aA);have p_:12000*u/À X^(2/25:ℝ)≤10^8*u/À X^(2/25:ℝ):=by gcongr;norm_num
 have z_:‖(∑n∈Á 1 N,h0 n*(n:ℂ)^(Å*α))-(bK/(N:ℂ))*(∑n∈Á 1 N,(n:ℂ)^(Å*α))‖≤4*Æ (N:ℝ)+1704*|α| *(N:ℝ)*E/À (N:ℝ):=iO;have AQ:10000*u/À X^(2/25:ℝ)+1000*u/À X^(2/25:ℝ)+1000*u/À X^(2/25:ℝ)=12000*u/À X^(2/25:ℝ):=by ring
 linarith[iT,z_,v8,v7,yx,yw,yv,AQ,p_]
end
section
open Finset Real
open scoped Classical BigOperators ArithmeticFunction.vonMangoldt
lemma ϲ{m n:ℕ}(hm:1≤ m)(hn:1≤n)(s:ℂ):((m*n:ℕ):ℂ)^(-s)=(m:ℂ)^(-s)*(n:ℂ)^(-s):=by rw[ź,←Ć m,←Ć n,ŧ (ß m) (ß n)]
lemma dZ{p:ℕ}(hp:1≤p)(k:ℕ)(s:ℂ):((p^k:ℕ):ℂ)^(-s)=((p:ℂ)^(-s))^k:=by induction k with|zero=>simp|succ k ih=>rw[ql,ql,ϲ (A1 k p hp) hp,ih]
lemma b1{h:ℕ→ℂ}(o1:∀n,‖h n‖≤1){s:ℂ}(hs:1<s.re):ï (fun a:ℕ=>if 1≤a then h a*(a:ℂ)^(-s)else 0):=by
 have no:ï (fun a:ℕ=>(a:ℝ)^(-s.re)):=by simpa[Ł (ß _)]using aL.mpr hs
 refine ż (g:=fun a:ℕ=>(a:ℝ)^(-s.re)) no fun a=>?_;by_cases ha:1≤a;·rw[ğ ha,ä,a0 ha,bk];exact ct (ϙ (ß a) _) (o1 a)
 ·rw[ĭ ha,aZ];exact ϙ (ß a) _
lemma dr{f g:ℕ→ℂ}(hf:ï (fun n=>‖f n‖))(hg:ï (fun n=>‖g n‖)):ï (fun p:ℕ×ℕ=>f p.1*g p.2):=by have h1:ï (fun p:ℕ×ℕ=>‖f p.1‖*‖g p.2‖):=LH hf hg (fun _=>Û _) (fun _=>Û _);exact ż h1 fun p=>by rw[ä]
lemma dw(P:Ŭ ℕ)(hP:∀p∈P,p.Prime){h:ℕ→ℂ}(ei:h 1=1)(ϰ:∀m n,h (m*n)=h m*h n)(o1:∀n,‖h n‖≤1){s:ℂ}(hs:1<s.re):∏p∈P,(1-h p*(p:ℂ)^(-s))⁻¹=∑' a:ℕ,if 1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈P)then h a*(a:ℂ)^(-s)else 0:=by
 classical
  have dF:=b1 o1 hs;induction P using ao with
  |empty=>
   rw[j1];symm;rw[tsum_eq_single 1];·simp[ei,k8]
   ·intro a ha;rw[ĭ];rintro⟨jf,y7⟩;have rT:1<a:=ed jf (Ne.symm ha);obtain⟨p,hp,c0⟩:=pa (by omega:a≠1);exact ϡ p (y7 p hp c0)
  |insert q S FO ih=>
   have hq:q.Prime:=hP q (ę q S);have hS:∀p∈S,p.Prime:=fun p hp=>hP p (ø hp);rw[Ŵ FO,ih hS];set w:ℂ:=h q*(q:ℂ)^(-s);have qB:‖w‖<1:=by
    simp only[w,ä,a0 hq.pos,bk];have Lg:(2:ℝ)≤(q:ℝ):=by exact_mod_cast hq.two_le
    have B4:(q:ℝ)^(-s.re)<1:=by rw[Ł (by linarith),inv_lt_one_iff₀];right;exact li (by linarith) (by linarith)
    exact(ct (ϙ (ß q) _) (o1 q)).trans_lt B4
   have cm:(1-w)⁻¹=∑' k:ℕ,w^k:=(nV qB).symm;have tf:ï (fun k:ℕ=>w^k):=summable_geometric_of_norm_lt_one qB;let fS:ℕ→ℂ:=fun a=>if 1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈S)then h a*(a:ℂ)^(-s)else 0;have qE:ï fS:=by
    refine ż (g:=fun a=>‖if 1≤a then h a*(a:ℂ)^(-s)else 0‖) dF.norm fun a=>?_;dsimp only[fS];by_cases h1:1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈S);·rw[ğ h1,ğ h1.1]
    ·rw[ĭ h1,aZ];exact Û _
   have rz:ï (fun p:ℕ×ℕ=>w^p.1*fS p.2):=dr tf.norm qE.norm;rw[cm];change(∑' k:ℕ,w^k)*(∑' a:ℕ,fS a)=_;rw[tf.tsum_mul_tsum qE rz];let ss:ℕ→ℂ:=fun n=>if 1≤n∧(∀p:ℕ,p.Prime→p∣n→p∈insert q S)then h n*(n:ℂ)^(-s)else 0;have A7:ï ss:=by
    refine ż (g:=fun a=>‖if 1≤a then h a*(a:ℂ)^(-s)else 0‖) dF.norm fun a=>?_;dsimp only[ss];by_cases h1:1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈insert q S);·rw[ğ h1,ğ h1.1]
    ·rw[ĭ h1,aZ];exact Û _
   symm;refine Ϣ (fun p=>q^p.1.1*p.1.2) ?_ ?_ ?_
   ·intro⟨⟨fb,ϋ⟩,h1⟩⟨⟨gO,a₂⟩,h2⟩ũ;dsimp only at ũ;simp only[ċ,dP]at h1 h2;have jf:1≤ϋ∧(∀p:ℕ,p.Prime→p∣ϋ→p∈S):=by by_contra bh;apply h1;simp only[fS,ĭ bh,Ϲ]
    have Bi:1≤a₂∧(∀p:ℕ,p.Prime→p∣a₂→p∈S):=by by_contra bh;apply h2;simp only[fS,ĭ bh,Ϲ]
    have B7:¬q∣ϋ:=fun hd=>FO (jf.2 q hq hd);have B6:¬q∣a₂:=fun hd=>FO (Bi.2 q hq hd);have gE:fb=gO:=by have hZ:=Eg (fun n=>n.factorization q) ũ;rw[Ũ (Ŋ hq.pos fb).ne' (by omega),Ũ (Ŋ hq.pos gO).ne' (by omega)]at hZ;simp only[ϝ,hq.factorization_pow,ŋ,Ď B7,Ď B6,ϫ]at hZ;exact hZ
    subst gE;have jG:ϋ=a₂:=ο (Ŋ hq.pos fb) ũ;exact Subtype.ext (Prod.ext rfl jG)
   ·intro n hn;simp only[ċ,dP]at hn;have xF:1≤n∧(∀p:ℕ,p.Prime→p∣n→p∈insert q S):=by by_contra bh;exact hn (ĭ bh)
    let k:=n.factorization q;let a:=n/q^k;have c0:q^k∣n:=ł n q;have es:q^k*a=n:=ÿ c0;have jf:1≤a:=by by_contra mc;push Not at mc;interval_cases a;simp at es;omega
    have B5:¬q∣a:=by
     intro JG;have d6:q^(k+1)∣n:=by rw[←es,ql];exact mul_dvd_mul_left (q^k) JG
     have bV:=(hq.pow_dvd_iff_le_factorization (by omega)).mp d6;omega
    have G3:∀p:ℕ,p.Prime→p∣a→p∈S:=by
     intro p hp EC;have sL:p∣n:=es▸bo EC (q^k);rcases â.mp (xF.2 p hp sL)with rfl|JN;·exact absurd EC B5
     ·exact JN
    have cZ:(k,a)∈rm (fun p:ℕ×ℕ=>w^p.1*fS p.2):=by
     simp only[ċ,dP];intro eH;apply hn;have pJ:∀j:ℕ,h (q^j)=(h q)^j:=by intro j;induction j with|zero=>simp[ei]|succ j Fn=>rw[ql,ql,ϰ,Fn]
     have fj:1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈S):=⟨jf,G3⟩;have kZ:ss n=w^k*fS a:=by simp only[ss,ğ xF,fS,ğ fj,w];rw[←es,ϰ,ϲ (Ŋ hq.pos k) jf,pJ k,dZ hq.pos k,aP];ring
     change ss n=0;rw[kZ];exact eH
    exact⟨⟨(k,a),cZ⟩,es⟩
   ·rintro⟨⟨k,a⟩,IE⟩;dsimp only;simp only[ċ,dP]at IE;have ha:1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈S):=by by_contra bh;apply IE;simp only[fS,ĭ bh,Ϲ]
    have pJ:∀j:ℕ,h (q^j)=(h q)^j:=by intro j;induction j with|zero=>simp[ei]|succ j Fn=>rw[ql,ql,ϰ,Fn]
    have yR:1≤q^k*a∧(∀p:ℕ,p.Prime→p∣q^k*a→p∈insert q S):=by
     refine⟨ab (Ŋ hq.pos k) ha.1,fun p hp EC=>?_⟩;rcases hp.dvd_mul.mp EC with hpq|gC;·have:=(Ģ hp hq).mp (hp.dvd_of_dvd_pow hpq);rw[this];exact ę q S
     ·exact ø (ha.2 p hp gC)
    simp only[ss,ğ yR,fS,ğ ha,w];rw[ϰ,ϲ (Ŋ hq.pos k) ha.1,pJ k,dZ hq.pos k,aP];ring
lemma ev(Ŀ:Ŭ ℕ)(ŗ:Ŭ ℕ)(I:ℕ→Ŭ ℕ)(DJ:∀p∈Ŀ,p.Prime)(hI:∀j∈ŗ,∀p∈I j,p.Prime)(fV:∀j∈ŗ,ϊ Ŀ (I j))(iv:∀fc∈ŗ,∀fO∈ŗ,fc≠fO→ϊ (I fc) (I fO)){h:ℕ→ℂ}(ei:h 1=1)(ϰ:∀m n,h (m*n)=h m*h n)(o1:∀n,‖h n‖≤1){s:ℂ}(hs:1<s.re):(∏p∈Ŀ,(1-h p*(p:ℂ)^(-s))⁻¹)*(∏j∈ŗ,((∏p∈I j,(1-h p*(p:ℂ)^(-s))⁻¹)-1))=∑' a:ℕ,if 1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈Ŀ∪ŗ.biUnion I)∧(∀j∈ŗ,∃p∈I j,p∣a)then h a*(a:ℂ)^(-s)else 0:=by
 classical
  have dF:=b1 o1 hs;induction ŗ using ao with
  |empty=>simp only[j1,Ō,Finset.biUnion_empty,Finset.union_empty,ϡ,false_implies,implies_true,H4];exact dw Ŀ DJ ei ϰ o1 hs
  |insert b4 J p2 ih=>
   have ra:∀p∈I b4,p.Prime:=hI b4 (ę b4 J);have DX:∀j∈J,∀p∈I j,p.Prime:=fun j hj=>hI j (ø hj);have oV:∀j∈J,ϊ Ŀ (I j):=fun j hj=>fV j (ø hj);have r2:∀fc∈J,∀fO∈J,fc≠fO→ϊ (I fc) (I fO):=fun fc h1 fO h2 d7=>iv fc (ø h1) fO (ø h2) d7;have gi:ϊ (Ŀ∪J.biUnion I) (I b4):=by rw[md];refine⟨fV b4 (ę b4 J),?_⟩;rw[Finset.disjoint_biUnion_left];intro j hj;exact iv j (ø hj) b4 (ę b4 J) (fun ũ=>p2 (ũ▸hj))
   rw[Ŵ p2,←ķ,Ş (∏p∈Ŀ,_),ķ,ih DX oV r2];let fB:ℕ→ℂ:=fun b=>if 1<b∧(∀p:ℕ,p.Prime→p∣b→p∈I b4)then h b*(b:ℂ)^(-s)else 0;have zJ:(∏p∈I b4,(1-h p*(p:ℂ)^(-s))⁻¹)-1=∑' b:ℕ,fB b:=by
    rw[dw (I b4) ra ei ϰ o1 hs];let yc:ℕ→ℂ:=fun b=>if 1≤b∧(∀p:ℕ,p.Prime→p∣b→p∈I b4)then h b*(b:ℂ)^(-s)else 0;have Io:ï yc:=by
     refine ż (g:=fun a=>‖if 1≤a then h a*(a:ℂ)^(-s)else 0‖) dF.norm fun a=>?_;dsimp only[yc];by_cases h1:1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈I b4);·rw[ğ h1,ğ h1.1]
     ·rw[ĭ h1,aZ];exact Û _
    have qH:ï fB:=by
     refine ż (g:=fun a=>‖if 1≤a then h a*(a:ℂ)^(-s)else 0‖) dF.norm fun a=>?_;dsimp only[fB];by_cases h1:1<a∧(∀p:ℕ,p.Prime→p∣a→p∈I b4);·rw[ğ h1,ğ (Ei h1.1)]
     ·rw[ĭ h1,aZ];exact Û _
    have ő:∀b:ℕ,yc b=(if b=1 then(1:ℂ)else 0)+fB b:=by
     intro b;by_cases uH:b=1;·subst uH;simp[yc,fB,ei,k8]
     ·rw[ĭ uH,iH];by_cases bV:1≤b;·have kc:1<b:=ed bV (Ne.symm uH);simp[yc,fB,bV,kc]
      ·have kc:¬1<b:=by omega
       simp[yc,fB,bV,kc]
    have g8:∑' b:ℕ,yc b=1+∑' b:ℕ,fB b:=by
     calc∑' b:ℕ,yc b=∑' b:ℕ,((if b=1 then(1:ℂ)else 0)+fB b):=ό ő
     _=(∑' b:ℕ,if b=1 then(1:ℂ)else 0)+∑' b:ℕ,fB b:=(gq (s:={1}) (fun b hb=>by simp[ϓ.not.mp hb])).tsum_add qH
     _=1+∑' b:ℕ,fB b:=by rw[LB]
    rw[g8];ring
   rw[zJ];let fA:ℕ→ℂ:=fun a=>if 1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈Ŀ∪J.biUnion I)∧(∀j∈J,∃p∈I j,p∣a)then h a*(a:ℂ)^(-s)else 0;have xA:ï fA:=by
    refine ż (g:=fun a=>‖if 1≤a then h a*(a:ℂ)^(-s)else 0‖) dF.norm fun a=>?_;dsimp only[fA];by_cases h1:1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈Ŀ∪J.biUnion I)∧(∀j∈J,∃p∈I j,p∣a);·rw[ğ h1,ğ h1.1]
    ·rw[ĭ h1,aZ];exact Û _
   have qH:ï fB:=by
    refine ż (g:=fun a=>‖if 1≤a then h a*(a:ℂ)^(-s)else 0‖) dF.norm fun a=>?_;dsimp only[fB];by_cases h1:1<a∧(∀p:ℕ,p.Prime→p∣a→p∈I b4);·rw[ğ h1,ğ (Ei h1.1)]
    ·rw[ĭ h1,aZ];exact Û _
   have yB:ï (fun p:ℕ×ℕ=>fB p.1*fA p.2):=dr qH.norm xA.norm;change(∑' b:ℕ,fB b)*(∑' a:ℕ,fA a)=_;rw[qH.tsum_mul_tsum xA yB];let fC:ℕ→ℂ:=fun c=>if 1≤c∧(∀p:ℕ,p.Prime→p∣c→p∈Ŀ∪(insert b4 J).biUnion I)∧(∀j∈insert b4 J,∃p∈I j,p∣c)then h c*(c:ℂ)^(-s)else 0;symm;refine Ϣ (fun p=>p.1.1*p.1.2) ?_ ?_ ?_
   ·intro⟨⟨jM,ϋ⟩,h1⟩⟨⟨b₂,a₂⟩,h2⟩ũ;dsimp only at ũ;simp only[ċ,dP]at h1 h2;have uH:1<jM∧(∀p:ℕ,p.Prime→p∣jM→p∈I b4):=by by_contra bh;apply h1;simp only[fB,ĭ bh,ϸ]
    have jf:1≤ϋ∧(∀p:ℕ,p.Prime→p∣ϋ→p∈Ŀ∪J.biUnion I)∧(∀j∈J,∃p∈I j,p∣ϋ):=by by_contra bh;apply h1;simp only[fA,ĭ bh,Ϲ]
    have GY:1<b₂∧(∀p:ℕ,p.Prime→p∣b₂→p∈I b4):=by by_contra bh;apply h2;simp only[fB,ĭ bh,ϸ]
    have Bi:1≤a₂∧(∀p:ℕ,p.Prime→p∣a₂→p∈Ŀ∪J.biUnion I)∧(∀j∈J,∃p∈I j,p∣a₂):=by by_contra bh;apply h2;simp only[fA,ĭ bh,Ϲ]
    have IP:Ľ jM ϋ:=by refine fD fun p hp ka gC=>?_;exact č.mp gi (jf.2.1 p hp gC) (uH.2 p hp ka)
    have IN:Ľ b₂ a₂:=by refine fD fun p hp ka gC=>?_;exact č.mp gi (Bi.2.1 p hp gC) (GY.2 p hp ka)
    have r6:Ľ jM a₂:=by refine fD fun p hp ka gC=>?_;exact č.mp gi (Bi.2.1 p hp gC) (uH.2 p hp ka)
    have r5:Ľ b₂ ϋ:=by refine fD fun p hp ka gC=>?_;exact č.mp gi (jf.2.1 p hp gC) (GY.2 p hp ka)
    have w2:jM∣b₂:=r6.dvd_of_dvd_mul_right ⟨ϋ,ũ.symm⟩;have w1:b₂∣jM:=r5.dvd_of_dvd_mul_right ⟨a₂,ũ⟩;have uG:jM=b₂:=gT w2 w1;subst uG;have jG:ϋ=a₂:=ο (by omega) ũ;exact Subtype.ext (Prod.ext rfl jG)
   ·intro c hc;simp only[ċ,dP]at hc;have mO:1≤c∧(∀p:ℕ,p.Prime→p∣c→p∈Ŀ∪(insert b4 J).biUnion I)∧(∀j∈insert b4 J,∃p∈I j,p∣c):=by by_contra bh;exact hc (ĭ bh)
    let b:ℕ:=∏p∈c.primeFactors.filter (fun p=>p∈I b4),p^(c.factorization p);let a:ℕ:=∏p∈c.primeFactors.filter (fun p=>p∉I b4),p^(c.factorization p);have x0:b*a=c:=by simp only[b,a];rw[cg];exact Ϙ (by omega)
    have cI:0<b:=cR fun p hp=>Ŋ (è.mp (Ã.mp hp).1).1.pos _;have bw:0<a:=cR fun p hp=>Ŋ (è.mp (Ã.mp hp).1).1.pos _;have z8:1<b:=by obtain⟨fN,tO,yT⟩:=mO.2.2 b4 (ę b4 J);have kD:fN.Prime:=ra fN tO;have mF:fN∈c.primeFactors.filter (fun p=>p∈I b4):=Ã.mpr ⟨è.mpr ⟨kD,yT,by omega⟩,tO⟩;have Dd:1≤c.factorization fN:=Ρ (mY.mp (è.mp (Ã.mp mF).1|>fun h=>κ c▸è.mpr h));have zU:fN^c.factorization fN∣b:=Finset.dvd_prod_of_mem _ mF;have bV:fN^c.factorization fN≤b:=Ī cI zU;have h1:1<fN^c.factorization fN:=one_lt_pow₀ kD.one_lt (by omega);omega
    have mP:∀p:ℕ,p.Prime→p∣b→p∈I b4:=by intro p hp ka;obtain⟨q,hq,hpq⟩:=hp.prime.dvd_finset_prod_iff _|>.mp ka;have rH:q.Prime:=(è.mp (Ã.mp hq).1).1;have ũ:=(Ģ hp rH).mp (hp.dvd_of_dvd_pow hpq);rw[ũ];exact(Ã.mp hq).2
    have r':∀p:ℕ,p.Prime→p∣a→p∈Ŀ∪J.biUnion I:=by
     intro p hp gC;obtain⟨q,hq,hpq⟩:=hp.prime.dvd_finset_prod_iff _|>.mp gC;have rH:q.Prime:=(è.mp (Ã.mp hq).1).1;have ũ:=(Ģ hp rH).mp (hp.dvd_of_dvd_pow hpq);have v9:p∉I b4:=ũ▸(Ã.mp hq).2;have FY:p∣c:=x0▸bo gC b;have cZ:=mO.2.1 p hp FY;rw[pb,Ğ,Ğ]at cZ;rcases cZ with y2|v_|F2;·exact aJ _ y2
     ·exact absurd v_ v9
     ·exact bH _ F2
    have G2:∀j∈J,∃p∈I j,p∣a:=by
     intro j hj;obtain⟨p,qQ,FY⟩:=mO.2.2 j (ø hj);have hh:p.Prime:=DX j hj p qQ;have pS:p∉I b4:=fun h=>č.mp (iv j (ø hj) b4 (ę b4 J) (fun ũ=>p2 (ũ▸hj))) qQ h;have gC:p∣a:=by
      rcases hh.dvd_mul.mp (x0.symm▸FY)with ka|gC;·exact absurd (mP p hh ka) pS
      ·exact gC
     exact⟨p,qQ,gC⟩
    have cZ:(b,a)∈rm (fun p:ℕ×ℕ=>fB p.1*fA p.2):=by
     simp only[ċ,dP];intro eH;apply hc;have DB:1<b∧(∀p:ℕ,p.Prime→p∣b→p∈I b4):=⟨z8,mP⟩;have fj:1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈Ŀ∪J.biUnion I)∧(∀j∈J,∃p∈I j,p∣a):=⟨bw,r',G2⟩;have kZ:fC c=fB b*fA a:=by simp only[fC,ğ mO,fB,ğ DB,fA,ğ fj];rw[←x0,ϰ,ϲ (by omega) bw];ring
     change fC c=0;rw[kZ];exact eH
    exact⟨⟨(b,a),cZ⟩,x0⟩
   ·rintro⟨⟨b,a⟩,x0⟩;dsimp only;simp only[ċ,dP]at x0;have hb:1<b∧(∀p:ℕ,p.Prime→p∣b→p∈I b4):=by by_contra bh;apply x0;simp only[fB,ĭ bh,ϸ]
    have ha:1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈Ŀ∪J.biUnion I)∧(∀j∈J,∃p∈I j,p∣a):=by by_contra bh;apply x0;simp only[fA,ĭ bh,Ϲ]
    have mO:1≤b*a∧(∀p:ℕ,p.Prime→p∣b*a→p∈Ŀ∪(insert b4 J).biUnion I)∧(∀j∈insert b4 J,∃p∈I j,p∣b*a):=by
     refine⟨ab (by omega) ha.1,?_,?_⟩
     ·intro p hp FZ;rw[pb,Ğ,Ğ];rcases hp.dvd_mul.mp FZ with ka|gC;·exact Or.inr (Or.inl (hb.2 p hp ka))
      ·rcases Ğ.mp (ha.2.1 p hp gC)with h1|h2;·exact Or.inl h1
       ·exact Or.inr (Or.inr h2)
     ·intro j hj;rcases â.mp hj with rfl|CU;·obtain⟨p,hp,ka⟩:=pa (by omega:b≠1);exact⟨p,hb.2 p hp ka,k7 ka a⟩
      ·obtain⟨p,qQ,gC⟩:=ha.2.2 j CU;exact⟨p,qQ,bo gC b⟩
    simp only[fC,ğ mO,fB,ğ hb,fA,ğ ha];rw[ϰ,ϲ (by omega) ha.1];ring
lemma aK{z:ℂ}(hz:‖z‖≤1/10):‖(1-z)⁻¹‖≤Â (z.re+2*‖z‖^2):=by
 have rh:0<‖1-z‖:=by
  have h1:1-‖z‖≤‖1-z‖:=by have:=eQ (1:ℂ) z;simpa using this
  linarith
 rw[mr,inv_le_iff_one_le_mul₀ rh];have gQ:1≤‖1-z‖^2*Â (2*z.re+4*‖z‖^2):=by
  rw[show Â (2*z.re+4*‖z‖^2)=(Â (-(2*z.re+4*‖z‖^2)))⁻¹by rw[ϑ,K1],←bP,cM (Ô _)];set t:ℝ:=-(2*z.re+4*‖z‖^2);have hx:|z.re|≤‖z‖:=dg z;have m_:|t|≤1:=by
   simp only[t,Bx];calc|2*z.re+4*‖z‖^2|≤|2*z.re|+|4*‖z‖^2|:=gu _ _
   _=2*|z.re|+4*‖z‖^2:=by rw[c2,c2];simp[Ŝ (Ĉ ‖z‖)]
   _≤2*(1/10)+4*(1/10)^2:=by nlinarith[Û z]
   _≤1:=by norm_num
  have lM:=Real.exp_bound m_ (n:=3) (by norm_num);simp only[ŕ,Finset.sum_range_zero,iH,xh,Nat.factorial_zero,Ţ,Bv,mo,Nat.factorial_one,Nat.factorial_two,jb]at lM;have h3:(3:ℕ).factorial=6:=by decide
  rw[h3]at lM;have jC:Â t≤1+t+t^2/2+|t|^3:=by
   have h1:=(cP.mp lM).2;have h2:|t|^3*(((3:ℕ).succ:ℝ)/((6:ℝ)*3))≤|t|^3:=by
    have:(((3:ℕ).succ:ℝ)/((6:ℝ)*3))≤1:=by norm_num
    nlinarith[l3 (cd t) 3]
   linarith
  have wb:‖1-z‖^2=1-2*z.re+‖z‖^2:=by rw[←ϧ,←ϧ,Ů,Ů];simp;ring
  have uJ:|t|≤(12/5:ℝ)*‖z‖:=by
   simp only[t,Bx];calc|2*z.re+4*‖z‖^2|≤2*|z.re|+4*‖z‖^2:=by have:=gu (2*z.re) (4*‖z‖^2);rw[c2,c2]at this;simpa[Ŝ (Ĉ ‖z‖)]using this
   _≤2*‖z‖+4*(1/10)*‖z‖:=by nlinarith[Û z]
   _=(12/5:ℝ)*‖z‖:=by ring
  have yz:t^2≤(144/25:ℝ)*‖z‖^2:=by have:|t|^2≤((12/5:ℝ)*‖z‖)^2:=ě (cd t) uJ 2;rw[HZ]at this;linarith
  have JB:|t|^3≤(1728/1250:ℝ)*‖z‖^2:=by
   have h1:|t|^3≤((12/5:ℝ)*‖z‖)^3:=ě (cd t) uJ 3;have h2:‖z‖^3≤(1/10:ℝ)*‖z‖^2:=by nlinarith[Ĉ ‖z‖,Û z]
   nlinarith
  rw[wb];simp only[t]at jC;nlinarith[Ĉ ‖z‖]
 have tz:1^2≤(‖1-z‖*Â (z.re+2*‖z‖^2))^2:=by
  have:(‖1-z‖*Â (z.re+2*‖z‖^2))^2=‖1-z‖^2*Â (2*z.re+4*‖z‖^2):=by rw[aP,sq (Â _),←ñ];congr 2;ring
  linarith
 nlinarith[š rh.le (Ô (z.re+2*‖z‖^2)).le]
lemma ff{D S:ℝ}(Lr:0≤D)(KJ:D≤2*S):Â (-D)+Â (-S)≤(1+Â (-S))*Â (-D/2):=by
 have Ih:0≤1-Â (-D/2):=by have:Â (-D/2)≤1:=ϥ.mpr (by linarith);linarith
 have FB:0≤1-Â (D/2-S):=by have:Â (D/2-S)≤1:=ϥ.mpr (by linarith);linarith
 have fR:0≤(1-Â (-D/2))*(1-Â (D/2-S)):=š Ih FB;have jw:Â (-D/2)*Â (D/2-S)=Â (-S):=by rw[←ñ];congr 1;ring
 have h1:Â (-D/2)+Â (D/2-S)≤1+Â (-S):=by linarith
 have h2:=Ñ h1 (Ô (-D/2)).le;have h3:Â (-D/2)*Â (-D/2)=Â (-D):=by rw[←ñ];congr 1;ring
 have h4:Â (D/2-S)*Â (-D/2)=Â (-S):=by rw[←ñ];congr 1;ring
 linarith
lemma gK(S:Ŭ ℕ)(hS:∀p∈S,2≤p):∑p∈S,(1:ℝ)/(p:ℝ)^2≤2:=by
 by_cases d7:S.Nonempty
 ·set M:=S.max' d7;have ő:S⊆Á 2 M:=fun p hp=>Ä.mpr ⟨hS p hp,e7 S p hp⟩;calc∑p∈S,(1:ℝ)/(p:ℝ)^2≤∑p∈Á 2 M,(1:ℝ)/(p:ℝ)^2:=Ë ő fun _ _ _=>by positivity
  _≤∑p∈Á 2 M,((1:ℝ)/((p-1:ℕ):ℝ)-1/(p:ℝ)):=by
   refine Ð fun p hp=>?_;simp only[Ä]at hp;have l':0<(p-1:ℕ):=by omega
   have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast(by omega:0<p)
   have nq:(0:ℝ)<((p-1:ℕ):ℝ):=by exact_mod_cast l'
   have bU:(1:ℝ)/((p-1:ℕ):ℝ)-1/(p:ℝ)=1/(((p-1:ℕ):ℝ)*(p:ℝ)):=by
    have ζ:((p-1:ℕ):ℝ)=(p:ℝ)-1:=by rw[Ź (by omega:1≤p),Ţ]
    rw[ζ];field_simp[ý.ne',(by linarith:(p:ℝ)-1≠0)];ring
   rw[bU];apply ã (by positivity);have bV:((p-1:ℕ):ℝ)≤(p:ℝ):=by exact_mod_cast ig p 1
   nlinarith
  _≤1:=by
   have gc:∀N:ℕ,1≤N→∑p∈Á 2 N,((1:ℝ)/((p-1:ℕ):ℝ)-1/(p:ℝ))=1-1/(N:ℝ):=by
    intro N hN;induction N with
    |zero=>omega
    |succ m ih=>
     by_cases hm:m=0;·subst hm;simp
     ·have gD:1≤ m:=by omega
      have cA:Á 2 (m+1)=insert (m+1) (Á 2 m):=by ext x;simp only[Ä,â];omega
      rw[cA,å (by simp),ih gD];simp
   have x5:1≤M:=by obtain⟨p,hp⟩:=d7;have:=hS p hp;have:=e7 S p hp;omega
   rw[gc M x5];have:0≤(1:ℝ)/(M:ℝ):=by positivity
   linarith
  _≤2:=by norm_num
 ·rw[j2.mp d7];simp
lemma fJ(J:Ŭ ℕ)(hJ:∀j∈J,2≤j):∑j∈J,(j:ℝ)^(-(9/5:ℝ))≤3:=by
 by_cases d7:J.Nonempty
 ·set M:=J.max' d7;have ő:J⊆Á 2 M:=fun j hj=>Ä.mpr ⟨hJ j hj,e7 J j hj⟩;have fh:∀k:ℕ,2≤k→(k:ℝ)^(-(9/5:ℝ))≤(5/4:ℝ)*(((k-1:ℕ):ℝ)^(-(4/5:ℝ))-(k:ℝ)^(-(4/5:ℝ))):=by
   intro k hk;have iY:(1:ℝ)≤((k-1:ℕ):ℝ):=by exact_mod_cast(by omega:1≤k-1)
   have wv:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw[Ź (by omega:1≤k),Ţ]
   have hint:gA (fun x:ℝ=>x^(-(9/5:ℝ))) ô ((k-1:ℕ):ℝ) (k:ℝ):=by refine(Fk ?_);intro x hx;rw[ĺ (by exact_mod_cast ig k 1)]at hx;exact(Real.continuousAt_rpow_const x (-(9/5:ℝ)) (Or.inl (by linarith[hx.1]))).continuousWithinAt
   have h1:(k:ℝ)^(-(9/5:ℝ))≤∫x in((k-1:ℕ):ℝ)..(k:ℝ),x^(-(9/5:ℝ)):=by
    have lL:(k:ℝ)^(-(9/5:ℝ))=∫_ in((k-1:ℕ):ℝ)..(k:ℝ),(k:ℝ)^(-(9/5:ℝ)):=by rw[cx,œ,wv];ring
    rw[lL];refine gr (by exact_mod_cast ig k 1) ib hint fun x hx=>?_;exact eY (by linarith[hx.1,iY]) hx.2 (by norm_num)
   have h2:∫x in((k-1:ℕ):ℝ)..(k:ℝ),x^(-(9/5:ℝ))=(5/4:ℝ)*(((k-1:ℕ):ℝ)^(-(4/5:ℝ))-(k:ℝ)^(-(4/5:ℝ))):=by rw[bA (Or.inr ⟨by norm_num,fun h0=>by rw[ĺ (by exact_mod_cast ig k 1)]at h0;linarith[h0.1,iY]⟩)];norm_num;ring
   linarith
  have gc:∀N:ℕ,1≤N→∑k∈Á 2 N,(((k-1:ℕ):ℝ)^(-(4/5:ℝ))-(k:ℝ)^(-(4/5:ℝ)))=1-(N:ℝ)^(-(4/5:ℝ)):=by
   intro N hN;induction N with
   |zero=>omega
   |succ m ih=>
    by_cases hm:m=0;·subst hm;simp
    ·have gD:1≤ m:=by omega
     have cA:Á 2 (m+1)=insert (m+1) (Á 2 m):=by ext x;simp only[Ä,â];omega
     rw[cA,å (by simp),ih gD];simp
  have x5:1≤M:=by obtain⟨j,hj⟩:=d7;have:=hJ j hj;have:=e7 J j hj;omega
  calc∑j∈J,(j:ℝ)^(-(9/5:ℝ))≤∑j∈Á 2 M,(j:ℝ)^(-(9/5:ℝ)):=Ë ő fun _ _ _=>ϙ (ß _) _
  _≤∑k∈Á 2 M,(5/4:ℝ)*(((k-1:ℕ):ℝ)^(-(4/5:ℝ))-(k:ℝ)^(-(4/5:ℝ))):=Ð fun k hk=>fh k (Ä.mp hk).1
  _=(5/4:ℝ)*(1-(M:ℝ)^(-(4/5:ℝ))):=by rw[←Þ,gc M x5]
  _≤3:=by have:0≤(M:ℝ)^(-(4/5:ℝ)):=ϙ (ß M) _;linarith
 ·rw[j2.mp d7];simp
lemma Ϧ{z:ℂ}(hz:‖z‖≤1)(t r:ℝ):|(z*È (-Å*(t:ℂ)*(r:ℂ))).re|≤1:=by
 calc|(z*È (-Å*(t:ℂ)*(r:ℂ))).re|≤‖z*È (-Å*(t:ℂ)*(r:ℂ))‖:=dg _
 _=‖z‖*Â (-Å*(t:ℂ)*(r:ℂ)).re:=by rw[ä,f6]
 _≤1:=by
  have FK:(-Å*(t:ℂ)*(r:ℂ)).re=0:=by simp[df,ii,bX,de]
  rw[FK,jT,Ō];exact hz
lemma gM(Y:ℝ)(hY:Â 100≤Y):∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1:ℝ)/(p:ℝ)≤À (À Y)+250:=by
 set N:=⌊Y⌋₊;have vn:2≤N:=į (by
  have:(100:ℝ)≤Â 100:=by linarith[Õ (100:ℝ)]
  push_cast;linarith);have xH:=(cP.mp (ax aA vn)).2;have uV:(Á 1 N).filter Ê=insert 2 ((ĉ 2 N).filter Ê):=by
  ext p;simp only[Ã,Ä,â,Ċ];constructor
  ·rintro⟨⟨_,h2⟩,hp⟩;by_cases iA:p=2;·exact Or.inl iA
   ·exact Or.inr ⟨⟨by have:=hp.two_le;omega,h2⟩,hp⟩
  ·rintro(rfl|⟨⟨h1,h2⟩,hp⟩);·exact⟨⟨by norm_num,vn⟩,Bz⟩
   ·exact⟨⟨by omega,h2⟩,hp⟩
 have A8:∑p∈(Á 1 N).filter Ê,(1:ℝ)/(p:ℝ)=1/2+∑p∈(ĉ 2 N).filter Ê,(1:ℝ)/(p:ℝ):=by rw[uV,å (by simp)];norm_num
 have lC:À (N:ℝ)≤À Y:=Ï (by exact_mod_cast(by omega:0<N)) (í (by linarith[Ô 100]));have lD:(1/2:ℝ)≤À 2:=by linarith[j0]
 have jz:À (À (N:ℝ)/À 2)≤À (À Y)+1:=by
  have is:0<À (N:ℝ):=Ĵ (by exact_mod_cast(by omega:1<N));rw[ù is.ne' (by linarith)];have h1:À (À (N:ℝ))≤À (À Y):=Ï is lC;have h2:-1≤À (À 2):=by
   have h3:Â (-1)≤À 2:=by
    have:Â (-1)≤1/2:=by rw[ϑ,ϴ];exact nW (by norm_num) (by linarith[Real.exp_one_gt_d9])
    linarith
   have:=Ï (Ô (-1)) h3;rwa[ì]at this
  linarith
 have Eb:160/À 2≤240:=by rw[Ė (by linarith)];linarith[j0]
 have z4:((2:ℕ):ℝ)=2:=by norm_num
 rw[z4]at xH;linarith
lemma fs(P:Ŭ ℕ)(hP:∀p∈P,p.Prime)(h:ℕ→ℂ)(s:ℂ)(da:∀p:ℕ,p.Prime→‖h p*(p:ℂ)^(-s)‖≤1/(p:ℝ)):‖∏p∈P,(1-h p*(p:ℂ)^(-s))⁻¹‖≤256*Â (∑p∈P,(h p*(p:ℂ)^(-s)).re+2*∑p∈P,(1:ℝ)/(p:ℝ)^2):=by
 rw[eR];let bz:=P.filter (fun p=>p<11);let ek:=P.filter (fun p=>¬p<11);rw[←cg P (fun p=>p<11)];have rF:∏p∈bz,‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤256*Â (∑p∈bz,(h p*(p:ℂ)^(-s)).re):=by
  have bJ:bz.card≤4:=by
   have ő:bz⊆{2,3,5,7}:=by intro p hp;have h1:=Ã.mp hp;have hh:p.Prime:=hP p h1.1;have kc:p<11:=h1.2;have h2:2≤p:=hh.two_le;interval_cases p<;>first|(simp;done)|(exfalso;exact absurd hh (by decide))
   exact(Ť ő).trans (by decide)
  have hZ:∀p∈bz,‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤4*Â ((h p*(p:ℂ)^(-s)).re):=by
   intro p hp;have hh:p.Prime:=hP p (Ã.mp hp).1;have hn:‖h p*(p:ℂ)^(-s)‖≤1/2:=(da p hh).trans (ã (by norm_num) (by exact_mod_cast hh.two_le));have jB:‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤2:=by
    rw[mr];have t4:1/2≤‖1-h p*(p:ℂ)^(-s)‖:=by have:=eQ (1:ℂ) (h p*(p:ℂ)^(-s));rw[ef]at this;linarith
    calc‖1-h p*(p:ℂ)^(-s)‖⁻¹≤(1/2:ℝ)⁻¹:=nW (by norm_num) t4
    _=2:=by norm_num
   have iu:1/2≤Â ((h p*(p:ℂ)^(-s)).re):=by
    have tK:-(1/2:ℝ)≤(h p*(p:ℂ)^(-s)).re:=by have:=(cP.mp (dg (h p*(p:ℂ)^(-s))|>.trans hn)).1;linarith
    have h1:Â (-(1/2:ℝ))≤Â ((h p*(p:ℂ)^(-s)).re):=î.mpr tK;have h2:(1/2:ℝ)≤Â (-(1/2:ℝ)):=by linarith[Õ (-(1/2:ℝ))]
    linarith
   linarith
  calc∏p∈bz,‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤∏p∈bz,(4*Â ((h p*(p:ℂ)^(-s)).re)):=ŉ (fun _ _=>Û _) hZ
  _=(4:ℝ)^bz.card*Â (∑p∈bz,(h p*(p:ℂ)^(-s)).re):=by rw[nQ,sG,←aw]
  _≤(4:ℝ)^(4:ℕ)*Â (∑p∈bz,(h p*(p:ℂ)^(-s)).re):=by apply Ñ _ (Ô _).le;exact ύ (by norm_num) bJ
  _=256*Â (∑p∈bz,(h p*(p:ℂ)^(-s)).re):=by norm_num
 have wZ:∏p∈ek,‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤Â (∑p∈ek,(h p*(p:ℂ)^(-s)).re+2*∑p∈ek,(1:ℝ)/(p:ℝ)^2):=by
  have hZ:∀p∈ek,‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤Â ((h p*(p:ℂ)^(-s)).re+2*(1/(p:ℝ)^2)):=by
   intro p hp;have hh:p.Prime:=hP p (Ã.mp hp).1;have F6:11≤p:=by have:=(Ã.mp hp).2;omega
   have y_:‖h p*(p:ℂ)^(-s)‖≤1/10:=(da p hh).trans (ã (by norm_num) (by exact_mod_cast(by omega:10≤p)));have h1:=aK y_;have gQ:‖h p*(p:ℂ)^(-s)‖^2≤1/(p:ℝ)^2:=by have:=ě (Û _) (da p hh) 2;rwa[Ň]at this
   exact h1.trans (î.mpr (by linarith))
  calc∏p∈ek,‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤∏p∈ek,Â ((h p*(p:ℂ)^(-s)).re+2*(1/(p:ℝ)^2)):=ŉ (fun _ _=>Û _) hZ
  _=Â (∑p∈ek,((h p*(p:ℂ)^(-s)).re+2*(1/(p:ℝ)^2))):=by rw[←aw]
  _=Â (∑p∈ek,(h p*(p:ℂ)^(-s)).re+2*∑p∈ek,(1:ℝ)/(p:ℝ)^2):=by rw[Ā,←Þ]
 have na:(∑p∈bz,(h p*(p:ℂ)^(-s)).re)+(∑p∈ek,(h p*(p:ℂ)^(-s)).re)=∑p∈P,(h p*(p:ℂ)^(-s)).re:=an P (fun p=>p<11) _;have vN:∑p∈ek,(1:ℝ)/(p:ℝ)^2≤∑p∈P,(1:ℝ)/(p:ℝ)^2:=Ë (ϕ _ _) fun _ _ _=>by positivity
 calc(∏p∈bz,‖(1-h p*(p:ℂ)^(-s))⁻¹‖)*(∏p∈ek,‖(1-h p*(p:ℂ)^(-s))⁻¹‖)≤(256*Â (∑p∈bz,(h p*(p:ℂ)^(-s)).re))*Â (∑p∈ek,(h p*(p:ℂ)^(-s)).re+2*∑p∈ek,(1:ℝ)/(p:ℝ)^2):=Ĝ rF wZ (cX fun _ _=>Û _) (by positivity)
 _=256*Â ((∑p∈bz,(h p*(p:ℂ)^(-s)).re)+(∑p∈ek,(h p*(p:ℂ)^(-s)).re)+2*∑p∈ek,(1:ℝ)/(p:ℝ)^2):=by rw[ķ,←ñ];congr 2;ring
 _≤256*Â (∑p∈P,(h p*(p:ℂ)^(-s)).re+2*∑p∈P,(1:ℝ)/(p:ℝ)^2):=by rw[na];exact Ç (î.mpr (by linarith)) (by norm_num)
lemma i4(Ij:Ŭ ℕ)(IY:∀p∈Ij,p.Prime∧(11:ℝ)≤(p:ℝ))(h:ℕ→ℂ)(ų:∀n,‖h n‖≤1)(σ τ:ℝ)(s:ℂ)(nz:∀p:ℕ,p.Prime→(h p*(p:ℂ)^(-s)).re=(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re*(p:ℝ)^(-σ))(da:∀p:ℕ,p.Prime→‖h p*(p:ℂ)^(-s)‖≤1/(p:ℝ)):let Sj:ℝ:=∑p∈Ij,(p:ℝ)^(-σ);let Dj:ℝ:=∑p∈Ij,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(p:ℝ)^(-σ);‖(∏p∈Ij,(1-h p*(p:ℂ)^(-s))⁻¹)-1‖≤Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2)*(1+Â (-Sj))*Â (Sj-Dj/2):=by
 intro Sj Dj;have D1:‖∏p∈Ij,(1-h p*(p:ℂ)^(-s))⁻¹‖≤Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2)*Â (Sj-Dj):=by
  rw[eR];have hZ:∀p∈Ij,‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤Â ((h p*(p:ℂ)^(-s)).re+2*(1/(p:ℝ)^2)):=by
   intro p hp;have⟨hh,F6⟩:=IY p hp;have y_:‖h p*(p:ℂ)^(-s)‖≤1/10:=(da p hh).trans (ã (by norm_num) (by linarith));have gQ:‖h p*(p:ℂ)^(-s)‖^2≤1/(p:ℝ)^2:=by have:=ě (Û _) (da p hh) 2;rwa[Ň]at this
   exact(aK y_).trans (î.mpr (by linarith))
  have na:∑p∈Ij,(h p*(p:ℂ)^(-s)).re=Sj-Dj:=by simp only[Sj,Dj,←ć];refine Ì rfl fun p hp=>?_;rw[nz p (IY p hp).1];ring
  calc∏p∈Ij,‖(1-h p*(p:ℂ)^(-s))⁻¹‖≤∏p∈Ij,Â ((h p*(p:ℂ)^(-s)).re+2*(1/(p:ℝ)^2)):=ŉ (fun _ _=>Û _) hZ
  _=Â (∑p∈Ij,((h p*(p:ℂ)^(-s)).re+2*(1/(p:ℝ)^2))):=by rw[←aw]
  _=Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2)*Â (Sj-Dj):=by rw[Ā,←Þ,na,←ñ];congr 1;ring
 have Hu:0≤Dj:=ó fun p _=>š (by linarith[(cP.mp (Ϧ (ų p) τ (À (p:ℝ)))).2]) (ϙ (ß p) _);have D3:Dj≤2*Sj:=by simp only[Dj,Sj,Þ];refine Ð fun p _=>?_;have pG:-1≤(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re:=(cP.mp (Ϧ (ų p) τ (À (p:ℝ)))).1;have BY:0≤(p:ℝ)^(-σ):=ϙ (ß p) (-σ);nlinarith only[pG,BY]
 have ty:0≤2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2:=š (by norm_num) (ó fun _ _=>by positivity);have xS:1≤Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2):=a7 ty;have Dv:=ff Hu D3;calc‖(∏p∈Ij,(1-h p*(p:ℂ)^(-s))⁻¹)-1‖≤‖∏p∈Ij,(1-h p*(p:ℂ)^(-s))⁻¹‖+1:=by simpa[ef]using ap (∏p∈Ij,(1-h p*(p:ℂ)^(-s))⁻¹) 1
 _≤Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2)*Â (Sj-Dj)+Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2)*1:=by linarith
 _=Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2)*Â Sj*(Â (-Dj)+Â (-Sj)):=by
  have h1:Â Sj*Â (-Dj)=Â (Sj-Dj):=by rw[←ñ,qo]
  have h2:Â Sj*Â (-Sj)=1:=by rw[←ñ,add_neg_cancel,jT]
  nlinarith
 _≤Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2)*Â Sj*((1+Â (-Sj))*Â (-Dj/2)):=Ç Dv (by positivity)
 _=Â (2*∑p∈Ij,(1:ℝ)/(p:ℝ)^2)*(1+Â (-Sj))*Â (Sj-Dj/2):=by
  have h3:Â Sj*Â (-Dj/2)=Â (Sj-Dj/2):=by rw[←ñ];congr 1;ring
  rw[←h3];ring
lemma dm{j:ℕ}(CV:2≤j){P₁ Č Y Pj Qj:ℝ}(gF:Â 100≤P₁)(as:P₁≤Č)(nG:Â 100≤Pj)(f0:Pj≤Qj)(iC:Qj≤Y)(t9:À Pj=(j:ℝ)^(4*j)*À Č^(j-1)*À P₁)(t8:À Qj=(j:ℝ)^(4*j+2)*À Č^j){Ij:Ŭ ℕ}(w9:∀p:ℕ,p.Prime→Pj≤(p:ℝ)→(p:ℝ)≤Qj→(p:ℝ)≤Y→p∈Ij){Sj:ℝ}(Ag:(9/10:ℝ)*∑p∈Ij,(1:ℝ)/(p:ℝ)≤Sj):1+Â (-Sj)≤Â (Â 4*(j:ℝ)^(-(9/5:ℝ))):=by
 have Ah:Â 100≤Qj:=nG.trans f0;have kH:100≤À P₁:=by rw[←ì 100];exact Ï (Ô 100) gF
 have oG:100≤À Č:=by rw[←ì 100];exact Ï (Ô 100) (gF.trans as)
 set a:=⌊Pj⌋₊;set b:=⌊Qj⌋₊;have Bi:2≤a:=į (by
  have:(100:ℝ)≤Â 100:=by linarith[Õ (100:ℝ)]
  push_cast;linarith);have je:a≤b:=af f0;have yE:(ĉ a b).filter Ê⊆Ij:=by
  intro p hp;simp only[Ã,Ċ]at hp;have nv:Pj≤(p:ℝ):=by
   have h1:Pj<(a:ℝ)+1:=ĸ Pj;have h2:(a:ℝ)+1≤(p:ℝ):=by exact_mod_cast hp.1.1
   linarith
  have oQ:(p:ℝ)≤Qj:=(ş (by linarith[Ô 100])).mp hp.1.2;exact w9 p hp.2 nv oQ (oQ.trans iC)
 have xH:=(cP.mp (ax Bi je)).1;have xz:À (À (b:ℝ)/À (a:ℝ))-160/À (a:ℝ)≤∑p∈Ij,(1:ℝ)/(p:ℝ):=by
  have h1:∑p∈(ĉ a b).filter Ê,(1:ℝ)/(p:ℝ)≤∑p∈Ij,(1:ℝ)/(p:ℝ):=Ë yE fun _ _ _=>by positivity
  linarith
 have bw:(0:ℝ)<(a:ℝ):=by exact_mod_cast(by omega:0<a)
 have cI:(0:ℝ)<(b:ℝ):=by exact_mod_cast(by omega:0<b)
 have rQ:À (a:ℝ)≤À Pj:=Ï bw (í (by linarith[Ô 100]));have rR:50≤À (a:ℝ):=by
  have h1:Pj/2≤(a:ℝ):=by
   have h2:Pj<(a:ℝ)+1:=ĸ _;have h3:(100:ℝ)≤Pj:=by linarith[Õ (100:ℝ)]
   linarith
  have h2:À (Pj/2)≤À (a:ℝ):=Ï (by linarith[Ô 100]) h1;rw[ù (by linarith[Ô 100]) (by norm_num)]at h2;have h3:100≤À Pj:=by rw[←ì 100];exact Ï (Ô 100) nG
  have h4:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have rP:(1/2:ℝ)*À Qj≤À (b:ℝ):=by
  have h1:Qj/2≤(b:ℝ):=by
   have h2:Qj<(b:ℝ)+1:=ĸ _;have h3:(100:ℝ)≤Qj:=by linarith[Õ (100:ℝ)]
   linarith
  have h2:À (Qj/2)≤À (b:ℝ):=Ï (by linarith[Ô 100]) h1;rw[ù (by linarith[Ô 100]) (by norm_num)]at h2;have h3:100≤À Qj:=by rw[←ì 100];exact Ï (Ô 100) Ah
  have h4:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have yO:(1/2:ℝ)*(j:ℝ)^2≤À (b:ℝ)/À (a:ℝ):=by
  have nj:(j:ℝ)^2≤À Qj/À Pj:=by
   rw[t8,t9,ă (by positivity)];have hq:À Č^j=À Č^(j-1)*À Č:=by rw[←ql,aS (by omega:1≤j)]
   have d6:(j:ℝ)^(4*j+2)=(j:ℝ)^2*(j:ℝ)^(4*j):=by rw[←mq];congr 1;omega
   rw[hq,d6];have t_:À P₁≤À Č:=Ï (by linarith[Ô 100]) as;nlinarith[show 0<(j:ℝ)^2*(j:ℝ)^(4*j)*À Č^(j-1)by positivity]
  calc(1/2:ℝ)*(j:ℝ)^2≤(1/2:ℝ)*(À Qj/À Pj):=Ç nj (by norm_num)
  _=((1/2:ℝ)*À Qj)/À Pj:=by ring
  _≤À (b:ℝ)/À (a:ℝ):=lh (by positivity) rP (by linarith) rQ
 have pZ:2*À (j:ℝ)-1≤À (À (b:ℝ)/À (a:ℝ)):=by
  have h1:=Ï (by positivity:0<(1/2:ℝ)*(j:ℝ)^2) yO;rw[Χ (by norm_num) (by positivity),ı,ϴ,By]at h1;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  push_cast at h1;linarith
 have Eb:160/À (a:ℝ)≤160/50:=Ļ (by norm_num) (by norm_num) rR;have G8:(9/5:ℝ)*À (j:ℝ)-4≤Sj:=by linarith
 have wN:Â (-Sj)≤Â 4*(j:ℝ)^(-(9/5:ℝ)):=by
  calc Â (-Sj)≤Â (4-(9/5:ℝ)*À (j:ℝ)):=î.mpr (by linarith)
  _=Â 4*Â (-(9/5:ℝ)*À (j:ℝ)):=by rw[qo,ñ];ring_nf
  _=Â 4*(j:ℝ)^(-(9/5:ℝ)):=by congr 1;rw[ė (by exact_mod_cast(by omega:0<j))];congr 1;ring
 exact(Õ (Â (-Sj))).trans' (by linarith)|>.trans (î.mpr wN)
lemma jK(X Y σ τ:ℝ)(h:ℕ→ℂ)(ų:∀n:ℕ,‖h n‖≤1)(bN:100≤Æ (À X))(du:À Y=Æ (À X))(kJ:Â 100≤Y)(yj:1<σ)(m5:σ≤1+1/(10*Æ (À X))):let cb:=(Á 1 ⌊Y⌋₊).filter Ê;(∑p∈cb,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)/(p:ℝ))-(∑p∈cb,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(p:ℝ)^(-σ))≤16:=by
 intro cb;have s':∀p∈cb,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(1/(p:ℝ)-(p:ℝ)^(-σ))≤2*((1/(10*Æ (À X)))*(À (p:ℝ)/(p:ℝ))):=by
  intro p hp;have hh:=(Ã.mp hp).2;have ý:(0:ℝ)<(p:ℝ):=la.mpr hh.pos;have tK:-1≤(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re:=(cP.mp (Ϧ (ų p) τ (À (p:ℝ)))).1;have D':1/(p:ℝ)-(p:ℝ)^(-σ)≤(1/(10*Æ (À X)))*(À (p:ℝ)/(p:ℝ)):=by
   have es:(p:ℝ)^(-σ)=(1/(p:ℝ))*Â (-((σ-1)*À (p:ℝ))):=by
    calc(p:ℝ)^(-σ)=Â (À (p:ℝ)*(-σ)):=ė ý (-σ)
    _=Â (-À (p:ℝ))*Â (-((σ-1)*À (p:ℝ))):=by rw[←ñ];congr 1;ring
    _=(1/(p:ℝ))*Â (-((σ-1)*À (p:ℝ))):=by rw[ϑ,ĕ ý,ϴ]
   have iu:1-(σ-1)*À (p:ℝ)≤Â (-((σ-1)*À (p:ℝ))):=by linarith[Õ (-((σ-1)*À (p:ℝ)))]
   have h1:σ-1≤1/(10*Æ (À X)):=by linarith
   have h2:(σ-1)*À (p:ℝ)≤(1/(10*Æ (À X)))*À (p:ℝ):=Ñ h1 (Ö (by exact_mod_cast hh.one_lt.le));rw[es];have h3:(1/(p:ℝ))*((σ-1)*À (p:ℝ))≤(1/(10*Æ (À X)))*(À (p:ℝ)/(p:ℝ)):=by have:=Ç h2 (show(0:ℝ)≤1/(p:ℝ)by positivity);linarith[show(1/(p:ℝ))*((1/(10*Æ (À X)))*À (p:ℝ))=(1/(10*Æ (À X)))*(À (p:ℝ)/(p:ℝ))by ring]
   nlinarith[show(0:ℝ)≤1/(p:ℝ)by positivity]
  have HM:0≤1/(p:ℝ)-(p:ℝ)^(-σ):=by
   have:(p:ℝ)^(-σ)≤1/(p:ℝ):=by rw[ϴ,←ļ (p:ℝ)];exact ê (by exact_mod_cast hh.one_lt.le) (by linarith)
   linarith
  nlinarith
 have bU:(∑p∈cb,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)/(p:ℝ))-∑p∈cb,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(p:ℝ)^(-σ)=∑p∈cb,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(1/(p:ℝ)-(p:ℝ)^(-σ)):=by rw[←ć];refine Ì rfl fun p _=>by ring
 rw[bU];have nc:∑p∈cb,À (p:ℝ)/(p:ℝ)≤2*Æ (À X):=by
  set N:=⌊Y⌋₊;have Ak:1≤N:=į (by
   have:(100:ℝ)≤Â 100:=by linarith[Õ (100:ℝ)]
   push_cast;linarith);have gD:=(cP.mp (br N Ak)).2;have EJ:∑p∈cb,À (p:ℝ)/(p:ℝ)≤∑d∈Á 1 N,Λ d/(d:ℝ):=by
   calc∑p∈cb,À (p:ℝ)/(p:ℝ)=∑p∈cb,Λ p/(p:ℝ):=Ì rfl fun p hp=>by rw[ņ (Ã.mp hp).2]
   _≤∑d∈Á 1 N,Λ d/(d:ℝ):=Ë (ϕ _ _) fun d _ _=>ń û (ß d)
  have lC:À (N:ℝ)≤Æ (À X):=by rw[←du];exact Ï (by exact_mod_cast(by omega:0<N)) (í (by linarith[Ô 100]))
  linarith
 calc∑p∈cb,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(1/(p:ℝ)-(p:ℝ)^(-σ))≤∑p∈cb,2*((1/(10*Æ (À X)))*(À (p:ℝ)/(p:ℝ))):=Ð s'
 _=(1/(5*Æ (À X)))*∑p∈cb,À (p:ℝ)/(p:ℝ):=by rw[Þ];refine Ì rfl fun p _=>by ring
 _≤(1/(5*Æ (À X)))*(2*Æ (À X)):=Ç nc (by positivity)
 _≤16:=by
  have gd:0<Æ (À X):=by linarith
  rw[show(1/(5*Æ (À X)))*(2*Æ (À X))=2/5 by field_simp[gd.ne']];norm_num
lemma sol_L15:u9:=by
 refine⟨512*Â (300+3*Â 4),Â 100,Â 10000,?_,?_⟩;·have h1:(1:ℝ)≤Â (300+3*Â 4):=a7 (by positivity);linarith
 intro X P₁ Č hX gF iN as mR Y Ē h ei ϰ ų σ τ sY m5 Em Ϩ;have dW:10000≤À X:=by rw[←ì 10000];exact Ï (Ô 10000) hX
 have Ŕ:0<À X:=by linarith
 have bN:100≤Æ (À X):=by rw[show(100:ℝ)=Æ 10000 by norm_num];exact Š dW
 have du:À Y=Æ (À X):=ì _;have kJ:Â 100≤Y:=î.mpr bN;have kH:100≤À P₁:=by rw[←ì 100];exact Ï (Ô 100) gF
 have oG:100≤À Č:=kH.trans (Ï (à (Ô 100) gF) as);have Ai:11≤P₁:=by
  have:(100:ℝ)≤Â 100:=by linarith[Õ (100:ℝ)]
  linarith
 have yj:1<σ:=by linarith[show 0<1/(2*À X)by positivity]
 set s:ℂ:=(σ:ℂ)+Å*(τ:ℂ);have lu:1<s.re:=by simp[s,yj]
 let cb:Ŭ ℕ:=(Á 1 ⌊Y⌋₊).filter Ê;let Pj:ℕ→ℝ:=fun j=>if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Č^(j-1)*À P₁);let Qj:ℕ→ℝ:=fun j=>if j=1 then Č else Â ((j:ℝ)^(4*j+2)*À Č^j);let ŗ:Ŭ ℕ:=(Á 1 ⌊Æ (À X)⌋₊).filter (fun j=>Qj j≤Y);have dI:∀j:ℕ,j∈ŗ↔1≤j∧Qj j≤Y:=by
  intro j;simp only[ŗ,Ã,Ä];constructor;·rintro⟨⟨h1,_⟩,hQ⟩;exact⟨h1,hQ⟩
  ·rintro⟨h1,hQ⟩;refine⟨⟨h1,?_⟩,hQ⟩;rw[ş (by linarith)];by_cases k0:j=1;·subst k0;norm_num;linarith
   ·have CV:2≤j:=by omega
    have Hc:(j:ℝ)^(4*j+2)*À Č^j≤Æ (À X):=by have:=Ï (Ô _) (by simpa[Qj,k0]using hQ);rwa[ì,du]at this
    have AP:(1:ℝ)≤À Č^j:=st (by linarith);have Be:(j:ℝ)≤(j:ℝ)^(4*j+2):=by simpa using ύ (show(1:ℝ)≤(j:ℝ)by exact_mod_cast(by omega:1≤j)) (show 1≤4*j+2 by omega)
    nlinarith
 let I:ℕ→Ŭ ℕ:=fun j=>cb.filter (fun p=>Pj j≤(p:ℝ)∧(p:ℝ)≤Qj j);let Ŀ:Ŭ ℕ:=cb\ŗ.biUnion I;have h6:∀j:ℕ,1≤j→Qj j<Pj (j+1):=by
  intro j hj;have zw:j+1≠1:=by omega
  by_cases k0:j=1;·subst k0;simp only[Qj,Pj,ğ rfl,ĭ (show(1+1:ℕ)≠1 by omega)];rw[show Č=Â (À Č)from(ĕ (by linarith)).symm];apply ie.mpr;norm_num;nlinarith
  ·have CV:2≤j:=by omega
   simp only[Qj,Pj,ĭ k0,ĭ zw,Đ];apply ie.mpr;have v6:(j:ℝ)^(4*j+2)<((j+1:ℕ):ℝ)^(4*(j+1)):=by have h1:(j:ℝ)^(4*j+2)≤((j+1:ℕ):ℝ)^(4*j+2):=ě (by positivity) (by push_cast;linarith) _;have h2:((j+1:ℕ):ℝ)^(4*j+2)<((j+1:ℕ):ℝ)^(4*(j+1)):=pow_lt_pow_right₀ (by exact_mod_cast(by omega:1<j+1)) (by omega);linarith
   have yS:0<À Č^j:=Ŋ (by linarith) j;have h1:(j:ℝ)^(4*j+2)*À Č^j<((j+1:ℕ):ℝ)^(4*(j+1))*À Č^j:=mul_lt_mul_of_pos_right v6 yS;nlinarith[show 0<((j+1:ℕ):ℝ)^(4*(j+1))*À Č^j by positivity]
 have f0:∀j:ℕ,1≤j→Pj j≤Qj j:=by
  intro j hj;by_cases k0:j=1;·subst k0;simpa[Pj,Qj]using as
  ·simp only[Pj,Qj,ĭ k0];apply î.mpr;have zv:(1:ℝ)≤(j:ℝ):=by exact_mod_cast hj
   have d6:(j:ℝ)^(4*j)≤(j:ℝ)^(4*j+2):=ύ zv (by omega);have t_:À P₁≤À Č:=Ï (by linarith) as;have oo:À Č^j=À Č^(j-1)*À Č:=by rw[←ql,aS hj]
   rw[oo,←ķ];have h1:(j:ℝ)^(4*j)*À Č^(j-1)≤(j:ℝ)^(4*j+2)*À Č^(j-1):=Ñ d6 (l3 (by linarith) _);exact Ĝ h1 t_ (by linarith) (by positivity)
 have iw:∀fc fO:ℕ,1≤fc→fc<fO→Qj fc<Pj fO:=by intro fc fO xP kc;induction kc with|refl=>exact h6 fc xP|@step m hm ih=>have gD:1≤ m:=Ř xP (H3 hm);exact ih.trans ((f0 m gD).trans_lt (h6 m gD))
 have iv:∀fc∈ŗ,∀fO∈ŗ,fc≠fO→ϊ (I fc) (I fO):=by
  intro fc h1 fO h2 d7;rw[č];intro p l' iA;have JQ:=(Ã.mp l').2;have JP:=(Ã.mp iA).2;rcases kx d7 with kc|rT;·linarith[iw fc fO (dI fc|>.mp h1).1 kc]
  ·linarith[iw fO fc (dI fO|>.mp h2).1 rT]
 have fV:∀j∈ŗ,ϊ Ŀ (I j):=by intro j hj;rw[č];intro p B9 qQ;have bh:=(cp.mp B9).2;exact bh (aH.mpr ⟨j,hj,qQ⟩)
 have bu:Ŀ∪ŗ.biUnion I=cb:=by
  have ő:ŗ.biUnion I⊆cb:=by intro p hp;rcases aH.mp hp with⟨j,_,qQ⟩;exact(Ã.mp qQ).1
  exact Finset.sdiff_union_of_subset ő
 have g8:(∑' a:ℕ,if 1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē then h a*(a:ℂ)^(-s)else 0)=(∏p∈Ŀ,(1-h p*(p:ℂ)^(-s))⁻¹)*(∏j∈ŗ,((∏p∈I j,(1-h p*(p:ℂ)^(-s))⁻¹)-1)):=by
  rw[ev Ŀ ŗ I (fun p hp=>(Ã.mp (cp.mp hp).1).2) (fun j _ p hp=>(Ã.mp (Ã.mp hp).1).2) fV iv ei ϰ ų lu];rw[bu];refine ό fun a=>?_;have GE:(1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē)↔(1≤a∧(∀p:ℕ,p.Prime→p∣a→p∈cb)∧(∀j∈ŗ,∃p∈I j,p∣a)):=by
   have Kp:0≤Y:=by linarith[Ô 100]
   constructor
   ·rintro⟨jf,eA,G3⟩;refine⟨jf,fun p hp gC=>?_,fun j hj=>?_⟩;·exact Ã.mpr ⟨Ä.mpr ⟨hp.pos,į (eA p hp gC)⟩,hp⟩
    ·have⟨k0,iC⟩:=(dI j).mp hj;obtain⟨p,hp,gC,nv,oQ⟩:=G3 j k0 iC;have F4:p∈cb:=Ã.mpr ⟨Ä.mpr ⟨hp.pos,į (oQ.trans iC)⟩,hp⟩;exact⟨p,Ã.mpr ⟨F4,nv,oQ⟩,gC⟩
   ·rintro⟨jf,eA,Kn⟩;refine⟨jf,fun p hp gC=>?_,fun j k0 iC=>?_⟩;·have:=(Ä.mp (Ã.mp (eA p hp gC)).1).2;exact(ş Kp).mp this
    ·obtain⟨p,qQ,gC⟩:=Kn j ((dI j).mpr ⟨k0,iC⟩);have F4:=(Ã.mp qQ).1;have jF:=(Ã.mp qQ).2;exact⟨p,(Ã.mp F4).2,gC,jF.1,jF.2⟩
  simp only[GE]
 rw[g8,ä,eR];have nz:∀p:ℕ,p.Prime→(h p*(p:ℂ)^(-s)).re=(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re*(p:ℝ)^(-σ):=by
  intro p hp;have ý:(0:ℝ)<(p:ℝ):=la.mpr hp.pos;have uB:(p:ℂ)^(-s)=È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))*(((p:ℝ)^(-σ):ℝ):ℂ):=by rw[æ (xs.mpr hp.ne_zero),←Ć p,←ā ý.le,ė ý,Η,←Ĳ];congr 1;simp only[s];push_cast;ring
  rw[uB,←ķ];simp[df,bX,de]
 have da:∀p:ℕ,p.Prime→‖h p*(p:ℂ)^(-s)‖≤1/(p:ℝ):=by
  intro p hp;have ý:(0:ℝ)<(p:ℝ):=la.mpr hp.pos;rw[ä,a0 hp.pos,bk];have FS:(p:ℝ)^(-s.re)≤1/(p:ℝ):=by rw[ϴ,←ļ (p:ℝ)];exact ê (by exact_mod_cast hp.one_lt.le) (by linarith)
  exact(ct (ϙ ý.le _) (ų p)).trans FS
 have u3:‖∏p∈Ŀ,(1-h p*(p:ℂ)^(-s))⁻¹‖≤256*Â (∑p∈Ŀ,(h p*(p:ℂ)^(-s)).re+2*∑p∈Ŀ,(1:ℝ)/(p:ℝ)^2):=fs Ŀ (fun p hp=>(Ã.mp (cp.mp hp).1).2) h s da;let Sj:ℕ→ℝ:=fun j=>∑p∈I j,(p:ℝ)^(-σ);let Dj:ℕ→ℝ:=fun j=>∑p∈I j,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(p:ℝ)^(-σ);have sm:∀j∈ŗ,‖(∏p∈I j,(1-h p*(p:ℂ)^(-s))⁻¹)-1‖≤Â (2*∑p∈I j,(1:ℝ)/(p:ℝ)^2)*(1+Â (-Sj j))*Â (Sj j-Dj j/2):=by
  intro j hj;have k0:=(dI j).mp hj|>.1;refine i4 (I j) (fun p hp=>?_) h ų σ τ s nz da;refine⟨(Ã.mp (Ã.mp hp).1).2,?_⟩;have Cd:Pj j≤(p:ℝ):=(Ã.mp hp).2.1;have x4:P₁≤Pj j:=by
   by_cases h1:j=1;·subst h1;simp[Pj]
   ·have:Qj 1<Pj j:=iw 1 j aA (by omega);simp only[Qj,ğ rfl]at this;linarith
  linarith
 have pR:∀p∈cb,(9/10:ℝ)*(1/(p:ℝ))≤(p:ℝ)^(-σ):=by
  intro p hp;have hh:p.Prime:=(Ã.mp hp).2;have ý:(0:ℝ)<(p:ℝ):=la.mpr hh.pos;have y4:(p:ℝ)≤Y:=(ş (by linarith[Ô 100])).mp (Ä.mp (Ã.mp hp).1).2;have CA:À (p:ℝ)≤Æ (À X):=by rw[←du];exact Ï ý y4
  have cn:(σ-1)*À (p:ℝ)≤1/10:=by
   have h1:σ-1≤1/(10*Æ (À X)):=by linarith
   have gd:0<Æ (À X):=by linarith
   calc(σ-1)*À (p:ℝ)≤(1/(10*Æ (À X)))*Æ (À X):=Ĝ h1 CA (Ö (by exact_mod_cast hh.one_lt.le)) (by positivity)
   _=1/10:=by field_simp[gd.ne']
  have es:(p:ℝ)^(-σ)=(1/(p:ℝ))*Â (-((σ-1)*À (p:ℝ))):=by
   calc(p:ℝ)^(-σ)=Â (À (p:ℝ)*(-σ)):=ė ý (-σ)
   _=Â (-À (p:ℝ))*Â (-((σ-1)*À (p:ℝ))):=by rw[←ñ];congr 1;ring
   _=(1/(p:ℝ))*Â (-((σ-1)*À (p:ℝ))):=by rw[ϑ,ĕ ý,ϴ]
  have iu:9/10≤Â (-((σ-1)*À (p:ℝ))):=by linarith[Õ (-((σ-1)*À (p:ℝ)))]
  rw[es];nlinarith[show(0:ℝ)≤1/(p:ℝ)by positivity]
 have pI:∏j∈ŗ,(1+Â (-Sj j))≤2*Â (3*Â 4):=by
  let J2:=ŗ.filter (fun j=>2≤j);let J1:=ŗ.filter (fun j=>¬2≤j);rw[←cg ŗ (fun j=>2≤j)];have Au:∏j∈J1,(1+Â (-Sj j))≤2:=by
   have ő:J1⊆{1}:=by intro j hj;have h1:=(dI j).mp (Ã.mp hj).1|>.1;have h2:¬2≤j:=(Ã.mp hj).2;simp[show j=1 by omega]
   have bJ:J1.card≤1:=(Ť ő).trans (by simp);calc∏j∈J1,(1+Â (-Sj j))≤∏_j∈J1,(2:ℝ):=ŉ (fun _ _=>by positivity) fun j _=>by have Kr:0≤Sj j:=ó fun p _=>ϙ (ß p) _;have:Â (-Sj j)≤1:=ϥ.mpr (by linarith);linarith
   _=(2:ℝ)^J1.card:=sG _
   _≤(2:ℝ)^(1:ℕ):=ύ (by norm_num) bJ
   _=2:=by norm_num
  have w8:∀j∈J2,1+Â (-Sj j)≤Â (Â 4*(j:ℝ)^(-(9/5:ℝ))):=by
   intro j hj;have CU:j∈ŗ:=(Ã.mp hj).1;have CV:2≤j:=(Ã.mp hj).2;have k0:j≠1:=by omega
   have iC:Qj j≤Y:=(dI j).mp CU|>.2;have nG:Â 100≤Pj j:=by have:Qj 1<Pj j:=iw 1 j aA (by omega);simp only[Qj,ğ rfl]at this;linarith
   refine dm (Ij:=I j) CV gF as nG (f0 j (by omega)) iC (by simp only[Pj,ĭ k0,ì]) (by simp only[Qj,ĭ k0,ì]) (fun p hh nv oQ Gt=>Ã.mpr ⟨Ã.mpr ⟨Ä.mpr ⟨hh.pos,į Gt⟩,hh⟩,nv,oQ⟩) ?_;rw[Þ];exact Ð fun p hp=>pR p (Ã.mp hp).1
  have At:∏j∈J2,(1+Â (-Sj j))≤Â (3*Â 4):=by
   calc∏j∈J2,(1+Â (-Sj j))≤∏j∈J2,Â (Â 4*(j:ℝ)^(-(9/5:ℝ))):=ŉ (fun _ _=>by positivity) w8
   _=Â (Â 4*∑j∈J2,(j:ℝ)^(-(9/5:ℝ))):=by rw[←aw,←Þ]
   _≤Â (Â 4*3):=î.mpr (Ç (fJ J2 fun j hj=>(Ã.mp hj).2) (Ô 4).le)
   _=Â (3*Â 4):=by ring_nf
  calc(∏j∈J2,(1+Â (-Sj j)))*(∏j∈J1,(1+Â (-Sj j)))≤Â (3*Â 4)*2:=Ĝ At Au (cX fun _ _=>by positivity) (Ô _).le
  _=2*Â (3*Â 4):=Ş _ _
 have tQ:∏j∈ŗ,‖(∏p∈I j,(1-h p*(p:ℂ)^(-s))⁻¹)-1‖≤Â (2*∑j∈ŗ,∑p∈I j,(1:ℝ)/(p:ℝ)^2)*(2*Â (3*Â 4))*Â (∑j∈ŗ,Sj j-(∑j∈ŗ,Dj j)/2):=by
  calc∏j∈ŗ,‖(∏p∈I j,(1-h p*(p:ℂ)^(-s))⁻¹)-1‖≤∏j∈ŗ,(Â (2*∑p∈I j,(1:ℝ)/(p:ℝ)^2)*(1+Â (-Sj j))*Â (Sj j-Dj j/2)):=ŉ (fun _ _=>Û _) sm
  _=(∏j∈ŗ,Â (2*∑p∈I j,(1:ℝ)/(p:ℝ)^2))*(∏j∈ŗ,(1+Â (-Sj j)))*(∏j∈ŗ,Â (Sj j-Dj j/2)):=by simp_rw[nQ]
  _=Â (2*∑j∈ŗ,∑p∈I j,(1:ℝ)/(p:ℝ)^2)*(∏j∈ŗ,(1+Â (-Sj j)))*Â (∑j∈ŗ,Sj j-(∑j∈ŗ,Dj j)/2):=by rw[←aw,←Þ,←aw,ć,←dj]
  _≤Â (2*∑j∈ŗ,∑p∈I j,(1:ℝ)/(p:ℝ)^2)*(2*Â (3*Â 4))*Â (∑j∈ŗ,Sj j-(∑j∈ŗ,Dj j)/2):=by apply Ñ _ (Ô _).le;exact Ç pI (Ô _).le
 let S_out:ℝ:=∑p∈Ŀ,(p:ℝ)^(-σ);let jR:ℝ:=∑p∈Ŀ,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(p:ℝ)^(-σ);have D0:∑p∈Ŀ,(h p*(p:ℂ)^(-s)).re≤S_out-jR/2:=by
  have ũ:∑p∈Ŀ,(h p*(p:ℂ)^(-s)).re=S_out-jR:=by simp only[S_out,jR,←ć];refine Ì rfl fun p hp=>?_;rw[nz p (Ã.mp (cp.mp hp).1).2];ring
  have I4:0≤jR:=ó fun p _=>š (by linarith[(cP.mp (Ϧ (ų p) τ (À (p:ℝ)))).2]) (ϙ (ß p) _);linarith
 have cG:∀F:ℕ→ℝ,(∑p∈Ŀ,F p)+∑j∈ŗ,∑p∈I j,F p=∑p∈cb,F p:=by
  intro F;have ux:ϊ Ŀ (ŗ.biUnion I):=by rw[č];intro p l' iA;rcases aH.mp iA with⟨j,hj,qQ⟩;exact č.mp (fV j hj) l' qQ
  rw[←e5 (fun fc h1 fO h2 d7=>iv fc h1 fO h2 d7),←Ŏ ux,bu]
 have Ez:∑p∈cb,(1:ℝ)/(p:ℝ)^2≤2:=gK cb fun p hp=>(Ã.mp hp).2.two_le;have Bk:∑p∈cb,(p:ℝ)^(-σ)≤À (À Y)+250:=by
  have h1:∑p∈cb,(p:ℝ)^(-σ)≤∑p∈cb,(1:ℝ)/(p:ℝ):=by refine Ð fun p hp=>?_;have hh:=(Ã.mp hp).2;rw[ϴ,←ļ (p:ℝ)];exact ê (by exact_mod_cast hh.one_lt.le) (by linarith)
  exact h1.trans (gM Y kJ)
 have E6:Ϩ-∑p∈cb,(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(p:ℝ)^(-σ)≤16:=jK X Y σ τ h ų bN du kJ yj m5;have DH:=cG (fun p=>(p:ℝ)^(-σ));have D4:=cG (fun p=>(1-(h p*È (-Å*(τ:ℂ)*(À (p:ℝ):ℂ))).re)*(p:ℝ)^(-σ));have A_:=cG (fun p=>(1:ℝ)/(p:ℝ)^2);have p9:(S_out-jR/2)+(∑j∈ŗ,Sj j-(∑j∈ŗ,Dj j)/2)+2*(∑p∈Ŀ,(1:ℝ)/(p:ℝ)^2)+2*(∑j∈ŗ,∑p∈I j,(1:ℝ)/(p:ℝ)^2)≤À (À Y)-Ϩ/2+300:=by linarith
 have rY:Â (À (À Y))=À Y:=ĕ (by linarith[du,bN]);rw[←eR (s:=Ŀ),eR (s:=ŗ)];calc‖∏p∈Ŀ,(1-h p*(p:ℂ)^(-s))⁻¹‖*∏j∈ŗ,‖(∏p∈I j,(1-h p*(p:ℂ)^(-s))⁻¹)-1‖≤(256*Â (S_out-jR/2+2*∑p∈Ŀ,(1:ℝ)/(p:ℝ)^2))*(Â (2*∑j∈ŗ,∑p∈I j,(1:ℝ)/(p:ℝ)^2)*(2*Â (3*Â 4))*Â (∑j∈ŗ,Sj j-(∑j∈ŗ,Dj j)/2)):=by apply Ĝ _ tQ (cX fun _ _=>Û _) (by positivity);exact u3.trans (Ç (î.mpr (by linarith)) (by norm_num))
 _=512*Â (3*Â 4)*Â ((S_out-jR/2)+(∑j∈ŗ,Sj j-(∑j∈ŗ,Dj j)/2)+2*(∑p∈Ŀ,(1:ℝ)/(p:ℝ)^2)+2*(∑j∈ŗ,∑p∈I j,(1:ℝ)/(p:ℝ)^2)):=by
  have h1:Â (S_out-jR/2+2*∑p∈Ŀ,(1:ℝ)/(p:ℝ)^2)*Â (2*∑j∈ŗ,∑p∈I j,(1:ℝ)/(p:ℝ)^2)*Â (∑j∈ŗ,Sj j-(∑j∈ŗ,Dj j)/2)=Â ((S_out-jR/2)+(∑j∈ŗ,Sj j-(∑j∈ŗ,Dj j)/2)+2*(∑p∈Ŀ,(1:ℝ)/(p:ℝ)^2)+2*(∑j∈ŗ,∑p∈I j,(1:ℝ)/(p:ℝ)^2)):=by rw[←ñ,←ñ];congr 1;ring
  rw[←h1];ring
 _≤512*Â (3*Â 4)*Â (À (À Y)-Ϩ/2+300):=Ç (î.mpr p9) (by positivity)
 _=512*Â (300+3*Â 4)*À Y*Â (-Ϩ/2):=by
  have h1:Â (À (À Y)-Ϩ/2+300)=Â (À (À Y))*Â (-Ϩ/2)*Â 300:=by rw[←ñ,←ñ];congr 1;ring
  rw[h1,rY,ñ];ring
end
section
open Finset Real MeasureTheory Set Complex
open scoped Classical FourierTransform ArithmeticFunction.vonMangoldt
lemma a_(R:ℝ)(hR:0<R):∫t:ℝ,R*Ó*Â (-(2*Ó*R*|t|))=1:=by
 have h0:∫t:ℝ,Â (-|t|)=2:=by
  have h:=lZ 0;rw[Ę]at h;simp only[Ϲ,cw,ϸ,dN,one_smul,cL,zero_pow (by norm_num:2≠0),ϫ,Bv]at h;have h1:((∫t:ℝ,Â (-|t|):ℝ):ℂ)=2:=by exact(dy (𝕜:=ℂ)).symm.trans h
  exact_mod_cast h1
 have ő:=bj (fun u:ℝ=>Â (-|u|)) (2*Ó*R);have tD:(fun t:ℝ=>Â (-|(2*Ó*R)*t|))=fun t:ℝ=>Â (-(2*Ó*R*|t|)):=by funext t;rw[c2,Ψ (by positivity:(0:ℝ)<2*Ó*R)]
 rw[tD,h0,œ,Ψ (KZ.2 (by positivity:(0:ℝ)<2*Ó*R))]at ő;rw[é,ő];field_simp[hR.ne',f5.ne']
set_option maxHeartbeats 800000 in lemma b3(φ:ℝ→ℂ)(iz:Ă φ)(m3:Ă (fun u:ℝ=>‖φ u‖^2)):Ă (fun w:ℝ=>‖𝓕 φ w‖^2)∧∫w:ℝ,‖𝓕 φ w‖^2≤∫u:ℝ,‖φ u‖^2:=by
 have go:Ų (𝓕 φ):=bp eZ (by fun_prop) iz;have uT:∀R:ℝ,0<R→∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2≤∫u:ℝ,‖φ u‖^2:=by
  intro R hR;have ϩ:Ă (fun w:ℝ=>(1+(w/R)^2)⁻¹):=by have h:=Ž.comp_mul_left' (cN hR.ne');exact h.congr (É fun w=>by simp[ee])
  have sj:Ă (fun t:ℝ=>R*Ó*Â (-(2*Ó*R*|t|))):=by have h:=bW.norm.comp_mul_left' (by positivity:(2*Ó*R)≠0);refine(h.const_mul (R*Ó)).congr (É fun t=>?_);simp only[cL,Ø,Î (Ô _).le,c2,Ψ (by positivity:(0:ℝ)<2*Ó*R)]
  have AD:Ă (fun p:ℝ×(ℝ×ℝ)=>(((1+(p.1/R)^2)⁻¹:ℝ):ℂ)*(È (↑(2*Ó*p.1*(p.2.2-p.2.1))*I)*(φ p.2.1*ŀ ℂ (φ p.2.2)))):=by
   have lw:Ă (fun p:ℝ×ℝ=>φ p.1*ŀ ℂ (φ p.2)):=iz.mul_prod (sV.toContinuousLinearMap.integrable_comp iz);have nk:Ă (fun p:ℝ×(ℝ×ℝ)=>(((1+(p.1/R)^2)⁻¹:ℝ):ℂ)*(φ p.2.1*ŀ ℂ (φ p.2.2))):=ϩ.ofReal.mul_prod lw;refine nk.norm.mono' ?_ (É fun p=>?_);·exact(ϩ.ofReal.aestronglyMeasurable.comp_fst.mul ((by fun_prop:Ų fun p:ℝ×(ℝ×ℝ)=>È (↑(2*Ó*p.1*(p.2.2-p.2.1))*I)).aestronglyMeasurable.mul lw.aestronglyMeasurable.comp_snd))
   ·rw[ä,ä,ç,ĳ,←ä]
  have it:((∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:ℝ):ℂ)=∫w:ℝ,∫uv:ℝ×ℝ,(((1+(w/R)^2)⁻¹:ℝ):ℂ)*(È (↑(2*Ó*w*(uv.2-uv.1))*I)*(φ uv.1*ŀ ℂ (φ uv.2))):=by
   have z2:((∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:ℝ):ℂ)=∫w:ℝ,(((1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:ℝ):ℂ):=(dy (𝕜:=ℂ)).symm;rw[z2];refine Ń (É fun w=>?_);have gQ:((‖𝓕 φ w‖^2:ℝ):ℂ)=𝓕 φ w*ŀ ℂ (𝓕 φ w):=by rw[sH,ϧ]
   dsimp only;rw[cS,gQ,é];congr 1;rw[Ę];have uD:ŀ ℂ (∫v:ℝ,È (↑(-2*Ó*v*w)*I)•φ v)=∫v:ℝ,È (↑(2*Ó*v*w)*I)*ŀ ℂ (φ v):=by rw[←integral_conj];refine Ń (É fun v=>?_);dsimp only;rw[œ,KX,←sI];congr 1;congr 1;push_cast;simp[po,map_ofNat]
   rw[uD,←integral_prod_mul];refine Ń (É fun uv=>?_);dsimp only;rw[œ];have fv:È (↑(-2*Ó*uv.1*w)*I)*È (↑(2*Ó*uv.2*w)*I)=È (↑(2*Ó*w*(uv.2-uv.1))*I):=by rw[←Ĳ];congr 1;push_cast;ring
   calc È (↑(-2*Ó*uv.1*w)*I)*φ uv.1*(È (↑(2*Ó*uv.2*w)*I)*ŀ ℂ (φ uv.2))=(È (↑(-2*Ó*uv.1*w)*I)*È (↑(2*Ó*uv.2*w)*I))*(φ uv.1*ŀ ℂ (φ uv.2)):=by ring
   _=È (↑(2*Ó*w*(uv.2-uv.1))*I)*(φ uv.1*ŀ ℂ (φ uv.2)):=by rw[fv]
  rw[ϳ AD]at it;have rG:∫uv:ℝ×ℝ,∫w:ℝ,(((1+(w/R)^2)⁻¹:ℝ):ℂ)*(È (↑(2*Ó*w*(uv.2-uv.1))*I)*(φ uv.1*ŀ ℂ (φ uv.2)))=∫uv:ℝ×ℝ,((R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)):ℝ):ℂ)*(φ uv.1*ŀ ℂ (φ uv.2)):=by
   refine Ń (É fun uv=>?_);have os:(fun w:ℝ=>(((1+(w/R)^2)⁻¹:ℝ):ℂ)*(È (↑(2*Ó*w*(uv.2-uv.1))*I)*(φ uv.1*ŀ ℂ (φ uv.2))))=fun w=>(È (↑(w*(2*Ó*(uv.2-uv.1)))*I)*((1+(w/R)^2:ℝ):ℂ)⁻¹)*(φ uv.1*ŀ ℂ (φ uv.2)):=by
    funext w;have ũ:(↑(2*Ó*w*(uv.2-uv.1)):ℂ)*I=↑(w*(2*Ó*(uv.2-uv.1)))*I:=by push_cast;ring
    rw[ũ];push_cast;ring
   dsimp only;rw[os,ah,Ζ R (2*Ó*(uv.2-uv.1)) hR];rw[c2,Ψ (by positivity:(0:ℝ)<2*Ó)];push_cast;ring_nf
  rw[rG]at it;have lS:∀u:ℝ,∫v:ℝ,R*Ó*Â (-(2*Ó*R*|v-u|))=1:=fun u=>by rw[qs (fun t=>R*Ó*Â (-(2*Ó*R*|t|))) u];exact a_ R hR
  have gg:Ă (fun uv:ℝ×ℝ=>(R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*(‖φ uv.1‖^2/2)):=by
   have wk:kA (fun uv:ℝ×ℝ=>(R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*(‖φ uv.1‖^2/2)) ((ô:mz ℝ).prod (ô:mz ℝ)):=aq (α:=ℝ) (β:=ℝ)▸((by fun_prop:Ų fun uv:ℝ×ℝ=>R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|))).aestronglyMeasurable.mul (m3.div_const 2).aestronglyMeasurable.comp_fst);rw[aq,integrable_prod_iff wk];refine⟨É fun u=>?_,?_⟩;·dsimp only;exact(sj.comp_sub_right u).mul_const _
   ·have ũ:(fun u:ℝ=>∫v:ℝ,‖(R*Ó*Â (-(2*Ó*R*|v-u|)))*(‖φ u‖^2/2)‖)=fun u=>‖φ u‖^2/2:=by funext u;have gh:∀v,‖(R*Ó*Â (-(2*Ó*R*|v-u|)))*(‖φ u‖^2/2)‖=(R*Ó*Â (-(2*Ó*R*|v-u|)))*(‖φ u‖^2/2):=fun v=>Î (by positivity);simp_rw[gh,ah,lS u,ĳ]
    rw[ũ];exact m3.div_const 2
  have iU:Ă (fun uv:ℝ×ℝ=>(R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*(‖φ uv.2‖^2/2)):=by have h:=(Measure.measurePreserving_swap (μ:=ô) (ν:=ô)).integrable_comp_emb A3.measurableEmbedding|>.2 gg;refine h.congr (É fun uv=>?_);simp[υ]
  have oU:Ă (fun uv:ℝ×ℝ=>(R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*((‖φ uv.1‖^2+‖φ uv.2‖^2)/2)):=by refine(gg.add iU).congr (É fun uv=>?_);simp only[lj];ring
  have j9:Ă (fun uv:ℝ×ℝ=>‖((R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)):ℝ):ℂ)*(φ uv.1*ŀ ℂ (φ uv.2))‖):=by
   refine oU.mono' ?_ (É fun uv=>?_);·exact(((by fun_prop:Ų fun uv:ℝ×ℝ=>((R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)):ℝ):ℂ)).aestronglyMeasurable.mul (iz.mul_prod (sV.toContinuousLinearMap.integrable_comp iz)).aestronglyMeasurable).norm)
   ·rw[Î (Û _),ä,Ø,Î (by positivity),ä,jV];have o3:‖φ uv.1‖*‖φ uv.2‖≤(‖φ uv.1‖^2+‖φ uv.2‖^2)/2:=by nlinarith[Ĉ (‖φ uv.1‖-‖φ uv.2‖)]
    exact Ç o3 (by positivity)
  have pP:∫uv:ℝ×ℝ,(R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*(‖φ uv.1‖^2/2)=(∫u:ℝ,‖φ u‖^2)/2:=by rw[aq,integral_prod _ (aq (α:=ℝ) (β:=ℝ)▸gg)];simp_rw[ah,lS,ĳ,K8]
  have pO:∫uv:ℝ×ℝ,(R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*(‖φ uv.2‖^2/2)=(∫u:ℝ,‖φ u‖^2)/2:=by
   rw[aq,integral_prod_symm _ (aq (α:=ℝ) (β:=ℝ)▸iU)];have sk:∀v:ℝ,∫u:ℝ,R*Ó*Â (-(2*Ó*R*|v-u|))=1:=fun v=>by simp_rw[υ v];exact lS v
   simp_rw[ah,sk,ĳ,K8]
  have gh:0≤∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:=ck fun w=>by positivity
  calc∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2=‖((∫w:ℝ,(1+(w/R)^2)⁻¹*‖𝓕 φ w‖^2:ℝ):ℂ)‖:=by rw[Ø,Î gh]
  _=‖∫uv:ℝ×ℝ,((R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)):ℝ):ℂ)*(φ uv.1*ŀ ℂ (φ uv.2))‖:=by rw[it]
  _≤∫uv:ℝ×ℝ,‖((R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)):ℝ):ℂ)*(φ uv.1*ŀ ℂ (φ uv.2))‖:=ű _
  _≤∫uv:ℝ×ℝ,(R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*((‖φ uv.1‖^2+‖φ uv.2‖^2)/2):=by
   refine Jk j9 oU fun uv=>?_;rw[ä,Ø,Î (by positivity),ä,jV];have o3:‖φ uv.1‖*‖φ uv.2‖≤(‖φ uv.1‖^2+‖φ uv.2‖^2)/2:=by nlinarith[Ĉ (‖φ uv.1‖-‖φ uv.2‖)]
   exact Ç o3 (by positivity)
  _=∫uv:ℝ×ℝ,((R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*(‖φ uv.1‖^2/2)+(R*Ó*Â (-(2*Ó*R*|uv.2-uv.1|)))*(‖φ uv.2‖^2/2)):=by refine Ń (É fun uv=>by ring)
  _=(∫u:ℝ,‖φ u‖^2)/2+(∫u:ℝ,‖φ u‖^2)/2:=by rw[c4 gg iU,pP,pO]
  _=∫u:ℝ,‖φ u‖^2:=by ring
 have rc:∫⁻w:ℝ,ŏ (‖𝓕 φ w‖^2)≤ŏ (∫u:ℝ,‖φ u‖^2):=by
  let g:ℕ→ℝ→ENNReal:=fun n w=>ŏ ((1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖^2);have lA:∀n:ℕ,a9 (g n):=fun n=>me.comp ((aN (by fun_prop) (fun w=>by positivity)).measurable.mul (go.norm.pow 2).measurable);have iX:∀w:ℝ,Ϟ (fun n:ℕ=>g n w) ŝ (ms (ŏ (‖𝓕 φ w‖^2))):=by intro w;refine mf.continuousAt.tendsto.comp ?_;have h1:Ϟ (fun n:ℕ=>w/((n:ℝ)+1)) ŝ (ms 0):=cc.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop);have h2:Ϟ (fun n:ℕ=>(1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖^2) ŝ (ms ((1+(0:ℝ)^2)⁻¹*‖𝓕 φ w‖^2)):=(((cc.add (h1.pow 2)).inv₀ (by norm_num)).mul_const _);simpa using h2
  have p':∫⁻w:ℝ,ŏ (‖𝓕 φ w‖^2)≤d1 (fun n:ℕ=>∫⁻w:ℝ,g n w) ŝ:=by
   have h1:∫⁻w:ℝ,d1 (fun n=>g n w) ŝ≤d1 (fun n=>∫⁻w:ℝ,g n w) ŝ:=yh lA;have ũ:(fun w=>d1 (fun n=>g n w) ŝ)=fun w=>ŏ (‖𝓕 φ w‖^2):=by funext w;exact(iX w).liminf_eq
   rwa[ũ]at h1
  refine p'.trans (ji (ix fun n=>?_));have þ:(0:ℝ)<(n:ℝ)+1:=by positivity
  have ϩ:Ă (fun w:ℝ=>(1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖^2):=by
   have hK:Ă (fun w:ℝ=>(1+(w/((n:ℝ)+1))^2)⁻¹):=by have h:=Ž.comp_mul_left' (cN þ.ne');exact h.congr (É fun w=>by simp[ee])
   have DA:∀w:ℝ,‖𝓕 φ w‖≤∫u:ℝ,‖φ u‖:=fun w=>by
    rw[Ę];calc‖∫u:ℝ,È (↑(-2*Ó*u*w)*I)•φ u‖≤∫u:ℝ,‖È (↑(-2*Ó*u*w)*I)•φ u‖:=ű _
    _=∫u:ℝ,‖φ u‖:=Ń (É fun u=>by dsimp only;rw[œ,ä,ç,ĳ])
   refine(hK.mul_const ((∫u:ℝ,‖φ u‖)^2)).mono' ?_ (É fun w=>?_);·exact((aN (by fun_prop) (fun w=>by positivity)).mul (go.norm.pow 2)).aestronglyMeasurable
   ·rw[Î (by positivity)];have EL:0≤∫u:ℝ,‖φ u‖:=ck fun u=>Û (φ u);exact Ç (au (by linarith[Û (𝓕 φ w)]) (DA w)) (by positivity)
  rw[←ŵ ϩ (É fun w=>by positivity)];exact fG (uT ((n:ℝ)+1) þ)
 have gn:Ă (fun w:ℝ=>‖𝓕 φ w‖^2):=by refine⟨(go.norm.pow 2).aestronglyMeasurable,?_⟩;rw[hasFiniteIntegral_iff_ofReal (É fun w=>by positivity)];exact rc.trans_lt gV
 refine⟨gn,?_⟩;have h1:=pl n5 rc;rw[←ŵ gn (É fun w=>by positivity),dA (ck fun w=>by positivity),dA (ck fun u=>by positivity)]at h1;exact h1
lemma g3(φ:ℝ→ℂ)(iz:Ă φ)(m3:Ă (fun u:ℝ=>‖φ u‖^2))(m2:∃M:ℝ,∀u:ℝ,‖φ u‖≤M)(lm:∀ᵐu:ℝ,vk φ u):∫u:ℝ,‖φ u‖^2≤∫w:ℝ,‖𝓕 φ w‖^2:=by
 rcases m2 with⟨M,hM⟩;have IT:0≤M:=(Û (φ 0)).trans (hM 0);have gn:=(b3 φ iz m3).1;have go:Ų (𝓕 φ):=bp eZ (by fun_prop) iz;have mS:∀w:ℝ,‖𝓕 φ w‖≤∫u:ℝ,‖φ u‖:=fun w=>by
  rw[Ę];calc‖∫u:ℝ,È (↑(-2*Ó*u*w)*I)•φ u‖≤∫u:ℝ,‖È (↑(-2*Ó*u*w)*I)•φ u‖:=ű _
  _=∫u:ℝ,‖φ u‖:=Ń (É fun u=>by dsimp only;rw[œ,ä,ç,ĳ])
 let ψ:ℕ→ℝ→ℂ:=fun n w=>(((1+(w/((n:ℝ)+1))^2)⁻¹:ℝ):ℂ)*𝓕 φ w;let conv:ℕ→ℝ→ℂ:=fun n u=>∫v:ℝ,φ v*((((n:ℝ)+1)*Ó*Â (-(2*Ó*((n:ℝ)+1)*|u-v|)):ℝ):ℂ);have lK:∀n:ℕ,∀u:ℝ,conv n u=𝓕 (ψ n) (-u):=by
  intro n u;set R:ℝ:=(n:ℝ)+1;have hR:0<R:=by positivity
  rw[Ę];have ϩ:Ă (fun w:ℝ=>(1+(w/R)^2)⁻¹):=by have h:=Ž.comp_mul_left' (cN hR.ne');exact h.congr (É fun w=>by simp[ee])
  have j9:Ă (fun p:ℝ×ℝ=>È (↑(2*Ó*p.1*(u-p.2))*I)*(((1+(p.1/R)^2)⁻¹:ℝ):ℂ)*φ p.2):=by
   have sl:Ų (fun p:ℝ×ℝ=>È (↑(2*Ó*p.1*(u-p.2))*I)*(((1+(p.1/R)^2)⁻¹:ℝ):ℂ)):=kV (by fun_prop) (Ś.comp (aN (by fun_prop) (fun p=>by positivity)));refine(ϩ.ofReal.mul_prod iz).norm.mono' ?_ (É fun p=>?_);·exact sl.aestronglyMeasurable.mul iz.aestronglyMeasurable.comp_snd
   ·exact iJ (by rw[ä,ä,ç,ĳ,←ä];rfl)
  have h1:∫w:ℝ,È (↑(-2*Ó*w*-u)*I)•ψ n w=∫w:ℝ,∫v:ℝ,È (↑(2*Ó*w*(u-v))*I)*(((1+(w/R)^2)⁻¹:ℝ):ℂ)*φ v:=by
   refine Ń (É fun w=>?_);simp only[ψ,œ,Ę];rw[←é,←é];refine Ń (É fun v=>?_);have fv:È (↑(-2*Ó*w*-u)*I)*È (↑(-2*Ó*v*w)*I)=È (↑(2*Ó*w*(u-v))*I):=by rw[←Ĳ];congr 1;push_cast;ring
   calc È (↑(-2*Ó*w*-u)*I)*((((1+(w/R)^2)⁻¹:ℝ):ℂ)*(È (↑(-2*Ó*v*w)*I)*φ v))=(È (↑(-2*Ó*w*-u)*I)*È (↑(-2*Ó*v*w)*I))*(((1+(w/R)^2)⁻¹:ℝ):ℂ)*φ v:=by ring
   _=È (↑(2*Ó*w*(u-v))*I)*(((1+(w/R)^2)⁻¹:ℝ):ℂ)*φ v:=by rw[fv]
  rw[h1,ϳ j9];refine Ń (É fun v=>?_);have os:(fun w:ℝ=>È (↑(2*Ó*w*(u-v))*I)*(((1+(w/R)^2)⁻¹:ℝ):ℂ)*φ v)=fun w=>(È (↑(w*(2*Ó*(u-v)))*I)*((1+(w/R)^2:ℝ):ℂ)⁻¹)*φ v:=by funext w;push_cast;ring_nf
  dsimp only;rw[os,ah,Ζ R (2*Ó*(u-v)) hR,c2,Ψ (by positivity:(0:ℝ)<2*Ó)];simp only[R];push_cast;ring_nf
 have r7:∀u:ℝ,vk φ u→Ϟ (fun n:ℕ=>conv n u) ŝ (ms (φ u)):=by
  intro u hu;rw[Metric.tendsto_atTop];intro ε Fq;rcases Metric.continuousAt_iff.1 hu (ε/2) (by linarith)with⟨δ,aC,Fr⟩;obtain⟨N,hN⟩:=sw (À (4*(M+1)/ε)/(2*Ó*δ));refine⟨N,fun n hn=>?_⟩;set R:ℝ:=(n:ℝ)+1;have hR:0<R:=by positivity
  have ϩ:Ă (fun v:ℝ=>R*Ó*Â (-(2*Ó*R*|u-v|))):=by have h:=bW.norm.comp_mul_left' (by positivity:(2*Ó*R)≠0);have h2:=(h.const_mul (R*Ó)).comp_sub_right u;refine h2.congr (É fun v=>?_);simp only[cL,Ø,Î (Ô _).le,c2,Ψ (by positivity:(0:ℝ)<2*Ó*R),υ u v]
  have u1:∫v:ℝ,R*Ó*Â (-(2*Ó*R*|u-v|))=1:=by simp_rw[υ u];rw[qs (fun t=>R*Ó*Â (-(2*Ó*R*|t|))) u];exact a_ R hR
  have cn:conv n u-φ u=∫v:ℝ,(φ v-φ u)*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ):=by
   have h1:φ u=∫v:ℝ,φ u*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ):=by have z2:(∫v:ℝ,((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ))=((∫v:ℝ,R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ):=dy (𝕜:=ℂ);rw[é,z2,u1,jd,Ō]
   have CY:Ă (fun v:ℝ=>φ v*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)):=by
    refine(ϩ.const_mul M).mono' ?_ (É fun v=>?_);·exact iz.aestronglyMeasurable.mul ϩ.ofReal.aestronglyMeasurable
    ·rw[ä,Ø,Î (by positivity)];exact Ñ (hM v) (by positivity)
   have CX:Ă (fun v:ℝ=>φ u*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)):=ϩ.ofReal.const_mul (φ u);conv_lhs=>rw[h1]
   simp only[conv];rw[←K7 CY CX];refine Ń (É fun v=>by ring)
  rw[K5,cn];set S_in:={v:ℝ| |u-v|<δ};have cT:lk S_in:=measurableSet_lt (by fun_prop) ς;have kj:Ă (fun v:ℝ=>(φ v-φ u)*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)):=by
   refine(ϩ.const_mul (2*M)).mono' ?_ (É fun v=>?_);·exact(iz.aestronglyMeasurable.sub gy).mul ϩ.ofReal.aestronglyMeasurable
   ·rw[ä,Ø,Î (by positivity)];have iT:‖φ v-φ u‖≤2*M:=(ap _ _).trans (by linarith[hM v,hM u]);exact Ñ iT (by positivity)
  calc‖∫v:ℝ,(φ v-φ u)*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)‖≤∫v:ℝ,‖(φ v-φ u)*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)‖:=ű _
  _=(∫v in S_in,‖(φ v-φ u)*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)‖)+(∫v in S_inᶜ,‖(φ v-φ u)*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)‖):=by rw[dL cT kj.norm]
  _≤(ε/2)*1+(2*(M+1))*Â (-(2*Ó*R*δ)):=by
   gcongr
   ·calc
    ∫v in S_in,‖(φ v-φ u)*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)‖≤∫v in S_in,(ε/2)*(R*Ó*Â (-(2*Ó*R*|u-v|))):=by
     refine Ą kj.norm.integrableOn (ϩ.const_mul (ε/2)).integrableOn cT fun v hv=>?_;rw[ä,Ø,Î (by positivity)];have kc:dist v u<δ:=by rwa[Real.dist_eq,υ]
     exact Ñ (H3 (by simpa[K5]using Fr kc)) (by positivity)
    _≤∫v:ℝ,(ε/2)*(R*Ó*Â (-(2*Ó*R*|u-v|))):=dQ (ϩ.const_mul (ε/2)) (É fun v=>by positivity)
    _=(ε/2)*1:=by rw[é,u1]
   ·have te:∫v in S_inᶜ,R*Ó*Â (-(2*Ó*R*|u-v|))=Â (-(2*Ó*R*δ)):=by
     have q1:∫v in S_inᶜ,R*Ó*Â (-(2*Ó*R*|u-v|))=∫t in{t:ℝ|δ≤|t|},R*Ó*Â (-(2*Ó*R*|t|)):=by
      have lA:MeasurePreserving (fun v:ℝ=>v-u) ô ô:=measurePreserving_sub_right ô u;have yI:(fun v:ℝ=>v-u)⁻¹'{t:ℝ|δ≤|t|}=S_inᶜ:=by ext v;simp[S_in,υ]
      have bU:=lA.setIntegral_preimage_emb (measurableEmbedding_subRight u) (fun t:ℝ=>R*Ó*Â (-(2*Ó*R*|t|))) {t:ℝ|δ≤|t|};rw[yI]at bU;rw[←bU];exact ð cT.compl fun v _=>by rw[υ]
     rw[q1];have bu:{t:ℝ|δ≤|t|}=Iic (-δ)∪Ici δ:=by ext t;simp only[l7,el,Set.mem_Iic,i9,le_abs,le_neg];tauto
     have b':ϊ (Iic (-δ)) (Ici δ):=by rw[Ϥ];intro t h1 h2;linarith[mem_Iic.1 h1,mem_Ici.1 h2]
     have q':Ă (fun t:ℝ=>R*Ó*Â (-(2*Ó*R*|t|))):=by have h:=bW.norm.comp_mul_left' (by positivity:(2*Ó*R)≠0);refine(h.const_mul (R*Ó)).congr (É fun t=>?_);simp only[cL,Ø,Î (Ô _).le,c2,Ψ (by positivity:(0:ℝ)<2*Ó*R)]
     rw[bu,ϒ b' av q'.integrableOn q'.integrableOn];have DV:∫t in Ici δ,R*Ó*Â (-(2*Ó*R*|t|))=(1/2)*Â (-(2*Ó*R*δ)):=by
      rw[ð av (fun t ht=>by rw[Ψ (à aC ht)]),é,fE];have h1:=cO (a:=-(2*Ó*R)) (neg_lt_zero.2 (by positivity)) δ;have bf:(fun t:ℝ=>Â (-(2*Ó*R*t)))=fun t=>Â (-(2*Ó*R)*t):=by funext t;ring_nf
      rw[bf,h1];field_simp[hR.ne',f5.ne']
     have Hp:∫t in Iic (-δ),R*Ó*Â (-(2*Ó*R*|t|))=(1/2)*Â (-(2*Ó*R*δ)):=by
      have wd:∫t in Iic (-δ),R*Ó*Â (-(2*Ó*R*|t|))=∫t in Ici δ,R*Ó*Â (-(2*Ó*R*|t|)):=by
       have xG:=kR (ô:mz ℝ);have rI:LI⁻¹'(Ici δ)=Iic (-δ):=by ext t;simp[le_neg]
       have bU:=xG.setIntegral_preimage_emb sP (fun t:ℝ=>R*Ó*Â (-(2*Ó*R*|t|))) (Ici δ);rw[rI]at bU;rw[←bU];exact ð ea fun t _=>by simp[Bx]
      rw[wd,DV]
     rw[Hp,DV];ring
    calc∫v in S_inᶜ,‖(φ v-φ u)*((R*Ó*Â (-(2*Ó*R*|u-v|)):ℝ):ℂ)‖≤∫v in S_inᶜ,(2*(M+1))*(R*Ó*Â (-(2*Ó*R*|u-v|))):=by refine Ą kj.norm.integrableOn (ϩ.const_mul (2*(M+1))).integrableOn cT.compl fun v _=>?_;rw[ä,Ø,Î (by positivity)];have iT:‖φ v-φ u‖≤2*(M+1):=(ap _ _).trans (by linarith[hM v,hM u]);exact Ñ iT (by positivity)
    _=(2*(M+1))*Â (-(2*Ó*R*δ)):=by rw[é,te]
  _<ε:=by
   have h1:À (4*(M+1)/ε)<2*Ó*R*δ:=by
    have uY:(N:ℝ)≤R:=by
     have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
     linarith
    have h2:=(bC (by positivity:0<2*Ó*δ)).1 hN;have h3:(N:ℝ)*(2*Ó*δ)≤R*(2*Ó*δ):=Ñ uY (by positivity);linarith[show R*(2*Ó*δ)=2*Ó*R*δ by ring]
   have h2:4*(M+1)/ε<Â (2*Ó*R*δ):=by have:=ie.2 h1;rwa[ĕ (by positivity)]at this
   have h3:(2*(M+1))*Â (-(2*Ó*R*δ))<ε/2:=by rw[ϑ,←bP,bC (Ô _)];have h4:=(bC Fq).1 h2;linarith
   linarith
 have CJ:∫⁻u:ℝ,ŏ (‖φ u‖^2)≤ŏ (∫w:ℝ,‖𝓕 φ w‖^2):=by
  have p':∫⁻u:ℝ,ŏ (‖φ u‖^2)≤d1 (fun n:ℕ=>∫⁻u:ℝ,ŏ (‖conv n u‖^2)) ŝ:=by
   have lA:∀n:ℕ,a9 (fun u:ℝ=>ŏ (‖conv n u‖^2)):=fun n=>by
    have yi:Ă (ψ n):=by
     set R:ℝ:=(n:ℝ)+1;have hK:Ă (fun w:ℝ=>(1+(w/R)^2)⁻¹):=by have h:=Ž.comp_mul_left' (cN (by positivity:R≠0));exact h.congr (É fun w=>by simp[ee])
     have lg:Ų fun w:ℝ=>(((1+(w/R)^2)⁻¹:ℝ):ℂ):=Ś.comp (aN (by fun_prop) (fun w=>by positivity));refine(hK.mul_const (∫u:ℝ,‖φ u‖)).mono' ?_ (É fun w=>?_);·exact(lg.mul go).aestronglyMeasurable
     ·simp only[ψ,R,ä,Ø,Î (by positivity:0≤(1+(w/((n:ℝ)+1))^2)⁻¹)];exact Ç (mS w) (by positivity)
    have bs:Ų (conv n):=by have:conv n=fun u=>𝓕 (ψ n) (-u):=funext (lK n);rw[this];exact(bp eZ (by fun_prop) yi).comp continuous_neg
    exact me.comp (bs.norm.pow 2).measurable
   have Kk:(fun u:ℝ=>ŏ (‖φ u‖^2))=ᵐ[ô]fun u=>d1 (fun n=>ŏ (‖conv n u‖^2)) ŝ:=by filter_upwards[lm]with u hu;have iX:Ϟ (fun n=>ŏ (‖conv n u‖^2)) ŝ (ms (ŏ (‖φ u‖^2))):=mf.continuousAt.tendsto.comp (((r7 u hu).norm).pow 2);exact iX.liminf_eq.symm
   rw[lintegral_congr_ae Kk];exact yh lA
  refine p'.trans (ji (ix fun n=>?_));set R:ℝ:=(n:ℝ)+1;have hR:0<R:=by positivity
  have hK:Ă (fun w:ℝ=>(1+(w/R)^2)⁻¹):=by have h:=Ž.comp_mul_left' (cN hR.ne');exact h.congr (É fun w=>by simp[ee])
  have lg:Ų fun w:ℝ=>(((1+(w/R)^2)⁻¹:ℝ):ℂ):=Ś.comp (aN (by fun_prop) (fun w=>by positivity));have yi:Ă (ψ n):=by
   refine(hK.mul_const (∫u:ℝ,‖φ u‖)).mono' ?_ (É fun w=>?_);·exact(lg.mul go).aestronglyMeasurable
   ·simp only[ψ,R,ä,Ø,Î (by positivity:0≤(1+(w/((n:ℝ)+1))^2)⁻¹)];exact Ç (mS w) (by positivity)
  have BE:Ă (fun w:ℝ=>‖ψ n w‖^2):=by
   refine gn.mono' ?_ (É fun w=>?_);·exact((lg.mul go).norm.pow 2).aestronglyMeasurable
   ·rw[Î (Ĉ _)];simp only[ψ,R,ä,Ø,Î (by positivity:0≤(1+(w/((n:ℝ)+1))^2)⁻¹)];have h1:(1+(w/((n:ℝ)+1))^2)⁻¹≤1:=sR (by linarith[Ĉ (w/((n:ℝ)+1))]);calc((1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖)^2≤(1*‖𝓕 φ w‖)^2:=by gcongr
    _=‖𝓕 φ w‖^2:=by ring
  have yq:=b3 (ψ n) yi BE;have r8:Ă (fun u:ℝ=>‖conv n u‖^2):=by
   have ũ:(fun u:ℝ=>‖conv n u‖^2)=fun u=>‖𝓕 (ψ n) (-u)‖^2:=by funext u;rw[lK n u]
   rw[ũ];exact yq.1.comp_neg
  rw[←ŵ r8 (É fun u=>by positivity)];refine fG ?_;have wd:∫u:ℝ,‖conv n u‖^2=∫u:ℝ,‖𝓕 (ψ n) u‖^2:=by
   have ũ:(fun u:ℝ=>‖conv n u‖^2)=fun u=>‖𝓕 (ψ n) (-u)‖^2:=by funext u;rw[lK n u]
   rw[ũ,integral_neg_eq_self (fun u:ℝ=>‖𝓕 (ψ n) u‖^2)]
  rw[wd];refine yq.2.trans (Jk BE gn fun w=>?_);simp only[ψ,R,ä,Ø,Î (by positivity:0≤(1+(w/((n:ℝ)+1))^2)⁻¹)];have h1:(1+(w/((n:ℝ)+1))^2)⁻¹≤1:=sR (by linarith[Ĉ (w/((n:ℝ)+1))]);calc((1+(w/((n:ℝ)+1))^2)⁻¹*‖𝓕 φ w‖)^2≤(1*‖𝓕 φ w‖)^2:=by gcongr
  _=‖𝓕 φ w‖^2:=by ring
 have h1:=pl n5 CJ;rw[←ŵ m3 (É fun u=>by positivity),dA (ck fun u=>by positivity),dA (ck fun w=>by positivity)]at h1;exact h1
lemma fM(N m:ℕ)(hm:1≤ m)(T:ℝ)(hT:1≤T):∑n∈Á 1 N,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤2+4*(m:ℝ)/T:=by
 have a6:(0:ℝ)<(m:ℝ):=by positivity
 set S_lo:=(Á 1 N).filter (fun n=>2*n< m);set S_mid:=(Á 1 N).filter (fun n=>m≤2*n∧n≤2*m);set S_hi:=(Á 1 N).filter (fun n=>2*m<n);have Ε:∑n∈Á 1 N,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))=(∑n∈S_lo,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))+(∑n∈S_mid,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))+(∑n∈S_hi,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by
  have nU:ϊ S_lo S_mid:=Υ.2 fun _ _ h1 h2=>by omega
  have zZ:ϊ (S_lo∪S_mid) S_hi:=md.2 ⟨Υ.2 fun _ _ h1 h2=>by omega,Υ.2 fun _ _ h1 h2=>by omega⟩;rw[←Ŏ nU,←Ŏ zZ];congr 1;ext n;simp only[S_lo,S_mid,S_hi,Ğ,Ã];constructor
  ·intro h;by_cases h1:2*n< m;·exact Or.inl (Or.inl ⟨h,h1⟩)
   ·by_cases h2:n≤2*m;·exact Or.inl (Or.inr ⟨h,by omega,h2⟩)
    ·exact Or.inr ⟨h,by omega⟩
  ·rintro((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩)<;>exact h
 rw[Ε];have Cv:∑n∈S_mid,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤2*(1+(m:ℝ)/T):=by
  calc
  ∑n∈S_mid,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤∑n∈S_mid,Â (-((T/(m:ℝ))*|(n:ℝ)-(m:ℝ)|)):=by
   refine Ð fun n hn=>î.2 ?_;simp only[S_mid,Ã,Ä]at hn;have þ:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have Do:|(n:ℝ)-(m:ℝ)|/(2*(m:ℝ))≤|À (n:ℝ)-À (m:ℝ)|:=by
    rcases le_total (m:ℝ) (n:ℝ)with t1|Co
    ·rw[Ŝ (az.2 t1),Ŝ (az.2 (Ï a6 t1))];have h1:=Ò (Ϫ a6 þ);rw[ù a6.ne' þ.ne']at h1;have h2:1-(m:ℝ)/(n:ℝ)=((n:ℝ)-(m:ℝ))/(n:ℝ):=by field_simp[þ.ne']
     have eI:(n:ℝ)≤2*(m:ℝ):=by exact_mod_cast hn.2.2
     calc((n:ℝ)-(m:ℝ))/(2*(m:ℝ))≤((n:ℝ)-(m:ℝ))/(n:ℝ):=by gcongr
     _≤À (n:ℝ)-À (m:ℝ):=by linarith
    ·rw[υ (n:ℝ),Ŝ (az.2 Co),υ (À (n:ℝ)),Ŝ (az.2 (Ï þ Co))];have h1:=Ò (Ϫ þ a6);rw[ù þ.ne' a6.ne']at h1;have h2:1-(n:ℝ)/(m:ℝ)=((m:ℝ)-(n:ℝ))/(m:ℝ):=by field_simp[a6.ne']
     calc((m:ℝ)-(n:ℝ))/(2*(m:ℝ))≤((m:ℝ)-(n:ℝ))/(m:ℝ):=by gcongr;linarith
     _≤À (m:ℝ)-À (n:ℝ):=by linarith
   have ů:=Ç Do (by linarith:0≤2*T);have bf:2*T*(|(n:ℝ)-(m:ℝ)|/(2*(m:ℝ)))=(T/(m:ℝ))*|(n:ℝ)-(m:ℝ)|:=by field_simp[a6.ne']
   linarith
  _≤2*(1+1/(T/(m:ℝ))):=iD S_mid m (T/(m:ℝ)) (by positivity)
  _=2*(1+(m:ℝ)/T):=by field_simp[a6.ne',(by linarith:T≠0)]
 have nv:∑n∈S_lo,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤(m:ℝ)/T:=by
  have KT:2*T≤Â (2*T*À 2):=by
   have dX:(1/2:ℝ)≤À 2:=by have:=Ò (by norm_num:(0:ℝ)<1/2);rw[ù (by norm_num) (by norm_num),dz]at this;linarith
   have h1:1+2*T*À 2≤Â (2*T*À 2):=by linarith[Õ (2*T*À 2)]
   have h2:1+T/2≤Â (T*À 2):=by have:=Õ (T*À 2);nlinarith
   have gQ:Â (2*T*À 2)=(Â (T*À 2))^2:=by rw[sq,←ñ];congr 1;ring
   have ge:(1+T/2)^2≤(Â (T*À 2))^2:=ě (by linarith) h2 2;rw[gQ];nlinarith[Ĉ (T-2)]
  calc
  ∑n∈S_lo,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤∑_n∈S_lo,(1/(2*T)):=by
   refine Ð fun n hn=>?_;simp only[S_lo,Ã,Ä]at hn;have þ:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have HF:2*(n:ℝ)≤(m:ℝ):=by exact_mod_cast hn.2.le
   have wo:À 2≤|À (n:ℝ)-À (m:ℝ)|:=by
    have wf:(n:ℝ)≤(m:ℝ):=by linarith
    rw[υ,Ŝ (az.2 (Ï þ wf)),←ù a6.ne' þ.ne'];exact Ï (by norm_num) (by rw[ă þ];linarith)
   calc Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤Â (-(2*T*À 2)):=î.2 (by nlinarith)
   _=1/Â (2*T*À 2):=by rw[ϑ,ϴ]
   _≤1/(2*T):=ã (by positivity) KT
  _=(S_lo.card:ℝ)*(1/(2*T)):=by rw[ĥ,ś]
  _≤(m:ℝ)*(1/(2*T)):=by
   have ő:S_lo⊆Á 1 m:=fun n hn=>by simp only[S_lo,Ã,Ä]at hn⊢;omega
   have bJ:(S_lo.card:ℝ)≤(m:ℝ):=by simpa using(Ņ.2 (Ť ő):(S_lo.card:ℝ)≤((Á 1 m).card:ℝ))
   gcongr
  _≤(m:ℝ)/T:=by rw[ϐ];gcongr;linarith
 have oQ:∑n∈S_hi,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤(m:ℝ)/T:=by
  have D9:T≤Â (2*(T-1)*À 2):=by
   have dX:(1/2:ℝ)≤À 2:=by have:=Ò (by norm_num:(0:ℝ)<1/2);rw[ù (by norm_num) (by norm_num),dz]at this;linarith
   have h1:1+2*(T-1)*À 2≤Â (2*(T-1)*À 2):=by linarith[Õ (2*(T-1)*À 2)]
   nlinarith
  calc
  ∑n∈S_hi,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))≤∑n∈S_hi,(1/T)*((m:ℝ)^2*(1/((n-1:ℕ):ℝ)-1/(n:ℝ))):=by
   refine Ð fun n hn=>?_;simp only[S_hi,Ã,Ä]at hn;have þ:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have lz:2≤n:=by omega
   have aX:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
   have jy:|À (n:ℝ)-À (m:ℝ)|=À ((n:ℝ)/(m:ℝ)):=by rw[Ŝ (az.2 (Ï a6 (by exact_mod_cast(by omega:m≤n)))),←ù þ.ne' a6.ne']
   rw[jy];have pC:-(2*T*À ((n:ℝ)/(m:ℝ)))=-(2*(T-1)*À ((n:ℝ)/(m:ℝ)))+-(2*À ((n:ℝ)/(m:ℝ))):=by ring
   rw[pC,ñ];have Df:Â (-(2*(T-1)*À ((n:ℝ)/(m:ℝ))))≤1/T:=by
    have wo:À 2≤À ((n:ℝ)/(m:ℝ)):=Ï (by norm_num) (by rw[ă a6];exact_mod_cast(by omega:2*m≤n));calc Â (-(2*(T-1)*À ((n:ℝ)/(m:ℝ))))≤Â (-(2*(T-1)*À 2)):=î.2 (by nlinarith)
    _=1/Â (2*(T-1)*À 2):=by rw[ϑ,ϴ]
    _≤1/T:=ã (by linarith) D9
   have De:Â (-(2*À ((n:ℝ)/(m:ℝ))))≤(m:ℝ)^2*(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
    have Dl:Â (-(2*À ((n:ℝ)/(m:ℝ))))=(m:ℝ)^2/(n:ℝ)^2:=by rw[ϑ,show 2*À ((n:ℝ)/(m:ℝ))=À (((n:ℝ)/(m:ℝ))^2)by rw[ı];ring,ĕ (by positivity),kO,inv_div]
    rw[Dl];have cn:1/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ)):=by
     have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[Ź (by omega:1≤n),Ţ]
     field_simp[þ.ne',aX.ne'];linarith[ζ]
    rw[cn,ϐ];refine Ļ (Ĉ _) (gW aX þ) ?_;have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[Ź (by omega:1≤n),Ţ]
    rw[ζ];nlinarith
   exact Ĝ Df De (Ô _).le (by positivity)
  _=((m:ℝ)^2/T)*∑n∈S_hi,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by rw[Þ];refine Ì rfl fun n _=>by ring
  _≤((m:ℝ)^2/T)*(1/(2*(m:ℝ))):=by
   gcongr;have ő:S_hi⊆Á (2*m+1) (max N (2*m+1)):=fun n hn=>by simp only[S_hi,Ã,Ä]at hn⊢;omega
   have gh:∀n∈Á (2*m+1) (max N (2*m+1)),0≤1/((n-1:ℕ):ℝ)-1/(n:ℝ):=fun n hn=>by
    simp only[Ä]at hn;have h1:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
    have h2:((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast(ig n 1)
    linarith[ã h1 h2]
   refine(Ë ő (fun n hn _=>gh n hn)).trans ?_;have gc:∀k:ℕ,2*m≤k→∑n∈Á (2*m+1) k,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))=1/((2*m:ℕ):ℝ)-1/(k:ℝ):=by
    intro k hk;induction k with
    |zero=>omega
    |succ j ih=>
     by_cases hj:j<2*m
     ·have:j+1=2*m:=by omega
      have i0:Á (2*m+1) (j+1)=∅:=by ext r;simp only[Ä,ϡ,kN];omega
      rw[i0,ž,this];ring
     ·have hI:Á (2*m+1) (j+1)=insert (j+1) (Á (2*m+1) j):=by ext r;simp only[Ä,â];omega
      rw[hI,å (by simp only[Ä];omega),ih (by omega)];simp only[Đ];ring
   rw[gc (max N (2*m+1)) (by omega)];have KS:((2*m:ℕ):ℝ)=2*(m:ℝ):=by push_cast;rfl
   have EE:0≤1/((max N (2*m+1):ℕ):ℝ):=by positivity
   rw[KS];linarith
  _=(m:ℝ)/(2*T):=by field_simp[a6.ne',(by linarith:T≠0)]
  _≤(m:ℝ)/T:=by
   have:0≤(m:ℝ)/T:=by positivity
   linarith[show(m:ℝ)/(2*T)=((m:ℝ)/T)/2 by ring]
 have vR:2*(1+(m:ℝ)/T)+(m:ℝ)/T+(m:ℝ)/T=2+4*(m:ℝ)/T:=by ring
 linarith[Cv,nv,oQ,vR]
lemma ll(e9 T:ℝ)(hT:1≤T)(N:ℕ)(a:ℕ→ℂ):∫y in Ý (e9-T) (e9+T),‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2≤80*∑n∈Á 1 N,(T+(n:ℝ))*‖a n‖^2:=by
 have i2:0<T:=by linarith
 let a':ℕ→ℂ:=fun n=>a n*È (↑(-(e9*À (n:ℝ)))*I);have uL:∀n,‖a' n‖=‖a n‖:=fun n=>by simp only[a',ä,ç,Ō]
 have pD:∫y in Ý (e9-T) (e9+T),‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2=∫t in Ý (-T) T,‖∑n∈Á 1 N,a' n*È (↑(-(t*À (n:ℝ)))*I)‖^2:=by
  have xG:=measurePreserving_add_left (ô:mz ℝ) e9;have rI:(fun t:ℝ=>e9+t)⁻¹' Ý (e9-T) (e9+T)=Ý (-T) T:=by ext t;simp only[Set.mem_preimage,Ο];constructor<;>intro⟨h1,h2⟩<;>constructor<;>linarith
  rw[←rI,←xG.setIntegral_preimage_emb (measurableEmbedding_addLeft e9),rI];refine ð á fun t _=>?_;congr 2;refine Ì rfl fun n _=>?_;simp only[a',ķ,←Ĳ];congr 2;push_cast;ring
 rw[pD];set P:ℝ→ℂ:=fun t=>∑n∈Á 1 N,a' n*È (↑(-(t*À (n:ℝ)))*I);have q9:Ų P:=continuous_finset_sum (Á 1 N) fun n _=>bQ.mul (by fun_prop);have DK:∃M:ℝ,∀t:ℝ,‖P t‖^2≤M:=by
  refine⟨(∑n∈Á 1 N,‖a' n‖)^2,fun t=>?_⟩;have h1:‖P t‖≤∑n∈Á 1 N,‖a' n‖:=by refine(ĩ _ _).trans (Ð fun n _=>?_);rw[ä,ç,Ō]
  exact au (by linarith[Û (P t),ó (s:=Á 1 N) (fun n _=>Û (a' n))]) h1
 have ϩ:Ă (fun t:ℝ=>(1+(t/(2*T))^2)⁻¹):=by have h:=Ž.comp_mul_left' (cN (by positivity:2*T≠0));exact h.congr (É fun t=>by simp[ee])
 have q_:Ă (fun t:ℝ=>(1+(t/(2*T))^2)⁻¹*‖P t‖^2):=by
  rcases DK with⟨M,hM⟩;refine(ϩ.mul_const M).mono' ?_ (É fun t=>?_);·exact((aN (by fun_prop) (fun t=>by positivity)).mul (q9.norm.pow 2)).aestronglyMeasurable
  ·rw[Î (by positivity)];exact Ç (hM t) (by positivity)
 have Gj:∫t in Ý (-T) T,‖P t‖^2≤(5/4:ℝ)*∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:=by
  rw[←é];calc
  ∫t in Ý (-T) T,‖P t‖^2≤∫t in Ý (-T) T,(5/4:ℝ)*((1+(t/(2*T))^2)⁻¹*‖P t‖^2):=by
   refine Ą (q9.norm.pow 2).integrableOn_Icc (q_.const_mul _).integrableOn á fun t ht=>?_;have Jz:(t/(2*T))^2≤1/4:=by
    have je:|t|≤T:=cP.2 ht;have h1:|t/(2*T)|≤1/2:=by rw[vc,Ψ (by positivity:0<2*T),Ė (by positivity)];linarith
    calc(t/(2*T))^2=|t/(2*T)|^2:=(HZ _).symm
    _≤(1/2)^2:=au (by linarith[cd (t/(2*T))]) h1
    _=1/4:=by norm_num
   have fu:(4/5:ℝ)≤(1+(t/(2*T))^2)⁻¹:=by rw[inv_eq_one_div,ă (by positivity)];linarith
   nlinarith[Ĉ ‖P t‖]
  _≤∫t:ℝ,(5/4:ℝ)*((1+(t/(2*T))^2)⁻¹*‖P t‖^2):=dQ (q_.const_mul _) (É fun t=>by positivity)
 have wJ:((∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ)=∑m∈Á 1 N,∑n∈Á 1 N,a' m*ŀ ℂ (a' n)*(((2*T:ℝ):ℂ)*Ó*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by
  have z2:((∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ)=∫t:ℝ,(((1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ):=(dy (𝕜:=ℂ)).symm;rw[z2];have bf:(fun t:ℝ=>(((1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ))=fun t=>∑m∈Á 1 N,∑n∈Á 1 N,(a' m*ŀ ℂ (a' n))*(È (↑(t*(À (n:ℝ)-À (m:ℝ)))*I)*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹):=by
   funext t;have gQ:((‖P t‖^2:ℝ):ℂ)=P t*ŀ ℂ (P t):=by rw[sH,ϧ]
   rw[cS,gQ];simp only[P,map_sum];rw[bl,Þ];refine Ì rfl fun m _=>?_;rw[Þ,Þ];refine Ì rfl fun n _=>?_;rw[KX,←sI];have uD:ŀ ℂ (↑(-(t*À (n:ℝ)))*I)=↑(t*À (n:ℝ))*I:=by simp only[KX,po,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg,map_neg,neg_neg]
   rw[uD];have fv:È (↑(-(t*À (m:ℝ)))*I)*È (↑(t*À (n:ℝ))*I)=È (↑(t*(À (n:ℝ)-À (m:ℝ)))*I):=by rw[←Ĳ];congr 1;push_cast;ring
   rw[eV];calc((1+(t/(2*T))^2:ℝ):ℂ)⁻¹*(a' m*È (↑(-(t*À (m:ℝ)))*I)*(ŀ ℂ (a' n)*È (↑(t*À (n:ℝ))*I)))=(a' m*ŀ ℂ (a' n))*((È (↑(-(t*À (m:ℝ)))*I)*È (↑(t*À (n:ℝ))*I))*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹):=by ring
   _=(a' m*ŀ ℂ (a' n))*(È (↑(t*(À (n:ℝ)-À (m:ℝ)))*I)*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹):=by rw[fv]
  rw[bf];have mK:∀m∈Á 1 N,∀n∈Á 1 N,Ă (fun t:ℝ=>(a' m*ŀ ℂ (a' n))*(È (↑(t*(À (n:ℝ)-À (m:ℝ)))*I)*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _;refine(ϩ.const_mul ‖a' m*ŀ ℂ (a' n)‖).mono' ?_ (É fun t=>?_);·exact(kV bQ (kV (by fun_prop) (aN (Ś.comp (by fun_prop)) (fun t=>ľ.2 (by positivity:(0:ℝ)<1+(t/(2*T))^2).ne')))).aestronglyMeasurable
   ·have h1:‖È (↑(t*(À (n:ℝ)-À (m:ℝ)))*I)*((1+(t/(2*T))^2:ℝ):ℂ)⁻¹‖=(1+(t/(2*T))^2)⁻¹:=by rw[ä,ç,ĳ,mr,Ø,Î (by positivity)]
    rw[ä,h1]
  rw[fH _ (fun m hm=>vr _ (fun n hn=>mK m hm n hn))];refine Ì rfl fun m hm=>?_;rw[fH _ (fun n hn=>mK m hm n hn)];refine Ì rfl fun n _=>?_;rw[é,Ζ (2*T) (À (n:ℝ)-À (m:ℝ)) (by positivity)]
 have pU:∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2≤2*T*Ó*∑m∈Á 1 N,‖a' m‖^2*(2+4*(m:ℝ)/T):=by
  have gh:0≤∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:=ck fun t=>by positivity
  calc∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2=‖((∫t:ℝ,(1+(t/(2*T))^2)⁻¹*‖P t‖^2:ℝ):ℂ)‖:=by rw[Ø,Î gh]
  _≤∑m∈Á 1 N,∑n∈Á 1 N,‖a' m‖*‖a' n‖*(2*T*Ó*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by rw[wJ];refine(ĩ _ _).trans (Ð fun m _=>(ĩ _ _).trans (Ð fun n _=>?_));simp only[ä,jV,Ø,Î (by positivity:0≤2*T),Î f5.le,Î (Ô _).le];exact aA
  _≤∑m∈Á 1 N,∑n∈Á 1 N,((‖a' m‖^2+‖a' n‖^2)/2)*(2*T*Ó*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by
   refine Ð fun m _=>Ð fun n _=>?_;have o3:‖a' m‖*‖a' n‖≤(‖a' m‖^2+‖a' n‖^2)/2:=by nlinarith[Ĉ (‖a' m‖-‖a' n‖)]
   exact Ñ o3 (by positivity)
  _=2*T*Ó*∑m∈Á 1 N,‖a' m‖^2*∑n∈Á 1 N,Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)):=by
   have h1:∑m∈Á 1 N,∑n∈Á 1 N,((‖a' m‖^2+‖a' n‖^2)/2)*(2*T*Ó*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))=(∑m∈Á 1 N,∑n∈Á 1 N,(‖a' m‖^2/2)*(2*T*Ó*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))))+(∑m∈Á 1 N,∑n∈Á 1 N,(‖a' n‖^2/2)*(2*T*Ó*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))):=by rw[←Ā];refine Ì rfl fun m _=>?_;rw[←Ā];refine Ì rfl fun n _=>by ring
   rw[h1];have FD:∑m∈Á 1 N,∑n∈Á 1 N,(‖a' n‖^2/2)*(2*T*Ó*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|)))=∑m∈Á 1 N,∑n∈Á 1 N,(‖a' m‖^2/2)*(2*T*Ó*Â (-(2*T*|À (n:ℝ)-À (m:ℝ)|))):=by rw[Ι];refine Ì rfl fun m _=>Ì rfl fun n _=>by rw[υ (À (m:ℝ))]
   rw[FD,←two_mul,Þ,Þ];refine Ì rfl fun m _=>?_;rw[Þ,Þ,Þ];refine Ì rfl fun n _=>by ring
  _≤2*T*Ó*∑m∈Á 1 N,‖a' m‖^2*(2+4*(m:ℝ)/T):=by gcongr with m hm;exact fM N m (Ä.mp hm).1 T hT
 have yZ:Ó≤4:=xp.le;calc∫t in Ý (-T) T,‖P t‖^2≤(5/4:ℝ)*(2*T*Ó*∑m∈Á 1 N,‖a' m‖^2*(2+4*(m:ℝ)/T)):=Gj.trans (Ç pU (by norm_num))
 _=(5/2*Ó)*∑m∈Á 1 N,(2*T+4*(m:ℝ))*‖a m‖^2:=by rw[Þ,Þ,Þ];refine Ì rfl fun m _=>?_;rw[uL m];field_simp[i2.ne'];ring
 _≤80*∑m∈Á 1 N,(T+(m:ℝ))*‖a m‖^2:=by
  rw[Þ,Þ];refine Ð fun m _=>?_;have h1:(5/2*Ó)*(2*T+4*(m:ℝ))≤80*(T+(m:ℝ)):=by have:0≤(m:ℝ):=ß m;nlinarith[f5,yZ]
  rw[←ķ,←ķ];exact Ñ h1 (Ĉ ‖a m‖)
lemma ep(α T B:ℝ)(cf:0<α)(i2:0<T)(hB:0≤B)(a:ℕ→ℂ)(mc:a 0=0)(gP:ï (fun n:ℕ=>‖a n‖/(n:ℝ)))(y:ℝ)(DA:∀u:ℝ,|u-y|≤T/2→‖∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+Å*u))‖≤B):‖∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+α+Å*y))‖≤B+(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
 have gf:0<Ó:=f5;have tS:∀n:ℕ,1≤n→((n:ℝ):ℂ)^(-(α:ℂ))=((Ó:ℂ)⁻¹)*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*((n:ℝ):ℂ)^(-(Å*ξ)):=by
  intro n hn;have þ:(0:ℝ)<(n:ℝ):=by positivity
  have aD:0≤À (n:ℝ):=Ö (by exact_mod_cast hn);have h1:=Ζ α (-(À (n:ℝ))) cf;rw[Bx,Ŝ aD]at h1;have zo:((n:ℝ):ℂ)^(-(α:ℂ))=((Â (-(α*À (n:ℝ))):ℝ):ℂ):=by rw[æ (by exact_mod_cast þ.ne'),←ā þ.le,Η];congr 1;push_cast;ring
  have v2:∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*((n:ℝ):ℂ)^(-(Å*ξ))=(α:ℂ)⁻¹*∫ξ:ℝ,È (↑(ξ*-(À (n:ℝ)))*I)*((1+(ξ/α)^2:ℝ):ℂ)⁻¹:=by
   rw[←é];refine Ń (É fun ξ=>?_);have uB:((n:ℝ):ℂ)^(-(Å*ξ))=È (↑(ξ*-(À (n:ℝ)))*I):=by rw[æ (by exact_mod_cast þ.ne'),←ā þ.le];congr 1;push_cast;ring
   have Gw:((α/(α^2+ξ^2):ℝ):ℂ)=(α:ℂ)⁻¹*((1+(ξ/α)^2:ℝ):ℂ)⁻¹:=by
    have Ee:α/(α^2+ξ^2)=α⁻¹*(1+(ξ/α)^2)⁻¹:=by field_simp[cf.ne',(by positivity:α^2+ξ^2≠0)]
    rw[Ee];push_cast;ring
   dsimp only;rw[uB,Gw];ring
  rw[zo,v2,h1];have yY:(Ó:ℂ)≠0:=by exact_mod_cast gf.ne'
  have ps:(α:ℂ)≠0:=by exact_mod_cast cf.ne'
  field_simp[yY,ps]
 have ϩ:Ă (fun ξ:ℝ=>α/(α^2+ξ^2)):=by
  have h:=Ž.comp_mul_left' (cN cf.ne');refine(h.const_mul (α⁻¹)).congr (É fun ξ=>?_);have:α⁻¹*(1+(α⁻¹*ξ)^2)⁻¹=α/(α^2+ξ^2):=by field_simp[cf.ne',(by positivity:α^2+ξ^2≠0)]
  exact this
 have u0:∫ξ:ℝ,α/(α^2+ξ^2)=Ó:=by
  have h1:=Ζ α 0 cf;simp only[Ϲ,cw,ϸ,dN,ĳ,abs_zero,jT,jd,Ō]at h1;have h2:((∫ξ:ℝ,α/(α^2+ξ^2):ℝ):ℂ)=(α:ℂ)⁻¹*∫ξ:ℝ,((1+(ξ/α)^2:ℝ):ℂ)⁻¹:=by
   have z2:((∫ξ:ℝ,α/(α^2+ξ^2):ℝ):ℂ)=∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ):=(dy (𝕜:=ℂ)).symm;rw[z2,←é];refine Ń (É fun ξ=>?_);have:α/(α^2+ξ^2)=α⁻¹*(1+(ξ/α)^2)⁻¹:=by field_simp[cf.ne',(by positivity:α^2+ξ^2≠0)]
   dsimp only;rw[this];push_cast;ring
  rw[h1]at h2;have ps:(α:ℂ)≠0:=by exact_mod_cast cf.ne'
  have h3:((∫ξ:ℝ,α/(α^2+ξ^2):ℝ):ℂ)=(Ó:ℂ):=by rw[h2];simp only[neg_zero,jT,jd,Ō];field_simp[ps]
  exact_mod_cast h3
 have gj:∀n:ℕ,1≤n→∀u:ℝ,‖((n:ℝ):ℂ)^(-(1+Å*u))‖=1/(n:ℝ):=by
  intro n hn u;have þ:(0:ℝ)<(n:ℝ):=by positivity
  rw[Ĕ þ];simp only[bk,eW,dd,df,jX,ϸ,jY,de,Ϲ,qn,ϫ,ļ,ϴ]
 have fP:∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+α+Å*y))=((Ó:ℂ)⁻¹)*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+Å*(y+ξ)))):=by
  have ln:∀n:ℕ,a n*((n:ℝ):ℂ)^(-(1+α+Å*y))=((Ó:ℂ)⁻¹)*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Å*(y+ξ)))):=by
   intro n;by_cases hn:n=0;·subst hn;simp[mc]
   ·have aI:1≤n:=by omega
    have hU:((n:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(n:ℝ)≠0)
    have Ε:((n:ℝ):ℂ)^(-(1+α+Å*y))=((n:ℝ):ℂ)^(-(1+Å*y))*((n:ℝ):ℂ)^(-(α:ℂ)):=by rw[←f7 _ _ hU];congr 1;ring
    rw[Ε,tS n aI];have wg:a n*(((n:ℝ):ℂ)^(-(1+Å*y))*((Ó:ℂ)⁻¹*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*((n:ℝ):ℂ)^(-(Å*ξ))))=(Ó:ℂ)⁻¹*∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Å*(y+ξ)))):=by
     rw[←ķ (a n),←ķ,Ş (a n*_) (Ó:ℂ)⁻¹,ķ,←é];congr 1;refine Ń (É fun ξ=>?_);dsimp only;have GR:((n:ℝ):ℂ)^(-(1+Å*y))*((n:ℝ):ℂ)^(-(Å*ξ))=((n:ℝ):ℂ)^(-(1+Å*(y+ξ))):=by rw[←f7 _ _ hU];congr 1;push_cast;ring
     calc(a n*((n:ℝ):ℂ)^(-(1+Å*y)))*(((α/(α^2+ξ^2):ℝ):ℂ)*((n:ℝ):ℂ)^(-(Å*ξ)))=((α/(α^2+ξ^2):ℝ):ℂ)*(a n*(((n:ℝ):ℂ)^(-(1+Å*y))*((n:ℝ):ℂ)^(-(Å*ξ)))):=by ring
     _=((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Å*(y+ξ)))):=by rw[GR]
    exact wg
  simp_rw[ln,η];congr 1;rw[←Jj];·refine Ń (É fun ξ=>?_);exact η
  ·intro n;by_cases hn:n=0;·subst hn;simp[mc];exact gy
   ·have aI:1≤n:=by omega
    have þ:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
    have bs:Ų (fun ξ:ℝ=>((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Å*(y+ξ))))):=by
     have GV:Ų (fun ξ:ℝ=>((n:ℝ):ℂ)^(-(1+Å*(y+ξ)))):=by
      have ũ:(fun ξ:ℝ=>((n:ℝ):ℂ)^(-(1+Å*(y+ξ))))=fun ξ:ℝ=>È (ij ((n:ℝ):ℂ)*(-(1+Å*((y:ℂ)+(ξ:ℂ))))):=by funext ξ;exact æ (by exact_mod_cast þ.ne') _
      rw[ũ];fun_prop
     exact((Ś.comp (bQ.div (by fun_prop) (fun ξ=>by positivity))).mul (bQ.mul GV))
    exact bs.aestronglyMeasurable
  ·have bV:∀n:ℕ,∫⁻ξ:ℝ,‖((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Å*(y+ξ))))‖ₑ≤ŏ (Ó*(‖a n‖/(n:ℝ))):=by
    intro n;by_cases hn:n=0;·subst hn;simp[mc]
    ·have aI:1≤n:=by omega
     have ũ:∀ξ:ℝ,‖((α/(α^2+ξ^2):ℝ):ℂ)*(a n*((n:ℝ):ℂ)^(-(1+Å*(y+ξ))))‖=(α/(α^2+ξ^2))*(‖a n‖/(n:ℝ)):=fun ξ=>by rw[ä,ä,Ø,Î (by positivity),←bF,gj n aI (y+ξ)];ring
     simp_rw[←xi,ũ];rw[←ŵ (ϩ.mul_const _) (É fun _=>by positivity),ah,u0]
   refine H1 ((pc bV).trans_lt ?_);rw[←kU (fun n=>by positivity) (gP.mul_left Ó)];exact gV
 rw[fP,ä,mr,Ø,Î gf.le];set F1:ℝ→ℂ:=fun u=>∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+Å*u));have lU:∀u:ℝ,‖F1 u‖≤∑' n:ℕ,‖a n‖/(n:ℝ):=fun u=>by
  refine(Α ?_).trans (iJ (ό fun n=>?_))
  ·refine gP.of_nonneg_of_le (fun _=>Û _) fun n=>?_;by_cases hn:n=0;·subst hn;simp[mc]
   ·rw[ä,gj n (by omega),ϐ]
  ·by_cases hn:n=0;·subst hn;simp[mc]
   ·rw[ä,gj n (by omega),ϐ]
 have nJ:Ă (fun ξ:ℝ=>((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)):=by
  have uC:Ų F1:=by
   refine continuous_tsum (fun n=>?_) gP fun n u=>?_
   ·by_cases hn:n=0;·subst hn;simp[mc];exact bQ
    ·have þ:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
     have ũ:(fun u:ℝ=>a n*((n:ℝ):ℂ)^(-(1+Å*u)))=fun u:ℝ=>a n*È (ij ((n:ℝ):ℂ)*(-(1+Å*(u:ℂ)))):=by funext u;rw[æ (by exact_mod_cast þ.ne')]
     rw[ũ];fun_prop
   ·by_cases hn:n=0;·subst hn;simp[mc]
    ·rw[ä,gj n (by omega),ϐ]
  refine(ϩ.mul_const (∑' n:ℕ,‖a n‖/(n:ℝ))).mono' ?_ (É fun ξ=>?_);·exact((Ś.comp (bQ.div (by fun_prop) (fun ξ=>by positivity))).mul (uC.comp (bQ.add continuous_id))).aestronglyMeasurable
  ·rw[ä,Ø,Î (by positivity)];exact Ç (lU (y+ξ)) (by positivity)
 set S_in:=Ý (-(T/2)) (T/2);have cT:lk S_in:=á;have lt:∫ξ:ℝ,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)=(∫ξ in S_in,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ))+(∫ξ in S_inᶜ,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)):=(dL cT nJ).symm;have AB:(fun ξ:ℝ=>((α/(α^2+ξ^2):ℝ):ℂ)*(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(1+Å*(y+ξ)))))=fun ξ=>((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ):=by funext ξ;simp only[F1,bF]
 rw[AB,lt];have zx:‖∫ξ in S_in,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖≤Ó*B:=by
  calc‖∫ξ in S_in,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖≤∫ξ in S_in,‖((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖:=ű _
  _≤∫ξ in S_in,(α/(α^2+ξ^2))*B:=by
   refine Ą nJ.norm.integrableOn (ϩ.mul_const B).integrableOn cT fun ξ Fo=>?_;rw[ä,Ø,Î (by positivity)];have tm:|(y+ξ)-y|≤T/2:=by rw[add_sub_cancel_left];exact cP.2 Fo
   exact Ç (DA (y+ξ) tm) (by positivity)
  _≤∫ξ:ℝ,(α/(α^2+ξ^2))*B:=dQ (ϩ.mul_const B) (É fun _=>by positivity)
  _=Ó*B:=by rw[ah,u0]
 have v':‖∫ξ in S_inᶜ,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖≤(4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
  have w7:∫ξ in S_inᶜ,α/(α^2+ξ^2)≤4*α/T:=by
   have z1:S_inᶜ=Iio (-(T/2))∪Ioi (T/2):=by
    ext ξ;simp only[S_in,Set.mem_compl_iff,Ο,el,ew,aE];constructor
    ·intro h;by_cases h1:ξ< -(T/2);·exact Or.inl h1
     ·exact Or.inr (ec fun h2=>h ⟨H0.1 h1,h2⟩)
    ·rintro(h|h)⟨h1,h2⟩<;>linarith
   have b':ϊ (Iio (-(T/2))) (Ioi (T/2)):=by rw[Ϥ];intro ξ h1 h2;linarith[mem_Iio.1 h1,mem_Ioi.1 h2]
   rw[z1,ϒ b' ħ ϩ.integrableOn ϩ.integrableOn];have Hm:∫ξ in Ioi (T/2),α/(α^2+ξ^2)≤2*α/T:=by
    calc∫ξ in Ioi (T/2),α/(α^2+ξ^2)≤∫ξ in Ioi (T/2),α*ξ^(-2:ℝ):=by refine Ą ϩ.integrableOn ((integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by positivity:(0:ℝ)<T/2)).const_mul α) ħ fun ξ Fo=>?_;have qA:0<ξ:=iI (by positivity) Fo;rw[show ξ^(-2:ℝ)=(ξ^2)⁻¹by rw[Ł qA.le,cV],←bP];exact Ļ cf.le (ia qA) (by linarith[Ĉ α])
    _=2*α/T:=by rw[é,integral_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by positivity:(0:ℝ)<T/2)];norm_num;rw[ļ];field_simp[i2.ne']
   have Ho:∫ξ in Iio (-(T/2)),α/(α^2+ξ^2)=∫ξ in Ioi (T/2),α/(α^2+ξ^2):=by
    have xG:=kR (ô:mz ℝ);have rI:LI⁻¹' Ioi (T/2)=Iio (-(T/2)):=by ext ξ;simp[lt_neg]
    have bU:=xG.setIntegral_preimage_emb sP (fun ξ:ℝ=>α/(α^2+ξ^2)) (Ioi (T/2));rw[rI]at bU;rw[←bU];exact ð gY fun ξ _=>by simp
   have h2:(∫ξ in Ioi (T/2),α/(α^2+ξ^2))+(∫ξ in Ioi (T/2),α/(α^2+ξ^2))≤4*α/T:=by linarith[Hm,show 2*α/T+2*α/T=4*α/T by ring]
   rw[Ho];exact h2
  calc‖∫ξ in S_inᶜ,((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖≤∫ξ in S_inᶜ,‖((α/(α^2+ξ^2):ℝ):ℂ)*F1 (y+ξ)‖:=ű _
  _≤∫ξ in S_inᶜ,(α/(α^2+ξ^2))*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by refine Ą nJ.norm.integrableOn (ϩ.mul_const _).integrableOn cT.compl fun ξ _=>?_;rw[ä,Ø,Î (by positivity)];exact Ç (lU (y+ξ)) (by positivity)
  _=(∫ξ in S_inᶜ,α/(α^2+ξ^2))*(∑' n:ℕ,‖a n‖/(n:ℝ)):=ah _ _
  _≤(4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=Ñ w7 (dO fun _=>by positivity)
 have EB:2≤Ó:=by linarith[vp]
 have iT:=(ϟ _ _).trans (ώ zx v');calc Ó⁻¹*‖(∫ξ in S_in,_)+(∫ξ in S_inᶜ,_)‖≤Ó⁻¹*(Ó*B+(4*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ))):=Ç iT (by positivity)
 _=B+(4/Ó)*(α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by field_simp[gf.ne']
 _≤B+(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=by
  have HB:4/Ó≤2:=by rw[Ė gf];linarith
  have gh:0≤(α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)):=š (by positivity) (dO fun _=>by positivity);have h1:=Ñ HB gh;linarith[show 2*((α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ)))=(2*α/T)*(∑' n:ℕ,‖a n‖/(n:ℝ))by ring]
lemma cB(σ C:ℝ)(H9:1<σ)(hC:0≤C)(a:ℕ→ℂ)(mc:a 0=0)(x3:∀n:ℕ,1≤n→‖a n‖≤C*(1+À (n:ℝ))):Ă (fun y:ℝ=>‖(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(σ+Å*y)))/(σ+Å*y)‖^2)∧∫u in Ioi (0:ℝ),‖∑n∈Á 1 ⌊Â u⌋₊,a n‖^2*Â (-2*σ*u)=(1/(2*Ó))*∫y:ℝ,‖(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(σ+Å*y)))/(σ+Å*y)‖^2:=by
 have m4:0<σ:=by linarith
 have aC:0<σ-1:=by linarith
 let φ:ℝ→ℂ:=fun u=>if 0≤u then(∑n∈Á 1 ⌊Â u⌋₊,a n)*È (-(σ:ℂ)*u)else 0;have n7:∀u:ℝ,0≤u→‖φ u‖≤C*(1+u)*Â (-(σ-1)*u):=by
  intro u hu;simp only[φ,ğ hu,ä];have rX:‖È (-(σ:ℂ)*u)‖=Â (-σ*u):=by rw[f6];simp[Ş]
  rw[rX];have qF:‖∑n∈Á 1 ⌊Â u⌋₊,a n‖≤C*(1+u)*Â u:=by
   calc‖∑n∈Á 1 ⌊Â u⌋₊,a n‖≤∑n∈Á 1 ⌊Â u⌋₊,‖a n‖:=ĩ _ _
   _≤∑_n∈Á 1 ⌊Â u⌋₊,(C*(1+u)):=by
    refine Ð fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;have eI:(n:ℝ)≤Â u:=(Ņ.2 (Ä.mp hn).2).trans (í (Ô u).le);have bv:À (n:ℝ)≤u:=by have:=Ï (by positivity) eI;rwa[ì]at this
    exact(x3 n aI).trans (Ç (by linarith) hC)
   _=(⌊Â u⌋₊:ℝ)*(C*(1+u)):=by rw[ĥ,ś];simp
   _≤Â u*(C*(1+u)):=by gcongr;exact í (Ô u).le
   _=C*(1+u)*Â u:=by ring
  calc‖∑n∈Á 1 ⌊Â u⌋₊,a n‖*Â (-σ*u)≤(C*(1+u)*Â u)*Â (-σ*u):=by gcongr
  _=C*(1+u)*Â (-(σ-1)*u):=by rw[ķ,←ñ];congr 2;ring
 have j_:∀(δ u:ℝ),0<δ→0≤u→(1+u)*Â (-δ*u)≤(1+2/δ)*Â (-(δ/2)*u):=by
  intro δ u Fr hu;have h1:(δ/2)*u≤Â ((δ/2)*u):=by linarith[Õ ((δ/2)*u)]
  have h2:u*Â (-(δ/2)*u)≤2/δ:=by
   rw[show-(δ/2)*u=-((δ/2)*u)by ring,ϑ,←bP,Ė (Ô _)];calc u=(2/δ)*((δ/2)*u):=by field_simp[Fr.ne']
   _≤(2/δ)*Â ((δ/2)*u):=Ç h1 (by positivity)
  have h3:(1+u)*Â (-(δ/2)*u)≤1+2/δ:=by have xT:Â (-(δ/2)*u)≤1:=ϥ.2 (by nlinarith);rw[add_mul,ĳ];linarith
  have Ε:Â (-δ*u)=Â (-(δ/2)*u)*Â (-(δ/2)*u):=by rw[←ñ];congr 1;ring
  rw[Ε,←ķ];exact Ñ h3 (Ô _).le
 have n8:a9 φ:=by have h1:a9 (fun u:ℝ=>∑n∈Á 1 ⌊Â u⌋₊,a n):=((Τ (fun N:ℕ=>∑n∈Á 1 N,a n)).comp ϛ).comp eS;exact rl av (h1.mul (by fun_prop)) ς
 have iz:Ă φ:=by
  have Dn:Ă (fun u:ℝ=>ģ (Ici 0) (fun u=>C*(1+2/(σ-1))*Â (-((σ-1)/2)*u)) u):=by rw[sE av];exact((ak (a:=-((σ-1)/2)) (by linarith) 0).congr_set_ae Jl.symm).const_mul _
  refine Dn.mono' n8.aestronglyMeasurable (É fun u=>?_);by_cases hu:0≤u
  ·simp only[Ĭ (i9.2 hu)];calc‖φ u‖≤C*(1+u)*Â (-(σ-1)*u):=n7 u hu
   _=C*((1+u)*Â (-(σ-1)*u)):=by ring
   _≤C*((1+2/(σ-1))*Â (-((σ-1)/2)*u)):=Ç (j_ (σ-1) u aC hu) hC
   _=C*(1+2/(σ-1))*Â (-((σ-1)/2)*u):=by ring
  ·simp[φ,hu,ĝ (show u∉Ici (0:ℝ)from hu)]
 have m2:∃M:ℝ,∀u:ℝ,‖φ u‖≤M:=by
  refine⟨C*(1+2/(σ-1)),fun u=>?_⟩;by_cases hu:0≤u
  ·calc‖φ u‖≤C*(1+u)*Â (-(σ-1)*u):=n7 u hu
   _=C*((1+u)*Â (-(σ-1)*u)):=by ring
   _≤C*((1+2/(σ-1))*Â (-((σ-1)/2)*u)):=Ç (j_ (σ-1) u aC hu) hC
   _≤C*((1+2/(σ-1))*1):=by gcongr;exact ϥ.2 (by nlinarith)
   _=C*(1+2/(σ-1)):=by ring
  ·simp only[φ,ĭ hu,aZ];positivity
 have m3:Ă (fun u:ℝ=>‖φ u‖^2):=by rcases m2 with⟨M,hM⟩;refine(iz.norm.const_mul M).mono' (n8.norm.pow_const 2).aestronglyMeasurable (É fun u=>?_);rw[Î (Ĉ _),sq];exact Ñ (hM u) (Û _)
 have lm:∀ᵐu:ℝ,vk φ u:=by
  have qa:(Jg (fun n:ℕ=>À (n:ℝ))∪{0}).Countable:=(Set.countable_range _).union (Set.countable_singleton 0);have zc:ô (Jg (fun n:ℕ=>À (n:ℝ))∪{0})=0:=qa.measure_zero ô;rw[ae_iff];refine measure_mono_null (fun u hu=>?_) zc;by_contra bh;simp only[el,Set.mem_range,Set.mem_singleton_iff,qp,not_exists]at bh;apply hu;by_cases A6:u<0
  ·have zM:φ=ᶠ[ms u]fun _=>0:=by filter_upwards[Iio_mem_nhds A6]with v hv;simp[φ,i7.2 (ew.1 hv)]
   exact AW.congr zM.symm
  ·have ϯ:0<u:=ed (H0.1 A6) (Ne.symm bh.2);set k:=⌊Â u⌋₊with Gz;have CS:(k:ℝ)<Â u:=by refine ed (í (Ô u).le) ?_;intro ũ;apply bh.1 k;rw[ũ,ì]
   have zu:Â u<(k:ℝ)+1:=ĸ _;have zM:φ=ᶠ[ms u]fun v=>(∑n∈Á 1 k,a n)*È (-(σ:ℂ)*v):=by
    have Cl:Set.Ioo (À (k:ℝ)) (À ((k:ℝ)+1))∩f9 0∈ms u:=by
     refine Filter.inter_mem (Ioo_mem_nhds ?_ ?_) (Ioi_mem_nhds ϯ)
     ·by_cases qV:k=0;·rw[qV];simp[ϯ]
      ·exact(ph (by positivity)).2 CS
     ·exact(pg (by positivity)).2 zu
    filter_upwards[Cl]with v⟨⟨Jt,Js⟩,Ju⟩;have C_:⌊Â v⌋₊=k:=by
     rw[xr (Ô v).le];constructor
     ·by_cases qV:k=0;·rw[qV];simp[(Ô v).le]
      ·exact((ph (by positivity)).1 Jt).le
     ·exact(pg (by positivity)).1 Js
    simp only[φ,ğ (aE.1 Ju).le,C_]
   exact(AW.mul (by fun_prop)).congr zM.symm
 have w':∀w:ℝ,𝓕 φ w=(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(σ+Å*(2*Ó*w))))/(σ+Å*(2*Ó*w)):=by
  intro w;rw[Ę];set s:ℂ:=σ+Å*(2*Ó*w)with ni;have lu:0<s.re:=by simp[ni,m4]
  have jr:s≠0:=fun h=>by have:=dp dM h;simp[ni]at this;linarith
  let term:ℕ→ℝ→ℂ:=fun n u=>if 1≤n∧À (n:ℝ)≤u then a n*È (-s*u)else 0;have g_:∀u:ℝ,È (↑(-2*Ó*u*w)*I)•φ u=∑' n:ℕ,term n u:=by
   intro u;by_cases hu:0≤u
   ·simp only[φ,ğ hu,œ];have uq:∑' n:ℕ,term n u=∑n∈Á 1 ⌊Â u⌋₊,a n*È (-s*u):=by
     rw[tsum_eq_sum (s:=Á 1 ⌊Â u⌋₊)]
     ·refine Ì rfl fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;have bV:À (n:ℝ)≤u:=by have h1:(n:ℝ)≤Â u:=(Ņ.2 (Ä.mp hn).2).trans (í (Ô u).le);have:=Ï (by positivity) h1;rwa[ì]at this
      simp[term,aI,bV]
     ·intro n hn;simp only[Ä,not_and_or,i7]at hn;rcases hn with b6|rT;·simp[term,show¬1≤n by omega]
      ·have C0:Â u<(n:ℝ):=by
        have h1:(⌊Â u⌋₊:ℝ)+1≤(n:ℝ):=by exact_mod_cast rT
        linarith[ĸ (Â u)]
       have wn:u<À (n:ℝ):=by have:=xq (Ô u) C0;rwa[ì]at this
       simp[term,i7.2 wn]
    rw[uq,bl,Þ];refine Ì rfl fun n _=>?_;have fv:È (↑(-2*Ó*u*w)*I)*È (-(σ:ℂ)*u)=È (-s*u):=by rw[←Ĳ];congr 1;simp only[ni];push_cast;ring
    calc È (↑(-2*Ó*u*w)*I)*(a n*È (-(σ:ℂ)*u))=a n*(È (↑(-2*Ó*u*w)*I)*È (-(σ:ℂ)*u)):=by ring
    _=a n*È (-s*u):=by rw[fv]
   ·simp only[φ,ĭ hu,smul_zero];have eH:(fun n:ℕ=>term n u)=fun _=>0:=funext fun n=>by
     by_cases aI:1≤n;·have aD:0≤À (n:ℝ):=Ö (by exact_mod_cast aI);simp[term,show¬À (n:ℝ)≤u by linarith]
     ·simp[term,aI]
    rw[eH,tsum_zero]
  simp_rw[g_];have rs:∀n:ℕ,∫u:ℝ,term n u=a n*((n:ℝ):ℂ)^(-s)/s:=by
   intro n;by_cases aI:1≤n
   ·have þ:(0:ℝ)<(n:ℝ):=by positivity
    have ũ:term n=ģ (Ici (À (n:ℝ))) (fun u=>a n*È (-s*u)):=by funext u;simp only[term,ģ,i9,aI,xg]
    rw[ũ,a8 av,fE,é,fy (a:=-s) (by simp[lu]) (À (n:ℝ))];have uB:((n:ℝ):ℂ)^(-s)=È (-s*À (n:ℝ)):=by rw[æ (by exact_mod_cast þ.ne'),←ā þ.le,Ş]
    rw[uB];field_simp[jr]
   ·have b6:n=0:=by omega
    subst b6;simp[term,mc]
  have rA:ï (fun n:ℕ=>‖a n‖*(n:ℝ)^(-σ)/σ):=by
   have vL:ï (fun n:ℕ=>(n:ℝ)^(-(1+(σ-1)/2))):=aL.2 (show 1<1+(σ-1)/2 by linarith)|>fun h=>by simpa[Ł (ß _)]using h
   refine(vL.mul_left (C*(1+2/(σ-1))/σ)).of_nonneg_of_le (fun _=>by positivity) fun n=>?_;by_cases aI:1≤n
   ·have þ:(0:ℝ)<(n:ℝ):=by positivity
    have aD:0≤À (n:ℝ):=Ö (by exact_mod_cast aI);have h1:=j_ (σ-1) (À (n:ℝ)) aC aD;have yM:(n:ℝ)^(-(σ-1))=Â (-(σ-1)*À (n:ℝ)):=by rw[ė þ];congr 1;ring
    have yL:(n:ℝ)^(-((σ-1)/2))=Â (-((σ-1)/2)*À (n:ℝ)):=by rw[ė þ];congr 1;ring
    have t0:(n:ℝ)^(-σ)=(n:ℝ)^(-1:ℝ)*(n:ℝ)^(-(σ-1)):=by rw[←Į þ];congr 1;ring
    have Cs:(n:ℝ)^(-(1+(σ-1)/2))=(n:ℝ)^(-1:ℝ)*(n:ℝ)^(-((σ-1)/2)):=by rw[←Į þ];congr 1;ring
    rw[t0,Cs,yM,yL];have h2:=Ñ (x3 n aI) (by positivity:0≤(n:ℝ)^(-1:ℝ)*Â (-(σ-1)*À (n:ℝ)));have h3:C*(1+À (n:ℝ))*((n:ℝ)^(-1:ℝ)*Â (-(σ-1)*À (n:ℝ)))≤C*(1+2/(σ-1))*((n:ℝ)^(-1:ℝ)*Â (-((σ-1)/2)*À (n:ℝ))):=by have:=Ç h1 (by positivity:0≤C*(n:ℝ)^(-1:ℝ));linarith
    exact õ (h2.trans h3) m4.le|>fun h=>by linarith[show C*(1+2/(σ-1))/σ*((n:ℝ)^(-1:ℝ)*Â (-((σ-1)/2)*À (n:ℝ)))=C*(1+2/(σ-1))*((n:ℝ)^(-1:ℝ)*Â (-((σ-1)/2)*À (n:ℝ)))/σ by ring]
   ·have b6:n=0:=by omega
    subst b6;simp[mc];positivity
  rw[Jj];·simp_rw[rs,tsum_div_const]
  ·intro n;by_cases aI:1≤n
   ·have ũ:term n=ģ (Ici (À (n:ℝ))) (fun u=>a n*È (-s*u)):=by funext u;simp only[term,ģ,i9,aI,xg]
    rw[ũ];exact((by fun_prop:Ų fun u:ℝ=>a n*È (-s*u)).aestronglyMeasurable).indicator av
   ·have b6:n=0:=by omega
    subst b6;simp[term];exact gy
  ·have bV:∀n:ℕ,∫⁻u:ℝ,‖term n u‖ₑ≤ŏ (‖a n‖*(n:ℝ)^(-σ)/σ):=by
    intro n;by_cases aI:1≤n
    ·have þ:(0:ℝ)<(n:ℝ):=by positivity
     have ũ:∀u:ℝ,‖term n u‖=ģ (Ici (À (n:ℝ))) (fun u=>‖a n‖*Â (-σ*u)) u:=fun u=>by
      by_cases wt:À (n:ℝ)≤u;·simp only[term,aI,wt,and_self,if_true,Ĭ (i9.2 wt),ä,f6];congr 2;simp[ni]
      ·simp[term,aI,wt,ĝ (show u∉Ici (À (n:ℝ))from wt)]
     simp_rw[←xi,ũ];have p4:Ă (ģ (Ici (À (n:ℝ))) (fun u=>‖a n‖*Â (-σ*u))):=by rw[sE av];exact((ak (a:=-σ) (by linarith) (À (n:ℝ))).congr_set_ae Jl.symm).const_mul _
     rw[←ŵ p4 (É fun u=>by by_cases h:u∈Ici (À (n:ℝ))<;>simp[ģ,h];positivity),a8 av,fE,é,cO (a:=-σ) (by linarith) (À (n:ℝ))];have BY:Â (-σ*À (n:ℝ))=(n:ℝ)^(-σ):=by rw[ė þ];congr 1;ring
     rw[BY];refine fG (iJ ?_);field_simp[m4.ne']
    ·have b6:n=0:=by omega
     subst b6;simp[term,mc]
   refine H1 ((pc bV).trans_lt ?_);rw[←kU (fun _=>by positivity) rA];exact gV
 have yq:=b3 φ iz m3;have nv:=g3 φ iz m3 m2 lm;have IK:∫u:ℝ,‖φ u‖^2=∫w:ℝ,‖𝓕 φ w‖^2:=le_antisymm nv yq.2;have it:∫u:ℝ,‖φ u‖^2=∫u in Ioi (0:ℝ),‖∑n∈Á 1 ⌊Â u⌋₊,a n‖^2*Â (-2*σ*u):=by
  have Ε:∫u:ℝ,‖φ u‖^2=(∫u in Ioi (0:ℝ),‖φ u‖^2)+(∫u in(Ioi (0:ℝ))ᶜ,‖φ u‖^2):=(dL ħ m3).symm;have eH:∫u in(Ioi (0:ℝ))ᶜ,‖φ u‖^2=0:=by rw[Eh,integral_Iic_eq_integral_Iio];refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_;simp[φ,i7.2 (ew.1 hu)]
  rw[Ε,eH,ϫ];refine ð ħ fun u hu=>?_;simp only[φ,ğ (aE.1 hu).le,ä,aP,f6];have pG:(-(σ:ℂ)*u).re=-σ*u:=by simp
  rw[pG,←cy];congr 2;ring
 set Br:ℝ→ℝ:=fun y=>‖(∑' n:ℕ,a n*((n:ℝ):ℂ)^(-(σ+Å*y)))/(σ+Å*y)‖^2;have rb:(fun w:ℝ=>‖𝓕 φ w‖^2)=fun w=>Br (2*Ó*w):=by funext w;simp only[Br,w' w];push_cast;rfl
 have Ax:Ă Br:=by
  have h1:Ă (fun w:ℝ=>Br (2*Ó*w)):=rb▸yq.1;have rf:(2*Ó:ℝ)≠0:=by positivity
  have h2:=h1.comp_mul_left' (cN rf);exact h2.congr (É fun y=>by simp only[bd];congr 1;field_simp[rf])
 have I0:∫w:ℝ,‖𝓕 φ w‖^2=(1/(2*Ó))*∫y:ℝ,Br y:=by rw[rb,bj Br (2*Ó),Ψ (KZ.2 (by positivity:(0:ℝ)<2*Ó)),œ,ϴ]
 exact⟨Ax,by linarith⟩
lemma ť(N:ℕ)(hN:1≤N):∑p∈(Á 1 N).filter Ê,À (p:ℝ)/(p:ℝ)≤À (N:ℝ)+4:=by
 have bx:(0:ℝ)<(N:ℝ):=by positivity
 have h1:∑p∈(Á 1 N).filter Ê,À (p:ℝ)*((N/p:ℕ):ℝ)≤(N:ℝ)*À (N:ℝ):=by
  have jy:∑n∈Á 1 N,À (n:ℝ)=∑d∈Á 1 N,Λ d*((N/d:ℕ):ℝ):=by
   have ha:∑n∈Á 1 N,À (n:ℝ)=∑n∈Á 1 N,∑d∈Á 1 N,if d∣n then Λ d else 0:=by refine Ì rfl fun n hn=>?_;have þ:0<n:=(Ä.mp hn).1;have eI:n≤N:=(Ä.mp hn).2;rw[←fI,←Ě];refine Ì ?_ fun _ _=>rfl;ext d;simp only[ú,Ã,Ä];exact⟨fun⟨mN,_⟩=>⟨⟨aV mN þ,(Ī þ mN).trans eI⟩,mN⟩,fun⟨_,mN⟩=>⟨mN,þ.ne'⟩⟩
   rw[ha,Ι];refine Ì rfl fun d hd=>?_;have cH:0<d:=(Ä.mp hd).1;rw[←Ě,ĥ,ś,Ş];congr 1;exact_mod_cast(by
    have qg:((Á 1 N).filter (fun n=>d∣n)).card=(Á 1 (N/d)).card:=by
     refine Finset.card_bij (fun n _=>n/d) ?_ ?_ ?_;·intro n hn;simp only[Ã,Ä]at hn⊢;exact⟨cv (Ī hn.1.1 hn.2) cH,ex hn.1.2⟩
     ·intro m1 hE m0 hD ũ;simp only[Ã]at hE hD;rw[←ÿ hE.2,←ÿ hD.2,ũ]
     ·intro m hm;simp only[Ä]at hm;refine⟨d*m,?_,Ϛ m cH⟩;simp only[Ã,Ä];exact⟨⟨ab cH hm.1,(sT d hm.2).trans (A2 N d)⟩,bB d m⟩
    simpa using qg:((Á 1 N).filter (fun n=>d∣n)).card=N/d)
  calc∑p∈(Á 1 N).filter Ê,À (p:ℝ)*((N/p:ℕ):ℝ)=∑p∈(Á 1 N).filter Ê,Λ p*((N/p:ℕ):ℝ):=by refine Ì rfl fun p hp=>by rw[ņ (Ã.mp hp).2]
  _≤∑d∈Á 1 N,Λ d*((N/d:ℕ):ℝ):=Ë (ϕ _ _) (fun _ _ _=>š û (ß _))
  _=∑n∈Á 1 N,À (n:ℝ):=jy.symm
  _≤∑_n∈Á 1 N,À (N:ℝ):=Ð fun n hn=>Ï (by have:=(Ä.mp hn).1;positivity) (by exact_mod_cast(Ä.mp hn).2)
  _=(N:ℝ)*À (N:ℝ):=by simp
 have h2:(N:ℝ)*∑p∈(Á 1 N).filter Ê,À (p:ℝ)/(p:ℝ)≤(∑p∈(Á 1 N).filter Ê,À (p:ℝ)*((N/p:ℕ):ℝ))+(∑p∈(Á 1 N).filter Ê,À (p:ℝ)):=by
  rw[Þ,←Ā];refine Ð fun p hp=>?_;have ö:=(Ã.mp hp).2;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
  have aD:0≤À (p:ℝ):=Ö (by exact_mod_cast ö.one_le);have lI:(N:ℝ)/(p:ℝ)≤((N/p:ℕ):ℝ)+1:=by
   rw[Ė ý];have:=vg (a:=N) ö.pos;have ζ:(N:ℝ)<((N/p*p+p:ℕ):ℝ):=by exact_mod_cast this
   push_cast at ζ;linarith
  have ů:=Ç lI aD;linarith[show(N:ℝ)*(À (p:ℝ)/(p:ℝ))=À (p:ℝ)*((N:ℝ)/(p:ℝ))by ring]
 have FC:=Ξ N;have xX:(N:ℝ)*∑p∈(Á 1 N).filter Ê,À (p:ℝ)/(p:ℝ)≤(N:ℝ)*(À (N:ℝ)+4):=by linarith
 exact jS xX bx
lemma a4(N:ℕ)(hN:3≤N):∑p∈(Á 1 N).filter Ê,(1:ℝ)/(p:ℝ)≤À (À (N:ℝ))+20:=by
 let a:ℕ→ℝ:=fun n=>if Ê n then À (n:ℝ)/(n:ℝ)else 0;let S:ℕ→ℝ:=fun k=>∑n∈Á 1 k,a n;have q7:∀k:ℕ,S k=∑p∈(Á 1 k).filter Ê,À (p:ℝ)/(p:ℝ):=fun k=>by simp only[S,a,Ě]
 have jJ:∀k:ℕ,1≤k→S k≤À (k:ℝ)+4:=fun k hk=>by rw[q7];exact ť k hk
 have hS1:S 1=0:=by
  rw[q7];have:(Á 1 1).filter Ê=∅:=by ext p;simp only[Ã,Ä,ϡ,kN,not_and];intro h1 hp;have:=hp.two_le;omega
  rw[this,ž]
 have c9:∑p∈(Á 1 N).filter Ê,(1:ℝ)/(p:ℝ)=∑n∈Á 2 N,a n/À (n:ℝ):=by
  have ő:(Á 1 N).filter Ê=(Á 2 N).filter Ê:=by
   ext p;simp only[Ã,Ä];constructor;·intro⟨h1,hp⟩;exact⟨⟨hp.two_le,h1.2⟩,hp⟩
   ·intro⟨h1,hp⟩;exact⟨⟨by omega,h1.2⟩,hp⟩
  rw[ő,Ě];refine Ì rfl fun n hn=>?_;simp only[a];split_ifs with hp;·have wm:À (n:ℝ)≠0:=(Ĵ (by exact_mod_cast hp.one_lt)).ne';field_simp[wm]
  ·simp
 have iO:∀M:ℕ,2≤M→∑n∈Á 2 M,a n/À (n:ℝ)=S M/À (M:ℝ)+∑n∈Á 2 (M-1),S n*(1/À (n:ℝ)-1/À ((n:ℝ)+1)):=by
  intro M hM;induction M with
  |zero=>omega
  |succ m ih=>
   by_cases hm:m=1
   ·subst hm;have Hr:Á 1 2={1,2}:=by decide
    have Hq:Á 2 2={2}:=by decide
    simp only[S,Đ,Hr,Hq,vi (by norm_num:(1:ℕ)≠2),d2,qu (by norm_num:¬(2≤1)),ž,ϫ];simp[a,k8]
   ·have ze:2≤ m:=by omega
    have E2:Á 2 (m+1)=insert (m+1) (Á 2 m):=by ext k;simp only[Ä,â];omega
    have DZ:Á 2 m=insert m (Á 2 (m-1)):=by ext k;simp only[Ä,â];omega
    rw[E2,å (by simp only[Ä];omega),ih ze];have G7:S (m+1)=S m+a (m+1):=by
     simp only[S];have hI:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext k;simp only[Ä,â];omega
     rw[hI,å (by simp only[Ä];omega)];ring
    have ő:m+1-1=m:=by omega
    rw[ő,DZ,å (by simp only[Ä];omega),G7];push_cast;ring
 rw[c9,iO N (by omega)];have lD:(1/2:ℝ)≤À 2:=by have:=Ò (by norm_num:(0:ℝ)<1/2);rw[ù (by norm_num) (by norm_num),dz]at this;linarith
 have oI:(1:ℝ)≤À (N:ℝ):=by
  have h1:À 3≤À (N:ℝ):=Ï (by norm_num) (by exact_mod_cast hN);have h2:(1:ℝ)≤À 3:=by have:Â 1≤3:=aM.le.trans (by norm_num);have:=Ï (Ô 1) this;rwa[ì]at this
  linarith
 have lq:S N/À (N:ℝ)≤5:=by rw[Ė (by linarith)];linarith[jJ N (by omega)]
 have lo:∑n∈Á 2 (N-1),S n*(1/À (n:ℝ)-1/À ((n:ℝ)+1))≤À (À (N:ℝ))+15:=by
  have fh:∀n∈Á 2 (N-1),S n*(1/À (n:ℝ)-1/À ((n:ℝ)+1))≤À (À ((n:ℝ)+1))-À (À (n:ℝ))+4*(1/À (n:ℝ)-1/À ((n:ℝ)+1)):=by
   intro n hn;have lz:2≤n:=(Ä.mp hn).1;have iq:0<À (n:ℝ):=Ĵ (by exact_mod_cast(by omega:1<n));have iV:0<À ((n:ℝ)+1):=Ĵ (by exact_mod_cast(by omega:1<n+1));have bv:À (n:ℝ)≤À ((n:ℝ)+1):=Ï (by positivity) (by linarith);have uy:0≤1/À (n:ℝ)-1/À ((n:ℝ)+1):=by linarith[ã iq bv]
   have h1:=Ñ (jJ n (by omega)) uy;have h2:À (n:ℝ)*(1/À (n:ℝ)-1/À ((n:ℝ)+1))≤À (À ((n:ℝ)+1))-À (À (n:ℝ)):=by
    have JX:=Ò (Ϫ iq iV);rw[ù iq.ne' iV.ne']at JX;have bf:À (n:ℝ)*(1/À (n:ℝ)-1/À ((n:ℝ)+1))=1-À (n:ℝ)/À ((n:ℝ)+1):=by field_simp[iq.ne',iV.ne']
    linarith
   linarith
  calc∑n∈Á 2 (N-1),S n*(1/À (n:ℝ)-1/À ((n:ℝ)+1))≤∑n∈Á 2 (N-1),((À (À ((n:ℝ)+1))-À (À (n:ℝ)))+4*(1/À (n:ℝ)-1/À ((n:ℝ)+1))):=Ð fh
  _=(∑n∈Á 2 (N-1),(À (À ((n:ℝ)+1))-À (À (n:ℝ))))+4*∑n∈Á 2 (N-1),(1/À (n:ℝ)-1/À ((n:ℝ)+1)):=by rw[Ā,←Þ]
  _=(À (À (N:ℝ))-À (À 2))+4*(1/À 2-1/À (N:ℝ)):=by
   have td:∀M:ℕ,2≤M→∑n∈Á 2 (M-1),(À (À ((n:ℝ)+1))-À (À (n:ℝ)))=À (À (M:ℝ))-À (À 2):=by
    intro M hM;induction M with
    |zero=>omega
    |succ m ih=>
     by_cases hm:m=1;·subst hm;simp
     ·have ő:m+1-1=m:=by omega
      have hI:Á 2 m=insert m (Á 2 (m-1)):=by ext k;simp only[Ä,â];omega
      rw[ő,hI,å (by simp only[Ä];omega),ih (by omega)];push_cast;ring
   have tc:∀M:ℕ,2≤M→∑n∈Á 2 (M-1),(1/À (n:ℝ)-1/À ((n:ℝ)+1))=1/À 2-1/À (M:ℝ):=by
    intro M hM;induction M with
    |zero=>omega
    |succ m ih=>
     by_cases hm:m=1;·subst hm;simp
     ·have ő:m+1-1=m:=by omega
      have hI:Á 2 m=insert m (Á 2 (m-1)):=by ext k;simp only[Ä,â];omega
      rw[ő,hI,å (by simp only[Ä];omega),ih (by omega)];push_cast;ring
   rw[td N (by omega),tc N (by omega)]
  _≤À (À (N:ℝ))+15:=by
   have CI:-1≤À (À 2):=by
    have h1:À (1/2)≤À (À 2):=Ï (by norm_num) lD;have h2:À (1/2)=-À 2:=by rw[ù (by norm_num) (by norm_num),dz];ring
    have h3:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
    linarith
   have HO:1/À 2≤2:=by rw[Ė (by linarith)];linarith
   have HN:0≤1/À (N:ℝ):=by positivity
   linarith
 linarith
def Í(P:Ŭ ℕ)(n:ℕ):Prop:=1≤n∧∀p∈n.primeFactors,p∈P
lemma Ġ(n:ℕ):Í ∅ n↔n=1:=by
 constructor;·rintro⟨aI,xB⟩;by_contra d7;have Gi:=bD d7;have:=xB n.minFac (è.2 ⟨Gi,Ϗ n,by omega⟩);simp at this
 ·rintro rfl;exact⟨aA,fun p hp=>by simp at hp⟩
lemma Ν(P:Ŭ ℕ)(hP:∀p∈P,Ê p)(a:ℕ→ℂ)(jf:a 1=1)(cr:∀m n:ℕ,Ľ m n→a (m*n)=a m*a n)(cJ:∀p∈P,ï (fun k:ℕ=>‖a (p^k)‖)):ï (fun n:ℕ=>if Í P n then‖a n‖else 0)∧∏p∈P,(∑' k:ℕ,a (p^k))=∑' n:ℕ,if Í P n then a n else 0:=by
 induction P using ao with
 |empty=>
  have h1:(fun n:ℕ=>if Í ∅ n then‖a n‖else 0)=fun n=>if n=1 then‖a 1‖else 0:=by funext n;by_cases hn:n=1<;>simp[Ġ,hn]
  have h2:(fun n:ℕ=>if Í ∅ n then a n else 0)=fun n=>if n=1 then a 1 else 0:=by funext n;by_cases hn:n=1<;>simp[Ġ,hn]
  refine⟨?_,?_⟩;·rw[h1];exact gq (s:={1}) (fun n hn=>by simp[ϓ.not.1 hn])
  ·rw[j1,h2,LB,jf]
 |insert p P bg ih=>
  have ö:Ê p:=hP p (ę p P);have ϱ:∀q∈P,Ê q:=fun q hq=>hP q (ø hq);rcases ih ϱ (fun q hq=>cJ q (ø hq))with⟨ls,ut⟩;have ti:ï (fun k:ℕ=>‖a (p^k)‖):=cJ p (ę p P);have fQ:ï (fun km:ℕ×ℕ=>if Í P km.2 then‖a (p^km.1)‖*‖a km.2‖else 0):=by have:=ti.mul_of_nonneg ls (fun _=>Û _) (fun _=>by split_ifs<;>positivity);refine this.congr fun km=>by split_ifs<;>ring
  have eM:∀n:ℕ,Í (insert p P) n→Í P (n/p^(n.factorization p))∧Ľ (p^(n.factorization p)) (n/p^(n.factorization p))∧p^(n.factorization p)*(n/p^(n.factorization p))=n:=by
   intro n hn;have hU:n≠0:=Ù.1 hn.1;have c0:p^(n.factorization p)∣n:=ł n p;set m:=n/p^(n.factorization p)with zd;have ů:p^(n.factorization p)*m=n:=ÿ c0;have gD:1≤ m:=cv (Ī hn.1 c0) (Ŋ ö.pos _);have dU:¬p∣m:=i_ ö hU;have d9:Ľ (p^(n.factorization p)) m:=(ö.coprime_iff_not_dvd.2 dU).pow_left _;have γ:Í P m:=by
    refine⟨gD,fun q hq=>?_⟩;have Ϻ:=Ú hq;have tN:q∣n:=(ò hq).trans (by rw[←ů];exact K4 _ _);have lv:=hn.2 q (è.2 ⟨Ϻ,tN,hU⟩);rcases â.1 lv with rfl|FP;·exact absurd (ò hq) dU
    ·exact FP
   exact⟨γ,d9,ů⟩
  let e:ℕ→ℕ×ℕ:=fun n=>(n.factorization p,n/p^(n.factorization p));have lH:eB e:=by intro m1 m0 ũ;simp only[e,mx]at ũ;have h1:=ÿ (ł m1 p);have h2:=ÿ (ł m0 p);rw[←h1,←h2,ũ.2,ũ.1]
  have tj:ï (fun n:ℕ=>if Í (insert p P) n then‖a n‖else 0):=by
   refine(fQ.comp_injective lH).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) fun n=>?_;by_cases hn:Í (insert p P) n
   ·rcases eM n hn with⟨γ,d9,ů⟩;simp only[bd,e,ğ hn,ğ γ];conv_lhs=>rw[←ů]
    rw[cr _ _ d9,ä]
   ·simp only[bd,e,ĭ hn];split_ifs<;>positivity
  refine⟨tj,?_⟩;rw[Ŵ bg,ut];have vO:ï (fun k:ℕ=>a (p^k)):=ti.of_norm;have vT:ï (fun m:ℕ=>if Í P m then a m else 0):=by refine ls.of_norm_bounded (fun m=>by split_ifs<;>simp)
  have py:ï (fun km:ℕ×ℕ=>a (p^km.1)*(if Í P km.2 then a km.2 else 0)):=by refine fQ.of_norm_bounded fun km=>?_;split_ifs<;>simp
  rw[c6 vO vT py];symm;refine Ϣ (fun km=>p^km.1.1*km.1.2) ?_ ?_ ?_
  ·rintro⟨⟨fb,m₁⟩,ay⟩⟨⟨gO,m₂⟩,h₂⟩ũ;simp only[ċ,dP,gX,c1,qp]at ay h₂;have b8:Í P m₁:=by by_contra h;exact ay.2 (fun h'=>absurd h' h)
   have b7:Í P m₂:=by by_contra h;exact h₂.2 (fun h'=>absurd h' h)
   have hO:¬p∣m₁:=fun h=>bg (b8.2 p (è.2 ⟨ö,h,Ù.1 b8.1⟩));have hH:¬p∣m₂:=fun h=>bg (b7.2 p (è.2 ⟨ö,h,Ù.1 b7.1⟩));dsimp only at ũ;have gE:fb=gO:=by
    have ki:(p^fb*m₁).factorization p=fb:=by rw[Ũ (Ŋ ö.pos _).ne' (Ù.1 b8.1),ϝ,ö.factorization_pow,ŋ,Ď hO,ϫ]
    have Bg:(p^gO*m₂).factorization p=gO:=by rw[Ũ (Ŋ ö.pos _).ne' (Ù.1 b7.1),ϝ,ö.factorization_pow,ŋ,Ď hH,ϫ]
    rw[←ki,←Bg,ũ]
   have oA:m₁=m₂:=ο (Ŋ ö.pos fb) (gE▸ũ);exact Subtype.ext (Prod.ext gE oA)
  ·intro n hn;simp only[ċ,dP,c1]at hn;have oy:Í (insert p P) n:=by by_contra h;exact hn (fun h'=>absurd h' h)
   rcases eM n oy with⟨γ,d9,ů⟩;refine⟨⟨(n.factorization p,n/p^(n.factorization p)),?_⟩,ů⟩;simp only[ċ,dP,ğ γ];intro eH;apply hn;intro _;rw[←ů,cr _ _ d9,eH]
  ·rintro⟨⟨k,m⟩,Bd⟩;simp only[ċ,dP,gX,c1,qp]at Bd;have γ:Í P m:=by by_contra h;exact Bd.2 (fun h'=>absurd h' h)
   have dU:¬p∣m:=fun h=>bg (γ.2 p (è.2 ⟨ö,h,Ù.1 γ.1⟩));have d9:Ľ (p^k) m:=(ö.coprime_iff_not_dvd.2 dU).pow_left k;have ly:Í (insert p P) (p^k*m):=by
    refine⟨ab (Ŋ ö.pos k) γ.1,fun q hq=>?_⟩;have Ϻ:=Ú hq;rcases Ϻ.dvd_mul.1 (ò hq)with h1|h2;·exact ę p P|>fun h=>by rwa[(Ģ Ϻ ö).1 (Ϻ.dvd_of_dvd_pow h1)]
    ·exact ø (γ.2 q (è.2 ⟨Ϻ,h2,Ù.1 γ.1⟩))
   simp only[ğ γ,ğ ly,cr _ _ d9]
lemma aY(P:Ŭ ℕ)(hP:∀p∈P,Ê p)(a:ℕ→ℂ)(jf:a 1=1)(cr:∀m n:ℕ,Ľ m n→a (m*n)=a m*a n)(cJ:∀p∈P,ï (fun k:ℕ=>‖a (p^k)‖))(lf:∀p∈P,ï (fun k:ℕ=>(k:ℝ)*À (p:ℝ)*‖a (p^k)‖))(q3:∀p∈P,∑' k:ℕ,a (p^k)≠0):ï (fun n:ℕ=>if Í P n then‖a n‖*À (n:ℝ)else 0)∧(∑' n:ℕ,if Í P n then a n*(À (n:ℝ):ℂ)else 0)=(∏p∈P,∑' k:ℕ,a (p^k))*∑p∈P,(∑' k:ℕ,a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))/(∑' k:ℕ,a (p^k)):=by
 induction P using ao with
 |empty=>
  have h1:(fun n:ℕ=>if Í ∅ n then‖a n‖*À (n:ℝ)else 0)=fun _=>0:=by
   funext n;by_cases hn:Í ∅ n;·rw[Ġ]at hn;subst hn;simp[Ġ]
   ·simp[hn]
  have h2:(fun n:ℕ=>if Í ∅ n then a n*(À (n:ℝ):ℂ)else 0)=fun _=>0:=by
   funext n;by_cases hn:Í ∅ n;·rw[Ġ]at hn;subst hn;simp[Ġ]
   ·simp[hn]
  rw[h1,h2];simp
 |insert p P bg ih=>
  have ö:Ê p:=hP p (ę p P);have ϱ:∀q∈P,Ê q:=fun q hq=>hP q (ø hq);have no:=cJ p (ę p P);have qO:=lf p (ę p P);have Cb:=q3 p (ę p P);rcases ih ϱ (fun q hq=>cJ q (ø hq)) (fun q hq=>lf q (ø hq)) (fun q hq=>q3 q (ø hq))with⟨q0,zY⟩;rcases Ν P ϱ a jf cr (fun q hq=>cJ q (ø hq))with⟨ls,ut⟩;have lw:ï (fun km:ℕ×ℕ=>if Í P km.2 then((km.1:ℝ)*À (p:ℝ)*‖a (p^km.1)‖)*‖a km.2‖else 0):=by have:=qO.mul_of_nonneg ls (fun k=>by have:0≤À (p:ℝ):=Ö (by exact_mod_cast ö.one_le);positivity) (fun _=>by split_ifs<;>positivity);refine this.congr fun km=>by split_ifs<;>ring
  have nk:ï (fun km:ℕ×ℕ=>if Í P km.2 then‖a (p^km.1)‖*(‖a km.2‖*À (km.2:ℝ))else 0):=by
   have:=no.mul_of_nonneg q0 (fun _=>Û _) (fun m=>by
    split_ifs with hm;·have:0≤À (m:ℝ):=Ö (by exact_mod_cast hm.1);positivity
    ·exact aA);refine this.congr fun km=>by split_ifs<;>ring
  let e:ℕ→ℕ×ℕ:=fun n=>(n.factorization p,n/p^(n.factorization p));have lH:eB e:=by intro m1 m0 ũ;simp only[e,mx]at ũ;rw[←ÿ (ł m1 p),←ÿ (ł m0 p),ũ.2,ũ.1]
  have eM:∀n:ℕ,Í (insert p P) n→Í P (n/p^(n.factorization p))∧Ľ (p^(n.factorization p)) (n/p^(n.factorization p))∧p^(n.factorization p)*(n/p^(n.factorization p))=n:=by
   intro n hn;have hU:n≠0:=Ù.1 hn.1;have c0:p^(n.factorization p)∣n:=ł n p;set m:=n/p^(n.factorization p);have ů:p^(n.factorization p)*m=n:=ÿ c0;have gD:1≤ m:=cv (Ī hn.1 c0) (Ŋ ö.pos _);have dU:¬p∣m:=i_ ö hU;have d9:Ľ (p^(n.factorization p)) m:=(ö.coprime_iff_not_dvd.2 dU).pow_left _;have γ:Í P m:=by
    refine⟨gD,fun q hq=>?_⟩;have Ϻ:=Ú hq;have lv:=hn.2 q (è.2 ⟨Ϻ,(ò hq).trans (by rw[←ů];exact K4 _ _),hU⟩);rcases â.1 lv with rfl|FP;·exact absurd (ò hq) dU
    ·exact FP
   exact⟨γ,d9,ů⟩
  have r0:ï (fun n:ℕ=>if Í (insert p P) n then‖a n‖*À (n:ℝ)else 0):=by
   refine((lw.add nk).comp_injective lH).of_nonneg_of_le (fun n=>by
    split_ifs with hn;·have:0≤À (n:ℝ):=Ö (by exact_mod_cast hn.1);positivity
    ·exact aA) fun n=>?_;by_cases hn:Í (insert p P) n
   ·rcases eM n hn with⟨γ,d9,ů⟩;simp only[bd,lj,e,ğ hn,ğ γ];have hW:À (n:ℝ)=(n.factorization p:ℝ)*À (p:ℝ)+À ((n/p^(n.factorization p):ℕ):ℝ):=by
     conv_lhs=>rw[←ů]
     rw[ź,Χ (by exact_mod_cast(Ŋ ö.pos _).ne') (by exact_mod_cast Ù.1 γ.1),Ĺ,ı]
    have kb:‖a n‖=‖a (p^(n.factorization p))‖*‖a (n/p^(n.factorization p))‖:=by
     conv_lhs=>rw[←ů]
     rw[cr _ _ d9,ä]
    rw[hW,kb];linarith
   ·simp only[bd,lj,e,ĭ hn];split_ifs with hm;·have h1:0≤À (p:ℝ):=Ö (by exact_mod_cast ö.one_le);have h2:0≤À ((n/p^(n.factorization p):ℕ):ℝ):=Ö (by exact_mod_cast hm.1);positivity
    ·norm_num
  refine⟨r0,?_⟩;have oa:(∑' n:ℕ,if Í (insert p P) n then a n*(À (n:ℝ):ℂ)else 0)=(∑' k:ℕ,a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))*(∑' m:ℕ,if Í P m then a m else 0)+(∑' k:ℕ,a (p^k))*(∑' m:ℕ,if Í P m then a m*(À (m:ℝ):ℂ)else 0):=by
   have sK:ï (fun k:ℕ=>a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ)):=by refine qO.of_norm_bounded fun k=>?_;rw[ä,Ø,Î (by have:0≤À (p:ℝ):=Ö (by exact_mod_cast ö.one_le);positivity)];linarith
   have BX:ï (fun m:ℕ=>if Í P m then a m else 0):=ls.of_norm_bounded (fun m=>by split_ifs<;>simp);have JE:ï (fun k:ℕ=>a (p^k)):=no.of_norm;have JD:ï (fun m:ℕ=>if Í P m then a m*(À (m:ℝ):ℂ)else 0):=by
    refine q0.of_norm_bounded fun m=>?_;split_ifs with hm;·rw[ä,Ø,Î (Ö (by exact_mod_cast hm.1))]
    ·simp
   have Ci:ï (fun km:ℕ×ℕ=>(a (p^km.1)*(((km.1:ℝ)*À (p:ℝ):ℝ):ℂ))*(if Í P km.2 then a km.2 else 0)):=by
    refine lw.of_norm_bounded fun km=>?_;split_ifs with hm;·rw[ä,ä,Ø,Î (by have:0≤À (p:ℝ):=Ö (by exact_mod_cast ö.one_le);positivity)];linarith
    ·simp
   have Cg:ï (fun km:ℕ×ℕ=>a (p^km.1)*(if Í P km.2 then a km.2*(À (km.2:ℝ):ℂ)else 0)):=by
    refine nk.of_norm_bounded fun km=>?_;split_ifs with hm;·rw[ä,ä,Ø,Î (Ö (by exact_mod_cast hm.1))]
    ·simp
   rw[c6 sK BX Ci,c6 JE JD Cg,←c7 Ci Cg];refine Ϣ (fun km=>p^km.1.1*km.1.2) ?_ ?_ ?_
   ·rintro⟨⟨fb,m₁⟩,ay⟩⟨⟨gO,m₂⟩,h₂⟩ũ;have b8:Í P m₁:=by by_contra h;simp[h]at ay
    have b7:Í P m₂:=by by_contra h;simp[h]at h₂
    have hO:¬p∣m₁:=fun h=>bg (b8.2 p (è.2 ⟨ö,h,Ù.1 b8.1⟩));have hH:¬p∣m₂:=fun h=>bg (b7.2 p (è.2 ⟨ö,h,Ù.1 b7.1⟩));dsimp only at ũ;have gE:fb=gO:=by
     have ki:(p^fb*m₁).factorization p=fb:=by rw[Ũ (Ŋ ö.pos _).ne' (Ù.1 b8.1),ϝ,ö.factorization_pow,ŋ,Ď hO,ϫ]
     have Bg:(p^gO*m₂).factorization p=gO:=by rw[Ũ (Ŋ ö.pos _).ne' (Ù.1 b7.1),ϝ,ö.factorization_pow,ŋ,Ď hH,ϫ]
     rw[←ki,←Bg,ũ]
    have oA:m₁=m₂:=ο (Ŋ ö.pos fb) (gE▸ũ);exact Subtype.ext (Prod.ext gE oA)
   ·intro n hn;simp only[ċ,dP,c1]at hn;have oy:Í (insert p P) n:=by by_contra h;exact hn (fun h'=>absurd h' h)
    rcases eM n oy with⟨γ,d9,ů⟩;refine⟨⟨(n.factorization p,n/p^(n.factorization p)),?_⟩,ů⟩;simp only[ċ,dP,ğ γ];intro eH;apply hn;intro _;set kn:=n.factorization p;set mn:=n/p^kn;have hW:(À (n:ℝ):ℂ)=(((kn:ℝ)*À (p:ℝ):ℝ):ℂ)+(À (mn:ℝ):ℂ):=by
     conv_lhs=>rw[←ů]
     rw[ź,Χ (by exact_mod_cast(Ŋ ö.pos _).ne') (by exact_mod_cast Ù.1 γ.1),Ĺ,ı];push_cast;ring
    rw[hW,←ů,cr _ _ d9];have BZ:a (p^kn)*a mn*((((kn:ℝ)*À (p:ℝ):ℝ):ℂ)+(À (mn:ℝ):ℂ))=(a (p^kn)*(((kn:ℝ)*À (p:ℝ):ℝ):ℂ))*a mn+a (p^kn)*(a mn*(À (mn:ℝ):ℂ)):=by ring
    rw[BZ];exact eH
   ·rintro⟨⟨k,m⟩,Bd⟩;have γ:Í P m:=by by_contra h;simp[h]at Bd
    have dU:¬p∣m:=fun h=>bg (γ.2 p (è.2 ⟨ö,h,Ù.1 γ.1⟩));have d9:Ľ (p^k) m:=(ö.coprime_iff_not_dvd.2 dU).pow_left k;have ly:Í (insert p P) (p^k*m):=by
     refine⟨ab (Ŋ ö.pos k) γ.1,fun q hq=>?_⟩;have Ϻ:=Ú hq;rcases Ϻ.dvd_mul.1 (ò hq)with h1|h2;·exact ę p P|>fun h=>by rwa[(Ģ Ϻ ö).1 (Ϻ.dvd_of_dvd_pow h1)]
     ·exact ø (γ.2 q (è.2 ⟨Ϻ,h2,Ù.1 γ.1⟩))
    simp only[ğ γ,ğ ly,cr _ _ d9];have hW:(À ((p^k*m:ℕ):ℝ):ℂ)=(((k:ℝ)*À (p:ℝ):ℝ):ℂ)+(À (m:ℝ):ℂ):=by rw[ź,Χ (by exact_mod_cast(Ŋ ö.pos _).ne') (by exact_mod_cast Ù.1 γ.1),Ĺ,ı];push_cast;ring
    rw[hW];ring
  rw[oa,←ut,zY,Ŵ bg,å bg];field_simp[Cb];have Dw:(∑' k:ℕ,a (p^k)*((À (p:ℝ)*(k:ℝ):ℝ):ℂ))=∑' k:ℕ,a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ):=ό fun k=>by rw[Ş (À (p:ℝ)) (k:ℝ)]
  rw[Dw]
lemma dS(p:ℝ)(hp:5≤p):(∑' k:ℕ,(1/p)^(k+2))≤2/p^2∧(∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p)^(k+2))≤4/p^2:=by
 have ý:0<p:=by linarith
 have qK:0≤1/p:=by positivity
 have yQ:1/p<1:=by rw[ř ý];linarith
 have Ir:1/p≤1/5:=by rw[Ŗ ý (by norm_num)];linarith
 have cm:∑' k:ℕ,(1/p)^k=(1-1/p)⁻¹:=Γ qK yQ;have h1:∑' k:ℕ,(1/p)^(k+2)≤2/p^2:=by
  have bf:(fun k:ℕ=>(1/p)^(k+2))=fun k=>(1/p)^2*(1/p)^k:=by funext k;rw[mq,Ş]
  rw[bf,η,cm,Ň];have fu:(1-1/p)⁻¹≤2:=by rw[ky (by linarith) (by norm_num)];linarith
  calc(1/p^2)*(1-1/p)⁻¹≤(1/p^2)*2:=Ç fu (by positivity)
  _=2/p^2:=by ring
 have h2:∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p)^(k+2)≤4/p^2:=by
  have jL:2/p<1:=by rw[ř ý];linarith
  have og:ï (fun k:ℕ=>(2/p^2)*(2/p)^k):=(ē (by positivity) jL).mul_left _;have bV:∀k:ℕ,((k+2:ℕ):ℝ)*(1/p)^(k+2)≤(2/p^2)*(2/p)^k:=fun k=>by
   have mJ:((k+2:ℕ):ℝ)≤2*(2:ℝ)^k:=by
    have nr:k+2≤2*2^k:=by induction k with|zero=>norm_num|succ m ih=>rw[ql];omega
    exact_mod_cast nr
   have d6:(1/p)^(k+2)=(1/p^2)*(1/p)^k:=by rw[mq,Ň];ring
   rw[d6];calc((k+2:ℕ):ℝ)*((1/p^2)*(1/p)^k)≤(2*(2:ℝ)^k)*((1/p^2)*(1/p)^k):=by gcongr
   _=(2/p^2)*((2:ℝ)*(1/p))^k:=by rw[aP];ring
   _=(2/p^2)*(2/p)^k:=by congr 2;ring
  have pz:ï (fun k:ℕ=>((k+2:ℕ):ℝ)*(1/p)^(k+2)):=og.of_nonneg_of_le (fun _=>by positivity) bV;calc∑' k:ℕ,((k+2:ℕ):ℝ)*(1/p)^(k+2)≤∑' k:ℕ,(2/p^2)*(2/p)^k:=pz.tsum_le_tsum bV og
  _=(2/p^2)*(1-2/p)⁻¹:=by rw[η,Γ (by positivity) jL]
  _≤(2/p^2)*2:=by
   have fu:(1-2/p)⁻¹≤2:=by
    have HE:2/p≤2/5:=by rw[Ŗ ý (by norm_num)];linarith
    rw[ky (by linarith) (by norm_num)];linarith
   exact Ç fu (by positivity)
  _=4/p^2:=by ring
 exact⟨h1,h2⟩
lemma cU(p:ℕ)(hp:Ê p)(xC:5≤p)(h:ℕ→ℂ)(ei:h 1=1)(lG:∀n,‖h n‖≤1)(s:ℂ)(hs:1≤ s.re):let Fp:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s);let HX:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ);let z:=h p*((p:ℝ):ℂ)^(-s);(3/4:ℝ)≤‖Fp‖∧‖HX/Fp-(z*(À (p:ℝ):ℂ))/(1-z)‖≤14*À (p:ℝ)/((p:ℝ)^2)∧(1≤ s.re→‖Fp‖≤Â (z.re+4/((p:ℝ)^2))):=by
 have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
 have tY:(5:ℝ)≤(p:ℝ):=by exact_mod_cast xC
 have eJ:0≤À (p:ℝ):=Ö (by linarith);have uA:∀k:ℕ,‖((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤(1/(p:ℝ))^k:=fun k=>by
  rw[Ĕ ý];have pG:(-(k:ℂ)*s).re=-(k:ℝ)*s.re:=by simp
  rw[pG,Ň,←χ (p:ℝ) k,ϴ,←Ł ý.le];exact ê (by linarith) (by nlinarith)
 have a5:∀k:ℕ,‖h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤(1/(p:ℝ))^k:=fun k=>by
  rw[ä];calc‖h (p^k)‖*‖((p:ℝ):ℂ)^(-(k:ℂ)*s)‖≤1*(1/(p:ℝ))^k:=Ĝ (lG _) (uA k) (Û _) Œ
  _=(1/(p:ℝ))^k:=ĳ _
 have j6:ï (fun k:ℕ=>(1/(p:ℝ))^k):=ē (by positivity) (by rw[ř ý];linarith);have tp:ï (fun k:ℕ=>h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)):=j6.of_norm_bounded a5;have qG:ï (fun k:ℕ=>h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ)):=by
  have D8:ï (fun k:ℕ=>(2*À (p:ℝ))*(2/(p:ℝ))^k):=(ē (by positivity) (by rw[ř ý];linarith)).mul_left _;refine D8.of_norm_bounded fun k=>?_;rw[ä,Ø,Î (by positivity)];have mJ:(k:ℝ)≤2*(2:ℝ)^k:=by
   have:k≤2*2^k:=by linarith[e3 (n:=k)]
   exact_mod_cast this
  calc‖h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖*((k:ℝ)*À (p:ℝ))≤(1/(p:ℝ))^k*((2*(2:ℝ)^k)*À (p:ℝ)):=Ĝ (a5 k) (Ñ mJ eJ) (by positivity) (by positivity)
  _=(2*À (p:ℝ))*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[aP];ring
  _=(2*À (p:ℝ))*(2/(p:ℝ))^k:=by congr 2;ring
 dsimp only;set z:ℂ:=h p*((p:ℝ):ℂ)^(-s)with s5;have jm:‖z‖≤1/(p:ℝ):=by have:=a5 1;simp only[mo,Ţ,neg_mul,ĳ]at this;exact this
 have yn:‖z‖≤1/5:=jm.trans (by rw[Ŗ ý (by norm_num)];linarith);set RF:ℂ:=∑' k:ℕ,h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s);set sN:ℂ:=∑' k:ℕ,h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)*((((k+2:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ);have kp:(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s))=1+z+RF:=by have vU:ï (fun k:ℕ=>h (p^(k+1))*((p:ℝ):ℂ)^(-((k+1:ℕ):ℂ)*s)):=tp.comp_injective (fun _ _ h=>Nat.succ.inj h);rw[tp.tsum_eq_zero_add,vU.tsum_eq_zero_add];simp[ei,s5,RF,kP]
 have qm:(∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))=z*(À (p:ℝ):ℂ)+sN:=by have tn:ï (fun k:ℕ=>h (p^(k+1))*((p:ℝ):ℂ)^(-((k+1:ℕ):ℂ)*s)*((((k+1:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)):=qG.comp_injective (fun _ _ h=>Nat.succ.inj h);rw[qG.tsum_eq_zero_add,tn.tsum_eq_zero_add];simp[s5,sN,kP]
 have kC:=dS (p:ℝ) tY;have uU:‖RF‖≤2/(p:ℝ)^2:=by have sK:ï (fun k:ℕ=>(1/(p:ℝ))^(k+2)):=j6.comp_injective (add_left_injective 2);have h1:‖RF‖≤∑' k:ℕ,(1/(p:ℝ))^(k+2):=(Α (sK.of_nonneg_of_le (fun _=>Û _) (fun k=>a5 (k+2)))).trans ((sK.of_nonneg_of_le (fun _=>Û _) (fun k=>a5 (k+2))).tsum_le_tsum (fun k=>a5 (k+2)) sK);exact h1.trans kC.1
 have sd:‖sN‖≤4*À (p:ℝ)/(p:ℝ)^2:=by
  have vQ:ï (fun k:ℕ=>((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2)):=by
   have r1:ï (fun k:ℕ=>(2/(p:ℝ)^2)*(2/(p:ℝ))^k):=(ē (by positivity) (by rw[ř ý];linarith)).mul_left _;refine r1.of_nonneg_of_le (fun _=>by positivity) fun k=>?_;have mJ:((k+2:ℕ):ℝ)≤2*(2:ℝ)^k:=by
    have:k+2≤2*2^k:=by induction k with|zero=>norm_num|succ m ih=>rw[ql];omega
    exact_mod_cast this
   have d6:(1/(p:ℝ))^(k+2)=(1/(p:ℝ)^2)*(1/(p:ℝ))^k:=by rw[mq,Ň];ring
   rw[d6];calc((k+2:ℕ):ℝ)*((1/(p:ℝ)^2)*(1/(p:ℝ))^k)≤(2*(2:ℝ)^k)*((1/(p:ℝ)^2)*(1/(p:ℝ))^k):=by gcongr
   _=(2/(p:ℝ)^2)*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[aP];ring
   _=(2/(p:ℝ)^2)*(2/(p:ℝ))^k:=by congr 2;ring
  have g_:∀k:ℕ,‖h (p^(k+2))*((p:ℝ):ℂ)^(-((k+2:ℕ):ℂ)*s)*((((k+2:ℕ):ℝ)*À (p:ℝ):ℝ):ℂ)‖≤À (p:ℝ)*(((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2)):=fun k=>by rw[ä,Ø,Î (by positivity)];have h1:=a5 (k+2);nlinarith[Ñ h1 (by positivity:0≤((k+2:ℕ):ℝ)*À (p:ℝ))]
  have pE:=vQ.mul_left (À (p:ℝ));have h1:‖sN‖≤À (p:ℝ)*∑' k:ℕ,((k+2:ℕ):ℝ)*(1/(p:ℝ))^(k+2):=by rw[←η];exact(Α (pE.of_nonneg_of_le (fun _=>Û _) g_)).trans ((pE.of_nonneg_of_le (fun _=>Û _) g_).tsum_le_tsum g_ pE)
  calc‖sN‖≤À (p:ℝ)*(4/(p:ℝ)^2):=h1.trans (Ç kC.2 eJ)
  _=4*À (p:ℝ)/(p:ℝ)^2:=by ring
 have Az:(3/4:ℝ)≤‖∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)‖:=by
  rw[kp];have Hb:‖RF‖≤1/20:=by
   have cm:(∑' k:ℕ,(1/(p:ℝ))^(k+2))=(1/(p:ℝ))^2*(1-1/(p:ℝ))⁻¹:=by
    have bf:(fun k:ℕ=>(1/(p:ℝ))^(k+2))=fun k=>(1/(p:ℝ))^2*(1/(p:ℝ))^k:=by funext k;rw[mq];ring
    rw[bf,η,Γ (by positivity) (by rw[ř ý];linarith)]
   have sK:ï (fun k:ℕ=>(1/(p:ℝ))^(k+2)):=(ku 2).2 j6;have h1:‖RF‖≤∑' k:ℕ,(1/(p:ℝ))^(k+2):=(Α (sK.of_nonneg_of_le (fun _=>Û _) (fun k=>a5 (k+2)))).trans ((sK.of_nonneg_of_le (fun _=>Û _) (fun k=>a5 (k+2))).tsum_le_tsum (fun k=>a5 (k+2)) sK);rw[cm]at h1;have l':(1/(p:ℝ))^2≤(1/5:ℝ)^2:=by gcongr
   have iA:(1-1/(p:ℝ))⁻¹≤(4/5:ℝ)⁻¹:=by
    refine nW (by norm_num) ?_;have:1/(p:ℝ)≤1/5:=by gcongr
    linarith
   have y6:0≤(1-1/(p:ℝ))⁻¹:=qr.2 (by
    have:1/(p:ℝ)≤1/5:=by gcongr
    linarith);calc‖RF‖≤(1/5:ℝ)^2*(4/5:ℝ)⁻¹:=h1.trans (Ĝ l' iA y6 (by positivity))
   _=1/20:=by norm_num
  have h1:‖z+RF‖≤1/5+1/20:=(ϟ z RF).trans (by linarith);have h2:(1:ℝ)-‖z+RF‖≤‖(1:ℂ)+(z+RF)‖:=by have:=eQ (1:ℂ) (-(z+RF));rw[ef,sub_neg_eq_add,xk]at this;linarith
  rw[kP];linarith
 have E':(4/5:ℝ)≤‖(1:ℂ)-z‖:=by have:=eQ (1:ℂ) z;simp only[ef]at this;linarith
 refine⟨Az,?_,?_⟩
 ·set Fp:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s);set HX:=∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ);have Ay:Fp≠0:=u'.1 (by linarith);have nM:(1:ℂ)-z≠0:=u'.1 (by linarith);have cn:HX/Fp-z*(À (p:ℝ):ℂ)/(1-z)=(-2*z^2*(À (p:ℝ):ℂ)+sN*(1-z)-RF*z*(À (p:ℝ):ℂ))/(Fp*(1-z)):=by rw[div_sub_div _ _ Ay nM];congr 1;rw[kp,qm];ring
  rw[cn,d_,ä];have jv:‖-2*z^2*(À (p:ℝ):ℂ)+sN*(1-z)-RF*z*(À (p:ℝ):ℂ)‖≤8*À (p:ℝ)/(p:ℝ)^2:=by
   have h1:‖-2*z^2*(À (p:ℝ):ℂ)‖≤2*À (p:ℝ)/(p:ℝ)^2:=by
    rw[ä,ä,xk,qy,xj,Ø,Î eJ];have:‖z‖^2≤1/(p:ℝ)^2:=by
     calc‖z‖^2≤(1/(p:ℝ))^2:=au (by linarith[Û z]) jm
     _=1/(p:ℝ)^2:=by rw[Ň]
    calc 2*‖z‖^2*À (p:ℝ)≤2*(1/(p:ℝ)^2)*À (p:ℝ):=by gcongr
    _=2*À (p:ℝ)/(p:ℝ)^2:=by ring
   have h2:‖sN*(1-z)‖≤5*À (p:ℝ)/(p:ℝ)^2:=by
    rw[ä];have KV:‖(1:ℂ)-z‖≤6/5:=(ap 1 z).trans (by simp;linarith);calc‖sN‖*‖(1:ℂ)-z‖≤(4*À (p:ℝ)/(p:ℝ)^2)*(6/5):=Ĝ sd KV (Û _) (by positivity)
    _≤5*À (p:ℝ)/(p:ℝ)^2:=by
     have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
     linarith[show(4*À (p:ℝ)/(p:ℝ)^2)*(6/5)=(24/5)*(À (p:ℝ)/(p:ℝ)^2)by ring,show 5*À (p:ℝ)/(p:ℝ)^2=5*(À (p:ℝ)/(p:ℝ)^2)by ring]
   have h3:‖RF*z*(À (p:ℝ):ℂ)‖≤À (p:ℝ)/(p:ℝ)^2:=by
    rw[ä,ä,Ø,Î eJ];calc‖RF‖*‖z‖*À (p:ℝ)≤(2/(p:ℝ)^2)*(1/5)*À (p:ℝ):=by gcongr
    _≤À (p:ℝ)/(p:ℝ)^2:=by
     have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
     linarith[show(2/(p:ℝ)^2)*(1/5)*À (p:ℝ)=(2/5)*(À (p:ℝ)/(p:ℝ)^2)by ring]
   have iT:‖-2*z^2*(À (p:ℝ):ℂ)+sN*(1-z)-RF*z*(À (p:ℝ):ℂ)‖≤‖-2*z^2*(À (p:ℝ):ℂ)‖+‖sN*(1-z)‖+‖RF*z*(À (p:ℝ):ℂ)‖:=(ap _ _).trans (ώ (ϟ _ _) aA);have In:2*À (p:ℝ)/(p:ℝ)^2+5*À (p:ℝ)/(p:ℝ)^2+À (p:ℝ)/(p:ℝ)^2=8*À (p:ℝ)/(p:ℝ)^2:=by ring
   linarith
  have iB:(3/5:ℝ)≤‖Fp‖*‖(1:ℂ)-z‖:=by nlinarith
  calc‖-2*z^2*(À (p:ℝ):ℂ)+sN*(1-z)-RF*z*(À (p:ℝ):ℂ)‖/(‖Fp‖*‖(1:ℂ)-z‖)≤(8*À (p:ℝ)/(p:ℝ)^2)/(3/5):=lh (by positivity) jv (by norm_num) iB
  _≤14*À (p:ℝ)/(p:ℝ)^2:=by
   have:0≤À (p:ℝ)/(p:ℝ)^2:=by positivity
   linarith[show(8*À (p:ℝ)/(p:ℝ)^2)/(3/5)=(40/3)*(À (p:ℝ)/(p:ℝ)^2)by ring,show 14*À (p:ℝ)/(p:ℝ)^2=14*(À (p:ℝ)/(p:ℝ)^2)by ring]
 ·intro _;rw[kp];have E_:‖(1:ℂ)+z‖^2≤Â (2*z.re+‖z‖^2):=by
   have ũ:‖(1:ℂ)+z‖^2=1+2*z.re+‖z‖^2:=by rw[←ϧ,Ů];simp only[eW,dd,ik,eU,iH];rw[←ϧ,Ů];ring
   rw[ũ];exact Õ (2*z.re+‖z‖^2)|>fun h=>by linarith
  have HL:‖(1:ℂ)+z‖≤Â (z.re+‖z‖^2/2):=by
   have gQ:(Â (z.re+‖z‖^2/2))^2=Â (2*z.re+‖z‖^2):=by rw[sq,←ñ];congr 1;ring
   nlinarith[Ô (z.re+‖z‖^2/2),Û ((1:ℂ)+z)]
  have Er:-(1/5:ℝ)≤z.re:=by linarith[(cP.1 (dg z|>.trans yn)).1]
  have iu:(4/5:ℝ)≤Â (z.re+‖z‖^2/2):=by
   have h1:(4/5:ℝ)≤Â (-(1/5:ℝ)):=by linarith[Õ (-(1/5:ℝ))]
   exact h1.trans (î.2 (by linarith[Ĉ ‖z‖]))
  have Ep:‖z‖^2≤1/(p:ℝ)^2:=by
   calc‖z‖^2≤(1/(p:ℝ))^2:=au (by linarith[Û z]) jm
   _=1/(p:ℝ)^2:=by rw[Ň]
  calc‖1+z+RF‖≤‖(1:ℂ)+z‖+‖RF‖:=ϟ _ _
  _≤Â (z.re+‖z‖^2/2)+2/(p:ℝ)^2:=ώ HL uU
  _≤Â (z.re+‖z‖^2/2)*(1+(5/2)/(p:ℝ)^2):=by
   have:2/(p:ℝ)^2≤Â (z.re+‖z‖^2/2)*((5/2)/(p:ℝ)^2):=by
    have:0≤1/(p:ℝ)^2:=by positivity
    nlinarith[show 2/(p:ℝ)^2=2*(1/(p:ℝ)^2)by ring,show(5/2)/(p:ℝ)^2=(5/2)*(1/(p:ℝ)^2)by ring]
   linarith
  _≤Â (z.re+‖z‖^2/2)*Â ((5/2)/(p:ℝ)^2):=Ç (by linarith[Õ ((5/2)/(p:ℝ)^2)]) (Ô _).le
  _=Â (z.re+‖z‖^2/2+(5/2)/(p:ℝ)^2):=(ñ _ _).symm
  _≤Â (z.re+4/(p:ℝ)^2):=î.2 (by
   have:0≤1/(p:ℝ)^2:=by positivity
   linarith[show(5/2)/(p:ℝ)^2=(5/2)*(1/(p:ℝ)^2)by ring,show 4/(p:ℝ)^2=4*(1/(p:ℝ)^2)by ring])
lemma gR(h:ℕ→ℂ)(lG:∀n,‖h n‖≤1)(x:ℝ)(hx:Â 4≤x):∫y in Ý (Â 2) x,‖∑n∈Á 1 ⌊y⌋₊,h n‖/y^2≤2*(∫y in Ý (Â 2) x,‖∑n∈Á 1 ⌊y⌋₊,h n*(À (n:ℝ):ℂ)‖/(y^2*À y))+16:=by
 have ď:0<Â 2:=Ô 2;have jD:Â 2≤x:=(î.2 (by norm_num:(2:ℝ)≤4)).trans hx;have wP:Â 2≤8:=by
  have h1:Â 1≤2.72:=aM.le.trans (by norm_num);have h2:Â 2=Â 1*Â 1:=by rw[←ñ];norm_num
  nlinarith[Ô 1]
 let S:ℝ→ℂ:=fun t=>∑n∈Á 1 ⌊t⌋₊,h n;let L:ℝ→ℂ:=fun t=>∑n∈Á 1 ⌊t⌋₊,h n*(À (n:ℝ):ℂ);have jI:a9 (fun t:ℝ=>‖S t‖):=((Τ (fun k:ℕ=>‖∑n∈Á 1 k,h n‖)).comp ϛ);have w5:a9 (fun t:ℝ=>‖L t‖):=((Τ (fun k:ℕ=>‖∑n∈Á 1 k,h n*(À (n:ℝ):ℂ)‖)).comp ϛ);have jJ:∀t:ℝ,0≤t→‖S t‖≤t:=fun t ht=>by
  calc‖S t‖≤∑n∈Á 1 ⌊t⌋₊,‖h n‖:=ĩ _ _
  _≤∑_n∈Á 1 ⌊t⌋₊,(1:ℝ):=Ð fun n _=>lG n
  _=(⌊t⌋₊:ℝ):=by simp
  _≤t:=í ht
 have x7:∀t:ℝ,1≤t→‖L t‖≤t*À t:=fun t ht=>by
  calc‖L t‖≤∑n∈Á 1 ⌊t⌋₊,‖h n*(À (n:ℝ):ℂ)‖:=ĩ _ _
  _≤∑_n∈Á 1 ⌊t⌋₊,À t:=by
   refine Ð fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;have aD:0≤À (n:ℝ):=Ö (by exact_mod_cast aI);rw[ä,Ø,Î aD];calc‖h n‖*À (n:ℝ)≤1*À t:=Ĝ (lG n) (Ï (by positivity) ((Ņ.2 (Ä.mp hn).2).trans (í (by linarith)))) aD Œ
   _=À t:=ĳ _
  _=(⌊t⌋₊:ℝ)*À t:=by simp
  _≤t*À t:=Ñ (í (by linarith)) (Ö ht)
 have yU:∀y:ℝ,Â 2≤y→‖S y‖/y^2≤‖L y‖/(y^2*À y)+(1/(y^2*À y))*∫t in Ý (1:ℝ) y,‖S t‖/t:=by
  intro y hy;have ġ:0<y:=à ď hy;have kd:2≤À y:=by have:=Ï ď hy;rwa[ì]at this
  have ip:0<À y:=by linarith
  have nA:S y*(À y:ℂ)-L y=∫t in Ý (1:ℝ) y,S t/(t:ℂ):=by
   have bf:S y*(À y:ℂ)-L y=∑n∈Á 1 ⌊y⌋₊,h n*((À (y/(n:ℝ)):ℝ):ℂ):=by
    simp only[S,L,bl,←ć];refine Ì rfl fun n hn=>?_;have þ:(0:ℝ)<(n:ℝ):=by have:=(Ä.mp hn).1;positivity
    rw[ù ġ.ne' þ.ne'];push_cast;ring
   have p4:∀n∈Á 1 ⌊y⌋₊,h n*((À (y/(n:ℝ)):ℝ):ℂ)=∫t in Ý (1:ℝ) y,ģ (Ý (n:ℝ) y) (fun t=>h n/(t:ℂ)) t:=by
    intro n hn;have aI:1≤n:=(Ä.mp hn).1;have þ:(0:ℝ)<(n:ℝ):=by positivity
    have we:(n:ℝ)≤y:=(Ņ.2 (Ä.mp hn).2).trans (í ġ.le);have ő:Ý (n:ℝ) y⊆Ý (1:ℝ) y:=fun t ht=>⟨(by exact_mod_cast aI:(1:ℝ)≤n).trans ht.1,ht.2⟩;rw[ba á,bR.2 ő];have wS:(fun t:ℝ=>h n/(t:ℂ))=fun t=>h n*(((t⁻¹:ℝ):ℂ)):=by funext t;rw[bP,eV]
    rw[wS,é];congr 1;have F_:(∫a in Ý (n:ℝ) y,((a⁻¹:ℝ):ℂ))=((∫a in Ý (n:ℝ) y,a⁻¹:ℝ):ℂ):=dy;rw[F_];congr 1;rw[Ū,←ī we,integral_inv_of_pos þ ġ]
   have k3:∀n∈Á 1 ⌊y⌋₊,đ (ģ (Ý (n:ℝ) y) (fun t:ℝ=>h n/(t:ℂ))) (Ý (1:ℝ) y):=by
    intro n hn;rw[qt á];refine Ŷ ((measure_mono Set.inter_subset_left).trans_lt Ķ) ?_ 1 ?_;·exact(İ.div (Ś.continuousOn) (fun t ht=>by have:(1:ℝ)≤t:=ht.2.1;exact_mod_cast(by linarith:t≠0))).aestronglyMeasurable (á.inter á)
    ·filter_upwards[Β (á.inter á)]with t ht;have xy:1≤t:=ht.2.1;rw[d_,Ø,Î (by linarith)];exact(Ű (by linarith)).2 ((lG n).trans xy)
   rw[bf,Ì rfl p4,←fH _ k3];refine ð á fun t ht=>?_;have cF:0<t:=à kt ht.1;have G9:S t=∑n∈(Á 1 ⌊y⌋₊).filter (fun n:ℕ=>(n:ℝ)≤t),h n:=by
    refine Ì ?_ (fun _ _=>rfl);ext n;simp only[Ä,Ã];constructor;·intro⟨h1,h2⟩;exact⟨⟨h1,h2.trans (af ht.2)⟩,(Ņ.2 h2).trans (í cF.le)⟩
    ·intro⟨⟨h1,_⟩,bV⟩;exact⟨h1,į bV⟩
   rw[G9,dj,Ě];refine Ì rfl fun n _=>?_;by_cases Iv:(n:ℝ)≤t;·simp[ģ,Ο,Iv,ht.2]
   ·simp[ģ,Ο,Iv]
  have tZ:‖S y‖*À y≤‖L y‖+∫t in Ý (1:ℝ) y,‖S t‖/t:=by
   have iT:‖S y*(À y:ℂ)‖≤‖L y‖+‖S y*(À y:ℂ)-L y‖:=by
    have:S y*(À y:ℂ)=L y+(S y*(À y:ℂ)-L y):=by ring
    conv_lhs=>rw[this]
    exact ϟ _ _
   rw[ä,Ø,Î ip.le,nA]at iT;have h2:‖∫t in Ý (1:ℝ) y,S t/(t:ℂ)‖≤∫t in Ý (1:ℝ) y,‖S t‖/t:=by
    calc‖∫t in Ý (1:ℝ) y,S t/(t:ℂ)‖≤∫t in Ý (1:ℝ) y,‖S t/(t:ℂ)‖:=ű _
    _=∫t in Ý (1:ℝ) y,‖S t‖/t:=by refine ð á fun t ht=>?_;rw[d_,Ø,Î (by linarith[ht.1])]
   linarith
  have lI:=õ tZ (by positivity:0≤y^2*À y);have zn:‖S y‖*À y/(y^2*À y)=‖S y‖/y^2:=by field_simp[ġ.ne',ip.ne']
  rw[zn,Bw]at lI;linarith[show(∫t in Ý (1:ℝ) y,‖S t‖/t)/(y^2*À y)=(1/(y^2*À y))*∫t in Ý (1:ℝ) y,‖S t‖/t by ring]
 have uh:đ (fun y:ℝ=>‖S y‖/y^2) (Ý (Â 2) x):=by
  refine Ŷ Ķ (jI.div (ϗ.pow_const 2)).aestronglyMeasurable 1 ?_;filter_upwards[Β á]with y hy;have ġ:0<y:=à ď hy.1;rw[Î (by positivity)];calc‖S y‖/y^2≤y/y^2:=by gcongr;exact jJ y ġ.le
  _=1/y:=by field_simp[ġ.ne']
  _≤1:=(Ű ġ).2 (by linarith[Õ 2,hy.1])
 have ui:đ (fun y:ℝ=>‖L y‖/(y^2*À y)) (Ý (Â 2) x):=by
  refine Ŷ Ķ (w5.div ((ϗ.pow_const 2).mul bq)).aestronglyMeasurable 1 ?_;filter_upwards[Β á]with y hy;have ġ:0<y:=à ď hy.1;have Et:1≤y:=by linarith[Õ 2,hy.1]
  have ip:0<À y:=by have:=Ï ď hy.1;rw[ì]at this;linarith
  rw[Î (by positivity)];calc‖L y‖/(y^2*À y)≤(y*À y)/(y^2*À y):=by gcongr;exact x7 y Et
  _=1/y:=by field_simp[ġ.ne',ip.ne']
  _≤1:=(Ű ġ).2 Et
 have p6:đ (fun y:ℝ=>(1/(y^2*À y))*∫t in Ý (1:ℝ) y,‖S t‖/t) (Ý (Â 2) x):=by
  have hm:a9 (fun y:ℝ=>∫t in Ý (1:ℝ) y,‖S t‖/t):=by
   have ũ:(fun y:ℝ=>∫t in Ý (1:ℝ) y,‖S t‖/t)=fun y=>∫t:ℝ,ģ {p:ℝ×ℝ|1≤p.2∧p.2≤p.1} (fun p=>‖S p.2‖/p.2) (y,t):=by funext y;rw[←a8 á];refine Ń (É fun t=>?_);simp[ģ,Ο]
   rw[ũ];have rM:lk {p:ℝ×ℝ|1≤p.2∧p.2≤p.1}:=(nO ς bO).inter (nO bO d');have eA:StronglyMeasurable (LJ fun y t:ℝ=>ģ {p:ℝ×ℝ|1≤p.2∧p.2≤p.1} (fun p=>‖S p.2‖/p.2) (y,t)):=((jI.comp bO).div bO|>.indicator rM).stronglyMeasurable;exact eA.integral_prod_right.measurable
  refine Ŷ Ķ (((ς.div ((ϗ.pow_const 2).mul bq)).mul hm)).aestronglyMeasurable x ?_;filter_upwards[Β á]with y hy;have ġ:0<y:=à ď hy.1;have kd:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
  have gh:0≤∫t in Ý (1:ℝ) y,‖S t‖/t:=ag á fun t ht=>by have:0<t:=à kt ht.1;positivity
  rw[Î (by positivity)];have kh:∫t in Ý (1:ℝ) y,‖S t‖/t≤y:=by
   calc
   ∫t in Ý (1:ℝ) y,‖S t‖/t≤∫_t in Ý (1:ℝ) y,(1:ℝ):=by
    refine Ą ?_ (Ŧ (by simp)) á fun t ht=>?_;·refine Ŷ Ķ (jI.div ϗ).aestronglyMeasurable 1 ?_;filter_upwards[Β á]with t ht;rw[Î (by have:0<t:=à kt ht.1;positivity)];exact(Ű (à kt ht.1)).2 (jJ t (by linarith[ht.1]))
    ·exact(Ű (à kt ht.1)).2 (jJ t (by linarith[ht.1]))
   _=y-1:=by rw[eh,œ,mW (by linarith[Õ 2,hy.1])];ring
   _≤y:=by linarith
  calc(1/(y^2*À y))*∫t in Ý (1:ℝ) y,‖S t‖/t≤(1/(y^2*2))*y:=Ĝ (ã (by positivity) (by nlinarith)) kh gh (by positivity)
  _≤x:=by
   have:1≤y:=by linarith[Õ 2,hy.1]
   have:(1/(y^2*2))*y≤1:=by rw[l4,Ű (by positivity)];nlinarith
   linarith[Õ 4]
 have IX:∫y in Ý (Â 2) x,‖S y‖/y^2≤(∫y in Ý (Â 2) x,‖L y‖/(y^2*À y))+(∫y in Ý (Â 2) x,(1/(y^2*À y))*∫t in Ý (1:ℝ) y,‖S t‖/t):=by rw[←c4 ui p6];exact Ą uh (ui.add p6) á fun y hy=>yU y hy.1
 have DG:∫y in Ý (Â 2) x,(1/(y^2*À y))*∫t in Ý (1:ℝ) y,‖S t‖/t≤8+(1/2:ℝ)*∫y in Ý (Â 2) x,‖S y‖/y^2:=by
  have nh:∀y∈Ý (Â 2) x,(1/(y^2*À y))*∫t in Ý (1:ℝ) y,‖S t‖/t≤8/y^2+(1/(y^2*À y))*∫t in Ý (Â 2) y,‖S t‖/t:=by
   intro y hy;have ġ:0<y:=à ď hy.1;have kd:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
   have bu:Ý (1:ℝ) y=am (1:ℝ) (Â 2)∪Ý (Â 2) y:=by
    ext t;simp only[Ο,el,sy];constructor
    ·intro⟨h1,h2⟩;by_cases ht:t<Â 2;·exact Or.inl ⟨h1,ht⟩
     ·exact Or.inr ⟨H0.1 ht,h2⟩
    ·rintro(⟨h1,h2⟩|⟨h1,h2⟩);·exact⟨h1,h2.le.trans hy.1⟩
     ·exact⟨(by linarith[Õ 2]:(1:ℝ)≤Â 2).trans h1,h2⟩
   have b':ϊ (am (1:ℝ) (Â 2)) (Ý (Â 2) y):=by rw[Ϥ];intro t h1 h2;linarith[h1.2,h2.1]
   have nx:∀a b:ℝ,1≤a→đ (fun t:ℝ=>‖S t‖/t) (Ý a b):=fun a b ha=>by
    refine Ŷ Ķ (jI.div ϗ).aestronglyMeasurable 1 ?_;filter_upwards[Β á]with t ht;have cF:0<t:=by linarith[ht.1]
    rw[Î (by positivity)];exact(Ű cF).2 (jJ t cF.le)
   rw[bu,ϒ b' á ((nx 1 (Â 2) aA).mono_set pe) (nx (Â 2) y (by linarith[Õ 2])),kM];have GN:(1/(y^2*À y))*∫t in am (1:ℝ) (Â 2),‖S t‖/t≤8/y^2:=by
    have h1:∫t in am (1:ℝ) (Â 2),‖S t‖/t≤Â 2:=by
     calc∫t in am (1:ℝ) (Â 2),‖S t‖/t≤∫_t in am (1:ℝ) (Â 2),(1:ℝ):=by refine Ą ((nx 1 (Â 2) aA).mono_set pe) (Ŧ (by simp)) eb fun t ht=>(Ű (by linarith[ht.1])).2 (jJ t (by linarith[ht.1]))
     _=Â 2-1:=by rw[eh,œ,Real.volume_real_Ico_of_le (by linarith[Õ 2])];ring
     _≤Â 2:=by linarith
    have gh:0≤∫t in am (1:ℝ) (Â 2),‖S t‖/t:=ag eb fun t ht=>ń (Û _) (by linarith[ht.1]);calc(1/(y^2*À y))*∫t in am (1:ℝ) (Â 2),‖S t‖/t≤(1/(y^2*1))*8:=Ĝ (ã (by positivity) (by nlinarith)) (h1.trans wP) gh (by positivity)
    _=8/y^2:=by ring
   linarith
  set K:=Ý (Â 2) x;have ci:lk K:=á;let F:ℝ×ℝ→ℝ:=fun yt=>if yt.2≤yt.1 then(1/(yt.1^2*À yt.1))*(‖S yt.2‖/yt.2)else 0;have gn:Ă F ((ô.restrict K).prod (ô.restrict K)):=by
   have wj:a9 F:=rl (nO bO d') ((ς.div ((d'.pow_const 2).mul (bq.comp d'))).mul ((jI.comp bO).div bO)) ς;refine Jm wj.aestronglyMeasurable 1 ?_;rw[e4];filter_upwards[Β (ci.prod ci)]with yt Es;simp only[F];split_ifs
   ·have ġ:0<yt.1:=à ď Es.1.1;have cF:0<yt.2:=à ď Es.2.1;have jx:2≤À yt.1:=by have:=Ï ď Es.1.1;rwa[ì]at this
    rw[Î (by positivity)];have h1:1/(yt.1^2*À yt.1)≤1:=by rw[Ű (by positivity)];nlinarith[Õ 2,Es.1.1]
    have h2:‖S yt.2‖/yt.2≤1:=(Ű cF).2 (jJ yt.2 cF.le);nlinarith[ń (Û (S yt.2)) cF.le]
   ·simp
  have fP:∫y in K,(1/(y^2*À y))*∫t in Ý (Â 2) y,‖S t‖/t=∫t in K,(‖S t‖/t)*∫y in Ý t x,1/(y^2*À y):=by
   have zo:∫y in K,(1/(y^2*À y))*∫t in Ý (Â 2) y,‖S t‖/t=∫y in K,∫t in K,F (y,t):=by refine ð ci fun y hy=>?_;have ő:Ý (Â 2) y⊆K:=fun t ht=>⟨ht.1,ht.2.trans hy.2⟩;rw[←é,←bR.2 ő,←ba á];refine ð ci fun t ht=>?_;simp only[F,ģ,Ο,ht.1,xg]
   have FI:∫t in K,(‖S t‖/t)*∫y in Ý t x,1/(y^2*À y)=∫t in K,∫y in K,F (y,t):=by refine ð ci fun t ht=>?_;have ő:Ý t x⊆K:=fun y hy=>⟨ht.1.trans hy.1,hy.2⟩;rw[←é,←bR.2 ő,←ba á];refine ð ci fun y hy=>?_;simp only[F,ģ,Ο,hy.2,H4];split_ifs<;>ring
   rw[zo,FI,ϳ gn]
  have vK:∀t∈K,∫y in Ý t x,1/(y^2*À y)≤1/(2*t):=by
   intro t ht;have cF:0<t:=à ď ht.1;have xK:2≤À t:=by have:=Ï ď ht.1;rwa[ì]at this
   calc
   ∫y in Ý t x,1/(y^2*À y)≤∫y in Ý t x,(1/2)*y^(-2:ℝ):=by
    refine Ą ?_ ?_ á fun y hy=>?_;·refine Ŷ Ķ (ς.div ((ϗ.pow_const 2).mul bq)).aestronglyMeasurable 1 ?_;filter_upwards[Β á]with y hy;have ġ:0<y:=à cF hy.1;have jx:2≤À y:=xK.trans (Ï cF hy.1);rw[Î (by positivity),Ű (by positivity)];nlinarith[Õ 2,ht.1,hy.1]
    ·exact jc (İ.mul (ι.rpow_const fun y hy=>Or.inl (à cF hy.1).ne'))
    ·have ġ:0<y:=à cF hy.1;have jx:2≤À y:=xK.trans (Ï cF hy.1);rw[Ł ġ.le,cV,show(1/2:ℝ)*(y^2)⁻¹=1/(y^2*2)by ring];exact ã (by positivity) (by nlinarith)
   _=(1/2)*(1/t-1/x):=by rw[é,Ū,←ī ht.2,bA (Or.inr ⟨by norm_num,fun h=>by rw[ĺ ht.2]at h;linarith[h.1]⟩)];norm_num;rw[ļ,ļ];ring
   _≤1/(2*t):=by
    have ft:0<x:=ď.trans_le jD;have:0≤1/x:=by positivity
    linarith[show(1/2)*(1/t)=1/(2*t)by ring]
  have AJ:∫y in K,8/y^2≤8:=by
   calc∫y in K,8/y^2=8*∫y in K,y^(-2:ℝ):=by rw[←é];refine ð ci fun y hy=>?_;have ġ:0<y:=à ď hy.1;rw[Ł ġ.le,cV,bP]
   _=8*(1/Â 2-1/x):=by rw[Ū,←ī jD,bA (Or.inr ⟨by norm_num,fun h=>by rw[ĺ jD]at h;linarith[h.1]⟩)];norm_num;rw[ļ,ļ];ring
   _≤8:=by
    have ft:0<x:=ď.trans_le jD;have h1:1/Â 2≤1:=(Ű ď).2 (by linarith[Õ 2]);have h2:0≤1/x:=by positivity
    linarith
  have uk:đ (fun y:ℝ=>8/y^2) K:=(jc (İ.div (ι.pow 2) (fun y hy=>(Ŋ (à ď hy.1) 2).ne')));have oM:đ (fun y:ℝ=>(1/(y^2*À y))*∫t in Ý (Â 2) y,‖S t‖/t) K:=by refine(gn.integral_prod_left).congr ?_;filter_upwards[Β ci]with y hy;have ő:Ý (Â 2) y⊆K:=fun t ht=>⟨ht.1,ht.2.trans hy.2⟩;symm;rw[←é,←bR.2 ő,←ba á];refine ð ci fun t ht=>?_;simp only[F,ģ,Ο,ht.1,xg]
  calc∫y in K,(1/(y^2*À y))*∫t in Ý (1:ℝ) y,‖S t‖/t≤∫y in K,(8/y^2+(1/(y^2*À y))*∫t in Ý (Â 2) y,‖S t‖/t):=Ą p6 (uk.add oM) ci nh
  _=(∫y in K,8/y^2)+∫t in K,(‖S t‖/t)*∫y in Ý t x,1/(y^2*À y):=by rw[c4 uk oM,fP]
  _≤8+∫t in K,(1/2:ℝ)*(‖S t‖/t^2):=by
   refine ώ AJ (Ą ?_ (uh.const_mul _) ci fun t ht=>?_);·refine(gn.integral_prod_right).congr ?_;filter_upwards[Β ci]with t ht;have ő:Ý t x⊆K:=fun y hy=>⟨ht.1.trans hy.1,hy.2⟩;symm;rw[←é,←bR.2 ő,←ba á];refine ð ci fun y hy=>?_;simp only[F,ģ,Ο,hy.2,H4];split_ifs<;>ring
   ·have cF:0<t:=à ď ht.1;calc(‖S t‖/t)*∫y in Ý t x,1/(y^2*À y)≤(‖S t‖/t)*(1/(2*t)):=Ç (vK t ht) (by positivity)
    _=(1/2:ℝ)*(‖S t‖/t^2):=by ring
  _=8+(1/2:ℝ)*∫y in K,‖S y‖/y^2:=by rw[é]
 linarith
lemma ŷ(α:ℝ)(cf:0<α)(n_:α≤1):ï (fun n:ℕ=>if 1≤n then(n:ℝ)^(-(1+α))else 0)∧(∑' n:ℕ,if 1≤n then(n:ℝ)^(-(1+α))else 0)≤2/α:=by
 have BQ:ï (fun n:ℕ=>(n:ℝ)^(-(1+α))):=by have:=aL.2 (by linarith:1<1+α);simpa[Ł (ß _)]using this
 have mD:ï (fun n:ℕ=>if 1≤n then(n:ℝ)^(-(1+α))else 0):=BQ.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun n=>by split_ifs<;>[exact aA;positivity]);refine⟨mD,?_⟩;have mG:∀N:ℕ,1≤N→∑n∈Á 1 N,(n:ℝ)^(-(1+α))≤1+1/α:=by
  intro N hN;have Ε:∑n∈Á 1 N,(n:ℝ)^(-(1+α))=1+∑n∈Á 2 N,(n:ℝ)^(-(1+α)):=by
   have hI:Á 1 N=insert 1 (Á 2 N):=by ext k;simp only[Ä,â];omega
   rw[hI,å (by simp only[Ä];omega)];simp
  rw[Ε];have fh:∀n:ℕ,2≤n→(n:ℝ)^(-(1+α))≤(((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α))/α:=by
   intro n hn;have þ:(0:ℝ)<(n:ℝ):=by positivity
   have aX:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
   have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[Ź (by omega:1≤n),Ţ]
   have hint:∫t in((n-1:ℕ):ℝ)..(n:ℝ),t^(-(1+α))=(((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α))/α:=by
    rw[bA (Or.inr ⟨by linarith,fun h=>by rw[ĺ (by rw[ζ];linarith)]at h;linarith[h.1]⟩)];have ũ:-(1+α)+1=-α:=by ring
    rw[ũ];ring
   rw[←hint];have qU:∫_t in((n-1:ℕ):ℝ)..(n:ℝ),(n:ℝ)^(-(1+α))≤∫t in((n-1:ℕ):ℝ)..(n:ℝ),t^(-(1+α)):=by
    refine gr (by rw[ζ];linarith) ib ?_ fun t ht=>?_
    ·exact(ι.rpow_const fun t ht=>Or.inl (by
      have:((n-1:ℕ):ℝ)≤t:=by rw[ĺ (by rw[ζ];linarith)]at ht;exact ht.1
      change t≠0;linarith)).intervalIntegrable
    ·exact eY (à aX ht.1) ht.2 (by linarith)
   rw[cx,œ,show(n:ℝ)-((n-1:ℕ):ℝ)=1 by rw[ζ];ring,ĳ]at qU;exact qU
  have oi:∑n∈Á 2 N,(n:ℝ)^(-(1+α))≤1/α:=by
   calc∑n∈Á 2 N,(n:ℝ)^(-(1+α))≤∑n∈Á 2 N,((((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α))/α):=Ð fun n hn=>fh n (Ä.mp hn).1
   _=(1/α)*∑n∈Á 2 N,(((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α)):=by rw[Þ];refine Ì rfl fun n _=>by ring
   _=(1/α)*(1-(N:ℝ)^(-α)):=by
    congr 1;have gc:∀k:ℕ,1≤k→∑n∈Á 2 k,(((n-1:ℕ):ℝ)^(-α)-(n:ℝ)^(-α))=1-(k:ℝ)^(-α):=by
     intro k hk;induction k with
     |zero=>omega
     |succ j ih=>
      by_cases hj:j=0;·subst hj;simp
      ·have hI:Á 2 (j+1)=insert (j+1) (Á 2 j):=by ext r;simp only[Ä,â];omega
       rw[hI,å (by simp only[Ä];omega),ih (by omega)];simp only[Đ];ring
    exact gc N hN
   _≤1/α:=by
    have:0≤(N:ℝ)^(-α):=by positivity
    nlinarith[one_div_pos.2 cf]
  linarith
 have h1:(∑' n:ℕ,if 1≤n then(n:ℝ)^(-(1+α))else 0)≤1+1/α:=by
  refine mD.tsum_le_of_sum_range_le fun M=>?_;calc∑n∈ë M,(if 1≤n then(n:ℝ)^(-(1+α))else 0)≤∑n∈Á 1 (max M 1),(n:ℝ)^(-(1+α)):=by rw[←Ě];refine Ë ?_ (fun _ _ _=>by positivity);intro n hn;simp only[Ã,Ħ,Ä]at hn⊢;omega
  _≤1+1/α:=mG (max M 1) (aQ M 1)
 have yb:1≤1/α:=(cM cf).2 n_;linarith[show(2:ℝ)/α=1/α+1/α by ring]
set_option maxHeartbeats 800000 in lemma dC(x:ℝ)(hx:Â 16≤x):let cC:=(Á 5 ⌊x⌋₊).filter Ê;(ï (fun n:ℕ=>if Í cC n then(1:ℝ)/(n:ℝ)else 0)∧(∑' n:ℕ,if Í cC n then(1:ℝ)/(n:ℝ)else 0)≤Â 24*À x)∧(∀α:ℝ,0<α→α≤1→ï (fun n:ℕ=>if Í cC n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)∧(∑' n:ℕ,if Í cC n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)≤64*Â 24*(min (À x) (1/α))^3):=by
 have ft:0<x:=à (Ô 16) hx;have t5:16≤À x:=by have:=Ï (Ô 16) hx;rwa[ì]at this
 have Kx:3≤⌊x⌋₊:=į (by norm_num;linarith[Õ 16]);set cC:=(Á 5 ⌊x⌋₊).filter Ê;have ϱ:∀p∈cC,Ê p:=fun p hp=>(Ã.mp hp).2;have i3:∀p∈cC,5≤p:=fun p hp=>(Ä.mp (Ã.mp hp).1).1;have mQ:=Ν cC ϱ (fun n=>((1/(n:ℝ):ℝ):ℂ)) (by simp) (fun m n _=>by push_cast;ring) (fun p hp=>by
  have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast(ϱ p hp).pos
  have h1:(fun k:ℕ=>‖((1/((p^k:ℕ):ℝ):ℝ):ℂ)‖)=fun k=>(1/(p:ℝ))^k:=by funext k;rw[Ø,Î (by positivity),Ĺ,Ň]
  rw[h1];exact ē (by positivity) (by rw[ř ý];exact_mod_cast(ϱ p hp).one_lt));have uN:ï (fun n:ℕ=>if Í cC n then(1:ℝ)/(n:ℝ)else 0):=by refine mQ.1.congr fun n=>?_;split_ifs<;>simp[Ø,Î (by positivity:(0:ℝ)≤1/(n:ℝ))]
 have uO:(∑' n:ℕ,if Í cC n then(1:ℝ)/(n:ℝ)else 0)≤Â 24*À x:=by
  have dT:((∏p∈cC,(1-1/(p:ℝ))⁻¹:ℝ):ℂ)=((∑' n:ℕ,if Í cC n then(1:ℝ)/(n:ℝ)else 0:ℝ):ℂ):=by
   rw[Complex.ofReal_prod,pm];have h1:∀p∈cC,(((1-1/(p:ℝ))⁻¹:ℝ):ℂ)=∑' k:ℕ,((1/((p^k:ℕ):ℝ):ℝ):ℂ):=by
    intro p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast(ϱ p hp).pos
    have qL:1/(p:ℝ)<1:=by rw[ř ý];exact_mod_cast(ϱ p hp).one_lt
    rw[←Γ (by positivity) qL,pm];refine ό fun k=>by simp[Ň]
   rw[ai rfl h1,mQ.2];refine ό fun n=>by split_ifs<;>simp
  have tJ:∑' n:ℕ,(if Í cC n then(1:ℝ)/(n:ℝ)else 0)=∏p∈cC,(1-1/(p:ℝ))⁻¹:=(Complex.ofReal_injective dT).symm;rw[tJ];have hZ:∀p∈cC,(1-1/(p:ℝ))⁻¹≤Â (1/(p:ℝ)+2/(p:ℝ)^2):=by
   intro p hp;have xC:(5:ℝ)≤(p:ℝ):=by exact_mod_cast i3 p hp
   have bf:(1-1/(p:ℝ))⁻¹=1+1/((p:ℝ)-1):=by field_simp[(by linarith:(p:ℝ)≠0),(by linarith:(p:ℝ)-1≠0)];ring
   rw[bf];have bV:1/((p:ℝ)-1)≤1/(p:ℝ)+2/(p:ℝ)^2:=by rw[div_add_div _ _ (by linarith) (by positivity),Ŗ (by linarith) (by positivity)];nlinarith
   have fv:=Õ (1/(p:ℝ)+2/(p:ℝ)^2);linarith
  calc
  ∏p∈cC,(1-1/(p:ℝ))⁻¹≤∏p∈cC,Â (1/(p:ℝ)+2/(p:ℝ)^2):=ŉ (fun p hp=>by
   have xC:(5:ℝ)≤(p:ℝ):=by exact_mod_cast i3 p hp
   have:1/(p:ℝ)<1:=by rw[ř (by linarith)];linarith
   exact qr.2 (by linarith)) hZ
  _=Â (∑p∈cC,(1/(p:ℝ)+2/(p:ℝ)^2)):=(aw _ _).symm
  _≤Â (À (À x)+24):=by
   refine î.2 ?_;rw[Ā];have h1:∑p∈cC,(1:ℝ)/(p:ℝ)≤À (À x)+20:=by
    have ő:cC⊆(Á 1 ⌊x⌋₊).filter Ê:=fun p hp=>by simp only[cC,Ã,Ä]at hp⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
    have ha:=Ë (f:=fun p:ℕ=>(1:ℝ)/(p:ℝ)) ő (fun _ _ _=>by positivity);have hb:=a4 ⌊x⌋₊ Kx;have hc:À (À (⌊x⌋₊:ℝ))≤À (À x):=Ï (Ĵ (by exact_mod_cast(by omega:1<⌊x⌋₊))) (Ï (by exact_mod_cast(by omega:0<⌊x⌋₊)) (í ft.le));linarith
   have h2:∑p∈cC,2/(p:ℝ)^2≤4:=by
    have ő:cC⊆Á 2 ⌊x⌋₊:=fun p hp=>by simp only[cC,Ã,Ä]at hp⊢;omega
    have IC:∑p∈cC,2/(p:ℝ)^2≤2*∑n∈Á 2 ⌊x⌋₊,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
     rw[Þ];refine(Ë ő (fun _ _ _=>by positivity)).trans (Ð fun n hn=>?_);have lz:2≤n:=(Ä.mp hn).1;have þ:(0:ℝ)<(n:ℝ):=by positivity
     have aX:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
     have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[Ź (by omega:1≤n),Ţ]
     have cn:1/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ)):=by field_simp[þ.ne',aX.ne'];linarith[ζ]
     rw[cn,ϐ];exact Ļ (by norm_num) (gW aX þ) (by rw[ζ];nlinarith)
    have gc:∑n∈Á 2 ⌊x⌋₊,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))≤1:=by
     have h:∀k:ℕ,1≤k→∑n∈Á 2 k,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))=1-1/(k:ℝ):=by
      intro k hk;induction k with
      |zero=>omega
      |succ j ih=>
       by_cases hj:j=0;·subst hj;simp
       ·have hI:Á 2 (j+1)=insert (j+1) (Á 2 j):=by ext r;simp only[Ä,â];omega
        rw[hI,å (by simp only[Ä];omega),ih (by omega)];simp only[Đ];ring
     rw[h ⌊x⌋₊ (by omega)];linarith[show(0:ℝ)≤1/(⌊x⌋₊:ℝ)by positivity]
    linarith
   linarith
  _=Â 24*À x:=by rw[ñ,ĕ (by linarith)];ring
 refine⟨⟨uN,uO⟩,fun α cf n_=>?_⟩;by_cases oY:1/À x≤α
 ·have pW:min (À x) (1/α)=1/α:=vb (by rw[Ė cf];have:=(Ė (by linarith)).1 oY;linarith);rw[pW];rcases ŷ α cf n_ with⟨qI,uc⟩;have g_:∀n:ℕ,(if Í cC n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)≤(4/α^2)*(if 1≤n then(n:ℝ)^(-(1+α))else 0):=fun n=>by
   split_ifs with aI lz
   ·have þ:(0:ℝ)<(n:ℝ):=by exact_mod_cast aI.1
    have aD:0≤À (n:ℝ):=Ö (by exact_mod_cast aI.1);have h1:(α/2)*À (n:ℝ)≤Â ((α/2)*À (n:ℝ)):=by linarith[Õ ((α/2)*À (n:ℝ))]
    have gQ:(α^2/4)*(À (n:ℝ))^2≤(n:ℝ)^α:=by
     have Dk:(Â ((α/2)*À (n:ℝ)))^2=(n:ℝ)^α:=by rw[sq,←ñ,ė þ];congr 1;ring
     have gh:0≤(α/2)*À (n:ℝ):=by positivity
     calc(α^2/4)*(À (n:ℝ))^2=((α/2)*À (n:ℝ))^2:=by ring
     _≤(Â ((α/2)*À (n:ℝ)))^2:=au (by linarith[Ô ((α/2)*À (n:ℝ))]) h1
     _=(n:ℝ)^α:=Dk
    have Ε:(n:ℝ)^(1+2*α)=(n:ℝ)^α*(n:ℝ)^(1+α):=by rw[←Į þ];congr 1;ring
    rw[Ε,Ł þ.le,Ė (by positivity)];have wX:(n:ℝ)^(1+α)*((n:ℝ)^(1+α))⁻¹=1:=Bu (ü þ _).ne';have bf:(4/α^2)*((n:ℝ)^(1+α))⁻¹*((n:ℝ)^α*(n:ℝ)^(1+α))=(4/α^2)*(n:ℝ)^α:=by
     calc(4/α^2)*((n:ℝ)^(1+α))⁻¹*((n:ℝ)^α*(n:ℝ)^(1+α))=(4/α^2)*(n:ℝ)^α*((n:ℝ)^(1+α)*((n:ℝ)^(1+α))⁻¹):=by ring
     _=(4/α^2)*(n:ℝ)^α:=by rw[wX,Ō]
    rw[bf];have ů:=Ç gQ (by positivity:0≤4/α^2);have qJ:(4/α^2)*((α^2/4)*(À (n:ℝ))^2)=(À (n:ℝ))^2:=by field_simp[cf.ne']
    linarith
   ·exact absurd aI.1 lz
   ·positivity
   ·positivity
  have om:ï (fun n:ℕ=>if Í cC n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0):=(qI.mul_left (4/α^2)).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) g_;refine⟨om,?_⟩;calc∑' n:ℕ,(if Í cC n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)≤∑' n:ℕ,(4/α^2)*(if 1≤n then(n:ℝ)^(-(1+α))else 0):=om.tsum_le_tsum g_ (qI.mul_left _)
  _=(4/α^2)*∑' n:ℕ,(if 1≤n then(n:ℝ)^(-(1+α))else 0):=η
  _≤(4/α^2)*(2/α):=Ç uc (by positivity)
  _=8*(1/α)^3:=by rw[Ň];ring
  _≤64*Â 24*(1/α)^3:=by
   have:(1:ℝ)≤Â 24:=a7 (by norm_num);have:0≤(1/α)^3:=by positivity
   nlinarith
 ·push_neg at oY;have pW:min (À x) (1/α)=À x:=xm (by rw[ă cf];have:=(su (by linarith)).1 oY;linarith);rw[pW];have xL:=aY cC ϱ (fun n=>((1/(n:ℝ):ℝ):ℂ)) (by simp) (fun m n _=>by push_cast;ring) (fun p hp=>by
   have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast(ϱ p hp).pos
   have h1:(fun k:ℕ=>‖((1/((p^k:ℕ):ℝ):ℝ):ℂ)‖)=fun k=>(1/(p:ℝ))^k:=by funext k;rw[Ø,Î (by positivity),Ĺ,Ň]
   rw[h1];exact ē (by positivity) (by rw[ř ý];exact_mod_cast(ϱ p hp).one_lt)) (fun p hp=>by
   have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast(ϱ p hp).pos
   have xC:(5:ℝ)≤(p:ℝ):=by exact_mod_cast i3 p hp
   have D8:ï (fun k:ℕ=>(2*À (p:ℝ))*(2/(p:ℝ))^k):=(ē (by positivity) (by rw[ř ý];linarith)).mul_left _;refine D8.of_nonneg_of_le (fun _=>by have:0≤À (p:ℝ):=Ö (by linarith);positivity) fun k=>?_;rw[Ø,Î (by positivity),Ĺ];have mJ:(k:ℝ)≤2*(2:ℝ)^k:=by exact_mod_cast(show k≤2*2^k by linarith[e3 (n:=k)])
   have aD:0≤À (p:ℝ):=Ö (by linarith);calc(k:ℝ)*À (p:ℝ)*(1/(p:ℝ)^k)≤(2*(2:ℝ)^k)*À (p:ℝ)*(1/(p:ℝ)^k):=by gcongr
   _=(2*À (p:ℝ))*(2/(p:ℝ))^k:=by rw[kO];ring) (fun p hp=>by
   have h:=(cU p (ϱ p hp) (i3 p hp) (fun _=>1) rfl (fun _=>by simp) 1 (by simp)).1;have ũ:(∑' k:ℕ,((1/((p^k:ℕ):ℝ):ℝ):ℂ))=∑' k:ℕ,(1:ℂ)*((p:ℝ):ℂ)^(-(k:ℂ)*1):=by refine ό fun k=>?_;rw[ĳ,Ō,Complex.cpow_neg,Complex.cpow_natCast];push_cast;rw[ϴ]
   rw[ũ];exact u'.1 (by linarith));have eK:ï (fun n:ℕ=>if Í cC n then(À (n:ℝ))^2/(n:ℝ)else 0)∧(∑' n:ℕ,if Í cC n then(À (n:ℝ))^2/(n:ℝ)else 0)≤64*Â 24*(À x)^3:=by
   suffices∀Q:Ŭ ℕ,(∀p∈Q,Ê p∧5≤p)→ï (fun n:ℕ=>if Í Q n then(1:ℝ)/(n:ℝ)else 0)∧ï (fun n:ℕ=>if Í Q n then À (n:ℝ)/(n:ℝ)else 0)∧ï (fun n:ℕ=>if Í Q n then(À (n:ℝ))^2/(n:ℝ)else 0)∧(∑' n:ℕ,if Í Q n then(1:ℝ)/(n:ℝ)else 0)=∏p∈Q,(1-1/(p:ℝ))⁻¹∧(∑' n:ℕ,if Í Q n then À (n:ℝ)/(n:ℝ)else 0)≤(∏p∈Q,(1-1/(p:ℝ))⁻¹)*∑p∈Q,2*À (p:ℝ)/(p:ℝ)∧(∑' n:ℕ,if Í Q n then(À (n:ℝ))^2/(n:ℝ)else 0)≤(∏p∈Q,(1-1/(p:ℝ))⁻¹)*((∑p∈Q,2*À (p:ℝ)/(p:ℝ))^2+∑p∈Q,4*(À (p:ℝ))^2/(p:ℝ))by
    rcases this cC (fun p hp=>⟨ϱ p hp,i3 p hp⟩)with⟨_,_,BX,uM,_,z6⟩;refine⟨BX,z6.trans ?_⟩;have g':∏p∈cC,(1-1/(p:ℝ))⁻¹≤Â 24*À x:=by rw[←uM];exact uO
    have hS1:∑p∈cC,2*À (p:ℝ)/(p:ℝ)≤4*À x:=by
     have ő:cC⊆(Á 1 ⌊x⌋₊).filter Ê:=fun p hp=>by simp only[cC,Ã,Ä]at hp⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
     have h1:∑p∈cC,À (p:ℝ)/(p:ℝ)≤À x+4:=by refine(Ë ő (fun p hp _=>by have:0≤À (p:ℝ):=Ö (by exact_mod_cast(Ã.mp hp).2.one_le);positivity)).trans ((ť ⌊x⌋₊ (by omega)).trans ?_);linarith[Ï (by exact_mod_cast(by omega:0<⌊x⌋₊)) (í ft.le)]
     have bf:∑p∈cC,2*À (p:ℝ)/(p:ℝ)=2*∑p∈cC,À (p:ℝ)/(p:ℝ):=by rw[Þ];refine Ì rfl fun p _=>by ring
     rw[bf];linarith
    have hS2:∑p∈cC,4*(À (p:ℝ))^2/(p:ℝ)≤8*(À x)^2:=by
     calc
     ∑p∈cC,4*(À (p:ℝ))^2/(p:ℝ)≤∑p∈cC,(2*À x)*(2*À (p:ℝ)/(p:ℝ)):=by
      refine Ð fun p hp=>?_;have ö:=ϱ p hp;have eJ:0≤À (p:ℝ):=Ö (by exact_mod_cast ö.one_le);have oC:À (p:ℝ)≤À x:=Ï (by exact_mod_cast ö.pos) ((Ņ.2 (Ä.mp (Ã.mp hp).1).2).trans (í ft.le));have bf:(2*À x)*(2*À (p:ℝ)/(p:ℝ))=4*À x*À (p:ℝ)/(p:ℝ):=by ring
      have qJ:4*(À (p:ℝ))^2/(p:ℝ)=4*À (p:ℝ)*À (p:ℝ)/(p:ℝ):=by ring
      rw[bf,qJ];gcongr
     _=(2*À x)*∑p∈cC,2*À (p:ℝ)/(p:ℝ):=by rw[←Þ]
     _≤(2*À x)*(4*À x):=Ç hS1 (by linarith)
     _=8*(À x)^2:=by ring
    have vP:0≤(∑p∈cC,2*À (p:ℝ)/(p:ℝ))^2+∑p∈cC,4*(À (p:ℝ))^2/(p:ℝ):=AX (Ĉ _) (ó fun p hp=>by have:0≤À (p:ℝ):=Ö (by exact_mod_cast(ϱ p hp).one_le);positivity);have qi:0≤∑p∈cC,2*À (p:ℝ)/(p:ℝ):=ó fun p hp=>by have:0≤À (p:ℝ):=Ö (by exact_mod_cast(ϱ p hp).one_le);positivity
    have tA:(∑p∈cC,2*À (p:ℝ)/(p:ℝ))^2≤(4*À x)^2:=au (by linarith) hS1;calc(∏p∈cC,(1-1/(p:ℝ))⁻¹)*((∑p∈cC,2*À (p:ℝ)/(p:ℝ))^2+∑p∈cC,4*(À (p:ℝ))^2/(p:ℝ))≤(Â 24*À x)*(24*(À x)^2):=Ĝ g' (by linarith) vP (by positivity)
    _=24*Â 24*(À x)^3:=by ring
    _≤64*Â 24*(À x)^3:=by
     have:0≤Â 24*(À x)^3:=by positivity
     nlinarith
   intro Q hQ;induction Q using ao with
   |empty=>
    have h0:(fun n:ℕ=>if Í ∅ n then(1:ℝ)/(n:ℝ)else 0)=fun n=>if n=1 then 1 else 0:=by
     funext n;by_cases hn:Í ∅ n;·rw[Ġ]at hn;subst hn;simp[Ġ]
     ·simp[hn,(Ġ n).not.1 hn]
    have h1:(fun n:ℕ=>if Í ∅ n then À (n:ℝ)/(n:ℝ)else 0)=fun _=>0:=by
     funext n;by_cases hn:Í ∅ n;·rw[Ġ]at hn;subst hn;simp[Ġ]
     ·simp[hn]
    have h2:(fun n:ℕ=>if Í ∅ n then(À (n:ℝ))^2/(n:ℝ)else 0)=fun _=>0:=by
     funext n;by_cases hn:Í ∅ n;·rw[Ġ]at hn;subst hn;simp[Ġ]
     ·simp[hn]
    rw[h0,h1,h2];refine⟨gq (s:={1}) (fun n hn=>by simp[ϓ.not.1 hn]),Jc,Jc,by simp,by simp,by simp⟩
   |insert p Q bg ih=>
    rcases hQ p (ę p Q)with⟨ö,xC⟩;have tY:(5:ℝ)≤(p:ℝ):=by exact_mod_cast xC
    have ý:(0:ℝ)<(p:ℝ):=by linarith
    have eJ:0≤À (p:ℝ):=Ö (by linarith);rcases ih (fun q hq=>hQ q (ø hq))with⟨FH,sK,BX,uM,Dz,z6⟩;have nb:ï (fun k:ℕ=>(1/(p:ℝ))^k):=ē (by positivity) (by rw[ř ý];linarith);have m6:∑' k:ℕ,(1/(p:ℝ))^k=(1-1/(p:ℝ))⁻¹:=Γ (by positivity) (by rw[ř ý];linarith);have lb:ï (fun k:ℕ=>((k:ℝ)^2)*(1/(p:ℝ))^k):=by
     have r1:ï (fun k:ℕ=>(4:ℝ)*(2/(p:ℝ))^k):=(ē (by positivity) (by rw[ř ý];linarith)).mul_left _;refine r1.of_nonneg_of_le (fun _=>by positivity) fun k=>?_;have uf:(k:ℝ)^2≤4*(2:ℝ)^k:=by
      have nr:k^2≤4*2^k:=by
       induction k with
       |zero=>norm_num
       |succ m ih=>
        by_cases hm:m≤2;·interval_cases m<;>norm_num
        ·rw[ql 2 m];have kc:=e3 (n:=m);have gQ:(m+1)^2=m^2+2*m+1:=by ring
         omega
      exact_mod_cast nr
     calc(k:ℝ)^2*(1/(p:ℝ))^k≤(4*(2:ℝ)^k)*(1/(p:ℝ))^k:=by gcongr
     _=4*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[aP];ring
     _=4*(2/(p:ℝ))^k:=by congr 2;ring
    have lc:ï (fun k:ℕ=>(k:ℝ)*(1/(p:ℝ))^k):=lb.of_nonneg_of_le (fun _=>by positivity) fun k=>by
     by_cases hk:k=0;·subst hk;simp
     ·have iY:(1:ℝ)≤(k:ℝ):=by exact_mod_cast(by omega:1≤k)
      have bV:(k:ℝ)≤(k:ℝ)^2:=by nlinarith
      exact Ñ bV (by positivity)
    have qC:∑' k:ℕ,(k:ℝ)*(1/(p:ℝ))^k≤(1-1/(p:ℝ))⁻¹*(2/(p:ℝ)):=by
     rw[lc.tsum_eq_zero_add,((ku 1).2 lc).tsum_eq_zero_add];simp only[BA,ϸ,iH,Ţ,ĳ,mo];have kC:=(dS (p:ℝ) tY).2;have pD:(∑' k:ℕ,((k+1+1:ℕ):ℝ)*(1/(p:ℝ))^(k+1+1))≤4/(p:ℝ)^2:=by simpa only[kP]using kC
     have ug:(1:ℝ)≤(1-1/(p:ℝ))⁻¹:=(Jd (by rw[sub_pos,ř ý];linarith)).2 (by linarith[show(0:ℝ)≤1/(p:ℝ)by positivity]);have Lv:4/(p:ℝ)^2≤1/(p:ℝ):=by rw[Ŗ (ia ý) ý];nlinarith
     have:1/(p:ℝ)+4/(p:ℝ)^2≤2/(p:ℝ):=by linarith[show 2/(p:ℝ)=1/(p:ℝ)+1/(p:ℝ)by ring]
     nlinarith[show(0:ℝ)≤2/(p:ℝ)by positivity]
    have vH:∑' k:ℕ,(k:ℝ)^2*(1/(p:ℝ))^k≤(1-1/(p:ℝ))⁻¹*(4/(p:ℝ)):=by
     rw[lb.tsum_eq_zero_add,((ku 1).2 lb).tsum_eq_zero_add];simp only[BA,zero_pow (by norm_num:2≠0),ϸ,iH,Ţ,Bt,ĳ,mo];have yy:∑' k:ℕ,((k+2:ℕ):ℝ)^2*(1/(p:ℝ))^(k+2)≤3/(p:ℝ):=by
      have jL:2/(p:ℝ)<1:=by rw[ř ý];linarith
      have r1:ï (fun k:ℕ=>(5/(p:ℝ)^2)*(2/(p:ℝ))^k):=(ē (by positivity) jL).mul_left _;have bV:∀k:ℕ,((k+2:ℕ):ℝ)^2*(1/(p:ℝ))^(k+2)≤(5/(p:ℝ)^2)*(2/(p:ℝ))^k:=fun k=>by
       have nr:(k+2)^2≤5*2^k:=by
        induction k with
        |zero=>norm_num
        |succ m ih=>
         by_cases hm:m≤2;·interval_cases m<;>norm_num
         ·rw[ql 2 m];have kc:=e3 (n:=m);have gQ:(m+1+2)^2=(m+2)^2+2*m+5:=by ring
          omega
       have uf:((k+2:ℕ):ℝ)^2≤5*(2:ℝ)^k:=by exact_mod_cast nr
       have d6:(1/(p:ℝ))^(k+2)=(1/(p:ℝ)^2)*(1/(p:ℝ))^k:=by rw[mq,Ň];ring
       rw[d6];calc((k+2:ℕ):ℝ)^2*((1/(p:ℝ)^2)*(1/(p:ℝ))^k)≤(5*(2:ℝ)^k)*((1/(p:ℝ)^2)*(1/(p:ℝ))^k):=by gcongr
       _=(5/(p:ℝ)^2)*((2:ℝ)*(1/(p:ℝ)))^k:=by rw[aP];ring
       _=(5/(p:ℝ)^2)*(2/(p:ℝ))^k:=by congr 2;ring
      have pz:ï (fun k:ℕ=>((k+2:ℕ):ℝ)^2*(1/(p:ℝ))^(k+2)):=r1.of_nonneg_of_le (fun _=>by positivity) bV;calc∑' k:ℕ,((k+2:ℕ):ℝ)^2*(1/(p:ℝ))^(k+2)≤∑' k:ℕ,(5/(p:ℝ)^2)*(2/(p:ℝ))^k:=pz.tsum_le_tsum bV r1
      _=(5/(p:ℝ)^2)*(1-2/(p:ℝ))⁻¹:=by rw[η,Γ (by positivity) jL]
      _≤(5/(p:ℝ)^2)*2:=by
       have fu:(1-2/(p:ℝ))⁻¹≤2:=by
        have:2/(p:ℝ)≤2/5:=by rw[Ŗ ý (by norm_num)];linarith
        rw[ky (by linarith) (by norm_num)];linarith
       exact Ç fu (by positivity)
      _=10/(p:ℝ)^2:=by ring
      _≤3/(p:ℝ):=by rw[Ŗ (ia ý) ý];nlinarith
     have ug:(1:ℝ)≤(1-1/(p:ℝ))⁻¹:=(Jd (by rw[sub_pos,ř ý];linarith)).2 (by linarith[show(0:ℝ)≤1/(p:ℝ)by positivity]);have pD:(∑' k:ℕ,((k+1+1:ℕ):ℝ)^2*(1/(p:ℝ))^(k+1+1))≤3/(p:ℝ):=by simpa only[kP]using yy
     nlinarith[show 1/(p:ℝ)+3/(p:ℝ)=4/(p:ℝ)by ring,show(0:ℝ)≤4/(p:ℝ)by positivity]
    let e:ℕ→ℕ×ℕ:=fun n=>(n.factorization p,n/p^(n.factorization p));have lH:eB e:=by intro m1 m0 ũ;simp only[e,mx]at ũ;rw[←ÿ (ł m1 p),←ÿ (ł m0 p),ũ.2,ũ.1]
    have eM:∀n:ℕ,Í (insert p Q) n→Í Q (n/p^(n.factorization p))∧p^(n.factorization p)*(n/p^(n.factorization p))=n:=by
     intro n hn;have hU:n≠0:=Ù.1 hn.1;have c0:p^(n.factorization p)∣n:=ł n p;have ů:p^(n.factorization p)*(n/p^(n.factorization p))=n:=ÿ c0;have gD:1≤n/p^(n.factorization p):=cv (Ī hn.1 c0) (Ŋ ö.pos _);have dU:¬p∣n/p^(n.factorization p):=i_ ö hU;refine⟨⟨gD,fun q hq=>?_⟩,ů⟩;have Ϻ:=Ú hq;have zT:n/p^n.factorization p∣n:=⟨p^n.factorization p,by rw[Ş];exact ů.symm⟩;have zS:q∣n:=(ò hq).trans zT;have lv:=hn.2 q (è.2 ⟨Ϻ,zS,hU⟩);rcases â.1 lv with rfl|JI;·exact absurd (ò hq) dU
     ·exact JI
    have mI:∀(f:ℕ→ℝ)(g:ℕ→ℝ),(∀k,0≤f k)→(∀m,0≤g m)→ï f→ï (fun m=>if Í Q m then g m else 0)→ï (fun n:ℕ=>if Í (insert p Q) n then f (n.factorization p)*g (n/p^(n.factorization p))else 0)∧(∑' n:ℕ,if Í (insert p Q) n then f (n.factorization p)*g (n/p^(n.factorization p))else 0)=(∑' k:ℕ,f k)*(∑' m:ℕ,if Í Q m then g m else 0):=by
     intro f g ur uo Dh C3;have qM:ï (fun km:ℕ×ℕ=>f km.1*(if Í Q km.2 then g km.2 else 0)):=Dh.mul_of_nonneg C3 (fun k=>ur k) (fun m=>by dsimp only;split_ifs<;>[exact uo m;exact aA]);have yJ:ï (fun n:ℕ=>if Í (insert p Q) n then f (n.factorization p)*g (n/p^(n.factorization p))else 0):=by
      refine(qM.comp_injective lH).of_nonneg_of_le (fun n=>by split_ifs<;>[exact š (ur _) (uo _);exact aA]) fun n=>?_;by_cases hn:Í (insert p Q) n;·rcases eM n hn with⟨γ,_⟩;simp[e,hn,γ]
      ·simp only[bd,e,ĭ hn];split_ifs<;>[exact š (ur _) (uo _);simp]
     refine⟨yJ,?_⟩;rw[c6 Dh C3 qM];refine Ϣ (fun km=>p^km.1.1*km.1.2) ?_ ?_ ?_
     ·rintro⟨⟨fb,m₁⟩,ay⟩⟨⟨gO,m₂⟩,h₂⟩ũ;have b8:Í Q m₁:=by by_contra h;simp[h]at ay
      have b7:Í Q m₂:=by by_contra h;simp[h]at h₂
      have hO:¬p∣m₁:=fun h=>bg (b8.2 p (è.2 ⟨ö,h,Ù.1 b8.1⟩));have hH:¬p∣m₂:=fun h=>bg (b7.2 p (è.2 ⟨ö,h,Ù.1 b7.1⟩));dsimp only at ũ;have gE:fb=gO:=by
       have ki:(p^fb*m₁).factorization p=fb:=by rw[Ũ (Ŋ ö.pos _).ne' (Ù.1 b8.1),ϝ,ö.factorization_pow,ŋ,Ď hO,ϫ]
       have Bg:(p^gO*m₂).factorization p=gO:=by rw[Ũ (Ŋ ö.pos _).ne' (Ù.1 b7.1),ϝ,ö.factorization_pow,ŋ,Ď hH,ϫ]
       rw[←ki,←Bg,ũ]
      exact Subtype.ext (Prod.ext gE (ο (Ŋ ö.pos fb) (gE▸ũ)))
     ·intro n hn;simp only[ċ,dP,c1]at hn;have oy:Í (insert p Q) n:=by by_contra h;exact hn (fun h'=>absurd h' h)
      rcases eM n oy with⟨γ,ů⟩;refine⟨⟨(n.factorization p,n/p^(n.factorization p)),?_⟩,ů⟩;simp only[ċ,dP,ğ γ];intro eH;exact hn (fun _=>eH)
     ·rintro⟨⟨k,m⟩,Bd⟩;have γ:Í Q m:=by by_contra h;simp[h]at Bd
      have dU:¬p∣m:=fun h=>bg (γ.2 p (è.2 ⟨ö,h,Ù.1 γ.1⟩));have ly:Í (insert p Q) (p^k*m):=by
       refine⟨ab (Ŋ ö.pos k) γ.1,fun q hq=>?_⟩;have Ϻ:=Ú hq;rcases Ϻ.dvd_mul.1 (ò hq)with h1|h2;·exact ę p Q|>fun h=>by rwa[(Ģ Ϻ ö).1 (Ϻ.dvd_of_dvd_pow h1)]
       ·exact ø (γ.2 q (è.2 ⟨Ϻ,h2,Ù.1 γ.1⟩))
      have hZ:(p^k*m).factorization p=k:=by rw[Ũ (Ŋ ö.pos _).ne' (Ù.1 γ.1),ϝ,ö.factorization_pow,ŋ,Ď dU,ϫ]
      have lI:p^k*m/p^k=m:=Ϛ m (Ŋ ö.pos k);simp only[ğ γ,ğ ly,hZ,lI]
    have Ja:=mI (fun k=>(1/(p:ℝ))^k) (fun m=>(1:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun _=>by positivity) nb FH;have HP:=mI (fun k=>(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k) (fun m=>(1:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun _=>by positivity) (by simpa[ķ]using lc.mul_left (À (p:ℝ))|>.congr fun k=>by ring) FH;have HR:=mI (fun k=>(1/(p:ℝ))^k) (fun m=>À (m:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun m=>by
     by_cases hm:m=0;·subst hm;simp
     ·have:0≤À (m:ℝ):=Ö (by exact_mod_cast(by omega:1≤ m));positivity) nb sK;have Bq:=mI (fun k=>((k:ℝ)*À (p:ℝ))^2*(1/(p:ℝ))^k) (fun m=>(1:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun _=>by positivity) (by simpa[aP,ķ]using lb.mul_left ((À (p:ℝ))^2)|>.congr fun k=>by ring) FH;have Fb:=mI (fun k=>2*(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k) (fun m=>À (m:ℝ)/(m:ℝ)) (fun _=>by positivity) (fun m=>by
     by_cases hm:m=0;·subst hm;simp
     ·have:0≤À (m:ℝ):=Ö (by exact_mod_cast(by omega:1≤ m));positivity) (by simpa[ķ]using lc.mul_left (2*À (p:ℝ))|>.congr fun k=>by ring) sK;have HQ:=mI (fun k=>(1/(p:ℝ))^k) (fun m=>(À (m:ℝ))^2/(m:ℝ)) (fun _=>by positivity) (fun _=>by positivity) nb BX;have C8:(fun n:ℕ=>if Í (insert p Q) n then(1:ℝ)/(n:ℝ)else 0)=fun n=>if Í (insert p Q) n then(1/(p:ℝ))^(n.factorization p)*((1:ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0:=by
     funext n;split_ifs with hn
     ·rcases eM n hn with⟨_,ů⟩;conv_lhs=>rw[←ů]
      rw[ź,Ĺ,Ň];ring
     ·rfl
    have C7:(fun n:ℕ=>if Í (insert p Q) n then À (n:ℝ)/(n:ℝ)else 0)=fun n=>(if Í (insert p Q) n then(n.factorization p:ℝ)*À (p:ℝ)*(1/(p:ℝ))^(n.factorization p)*((1:ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0)+(if Í (insert p Q) n then(1/(p:ℝ))^(n.factorization p)*(À ((n/p^(n.factorization p):ℕ):ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0):=by
     funext n;split_ifs with hn
     ·rcases eM n hn with⟨γ,ů⟩;conv_lhs=>rw[←ů]
      rw[ź,Χ (by positivity) (by exact_mod_cast(Ù.1 γ.1)),Ĺ,ı,Ň];ring
     ·simp
    have C6:(fun n:ℕ=>if Í (insert p Q) n then(À (n:ℝ))^2/(n:ℝ)else 0)=fun n=>(if Í (insert p Q) n then((n.factorization p:ℝ)*À (p:ℝ))^2*(1/(p:ℝ))^(n.factorization p)*((1:ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0)+(if Í (insert p Q) n then 2*(n.factorization p:ℝ)*À (p:ℝ)*(1/(p:ℝ))^(n.factorization p)*(À ((n/p^(n.factorization p):ℕ):ℝ)/((n/p^(n.factorization p):ℕ):ℝ))else 0)+(if Í (insert p Q) n then(1/(p:ℝ))^(n.factorization p)*((À ((n/p^(n.factorization p):ℕ):ℝ))^2/((n/p^(n.factorization p):ℕ):ℝ))else 0):=by
     funext n;split_ifs with hn
     ·rcases eM n hn with⟨γ,ů⟩;conv_lhs=>rw[←ů]
      rw[ź,Χ (by positivity) (by exact_mod_cast(Ù.1 γ.1)),Ĺ,ı,Ň];ring
     ·simp
    have v1:ï (fun n:ℕ=>if Í (insert p Q) n then(1:ℝ)/(n:ℝ)else 0):=C8▸Ja.1;have v0:ï (fun n:ℕ=>if Í (insert p Q) n then À (n:ℝ)/(n:ℝ)else 0):=C7▸(HP.1.add HR.1);have vZ:ï (fun n:ℕ=>if Í (insert p Q) n then(À (n:ℝ))^2/(n:ℝ)else 0):=C6▸((Bq.1.add Fb.1).add HQ.1);have ot:0≤∏q∈Q,(1-1/(q:ℝ))⁻¹:=cX fun q hq=>by
     have Lf:(5:ℝ)≤(q:ℝ):=by exact_mod_cast(hQ q (ø hq)).2
     have:1/(q:ℝ)<1:=by rw[ř (by linarith)];linarith
     exact qr.2 (by linarith)
    have oK:0≤(1-1/(p:ℝ))⁻¹:=qr.2 (by linarith[show 1/(p:ℝ)<1 by rw[ř ý];linarith]);have G_:0≤∑q∈Q,2*À (q:ℝ)/(q:ℝ):=ó fun q hq=>by have:0≤À (q:ℝ):=Ö (by exact_mod_cast(hQ q (ø hq)).1.one_le);positivity
    refine⟨v1,v0,vZ,?_,?_,?_⟩;·rw[C8,Ja.2,m6,uM,Ŵ bg]
    ·rw[C7,c7 HP.1 HR.1,HP.2,HR.2,m6,uM,Ŵ bg,å bg];have AS:(∑' k:ℕ,(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k)≤(1-1/(p:ℝ))⁻¹*(2*À (p:ℝ)/(p:ℝ)):=by
      have bf:(fun k:ℕ=>(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k)=fun k:ℕ=>À (p:ℝ)*((k:ℝ)*(1/(p:ℝ))^k):=by funext k;ring
      rw[bf,η];calc À (p:ℝ)*∑' k:ℕ,(k:ℝ)*(1/(p:ℝ))^k≤À (p:ℝ)*((1-1/(p:ℝ))⁻¹*(2/(p:ℝ))):=Ç qC eJ
      _=(1-1/(p:ℝ))⁻¹*(2*À (p:ℝ)/(p:ℝ)):=by ring
     nlinarith[Ñ AS ot,Ç Dz oK]
    ·rw[C6,c7 (Bq.1.add Fb.1) HQ.1,c7 Bq.1 Fb.1,Bq.2,Fb.2,HQ.2,m6,uM,Ŵ bg,å bg,å bg];have AO:(∑' k:ℕ,((k:ℝ)*À (p:ℝ))^2*(1/(p:ℝ))^k)≤(1-1/(p:ℝ))⁻¹*(4*(À (p:ℝ))^2/(p:ℝ)):=by
      have bf:(fun k:ℕ=>((k:ℝ)*À (p:ℝ))^2*(1/(p:ℝ))^k)=fun k:ℕ=>(À (p:ℝ))^2*((k:ℝ)^2*(1/(p:ℝ))^k):=by funext k;ring
      rw[bf,η];calc(À (p:ℝ))^2*∑' k:ℕ,(k:ℝ)^2*(1/(p:ℝ))^k≤(À (p:ℝ))^2*((1-1/(p:ℝ))⁻¹*(4/(p:ℝ))):=Ç vH (Ĉ _)
      _=(1-1/(p:ℝ))⁻¹*(4*(À (p:ℝ))^2/(p:ℝ)):=by ring
     have AR:(∑' k:ℕ,2*(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k)≤(1-1/(p:ℝ))⁻¹*(2*(2*À (p:ℝ)/(p:ℝ))):=by
      have bf:(fun k:ℕ=>2*(k:ℝ)*À (p:ℝ)*(1/(p:ℝ))^k)=fun k:ℕ=>(2*À (p:ℝ))*((k:ℝ)*(1/(p:ℝ))^k):=by funext k;ring
      rw[bf,η];calc(2*À (p:ℝ))*∑' k:ℕ,(k:ℝ)*(1/(p:ℝ))^k≤(2*À (p:ℝ))*((1-1/(p:ℝ))⁻¹*(2/(p:ℝ))):=Ç qC (by positivity)
      _=(1-1/(p:ℝ))⁻¹*(2*(2*À (p:ℝ)/(p:ℝ))):=by ring
     have Ew:=Ñ AO ot;have Ex:=Ĝ AR Dz (dO fun m=>by
      split_ifs with hm;·have:0≤À (m:ℝ):=Ö (by exact_mod_cast hm.1);positivity
      ·exact aA) (by positivity);have Ey:=Ç z6 oK;have wK:(2*À (p:ℝ)/(p:ℝ)+∑q∈Q,2*À (q:ℝ)/(q:ℝ))^2=(2*À (p:ℝ)/(p:ℝ))^2+2*(2*À (p:ℝ)/(p:ℝ))*(∑q∈Q,2*À (q:ℝ)/(q:ℝ))+(∑q∈Q,2*À (q:ℝ)/(q:ℝ))^2:=by ring
     rw[wK];have ty:0≤(1-1/(p:ℝ))⁻¹*(∏q∈Q,(1-1/(q:ℝ))⁻¹)*(2*À (p:ℝ)/(p:ℝ))^2:=by positivity
     nlinarith
  have g_:∀n:ℕ,(if Í cC n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0)≤ if Í cC n then(À (n:ℝ))^2/(n:ℝ)else 0:=fun n=>by
   split_ifs with hn
   ·have aI:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn.1
    refine Ļ (Ĉ _) (by positivity) ?_;calc(n:ℝ)=(n:ℝ)^(1:ℝ):=(cW _).symm
    _≤(n:ℝ)^(1+2*α):=ê aI (by linarith)
   ·exact aA
  have om:ï (fun n:ℕ=>if Í cC n then(À (n:ℝ))^2/(n:ℝ)^(1+2*α)else 0):=eK.1.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) g_;exact⟨om,(om.tsum_le_tsum g_ eK.1).trans eK.2⟩
lemma e_:ï (fun n:ℕ=>if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0)∧(∑' n:ℕ,if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0)≤64:=by
 rcases ŷ (1/2) (by norm_num) (by norm_num)with⟨hs,bV⟩;have g_:∀n:ℕ,(if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0)≤16*(if 1≤n then(n:ℝ)^(-(1+(1/2:ℝ)))else 0):=fun n=>by
  split_ifs with hn
  ·have þ:(0:ℝ)<(n:ℝ):=by positivity
   have h1:(1/4:ℝ)*À (n:ℝ)≤(n:ℝ)^(1/4:ℝ):=by rw[ė þ];linarith[Õ (À (n:ℝ)*(1/4))]
   have gQ:(À (n:ℝ))^2≤16*(n:ℝ)^(1/2:ℝ):=by
    have BY:((n:ℝ)^(1/4:ℝ))^2=(n:ℝ)^(1/2:ℝ):=by rw[sq,←Į þ];norm_num
    have h2:((1/4:ℝ)*À (n:ℝ))^2≤((n:ℝ)^(1/4:ℝ))^2:=au (by linarith[ü þ (1/4:ℝ),Ö (by exact_mod_cast hn:(1:ℝ)≤n)]) h1;rw[BY]at h2;nlinarith
   have lI:(n:ℝ)^(1/2:ℝ)/((n:ℝ)^2)=(n:ℝ)^(-(1+(1/2:ℝ))):=by rw[show((n:ℝ)^2)=(n:ℝ)^(2:ℝ)by norm_num,←A0 þ];congr 1;norm_num
   calc(À (n:ℝ))^2/((n:ℝ)^2)≤(16*(n:ℝ)^(1/2:ℝ))/((n:ℝ)^2):=by gcongr
   _=16*((n:ℝ)^(1/2:ℝ)/((n:ℝ)^2)):=by ring
   _=16*(n:ℝ)^(-(1+(1/2:ℝ))):=by rw[lI]
  ·simp
 have BW:ï (fun n:ℕ=>if 1≤n then(À (n:ℝ))^2/((n:ℝ)^2)else 0):=(hs.mul_left 16).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) g_;refine⟨BW,(BW.tsum_le_tsum g_ (hs.mul_left 16)).trans ?_⟩;rw[η];linarith
lemma eN(x α:ℝ)(hx:Â 16≤x)(cf:0<α)(n_:α≤1)(g:ℕ→ℂ)(ar:∀n,‖g n‖≤1)(C2:∀n,¬Í ((Á 5 ⌊x⌋₊).filter Ê) n→ g n=0):∫u in Ioi (0:ℝ),‖∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)≤4200*min (À x) (1/α):=by
 have ft:0<x:=à (Ô 16) hx;have t5:16≤À x:=by have:=Ï (Ô 16) hx;rwa[ì]at this
 have Gk:1≤ min (À x) (1/α):=qq (by linarith) ((cM cf).2 n_);set cC:=(Á 5 ⌊x⌋₊).filter Ê;have g_:∀u:ℝ,0<u→‖∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖≤4*min x (Â u)+8*u*Â (u/2):=by
  intro u hu;set N:=⌊Â u⌋₊;have bT:‖∑n∈Á 1 N,g n*(Λ n:ℂ)‖≤(∑p∈(Á 1 (min ⌊x⌋₊ N)).filter Ê,À (p:ℝ))+(∑d∈(Á 1 N).filter (fun d=>gz d∧¬Ê d),Λ d):=by
   have h1:‖∑n∈Á 1 N,g n*(Λ n:ℂ)‖≤∑n∈(Á 1 N).filter (fun n=>Í cC n),Λ n:=by
    have C':∑n∈Á 1 N,g n*(Λ n:ℂ)=∑n∈(Á 1 N).filter (fun n=>Í cC n),g n*(Λ n:ℂ):=by
     rw[Ě];refine Ì rfl fun n _=>?_;split_ifs with hs;·rfl
     ·simp[C2 n hs]
    rw[C'];refine(ĩ _ _).trans (Ð fun n _=>?_);rw[ä,Ø,Î û];calc‖g n‖*Λ n≤1*Λ n:=Ñ (ar n) û
    _=Λ n:=ĳ _
   refine h1.trans ?_;rw[←an ((Á 1 N).filter (fun n=>Í cC n)) Ê];refine ώ ?_ ?_
   ·have ő:((Á 1 N).filter (fun n=>Í cC n)).filter Ê⊆(Á 1 (min ⌊x⌋₊ N)).filter Ê:=by intro p hp;simp only[Ã,Ä]at hp⊢;have ho:p∈cC:=hp.1.2.2 p (è.2 ⟨hp.2,K2,hp.2.ne_zero⟩);have y3:p≤⌊x⌋₊:=(Ä.mp (Ã.mp ho).1).2;exact⟨⟨hp.1.1.1,qq y3 hp.1.1.2⟩,hp.2⟩
    calc∑p∈((Á 1 N).filter (fun n=>Í cC n)).filter Ê,Λ p=∑p∈((Á 1 N).filter (fun n=>Í cC n)).filter Ê,À (p:ℝ):=Ì rfl fun p hp=>ņ (Ã.mp hp).2
    _≤∑p∈(Á 1 (min ⌊x⌋₊ N)).filter Ê,À (p:ℝ):=Ë ő (fun p hp _=>Ö (by exact_mod_cast(Ã.mp hp).2.one_le))
   ·have zG:∑d∈((Á 1 N).filter (fun n=>Í cC n)).filter (fun n=>¬Ê n),Λ d=∑d∈(((Á 1 N).filter (fun n=>Í cC n)).filter (fun n=>¬Ê n)).filter gz,Λ d:=by
     symm;rw[Ě];refine Ì rfl fun d _=>?_;split_ifs with hh;·rfl
     ·exact(vv.2 hh).symm
    rw[zG];refine Ë ?_ (fun _ _ _=>û);intro d hd;simp only[Ã]at hd⊢;exact⟨hd.1.1.1,hd.2,hd.1.2⟩
  have FT:∑p∈(Á 1 (min ⌊x⌋₊ N)).filter Ê,À (p:ℝ)≤4*min x (Â u):=by
   calc∑p∈(Á 1 (min ⌊x⌋₊ N)).filter Ê,À (p:ℝ)≤4*((min ⌊x⌋₊ N:ℕ):ℝ):=Ξ _
   _≤4*min x (Â u):=by gcongr;rw[Nat.cast_min];exact qq ((xl _ _).trans (í ft.le)) ((mu _ _).trans (í (Ô u).le))
  have FU:∑d∈(Á 1 N).filter (fun d=>gz d∧¬Ê d),Λ d≤8*u*Â (u/2):=by
   set M:=⌊Â (u/2)⌋₊;have dV:∀{q k:ℕ},Ê q→0<k→(q^k).minFac=q:=fun{q k}hq hk=>by have zA:q^k≠1:=(Nat.one_lt_pow hk.ne' hq.one_lt).ne';have xG:=bD zA;exact(Ģ xG hq).1 (xG.dvd_of_dvd_pow (Ϗ _))
   have zH:=Finset.sum_fiberwise_of_maps_to (s:=(Á 1 N).filter (fun d=>gz d∧¬Ê d)) (t:=(Á 1 M).filter Ê) (g:=fz) (fun d hd=>by
    simp only[Ã,Ä]at hd⊢;rcases(dK d).1 hd.2.1 with⟨q,k,hq,b_,rfl⟩;have Gi:(q^k).minFac=q:=dV hq b_;rw[Gi];have uf:2≤k:=by
     by_contra kc;have iY:k=1:=by omega
     subst iY;simp only[mo]at hd;exact hd.2.2 hq
    have JF:(q:ℝ)^2≤Â u:=by
     have h1:q^2≤q^k:=bb hq.pos uf;have h2:((q^2:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast(h1.trans hd.1.2)
     push_cast at h2;exact h2.trans (í (Ô u).le)
    have B8:(q:ℝ)≤Â (u/2):=by
     have gQ:(Â (u/2))^2=Â u:=by rw[sq,←ñ];congr 1;ring
     nlinarith[Ô (u/2)]
    exact⟨⟨hq.pos,į B8⟩,hq⟩) Λ;rw[←zH];have wD:∀p∈(Á 1 M).filter Ê,∑d∈((Á 1 N).filter (fun d=>gz d∧¬Ê d)).filter (fun d=>d.minFac=p),Λ d≤(2*u)*À (p:ℝ):=by
    intro p hp;have ö:=(Ã.mp hp).2;set Fp:=((Á 1 N).filter (fun d=>gz d∧¬Ê d)).filter (fun d=>d.minFac=p);have bJ:(Fp.card:ℝ)≤2*u:=by
     have ul:xo (fun d=>d.factorization p) (Fp:sS ℕ):=by
      intro HT qZ HS qY ũ;rw[Ϸ]at qZ qY;simp only[Fp,Ã]at qZ qY;rcases(dK HT).1 qZ.1.2.1 with⟨Fm,fb,B3,CP,rfl⟩;rcases(dK HS).1 qY.1.2.1 with⟨Fl,gO,B2,CO,rfl⟩;have h1:Fm=p:=by rw[←qZ.2,dV B3 CP]
      have h2:Fl=p:=by rw[←qY.2,dV B2 CO]
      subst h1;subst h2;simp only[ö.factorization_pow,ŋ]at ũ;rw[ũ]
     have Cw:Fp.image (fun d=>d.factorization p)⊆Á 1 ⌊2*u⌋₊:=by
      intro k hk;rcases bn.1 hk with⟨d,hd,rfl⟩;simp only[Fp,Ã,Ä]at hd⊢;rcases(dK d).1 hd.1.2.1 with⟨q,k',hq,IF,rfl⟩;have h1:q=p:=by rw[←hd.2,dV hq IF]
      subst h1;simp only[ö.factorization_pow,ŋ];refine⟨IF,į ?_⟩;have E9:(2:ℝ)^k'≤Â u:=by have ha:2^k'≤q^k':=e0 hq.two_le k';exact(by exact_mod_cast(ha.trans hd.1.1.2):(2:ℝ)^k'≤(N:ℝ)).trans (í (Ô u).le)
      have d8:=Ï (by positivity) E9;rw[ı,ì]at d8;have dX:(1/2:ℝ)≤À 2:=by have:=Ò (by norm_num:(0:ℝ)<1/2);rw[ù (by norm_num) (by norm_num),dz]at this;linarith
      nlinarith
     have CL:Fp.card≤⌊2*u⌋₊:=by rw[←Finset.card_image_of_injOn ul];simpa using Ť Cw
     exact(Ņ.2 CL).trans (í (by linarith))
    calc
    ∑d∈Fp,Λ d=∑_d∈Fp,À (p:ℝ):=by
     refine Ì rfl fun d hd=>?_;simp only[Fp,Ã]at hd;rcases(dK d).1 hd.1.2.1 with⟨q,k,hq,hk,rfl⟩;have h1:q=p:=by rw[←hd.2,dV hq hk]
     subst h1;rw[eD hk.ne',ņ ö]
    _=(Fp.card:ℝ)*À (p:ℝ):=by rw[ĥ,ś]
    _≤(2*u)*À (p:ℝ):=Ñ bJ (Ö (by exact_mod_cast ö.one_le))
   calc∑p∈(Á 1 M).filter Ê,_≤∑p∈(Á 1 M).filter Ê,(2*u)*À (p:ℝ):=Ð wD
   _=(2*u)*∑p∈(Á 1 M).filter Ê,À (p:ℝ):=by rw[←Þ]
   _≤(2*u)*(4*(M:ℝ)):=Ç (Ξ M) (by linarith)
   _≤(2*u)*(4*Â (u/2)):=by gcongr;exact í (Ô _).le
   _=8*u*Â (u/2):=by ring
  linarith
 have tx:∀u∈Ioi (0:ℝ),‖∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)≤(if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))+2048*Â (-(1/2)*u):=by
  intro u hu;have h1:=g_ u hu;have gQ:‖∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2≤32*(min x (Â u))^2+128*u^2*Â u:=by
   have ha:(4*min x (Â u)+8*u*Â (u/2))^2≤2*(4*min x (Â u))^2+2*(8*u*Â (u/2))^2:=by nlinarith[Ĉ (4*min x (Â u)-8*u*Â (u/2))]
   have hb:(Â (u/2))^2=Â u:=by rw[sq,←ñ];congr 1;ring
   have hc:‖∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2≤(4*min x (Â u)+8*u*Â (u/2))^2:=au (by linarith[Û (∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ))]) h1;nlinarith
  have lq:32*(min x (Â u))^2*Â (-2*(1+α)*u)≤ if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u):=by
   split_ifs with bV
   ·have ns:min x (Â u)=Â u:=vb ((î.2 bV).trans (by rw[ĕ ft]));rw[ns,sq,ķ,ķ,←ñ,←ñ];have:u+(u+-2*(1+α)*u)=-2*α*u:=by ring
    rw[this]
   ·have ns:min x (Â u)=x:=xm (by have:=î.2 (i7.1 bV).le;rwa[ĕ ft]at this);rw[ns]
  have lo:128*u^2*Â u*Â (-2*(1+α)*u)≤2048*Â (-(1/2)*u):=by
   have A6:0<u:=aE.1 hu;have Jy:u/4≤Â (u/4):=by linarith[Õ (u/4)]
   have Jv:u^2≤16*Â (u/2):=by
    have Ee:(u/4)^2≤(Â (u/4))^2:=au (by linarith[Ô (u/4)]) Jy;have HJ:(Â (u/4))^2=Â (u/2):=by rw[sq,←ñ];congr 1;ring
    rw[HJ]at Ee;nlinarith
   calc 128*u^2*Â u*Â (-2*(1+α)*u)≤128*(16*Â (u/2))*Â u*Â (-2*(1+α)*u):=by gcongr
   _=2048*(Â (u/2)*Â u*Â (-2*(1+α)*u)):=by ring
   _=2048*Â (-(1/2+2*α)*u):=by rw[←ñ,←ñ];congr 2;ring
   _≤2048*Â (-(1/2)*u):=by gcongr;nlinarith[A6.le]
  nlinarith[Ñ gQ (Ô (-2*(1+α)*u)).le]
 have kg:đ (fun u:ℝ=>if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u)) (Ioi 0):=by have h1:đ (fun u:ℝ=>32*Â (-2*α*u)) (Ioc 0 (À x)):=(kB (by fun_prop));have h2:đ (fun u:ℝ=>32*x^2*Â (-2*(1+α)*u)) (Ioi (À x)):=(ak (a:=-2*(1+α)) (by linarith) (À x)).const_mul _;have bu:Ioi (0:ℝ)=Ioc 0 (À x)∪Ioi (À x):=(xn (by linarith)).symm;rw[bu];exact(h1.congr_fun (fun u hu=>by simp[hu.2]) Ĩ).union (h2.congr_fun (fun u hu=>by simp[i7.2 (aE.1 hu)]) ħ)
 have kf:đ (fun u:ℝ=>2048*Â (-(1/2)*u)) (Ioi 0):=(ak (a:=-(1/2)) (by norm_num) 0).const_mul _;have lF:đ (fun u:ℝ=>‖∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)) (Ioi 0):=by have hm:a9 (fun u:ℝ=>‖∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)):=((((Τ (fun k:ℕ=>‖∑n∈Á 1 k,g n*(Λ n:ℂ)‖^2)).comp ϛ).comp eS).mul (by fun_prop));refine(kg.add kf).mono' hm.aestronglyMeasurable ?_;filter_upwards[Β ħ]with u hu;rw[Î (by positivity)];exact tx u hu
 have If:∫u in Ioi (0:ℝ),(if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))≤48*min (À x) (1/α):=by
  have bu:Ioi (0:ℝ)=Ioc 0 (À x)∪Ioi (À x):=(xn (by linarith)).symm;have b':ϊ (Ioc 0 (À x)) (Ioi (À x)):=by rw[Ϥ];intro u h1 h2;linarith[h1.2,mem_Ioi.1 h2]
  have lE:đ (fun u:ℝ=>if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u)) (Ioc 0 (À x)∪Ioi (À x)):=by rwa[←bu]
  rw[bu,ϒ b' ħ (lE.mono_set Set.subset_union_left) (lE.mono_set Set.subset_union_right)];have ha:∫u in Ioc 0 (À x),(if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))≤32*min (À x) (1/α):=by
   rw[ð Ĩ (fun u hu=>ğ hu.2),é];have h1:∫u in Ioc 0 (À x),Â (-2*α*u)≤À x:=by
    calc∫u in Ioc 0 (À x),Â (-2*α*u)≤∫_u in Ioc 0 (À x),(1:ℝ):=Ą (kB (by fun_prop)) (Ŧ (by simp)) Ĩ fun u hu=>ϥ.2 (by nlinarith[hu.1])
    _=À x:=by rw[eh,œ,mV (by linarith)];ring
   have h2:∫u in Ioc 0 (À x),Â (-2*α*u)≤1/α:=by
    calc∫u in Ioc 0 (À x),Â (-2*α*u)≤∫u in Ioi (0:ℝ),Â (-2*α*u):=fg (ak (a:=-2*α) (by linarith) 0) (É fun _=>(Ô _).le) (É fun u hu=>hu.1)
    _=1/(2*α):=by rw[cO (a:=-2*α) (by linarith) 0];simp[bP]
    _≤1/α:=by gcongr;linarith
   exact Ç (qq h1 h2) (by norm_num)
  have hb:∫u in Ioi (À x),(if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))≤16:=by
   rw[ð ħ (fun u hu=>ĭ (i7.2 (aE.1 hu))),é,cO (a:=-2*(1+α)) (by linarith) (À x)];have wM:x^2*Â (-2*(1+α)*À x)=Â (-2*α*À x):=by
    have xu:x^2=Â (2*À x):=by
     conv_lhs=>rw[←ĕ ft]
     rw[sq,←ñ];congr 1;ring
    rw[xu,←ñ];congr 1;ring
   have bf:32*x^2*(-Â (-2*(1+α)*À x)/(-2*(1+α)))=(16/(1+α))*(x^2*Â (-2*(1+α)*À x)):=by field_simp[(by linarith:(1+α)≠0)];ring
   rw[bf,wM];have h1:16/(1+α)≤16:=nX (by norm_num) (by linarith);have h2:Â (-2*α*À x)≤1:=ϥ.2 (by nlinarith);nlinarith[Ô (-2*α*À x)]
  linarith
 have Ie:∫u in Ioi (0:ℝ),2048*Â (-(1/2)*u)=4096:=by rw[é,cO (a:=-(1/2)) (by norm_num) 0];norm_num
 have JA:∫u in Ioi (0:ℝ),‖∑n∈Á 1 ⌊Â u⌋₊,g n*(Λ n:ℂ)‖^2*Â (-2*(1+α)*u)≤(∫u in Ioi (0:ℝ),if u≤À x then 32*Â (-2*α*u)else 32*x^2*Â (-2*(1+α)*u))+(∫u in Ioi (0:ℝ),2048*Â (-(1/2)*u)):=by rw[←c4 kg kf];exact Ą lF (kg.add kf) ħ tx
 linarith
lemma dl{a b:ℝ}{f g:ℝ→ℝ}(hf:đ (fun y=>f y^2) (Ý a b))(hg:đ (fun y=>g y^2) (Ý a b))(IJ:đ (fun y=>f y*g y) (Ý a b)):∫y in Ý a b,f y*g y≤Æ (∫y in Ý a b,f y^2)*Æ (∫y in Ý a b,g y^2):=by
 set A:=∫y in Ý a b,f y^2;set B:=∫y in Ý a b,g y^2;set C:=∫y in Ý a b,f y*g y;have hA:0≤A:=ag á fun _ _=>Ĉ _;have hB:0≤B:=ag á fun _ _=>Ĉ _;have tL:∀t:ℝ,0≤A*t^2-2*C*t+B:=by
  intro t;have gh:0≤∫y in Ý a b,(f y*t-g y)^2:=ag á fun _ _=>Ĉ _;have fv:∫y in Ý a b,(f y*t-g y)^2=A*t^2-2*C*t+B:=by
   have h1:(fun y:ℝ=>(f y*t-g y)^2)=fun y=>(t^2*f y^2-2*t*(f y*g y))+g y^2:=by funext y;ring
   have ő:đ (fun y=>t^2*f y^2-2*t*(f y*g y)) (Ý a b):=(hf.const_mul (t^2)).sub (IJ.const_mul (2*t));rw[h1,c4 ő hg,K7 (hf.const_mul (t^2)) (IJ.const_mul (2*t)),é,é];ring
  linarith
 have IM:C^2≤A*B:=by
  by_cases D6:A=0
  ·have:∀t:ℝ,0≤-2*C*t+B:=fun t=>by have:=tL t;rw[D6]at this;linarith
   have KL:C=0:=by
    by_contra d7;have:=this ((B+1)/(2*C));have bf:-2*C*((B+1)/(2*C))+B=-1:=by field_simp[d7];ring
    linarith
   rw[KL,D6];norm_num
  ·have AH:0<A:=ed hA (Ne.symm D6);have h:=tL (C/A);have bf:A*(C/A)^2-2*C*(C/A)+B=(A*B-C^2)/A:=by field_simp[AH.ne'];ring
   rw[bf,div_nonneg_iff]at h;rcases h with⟨h1,_⟩|⟨_,h2⟩<;>linarith
 have gQ:(Æ A*Æ B)^2=A*B:=by rw[aP,ϣ hA,ϣ hB]
 have Gc:0≤Æ A*Æ B:=š (ū A) (ū B);nlinarith
lemma gB(e9 T:ℝ)(hT:1≤T)(a:ℕ→ℂ)(mc:a 0=0)(jp:ï (fun n:ℕ=>‖a n‖))(oi:ï (fun n:ℕ=>(T+(n:ℝ))*‖a n‖^2)):∫y in Ý (e9-T) (e9+T),‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2≤80*∑' n:ℕ,(T+(n:ℝ))*‖a n‖^2:=by
 have i2:0<T:=by linarith
 set S1:=∑' n:ℕ,‖a n‖;set F:ℕ→ℝ→ℝ:=fun N y=>‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2;set G:ℝ→ℝ:=fun y=>‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2;have w_:∀N,kA (F N) (ô.restrict (Ý (e9-T) (e9+T))):=fun N=>by
  have bs:Ų (F N):=by unfold F;fun_prop
  exact bs.aestronglyMeasurable
 have mS:∀N,∀ᵐy∂(ô.restrict (Ý (e9-T) (e9+T))),‖F N y‖≤S1^2:=fun N=>É fun y=>by
  rw[Î (Ĉ _)];have h1:‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖≤S1:=by
   calc‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖≤∑n∈Á 1 N,‖a n*È (↑(-(y*À (n:ℝ)))*I)‖:=ĩ _ _
   _=∑n∈Á 1 N,‖a n‖:=by refine Ì rfl fun n _=>by rw[ä,ç,Ō]
   _≤S1:=jp.sum_le_tsum _ (fun _ _=>Û _)
  have qi:0≤S1:=dO fun n=>Û (a n);exact au (by linarith[Û (∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I))]) h1
 have AA:∀ᵐy∂(ô.restrict (Ý (e9-T) (e9+T))),Ϟ (fun N=>F N y) ŝ (ms (G y)):=É fun y=>by
  have hs:ï (fun n:ℕ=>a n*È (↑(-(y*À (n:ℝ)))*I)):=jp.of_norm_bounded fun n=>by rw[ä,ç,Ō]
  have h1:=hs.hasSum.tendsto_sum_nat;have h2:Ϟ (fun N=>∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)) ŝ (ms (∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I))):=by
   have ũ:∀N:ℕ,∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)=∑n∈ë (N+1),a n*È (↑(-(y*À (n:ℝ)))*I):=by
    intro N;rw[bG,mc,ϸ,ϫ];refine dk (fun n _=>n-1) (fun n hn=>by simp only[Ä,Ħ]at hn⊢;omega) (fun n1 aI n2 lz he=>by simp only[Ä]at aI lz;omega) (fun k hk=>⟨k+1,by simp only[Ħ,Ä]at hk⊢;omega,by omega⟩) (fun n hn=>by
     simp only[Ä]at hn;have d7:n-1+1=n:=by omega
     rw[d7])
   simp_rw[ũ];exact h1.comp (eo 1)
  exact(h2.norm.pow 2)
 have ub:=Ϭ (fun _=>S1^2) w_ (Ŧ (hs:=Ķ.ne)) mS AA;refine sv ub (É fun N=>?_);calc∫y in Ý (e9-T) (e9+T),F N y≤80*∑n∈Á 1 N,(T+(n:ℝ))*‖a n‖^2:=ll e9 T hT N a
 _≤80*∑' n:ℕ,(T+(n:ℝ))*‖a n‖^2:=by gcongr;exact oi.sum_le_tsum _ (fun n _=>by positivity)
lemma d3(α T:ℝ)(cf:0<α)(hT:1≤T)(a:ℕ→ℂ)(mc:a 0=0)(jp:ï (fun n:ℕ=>‖a n‖))(oi:ï (fun n:ℕ=>(T+(n:ℝ))*‖a n‖^2))(hint:Ă (fun y:ℝ=>‖(∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I))/((1+α:ℝ)+Å*y)‖^2)):(∫y in ic (-(T/2)),‖(∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I))/((1+α:ℝ)+Å*y)‖^2)+(∫y in f9 (T/2),‖(∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I))/((1+α:ℝ)+Å*y)‖^2)≤(800/T^2)*∑' n:ℕ,(T+(n:ℝ))*‖a n‖^2:=by
 have i2:0<T:=by linarith
 set f:ℝ→ℝ:=fun y=>‖(∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I))/((1+α:ℝ)+Å*y)‖^2;set S:=∑' n:ℕ,(T+(n:ℝ))*‖a n‖^2;have IR:0≤S:=dO fun n=>by positivity
 have oL:∀K:ℕ,∑k∈ë K,(1:ℝ)/(2*(k:ℝ)+1/2)^2≤5:=by
  intro K;have h1:∀k:ℕ,1≤k→(1:ℝ)/(2*(k:ℝ)+1/2)^2≤1/(k:ℝ)-1/((k:ℝ)+1):=by
   intro k hk;have b_:(0:ℝ)<(k:ℝ):=by positivity
   have cn:1/(k:ℝ)-1/((k:ℝ)+1)=1/((k:ℝ)*((k:ℝ)+1)):=by field_simp[b_.ne',(by linarith:(k:ℝ)+1≠0)];ring
   rw[cn];exact Ļ Œ (by positivity) (by nlinarith)
  have gc:∀m:ℕ,∑k∈Á 1 m,((1:ℝ)/(k:ℝ)-1/((k:ℝ)+1))≤1:=by
   intro m;induction m with
   |zero=>simp
   |succ j ih=>
    have hI:Á 1 (j+1)=insert (j+1) (Á 1 j):=by ext r;simp only[Ä,â];omega
    rw[hI,å (by simp only[Ä];omega)];by_cases hj:j=0;·subst hj;simp
    ·have FJ:∀n:ℕ,1≤n→∑k∈Á 1 n,((1:ℝ)/(k:ℝ)-1/((k:ℝ)+1))=1-1/((n:ℝ)+1):=by
      intro n hn;induction n with
      |zero=>omega
      |succ r Jp=>
       by_cases hr:r=0;·subst hr;simp
       ·have KA:Á 1 (r+1)=insert (r+1) (Á 1 r):=by ext z;simp only[Ä,â];omega
        rw[KA,å (by simp only[Ä];omega),Jp (by omega)];push_cast;ring
     rw[FJ j (by omega)];push_cast;linarith[show(0:ℝ)≤1/((j:ℝ)+1+1)by positivity]
  cases K with
  |zero=>simp
  |succ M=>
   rw[bG];have h0:(1:ℝ)/(2*(0:ℕ)+1/2)^2=4:=by norm_num
   rw[h0];have h2:∑k∈ë M,(1:ℝ)/(2*((k+1:ℕ):ℝ)+1/2)^2=∑k∈Á 1 M,(1:ℝ)/(2*(k:ℝ)+1/2)^2:=by refine dk (fun k _=>k+1) (fun k hk=>by simp only[Ħ,Ä]at hk⊢;omega) (fun _ _ _ _ h=>by omega) (fun r hr=>⟨r-1,by simp only[Ä,Ħ]at hr⊢;omega,by have:=(Ä.1 hr).1;omega⟩) (fun _ _=>rfl)
   rw[h2];have h3:=(Ð fun k hk=>h1 k (Ä.mp hk).1).trans (gc M);linarith
 have fi:∀y:ℝ,y^2≤‖((1+α:ℝ):ℂ)+Å*y‖^2:=fun y=>by
  have J5:(((1+α:ℝ):ℂ)+Å*y).im=y:=by simp
  calc y^2=|(((1+α:ℝ):ℂ)+Å*y).im|^2:=by rw[J5,HZ]
  _≤‖((1+α:ℝ):ℂ)+Å*y‖^2:=au (by linarith[cd (((1+α:ℝ):ℂ)+Å*y).im,Û (((1+α:ℝ):ℂ)+Å*y)]) (Complex.abs_im_le_norm _)
 have pK:∫y in f9 (T/2),f y≤(400/T^2)*S:=by
  have u2:∀K:ℕ,∫y in Ĥ (T/2) (T/2+2*(K:ℝ)*T),f y≤(400/T^2)*S:=by
   intro K;have Ε:∫y in Ĥ (T/2) (T/2+2*(K:ℝ)*T),f y=∑k∈ë K,∫y in Ĥ (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y:=by
    induction K with
    |zero=>simp
    |succ m ih=>
     rw[ŕ,←ih];have FA:Ĥ (T/2) (T/2+2*((m+1:ℕ):ℝ)*T)=Ĥ (T/2) (T/2+2*(m:ℝ)*T)∪Ĥ (T/2+2*(m:ℝ)*T) (T/2+2*((m+1:ℕ):ℝ)*T):=by rw[gv (by nlinarith) (by push_cast;nlinarith)]
     rw[FA,ϒ (nP aA) Ĩ hint.integrableOn hint.integrableOn]
   rw[Ε];have cl:∀k∈ë K,∫y in Ĥ (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤(80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2):=by
    intro k _;set jj:=T/2+(2*(k:ℝ)+1)*T;have cA:Ĥ (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T)⊆Ý (jj-T) (jj+T):=by intro y hy;simp only[sx,Ο,jj]at hy⊢;push_cast at hy;constructor<;>linarith
    have h1:∫y in Ĥ (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤∫y in Ý (jj-T) (jj+T),f y:=fg hint.integrableOn (É fun y=>Ĉ _) cA.eventuallyLE;have h2:∫y in Ý (jj-T) (jj+T),f y≤(1/((2*(k:ℝ)+1/2)*T)^2)*∫y in Ý (jj-T) (jj+T),‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2:=by
     rw[←é];have kk:đ (fun y:ℝ=>‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2) (Ý (jj-T) (jj+T)):=by
      refine(Ŧ (hs:=Ķ.ne) (C:=(∑' n:ℕ,‖a n‖)^2)).mono' ?_ ?_
      ·have lA:kA (fun y:ℝ=>‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2) (ô.restrict (Ý (jj-T) (jj+T))):=by
        have iX:∀y:ℝ,Ϟ (fun N=>‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2) ŝ (ms (‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2)):=by
         intro y;have hs:ï (fun n:ℕ=>a n*È (↑(-(y*À (n:ℝ)))*I)):=jp.of_norm_bounded fun n=>by rw[ä,ç,Ō]
         have ũ:∀N:ℕ,∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)=∑n∈ë (N+1),a n*È (↑(-(y*À (n:ℝ)))*I):=by
          intro N;rw[bG,mc,ϸ,ϫ];refine dk (fun n _=>n-1) (fun n hn=>by simp only[Ä,Ħ]at hn⊢;omega) (fun n1 aI n2 lz he=>by simp only[Ä]at aI lz;omega) (fun r hr=>⟨r+1,by simp only[Ħ,Ä]at hr⊢;omega,by omega⟩) (fun n hn=>by
           simp only[Ä]at hn;have d7:n-1+1=n:=by omega
           rw[d7])
         simp_rw[ũ];exact((hs.hasSum.tendsto_sum_nat.comp (eo 1)).norm.pow 2)
        exact l6 ŝ (fun N=>(by fun_prop:Ų fun y:ℝ=>‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2).aestronglyMeasurable) (É iX)
       exact lA
      ·refine É fun y=>?_;rw[Î (Ĉ _)];have bV:‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖≤∑' n:ℕ,‖a n‖:=by
        have FE:ï (fun n:ℕ=>‖a n*È (↑(-(y*À (n:ℝ)))*I)‖):=jp.congr fun n=>by rw[ä,ç,Ō]
        refine(Α FE).trans ?_;exact iJ (ό fun n=>by rw[ä,ç,Ō])
       have qi:0≤∑' n:ℕ,‖a n‖:=dO fun n=>Û (a n);exact au (by linarith[Û (∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I))]) bV
     refine Ą hint.integrableOn (kk.const_mul _) á fun y hy=>?_;have BH:(2*(k:ℝ)+1/2)*T≤y:=by dsimp only[jj]at hy;linarith[hy.1]
     have ġ:0<(2*(k:ℝ)+1/2)*T:=by positivity
     have iB:((2*(k:ℝ)+1/2)*T)^2≤‖((1+α:ℝ):ℂ)+Å*y‖^2:=(au (by linarith) BH).trans (fi y);simp only[f,d_,kO];rw[l4];exact Ļ (Ĉ _) (by positivity) iB
    have h3:=gB jj T hT a mc jp oi;calc∫y in Ĥ (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤(1/((2*(k:ℝ)+1/2)*T)^2)*(80*S):=h1.trans (h2.trans (Ç h3 (by positivity)))
    _=(80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2):=by field_simp[(by positivity:(2*(k:ℝ)+1/2)≠0),i2.ne']
   calc∑k∈ë K,∫y in Ĥ (T/2+2*(k:ℝ)*T) (T/2+2*((k+1:ℕ):ℝ)*T),f y≤∑k∈ë K,((80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2)):=Ð cl
   _=(80/T^2)*S*∑k∈ë K,(1:ℝ)/(2*(k:ℝ)+1/2)^2:=by rw[←Þ]
   _≤(80/T^2)*S*5:=by gcongr;exact oL K
   _=(400/T^2)*S:=by ring
  have iX:Ϟ (fun K:ℕ=>∫y:ℝ,(Ĥ (T/2) (T/2+2*(K:ℝ)*T)).indicator f y) ŝ (ms (∫y:ℝ,(f9 (T/2)).indicator f y)):=by
   refine Ϭ f (fun K=>hint.aestronglyMeasurable.indicator Ĩ) hint (fun K=>É fun y=>by
    rw[Î (sz (fun _ _=>Ĉ _) _)];by_cases hy:y∈Ĥ (T/2) (T/2+2*(K:ℝ)*T);·rw[Ĭ hy]
    ·rw[ĝ hy];exact Ĉ _) (É fun y=>?_);by_cases hy:T/2<y
   ·obtain⟨K0,DU⟩:=sw ((y-T/2)/(2*T));refine cc.congr' (nR.2 ⟨K0,fun K hK=>?_⟩);have bV:y≤T/2+2*(K:ℝ)*T:=by have h1:(y-T/2)/(2*T)<(K:ℝ):=à DU (Ņ.2 hK);rw[bC (by positivity)]at h1;linarith
    simp[sx.2 ⟨hy,bV⟩,aE.2 hy]
   ·refine cc.congr' (É fun K=>?_);have h1:y∉Ĥ (T/2) (T/2+2*(K:ℝ)*T):=fun h=>hy h.1;have h2:y∉f9 (T/2):=hy;simp[h1,h2]
  simp_rw[a8 Ĩ]at iX;rw[a8 ħ]at iX;exact sv iX (É u2)
 have wd:∫y in ic (-(T/2)),f y≤(400/T^2)*S:=by
  have u2:∀K:ℕ,∫y in am (-(T/2)-2*(K:ℝ)*T) (-(T/2)),f y≤(400/T^2)*S:=by
   intro K;have Ε:∫y in am (-(T/2)-2*(K:ℝ)*T) (-(T/2)),f y=∑k∈ë K,∫y in am (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y:=by
    induction K with
    |zero=>simp
    |succ m ih=>
     rw[ŕ,←ih];have FA:am (-(T/2)-2*((m+1:ℕ):ℝ)*T) (-(T/2))=am (-(T/2)-2*((m+1:ℕ):ℝ)*T) (-(T/2)-2*(m:ℝ)*T)∪am (-(T/2)-2*(m:ℝ)*T) (-(T/2)):=by rw[Set.Ico_union_Ico_eq_Ico (by push_cast;nlinarith) (by nlinarith)]
     rw[FA,ϒ (Ϥ.2 fun y h1 h2=>by linarith[h1.2,h2.1]) eb hint.integrableOn hint.integrableOn,add_comm]
   rw[Ε];have cl:∀k∈ë K,∫y in am (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y≤(80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2):=by
    intro k _;set jj:=-(T/2)-(2*(k:ℝ)+1)*T;have cA:am (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T)⊆Ý (jj-T) (jj+T):=by intro y hy;simp only[sy,Ο,jj]at hy⊢;push_cast at hy;constructor<;>linarith
    have h1:∫y in am (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y≤∫y in Ý (jj-T) (jj+T),f y:=fg hint.integrableOn (É fun y=>Ĉ _) cA.eventuallyLE;have h2:∫y in Ý (jj-T) (jj+T),f y≤(1/((2*(k:ℝ)+1/2)*T)^2)*∫y in Ý (jj-T) (jj+T),‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2:=by
     rw[←é];have kk:đ (fun y:ℝ=>‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2) (Ý (jj-T) (jj+T)):=by
      refine(Ŧ (hs:=Ķ.ne) (C:=(∑' n:ℕ,‖a n‖)^2)).mono' ?_ ?_
      ·have iX:∀y:ℝ,Ϟ (fun N=>‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2) ŝ (ms (‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2)):=by
        intro y;have hs:ï (fun n:ℕ=>a n*È (↑(-(y*À (n:ℝ)))*I)):=jp.of_norm_bounded fun n=>by rw[ä,ç,Ō]
        have ũ:∀N:ℕ,∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)=∑n∈ë (N+1),a n*È (↑(-(y*À (n:ℝ)))*I):=by
         intro N;rw[bG,mc,ϸ,ϫ];refine dk (fun n _=>n-1) (fun n hn=>by simp only[Ä,Ħ]at hn⊢;omega) (fun n1 aI n2 lz he=>by simp only[Ä]at aI lz;omega) (fun r hr=>⟨r+1,by simp only[Ħ,Ä]at hr⊢;omega,by omega⟩) (fun n hn=>by
          simp only[Ä]at hn;have d7:n-1+1=n:=by omega
          rw[d7])
        simp_rw[ũ];exact((hs.hasSum.tendsto_sum_nat.comp (eo 1)).norm.pow 2)
       exact l6 ŝ (fun N=>(by fun_prop:Ų fun y:ℝ=>‖∑n∈Á 1 N,a n*È (↑(-(y*À (n:ℝ)))*I)‖^2).aestronglyMeasurable) (É iX)
      ·refine É fun y=>?_;rw[Î (Ĉ _)];have bV:‖∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I)‖≤∑' n:ℕ,‖a n‖:=by
        have FE:ï (fun n:ℕ=>‖a n*È (↑(-(y*À (n:ℝ)))*I)‖):=jp.congr fun n=>by rw[ä,ç,Ō]
        refine(Α FE).trans ?_;exact iJ (ό fun n=>by rw[ä,ç,Ō])
       have qi:0≤∑' n:ℕ,‖a n‖:=dO fun n=>Û (a n);exact au (by linarith[Û (∑' n:ℕ,a n*È (↑(-(y*À (n:ℝ)))*I))]) bV
     refine Ą hint.integrableOn (kk.const_mul _) á fun y hy=>?_;have H':y≤-((2*(k:ℝ)+1/2)*T):=by dsimp only[jj]at hy;linarith[hy.2]
     have ġ:0<(2*(k:ℝ)+1/2)*T:=by positivity
     have iB:((2*(k:ℝ)+1/2)*T)^2≤‖((1+α:ℝ):ℂ)+Å*y‖^2:=(by nlinarith:((2*(k:ℝ)+1/2)*T)^2≤y^2).trans (fi y);simp only[f,d_,kO];rw[l4];exact Ļ (Ĉ _) (by positivity) iB
    have h3:=gB jj T hT a mc jp oi;calc∫y in am (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y≤(1/((2*(k:ℝ)+1/2)*T)^2)*(80*S):=h1.trans (h2.trans (Ç h3 (by positivity)))
    _=(80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2):=by field_simp[(by positivity:(2*(k:ℝ)+1/2)≠0),i2.ne']
   calc∑k∈ë K,∫y in am (-(T/2)-2*((k+1:ℕ):ℝ)*T) (-(T/2)-2*(k:ℝ)*T),f y≤∑k∈ë K,((80/T^2)*S*(1/(2*(k:ℝ)+1/2)^2)):=Ð cl
   _=(80/T^2)*S*∑k∈ë K,(1:ℝ)/(2*(k:ℝ)+1/2)^2:=by rw[←Þ]
   _≤(80/T^2)*S*5:=by gcongr;exact oL K
   _=(400/T^2)*S:=by ring
  have iX:Ϟ (fun K:ℕ=>∫y:ℝ,(am (-(T/2)-2*(K:ℝ)*T) (-(T/2))).indicator f y) ŝ (ms (∫y:ℝ,(ic (-(T/2))).indicator f y)):=by
   refine Ϭ f (fun K=>hint.aestronglyMeasurable.indicator eb) hint (fun K=>É fun y=>by
    rw[Î (sz (fun _ _=>Ĉ _) _)];by_cases hy:y∈am (-(T/2)-2*(K:ℝ)*T) (-(T/2));·rw[Ĭ hy]
    ·rw[ĝ hy];exact Ĉ _) (É fun y=>?_);by_cases hy:y< -(T/2)
   ·obtain⟨K0,DU⟩:=sw ((-(T/2)-y)/(2*T));refine cc.congr' (nR.2 ⟨K0,fun K hK=>?_⟩);have bV:-(T/2)-2*(K:ℝ)*T≤y:=by have h1:(-(T/2)-y)/(2*T)<(K:ℝ):=à DU (Ņ.2 hK);rw[bC (by positivity)]at h1;linarith
    simp[sy.2 ⟨bV,hy⟩,ew.2 hy]
   ·refine cc.congr' (É fun K=>?_);have h1:y∉am (-(T/2)-2*(K:ℝ)*T) (-(T/2)):=fun h=>hy h.2;have h2:y∉ic (-(T/2)):=hy;simp[h1,h2]
  simp_rw[a8 eb]at iX;rw[a8 gY]at iX;exact sv iX (É u2)
 linarith[show 800/T^2*S=400/T^2*S+400/T^2*S by ring]
lemma dJ(P:Ŭ ℕ)(hP:∀p∈P,Ê p)(h:ℕ→ℂ)(lG:∀n,‖h n‖≤1)(s:ℂ)(hs:1<s.re):let g:ℕ→ℂ:=fun n=>if Í P n then∏p∈n.primeFactors,(h p)^(n.factorization p)else 0;(∑' n:ℕ,(g n*(Λ n:ℂ))*((n:ℝ):ℂ)^(-s))=∑p∈P,(h p*((p:ℝ):ℂ)^(-s)*(À (p:ℝ):ℂ))/(1-h p*((p:ℝ):ℂ)^(-s)):=by
 intro g;let b:ℕ→ℕ→ℂ:=fun p n=>if∃k:ℕ,1≤k∧n=p^k then(g n*(Λ n:ℂ))*((n:ℝ):ℂ)^(-s)else 0;have uF:∀p∈P,ï (b p)∧(∑' n:ℕ,b p n)=(h p*((p:ℝ):ℂ)^(-s)*(À (p:ℝ):ℂ))/(1-h p*((p:ℝ):ℂ)^(-s)):=by
  intro p hp;have ö:=hP p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
  have y5:(1:ℝ)<(p:ℝ):=by exact_mod_cast ö.one_lt
  set z:=h p*((p:ℝ):ℂ)^(-s);have jm:‖z‖<1:=by
   rw[ä,Ĕ ý,bk,Ł ý.le];have h1:(p:ℝ)^s.re>1:=li y5 (by linarith);calc‖h p‖*((p:ℝ)^s.re)⁻¹≤1*((p:ℝ)^s.re)⁻¹:=Ñ (lG p) (by positivity)
   _=((p:ℝ)^s.re)⁻¹:=ĳ _
   _<1:=sQ h1
  have tR:eB (fun k:ℕ=>p^(k+1)):=fun k1 k2 he=>by have:=Nat.pow_right_injective ö.two_le he;omega
  have z7:∀k:ℕ,b p (p^(k+1))=z^(k+1)*(À (p:ℝ):ℂ):=by
   intro k;have zL:∃j:ℕ,1≤j∧p^(k+1)=p^j:=⟨k+1,by omega,rfl⟩;simp only[b,ğ zL];have eA:Í P (p^(k+1)):=by refine⟨Ρ (b0 _ ö.ne_zero),fun q hq=>?_⟩;have Ϻ:=Ú hq;have pH:=ò hq;have:=(Ϻ.dvd_of_dvd_pow pH);rw[(Ģ Ϻ ö).mp this];exact hp
   have zC:g (p^(k+1))=(h p)^(k+1):=by simp only[g,ğ eA,Nat.primeFactors_pow _ (l8 k),ö.primeFactors,Finset.prod_singleton,ö.factorization_pow,ŋ]
   have vG:Λ (p^(k+1))=À (p:ℝ):=by rw[eD (l8 k),ņ ö]
   have uB:((p^(k+1):ℕ):ℂ)^(-s)=(((p:ℝ):ℂ)^(-s))^(k+1):=by rw[Ĺ,æ (b0 _ (by exact_mod_cast ý.ne')),æ (by exact_mod_cast ý.ne'),←pn];rw[←Ć,←Complex.ofReal_pow,←ā (by positivity),←ā ý.le,ı];congr 1;push_cast;ring
   rw[zC,vG,show(((p^(k+1):ℕ):ℝ):ℂ)=((p^(k+1):ℕ):ℂ)by push_cast;rfl,uB,aP];ring
  have cm:HasSum (fun k:ℕ=>z^(k+1)*(À (p:ℝ):ℂ)) ((z*(À (p:ℝ):ℂ))/(1-z)):=by have h1:=(hasSum_geometric_of_norm_lt_one jm).mul_left (z*(À (p:ℝ):ℂ));rw[bP];exact h1.congr_fun fun k=>by rw[ql];ring
  have q1:HasSum (b p) ((z*(À (p:ℝ):ℂ))/(1-z)):=by
   rw[←tR.hasSum_iff];·exact cm.congr_fun fun k=>z7 k
   ·intro n hn;simp only[b];split_ifs with zL;·rcases zL with⟨j,hj,rfl⟩;exfalso;exact hn ⟨j-1,by simp[aS hj]⟩
    ·rfl
  exact⟨q1.summable,q1.tsum_eq⟩
 have g_:∀n:ℕ,(g n*(Λ n:ℂ))*((n:ℝ):ℂ)^(-s)=∑p∈P,b p n:=by
  intro n;by_cases eA:Í P n
  ·by_cases hh:gz n
   ·rcases hh with⟨p,k,ö,b_,rfl⟩;have tU:Ê p:=Nat.prime_iff.mpr ö;have ho:p∈P:=eA.2 p (è.2 ⟨tU,K3 p (by omega),Ù.1 eA.1⟩);rw[pk p];·simp only[b];rw[ğ (show∃H8,1≤H8∧p^k=p^H8 from⟨k,b_,rfl⟩)]
    ·intro q hq rH;simp only[b];split_ifs with zL
     ·rcases zL with⟨j,hj,ũ⟩;have Ϻ:=hP q hq;have pH:q∣p^k:=by rw[ũ];exact K3 q (by omega)
      exact absurd ((Ģ Ϻ tU).mp (Ϻ.dvd_of_dvd_pow pH)) rH
     ·rfl
    ·intro bh;exact absurd ho bh
   ·have Fu:Λ n=0:=by rw[vw,ĭ hh]
    rw[Fu];simp only[cw,Ϲ,ϸ];symm;refine jh fun p hp=>?_;simp only[b];split_ifs with zL;·rcases zL with⟨k,hk,rfl⟩;exact absurd ((hP p hp).isPrimePow.pow (by omega)) hh
    ·rfl
  ·have EO:g n=0:=by simp[g,eA]
   rw[EO];simp only[ϸ];symm;refine jh fun p _=>?_;simp only[b,EO,ϸ,ite_self]
 simp_rw[g_];rw[(hasSum_sum fun p hp=>(uF p hp).1.hasSum).tsum_eq];exact Ì rfl fun p hp=>(uF p hp).2
lemma dt(Y:ℝ)(hY:Â 100≤Y):À (À Y)-4≤∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1:ℝ)/(p:ℝ):=by
 have gk:0<Y:=à (Ô 100) hY;have CF:100≤À Y:=by have:=Ï (Ô 100) hY;rwa[ì]at this
 set N:=⌊Y⌋₊;set P:=(Á 1 N).filter Ê;have ϱ:∀p∈P,Ê p:=fun p hp=>(Ã.mp hp).2;have oR:À Y≤∑n∈Á 1 N,(1:ℝ)/(n:ℝ):=by
  have h1:∀M:ℕ,À ((M:ℝ)+1)≤∑n∈Á 1 M,(1:ℝ)/(n:ℝ):=by
   intro M;induction M with
   |zero=>simp
   |succ m ih=>
    have hI:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext k;simp only[Ä,â];omega
    rw[hI,å (by simp only[Ä];omega)];have gD:(0:ℝ)<(m:ℝ)+1:=by positivity
    have ze:(0:ℝ)<(m:ℝ)+2:=by positivity
    have d8:=Ò (Ϫ ze gD);rw[ù ze.ne' gD.ne']at d8;have hd:((m:ℝ)+2)/((m:ℝ)+1)-1=1/((m:ℝ)+1):=by field_simp[gD.ne'];ring
    push_cast;rw[show(m:ℝ)+1+1=(m:ℝ)+2 by ring];linarith
  exact(Ï gk (ĸ Y).le).trans (h1 N)
 let a:ℕ→ℂ:=fun n=>if n=0 then 0 else((1/(n:ℝ):ℝ):ℂ);have jf:a 1=1:=by simp[a]
 have cr:∀m n:ℕ,Ľ m n→a (m*n)=a m*a n:=by
  intro m n _;by_cases hm:m=0;·subst hm;simp[a]
  ·by_cases hn:n=0;·subst hn;simp[a]
   ·have t1:m*n≠0:=kw hm hn;simp only[a,ĭ hm,ĭ hn,ĭ t1,ź,sO];push_cast;ring
 have cJ:∀p∈P,ï (fun k:ℕ=>‖a (p^k)‖):=by
  intro p hp;have ö:=ϱ p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
  have cm:=ē (by positivity:(0:ℝ)≤1/(p:ℝ)) (by rw[ř ý];exact_mod_cast ö.one_lt);refine cm.congr fun k=>?_;have d7:p^k≠0:=b0 k ö.ne_zero;simp only[a,ĭ d7,Ø,Ĺ,Ň];exact(Î (by positivity)).symm
 rcases Ν P ϱ a jf cr cJ with⟨m',dT⟩;have ob:∑n∈Á 1 N,(1:ℝ)/(n:ℝ)≤∑' n:ℕ,if Í P n then‖a n‖else 0:=by
  have uq:∑n∈Á 1 N,(1:ℝ)/(n:ℝ)=∑n∈Á 1 N,(if Í P n then‖a n‖else 0):=by refine Ì rfl fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;have mh:n≤N:=(Ä.mp hn).2;have eA:Í P n:=⟨aI,fun p hp=>Ã.2 ⟨Ä.2 ⟨(Ú hp).pos,(Ī aI (ò hp)).trans mh⟩,Ú hp⟩⟩;simp only[ğ eA,a,ĭ (by omega:n≠0),Ø,Î (by positivity:(0:ℝ)≤1/(n:ℝ))]
  rw[uq];exact nY (Á 1 N) (fun _ _=>by split_ifs<;>positivity) m'
 have iM:(∑' n:ℕ,if Í P n then‖a n‖else 0)≤∏p∈P,(1-1/(p:ℝ))⁻¹:=by
  have g9:(∑' n:ℕ,if Í P n then‖a n‖else 0)=(∑' n:ℕ,if Í P n then a n else 0).re:=by
   rw[sU (by refine rj ?_;exact m'.congr fun n=>by split_ifs<;>simp)];refine ό fun n=>?_;by_cases eA:Í P n;·have b6:n≠0:=Ù.1 eA.1;simp only[ğ eA,a,ĭ b6,bX,Ø,Î (by positivity:(0:ℝ)≤1/(n:ℝ))]
   ·simp[eA]
  rw[g9,←dT];have pF:(∏p∈P,∑' k:ℕ,a (p^k)).re≤‖∏p∈P,∑' k:ℕ,a (p^k)‖:=aB _;refine pF.trans ?_;rw[eR];refine ŉ (fun _ _=>Û _) fun p hp=>?_;have ö:=ϱ p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
  have Gn:1/(p:ℝ)<1:=(ř ý).2 (by exact_mod_cast ö.one_lt);have cm:=Γ (by positivity:(0:ℝ)≤1/(p:ℝ)) Gn;calc‖∑' k:ℕ,a (p^k)‖≤∑' k:ℕ,‖a (p^k)‖:=Α (cJ p hp)
  _=∑' k:ℕ,((1:ℝ)/(p:ℝ))^k:=ό fun k=>by have d7:p^k≠0:=b0 k ö.ne_zero;simp only[a,ĭ d7,Ø,Ĺ,Ň];exact Î (by positivity)
  _=(1-1/(p:ℝ))⁻¹:=cm
 have jt:∏p∈P,(1-1/(p:ℝ))⁻¹≤Â (∑p∈P,((1:ℝ)/(p:ℝ)+2/(p:ℝ)^2)):=by
  rw[aw];refine ŉ (fun p hp=>by
   have ö:=ϱ p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
   have:1/(p:ℝ)<1:=(ř ý).2 (by exact_mod_cast ö.one_lt);positivity) fun p hp=>?_;have ö:=ϱ p hp;have iA:(2:ℝ)≤(p:ℝ):=by exact_mod_cast ö.two_le
  have hl:0<1-1/(p:ℝ):=by have:1/(p:ℝ)≤1/2:=ã (by norm_num) iA;linarith
  rw[ri hl];have iu:1+1/(p:ℝ)+2/(p:ℝ)^2≤Â (1/(p:ℝ)+2/(p:ℝ)^2):=by linarith[Õ (1/(p:ℝ)+2/(p:ℝ)^2)]
  have wh:1≤(1-1/(p:ℝ))*(1+1/(p:ℝ)+2/(p:ℝ)^2):=by
   have bf:(1-1/(p:ℝ))*(1+1/(p:ℝ)+2/(p:ℝ)^2)=1+((p:ℝ)-2)/(p:ℝ)^3:=by field_simp[(by linarith:(p:ℝ)≠0)];ring
   rw[bf];have:0≤((p:ℝ)-2)/(p:ℝ)^3:=ń (by linarith) (by positivity);linarith
  exact wh.trans (Ç iu hl.le)
 have bv:À (À Y)≤∑p∈P,((1:ℝ)/(p:ℝ)+2/(p:ℝ)^2):=by have h1:=Ï (by linarith:0<À Y) (oR.trans (ob.trans (iM.trans jt)));rwa[ì]at h1
 rw[Ā]at bv;have ge:∑p∈P,(2:ℝ)/(p:ℝ)^2≤4:=by
  have h1:∑p∈P,(2:ℝ)/(p:ℝ)^2=2*∑p∈P,(1:ℝ)/(p:ℝ)^2:=by rw[Þ];refine Ì rfl fun _ _=>by ring
  rw[h1];have h2:∑p∈P,(1:ℝ)/(p:ℝ)^2≤2:=by
   calc∑p∈P,(1:ℝ)/(p:ℝ)^2≤∑n∈Á 2 N,(1:ℝ)/(n:ℝ)^2:=Ë (fun p hp=>Ä.2 ⟨(ϱ p hp).two_le,(Ä.mp (Ã.mp hp).1).2⟩) (fun _ _ _=>by positivity)
   _≤∑n∈Á 2 N,((1:ℝ)/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
    refine Ð fun n hn=>?_;have lz:2≤n:=(Ä.mp hn).1;have þ:(0:ℝ)<(n:ℝ):=by positivity
    have aX:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
    have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[Ź (by omega),Ţ]
    rw[show(1:ℝ)/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ))by field_simp[aX.ne',þ.ne'];linarith];exact ã (by positivity) (by nlinarith)
   _≤1:=by
    clear h1 bv jt iM ob oR dT m' cJ cr jf;induction N with
    |zero=>simp
    |succ m _=>
     by_cases hm:m<1
     ·have:m=0:=by omega
      subst this;simp
     ·have jo:∀M:ℕ,1≤M→∑n∈Á 2 M,((1:ℝ)/((n-1:ℕ):ℝ)-1/(n:ℝ))=1-1/(M:ℝ):=by
       intro M hM;induction M with
       |zero=>omega
       |succ k BD=>
        by_cases hk:k=0;·subst hk;simp
        ·have hI:Á 2 (k+1)=insert (k+1) (Á 2 k):=by ext j;simp only[Ä,â];omega
         rw[hI,å (by simp only[Ä];omega),BD (by omega)];simp only[Đ];ring
      rw[jo (m+1) (by omega)];have:0≤(1:ℝ)/((m+1:ℕ):ℝ):=by positivity
      linarith
   _≤2:=by norm_num
  linarith
 linarith
lemma eF(X α:ℝ)(hX:Â 100≤X)(cf:0<α)(n_:α≤1):∑p∈(Á 1 ⌊2*X⌋₊).filter (fun p=>Ê p∧Â (1/α)<(p:ℝ)),(p:ℝ)^(-(1+α))≤32:=by
 have ϖ:0<X:=à (Ô 100) hX;set K:=⌊α*À (2*X)⌋₊+1;let B:ℕ→Ŭ ℕ:=fun k=>(Á 1 ⌊2*X⌋₊).filter (fun p=>Ê p∧Â ((k:ℝ)/α)≤(p:ℝ)∧(p:ℝ)<Â (((k:ℝ)+1)/α));have ő:(Á 1 ⌊2*X⌋₊).filter (fun p=>Ê p∧Â (1/α)<(p:ℝ))⊆(Á 1 K).biUnion B:=by
  intro p hp;simp only[Ã,Ä,aH,B]at hp⊢;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.2.1.pos
  have t6:1/α<À (p:ℝ):=by have:=xq (Ô _) hp.2.2;rwa[ì]at this
  have n9:1≤α*À (p:ℝ):=by have:=(bC cf).1 t6;linarith
  have pr:α*À (p:ℝ)≤α*À (2*X):=by have ov:(p:ℝ)≤2*X:=(Ņ.2 hp.1.2).trans (í (by linarith));exact Ç (Ï ý ov) cf.le
  set k:=⌊α*À (p:ℝ)⌋₊;have zt:1≤k:=į (by exact_mod_cast n9);have zs:k≤K:=by have:k≤⌊α*À (2*X)⌋₊:=af pr;omega
  refine⟨k,⟨zt,zs⟩,hp.1,hp.2.1,?_,?_⟩
  ·have h1:(k:ℝ)/α≤À (p:ℝ):=by rw[Ė cf];have:=í (show 0≤α*À (p:ℝ)by linarith);linarith
   have h2:=î.2 h1;rwa[ĕ ý]at h2
  ·have h1:À (p:ℝ)<((k:ℝ)+1)/α:=by rw[su cf];have:=ĸ (α*À (p:ℝ));linarith
   have h2:=ie.2 h1;rwa[ĕ ý]at h2
 have wY:∀k∈Á 1 K,∑p∈B k,(p:ℝ)^(-(1+α))≤16*Â (-(k:ℝ)):=by
  intro k hk;have iY:1≤k:=(Ä.mp hk).1;have b_:(0:ℝ)<(k:ℝ):=by positivity
  set M:=⌊Â (((k:ℝ)+1)/α)⌋₊;have x5:1≤M:=į (by have:(1:ℝ)≤Â (((k:ℝ)+1)/α):=a7 (by positivity);exact_mod_cast this);have g_:∀p∈B k,(p:ℝ)^(-(1+α))≤Â (-(k:ℝ))*(α/(k:ℝ))*(À (p:ℝ)/(p:ℝ)):=by
   intro p hp;simp only[B,Ã]at hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.2.1.pos
   have oD:(k:ℝ)/α≤À (p:ℝ):=by have:=Ï (Ô _) hp.2.2.1;rwa[ì]at this
   have vF:(p:ℝ)^(-(1+α))=Â (-(α*À (p:ℝ)))*(1/(p:ℝ)):=by rw[ė ý,show À (p:ℝ)*-(1+α)=-(α*À (p:ℝ))+(-À (p:ℝ))by ring,ñ,ϑ (À (p:ℝ)),ĕ ý,ϴ]
   have jC:Â (-(α*À (p:ℝ)))≤Â (-(k:ℝ)):=by refine î.2 ?_;have:=(Ė cf).1 oD;linarith
   have yb:1≤(α/(k:ℝ))*À (p:ℝ):=by have h1:=(Ė cf).1 oD;rw[gt,cM b_];linarith
   rw[vF];calc Â (-(α*À (p:ℝ)))*(1/(p:ℝ))≤Â (-(k:ℝ))*(1/(p:ℝ)):=Ñ jC (by positivity)
   _≤Â (-(k:ℝ))*((α/(k:ℝ))*À (p:ℝ)/(p:ℝ)):=by gcongr
   _=Â (-(k:ℝ))*(α/(k:ℝ))*(À (p:ℝ)/(p:ℝ)):=by ring
  have AE:B k⊆(Á 1 M).filter Ê:=by intro p hp;simp only[B,Ã,Ä]at hp⊢;exact⟨⟨hp.2.1.pos,į hp.2.2.2.le⟩,hp.2.1⟩
  calc∑p∈B k,(p:ℝ)^(-(1+α))≤∑p∈B k,Â (-(k:ℝ))*(α/(k:ℝ))*(À (p:ℝ)/(p:ℝ)):=Ð g_
  _=Â (-(k:ℝ))*(α/(k:ℝ))*∑p∈B k,À (p:ℝ)/(p:ℝ):=by rw[←Þ]
  _≤Â (-(k:ℝ))*(α/(k:ℝ))*∑p∈(Á 1 M).filter Ê,À (p:ℝ)/(p:ℝ):=by refine Ç (Ë AE fun p hp _=>ń (Ö (by exact_mod_cast(Ã.mp hp).2.one_le)) (ß p)) (by positivity)
  _≤Â (-(k:ℝ))*(α/(k:ℝ))*(4*(À (M:ℝ)+2)):=by refine Ç ?_ (by positivity);have CG:0≤À (M:ℝ):=Ö (by exact_mod_cast x5);linarith[ť M x5]
  _≤Â (-(k:ℝ))*(α/(k:ℝ))*(16*(k:ℝ)/α):=by
   gcongr;have IB:À (M:ℝ)≤((k:ℝ)+1)/α:=by have:=Ï (by exact_mod_cast(by omega:0<M)) (í (Ô _).le);rwa[ì]at this
   have h1:(k:ℝ)+1≤2*(k:ℝ):=by
    have:(1:ℝ)≤(k:ℝ):=by exact_mod_cast iY
    linarith
   have h2:(2:ℝ)≤2*(k:ℝ)/α:=by
    rw[ă cf];have:(1:ℝ)≤(k:ℝ):=by exact_mod_cast iY
    nlinarith
   have h3:((k:ℝ)+1)/α≤2*(k:ℝ)/α:=õ h1 cf.le;have Lz:16*(k:ℝ)/α=4*(2*(k:ℝ)/α+2*(k:ℝ)/α):=by ring
   linarith
  _=16*Â (-(k:ℝ)):=by field_simp[b_.ne',cf.ne']
 have xb:sA ((Á 1 K:Ŭ ℕ):sS ℕ) B:=by
  intro fb _ gO _ d7;refine č.2 fun p or oq=>?_;have h1:=(Ã.mp or).2.2;have h2:=(Ã.mp oq).2.2;rcases kx d7 with kc|rT;·have bV:((fb:ℝ)+1)/α≤(gO:ℝ)/α:=õ (by exact_mod_cast kc) cf.le;linarith[î.2 bV]
  ·have bV:((gO:ℝ)+1)/α≤(fb:ℝ)/α:=õ (by exact_mod_cast rT) cf.le;linarith[î.2 bV]
 calc∑p∈(Á 1 ⌊2*X⌋₊).filter (fun p=>Ê p∧Â (1/α)<(p:ℝ)),(p:ℝ)^(-(1+α))≤∑p∈(Á 1 K).biUnion B,(p:ℝ)^(-(1+α)):=Ë ő fun _ _ _=>by positivity
 _=∑k∈Á 1 K,∑p∈B k,(p:ℝ)^(-(1+α)):=e5 xb
 _≤∑k∈Á 1 K,16*Â (-(k:ℝ)):=Ð wY
 _=16*∑k∈Á 1 K,(Â (-1))^k:=by rw[←Þ];congr 1;refine Ì rfl fun k _=>by rw[←cy];congr 1;ring
 _≤16*2:=by
  gcongr;have zQ:Â (-1)≤1/2:=by rw[ϑ,ky (Ô 1) (by norm_num)];linarith[Õ (1:ℝ)]
  calc∑k∈Á 1 K,(Â (-1))^k≤∑k∈Á 1 K,((1:ℝ)/2)^k:=Ð fun k _=>ě (Ô _).le zQ k
  _≤∑k∈ë (K+1),((1:ℝ)/2)^k:=Ë (fun k hk=>Ħ.2 (by have:=(Ä.mp hk).2;omega)) (fun _ _ _=>by positivity)
  _≤2:=by
   rw[gZ (by norm_num)];have:0≤((1:ℝ)/2)^(K+1):=by positivity
   rw[show(((1:ℝ)/2)^(K+1)-1)/((1:ℝ)/2-1)=2*(1-((1:ℝ)/2)^(K+1))by ring];linarith
 _=32:=by ring
lemma gp(X u:ℝ)(hX:Â 10000≤X)(g7:X/2≤u)(iL:u≤2*X)(g:ℕ→ℂ)(ar:∀n,‖g n‖≤1):let Y:=Â (Æ (À X));∫y in Ý (Â 2) u,‖∑n∈Á 1 ⌊y⌋₊,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖/(y^2*À y)≤128*À X*(1/À X^(1/16:ℝ)):=by
 intro Y;have ϖ:0<X:=à (Ô 10000) hX;have dW:10000≤À X:=by have:=Ï (Ô 10000) hX;rwa[ì]at this
 have Ŕ:0<À X:=by linarith
 have bN:100≤Æ (À X):=by rw[show(100:ℝ)=Æ 10000 by norm_num];exact Š dW
 have ϯ:0<u:=by linarith
 have ď:0<Â 2:=Ô 2;have hV:À u≤2*À X:=by
  have h1:=Ï ϯ iL;rw[Χ (by norm_num) ϖ.ne']at h1;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have eL:Â 2≤u:=by
  have h1:À (Â 2)≤À u:=by
   rw[ì];have h2:=Ï (by linarith) g7;rw[ù ϖ.ne' (by norm_num)]at h2;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
   linarith
  exact(Real.log_le_log_iff ď ϯ).1 h1
 have g_:∀y∈Ý (Â 2) u,‖∑n∈Á 1 ⌊y⌋₊,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤16*y*Æ (À X):=by
  intro y hy;have ġ:0<y:=à ď hy.1;set N:=⌊y⌋₊;set PY:=(Á 1 ⌊Y⌋₊).filter Ê;set K:=k9 2 N+2;have h1:‖∑n∈Á 1 N,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖≤∑n∈Á 1 N,∑p∈PY,À (p:ℝ)*(∑k∈Á 1 K,if p^k∣n then(1:ℝ)else 0):=by
   refine(ĩ _ _).trans (Ð fun n hn=>?_);have aI:1≤n:=(Ä.mp hn).1;have mh:n≤N:=(Ä.mp hn).2;rw[ä,Ø,Î (ó fun p hp=>š (ß _) (Ö (by exact_mod_cast(Ú (Ã.mp hp).1).one_le)))];calc‖g n‖*∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ)≤1*∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):=by gcongr;exact ar n
   _=∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):=ĳ _
   _≤∑p∈PY,(n.factorization p:ℝ)*À (p:ℝ):=by refine Ë ?_ (fun p hp _=>š (ß _) (Ö (by exact_mod_cast(Ã.mp hp).2.one_le)));intro p hp;have cZ:=(Ã.mp hp).1;have ö:=Ú cZ;exact Ã.2 ⟨Ä.2 ⟨ö.pos,į (Ã.mp hp).2⟩,ö⟩
   _≤∑p∈PY,À (p:ℝ)*(∑k∈Á 1 K,if p^k∣n then(1:ℝ)else 0):=by
    refine Ð fun p hp=>?_;have ö:=(Ã.mp hp).2;rw[Ş];refine Ç ?_ (Ö (by exact_mod_cast ö.one_le));have wG:n.factorization p≤K:=by have D8:2^n.factorization p≤N:=(e0 ö.two_le _).trans ((Ī aI (ł n p)).trans mh);have:=i' (by norm_num:1<2) D8;omega
    have pA:Á 1 (n.factorization p)⊆(Á 1 K).filter (fun k=>p^k∣n):=by intro k hk;simp only[Ä,Ã]at hk⊢;exact⟨⟨hk.1,hk.2.trans wG⟩,(ö.pow_dvd_iff_le_factorization (Ù.1 aI)).2 hk.2⟩
    rw[←Ě,ĥ,ś,Ō];have bJ:n.factorization p≤((Á 1 K).filter (fun k=>p^k∣n)).card:=by
     calc n.factorization p=(Á 1 (n.factorization p)).card:=by simp
     _≤_:=Ť pA
    exact_mod_cast bJ
  refine h1.trans ?_;have fP:∑n∈Á 1 N,∑p∈PY,À (p:ℝ)*(∑k∈Á 1 K,if p^k∣n then(1:ℝ)else 0)=∑p∈PY,À (p:ℝ)*(∑k∈Á 1 K,∑n∈Á 1 N,if p^k∣n then(1:ℝ)else 0):=by rw[Ι];refine Ì rfl fun p _=>by rw[←Þ,Ι]
  rw[fP];have DF:1≤⌊Y⌋₊:=į (by have:(1:ℝ)≤Y:=a7 (by positivity);exact_mod_cast this);calc
  ∑p∈PY,À (p:ℝ)*(∑k∈Á 1 K,∑n∈Á 1 N,if p^k∣n then(1:ℝ)else 0)≤∑p∈PY,À (p:ℝ)*(2*y/(p:ℝ)):=by
   refine Ð fun p hp=>?_;have ö:=(Ã.mp hp).2;have iA:(2:ℝ)≤(p:ℝ):=by exact_mod_cast ö.two_le
   refine Ç ?_ (Ö (by linarith));have GT:∀k∈Á 1 K,(∑n∈Á 1 N,if p^k∣n then(1:ℝ)else 0)≤y/(p:ℝ)^k:=by
    intro k _;rw[←Ě,ĥ,ś,Ō];have bJ:((Á 1 N).filter (fun n=>p^k∣n)).card≤N/p^k:=by have yX:0<p^k:=Ŋ ö.pos k;have bV:=en (s:=(Á 1 N).filter (fun n=>p^k∣n)) (t:=Á 1 (N/p^k)) (fun n=>n/p^k) (fun n hn=>by simp only[Ϸ,Ã,Ä]at hn⊢;exact⟨cv (Ī hn.1.1 hn.2) yX,ex hn.1.2⟩) (fun m1 hE m0 hD ũ=>by simp only[Ϸ,Ã]at hE hD;dsimp only at ũ;rw[←ÿ hE.2,←ÿ hD.2,ũ]);simpa[Ω]using bV
    have ml:(((Á 1 N).filter (fun n=>p^k∣n)).card:ℝ)≤((N/p^k:ℕ):ℝ):=by exact_mod_cast bJ
    have ud:((N/p^k:ℕ):ℝ)≤y/(p:ℝ)^k:=by
     rw[ă (by positivity)];have h2:((N/p^k:ℕ):ℝ)*((p^k:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast bt N (p^k)
     push_cast at h2;exact h2.trans (í ġ.le)
    exact ml.trans ud
   calc∑k∈Á 1 K,∑n∈Á 1 N,(if p^k∣n then(1:ℝ)else 0)≤∑k∈Á 1 K,y/(p:ℝ)^k:=Ð GT
   _=y*(1/(p:ℝ))*∑k∈Á 1 K,((1:ℝ)/(p:ℝ))^(k-1):=by rw[Þ];refine Ì rfl fun k hk=>?_;have iY:1≤k:=(Ä.mp hk).1;rw[Ň,ķ,show(1/(p:ℝ))*(1/(p:ℝ)^(k-1))=1/(p:ℝ)^k by rw[Ş,one_div_mul_one_div,←ql,aS iY]];ring
   _≤y*(1/(p:ℝ))*2:=by
    gcongr;have ő:Á 1 K⊆(ë (K+1)).image (fun j=>j+1):=by intro k hk;simp only[Ä,bn,Ħ]at hk⊢;exact⟨k-1,by omega,by omega⟩
    calc∑k∈Á 1 K,((1:ℝ)/(p:ℝ))^(k-1)≤∑k∈(ë (K+1)).image (fun j=>j+1),((1:ℝ)/(p:ℝ))^(k-1):=Ë ő (fun _ _ _=>by positivity)
    _=∑j∈ë (K+1),((1:ℝ)/(p:ℝ))^j:=by rw[bm (fun _ _ _ _ h=>by omega)];refine Ì rfl fun j _=>by simp
    _≤∑j∈ë (K+1),((1:ℝ)/2)^j:=Ð fun j _=>ě (by positivity) (ã (by norm_num) iA) j
    _≤2:=by
     rw[gZ (by norm_num)];have:0≤((1:ℝ)/2)^(K+1):=by positivity
     rw[show(((1:ℝ)/2)^(K+1)-1)/((1:ℝ)/2-1)=2*(1-((1:ℝ)/2)^(K+1))by ring];linarith
   _=2*y/(p:ℝ):=by ring
  _=2*y*∑p∈PY,À (p:ℝ)/(p:ℝ):=by rw[Þ];refine Ì rfl fun p _=>by ring
  _≤2*y*(4*(À (⌊Y⌋₊:ℝ)+2)):=by gcongr;have oF:0≤À (⌊Y⌋₊:ℝ):=Ö (by exact_mod_cast DF);linarith[ť ⌊Y⌋₊ DF]
  _≤16*y*Æ (À X):=by
   have du:À (⌊Y⌋₊:ℝ)≤Æ (À X):=by have:=Ï (by exact_mod_cast(by omega:0<⌊Y⌋₊)) (í (Ô _).le);rwa[ì]at this
   nlinarith
 have oP:đ (fun y:ℝ=>16*Æ (À X)/(y*À y)) (Ý (Â 2) u):=by
  have bs:ce (fun y:ℝ=>16*Æ (À X)/(y*À y)) (Ý (Â 2) u):=by
   refine aj İ (ι.mul (d0.mono fun y hy=>(à ď hy.1).ne')) fun y hy=>?_;have ġ:0<y:=à ď hy.1;have jx:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
   exact(gW ġ (by linarith)).ne'
  exact bs.integrableOn_Icc
 have lF:đ (fun y:ℝ=>‖∑n∈Á 1 ⌊y⌋₊,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖/(y^2*À y)) (Ý (Â 2) u):=by
  refine oP.mono' ?_ ?_;·have hm:a9 (fun y:ℝ=>‖∑n∈Á 1 ⌊y⌋₊,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖):=(Τ (fun N:ℕ=>‖∑n∈Á 1 N,g n*((∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ):ℝ):ℂ)‖)).comp ϛ;exact(hm.div ((ϗ.pow_const 2).mul bq)).aestronglyMeasurable
  ·refine(c5 á).2 (É fun y hy=>?_);have ġ:0<y:=à ď hy.1;have jx:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
   rw[Î (by positivity)];calc‖∑n∈Á 1 ⌊y⌋₊,_‖/(y^2*À y)≤(16*y*Æ (À X))/(y^2*À y):=õ (g_ y hy) (by positivity)
   _=16*Æ (À X)/(y*À y):=by field_simp[ġ.ne',(by linarith:À y≠0)]
 calc
 ∫y in Ý (Â 2) u,‖∑n∈Á 1 ⌊y⌋₊,_‖/(y^2*À y)≤∫y in Ý (Â 2) u,16*Æ (À X)/(y*À y):=by
  refine Ą lF oP á fun y hy=>?_;have ġ:0<y:=à ď hy.1;have jx:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
  calc‖∑n∈Á 1 ⌊y⌋₊,_‖/(y^2*À y)≤(16*y*Æ (À X))/(y^2*À y):=õ (g_ y hy) (by positivity)
  _=16*Æ (À X)/(y*À y):=by field_simp[ġ.ne',(by linarith:À y≠0)]
 _=16*Æ (À X)*∫y in Ý (Â 2) u,(y*À y)⁻¹:=by rw[←é];refine ð á fun y _=>by ring
 _=16*Æ (À X)*(À (À u)-À 2):=by
  congr 1;rw[Ū,←ī eL];have i1:∀y∈gS (Â 2) u,cQ (fun t=>À (À t)) (y*À y)⁻¹ y:=by
   intro y hy;rw[ĺ eL]at hy;have ġ:0<y:=à ď hy.1;have jx:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
   have h1:=(eT (by linarith:À y≠0)).comp y (eT ġ.ne');simpa only[LL,mul_inv,Ş]using h1
  have hint:gA (fun y:ℝ=>(y*À y)⁻¹) ô (Â 2) u:=by
   have bs:ce (fun y:ℝ=>(y*À y)⁻¹) (Ý (Â 2) u):=by
    refine Fj (ι.mul (d0.mono fun y hy=>(à ď hy.1).ne')) fun y hy=>?_;have ġ:0<y:=à ď hy.1;have jx:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
    exact(gW ġ (by linarith)).ne'
   exact bs.intervalIntegrable_of_Icc eL
  rw[Κ i1 hint,ì]
 _≤16*Æ (À X)*À (2*À X):=by
  gcongr;have dE:0<À 2:=Ĵ (by norm_num);have fT:0<À u:=by have:=Ï ď eL;rw[ì]at this;linarith
  linarith[Ï fT hV]
 _≤128*À X*(1/À X^(1/16:ℝ)):=by
  have ua:À (2*À X)≤8*À X^(1/4:ℝ):=by
   have h1:À (À X^(1/4:ℝ))≤À X^(1/4:ℝ):=by linarith[Ò (ü Ŕ (1/4:ℝ))]
   rw[bY Ŕ]at h1;rw[Χ (by norm_num) Ŕ.ne'];have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
   have Le:(1:ℝ)≤À X^(1/4:ℝ):=Ϯ (by linarith) (by norm_num);linarith
  have Cr:Æ (À X)*À X^(1/4:ℝ)≤À X*(1/À X^(1/16:ℝ)):=by
   rw[ŭ,←Į Ŕ,ϐ,ă (ü Ŕ _),←Į Ŕ];calc À X^((1/2:ℝ)+1/4+1/16)≤À X^(1:ℝ):=ê (by linarith) (by norm_num)
   _=À X:=cW _
  calc 16*Æ (À X)*À (2*À X)≤16*Æ (À X)*(8*À X^(1/4:ℝ)):=by gcongr
  _=128*(Æ (À X)*À X^(1/4:ℝ)):=by ring
  _≤128*(À X*(1/À X^(1/16:ℝ))):=by gcongr
  _=128*À X*(1/À X^(1/16:ℝ)):=by ring
lemma eG(h:ℕ→ℂ)(ei:h 1=1)(ϰ:∀m n:ℕ,h (m*n)=h m*h n)(n:ℕ)(hn:1≤n):∏p∈n.primeFactors,(h p)^(n.factorization p)=h n:=by
 have d6:∀(a:ℕ)(k:ℕ),h (a^k)=(h a)^k:=by intro a k;induction k with|zero=>simp[ei]|succ m ih=>rw[ql,ϰ,ih,ql]
 have fR:∀(S:Ŭ ℕ)(f:ℕ→ℕ),h (∏p∈S,f p)=∏p∈S,h (f p):=by intro S f;induction S using ao with|empty=>simp[ei]|insert a s ha ih=>rw[Ŵ ha,Ŵ ha,ϰ,ih]
 conv_rhs=>rw[←Ϙ (Ù.1 hn)]
 rw[ey,κ,fR];exact ai rfl fun p _=>(d6 p (n.factorization p)).symm
lemma k6(X:ℝ)(hX:Â 10000≤X)(h:ℕ→ℂ)(ei:h 1=1)(ϰ:∀m n:ℕ,h (m*n)=h m*h n)(ų:∀n:ℕ,‖h n‖≤1)(ĵ:ℝ)(dH:∀τ:ℝ,|τ|≤X/4→ĵ≤∑p∈(Á 1 ⌊X⌋₊).filter Ê,(1-(h p*È (-Å*τ*À (p:ℝ))).re)/(p:ℝ)):let L:=À X;let Y:=Â (Æ L);let ō:=(Á 1 ⌊2*X⌋₊).filter (fun p=>Ê p∧Y<(p:ℝ));let ţ:ℕ→ℂ:=fun n=>if Í ō n then h n else 0;(ï (fun n:ℕ=>‖ţ n‖/(n:ℝ))∧(∑' n:ℕ,‖ţ n‖/(n:ℝ))≤Â 30*(L/À Y))∧(∀α t:ℝ,1/(2*L)≤α→α≤1/(10*L^(3/4:ℝ))→|t|≤L/2→let Ϩ:ℝ:=∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1-(h p*È (-Å*t*À (p:ℝ))).re)/(p:ℝ);‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t))‖≤Â 50*(L/À Y)*(Â (-(ĵ-Ϩ-1))+L^(-(1/4:ℝ)))∧‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t))‖≤Â 70*(1/α)/À Y):=by
 intro L Y ō ţ;have ϖ:0<X:=à (Ô 10000) hX;have o6:10000≤L:=by have:=Ï (Ô 10000) hX;rwa[ì]at this
 have Ÿ:0<L:=by linarith
 have bN:100≤Æ L:=by rw[show(100:ℝ)=Æ 10000 by norm_num];exact Š o6
 have du:À Y=Æ L:=ì _;have rS:0<À Y:=by linarith
 have kJ:Â 100≤Y:=î.2 bN;have ϱ:∀p∈ō,Ê p:=fun p hp=>(Ã.mp hp).2.1;have i3:∀p∈ō,5≤p:=fun p hp=>by
  have rT:Y<(p:ℝ):=(Ã.mp hp).2.2;have Ed:(100:ℝ)≤Y:=(by linarith[Õ (100:ℝ)]:(100:ℝ)≤Â 100).trans kJ;have:(5:ℝ)<(p:ℝ):=by linarith
  exact_mod_cast this.le
 have oh:∑p∈ō,(1:ℝ)/(p:ℝ)≤À (L/À Y)+25:=by
  have oj:ō⊆(Á 1 ⌊2*X⌋₊).filter Ê\(Á 1 ⌊Y⌋₊).filter Ê:=by intro p hp;simp only[ō,cp,Ã,Ä]at hp⊢;refine⟨⟨hp.1,hp.2.1⟩,fun bV=>?_⟩;have h1:(p:ℝ)≤Y:=(Ņ.2 bV.1.2).trans (í (Ô _).le);linarith[hp.2.2]
  have uP:Y≤2*X:=by
   have h1:Æ L≤L:=by have gQ:Æ L*Æ L=L:=Μ Ÿ.le;nlinarith
   exact(î.2 h1).trans (by rw[ĕ ϖ];linarith)
  have tt:(Á 1 ⌊Y⌋₊).filter Ê⊆(Á 1 ⌊2*X⌋₊).filter Ê:=by intro p hp;simp only[Ã,Ä]at hp⊢;exact⟨⟨hp.1.1,hp.1.2.trans (af uP)⟩,hp.2⟩
  have h1:∑p∈ō,(1:ℝ)/(p:ℝ)≤(∑p∈(Á 1 ⌊2*X⌋₊).filter Ê,(1:ℝ)/(p:ℝ))-(∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1:ℝ)/(p:ℝ)):=by have bV:=Ë (f:=fun p:ℕ=>(1:ℝ)/(p:ℝ)) oj (fun _ _ _=>by positivity);linarith[kS tt (f:=fun p:ℕ=>(1:ℝ)/(p:ℝ))]
  have Hi:3≤⌊2*X⌋₊:=į (by have:(10000:ℝ)≤X:=(by linarith[Õ (10000:ℝ)]:(10000:ℝ)≤Â 10000).trans hX;norm_num;linarith);have yq:=a4 ⌊2*X⌋₊ Hi;have nv:=dt Y kJ;have Gr:À (À (⌊2*X⌋₊:ℝ))≤À L+1:=by
   have Ee:À (⌊2*X⌋₊:ℝ)≤2*L:=by
    have h2:À (⌊2*X⌋₊:ℝ)≤À (2*X):=Ï (by exact_mod_cast(by omega:0<⌊2*X⌋₊)) (í (by linarith));rw[Χ (by norm_num) ϖ.ne']at h2;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
    linarith
   have HJ:À (À (⌊2*X⌋₊:ℝ))≤À (2*L):=Ï (Ĵ (by exact_mod_cast(by omega:1<⌊2*X⌋₊))) Ee;rw[Χ (by norm_num) Ÿ.ne']at HJ;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
   linarith
  rw[ù Ÿ.ne' (by linarith[du,bN])];linarith
 have sJ:∑p∈ō,(4:ℝ)/(p:ℝ)^2≤4:=by
  have h1:∑p∈ō,(4:ℝ)/(p:ℝ)^2=4*∑p∈ō,(1:ℝ)/(p:ℝ)^2:=by rw[Þ];refine Ì rfl fun _ _=>by ring
  rw[h1];have h2:∑p∈ō,(1:ℝ)/(p:ℝ)^2≤1:=by
   calc∑p∈ō,(1:ℝ)/(p:ℝ)^2≤∑n∈Á 2 ⌊2*X⌋₊,(1:ℝ)/(n:ℝ)^2:=Ë (fun p hp=>Ä.2 ⟨(ϱ p hp).two_le,(Ä.mp (Ã.mp hp).1).2⟩) (fun _ _ _=>by positivity)
   _≤∑n∈Á 2 ⌊2*X⌋₊,((1:ℝ)/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
    refine Ð fun n hn=>?_;have lz:2≤n:=(Ä.mp hn).1;have þ:(0:ℝ)<(n:ℝ):=by positivity
    have aX:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
    have ζ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[Ź (by omega),Ţ]
    rw[show(1:ℝ)/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ))by field_simp[aX.ne',þ.ne'];linarith];exact ã (by positivity) (by nlinarith)
   _≤1:=by
    clear h1 oh;set M:=⌊2*X⌋₊;induction M with
    |zero=>simp
    |succ m _=>
     by_cases hm:m<1
     ·have:m=0:=by omega
      subst this;simp
     ·have jo:∀K:ℕ,1≤K→∑n∈Á 2 K,((1:ℝ)/((n-1:ℕ):ℝ)-1/(n:ℝ))=1-1/(K:ℝ):=by
       intro K hK;induction K with
       |zero=>omega
       |succ k BD=>
        by_cases hk:k=0;·subst hk;simp
        ·have hI:Á 2 (k+1)=insert (k+1) (Á 2 k):=by ext j;simp only[Ä,â];omega
         rw[hI,å (by simp only[Ä];omega),BD (by omega)];simp only[Đ];ring
      rw[jo (m+1) (by omega)];have:0≤(1:ℝ)/((m+1:ℕ):ℝ):=by positivity
      linarith
  linarith
 have iZ:ï (fun n:ℕ=>‖ţ n‖/(n:ℝ))∧(∑' n:ℕ,‖ţ n‖/(n:ℝ))≤Â 30*(L/À Y):=by
  let a1:ℕ→ℂ:=fun n=>if n=0 then 0 else((1/(n:ℝ):ℝ):ℂ);have q4:∀p∈ō,ï (fun k:ℕ=>‖a1 (p^k)‖):=fun p hp=>by
   have ö:=ϱ p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
   have cm:=ē (by positivity:(0:ℝ)≤1/(p:ℝ)) (by rw[ř ý];exact_mod_cast ö.one_lt);refine cm.congr fun k=>?_;have d7:p^k≠0:=b0 k ö.ne_zero;simp only[a1,ĭ d7,Ø,Ĺ,Ň];exact(Î (by positivity)).symm
  rcases Ν ō ϱ a1 (by simp[a1]) (fun m n _=>by
   by_cases hm:m=0;·subst hm;simp[a1]
   ·by_cases hn:n=0;·subst hn;simp[a1]
    ·simp only[a1,ĭ hm,ĭ hn,ĭ (kw hm hn),ź,sO];push_cast;ring) q4 with⟨ng,tP⟩;have tk:ï (fun n:ℕ=>‖ţ n‖/(n:ℝ)):=by
   refine ng.of_nonneg_of_le (fun _=>by positivity) fun n=>?_;by_cases eA:Í ō n;·have b6:n≠0:=Ù.1 eA.1;simp only[ţ,ğ eA,a1,ĭ b6,Ø,Î (by positivity:(0:ℝ)≤1/(n:ℝ))];exact õ (ų n) (ß n)
   ·simp[ţ,eA]
  refine⟨tk,?_⟩;have zr:(∑' n:ℕ,‖ţ n‖/(n:ℝ))≤∑' n:ℕ,if Í ō n then‖a1 n‖else 0:=by
   refine gG (fun n=>?_) tk ng;by_cases eA:Í ō n;·have b6:n≠0:=Ù.1 eA.1;simp only[ţ,ğ eA,a1,ĭ b6,Ø,Î (by positivity:(0:ℝ)≤1/(n:ℝ))];exact õ (ų n) (ß n)
   ·simp[ţ,eA]
  have g9:(∑' n:ℕ,if Í ō n then‖a1 n‖else 0)=(∏p∈ō,∑' k:ℕ,a1 (p^k)).re:=by
   rw[tP,sU (rj (ng.congr fun n=>by split_ifs<;>simp))];refine ό fun n=>?_;by_cases eA:Í ō n;·simp only[ğ eA,a1,ĭ (Ù.1 eA.1),bX,Ø,Î (by positivity:(0:ℝ)≤1/(n:ℝ))]
   ·simp[eA]
  have g':‖∏p∈ō,∑' k:ℕ,a1 (p^k)‖≤Â 30*(L/À Y):=by
   rw[eR];calc
   ∏p∈ō,‖∑' k:ℕ,a1 (p^k)‖≤∏p∈ō,Â ((1:ℝ)/(p:ℝ)+4/(p:ℝ)^2):=by
    refine ŉ (fun _ _=>Û _) fun p hp=>?_;have ö:=ϱ p hp;have iA:(2:ℝ)≤(p:ℝ):=by exact_mod_cast ö.two_le
    have hl:0<1-1/(p:ℝ):=by have:1/(p:ℝ)≤1/2:=ã (by norm_num) iA;linarith
    have hF:‖∑' k:ℕ,a1 (p^k)‖≤(1-1/(p:ℝ))⁻¹:=by
     calc‖∑' k:ℕ,a1 (p^k)‖≤∑' k:ℕ,‖a1 (p^k)‖:=Α (q4 p hp)
     _=∑' k:ℕ,((1:ℝ)/(p:ℝ))^k:=ό fun k=>by have d7:p^k≠0:=b0 k ö.ne_zero;simp only[a1,ĭ d7,Ø,Ĺ,Ň];exact Î (by positivity)
     _=(1-1/(p:ℝ))⁻¹:=Γ (by positivity) (by linarith)
    refine hF.trans ?_;rw[ri hl];have fv:=Õ ((1:ℝ)/(p:ℝ)+4/(p:ℝ)^2);have ů:1≤(1-1/(p:ℝ))*(1+1/(p:ℝ)+4/(p:ℝ)^2):=by
     have bf:(1-1/(p:ℝ))*(1+1/(p:ℝ)+4/(p:ℝ)^2)=1+(3*(p:ℝ)-4)/(p:ℝ)^3:=by field_simp[(by linarith:(p:ℝ)≠0)];ring
     rw[bf];have:0≤(3*(p:ℝ)-4)/(p:ℝ)^3:=ń (by linarith) (by positivity);linarith
    exact ů.trans (Ç (by linarith) hl.le)
   _=Â (∑p∈ō,((1:ℝ)/(p:ℝ)+4/(p:ℝ)^2)):=(aw _ _).symm
   _≤Â (À (L/À Y)+30):=by rw[Ā];exact î.2 (by linarith)
   _=Â 30*(L/À Y):=by rw[ñ,ĕ (Ϫ Ÿ (by linarith[du,bN]))];ring
  exact zr.trans (g9▸(aB _).trans g')
 refine⟨iZ,?_⟩;intro α t yk s1 ht Ϩ;have Δ:0<α:=à (by positivity) yk;have jl:α≤1:=s1.trans (by rw[Ű (by positivity)];have:(1:ℝ)≤L^(3/4:ℝ):=Ϯ (by linarith) (by norm_num);linarith);have Da:ţ 0=0:=by simp[ţ,Í]
 have lT:∀σ u:ℝ,1≤σ→‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-((σ:ℂ)+Å*u))‖≤Â (∑p∈ō,((h p*È (-Å*u*À (p:ℝ))).re*(p:ℝ)^(-σ)+4/(p:ℝ)^2)):=by
  intro σ u H9;set s:ℂ:=(σ:ℂ)+Å*u;have lu:1≤ s.re:=by simp[s,H9]
  have jr:-s≠0:=by intro h0;have:=dp dM h0;simp[s]at this;linarith
  have cr:∀m n:ℕ,Ľ m n→(h (m*n)*((m*n:ℕ):ℂ)^(-s))=(h m*((m:ℝ):ℂ)^(-s))*(h n*((n:ℝ):ℂ)^(-s)):=by
   intro m n _;by_cases hm:m=0;·subst hm;simp[fm jr]
   ·by_cases hn:n=0;·subst hn;simp[fm jr]
    ·rw[ϰ m n,ź,←Ć m,←Ć n,ŧ (ß m) (ß n)];ring
  have cJ:∀p∈ō,ï (fun k:ℕ=>‖h (p^k)*(((p^k:ℕ):ℝ):ℂ)^(-s)‖):=fun p hp=>by
   have ö:=ϱ p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
   have cm:=ē (by positivity:(0:ℝ)≤1/(p:ℝ)) (by rw[ř ý];exact_mod_cast ö.one_lt);refine cm.of_nonneg_of_le (fun _=>Û _) fun k=>?_;rw[ä,Ĕ (by exact_mod_cast Ŋ ö.pos k:(0:ℝ)<((p^k:ℕ):ℝ))];have pG:(-s).re=-σ:=by simp[s]
   rw[pG,Ĺ,Ň];have nl:((p:ℝ)^k)^(-σ)≤((p:ℝ)⁻¹)^k:=by rw[←χ ((p:ℝ)) k,←Ϡ ý.le,←ļ (p:ℝ),←χ _ k,←Ϡ ý.le];exact ê (by exact_mod_cast ö.one_lt.le) (by nlinarith[ß (α:=ℝ) k])
   calc‖h (p^k)‖*((p:ℝ)^k)^(-σ)≤1*((p:ℝ)⁻¹)^k:=Ĝ (ų _) nl (by positivity) Œ
   _=1/(p:ℝ)^k:=by rw[ĳ,KY,ϴ]
  have zO:=Ν ō ϱ (fun n=>h n*((n:ℝ):ℂ)^(-s)) (by simp[ei]) cr cJ;have g8:(∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-s))=∏p∈ō,∑' k:ℕ,h (p^k)*((p:ℝ):ℂ)^(-(k:ℂ)*s):=by
   have h1:(fun b:ℕ=>ţ b*((b:ℝ):ℂ)^(-s))=fun b=>if Í ō b then h b*((b:ℝ):ℂ)^(-s)else 0:=by funext b;simp only[ţ];split_ifs<;>simp
   rw[h1,←zO.2];refine ai rfl fun p hp=>ό fun k=>?_;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast(ϱ p hp).pos
   congr 1;rw[Ĺ,æ (by exact_mod_cast(Ŋ ý k).ne'),æ (by exact_mod_cast ý.ne'),←ā (Ŋ ý k).le,←ā ý.le,ı];congr 1;push_cast;ring
  rw[g8,eR,aw];refine ŉ (fun _ _=>Û _) fun p hp=>?_;have ö:=ϱ p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
  have hb:=(cU p ö (i3 p hp) h ei ų s lu).2.2 lu;have g9:(h p*((p:ℝ):ℂ)^(-s)).re=(h p*È (-Å*u*À (p:ℝ))).re*(p:ℝ)^(-σ):=by
   have uB:((p:ℝ):ℂ)^(-s)=(((p:ℝ)^(-σ):ℝ):ℂ)*È (-Å*u*À (p:ℝ)):=by
    rw[æ (by exact_mod_cast ý.ne'),←ā ý.le,ė ý (-σ)];have ũ:(À (p:ℝ):ℂ)*-s=((À (p:ℝ)*-σ:ℝ):ℂ)+(-Å*u*À (p:ℝ)):=by simp[s];push_cast;ring
    rw[ũ,Ĳ,Η]
   rw[uB,←ķ,Ş (h p),ķ,Complex.re_ofReal_mul,Ş]
  rwa[g9]at hb
 constructor
 ·set f2:ℝ:=1/(4*Æ L);have sb:0<f2:=by positivity
  have w0:∀u:ℝ,|u-t|≤f2/2→‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+Å*u))‖≤Â 50*(L/À Y)*Â (-(ĵ-Ϩ-1)):=by
   intro u hu;have yu:|u|≤X/4:=by
    have h1:|u|≤|t|+|u-t|:=by simpa[HY]using gu t (u-t)
    have x7:L≤X/4:=by have h4:=a3 Ÿ.le 3;simp[ŕ,gx]at h4;rw[ĕ ϖ]at h4;nlinarith
    have IQ:f2/2≤1:=by have:f2≤1:=dc (by linarith) (by positivity);linarith
    linarith
   have Bn:(∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1-(h p*È (-Å*u*À (p:ℝ))).re)/(p:ℝ))-Ϩ≤1:=by
    rw[show(∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1-(h p*È (-Å*u*À (p:ℝ))).re)/(p:ℝ))-Ϩ=∑p∈(Á 1 ⌊Y⌋₊).filter Ê,((h p*È (-Å*t*À (p:ℝ))).re-(h p*È (-Å*u*À (p:ℝ))).re)/(p:ℝ)by simp only[Ϩ,←ć];refine Ì rfl fun _ _=>by ring];have g_:∀p∈(Á 1 ⌊Y⌋₊).filter Ê,((h p*È (-Å*t*À (p:ℝ))).re-(h p*È (-Å*u*À (p:ℝ))).re)/(p:ℝ)≤|u-t| *(À (p:ℝ)/(p:ℝ)):=by
     intro p hp;have ö:=(Ã.mp hp).2;have h1:(h p*È (-Å*t*À (p:ℝ))).re-(h p*È (-Å*u*À (p:ℝ))).re≤‖h p*(È (-Å*t*À (p:ℝ))-È (-Å*u*À (p:ℝ)))‖:=by rw[←l9,←va];exact aB _
     have h2:‖È (-Å*t*À (p:ℝ))-È (-Å*u*À (p:ℝ))‖≤|u-t| *À (p:ℝ):=by
      set dR:=-t*À (p:ℝ);set dq:=-u*À (p:ℝ);have h3:È (-Å*t*À (p:ℝ))-È (-Å*u*À (p:ℝ))=È ((dq:ℂ)*I)*(È (((dR-dq:ℝ):ℂ)*I)-1):=by rw[va,Ō,←Ĳ];congr 1<;>congr 1<;>simp only[dR,dq]<;>push_cast<;>ring
      rw[h3,ä,ç,ĳ];have h4:È (((dR-dq:ℝ):ℂ)*I)-1=È ((((dR-dq)/2:ℝ):ℂ)*I)*(2*I*(gH ((dR-dq)/2):ℂ)):=by
       have yH:È ((((dR-dq)/2:ℝ):ℂ)*I)-È (((-((dR-dq)/2):ℝ):ℂ)*I)=2*I*(gH ((dR-dq)/2):ℂ):=by rw[jW,jW,←qx,←qw,←qx,←qw,Real.cos_neg,Real.sin_neg];push_cast;ring
       rw[←yH,va,←Ĳ,←Ĳ];have ha:(((dR-dq)/2:ℝ):ℂ)*I+(((dR-dq)/2:ℝ):ℂ)*I=((dR-dq:ℝ):ℂ)*I:=by push_cast;ring
       have hb:(((dR-dq)/2:ℝ):ℂ)*I+(((-((dR-dq)/2):ℝ):ℂ)*I)=0:=by push_cast;ring
       rw[ha,hb,dN]
      rw[h4,ä,ç,ĳ,ä,ä,qy,Complex.norm_I,Ō,Ø,vq];have h7:|gH ((dR-dq)/2)|≤|(dR-dq)/2|:=sB;rw[vc,Ψ (by norm_num:(0:ℝ)<2)]at h7;have h8:|dR-dq|=|u-t| *À (p:ℝ):=by simp only[dR,dq];rw[show-t*À (p:ℝ)- -u*À (p:ℝ)=(u-t)*À (p:ℝ)by ring,c2,Ŝ (Ö (by exact_mod_cast ö.one_le))]
      linarith
     have h3:‖h p*(È (-Å*t*À (p:ℝ))-È (-Å*u*À (p:ℝ)))‖≤|u-t| *À (p:ℝ):=by
      rw[ä];calc‖h p‖*‖_‖≤1*(|u-t| *À (p:ℝ)):=Ĝ (ų p) h2 (Û _) Œ
      _=|u-t| *À (p:ℝ):=ĳ _
     calc _≤(|u-t| *À (p:ℝ))/(p:ℝ):=õ (h1.trans h3) (ß p)
     _=|u-t| *(À (p:ℝ)/(p:ℝ)):=by ring
    have DF:1≤⌊Y⌋₊:=į (by have:(1:ℝ)≤Y:=a7 (by positivity);exact_mod_cast this);calc∑p∈(Á 1 ⌊Y⌋₊).filter Ê,_≤∑p∈(Á 1 ⌊Y⌋₊).filter Ê,|u-t| *(À (p:ℝ)/(p:ℝ)):=Ð g_
    _=|u-t| *∑p∈(Á 1 ⌊Y⌋₊).filter Ê,À (p:ℝ)/(p:ℝ):=by rw[←Þ]
    _≤(f2/2)*(4*(À (⌊Y⌋₊:ℝ)+2)):=Ĝ hu (by have oF:0≤À (⌊Y⌋₊:ℝ):=Ö (by exact_mod_cast DF);linarith[ť ⌊Y⌋₊ DF]) (ó fun p hp=>ń (Ö (by exact_mod_cast(Ã.mp hp).2.one_le)) (ß p)) (by positivity)
    _≤(1/(8*Æ L))*(8*Æ L):=by
     have CE:À (⌊Y⌋₊:ℝ)≤Æ L:=by have:=Ï (by exact_mod_cast(by omega:0<⌊Y⌋₊)) (í (Ô _).le);rwa[ì]at this
     have hT:f2/2=1/(8*Æ L):=by simp only[f2];ring
     rw[hT];exact Ç (by linarith) (by positivity)
    _=1:=by field_simp[(by linarith:Æ L≠0)]
   have Hv:ĵ-Ϩ-1≤∑p∈ō,(1-(h p*È (-Å*u*À (p:ℝ))).re)/(p:ℝ):=by
    have Ky:=dH u yu;have yC:(Á 1 ⌊X⌋₊).filter Ê⊆(Á 1 ⌊Y⌋₊).filter Ê∪ō:=by
     intro p hp;simp only[Ğ,Ã,Ä,ō]at hp⊢;by_cases np:(p:ℝ)≤Y;·left;exact⟨⟨hp.1.1,į np⟩,hp.2⟩
     ·right;exact⟨⟨hp.1.1,hp.1.2.trans (af (by linarith))⟩,hp.2,ec np⟩
    have gh:∀p∈(Á 1 ⌊Y⌋₊).filter Ê∪ō,0≤(1-(h p*È (-Å*u*À (p:ℝ))).re)/(p:ℝ):=fun p _=>by
     have pG:(h p*È (-Å*u*À (p:ℝ))).re≤1:=by
      calc _≤‖h p*È (-Å*u*À (p:ℝ))‖:=aB _
      _=‖h p‖*‖È (((-u*À (p:ℝ):ℝ):ℂ)*I)‖:=by rw[ä];congr 3;push_cast;ring
      _=‖h p‖*1:=by rw[ç]
      _≤1:=by linarith[ų p]
     exact ń (by linarith) (ß p)
    have b':ϊ ((Á 1 ⌊Y⌋₊).filter Ê) ō:=by rw[č];intro p h1 h2;simp only[Ã,Ä,ō]at h1 h2;have:(p:ℝ)≤Y:=(Ņ.2 h1.1.2).trans (í (Ô _).le);linarith[h2.2.2]
    have bT:=Ë yC (fun p hp _=>gh p hp);rw[Ŏ b']at bT;linarith
   have zR:=lT 1 u aA;have GQ:‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+Å*u))‖≤Â (∑p∈ō,((h p*È (-Å*u*À (p:ℝ))).re*(p:ℝ)^(-1:ℝ)+4/(p:ℝ)^2)):=by simpa using zR
   refine GQ.trans ?_;rw[Ā];have v3:∑p∈ō,(h p*È (-Å*u*À (p:ℝ))).re*(p:ℝ)^(-1:ℝ)=(∑p∈ō,(1:ℝ)/(p:ℝ))-∑p∈ō,(1-(h p*È (-Å*u*À (p:ℝ))).re)/(p:ℝ):=by rw[←ć];refine Ì rfl fun p _=>?_;rw[ļ];ring
   rw[v3];calc Â ((∑p∈ō,(1:ℝ)/(p:ℝ))-(∑p∈ō,(1-(h p*È (-Å*u*À (p:ℝ))).re)/(p:ℝ))+∑p∈ō,(4:ℝ)/(p:ℝ)^2)≤Â (À (L/À Y)+50-(ĵ-Ϩ-1)):=î.2 (by linarith)
   _=Â 50*(L/À Y)*Â (-(ĵ-Ϩ-1)):=by rw[qo,ñ,ñ,ĕ (Ϫ Ÿ (by linarith[du,bN]))];ring
  have FV:=ep α f2 (Â 50*(L/À Y)*Â (-(ĵ-Ϩ-1))) Δ sb (by positivity) ţ Da iZ.1 t w0;have BN:(2*α/f2)*(∑' n:ℕ,‖ţ n‖/(n:ℝ))≤Â 50*(L/À Y)*L^(-(1/4:ℝ)):=by
   have HD:2*α/f2≤L^(-(1/4:ℝ)):=by
    have h1:2*α/f2=8*α*Æ L:=by simp only[f2];field_simp[(by linarith:Æ L≠0)];ring
    rw[h1];have h2:Æ L/L^(3/4:ℝ)=L^(-(1/4:ℝ)):=by rw[ŭ,←A0 Ÿ];norm_num
    calc 8*α*Æ L≤8*(1/(10*L^(3/4:ℝ)))*Æ L:=by gcongr
    _=(8/10:ℝ)*(Æ L/L^(3/4:ℝ)):=by ring
    _≤1*L^(-(1/4:ℝ)):=by rw[h2];gcongr;norm_num
    _=L^(-(1/4:ℝ)):=ĳ _
   calc(2*α/f2)*(∑' n:ℕ,‖ţ n‖/(n:ℝ))≤L^(-(1/4:ℝ))*(Â 30*(L/À Y)):=Ĝ HD iZ.2 (dO fun n=>ń (Û _) (ß n)) (by positivity)
   _≤L^(-(1/4:ℝ))*(Â 50*(L/À Y)):=by refine Ç (Ñ (î.2 (by norm_num)) (by positivity)) (by positivity)
   _=Â 50*(L/À Y)*L^(-(1/4:ℝ)):=by ring
  linarith
 ·have ES:=lT (1+α) t (by linarith);have GP:‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t))‖≤Â (∑p∈ō,((h p*È (-Å*t*À (p:ℝ))).re*(p:ℝ)^(-(1+α))+4/(p:ℝ)^2)):=by simpa[kP]using ES
  refine GP.trans ?_;rw[Ā];have pF:∑p∈ō,(h p*È (-Å*t*À (p:ℝ))).re*(p:ℝ)^(-(1+α))≤∑p∈ō,(p:ℝ)^(-(1+α)):=by
   refine Ð fun p _=>?_;have pG:(h p*È (-Å*t*À (p:ℝ))).re≤1:=by
    calc _≤‖h p*È (-Å*t*À (p:ℝ))‖:=aB _
    _=‖h p‖*‖È (((-t*À (p:ℝ):ℝ):ℂ)*I)‖:=by rw[ä];congr 3;push_cast;ring
    _=‖h p‖*1:=by rw[ç]
    _≤1:=by linarith[ų p]
   exact(Ñ pG (by positivity)).trans (by rw[ĳ])
  set Z:=Â (1/α);have Ε:∑p∈ō,(p:ℝ)^(-(1+α))=(∑p∈ō.filter (fun p:ℕ=>(p:ℝ)≤Z),(p:ℝ)^(-(1+α)))+(∑p∈ō.filter (fun p:ℕ=>Z<(p:ℝ)),(p:ℝ)^(-(1+α))):=by
   rw[←Ŏ (Υ.2 fun _ _ h1 h2=>by linarith)];congr 1;ext p;simp only[Ğ,Ã];constructor
   ·intro hp;by_cases bV:(p:ℝ)≤Z;·exact Or.inl ⟨hp,bV⟩
    ·exact Or.inr ⟨hp,ec bV⟩
   ·rintro(⟨hp,_⟩|⟨hp,_⟩)<;>exact hp
  have B':∑p∈ō.filter (fun p:ℕ=>Z<(p:ℝ)),(p:ℝ)^(-(1+α))≤32:=by
   have ő:ō.filter (fun p:ℕ=>Z<(p:ℝ))⊆(Á 1 ⌊2*X⌋₊).filter (fun p:ℕ=>Ê p∧Z<(p:ℝ)):=by intro p hp;simp only[ō,Ã]at hp⊢;exact⟨hp.1.1,hp.1.2.1,hp.2⟩
   exact(Ë ő fun _ _ _=>by positivity).trans (eF X α ((î.2 (by norm_num:(100:ℝ)≤10000)).trans hX) Δ jl)
  have B_:∑p∈ō.filter (fun p:ℕ=>(p:ℝ)≤Z),(p:ℝ)^(-(1+α))≤À ((1/α)/À Y)+30:=by
   have q5:Y≤Z:=by
    refine î.2 ?_;rw[ă Δ];have ge:Æ L≤L^(3/4:ℝ):=by rw[ŭ];exact ê (by linarith) (by norm_num)
    have h1:=(ă (by positivity:(0:ℝ)<10*L^(3/4:ℝ))).1 s1;nlinarith
   have oj:ō.filter (fun p:ℕ=>(p:ℝ)≤Z)⊆(Á 1 ⌊Z⌋₊).filter Ê\(Á 1 ⌊Y⌋₊).filter Ê:=by intro p hp;simp only[ō,cp,Ã,Ä]at hp⊢;refine⟨⟨⟨hp.1.2.1.pos,į hp.2⟩,hp.1.2.1⟩,fun bV=>?_⟩;have:(p:ℝ)≤Y:=(Ņ.2 bV.1.2).trans (í (Ô _).le);linarith[hp.1.2.2]
   have tt:(Á 1 ⌊Y⌋₊).filter Ê⊆(Á 1 ⌊Z⌋₊).filter Ê:=by intro p hp;simp only[Ã,Ä]at hp⊢;exact⟨⟨hp.1.1,hp.1.2.trans (af q5)⟩,hp.2⟩
   have EK:∑p∈ō.filter (fun p:ℕ=>(p:ℝ)≤Z),(p:ℝ)^(-(1+α))≤∑p∈ō.filter (fun p:ℕ=>(p:ℝ)≤Z),(1:ℝ)/(p:ℝ):=by refine Ð fun p hp=>?_;have ö:=(Ã.mp (Ã.mp hp).1).2.1;rw[ϴ,←ļ (p:ℝ)];exact ê (by exact_mod_cast ö.one_lt.le) (by linarith)
   have Kw:3≤⌊Z⌋₊:=į (by have:(100:ℝ)≤Z:=((by linarith[Õ (100:ℝ)]:(100:ℝ)≤Â 100).trans kJ).trans q5;norm_num;linarith);have yq:=a4 ⌊Z⌋₊ Kw;have nv:=dt Y kJ;have IA:À (À (⌊Z⌋₊:ℝ))≤À (1/α):=by
    have h1:À (⌊Z⌋₊:ℝ)≤1/α:=by have:=Ï (by exact_mod_cast(by omega:0<⌊Z⌋₊)) (í (Ô _).le);rwa[ì]at this
    exact Ï (Ĵ (by exact_mod_cast(by omega:1<⌊Z⌋₊))) h1
   have cn:=Ë (f:=fun p:ℕ=>(1:ℝ)/(p:ℝ)) oj (fun _ _ _=>by positivity);rw[ù (by positivity) (by linarith[du,bN])];linarith[kS tt (f:=fun p:ℕ=>(1:ℝ)/(p:ℝ))]
  calc Â ((∑p∈ō,(h p*È (-Å*t*À (p:ℝ))).re*(p:ℝ)^(-(1+α)))+∑p∈ō,(4:ℝ)/(p:ℝ)^2)≤Â (À ((1/α)/À Y)+70):=î.2 (by linarith)
  _=Â 70*(1/α)/À Y:=by rw[ñ,ĕ (Ϫ (by positivity) (by linarith[du,bN]))];ring
lemma eO(X Y:ℝ)(hX:Â 10000≤X)(gk:0<Y)(Ē:sS ℕ)(gm:∀a b:ℕ,(∀p:ℕ,p.Prime→p∣b→Y<(p:ℝ))→(a*b∈Ē↔a∈Ē))(h:ℕ→ℂ)(ei:h 1=1)(ϰ:∀m n:ℕ,h (m*n)=h m*h n)(ų:∀n:ℕ,‖h n‖≤1)(s:ℂ)(hs:1<s.re):let iF:=(Á 1 ⌊Y⌋₊).filter Ê;let ō:=(Á 1 ⌊2*X⌋₊).filter (fun p=>Ê p∧Y<(p:ℝ));let bi:ℕ→ℂ:=fun a=>if 1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē then h a else 0;let ţ:ℕ→ℂ:=fun b=>if Í ō b then h b else 0;let co:ℕ→ℂ:=fun n=>if Í (iF∪ō) n∧n∈Ē then h n else 0;let cY:ℕ→ℝ:=fun n=>∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ);(∑' n:ℕ,(co n*(cY n:ℂ))*((n:ℝ):ℂ)^(-s))=(∑' a:ℕ,bi a*((a:ℝ):ℂ)^(-s))*(∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-s))*(∑' m:ℕ,(ţ m*(Λ m:ℂ))*((m:ℝ):ℂ)^(-s)):=by
 intro iF ō bi ţ co cY;have fk:∀p∈ō,Ê p:=fun p hp=>(Ã.mp hp).2.1;have fZ:∀a:ℕ,Í iF a↔1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y):=by
  intro a;constructor;·rintro⟨jf,eA⟩;refine⟨jf,fun p hp gC=>?_⟩;have cZ:=eA p (è.2 ⟨hp,gC,Ù.1 jf⟩);exact(Ņ.2 (Ä.mp (Ã.mp cZ).1).2).trans (í gk.le)
  ·rintro⟨jf,eA⟩;refine⟨jf,fun p hp=>?_⟩;have ö:=Ú hp;exact Ã.2 ⟨Ä.2 ⟨ö.pos,į (eA p ö (ò hp))⟩,ö⟩
 have j7:(∑' b:ℕ,(ţ b*(À (b:ℝ):ℂ))*((b:ℝ):ℂ)^(-s))=(∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-s))*(∑' m:ℕ,(ţ m*(Λ m:ℂ))*((m:ℝ):ℂ)^(-s)):=by
  let a:ℕ→ℂ:=fun n=>h n*((n:ℝ):ℂ)^(-s);have jf:a 1=1:=by simp[a,ei]
  have jr:-s≠0:=by intro h0;have:=dp dM h0;simp at this;linarith
  have cr:∀m n:ℕ,Ľ m n→a (m*n)=a m*a n:=fun m n _=>by
   by_cases hm:m=0;·subst hm;simp[a,fm jr]
   ·by_cases hn:n=0;·subst hn;simp[a,fm jr]
    ·simp only[a,ϰ m n];rw[show(((m*n:ℕ):ℝ):ℂ)=((m:ℝ):ℂ)*((n:ℝ):ℂ)by push_cast;ring,ŧ (ß m) (ß n)];ring
  have nE:∀(p:ℕ),p.Prime→∀k:ℕ,a (p^k)=(h p*((p:ℝ):ℂ)^(-s))^k:=by
   intro p hp k;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
   have J9:h (p^k)=(h p)^k:=by induction k with|zero=>simp[ei]|succ j ih=>rw[ql,ϰ,ih,ql]
   have uB:(((p^k:ℕ):ℝ):ℂ)^(-s)=(((p:ℝ):ℂ)^(-s))^k:=by rw[Ĺ,æ (by exact_mod_cast(Ŋ ý k).ne'),æ (by exact_mod_cast ý.ne'),←pn,←ā (Ŋ ý k).le,←ā ý.le,ı];congr 1;push_cast;ring
   simp only[a,J9,uB,aP]
  have j5:∀p∈ō,‖h p*((p:ℝ):ℂ)^(-s)‖<1:=fun p hp=>by
   have ö:=fk p hp;have ý:(0:ℝ)<(p:ℝ):=by exact_mod_cast ö.pos
   rw[ä,Ĕ ý,bk,Ł ý.le];have h1:(1:ℝ)<(p:ℝ)^s.re:=li (by exact_mod_cast ö.one_lt) (by linarith);calc‖h p‖*((p:ℝ)^s.re)⁻¹≤1*((p:ℝ)^s.re)⁻¹:=Ñ (ų p) (by positivity)
   _=((p:ℝ)^s.re)⁻¹:=ĳ _
   _<1:=sQ h1
  have cJ:∀p∈ō,ï (fun k:ℕ=>‖a (p^k)‖):=fun p hp=>by have h1:=ē (Û _) (j5 p hp);exact h1.congr fun k=>by rw[nE p (fk p hp) k,xj]
  have lf:∀p∈ō,ï (fun k:ℕ=>(k:ℝ)*À (p:ℝ)*‖a (p^k)‖):=fun p hp=>by have h1:=(jZ (r:=‖h p*((p:ℝ):ℂ)^(-s)‖) (by rw[Î (Û _)];exact j5 p hp)).summable.mul_right (À (p:ℝ));exact h1.congr fun k=>by rw[nE p (fk p hp) k,xj];ring
  have q2:∀p∈ō,∑' k:ℕ,a (p^k)=(1-h p*((p:ℝ):ℂ)^(-s))⁻¹:=fun p hp=>by simp_rw[nE p (fk p hp)];exact nV (j5 p hp)
  have q3:∀p∈ō,∑' k:ℕ,a (p^k)≠0:=fun p hp=>by rw[q2 p hp];refine cN (LC.2 fun h1=>?_);have:=j5 p hp;rw[←h1,ef]at this;exact lt_irrefl 1 this
  have zO:=Ν ō fk a jf cr cJ;have JY:=aY ō fk a jf cr cJ lf q3;have Jr:=dJ ō fk h ų s hs;have rU:ţ=fun n=>if Í ō n then∏p∈n.primeFactors,(h p)^(n.factorization p)else 0:=by
   funext n;simp only[ţ];split_ifs with eA;·exact(eG h ei ϰ n eA.1).symm
   ·rfl
  have it:(∑' b:ℕ,(ţ b*(À (b:ℝ):ℂ))*((b:ℝ):ℂ)^(-s))=∑' n:ℕ,if Í ō n then a n*(À (n:ℝ):ℂ)else 0:=by refine ό fun n=>?_;simp only[ţ,a];split_ifs<;>ring
  have tH:(∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-s))=∏p∈ō,∑' k:ℕ,a (p^k):=by rw[zO.2];refine ό fun n=>?_;simp only[ţ,a];split_ifs<;>simp
  rw[it,JY.2,←tH,rU,Jr];congr 1;refine Ì rfl fun p hp=>?_;set z:=h p*((p:ℝ):ℂ)^(-s);have nM:1-z≠0:=LC.2 fun h1=>by have:=j5 p hp;change‖z‖<1 at this;rw[←h1,ef]at this;exact lt_irrefl 1 this
  have jv:(∑' k:ℕ,a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))=(z*(À (p:ℝ):ℂ))/(1-z)^2:=by
   have h1:=(jZ (j5 p hp)).mul_right (À (p:ℝ):ℂ);have ũ:(fun k:ℕ=>a (p^k)*(((k:ℝ)*À (p:ℝ):ℝ):ℂ))=fun k:ℕ=>((k:ℂ)*z^k)*(À (p:ℝ):ℂ):=by funext k;rw[nE p (fk p hp) k];simp only[z,cS,Ć];ring
   rw[ũ,h1.tsum_eq];ring
  rw[jv,q2 p hp,div_inv_eq_mul];simp only[z];field_simp[nM]
 rw[ķ,←j7];have bT:ï (fun a:ℕ=>‖bi a*((a:ℝ):ℂ)^(-s)‖):=by
  have s4:=aL.2 hs;refine s4.of_nonneg_of_le (fun _=>Û _) fun a=>?_;by_cases ha:a=0;·subst ha;simp[bi];positivity
  ·have bw:(0:ℝ)<(a:ℝ):=by exact_mod_cast(by omega:0<a)
   rw[ä,Ĕ bw,bk,Ł bw.le];have ki:‖bi a‖≤1:=by simp only[bi];split_ifs;exact ų a;simp
   calc‖bi a‖*((a:ℝ)^s.re)⁻¹≤1*((a:ℝ)^s.re)⁻¹:=Ñ ki (by positivity)
   _=((a:ℝ)^s.re)⁻¹:=ĳ _
 have ld:ï (fun b:ℕ=>‖(ţ b*(À (b:ℝ):ℂ))*((b:ℝ):ℂ)^(-s)‖):=by
  set ε:=(s.re-1)/2;have Fq:0<ε:=by simp only[ε];linarith
  have s4:=(aL.2 (show 1<1+ε by linarith)).mul_left (1/ε);refine s4.of_nonneg_of_le (fun _=>Û _) fun b=>?_;by_cases hb:b=0;·subst hb;simp[ţ,Í];positivity
  ·have cI:(0:ℝ)<(b:ℝ):=by positivity
   have uH:1≤b:=by omega
   rw[ä,ä,Ø,Î (Ö (by exact_mod_cast uH)),Ĕ cI,bk,Ł cI.le];have ki:‖ţ b‖≤1:=by simp only[ţ];split_ifs;exact ų b;simp
   have bv:À (b:ℝ)≤(1/ε)*(b:ℝ)^ε:=by
    have h1:À ((b:ℝ)^ε)≤(b:ℝ)^ε:=by linarith[Ò (ü cI ε)]
    rw[bY cI]at h1;rw[ϴ,inv_mul_eq_div,ă Fq];linarith
   have nm:(b:ℝ)^ε*((b:ℝ)^s.re)⁻¹=((b:ℝ)^(1+ε))⁻¹:=by rw[show s.re=(1+ε)+ε by simp only[ε];ring,Į cI,mul_inv];field_simp[(ü cI ε).ne',(ü cI (1+ε)).ne']
   calc‖ţ b‖*À (b:ℝ)*((b:ℝ)^s.re)⁻¹≤1*((1/ε)*(b:ℝ)^ε)*((b:ℝ)^s.re)⁻¹:=by gcongr
   _=(1/ε)*((b:ℝ)^ε*((b:ℝ)^s.re)⁻¹):=by ring
   _=(1/ε)*((b:ℝ)^(1+ε))⁻¹:=by rw[nm]
 rw[nN bT ld];refine Ϣ (fun p=>p.1.1*p.1.2) ?_ ?_ ?_
 ·rintro⟨⟨ϋ,jM⟩,ay⟩⟨⟨a₂,b₂⟩,h₂⟩ũ;dsimp only at ũ;simp only[ċ,dP,gX,qp]at ay h₂;have o2:Í iF ϋ:=(fZ ϋ).2 ⟨by by_contra h;exact ay.1.1 (by simp[bi,h]),by by_contra h;exact ay.1.1 (by simp[bi,h])⟩;have uI:Í iF a₂:=(fZ a₂).2 ⟨by by_contra h;exact h₂.1.1 (by simp[bi,h]),by by_contra h;exact h₂.1.1 (by simp[bi,h])⟩;have o0:Í ō jM:=by by_contra h;exact ay.2.1.1 (by simp[ţ,h])
  have oZ:Í ō b₂:=by by_contra h;exact h₂.2.1.1 (by simp[ţ,h])
  have qc:Ľ ϋ b₂:=aU.2 (by by_contra d7;have hp:=bD d7;have JM:(fz (jg ϋ b₂):ℝ)≤Y:=((fZ ϋ).1 o2).2 _ hp ((Ϗ _).trans (eg _ _));have JJ:Y<(fz (jg ϋ b₂):ℝ):=(Ã.mp (oZ.2 _ (è.2 ⟨hp,(Ϗ _).trans (bc _ _),Ù.1 oZ.1⟩))).2.2;linarith);have qb:Ľ a₂ jM:=aU.2 (by by_contra d7;have hp:=bD d7;have JL:(fz (jg a₂ jM):ℝ)≤Y:=((fZ a₂).1 uI).2 _ hp ((Ϗ _).trans (eg _ _));have JK:Y<(fz (jg a₂ jM):ℝ):=(Ã.mp (o0.2 _ (è.2 ⟨hp,(Ϗ _).trans (bc _ _),Ù.1 o0.1⟩))).2.2;linarith);have jG:ϋ=a₂:=gT (qc.dvd_of_dvd_mul_right (by rw[←ũ];exact bB ϋ jM)) (qb.dvd_of_dvd_mul_right (by rw[ũ];exact bB a₂ b₂));have uG:jM=b₂:=ο o2.1 (by rw[←jG]at ũ;exact ũ);exact Subtype.ext (Prod.ext jG uG)
 ·intro n hn;simp only[ċ,dP]at hn;have jq:Í (iF∪ō) n∧n∈Ē:=by by_contra bh;exact hn (by simp[co,bh])
  set a:=∏p∈n.primeFactors.filter (fun p=>p∈iF),p^(n.factorization p);set b:=∏p∈n.primeFactors.filter (fun p=>p∈ō),p^(n.factorization p);have b':ϊ (n.primeFactors.filter (fun p=>p∈iF)) (n.primeFactors.filter (fun p=>p∈ō)):=by rw[č];intro p h1 h2;have bV:(p:ℝ)≤Y:=(Ņ.2 (Ä.mp (Ã.mp (Ã.mp h1).2).1).2).trans (í gk.le);have rT:Y<(p:ℝ):=(Ã.mp (Ã.mp h2).2).2.2;linarith
  have bu:n.primeFactors.filter (fun p=>p∈iF)∪n.primeFactors.filter (fun p=>p∈ō)=n.primeFactors:=by
   ext p;simp only[Ğ,Ã];constructor;·rintro(⟨hp,_⟩|⟨hp,_⟩)<;>exact hp
   ·intro hp;rcases Ğ.1 (jq.1.2 p hp)with h1|h2;·exact Or.inl ⟨hp,h1⟩
    ·exact Or.inr ⟨hp,h2⟩
  have je:a*b=n:=by rw[←Finset.prod_union b',bu];exact Ϙ (Ù.1 jq.1.1)
  have bw:1≤a:=cR fun p hp=>Ŋ (Ú (Ã.mp hp).1).pos _;have cI:1≤b:=cR fun p hp=>Ŋ (Ú (Ã.mp hp).1).pos _;have lO:Í iF a:=⟨bw,fun q hq=>by have Ϻ:=Ú hq;rcases(mX Ϻ.prime _).1 (ò hq)with⟨p,hp,rH⟩;have oo:q=p:=(Ģ Ϻ (Ú (Ã.mp hp).1)).1 (Ϻ.dvd_of_dvd_pow rH);exact oo▸(Ã.mp hp).2⟩;have fX:Í ō b:=⟨cI,fun q hq=>by have Ϻ:=Ú hq;rcases(mX Ϻ.prime _).1 (ò hq)with⟨p,hp,rH⟩;have oo:q=p:=(Ģ Ϻ (Ú (Ã.mp hp).1)).1 (Ϻ.dvd_of_dvd_pow rH);exact oo▸(Ã.mp hp).2⟩;have kl:∀p:ℕ,p.Prime→p∣b→Y<(p:ℝ):=fun p hp ka=>(Ã.mp (fX.2 p (è.2 ⟨hp,ka,Ù.1 cI⟩))).2.2;have G1:a∈Ē:=(gm a b kl).1 (je.symm▸jq.2);have lB:cY n=À (b:ℝ):=by
   have nD:(b:ℝ)=∏p∈n.primeFactors.filter (fun p=>p∈ō),(p:ℝ)^(n.factorization p):=by simp only[b,aF,Ĺ]
   rw[nD,bZ (fun p hp=>b0 _ (by exact_mod_cast(Ú (Ã.mp hp).1).pos.ne'))];simp only[cY];refine Ì ?_ (fun p _=>by rw[ı]);ext p;simp only[Ã];constructor
   ·rintro⟨hp,np⟩;refine⟨hp,?_⟩;rcases Ğ.1 (jq.1.2 p hp)with h1|h2;·exfalso;have:(p:ℝ)≤Y:=(Ņ.2 (Ä.mp (Ã.mp h1).1).2).trans (í gk.le);linarith
    ·exact h2
   ·rintro⟨hp,iA⟩;exact⟨hp,(Ã.mp iA).2.2⟩
  have kZ:(bi a*((a:ℝ):ℂ)^(-s))*((ţ b*(À (b:ℝ):ℂ))*((b:ℝ):ℂ)^(-s))=(co n*(cY n:ℂ))*((n:ℝ):ℂ)^(-s):=by have fj:=(fZ a).1 lO;have w3:1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē:=⟨fj.1,fj.2,G1⟩;simp only[bi,ğ w3,ţ,ğ fX,co,ğ jq,lB];rw[←je,ϰ a b,ź,cS,ŧ (ß a) (ß b)];ring
  exact⟨⟨(a,b),by simp only[ċ,dP,kZ];exact hn⟩,je⟩
 ·rintro⟨⟨a,b⟩,lN⟩;simp only[ċ,dP,gX,qp]at lN;have fj:1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē:=by by_contra bh;exact lN.1.1 (by simp[bi,bh])
  have lO:Í iF a:=(fZ a).2 ⟨fj.1,fj.2.1⟩;have fX:Í ō b:=by by_contra bh;exact lN.2.1.1 (by simp[ţ,bh])
  have kl:∀p:ℕ,p.Prime→p∣b→Y<(p:ℝ):=fun p hp ka=>(Ã.mp (fX.2 p (è.2 ⟨hp,ka,Ù.1 fX.1⟩))).2.2;have z':Í (iF∪ō) (a*b):=⟨ab lO.1 fX.1,fun p hp=>by
   have ö:=Ú hp;rcases ö.dvd_mul.1 (ò hp)with gC|ka;·exact aJ _ (lO.2 p (è.2 ⟨ö,gC,Ù.1 lO.1⟩))
   ·exact bH _ (fX.2 p (è.2 ⟨ö,ka,Ù.1 fX.1⟩))⟩;have DC:a*b∈Ē:=(gm a b kl).2 fj.2.2;have lB:cY (a*b)=À (b:ℝ):=by
   have d9:Ľ a b:=aU.2 (by by_contra d7;have hp:=bD d7;have h1:(fz (jg a b):ℝ)≤Y:=fj.2.1 _ hp ((Ϗ _).trans (eg _ _));have h2:Y<(fz (jg a b):ℝ):=kl _ hp ((Ϗ _).trans (bc _ _));linarith);have nD:(b:ℝ)=∏p∈b.primeFactors,(p:ℝ)^(b.factorization p):=by
    conv_lhs=>rw[←Ϙ (Ù.1 fX.1)]
    rw[ey,κ,aF];exact ai rfl fun p _=>by simp
   rw[nD,bZ (fun p hp=>b0 _ (by exact_mod_cast(Ú hp).pos.ne'))];simp only[cY];have xB:(a*b).primeFactors.filter (fun p:ℕ=>Y<(p:ℝ))=b.primeFactors:=by
    ext p;simp only[Ã,è];constructor;·rintro⟨⟨hp,F0,_⟩,np⟩;refine⟨hp,(hp.dvd_mul.1 F0).resolve_left fun gC=>by linarith[fj.2.1 p hp gC],Ù.1 fX.1⟩
    ·rintro⟨hp,ka,_⟩;exact⟨⟨hp,bo ka a,(ab lO.1 fX.1).ne'⟩,kl p hp ka⟩
   rw[xB];refine Ì rfl fun p hp=>?_;rw[ı,Ũ (Ù.1 lO.1) (Ù.1 fX.1),ϝ,Ď (fun gC=>by have ö:=Ú hp;linarith[fj.2.1 p ö gC,kl p ö (ò hp)]),iH]
  have uK:Í (iF∪ō) (a*b)∧a*b∈Ē:=⟨z',DC⟩;simp only[bi,ğ fj,ţ,ğ fX,co,ğ uK,lB];rw[ϰ a b,ź,cS,ŧ (ß a) (ß b)];ring
lemma eP(X Y:ℝ)(gk:0<Y)(Ē:sS ℕ)(h:ℕ→ℂ)(ϰ:∀m n:ℕ,h (m*n)=h m*h n)(ų:∀n:ℕ,‖h n‖≤1)(α t:ℝ)(cf:0<α)(n_:α≤1):let ō:=(Á 1 ⌊2*X⌋₊).filter (fun p=>Ê p∧Y<(p:ℝ));let bi:ℕ→ℂ:=fun a=>if 1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē then h a else 0;let ţ:ℕ→ℂ:=fun b=>if Í ō b then h b else 0;‖(∑' a:ℕ,bi a*((a:ℝ):ℂ)^(-(1+α+Å*t)))*(∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t)))‖≤2/α:=by
 intro ō bi ţ;set s:ℂ:=((1+α:ℝ):ℂ)+Å*t;have lu:1<s.re:=by simp[s];linarith
 have xw:=ŷ α cf n_;have bT:ï (fun a:ℕ=>‖bi a*((a:ℝ):ℂ)^(-s)‖):=by
  refine xw.1.of_nonneg_of_le (fun _=>Û _) fun a=>?_;by_cases ha:a=0;·subst ha;simp[bi]
  ·have jf:1≤a:=Ù.2 ha;have bw:(0:ℝ)<(a:ℝ):=by positivity
   simp only[ğ jf];rw[ä,Ĕ bw,show(-s).re=-(1+α)by simp[s]];have ki:‖bi a‖≤1:=by simp only[bi];split_ifs;exact ų a;simp
   calc‖bi a‖*(a:ℝ)^(-(1+α))≤1*(a:ℝ)^(-(1+α)):=Ñ ki (by positivity)
   _=(a:ℝ)^(-(1+α)):=ĳ _
 have ld:ï (fun b:ℕ=>‖ţ b*((b:ℝ):ℂ)^(-s)‖):=by
  refine xw.1.of_nonneg_of_le (fun _=>Û _) fun b=>?_;by_cases hb:b=0;·subst hb;simp[ţ,Í]
  ·have uH:1≤b:=Ù.2 hb;have cI:(0:ℝ)<(b:ℝ):=by positivity
   simp only[ğ uH];rw[ä,Ĕ cI,show(-s).re=-(1+α)by simp[s]];have ki:‖ţ b‖≤1:=by simp only[ţ];split_ifs;exact ų b;simp
   calc‖ţ b‖*(b:ℝ)^(-(1+α))≤1*(b:ℝ)^(-(1+α)):=Ñ ki (by positivity)
   _=(b:ℝ)^(-(1+α)):=ĳ _
 have tE:-((1:ℂ)+(α:ℂ)+Å*t)=-s:=by simp[s]
 simp_rw[tE];rw[nN bT ld];have fQ:ï (fun p:ℕ×ℕ=>‖(bi p.1*((p.1:ℝ):ℂ)^(-s))*(ţ p.2*((p.2:ℝ):ℂ)^(-s))‖):=by simpa only[ä]using bT.mul_of_nonneg ld (fun _=>Û _) (fun _=>Û _)
 have hF:‖∑' p:ℕ×ℕ,(bi p.1*((p.1:ℝ):ℂ)^(-s))*(ţ p.2*((p.2:ℝ):ℂ)^(-s))‖≤∑' n:ℕ,if 1≤n then(n:ℝ)^(-(1+α))else 0:=by
  refine(Α fQ).trans ?_;have uq:∀F:Ŭ (ℕ×ℕ),∑p∈F,‖(bi p.1*((p.1:ℝ):ℂ)^(-s))*(ţ p.2*((p.2:ℝ):ℂ)^(-s))‖≤∑' n:ℕ,if 1≤n then(n:ℝ)^(-(1+α))else 0:=by
   intro F;let F':=F.filter (fun p=>(bi p.1*((p.1:ℝ):ℂ)^(-s))*(ţ p.2*((p.2:ℝ):ℂ)^(-s))≠0);have GO:∑p∈F,‖(bi p.1*((p.1:ℝ):ℂ)^(-s))*(ţ p.2*((p.2:ℝ):ℂ)^(-s))‖=∑p∈F',‖(bi p.1*((p.1:ℝ):ℂ)^(-s))*(ţ p.2*((p.2:ℝ):ℂ)^(-s))‖:=by
    rw[Ě];refine Ì rfl fun p _=>by
     split_ifs with h;·rfl
     ·push_neg at h;rw[h,aZ]
   rw[GO];have ul:xo (fun p:ℕ×ℕ=>p.1*p.2) (F':sS (ℕ×ℕ)):=by
    intro kX or kW oq ũ;dsimp only at ũ;simp only[Ϸ,F',Ã,dP,gX,qp]at or oq;have o2:1≤kX.1∧∀q,q.Prime→q∣kX.1→(q:ℝ)≤Y:=by
     have h1:1≤kX.1∧(∀q,q.Prime→q∣kX.1→(q:ℝ)≤Y)∧kX.1∈Ē:=by by_contra h;exact or.2.1.1 (by simp[bi,h])
     exact⟨h1.1,h1.2.1⟩
    have uI:1≤kW.1∧∀q,q.Prime→q∣kW.1→(q:ℝ)≤Y:=by
     have h1:1≤kW.1∧(∀q,q.Prime→q∣kW.1→(q:ℝ)≤Y)∧kW.1∈Ē:=by by_contra h;exact oq.2.1.1 (by simp[bi,h])
     exact⟨h1.1,h1.2.1⟩
    have o0:Í ō kX.2:=by by_contra h;exact or.2.2.1 (by simp[ţ,h])
    have oZ:Í ō kW.2:=by by_contra h;exact oq.2.2.1 (by simp[ţ,h])
    have qc:Ľ kX.1 kW.2:=aU.2 (by by_contra d7;have hq:=bD d7;have h1:=o2.2 _ hq ((Ϗ _).trans (eg _ _));have h2:=(Ã.mp (oZ.2 _ (è.2 ⟨hq,(Ϗ _).trans (bc _ _),Ù.1 oZ.1⟩))).2.2;linarith);have qb:Ľ kW.1 kX.2:=aU.2 (by by_contra d7;have hq:=bD d7;have h1:=uI.2 _ hq ((Ϗ _).trans (eg _ _));have h2:=(Ã.mp (o0.2 _ (è.2 ⟨hq,(Ϗ _).trans (bc _ _),Ù.1 o0.1⟩))).2.2;linarith);have h1:kX.1=kW.1:=gT (qc.dvd_of_dvd_mul_right (by rw[←ũ];exact bB kX.1 kX.2)) (qb.dvd_of_dvd_mul_right (by rw[ũ];exact bB kW.1 kW.2));have h2:kX.2=kW.2:=ο o2.1 (by rw[←h1]at ũ;exact ũ);exact Prod.ext h1 h2
   calc
   ∑p∈F',‖(bi p.1*((p.1:ℝ):ℂ)^(-s))*(ţ p.2*((p.2:ℝ):ℂ)^(-s))‖≤∑p∈F',if 1≤p.1*p.2 then((p.1*p.2:ℕ):ℝ)^(-(1+α))else 0:=by
    refine Ð fun p hp=>?_;simp only[F',Ã,dP,gX,qp]at hp;have Ch:1≤p.1:=by by_contra h;exact hp.2.1.1 (by simp[bi,h])
    have Cf:1≤p.2:=by
     have:Í ō p.2:=by by_contra h;exact hp.2.2.1 (by simp[ţ,h])
     exact this.1
    have nq:(0:ℝ)<(p.1:ℝ):=by positivity
    have qR:(0:ℝ)<(p.2:ℝ):=by positivity
    have t0:1≤p.1*p.2:=ab Ch Cf;simp only[ğ t0];have ki:‖bi p.1‖≤1:=by simp only[bi];split_ifs;exact ų _;simp
    have Bg:‖ţ p.2‖≤1:=by simp only[ţ];split_ifs;exact ų _;simp
    rw[ä,ä,ä,Ĕ nq,Ĕ qR,show(-s).re=-(1+α)by simp[s],ź,Real.mul_rpow nq.le qR.le];calc‖bi p.1‖*(p.1:ℝ)^(-(1+α))*(‖ţ p.2‖*(p.2:ℝ)^(-(1+α)))≤1*(p.1:ℝ)^(-(1+α))*(1*(p.2:ℝ)^(-(1+α))):=by gcongr
    _=(p.1:ℝ)^(-(1+α))*(p.2:ℝ)^(-(1+α)):=by ring
   _=∑n∈F'.image (fun p:ℕ×ℕ=>p.1*p.2),(if 1≤n then(n:ℝ)^(-(1+α))else 0):=(bm (f:=fun n:ℕ=>if 1≤n then(n:ℝ)^(-(1+α))else 0) (fun a ha b hb h=>ul ha hb h)).symm
   _≤∑' n:ℕ,if 1≤n then(n:ℝ)^(-(1+α))else 0:=nY (f:=fun n:ℕ=>if 1≤n then(n:ℝ)^(-(1+α))else 0) (F'.image (fun p:ℕ×ℕ=>p.1*p.2)) (fun _ _=>by split_ifs<;>positivity) xw.1
  exact LG fQ uq
 exact hF.trans xw.2
lemma fx(L ĵ:ℝ)(hL:10000≤L):let ſ:=1/(2*L);let ϋ:=1/(10*L^(3/4:ℝ));(∫α in Ĥ ſ ϋ,(Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ))/α)≤4*L*Â (-ĵ/2)+8*L*(1/L^(1/16:ℝ))∧(∫α in Ĥ ϋ 1,(2/α)/α)≤20*L*(1/L^(1/16:ℝ))∧(∫α in Ĥ ſ 1,1/(α^2*L))≤2∧(∫α in Ĥ ſ 1,Æ (1/(α*L)))≤2:=by
 intro ſ ϋ;have Ÿ:0<L:=by linarith
 have ϻ:0<ſ:=by positivity
 have fY:0<ϋ:=by positivity
 have ρ:ſ≤ϋ:=by
  simp only[ſ,ϋ];refine ã (by positivity) ?_;have h1:(5:ℝ)≤L^(1/4:ℝ):=by
   have h5:(5:ℝ)^(4:ℝ)≤L:=by norm_num;linarith
   calc(5:ℝ)=((5:ℝ)^(4:ℝ))^(1/4:ℝ):=by rw[←Ϡ (by norm_num)];norm_num
   _≤L^(1/4:ℝ):=f4 (by positivity) h5 (by norm_num)
  have h2:L^(3/4:ℝ)*L^(1/4:ℝ)=L:=by rw[←Į Ÿ];norm_num
  nlinarith[ü Ÿ (3/4:ℝ)]
 have ca:ϋ≤1:=by simp only[ϋ];rw[Ű (by positivity)];have:(1:ℝ)≤L^(3/4:ℝ):=Ϯ (by linarith) (by norm_num);linarith
 have dG:ſ≤1:=ρ.trans ca;refine⟨?_,?_,?_,?_⟩
 ·have ũ:cu (fun α:ℝ=>(Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ))/α) (fun α=>Â (-ĵ/2)*Æ L*α^(-(3/2:ℝ))+L^(3/4:ℝ)*α^(-1:ℝ)) (Ĥ ſ ϋ):=by intro α cf;have Δ:0<α:=iI ϻ cf.1;dsimp only;rw[Bw,nZ Ÿ.le,Ł Δ.le,ļ,show α^(3/2:ℝ)=α*Æ α by rw[show(3/2:ℝ)=1+1/2 by norm_num,Į Δ,cW,ŭ]];field_simp[Δ.ne',(be.2 Δ).ne']
  rw[ð Ĩ ũ,←ī ρ];have J7:gA (fun α:ℝ=>Â (-ĵ/2)*Æ L*α^(-(3/2:ℝ))) ô ſ ϋ:=by refine(eX (Or.inr fun h0=>?_)).const_mul _;rw[ĺ ρ]at h0;linarith[h0.1]
  have II:gA (fun α:ℝ=>L^(3/4:ℝ)*α^(-1:ℝ)) ô ſ ϋ:=by refine(eX (Or.inr fun h0=>?_)).const_mul _;rw[ĺ ρ]at h0;linarith[h0.1]
  rw[yf J7 II,f3,f3];have E2:∫α in ſ..ϋ,α^(-(3/2:ℝ))≤4*Æ L:=by
   rw[bA (Or.inr ⟨by norm_num,fun h0=>by rw[ĺ ρ]at h0;linarith[h0.1]⟩)];have d6:ſ^(-(3/2:ℝ)+1)=Æ (2*L):=by rw[show-(3/2:ℝ)+1=-(1/2:ℝ)by norm_num,Ł ϻ.le,←ŭ,show ſ=(2*L)⁻¹by simp[ſ],Real.sqrt_inv,K1]
   have hl:0≤ϋ^(-(3/2:ℝ)+1):=by positivity
   rw[d6,show-(3/2:ℝ)+1=-(1/2:ℝ)by norm_num];have tz:Æ (2*L)≤2*Æ L:=by
    rw[ϵ (by norm_num)];have:Æ 2≤2:=by rw[ve (by norm_num)];norm_num
    nlinarith[ū L]
   linarith
  have DZ:∫α in ſ..ϋ,α^(-1:ℝ)≤À (2*L):=by
   have wO:(fun α:ℝ=>α^(-1:ℝ))=fun α=>α⁻¹:=by funext α;exact ļ α
   rw[wO,integral_inv (fun h0=>by rw[ĺ ρ]at h0;linarith[h0.1])];have bV:ϋ/ſ≤2*L:=by rw[Ė ϻ];simp only[ſ];field_simp[Ÿ.ne'];linarith
   exact Ï (Ϫ fY ϻ) bV
  have lq:Â (-ĵ/2)*Æ L*(∫α in ſ..ϋ,α^(-(3/2:ℝ)))≤4*L*Â (-ĵ/2):=by
   calc _≤Â (-ĵ/2)*Æ L*(4*Æ L):=by gcongr
   _=4*(Æ L*Æ L)*Â (-ĵ/2):=by ring
   _=4*L*Â (-ĵ/2):=by rw[Μ Ÿ.le]
  have lo:L^(3/4:ℝ)*(∫α in ſ..ϋ,α^(-1:ℝ))≤8*L*(1/L^(1/16:ℝ)):=by
   have ua:À (2*L)≤8*L^(1/8:ℝ):=by
    have h1:À (L^(1/8:ℝ))≤L^(1/8:ℝ):=by linarith[Ò (ü Ÿ (1/8:ℝ))]
    rw[bY Ÿ]at h1;rw[Χ (by norm_num) Ÿ.ne'];have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
    have sp:À (L^(1/8:ℝ))≤L^(1/8:ℝ)-1:=Ò (ü Ÿ (1/8:ℝ));rw[bY Ÿ]at sp;linarith
   have d6:L^(3/4:ℝ)*L^(1/8:ℝ)≤L*(1/L^(1/16:ℝ)):=by
    rw[←Į Ÿ,ϐ,ă (ü Ÿ _),←Į Ÿ];calc L^((3/4:ℝ)+1/8+1/16)≤L^(1:ℝ):=ê (by linarith) (by norm_num)
    _=L:=cW _
   calc L^(3/4:ℝ)*(∫α in ſ..ϋ,α^(-1:ℝ))≤L^(3/4:ℝ)*(8*L^(1/8:ℝ)):=by gcongr;exact DZ.trans ua
   _=8*(L^(3/4:ℝ)*L^(1/8:ℝ)):=by ring
   _≤8*(L*(1/L^(1/16:ℝ))):=by gcongr
   _=8*L*(1/L^(1/16:ℝ)):=by ring
  linarith
 ·have ũ:cu (fun α:ℝ=>(2/α)/α) (fun α=>2*α^(-2:ℝ)) (Ĥ ϋ 1):=fun α cf=>by have Δ:0<α:=iI fY cf.1;dsimp only;rw[Ł Δ.le,cV];field_simp[Δ.ne']
  rw[ð Ĩ ũ,é,←ī ca,bA (Or.inr ⟨by norm_num,fun h0=>by rw[ĺ ca]at h0;linarith[h0.1]⟩)];have d6:ϋ^((-2:ℝ)+1)=10*L^(3/4:ℝ):=by rw[show(-2:ℝ)+1=-1 by norm_num,ļ];simp[ϋ]
  rw[n0,d6];have kZ:2*((1-10*L^(3/4:ℝ))/(-2+1))=20*L^(3/4:ℝ)-2:=by ring
  rw[kZ];have bV:L^(3/4:ℝ)≤L*(1/L^(1/16:ℝ)):=by
   rw[ϐ,ă (ü Ÿ _),←Į Ÿ];calc L^((3/4:ℝ)+1/16)≤L^(1:ℝ):=ê (by linarith) (by norm_num)
   _=L:=cW _
  linarith
 ·have ũ:cu (fun α:ℝ=>1/(α^2*L)) (fun α=>(1/L)*α^(-2:ℝ)) (Ĥ ſ 1):=fun α cf=>by have Δ:0<α:=iI ϻ cf.1;dsimp only;rw[Ł Δ.le,cV];field_simp[Δ.ne',Ÿ.ne']
  rw[ð Ĩ ũ,é,←ī dG,bA (Or.inr ⟨by norm_num,fun h0=>by rw[ĺ dG]at h0;linarith[h0.1]⟩)];have d6:ſ^((-2:ℝ)+1)=2*L:=by rw[show(-2:ℝ)+1=-1 by norm_num,ļ];simp[ſ]
  rw[n0,d6];have kZ:(1/L)*((1-2*L)/(-2+1))=2-1/L:=by field_simp[Ÿ.ne'];ring
  rw[kZ];have:0≤1/L:=by positivity
  linarith
 ·have ũ:cu (fun α:ℝ=>Æ (1/(α*L))) (fun α=>(1/Æ L)*α^(-(1/2:ℝ))) (Ĥ ſ 1):=fun α cf=>by have Δ:0<α:=iI ϻ cf.1;dsimp only;rw[nZ Œ,Real.sqrt_one,ϵ Δ.le,Ł Δ.le,←ŭ];field_simp[(be.2 Δ).ne',(be.2 Ÿ).ne']
  rw[ð Ĩ ũ,é,←ī dG,bA (Or.inl (by norm_num))];have gh:0≤ſ^(-(1/2:ℝ)+1):=by positivity
  have ml:ſ^(-(1/2:ℝ)+1)≤1:=Real.rpow_le_one ϻ.le dG (by norm_num);have h1:(1-ſ^(-(1/2:ℝ)+1))/(-(1/2:ℝ)+1)≤2:=by rw[show-(1/2:ℝ)+1=1/2 by norm_num];linarith
  have I':0≤(1-ſ^(-(1/2:ℝ)+1))/(-(1/2:ℝ)+1):=by rw[show-(1/2:ℝ)+1=1/2 by norm_num];linarith
  have tA:1≤Æ L:=Real.one_le_sqrt.2 (by linarith);have IH:1/Æ L≤1:=dc tA (by positivity);rw[n0];nlinarith
set_option maxHeartbeats 4000000 in lemma sol_L24:u6:=by
 refine⟨10^40,Â 100,Â 10000,by positivity,?_⟩;intro X P₁ Č u hX gF iN as mR g7 iL Y Ē h ei ϰ ų Θ mT nF ĵ lQ dH;set L:=À X;have ϖ:0<X:=à (Ô 10000) hX;have o6:10000≤L:=by have:=Ï (Ô 10000) hX;rwa[ì]at this
 have Ÿ:0<L:=by linarith
 have bN:100≤Æ L:=by rw[show(100:ℝ)=Æ 10000 by norm_num];exact Š o6
 have du:À Y=Æ L:=ì _;have rS:0<À Y:=by linarith
 have gk:0<Y:=Ô _;have ϯ:0<u:=by linarith
 have ď:0<Â 2:=Ô 2;have mi:(1/2:ℝ)*L≤À u:=by
  have h1:=Ï (by linarith) g7;rw[ù ϖ.ne' (by norm_num)]at h1;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have hV:À u≤2*L:=by
  have h1:=Ï ϯ iL;rw[Χ (by norm_num) ϖ.ne']at h1;have dX:À 2≤1:=by linarith[Ò (by norm_num:(0:ℝ)<2)]
  linarith
 have jn:Â 4≤u:=by have:=î.2 (show(4:ℝ)≤À u by linarith);rwa[ĕ ϯ]at this
 have eL:Â 2≤u:=(î.2 (by norm_num:(2:ℝ)≤4)).trans jn;set g:ℕ→ℂ:=Ē.indicator h;have ar:∀n,‖g n‖≤1:=fun n=>by
  by_cases hn:n∈Ē;·simp only[g,Ĭ hn];exact ų n
  ·simp only[g,ĝ hn,aZ];norm_num
 have Kl:=gR g ar u jn;let pp:ℕ→ℝ:=fun n=>∑p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Y),(n.factorization p:ℝ)*À (p:ℝ);let cY:ℕ→ℝ:=fun n=>∑p∈n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ)),(n.factorization p:ℝ)*À (p:ℝ);have iW:∀n:ℕ,1≤n→À (n:ℝ)=pp n+cY n:=by
  intro n hn;have fR:(n:ℝ)=∏p∈n.primeFactors,(p:ℝ)^(n.factorization p):=by
   conv_lhs=>rw[←Ϙ (Ù.1 hn)]
   rw[ey,κ,aF];exact ai rfl fun p _=>by simp
  conv_lhs=>rw[fR]
  rw[bZ fun p hp=>b0 _ (by exact_mod_cast(Ú hp).pos.ne')];have gP:∑p∈n.primeFactors,À ((p:ℝ)^(n.factorization p))=∑p∈n.primeFactors,(n.factorization p:ℝ)*À (p:ℝ):=Ì rfl fun p _=>ı _ _;rw[gP];simp only[pp,cY];rw[←Ŏ (Υ.2 fun _ _ h1 h2=>by linarith)];congr 1;ext p;simp only[Ğ,Ã];constructor
  ·intro hp;by_cases bV:(p:ℝ)≤Y;·exact Or.inl ⟨hp,bV⟩
   ·exact Or.inr ⟨hp,ec bV⟩
  ·rintro(⟨hp,_⟩|⟨hp,_⟩)<;>exact hp
 set LR:ℝ→ℂ:=fun y=>∑n∈Á 1 ⌊y⌋₊,g n*(cY n:ℂ);set LS:ℝ→ℂ:=fun y=>∑n∈Á 1 ⌊y⌋₊,g n*(pp n:ℂ);have Ap:∀y∈Ý (Â 2) u,‖∑n∈Á 1 ⌊y⌋₊,g n*(À (n:ℝ):ℂ)‖/(y^2*À y)≤‖LS y‖/(y^2*À y)+‖LR y‖/(y^2*À y):=by
  intro y hy;have ġ:0<y:=à ď hy.1;have jx:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
  have ũ:(∑n∈Á 1 ⌊y⌋₊,g n*(À (n:ℝ):ℂ))=LS y+LR y:=by simp only[LS,LR,←Ā];refine Ì rfl fun n hn=>by rw[iW n (Ä.mp hn).1,bF,kM]
  rw[ũ,←Bw];exact õ (ϟ _ _) (by positivity)
 have Aq:=gp X u hX g7 iL g ar;have io:∀(w:ℕ→ℝ),a9 (fun y:ℝ=>‖∑n∈Á 1 ⌊y⌋₊,g n*(w n:ℂ)‖):=fun w=>(Τ (fun N:ℕ=>‖∑n∈Á 1 N,g n*(w n:ℂ)‖)).comp ϛ;have ke:∀(w:ℕ→ℝ),(∀n,1≤n→0≤w n∧w n≤À (n:ℝ))→đ (fun y:ℝ=>‖∑n∈Á 1 ⌊y⌋₊,g n*(w n:ℂ)‖/(y^2*À y)) (Ý (Â 2) u):=by
  intro w hw;refine(Ŧ (hs:=Ķ.ne) (C:=1)).mono' ?_ ?_;·exact((io w).div ((ϗ.pow_const 2).mul bq)).aestronglyMeasurable
  ·refine(c5 á).2 (É fun y hy=>?_);have ġ:0<y:=à ď hy.1;have jx:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
   rw[Î (by positivity)];have h1:‖∑n∈Á 1 ⌊y⌋₊,g n*(w n:ℂ)‖≤y*À y:=by
    calc _≤∑n∈Á 1 ⌊y⌋₊,‖g n*(w n:ℂ)‖:=ĩ _ _
    _≤∑_n∈Á 1 ⌊y⌋₊,À y:=by
     refine Ð fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;rw[ä,Ø,Î (hw n aI).1];calc‖g n‖*w n≤1*À (n:ℝ):=Ĝ (ar n) (hw n aI).2 (hw n aI).1 Œ
     _≤À y:=by rw[ĳ];exact Ï (by positivity) ((Ņ.2 (Ä.mp hn).2).trans (í ġ.le))
    _=(⌊y⌋₊:ℝ)*À y:=by simp
    _≤y*À y:=Ñ (í ġ.le) (by linarith)
   calc‖∑n∈Á 1 ⌊y⌋₊,g n*(w n:ℂ)‖/(y^2*À y)≤(y*À y)/(y^2*À y):=õ h1 (by positivity)
   _=1/y:=by field_simp[ġ.ne',(by linarith:À y≠0)]
   _≤1:=dc (by linarith[Õ (2:ℝ),hy.1]) ġ.le
 have Fz:∀n,1≤n→0≤pp n∧pp n≤À (n:ℝ):=fun n hn=>⟨ó fun p hp=>š (ß _) (Ö (by exact_mod_cast(Ú (Ã.mp hp).1).one_le)),by rw[iW n hn];linarith[ó (s:=n.primeFactors.filter (fun p:ℕ=>Y<(p:ℝ))) (f:=fun p=>(n.factorization p:ℝ)*À (p:ℝ)) fun p hp=>š (ß _) (Ö (by exact_mod_cast(Ú (Ã.mp hp).1).one_le))]⟩;have mC:∀n,1≤n→0≤cY n∧cY n≤À (n:ℝ):=fun n hn=>⟨ó fun p hp=>š (ß _) (Ö (by exact_mod_cast(Ú (Ã.mp hp).1).one_le)),by rw[iW n hn];linarith[(Fz n hn).1]⟩;have lt:∫y in Ý (Â 2) u,‖∑n∈Á 1 ⌊y⌋₊,g n*(À (n:ℝ):ℂ)‖/(y^2*À y)≤(∫y in Ý (Â 2) u,‖LS y‖/(y^2*À y))+(∫y in Ý (Â 2) u,‖LR y‖/(y^2*À y)):=by rw[←c4 (ke pp Fz) (ke cY mC)];exact Ą (ke (fun n=>À (n:ℝ)) fun n hn=>⟨Ö (by exact_mod_cast hn),aA⟩) ((ke pp Fz).add (ke cY mC)) á Ap
 set ſ:=1/(2*L);set ϋ:=1/(10*L^(3/4:ℝ));have ϻ:0<ſ:=by positivity
 have fY:0<ϋ:=by positivity
 have ρ:ſ≤ϋ:=by
  simp only[ſ,ϋ];refine ã (by positivity) ?_;have h1:(5:ℝ)≤L^(1/4:ℝ):=by
   have h5:(5:ℝ)^(4:ℝ)≤L:=by norm_num;linarith
   calc(5:ℝ)=((5:ℝ)^(4:ℝ))^(1/4:ℝ):=by rw[←Ϡ (by norm_num)];norm_num
   _≤L^(1/4:ℝ):=f4 (by positivity) h5 (by norm_num)
  have h2:L^(3/4:ℝ)*L^(1/4:ℝ)=L:=by rw[←Į Ÿ];norm_num
  nlinarith[ü Ÿ (3/4:ℝ)]
 have ca:ϋ≤1:=by simp only[ϋ];rw[Ű (by positivity)];have:(1:ℝ)≤L^(3/4:ℝ):=Ϯ (by linarith) (by norm_num);linarith
 have dG:ſ≤1:=ρ.trans ca;have u5:∀y∈Ý (Â 2) u,‖LR y‖/(y^2*À y)≤20*∫α in Ĥ ſ 1,‖LR y‖/y^(2+2*α):=by
  intro y hy;have ġ:0<y:=à ď hy.1;have kd:2≤À y:=by have:=Ï ď hy.1;rwa[ì]at this
  have zh:À y≤2*L:=(Ï ġ hy.2).trans hV;have ww:∫α in Ĥ ſ 1,y^(-(2*α))=(y^(-2*ſ)-y^(-2:ℝ))/(2*À y):=by
   have ũ:(fun α:ℝ=>y^(-(2*α)))=fun α=>Â (-(2*À y)*α):=by funext α;rw[ė ġ];congr 1;ring
   rw[ũ,←ī dG];have i1:∀α∈gS ſ 1,cQ (fun t:ℝ=>Â (-(2*À y)*t)/(-(2*À y))) (Â (-(2*À y)*α)) α:=fun α _=>by
    have h1:cQ (fun t:ℝ=>Â (-(2*À y)*t)) (Â (-(2*À y)*α)*(-(2*À y))) α:=by have:=((hasDerivAt_id α).const_mul (-(2*À y))).exp;simpa using this
    have h2:=h1.div_const (-(2*À y));rwa[mul_div_cancel_right₀ _ (by linarith:-(2*À y)≠0)]at h2
   have bs:Ų (fun α:ℝ=>Â (-(2*À y)*α)):=by fun_prop
   rw[Κ i1 (bs.intervalIntegrable _ _)];have h1:Â (-(2*À y)*1)=y^(-2:ℝ):=by rw[ė ġ];congr 1;ring
   have h0:Â (-(2*À y)*ſ)=y^(-2*ſ):=by rw[ė ġ];congr 1;ring
   rw[h1,h0];ring
  have Ia:1/8≤y^(-2*ſ):=by
   rw[ė ġ];have h1:-2≤À y*(-2*ſ):=by
    have:À y*(2*ſ)≤2:=by
     have HH:2*ſ=1/L:=by simp only[ſ];field_simp[Ÿ.ne']
     rw[HH,ϐ,Ė Ÿ];linarith
    linarith
   have h2:Â (-2)≤Â (À y*(-2*ſ)):=î.2 h1;have h3:(1/8:ℝ)≤Â (-2):=by
    rw[ϑ,ϴ,Je (by norm_num) (Ô 2)];have zR:Â 1≤2.72:=aM.le.trans (by norm_num);have ES:Â 2=Â 1*Â 1:=by rw[←ñ];norm_num
    nlinarith[Ô 1]
   linarith
  have Jq:y^(-2:ℝ)≤1/40:=by
   have h1:y^(-2:ℝ)≤(Â 2)^(-2:ℝ):=eY ď hy.1 (by norm_num);have h2:(Â 2)^(-2:ℝ)=Â (-4):=by rw[ė ď,ì];ring_nf
   have h3:Â (-4)≤1/40:=by
    rw[ϑ,ϴ,Je (Ô 4) (by norm_num)];have h4:(2:ℝ)≤Â 1:=by linarith[Õ (1:ℝ)]
    have h5:Â 4=Â 1*Â 1*Â 1*Â 1:=by rw[←ñ,←ñ,←ñ];norm_num
    have zR:(8/3:ℝ)≤Â 1:=by have:=a3 Œ 4;simp[ŕ,gx]at this;linarith
    have Kc:(8/3:ℝ)^4≤Â 4:=by
     rw[h5];have:(8/3:ℝ)^4=(8/3)*(8/3)*(8/3)*(8/3):=by ring
     rw[this];gcongr
    norm_num at Kc;linarith
   linarith
  have Bq:1/À y≤20*∫α in Ĥ ſ 1,y^(-(2*α)):=by
   rw[ww,Ė (by linarith:0<À y)];have bf:20*((y^(-2*ſ)-y^(-2:ℝ))/(2*À y))*À y=10*(y^(-2*ſ)-y^(-2:ℝ)):=by field_simp[(by linarith:À y≠0)];ring
   rw[bf];linarith
  have nA:∫α in Ĥ ſ 1,‖LR y‖/y^(2+2*α)=(‖LR y‖/y^2)*∫α in Ĥ ſ 1,y^(-(2*α)):=by rw[←é];refine ð Ĩ fun α _=>?_;rw[Į ġ,cV,Ł ġ.le];field_simp[ġ.ne',(ü ġ (2*α)).ne']
  rw[nA,show‖LR y‖/(y^2*À y)=(‖LR y‖/y^2)*(1/À y)by ring,←ķ,Ş 20,ķ];exact Ç Bq (by positivity)
 set iF:=(Á 1 ⌊Y⌋₊).filter Ê;set ō:=(Á 1 ⌊2*X⌋₊).filter (fun p=>Ê p∧Y<(p:ℝ));let bi:ℕ→ℂ:=fun a=>if 1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē then h a else 0;let ţ:ℕ→ℂ:=fun b=>if Í ō b then h b else 0;let co:ℕ→ℂ:=fun n=>if Í (iF∪ō) n∧n∈Ē then h n else 0;have rW:∀n∈Á 1 ⌊u⌋₊,co n=g n:=by
  intro n hn;have aI:1≤n:=(Ä.mp hn).1;have eI:n≤⌊2*X⌋₊:=(Ä.mp hn).2.trans (af iL);have eA:Í (iF∪ō) n:=⟨aI,fun p hp=>by
   have ö:=Ú hp;have ov:p≤⌊2*X⌋₊:=(Ī aI (ò hp)).trans eI;by_cases np:(p:ℝ)≤Y;·exact aJ _ (Ã.2 ⟨Ä.2 ⟨ö.pos,į np⟩,ö⟩)
   ·exact bH _ (Ã.2 ⟨Ä.2 ⟨ö.pos,ov⟩,ö,ec np⟩)⟩;by_cases hS:n∈Ē;·simp[co,g,eA,hS]
  ·simp[co,g,hS]
 have gm:∀a b:ℕ,(∀p:ℕ,p.Prime→p∣b→Y<(p:ℝ))→(a*b∈Ē↔a∈Ē):=by
  intro a b hb;constructor
  ·intro je j hj iC;obtain⟨q,hq,tM,nv,oQ⟩:=je j hj iC;have FN:q∣a:=(hq.dvd_mul.1 tM).resolve_right fun JH=>by linarith[hb q hq JH]
   exact⟨q,hq,FN,nv,oQ⟩
  ·intro ha j hj iC;obtain⟨q,hq,FN,nv,oQ⟩:=ha j hj iC;exact⟨q,hq,k7 FN b,nv,oQ⟩
 have Ht:=k6 X hX h ei ϰ ų ĵ dH;have rg:Â 16≤2*X:=(î.2 (by norm_num:(16:ℝ)≤10000)).trans (by linarith);rcases dC (2*X) rg with⟨_,Bb⟩;set cs:ℝ→ℝ:=fun α=>if α≤ϋ then Θ*Â 72*(Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ))else 2/α;have pN:∀α∈Ĥ ſ 1,∫y in Ý (Â 2) u,‖LR y‖/y^(2+2*α)≤500*(cs α/α)+300*Æ (1/(α*L))+300*Â 12*(1/(α^2*L)):=by
  intro α cf;have Δ:0<α:=iI ϻ cf.1;have jl:α≤1:=cf.2;have I6:0≤cs α:=by simp only[cs];split_ifs<;>positivity
  have mS:∀t:ℝ,|t|≤L/2→‖(∑' a:ℕ,bi a*((a:ℝ):ℂ)^(-(1+α+Å*t)))*(∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t)))‖≤cs α:=by
   intro t ht;simp only[cs];split_ifs with s2
   ·have sY:1+1/(2*L)≤1+α:=by linarith[cf.1]
    have m5:1+α≤1+1/(10*Æ L):=by
     have h1:Æ L≤L^(3/4:ℝ):=by rw[ŭ];exact ê (by linarith) (by norm_num)
     have h2:1/(10*L^(3/4:ℝ))≤1/(10*Æ L):=ã (by positivity) (by linarith);simp only[ϋ]at s2;linarith
    have BP:|t|≤X/4:=by have h4:=a3 Ÿ.le 3;simp[ŕ,gx]at h4;rw[ĕ ϖ]at h4;nlinarith[o6]
    have G7:=nF (1+α) t sY m5 BP;set Ϩ:ℝ:=∑p∈(Á 1 ⌊Y⌋₊).filter Ê,(1-(h p*È (-Å*t*À (p:ℝ))).re)/(p:ℝ);have zp:(∑' a:ℕ,bi a*((a:ℝ):ℂ)^(-(1+α+Å*t)))=∑' a:ℕ,if 1≤a∧(∀p:ℕ,p.Prime→p∣a→(p:ℝ)≤Y)∧a∈Ē then h a*(a:ℂ)^(-(((1+α:ℝ):ℂ)+Å*(t:ℂ)))else 0:=by
     refine ό fun a=>?_;simp only[bi];split_ifs;·push_cast;rfl
     ·simp
    rw[ä,zp];have⟨zA,GG⟩:=Ht.2 α t cf.1.le s2 ht;have wB:‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t))‖≤Â 70/À Y*(Æ (L/α)*Â (-(ĵ-Ϩ-1)/2)+L^(3/4:ℝ)):=by
     have AK:Â 50≤Â 70:=î.2 (by norm_num);have h1:‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t))‖≤Â 70/À Y*(L*Â (-(ĵ-Ϩ-1))+L^(3/4:ℝ)):=by
      refine zA.trans ?_;have Hl:L*L^(-(1/4:ℝ))=L^(3/4:ℝ):=by rw[Ş L,←vf Ÿ.ne'];congr 1;norm_num
      have bf:Â 50*(L/À Y)*(Â (-(ĵ-Ϩ-1))+L^(-(1/4:ℝ)))=Â 50/À Y*(L*Â (-(ĵ-Ϩ-1))+L*L^(-(1/4:ℝ))):=by ring
      rw[bf,Hl];exact Ñ (õ AK (by linarith[du,bN])) (by positivity)
     have h2:‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t))‖≤Â 70/À Y*(1/α):=by convert GG using 1;ring
     have pW:min (L*Â (-(ĵ-Ϩ-1))) (1/α)≤Æ (L/α)*Â (-(ĵ-Ϩ-1)/2):=by
      have gQ:(min (L*Â (-(ĵ-Ϩ-1))) (1/α))^2≤(Æ (L/α)*Â (-(ĵ-Ϩ-1)/2))^2:=by
       have ml:min (L*Â (-(ĵ-Ϩ-1))) (1/α)≤L*Â (-(ĵ-Ϩ-1)):=xl _ _;have ud:min (L*Â (-(ĵ-Ϩ-1))) (1/α)≤1/α:=mu _ _;have gh:0≤ min (L*Â (-(ĵ-Ϩ-1))) (1/α):=qq (by positivity) (by positivity);calc(min (L*Â (-(ĵ-Ϩ-1))) (1/α))^2=min _ _*min _ _:=sq _
       _≤(L*Â (-(ĵ-Ϩ-1)))*(1/α):=Ĝ ml ud gh (by positivity)
       _=(L/α)*Â (-(ĵ-Ϩ-1)):=by ring
       _=(Æ (L/α))^2*(Â (-(ĵ-Ϩ-1)/2))^2:=by rw[ϣ (by positivity),sq,←ñ];congr 2;ring
       _=(Æ (L/α)*Â (-(ĵ-Ϩ-1)/2))^2:=by ring
      nlinarith[qq (show 0≤L*Â (-(ĵ-Ϩ-1))by positivity) (show 0≤1/α by positivity),show 0≤Æ (L/α)*Â (-(ĵ-Ϩ-1)/2)by positivity]
     have Cu:min (L*Â (-(ĵ-Ϩ-1))+L^(3/4:ℝ)) (1/α)≤ min (L*Â (-(ĵ-Ϩ-1))) (1/α)+L^(3/4:ℝ):=by
      rcases le_total (L*Â (-(ĵ-Ϩ-1))) (1/α)with kc|J_;·rw[xm kc];exact xl _ _
      ·rw[vb J_];exact(mu _ _).trans (by linarith[show 0≤L^(3/4:ℝ)by positivity])
     have Dx:‖∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-(1+α+Å*t))‖≤Â 70/À Y*min (L*Â (-(ĵ-Ϩ-1))+L^(3/4:ℝ)) (1/α):=by rw[mul_min_of_nonneg _ _ (by positivity)];exact qq h1 h2
     exact Dx.trans (Ç (Cu.trans (ώ pW aA)) (by positivity))
    have E5:0≤Ϩ:=ó fun p _=>by
     have pG:(h p*È (-Å*t*À (p:ℝ))).re≤1:=by
      calc _≤‖h p*È (-Å*t*À (p:ℝ))‖:=aB _
      _=‖h p‖*‖È (((-t*À (p:ℝ):ℝ):ℂ)*I)‖:=by rw[ä];congr 3;push_cast;ring
      _=‖h p‖*1:=by rw[ç]
      _≤1:=by linarith[ų p]
     exact ń (by linarith) (ß p)
    have us:Â (-Ϩ/2)≤1:=ϥ.2 (by linarith);calc‖_‖*‖_‖≤(Θ*À Y*Â (-Ϩ/2))*(Â 70/À Y*(Æ (L/α)*Â (-(ĵ-Ϩ-1)/2)+L^(3/4:ℝ))):=Ĝ G7 wB (Û _) (by positivity)
    _=Θ*Â 70*(Æ (L/α)*(Â (-Ϩ/2)*Â (-(ĵ-Ϩ-1)/2))+Â (-Ϩ/2)*L^(3/4:ℝ)):=by field_simp[(by linarith[du,bN]:À Y≠0)]
    _≤Θ*Â 70*(Æ (L/α)*(Â 2*Â (-ĵ/2))+1*L^(3/4:ℝ)):=by
     have rZ:Â (-Ϩ/2)*Â (-(ĵ-Ϩ-1)/2)≤Â 2*Â (-ĵ/2):=by rw[←ñ,←ñ];exact î.2 (by linarith)
     exact Ç (ώ (Ç rZ (ū _)) (Ñ us (by positivity))) (by positivity)
    _≤Θ*Â 72*(Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ)):=by
     have h1:Â 72=Â 70*Â 2:=by rw[←ñ];norm_num
     have ES:(1:ℝ)≤Â 2:=a7 (by norm_num);have h3:Æ (L/α)*(Â 2*Â (-ĵ/2))+1*L^(3/4:ℝ)≤Â 2*(Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ)):=by nlinarith[ES,show 0≤L^(3/4:ℝ)by positivity]
     calc Θ*Â 70*(Æ (L/α)*(Â 2*Â (-ĵ/2))+1*L^(3/4:ℝ))≤Θ*Â 70*(Â 2*(Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ))):=Ç h3 (by positivity)
     _=Θ*Â 72*(Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ)):=by rw[h1];ring
   ·exact eP X Y gk Ē h ϰ ų α t Δ jl
  let aR:ℕ→ℂ:=fun n=>co n*(cY n:ℂ);have DE:aR 0=0:=by simp[aR,co,Í]
  have Aa:∀n:ℕ,1≤n→‖aR n‖≤1*(1+À (n:ℝ)):=fun n hn=>by
   simp only[aR,ä,Ø,Î (mC n hn).1];have ki:‖co n‖≤1:=by simp only[co];split_ifs;exact ų n;simp
   calc‖co n‖*cY n≤1*À (n:ℝ):=Ĝ ki (mC n hn).2 (mC n hn).1 Œ
   _≤1*(1+À (n:ℝ)):=by linarith
  have Is:=cB (1+α) 1 (by linarith) Œ aR DE Aa;set Φ:ℝ→ℝ:=fun t=>‖(∑' n:ℕ,aR n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Å*t)))/((1+α:ℝ)+Å*t)‖^2;have gb:Ă Φ:=Is.1;have rp:∫t:ℝ,Φ t=(∫t in Ý (-(L/2)) (L/2),Φ t)+((∫t in ic (-(L/2)),Φ t)+(∫t in f9 (L/2),Φ t)):=by
   have BK:(Set.univ:sS ℝ)=Ý (-(L/2)) (L/2)∪(ic (-(L/2))∪f9 (L/2)):=by
    ext t;simp only[Set.mem_univ,el,Ο,ew,aE,true_iff];by_cases h1:t< -(L/2);·exact Or.inr (Or.inl h1)
    ·by_cases h2:L/2<t;·exact Or.inr (Or.inr h2)
     ·exact Or.inl ⟨by linarith,by linarith⟩
   rw[←setIntegral_univ,BK,ϒ (Set.disjoint_union_right.2 ⟨Ϥ.2 fun t xy yz=>by linarith[xy.1,ew.1 yz],Ϥ.2 fun t xy yz=>by linarith[xy.2,aE.1 yz]⟩) (gY.union ħ) gb.integrableOn (gb.integrableOn.union gb.integrableOn),ϒ (Ϥ.2 fun t xy yz=>by linarith[ew.1 xy,aE.1 yz]) ħ gb.integrableOn gb.integrableOn]
  have kh:∫t in Ý (-(L/2)) (L/2),Φ t≤250000*(cs α)^2*(1/α):=by
   let aG:ℕ→ℂ:=fun n=>ţ n*(Λ n:ℂ);have G4:aG 0=0:=by simp[aG]
   have Ac:∀n:ℕ,1≤n→‖aG n‖≤1*(1+À (n:ℝ)):=fun n hn=>by
    simp only[aG,ä,Ø,Î û];have ki:‖ţ n‖≤1:=by simp only[ţ];split_ifs;exact ų n;simp
    calc‖ţ n‖*Λ n≤1*À (n:ℝ):=Ĝ ki vu û Œ
    _≤1*(1+À (n:ℝ)):=by linarith
   have yW:=cB (1+α) 1 (by linarith) Œ aG G4 Ac;have Bm:∫t:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Å*t)))/((1+α:ℝ)+Å*t)‖^2≤2*Ó*(4200*(1/α)):=by
    have wE:∀n,¬Í ((Á 5 ⌊2*X⌋₊).filter Ê) n→ţ n=0:=by
     intro n hn;simp only[ţ,c1];intro eA;exfalso;apply hn;refine⟨eA.1,fun p hp=>?_⟩;have cZ:=eA.2 p hp;simp only[ō,Ã,Ä]at cZ⊢;have xC:5≤p:=by
      have Ed:(100:ℝ)≤Y:=(by linarith[Õ (100:ℝ)]:(100:ℝ)≤Â 100).trans (î.2 bN);have:(5:ℝ)<(p:ℝ):=by linarith[cZ.2.2]
      exact_mod_cast this.le
     exact⟨⟨xC,cZ.1.2⟩,cZ.2.1⟩
    have h1:=eN (2*X) α rg Δ jl ţ (fun n=>by simp only[ţ];split_ifs;exact ų n;simp) wE;have h2:=yW.2;have gf:0<2*Ó:=by positivity
    have ů:∫t:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Å*t)))/((1+α:ℝ)+Å*t)‖^2=2*Ó*∫v in Ioi (0:ℝ),‖∑n∈Á 1 ⌊Â v⌋₊,aG n‖^2*Â (-2*(1+α)*v):=by rw[h2];field_simp[gf.ne']
    rw[ů];exact Ç (h1.trans (Ç (mu _ _) (by norm_num))) gf.le
   have g_:∀t∈Ý (-(L/2)) (L/2),Φ t≤(cs α)^2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Å*t)))/((1+α:ℝ)+Å*t)‖^2:=by
    intro t ht;set s:ℂ:=((1+α:ℝ):ℂ)+Å*t;have hZ:=eO X Y hX gk Ē gm h ei ϰ ų s (by simp[s];linarith);have DA:=mS t (cP.2 ht);simp only[Φ,aR,aG];have tE:-(((1+α:ℝ):ℂ)+Å*t)=-s:=rfl;have yK:-((1:ℂ)+(α:ℂ)+Å*t)=-s:=by simp[s]
    have Dg:(∑' n:ℕ,co n*(cY n:ℂ)*((n:ℝ):ℂ)^(-s))=((∑' a:ℕ,bi a*((a:ℝ):ℂ)^(-s))*(∑' b:ℕ,ţ b*((b:ℝ):ℂ)^(-s)))*(∑' m:ℕ,ţ m*(Λ m:ℂ)*((m:ℝ):ℂ)^(-s)):=hZ;simp_rw[tE];rw[Dg,dn,ä,aP];simp_rw[←yK];exact Ñ (ě (Û _) DA 2) (Ĉ _)
   calc∫t in Ý (-(L/2)) (L/2),Φ t≤∫t in Ý (-(L/2)) (L/2),(cs α)^2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Å*t)))/((1+α:ℝ)+Å*t)‖^2:=Ą gb.integrableOn (yW.1.const_mul _).integrableOn á g_
   _≤∫t:ℝ,(cs α)^2*‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Å*t)))/((1+α:ℝ)+Å*t)‖^2:=dQ (yW.1.const_mul _) (É fun _=>by positivity)
   _=(cs α)^2*∫t:ℝ,‖(∑' n:ℕ,aG n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Å*t)))/((1+α:ℝ)+Å*t)‖^2:=é _ _
   _≤(cs α)^2*(2*Ó*(4200*(1/α))):=by gcongr
   _≤250000*(cs α)^2*(1/α):=by
    have It:Ó≤4:=xp.le;have:0≤(cs α)^2*(1/α):=by positivity
    nlinarith
  have F9:(∫t in ic (-(L/2)),Φ t)+(∫t in f9 (L/2),Φ t)≤51200/L+6400/(α^3*L^2):=by
   let b:ℕ→ℂ:=fun n=>if n=0 then 0 else aR n*(((n:ℝ)^(-(1+α)):ℝ):ℂ);have Bh:b 0=0:=by simp[b]
   have ln:∀t:ℝ,(∑' n:ℕ,aR n*((n:ℝ):ℂ)^(-((1+α:ℝ)+Å*t)))=∑' n:ℕ,b n*È (↑(-(t*À (n:ℝ)))*I):=fun t=>ό fun n=>by
    by_cases hn:n=0;·subst hn;simp[aR,b,DE]
    ·have þ:(0:ℝ)<(n:ℝ):=by positivity
     simp only[b,ĭ hn];rw[æ (by exact_mod_cast þ.ne'),←ā þ.le,ė þ (-(1+α))];have ũ:(À (n:ℝ):ℂ)*-(((1+α:ℝ):ℂ)+Å*t)=((À (n:ℝ)*-(1+α):ℝ):ℂ)+(↑(-(t*À (n:ℝ)))*I):=by push_cast;ring
     rw[ũ,Ĳ,Η];ring
   have nC:∀n:ℕ,1≤n→‖b n‖≤À (n:ℝ)*(n:ℝ)^(-(1+α)):=fun n hn=>by
    have b6:n≠0:=by omega
    simp only[b,ĭ b6,aR,ä,Ø,Î (mC n hn).1,Î (by positivity:0≤(n:ℝ)^(-(1+α)))];have ki:‖co n‖≤1:=by simp only[co];split_ifs;exact ų n;simp
    calc‖co n‖*cY n*(n:ℝ)^(-(1+α))≤1*À (n:ℝ)*(n:ℝ)^(-(1+α)):=by gcongr;exact(mC n hn).2
    _=À (n:ℝ)*(n:ℝ)^(-(1+α)):=by ring
   have xw:=ŷ α Δ jl;have s9:=ŷ (α/2) (by linarith) (by linarith);have vS:ï (fun n:ℕ=>‖b n‖):=by
    refine(s9.1.mul_left (2/α)).of_nonneg_of_le (fun _=>Û _) fun n=>?_;by_cases hn:n=0;·subst hn;simp[Bh]
    ·have aI:1≤n:=by omega
     have þ:(0:ℝ)<(n:ℝ):=by positivity
     simp only[ğ aI];have bv:À (n:ℝ)≤(2/α)*(n:ℝ)^(α/2):=by
      have h1:À ((n:ℝ)^(α/2))≤(n:ℝ)^(α/2):=by linarith[Ò (ü þ (α/2))]
      rw[bY þ]at h1;rw[gt,ă Δ];linarith
     calc‖b n‖≤À (n:ℝ)*(n:ℝ)^(-(1+α)):=nC n aI
     _≤((2/α)*(n:ℝ)^(α/2))*(n:ℝ)^(-(1+α)):=by gcongr
     _=(2/α)*(n:ℝ)^(-(1+α/2)):=by rw[ķ,←Į þ];congr 2;ring
   have nf:ï (fun n:ℕ=>‖b n‖^2)∧(∑' n:ℕ,‖b n‖^2)≤64:=by
    have pw:=e_;have g_:∀n:ℕ,‖b n‖^2≤ if 1≤n then(À (n:ℝ))^2/(n:ℝ)^2 else 0:=fun n=>by
     by_cases hn:n=0;·subst hn;simp[Bh]
     ·have aI:1≤n:=by omega
      have þ:(0:ℝ)<(n:ℝ):=by positivity
      simp only[ğ aI];have h1:=ě (Û _) (nC n aI) 2;rw[aP]at h1;have h2:((n:ℝ)^(-(1+α)))^2≤1/(n:ℝ)^2:=by rw[sq,←Į þ,ϴ,←cV (n:ℝ),←Ł þ.le];exact ê (by exact_mod_cast aI) (by linarith)
      calc‖b n‖^2≤(À (n:ℝ))^2*((n:ℝ)^(-(1+α)))^2:=h1
      _≤(À (n:ℝ))^2*(1/(n:ℝ)^2):=Ç h2 (Ĉ _)
      _=(À (n:ℝ))^2/(n:ℝ)^2:=by ring
    have eA:=pw.1.of_nonneg_of_le (fun _=>Ĉ _) g_;exact⟨eA,(gG g_ eA pw.1).trans pw.2⟩
   have lr:ï (fun n:ℕ=>(n:ℝ)*‖b n‖^2)∧(∑' n:ℕ,(n:ℝ)*‖b n‖^2)≤8/α^3:=by
    have g_:∀n:ℕ,(n:ℝ)*‖b n‖^2≤(4/α^2)*(if 1≤n then(n:ℝ)^(-(1+α))else 0):=fun n=>by
     by_cases hn:n=0;·subst hn;simp[Bh]
     ·have aI:1≤n:=by omega
      have þ:(0:ℝ)<(n:ℝ):=by positivity
      simp only[ğ aI];have bv:À (n:ℝ)≤(2/α)*(n:ℝ)^(α/2):=by
       have h1:À ((n:ℝ)^(α/2))≤(n:ℝ)^(α/2):=by linarith[Ò (ü þ (α/2))]
       rw[bY þ]at h1;rw[gt,ă Δ];linarith
      have wl:(À (n:ℝ))^2≤(4/α^2)*(n:ℝ)^α:=by
       have h1:(À (n:ℝ))^2≤((2/α)*(n:ℝ)^(α/2))^2:=ě (Ö (by exact_mod_cast aI)) bv 2;have h2:((2/α)*(n:ℝ)^(α/2))^2=(4/α^2)*(n:ℝ)^α:=by rw[aP,kO,sq ((n:ℝ)^(α/2)),←Į þ];norm_num
       linarith
      have h1:=ě (Û _) (nC n aI) 2;rw[aP]at h1;have d6:(n:ℝ)*((n:ℝ)^α*((n:ℝ)^(-(1+α)))^2)=(n:ℝ)^(-(1+α)):=by rw[sq,←Į þ,←Į þ,Ş (n:ℝ),←vf þ.ne'];congr 1;ring
      calc(n:ℝ)*‖b n‖^2≤(n:ℝ)*((À (n:ℝ))^2*((n:ℝ)^(-(1+α)))^2):=by gcongr
      _≤(n:ℝ)*(((4/α^2)*(n:ℝ)^α)*((n:ℝ)^(-(1+α)))^2):=by gcongr
      _=(4/α^2)*((n:ℝ)*((n:ℝ)^α*((n:ℝ)^(-(1+α)))^2)):=by ring
      _=(4/α^2)*(n:ℝ)^(-(1+α)):=by rw[d6]
    have eA:=(xw.1.mul_left (4/α^2)).of_nonneg_of_le (fun _=>by positivity) g_;refine⟨eA,?_⟩;calc∑' n:ℕ,(n:ℝ)*‖b n‖^2≤∑' n:ℕ,(4/α^2)*(if 1≤n then(n:ℝ)^(-(1+α))else 0):=gG g_ eA (xw.1.mul_left _)
    _=(4/α^2)*∑' n:ℕ,(if 1≤n then(n:ℝ)^(-(1+α))else 0):=η
    _≤(4/α^2)*(2/α):=Ç xw.2 (by positivity)
    _=8/α^3:=by ring
   have tg:ï (fun n:ℕ=>(L+(n:ℝ))*‖b n‖^2):=by
    have ũ:(fun n:ℕ=>(L+(n:ℝ))*‖b n‖^2)=fun n=>L*‖b n‖^2+(n:ℝ)*‖b n‖^2:=by funext n;ring
    rw[ũ];exact(nf.1.mul_left L).add lr.1
   have s3:Φ=fun t=>‖(∑' n:ℕ,b n*È (↑(-(t*À (n:ℝ)))*I))/((1+α:ℝ)+Å*t)‖^2:=by funext t;simp only[Φ,ln t]
   have Ck:=d3 α L Δ (by linarith) b Bh vS tg (s3▸gb);rw[←s3]at Ck;have rr:(∑' n:ℕ,(L+(n:ℝ))*‖b n‖^2)≤L*64+8/α^3:=by
    have ũ:(fun n:ℕ=>(L+(n:ℝ))*‖b n‖^2)=fun n=>L*‖b n‖^2+(n:ℝ)*‖b n‖^2:=by funext n;ring
    rw[ũ,c7 (nf.1.mul_left L) lr.1,η];linarith[Ç nf.2 Ÿ.le,lr.2]
   calc(∫t in ic (-(L/2)),Φ t)+(∫t in f9 (L/2),Φ t)≤(800/L^2)*(L*64+8/α^3):=Ck.trans (Ç rr (by positivity))
   _=51200/L+6400/(α^3*L^2):=by field_simp[Ÿ.ne',Δ.ne'];ring
  have DT:∫v in Ioi (0:ℝ),‖∑n∈Á 1 ⌊Â v⌋₊,aR n‖^2*Â (-2*(1+α)*v)≤250000*(cs α)^2*(1/α)+51200/L+6400/(α^3*L^2):=by
   have h1:1/(2*Ó)≤1:=by rw[Ű (by positivity)];linarith[vp]
   rw[Is.2,rp];have gh:0≤(∫t in Ý (-(L/2)) (L/2),Φ t)+((∫t in ic (-(L/2)),Φ t)+(∫t in f9 (L/2),Φ t)):=AX (ag á fun _ _=>Ĉ _) (AX (ag gY fun _ _=>Ĉ _) (ag ħ fun _ _=>Ĉ _));calc(1/(2*Ó))*_≤1*_:=Ñ h1 gh
   _≤_:=by rw[ĳ];linarith
  have DS:∫y in Ý (Â 2) u,‖LR y‖^2/y^(3+2*α)≤250000*(cs α)^2*(1/α)+51200/L+6400/(α^3*L^2):=by
   have z0:∫y in Ý (Â 2) u,‖LR y‖^2/y^(3+2*α)=∫v in Ý (2:ℝ) (À u),‖∑n∈Á 1 ⌊Â v⌋₊,aR n‖^2*Â (-2*(1+α)*v):=by
    have GD:Â '' Ý (2:ℝ) (À u)=Ý (Â 2) u:=by
     ext y;simp only[Set.mem_image,Ο];constructor;·rintro⟨v,⟨h1,h2⟩,rfl⟩;refine⟨î.2 h1,?_⟩;have:=î.2 h2;rwa[ĕ ϯ]at this
     ·rintro⟨h1,h2⟩;have hy:0<y:=à ď h1;refine⟨À y,⟨?_,Ï hy h2⟩,ĕ hy⟩;have:=Ï ď h1;rwa[ì]at this
    rw[←GD,El á (fun v _=>(Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn];refine ð á fun v hv=>?_;have jC:Â v≤u:=by have:=î.2 hv.2;rwa[ĕ ϯ]at this
    have Ar:LR (Â v)=∑n∈Á 1 ⌊Â v⌋₊,aR n:=by refine Ì rfl fun n hn=>?_;have Ga:n∈Á 1 ⌊u⌋₊:=Ä.2 ⟨(Ä.mp hn).1,(Ä.mp hn).2.trans (af jC)⟩;simp only[aR,rW n Ga]
    rw[Ψ (Ô v),œ,Ar,ė (Ô v),ì];have nm:Â v/Â (v*(3+2*α))=Â (-2*(1+α)*v):=by rw[←Real.exp_sub];congr 1;ring
    rw[H2,Ş (Â v),dn,nm]
   rw[z0];have tq:Ý (2:ℝ) (À u)⊆Ioi (0:ℝ):=fun v hv=>aE.2 (by linarith[hv.1]);have uj:đ (fun v:ℝ=>‖∑n∈Á 1 ⌊Â v⌋₊,aR n‖^2*Â (-2*(1+α)*v)) (Ioi 0):=by
    refine(ak (show-α<0 by linarith) 0).const_mul ((2/α)^2)|>.mono' ?_ ?_;·exact(((Τ (fun N:ℕ=>‖∑n∈Á 1 N,aR n‖)).comp (ϛ.comp eS)).pow_const 2|>.mul (eS.comp (ς.mul ϗ))).aestronglyMeasurable
    ·refine(c5 ħ).2 (É fun v hv=>?_);rw[Î (by positivity)];have qF:‖∑n∈Á 1 ⌊Â v⌋₊,aR n‖≤(2/α)*Â ((1+α/2)*v):=by
      have h1:‖∑n∈Á 1 ⌊Â v⌋₊,aR n‖≤Â v*v:=by
       calc _≤∑n∈Á 1 ⌊Â v⌋₊,‖aR n‖:=ĩ _ _
       _≤∑_n∈Á 1 ⌊Â v⌋₊,v:=by
        refine Ð fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;simp only[aR,ä,Ø,Î (mC n aI).1];have ki:‖co n‖≤1:=by simp only[co];split_ifs;exact ų n;simp
        have oE:À (n:ℝ)≤v:=by have:=Ï (by positivity) ((Ņ.2 (Ä.mp hn).2).trans (í (Ô v).le));rwa[ì]at this
        calc‖co n‖*cY n≤1*À (n:ℝ):=Ĝ ki (mC n aI).2 (mC n aI).1 Œ
        _≤v:=by rw[ĳ];exact oE
       _=(⌊Â v⌋₊:ℝ)*v:=by simp
       _≤Â v*v:=Ñ (í (Ô v).le) (aE.1 hv).le
      have BJ:v≤(2/α)*Â (α/2*v):=by
       have h2:α/2*v≤Â (α/2*v):=by linarith[Õ (α/2*v)]
       rw[gt,ă Δ];linarith
      calc‖∑n∈Á 1 ⌊Â v⌋₊,aR n‖≤Â v*((2/α)*Â (α/2*v)):=h1.trans (Ç BJ (Ô v).le)
      _=(2/α)*Â ((1+α/2)*v):=by rw[←ķ,Ş (Â v),ķ,←ñ];congr 2;ring
     have gQ:=ě (Û _) qF 2;rw[aP,sq (Â _),←ñ]at gQ;calc‖∑n∈Á 1 ⌊Â v⌋₊,aR n‖^2*Â (-2*(1+α)*v)≤((2/α)^2*Â ((1+α/2)*v+(1+α/2)*v))*Â (-2*(1+α)*v):=Ñ gQ (Ô _).le
     _=(2/α)^2*Â (-α*v):=by rw[ķ,←ñ];congr 2;ring
   exact(fg uj (É fun _=>by positivity) (É tq)).trans DT
  have wV:∫y in Ý (Â 2) u,1/y^(1+2*α)≤1/(2*α):=by
   have ũ:cu (fun y:ℝ=>1/y^(1+2*α)) (fun y=>y^(-(1+2*α))) (Ý (Â 2) u):=fun y hy=>by dsimp only;rw[ϴ,Ł (à ď hy.1).le]
   rw[ð á ũ,Ū,←ī eL,bA (Or.inr ⟨by linarith,fun h0=>by rw[ĺ eL]at h0;linarith[h0.1,ď]⟩)];have kE:(Â 2)^(-(2*α))≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by linarith[Õ (2:ℝ)]) (by linarith);have qN:0≤u^(-(2*α)):=by positivity
   rw[show-(1+2*α)+1=-(2*α)by ring];have h1:(u^(-(2*α))-(Â 2)^(-(2*α)))/ -(2*α)=((Â 2)^(-(2*α))-u^(-(2*α)))/(2*α):=by ring
   rw[h1];exact õ (by linarith) (by positivity)
  have EV:=dl (a:=Â 2) (b:=u) (f:=fun y=>‖LR y‖/y^((3+2*α)/2)) (g:=fun y=>1/y^((1+2*α)/2)) (by
   have gQ:cu (fun y:ℝ=>(‖LR y‖/y^((3+2*α)/2))^2) (fun y=>‖LR y‖^2/y^(3+2*α)) (Ý (Â 2) u):=fun y hy=>by dsimp only;rw[kO,←χ (y^_) 2,←Ϡ (à ď hy.1).le];congr 2;ring
   refine(Ŧ (hs:=Ķ.ne) (C:=(u*À u)^2)).mono' ?_ ?_;·exact(((io cY).div (ϗ.pow_const _)).pow_const 2).aestronglyMeasurable
   ·refine(c5 á).2 (É fun y hy=>?_);rw[Î (Ĉ _),show(‖LR y‖/y^((3+2*α)/2))^2=‖LR y‖^2/y^(3+2*α)from gQ hy];have ġ:0<y:=à ď hy.1;have kE:1≤y^(3+2*α):=Ϯ (by linarith[Õ (2:ℝ),hy.1]) (by linarith);have DQ:‖LR y‖≤u*À u:=by
     calc‖LR y‖≤∑n∈Á 1 ⌊y⌋₊,‖g n*(cY n:ℂ)‖:=ĩ _ _
     _≤∑_n∈Á 1 ⌊y⌋₊,À u:=by
      refine Ð fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;rw[ä,Ø,Î (mC n aI).1];calc‖g n‖*cY n≤1*À (n:ℝ):=Ĝ (ar n) (mC n aI).2 (mC n aI).1 Œ
      _≤À u:=by rw[ĳ];exact Ï (by positivity) ((Ņ.2 (Ä.mp hn).2).trans ((í ġ.le).trans hy.2))
     _=(⌊y⌋₊:ℝ)*À u:=by simp
     _≤u*À u:=Ñ ((í ġ.le).trans hy.2) (by linarith)
    exact(nX (Ĉ _) kE).trans (ě (Û _) DQ 2)) (by
   have bs:ce (fun y:ℝ=>(1/y^((1+2*α)/2))^2) (Ý (Â 2) u):=by refine Fh (aj İ (Fg ι fun y hy=>Or.inl (à ď hy.1).ne') fun y hy=>(ü (à ď hy.1) _).ne') 2
   exact bs.integrableOn_Icc) (by
   refine(Ŧ (hs:=Ķ.ne) (C:=u*À u)).mono' ?_ ?_;·exact(((io cY).div (ϗ.pow_const _)).mul (ς.div (ϗ.pow_const _))).aestronglyMeasurable
   ·refine(c5 á).2 (É fun y hy=>?_);have ġ:0<y:=à ď hy.1;rw[Î (by positivity)];have kE:1≤y^((3+2*α)/2):=Ϯ (by linarith[Õ (2:ℝ),hy.1]) (by linarith);have qN:1≤y^((1+2*α)/2):=Ϯ (by linarith[Õ (2:ℝ),hy.1]) (by linarith);have DQ:‖LR y‖≤u*À u:=by
     calc‖LR y‖≤∑n∈Á 1 ⌊y⌋₊,‖g n*(cY n:ℂ)‖:=ĩ _ _
     _≤∑_n∈Á 1 ⌊y⌋₊,À u:=by
      refine Ð fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;rw[ä,Ø,Î (mC n aI).1];calc‖g n‖*cY n≤1*À (n:ℝ):=Ĝ (ar n) (mC n aI).2 (mC n aI).1 Œ
      _≤À u:=by rw[ĳ];exact Ï (by positivity) ((Ņ.2 (Ä.mp hn).2).trans ((í ġ.le).trans hy.2))
     _=(⌊y⌋₊:ℝ)*À u:=by simp
     _≤u*À u:=Ñ ((í ġ.le).trans hy.2) (by linarith)
    calc(‖LR y‖/y^((3+2*α)/2))*(1/y^((1+2*α)/2))≤‖LR y‖*1:=Ĝ (nX (Û _) kE) (dc qN (by positivity)) (by positivity) (Û _)
    _≤u*À u:=by rw[Ō];exact DQ);have dT:cu (fun y:ℝ=>‖LR y‖/y^(2+2*α)) (fun y=>(‖LR y‖/y^((3+2*α)/2))*(1/y^((1+2*α)/2))) (Ý (Â 2) u):=fun y hy=>by have ġ:0<y:=à ď hy.1;dsimp only;rw[ϐ,div_div,←Į ġ];congr 2;ring
  have zK:cu (fun y:ℝ=>(‖LR y‖/y^((3+2*α)/2))^2) (fun y=>‖LR y‖^2/y^(3+2*α)) (Ý (Â 2) u):=fun y hy=>by dsimp only;rw[kO,←χ (y^_) 2,←Ϡ (à ď hy.1).le];congr 2;ring
  have zD:cu (fun y:ℝ=>(1/y^((1+2*α)/2))^2) (fun y=>1/y^(1+2*α)) (Ý (Â 2) u):=fun y hy=>by dsimp only;rw[kO,Bt,←χ (y^_) 2,←Ϡ (à ď hy.1).le];congr 2;ring
  rw[ð á dT];rw[ð á zK,ð á zD]at EV;have rD:∀a b c:ℝ,0≤a→0≤b→0≤c→Æ (a+b+c)≤Æ a+Æ b+Æ c:=by
   intro a b c ha hb hc;rw[vo];refine⟨by positivity,?_⟩;have h1:(Æ a+Æ b+Æ c)^2=a+b+c+2*Æ a*Æ b+2*Æ a*Æ c+2*Æ b*Æ c:=by nlinarith[ϣ ha,ϣ hb,ϣ hc]
   rw[h1];nlinarith[ū a,ū b,ū c]
  calc∫y in Ý (Â 2) u,(‖LR y‖/y^((3+2*α)/2))*(1/y^((1+2*α)/2))≤Æ (250000*(cs α)^2*(1/α)+51200/L+6400/(α^3*L^2))*Æ (1/(2*α)):=EV.trans (Ĝ (Š DS) (Š wV) (ū _) (ū _))
  _≤(Æ (250000*(cs α)^2*(1/α))+Æ (51200/L)+Æ (6400/(α^3*L^2)))*Æ (1/α):=by refine Ĝ (rD _ _ _ (by positivity) (by positivity) (by positivity)) (Š (ã Δ (by linarith))) (ū _) (by positivity)
  _≤500*(cs α/α)+300*Æ (1/(α*L))+300*Â 12*(1/(α^2*L)):=by
   have xy:Æ (250000*(cs α)^2*(1/α))*Æ (1/α)=500*(cs α/α):=by
    rw[←ϵ (by positivity)];have h1:250000*(cs α)^2*(1/α)*(1/α)=(500*(cs α/α))^2:=by ring
    rw[h1,kQ (by positivity)]
   have yz:Æ (51200/L)*Æ (1/α)≤300*Æ (1/(α*L)):=by
    rw[←ϵ (by positivity),show(51200/L)*(1/α)=51200*(1/(α*L))by ring,ϵ (by norm_num)];have:Æ 51200≤300:=by rw[ve (by norm_num)];norm_num
    exact Ñ this (ū _)
   have JB:Æ (6400/(α^3*L^2))*Æ (1/α)≤300*Â 12*(1/(α^2*L)):=by
    rw[←ϵ (by positivity)];have h1:(6400/(α^3*L^2))*(1/α)=(80*(1/(α^2*L)))^2:=by ring
    rw[h1,kQ (by positivity)];have Dm:(1:ℝ)≤Â 12:=a7 (by norm_num);have:0≤1/(α^2*L):=by positivity
    nlinarith
   linarith
 have nI:Ă (fun p:ℝ×ℝ=>‖LR p.1‖/p.1^(2+2*p.2)) ((ô.restrict (Ý (Â 2) u)).prod (ô.restrict (Ĥ ſ 1))):=by
  rw[e4];have t2:((ô:mz ℝ).prod (ô:mz ℝ)) (Ý (Â 2) u×ˢĤ ſ 1)<⊤:=by rw[sF];exact ENNReal.mul_lt_top Ķ measure_Ioc_lt_top
  refine(Ŧ (hs:=t2.ne) (C:=u*À u)).mono' ?_ ?_;·exact(((io cY).comp d').div (d'.pow (ς.add (ς.mul bO)))).aestronglyMeasurable
  ·refine(c5 (á.prod Ĩ)).2 (É fun p hp=>?_);have ġ:0<p.1:=à ď hp.1.1;rw[Î (by positivity)];have kE:1≤p.1^(2+2*p.2):=Ϯ (by linarith[Õ (2:ℝ),hp.1.1]) (by linarith[hp.2.1,ϻ]);have DQ:‖LR p.1‖≤u*À u:=by
    calc‖LR p.1‖≤∑n∈Á 1 ⌊p.1⌋₊,‖g n*(cY n:ℂ)‖:=ĩ _ _
    _≤∑_n∈Á 1 ⌊p.1⌋₊,À u:=by
     refine Ð fun n hn=>?_;have aI:1≤n:=(Ä.mp hn).1;rw[ä,Ø,Î (mC n aI).1];calc‖g n‖*cY n≤1*À (n:ℝ):=Ĝ (ar n) (mC n aI).2 (mC n aI).1 Œ
     _≤À u:=by rw[ĳ];exact Ï (by positivity) ((Ņ.2 (Ä.mp hn).2).trans ((í ġ.le).trans hp.1.2))
    _=(⌊p.1⌋₊:ℝ)*À u:=by simp
    _≤u*À u:=Ñ ((í ġ.le).trans hp.1.2) (by linarith)
   exact(nX (Û _) kE).trans DQ
 have s_:∫y in Ý (Â 2) u,∫α in Ĥ ſ 1,‖LR y‖/y^(2+2*α)=∫α in Ĥ ſ 1,∫y in Ý (Â 2) u,‖LR y‖/y^(2+2*α):=ϳ nI;have fU:đ (fun α:ℝ=>cs α/α) (Ĥ ſ 1):=by
  have Ε:Ĥ ſ 1=Ĥ ſ ϋ∪Ĥ ϋ 1:=(gv ρ ca).symm;rw[Ε,integrableOn_union];constructor
  ·have ũ:cu (fun α:ℝ=>cs α/α) (fun α=>Θ*Â 72*((Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ))/α)) (Ĥ ſ ϋ):=by intro α cf;simp only[cs,ğ cf.2];ring
   have bs:ce (fun α:ℝ=>Θ*Â 72*((Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ))/α)) (Ý ſ ϋ):=by refine Fi İ (aj ((İ.mul (nS (aj İ ι fun α cf=>(à ϻ cf.1).ne'))).add İ) ι fun α cf=>(à ϻ cf.1).ne')
   exact(bs.integrableOn_Icc.mono_set al).congr_fun ũ.symm Ĩ
  ·have ũ:cu (fun α:ℝ=>cs α/α) (fun α=>(2/α)/α) (Ĥ ϋ 1):=by intro α cf;simp only[cs,ĭ (i7.2 cf.1)]
   have bs:ce (fun α:ℝ=>(2/α)/α) (Ý ϋ 1):=by refine aj (aj İ ι fun α cf=>(à fY cf.1).ne') ι fun α cf=>(à fY cf.1).ne'
   exact(bs.integrableOn_Icc.mono_set al).congr_fun ũ.symm Ĩ
 have nw:đ (fun α:ℝ=>Æ (1/(α*L))) (Ĥ ſ 1):=by
  have bs:ce (fun α:ℝ=>Æ (1/(α*L))) (Ý ſ 1):=by refine nS (aj İ (ι.mul İ) fun α cf=>(gW (à ϻ cf.1) Ÿ).ne')
  exact bs.integrableOn_Icc.mono_set al
 have mL:đ (fun α:ℝ=>1/(α^2*L)) (Ĥ ſ 1):=by
  have bs:ce (fun α:ℝ=>1/(α^2*L)) (Ý ſ 1):=by refine aj İ ((ι.pow 2).mul İ) fun α cf=>(gW (ia (à ϻ cf.1)) Ÿ).ne'
  exact bs.integrableOn_Icc.mono_set al
 have oN:đ (fun α:ℝ=>∫y in Ý (Â 2) u,‖LR y‖/y^(2+2*α)) (Ĥ ſ 1):=nI.integral_prod_right;have mm:đ (fun y:ℝ=>∫α in Ĥ ſ 1,‖LR y‖/y^(2+2*α)) (Ý (Â 2) u):=nI.integral_prod_left;rcases fx L ĵ o6 with⟨E2,DZ,KC,KB⟩;have so:∫α in Ĥ ſ 1,cs α/α≤Θ*Â 72*(4*L*Â (-ĵ/2)+8*L*(1/L^(1/16:ℝ)))+20*L*(1/L^(1/16:ℝ)):=by
  have Ε:Ĥ ſ 1=Ĥ ſ ϋ∪Ĥ ϋ 1:=(gv ρ ca).symm;rw[Ε,ϒ (nP aA) Ĩ (fU.mono_set (Set.Ioc_subset_Ioc_right ca)) (fU.mono_set (Set.Ioc_subset_Ioc_left ρ))];have h1:∫α in Ĥ ſ ϋ,cs α/α=Θ*Â 72*∫α in Ĥ ſ ϋ,(Â (-ĵ/2)*Æ (L/α)+L^(3/4:ℝ))/α:=by rw[←é];refine ð Ĩ fun α cf=>by simp only[cs,ğ cf.2];ring
  have h2:∫α in Ĥ ϋ 1,cs α/α=∫α in Ĥ ϋ 1,(2/α)/α:=ð Ĩ fun α cf=>by simp only[cs,ĭ (i7.2 cf.1)]
  rw[h1,h2];exact ώ (Ç E2 (by positivity)) DZ
 have E1:∫y in Ý (Â 2) u,‖LR y‖/(y^2*À y)≤20*(500*(Θ*Â 72*(4*L*Â (-ĵ/2)+8*L*(1/L^(1/16:ℝ)))+20*L*(1/L^(1/16:ℝ)))+300*2+300*Â 12*2):=by
  have h1:∫y in Ý (Â 2) u,‖LR y‖/(y^2*À y)≤20*∫y in Ý (Â 2) u,∫α in Ĥ ſ 1,‖LR y‖/y^(2+2*α):=by rw[←é];exact Ą (ke cY mC) (mm.const_mul 20) á u5
  refine h1.trans (Ç ?_ (by norm_num));rw[s_];have h2:∫α in Ĥ ſ 1,∫y in Ý (Â 2) u,‖LR y‖/y^(2+2*α)≤∫α in Ĥ ſ 1,(500*(cs α/α)+300*Æ (1/(α*L))+300*Â 12*(1/(α^2*L))):=Ą oN (((fU.const_mul 500).add (nw.const_mul 300)).add (mL.const_mul _)) Ĩ pN;refine h2.trans ?_;have kI:=c4 ((fU.const_mul 500).add (nw.const_mul 300)) (mL.const_mul (300*Â 12));have x1:=c4 (fU.const_mul 500) (nw.const_mul 300);simp only[lj]at kI x1;rw[kI,x1,é,é,é];linarith[Ç so (by norm_num:(0:ℝ)≤500),Ç KB (by norm_num:(0:ℝ)≤300),Ç KC (by positivity:(0:ℝ)≤300*Â 12)]
 have sr:1≤L*(1/L^(1/16:ℝ)):=by
  rw[ϐ,cM (ü Ÿ _)];calc L^(1/16:ℝ)≤L^(1:ℝ):=ê (by linarith) (by norm_num)
  _=L:=cW _
 have Kb:Â 72≤10^32:=by
  have zR:Â 1≤2.72:=aM.le.trans (by norm_num);have KQ:Â 72=(Â 1)^72:=by rw[←cy];norm_num
  rw[KQ];calc(Â 1)^72≤(2.72:ℝ)^72:=ě (Ô 1).le zR 72
  _≤10^32:=by norm_num
 have Dm:Â 12≤10^6:=by
  have zR:Â 1≤2.72:=aM.le.trans (by norm_num);have Ec:Â 12=(Â 1)^12:=by rw[←cy];norm_num
  rw[Ec];calc(Â 1)^12≤(2.72:ℝ)^12:=ě (Ô 1).le zR 12
  _≤10^6:=by norm_num
 have EF:0≤L*Â (-ĵ/2):=by positivity
 have wc:0≤L*(1/L^(1/16:ℝ)):=by positivity
 have Hx:0≤Θ:=by linarith
 have x6:L≤2*À u:=by linarith
 calc∫y in Ý (Â 2) u,‖∑n∈Á 1 ⌊y⌋₊,g n‖/y^2≤2*(128*L*(1/L^(1/16:ℝ))+20*(500*(Θ*Â 72*(4*L*Â (-ĵ/2)+8*L*(1/L^(1/16:ℝ)))+20*L*(1/L^(1/16:ℝ)))+600+600*Â 12))+16:=by linarith
 _≤(10^40/2:ℝ)*Θ*L*(Â (-ĵ/2)+1/L^(1/16:ℝ)):=by
  set E:=L*Â (-ĵ/2);set P:=L*(1/L^(1/16:ℝ));have KI:(10^40/2:ℝ)*Θ*L*(Â (-ĵ/2)+1/L^(1/16:ℝ))=(10^40/2:ℝ)*Θ*(E+P):=by simp only[E,P];ring
  have rt:Θ*Â 72*(4*E+8*P)≤Θ*(10^32:ℝ)*(4*E+8*P):=by gcongr
  have Ea:1≤Θ*P:=by nlinarith[mT,sr]
  have DL:P≤Θ*P:=by nlinarith[mT,wc]
  have bf:2*(128*L*(1/L^(1/16:ℝ))+20*(500*(Θ*Â 72*(4*L*Â (-ĵ/2)+8*L*(1/L^(1/16:ℝ)))+20*L*(1/L^(1/16:ℝ)))+600+600*Â 12))+16=256*P+20000*(Θ*Â 72*(4*E+8*P))+400000*P+24016+24000*Â 12:=by simp only[E,P];ring
  rw[bf,KI];have KK:0≤Θ*E:=by positivity
  nlinarith[rt,Dm,Ea,DL]
 _≤10^40*Θ*À u*(Â (-ĵ/2)+1/L^(1/16:ℝ)):=by
  have gh:0≤Θ*(Â (-ĵ/2)+1/L^(1/16:ℝ)):=by positivity
  nlinarith
end
end
theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1.H3 := by
  unfold OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1.H3
  intro n_L23
  exact (main_R08 sol_L11 (main_R11 sol_L15 (main_R16 n_L23 sol_L24)))
