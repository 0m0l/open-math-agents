import OMAReductions.R_Erdos67_erdos_67_variants_complex_R3
import Mathlib
-- Problem: Erdős Problem 67 (the Erdős discrepancy problem), complex variant
-- Proof of the step Erdos67.erdos_67.variants.complex.R3.H1
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/c105b9ba5ecb2fb4a274f29894cdea056c3da215 (files named below)
/-!
# Proof of the step Erdos67.erdos_67.variants.complex.R3.H1

What is proved, in the order of the statement:
* **Small-`Q_{v, H}` integral (`𝒰_S`)**: `∫_{𝒰_S} |Q_{v, H} R_{v, H}|^2 ≤ C / (log X)^199`.
* **Brun–Titchmarsh** (short-interval prime count): `π(B) - π(A) ≤ C * (B - A) / log(B - A)` for `2 ≤ B - A`, bounding
  the diagonal and near off-diagonal `|t₁ - t₂| ≤ H_U`.
* Euler–Maclaurin summation for the zeta function.
* Tao's generalized Borwein–Choi–Coons theorem (Tao 2016, Section 4): no probability distribution over completely
  multiplicative functions with values on the unit circle and bounded mean square partial sums is pretentious with
  probability `1 - ε` for every `ε > 0`.

Most of this file is not new. It repeats accepted files of this repository for Erdős Problem 67 (the Erdős discrepancy
problem), because a proof for one problem cannot import the files of another. With `E` for
`Erdos67.erdos_67.R2.H2.R1.H1` the repeated files are the reductions E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1 and
the proofs E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2, Erdos67.erdos_67.R2.H2.R1.H2.

Changes: merged into one file, one copy of repeated lemmas, unused lemmas dropped, shorter names and layout, named
hypotheses in slow `nlinarith` calls.

Origin of parts of these files:
* `Erdos67.erdos_67.R2.H2.R1.H2` is a copy of proofs/Erdos67.erdos_67.R1.H2.lean.
-/
noncomputable section
open AEMeasurable renaming ennreal_tsum→KU
open ArithmeticFunction renaming isMultiplicative_moebius→y_,moebius_apply_of_squarefree→Λ,moebius_mul_coe_zeta→y9,mul_apply→y8,natCoe_apply→y7,one_apply→y6,zeta_apply→y5
open Asymptotics.IsBigO renaming of_bound→y4
open Chebyshev renaming theta_le_log4_mul_x→k_,theta→ g1
open Classical renaming choose_spec→RX
open CompactIccSpace renaming isCompact_Icc→PF
open Complex renaming I_im→BG,I_mul_I→vz,I_re→pW,I_sq→BF,I→Â,abs_im_le_norm→pV,abs_re_le_norm→ĭ,add_im→yI,add_re→fL,conj_I→yH,conj_ofReal→ϟ,continuous_ofReal→Ģ,continuous_re→p',cos→ rc,cpow_add→vl,cpow_def_of_ne_zero→Ė,dist_eq→mo,exp_add→Ř,exp_conj→cx,exp_mul_I→ gh,exp_neg→vy,exp_zero→lV,exp→Æ,hasStrictDerivAt_cpow_const→jU,im_ofNat→lU,log→Ϲ,mul_conj'→bf,mul_conj→vk,mul_cpow_ofReal_nonneg→lT,mul_im→nN,mul_re→cq,neg_re→yG,normSq_apply→ū,normSq_eq_norm_sq→nV,norm_I→dH,norm_conj→t8,norm_cpow_eq_rpow_re_of_pos→Ŏ,norm_exp_ofReal_mul_I→Ĩ,norm_exp→lS,norm_natCast_cpow_of_pos→dG,norm_natCast→Η,norm_real→á,ofReal_exp→dc,ofReal_im→cc,ofReal_inv→sW,ofReal_log→ύ,ofReal_mul→Ů,ofReal_natCast→ĕ,ofReal_ne_zero→pU,ofReal_pow→bP,ofReal_re→Ϝ,ofReal_sum→fK,ofReal→Î,one_im→ja,one_re→fJ,re_le_norm→aT,re_ofNat→lR,re_sum→i',real_smul→be,re→nM,sin→ rb,sq_norm→Ϧ,star_def→Ĺ,sub_im→fI,sub_re→fH,zero_cpow→t7,zero_re→vx
open Continuous renaming continuousAt→nL,fourierInv_fourier_eq→PE,if_le→PD,inv₀→ ra,log→PC,mul→l9,neg→PB,smul→PA
open ContinuousOn renaming aestronglyMeasurable→i_,intervalIntegrable→ı
open DifferentiableAt renaming fun_sum→kl
open DirichletCharacter renaming changeLevel_eq_cast_of_dvd'→aL,changeLevel_eq_cast_of_dvd→y3,changeLevel→ŉ,sum_char_inv_mul_char_eq→e0
open ENNReal renaming continuous_ofReal→nU,ofReal_add→sV,ofReal_le_ofReal→ os,ofReal_tsum_of_nonneg→eB,ofReal→Ă
open Equiv renaming Perm→f4
open EulerProduct renaming eulerProduct_completely_multiplicative→ar
open Filter renaming Tendsto→ab,atTop→ϙ,eventually_atTop→ds,eventually_ge_atTop→ϰ,eventually_gt_atTop→mn,tendsto_add_atTop_nat→ai,tendsto_atTop_mono→FL
open Filter.Eventually renaming of_forall→Ú
open Finset renaming Icc_eq_empty→RW,Icc_subset_Icc_right→fn,Icc→À,Ico→pT,Iic→nT,Ioc→Ô,add_sum_erase→jo,card_biUnion_le→ip,card_image_le→eG,card_image_of_injOn→nS,card_le_card→Ĝ,card_le_univ→RV,card_pos→yF,card_range→ gz,card_univ→l8,disjoint_filter→dP,disjoint_left→Ŭ,dvd_prod_of_mem→io,filter_subset→Κ,filter_union_filter_not_eq→k6,induction_on→sU,le_max'→fS,le_sup→eA,max'_mem→iz,measurableSet_biInter→mN,mem_Icc→Ã,mem_Ico→cK,mem_Iic→y2,mem_Ioc→ċ,mem_attach→co,mem_biUnion→dl,mem_coe→aa,mem_filter→Á,mem_image→ù,mem_insert_of_mem→ o1,mem_insert→Ć,mem_map→ŵ,mem_of_mem_erase→bw,mem_product→į,mem_range→ð,mem_singleton→ct,mem_union→ŏ,mem_univ→bZ,min'_le→dO,min'_mem→mM,mul_sum→Ü,ne_of_mem_erase→bR,not_nonempty_iff_eq_empty→Ϟ,prod_congr→ϝ,prod_const→vj,prod_cons→vw,prod_eq_one→BE,prod_eq_zero_iff→ g0,prod_inv_distrib→pS,prod_le_one→t6,prod_le_prod→jT,prod_mul_distrib→ gZ,range→É,single_le_sum→a_,sum_add_distrib→ā,sum_attach→sT,sum_bij→υ,sum_coe_sort→sS,sum_comm→đ,sum_congr→Å,sum_const→Ę,sum_div→jn,sum_eq_single→bg,sum_eq_zero→Ş,sum_fiberwise_of_maps_to→Ϫ,sum_filter_add_sum_filter_not→f3,sum_filter→ë,sum_image→Ĭ,sum_insert→û,sum_le_sum_of_subset_of_nonneg→Ð,sum_le_sum→Í,sum_map→ rv,sum_mul_sq_le_sq_mul_sq→bv,sum_mul_sum→kk,sum_mul→ŧ,sum_nbij→BD,sum_nonneg→ą,sum_product'→jS,sum_range_succ'→dN,sum_range_succ→aY,sum_singleton→cs,sum_sub_distrib→aK,sum_union_inter→p_,sum_union→Ŧ,univ→İ
open Finsupp renaming add_apply→k5,notMem_support_iff→nK,prod_add_index'→ o0,prod→pR,smul_apply→fG,tsub_apply→sR
open Fintype renaming card_fin→vi,card→bb,prod_sum→lQ,sum_equiv→ gg
open Function renaming Injective→ ru,Surjective→SD,comp_apply→aq,mem_support→SC,onFun→vv
open Function.Embedding renaming coeFn_mk→i9
open HasDerivAt renaming fun_sum→Pz
open InfSet renaming sInf→N4
open Int renaming add_one_le_iff→ gy,cast_natCast→eY,cast_pow→mm,cast_zero→Gh,floor_le→ml,floor_mono→pQ,lt_floor_add_one→kg,natAbs_sq→Gg,natAbs→N3,not_even_iff_odd→vh
open JoinedIn renaming of_segment_subset→mL
open List renaming Perm→f2,count_cons→BC,count_finRange→vg,count→eF,finRange→p9,map_cons→FK,mem_ofFn→p8,ofFn_eq_map→y1,ofFn_succ→ oZ,ofFn→ω,perm_iff_count→kj,prod_ofFn→CC
open List.Perm renaming cons_inv→RU,map→RT
open MeasureTheory renaming IntegrableOn→yE,Integrable→bO,Measure→aG,ProbabilityMeasure→i7,integrable_const→Ka,integrable_finset_sum→y0,integral_Icc_eq_integral_Ioc→J',integral_Ioc_eq_integral_Ioo→J_,integral_biUnion_finset→ gY,integral_congr_ae→J9,integral_const_mul→ŕ,integral_finset_sum→mj,measure_union_le→J8,setIntegral_congr_fun→cn,setIntegral_const→J7,setIntegral_eq_integral_of_forall_compl_eq_zero→J6,setIntegral_mono_on→cE,setIntegral_mono_set→cw
open MeasureTheory.Integrable renaming const_mul→Py,mono'→ rt
open MeasureTheory.Measure renaming integral_comp_mul_left→lP
open MeasureTheory.MeasureSpace renaming volume→î
open Metric renaming ball_mem_nhds→jm,ball→ rs,continuousWithinAt_iff→bN,mem_ball→mK,sphere→ez
open MonoidWithZeroHom renaming coe_mk→Ν
open MulChar renaming map_nonunit→cD,one_apply→k4
open MulZeroClass renaming mul_zero→ϕ,zero_mul→bC
open Nat renaming Coprime→Ā,Primes→ß,Prime→Õ,add_div_of_dvd_left→dM,add_lt_add_left→vu,add_mod→ gX,add_right_cancel→vf,add_sub_cancel→ gx,card_Icc→ŀ,card_Ioc→i6,cast_add→Α,cast_le→dL,cast_mul→Ŕ,cast_ne_zero→BB,cast_nonneg→È,cast_ofNat→FI,cast_one→ϐ,cast_prod→h_,cast_sub→ſ,cast_zero→ce,cast→FJ,ceil_le→dK,ceil_lt_add_one→fR,ceil_pos→sQ,clog_mono_right→fQ,clog→Ϙ,coprime_iff_gcd_eq_one→pP,div_add_mod→ś,div_dvd_of_dvd→Χ,div_eq_of_lt→eX,div_le_self→CB,div_lt_iff_lt_mul→jE,div_mul_cancel→lO,div_mul_le_self→k3,div_pos→bs,div_self→J5,dvd_add_left→iy,dvd_gcd→nR,dvd_iff_mod_eq_zero→dJ,dvd_mul_left→cV,dvd_mul_right→cr,dvd_of_mem_divisors→ϗ,dvd_of_mem_primeFactors→ oY,dvd_sub→KT,eq_of_factorization_eq→pO,eq_of_mul_eq_mul_left→ρ,eq_zero_of_le_zero→sP,exists_prime_and_dvd→š,factorial_pos→ gW,factorial_zero→yD,factorial→q_,factorization_div→t5,factorization_eq_zero_of_not_dvd→db,factorization_eq_zero_of_not_prime→ap,factorization_le_iff_dvd→Ϗ,factorization_mul→cm,factorization_pow→eE,factorization_prod_pow_eq_self→lN,floor_le→ŋ,floor_natCast→yZ,floor_of_nonpos→vt,gcd_comm→J4,gcd_dvd_left→ϸ,gcd_dvd_right→ed,gcd_pos_of_pos_left→bM,gcd_rec→KS,gcd→cU,lcm_ne_zero→CA,lcm→aF,le_ceil→Υ,le_div_iff_mul_le→ō,le_floor_iff→aX,le_floor→aS,le_induction→Ś,le_mul_of_pos_left→i5,le_mul_of_pos_right→ rr,le_of_ceil_le→aE,le_of_dvd→ē,le_pow_clog→du,le_succ→fi,lt_ceil→ve,lt_floor_add_one→ϖ,lt_mul_div_succ→kZ,lt_of_not_ge→ix,lt_two_pow_self→kY,mem_divisors→Ϸ,mem_primeFactors→Τ,mod_eq_of_lt→ġ,mod_lt→ϔ,mod_mod_of_dvd→b5,mod_self→ec,mul_add_div→ oq,mul_add_mod_self_right→pN,mul_add_mod→jl,mul_div_cancel'→ς,mul_div_cancel_left→aD,mul_div_cancel→yC,mul_div_le→FH,mul_dvd_mul_right→t4,mul_le_mul_left→da,mul_le_mul_right→ao,mul_mod_mul_left→br,mul_mod_right→ gV,mul_pos→bY,not_lt→yB,one_le_iff_ne_zero→i4,ordProj_dvd→bq,pos_of_dvd_of_pos→Ō,pos_of_ne_zero→Ρ,pow_le_pow_left→c',pow_le_pow_right→Ο,pow_pred_clog_lt_self→bp,primeFactorsList_unique→ oX,prime_dvd_prime_iff_eq→ gw,prime_of_mem_primeFactors→č,prime_of_mem_primesBelow→Ż,squarefree_mul→lM,strongRecOn→dt,sub_add_cancel→ő,sub_le→pM,sub_one_lt_floor→vd,succ_pos→mi,support_factorization→ gU,totient_le→FG,totient_mul→jk,totient_pos→ϫ,totient→þ,zero_le→nQ
open Nat.Coprime renaming prod_right→N1
open Nat.Prime renaming factorization_pos_of_dvd→cW
open NeZero renaming one_le→BA,pos→aV
open NormOneClass renaming norm_one→dT
open Prod renaming fst→Px,snd→Pw
open RCLike renaming norm_conj→vs
open Real renaming add_one_le_exp→æ,continuousAt_rpow_const→cb,continuous_exp→vc,cos_two_mul→mJ,cos→ϥ,dist_eq→cJ,div_rpow→kX,exp_add→ϻ,exp_le_exp→Ő,exp_log→Ϻ,exp_nat_mul→ϲ,exp_neg→d4,exp_one_lt_d9→Š,exp_pos→ö,exp_sum→ rq,exp_zero→kW,exp→Ä,fourier_real_eq_integral_exp_smul→jR,hasDerivAt_log→vb,hasDerivAt_rpow_const→ gf,log_div→cI,log_exp→ķ,log_inv→Gf,log_le_log→é,log_le_sub_one_of_pos→Ń,log_lt_log→nP,log_mul→bX,log_nonneg→Č,log_pos→fP,log_pow→bW,log_rpow→aR,log_two_gt_d9→ ge,log_two_lt_d9→k9,lt_log_iff_exp_lt→Ϥ,mul_rpow→ϡ,mul_self_sqrt→bV,norm_eq_abs→Ω,norm_natCast→yA,norm_of_nonneg→ã,one_le_rpow→eD,one_rpow→FF,pi_gt_d2→FE,pi_gt_three→cH,pi_pos→ŝ,pi→Ï,rpow_add→Ŋ,rpow_def_of_pos→ů,rpow_le_one_of_one_le_of_nonpos→ki,rpow_le_one→mI,rpow_le_rpow_of_exponent_le→Ø,rpow_le_rpow_of_nonpos→ÿ,rpow_le_rpow→Ğ,rpow_mul→ė,rpow_natCast→Đ,rpow_neg_one→Ļ,rpow_neg→ü,rpow_nonneg→Ó,rpow_one→Ξ,rpow_pos_of_pos→ł,rpow_sub→p7,rpow_two→p6,rpow_zero→jQ,sin_le_sin_of_le_of_le_pi_div_two→jP,sin_pos_of_pos_of_lt_pi→ca,sin_sq_add_cos_sq→d3,sin_two_mul→yY,sin→Ġ,sq_sqrt→dZ,sqrt_eq_rpow→cl,sqrt_le_left→dY,sqrt_le_sqrt→ck,sqrt_mul→eW,sqrt_nonneg→Ψ,sqrt_one→p5,sqrt_pos→dk,sqrt_sq→fO,sqrt→Ê,sum_le_exp_of_nonneg→ gB,summable_nat_rpow_inv→ì,tsum_le_of_sum_le→ rp,zero_rpow→ gd
open RingHomCompTriple renaming comp_apply→Bz
open Set renaming Icc_subset_Icc→ gv,Icc→ò,Ico→aC,InjOn→dI,Ioc_subset_Icc_self→ ro,Ioc→yX,Ioo_subset_Icc_self→Ι,Ioo→i3,disjoint_left→yW,indicator→Ge,inter_subset_left→t3,left_mem_uIcc→yV,mem_iUnion→ gu,mem_setOf_eq→nJ,right_mem_uIcc→yz,uIcc_of_le→Ē,uIcc_subset_Icc→fN,uIcc→å,uIoc_of_le→bL,uIoc→RS
open Star renaming star→ľ
open Subtype renaming val→Cz
open Summable renaming of_nonneg_of_le→SB,of_norm_bounded_eventually→Sz,of_norm_bounded→ī,of_norm→SA,sum_le_tsum→iF,tsum_add→Sy,tsum_finsetSum→c_,tsum_le_tsum→ο,tsum_sub→Sx
open Units renaming val_mk0→Cy,val_mul→eC,val_one→ gT,val→yy
open ZMod renaming castHom→ rn,intCast_zmod_eq_zero_iff_dvd→lL,inv_mul_of_unit→t0,isUnit_iff_coprime→œ,natCast_eq_natCast_iff'→aB,natCast_eq_zero_iff→dj,natCast_mod→cG,natCast_self→aA,natCast_zmod_val→ey,unitsMap→p4,val_natCast→il,val→Cx
open ZeroHom renaming coe_mk→cj
open _root_ renaming AnalyticOnNhd→PG,ContDiffAt→Ζ,ContinuousAt→cp,ContinuousOn→Ą,ContinuousWithinAt→ia,Continuous→Ł,DecidableEq→SE,DifferentiableAt→bd,DifferentiableOn→bc,DirichletCharacter→Ò,Disjoint→eZ,Finset→ĥ,Fin→fo,HasDerivAt→è,IntervalIntegrable→Ĵ,IsCoprime→Kb,IsUnit→kf,JoinedIn→N2,MeasurableSet→i8,NeZero→Ž,Set→q9,Squarefree→Ε,Summable→ê,WithTop→RR,ZMod→Ñ,abs_div→bB,abs_le→b4,abs_lt→yx,abs_mul→a7,abs_neg→Gd,abs_nonneg→ź,abs_of_neg→ϛ,abs_of_nonneg→ă,abs_of_nonpos→mH,abs_of_pos→Į,abs_one→RQ,abs_pow→ rm,abs_sub_comm→ gS,abs_sub→yw,abs_zero→ oo,addLeftEmbedding_apply→a6,addLeftEmbedding→jD,add_comm→sO,add_div→RP,add_le_add→bK,add_neg_cancel→N0,add_right_cancel→jC,add_sub_cancel_left→Ū,add_zero→ϓ,congrArg→ŭ,congr_arg→vr,contDiffAt_const→jB,contDiffAt_id→Pv,continuousAt_cpow_const→vq,continuousOn_const→ζ,continuousOn_iff_continuous_restrict→mh,continuous_const→Ĕ,continuous_finset_sum→ah,continuous_id→va,continuous_subtype_val→ke,csInf_le→lK,deriv→Μ,differentiableAt_const→yv,differentiableAt_id→Cw,div_eq_div_iff→sN,div_eq_mul_inv→ϒ,div_le_div_iff₀→ĳ,div_le_div_of_nonneg_left→ď,div_le_div_of_nonneg_right→ý,div_le_div₀→az,div_le_iff₀→ĩ,div_le_one→ό,div_le_self→p3,div_mul_cancel₀→ ol,div_nonneg→fF,div_one→Gc,div_pos→RO,div_pow→ ok,div_self→NZ,dvd_add→RN,dvd_mul_of_dvd_right→Ÿ,dvd_mul_right→bJ,dvd_trans→fE,eq_div_iff→nI,eq_or_lt_of_le→NY,exists_deriv_eq_slope→fm,exists_hasDerivAt_eq_slope→sM,exists_lt_of_csInf_lt→yU,geom_sum_eq→By,hasDerivAt_const→dr,hasDerivAt_id→ay,hasDerivAt_inv→NX,if_neg→ø,if_pos→ĉ,integrable_inv_one_add_sq→tZ,intervalIntegrable_const→ţ,inv_anti₀→iE,inv_inv→yu,inv_mul_cancel_right→Bx,inv_mul_cancel₀→Gb,isOpen_lt→J3,iteratedDeriv_succ→h9,iteratedDeriv→í,le_abs_self→Bw,le_add_of_le_right→FD,le_div_iff₀→Ţ,le_max_left→Ě,le_max_right→ę,le_mul_of_one_le_left→kV,le_of_eq→ oj,le_of_mul_le_mul_left→yT,le_of_not_ge→RM,le_of_tendsto_of_tendsto→aw,le_of_tendsto→mG,le_or_gt→NW,le_rfl→ň,le_trans→Ĉ,lt_mul_of_one_lt_left→fl,lt_of_le_of_lt→bo,lt_of_le_of_ne→bn,lt_of_lt_of_le→ä,lt_of_not_ge→RL,lt_or_gt_of_ne→bm,map_mul→ť,map_one→l7,map_sum→ gR,map_zero→lJ,max_eq_left→Sw,max_eq_right→kd,measurableSet_Ico→Ga,measurableSet_Iic→F_,measurableSet_Ioi→ oi,measurableSet_uIoc→FC,measurable_const→J2,min_eq_left→lI,min_eq_right→RK,min_le_left→p0,min_le_right→kc,mul_assoc→ř,mul_comm→Ľ,mul_div_assoc→u_,mul_dvd_mul_left→JZ,mul_eq_zero→Bv,mul_inv_cancel₀→ oh,mul_inv_cancel→lH,mul_le_mul_of_nonneg_left→Ç,mul_le_mul_of_nonneg_right→Ë,mul_le_mul→Ź,mul_le_of_le_one_left→ļ,mul_left_cancel₀→h8,mul_left_comm→Pu,mul_lt_mul_of_pos_left→kb,mul_ne_zero→c9,mul_neg→RJ,mul_nonneg→aQ,mul_one_div_cancel→FB,mul_one_div→Sv,mul_one→ž,mul_pos→ rl,mul_pow→eV,mul_sub→RI,ne_eq→Su,neg_div_neg_eq→NV,neg_div→RH,neg_ne_zero→St,norm_add_le→ŷ,norm_inv→eU,norm_mul→ç,norm_neg→ og,norm_nonneg→ô,norm_pow→Bu,norm_prod→l6,norm_star→pL,norm_sub_le→bA,norm_sub_rev→yt,norm_sum_le→Ħ,norm_tsum_le_tsum_norm→a5,norm_zero→jA,not_false_eq_true→iD,not_le→nH,not_lt→sL,not_true_eq_false→ of,nsmul_eq_mul→ŗ,one_div_le_one_div_of_le→ï,one_div_mul_cancel→FA,one_div_mul_eq_div→nG,one_div_mul_one_div→Cr,one_div_one_div→ gt,one_div→Ť,one_le_inv₀→Pt,one_le_pow₀→cB,one_mul→Ċ,one_pow→fM,pow_add→RG,pow_dvd_pow_of_dvd→Fz,pow_dvd_pow→f1,pow_le_pow_left₀→Þ,pow_le_pow_right₀→Β,pow_lt_pow_left₀→Fy,pow_mul→l5,pow_ne_zero→a9,pow_nonneg→ka,pow_one→ys,pow_pos→ű,pow_succ→ag,pow_two→F9,pow_zero→ oe,reduceDIte→bI,reduceIte→ĵ,riemannZeta→iC,smul_eq_mul→γ,sq_abs→lG,sq_nonneg→ĝ,sq_pos_of_pos→av,starRingEnd→ó,sub_div→F8,sub_eq_add_neg→eT,sub_eq_zero→pZ,sub_mul→RF,sub_ne_zero→lF,sub_neg→F7,sub_nonneg→bl,sub_pos→F6,sub_self→jz,sub_zero→lE,summable_of_ne_finset_zero→sK,tendsto_const_nhds→an,tendsto_natCast_atTop_atTop→cF,tendsto_nhds_unique→Cp,tendsto_rpow_atTop→Fx,tendsto_rpow_neg_atTop→j',true_and→h7,tsum_congr→j_,tsum_eq_sum→lD,tsum_eq_tsum_of_ne_zero_bij→ rk,tsum_mul_left→au,tsum_nonneg→Bt,zero_add→dS,zero_le_one→iB,zero_lt_one→Ss,zero_sub→Bs
open intervalIntegral renaming hasDerivAt_integral_of_dominated_loc_of_deriv_le→Cv,integral_add_adjacent_intervals→eh,integral_add→ϣ,integral_congr_ae→Cu,integral_const_mul→ş,integral_const→Ņ,integral_eq_sub_of_hasDerivAt→Ď,integral_mono_on→ax,integral_nonneg→Ct,integral_of_le→ń,integral_same→cY,integral_sub→i2,integral_symm→Cs,norm_integral_le_integral_norm→aJ,norm_integral_le_of_norm_le_const→aj,norm_integral_le_of_norm_le→e'
section
open Filter Finset MeasureTheory Complex
open scoped Topology Classical BigOperators
def Br:Prop:=let sX:(ℕ→ez (0:ℂ) 1)→ℕ→ℂ:=fun z n=>if n=0 then 0 else n.factorization.prod fun p a=>(z p).1^a;∀(μ:i7 (ℕ→ez (0:ℂ) 1))(B:ℝ),0≤B→(∀n:ℕ,∫z,‖∑k∈À 1 n,sX z k‖^2∂(μ:aG (ℕ→ez (0:ℂ) 1))≤B)→(∀ε:ℝ,0<ε→∃Q:ℝ,1≤Q∧∀X:ℕ,Q≤(X:ℝ)→(μ:aG (ℕ→ez (0:ℂ) 1)) {z:ℕ→ez (0:ℂ) 1|¬∃(q:ℕ)(χ:Ò ℂ q)(t:ℝ),1≤q∧(q:ℝ)≤Q∧|t|≤Q*(X:ℝ)∧∑p∈(À 1 X).filter Õ,(1-(sX z p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ)≤Q}≤Ă ε)→False
end
section
open Finset MeasureTheory Set
open scoped Classical
def NT:Prop:=∃C yo:ℝ,0<C∧∀X T:ℝ,yo≤X→1≤T→T≤X/2→let PU:=Ä (Real.log X^(9799/10000:ℝ));let QU:=Ä (Real.log X/Real.log (Real.log X));let HU:=Real.log X^(201/10000:ℝ);let IU:=À ⌊HU*Real.log PU⌋₊ ⌊HU*Real.log QU⌋₊;let om:=fun m=>((À ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p=>p.Prime∧p∣m)).card;∀(tY:q9 ℕ),(∀p m:ℕ,p.Prime→PU≤(p:ℝ)→(p:ℝ)≤QU→(p*m∈tY↔m∈tY))→∀f:ℕ→ℂ,f 1=1→(∀m n,f (m*n)=f m*f n)→(∀n,‖f n‖≤1)→∀U:q9 ℝ,i8 U→U⊆ò (-T) T→∫t in U,‖∑n∈À ⌈X⌉₊ ⌊2*X⌋₊,tY.indicator f n*(n:ℂ)^(-(1+Â*t))‖^2≤C*((HU*Real.log X*∑v∈IU,∫t in U,‖(∑p∈(À ⌈max PU (Ä ((v:ℝ)/HU))⌉₊ ⌊min QU (Ä (((v+1:ℕ):ℝ)/HU))⌋₊).filter Õ,f p*(p:ℂ)^(-(1+Â*t)))*(∑m∈À ⌈X*Ä (-(v:ℝ)/HU)⌉₊ ⌊2*X*Ä (-(v:ℝ)/HU)⌋₊,(tY.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Â*t)))‖^2)+(T/X+1)*(1/Real.log X^(1/50:ℝ)))
def Fv:Prop:=∃C Ft yo:ℝ,0<C∧∀X am aP T:ℝ,yo≤X→Ft≤am→Real.log aP^(480:ℕ)≤am→am≤aP→aP≤Ä (Ê (Real.log X))→1≤T→T≤X/2→let Pj:=fun j:ℕ=>if j=1 then am else Ä ((j:ℝ)^(4*j)*Real.log aP^(j-1)*Real.log am);let Qj:=fun j:ℕ=>if j=1 then aP else Ä ((j:ℝ)^(4*j+2)*Real.log aP^j);let lB:=(À 1 ⌊Ê (Real.log X)⌋₊).filter (fun j=>Qj j≤Ä (Ê (Real.log X)));let PU:=Ä (Real.log X^(9799/10000:ℝ));let QU:=Ä (Real.log X/Real.log (Real.log X));let HU:=Real.log X^(201/10000:ℝ);∀f b:ℕ→ℂ,(∀n,‖f n‖≤1)→(∀n,‖b n‖≤1)→∀hW:q9 ℝ,i8 hW→hW⊆ò (-T) T→let sm:=fun(j:ℕ)(t:ℝ)=>let Hj:=(j:ℝ)^2*am^(1/12:ℝ)/Real.log aP^(1/3:ℝ);∀v∈À ⌊Hj*Real.log (Pj j)⌋₊ ⌊Hj*Real.log (Qj j)⌋₊,‖∑p∈(À ⌈max (Pj j) (Ä ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ä (((v+1:ℕ):ℝ)/Hj))⌋₊).filter Õ,f p*(p:ℂ)^(-(1+Â*t))‖≤Ä (-(1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ))))*(v:ℝ)/Hj);∀v∈À ⌊HU*Real.log PU⌋₊ ⌊HU*Real.log QU⌋₊,let Qp:=fun t:ℝ=>∑p∈(À ⌈max PU (Ä ((v:ℝ)/HU))⌉₊ ⌊min QU (Ä (((v+1:ℕ):ℝ)/HU))⌋₊).filter Õ,f p*(p:ℂ)^(-(1+Â*t));∫t in{t∈hW|(∀j∈lB,¬sm j t)∧‖Qp t‖<1/Real.log X^(100:ℕ)},‖Qp t*∑m∈À ⌈X*Ä (-(v:ℝ)/HU)⌉₊ ⌊2*X*Ä (-(v:ℝ)/HU)⌋₊,b m*(m:ℂ)^(-(1+Â*t))‖^2≤C/Real.log X^(199:ℕ)
def yr:Prop:=∃C Ft yo:ℝ,0<C∧∀X am aP T:ℝ,yo≤X→Ft≤am→Real.log aP^(480:ℕ)≤am→am≤aP→aP≤Ä (Ê (Real.log X))→1≤T→T≤X/2→let Pj:=fun j:ℕ=>if j=1 then am else Ä ((j:ℝ)^(4*j)*Real.log aP^(j-1)*Real.log am);let Qj:=fun j:ℕ=>if j=1 then aP else Ä ((j:ℝ)^(4*j+2)*Real.log aP^j);let lB:=(À 1 ⌊Ê (Real.log X)⌋₊).filter (fun j=>Qj j≤Ä (Ê (Real.log X)));∀f:ℕ→ℂ,(∀n,‖f n‖≤1)→let sm:=fun(j:ℕ)(t:ℝ)=>let Hj:=(j:ℝ)^2*am^(1/12:ℝ)/Real.log aP^(1/3:ℝ);∀v∈À ⌊Hj*Real.log (Pj j)⌋₊ ⌊Hj*Real.log (Qj j)⌋₊,‖∑p∈(À ⌈max (Pj j) (Ä ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ä (((v+1:ℕ):ℝ)/Hj))⌋₊).filter Õ,f p*(p:ℂ)^(-(1+Â*t))‖≤Ä (-(1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ))))*(v:ℝ)/Hj);∀Ĥ:ĥ ℝ,(∀t∈Ĥ,t∈ò (-T) T∧∀j∈lB,¬sm j t)→(∀ć∈Ĥ,∀ě∈Ĥ,ć≠ě→1≤|ć-ě|)→(Ĥ.card:ℝ)≤C*X^(48/100:ℝ)
def yq:Prop:=∃C:ℝ,0<C∧∀Z T:ℝ,1≤Z→1≤T→∀b:ℕ→ℂ,(∀m,‖b m‖≤1)→∀Ĥ:ĥ ℝ,(∀t∈Ĥ,t∈ò (-T) T)→(∀ć∈Ĥ,∀ě∈Ĥ,ć≠ě→1≤|ć-ě|)→∑t∈Ĥ,‖∑m∈À ⌈Z⌉₊ ⌊2*Z⌋₊,b m*(m:ℂ)^(-(1+Â*t))‖^2≤C*(1+(Ĥ.card:ℝ)*Ê T*Real.log (2*T)/Z)
lemma eb(J:ĥ ℕ)(a:ℕ→ℂ)(dB:∀m∈J,0< m):Ł (fun t:ℝ=>∑m∈J,a m*(m:ℂ)^(-(1+Â*t))):=by
 apply ah;intro m hm;apply l9 Ĕ;have xM:(fun t:ℝ=>(m:ℂ)^(-(1+Â*t)))=fun t=>(m:ℂ)⁻¹*Æ (↑(-(t*Real.log m))*Â):=by
  funext t;have mc:(0:ℝ)< m:=by exact_mod_cast dB m hm
  have uG:(m:ℂ)≠0:=by exact_mod_cast(dB m hm).ne'
  rw[Ė uG,←ĕ,←ύ mc.le];have xW:(Real.log m:ℂ)*-(1+Â*t)=-(Real.log m:ℂ)+↑(-(t*Real.log m))*Â:=by push_cast;ring
  rw[xW,Ř,vy,←dc,Ϻ mc,ĕ]
 rw[xM];fun_prop
lemma gO{T:ℝ}(hT:1≤T){E:q9 ℝ}(ji:i8 E)(hE:E⊆ò (-T) T){g:ℝ→ℝ}(kI:Ł g)(xt:∀t,0≤g t):∃dw dv:ĥ ℝ,(∀t∈dw,t∈E)∧(∀ć∈dw,∀ě∈dw,ć≠ě→1≤|ć-ě|)∧(∀t∈dv,t∈E)∧(∀ć∈dv,∀ě∈dv,ć≠ě→1≤|ć-ě|)∧∫t in E,g t≤(∑t∈dw,g t)+(∑t∈dv,g t)+1:=by
 set K:ℕ:=⌈T⌉₊;set yS:ĥ ℤ:=À (-(K:ℤ)) (K:ℤ);have F5:1≤yS.card:=by refine yF.2 ⟨0,Ã.2 ⟨by omega,by omega⟩⟩
 have ED:E⊆⋃k∈yS,(E∩aC (k:ℝ) ((k:ℝ)+1)):=by
  intro t ht;have C4:=hE ht;simp only[gu];refine⟨⌊t⌋,?_,ht,ml t,kg t⟩;rw[Ã];have hK:T≤(K:ℝ):=Υ T;have h1:(((-(K:ℤ)):ℤ):ℝ)≤t:=by simp only[Int.cast_neg,eY];linarith[C4.1]
  have h2:t≤(K:ℝ):=by linarith[C4.2]
  exact⟨Int.le_floor.2 h1,by have:(⌊t⌋:ℝ)≤(K:ℝ):=(ml t).trans h2;exact_mod_cast this⟩
 set ε:ℝ:=1/(yS.card:ℝ);have Kg:0<ε:=by positivity
 have M9:BddAbove (g '' ò (-T) T):=PF.bddAbove_image kI.continuousOn;have BZ:∀k∈yS,(E∩aC (k:ℝ) ((k:ℝ)+1)).Nonempty→∃t∈E∩aC (k:ℝ) ((k:ℝ)+1),∀x∈E∩aC (k:ℝ) ((k:ℝ)+1),g x≤g t+ε:=by
  intro k _ bQ;set S:=g ''(E∩aC (k:ℝ) ((k:ℝ)+1));have Ni:S.Nonempty:=bQ.image g;have Jf:BddAbove S:=M9.mono (Set.image_mono fun x hx=>hE hx.1);have bD:sSup S-ε<sSup S:=by linarith
  obtain⟨y,vK,vJ⟩:=exists_lt_of_lt_csSup Ni bD;rcases vK with⟨t,ht,rfl⟩;refine⟨t,ht,fun x hx=>?_⟩;have PN:g x≤ sSup S:=le_csSup Jf ⟨x,hx,rfl⟩;linarith
 let b3:ĥ ℤ:=yS.filter (fun k:ℤ=>(E∩aC (k:ℝ) ((k:ℝ)+1)).Nonempty);let gj:ℤ→ℝ:=fun k=>if h:k∈yS∧(E∩aC (k:ℝ) ((k:ℝ)+1)).Nonempty then Classical.choose (BZ k h.1 h.2)else 0;have d7:∀k∈b3,gj k∈E∩aC (k:ℝ) ((k:ℝ)+1)∧∀x∈E∩aC (k:ℝ) ((k:ℝ)+1),g x≤g (gj k)+ε:=by intro k hk;have h1:k∈yS∧(E∩aC (k:ℝ) ((k:ℝ)+1)).Nonempty:=Á.1 hk;simp only[gj,dif_pos h1];exact RX (BZ k h1.1 h1.2)
 let Bn:=b3.filter (fun k=>Even k);let Bl:=b3.filter (fun k=>¬Even k);let dw:=Bn.image gj;let dv:=Bl.image gj;have zh:∀(A:ĥ ℤ),A⊆b3→(∀cC∈A,∀cM∈A,cC≠cM→2≤|cC-cM|)→(∀t∈A.image gj,t∈E)∧(∀ć∈A.image gj,∀ě∈A.image gj,ć≠ě→1≤|ć-ě|)∧(∑k∈A,g (gj k)=∑t∈A.image gj,g t):=by
  intro A hA n8;have gn:∀cC∈A,∀cM∈A,gj cC=gj cM→cC=cM:=by
   intro cC ie cM iW ϭ;by_contra bQ;have h1:=(d7 cC (hA ie)).1.2;have h2:=(d7 cM (hA iW)).1.2;have MC:(2:ℝ)≤|(cC:ℝ)-(cM:ℝ)|:=by exact_mod_cast n8 cC ie cM iW bQ
   rw[ϭ]at h1;rcases bm bQ with bD|e7
   ·have:(cC:ℝ)+1≤(cM:ℝ):=by exact_mod_cast gy.2 bD
    linarith[h1.2,h2.1]
   ·have:(cM:ℝ)+1≤(cC:ℝ):=by exact_mod_cast gy.2 e7
    linarith[h2.2,h1.1]
  refine⟨?_,?_,(Ĭ gn).symm⟩;·intro t ht;rcases ù.1 ht with⟨k,hk,rfl⟩;exact(d7 k (hA hk)).1.1
  ·intro ć fv ě dW bQ;rcases ù.1 fv with⟨cC,ie,rfl⟩;rcases ù.1 dW with⟨cM,iW,rfl⟩;have Ae:cC≠cM:=fun h=>bQ (by rw[h]);have h1:=(d7 cC (hA ie)).1.2;have h2:=(d7 cM (hA iW)).1.2;have MC:2≤|cC-cM|:=n8 cC ie cM iW Ae;rcases bm Ae with bD|e7
   ·have al:(cC:ℝ)+2≤(cM:ℝ):=by
     have:cC+2≤cM:=by rw[ϛ (F7.2 bD)]at MC;omega
     exact_mod_cast this
    rw[gS,ă (by linarith[h1.2,h2.1])];linarith[h1.2,h2.1]
   ·have al:(cM:ℝ)+2≤(cC:ℝ):=by
     have:cM+2≤cC:=by rw[Į (F6.2 e7)]at MC;omega
     exact_mod_cast this
    rw[ă (by linarith[h2.2,h1.1])];linarith[h2.2,h1.1]
 have CU:=zh Bn (Κ _ _) fun cC ie cM iW bQ=>by
  rcases(Á.1 ie).2 with⟨a,rfl⟩;rcases(Á.1 iW).2 with⟨b,rfl⟩;have:a≠b:=fun h=>bQ (by rw[h]);have:(a+a)-(b+b)=2*(a-b):=by ring
  rw[this,a7,ă (by norm_num:(0:ℤ)≤2)];have:1≤|a-b|:=by
   rcases bm ‹a≠b›with h|h;·rw[ϛ (by omega)];omega
   ·rw[Į (by omega)];omega
  omega
 have CT:=zh Bl (Κ _ _) fun cC ie cM iW bQ=>by
  have h1:=vh.1 (Á.1 ie).2;have h2:=vh.1 (Á.1 iW).2;rcases h1 with⟨a,rfl⟩;rcases h2 with⟨b,rfl⟩;have:a≠b:=fun h=>bQ (by rw[h]);have:(2*a+1)-(2*b+1)=2*(a-b):=by ring
  rw[this,a7,ă (by norm_num:(0:ℤ)≤2)];have:1≤|a-b|:=by
   rcases bm ‹a≠b›with h|h;·rw[ϛ (by omega)];omega
   ·rw[Į (by omega)];omega
  omega
 refine⟨dw,dv,CU.1,CU.2.1,CT.1,CT.2.1,?_⟩;have xq:yE g E î:=kI.continuousOn.integrableOn_Icc.mono_set hE;have we:∫t in E,g t≤∑k∈b3,∫t in(E∩aC (k:ℝ) ((k:ℝ)+1)),g t:=by
  have gl:E=⋃k∈b3,(E∩aC (k:ℝ) ((k:ℝ)+1)):=by
   ext t;constructor;·intro ht;have:=ED ht;simp only[gu]at this⊢;rcases this with⟨k,hk,uF⟩;exact⟨k,Á.2 ⟨hk,⟨t,uF⟩⟩,uF⟩
   ·intro ht;simp only[gu]at ht;rcases ht with⟨_,_,uF⟩;exact uF.1
  have cR:(b3:q9 ℤ).PairwiseDisjoint (fun k=>E∩aC (k:ℝ) ((k:ℝ)+1)):=by
   intro cC _ cM _ bQ;rw[vv,yW];intro t h1 h2;rcases bm bQ with bD|e7
   ·have:(cC:ℝ)+1≤(cM:ℝ):=by exact_mod_cast gy.2 bD
    linarith[h1.2.2,h2.2.1]
   ·have:(cM:ℝ)+1≤(cC:ℝ):=by exact_mod_cast gy.2 e7
    linarith[h2.2.2,h1.2.1]
  conv_lhs=>rw[gl]
  rw[gY b3 (fun k _=>ji.inter Ga) cR (fun k _=>xq.mono_set t3)]
 have Du:∀k∈b3,∫t in(E∩aC (k:ℝ) ((k:ℝ)+1)),g t≤g (gj k)+ε:=by
  intro k hk;have qz:î (E∩aC (k:ℝ) ((k:ℝ)+1))≤1:=by
   calc î (E∩aC (k:ℝ) ((k:ℝ)+1))≤î (aC (k:ℝ) ((k:ℝ)+1)):=measure_mono Set.inter_subset_right
   _=Ă (((k:ℝ)+1)-(k:ℝ)):=Real.volume_Ico
   _=1:=by simp
  have sh:î (E∩aC (k:ℝ) ((k:ℝ)+1))≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top qz;calc∫t in(E∩aC (k:ℝ) ((k:ℝ)+1)),g t≤∫_t in(E∩aC (k:ℝ) ((k:ℝ)+1)),(g (gj k)+ε):=cE (xq.mono_set t3) (integrableOn_const sh) (ji.inter Ga) (d7 k hk).2
  _=(î (E∩aC (k:ℝ) ((k:ℝ)+1))).toReal*(g (gj k)+ε):=by rw[J7,γ];rfl
  _≤1*(g (gj k)+ε):=by apply Ë _ (by linarith[xt (gj k)]);exact ENNReal.toReal_le_of_le_ofReal iB (by simpa using qz)
  _=g (gj k)+ε:=Ċ _
 have fw:∑k∈b3,g (gj k)=(∑t∈dw,g t)+(∑t∈dv,g t):=by have cR:eZ Bn Bl:=dP.2 fun _ _ h1 h2=>h2 h1;have gl:Bn∪Bl=b3:=k6 _ _;rw[←gl,Ŧ cR,CU.2.2,CT.2.2]
 have Kf:∑_k∈b3,ε≤1:=by
  rw[Ę,ŗ];have al:(b3.card:ℝ)≤(yS.card:ℝ):=by exact_mod_cast Ĝ (Κ _ _)
  calc(b3.card:ℝ)*ε≤(yS.card:ℝ)*(1/(yS.card:ℝ)):=by gcongr
  _=1:=by field_simp
 calc∫t in E,g t≤∑k∈b3,∫t in(E∩aC (k:ℝ) ((k:ℝ)+1)),g t:=we
 _≤∑k∈b3,(g (gj k)+ε):=Í Du
 _=(∑k∈b3,g (gj k))+∑_k∈b3,ε:=ā
 _≤(∑t∈dw,g t)+(∑t∈dv,g t)+1:=by rw[fw];linarith
set_option maxHeartbeats 800000 in lemma main_R13:yr→yq→Fv:=by
 rintro⟨lC,Bp,tX,Pe,JG⟩⟨kU,Pd,Rj⟩;refine⟨2*kU*(1+lC)+2,Bp,max tX (Ä (Ä 1000)),by positivity,?_⟩;intro X am aP T hX q3 ts Jj A3 rj KI Pj Qj lB PU QU HU f b hf hb hW sD uZ sm v hv Qp;have Ng:tX≤X:=Ĉ (Ě _ _) hX;have Ja:Ä (Ä 1000)≤X:=Ĉ (ę _ _) hX;have ϵ:Ä 1000≤Real.log X:=by rw[←ķ (Ä 1000)];exact é (ö _) Ja
 have fe:(1000:ℝ)≤Real.log (Real.log X):=by rw[←ķ 1000];exact é (ö _) ϵ
 have Ī:0<Real.log X:=ä (ö _) ϵ;have bk:0<X:=ä (ö _) Ja;set E:q9 ℝ:={t∈hW|(∀j∈lB,¬sm j t)∧‖Qp t‖<1/Real.log X^(100:ℕ)};set Z:ℝ:=X*Ä (-(v:ℝ)/HU);set Rp:ℝ→ℂ:=fun t=>∑m∈À ⌈Z⌉₊ ⌊2*Z⌋₊,b m*(m:ℂ)^(-(1+Â*t));have qV:X^(99/100:ℝ)≤Z:=by
  have Oc:(v:ℝ)/HU≤Real.log X/Real.log (Real.log X):=by
   have A':0<HU:=ł Ī _;rw[ĩ A'];have PS:(v:ℝ)≤(⌊HU*Real.log QU⌋₊:ℝ):=by exact_mod_cast(Ã.1 hv).2
   have xh:Real.log QU=Real.log X/Real.log (Real.log X):=ķ _;have qN:=ŋ (by rw[xh];positivity:0≤HU*Real.log QU);have Ok:(v:ℝ)≤HU*Real.log QU:=PS.trans qN;rw[xh]at Ok;linarith
  have tC:Real.log X/Real.log (Real.log X)≤(1/100:ℝ)*Real.log X:=by rw[ĩ (by linarith)];nlinarith
  calc X^(99/100:ℝ)=X*Ä (-(1/100:ℝ)*Real.log X):=by rw[ů bk,show X=Ä (Real.log X)from(Ϻ bk).symm,←ϻ];congr 1;rw[ķ];ring
  _≤X*Ä (-(v:ℝ)/HU):=by gcongr;rw[RH];linarith
 have EP:1≤Z:=by
  have Jc:1≤X:=by linarith[æ (Ä 1000)]
  exact(eD Jc (by norm_num)).trans qV
 have tO:Ł Qp:=eb _ _ fun p hp=>(Á.1 hp).2.pos;have pB:Ł Rp:=eb _ _ fun m hm=>ä (sQ.2 (by linarith)) (Ã.1 hm).1;have wk:∀j:ℕ,i8 {t:ℝ|sm j t}:=by
  intro j;let Hj:=(j:ℝ)^2*am^(1/12:ℝ)/Real.log aP^(1/3:ℝ);have ϭ:{t:ℝ|sm j t}=⋂w∈À ⌊Hj*Real.log (Pj j)⌋₊ ⌊Hj*Real.log (Qj j)⌋₊,{t:ℝ|‖∑p∈(À ⌈max (Pj j) (Ä ((w:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ä (((w+1:ℕ):ℝ)/Hj))⌋₊).filter Õ,f p*(p:ℂ)^(-(1+Â*t))‖≤Ä (-(1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ))))*(w:ℝ)/Hj)}:=by ext t;simp[sm,Hj]
  rw[ϭ];exact mN _ fun w _=>measurableSet_le (eb _ _ fun p hp=>(Á.1 hp).2.pos).norm.measurable J2
 have ji:i8 E:=by
  have ϭ:E=hW∩(⋂j∈lB,({t|sm j t})ᶜ)∩{t|‖Qp t‖<1/Real.log X^(100:ℕ)}:=by ext t;simp only[E,nJ,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff];tauto
  rw[ϭ];exact(sD.inter (mN _ fun j _=>(wk j).compl)).inter (measurableSet_lt tO.norm.measurable J2)
 have hE:E⊆ò (-T) T:=fun t ht=>uZ ht.1;have wC:∫t in E,‖Qp t*Rp t‖^2≤(1/Real.log X^(200:ℕ))*∫t in E,‖Rp t‖^2:=by
  rw[←ŕ];refine cE (((tO.mul pB).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE) (((pB.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE).const_mul _) ji fun t ht=>?_;rw[ç,eV];have zI:‖Qp t‖^2≤1/Real.log X^(200:ℕ):=by have h1:=Þ (ô _) ht.2.2.le 2;rw[ok,fM,←l5]at h1;exact h1
  exact Ë zI (ĝ _)
 obtain⟨dw,dv,t_,rz,t9,ry,IF⟩:=gO rj ji hE (pB.norm.pow 2) (fun _=>ĝ _);have qa:∀Ĥ:ĥ ℝ,(∀t∈Ĥ,t∈E)→(∀ć∈Ĥ,∀ě∈Ĥ,ć≠ě→1≤|ć-ě|)→∑t∈Ĥ,‖Rp t‖^2≤kU*(1+lC):=by
  intro Ĥ rA sY;have ii:=JG X am aP T Ng q3 ts Jj A3 rj KI f hf Ĥ (fun t ht=>⟨hE (rA t ht),(rA t ht).2.1⟩) sY;have Qo:=Rj Z T EP rj b hb Ĥ (fun t ht=>hE (rA t ht)) sY;have un:X^(48/100:ℝ)*Ê T*Real.log (2*T)/Z≤1:=by
   rw[ό (by linarith)];have GY:Ê T≤X^(50/100:ℝ):=by
    rw[cl];have qJ:(1/2:ℝ)=(50/100:ℝ):=by norm_num
    rw[qJ];exact Ğ (by linarith) (by linarith) (by norm_num)
   have HO:Real.log (2*T)≤X^(1/100:ℝ):=by
    have h1:Real.log (2*T)≤Real.log X:=é (by linarith) (by linarith);have h2:Real.log (X^(1/100:ℝ))≤X^(1/100:ℝ):=by have:=æ (Real.log (X^(1/100:ℝ)));rw[Ϻ (ł bk _)]at this;linarith
    rw[aR bk]at h2;set w:=X^(1/200:ℝ);have CV:0<w:=ł bk _;have N':w*w=X^(1/100:ℝ):=by simp only[w,←Ŋ bk];norm_num
    have OB:Real.log w≤w:=by have:=æ (Real.log w);rw[Ϻ CV]at this;linarith
    have HL:Real.log w=(1/200:ℝ)*Real.log X:=by simp only[w,aR bk]
    have Gx:(200:ℝ)≤w:=by
     have h1:(200:ℝ)≤(1/200:ℝ)*Real.log X:=by
      have:(40000:ℝ)≤Ä 1000:=by
       have Cn:(2:ℝ)≤Ä 1:=by linarith[æ (1:ℝ)]
       calc(40000:ℝ)≤(2:ℝ)^20:=by norm_num
       _≤(2:ℝ)^1000:=Β (by norm_num) (by norm_num)
       _≤(Ä 1)^1000:=Þ (by norm_num) Cn 1000
       _=Ä 1000:=by rw[←ϲ];norm_num
      linarith
     have h2:(1/200:ℝ)*Real.log X≤Ä ((1/200:ℝ)*Real.log X):=by linarith[æ ((1/200:ℝ)*Real.log X)]
     have h3:Ä ((1/200:ℝ)*Real.log X)=w:=by simp only[w,ů bk];congr 1;ring
     linarith
    have:Real.log X≤w*w:=by nlinarith
    linarith
   have HN:0≤Real.log (2*T):=Č (by linarith);calc X^(48/100:ℝ)*Ê T*Real.log (2*T)≤X^(48/100:ℝ)*X^(50/100:ℝ)*X^(1/100:ℝ):=by gcongr
   _=X^(99/100:ℝ):=by rw[←Ŋ bk,←Ŋ bk];norm_num
   _≤Z:=qV
  calc∑t∈Ĥ,‖Rp t‖^2≤kU*(1+(Ĥ.card:ℝ)*Ê T*Real.log (2*T)/Z):=Qo
  _≤kU*(1+(lC*X^(48/100:ℝ))*Ê T*Real.log (2*T)/Z):=by gcongr;exact Č (by linarith)
  _=kU*(1+lC*(X^(48/100:ℝ)*Ê T*Real.log (2*T)/Z)):=by ring
  _≤kU*(1+lC*1):=by gcongr
  _=kU*(1+lC):=by ring
 have lo:1≤Real.log X:=by linarith[æ (1000:ℝ)]
 have jd:1/Real.log X^(200:ℕ)≤1/Real.log X^(199:ℕ):=ï (ű Ī 199) (Β lo (by norm_num));have EX:∀t:ℝ,∑m∈À ⌈Z⌉₊ ⌊2*X*Ä (-(v:ℝ)/HU)⌋₊,b m*(m:ℂ)^(-(1+Â*t))=Rp t:=by
  intro t;have Ry:2*X*Ä (-(v:ℝ)/HU)=2*Z:=by simp only[Z];ring
  simp only[Rp,Ry]
 have sv:∫t in E,‖Qp t*∑m∈À ⌈Z⌉₊ ⌊2*X*Ä (-(v:ℝ)/HU)⌋₊,b m*(m:ℂ)^(-(1+Â*t))‖^2=∫t in E,‖Qp t*Rp t‖^2:=cn ji fun t _=>by rw[EX t]
 rw[sv];calc∫t in E,‖Qp t*Rp t‖^2≤(1/Real.log X^(200:ℕ))*∫t in E,‖Rp t‖^2:=wC
 _≤(1/Real.log X^(200:ℕ))*((∑t∈dw,‖Rp t‖^2)+(∑t∈dv,‖Rp t‖^2)+1):=Ç IF (by positivity)
 _≤(1/Real.log X^(200:ℕ))*(kU*(1+lC)+kU*(1+lC)+1):=by
  gcongr;·exact qa dw t_ rz
  ·exact qa dv t9 ry
 _≤(1/Real.log X^(199:ℕ))*(2*kU*(1+lC)+2):=by
  have h1:kU*(1+lC)+kU*(1+lC)+1≤2*kU*(1+lC)+2:=by linarith
  exact Ź jd h1 (by positivity) (by positivity)
 _=(2*kU*(1+lC)+2)/Real.log X^(199:ℕ):=by ring
end
section
open Finset Set Complex
open scoped Classical
def Fw:Prop:=∃C:ℝ,0<C∧∀A B:ℝ,2≤A→2≤B-A→(((À ⌈A⌉₊ ⌊B⌋₊).filter Õ).card:ℝ)≤C*(B-A)/Real.log (B-A)
end
section
open Finset Real
open scoped BigOperators
def NS:Prop:=∃c C:ℝ,0<c∧0<C∧∀(τ:ℝ)(N M:ℕ),3≤|τ|→2≤N→N≤M→M≤2*N→(N:ℝ)≤|τ|^2→‖∑n∈Ô N M,(n:ℂ)^(-Â*(τ:ℂ))‖≤C*(N:ℝ)*Ä (-c*(Real.log (N:ℝ))^3/(Real.log |τ|)^2)
def Fu:Prop:=∃C:ℝ,0<C∧∀σ τ:ℝ,1/2≤σ→σ≤2→3≤|τ|→‖iC (σ+Â*τ)-∑n∈À 1 ⌊|τ|^2⌋₊,(n:ℂ)^(-((σ:ℂ)+Â*(τ:ℂ)))‖≤C
end
section
open MeasureTheory Set Complex
open scoped FourierTransform
lemma mQ(c:ℝ):(1:ℂ)+c*I≠0:=by intro h;have:=ŭ nM h;simp at this
lemma mP(c:ℝ):(1:ℂ)-c*I≠0:=by intro h;have:=ŭ nM h;simp at this
lemma l3:Ł (fun x:ℝ=>((Ä (-|x|):ℝ):ℂ)):=by fun_prop
lemma nE(x:ℝ)(hx:0<x):(fun x:ℝ=>((Ä (-|x|):ℝ):ℂ)) x=Æ ((-1:ℂ)*x):=by simp[Į hx,dc]
lemma nF(x:ℝ)(hx:x≤0):(fun x:ℝ=>((Ä (-|x|):ℝ):ℂ)) x=Æ ((1:ℂ)*x):=by simp[mH hx,dc]
lemma gc:bO (fun x:ℝ=>((Ä (-|x|):ℝ):ℂ)):=by
 have h1:yE (fun x:ℝ=>((Ä (-|x|):ℝ):ℂ)) (Ioi 0):=by have:=integrableOn_exp_mul_complex_Ioi (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(nE x hx).symm) oi
 have h2:yE (fun x:ℝ=>((Ä (-|x|):ℝ):ℂ)) (Iic 0):=by have:=integrableOn_exp_mul_complex_Iic (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(nF x hx).symm) F_
 have:=h2.union h1;rwa[Iic_union_Ioi,integrableOn_univ]at this
lemma i0(ξ:ℝ):𝓕 (fun x:ℝ=>((Ä (-|x|):ℝ):ℂ)) ξ=((2/(1+(2*Ï*ξ)^2):ℝ):ℂ):=by
 rw[jR];set g:ℝ→ℂ:=fun v=>Æ (↑(-2*Ï*v*ξ)*Â)•(fun x:ℝ=>((Ä (-|x|):ℝ):ℂ)) v with hg;have Eg:bO g:=by
  refine gc.norm.mono' ?_ (Ú fun v=>?_);·exact(PA (by fun_prop:Ł fun v:ℝ=>Æ (↑(-2*Ï*v*ξ)*Â)) l3).aestronglyMeasurable
  ·simp only[hg,γ,ç];rw[Ĩ,Ċ]
 rw[←integral_add_compl (oi (a:=(0:ℝ))) Eg,compl_Ioi];set c:ℝ:=2*Ï*ξ with hc;have e1:∫v in Ioi (0:ℝ),g v=∫v in Ioi (0:ℝ),Æ ((-1-c*I)*v):=by refine cn oi fun v hv=>?_;simp only[hg,γ,nE v hv,←Ř];congr 1;rw[hc];push_cast;ring
 have e2:∫v in Iic (0:ℝ),g v=∫v in Iic (0:ℝ),Æ ((1-c*I)*v):=by refine cn F_ fun v hv=>?_;simp only[hg,γ,nF v hv,←Ř];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,integral_exp_mul_complex_Ioi (by simp) 0,integral_exp_mul_complex_Iic (by simp) 0];have h1:=mQ c;have h2:=mP c;have h3:(-1:ℂ)-c*I≠0:=by intro h;apply h1;linear_combination-h
 have ps:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have OS:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast ps
 have QH:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[QH];simp only[Complex.ofReal_zero,ϕ,lV];field_simp;linear_combination(-2*(c:ℂ)^2)*BF
lemma fT:bO (𝓕 (fun x:ℝ=>((Ä (-|x|):ℝ):ℂ))):=by
 have h:bO fun ξ:ℝ=>((2*(1+(2*Ï*ξ)^2)⁻¹:ℝ):ℂ):=by have:=(tZ.comp_mul_left' (by positivity:(2*Ï)≠0));exact(this.const_mul 2).ofReal
 refine h.congr (Ú fun ξ=>?_);rw[i0];push_cast;ring
lemma jx(x:ℝ):∫t:ℝ,Æ (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹=Ï*Ä (-|x|):=by
 have nf:=congrFun (PE l3 gc fT) x;rw[Real.fourierInv_eq_fourier_neg,jR]at nf;simp only[i0,γ]at nf;set G:ℝ→ℂ:=fun t=>Æ (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹with hG;have ņ:(fun v:ℝ=>Æ (↑(-2*Ï*v*-x)*I)*((2/(1+(2*Ï*v)^2):ℝ):ℂ))=fun v=>2*G (2*Ï*v):=by funext v;simp only[hG];push_cast;ring_nf
 rw[ņ,ŕ,lP G (2*Ï)]at nf;have Hg:0<Ï:=ŝ;rw[Į (inv_pos.2 (by positivity:(0:ℝ)<2*Ï))]at nf;rw[be]at nf;have bQ:((2*Ï)⁻¹:ℝ)≠0:=by positivity
 have:(2:ℂ)*(((2*Ï)⁻¹:ℝ):ℂ)=((Ï:ℝ):ℂ)⁻¹:=by push_cast;field_simp
 calc∫t,G t=(Ï:ℂ)*(2*((((2*Ï)⁻¹:ℝ):ℂ)*∫t,G t)):=by rw[←ř,←ř,ř (Ï:ℂ),this,oh (by exact_mod_cast Hg.ne'),Ċ]
 _=_:=by rw[nf]
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform
lemma fD(T x:ℝ)(hT:0<T):∫t:ℝ,Æ (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹=(T:ℂ)*Ï*Ä (-(T*|x|)):=by
 have ņ:=lP (fun u:ℝ=>Æ (↑(u*(T*x))*I)*((1+u^2:ℝ):ℂ)⁻¹) T⁻¹;have f8:(fun t:ℝ=>Æ (↑(T⁻¹*t*(T*x))*I)*((1+(T⁻¹*t)^2:ℝ):ℂ)⁻¹)=fun t:ℝ=>Æ (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹:=by
  funext t;have h1:T⁻¹*t*(T*x)=t*x:=by field_simp
  have h2:T⁻¹*t=t/T:=by ring
  rw[h1,h2]
 rw[f8]at ņ;rw[ņ,yu,Į hT,jx (T*x),a7,Į hT,be];push_cast;ring
lemma bT(m:ℕ)(hm:0< m)(t:ℝ):(m:ℂ)^(-(1+Â*t))=(m:ℂ)⁻¹*Æ (↑(-(t*Real.log m))*I):=by
 have mc:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 have Ow:(0:ℝ)< m:=by exact_mod_cast hm
 rw[Ė mc,←ĕ,←ύ Ow.le];have he:(Real.log m:ℂ)*-(1+Â*t)=(-(Real.log m:ℝ):ℂ)+↑(-(t*Real.log m))*I:=by push_cast;ring
 rw[he,Ř,←Complex.ofReal_neg,←dc,d4,Ϻ Ow,sW]
lemma lA(α:ℝ)(rD:0<α)(N:ℕ):∑k∈É N,Ä (-(α*k))≤1+1/α:=by
 have tc:0≤Ä (-α):=(ö _).le;have wv:Ä (-α)<1:=by rw[Real.exp_lt_one_iff];linarith
 have a':∀k∈É N,Ä (-(α*k))=(Ä (-α))^k:=by intro k _;rw[←ϲ];congr 1;ring
 rw[Å rfl a',By wv.ne];have zP:(Ä (-α))^N-1≥-1:=by have:0≤(Ä (-α))^N:=ka tc N;linarith
 have IG:0<1-Ä (-α):=by linarith
 have al:((Ä (-α))^N-1)/(Ä (-α)-1)≤1/(1-Ä (-α)):=by
  have ϭ:((Ä (-α))^N-1)/(Ä (-α)-1)=(1-(Ä (-α))^N)/(1-Ä (-α)):=by rw[←NV];congr 1<;>ring
  rw[ϭ];have:0≤(Ä (-α))^N:=ka tc N;gcongr;linarith
 refine al.trans ?_;have g_:1+α≤Ä α:=by linarith[æ α]
 have nf:Ä (-α)≤1/(1+α):=by rw[d4,Ť];exact iE (by positivity) g_
 have JT:α/(1+α)≤1-Ä (-α):=by
  have:1-1/(1+α)=α/(1+α):=by field_simp;ring
  linarith
 calc 1/(1-Ä (-α))≤1/(α/(1+α)):=ï (by positivity) JT
 _=1+1/α:=by field_simp;ring
lemma ju(I:ĥ ℕ)(m:ℕ)(α:ℝ)(rD:0<α):∑n∈I,Ä (-(α*|(n:ℝ)-m|))≤2*(1+1/α):=by
 set I1:=I.filter (fun n=>m≤n);set I2:=I.filter (fun n=>n< m);have cR:eZ I1 I2:=dP.2 fun _ _ h1 h2=>sL.2 h1 h2;have gl:I=I1∪I2:=by
  ext n;simp only[I1,I2,ŏ,Á];constructor;·intro hn;rcases NW m n with h|h;exact Or.inl ⟨hn,h⟩;exact Or.inr ⟨hn,h⟩
  ·rintro(⟨hn,_⟩|⟨hn,_⟩)<;>exact hn
 rw[gl,Ŧ cR];set N:=(I.sup id)+m+1;have h1:∑n∈I1,Ä (-(α*|(n:ℝ)-m|))≤∑k∈É N,Ä (-(α*k)):=by
  refine Ĉ ?_ (Ð (s:=I1.image (fun n:ℕ=>n-m)) (t:=É N) (f:=fun k:ℕ=>Ä (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(ö _).le))
  ·rw[Ĭ]
   ·refine oj (Å rfl fun n hn=>?_);have pg:m≤n:=(Á.1 hn).2;have L_:(m:ℝ)≤n:=by exact_mod_cast pg
    rw[ă (bl.2 L_),ſ pg]
   ·intro a ha b hb dp;dsimp only at dp;have F3:m≤a:=(Á.1 ha).2;have yP:m≤b:=(Á.1 hb).2;omega
  ·intro k hk;rcases ù.1 hk with⟨n,hn,rfl⟩;rw[ð];have Qf:n∈I:=(Á.1 hn).1;have al:n≤I.sup id:=eA (f:=id) Qf;omega
 have h2:∑n∈I2,Ä (-(α*|(n:ℝ)-m|))≤∑k∈É N,Ä (-(α*k)):=by
  refine Ĉ ?_ (Ð (s:=I2.image (fun n:ℕ=>m-n)) (t:=É N) (f:=fun k:ℕ=>Ä (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(ö _).le))
  ·rw[Ĭ]
   ·refine oj (Å rfl fun n hn=>?_);have Ov:n< m:=(Á.1 hn).2;have L0:(n:ℝ)≤ m:=by exact_mod_cast Ov.le
    rw[gS,ă (bl.2 L0),ſ Ov.le]
   ·intro a ha b hb dp;dsimp only at dp;have F3:a< m:=(Á.1 ha).2;have yP:b< m:=(Á.1 hb).2;omega
  ·intro k hk;rcases ù.1 hk with⟨n,hn,rfl⟩;rw[ð];omega
 linarith[lA α rD N]
lemma l_{A B:ℝ}(hA:0<A)(hB:0<B){m n:ℕ}(et:A≤ m)(qA:(m:ℝ)≤B)(gm:A≤n)(k8:(n:ℝ)≤B):|(n:ℝ)-m|/B≤|Real.log n-Real.log m|:=by
 wlog pg:(m:ℝ)≤n generalizing m n;·push_neg at pg;have:=this gm k8 et qA pg.le;rwa[gS (m:ℝ) n,gS (Real.log m) (Real.log n)]at this
 rw[ă (bl.2 pg)];have mc:(0:ℝ)< m:=by linarith
 have kh:(0:ℝ)<n:=by linarith
 have eg:Real.log m≤Real.log n:=é mc pg;rw[ă (bl.2 eg)];have h1:((n:ℝ)-m)/(n:ℝ)≤Real.log ((n:ℝ)/m):=by
  have nf:=Ń (show 0<(m:ℝ)/n by positivity);have iV:-Real.log ((m:ℝ)/n)=Real.log ((n:ℝ)/m):=by rw[cI mc.ne' kh.ne',cI kh.ne' mc.ne'];ring
  have ņ:1-(m:ℝ)/n=((n:ℝ)-m)/n:=by field_simp
  linarith
 rw[cI kh.ne' mc.ne']at h1;calc((n:ℝ)-m)/B≤((n:ℝ)-m)/(n:ℝ):=by gcongr
 _≤Real.log n-Real.log m:=h1
lemma mR(J:ĥ ℕ)(A B T:ℝ)(hA:0<A)(hB:0<B)(hT:0<T)(hI:∀m∈J,A≤(m:ℝ)∧(m:ℝ)≤B)(c:ℕ→ℂ):∫t in(-T)..T,‖∑n∈J,c n*(n:ℂ)^(-(1+Â*t))‖^2≤16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
 have l2:∀m∈J,0< m:=fun m hm=>by have:(0:ℝ)< m:=ä hA (hI m hm).1;exact_mod_cast this
 set D:ℝ→ℂ:=fun t=>∑n∈J,c n*(n:ℂ)^(-(1+Â*t))with Pc;set w:ℝ→ℝ:=fun t=>(1+(t/T)^2)⁻¹with vN;have f6:∀t,0≤w t:=fun t=>by positivity
 have Gy:∀t∈yX (-T) T,(1:ℝ)/2≤w t:=by
  intro t ht;have qk:(t/T)^2≤1:=by
   have:|t/T|≤1:=by rw[bB,Į hT,ό hT,b4];exact⟨ht.1.le,ht.2⟩
   nlinarith only[lG (t/T),ź (t/T),this]
  rw[vN,Ť];exact iE (by positivity) (by linarith)
 have ga:Ł D:=by apply ah;intro m hm;apply l9 Ĕ;have:(fun t:ℝ=>(m:ℂ)^(-(1+Â*t)))=fun t=>(m:ℂ)⁻¹*Æ (↑(-(t*Real.log m))*Â):=funext (bT m (l2 m hm));rw[this];fun_prop
 set NQ:ℝ:=∑n∈J,‖c n‖/(n:ℝ);have JD:∀t:ℝ,‖D t‖≤NQ:=fun t=>by
  calc‖D t‖≤∑n∈J,‖c n*(n:ℂ)^(-(1+Â*t))‖:=Ħ _ _
  _=NQ:=by refine Å rfl fun n hn=>?_;rw[bT n (l2 n hn),ç,ç,Ĩ,ž,eU,Η,ϒ]
 have mu:Ł w:=ra (Ĕ.add ((va.div_const T).pow 2)) (fun t=>by positivity);have vP:bO w:=by simpa[vN,div_eq_inv_mul]using tZ.comp_mul_left' (inv_ne_zero hT.ne')
 have s8:bO (fun t=>w t*‖D t‖^2):=by refine(vP.const_mul (NQ^2)).mono' ((mu.mul (ga.norm.pow 2)).aestronglyMeasurable) (Ú fun t=>?_);rw[ã (aQ (f6 t) (ĝ _)),Ľ (w t)];exact Ë (Þ (ô _) (JD t) 2) (f6 t)
 have jX:∫t in(-T)..T,‖D t‖^2≤2*∫t:ℝ,w t*‖D t‖^2:=by
  rw[ń (by linarith)];have h1:∫t in yX (-T) T,‖D t‖^2≤∫t in yX (-T) T,2*(w t*‖D t‖^2):=by refine cE ((ga.norm.pow 2).continuousOn.integrableOn_Icc.mono_set ro) ((s8.const_mul 2).integrableOn) measurableSet_Ioc fun t ht=>?_;have:=Gy t ht;nlinarith only[ĝ ‖D t‖,this]
  rw[ŕ]at h1;refine h1.trans (Ç ?_ (by norm_num));exact setIntegral_le_integral s8 (Ú fun t=>aQ (f6 t) (ĝ _))
 have kK:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(ó ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*Ï*Ä (-(T*|Real.log n-Real.log m|))):=by
  have LY:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∫t:ℝ,((w t*‖D t‖^2:ℝ):ℂ):=(integral_ofReal (f:=fun t=>w t*‖D t‖^2)).symm;rw[LY];have th:∀t:ℝ,((w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(ó ℂ (c n)*(n:ℂ)⁻¹))*(Æ (↑(t*(Real.log n-Real.log m))*Â)*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by
   intro t;have JC:D t=∑m∈J,(c m*(m:ℂ)⁻¹)*Æ (↑(-(t*Real.log m))*Â):=by refine Å rfl fun m hm=>?_;rw[bT m (l2 m hm)];ring
   have er:((‖D t‖^2:ℝ):ℂ)=D t*ó ℂ (D t):=by rw[vk,nV,bP]
   rw[Ů,er,JC,gR,ŧ,Ü];refine Å rfl fun m _=>?_;rw[Ü,Ü];refine Å rfl fun n _=>?_;rw[ť,ť,map_inv₀,Complex.conj_natCast,←cx];have qS:ó ℂ (↑(-(t*Real.log n))*Â)=↑(t*Real.log n)*Â:=by rw[ť,ϟ,yH];push_cast;ring
   rw[qS];have xu:Æ (↑(-(t*Real.log m))*Â)*Æ (↑(t*Real.log n)*Â)=Æ (↑(t*(Real.log n-Real.log m))*Â):=by rw[←Ř];congr 1;push_cast;ring
   have PQ:(w t:ℂ)=((1+(t/T)^2:ℝ):ℂ)⁻¹:=by simp[vN]
   rw[PQ];calc((1+(t/T)^2:ℝ):ℂ)⁻¹*(c m*(m:ℂ)⁻¹*Æ (↑(-(t*Real.log m))*Â)*(ó ℂ (c n)*(n:ℂ)⁻¹*Æ (↑(t*Real.log n)*Â)))=(c m*(m:ℂ)⁻¹*(ó ℂ (c n)*(n:ℂ)⁻¹))*((Æ (↑(-(t*Real.log m))*Â)*Æ (↑(t*Real.log n)*Â))*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by ring
   _=_:=by rw[xu]
  simp_rw[th];have ow:∀m∈J,∀n∈J,bO (fun t:ℝ=>(c m*(m:ℂ)⁻¹*(ó ℂ (c n)*(n:ℂ)⁻¹))*(Æ (↑(t*(Real.log n-Real.log m))*Â)*((1+(t/T)^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _;refine Py ?_ _;have KH:Ł (fun t:ℝ=>Æ (↑(t*(Real.log n-Real.log m))*Â)):=by fun_prop
   have uO:Ł (fun t:ℝ=>((1+(t/T)^2:ℝ):ℂ)⁻¹):=ra (Ģ.comp (Ĕ.add ((va.div_const T).pow 2))) (fun t=>by exact_mod_cast(by positivity:(1+(t/T)^2:ℝ)≠0));refine vP.mono' ?_ (Ú fun t=>?_);·exact(KH.mul uO).aestronglyMeasurable
   ·rw[ç,Ĩ,Ċ,eU,á,ã (by positivity)]
  rw[mj J fun m hm=>y0 J (ow m hm)];refine Å rfl fun m hm=>?_;rw[mj J (ow m hm)];refine Å rfl fun n hn=>?_;rw[ŕ,fD T (Real.log n-Real.log m) hT]
 have rR:∫t:ℝ,w t*‖D t‖^2≤Ï*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T)):=by
  have gA:0≤∫t:ℝ,w t*‖D t‖^2:=integral_nonneg fun t=>aQ (f6 t) (ĝ _);have ux:∫t:ℝ,w t*‖D t‖^2≤Ï*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ä (-(T/B*|(n:ℝ)-m|)):=by
   calc∫t:ℝ,w t*‖D t‖^2=‖((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)‖:=by rw[á,ã gA]
   _≤∑m∈J,∑n∈J,‖(c m*(m:ℂ)⁻¹*(ó ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*Ï*Ä (-(T*|Real.log n-Real.log m|)))‖:=by rw[kK];exact(Ħ _ _).trans (Í fun m _=>Ħ _ _)
   _≤∑m∈J,∑n∈J,Ï*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ä (-(T/B*|(n:ℝ)-m|))):=by
    refine Í fun m hm=>Í fun n hn=>?_;obtain⟨et,qA⟩:=hI m hm;obtain⟨gm,k8⟩:=hI n hn;rw[ç,ç,ç,ç,ç,ç,t8,eU,eU,Η,Η,á,á,á,ã hT.le,ã ŝ.le,ã (ö _).le];have OZ:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)≤(‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2:=by
     have f7:0≤(‖c m‖/(m:ℝ)-‖c n‖/(n:ℝ))^2:=ĝ _;have B_:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)=(‖c m‖/(m:ℝ))*(‖c n‖/(n:ℝ)):=by ring
     have Er:‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2=(‖c m‖/(m:ℝ))^2+(‖c n‖/(n:ℝ))^2:=by ring
     rw[B_,Er];nlinarith
    have pq:Ä (-(T*|Real.log n-Real.log m|))≤Ä (-(T/B*|(n:ℝ)-m|)):=by
     apply Ő.2;have Mm:=l_ hA hB et qA gm k8;have:T/B*|(n:ℝ)-m|=T*(|(n:ℝ)-m|/B):=by ring
     rw[this];nlinarith only[hT,Mm]
    calc‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)*(T*Ï*Ä (-(T*|Real.log n-Real.log m|)))≤((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*(T*Ï*Ä (-(T/B*|(n:ℝ)-m|))):=by gcongr
    _=Ï*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ä (-(T/B*|(n:ℝ)-m|))):=by ring
   _=Ï*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ä (-(T/B*|(n:ℝ)-m|)):=by simp_rw[←Ü]
  refine ux.trans (Ç ?_ (by positivity));have o6:∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ä (-(T/B*|(n:ℝ)-m|))=∑m∈J,(‖c m‖^2/(m:ℝ)^2)*∑n∈J,Ä (-(T/B*|(n:ℝ)-m|)):=by
   have FO:∀m∈J,∀n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ä (-(T/B*|(n:ℝ)-m|))=(1/2)*(‖c m‖^2/(m:ℝ)^2*Ä (-(T/B*|(n:ℝ)-m|)))+(1/2)*(‖c n‖^2/(n:ℝ)^2*Ä (-(T/B*|(m:ℝ)-n|))):=by intro m _ n _;rw[gS (m:ℝ) n];ring
   rw[Å rfl fun m hm=>Å rfl fun n hn=>FO m hm n hn];simp_rw[ā];rw[đ (s:=J) (t:=J) (f:=fun m n=>(1/2)*(‖c n‖^2/(n:ℝ)^2*Ä (-(T/B*|(m:ℝ)-n|))))];simp_rw[←Ü];ring
  rw[o6];refine Í fun m _=>Ç ?_ (by positivity);have h1:=ju J m (T/B) (by positivity);have h2:1/(T/B)=B/T:=by field_simp
  rwa[h2]at h1
 have P3:Ï≤4:=by have:=Real.pi_lt_four;linarith only[this]
 have s9:0≤∑n∈J,‖c n‖^2/(n:ℝ)^2:=ą fun _ _=>by positivity
 calc∫t in(-T)..T,‖D t‖^2≤2*(Ï*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T))):=jX.trans (Ç rR (by norm_num))
 _=4*Ï*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by rw[←ŧ];field_simp;ring
 _≤4*4*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by gcongr
 _=16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by ring
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical
lemma dm(κ:ĥ ℕ)(hP:∀p∈κ,p.Prime)(yJ d:ℕ):(((İ:ĥ (fo yJ→κ)).filter (fun π=>∏i,(π i:ℕ)=d)).card:ℝ)≤(yJ.factorial:ℝ):=by
 classical
  set S:=(İ:ĥ (fo yJ→κ)).filter (fun π=>∏i,(π i:ℕ)=d);by_cases bQ:S.Nonempty
  ·obtain⟨jG,CH⟩:=bQ;have wE:∏i,(jG i:ℕ)=d:=(Á.1 CH).2;have xv:∀π∈S,∃σ:f4 (fo yJ),π=jG∘σ:=by
    intro π CI;have jJ:∏i,(π i:ℕ)=d:=(Á.1 CI).2;have wL:f2 (ω (fun i=>(π i:ℕ))) (ω (fun i=>(jG i:ℕ))):=by have h1:f2 (ω (fun i=>(π i:ℕ))) d.primeFactorsList:=oX (by rw[CC];exact jJ) (fun p hp=>by rcases p8.1 hp with⟨i,rfl⟩;exact hP _ (π i).2);have h2:f2 (ω (fun i=>(jG i:ℕ))) d.primeFactorsList:=oX (by rw[CC];exact wE) (fun p hp=>by rcases p8.1 hp with⟨i,rfl⟩;exact hP _ (jG i).2);exact h1.trans h2.symm
    have so:∀(x:κ)(l:List κ),eF (x:ℕ) (l.map Cz)=eF x l:=by
     intro x l;induction l with
     |nil=>simp
     |cons b t ih=>
      simp only[FK,BC,ih];by_cases h:b=x;·subst h;simp
      ·have bQ:(b:ℕ)≠(x:ℕ):=fun ϭ=>h (Subtype.ext ϭ);simp[h,bQ]
    have uw:f2 (ω π) (ω jG):=by
     rw[kj];intro x;have hc:=kj.1 wL (x:ℕ);have IZ:∀f:fo yJ→κ,eF x (ω f)=eF (x:ℕ) (ω (fun i=>(f i:ℕ))):=by intro f;rw[show ω (fun i=>(f i:ℕ))=(ω f).map Cz by rw[List.map_ofFn];rfl,so x (ω f)]
     rw[IZ π,IZ jG];exact hc
    have xl:∀{n:ℕ}(f g:fo n→κ),f2 (ω f) (ω g)→∃σ:f4 (fo n),∀i,f i=g (σ i):=by
     intro n;induction n with
     |zero=>intro f g _;exact⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
     |succ n ih=>
      intro f g hp;have uF:f 0∈ω g:=hp.subset (by rw[oZ];exact List.mem_cons_self ..);rcases p8.1 uF with⟨j,hj⟩;let τ:f4 (fo (n+1)):=Equiv.swap 0 j;have Gk:g (τ 0)=f 0:=by simp[τ,hj]
      have uU:∀(a:fo (n+1))(l:List (fo (n+1))),eF (τ a) (l.map τ)=eF a l:=by
       intro a l;induction l with
       |nil=>simp
       |cons b t PJ=>
        simp only[FK,BC,PJ];by_cases h:b=a;·subst h;simp
        ·have bQ:τ b≠τ a:=fun ϭ=>h (τ.injective ϭ);simp[h,bQ]
      have wK:f2 (ω (g∘τ)) (ω g):=by
       rw[y1,y1,←List.map_map];refine RT g ?_;rw[kj];intro k;have h1:eF k ((p9 (n+1)).map τ)=eF (τ.symm k) (p9 (n+1)):=by
        have nf:k=τ (τ.symm k):=(τ.apply_symm_apply k).symm;conv_lhs=>rw[nf]
        exact uU (τ.symm k) (p9 (n+1))
       rw[h1,vg,vg]
      have qv:f2 (ω f) (ω (g∘τ)):=hp.trans wK.symm;rw[oZ,oZ]at qv;simp only[aq,Gk]at qv;have v7:f2 (ω (fun i:fo n=>f i.succ)) (ω (fun i:fo n=>g (τ i.succ))):=RU qv;obtain⟨σ',hσ'⟩:=ih _ _ v7;let rx:f4 (fo (n+1)):={toFun:=Fin.cases 0 (fun i=>(σ' i).succ),invFun:=Fin.cases 0 (fun i=>(σ'.symm i).succ),left_inv:=fun i=>Fin.cases (by simp) (fun k=>by simp) i,right_inv:=fun i=>Fin.cases (by simp) (fun k=>by simp) i};refine⟨rx.trans τ,fun i=>?_⟩;refine Fin.cases ?_ (fun k=>?_) i;·simp[rx,Gk]
      ·simp[rx,hσ' k]
    obtain⟨σ,fj⟩:=xl π jG uw;exact⟨σ,funext fj⟩
   have ņ:S⊆İ.image (fun σ:f4 (fo yJ)=>jG∘σ):=by intro π CI;rcases xv π CI with⟨σ,rfl⟩;exact ù.2 ⟨σ,bZ _,rfl⟩
   have ii:S.card≤yJ.factorial:=by
    calc S.card≤(İ.image (fun σ:f4 (fo yJ)=>jG∘σ)).card:=Ĝ ņ
    _≤(İ:ĥ (f4 (fo yJ))).card:=eG
    _=yJ.factorial:=by simp[Fintype.card_perm]
   exact_mod_cast ii
  ·rw[Ϟ.1 bQ,Finset.card_empty,ce];positivity
lemma la{D D':ℝ→ℂ}(j5:∀x:ℝ,è D (D' x) x)(ga:Ł D)(ev:Ł D')(t:ℝ):‖D t‖^2≤2*(∫u in(t-1/2)..(t+1/2),‖D u‖^2)+2*(∫u in(t-1/2)..(t+1/2),‖D' u‖^2):=by
 set a:=t-1/2;set b:=t+1/2;have dp:a≤b:=by simp only[a,b];linarith
 have ph:b-a=1:=by simp only[a,b];ring
 have OW:(∫u in a..b,‖D' u‖)^2≤∫u in a..b,‖D' u‖^2:=by
  set m:=∫u in a..b,‖D' u‖;have gA:0≤∫u in a..b,(‖D' u‖-m)^2:=Ct dp fun u _=>ĝ _;have g_:∫u in a..b,(‖D' u‖-m)^2=(∫u in a..b,‖D' u‖^2)-2*m*(∫u in a..b,‖D' u‖)+m^2*(b-a):=by
   have yN:Ĵ (fun u=>‖D' u‖^2) î a b:=(ev.norm.pow 2).intervalIntegrable a b;have B7:Ĵ (fun u=>2*m*‖D' u‖) î a b:=(Ĕ.mul ev.norm).intervalIntegrable a b;have Qn:Ĵ (fun _=>m^2) î a b:=ţ;have ņ:(fun u=>(‖D' u‖-m)^2)=fun u=>(‖D' u‖^2-2*m*‖D' u‖)+m^2:=by funext u;ring
   rw[ņ,ϣ (yN.sub B7) Qn,i2 yN B7,ş,Ņ,γ,Ľ (b-a)]
  rw[g_,ph,ž]at gA;nlinarith only[gA]
 have th:∀u∈ò a b,‖D t‖^2≤2*‖D u‖^2+2*(∫x in a..b,‖D' x‖)^2:=by
  intro u hu;have pp:∫x in u..t,D' x=D t-D u:=Ď (fun x _=>j5 x) (ev.intervalIntegrable u t);have dg:‖D t-D u‖≤∫x in a..b,‖D' x‖:=by
   rw[←pp];rcases le_total u t with Oe|Oj
   ·calc‖∫x in u..t,D' x‖≤∫x in u..t,‖D' x‖:=aJ Oe
    _≤∫x in a..b,‖D' x‖:=by rw[ń Oe,ń dp];exact cw (ev.norm.integrableOn_Ioc) (Ú fun _=>ô _) (Ú fun x hx=>⟨bo hu.1 hx.1,hx.2.trans (by simp only[b];linarith)⟩)
   ·rw[Cs,og];calc‖∫x in t..u,D' x‖≤∫x in t..u,‖D' x‖:=aJ Oj
    _≤∫x in a..b,‖D' x‖:=by rw[ń Oj,ń dp];exact cw (ev.norm.integrableOn_Ioc) (Ú fun _=>ô _) (Ú fun x hx=>⟨bo (by simp only[a];linarith) hx.1,hx.2.trans hu.2⟩)
  have gJ:‖D t‖≤‖D u‖+∫x in a..b,‖D' x‖:=by have:=norm_le_norm_sub_add (D t) (D u);linarith
  nlinarith only[ĝ (‖D u‖-∫x in a..b,‖D' x‖),ô (D t),gJ]
 have sc:∫_u in a..b,‖D t‖^2=‖D t‖^2:=by rw[Ņ,ph,γ,Ċ]
 have ng:∫u in a..b,(2*‖D u‖^2+2*(∫x in a..b,‖D' x‖)^2)=2*(∫u in a..b,‖D u‖^2)+2*(∫x in a..b,‖D' x‖)^2:=by have yN:Ĵ (fun u=>2*‖D u‖^2) î a b:=(Ĕ.mul (ga.norm.pow 2)).intervalIntegrable a b;rw[ϣ yN ţ,ş,Ņ,ph,γ,Ċ]
 have Ea:Ĵ (fun u=>2*‖D u‖^2+2*(∫x in a..b,‖D' x‖)^2) î a b:=((Ĕ.mul (ga.norm.pow 2)).add Ĕ).intervalIntegrable a b;have al:=ax dp (ţ (μ:=î)) Ea th;rw[sc,ng]at al;linarith
lemma jv(J:ĥ ℕ)(A B T:ℝ)(hA:1≤A)(hB:1≤B)(hT:1≤T)(hI:∀m∈J,A≤(m:ℝ)∧(m:ℝ)≤B)(c:ℕ→ℂ)(Ĥ:ĥ ℝ)(lb:∀t∈Ĥ,t∈ò (-T) T)(iO:∀ć∈Ĥ,∀ě∈Ĥ,ć≠ě→1≤|ć-ě|):∑t∈Ĥ,‖∑n∈J,c n*(n:ℂ)^(-(1+Â*t))‖^2≤32*(T+1+B)*(1+(Real.log B)^2)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
 have l2:∀m∈J,0< m:=fun m hm=>by have:(0:ℝ)<(m:ℝ):=ä (by linarith) (hI m hm).1;exact_mod_cast this
 let D:ℝ→ℂ:=fun t=>∑n∈J,c n*(n:ℂ)^(-(1+Â*t));let D':ℝ→ℂ:=fun t=>∑n∈J,(-Â*Real.log (n:ℝ)*c n)*(n:ℂ)^(-(1+Â*t));have yg:∀t:ℝ,è D (D' t) t:=by
  intro t;have a':∀n∈J,è (fun s:ℝ=>c n*(n:ℂ)^(-(1+Â*s))) ((-Â*Real.log (n:ℝ)*c n)*(n:ℂ)^(-(1+Â*t))) t:=by
   intro n hn;have xM:(fun s:ℝ=>c n*(n:ℂ)^(-(1+Â*s)))=fun s=>c n*((n:ℂ)⁻¹*Æ (↑(-(s*Real.log n))*Â)):=by funext s;rw[bT n (l2 n hn)]
   rw[xM];have h1:è (fun s:ℝ=>(↑(-(s*Real.log (n:ℝ))):ℂ)*Â) ((↑(-Real.log (n:ℝ)):ℂ)*Â) t:=by
    have hr:è (fun s:ℝ=>-(s*Real.log (n:ℝ))) (-Real.log (n:ℝ)) t:=by rw[show(-Real.log (n:ℝ))=-(1*Real.log (n:ℝ))by ring];exact((hasDerivAt_id' t).mul_const (Real.log (n:ℝ))).neg
    exact(hr.ofReal_comp).mul_const Â
   have h2:=(h1.cexp.const_mul (n:ℂ)⁻¹).const_mul (c n);have lf:c n*((n:ℂ)⁻¹*(Æ ((↑(-(t*Real.log (n:ℝ))):ℂ)*Â)*((↑(-Real.log (n:ℝ)):ℂ)*Â)))=-Â*Real.log (n:ℝ)*c n*(n:ℂ)^(-(1+Â*t)):=by rw[bT n (l2 n hn)];push_cast;ring
   rw[←lf];exact h2
  exact Pz a'
 have qR:∀a:ℕ→ℂ,Ł (fun t:ℝ=>∑n∈J,a n*(n:ℂ)^(-(1+Â*t))):=by intro a;apply ah;intro n hn;apply l9 Ĕ;have:(fun t:ℝ=>(n:ℂ)^(-(1+Â*t)))=fun t=>(n:ℂ)⁻¹*Æ (↑(-(t*Real.log n))*Â):=funext (bT n (l2 n hn));rw[this];fun_prop
 have ga:Ł D:=qR c;have ev:Ł D':=qR (fun n=>-Â*Real.log (n:ℝ)*c n);have cR:(Ĥ:q9 ℝ).PairwiseDisjoint (fun t=>i3 (t-1/2) (t+1/2)):=by
  intro ć fv ě dW bQ;rw[vv,yW];intro x pY rd;have n8:=iO ć fv ě dW bQ;rcases bm bQ with bD|e7;·rw[ϛ (F7.2 bD)]at n8;linarith only[pY.2,rd.1,n8,pY,rd]
  ·rw[Į (F6.2 e7)]at n8;linarith[rd.2,pY.1]
 have qn:∀(g:ℝ→ℝ),Ł g→(∀x,0≤g x)→∑t∈Ĥ,∫u in(t-1/2)..(t+1/2),g u≤∫u in(-(T+1))..(T+1),g u:=by
  intro g kI xt;have h1:∑t∈Ĥ,∫u in(t-1/2)..(t+1/2),g u=∑t∈Ĥ,∫u in i3 (t-1/2) (t+1/2),g u:=by refine Å rfl fun t _=>?_;rw[ń (by linarith),J_]
  rw[h1,←gY Ĥ (fun _ _=>measurableSet_Ioo) cR (fun t _=>kI.continuousOn.integrableOn_Icc.mono_set Ι)];rw[ń (by linarith),←J'];refine cw kI.continuousOn.integrableOn_Icc (Ú xt) (Ú ?_);intro x hx;rcases gu.1 hx with⟨t,ht⟩;rcases gu.1 ht with⟨ht,pY,rd⟩;have C4:=lb t ht;exact⟨by linarith only[C4.1,pY,C4],by linarith only[C4.2,rd,C4]⟩
 have wj:∑t∈Ĥ,‖D t‖^2≤2*(∫u in(-(T+1))..(T+1),‖D u‖^2)+2*(∫u in(-(T+1))..(T+1),‖D' u‖^2):=by
  calc∑t∈Ĥ,‖D t‖^2≤∑t∈Ĥ,(2*(∫u in(t-1/2)..(t+1/2),‖D u‖^2)+2*(∫u in(t-1/2)..(t+1/2),‖D' u‖^2)):=Í fun t _=>la yg ga ev t
  _=2*(∑t∈Ĥ,∫u in(t-1/2)..(t+1/2),‖D u‖^2)+2*(∑t∈Ĥ,∫u in(t-1/2)..(t+1/2),‖D' u‖^2):=by rw[ā,←Ü,←Ü]
  _≤2*(∫u in(-(T+1))..(T+1),‖D u‖^2)+2*(∫u in(-(T+1))..(T+1),‖D' u‖^2):=bK (Ç (qn _ (ga.norm.pow 2) fun _=>ĝ _) (by norm_num)) (Ç (qn _ (ev.norm.pow 2) fun _=>ĝ _) (by norm_num))
 have HB:=mR J A B (T+1) (by linarith) (by linarith) (by linarith) hI c;have HA:=mR J A B (T+1) (by linarith) (by linarith) (by linarith only[hT]) hI (fun n=>-Â*Real.log (n:ℝ)*c n);have zo:∑n∈J,‖-Â*Real.log (n:ℝ)*c n‖^2/(n:ℝ)^2≤(Real.log B)^2*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
  rw[Ü];refine Í fun n hn=>?_;have eg:Real.log (n:ℝ)≤Real.log B:=é (by exact_mod_cast l2 n hn) (hI n hn).2;have tr:0≤Real.log (n:ℝ):=Č (Ĉ hA (hI n hn).1);have er:‖-Â*Real.log (n:ℝ)*c n‖=Real.log (n:ℝ)*‖c n‖:=by rw[ç,ç,og,dH,Ċ,á,ã tr]
  rw[er,eV,show(Real.log B)^2*(‖c n‖^2/(n:ℝ)^2)=(Real.log B)^2*‖c n‖^2/(n:ℝ)^2 by ring];gcongr
 calc∑t∈Ĥ,‖D t‖^2≤2*(16*(T+1+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2)+2*(16*(T+1+B)*((Real.log B)^2*∑n∈J,‖c n‖^2/(n:ℝ)^2)):=by have h2:∫u in(-(T+1))..(T+1),‖D' u‖^2≤16*(T+1+B)*((Real.log B)^2*∑n∈J,‖c n‖^2/(n:ℝ)^2):=HA.trans (Ç zo (by positivity));linarith only[wj,HB,h2]
 _=32*(T+1+B)*(1+(Real.log B)^2)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by ring
lemma ek{T Ϯ:ℝ}(hT:1≤T)(oP:2≤Ϯ){k:ℕ}(hk:1≤k)(κ:ĥ ℕ)(x9:∀p∈κ,p.Prime)(iY:∀p∈κ,Ϯ≤(p:ℝ)∧(p:ℝ)≤2*Ϯ)(f:ℕ→ℂ)(hf:∀p,‖f p‖≤1)(Ĥ:ĥ ℝ)(lb:∀t∈Ĥ,t∈ò (-T) T)(iO:∀ć∈Ĥ,∀ě∈Ĥ,ć≠ě→1≤|ć-ě|):∑t∈Ĥ,‖∑p∈κ,f p*(p:ℂ)^(-(1+Â*t))‖^(2*k)≤32*(1+((k:ℝ)*Real.log (2*Ϯ))^2)*(k.factorial:ℝ)*(2:ℝ)^k*((T+1)/Ϯ^k+(2:ℝ)^k):=by
 set A:ℝ:=Ϯ^k;set B:ℝ:=(2*Ϯ)^k;set D:=À ⌈A⌉₊ ⌊B⌋₊;let a:ℕ→ℂ:=fun d=>∑π∈(İ:ĥ (fo k→κ)).filter (fun π=>∏i,(π i:ℕ)=d),∏i,f (π i).1;have tk:∀π:fo k→κ,∏i,(π i:ℕ)∈D:=by
  intro π;set d:=∏i,(π i:ℕ);have II:A≤(d:ℝ):=by
   have:(d:ℝ)=∏i:fo k,((π i:ℕ):ℝ):=by simp only[d,h_]
   rw[this];calc Ϯ^k=∏_i:fo k,Ϯ:=by simp
   _≤∏i:fo k,((π i:ℕ):ℝ):=jT (fun _ _=>by linarith only[oP]) (fun i _=>(iY _ (π i).2).1)
  have IK:(d:ℝ)≤B:=by
   have:(d:ℝ)=∏i:fo k,((π i:ℕ):ℝ):=by simp only[d,h_]
   rw[this];calc∏i:fo k,((π i:ℕ):ℝ)≤∏_i:fo k,(2*Ϯ):=jT (fun i _=>È _) (fun i _=>(iY _ (π i).2).2)
   _=(2*Ϯ)^k:=by simp
  exact Ã.2 ⟨dK.2 II,(aX (by positivity)).2 IK⟩
 have EY:∀t:ℝ,(∑p∈κ,f p*(p:ℂ)^(-(1+Â*t)))^k=∑d∈D,a d*(d:ℂ)^(-(1+Â*t)):=by
  intro t;have h1:(∑p∈κ,f p*(p:ℂ)^(-(1+Â*t)))^k=∏_i:fo k,∑p:κ,f p.1*(p.1:ℂ)^(-(1+Â*t)):=by rw[vj,l8,vi,←sS κ]
  rw[h1,lQ];have a':∀π:fo k→κ,∏i:fo k,(f (π i).1*((π i).1:ℂ)^(-(1+Â*t)))=(∏i:fo k,f (π i).1)*((∏i:fo k,(π i:ℕ):ℕ):ℂ)^(-(1+Â*t)):=by
   intro π;rw[gZ];congr 1;have pw:∀s:ĥ (fo k),∏i∈s,((π i:ℕ):ℂ)^(-(1+Â*t))=((∏i∈s,(π i:ℕ):ℕ):ℂ)^(-(1+Â*t)):=by
    intro s;induction s using Finset.cons_induction with
    |empty=>simp
    |cons i s hi ih=>
     rw[vw,vw,ih,Ŕ];have h1:(((π i:ℕ):ℂ))=(((π i:ℕ):ℝ):ℂ):=by push_cast;rfl
     have h2:(((∏x∈s,(π x:ℕ):ℕ):ℂ))=(((∏x∈s,(π x:ℕ):ℕ):ℝ):ℂ):=by push_cast;rfl
     rw[h1,h2,←lT (È _) (È _)]
   exact pw İ
  simp_rw[a'];rw[←Ϫ (g:=fun π:fo k→κ=>∏i,(π i:ℕ)) (fun π _=>tk π)];refine Å rfl fun d _=>?_;rw[ŧ];exact Å rfl fun π CI=>by rw[(Á.1 CI).2]
 have I9:∀d,‖a d‖≤(k.factorial:ℝ):=by
  intro d;calc‖a d‖≤∑π∈(İ:ĥ (fo k→κ)).filter (fun π=>∏i,(π i:ℕ)=d),‖∏i,f (π i).1‖:=Ħ _ _
  _≤∑Po∈(İ:ĥ (fo k→κ)).filter (fun π=>∏i,(π i:ℕ)=d),(1:ℝ):=Í fun π _=>by rw[l6];exact t6 (fun _ _=>ô _) (fun _ _=>hf _)
  _=(((İ:ĥ (fo k→κ)).filter (fun π=>∏i,(π i:ℕ)=d)).card:ℝ):=by simp
  _≤(k.factorial:ℝ):=dm κ x9 k d
 have C9:∑d∈D,‖a d‖^2/(d:ℝ)^2≤(k.factorial:ℝ)*(2/Ϯ)^k:=by
  have h1:∑d∈D,‖a d‖^2/(d:ℝ)^2≤(k.factorial:ℝ)*∑d∈D,‖a d‖/(d:ℝ)^2:=by rw[Ü];refine Í fun d _=>?_;rw[sq,show(k.factorial:ℝ)*(‖a d‖/(d:ℝ)^2)=(k.factorial:ℝ)*‖a d‖/(d:ℝ)^2 by ring];gcongr;exact I9 d
  refine h1.trans (Ç ?_ (by positivity));have yQ:∑d∈D,‖a d‖/(d:ℝ)^2≤(∑p∈κ,(1:ℝ)/(p:ℝ)^2)^k:=by
   have jJ:(∑p∈κ,(1:ℝ)/(p:ℝ)^2)^k=∑π:fo k→κ,(1:ℝ)/((∏i,(π i:ℕ):ℕ):ℝ)^2:=by rw[←sS κ,show(∑p:κ,(1:ℝ)/(p.1:ℝ)^2)^k=∏_i:fo k,∑p:κ,(1:ℝ)/(p.1:ℝ)^2 by rw[vj,l8,vi],lQ];refine Å rfl fun π _=>?_;rw[Finset.prod_div_distrib,Finset.prod_const_one,Finset.prod_pow,h_]
   rw[jJ,←Ϫ (g:=fun π:fo k→κ=>∏i,(π i:ℕ)) (fun π _=>tk π)];refine Í fun d _=>?_;have kt:∑π∈(İ:ĥ (fo k→κ)).filter (fun π=>∏i,(π i:ℕ)=d),(1:ℝ)/((∏i,(π i:ℕ):ℕ):ℝ)^2=∑Po∈(İ:ĥ (fo k→κ)).filter (fun π=>∏i,(π i:ℕ)=d),(1:ℝ)/(d:ℝ)^2:=Å rfl fun π CI=>by rw[(Á.1 CI).2]
   rw[kt,←jn];apply ý _ (ĝ _);calc‖a d‖≤∑π∈(İ:ĥ (fo k→κ)).filter (fun π=>∏i,(π i:ℕ)=d),‖∏i,f (π i).1‖:=Ħ _ _
   _≤∑Po∈(İ:ĥ (fo k→κ)).filter (fun π=>∏i,(π i:ℕ)=d),(1:ℝ):=Í fun π _=>by rw[l6];exact t6 (fun _ _=>ô _) (fun _ _=>hf _)
  have Ji:∑p∈κ,(1:ℝ)/(p:ℝ)^2≤2/Ϯ:=by
   have ņ:κ⊆À ⌈Ϯ⌉₊ ⌊2*Ϯ⌋₊:=fun p hp=>Ã.2 ⟨dK.2 (iY p hp).1,(aX (by linarith only[oP])).2 (iY p hp).2⟩;calc∑p∈κ,(1:ℝ)/(p:ℝ)^2≤∑_p∈κ,(1:ℝ)/Ϯ^2:=Í fun p hp=>ï (av (by linarith only[oP])) (Þ (by linarith only[oP]) (iY p hp).1 2)
   _=(κ.card:ℝ)/Ϯ^2:=by rw[Ę,ŗ,Sv]
   _≤(2*Ϯ)/Ϯ^2:=by
    gcongr;have h1:κ.card≤(À ⌈Ϯ⌉₊ ⌊2*Ϯ⌋₊).card:=Ĝ ņ;have h2:(À ⌈Ϯ⌉₊ ⌊2*Ϯ⌋₊).card≤⌊2*Ϯ⌋₊:=by rw[ŀ];have:1≤⌈Ϯ⌉₊:=sQ.2 (by linarith only[oP]);omega
    exact(dL.2 (Ĉ h1 h2)).trans (ŋ (by linarith only[oP]))
   _=2/Ϯ:=by field_simp
  exact yQ.trans (Þ (ą fun _ _=>by positivity) Ji k)
 have KQ:1≤A:=cB (by linarith);have Pi:1≤B:=cB (by linarith);have ID:=jv D A B T KQ Pi hT (fun m hm=>⟨dK.1 (Ã.1 hm).1,(aX (by linarith only[Pi])).1 (Ã.1 hm).2⟩) a Ĥ lb iO;have A7:∑t∈Ĥ,‖∑p∈κ,f p*(p:ℂ)^(-(1+Â*t))‖^(2*k)=∑t∈Ĥ,‖∑d∈D,a d*(d:ℂ)^(-(1+Â*t))‖^2:=by refine Å rfl fun t _=>?_;rw[Ľ 2 k,l5,←Bu,EY t]
 rw[A7];have HP:Real.log B=(k:ℝ)*Real.log (2*Ϯ):=bW (2*Ϯ) k;calc∑t∈Ĥ,‖∑d∈D,a d*(d:ℂ)^(-(1+Â*t))‖^2≤32*(T+1+B)*(1+(Real.log B)^2)*((k.factorial:ℝ)*(2/Ϯ)^k):=ID.trans (Ç C9 (by positivity))
 _=32*(1+((k:ℝ)*Real.log (2*Ϯ))^2)*(k.factorial:ℝ)*(2:ℝ)^k*((T+1)/Ϯ^k+(2:ℝ)^k):=by rw[HP,ok];simp only[B,eV];field_simp
set_option maxHeartbeats 2400000 in lemma iM:yr:=by
 refine⟨1,Ä 10000,Ä (Ä 10000),by norm_num,?_⟩;intro X am aP T hX q3 ts Jj A3 rj KI Pj Qj lB f Qt sm Ĥ qb iO;have ϵ:Ä 10000≤Real.log X:=by rw[←ķ (Ä 10000)];exact é (ö _) hX
 have fe:(10000:ℝ)≤Real.log (Real.log X):=by rw[←ķ 10000];exact é (ö _) ϵ
 have Ī:0<Real.log X:=ä (ö _) ϵ;have bk:0<X:=ä (ö _) hX;have KJ:0<am:=ä (ö 10000) q3;have O4:0<aP:=ä KJ Jj;have Mq:10000≤Real.log am:=by rw[←ķ 10000];exact é (ö _) q3
 have Mp:10000≤Real.log aP:=Mq.trans (é KJ Jj);have DZ:480*Real.log (Real.log aP)≤Real.log am:=by have h1:=é (by positivity) ts;rwa[bW]at h1
 have lz:1∈lB:=by
  refine Á.2 ⟨Ã.2 ⟨ň,?_⟩,by simpa[Qj]using A3⟩;rw[aX (Ψ _)];have:(1:ℝ)≤Real.log X:=by linarith only[æ (10000:ℝ),ϵ,Ī]
  rw[ϐ,Real.le_sqrt iB Ī.le];norm_num;exact this
 set J:ℕ:=lB.max' ⟨1,lz⟩;have pF:J∈lB:=iz lB ⟨1,lz⟩;have Jx:1≤J:=(Ã.1 (Á.1 pF).1).1;have x8:Qj J≤Ä (Ê (Real.log X)):=(Á.1 pF).2;have A4:Ä (Ê (Real.log X))<Qj (J+1):=by
  by_contra al;push_neg at al;have A_:J+1∈lB:=by
   refine Á.2 ⟨Ã.2 ⟨by omega,?_⟩,al⟩;rw[aX (Ψ _)];have Q_:Ä (((J+1:ℕ):ℝ)^(4*(J+1)+2)*Real.log aP^(J+1))≤Ä (Ê (Real.log X)):=by simpa[Qj,ø (by omega:J+1≠1)]using al
   have n6:=Ő.1 Q_;have h1:((J+1:ℕ):ℝ)≤((J+1:ℕ):ℝ)^(4*(J+1)+2):=by
    calc((J+1:ℕ):ℝ)=((J+1:ℕ):ℝ)^1:=(ys _).symm
    _≤((J+1:ℕ):ℝ)^(4*(J+1)+2):=Β (by exact_mod_cast(by omega:1≤J+1)) (by omega)
   have h2:(1:ℝ)≤Real.log aP^(J+1):=cB (by linarith only[Mp]);nlinarith only[n6,h1,h2]
  have z1:=fS lB (J+1) A_;omega
 have KA:100*Real.log (Real.log X)≤Real.log (Pj J):=by
  have z8:Ê (Real.log X)<((J+1:ℕ):ℝ)^(4*(J+1)+2)*Real.log aP^(J+1):=by
   have h1:Ä (Ê (Real.log X))<Ä (((J+1:ℕ):ℝ)^(4*(J+1)+2)*Real.log aP^(J+1)):=by simpa[Qj,ø (by omega:J+1≠1)]using A4
   exact Real.exp_lt_exp.1 h1
  have nd:(1/2:ℝ)*Real.log (Real.log X)<((4*(J+1)+2:ℕ):ℝ)*Real.log ((J+1:ℕ):ℝ)+((J+1:ℕ):ℝ)*Real.log (Real.log aP):=by have h1:=nP (dk.2 Ī) z8;rw[Real.log_sqrt Ī.le,bX (by positivity) (by positivity),bW,bW]at h1;linarith only[h1]
  by_cases x':J=1
  ·rw[x']at nd⊢;simp only[Pj,ite_true];simp only[FI,show(1+1:ℕ)=2 by omega,show(4*2+2:ℕ)=10 by omega]at nd;have tt:Real.log (2:ℝ)≤1:=by linarith only[Ń (by norm_num:(0:ℝ)<2)]
   nlinarith only[fe,DZ,nd,tt]
  ·have O':2≤J:=by omega
   have Ad:Real.log (Pj J)=(J:ℝ)^(4*J)*Real.log aP^(J-1)*Real.log am:=by simp only[Pj,ø x',ķ]
   rw[Ad];have Nj:(1:ℝ)≤Real.log aP^(J-1):=cB (by linarith only[Mp]);have x_:10*((4*(J+1)+2:ℕ):ℝ)*((J+1:ℕ):ℝ)≤(J:ℝ)^(4*J)*100:=by
    have F4:(2:ℝ)≤(J:ℝ):=by exact_mod_cast O'
    have h1:(J:ℝ)^4≤(J:ℝ)^(4*J):=Β (by linarith only[F4]) (by omega);have h2:((4*(J+1)+2:ℕ):ℝ)*((J+1:ℕ):ℝ)≤15*(J:ℝ)^2:=by push_cast;nlinarith only[F4]
    have Nt:4*(J:ℝ)^2≤(J:ℝ)^4:=by
     have f7:(J:ℝ)^4=(J:ℝ)^2*(J:ℝ)^2:=by ring
     have h4:4≤(J:ℝ)^2:=by nlinarith only[F4]
     nlinarith only[ĝ (J:ℝ),h4]
    nlinarith only[h1,h2,Nt]
   have r':Real.log ((J+1:ℕ):ℝ)≤((J+1:ℕ):ℝ):=by have:=æ (Real.log ((J+1:ℕ):ℝ));rw[Ϻ (by positivity)]at this;linarith only[this]
   have Cg:((J+1:ℕ):ℝ)≤(J:ℝ)^(4*J):=by
    have F4:(2:ℝ)≤(J:ℝ):=by exact_mod_cast O'
    have h1:(J:ℝ)^2≤(J:ℝ)^(4*J):=Β (by linarith only[F4]) (by omega);push_cast;nlinarith only[F4,h1]
   have zm:(J:ℝ)^(4*J)*Real.log am≤(J:ℝ)^(4*J)*Real.log aP^(J-1)*Real.log am:=by
    have:(J:ℝ)^(4*J)*1*Real.log am≤(J:ℝ)^(4*J)*Real.log aP^(J-1)*Real.log am:=by gcongr
    linarith only[this]
   have Kz:0≤Real.log (Real.log aP):=Č (by linarith only[Mp]);by_cases jM:(1/4:ℝ)*Real.log (Real.log X)≤((J+1:ℕ):ℝ)*Real.log (Real.log aP)
   ·have:480*((J+1:ℕ):ℝ)*Real.log (Real.log aP)≤(J:ℝ)^(4*J)*Real.log am:=by nlinarith only[Cg,DZ,Mq]
    linarith
   ·push_neg at jM;have h1:(1/4:ℝ)*Real.log (Real.log X)≤((4*(J+1)+2:ℕ):ℝ)*((J+1:ℕ):ℝ):=by nlinarith only[Ç r' (by positivity:(0:ℝ)≤((4*(J+1)+2:ℕ):ℝ)),nd,jM,r',Jx]
    nlinarith only[fe,nd,x_,Cg,zm,r',Mq,DZ]
 set HJ:ℝ:=(J:ℝ)^2*am^(1/12:ℝ)/Real.log aP^(1/3:ℝ);set o2:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(J:ℝ)));set IJ:ĥ ℕ:=À ⌊HJ*Real.log (Pj J)⌋₊ ⌊HJ*Real.log (Qj J)⌋₊;have Ba:2≤HJ:=by
  have Rg:(1:ℝ)≤(J:ℝ)^2:=by
   have:(1:ℝ)≤(J:ℝ):=by exact_mod_cast Jx
   nlinarith only[this]
  have Q9:Real.log aP^(1/3:ℝ)≤am^(1/1440:ℝ):=by
   have h1:Real.log aP≤am^(1/480:ℝ):=by
    calc Real.log aP=(Real.log aP^(480:ℕ))^(1/480:ℝ):=by rw[←Đ,←ė (by linarith)];norm_num
    _≤am^(1/480:ℝ):=Ğ (by positivity) ts (by norm_num)
   calc Real.log aP^(1/3:ℝ)≤(am^(1/480:ℝ))^(1/3:ℝ):=Ğ (by linarith) h1 (by norm_num)
   _=am^(1/1440:ℝ):=by rw[←ė KJ.le];norm_num
  have h2:(2:ℝ)≤am^(1/24:ℝ):=by
   have:Ä 2400≤am:=(Ő.2 (by norm_num)).trans q3;have h1:Ä 100≤am^(1/24:ℝ):=by
    calc Ä 100=(Ä 2400)^(1/24:ℝ):=by rw[ů (ö 2400),ķ];ring_nf
    _≤am^(1/24:ℝ):=Ğ (ö _).le this (by norm_num)
   linarith only[æ (100:ℝ),h1]
  have EZ:(2:ℝ)≤am^(1/12:ℝ)/Real.log aP^(1/3:ℝ):=by
   rw[Ţ (by positivity)];calc 2*Real.log aP^(1/3:ℝ)≤am^(1/24:ℝ)*am^(1/1440:ℝ):=by gcongr
   _=am^((1/24:ℝ)+1/1440):=(Ŋ KJ _ _).symm
   _≤am^(1/12:ℝ):=Ø (by linarith[æ (10000:ℝ)]) (by norm_num)
  simp only[HJ];calc(2:ℝ)≤1*(am^(1/12:ℝ)/Real.log aP^(1/3:ℝ)):=by linarith only[EZ]
  _≤(J:ℝ)^2*(am^(1/12:ℝ)/Real.log aP^(1/3:ℝ)):=by gcongr
  _=(J:ℝ)^2*am^(1/12:ℝ)/Real.log aP^(1/3:ℝ):=by ring
 have ho:0<HJ:=by linarith
 let Qw:ℕ→ℝ→ℂ:=fun w t=>∑p∈(À ⌈max (Pj J) (Ä ((w:ℝ)/HJ))⌉₊ ⌊min (Qj J) (Ä (((w+1:ℕ):ℝ)/HJ))⌋₊).filter Õ,f p*(p:ℂ)^(-(1+Â*t));let ib:ℕ→ĥ ℝ:=fun w=>Ĥ.filter (fun t=>Ä (-o2*(w:ℝ)/HJ)<‖Qw w t‖);have ED:Ĥ⊆IJ.biUnion ib:=by intro t ht;have iw:=(qb t ht).2 J pF;simp only[sm,not_forall,nH]at iw;rcases iw with⟨w,hw,e7⟩;exact dl.2 ⟨w,hw,Á.2 ⟨ht,e7⟩⟩
 have Gz:∀w∈IJ,((ib w).card:ℝ)≤X^(40/100:ℝ):=by
  intro w hw;set Ϯ:ℝ:=Ä ((w:ℝ)/HJ);have vO:50*Real.log (Real.log X)≤(w:ℝ)/HJ:=by
   have h1:HJ*Real.log (Pj J)-1<(w:ℝ):=by
    have:=ϖ (HJ*Real.log (Pj J));have Km:(⌊HJ*Real.log (Pj J)⌋₊:ℝ)≤(w:ℝ):=by exact_mod_cast(Ã.1 hw).1
    linarith
   have h2:Real.log (Pj J)-1/HJ≤(w:ℝ)/HJ:=by rw[Ţ ho];field_simp[ho.ne'];linarith
   have:1/HJ≤1:=(ό ho).2 (by linarith);linarith
  have vQ:(w:ℝ)/HJ≤Ê (Real.log X):=by
   rw[ĩ ho];have Lb:(w:ℝ)≤(⌊HJ*Real.log (Qj J)⌋₊:ℝ):=by exact_mod_cast(Ã.1 hw).2
   have r_:Real.log (Qj J)≤Ê (Real.log X):=by
    rw[←ķ (Ê (Real.log X))];have pC:0<Qj J:=by
     by_cases h1:J=1;·rw[h1];simp[Qj];exact O4
     ·simp[Qj,h1,ö]
    exact é pC x8
   have qN:(⌊HJ*Real.log (Qj J)⌋₊:ℝ)≤HJ*Ê (Real.log X):=by
    by_cases gA:0≤HJ*Real.log (Qj J);·exact(ŋ gA).trans (Ç r_ ho.le)
    ·rw[vt (RM gA),ce];positivity
   have Ok:=Lb.trans qN;linarith
  have lu:2≤Ϯ:=by
   calc(2:ℝ)≤Ä 1:=by linarith[æ (1:ℝ)]
   _≤Ϯ:=Ő.2 (by linarith)
  set k:ℕ:=⌈Real.log (T+1)/((w:ℝ)/HJ)⌉₊;have gI:0<(w:ℝ)/HJ:=by linarith
  have jZ:1≤k:=sQ.2 (RO (fP (by linarith)) gI);have EQ:T+1≤Ϯ^k:=by
   have h1:Real.log (T+1)≤(k:ℝ)*((w:ℝ)/HJ):=(ĩ gI).1 (Υ _);calc T+1=Ä (Real.log (T+1)):=(Ϻ (by linarith)).symm
   _≤Ä ((k:ℝ)*((w:ℝ)/HJ)):=Ő.2 h1
   _=Ϯ^k:=by simp only[Ϯ,ϲ]
  set κ:=(À ⌈max (Pj J) (Ä ((w:ℝ)/HJ))⌉₊ ⌊min (Qj J) (Ä (((w+1:ℕ):ℝ)/HJ))⌋₊).filter Õ;have q4:∀p∈κ,Ϯ≤(p:ℝ)∧(p:ℝ)≤2*Ϯ:=by
   intro p hp;have cv:=Ã.1 (Á.1 hp).1;refine⟨Ĉ (ę _ _) (dK.1 cv.1),?_⟩;have h1:(p:ℝ)≤Ä (((w+1:ℕ):ℝ)/HJ):=Ĉ ((aX (by positivity)).1 cv.2) (kc _ _);have h2:Ä (((w+1:ℕ):ℝ)/HJ)=Ϯ*Ä (1/HJ):=by simp only[Ϯ,←ϻ];congr 1;push_cast;ring
   have Er:Ä (1/HJ)≤2:=by have sI:=Real.exp_bound (x:=1/HJ) (n:=1) (by rw[ă (by positivity)];exact(ό ho).2 (by linarith)) (by norm_num);simp only[Finset.sum_range_one,oe,yD,ϐ,Gc,ys,Nat.factorial_one,ă (by positivity:(0:ℝ)≤1/HJ)]at sI;rw[b4]at sI;have:1/HJ≤1/2:=ï (by norm_num) Ba;linarith only[sI,this]
   nlinarith only[ö ((w:ℝ)/HJ),h1,h2,Er,lu]
  have L9:=ek rj lu jZ κ (fun p hp=>(Á.1 hp).2) q4 f Qt (ib w) (fun t ht=>(qb t (Á.1 ht).1).1) (fun ć fv ě dW bQ=>iO ć (Á.1 fv).1 ě (Á.1 dW).1 bQ);have A6:((ib w).card:ℝ)*Ä (-2*(k:ℝ)*o2*((w:ℝ)/HJ))≤∑t∈ib w,‖Qw w t‖^(2*k):=by
   have kL:Ä (-2*(k:ℝ)*o2*((w:ℝ)/HJ))=(Ä (-o2*(w:ℝ)/HJ))^(2*k):=by rw[←ϲ];congr 1;push_cast;ring
   rw[kL];calc((ib w).card:ℝ)*(Ä (-o2*(w:ℝ)/HJ))^(2*k)=∑_t∈ib w,(Ä (-o2*(w:ℝ)/HJ))^(2*k):=by rw[Ę,ŗ]
   _≤∑t∈ib w,‖Qw w t‖^(2*k):=Í fun t ht=>Þ (ö _).le (Á.1 ht).2.le (2*k)
  have ch:((ib w).card:ℝ)≤64*(1+((k:ℝ)*Real.log (2*Ϯ))^2)*(k.factorial:ℝ)*(4:ℝ)^k*Ä (2*(k:ℝ)*o2*((w:ℝ)/HJ)):=by
   have ES:(T+1)/Ϯ^k+(2:ℝ)^k≤2*(2:ℝ)^k:=by have h1:(T+1)/Ϯ^k≤1:=(ό (by positivity)).2 EQ;have h2:(1:ℝ)≤(2:ℝ)^k:=cB (by norm_num);linarith only[h1,h2]
   have jX:((ib w).card:ℝ)*Ä (-2*(k:ℝ)*o2*((w:ℝ)/HJ))≤64*(1+((k:ℝ)*Real.log (2*Ϯ))^2)*(k.factorial:ℝ)*(4:ℝ)^k:=by
    calc _≤32*(1+((k:ℝ)*Real.log (2*Ϯ))^2)*(k.factorial:ℝ)*(2:ℝ)^k*(2*(2:ℝ)^k):=(A6.trans L9).trans (Ç ES (by positivity))
    _=64*(1+((k:ℝ)*Real.log (2*Ϯ))^2)*(k.factorial:ℝ)*((2:ℝ)*2)^k:=by rw[show((2:ℝ)*2)^k=(2:ℝ)^k*(2:ℝ)^k from eV 2 2 k];ring
    _=64*(1+((k:ℝ)*Real.log (2*Ϯ))^2)*(k.factorial:ℝ)*(4:ℝ)^k:=by norm_num
   have dn:=Ë jX (ö (2*(k:ℝ)*o2*((w:ℝ)/HJ))).le;rw[ř,←ϻ]at dn;have h0:-2*(k:ℝ)*o2*((w:ℝ)/HJ)+2*(k:ℝ)*o2*((w:ℝ)/HJ)=0:=by ring
   rwa[h0,kW,ž]at dn
  refine ch.trans ?_;have CM:2*o2≤1/3:=by
   simp only[o2];have:(0:ℝ)≤1/(2*(J:ℝ)):=by positivity
   linarith only[this]
  have tw:(k:ℝ)≤Real.log X/(50*Real.log (Real.log X))+1:=by have r9:Real.log (T+1)≤Real.log X:=é (by linarith only[rj]) (by linarith only[rj,KI]);have h1:Real.log (T+1)/((w:ℝ)/HJ)≤Real.log X/(50*Real.log (Real.log X)):=az Ī.le r9 (by positivity) vO;have lq:0≤Real.log (T+1):=Č (by linarith only[rj]:(1:ℝ)≤T+1);exact(fR (fF lq gI.le)).le.trans (by linarith only[h1])
  have D2:(k:ℝ)*((w:ℝ)/HJ)≤Real.log X+Ê (Real.log X):=by
   have h1:(k:ℝ)*((w:ℝ)/HJ)≤Real.log (T+1)+(w:ℝ)/HJ:=by have lq:0≤Real.log (T+1):=Č (by linarith only[rj]:(1:ℝ)≤T+1);have h:=Ë (fR (fF lq gI.le)).le gI.le;rwa[add_mul,ol _ gI.ne',Ċ]at h
   have r9:Real.log (T+1)≤Real.log X:=é (by linarith only[rj]) (by linarith only[rj,KI]);linarith only[vQ,h1,r9]
  have e8:Ä (2*(k:ℝ)*o2*((w:ℝ)/HJ))≤Ä ((1/3:ℝ)*Real.log X+Ê (Real.log X)):=by
   apply Ő.2;have Mr:0≤(k:ℝ)*((w:ℝ)/HJ):=by positivity
   calc 2*(k:ℝ)*o2*((w:ℝ)/HJ)=(2*o2)*((k:ℝ)*((w:ℝ)/HJ)):=by ring
   _≤(1/3:ℝ)*(Real.log X+Ê (Real.log X)):=by have h1:(2*o2)*((k:ℝ)*((w:ℝ)/HJ))≤(1/3:ℝ)*((k:ℝ)*((w:ℝ)/HJ)):=Ë CM Mr;linarith only[D2,h1]
   _≤(1/3:ℝ)*Real.log X+Ê (Real.log X):=by linarith only[Ψ (Real.log X),fe,vO,vQ]
  have oI:4*(k:ℝ)≤Real.log X:=by
   have cf:(1000:ℝ)≤Real.log X:=by linarith only[æ (10000:ℝ),ϵ]
   have h1:Real.log X/(50*Real.log (Real.log X))≤Real.log X/50:=ď Ī.le (by norm_num) (by linarith only[fe]);linarith only[tw,cf,h1]
  have B9:(k.factorial:ℝ)*(4:ℝ)^k≤Ä ((1/20:ℝ)*Real.log X):=by
   have R3:(k.factorial:ℝ)≤(k:ℝ)^k:=by exact_mod_cast Nat.factorial_le_pow k
   calc(k.factorial:ℝ)*(4:ℝ)^k≤(k:ℝ)^k*(4:ℝ)^k:=by gcongr
   _=(4*(k:ℝ))^k:=by rw[←eV];ring_nf
   _≤(Real.log X)^k:=Þ (by positivity) oI k
   _=Ä ((k:ℝ)*Real.log (Real.log X)):=by rw[←Ϻ (ű Ī k),bW]
   _≤Ä ((1/20:ℝ)*Real.log X):=by
    apply Ő.2;have h1:(Real.log X/(50*Real.log (Real.log X)))*Real.log (Real.log X)=(1/50:ℝ)*Real.log X:=by field_simp
    have h2:Real.log (Real.log X)≤(1/100:ℝ)*Real.log X:=by have eM:=gB (by linarith only[fe]:(0:ℝ)≤Real.log (Real.log X)) 3;simp[aY,q_]at eM;rw[Ϻ Ī]at eM;nlinarith only[fe,eM]
    nlinarith only[fe,tw,h1,h2]
  have ON:64*(1+((k:ℝ)*Real.log (2*Ϯ))^2)≤Ä ((1/100:ℝ)*Real.log X):=by
   have DY:Real.log (2*Ϯ)≤2*Real.log X:=by
    rw[bX (by norm_num) (ö _).ne',ķ];have:Real.log 2≤1:=by linarith only[Ń (by norm_num:(0:ℝ)<2)]
    have:Ê (Real.log X)≤Real.log X:=by rw[dY Ī.le];nlinarith only[æ (10000:ℝ),ϵ,Ī]
    linarith[æ (10000:ℝ)]
   have tj:64*(1+((k:ℝ)*Real.log (2*Ϯ))^2)≤(Real.log X)^5:=by
    have cf:(1000:ℝ)≤Real.log X:=by linarith only[æ (10000:ℝ),ϵ]
    have uK:0≤Real.log (2*Ϯ):=Č (by linarith only[lu]);have h2:((k:ℝ)*Real.log (2*Ϯ))^2≤(2*(Real.log X)^2)^2:=Þ (aQ (È k) uK) (by nlinarith only[DY,Ī,oI]) 2;nlinarith only[ĝ (Real.log X),ka Ī.le 3,cf,h2,Ī]
   have h5:(Real.log X)^5≤Ä ((1/100:ℝ)*Real.log X):=by
    have eM:=gB (by positivity:(0:ℝ)≤(1/100:ℝ)*Real.log X) 7;simp[aY,q_]at eM;have cf:(10^16:ℝ)≤Real.log X:=by
     have Cn:(2:ℝ)≤Ä 1:=by linarith only[æ (1:ℝ)]
     have Rs:(10^16:ℝ)≤Ä 10000:=by
      calc(10^16:ℝ)≤(2:ℝ)^60:=by norm_num
      _≤(2:ℝ)^10000:=Β (by norm_num) (by norm_num)
      _≤(Ä 1)^10000:=Þ (by norm_num) Cn 10000
      _=Ä 10000:=by rw[←ϲ];norm_num
     linarith only[ϵ,Rs]
    have h6:((1/100:ℝ)*Real.log X)^6/720≥(Real.log X)^5:=by
     have:((1/100:ℝ)*Real.log X)^6/720=(Real.log X)^5*(Real.log X/(720*10^12)):=by ring
     rw[this];have:1≤Real.log X/(720*10^12):=(one_le_div (by norm_num)).2 (by linarith only[cf]);nlinarith only[ka Ī.le 5,cf,tj,Ī]
    have gA:∀i:ℕ,0≤((1/100:ℝ)*Real.log X)^i:=fun i=>by positivity
    nlinarith only[gA 0,gA 1,gA 2,gA 3,gA 4,gA 5,tj,eM,cf,h6,gA]
   exact tj.trans h5
  have gL:Ê (Real.log X)≤(1/1000:ℝ)*Real.log X:=by
   rw[dY (by positivity)];have cf:(10^6:ℝ)≤Real.log X:=by
    have Cn:(2:ℝ)≤Ä 1:=by linarith only[æ (1:ℝ)]
    have h6:(10^6:ℝ)≤Ä 10000:=by
     calc(10^6:ℝ)≤(2:ℝ)^20:=by norm_num
     _≤(2:ℝ)^10000:=Β (by norm_num) (by norm_num)
     _≤(Ä 1)^10000:=Þ (by norm_num) Cn 10000
     _=Ä 10000:=by rw[←ϲ];norm_num
    linarith only[ϵ,h6]
   nlinarith only[Ī,cf]
  calc 64*(1+((k:ℝ)*Real.log (2*Ϯ))^2)*(k.factorial:ℝ)*(4:ℝ)^k*Ä (2*(k:ℝ)*o2*((w:ℝ)/HJ))=(64*(1+((k:ℝ)*Real.log (2*Ϯ))^2))*((k.factorial:ℝ)*(4:ℝ)^k)*Ä (2*(k:ℝ)*o2*((w:ℝ)/HJ)):=by ring
  _≤Ä ((1/100:ℝ)*Real.log X)*Ä ((1/20:ℝ)*Real.log X)*Ä ((1/3:ℝ)*Real.log X+Ê (Real.log X)):=by gcongr
  _=Ä ((1/100+1/20+1/3:ℝ)*Real.log X+Ê (Real.log X)):=by simp only[←ϻ];congr 1;ring
  _≤Ä ((40/100:ℝ)*Real.log X):=Ő.2 (by linarith only[fe,vO,vQ,gL])
  _=X^(40/100:ℝ):=by rw[ů bk,Ľ]
 have Jz:(IJ.card:ℝ)≤X^(8/100:ℝ):=by
  have h1:IJ.card≤⌊HJ*Real.log (Qj J)⌋₊+1:=by simp only[IJ,ŀ];omega
  have Ce:(J:ℝ)≤Ê (Real.log X):=(dL.2 (Ã.1 (Á.1 pF).1).2).trans (ŋ (Ψ _));have Nx:HJ≤Real.log X*Ä (Ê (Real.log X)):=by
   simp only[HJ];have IH:(1:ℝ)≤Real.log aP^(1/3:ℝ):=eD (by linarith) (by norm_num);have Q':am^(1/12:ℝ)≤am:=by have:=Ø (x:=am) (by linarith[æ (10000:ℝ)]) (by norm_num:(1/12:ℝ)≤1);simpa using this
   calc(J:ℝ)^2*am^(1/12:ℝ)/Real.log aP^(1/3:ℝ)≤(J:ℝ)^2*am^(1/12:ℝ):=p3 (by positivity) IH
   _≤(Ê (Real.log X))^2*am:=by gcongr
   _=Real.log X*am:=by rw[dZ Ī.le]
   _≤Real.log X*Ä (Ê (Real.log X)):=by gcongr;exact Jj.trans A3
  have r_:Real.log (Qj J)≤Ê (Real.log X):=by
   rw[←ķ (Ê (Real.log X))];have pC:0<Qj J:=by
    by_cases h1:J=1;·rw[h1];simp[Qj];exact O4
    ·simp[Qj,h1,ö]
   exact é pC x8
  have qN:(⌊HJ*Real.log (Qj J)⌋₊:ℝ)+1≤2*(Real.log X)^2*Ä (Ê (Real.log X)):=by
   have zv:Ê (Real.log X)≤Real.log X:=by rw[dY Ī.le];nlinarith only[æ (10000:ℝ),ϵ,Ī]
   have h1:(⌊HJ*Real.log (Qj J)⌋₊:ℝ)≤HJ*Ê (Real.log X):=by
    by_cases gA:0≤HJ*Real.log (Qj J);·exact(ŋ gA).trans (Ç r_ ho.le)
    ·rw[vt (RM gA),ce];positivity
   have h2:HJ*Ê (Real.log X)≤(Real.log X)^2*Ä (Ê (Real.log X)):=by
    calc HJ*Ê (Real.log X)≤(Real.log X*Ä (Ê (Real.log X)))*Real.log X:=by gcongr
    _=(Real.log X)^2*Ä (Ê (Real.log X)):=by ring
   have h3:(1:ℝ)≤(Real.log X)^2*Ä (Ê (Real.log X)):=by
    have:(1:ℝ)≤Real.log X:=by linarith only[æ (10000:ℝ),ϵ,Ī]
    have:(1:ℝ)≤Ä (Ê (Real.log X)):=Real.one_le_exp (Ψ _);nlinarith
   linarith only[h1,h2,h3]
  have QX:2*(Real.log X)^2*Ä (Ê (Real.log X))≤X^(8/100:ℝ):=by
   rw[ů bk,Ľ (Real.log X)];have GY:Ê (Real.log X)≤(4/100:ℝ)*Real.log X:=by
    rw[dY (by positivity)];have:(10000:ℝ)≤Real.log X:=by linarith only[æ (10000:ℝ),ϵ]
    nlinarith only[this,Ī]
   have Pl:2*(Real.log X)^2≤Ä ((4/100:ℝ)*Real.log X):=by
    have eM:=gB (by positivity:(0:ℝ)≤(4/100:ℝ)*Real.log X) 4;simp[aY,q_]at eM;have cf:(10^6:ℝ)≤Real.log X:=by
     have Cn:(2:ℝ)≤Ä 1:=by linarith only[æ (1:ℝ)]
     have h6:(10^6:ℝ)≤Ä 10000:=by
      calc(10^6:ℝ)≤(2:ℝ)^20:=by norm_num
      _≤(2:ℝ)^10000:=Β (by norm_num) (by norm_num)
      _≤(Ä 1)^10000:=Þ (by norm_num) Cn 10000
      _=Ä 10000:=by rw[←ϲ];norm_num
     linarith only[ϵ,h6]
    nlinarith only[ĝ (Real.log X),eM,cf]
   calc 2*(Real.log X)^2*Ä (Ê (Real.log X))≤Ä ((4/100:ℝ)*Real.log X)*Ä ((4/100:ℝ)*Real.log X):=by gcongr
   _=Ä ((8/100:ℝ)*Real.log X):=by rw[←ϻ];congr 1;ring
  exact((dL.2 h1).trans (by push_cast;exact qN)).trans QX
 calc(Ĥ.card:ℝ)≤((IJ.biUnion ib).card:ℝ):=by exact_mod_cast Ĝ ED
 _≤∑w∈IJ,((ib w).card:ℝ):=by exact_mod_cast ip
 _≤∑_w∈IJ,X^(40/100:ℝ):=Í Gz
 _=(IJ.card:ℝ)*X^(40/100:ℝ):=by rw[Ę,ŗ]
 _≤X^(8/100:ℝ)*X^(40/100:ℝ):=by gcongr
 _=1*X^(48/100:ℝ):=by rw[Ċ,←Ŋ bk];norm_num
def ĺ(Z x:ℝ):ℝ:=if|x-3*Z/2|≤Z then 2*(1-((x-3*Z/2)/Z)^2)^2 else 0
def fk(Z x:ℝ):ℝ:=if|x-3*Z/2|≤Z then-(8/Z)*((x-3*Z/2)/Z)*(1-((x-3*Z/2)/Z)^2)else 0
def hV(Z x:ℝ):ℝ:=if|x-3*Z/2|≤Z then(8/Z^2)*(3*((x-3*Z/2)/Z)^2-1)else 0
lemma cX(Z x:ℝ):0≤ĺ Z x:=by unfold ĺ;split_ifs<;>positivity
lemma eR(Z x:ℝ):ĺ Z x≤2:=by
 unfold ĺ;split_ifs with h
 ·have hu:((x-3*Z/2)/Z)^2≤1:=by
   by_cases hZ:Z=0;·simp[hZ]
   ·have e9:0<Z:=by have:0≤Z:=Ĉ (ź _) h;exact bn this (Ne.symm hZ)
    rw[sq_le_one_iff_abs_le_one,bB,Į e9,ό e9];exact h
  have h1:0≤1-((x-3*Z/2)/Z)^2:=by linarith
  have h2:1-((x-3*Z/2)/Z)^2≤1:=by linarith[ĝ ((x-3*Z/2)/Z)]
  nlinarith
 ·norm_num
lemma mg{Z x:ℝ}(hZ:0<Z)(pY:Z≤x)(rd:x≤2*Z):1≤ĺ Z x:=by
 have uY:|x-3*Z/2|≤Z/2:=b4.2 ⟨by linarith,by linarith⟩;have al:|x-3*Z/2|≤Z:=by linarith
 unfold ĺ;rw[ĉ al];have hu:((x-3*Z/2)/Z)^2≤1/4:=by
  have h1:|(x-3*Z/2)/Z|≤1/2:=by rw[bB,Į hZ,ĩ hZ];linarith
  have h2:|(x-3*Z/2)/Z|^2≤(1/2:ℝ)^2:=Þ (ź _) h1 2;rw[lG]at h2;norm_num at h2;exact h2
 nlinarith
lemma dE{Z x:ℝ}(hx:x<Z/2):ĺ Z x=0:=by unfold ĺ;rw[ø];intro h;rw[b4]at h;linarith
lemma dF{Z x:ℝ}(hx:5*Z/2<x):ĺ Z x=0:=by unfold ĺ;rw[ø];intro h;rw[b4]at h;linarith
lemma dX{Z:ℝ}(hZ:0<Z)(x:ℝ):|fk Z x|≤8/Z:=by
 unfold fk;split_ifs with h
 ·have hu:|(x-3*Z/2)/Z|≤1:=by rw[bB,Į hZ,ό hZ];exact h
  have vU:((x-3*Z/2)/Z)^2≤1:=by rw[←lG];nlinarith[ź ((x-3*Z/2)/Z)]
  rw[a7,a7,Gd,Į (by positivity:0<8/Z),ă (by linarith:0≤1-((x-3*Z/2)/Z)^2)];have h1:|(x-3*Z/2)/Z| *(1-((x-3*Z/2)/Z)^2)≤1:=by
   have:1-((x-3*Z/2)/Z)^2≤1:=by linarith[ĝ ((x-3*Z/2)/Z)]
   nlinarith[ź ((x-3*Z/2)/Z)]
  have:8/Z*|(x-3*Z/2)/Z| *(1-((x-3*Z/2)/Z)^2)=(8/Z)*(|(x-3*Z/2)/Z| *(1-((x-3*Z/2)/Z)^2)):=by ring
  rw[this];nlinarith[show(0:ℝ)<8/Z by positivity]
 ·rw[oo];positivity
lemma hO{Z:ℝ}(hZ:0<Z)(x:ℝ):|hV Z x|≤24/Z^2:=by
 unfold hV;split_ifs with h
 ·have hu:|(x-3*Z/2)/Z|≤1:=by rw[bB,Į hZ,ό hZ];exact h
  have vU:((x-3*Z/2)/Z)^2≤1:=by rw[←lG];nlinarith[ź ((x-3*Z/2)/Z)]
  rw[a7,Į (by positivity:0<8/Z^2)];have h1:|3*((x-3*Z/2)/Z)^2-1|≤3:=by rw[b4];constructor<;>nlinarith[ĝ ((x-3*Z/2)/Z)]
  calc 8/Z^2*|3*((x-3*Z/2)/Z)^2-1|≤8/Z^2*3:=Ç h1 (by positivity)
  _=24/Z^2:=by ring
 ·rw[oo];positivity
lemma j8(I J:ĥ ℕ)(JA:I⊆J)(q5:∀m∈J,0< m)(b:ℕ→ℂ)(w:ℕ→ℝ)(f6:∀m∈J,0≤w m)(rJ:∀m∈I,1≤w m)(Ĥ:ĥ ℝ)(K:ℝ)(hK:0≤K)(sa:∀ć∈Ĥ,∑ě∈Ĥ,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖≤K):∑t∈Ĥ,‖∑m∈I,b m*(m:ℂ)^(-(1+Â*t))‖^2≤K*∑m∈I,‖b m‖^2/(m:ℝ)^2:=by
 let D:ℝ→ℂ:=fun t=>∑m∈I,b m*(m:ℂ)^(-(1+Â*t));set S:ℝ:=∑t∈Ĥ,‖D t‖^2;have x7:0≤S:=ą fun _ _=>ĝ _;by_cases hS0:S=0;·rw[hS0];exact aQ hK (ą fun _ _=>by positivity)
 have EW:0<S:=bn x7 (Ne.symm hS0);have qQ:∀(m:ℕ),0< m→∀t:ℝ,(m:ℂ)^(-(1+Â*t))=(m:ℂ)⁻¹*(m:ℂ)^(-Â*t):=by
  intro m hm t;have mc:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  rw[Ė mc,Ė mc];have:Ϲ (m:ℂ)*-(1+Â*t)=-Ϲ (m:ℂ)+Ϲ (m:ℂ)*(-Â*t):=by ring
  rw[this,Ř,vy,Complex.exp_log mc]
 have Jh:(S:ℂ)=∑m∈I,(b m*(m:ℂ)⁻¹)*∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t):=by
  have h1:(S:ℂ)=∑t∈Ĥ,ó ℂ (D t)*D t:=by simp only[S,fK];refine Å rfl fun t _=>?_;rw[Ľ,bf,bP]
  rw[h1];have h2:∑t∈Ĥ,ó ℂ (D t)*D t=∑t∈Ĥ,∑m∈I,(b m*(m:ℂ)⁻¹)*(ó ℂ (D t)*(m:ℂ)^(-Â*t)):=by refine Å rfl fun t _=>?_;simp only[D,Ü];refine Å rfl fun m hm=>?_;rw[qQ m (q5 m (JA hm)) t];ring
  rw[h2,đ];refine Å rfl fun m _=>(Ü ..).symm
 have ND:S^2≤(∑m∈I,‖b m‖^2/(m:ℝ)^2)*(∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2):=by
  have AZ:S≤∑m∈I,(‖b m‖/(m:ℝ))*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖:=by
   have h1:S=‖(S:ℂ)‖:=by rw[á,ã x7]
   rw[h1,Jh];refine(Ħ ..).trans (Í fun m hm=>?_);rw[ç,ç,eU,Η,ϒ]
  have f7:=(Þ x7 AZ 2).trans (bv I (fun m=>‖b m‖/(m:ℝ)) (fun m=>‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖));have h1:∑m∈I,(‖b m‖/(m:ℝ))^2=∑m∈I,‖b m‖^2/(m:ℝ)^2:=Å rfl fun m _=>ok _ _ 2;have h2:∑m∈I,‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2≤∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2:=by
   calc∑m∈I,‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2≤∑m∈I,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2:=Í fun m hm=>by have h:=rJ m hm;nlinarith[ĝ ‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖]
   _≤∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2:=Ð JA fun m hm _=>aQ (f6 m hm) (ĝ _)
  rw[h1]at f7;exact f7.trans (Ç h2 (ą fun _ _=>by positivity))
 have g_:∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2≤K*S:=by
  have yj:((∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2:ℝ):ℂ)=∑ć∈Ĥ,∑ě∈Ĥ,ó ℂ (D ć)*D ě*∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě)):=by
   push_cast;have a':∀m∈J,(w m:ℂ)*(‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖:ℂ)^2=∑ć∈Ĥ,∑ě∈Ĥ,ó ℂ (D ć)*D ě*((w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))):=by
    intro m hm;have mc:(0:ℝ)<(m:ℝ):=by exact_mod_cast q5 m hm
    have uG:(m:ℂ)≠0:=by exact_mod_cast mc.ne'
    rw[←bf,gR,ŧ];simp_rw[Ü];refine Å rfl fun ć _=>Å rfl fun ě _=>?_;rw[ť,Bz,RingHom.id_apply];have qS:ó ℂ ((m:ℂ)^(-Â*ě))=(m:ℂ)^(Â*ě):=by
     have xg:ó ℂ (Ϲ (m:ℂ))=Ϲ (m:ℂ):=by rw[←ĕ,←ύ mc.le,ϟ]
     rw[Ė uG,Ė uG,←cx];congr 1;simp[xg]
    have uE:(m:ℂ)^(-Â*ć)*(m:ℂ)^(Â*ě)=(m:ℂ)^(-Â*(ć-ě)):=by rw[←vl _ _ uG];congr 1;push_cast;ring
    rw[qS];calc(w m:ℂ)*(ó ℂ (D ć)*(m:ℂ)^(-Â*ć)*(D ě*(m:ℂ)^(Â*ě)))=ó ℂ (D ć)*D ě*((w m:ℂ)*((m:ℂ)^(-Â*ć)*(m:ℂ)^(Â*ě))):=by ring
    _=ó ℂ (D ć)*D ě*((w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))):=by rw[uE]
   rw[Å rfl a',đ];refine Å rfl fun ć _=>?_;rw[đ];refine Å rfl fun ě _=>(Ü ..).symm
  have gA:0≤∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2:=ą fun m hm=>aQ (f6 m hm) (ĝ _);have er:∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2≤∑ć∈Ĥ,∑ě∈Ĥ,((‖D ć‖^2+‖D ě‖^2)/2)*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖:=by
   have h1:∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2=‖((∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2:ℝ):ℂ)‖:=by rw[á,ã gA]
   rw[h1,yj];refine(Ħ ..).trans (Í fun ć _=>(Ħ ..).trans (Í fun ě _=>?_));rw[ç,ç,vs];have QR:‖D ć‖*‖D ě‖≤(‖D ć‖^2+‖D ě‖^2)/2:=by nlinarith[ĝ (‖D ć‖-‖D ě‖)]
   exact Ë QR (ô _)
  have o6:∀ć ě:ℝ,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖=‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ě-ć))‖:=by
   intro ć ě;rw[←vs (∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))),gR];congr 1;refine Å rfl fun m hm=>?_;have mc:(0:ℝ)<(m:ℝ):=by exact_mod_cast q5 m hm
   have uG:(m:ℂ)≠0:=by exact_mod_cast mc.ne'
   have xg:ó ℂ (Ϲ (m:ℂ))=Ϲ (m:ℂ):=by rw[←ĕ,←ύ mc.le,ϟ]
   rw[ť,ϟ,Ė uG,Ė uG,←cx];congr 1;congr 1;simp[xg];ring
  have aI:∑ć∈Ĥ,∑ě∈Ĥ,((‖D ć‖^2+‖D ě‖^2)/2)*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖=∑ć∈Ĥ,‖D ć‖^2*∑ě∈Ĥ,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖:=by
   have h1:∀ć ě:ℝ,((‖D ć‖^2+‖D ě‖^2)/2)*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖=(1/2)*(‖D ć‖^2*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖)+(1/2)*(‖D ě‖^2*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ě-ć))‖):=by intro ć ě;rw[o6 ě ć];ring
   simp_rw[h1,ā];have ku:∑ć∈Ĥ,∑ě∈Ĥ,(1/2)*(‖D ě‖^2*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ě-ć))‖)=∑ć∈Ĥ,∑ě∈Ĥ,(1/2)*(‖D ć‖^2*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖):=đ;rw[ku,←ā];refine Å rfl fun ć _=>?_;rw[←ā,Ü];refine Å rfl fun ě _=>by ring
  calc∑m∈J,w m*‖∑t∈Ĥ,ó ℂ (D t)*(m:ℂ)^(-Â*t)‖^2≤∑ć∈Ĥ,‖D ć‖^2*∑ě∈Ĥ,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖:=by rwa[aI]at er
  _≤∑ć∈Ĥ,‖D ć‖^2*K:=Í fun ć fv=>Ç (sa ć fv) (ĝ _)
  _=K*S:=by rw[←ŧ,Ľ]
 have Jg:S*S≤S*(K*∑m∈I,‖b m‖^2/(m:ℝ)^2):=by have h1:=ND.trans (Ç g_ (ą fun _ _=>by positivity));linarith[sq S]
 exact yT Jg EW
lemma gF{a b d:ℝ}(dp:a≤b)(hd:0<d){w w' Φ Ŝ Ű:ℝ→ℝ}(vR:∀x∈å a b,è w (w' x) x)(ot:∀x∈å a b,è Φ (Ŝ x) x)(rE:∀x∈å a b,è Ŝ (Ű x) x)(mu:Ą w (å a b))(vS:Ą w' (å a b))(ov:Ą Ŝ (å a b))(rF:Ą Ű (å a b))(b6:∀x∈å a b,d≤|Ŝ x|)(Kl:w a=0)(Kk:w b=0):∫x in a..b,(w x:ℂ)*Æ (-Â*Φ x)=-Â*∫x in a..b,(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x)):=by
 have ϩ:∀x∈å a b,Ŝ x≠0:=fun x hx h0=>by have:=b6 x hx;rw[h0,oo]at this;linarith
 let u:ℝ→ℂ:=fun x=>Â*((w x/Ŝ x:ℝ):ℂ)*Æ (-Â*Φ x);have vT:∀x∈å a b,è u ((w x:ℂ)*Æ (-Â*Φ x)+Â*(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))) x:=by
  intro x hx;have hq:è (fun t=>w t/Ŝ t) ((w' x*Ŝ x-w x*Ű x)/Ŝ x^2) x:=(vR x hx).div (rE x hx) (ϩ x hx);have oB:(w' x*Ŝ x-w x*Ű x)/Ŝ x^2=w' x/Ŝ x-w x*Ű x/Ŝ x^2:=by have:=ϩ x hx;field_simp
  rw[oB]at hq;have h1:è (fun t=>Â*((w t/Ŝ t:ℝ):ℂ)) (Â*(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ))) x:=(hq.ofReal_comp).const_mul Â;have h2:è (fun t=>Æ (-Â*Φ t)) (Æ (-Â*Φ x)*(-Â*Ŝ x)) x:=by have xW:è (fun t=>-Â*(Φ t:ℂ)) (-Â*(Ŝ x:ℂ)) x:=((ot x hx).ofReal_comp).const_mul (-Â);exact xW.cexp
  have jJ:=h1.mul h2;refine jJ.congr_deriv ?_;have DM:(Ŝ x:ℂ)≠0:=pU.2 (ϩ x hx);have Nv:Â*Â=-1:=vz;push_cast;have a':Â*((w x:ℂ)/(Ŝ x:ℂ))*(Æ (-Â*↑(Φ x))*(-Â*(Ŝ x:ℂ)))=(w x:ℂ)*Æ (-Â*↑(Φ x)):=by
   calc Â*((w x:ℂ)/(Ŝ x:ℂ))*(Æ (-Â*↑(Φ x))*(-Â*(Ŝ x:ℂ)))=(w x:ℂ)*Æ (-Â*↑(Φ x))*(-(Â*Â))*((Ŝ x:ℂ)/(Ŝ x:ℂ)):=by ring
   _=(w x:ℂ)*Æ (-Â*↑(Φ x)):=by rw[Nv,NZ DM];ring
  rw[a'];ring
 have vC:Ą Φ (å a b):=fun x hx=>(ot x hx).continuousAt.continuousWithinAt;have oK:Ą (fun x=>Æ (-Â*Φ x)) (å a b):=(ζ.mul (Ģ.comp_continuousOn vC)).cexp;have yN:Ĵ (fun x=>(w x:ℂ)*Æ (-Â*Φ x)) î a b:=((Ģ.comp_continuousOn mu).mul oK).intervalIntegrable;have us:Ą (fun x=>((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)) (å a b):=by refine Ģ.comp_continuousOn ?_;exact(vS.div ov ϩ).sub ((mu.mul rF).div (ov.pow 2) (fun x hx=>a9 2 (ϩ x hx)))
 have B7:Ĵ (fun x=>Â*(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))) î a b:=(ζ.mul (us.mul oK)).intervalIntegrable;have pp:=Ď vT (yN.add B7);have PW:u a=0:=by simp[u,Kl]
 have PV:u b=0:=by simp[u,Kk]
 rw[PW,PV,jz,ϣ yN B7,ş]at pp;linear_combination pp
lemma g3{a b d M₀ M₁ M₂ L₂ L₃:ℝ}(dp:a≤b)(hd:0<d)(l1:0≤M₀)(oR:0≤M₁)(Jm:0≤M₂)(O7:0≤L₂)(O6:0≤L₃){w w' w'' Φ Ŝ Ű e3:ℝ→ℝ}(n0:∀x∈å a b,è w (w' x) x)(BJ:∀x∈å a b,è w' (w'' x) x)(gH:∀x∈å a b,è Φ (Ŝ x) x)(b1:∀x∈å a b,è Ŝ (Ű x) x)(ms:∀x∈å a b,è Ű (e3 x) x)(CW:Ą w'' (å a b))(vF:Ą e3 (å a b))(b6:∀x∈å a b,d≤|Ŝ x|)(iZ:∀x∈å a b,|w x|≤M₀)(lw:∀x∈å a b,|w' x|≤M₁)(E_:∀x∈å a b,|w'' x|≤M₂)(nA:∀x∈å a b,|Ű x|≤L₂)(Fa:∀x∈å a b,|e3 x|≤L₃)(Kl:w a=0)(Kk:w b=0)(Ld:w' a=0)(Lc:w' b=0):‖∫x in a..b,(w x:ℂ)*Æ (-Â*Φ x)‖≤((b-a)/d^2)*(M₂+3*M₁*L₂/d+M₀*L₃/d+3*M₀*L₂^2/d^2):=by
 have qe:Ą w (å a b):=fun x hx=>(n0 x hx).continuousAt.continuousWithinAt;have mX:Ą w' (å a b):=fun x hx=>(BJ x hx).continuousAt.continuousWithinAt;have dA:Ą Ŝ (å a b):=fun x hx=>(b1 x hx).continuousAt.continuousWithinAt;have b7:Ą Ű (å a b):=fun x hx=>(ms x hx).continuousAt.continuousWithinAt;have ϩ:∀x∈å a b,Ŝ x≠0:=fun x hx h0=>by have:=b6 x hx;rw[h0,oo]at this;linarith
 have jX:=gF dp hd n0 gH b1 qe mX dA b7 b6 Kl Kk;let ψ:ℝ→ℝ:=fun x=>w' x/Ŝ x-w x*Ű x/Ŝ x^2;let vm:ℝ→ℝ:=fun x=>w'' x/Ŝ x-2*w' x*Ű x/Ŝ x^2-w x*e3 x/Ŝ x^2+2*w x*Ű x^2/Ŝ x^3;have BH:∀x∈å a b,è ψ (vm x) x:=by
  intro x hx;have bQ:=ϩ x hx;have h1:è (fun t=>w' t/Ŝ t) ((w'' x*Ŝ x-w' x*Ű x)/Ŝ x^2) x:=(BJ x hx).div (b1 x hx) bQ;have h2:è (fun t=>w t*Ű t/Ŝ t^2) (((w' x*Ű x+w x*e3 x)*Ŝ x^2-(w x*Ű x)*(2*Ŝ x^1*Ű x))/(Ŝ x^2)^2) x:=by
   have zP:è (fun t=>w t*Ű t) (w' x*Ű x+w x*e3 x) x:=(n0 x hx).mul (ms x hx);have ps:è (fun t=>Ŝ t^2) (2*Ŝ x^1*Ű x) x:=by simpa using(b1 x hx).fun_pow 2
   exact zP.div ps (a9 2 bQ)
  refine(h1.sub h2).congr_deriv ?_;simp only[vm];field_simp[bQ];ring
 have Gi:Ą ψ (å a b):=fun x hx=>(BH x hx).continuousAt.continuousWithinAt;have CE:Ą vm (å a b):=by refine(((CW.div dA ϩ).sub (((ζ.mul mX).mul b7).div (dA.pow 2) (fun x hx=>a9 2 (ϩ x hx)))).sub ((qe.mul vF).div (dA.pow 2) (fun x hx=>a9 2 (ϩ x hx)))).add (((ζ.mul qe).mul (b7.pow 2)).div (dA.pow 3) (fun x hx=>a9 3 (ϩ x hx)))
 have KY:ψ a=0:=by simp[ψ,Kl,Ld]
 have KX:ψ b=0:=by simp[ψ,Kk,Lc]
 have rR:=gF dp hd BH gH b1 Gi CE dA b7 b6 KY KX;rw[jX,rR,ç,og,dH,Ċ,ç,og,dH,Ċ];have th:∀x∈RS a b,‖((vm x/Ŝ x-ψ x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x)‖≤(M₂+3*M₁*L₂/d+M₀*L₃/d+3*M₀*L₂^2/d^2)/d^2:=by
  intro x hx;have l':x∈å a b:=ro (by rwa[bL dp]at hx)|>fun h=>by rwa[Ē dp]
  have e8:‖Æ (-Â*Φ x)‖=1:=by
   have:-Â*(Φ x:ℂ)=↑(-Φ x)*Â:=by push_cast;ring
   rw[this,Ĩ]
  rw[ç,e8,ž,á,Ω];have vE:=b6 x l';have K4:0< |Ŝ x|:=ä hd vE;have Oa:=iZ x l';have Km:=lw x l';have Lb:=E_ x l';have Jt:=nA x l';have Nr:=Fa x l';have bQ:=ϩ x l';have In:vm x/Ŝ x-ψ x*Ű x/Ŝ x^2=w'' x/Ŝ x^2-3*(w' x*Ű x)/Ŝ x^3-w x*e3 x/Ŝ x^3+3*(w x*Ű x^2)/Ŝ x^4:=by simp only[ψ,vm];field_simp[bQ];ring
  rw[In];have yO:|w'' x/Ŝ x^2|≤M₂/d^2:=by rw[bB,rm];exact az Jm Lb (av hd) (Þ hd.le vE 2)
  have F1:|3*(w' x*Ű x)/Ŝ x^3|≤3*M₁*L₂/d^3:=by rw[bB,a7,a7,ă (by norm_num:(0:ℝ)≤3),rm];exact az (by positivity) (by rw[ř];exact Ç (Ź Km Jt (ź _) oR) (by norm_num)) (ű hd 3) (Þ hd.le vE 3)
  have QQ:|w x*e3 x/Ŝ x^3|≤M₀*L₃/d^3:=by rw[bB,a7,rm];exact az (by positivity) (Ź Oa Nr (ź _) l1) (ű hd 3) (Þ hd.le vE 3)
  have QP:|3*(w x*Ű x^2)/Ŝ x^4|≤3*M₀*L₂^2/d^4:=by rw[bB,a7,a7,ă (by norm_num:(0:ℝ)≤3),rm,rm];have f7:|Ű x|^2≤L₂^2:=Þ (ź _) Jt 2;exact az (by positivity) (by rw[ř];exact Ç (Ź Oa f7 (ĝ _) l1) (by norm_num)) (ű hd 4) (Þ hd.le vE 4)
  have gJ:|w'' x/Ŝ x^2-3*(w' x*Ű x)/Ŝ x^3-w x*e3 x/Ŝ x^3+3*(w x*Ű x^2)/Ŝ x^4|≤|w'' x/Ŝ x^2|+|3*(w' x*Ű x)/Ŝ x^3|+|w x*e3 x/Ŝ x^3|+|3*(w x*Ű x^2)/Ŝ x^4|:=by have h1:=abs_add_le (w'' x/Ŝ x^2-3*(w' x*Ű x)/Ŝ x^3-w x*e3 x/Ŝ x^3) (3*(w x*Ű x^2)/Ŝ x^4);have h2:=yw (w'' x/Ŝ x^2-3*(w' x*Ű x)/Ŝ x^3) (w x*e3 x/Ŝ x^3);have h3:=yw (w'' x/Ŝ x^2) (3*(w' x*Ű x)/Ŝ x^3);linarith
  have KE:M₂/d^2+3*M₁*L₂/d^3+M₀*L₃/d^3+3*M₀*L₂^2/d^4=(M₂+3*M₁*L₂/d+M₀*L₃/d+3*M₀*L₂^2/d^2)/d^2:=by field_simp[hd.ne']
  linarith
 have lt:=aj th;rw[ă (bl.2 dp)]at lt;calc _≤(M₂+3*M₁*L₂/d+M₀*L₃/d+3*M₀*L₂^2/d^2)/d^2*(b-a):=lt
 _=((b-a)/d^2)*(M₂+3*M₁*L₂/d+M₀*L₃/d+3*M₀*L₂^2/d^2):=by ring
lemma cO{c d δ M₀ M₁:ℝ}(I0:c≤d)(yK:0<δ)(l1:0≤M₀)(oR:0≤M₁){w w' Φ Ŝ Ű:ℝ→ℝ}(n0:∀x∈å c d,è w (w' x) x)(gH:∀x∈å c d,è Φ (Ŝ x) x)(b1:∀x∈å c d,è Ŝ (Ű x) x)(mX:Ą w' (å c d))(b7:Ą Ű (å c d))(qd:∀x∈å c d,0≤Ű x)(b6:∀x∈å c d,δ≤|Ŝ x|)(iZ:∀x∈å c d,|w x|≤M₀)(lw:∀x∈å c d,|w' x|≤M₁):‖∫x in c..d,(w x:ℂ)*Æ (-Â*Φ x)‖≤(4*M₀+M₁*(d-c))/δ:=by
 have qe:Ą w (å c d):=fun x hx=>(n0 x hx).continuousAt.continuousWithinAt;have vD:Ą Φ (å c d):=fun x hx=>(gH x hx).continuousAt.continuousWithinAt;have dA:Ą Ŝ (å c d):=fun x hx=>(b1 x hx).continuousAt.continuousWithinAt;have ϩ:∀x∈å c d,Ŝ x≠0:=fun x hx h0=>by have:=b6 x hx;rw[h0,oo]at this;linarith
 let u:ℝ→ℂ:=fun x=>Â*((w x/Ŝ x:ℝ):ℂ)*Æ (-Â*Φ x);have Lj:∀x∈å c d,è u ((w x:ℂ)*Æ (-Â*Φ x)+Â*(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))) x:=by
  intro x hx;have hq:è (fun t=>w t/Ŝ t) (w' x/Ŝ x-w x*Ű x/Ŝ x^2) x:=by refine((n0 x hx).div (b1 x hx) (ϩ x hx)).congr_deriv ?_;rw[F8,sq,mul_div_mul_right _ _ (ϩ x hx)]
  have h1:=(hq.ofReal_comp).const_mul Â;have h2:è (fun t=>Æ (-Â*Φ t)) (Æ (-Â*Φ x)*(-Â*Ŝ x)) x:=(((gH x hx).ofReal_comp).const_mul (-Â)).cexp;refine(h1.mul h2).congr_deriv ?_;have DM:(Ŝ x:ℂ)≠0:=pU.2 (ϩ x hx);have Nv:Â*Â=-1:=vz;push_cast;have a':Â*((w x:ℂ)/(Ŝ x:ℂ))*(Æ (-Â*↑(Φ x))*(-Â*(Ŝ x:ℂ)))=(w x:ℂ)*Æ (-Â*↑(Φ x)):=by
   calc Â*((w x:ℂ)/(Ŝ x:ℂ))*(Æ (-Â*↑(Φ x))*(-Â*(Ŝ x:ℂ)))=(w x:ℂ)*Æ (-Â*↑(Φ x))*(-(Â*Â))*((Ŝ x:ℂ)/(Ŝ x:ℂ)):=by ring
   _=(w x:ℂ)*Æ (-Â*↑(Φ x)):=by rw[Nv,NZ DM];ring
  rw[a'];ring
 have nk:Ą (fun x=>Æ (-Â*Φ x)) (å c d):=(ζ.mul (Ģ.comp_continuousOn vD)).cexp;have yN:Ĵ (fun x=>(w x:ℂ)*Æ (-Â*Φ x)) î c d:=((Ģ.comp_continuousOn qe).mul nk).intervalIntegrable;have wD:Ą (fun x=>((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)) (å c d):=Ģ.comp_continuousOn ((mX.div dA ϩ).sub ((qe.mul b7).div (dA.pow 2) (fun x hx=>a9 2 (ϩ x hx))));have B7:Ĵ (fun x=>Â*(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))) î c d:=(ζ.mul (wD.mul nk)).intervalIntegrable;have pp:=Ď Lj (yN.add B7);rw[ϣ yN B7,ş]at pp;have ϭ:∫x in c..d,(w x:ℂ)*Æ (-Â*Φ x)=(u d-u c)-Â*∫x in c..d,(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x)):=by linear_combination pp
 rw[ϭ];have BK:∀x∈å c d,‖u x‖≤M₀/δ:=by
  intro x hx;have e8:‖Æ (-Â*Φ x)‖=1:=by
   have:-Â*(Φ x:ℂ)=↑(-Φ x)*Â:=by push_cast;ring
   rw[this,Ĩ]
  simp only[u,ç,dH,Ċ,e8,ž,á,Ω,bB];exact az l1 (iZ x hx) yK (b6 x hx)
 have I6:‖u d-u c‖≤2*M₀/δ:=by have h1:=BK d (yz);have h2:=BK c (yV);have:=bA (u d) (u c);linarith[show M₀/δ+M₀/δ=2*M₀/δ by ring]
 have Al:‖∫x in c..d,(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))‖≤(2*M₀+M₁*(d-c))/δ:=by
  have qC:‖∫x in c..d,(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))‖≤∫x in c..d,(M₁/δ+M₀*(Ű x/Ŝ x^2)):=by
   refine(aJ I0).trans ?_;refine ax I0 ((wD.mul nk).norm.intervalIntegrable) ((ζ.add (ζ.mul (b7.div (dA.pow 2) (fun x hx=>a9 2 (ϩ x hx))))).intervalIntegrable) fun x hx=>?_;have l':x∈å c d:=by rwa[Ē I0]
   have e8:‖Æ (-Â*Φ x)‖=1:=by
    have:-Â*(Φ x:ℂ)=↑(-Φ x)*Â:=by push_cast;ring
    rw[this,Ĩ]
   rw[ç,e8,ž,á,Ω];have h1:|w' x/Ŝ x|≤M₁/δ:=by rw[bB];exact az oR (lw x l') yK (b6 x l')
   have h2:|w x*Ű x/Ŝ x^2|≤M₀*(Ű x/Ŝ x^2):=by rw[bB,a7,ă (qd x l'),ă (ĝ (Ŝ x)),u_];exact Ë (iZ x l') (fF (qd x l') (ĝ _))
   linarith[yw (w' x/Ŝ x) (w x*Ű x/Ŝ x^2)]
  have Ii:∫x in c..d,Ű x/Ŝ x^2=1/Ŝ c-1/Ŝ d:=by
   have EC:∀x∈å c d,è (fun t=>-(1/Ŝ t)) (Ű x/Ŝ x^2) x:=by intro x hx;have h:è (fun t=>-(Ŝ t)⁻¹) (Ű x/Ŝ x^2) x:=(((b1 x hx).inv (ϩ x hx)).neg).congr_deriv (by ring);simpa[Ť]using h
   have h:=Ď EC ((b7.div (dA.pow 2) (fun x hx=>a9 2 (ϩ x hx))).intervalIntegrable);linarith
  have tx:1/Ŝ c-1/Ŝ d≤2/δ:=by
   have h1:|1/Ŝ c|≤1/δ:=by rw[bB,RQ];exact ï yK (b6 c yV)
   have h2:|1/Ŝ d|≤1/δ:=by rw[bB,RQ];exact ï yK (b6 d yz)
   linarith[(Bw _).trans (yw (1/Ŝ c) (1/Ŝ d)),show 1/δ+1/δ=2/δ by ring]
  have lf:∫x in c..d,(M₁/δ+M₀*(Ű x/Ŝ x^2))=(d-c)*(M₁/δ)+M₀*(1/Ŝ c-1/Ŝ d):=by have EG:Ą (fun x=>M₀*(Ű x/Ŝ x^2)) (å c d):=ζ.mul (b7.div (dA.pow 2) (fun x hx=>a9 2 (ϩ x hx)));rw[ϣ ţ EG.intervalIntegrable,Ņ,γ,ş,Ii]
  rw[lf]at qC;calc _≤(d-c)*(M₁/δ)+M₀*(2/δ):=qC.trans (by gcongr)
  _=(2*M₀+M₁*(d-c))/δ:=by ring
 calc‖(u d-u c)-Â*∫x in c..d,(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))‖≤‖u d-u c‖+‖Â*∫x in c..d,(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))‖:=bA _ _
 _=‖u d-u c‖+‖∫x in c..d,(((w' x/Ŝ x-w x*Ű x/Ŝ x^2:ℝ):ℂ)*Æ (-Â*Φ x))‖:=by rw[ç,dH,Ċ]
 _≤2*M₀/δ+(2*M₀+M₁*(d-c))/δ:=bK I6 Al
 _=(4*M₀+M₁*(d-c))/δ:=by ring
lemma iH{a b lam M₀ M₁:ℝ}(dp:a≤b)(qE:0<lam)(l1:0≤M₀)(oR:0≤M₁){w w' Φ Ŝ Ű:ℝ→ℝ}(n0:∀x∈å a b,è w (w' x) x)(gH:∀x∈å a b,è Φ (Ŝ x) x)(b1:∀x∈å a b,è Ŝ (Ű x) x)(mX:Ą w' (å a b))(b7:Ą Ű (å a b))(mW:∀x∈å a b,lam≤Ű x)(iZ:∀x∈å a b,|w x|≤M₀)(lw:∀x∈å a b,|w' x|≤M₁):‖∫x in a..b,(w x:ℂ)*Æ (-Â*Φ x)‖≤(10*M₀+2*M₁*(b-a))/Ê lam:=by
 have qe:Ą w (å a b):=fun x hx=>(n0 x hx).continuousAt.continuousWithinAt;have vD:Ą Φ (å a b):=fun x hx=>(gH x hx).continuousAt.continuousWithinAt;have dA:Ą Ŝ (å a b):=fun x hx=>(b1 x hx).continuousAt.continuousWithinAt;have g4:Ą Ŝ (ò a b):=by rwa[Ē dp]at dA
 have jf:∀u v,u∈ò a b→v∈ò a b→Ĵ (fun x=>(w x:ℂ)*Æ (-Â*Φ x)) î u v:=by
  intro u v hu hv;have ņ:å u v⊆å a b:=by rw[Ē dp];exact fN hu hv
  have nk:Ą (fun x=>Æ (-Â*Φ x)) (å u v):=(ζ.mul (Ģ.comp_continuousOn (vD.mono ņ))).cexp;exact ı (μ:=î) ((Ģ.comp_continuousOn (qe.mono ņ)).mul nk)
 have ou:∀x y,a≤x→x≤y→y≤b→lam*(y-x)≤Ŝ y-Ŝ x:=by
  intro x y OY nZ N8;have ņ:å x y⊆å a b:=by rw[Ē dp];exact fN ⟨OY,nZ.trans N8⟩ ⟨OY.trans nZ,N8⟩
  have pp:=Ď (fun t ht=>b1 t (ņ ht)) (ı (μ:=î) (b7.mono ņ));rw[←pp];have al:=ax nZ ţ (ı (μ:=î) (b7.mono ņ)) fun t ht=>mW t (ņ (by rwa[Ē nZ]));simpa[Ņ,γ,Ľ]using al
 set δ:ℝ:=Ê lam;have yK:0<δ:=dk.2 qE;set pJ:q9 ℝ:={x∈ò a b|-δ≤Ŝ x};set pI:q9 ℝ:={x∈ò a b|δ≤Ŝ x};set aZ:ℝ:=if pJ.Nonempty then N4 pJ else b;set ϳ:ℝ:=if pI.Nonempty then N4 pI else b;have bt:aZ∈ò a b:=by
  by_cases h:pJ.Nonempty;·simp only[aZ,ĉ h];exact⟨le_csInf h (fun x hx=>hx.1.1),lK ⟨a,fun x hx=>hx.1.1⟩ h.some_mem|>.trans h.some_mem.1.2⟩
  ·simp only[aZ,ø h];exact⟨dp,ň⟩
 have b8:ϳ∈ò a b:=by
  by_cases h:pI.Nonempty;·simp only[ϳ,ĉ h];exact⟨le_csInf h (fun x hx=>hx.1.1),lK ⟨a,fun x hx=>hx.1.1⟩ h.some_mem|>.trans h.some_mem.1.2⟩
  ·simp only[ϳ,ø h];exact⟨dp,ň⟩
 have zf:aZ≤ϳ:=by
  by_cases h2:pI.Nonempty;·have h1:pJ.Nonempty:=⟨h2.some,h2.some_mem.1,by linarith[h2.some_mem.2]⟩;simp only[aZ,ϳ,ĉ h1,ĉ h2];exact csInf_le_csInf ⟨a,fun x hx=>hx.1.1⟩ h2 (fun x hx=>⟨hx.1,by linarith[hx.2]⟩)
  ·simp only[ϳ,ø h2];exact bt.2
 have QM:‖∫x in a..aZ,(w x:ℂ)*Æ (-Â*Φ x)‖≤(4*M₀+M₁*(aZ-a))/δ:=by
  by_cases I8:a=aZ;·rw[I8,cY,jA,jz,ϕ,ϓ];positivity
  ·have AU:a<aZ:=bn bt.1 I8;have ņ:å a aZ⊆å a b:=by rw[Ē dp];exact fN ⟨ň,dp⟩ bt
   have pn:∀x∈å a aZ,δ≤|Ŝ x|:=by
    intro x hx;rw[Ē bt.1]at hx;have al:Ŝ x≤-δ:=by
     by_cases h1:pJ.Nonempty
     ·by_cases bD:x<aZ;·by_contra e7;push_neg at e7;simp only[aZ,ĉ h1]at bD;exact nH.2 bD (lK ⟨a,fun y hy=>hy.1.1⟩ ⟨⟨hx.1,hx.2.trans bt.2⟩,e7.le⟩)
      ·have ϭ:x=aZ:=le_antisymm hx.2 (sL.1 bD);by_contra e7;push_neg at e7;have fz:ia Ŝ (ò a b) x:=g4 x ⟨hx.1,hx.2.trans bt.2⟩;rcases bN.1 fz ((Ŝ x-(-δ))/2) (by linarith)with⟨r,hr,nw⟩;set y:=max a (x-r/2);have lc:y∈ò a b:=⟨Ě _ _,max_le dp (by linarith[hx.2.trans bt.2,hr])⟩;have s5:y<x:=max_lt (ϭ▸AU) (by linarith);have jW:dist y x<r:=by rw[cJ,ϛ (F7.2 s5)];linarith[ę a (x-r/2)]
       have j6:=nw lc jW;rw[cJ,yx]at j6;have N7:Ŝ y≤-δ:=by
        by_contra Gq;push_neg at Gq;have Gp:y<N4 pJ:=by simpa[ϭ,aZ,ĉ h1]using s5
        exact nH.2 Gp (lK ⟨a,fun z hz=>hz.1.1⟩ ⟨lc,Gq.le⟩)
       linarith
     ·by_contra e7;push_neg at e7;exact h1 ⟨x,⟨hx.1,hx.2.trans bt.2⟩,e7.le⟩
    rw[ϛ (by linarith)];linarith
   exact cO bt.1 yK l1 oR (fun x hx=>n0 x (ņ hx)) (fun x hx=>gH x (ņ hx)) (fun x hx=>b1 x (ņ hx)) (mX.mono ņ) (b7.mono ņ) (fun x hx=>Ĉ qE.le (mW x (ņ hx))) pn (fun x hx=>iZ x (ņ hx)) (fun x hx=>lw x (ņ hx))
 have QK:‖∫x in ϳ..b,(w x:ℂ)*Æ (-Â*Φ x)‖≤(4*M₀+M₁*(b-ϳ))/δ:=by
  by_cases CS:ϳ=b;·rw[CS,cY,jA,jz,ϕ,ϓ];positivity
  ·have Kj:ϳ<b:=bn b8.2 CS;have q7:pI.Nonempty:=by by_contra h;apply CS;simp[ϳ,ø h]
   have ņ:å ϳ b⊆å a b:=by rw[Ē dp];exact fN b8 ⟨dp,ň⟩
   have pn:∀x∈å ϳ b,δ≤|Ŝ x|:=by
    intro x hx;rw[Ē b8.2]at hx;have K3:δ≤Ŝ x:=by
     have Gm:δ≤Ŝ ϳ:=by
      by_contra bD;push_neg at bD;have fz:ia Ŝ (ò a b) ϳ:=g4 ϳ b8;rcases bN.1 fz ((δ-Ŝ ϳ)/2) (by linarith)with⟨r,hr,nw⟩;have Ir:∃y∈pI,y<ϳ+r:=by
       have Mg:N4 pI<N4 pI+r:=by linarith
       obtain⟨y,vK,vJ⟩:=yU q7 Mg;exact⟨y,vK,by simpa[ϳ,ĉ q7]using vJ⟩
      rcases Ir with⟨y,vK,vJ⟩;have rH:ϳ≤y:=by simp only[ϳ,ĉ q7];exact lK ⟨a,fun z hz=>hz.1.1⟩ vK
      have jW:dist y ϳ<r:=by rw[cJ,ă (bl.2 rH)];linarith
      have j6:=nw vK.1 jW;rw[cJ,yx]at j6;linarith[vK.2]
     have OK:=ou ϳ x b8.1 hx.1 hx.2;have:0≤lam*(x-ϳ):=aQ qE.le (bl.2 hx.1);linarith
    exact K3.trans (Bw _)
   exact cO b8.2 yK l1 oR (fun x hx=>n0 x (ņ hx)) (fun x hx=>gH x (ņ hx)) (fun x hx=>b1 x (ņ hx)) (mX.mono ņ) (b7.mono ņ) (fun x hx=>Ĉ qE.le (mW x (ņ hx))) pn (fun x hx=>iZ x (ņ hx)) (fun x hx=>lw x (ņ hx))
 have QL:‖∫x in aZ..ϳ,(w x:ℂ)*Æ (-Â*Φ x)‖≤2*M₀/δ:=by
  by_cases s7:aZ=ϳ;·rw[s7,cY,jA];positivity
  ·have s6:aZ<ϳ:=bn zf s7;have yn:pJ.Nonempty:=by by_contra h;simp only[aZ,ø h]at s6;linarith[b8.2]
   have N5:-δ≤Ŝ aZ:=by
    by_contra bD;push_neg at bD;have fz:ia Ŝ (ò a b) aZ:=g4 aZ bt;rcases bN.1 fz ((-δ-Ŝ aZ)/2) (by linarith)with⟨r,hr,nw⟩;obtain⟨y,vK,vJ⟩:=yU yn (by linarith:N4 pJ<N4 pJ+r);have rH:aZ≤y:=by simp only[aZ,ĉ yn];exact lK ⟨a,fun z hz=>hz.1.1⟩ vK
    have jW:dist y aZ<r:=by
     rw[cJ,ă (bl.2 rH)];have:y<aZ+r:=by simpa[aZ,ĉ yn]using vJ
     linarith
    have j6:=nw vK.1 jW;rw[cJ,yx]at j6;linarith[vK.2]
   have Gm:Ŝ ϳ≤δ:=by
    by_contra e7;push_neg at e7;have fz:ia Ŝ (ò a b) ϳ:=g4 ϳ b8;rcases bN.1 fz ((Ŝ ϳ-δ)/2) (by linarith)with⟨r,hr,nw⟩;set y:=max aZ (ϳ-r/2);have lc:y∈ò a b:=⟨Ĉ bt.1 (Ě _ _),max_le bt.2 (by linarith[b8.2,hr])⟩;have s5:y<ϳ:=max_lt s6 (by linarith);have jW:dist y ϳ<r:=by rw[cJ,ϛ (F7.2 s5)];linarith[ę aZ (ϳ-r/2)]
    have j6:=nw lc jW;rw[cJ,yx]at j6;have Gr:Ŝ y<δ:=by
     by_contra rH;push_neg at rH;have q7:pI.Nonempty:=⟨y,lc,rH⟩;have PL:ϳ≤y:=by simp only[ϳ,ĉ q7];exact lK ⟨a,fun z hz=>hz.1.1⟩ ⟨lc,rH⟩
     linarith
    linarith
   have ph:ϳ-aZ≤2*δ/lam:=by have hg:=ou aZ ϳ bt.1 zf b8.2;rw[Ţ qE];nlinarith
   have th:∀x∈RS aZ ϳ,‖(w x:ℂ)*Æ (-Â*Φ x)‖≤M₀:=by
    intro x hx;rw[bL zf]at hx;have l':x∈å a b:=by rw[Ē dp];exact⟨bt.1.trans hx.1.le,hx.2.trans b8.2⟩
    have e8:‖Æ (-Â*Φ x)‖=1:=by
     have:-Â*(Φ x:ℂ)=↑(-Φ x)*Â:=by push_cast;ring
     rw[this,Ĩ]
    rw[ç,e8,ž,á,Ω];exact iZ x l'
   have hb:=aj th;rw[ă (bl.2 zf)]at hb;have mx:2*δ/lam=2/δ:=by have f7:δ*δ=lam:=bV qE.le;field_simp[qE.ne',yK.ne'];nlinarith
   calc‖∫x in aZ..ϳ,(w x:ℂ)*Æ (-Â*Φ x)‖≤M₀*(ϳ-aZ):=hb
   _≤M₀*(2*δ/lam):=Ç ph l1
   _=2*M₀/δ:=by rw[mx];ring
 have aI:∫x in a..b,(w x:ℂ)*Æ (-Â*Φ x)=(∫x in a..aZ,(w x:ℂ)*Æ (-Â*Φ x))+(∫x in aZ..ϳ,(w x:ℂ)*Æ (-Â*Φ x))+(∫x in ϳ..b,(w x:ℂ)*Æ (-Â*Φ x)):=by rw[eh (jf a aZ ⟨ň,dp⟩ bt) (jf aZ ϳ bt b8),eh (jf a ϳ ⟨ň,dp⟩ b8) (jf ϳ b b8 ⟨dp,ň⟩)]
 rw[aI];have gJ:‖((∫x in a..aZ,(w x:ℂ)*Æ (-Â*Φ x))+(∫x in aZ..ϳ,(w x:ℂ)*Æ (-Â*Φ x)))+(∫x in ϳ..b,(w x:ℂ)*Æ (-Â*Φ x))‖≤‖∫x in a..aZ,(w x:ℂ)*Æ (-Â*Φ x)‖+‖∫x in aZ..ϳ,(w x:ℂ)*Æ (-Â*Φ x)‖+‖∫x in ϳ..b,(w x:ℂ)*Æ (-Â*Φ x)‖:=(ŷ _ _).trans (bK (ŷ _ _) ň);have GT:(aZ-a)+(b-ϳ)≤b-a:=by linarith
 have xP:(4*M₀+M₁*(aZ-a))/δ+2*M₀/δ+(4*M₀+M₁*(b-ϳ))/δ≤(10*M₀+2*M₁*(b-a))/δ:=by rw[←RP,←RP];apply ý _ yK.le;nlinarith[bl.2 dp]
 linarith
def ż(Z x:ℝ):ℝ:=2*(1-((x-3*Z/2)/Z)^2)^2
def Θ(Z x:ℝ):ℝ:=-(8/Z)*((x-3*Z/2)/Z)*(1-((x-3*Z/2)/Z)^2)
def ci(Z x:ℝ):ℝ:=(8/Z^2)*(3*((x-3*Z/2)/Z)^2-1)
lemma ba{Z x:ℝ}(pY:Z/2≤x)(rd:x≤5*Z/2):ĺ Z x=ż Z x:=by unfold ĺ ż;rw[ĉ (b4.2 ⟨by linarith,by linarith⟩)]
lemma di{Z:ℝ}(hZ:0<Z)(x:ℝ):è (ż Z) (Θ Z x) x:=by
 have hu:è (fun y:ℝ=>(y-3*Z/2)/Z) (1/Z) x:=by simpa using((ay x).sub_const (3*Z/2)).div_const Z
 have vU:è (fun y:ℝ=>1-((y-3*Z/2)/Z)^2) (-(2*((x-3*Z/2)/Z)*(1/Z))) x:=((dr x (1:ℝ)).sub (hu.fun_pow 2)).congr_deriv (by ring);have hp:è (ż Z) (2*(2*(1-((x-3*Z/2)/Z)^2)*(-(2*((x-3*Z/2)/Z)*(1/Z))))) x:=((vU.fun_pow 2).const_mul 2).congr_deriv (by ring);refine hp.congr_deriv ?_;unfold Θ;norm_num;field_simp[hZ.ne'];ring
lemma gs{Z:ℝ}(hZ:0<Z)(x:ℝ):è (Θ Z) (ci Z x) x:=by
 have hu:è (fun y:ℝ=>(y-3*Z/2)/Z) (1/Z) x:=by simpa using((ay x).sub_const (3*Z/2)).div_const Z
 have vU:è (fun y:ℝ=>1-((y-3*Z/2)/Z)^2) (-(2*((x-3*Z/2)/Z)*(1/Z))) x:=((dr x (1:ℝ)).sub (hu.fun_pow 2)).congr_deriv (by ring);have h1:è (fun y:ℝ=>-(8/Z)*((y-3*Z/2)/Z)) (-(8/Z)*(1/Z)) x:=hu.const_mul (-(8/Z));have hp:è (Θ Z) ((-(8/Z)*(1/Z))*(1-((x-3*Z/2)/Z)^2)+(-(8/Z)*((x-3*Z/2)/Z))*(-(2*((x-3*Z/2)/Z)*(1/Z)))) x:=h1.mul vU;refine hp.congr_deriv ?_;unfold ci;norm_num;field_simp[hZ.ne'];ring
lemma Ϛ{Z:ℝ}(hZ:0<Z):ż Z (Z/2)=0∧ż Z (5*Z/2)=0∧Θ Z (Z/2)=0∧Θ Z (5*Z/2)=0:=by unfold ż Θ;refine⟨?_,?_,?_,?_⟩<;>(field_simp[hZ.ne'];ring)
lemma jy{Z:ℝ}(hZ:0<Z):Ł (ĺ Z):=by
 have ss:Ł (ż Z):=by unfold ż;fun_prop
 have ϭ:ĺ Z=fun x=>if|x-3*Z/2|≤Z then ż Z x else 0:=rfl;rw[ϭ];refine PD ss Ĕ (by fun_prop) Ĕ fun x hx=>?_;have f7:((x-3*Z/2)/Z)^2=1:=by rw[←lG,bB,Į hZ,hx,NZ hZ.ne',fM]
 simp[ż,f7]
def ĸ(Z u x:ℝ):ℂ:=(ĺ Z x:ℂ)*Æ (Â*(u*Real.log (max x (Z/4))))
lemma hU{Z u:ℝ}(hZ:0<Z):Ł (ĸ Z u):=by
 have dB:∀x:ℝ,max x (Z/4)≠0:=fun x=>by have:0< max x (Z/4):=ä (by positivity) (ę _ _);exact this.ne'
 have n6:Ł (fun x:ℝ=>Real.log (max x (Z/4))):=PC (va.max Ĕ) dB;have g_:Ł (fun x:ℝ=>Æ (Â*((u:ℂ)*(Real.log (max x (Z/4)):ℂ)))):=by exact Complex.continuous_exp.comp (Ĕ.mul (Ĕ.mul (Ģ.comp n6)))
 exact(Ģ.comp (jy hZ)).mul g_
lemma eS{Z u:ℝ}(hZ:0<Z):(ĸ Z u)=O[Filter.cocompact ℝ](fun x:ℝ=>|x|^(-(2:ℝ))):=by
 refine y4 1 ?_;rw[Filter.eventually_iff,Filter.mem_cocompact];refine⟨ò (Z/2) (5*Z/2),PF,fun x hx=>?_⟩;have h0:ĺ Z x=0:=by unfold ĺ;rw[ø];intro h;rw[b4]at h;exact hx ⟨by linarith,by linarith⟩
 simp[ĸ,h0];positivity
lemma ϯ{Z u:ℝ}(hZ:0<Z)(ξ:ℝ):𝓕 (ĸ Z u) ξ=∫x in(Z/2)..(5*Z/2),(ż Z x:ℂ)*Æ (-Â*((2*Ï*ξ*x-u*Real.log x:ℝ):ℂ)):=by
 have ME:𝓕 (ĸ Z u) ξ=∫x:ℝ,Æ (↑(-2*Ï*x*ξ)*Â)•ĸ Z u x:=by rw[Real.fourier_eq'];refine J9 (Ú fun x=>?_);congr 2;simp only[RCLike.inner_apply,conj_trivial];push_cast;ring
 rw[ME];have f5:∀x∉yX (Z/2) (5*Z/2),Æ (↑(-2*Ï*x*ξ)*Â)•ĸ Z u x=0:=by
  intro x hx;have F2:ĺ Z x=0:=by
   by_cases h1:x<Z/2;·exact dE h1
   ·by_cases h2:x=Z/2;·rw[h2,ba ň (by linarith)];exact(Ϛ hZ).1
    ·have e7:5*Z/2<x:=by by_contra al;push_neg at al;exact hx ⟨bn (sL.1 h1) (Ne.symm h2),al⟩
     exact dF e7
  simp[ĸ,F2]
 rw[←J6 f5,←ń (by linarith:Z/2≤5*Z/2)];refine Cu (Ú fun x hx=>?_);rw[bL (by linarith:Z/2≤5*Z/2)]at hx;have z1:max x (Z/4)=x:=Sw (by linarith[hx.1]);rw[γ,ĸ,ba hx.1.le hx.2,z1];have g_:Æ (↑(-2*Ï*x*ξ)*Â)*((ż Z x:ℂ)*Æ (Â*((u:ℂ)*(Real.log x:ℂ))))=(ż Z x:ℂ)*Æ (-Â*↑(2*Ï*ξ*x-u*Real.log x)):=by rw[Pu,←Ř];congr 2;push_cast;ring
 exact g_
lemma Ŵ{Z u:ℝ}(hZ:1≤Z)(hu:1≤u){ξ d:ℝ}(hd:0<d)(b6:∀x∈å (Z/2) (5*Z/2),d≤|2*Ï*ξ-u/x|):‖𝓕 (ĸ Z u) ξ‖≤(2*Z/d^2)*(24/Z^2+96*u/(Z^3*d)+32*u/(Z^3*d)+96*u^2/(Z^4*d^2)):=by
 have e9:0<Z:=by linarith
 rw[ϯ e9];let Φ:ℝ→ℝ:=fun x=>2*Ï*ξ*x-u*Real.log x;let Ŝ:ℝ→ℝ:=fun x=>2*Ï*ξ-u/x;let Ű:ℝ→ℝ:=fun x=>u/x^2;let e3:ℝ→ℝ:=fun x=>-(2*u/x^3);have cv:∀x∈å (Z/2) (5*Z/2),Z/2≤x∧x≤5*Z/2:=by intro x hx;rwa[Ē (by linarith)]at hx
 have gH:∀x∈å (Z/2) (5*Z/2),è Φ (Ŝ x) x:=fun x hx=>by
  have ld:x≠0:=by linarith[(cv x hx).1]
  have h1:è (fun y:ℝ=>2*Ï*ξ*y) (2*Ï*ξ) x:=by simpa using(ay x).const_mul (2*Ï*ξ)
  have h2:è (fun y:ℝ=>u*Real.log y) (u/x) x:=by simpa[ϒ]using(vb ld).const_mul u
  exact h1.sub h2
 have b1:∀x∈å (Z/2) (5*Z/2),è Ŝ (Ű x) x:=fun x hx=>by
  have ld:x≠0:=by linarith[(cv x hx).1]
  have h1:=(dr x (2*Ï*ξ)).sub (((NX ld).const_mul u));refine h1.congr_deriv ?_;simp only[Ű];field_simp[ld];ring
 have ms:∀x∈å (Z/2) (5*Z/2),è Ű (e3 x) x:=fun x hx=>by
  have ld:x≠0:=by linarith[(cv x hx).1]
  have h1:è (fun y:ℝ=>u*(y^2)⁻¹) (u*(-(2*x^(2-1))/(x^2)^2)) x:=((hasDerivAt_pow 2 x).inv (a9 2 ld)).const_mul u;refine(h1.congr_of_eventuallyEq (Ú fun y=>by simp[Ű,ϒ])).congr_deriv ?_;simp only[e3];norm_num;field_simp[ld]
 have mf:=g3 (a:=Z/2) (b:=5*Z/2) (d:=d) (M₀:=2) (M₁:=8/Z) (M₂:=24/Z^2) (L₂:=4*u/Z^2) (L₃:=16*u/Z^3) (by linarith) hd (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (fun x _=>di e9 x) (fun x _=>gs e9 x) gH b1 ms (by unfold ci;fun_prop) (mh.2 (by
  have:Ł (fun x:å (Z/2) (5*Z/2)=>-(2*u/(x:ℝ)^3)):=by refine PB (Ĕ.div (ke.pow 3) fun x=>?_);exact a9 3 (by linarith[(cv x.1 x.2).1])
  exact this)) b6 (fun x hx=>by have⟨h1,h2⟩:=cv x hx;rw[←ba h1 h2,ă (cX Z x)];exact eR Z x) (fun x hx=>by
  have⟨h1,h2⟩:=cv x hx;have ϭ:Θ Z x=fk Z x:=by unfold fk Θ;rw[ĉ (b4.2 ⟨by linarith,by linarith⟩)]
  rw[ϭ];exact dX e9 x) (fun x hx=>by
  have⟨h1,h2⟩:=cv x hx;have ϭ:ci Z x=hV Z x:=by unfold hV ci;rw[ĉ (b4.2 ⟨by linarith,by linarith⟩)]
  rw[ϭ];exact hO e9 x) (fun x hx=>by
  have⟨h1,_⟩:=cv x hx;have ld:0<x:=by linarith
  simp only[Ű];rw[Į (by positivity)];rw[ĳ (av ld) (av e9)];have f7:(Z/2)^2≤x^2:=Þ (by positivity) h1 2;have:Z^2≤4*x^2:=by linarith[show(Z/2)^2=Z^2/4 by ring]
  nlinarith) (fun x hx=>by
  have⟨h1,_⟩:=cv x hx;have ld:0<x:=by linarith
  simp only[e3];rw[Gd,Į (by positivity)];rw[ĳ (ű ld 3) (ű e9 3)];have OU:(Z/2)^3≤x^3:=Þ (by positivity) h1 3;have:Z^3≤8*x^3:=by linarith[show(Z/2)^3=Z^3/8 by ring]
  nlinarith) (Ϛ e9).1 (Ϛ e9).2.1 (Ϛ e9).2.2.1 (Ϛ e9).2.2.2;refine mf.trans (oj ?_);field_simp[e9.ne',hd.ne'];ring
lemma d_{Z u:ℝ}(hZ:1≤Z)(hu:1≤u)(ξ:ℝ):‖𝓕 (ĸ Z u) ξ‖≤130*Z/Ê u:=by
 have e9:0<Z:=by linarith
 have ua:0<u:=by linarith
 rw[ϯ e9];let Φ:ℝ→ℝ:=fun x=>2*Ï*ξ*x-u*Real.log x;let Ŝ:ℝ→ℝ:=fun x=>2*Ï*ξ-u/x;let Ű:ℝ→ℝ:=fun x=>u/x^2;have cv:∀x∈å (Z/2) (5*Z/2),Z/2≤x∧x≤5*Z/2:=by intro x hx;rwa[Ē (by linarith)]at hx
 have gH:∀x∈å (Z/2) (5*Z/2),è Φ (Ŝ x) x:=fun x hx=>by
  have ld:x≠0:=by linarith[(cv x hx).1]
  have h1:è (fun y:ℝ=>2*Ï*ξ*y) (2*Ï*ξ) x:=by simpa using(ay x).const_mul (2*Ï*ξ)
  have h2:è (fun y:ℝ=>u*Real.log y) (u/x) x:=by simpa[ϒ]using(vb ld).const_mul u
  exact h1.sub h2
 have b1:∀x∈å (Z/2) (5*Z/2),è Ŝ (Ű x) x:=fun x hx=>by
  have ld:x≠0:=by linarith[(cv x hx).1]
  have h1:=(dr x (2*Ï*ξ)).sub (((NX ld).const_mul u));refine h1.congr_deriv ?_;simp only[Ű];field_simp[ld];ring
 have mf:=iH (a:=Z/2) (b:=5*Z/2) (lam:=4*u/(25*Z^2)) (M₀:=2) (M₁:=8/Z) (by linarith) (by positivity) (by positivity) (by positivity) (fun x _=>di e9 x) gH b1 (by unfold Θ;fun_prop) (mh.2 (by
  have:Ł (fun x:å (Z/2) (5*Z/2)=>u/(x:ℝ)^2):=by refine Ĕ.div (ke.pow 2) fun x=>?_;exact a9 2 (by linarith[(cv x.1 x.2).1])
  exact this)) (fun x hx=>by
  have⟨h1,h2⟩:=cv x hx;have ld:0<x:=by linarith
  simp only[Ű];rw[ĳ (by positivity) (av ld)];have f7:x^2≤(5*Z/2)^2:=Þ ld.le h2 2;have:4*x^2≤25*Z^2:=by linarith[show(5*Z/2)^2=25*Z^2/4 by ring]
  nlinarith) (fun x hx=>by have⟨h1,h2⟩:=cv x hx;rw[←ba h1 h2,ă (cX Z x)];exact eR Z x) (fun x hx=>by
  have⟨h1,h2⟩:=cv x hx;have ϭ:Θ Z x=fk Z x:=by unfold fk Θ;rw[ĉ (b4.2 ⟨by linarith,by linarith⟩)]
  rw[ϭ];exact dX e9 x);have f7:Ê (4*u/(25*Z^2))=2*Ê u/(5*Z):=by rw[Real.sqrt_div (by positivity),eW (by positivity),show(4:ℝ)=2^2 by norm_num,fO (by positivity),show(25*Z^2:ℝ)=(5*Z)^2 by ring,fO (by positivity)]
 rw[f7]at mf;refine mf.trans (oj ?_);have Lt:Ê u≠0:=(dk.2 ua).ne';field_simp[e9.ne',Lt];ring
lemma ea{Z u:ℝ}(hZ:1≤Z)(hu:1≤u)(k:ℤ):(k=0→‖𝓕 (ĸ Z u) (k:ℝ)‖≤11800*Z/u^2)∧(k≤-1→‖𝓕 (ĸ Z u) (k:ℝ)‖≤50/(Z*(k:ℝ)^2))∧(1≤k→(k:ℝ)<u/(10*Ï*Z)→‖𝓕 (ĸ Z u) (k:ℝ)‖≤153200*Z/u^2)∧(1≤k→2*u/(Ï*Z)<(k:ℝ)→‖𝓕 (ĸ Z u) (k:ℝ)‖≤25/(Z*(k:ℝ)^2)):=by
 have e9:0<Z:=by linarith
 have ua:0<u:=by linarith
 have LS:(3:ℝ)<Ï:=cH;have mb:0<Ï:=by linarith
 refine⟨?_,?_,?_,?_⟩
 ·intro rg;rw[rg];simp only[Gh];have hd:0<2*u/(5*Z):=by positivity
  have ig:∀x∈å (Z/2) (5*Z/2),2*u/(5*Z)≤|2*Ï*0-u/x|:=by
   intro x hx;rw[Ē (by linarith)]at hx;have ld:0<x:=by linarith[hx.1]
   simp only[ϕ,Bs,Gd,Į (by positivity:0<u/x)];rw[ĳ (by positivity) ld];nlinarith[hx.2]
  have hb:=Ŵ hZ hu hd ig;refine hb.trans (oj ?_);field_simp[e9.ne',ua.ne'];ring
 ·intro hk;have B6:(k:ℝ)≤-1:=by exact_mod_cast hk
  have Kv:(0:ℝ)<2*u/(5*Z):=by positivity
  have hd:0<2*Ï*(-(k:ℝ))+2*u/(5*Z):=by nlinarith
  have ig:∀x∈å (Z/2) (5*Z/2),2*Ï*(-(k:ℝ))+2*u/(5*Z)≤|2*Ï*(k:ℝ)-u/x|:=by
   intro x hx;rw[Ē (by linarith)]at hx;have ld:0<x:=by linarith[hx.1]
   have Kn:2*u/(5*Z)≤u/x:=by rw[ĳ (by positivity) ld];nlinarith[hx.2]
   rw[ϛ (by nlinarith[show 0<u/x by positivity])];linarith
  have hb:=Ŵ hZ hu hd ig;set d:=2*Ï*(-(k:ℝ))+2*u/(5*Z);have iA:2*u/(5*Z)≤d:=by nlinarith
  have pt:2*Ï*(-(k:ℝ))≤d:=by linarith[show(0:ℝ)≤2*u/(5*Z)by positivity]
  have h1:96*u/(Z^3*d)≤240/Z^2:=by
   rw[ĳ (by positivity) (av e9)];have:2*u*Z^2≤5*Z^3*d:=by
    have:=Ç iA (by positivity:0≤5*Z^3);have Cl:5*Z^3*(2*u/(5*Z))=2*u*Z^2:=by field_simp[e9.ne']
    linarith
   linarith
  have h2:32*u/(Z^3*d)≤80/Z^2:=by
   have ha:32*u/(Z^3*d)=(96*u/(Z^3*d))/3:=by ring
   have yP:80/Z^2=(240/Z^2)/3:=by ring
   linarith[h1,ha,yP]
  have h3:96*u^2/(Z^4*d^2)≤600/Z^2:=by
   rw[ĳ (by positivity) (av e9)];have f7:(2*u/(5*Z))^2≤d^2:=Þ (by positivity) iA 2;have:=Ç f7 (by positivity:0≤25*Z^4);have Cl:25*Z^4*(2*u/(5*Z))^2=4*u^2*Z^2:=by field_simp[e9.ne'];ring
   linarith
  have j0:24/Z^2+96*u/(Z^3*d)+32*u/(Z^3*d)+96*u^2/(Z^4*d^2)≤944/Z^2:=by linarith[h1,h2,h3,show 24/Z^2+240/Z^2+80/Z^2+600/Z^2=944/Z^2 by ring]
  have r5:(2*Z/d^2)*(944/Z^2)≤50/(Z*(k:ℝ)^2):=by
   have vo:(0:ℝ)<(k:ℝ)^2:=by nlinarith
   have cy:(2*Z/d^2)*(944/Z^2)=1888/(Z*d^2):=by field_simp[e9.ne',hd.ne'];ring
   rw[cy,ĳ (by positivity) (by positivity)];have Dw:(3.14:ℝ)<Ï:=FE;have NH:6.28*(-(k:ℝ))≤d:=by nlinarith
   have P1:(6.28*(-(k:ℝ)))^2≤d^2:=Þ (by nlinarith) NH 2;have:39.4*(k:ℝ)^2≤d^2:=by nlinarith
   nlinarith
  exact hb.trans ((Ç j0 (by positivity)).trans r5)
 ·intro hk bD;have hd:0<u/(5*Z):=by positivity
  have ig:∀x∈å (Z/2) (5*Z/2),u/(5*Z)≤|2*Ï*(k:ℝ)-u/x|:=by
   intro x hx;rw[Ē (by linarith)]at hx;have ld:0<x:=by linarith[hx.1]
   have JR:2*Ï*(k:ℝ)<u/(5*Z):=by
    have:=kb bD (by positivity:0<2*Ï);have Cl:2*Ï*(u/(10*Ï*Z))=u/(5*Z):=by field_simp[mb.ne',e9.ne'];ring
    linarith
   have Kn:2*u/(5*Z)≤u/x:=by rw[ĳ (by positivity) ld];nlinarith[hx.2]
   have GC:2*(u/(5*Z))=2*u/(5*Z):=by ring
   rw[ϛ (by linarith[JR,Kn,GC,hd])];linarith[JR,Kn,GC]
  have hb:=Ŵ hZ hu hd ig;refine hb.trans (oj ?_);field_simp[e9.ne',ua.ne'];ring
 ·intro hk e7;have jZ:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have hd:0<Ï*(k:ℝ):=by positivity
  have ig:∀x∈å (Z/2) (5*Z/2),Ï*(k:ℝ)≤|2*Ï*(k:ℝ)-u/x|:=by
   intro x hx;rw[Ē (by linarith)]at hx;have ld:0<x:=by linarith[hx.1]
   have Kn:u/x≤2*u/Z:=by rw[ĳ ld e9];nlinarith[hx.1]
   have bD:2*u/Z<Ï*(k:ℝ):=by
    have:=kb e7 mb;have Cl:Ï*(2*u/(Ï*Z))=2*u/Z:=by field_simp[mb.ne',e9.ne']
    linarith
   rw[Į (by linarith)];linarith
  have hb:=Ŵ hZ hu hd ig;set d:=Ï*(k:ℝ);have Og:2*u/Z≤d:=by
   have:=kb e7 mb;have Cl:Ï*(2*u/(Ï*Z))=2*u/Z:=by field_simp[mb.ne',e9.ne']
   linarith
  have h1:96*u/(Z^3*d)≤48/Z^2:=by
   rw[ĳ (by positivity) (av e9)];have:=Ç Og (by positivity:0≤Z^3);have Cl:Z^3*(2*u/Z)=2*u*Z^2:=by field_simp[e9.ne']
   linarith
  have h2:32*u/(Z^3*d)≤16/Z^2:=by
   have ha:32*u/(Z^3*d)=(96*u/(Z^3*d))/3:=by ring
   have yP:16/Z^2=(48/Z^2)/3:=by ring
   linarith[h1,ha,yP]
  have h3:96*u^2/(Z^4*d^2)≤24/Z^2:=by
   rw[ĳ (by positivity) (av e9)];have f7:(2*u/Z)^2≤d^2:=Þ (by positivity) Og 2;have:=Ç f7 (by positivity:0≤Z^4);have Cl:Z^4*(2*u/Z)^2=4*u^2*Z^2:=by field_simp[e9.ne'];ring
   linarith
  have j0:24/Z^2+96*u/(Z^3*d)+32*u/(Z^3*d)+96*u^2/(Z^4*d^2)≤112/Z^2:=by linarith[h1,h2,h3,show 24/Z^2+48/Z^2+16/Z^2+24/Z^2=112/Z^2 by ring]
  have r5:(2*Z/d^2)*(112/Z^2)≤25/(Z*(k:ℝ)^2):=by
   have cy:(2*Z/d^2)*(112/Z^2)=224/(Z*(Ï^2*(k:ℝ)^2)):=by simp only[d];field_simp[e9.ne',mb.ne',(by linarith:(k:ℝ)≠0)];ring
   rw[cy,ĳ (by positivity) (by positivity)];have Dx:(9:ℝ)≤Ï^2:=by nlinarith
   have Nf:(0:ℝ)<Z*(k:ℝ)^2:=by positivity
   have dn:9*(Z*(k:ℝ)^2)≤Ï^2*(Z*(k:ℝ)^2):=Ë Dx Nf.le;linarith[show 25*(Z*(Ï^2*(k:ℝ)^2))=25*(Ï^2*(Z*(k:ℝ)^2))by ring]
  exact hb.trans ((Ç j0 (by positivity)).trans r5)
lemma b0(N:ℕ):∑n∈À 1 N,(1:ℝ)/(n:ℝ)^2≤2:=by
 induction N with
 |zero=>simp
 |succ n ih=>
  by_cases hn:n=0;·subst hn;simp
  ·have gm:1≤n:=i4.2 hn;suffices h:∀m:ℕ,1≤ m→∑k∈À 1 m,(1:ℝ)/(k:ℝ)^2≤2-1/(m:ℝ)by
    have:=h (n+1) (by omega);have dB:(0:ℝ)<1/((n+1:ℕ):ℝ):=by positivity
    linarith
   intro m hm;induction m,hm using Ś with
   |base=>simp;norm_num
   |succ k hk RY=>
    rw[show À 1 (k+1)=insert (k+1) (À 1 k)by ext x;simp only[Ã,Ć];omega];rw[û (by simp)];have rg:(0:ℝ)<k:=by exact_mod_cast hk
    have cy:(1:ℝ)/((k+1:ℕ):ℝ)^2≤1/(k:ℝ)-1/((k+1:ℕ):ℝ):=by
     push_cast;have ņ:1/(k:ℝ)-1/((k:ℝ)+1)=1/((k:ℝ)*((k:ℝ)+1)):=by field_simp[rg.ne',(by linarith:(k:ℝ)+1≠0)];ring
     rw[ņ];exact ď (by norm_num) (by positivity) (by nlinarith)
    linarith
lemma eo{Z u:ℝ}(hZ:1≤Z)(hu:1≤u):‖∑m∈À ⌈Z/2⌉₊ ⌊5*Z/2⌋₊,(ĺ Z m:ℂ)*(m:ℂ)^(Â*u)‖≤11800*Z/u^2+5250*Ê u:=by
 have e9:0<Z:=by linarith
 have ua:0<u:=by linarith
 have LS:(3:ℝ)<Ï:=cH;have mb:0<Ï:=by linarith
 set J:=À ⌈Z/2⌉₊ ⌊5*Z/2⌋₊;set q8:ℕ:=⌊2*u/(Ï*Z)⌋₊;let M:ℤ→ℝ:=fun k=>if k=0 then 11800*Z/u^2 else if k≤-1 then 50/(Z*(k:ℝ)^2)else if(k:ℝ)<u/(10*Ï*Z)then 153200*Z/u^2 else if(k:ℝ)≤2*u/(Ï*Z)then 130*Z/Ê u else 25/(Z*(k:ℝ)^2);have tS:∀k:ℤ,0≤M k:=fun k=>by simp only[M];split_ifs<;>positivity
 have tV:∀k:ℤ,‖𝓕 (ĸ Z u) (k:ℝ)‖≤M k:=fun k=>by
  have⟨h0,iV,z5,Ia⟩:=ea hZ hu k;simp only[M];split_ifs with c0 c1 c2 c3;·exact h0 c0
  ·exact iV c1
  ·exact z5 (by omega) c2
  ·exact d_ hZ hu (k:ℝ)
  ·exact Ia (by omega) (RL c3)
 have rN:ê (fun k:ℤ=>if k=0 then(0:ℝ)else 50/(Z*(k:ℝ)^2)):=by
  have xU:ê (fun k:ℤ=>(|((k:ℝ))|^(-(2:ℝ)))):=Real.summable_abs_int_rpow one_lt_two;refine SB (fun k=>by split_ifs<;>positivity) (fun k=>?_) (xU.mul_left (50/Z));split_ifs with hk;·positivity
  ·have rg:(k:ℝ)≠0:=by exact_mod_cast hk
   have iv:|(k:ℝ)|^(-(2:ℝ))=1/(k:ℝ)^2:=by rw[ü (ź _),show(2:ℝ)=((2:ℕ):ℝ)by norm_num,Đ,lG,Ť]
   rw[iv];ring_nf;exact ň
 have pD:ê M:=by
  refine Sz rN ?_;rw[Filter.eventually_cofinite];refine((À (0:ℤ) (q8:ℤ)).finite_toSet).subset fun k hk=>?_;simp only[nJ,nH]at hk;simp only[aa,Ã];by_contra Qa;have al:‖M k‖≤ if k=0 then(0:ℝ)else 50/(Z*(k:ℝ)^2):=by
   rw[ã (tS k)];by_cases B6:k≤-1;·simp only[M,ø (by omega:k≠0),ĉ B6];exact ň
   ·have OH:(q8:ℤ)<k:=by omega
    have Af:2*u/(Ï*Z)<(k:ℝ):=by
     have h1:2*u/(Ï*Z)<(q8:ℝ)+1:=ϖ _;have h2:(q8:ℝ)+1≤(k:ℝ):=by exact_mod_cast(by omega:(q8:ℤ)+1≤k)
     linarith
    have Hq:¬(k:ℝ)<u/(10*Ï*Z):=by
     push_neg;have:u/(10*Ï*Z)≤2*u/(Ï*Z):=by rw[ĳ (by positivity) (by positivity)];nlinarith[rl mb e9]
     linarith
    simp only[M,ø (by omega:k≠0),ø B6,ø Hq,ø (nH.2 Af)];exact ý (by norm_num) (by positivity)
  exact sL.2 al hk
 have nC:ê (fun k:ℤ=>𝓕 (ĸ Z u) (k:ℝ)):=ī pD tV;have BY:=Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (hU e9) one_lt_two (eS e9) nC 0;have md:∑' n:ℤ,ĸ Z u (0+(n:ℝ))=∑m∈J,(ĺ Z m:ℂ)*(m:ℂ)^(Â*u):=by
  have GP:∀n:ℤ,n∉J.image (FJ:ℕ→ℤ)→ĸ Z u (0+(n:ℝ))=0:=by
   intro n hn;simp only[dS,ĸ];have F2:ĺ Z (n:ℝ)=0:=by
    by_cases h1:(n:ℝ)<Z/2;·exact dE h1
    ·by_cases h2:5*Z/2<(n:ℝ);·exact dF h2
     ·exfalso;push_neg at h1 h2;have Hw:0≤n:=by
       have:(0:ℝ)<(n:ℝ):=by linarith
       exact_mod_cast this.le
      lift n to ℕ using Hw;apply hn;exact ù.2 ⟨n,Ã.2 ⟨dK.2 h1,aS h2⟩,rfl⟩
   simp[F2]
  rw[lD GP,Ĭ (fun a _ b _ dp=>by exact_mod_cast dp)];refine Å rfl fun m hm=>?_;have Oy:Z/2≤(m:ℝ):=aE (Ã.1 hm).1;have nb:(0:ℝ)<(m:ℝ):=by linarith
  have uG:(m:ℂ)≠0:=by exact_mod_cast nb.ne'
  simp only[dS,ĸ,eY,Sw (by linarith:Z/4≤(m:ℝ))];congr 1;rw[Ė uG,←ĕ,←ύ nb.le];congr 1;push_cast;ring
 have rV:∑' k:ℤ,𝓕 (ĸ Z u) (k:ℝ)*fourier k ((0:ℝ):UnitAddCircle)=∑' k:ℤ,𝓕 (ĸ Z u) (k:ℝ):=by refine j_ fun k=>?_;simp[fourier_apply]
 rw[md,rV]at BY;rw[BY];have kE:‖∑' k:ℤ,𝓕 (ĸ Z u) (k:ℝ)‖≤∑' k:ℤ,M k:=(a5 nC.norm).trans (nC.norm.tsum_le_tsum tV pD);refine kE.trans (pD.tsum_le_of_sum_le fun s=>?_);let s0:=s.filter (fun k:ℤ=>k=0);let s1:=s.filter (fun k:ℤ=>k≤-1);let s2:=s.filter (fun k:ℤ=>1≤k∧(k:ℝ)<u/(10*Ï*Z));let s3:=s.filter (fun k:ℤ=>1≤k∧u/(10*Ï*Z)≤(k:ℝ)∧(k:ℝ)≤2*u/(Ï*Z));let s4:=s.filter (fun k:ℤ=>1≤k∧2*u/(Ï*Z)<(k:ℝ));have aI:∑k∈s,M k≤(∑k∈s0,M k)+(∑k∈s1,M k)+(∑k∈s2,M k)+(∑k∈s3,M k)+(∑k∈s4,M k):=by
  have ņ:s⊆s0∪s1∪s2∪s3∪s4:=by
   intro k hk;simp only[ŏ,Á,s0,s1,s2,s3,s4];by_cases h0:k=0;·left;left;left;left;exact⟨hk,h0⟩
   ·by_cases iV:k≤-1;·left;left;left;right;exact⟨hk,iV⟩
    ·have jZ:1≤k:=by omega
     by_cases z5:(k:ℝ)<u/(10*Ï*Z);·left;left;right;exact⟨hk,jZ,z5⟩
     ·by_cases DS:(k:ℝ)≤2*u/(Ï*Z);·left;right;exact⟨hk,jZ,sL.1 z5,DS⟩
      ·right;exact⟨hk,jZ,nH.1 DS⟩
  calc∑k∈s,M k≤∑k∈s0∪s1∪s2∪s3∪s4,M k:=Ð ņ (fun k _ _=>tS k)
  _≤_:=by
   have y':∀a b:ĥ ℤ,∑k∈a∪b,M k≤∑k∈a,M k+∑k∈b,M k:=fun a b=>by have hi:=p_ (s₁:=a) (s₂:=b) (f:=M);have gA:0≤∑k∈a∩b,M k:=ą fun k _=>tS k;linarith
   have u1:=y' (s0∪s1∪s2∪s3) s4;have u2:=y' (s0∪s1∪s2) s3;have u3:=y' (s0∪s1) s2;have u4:=y' s0 s1;linarith
 have PZ:1≤Ê u:=by rw[←p5];exact ck hu
 have F2:∑k∈s0,M k≤11800*Z/u^2:=by
  have GW:s0⊆{0}:=fun k hk=>ct.2 (Á.1 hk).2;calc∑k∈s0,M k≤∑k∈({0}:ĥ ℤ),M k:=Ð GW (fun k _ _=>tS k)
  _=11800*Z/u^2:=by simp[M]
 have yO:∑k∈s1,M k≤100:=by
  let N:=s1.sup (fun k:ℤ=>k.natAbs);have ee:∑k∈s1,M k=∑k∈s1,(50/Z)*(1/(k.natAbs:ℝ)^2):=by
   refine Å rfl fun k hk=>?_;have B6:k≤-1:=(Á.1 hk).2;simp only[M,ø (by omega:k≠0),ĉ B6];have f7:(k:ℝ)^2=(k.natAbs:ℝ)^2:=by rw[←mm,←Gg k,mm,eY]
   rw[f7];ring
  rw[ee,←Ü];have w_:∑k∈s1,(1:ℝ)/(k.natAbs:ℝ)^2≤∑n∈À 1 N,(1:ℝ)/(n:ℝ)^2:=by
   have gn:dI N3 (s1:q9 ℤ):=fun a ha b hb dp=>by have F3:a≤-1:=(Á.1 ha).2;have yP:b≤-1:=(Á.1 hb).2;omega
   rw[←Ĭ (f:=fun n:ℕ=>(1:ℝ)/(n:ℝ)^2) gn];refine Ð (fun n hn=>?_) (fun _ _ _=>by positivity);rcases ù.1 hn with⟨k,hk,rfl⟩;have B6:k≤-1:=(Á.1 hk).2;exact Ã.2 ⟨by omega,eA (f:=fun k:ℤ=>k.natAbs) hk⟩
  have Rt:50/Z≤50:=p3 (by norm_num) hZ;calc(50/Z)*∑k∈s1,(1:ℝ)/(k.natAbs:ℝ)^2≤(50/Z)*2:=Ç (w_.trans (b0 N)) (by positivity)
  _≤50*2:=by linarith
  _=100:=by norm_num
 have F1:∑k∈s2,M k≤5000*Ê u:=by
  have ta:s2⊆(À 1 ⌊u/(10*Ï*Z)⌋₊).image (FJ:ℕ→ℤ):=by intro k hk;have⟨jZ,bD⟩:=(Á.1 hk).2;lift k to ℕ using(by omega:0≤k);exact ù.2 ⟨k,Ã.2 ⟨by omega,aS bD.le⟩,rfl⟩
  have EK:(s2.card:ℝ)≤u/(10*Ï*Z):=by have me:s2.card≤⌊u/(10*Ï*Z)⌋₊:=(Ĝ ta).trans (eG.trans (by simp));exact(by exact_mod_cast me:(s2.card:ℝ)≤(⌊u/(10*Ï*Z)⌋₊:ℝ)).trans (ŋ (by positivity))
  have GB:∀k∈s2,M k=153200*Z/u^2:=fun k hk=>by have⟨jZ,bD⟩:=(Á.1 hk).2;simp only[M,ø (by omega:k≠0),ø (by omega:¬k≤-1),ĉ bD]
  rw[Å rfl GB,Ę,ŗ];calc(s2.card:ℝ)*(153200*Z/u^2)≤(u/(10*Ï*Z))*(153200*Z/u^2):=Ë EK (by positivity)
  _=15320/(Ï*u):=by field_simp[e9.ne',ua.ne',mb.ne'];ring
  _≤15320/(3.14*1):=by have Dw:(3.14:ℝ)<Ï:=FE;exact ď (by norm_num) (by norm_num) (by nlinarith)
  _≤5000*1:=by norm_num
  _≤5000*Ê u:=by nlinarith
 have QQ:∑k∈s3,M k≤100*Ê u:=by
  have GV:s3⊆(À 1 q8).image (FJ:ℕ→ℤ):=by intro k hk;have⟨jZ,_,al⟩:=(Á.1 hk).2;lift k to ℕ using(by omega:0≤k);exact ù.2 ⟨k,Ã.2 ⟨by omega,aS al⟩,rfl⟩
  have EJ:(s3.card:ℝ)≤2*u/(Ï*Z):=by have me:s3.card≤q8:=(Ĝ GV).trans (eG.trans (by simp));exact(by exact_mod_cast me:(s3.card:ℝ)≤(q8:ℝ)).trans (ŋ (by positivity))
  have GA:∀k∈s3,M k=130*Z/Ê u:=fun k hk=>by have⟨jZ,ig,al⟩:=(Á.1 hk).2;simp only[M,ø (by omega:k≠0),ø (by omega:¬k≤-1),ø (sL.2 ig),ĉ al]
  rw[Å rfl GA,Ę,ŗ];have Db:Ê u≠0:=(dk.2 ua).ne';calc(s3.card:ℝ)*(130*Z/Ê u)≤(2*u/(Ï*Z))*(130*Z/Ê u):=Ë EJ (by positivity)
  _=(260/Ï)*Ê u:=by have f7:u=Ê u*Ê u:=(bV ua.le).symm;field_simp[e9.ne',mb.ne',Db];nlinarith
  _≤100*Ê u:=by
   have:260/Ï≤100:=by rw[ĩ mb];linarith
   nlinarith[Ψ u]
 have QP:∑k∈s4,M k≤50:=by
  let N:=s4.sup (fun k:ℤ=>k.natAbs);have ee:∑k∈s4,M k=∑k∈s4,(25/Z)*(1/(k.natAbs:ℝ)^2):=by
   refine Å rfl fun k hk=>?_;have⟨jZ,e7⟩:=(Á.1 hk).2;have wS:¬(k:ℝ)<u/(10*Ï*Z):=by
    push_neg;have:u/(10*Ï*Z)≤2*u/(Ï*Z):=by rw[ĳ (by positivity) (by positivity)];nlinarith[rl mb e9]
    linarith
   simp only[M,ø (by omega:k≠0),ø (by omega:¬k≤-1),ø wS,ø (nH.2 e7)];have f7:(k:ℝ)^2=(k.natAbs:ℝ)^2:=by rw[←mm,←Gg k,mm,eY]
   rw[f7];ring
  rw[ee,←Ü];have w_:∑k∈s4,(1:ℝ)/(k.natAbs:ℝ)^2≤∑n∈À 1 N,(1:ℝ)/(n:ℝ)^2:=by
   have gn:dI N3 (s4:q9 ℤ):=fun a ha b hb dp=>by have F3:1≤a:=(Á.1 ha).2.1;have yP:1≤b:=(Á.1 hb).2.1;omega
   rw[←Ĭ (f:=fun n:ℕ=>(1:ℝ)/(n:ℝ)^2) gn];refine Ð (fun n hn=>?_) (fun _ _ _=>by positivity);rcases ù.1 hn with⟨k,hk,rfl⟩;have jZ:1≤k:=(Á.1 hk).2.1;exact Ã.2 ⟨by omega,eA (f:=fun k:ℤ=>k.natAbs) hk⟩
  have RC:25/Z≤25:=p3 (by norm_num) hZ;calc(25/Z)*∑k∈s4,(1:ℝ)/(k.natAbs:ℝ)^2≤(25/Z)*2:=Ç (w_.trans (b0 N)) (by positivity)
  _≤25*2:=by linarith
  _=50:=by norm_num
 linarith
lemma iN{Z τ:ℝ}(hZ:1≤Z)(CF:1≤|τ|):‖∑m∈À ⌈Z/2⌉₊ ⌊5*Z/2⌋₊,(ĺ Z m:ℂ)*(m:ℂ)^(-Â*τ)‖≤11800*Z/|τ|^2+5250*Ê |τ|:=by
 by_cases iV:τ<0
 ·have hu:1≤-τ:=by rw[ϛ iV]at CF;exact CF
  have uY:|τ|=-τ:=ϛ iV;rw[uY];have sw:∑m∈À ⌈Z/2⌉₊ ⌊5*Z/2⌋₊,(ĺ Z m:ℂ)*(m:ℂ)^(-Â*(τ:ℂ))=∑m∈À ⌈Z/2⌉₊ ⌊5*Z/2⌋₊,(ĺ Z m:ℂ)*(m:ℂ)^(Â*((-τ:ℝ):ℂ)):=by refine Å rfl fun m _=>?_;congr 2;push_cast;ring
  rw[sw];exact eo hZ hu
 ·push_neg at iV;have hu:1≤τ:=by rw[ă iV]at CF;exact CF
  have uY:|τ|=τ:=ă iV;rw[uY,←t8,gR];have sw:∑m∈À ⌈Z/2⌉₊ ⌊5*Z/2⌋₊,(ó ℂ) ((ĺ Z m:ℂ)*(m:ℂ)^(-Â*(τ:ℂ)))=∑m∈À ⌈Z/2⌉₊ ⌊5*Z/2⌋₊,(ĺ Z m:ℂ)*(m:ℂ)^(Â*(τ:ℂ)):=by
   refine Å rfl fun m hm=>?_;have nb:(0:ℝ)<(m:ℝ):=by have:=aE (Ã.1 hm).1;linarith
   have uG:(m:ℂ)≠0:=by exact_mod_cast nb.ne'
   rw[ť,ϟ,Ė uG,Ė uG,←cx,ť,←ĕ,←ύ nb.le,ϟ];congr 2;simp[Ľ]
  rw[sw];exact eo hZ hu
lemma fp{Ĥ:ĥ ℝ}(zh:∀ć∈Ĥ,∀ě∈Ĥ,ć≠ě→1≤|ć-ě|){ć:ℝ}(fv:ć∈Ĥ):∑ě∈Ĥ.erase ć,(1:ℝ)/|ć-ě|^2≤4:=by
 let S_pos:=(Ĥ.erase ć).filter (fun ě=>ć<ě);let S_neg:=(Ĥ.erase ć).filter (fun ě=>ě<ć);have cR:eZ S_pos S_neg:=dP.2 fun _ _ h1 h2=>by linarith
 have gl:Ĥ.erase ć=S_pos∪S_neg:=by
  ext ě;simp only[ŏ,Á,Finset.mem_erase,S_pos,S_neg];constructor
  ·intro⟨bQ,dW⟩;rcases bm bQ with h|h;·right;exact⟨⟨bQ,dW⟩,h⟩
   ·left;exact⟨⟨bQ,dW⟩,h⟩
  ·rintro(⟨h,_⟩|⟨h,_⟩)<;>exact h
 have BQ:∀(S:ĥ ℝ),S⊆Ĥ.erase ć→((∀ě∈S,ć<ě)∨(∀ě∈S,ě<ć))→∑ě∈S,(1:ℝ)/|ć-ě|^2≤2:=by
  intro S hS MW;let N:=S.sup (fun ě=>⌊|ć-ě|⌋₊);have gn:dI (fun ě:ℝ=>⌊|ć-ě|⌋₊) (S:q9 ℝ):=by
   intro a ha b hb dp;by_contra bQ;have QS:a∈Ĥ:=bw (hS ha);have QO:b∈Ĥ:=bw (hS hb);have um:1≤|a-b|:=zh a QS b QO bQ;have oO:(⌊|ć-a|⌋₊:ℝ)≤|ć-a|:=ŋ (ź _);have ri:|ć-a|<(⌊|ć-a|⌋₊:ℝ)+1:=ϖ _;have yO:(⌊|ć-b|⌋₊:ℝ)≤|ć-b|:=ŋ (ź _);have F1:|ć-b|<(⌊|ć-b|⌋₊:ℝ)+1:=ϖ _;dsimp only at dp;have hm:(⌊|ć-a|⌋₊:ℝ)=(⌊|ć-b|⌋₊:ℝ):=by exact_mod_cast dp
   rcases MW with e7|bD
   ·have F3:=e7 a ha;have yP:=e7 b hb;rw[ϛ (by linarith)]at oO ri;rw[ϛ (by linarith)]at yO F1;rw[ϛ (by linarith:ć-a<0),ϛ (by linarith:ć-b<0)]at hm;rcases NW 0 (a-b)with h|h;·rw[ă h]at um;linarith
    ·rw[ϛ h]at um;linarith
   ·have F3:=bD a ha;have yP:=bD b hb;rw[Į (by linarith)]at oO ri;rw[Į (by linarith)]at yO F1;rw[Į (by linarith:0<ć-a),Į (by linarith:0<ć-b)]at hm;rcases NW 0 (a-b)with h|h;·rw[ă h]at um;linarith
    ·rw[ϛ h]at um;linarith
  calc
  ∑ě∈S,(1:ℝ)/|ć-ě|^2≤∑ě∈S,(1:ℝ)/(⌊|ć-ě|⌋₊:ℝ)^2:=by
   refine Í fun ě dW=>?_;have n7:1≤|ć-ě|:=zh ć fv ě (bw (hS dW)) (bR (hS dW)).symm;have Qs:(1:ℝ)≤(⌊|ć-ě|⌋₊:ℝ):=by exact_mod_cast(aX (ź _)).2 (by exact_mod_cast n7)
   exact ď (by norm_num) (by positivity) (Þ (by positivity) (ŋ (ź _)) 2)
  _=∑n∈S.image (fun ě=>⌊|ć-ě|⌋₊),(1:ℝ)/(n:ℝ)^2:=(Ĭ (f:=fun n:ℕ=>(1:ℝ)/(n:ℝ)^2) gn).symm
  _≤∑n∈À 1 N,(1:ℝ)/(n:ℝ)^2:=by refine Ð (fun n hn=>?_) (fun _ _ _=>by positivity);rcases ù.1 hn with⟨ě,dW,rfl⟩;have n7:1≤|ć-ě|:=zh ć fv ě (bw (hS dW)) (bR (hS dW)).symm;exact Ã.2 ⟨(aX (ź _)).2 (by exact_mod_cast n7),eA (f:=fun t=>⌊|ć-t|⌋₊) dW⟩
  _≤2:=b0 N
 rw[gl,Ŧ cR];linarith[BQ S_pos (Κ _ _) (Or.inl fun _ h=>(Á.1 h).2),BQ S_neg (Κ _ _) (Or.inr fun _ h=>(Á.1 h).2)]
lemma iL:yq:=by
 refine⟨200000,by norm_num,fun Z T hZ hT b hb Ĥ qb zh=>?_⟩;have e9:0<Z:=by linarith
 have R_:0<T:=by linarith
 set I:=À ⌈Z⌉₊ ⌊2*Z⌋₊;set J:=À ⌈Z/2⌉₊ ⌊5*Z/2⌋₊;have JA:I⊆J:=fun m hm=>by
  have⟨h1,h2⟩:=Ã.1 hm;exact Ã.2 ⟨dK.2 (by linarith[aE h1]),aS (by
   have yQ:(m:ℝ)≤(⌊2*Z⌋₊:ℝ):=by exact_mod_cast h2
   linarith[ŋ (by positivity:0≤2*Z)])⟩
 have q5:∀m∈J,0< m:=fun m hm=>by have:Z/2≤(m:ℝ):=aE (Ã.1 hm).1;exact_mod_cast(by linarith:(0:ℝ)<(m:ℝ))
 have f6:∀m∈J,0≤ĺ Z m:=fun m _=>cX Z m;have rJ:∀m∈I,1≤ĺ Z m:=fun m hm=>by have⟨h1,h2⟩:=Ã.1 hm;exact mg e9 (aE h1) ((by exact_mod_cast h2:(m:ℝ)≤(⌊2*Z⌋₊:ℝ)).trans (ŋ (by positivity)))
 have sa:∀ć∈Ĥ,∑ě∈Ĥ,‖∑m∈J,(ĺ Z m:ℂ)*(m:ℂ)^(-Â*(ć-ě))‖≤50000*Z+8000*(Ĥ.card:ℝ)*Ê T:=by
  intro ć fv;rw[←jo _ _ fv];have OR:‖∑m∈J,(ĺ Z m:ℂ)*(m:ℂ)^(-Â*((ć:ℂ)-(ć:ℂ)))‖≤6*Z:=by
   have M3:(J.card:ℝ)≤3*Z:=by
    rw[ŀ];have h1:(⌊5*Z/2⌋₊+1-⌈Z/2⌉₊:ℕ)≤⌊5*Z/2⌋₊+1-1:=by have:1≤⌈Z/2⌉₊:=i4.2 (by intro h;have:=Υ (Z/2);rw[h]at this;simp at this;linarith);omega
    have h2:(⌊5*Z/2⌋₊:ℝ)≤5*Z/2:=ŋ (by positivity);calc((⌊5*Z/2⌋₊+1-⌈Z/2⌉₊:ℕ):ℝ)≤(⌊5*Z/2⌋₊:ℝ):=by exact_mod_cast(by omega:⌊5*Z/2⌋₊+1-⌈Z/2⌉₊≤⌊5*Z/2⌋₊)
    _≤5*Z/2:=h2
    _≤3*Z:=by linarith
   calc‖∑m∈J,(ĺ Z m:ℂ)*(m:ℂ)^(-Â*((ć:ℂ)-(ć:ℂ)))‖≤∑m∈J,‖(ĺ Z m:ℂ)*(m:ℂ)^(-Â*((ć:ℂ)-(ć:ℂ)))‖:=Ħ _ _
   _≤∑_m∈J,(2:ℝ):=Í fun m _=>by simp only[jz,ϕ,Complex.cpow_zero,ž,á,Ω,ă (cX Z m)];exact eR Z m
   _=(J.card:ℝ)*2:=by simp
   _≤(3*Z)*2:=by linarith
   _=6*Z:=by ring
  have Qc:∑ě∈Ĥ.erase ć,‖∑m∈J,(ĺ Z m:ℂ)*(m:ℂ)^(-Â*((ć:ℂ)-(ě:ℂ)))‖≤47200*Z+8000*(Ĥ.card:ℝ)*Ê T:=by
   have a':∀ě∈Ĥ.erase ć,‖∑m∈J,(ĺ Z m:ℂ)*(m:ℂ)^(-Â*((ć:ℂ)-(ě:ℂ)))‖≤11800*Z*(1/|ć-ě|^2)+8000*Ê T:=by
    intro ě dW;have vV:ě∈Ĥ:=bw dW;have bQ:ć≠ě:=(bR dW).symm;have um:1≤|ć-ě|:=zh ć fv ě vV bQ;have HX:|ć-ě|≤2*T:=by have h1:=qb ć fv;have h2:=qb ě vV;rw[b4];constructor<;>linarith[h1.1,h1.2,h2.1,h2.2]
    have Qi:=iN hZ um;have dh:∀m∈J,(m:ℂ)^(-Â*((ć:ℂ)-(ě:ℂ)))=(m:ℂ)^(-Â*((ć-ě:ℝ):ℂ)):=fun _ _=>by push_cast;rfl
    rw[Å rfl fun m hm=>by rw[dh m hm]];have Ly:5250*Ê |ć-ě|≤8000*Ê T:=by
     have h1:Ê |ć-ě|≤Ê (2*T):=ck HX;rw[eW (by norm_num:(0:ℝ)≤2)]at h1;have h2:Ê 2≤3/2:=by rw[Real.sqrt_le_iff];constructor<;>norm_num
     nlinarith[Ψ T]
    calc _≤11800*Z/|ć-ě|^2+5250*Ê |ć-ě|:=Qi
    _=11800*Z*(1/|ć-ě|^2)+5250*Ê |ć-ě|:=by ring
    _≤11800*Z*(1/|ć-ě|^2)+8000*Ê T:=by linarith
   calc∑ě∈Ĥ.erase ć,‖∑m∈J,(ĺ Z m:ℂ)*(m:ℂ)^(-Â*((ć:ℂ)-(ě:ℂ)))‖≤∑ě∈Ĥ.erase ć,(11800*Z*(1/|ć-ě|^2)+8000*Ê T):=Í a'
   _=11800*Z*(∑ě∈Ĥ.erase ć,(1:ℝ)/|ć-ě|^2)+((Ĥ.erase ć).card:ℝ)*(8000*Ê T):=by rw[ā,←Ü,Ę,ŗ]
   _≤11800*Z*4+(Ĥ.card:ℝ)*(8000*Ê T):=by
    have hc:((Ĥ.erase ć).card:ℝ)≤(Ĥ.card:ℝ):=by exact_mod_cast Ĝ (Finset.erase_subset ć Ĥ)
    nlinarith[fp zh fv,Ψ T]
   _=47200*Z+8000*(Ĥ.card:ℝ)*Ê T:=by ring
  linarith
 have IB:=j8 I J JA q5 b (fun m:ℕ=>ĺ Z m) f6 rJ Ĥ (50000*Z+8000*(Ĥ.card:ℝ)*Ê T) (by positivity) sa;have Ns:∑m∈I,‖b m‖^2/(m:ℝ)^2≤2/Z:=by
  have EI:(I.card:ℝ)≤2*Z:=by
   rw[ŀ];have h1:1≤⌈Z⌉₊:=i4.2 (by intro h;have:=Υ Z;rw[h]at this;simp at this;linarith);have h2:(⌊2*Z⌋₊:ℝ)≤2*Z:=ŋ (by positivity);calc((⌊2*Z⌋₊+1-⌈Z⌉₊:ℕ):ℝ)≤(⌊2*Z⌋₊:ℝ):=by exact_mod_cast(by omega:⌊2*Z⌋₊+1-⌈Z⌉₊≤⌊2*Z⌋₊)
   _≤2*Z:=h2
  calc
  ∑m∈I,‖b m‖^2/(m:ℝ)^2≤∑_m∈I,(1/Z^2:ℝ):=Í fun m hm=>by
   have DU:Z≤(m:ℝ):=aE (Ã.1 hm).1;have F1:‖b m‖^2≤1:=by have:=hb m;nlinarith[ô (b m)]
   exact az (by norm_num) F1 (av e9) (Þ e9.le DU 2)
  _=(I.card:ℝ)*(1/Z^2):=by simp
  _≤(2*Z)*(1/Z^2):=Ë EI (by positivity)
  _=2/Z:=by field_simp[e9.ne']
 have Mh:(1/2:ℝ)≤Real.log (2*T):=by
  have h1:Real.log 2≤Real.log (2*T):=é (by norm_num) (by linarith);have h2:(1/2:ℝ)≤Real.log 2:=by linarith[ge]
  linarith
 calc∑t∈Ĥ,‖∑m∈I,b m*(m:ℂ)^(-(1+Â*t))‖^2≤(50000*Z+8000*(Ĥ.card:ℝ)*Ê T)*(2/Z):=IB.trans (Ç Ns (by positivity))
 _=100000+16000*((Ĥ.card:ℝ)*Ê T/Z):=by field_simp[e9.ne'];ring
 _≤100000+32000*((Ĥ.card:ℝ)*Ê T*Real.log (2*T)/Z):=by
  have dB:0≤(Ĥ.card:ℝ)*Ê T/Z:=by positivity
  have dn:(Ĥ.card:ℝ)*Ê T/Z≤2*((Ĥ.card:ℝ)*Ê T*Real.log (2*T)/Z):=by
   have h1:(Ĥ.card:ℝ)*Ê T*(1/2)/Z≤(Ĥ.card:ℝ)*Ê T*Real.log (2*T)/Z:=by gcongr
   have h2:(Ĥ.card:ℝ)*Ê T*(1/2)/Z=(1/2)*((Ĥ.card:ℝ)*Ê T/Z):=by ring
   linarith
  linarith
 _≤200000*(1+(Ĥ.card:ℝ)*Ê T*Real.log (2*T)/Z):=by
  have dB:0≤(Ĥ.card:ℝ)*Ê T*Real.log (2*T)/Z:=by positivity
  linarith
end
section
open Finset Real
open scoped ArithmeticFunction.Moebius Classical
lemma cL{d:ℕ}(hd:Ε d):∑k∈d.divisors,(1:ℝ)/(þ k:ℝ)=(d:ℝ)/(þ d:ℝ):=by
 induction d using dt with
 |ind d ih=>
  have MY:d≠0:=hd.ne_zero;by_cases iA:d=1;·subst iA;simp
  ·obtain⟨p,hp,ic⟩:=š iA;rcases ic with⟨m,rfl⟩;have mc:m≠0:=right_ne_zero_of_mul MY;have HH:Ε m:=hd.of_mul_right;have Dt:¬p∣m:=by intro h;have f7:p*p∣p*m:=JZ p h;exact hp.not_isUnit (hd p f7)
   have go:Ā p m:=hp.coprime_iff_not_dvd.2 Dt;have HI:m<p*m:=fl (Ρ mc) hp.one_lt;have PH:=ih m HI HH;have cR:eZ m.divisors (m.divisors.image (fun k=>p*k)):=by rw[Ŭ];intro x l' K9;rcases ù.1 K9 with⟨k,_,rfl⟩;exact Dt (fE (bJ p k) (ϗ l'))
   have eu:(p*m).divisors=m.divisors∪m.divisors.image (fun k=>p*k):=by
    ext x;simp only[Ϸ,ŏ,ù];constructor
    ·rintro⟨hx,_⟩;by_cases wB:p∣x;·rcases wB with⟨k,rfl⟩;right;refine⟨k,⟨?_,mc⟩,rfl⟩;exact(mul_dvd_mul_iff_left hp.ne_zero).1 hx
     ·left;have IT:Ā p x:=hp.coprime_iff_not_dvd.2 wB;exact⟨(IT.symm.dvd_of_dvd_mul_left hx),mc⟩
    ·rintro(⟨hx,_⟩|⟨k,⟨hk,_⟩,rfl⟩);·exact⟨Ÿ hx p,MY⟩
     ·exact⟨JZ p hk,MY⟩
   rw[eu,Ŧ cR,Ĭ (fun a _ b _ dp=>h8 hp.ne_zero dp)];have DA:(þ p:ℝ)=(p:ℝ)-1:=by rw[Nat.totient_prime hp,ſ hp.pos];simp
   have tl:(0:ℝ)<(þ p:ℝ):=by exact_mod_cast ϫ.2 hp.pos
   have wa:∑k∈m.divisors,(1:ℝ)/(þ (p*k):ℝ)=(1/(þ p:ℝ))*∑k∈m.divisors,(1:ℝ)/(þ k:ℝ):=by rw[Ü];refine Å rfl fun k hk=>?_;have Hf:Ā p k:=hp.coprime_iff_not_dvd.2 fun h=>Dt (fE h (ϗ hk));rw[jk Hf,Ŕ];ring
   rw[wa,←one_add_mul,PH,jk go,Ŕ,Ŕ];have Dz:(þ m:ℝ)≠0:=by exact_mod_cast(ϫ.2 (Ρ mc)).ne'
   rw[DA]at tl⊢;field_simp[tl.ne',Dz];ring
lemma jp(N:ℕ)(hN:1≤N):Real.log (N:ℝ)≤∑n∈À 1 N,(1:ℝ)/(n:ℝ):=by
 induction N,hN using Ś with
 |base=>simp
 |succ k hk ih=>
  have cv:À 1 (k+1)=insert (k+1) (À 1 k):=by ext x;simp only[Ã,Ć];omega
  rw[cv,û (by simp)];have rg:(0:ℝ)<(k:ℝ):=by exact_mod_cast hk
  have cy:Real.log ((k+1:ℕ):ℝ)-Real.log (k:ℝ)≤1/(k:ℝ):=by
   rw[←cI (by positivity) rg.ne'];have h1:=Ń (by positivity:(0:ℝ)<((k+1:ℕ):ℝ)/(k:ℝ));have h2:((k+1:ℕ):ℝ)/(k:ℝ)-1=1/(k:ℝ):=by push_cast;field_simp[rg.ne'];ring
   linarith only[h1,h2]
  have zu:∀m:ℕ,1≤ m→Real.log ((m+1:ℕ):ℝ)≤∑n∈À 1 m,(1:ℝ)/(n:ℝ):=by
   intro m hm;induction m,hm using Ś with
   |base=>simp only[Finset.Icc_self,cs,ϐ,Gc];norm_num;linarith only[Ń (by norm_num:(0:ℝ)<2)]
   |succ j hj PI=>
    have Jy:À 1 (j+1)=insert (j+1) (À 1 j):=by ext x;simp only[Ã,Ć];omega
    rw[Jy,û (by simp)];have rh:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
    have P0:Real.log ((j+2:ℕ):ℝ)-Real.log ((j+1:ℕ):ℝ)≤1/((j+1:ℕ):ℝ):=by
     rw[←cI (by positivity) rh.ne'];have h1:=Ń (by positivity:(0:ℝ)<((j+2:ℕ):ℝ)/((j+1:ℕ):ℝ));have h2:((j+2:ℕ):ℝ)/((j+1:ℕ):ℝ)-1=1/((j+1:ℕ):ℝ):=by push_cast;field_simp[rh.ne'];ring
     linarith only[h1,h2]
    linarith only[PI,P0]
  have al:Real.log ((k+1:ℕ):ℝ)≤Real.log ((k+2:ℕ):ℝ):=é (by positivity) (by push_cast;linarith);have hs:=zu (k+1) (by omega);rw[cv,û (by simp)]at hs;linarith only[al,hs]
lemma gp(Z:ℕ)(hZ:1≤Z):∑n∈À 1 Z,(1:ℝ)/(n:ℝ)≤∑r∈(À 1 Z).filter Ε,(1:ℝ)/(þ r:ℝ):=by
 let pX:ℕ→ℕ:=fun n=>∏p∈n.primeFactors,p;have zA:∀n∈À 1 Z,Ε (pX n):=fun n _=>by
  have wF:∀s:ĥ ℕ,(∀p∈s,p.Prime)→Ε (∏p∈s,p):=by intro s hs;induction s using sU with|empty=>simp[squarefree_one]|@insert p s Oq ih=>rw[Finset.prod_insert Oq];have hp:=hs p (Finset.mem_insert_self p s);have go:Ā p (∏q∈s,q):=N1 fun q hq=>(Nat.coprime_primes hp (hs q (o1 hq))).2 (fun h=>Oq (h▸hq));exact(lM go).2 ⟨hp.squarefree,ih fun q hq=>hs q (o1 hq)⟩
  exact wF n.primeFactors fun p hp=>č hp
 have qs:∀n∈À 1 Z,pX n∣n:=fun n hn=>by
  have kh:n≠0:=by have:=(Ã.1 hn).1;omega
  exact Nat.prod_primeFactors_dvd n
 have ws:∀n∈À 1 Z,pX n∈(À 1 Z).filter Ε:=fun n hn=>by have gm:=(Ã.1 hn).1;have FU:=(Ã.1 hn).2;have dB:0<pX n:=Finset.prod_pos fun p hp=>(č hp).pos;have al:pX n≤n:=ē (by omega) (qs n hn);exact Á.2 ⟨Ã.2 ⟨dB,al.trans FU⟩,zA n hn⟩
 rw[←Ϫ ws];refine Í fun r hr=>?_;have iT:=Á.1 hr;have k7:1≤r:=(Ã.1 iT.1).1;have wt:Ε r:=iT.2;let F:ℕ→(r.primeFactors→fo (Z+1)):=fun n p=>⟨min (n.factorization p.1) Z,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩;have Fi:dI F ((À 1 Z).filter (fun n=>pX n=r):q9 ℕ):=by
  intro a ha b hb dp;have oO:=(Ã.1 (Á.1 ha).1).1;have R6:=(Ã.1 (Á.1 ha).1).2;have M':pX a=r:=(Á.1 ha).2;have yO:=(Ã.1 (Á.1 hb).1).1;have R5:=(Ã.1 (Á.1 hb).1).2;have QI:pX b=r:=(Á.1 hb).2;have Hk:a.primeFactors=r.primeFactors:=by
   rw[←M'];simp only[pX];ext p;simp only[Τ,Su,g0];constructor;·intro⟨hp,P7,_⟩;refine⟨hp,io _ (Τ.2 ⟨hp,P7,by omega⟩),?_⟩;intro⟨q,hq,G_⟩;exact hq.1.ne_zero G_
   ·intro⟨hp,ic,_⟩;rcases(hp.prime.dvd_finset_prod_iff id).1 ic with⟨q,hq,hpq⟩;have FR:p=q:=(gw hp (č hq)).1 hpq;subst FR;exact Τ.1 hq
  have Hi:b.primeFactors=r.primeFactors:=by
   rw[←QI];simp only[pX];ext p;simp only[Τ,Su,g0];constructor;·intro⟨hp,P6,_⟩;refine⟨hp,io _ (Τ.2 ⟨hp,P6,by omega⟩),?_⟩;intro⟨q,hq,G_⟩;exact hq.1.ne_zero G_
   ·intro⟨hp,ic,_⟩;rcases(hp.prime.dvd_finset_prod_iff id).1 ic with⟨q,hq,hpq⟩;have FR:p=q:=(gw hp (č hq)).1 hpq;subst FR;exact Τ.1 hq
  apply pO (by omega) (by omega);intro p;by_cases n4:p∈r.primeFactors
  ·have Ek:a.factorization p≤Z:=by have h1:2^(a.factorization p)≤p^(a.factorization p):=c' (č n4).two_le _;have h2:p^(a.factorization p)≤a:=ē (by omega) (bq a p);have h3:a.factorization p<2^(a.factorization p):=kY;omega
   have Ei:b.factorization p≤Z:=by have h1:2^(b.factorization p)≤p^(b.factorization p):=c' (č n4).two_le _;have h2:p^(b.factorization p)≤b:=ē (by omega) (bq b p);have h3:b.factorization p<2^(b.factorization p):=kY;omega
   have ϭ:=vr (fun f:r.primeFactors→fo (Z+1)=>(f ⟨p,n4⟩).1) dp;simp only[F,lI Ek,lI Ei]at ϭ;exact ϭ
  ·have Nd:a.factorization p=0:=nK.1 (by rw[gU,Hk];exact n4);have F2:b.factorization p=0:=nK.1 (by rw[gU,Hi];exact n4);rw[Nd,F2]
 have lf:∀n∈(À 1 Z).filter (fun n=>pX n=r),(1:ℝ)/(n:ℝ)=∏p:r.primeFactors,((1:ℝ)/(p.1:ℝ))^(F n p).1:=by
  intro n hn;have gm:=(Ã.1 (Á.1 hn).1).1;have FU:=(Ã.1 (Á.1 hn).1).2;have LZ:pX n=r:=(Á.1 hn).2;have Hh:n.primeFactors=r.primeFactors:=by
   rw[←LZ];simp only[pX];ext p;simp only[Τ,Su,g0];constructor;·intro⟨hp,He,_⟩;refine⟨hp,io _ (Τ.2 ⟨hp,He,by omega⟩),?_⟩;intro⟨q,hq,G_⟩;exact hq.1.ne_zero G_
   ·intro⟨hp,ic,_⟩;rcases(hp.prime.dvd_finset_prod_iff id).1 ic with⟨q,hq,hpq⟩;have FR:p=q:=(gw hp (č hq)).1 hpq;subst FR;exact Τ.1 hq
  have FX:(n:ℝ)=∏p:r.primeFactors,(p.1:ℝ)^(F n p).1:=by
   have wW:n=∏p∈r.primeFactors,p^(n.factorization p):=by rw[←Hh];exact(lN (by omega:n≠0)).symm
   conv_lhs=>rw[wW]
   rw[h_,←Finset.prod_attach];refine ϝ rfl fun p _=>?_;have al:n.factorization p.1≤Z:=by have h1:2^(n.factorization p.1)≤p.1^(n.factorization p.1):=c' (č p.2).two_le _;have h2:p.1^(n.factorization p.1)≤n:=ē (by omega) (bq n p.1);have h3:n.factorization p.1<2^(n.factorization p.1):=kY;omega
   simp[F,lI al]
  rw[FX,Ť,←pS];refine ϝ rfl fun p _=>by rw[Ť,inv_pow]
 have n7:∀n∈(À 1 Z).filter (fun n=>pX n=r),∀p:r.primeFactors,1≤(F n p).1:=by intro n hn p;have gm:=(Ã.1 (Á.1 hn).1).1;have LZ:pX n=r:=(Á.1 hn).2;have n4:p.1.Prime:=č p.2;have ic:p.1∣n:=fE (oY p.2) (LZ▸qs n (Á.1 hn).1);have dB:0<n.factorization p.1:=n4.factorization_pos_of_dvd (by omega) ic;simp only[F];omega
 let S_idx:ĥ (r.primeFactors→fo (Z+1)):=İ.filter (fun f=>∀p:r.primeFactors,1≤(f p).1);calc∑n∈(À 1 Z).filter (fun n=>pX n=r),(1:ℝ)/(n:ℝ)=∑n∈(À 1 Z).filter (fun n=>pX n=r),∏p:r.primeFactors,((1:ℝ)/(p.1:ℝ))^(F n p).1:=Å rfl lf
 _=∑f∈((À 1 Z).filter (fun n=>pX n=r)).image F,∏p:r.primeFactors,((1:ℝ)/(p.1:ℝ))^(f p).1:=(Ĭ (f:=fun f:r.primeFactors→fo (Z+1)=>∏p:r.primeFactors,((1:ℝ)/(p.1:ℝ))^(f p).1) Fi).symm
 _≤∑f∈S_idx,∏p:r.primeFactors,((1:ℝ)/(p.1:ℝ))^(f p).1:=by refine Ð (fun f hf=>?_) (fun _ _ _=>Finset.prod_nonneg fun _ _=>by positivity);rcases ù.1 hf with⟨n,hn,rfl⟩;exact Á.2 ⟨bZ _,n7 n hn⟩
 _=∏p:r.primeFactors,∑e∈(İ:ĥ (fo (Z+1))).filter (fun e=>1≤e.1),((1:ℝ)/(p.1:ℝ))^e.1:=by
  have rV:∏p:r.primeFactors,∑e∈(İ:ĥ (fo (Z+1))).filter (fun e=>1≤e.1),((1:ℝ)/(p.1:ℝ))^e.1=∏p:r.primeFactors,∑e:fo (Z+1),if 1≤e.1 then((1:ℝ)/(p.1:ℝ))^e.1 else 0:=ϝ rfl fun p _=>ë _ _;rw[rV,lQ,show S_idx=İ.filter (fun f:r.primeFactors→fo (Z+1)=>∀p,1≤(f p).1)from rfl,ë];refine Å rfl fun f _=>?_;by_cases hf:∀p:r.primeFactors,1≤(f p).1;·rw[ĉ hf];exact ϝ rfl fun p _=>(ĉ (hf p)).symm
  ·rw[ø hf];push_neg at hf;rcases hf with⟨p₀,Hb⟩;symm;exact Finset.prod_eq_zero (bZ p₀) (ø (nH.2 Hb))
 _≤∏p:r.primeFactors,((1:ℝ)/((p.1:ℝ)-1)):=by
  refine jT (fun p _=>ą fun _ _=>by positivity) fun p _=>?_;have qv:(2:ℝ)≤(p.1:ℝ):=by exact_mod_cast(č p.2).two_le
  have lk:0<(1:ℝ)/(p.1:ℝ):=by positivity
  have m8:(1:ℝ)/(p.1:ℝ)<1:=by rw[div_lt_one (by linarith only[qv])];linarith only[qv]
  have mw:∑e∈(İ:ĥ (fo (Z+1))).filter (fun e=>1≤e.1),((1:ℝ)/(p.1:ℝ))^e.1≤∑k∈É Z,((1:ℝ)/(p.1:ℝ))^(k+1):=by
   have gn:dI (fun e:fo (Z+1)=>e.1-1) (((İ:ĥ (fo (Z+1))).filter (fun e=>1≤e.1):ĥ (fo (Z+1))):q9 (fo (Z+1))):=by intro a ha b hb dp;have oO:1≤a.1:=(Á.1 ha).2;have yO:1≤b.1:=(Á.1 hb).2;dsimp only at dp;exact Fin.ext (by omega)
   have ϭ:∑e∈(İ:ĥ (fo (Z+1))).filter (fun e=>1≤e.1),((1:ℝ)/(p.1:ℝ))^e.1=∑k∈((İ:ĥ (fo (Z+1))).filter (fun e=>1≤e.1)).image (fun e=>e.1-1),((1:ℝ)/(p.1:ℝ))^(k+1):=by rw[Ĭ gn];refine Å rfl fun e he=>?_;have B_:1≤e.1:=(Á.1 he).2;rw[ő B_]
   rw[ϭ];refine Ð (fun k hk=>?_) (fun _ _ _=>by positivity);rcases ù.1 hk with⟨e,he,rfl⟩;have B_:1≤e.1:=(Á.1 he).2;exact ð.2 (by omega)
  have xs:∑k∈É Z,((1:ℝ)/(p.1:ℝ))^(k+1)≤1/((p.1:ℝ)-1):=by
   have wC:∑k∈É Z,((1:ℝ)/(p.1:ℝ))^(k+1)=((1:ℝ)/(p.1:ℝ))*∑k∈É Z,((1:ℝ)/(p.1:ℝ))^k:=by rw[Ü];refine Å rfl fun k _=>by rw[pow_succ']
   rw[wC,By m8.ne];have h1:0<1-(1:ℝ)/(p.1:ℝ):=by linarith only[m8]
   have h2:((1:ℝ)/(p.1:ℝ))^Z-1≤0:=by have:=pow_le_one₀ lk.le m8.le (n:=Z);linarith only[this]
   have h3:(((1:ℝ)/(p.1:ℝ))^Z-1)/((1:ℝ)/(p.1:ℝ)-1)≤1/(1-(1:ℝ)/(p.1:ℝ)):=by rw[show(((1:ℝ)/(p.1:ℝ))^Z-1)/((1:ℝ)/(p.1:ℝ)-1)=(1-((1:ℝ)/(p.1:ℝ))^Z)/(1-(1:ℝ)/(p.1:ℝ))by rw[←NV];congr 1<;>ring];exact ý (by linarith only[ka lk.le Z,lk]) h1.le
   calc((1:ℝ)/(p.1:ℝ))*((((1:ℝ)/(p.1:ℝ))^Z-1)/((1:ℝ)/(p.1:ℝ)-1))≤((1:ℝ)/(p.1:ℝ))*(1/(1-(1:ℝ)/(p.1:ℝ))):=Ç h3 lk.le
   _=1/((p.1:ℝ)-1):=by field_simp[(by linarith only[qv,lk,m8]:(p.1:ℝ)≠0),(by linarith only[qv,lk,m8]:(p.1:ℝ)-1≠0)]
  exact mw.trans xs
 _=(1:ℝ)/(þ r:ℝ):=by
  have LU:(þ r:ℝ)=∏p:r.primeFactors,((p.1:ℝ)-1):=by
   have zB:r=∏p∈r.primeFactors,p:=by
    have h1:=(lN wt.ne_zero).symm;conv_lhs=>rw[h1]
    refine ϝ rfl fun p hp=>?_;have n4:=č hp;have Aa:r.factorization p≤1:=by
     by_contra e7;push_neg at e7;have f7:p*p∣r:=by rw[←F9];exact fE (f1 p e7) (bq r p)
     exact n4.not_isUnit (wt p f7)
    have n7:1≤r.factorization p:=n4.factorization_pos_of_dvd wt.ne_zero (oY hp);have MP:r.factorization p=1:=by omega
    dsimp only;rw[MP,ys]
   have C3:=Nat.totient_eq_mul_prod_factors r;have vX:(þ r:ℝ)=(r:ℝ)*∏p∈r.primeFactors,(1-1/(p:ℝ)):=by have:=vr (Rat.cast:ℚ→ℝ) C3;simp only[Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv]at this;simpa[Ť]using this
   rw[vX];conv_lhs=>arg 1;rw[zB,h_]
   rw[←gZ,←Finset.prod_coe_sort];refine ϝ rfl fun p _=>?_;have P':(p.1:ℝ)≠0:=by exact_mod_cast(č p.2).ne_zero
   field_simp[P']
  rw[LU,Ť,←pS];refine ϝ rfl fun p _=>by rw[Ť]
lemma dy{A B:ℝ}(hA:2≤A)(Fk:2≤B-A){Z:ℕ}(hZ:2≤Z):(((À ⌈A⌉₊ ⌊B⌋₊).filter Õ).card:ℝ)≤(Z:ℝ)+(B-A)/Real.log (Z:ℝ)+2*(Z:ℝ)^2:=by
 set I:=À ⌈A⌉₊ ⌊B⌋₊;set S_sq:=(À 1 Z).filter Ε;set G:ℝ:=∑r∈S_sq,(1:ℝ)/(þ r:ℝ);have Cj:Real.log (Z:ℝ)≤G:=(jp Z (by omega)).trans (gp Z (by omega));have oF:0<Real.log (Z:ℝ):=fP (by exact_mod_cast(by omega:1<Z));have nB:0<G:=ä oF Cj;let y:ℕ→ℝ:=fun r=>if r∈S_sq then(μ r:ℝ)/((þ r:ℝ)*G)else 0;let lam:ℕ→ℝ:=fun d=>if d∈À 1 Z then(d:ℝ)*∑m∈À 1 (Z/d),(μ m:ℝ)*y (d*m)else 0;have PO:∀r∈À 1 Z,∑d∈(À 1 Z).filter (fun d=>r∣d),lam d/(d:ℝ)=y r:=by
  intro r hr;have k7:1≤r:=(Ã.1 hr).1;have R1:r≤Z:=(Ã.1 hr).2;have w_:(À 1 Z).filter (fun d=>r∣d)=(À 1 (Z/r)).image (fun k=>r*k):=by
   ext d;simp only[Á,Ã,ù];constructor
   ·rintro⟨⟨iA,MX⟩,⟨k,rfl⟩⟩;refine⟨k,⟨?_,(ō (by omega)).2 (by linarith only[MX])⟩,rfl⟩;by_contra rg;have:k=0:=by omega
    subst this;simp at iA
   ·rintro⟨k,⟨jZ,Ms⟩,rfl⟩;exact⟨⟨by nlinarith only[k7,jZ],by rw[Ľ];exact(ō (by omega)).1 Ms⟩,bJ r k⟩
  rw[w_,Ĭ (fun a _ b _ dp=>h8 (by omega:r≠0) dp)];have f8:∑k∈À 1 (Z/r),lam (r*k)/((r*k:ℕ):ℝ)=∑k∈À 1 (Z/r),∑m∈À 1 (Z/(r*k)),(μ m:ℝ)*y (r*(k*m)):=by
   refine Å rfl fun k hk=>?_;have jZ:=(Ã.1 hk).1;have Ms:=(Ã.1 hk).2;have zz:r*k∈À 1 Z:=Ã.2 ⟨by nlinarith only[k7,jZ],by rw[Ľ];exact(ō (by omega)).1 Ms⟩;have LG:((r*k:ℕ):ℝ)≠0:=by exact_mod_cast(by nlinarith only[k7,jZ]:r*k≠0)
   simp only[lam,ĉ zz,mul_div_cancel_left₀ _ LG];refine Å rfl fun m _=>by rw[ř]
  rw[f8];have wq:∑k∈À 1 (Z/r),∑m∈À 1 (Z/(r*k)),(μ m:ℝ)*y (r*(k*m))=∑n∈À 1 (Z/r),y (r*n)*∑m∈n.divisors,(μ m:ℝ):=by
   let P:=(À 1 (Z/r)×ˢÀ 1 (Z/r)).filter (fun p=>p.1*p.2≤Z/r);have md:∑k∈À 1 (Z/r),∑m∈À 1 (Z/(r*k)),(μ m:ℝ)*y (r*(k*m))=∑p∈P,(μ p.2:ℝ)*y (r*(p.1*p.2)):=by
    rw[ë,Finset.sum_product];refine Å rfl fun k hk=>?_;rw[←ë];refine Å ?_ (fun _ _=>rfl);ext m;simp only[Ã,Á];have jZ:=(Ã.1 hk).1;constructor;·intro⟨et,DU⟩;have h1:m*(r*k)≤Z:=(ō (by nlinarith only[k7,jZ])).1 DU;have h2:k*m≤Z/r:=(ō (by omega)).2 (by linarith only[h1]);exact⟨⟨et,Ĉ (i5 m (by omega)) h2⟩,h2⟩
    ·intro⟨⟨et,_⟩,yM⟩;have h1:k*m*r≤Z:=(ō (by omega)).1 yM;exact⟨et,(ō (by nlinarith only[k7,jZ])).2 (by linarith only[h1])⟩
   have rV:∑n∈À 1 (Z/r),y (r*n)*∑m∈n.divisors,(μ m:ℝ)=∑p∈P,(μ p.2:ℝ)*y (r*(p.1*p.2)):=by
    have h1:∑n∈À 1 (Z/r),y (r*n)*∑m∈n.divisors,(μ m:ℝ)=∑n∈À 1 (Z/r),∑m∈n.divisors,(μ m:ℝ)*y (r*n):=by refine Å rfl fun n _=>by rw[Ü];refine Å rfl fun m _=>by ring
    rw[h1];symm;rw[←Ϫ (g:=fun p:ℕ×ℕ=>p.1*p.2) (t:=À 1 (Z/r))]
    ·refine Å rfl fun n hn=>?_;have gm:=(Ã.1 hn).1;have FU:=(Ã.1 hn).2;have sy:P.filter (fun p=>p.1*p.2=n)=n.divisors.image (fun m=>(n/m,m)):=by
      ext⟨k,m⟩;simp only[Á,į,Ã,ù,Ϸ,Prod.mk.injEq,P];constructor;·rintro⟨⟨⟨⟨jZ,_⟩,⟨et,_⟩⟩,_⟩,yM⟩;refine⟨m,⟨⟨k,by linarith only[yM]⟩,by omega⟩,?_,rfl⟩;rw[←yM,yC k (by omega)]
      ·rintro⟨m',⟨jt,_⟩,rfl,rfl⟩;have et:1≤ m':=Ō jt (by omega);have jZ:1≤n/m':=bs (ē (by omega) jt) et;have jJ:n/m'*m'=n:=lO jt;refine⟨⟨⟨⟨jZ,(CB n m').trans FU⟩,⟨et,(ē (by omega) jt).trans FU⟩⟩,by linarith only[FU,jJ]⟩,jJ⟩
     rw[sy,Ĭ (fun a _ b _ dp=>(Prod.mk.inj dp).2)];refine Å rfl fun m hm=>?_;rw[lO (ϗ hm)]
    ·intro p hp;have Ot:=Á.1 hp;have Dt:=į.1 Ot.1;exact Ã.2 ⟨by nlinarith only[(Ã.1 Dt.1).1,(Ã.1 Dt.2).1,Dt],Ot.2⟩
   rw[md,rV]
  rw[wq];have tn:∀n:ℕ,1≤n→∑m∈n.divisors,(μ m:ℝ)=if n=1 then 1 else 0:=by
   intro n hn;have I':∑m∈n.divisors,(μ m:ℤ)=if n=1 then 1 else 0:=by
    have h:=y9;have h':=congr_fun (vr DFunLike.coe h) n;simp only[y8,y7,y5,y6,mul_ite,ž,ϕ]at h';have eM:∑x∈n.divisorsAntidiagonal,μ x.1*↑(if x.2=0 then(0:ℕ)else 1)=∑m∈n.divisors,μ m:=by
     rw[←Nat.sum_divisorsAntidiagonal (f:=fun a _=>μ a)];refine Å rfl fun x hx=>?_;have rd:x.2≠0:=by intro h0;have:=(Nat.mem_divisorsAntidiagonal.1 hx).1;rw[h0,ϕ]at this;omega
     simp[rd]
    rw[←eM];exact h'
   have:=vr (Int.cast:ℤ→ℝ) I';simp only[Int.cast_sum,Int.cast_ite,Int.cast_one,Gh]at this;exact this
  have lz:1∈À 1 (Z/r):=Ã.2 ⟨ň,(ō (by omega)).2 (by linarith)⟩;rw[bg 1];·rw[tn 1 ň,ĉ rfl,ž,ž]
  ·intro n hn gm;rw[tn n (Ã.1 hn).1,ø gm,ϕ]
  ·intro h;exact absurd lz h
 have fx:lam 1=1:=by
  have lz:1∈À 1 Z:=Ã.2 ⟨ň,by omega⟩;simp only[lam,ĉ lz,ϐ,Ċ,Nat.div_one,Ċ];have eM:∑m∈À 1 Z,(μ m:ℝ)*y m=(1/G)*∑m∈S_sq,(1:ℝ)/(þ m:ℝ):=by
   rw[Ü,show S_sq=(À 1 Z).filter Ε from rfl,ë];refine Å rfl fun m hm=>?_;by_cases w4:Ε m
   ·have Ma:m∈S_sq:=Á.2 ⟨hm,w4⟩;simp only[y,ĉ Ma,ĉ w4];have w3:(μ m:ℝ)*(μ m:ℝ)=1:=by
     have:μ m*μ m=1:=by rw[Λ w4,←F9,←l5,Ľ,l5];norm_num
     exact_mod_cast this
    have dn:(μ m:ℝ)*((μ m:ℝ)/((þ m:ℝ)*G))=((μ m:ℝ)*(μ m:ℝ))/((þ m:ℝ)*G):=by ring
    rw[dn,w3];ring
   ·have Ma:m∉S_sq:=fun h=>w4 (Á.1 h).2;simp[y,Ma,w4]
  rw[eM,FA nB.ne']
 have f9:∀d∈À 1 Z,|lam d|≤1:=by
  intro d hd;have iA:=(Ã.1 hd).1;have MX:=(Ã.1 hd).2;by_cases xy:Ε d
  ·simp only[lam,ĉ hd];have a':∀m∈À 1 (Z/d),(μ m:ℝ)*y (d*m)=if Ε m∧Ā d m then((μ d:ℝ)/((þ d:ℝ)*G))*(1/(þ m:ℝ))else 0:=by
    intro m hm;have et:=(Ã.1 hm).1;have DU:=(Ã.1 hm).2;have Ex:d*m≤Z:=by rw[Ľ];exact(ō (by omega)).1 DU
    have AA:d*m∈À 1 Z:=Ã.2 ⟨by nlinarith only[iA,et],Ex⟩;by_cases bE:Ε m∧Ā d m
    ·have Ew:Ε (d*m):=(lM bE.2).2 ⟨xy,bE.1⟩;have xz:d*m∈S_sq:=Á.2 ⟨AA,Ew⟩;simp only[ĉ bE,y,ĉ xz,jk bE.2,Ŕ];have zZ:(μ (d*m):ℝ)=(μ d:ℝ)*(μ m:ℝ):=by exact_mod_cast y_.map_mul_of_coprime bE.2
     have w3:(μ m:ℝ)*(μ m:ℝ)=1:=by
      have:μ m*μ m=1:=by rw[Λ bE.1,←F9,←l5,Ľ,l5];norm_num
      exact_mod_cast this
     rw[zZ];have kz:(μ m:ℝ)*((μ d:ℝ)*(μ m:ℝ)/((þ d:ℝ)*(þ m:ℝ)*G))=((μ m:ℝ)*(μ m:ℝ))*((μ d:ℝ)/((þ d:ℝ)*G)*(1/(þ m:ℝ))):=by ring
     rw[kz,w3,Ċ]
    ·have iw:¬Ε (d*m):=fun f7=>by apply bE;refine⟨f7.of_mul_right,?_⟩;rw[pP];by_contra bQ;obtain⟨p,hp,Os⟩:=š bQ;have kC:p*p∣d*m:=mul_dvd_mul (fE Os (ϸ d m)) (fE Os (ed d m));exact hp.not_isUnit (f7 p kC)
     have xz:d*m∉S_sq:=fun h=>iw (Á.1 h).2;simp[ø bE,y,xz]
   rw[Å rfl a',←ë,←Ü];set S_m:=(À 1 (Z/d)).filter (fun m=>Ε m∧Ā d m);have AV:|(μ d:ℝ)|=1:=by rw[Λ xy];simp
   have zM:(0:ℝ)<(þ d:ℝ):=by exact_mod_cast ϫ.2 (by omega)
   have s9:0≤∑m∈S_m,(1:ℝ)/(þ m:ℝ):=ą fun _ _=>by positivity
   have AW:|(d:ℝ)*((μ d:ℝ)/((þ d:ℝ)*G)*∑m∈S_m,(1:ℝ)/(þ m:ℝ))|=((d:ℝ)/(þ d:ℝ)*∑m∈S_m,(1:ℝ)/(þ m:ℝ))/G:=by rw[a7,a7,bB,AV,Į (by exact_mod_cast(by omega:0<d)),Į (rl zM nB),ă s9];ring
   rw[AW,ό nB,←cL xy,kk];have gn:dI (fun p:ℕ×ℕ=>p.1*p.2) ((d.divisors×ˢS_m:ĥ (ℕ×ℕ)):q9 (ℕ×ℕ)):=by intro⟨cC,m₁⟩h₁⟨cM,m₂⟩h₂ ϭ;have ie:cC∣d:=ϗ (į.1 h₁).1;have wZ:Ā d m₁:=(Á.1 (į.1 h₁).2).2.2;have iW:cM∣d:=ϗ (į.1 h₂).1;have wY:Ā d m₂:=(Á.1 (į.1 h₂).2).2.2;have IS:Ā cC m₂:=wY.coprime_dvd_left ie;have IR:Ā cM m₁:=wZ.coprime_dvd_left iW;have iA:cC∣cM:=IS.dvd_of_dvd_mul_right (by dsimp only at ϭ;rw[←ϭ];exact bJ cC m₁);have pt:cM∣cC:=IR.dvd_of_dvd_mul_right (by dsimp only at ϭ;rw[ϭ];exact bJ cM m₂);have xo:cC=cM:=Nat.dvd_antisymm iA pt;subst xo;have rg:cC≠0:=Nat.ne_of_gt (Ō ie (by omega));exact Prod.ext rfl (h8 rg ϭ)
   have m9:∑p∈d.divisors×ˢS_m,(1:ℝ)/(þ p.1:ℝ)*((1:ℝ)/(þ p.2:ℝ))=∑p∈d.divisors×ˢS_m,(1:ℝ)/(þ (p.1*p.2):ℝ):=by refine Å rfl fun⟨k,m⟩yM=>?_;have hk:k∣d:=ϗ (į.1 yM).1;have hm:Ā d m:=(Á.1 (į.1 yM).2).2.2;rw[jk (hm.coprime_dvd_left hk),Ŕ];ring
   rw[←jS,m9,←Ĭ (f:=fun r=>(1:ℝ)/(þ r:ℝ)) gn];refine Ð (fun r hr=>?_) (fun _ _ _=>by positivity);rcases ù.1 hr with⟨⟨k,m⟩,yM,rfl⟩;have hk:k∣d:=ϗ (į.1 yM).1;have z2:=Á.1 (į.1 yM).2;have jZ:1≤k:=Ō hk (by omega);have tw:k≤d:=ē (by omega) hk;have et:=(Ã.1 z2.1).1;have DU:m≤Z/d:=(Ã.1 z2.1).2;have D4:k*m≤Z:=Ĉ (ao m tw) (by rw[Ľ];exact(ō (by omega)).1 DU);have D3:Ε (k*m):=(lM (z2.2.2.coprime_dvd_left hk)).2 ⟨xy.squarefree_of_dvd hk,z2.2.1⟩;exact Á.2 ⟨Ã.2 ⟨by nlinarith only[jZ,et],D4⟩,D3⟩
  ·have f5:lam d=0:=by
    simp only[lam,ĉ hd];suffices h:∑m∈À 1 (Z/d),(μ m:ℝ)*y (d*m)=0 by rw[h,ϕ]
    refine Ş fun m _=>?_;have iw:¬Ε (d*m):=fun h=>xy h.of_mul_left;have xz:d*m∉S_sq:=fun h=>iw (Á.1 h).2;simp[y,xz]
   rw[f5,oo];norm_num
 have FT:((I.filter Õ).card:ℝ)≤(Z:ℝ)+∑n∈I,(∑d∈(À 1 Z).filter (fun d=>d∣n),lam d)^2:=by
  have aI:(I.filter Õ).card=((I.filter Õ).filter (fun p=>p≤Z)).card+((I.filter Õ).filter (fun p=>¬p≤Z)).card:=by rw[←Finset.card_union_of_disjoint (dP.2 fun _ _ h1 h2=>h2 h1),k6]
  rw[aI,Α];have me:(((I.filter Õ).filter (fun p=>p≤Z)).card:ℝ)≤(Z:ℝ):=by
   have ņ:(I.filter Õ).filter (fun p=>p≤Z)⊆À 1 Z:=fun p hp=>by have wR:=Á.1 hp;have n4:=(Á.1 wR.1).2;exact Ã.2 ⟨n4.pos,wR.2⟩
   exact_mod_cast(Ĝ ņ).trans (by simp)
  have vp:(((I.filter Õ).filter (fun p=>¬p≤Z)).card:ℝ)≤∑n∈I,(∑d∈(À 1 Z).filter (fun d=>d∣n),lam d)^2:=by
   have h1:(((I.filter Õ).filter (fun p=>¬p≤Z)).card:ℝ)=∑n∈(I.filter Õ).filter (fun p=>¬p≤Z),(∑d∈(À 1 Z).filter (fun d=>d∣n),lam d)^2:=by
    calc(((I.filter Õ).filter (fun p=>¬p≤Z)).card:ℝ)=∑_p∈(I.filter Õ).filter (fun p=>¬p≤Z),(1:ℝ):=by rw[Ę,ŗ,ž]
    _=∑n∈(I.filter Õ).filter (fun p=>¬p≤Z),(∑d∈(À 1 Z).filter (fun d=>d∣n),lam d)^2:=by
     refine Å rfl fun p hp=>?_;have wR:=Á.1 hp;have n4:=(Á.1 wR.1).2;have P4:Z<p:=ix wR.2;have Ik:(À 1 Z).filter (fun d=>d∣p)={1}:=by
      ext d;simp only[Á,Ã,ct];constructor
      ·rintro⟨⟨_,MX⟩,QA⟩;rcases n4.eq_one_or_self_of_dvd d QA with rfl|rfl;·rfl
       ·omega
      ·rintro rfl;exact⟨⟨ň,by omega⟩,one_dvd p⟩
     rw[Ik,cs,fx,fM]
   rw[h1];refine Ð (fun p hp=>(Á.1 (Á.1 hp).1).1) (fun _ _ _=>ĝ _)
  linarith
 have qx:∀L:ℕ,1≤L→(((I.filter (fun n=>L∣n)).card:ℝ))≤(B-A)/(L:ℝ)+1:=by
  intro L hL;have Fc:(0:ℝ)<(L:ℝ):=by exact_mod_cast hL
  by_cases bQ:(I.filter (fun n=>L∣n)).Nonempty
  ·have ņ:I.filter (fun n=>L∣n)⊆(À ⌈A/(L:ℝ)⌉₊ ⌊B/(L:ℝ)⌋₊).image (fun k=>L*k):=by intro n hn;have L2:=Á.1 hn;rcases L2.2 with⟨k,rfl⟩;have h1:A≤((L*k:ℕ):ℝ):=aE (Ã.1 L2.1).1;have h2:((L*k:ℕ):ℝ)≤B:=(by exact_mod_cast(Ã.1 L2.1).2:((L*k:ℕ):ℝ)≤(⌊B⌋₊:ℝ)).trans (ŋ (by linarith));push_cast at h1 h2;exact ù.2 ⟨k,Ã.2 ⟨dK.2 ((ĩ Fc).2 (by linarith)),aS ((Ţ Fc).2 (by linarith))⟩,rfl⟩
   have me:(I.filter (fun n=>L∣n)).card≤(À ⌈A/(L:ℝ)⌉₊ ⌊B/(L:ℝ)⌋₊).card:=(Ĝ ņ).trans eG;rw[ŀ]at me;by_cases al:⌈A/(L:ℝ)⌉₊≤⌊B/(L:ℝ)⌋₊
   ·have vp:((⌊B/(L:ℝ)⌋₊+1-⌈A/(L:ℝ)⌉₊:ℕ):ℝ)=(⌊B/(L:ℝ)⌋₊:ℝ)+1-(⌈A/(L:ℝ)⌉₊:ℝ):=by rw[ſ (by omega)];push_cast;ring
    have qN:(⌊B/(L:ℝ)⌋₊:ℝ)≤B/(L:ℝ):=ŋ (fF (by linarith only[hA,Fk]) Fc.le);have AN:A/(L:ℝ)≤(⌈A/(L:ℝ)⌉₊:ℝ):=Υ _;have eu:B/(L:ℝ)-A/(L:ℝ)=(B-A)/(L:ℝ):=(F8 B A _).symm;have EL:((I.filter (fun n=>L∣n)).card:ℝ)≤((⌊B/(L:ℝ)⌋₊+1-⌈A/(L:ℝ)⌉₊:ℕ):ℝ):=by exact_mod_cast me
    linarith only[vp,qN,AN,eu,EL]
   ·have:⌊B/(L:ℝ)⌋₊+1-⌈A/(L:ℝ)⌉₊=0:=by omega
    rw[this]at me;simp[sP me];positivity
  ·rw[Ϟ.1 bQ];simp;positivity
 have kK:∑n∈I,(∑d∈(À 1 Z).filter (fun d=>d∣n),lam d)^2=∑ģ∈À 1 Z,∑ħ∈À 1 Z,lam ģ*lam ħ*((I.filter (fun n=>aF ģ ħ∣n)).card:ℝ):=by
  calc
  ∑n∈I,(∑d∈(À 1 Z).filter (fun d=>d∣n),lam d)^2=∑n∈I,∑ģ∈À 1 Z,∑ħ∈À 1 Z,if aF ģ ħ∣n then lam ģ*lam ħ else 0:=by
   refine Å rfl fun n _=>?_;rw[sq,kk,ë];refine Å rfl fun ģ _=>?_;by_cases h1:ģ∣n
   ·rw[ĉ h1,ë];refine Å rfl fun ħ _=>?_;by_cases h2:ħ∣n;·simp[h2,Nat.lcm_dvd h1 h2]
    ·have iw:¬aF ģ ħ∣n:=fun h=>h2 (fE (Nat.dvd_lcm_right ģ ħ) h);simp[h2,iw]
   ·rw[ø h1];symm;refine Ş fun ħ _=>?_;have iw:¬aF ģ ħ∣n:=fun h=>h1 (fE (Nat.dvd_lcm_left ģ ħ) h);simp[iw]
  _=∑ģ∈À 1 Z,∑ħ∈À 1 Z,∑n∈I,if aF ģ ħ∣n then lam ģ*lam ħ else 0:=by rw[đ];refine Å rfl fun ģ _=>đ
  _=_:=by refine Å rfl fun ģ _=>Å rfl fun ħ _=>?_;rw[←ë,Ę,ŗ,Ľ]
 have uD:∀L:ℕ,1≤L→|((I.filter (fun n=>L∣n)).card:ℝ)-(B-A)/(L:ℝ)|≤2:=by
  intro L hL;have Fc:(0:ℝ)<(L:ℝ):=by exact_mod_cast hL
  rw[b4];constructor
  ·have Lq:(À ⌈A/(L:ℝ)⌉₊ ⌊B/(L:ℝ)⌋₊).image (fun k=>L*k)⊆I.filter (fun n=>L∣n):=by
    intro n hn;rcases ù.1 hn with⟨k,hk,rfl⟩;have h1:A/(L:ℝ)≤(k:ℝ):=aE (Ã.1 hk).1;have h2:(k:ℝ)≤B/(L:ℝ):=(by exact_mod_cast(Ã.1 hk).2:(k:ℝ)≤(⌊B/(L:ℝ)⌋₊:ℝ)).trans (ŋ (fF (by linarith) Fc.le));have Rr:A≤((L*k:ℕ):ℝ):=by push_cast;exact(ĩ Fc).1 h1|>fun h=>by linarith
    have Ro:((L*k:ℕ):ℝ)≤B:=by push_cast;exact(Ţ Fc).1 h2|>fun h=>by linarith
    exact Á.2 ⟨Ã.2 ⟨dK.2 Rr,aS Ro⟩,bJ L k⟩
   have me:(À ⌈A/(L:ℝ)⌉₊ ⌊B/(L:ℝ)⌋₊).card≤(I.filter (fun n=>L∣n)).card:=by rw[←Finset.card_image_of_injective _ (fun a b dp=>h8 (by omega:L≠0) dp)];exact Ĝ Lq
   rw[ŀ]at me;have qN:B/(L:ℝ)-1<(⌊B/(L:ℝ)⌋₊:ℝ):=vd _;have AN:(⌈A/(L:ℝ)⌉₊:ℝ)<A/(L:ℝ)+1:=fR (by positivity);have eu:B/(L:ℝ)-A/(L:ℝ)=(B-A)/(L:ℝ):=(F8 B A _).symm;by_cases al:⌈A/(L:ℝ)⌉₊≤⌊B/(L:ℝ)⌋₊
   ·have vp:((⌊B/(L:ℝ)⌋₊+1-⌈A/(L:ℝ)⌉₊:ℕ):ℝ)=(⌊B/(L:ℝ)⌋₊:ℝ)+1-(⌈A/(L:ℝ)⌉₊:ℝ):=by rw[ſ (by omega)];push_cast;ring
    have EL:((⌊B/(L:ℝ)⌋₊+1-⌈A/(L:ℝ)⌉₊:ℕ):ℝ)≤((I.filter (fun n=>L∣n)).card:ℝ):=by exact_mod_cast me
    linarith only[qN,AN,eu,vp,EL]
   ·have e7:(⌊B/(L:ℝ)⌋₊:ℝ)<(⌈A/(L:ℝ)⌉₊:ℝ):=by exact_mod_cast(by omega:⌊B/(L:ℝ)⌋₊<⌈A/(L:ℝ)⌉₊)
    have gA:(0:ℝ)≤((I.filter (fun n=>L∣n)).card:ℝ):=È _;linarith only[qN,AN,eu,e7]
  ·linarith[qx L hL]
 have B4:∑ģ∈À 1 Z,∑ħ∈À 1 Z,lam ģ*lam ħ/(aF ģ ħ:ℝ)=1/G:=by
  have Ac:∀ģ∈À 1 Z,∀ħ∈À 1 Z,lam ģ*lam ħ/(aF ģ ħ:ℝ)=∑r∈À 1 Z,if r∣ģ∧r∣ħ then(þ r:ℝ)*(lam ģ/(ģ:ℝ))*(lam ħ/(ħ:ℝ))else 0:=by
   intro ģ nl ħ oL;have MT:=(Ã.1 nl).1;have Es:=(Ã.1 nl).2;have MS:=(Ã.1 oL).1;have h1:(cU ģ ħ:ℝ)*(aF ģ ħ:ℝ)=(ģ:ℝ)*(ħ:ℝ):=by exact_mod_cast Nat.gcd_mul_lcm ģ ħ
   have MB:(cU ģ ħ:ℝ)=∑r∈(cU ģ ħ).divisors,(þ r:ℝ):=by exact_mod_cast(Nat.sum_totient (cU ģ ħ)).symm
   have HZ:(aF ģ ħ:ℝ)≠0:=by exact_mod_cast(CA (by omega) (by omega))
   have IP:(ģ:ℝ)≠0:=by exact_mod_cast(by omega:ģ≠0)
   have IM:(ħ:ℝ)≠0:=by exact_mod_cast(by omega:ħ≠0)
   have QD:(ģ:ℝ)*(ħ:ℝ)≠0:=c9 IP IM;have un:lam ģ*lam ħ/(aF ģ ħ:ℝ)=(cU ģ ħ:ℝ)*(lam ģ/(ģ:ℝ))*(lam ħ/(ħ:ℝ)):=by field_simp[HZ,IP,IM];linear_combination-lam ģ*lam ħ*h1
   rw[un,MB,ŧ,ŧ,←ë];refine Å ?_ (fun _ _=>rfl);ext r;simp only[Ϸ,Á,Ã,Nat.dvd_gcd_iff];constructor;·rintro⟨⟨k7,G7⟩,bQ⟩;have rY:1≤r:=Ō k7 (by omega);have BU:r≤Z:=(ē (by omega) k7).trans Es;exact⟨⟨rY,BU⟩,k7,G7⟩
   ·rintro⟨_,k7,G7⟩;exact⟨⟨k7,G7⟩,Nat.gcd_ne_zero_left (by omega)⟩
  calc∑ģ∈À 1 Z,∑ħ∈À 1 Z,lam ģ*lam ħ/(aF ģ ħ:ℝ)=∑ģ∈À 1 Z,∑ħ∈À 1 Z,∑r∈À 1 Z,if r∣ģ∧r∣ħ then(þ r:ℝ)*(lam ģ/(ģ:ℝ))*(lam ħ/(ħ:ℝ))else 0:=Å rfl fun ģ nl=>Å rfl fun ħ oL=>Ac ģ nl ħ oL
  _=∑ģ∈À 1 Z,∑r∈À 1 Z,∑ħ∈À 1 Z,if r∣ģ∧r∣ħ then(þ r:ℝ)*(lam ģ/(ģ:ℝ))*(lam ħ/(ħ:ℝ))else 0:=Å rfl fun _ _=>đ
  _=∑r∈À 1 Z,∑ģ∈À 1 Z,∑ħ∈À 1 Z,if r∣ģ∧r∣ħ then(þ r:ℝ)*(lam ģ/(ģ:ℝ))*(lam ħ/(ħ:ℝ))else 0:=đ
  _=∑r∈À 1 Z,(þ r:ℝ)*(y r)^2:=by
   refine Å rfl fun r hr=>?_;rw[←PO r hr,sq,kk,Ü];rw[ë];refine Å rfl fun ģ _=>?_;by_cases h1:r∣ģ
   ·rw[ĉ h1,Ü,ë];refine Å rfl fun ħ _=>?_;by_cases h2:r∣ħ;·simp[h1,h2];ring
    ·simp[h1,h2]
   ·simp only[h1,false_and,↓ĵ,Finset.sum_const_zero,ϕ]
  _=1/G:=by
   have eM:∑r∈À 1 Z,(þ r:ℝ)*(y r)^2=(1/G^2)*∑r∈S_sq,(1:ℝ)/(þ r:ℝ):=by
    rw[Ü,show S_sq=(À 1 Z).filter Ε from rfl,ë];refine Å rfl fun r hr=>?_;by_cases wp:Ε r
    ·have LM:r∈S_sq:=Á.2 ⟨hr,wp⟩;have Dy:(þ r:ℝ)≠0:=by exact_mod_cast(ϫ.2 (Ã.1 hr).1).ne'
     have w3:(μ r:ℝ)^2=1:=by
      have:μ r*μ r=1:=by rw[Λ wp,←F9,←l5,Ľ,l5];norm_num
      have h2:(μ r:ℝ)*(μ r:ℝ)=1:=by exact_mod_cast this
      linarith[sq (μ r:ℝ)]
     simp only[y,ĉ LM,ĉ wp,ok,eV,w3];field_simp[Dy,nB.ne']
    ·have LM:r∉S_sq:=fun h=>wp (Á.1 h).2;simp[y,LM,wp]
   rw[eM,show∑r∈S_sq,(1:ℝ)/(þ r:ℝ)=G from rfl];field_simp[nB.ne']
 have Ko:∑n∈I,(∑d∈(À 1 Z).filter (fun d=>d∣n),lam d)^2≤(B-A)/G+2*(Z:ℝ)^2:=by
  rw[kK];have aI:∑ģ∈À 1 Z,∑ħ∈À 1 Z,lam ģ*lam ħ*((I.filter (fun n=>aF ģ ħ∣n)).card:ℝ)=(B-A)*(∑ģ∈À 1 Z,∑ħ∈À 1 Z,lam ģ*lam ħ/(aF ģ ħ:ℝ))+∑ģ∈À 1 Z,∑ħ∈À 1 Z,lam ģ*lam ħ*(((I.filter (fun n=>aF ģ ħ∣n)).card:ℝ)-(B-A)/(aF ģ ħ:ℝ)):=by rw[Ü,←ā];refine Å rfl fun ģ _=>?_;rw[Ü,←ā];refine Å rfl fun ħ _=>by ring
  rw[aI,B4];have KD:∑ģ∈À 1 Z,∑ħ∈À 1 Z,lam ģ*lam ħ*(((I.filter (fun n=>aF ģ ħ∣n)).card:ℝ)-(B-A)/(aF ģ ħ:ℝ))≤2*(Z:ℝ)^2:=by
   calc
   _≤∑ģ∈À 1 Z,∑ħ∈À 1 Z,(2:ℝ):=by
    refine Í fun ģ nl=>Í fun ħ oL=>?_;have HY:1≤aF ģ ħ:=Ρ (CA (by have:=(Ã.1 nl).1;omega) (by have:=(Ã.1 oL).1;omega));calc _≤|lam ģ*lam ħ*(((I.filter (fun n=>aF ģ ħ∣n)).card:ℝ)-(B-A)/(aF ģ ħ:ℝ))|:=Bw _
    _=|lam ģ| *|lam ħ| *|((I.filter (fun n=>aF ģ ħ∣n)).card:ℝ)-(B-A)/(aF ģ ħ:ℝ)|:=by rw[a7,a7]
    _≤1*2:=by have h1:=f9 ģ nl;have h2:=f9 ħ oL;have h3:=uD _ HY;have NN:|lam ģ| *|lam ħ|≤1:=mul_le_one₀ h1 (ź _) h2;exact Ź NN h3 (ź _) (by norm_num)
    _=2:=by norm_num
   _=2*(Z:ℝ)^2:=by simp[sq];ring
  have eu:(B-A)*(1/G)=(B-A)/G:=by ring
  linarith
 have OI:(B-A)/G≤(B-A)/Real.log (Z:ℝ):=ď (by linarith) oF Cj;linarith
lemma iK:Fw:=by
 refine⟨100,by norm_num,fun A B hA Fk=>?_⟩;set y:=B-A;have PM:2≤y:=Fk;have ln:0<Real.log y:=fP (by linarith);by_cases g8:y≤10000
 ·have ii:(((À ⌈A⌉₊ ⌊B⌋₊).filter Õ).card:ℝ)≤y+1:=by
   have h1:((À ⌈A⌉₊ ⌊B⌋₊).filter Õ).card≤(À ⌈A⌉₊ ⌊B⌋₊).card:=Ĝ (Κ _ _);rw[ŀ]at h1;by_cases al:⌈A⌉₊≤⌊B⌋₊
   ·have h2:((⌊B⌋₊+1-⌈A⌉₊:ℕ):ℝ)=(⌊B⌋₊:ℝ)+1-(⌈A⌉₊:ℝ):=by rw[ſ (by omega)];push_cast;ring
    have qN:(⌊B⌋₊:ℝ)≤B:=ŋ (by linarith only[hA,Fk]);have AN:A≤(⌈A⌉₊:ℝ):=Υ A;have Pm:(((À ⌈A⌉₊ ⌊B⌋₊).filter Õ).card:ℝ)≤((⌊B⌋₊+1-⌈A⌉₊:ℕ):ℝ):=by exact_mod_cast h1
    linarith only[h2,qN,AN,Pm]
   ·have:⌊B⌋₊+1-⌈A⌉₊=0:=by omega
    rw[this]at h1;simp[sP h1];linarith only[Fk]
  have z6:Real.log y≤10:=by
   have h1:Real.log y≤Real.log 10000:=é (by linarith) g8;have h2:(10000:ℝ)≤Ä 10:=by
    have Cn:(2:ℝ)≤Ä 1:=by linarith[æ (1:ℝ)]
    have Pn:(10000:ℝ)≤(2:ℝ)^(14:ℕ):=by norm_num
    have MR:(2.7:ℝ)≤Ä 1:=by linarith only[Real.exp_one_gt_d9]
    calc(10000:ℝ)≤(2.7:ℝ)^(10:ℕ):=by norm_num
    _≤(Ä 1)^(10:ℕ):=Þ (by norm_num) MR 10
    _=Ä 10:=by rw[←ϲ];norm_num
   have h3:Real.log 10000≤10:=by rw[←ķ 10];exact é (by norm_num) h2
   linarith
  rw[Ţ ln];nlinarith only[Fk,ii,z6]
 ·push_neg at g8;set Z:ℕ:=⌊y^(1/4:ℝ)⌋₊;have CP:10≤y^(1/4:ℝ):=by
   calc(10:ℝ)=(10000:ℝ)^(1/4:ℝ):=by rw[show(10000:ℝ)=(10:ℝ)^(4:ℕ)by norm_num,←Đ,←ė (by norm_num)];norm_num
   _≤y^(1/4:ℝ):=Ğ (by norm_num) g8.le (by norm_num)
  have QV:10≤Z:=aS CP;have QT:2≤Z:=by omega
  have LC:=dy hA Fk QT;have I_:(Z:ℝ)≤y^(1/4:ℝ):=ŋ (by positivity);have qV:y^(1/4:ℝ)/2≤(Z:ℝ):=by have:=vd (y^(1/4:ℝ));linarith only[CP,this]
  have xb:Real.log y/8≤Real.log (Z:ℝ):=by
   have h1:Real.log (y^(1/4:ℝ)/2)≤Real.log (Z:ℝ):=é (by positivity) qV;rw[cI (by positivity) (by norm_num),aR (by linarith only[g8])]at h1;have tt:Real.log 2≤1:=by linarith only[Ń (by norm_num:(0:ℝ)<2)]
   have DW:8≤Real.log y:=by
    have Qy:Ä 8≤10000:=by
     have Qz:Ä 1≤3:=by linarith only[Š]
     calc Ä 8=(Ä 1)^(8:ℕ):=by rw[←ϲ];norm_num
     _≤(3:ℝ)^(8:ℕ):=Þ (ö _).le Qz 8
     _≤10000:=by norm_num
    rw[←ķ 8];exact é (ö 8) (by linarith only[g8,Qy])
   linarith only[h1,tt,DW]
  have o5:y/Real.log (Z:ℝ)≤8*y/Real.log y:=by
   calc y/Real.log (Z:ℝ)≤y/(Real.log y/8):=ď (by linarith only[g8]) (by positivity) xb
   _=8*y/Real.log y:=by ring
  have xZ:(Z:ℝ)^2≤y^(1/2:ℝ):=by
   calc(Z:ℝ)^2≤(y^(1/4:ℝ))^2:=Þ (È _) I_ 2
   _=y^(1/2:ℝ):=by rw[←Đ,←ė (by linarith only[g8])];norm_num
  have rS:y^(1/2:ℝ)≤4*y/Real.log y:=by
   rw[Ţ ln];have h1:Real.log y≤4*y^(1/2:ℝ):=by
    have h2:Real.log (y^(1/2:ℝ))≤y^(1/2:ℝ):=by have:=æ (Real.log (y^(1/2:ℝ)));rw[Ϻ (by positivity)]at this;linarith only[this]
    rw[aR (by linarith only[g8])]at h2;linarith only[ln,h2]
   have f7:y^(1/2:ℝ)*y^(1/2:ℝ)=y:=by rw[←Ŋ (by linarith only[g8])];norm_num
   nlinarith only[Ó (by linarith:(0:ℝ)≤y) (1/2:ℝ),f7,h1,xZ]
  have xY:(Z:ℝ)≤(Z:ℝ)^2:=by nlinarith only[CP,qV]
  have NO:8*y/Real.log y+3*(4*y/Real.log y)≤100*y/Real.log y:=by
   have:0≤y/Real.log y:=by positivity
   linarith only[show 8*y/Real.log y+3*(4*y/Real.log y)=20*(y/Real.log y)by ring,show 100*y/Real.log y=100*(y/Real.log y)by ring,this]
  linarith only[LC,o5,xZ,rS,xY,NO]
end
section
open Finset Real Complex MeasureTheory Filter Metric Set Topology
open scoped BigOperators
def ğ(n:ℕ)(s:ℂ):ℂ:=∫x in(n:ℝ)..((n+1:ℕ):ℝ),((((n+1:ℕ):ℝ)-x:ℝ):ℂ)*(x:ℂ)^(-s-1)
lemma Ň{x:ℝ}(hx:0<x)(c:ℂ):è (fun y:ℝ=>(y:ℂ)^c) (c*(x:ℂ)^(c-1)) x:=by
 have h1:è (fun z:ℂ=>z^c) (c*(x:ℂ)^(c-1)) (x:ℂ):=by simpa[ž]using(ay (x:ℂ)).cpow_const (c:=c) (Or.inl (by simpa using hx))
 exact h1.comp_ofReal
lemma n9(n:ℕ)(hn:1≤n)(s:ℂ)(zx:s≠1):(n:ℂ)^(-s)-(((n+1:ℕ):ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s)=s*ğ n s:=by
 have NM:(1:ℂ)-s≠0:=lF.mpr zx.symm;let F:ℝ→ℂ:=fun x=>((((n+1:ℕ):ℝ)-x:ℝ):ℂ)*(x:ℂ)^(-s)+(x:ℂ)^(1-s)/(1-s);let f:ℝ→ℂ:=fun x=>-s*(((((n+1:ℕ):ℝ)-x:ℝ):ℂ)*(x:ℂ)^(-s-1));have al:(n:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast fi n
 have j5:∀x∈å (n:ℝ) ((n+1:ℕ):ℝ),è F (f x) x:=by
  intro x hx;rw[Ē al]at hx;have Γ:0<x:=ä (by exact_mod_cast(by omega:0<n)) hx.1;have xj:è (fun y:ℝ=>((((n+1:ℕ):ℝ)-y:ℝ):ℂ)) (-1:ℂ) x:=by
   have ņ:è (fun y:ℝ=>((n+1:ℕ):ℝ)-y) (-1:ℝ) x:=by have h:=(dr x ((n+1:ℕ):ℝ)).sub (ay x);rwa[Bs]at h
   simpa using ņ.ofReal_comp
  have wI:=Ň Γ (-s);have Hd:=Ň Γ (1-s);have hG:è (fun y:ℝ=>(y:ℂ)^(1-s)/(1-s)) ((x:ℂ)^(-s)) x:=by
   have h:=Hd.div_const (1-s);have ϭ:(1-s)*(x:ℂ)^(1-s-1)/(1-s)=(x:ℂ)^(-s):=by rw[show(1-s)-1=-s by ring];field_simp[NM]
   rwa[ϭ]at h
  have jJ:=(xj.mul wI).add hG;have ϭ:(-1:ℂ)*(x:ℂ)^(-s)+((((n+1:ℕ):ℝ)-x:ℝ):ℂ)*((-s)*(x:ℂ)^(-s-1))+(x:ℂ)^(-s)=f x:=by dsimp only[f];ring
  rwa[ϭ]at jJ
 have hint:Ĵ f î (n:ℝ) ((n+1:ℕ):ℝ):=by
  refine ı ?_;intro x hx;rw[Ē al]at hx;have Γ:0<x:=ä (by exact_mod_cast(by omega:0<n)) hx.1;have pw:cp (fun y:ℝ=>(y:ℂ)^(-s-1)) x:=(Ň Γ (-s-1)).continuousAt;have xj:cp (fun y:ℝ=>((((n+1:ℕ):ℝ)-y:ℝ):ℂ)) x:=by fun_prop
  exact(continuousAt_const.mul (xj.mul pw)).continuousWithinAt
 have JB:=Ď j5 hint;have Rk:F ((n+1:ℕ):ℝ)=((n+1:ℕ):ℂ)^(1-s)/(1-s):=by simp[F]
 have Rl:F (n:ℝ)=(n:ℂ)^(-s)+(n:ℂ)^(1-s)/(1-s):=by simp only[F,Α,ϐ,Ū,Complex.ofReal_one,Ċ,ĕ]
 have Nq:∫x in(n:ℝ)..((n+1:ℕ):ℝ),f x=-(s*ğ n s):=by simp only[f,ğ,ş];ring
 rw[Nq,Rk,Rl]at JB;have eu:((n+1:ℕ):ℂ)^(1-s)/(1-s)-(n:ℂ)^(1-s)/(1-s)=(((n+1:ℕ):ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s):=by rw[F8]
 linear_combination JB-eu
lemma eJ(n:ℕ)(hn:1≤n)(s:ℂ)(hs:0<s.re):‖ğ n s‖≤((n:ℝ)^(-s.re)-((n+1:ℕ):ℝ)^(-s.re))/s.re:=by
 have al:(n:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast fi n
 have ak:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
 have D9:Ĵ (fun x:ℝ=>x^(-s.re-1)) î (n:ℝ) ((n+1:ℕ):ℝ):=by refine ı ?_;intro x hx;rw[Ē al]at hx;exact(cb x (-s.re-1) (Or.inl (by linarith[hx.1]))).continuousWithinAt
 have lt:‖ğ n s‖≤∫x in(n:ℝ)..((n+1:ℕ):ℝ),x^(-s.re-1):=by
  refine e' al (Ú fun x hx=>?_) D9;have Γ:0<x:=ä ak hx.1.le;rw[ç,á,ã (by linarith[hx.2]),Ŏ Γ];have kz:(-s-1).re=-s.re-1:=by simp
  rw[kz];have nr:((n+1:ℕ):ℝ)-x≤1:=by push_cast;linarith[hx.1]
  exact ļ (Ó Γ.le _) nr
 have tz:∫x in(n:ℝ)..((n+1:ℕ):ℝ),x^(-s.re-1)=((n:ℝ)^(-s.re)-((n+1:ℕ):ℝ)^(-s.re))/s.re:=by
  rw[integral_rpow (Or.inr ⟨by linarith,fun h0=>by rw[Ē al]at h0;linarith[h0.1]⟩)];have Na:-s.re-1+1=-s.re:=by ring
  rw[Na];field_simp[hs.ne'];ring
 linarith
lemma de(n:ℕ)(hn:1≤n)(s:ℂ)(hs:0<s.re):‖ğ n s‖≤(n:ℝ)^(-s.re-1):=by
 have al:(n:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast fi n
 have ak:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
 have lt:‖ğ n s‖≤∫_ in(n:ℝ)..((n+1:ℕ):ℝ),(n:ℝ)^(-s.re-1):=by
  refine e' al (Ú fun x hx=>?_) ţ;have Γ:0<x:=ä ak hx.1.le;rw[ç,á,ã (by linarith[hx.2]),Ŏ Γ];have kz:(-s-1).re=-s.re-1:=by simp
  rw[kz];have nr:((n+1:ℕ):ℝ)-x≤1:=by push_cast;linarith[hx.1]
  exact(ļ (Ó Γ.le _) nr).trans (ÿ ak hx.1.le (by linarith))
 rw[Ņ,γ]at lt;push_cast at lt;linarith
lemma e4(N:ℕ)(s:ℂ)(hs:0<s.re):ê (fun n:ℕ=>if N<n then ğ n s else 0):=by
 refine ī (g:=fun n:ℕ=>((n:ℝ)^(s.re+1))⁻¹) ?_ ?_;·exact ì.mpr (by linarith)
 ·intro n;split_ifs with h
  ·have gm:1≤n:=by omega
   have h1:=de n gm s hs;rwa[←ü (È n),show-(s.re+1)=-s.re-1 by ring]
  ·simp;positivity
lemma gE(N:ℕ)(s:ℂ)(hs:0<s.re):‖∑' n:ℕ,if N<n then ğ n s else 0‖≤((N+1:ℕ):ℝ)^(-s.re)/s.re:=by
 have eM:=e4 N s hs;have h1:‖∑' n:ℕ,if N<n then ğ n s else 0‖≤∑' n:ℕ,‖if N<n then ğ n s else 0‖:=a5 eM.norm;refine h1.trans (Real.tsum_le_of_sum_range_le (fun _=>ô _) fun M=>?_);have ņ:(É M).filter (fun n=>N<n)⊆Ô N (max N M):=by intro n hn;simp only[Á,ð,ċ]at hn⊢;exact⟨hn.2,Ĉ hn.1.le (ę N M)⟩
 have v5:∀K:ℕ,N≤K→∑n∈Ô N K,(((n:ℝ)^(-s.re)-((n+1:ℕ):ℝ)^(-s.re))/s.re)=(((N+1:ℕ):ℝ)^(-s.re)-((K+1:ℕ):ℝ)^(-s.re))/s.re:=by
  intro K Rb;induction K,Rb using Ś with
  |base=>simp
  |succ k Ra ih=>
   have Fe:Ô N (k+1)=insert (k+1) (Ô N k):=by ext x;simp only[ċ,Ć];omega
   rw[Fe,û (by simp only[ċ];omega),ih];ring
 calc∑n∈É M,‖if N<n then ğ n s else 0‖=∑n∈(É M).filter (fun n=>N<n),‖ğ n s‖:=by rw[ë];refine Å rfl fun n _=>?_;split_ifs<;>simp
 _≤∑n∈Ô N (max N M),‖ğ n s‖:=Ð ņ fun _ _ _=>ô _
 _≤∑n∈Ô N (max N M),(((n:ℝ)^(-s.re)-((n+1:ℕ):ℝ)^(-s.re))/s.re):=Í fun n hn=>eJ n (by have:=(ċ.mp hn).1;omega) s hs
 _=(((N+1:ℕ):ℝ)^(-s.re)-((max N M+1:ℕ):ℝ)^(-s.re))/s.re:=v5 (max N M) (Ě N M)
 _≤((N+1:ℕ):ℝ)^(-s.re)/s.re:=by apply ý _ hs.le;linarith[Ó (È (max N M+1)) (-s.re)]
lemma fX(N:ℕ)(s:ℂ)(hs:1<s.re):iC s-∑n∈À 1 N,(n:ℂ)^(-s)=((N+1:ℕ):ℂ)^(1-s)/(s-1)+s*∑' n:ℕ,if N<n then ğ n s else 0:=by
 have zx:s≠1:=by intro h;subst h;simp at hs
 have lj:s≠0:=by intro h;subst h;simp at hs;linarith
 have vI:iC s=∑' n:ℕ,(n:ℂ)^(-s):=by rw[zeta_eq_tsum_one_div_nat_cpow hs];refine j_ fun n=>?_;rw[Ť,Complex.cpow_neg]
 have lh:ê (fun n:ℕ=>(n:ℂ)^(-s)):=by
  refine ī (g:=fun n:ℕ=>((n:ℝ)^s.re)⁻¹) (ì.mpr hs) fun n=>?_;by_cases hn:n=0;·subst hn;simp[t7 (St.mpr lj)];positivity
  ·rw[dG (Ρ hn),yG,ü (È n)]
 have aI:∑' n:ℕ,(n:ℂ)^(-s)-∑n∈À 1 N,(n:ℂ)^(-s)=∑' n:ℕ,if N<n then(n:ℂ)^(-s)else 0:=by
  have h0:(0:ℂ)^(-s)=0:=t7 (St.mpr lj);have sh:∑n∈É (N+1),(n:ℂ)^(-s)=∑n∈À 1 N,(n:ℂ)^(-s):=by
   have LB:É (N+1)=insert 0 (À 1 N):=by ext k;simp only[ð,Ć,Ã];omega
   rw[LB,û (by simp),ce,h0,dS]
  rw[←sh,←lh.sum_add_tsum_nat_add (N+1),Ū];have ui:ê (fun n:ℕ=>if N<n then(n:ℂ)^(-s)else 0):=(lh.indicator {n|N<n}).congr fun n=>by simp[Ge]
  rw[←ui.sum_add_tsum_nat_add (N+1)];have f5:∑n∈É (N+1),(if N<n then(n:ℂ)^(-s)else 0)=0:=Ş fun n hn=>ø (by rw[ð]at hn;omega);rw[f5,dS];refine j_ fun k=>?_;rw[ĉ (by omega)]
 rw[vI,aI];have Ar:∀M:ℕ,N≤M→∑n∈Ô N M,(n:ℂ)^(-s)=(((M+1:ℕ):ℂ)^(1-s)-((N+1:ℕ):ℂ)^(1-s))/(1-s)+s*∑n∈Ô N M,ğ n s:=by
  intro M Jl;have v5:∑n∈Ô N M,(((n+1:ℕ):ℂ)^(1-s)-(n:ℂ)^(1-s))=((M+1:ℕ):ℂ)^(1-s)-((N+1:ℕ):ℂ)^(1-s):=by
   induction M,Jl using Ś with
   |base=>simp
   |succ k Ra ih=>
    have Fe:Ô N (k+1)=insert (k+1) (Ô N k):=by ext x;simp only[ċ,Ć];omega
    rw[Fe,û (by simp only[ċ];omega),ih];ring
  have cy:∑n∈Ô N M,((n:ℂ)^(-s)-(((n+1:ℕ):ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s))=s*∑n∈Ô N M,ğ n s:=by rw[Ü];refine Å rfl fun n hn=>n9 n (by have:=(ċ.mp hn).1;omega) s zx
  rw[aK,←jn,v5]at cy;linear_combination cy
 have HS:ab (fun M:ℕ=>∑n∈Ô N M,(n:ℂ)^(-s)) ϙ (𝓝 (∑' n:ℕ,if N<n then(n:ℂ)^(-s)else 0)):=by
  have rP:ê (fun n:ℕ=>if N<n then(n:ℂ)^(-s)else 0):=(lh.indicator {n|N<n}).congr fun n=>by simp[Ge]
  have h:=rP.hasSum.tendsto_sum_nat.comp (ai 1);refine h.congr' (ds.mpr ⟨N,fun M Jl=>?_⟩);simp only[aq];rw[←ë];refine Å ?_ fun _ _=>rfl;ext n;simp only[Á,ð,ċ];omega
 have HR:ab (fun M:ℕ=>∑n∈Ô N M,ğ n s) ϙ (𝓝 (∑' n:ℕ,if N<n then ğ n s else 0)):=by have rP:=e4 N s (by linarith);have h:=rP.hasSum.tendsto_sum_nat.comp (ai 1);refine h.congr' (ds.mpr ⟨N,fun M Jl=>?_⟩);simp only[aq];rw[←ë];refine Å ?_ fun _ _=>rfl;ext n;simp only[Á,ð,ċ];omega
 have HQ:ab (fun M:ℕ=>((M+1:ℕ):ℂ)^(1-s)) ϙ (𝓝 0):=by
  rw[tendsto_zero_iff_norm_tendsto_zero];have kz:(1-s).re=1-s.re:=by simp
  have iV:1-s.re<0:=by linarith
  have h0:=(j' (show 0<s.re-1 by linarith)).comp (cF.comp (ai 1));refine h0.congr fun M=>?_;simp only[aq];rw[dG (mi M),kz,show-(s.re-1)=1-s.re by ring]
 have xk:ab (fun M:ℕ=>(((M+1:ℕ):ℂ)^(1-s)-((N+1:ℕ):ℂ)^(1-s))/(1-s)+s*∑n∈Ô N M,ğ n s) ϙ (𝓝 (((0-((N+1:ℕ):ℂ)^(1-s))/(1-s))+s*∑' n:ℕ,if N<n then ğ n s else 0)):=((HQ.sub an).div_const (1-s)).add (an.mul HR);have ϭ:=Cp HS (xk.congr' (ds.mpr ⟨N,fun M Jl=>(Ar M Jl).symm⟩));rw[ϭ];congr 1;have NM:(1:ℂ)-s≠0:=lF.mpr zx.symm;have LD:s-1≠0:=lF.mpr zx;field_simp[NM,LD];ring
lemma fZ(n:ℕ)(hn:1≤n):Differentiable ℂ (ğ n):=by
 intro Û;have al:(n:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast fi n
 have ak:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
 let F:ℂ→ℝ→ℂ:=fun s x=>((((n+1:ℕ):ℝ)-x:ℝ):ℂ)*(x:ℂ)^(-s-1);let F':ℂ→ℝ→ℂ:=fun s x=>-((((n+1:ℕ):ℝ)-x:ℝ):ℂ)*Ϲ (x:ℂ)*(x:ℂ)^(-s-1);let bound:ℝ→ℝ:=fun _=>|Real.log ((n+1:ℕ):ℝ)| *((n+1:ℕ):ℝ)^(|Û.re|+2);have h:=Cv (μ:=î) (s:=rs Û 1) (F:=F) (F':=F') (bound:=bound) (a:=(n:ℝ)) (b:=((n+1:ℕ):ℝ)) (x₀:=Û) (jm Û Ss) (Ú fun s=>by refine(i_ (fun x hx=>?_) FC);rw[bL al]at hx;have Γ:0<x:=ä ak hx.1.le;have pw:cp (fun y:ℝ=>(y:ℂ)^(-s-1)) x:=(Ň Γ (-s-1)).continuousAt;exact((nL (by fun_prop:Ł fun y:ℝ=>((((n+1:ℕ):ℝ)-y:ℝ):ℂ))).mul pw).continuousWithinAt) (by refine ı fun x hx=>?_;rw[Ē al]at hx;have Γ:0<x:=ä ak hx.1;have pw:cp (fun y:ℝ=>(y:ℂ)^(-Û-1)) x:=(Ň Γ (-Û-1)).continuousAt;exact((nL (by fun_prop:Ł fun y:ℝ=>((((n+1:ℕ):ℝ)-y:ℝ):ℂ))).mul pw).continuousWithinAt) (by
  refine i_ (fun x hx=>?_) FC;rw[bL al]at hx;have Γ:0<x:=ä ak hx.1.le;have pw:cp (fun y:ℝ=>(y:ℂ)^(-Û-1)) x:=(Ň Γ (-Û-1)).continuousAt;have n6:cp (fun y:ℝ=>Ϲ (y:ℂ)) x:=((Complex.hasDerivAt_log (Or.inl (by simpa using Γ))).comp_ofReal).continuousAt;have xj:cp (fun y:ℝ=>-((((n+1:ℕ):ℝ)-y:ℝ):ℂ)) x:=by fun_prop
  exact((xj.mul n6).mul pw).continuousWithinAt) (Ú fun x hx s hs=>by
  rw[bL al]at hx;have rI:(1:ℝ)≤x:=Ĉ (by exact_mod_cast hn) hx.1.le;have Γ:0<x:=ä ak hx.1.le;have vL:x≤((n+1:ℕ):ℝ):=hx.2;simp only[F',bound,ç,og,á];have h1:|((n+1:ℕ):ℝ)-x|≤1:=by rw[ă (by linarith)];push_cast;linarith[hx.1]
  have h2:‖Ϲ (x:ℂ)‖≤|Real.log ((n+1:ℕ):ℝ)|:=by rw[←ύ Γ.le,á];rw[Ω,ă (Č rI),ă (Č (Ĉ rI vL))];exact é Γ vL
  have tb:-s.re-1≤|Û.re|+2:=by
   have hd:‖s-Û‖<1:=by simpa[mo]using mK.mp hs
   have kz:|s.re-Û.re|≤1:=by simpa using(ĭ (s-Û)).trans hd.le
   have:=(b4.mp kz).1;have:=neg_abs_le Û.re;linarith
  have h3:‖(x:ℂ)^(-s-1)‖≤((n+1:ℕ):ℝ)^(|Û.re|+2):=by
   rw[Ŏ Γ,show(-s-1).re=-s.re-1 by simp];calc x^(-s.re-1)≤x^(|Û.re|+2):=Ø rI tb
   _≤((n+1:ℕ):ℝ)^(|Û.re|+2):=Ğ Γ.le vL (by positivity)
  have NN:‖((n+1:ℕ):ℝ)-x‖*‖Ϲ (x:ℂ)‖≤|Real.log ((n+1:ℕ):ℝ)|:=by rw[Ω];exact(ļ (ô _) h1).trans h2
  exact Ź NN h3 (ô _) (ź _)) ţ (Ú fun x hx s _=>by
  rw[bL al]at hx;have Γ:0<x:=ä ak hx.1.le;have Gv:(x:ℂ)≠0:=by exact_mod_cast Γ.ne'
  have ņ:è (fun w:ℂ=>-w-1) (-1:ℂ) s:=by simpa using(ay s).neg.sub_const 1
  have pw:=ņ.const_cpow (Or.inl Gv);have dn:=pw.const_mul ((((n+1:ℕ):ℝ)-x:ℝ):ℂ);have ϭ:((((n+1:ℕ):ℝ)-x:ℝ):ℂ)*((x:ℂ)^(-s-1)*Ϲ (x:ℂ)*(-1))=F' s x:=by dsimp only[F'];ring
  rwa[ϭ]at dn);exact h.2.differentiableAt
lemma dD(N:ℕ):bc ℂ (fun s:ℂ=>∑' n:ℕ,if N<n then ğ n s else 0) {s:ℂ|0<s.re}:=by
 intro Û BM;have yK:0<Û.re/2:=half_pos BM;set r:ℝ:=Û.re/2 with LL;have rY:0<r:=half_pos BM;have nn:bc ℂ (fun s:ℂ=>∑' n:ℕ,if N<n then ğ n s else 0) (rs Û r):=by
  have GE:TendstoUniformlyOn (fun M:ℕ=>fun s:ℂ=>∑n∈É M,if N<n then ğ n s else 0) (fun s:ℂ=>∑' n:ℕ,if N<n then ğ n s else 0) ϙ (rs Û r):=by
   refine tendstoUniformlyOn_tsum_nat (u:=fun n:ℕ=>((n:ℝ)^(r+1))⁻¹) (ì.mpr (by linarith)) fun n s hs=>?_;split_ifs with h
   ·have On:r≤ s.re:=by
     have hd:‖s-Û‖<r:=by simpa[mo]using mK.mp hs
     have kz:|s.re-Û.re|<r:=by simpa using(ĭ (s-Û)).trans_lt hd
     linarith[(yx.mp kz).1]
    have gm:1≤n:=by omega
    calc‖ğ n s‖≤(n:ℝ)^(-s.re-1):=de n gm s (by linarith)
    _≤(n:ℝ)^(-r-1):=Ø (by exact_mod_cast gm) (by linarith)
    _=((n:ℝ)^(r+1))⁻¹:=by rw[←ü (È n)];congr 1;ring
   ·simp;positivity
  exact GE.tendstoLocallyUniformlyOn.differentiableOn (Ú fun M=>by
   intro s _;refine(kl fun n _=>?_).differentiableWithinAt;split_ifs with h;·exact fZ n (by omega) s
   ·exact yv 0) Metric.isOpen_ball
 exact(nn.differentiableAt (jm Û rY)).differentiableWithinAt
lemma c5:IsPreconnected ({s:ℂ|0<s.re}\{(1:ℂ)}):=by
 let U:q9 ℂ:={s:ℂ|0<s.re}\{(1:ℂ)};have h2:(2:ℂ)∈U:=⟨by simp,by norm_num⟩;have Ah:∀z∈U,N2 U z (2:ℂ):=by
  intro z hz;have G3:∀w∈U,(w.im≠0∨1<w.re)→N2 U w (2:ℂ):=by
   intro w hw jM;refine mL ?_;intro u hu;rcases hu with⟨a,b,ha,hb,dp,rfl⟩;have kz:0<(a•w+b•(2:ℂ)).re:=by
    simp only[fL,be,cq,Ϝ,cc,lR,lU,bC,lE];have PP:0<w.re:=hw.1;rcases NY ha with rfl|F3
    ·have yO:b=1:=by linarith
     subst yO;norm_num
    ·nlinarith
   refine⟨kz,?_⟩;intro ϭ;rcases jM with Mv|e7
   ·have H8:(a•w+b•(2:ℂ)).im=0:=by rw[ϭ];simp
    simp only[yI,be,nN,Ϝ,cc,lR,lU,ϕ,bC,ϓ]at H8;have Nd:a=0:=(Bv.mp H8).resolve_right Mv;have yO:b=1:=by linarith
    rw[Nd,yO,zero_smul,one_smul,dS]at ϭ;norm_num at ϭ
   ·have wr:(a•w+b•(2:ℂ)).re=1:=by rw[ϭ];simp
    simp only[fL,be,cq,Ϝ,cc,lR,lU,bC,lE]at wr;rcases NY hb with rfl|yP<;>nlinarith
  by_cases jM:z.im≠0∨1<z.re;·exact G3 z hz jM
  ·push_neg at jM;have K6:z.re<1:=by
    rcases lt_or_eq_of_le jM.2 with h|h;·exact h
    ·exfalso;apply hz.2;exact Complex.ext h jM.1
   have hw:z+Â∈U:=by refine⟨show 0<(z+Â).re by simp[fL];exact hz.1,fun ϭ=>?_⟩;have:=ŭ nM ϭ;simp at this;linarith
   have h1:N2 U z (z+Â):=by
    refine mL ?_;intro u hu;rcases hu with⟨a,b,ha,hb,dp,rfl⟩;have rW:(a•z+b•(z+Â)).re=z.re:=by simp only[fL,be,cq,Ϝ,cc,pW,bC,lE,ϓ];nlinarith
    refine⟨show 0<(a•z+b•(z+Â)).re by rw[rW];exact hz.1,fun ϭ=>?_⟩;have Kr:(a•z+b•(z+Â)).re=1:=by rw[ϭ];simp
    linarith
   exact h1.trans (G3 (z+Â) hw (Or.inl (by simp[jM.1])))
 have P5:IsPathConnected U:=⟨2,h2,fun z hz=>(Ah z hz).symm⟩;exact P5.isConnected.isPreconnected
lemma hF(N:ℕ)(s:ℂ)(hs:0<s.re)(zx:s≠1):iC s-∑n∈À 1 N,(n:ℂ)^(-s)=((N+1:ℕ):ℂ)^(1-s)/(s-1)+s*∑' n:ℕ,if N<n then ğ n s else 0:=by
 let U:q9 ℂ:={z:ℂ|0<z.re}\{(1:ℂ)};have tN:IsOpen U:=(J3 Ĕ p').sdiff isClosed_singleton;let NR:ℂ→ℂ:=fun z=>iC z-∑n∈À 1 N,(n:ℂ)^(-z);let NP:ℂ→ℂ:=fun z=>((N+1:ℕ):ℂ)^(1-z)/(z-1)+z*∑' n:ℕ,if N<n then ğ n z else 0;have u6:bc ℂ NR U:=by
  intro z hz;have h1:bd ℂ iC z:=differentiableAt_riemannZeta hz.2;have h2:bd ℂ (fun w:ℂ=>∑n∈À 1 N,(n:ℂ)^(-w)) z:=by refine kl fun n hn=>?_;have Hx:(n:ℂ)≠0:=BB.mpr (by have:=(Ã.mp hn).1;omega);exact((ay z).neg.const_cpow (Or.inl Hx)).differentiableAt
  exact(h1.sub h2).differentiableWithinAt
 have u5:bc ℂ NP U:=by intro z hz;have E5:((N+1:ℕ):ℂ)≠0:=BB.mpr (Nat.succ_ne_zero N);have h1:bd ℂ (fun w:ℂ=>((N+1:ℕ):ℂ)^(1-w)) z:=(((dr z (1:ℂ)).sub (ay z)).const_cpow (Or.inl E5)).differentiableAt;have h2:bd ℂ (fun w:ℂ=>w-1) z:=(Cw).sub (yv 1);have h3:bd ℂ (fun w:ℂ=>∑' n:ℕ,if N<n then ğ n w else 0) z:=(dD N).differentiableAt ((J3 Ĕ p').mem_nhds hz.1);exact((h1.div h2 (lF.mpr hz.2)).add (Cw.mul h3)).differentiableWithinAt
 have A8:PG ℂ NR U:=u6.analyticOnNhd tN;have A2:PG ℂ NP U:=u5.analyticOnNhd tN;have MM:NR=ᶠ[𝓝 (2:ℂ)]NP:=by
  filter_upwards[jm (2:ℂ) (by norm_num:(0:ℝ)<1/2)]with z hz;have Go:1<z.re:=by
   have hd:‖z-2‖<1/2:=by simpa[mo]using mK.mp hz
   have kz:|z.re-2|<1/2:=by simpa using(ĭ (z-2)).trans_lt hd
   linarith[(yx.mp kz).1]
  exact fX N z Go
 exact A8.eqOn_of_preconnected_of_eventuallyEq A2 c5 ⟨by simp,by norm_num⟩ MM ⟨hs,zx⟩
lemma sol_L35:Fu:=by
 refine⟨6,by norm_num,?_⟩;intro σ τ CG KZ CF;set s:ℂ:=(σ:ℂ)+Â*(τ:ℂ);have tb:s.re=σ:=by simp[s]
 have BR:s.im=τ:=by simp[s]
 have wm:0<s.re:=by linarith
 have zx:s≠1:=by intro h;have:=ŭ Complex.im h;rw[BR]at this;simp at this;rw[this]at CF;norm_num at CF
 set N:ℕ:=⌊|τ|^2⌋₊;rw[hF N s wm zx];have E7:|τ|^2<((N+1:ℕ):ℝ):=by push_cast;exact ϖ (|τ|^2)
 have E6:((N+1:ℕ):ℝ)≤2*|τ|^2:=by have h1:(N:ℝ)≤|τ|^2:=ŋ (by positivity);push_cast;nlinarith
 have o5:‖((N+1:ℕ):ℂ)^(1-s)/(s-1)‖≤2:=by
  rw[norm_div,dG (mi N),show(1-s).re=1-σ by simp[tb]];have ps:|τ|≤‖s-1‖:=by have:|(s-1).im|≤‖s-1‖:=pV (s-1);simpa[BR]using this
  have zP:((N+1:ℕ):ℝ)^(1-σ)≤2*|τ|:=by
   have h1:((N+1:ℕ):ℝ)^(1-σ)≤((N+1:ℕ):ℝ)^(1/2:ℝ):=Ø (by exact_mod_cast mi N) (by linarith);have h2:((N+1:ℕ):ℝ)^(1/2:ℝ)≤(2*|τ|^2)^(1/2:ℝ):=Ğ (by positivity) E6 (by norm_num);have h3:(2*|τ|^2)^(1/2:ℝ)≤(4*|τ|^2)^(1/2:ℝ):=Ğ (by positivity) (by nlinarith) (by norm_num);have h4:(4*|τ|^2)^(1/2:ℝ)=2*|τ|:=by rw[show 4*|τ|^2=(2*|τ|)^(2:ℕ)by ring,←Đ,←ė (by positivity)];norm_num
   linarith
  calc((N+1:ℕ):ℝ)^(1-σ)/‖s-1‖≤(2*|τ|)/|τ|:=az (by positivity) zP (by linarith) ps
  _=2:=by field_simp[(by linarith:|τ|≠0)]
 have v3:‖s*∑' n:ℕ,if N<n then ğ n s else 0‖≤4:=by
  rw[ç];have o_:‖s‖≤2*|τ|:=by
   calc‖s‖≤‖(σ:ℂ)‖+‖Â*(τ:ℂ)‖:=ŷ _ _
   _=|σ|+|τ|:=by simp[ç]
   _≤2+|τ|:=by rw[ă (by linarith)];linarith
   _≤2*|τ|:=by linarith
  have BL:=gE N s wm;rw[tb]at BL;have G4:((N+1:ℕ):ℝ)^(-σ)≤1/|τ|:=by
   calc((N+1:ℕ):ℝ)^(-σ)≤(|τ|^2)^(-σ):=ÿ (by positivity) E7.le (by linarith)
   _≤(|τ|^2)^(-(1/2:ℝ)):=Ø (by nlinarith) (by linarith)
   _=1/|τ|:=by rw[←Đ,←ė (by positivity),show((2:ℕ):ℝ)*-(1/2:ℝ)=-1 by norm_num,Ļ,Ť]
  have eu:((N+1:ℕ):ℝ)^(-σ)/σ≤2/|τ|:=by
   calc((N+1:ℕ):ℝ)^(-σ)/σ≤(1/|τ|)/(1/2):=az (by positivity) G4 (by norm_num) CG
   _=2/|τ|:=by ring
  calc‖s‖*‖∑' n:ℕ,if N<n then ğ n s else 0‖≤(2*|τ|)*(2/|τ|):=Ź o_ (BL.trans eu) (ô _) (by positivity)
  _=4:=by field_simp[(by linarith:|τ|≠0)];ring
 calc‖((N+1:ℕ):ℂ)^(1-s)/(s-1)+s*∑' n:ℕ,if N<n then ğ n s else 0‖≤‖((N+1:ℕ):ℂ)^(1-s)/(s-1)‖+‖s*∑' n:ℕ,if N<n then ğ n s else 0‖:=ŷ _ _
 _≤2+4:=bK o5 v3
 _=6:=by norm_num
end
section
section
open Finset(Icc Ico Ioc mem_Icc mem_Ico mem_Ioc mem_range mem_filter sum_le_sum sum_congr sum_nonneg sum_add_distrib sum_sub_distrib sum_const mul_sum sum_mul sum_filter sum_union card_le_card sum_eq_zero sum_comm sum_insert mem_insert mem_union sum_map sum_div prod_congr prod_le_prod disjoint_left sum_le_sum_of_subset_of_nonneg sum_mul_sq_le_sq_mul_sq single_le_sum Icc_eq_empty sum_empty sum_image sum_nbij sum_attach mem_attach card_le_univ mem_univ add_sum_erase ne_of_mem_erase filter_subset sum_eq_single prod_eq_one sum_filter_add_sum_filter_not card_le_one image_subset_iff)
section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
def Ù(u:ℝ):ℂ:=Æ (2*Ï*Â*(u:ℂ))
lemma ϴ(u:ℝ):‖Ù u‖=1:=by
 unfold Ù;rw[lS];have kz:(2*(Ï:ℂ)*Â*(u:ℂ)).re=0:=by simp
 rw[kz,kW]
lemma oa(u v:ℝ):Ù (u+v)=Ù u*Ù v:=by unfold Ù;rw[←Ř];congr 1;push_cast;ring
lemma gr(u v:ℝ):Ù (u-v)=Ù u*ľ (Ù v):=by
 unfold Ù;have wg:ľ (Æ (2*(Ï:ℂ)*Â*(v:ℂ)))=Æ (-(2*(Ï:ℂ)*Â*(v:ℂ))):=by rw[Ĺ,←cx];congr 1;simp[ϟ,map_ofNat,Ľ,Pu]
 rw[wg,←Ř];congr 1;push_cast;ring
lemma kT(m:ℤ):Ù (m:ℝ)=1:=by
 unfold Ù;have h:2*(Ï:ℂ)*Â*((m:ℝ):ℂ)=(m:ℂ)*(2*Ï*Â):=by push_cast;ring
 rw[h];exact Complex.exp_int_mul_two_pi_mul_I m
lemma n_(u:ℝ):Ù (-u)=ľ (Ù u):=by
 have h:=gr 0 u;simp only[Bs]at h;have h0:Ù 0=1:=by unfold Ù;simp
 rw[h0,Ċ]at h;exact h
lemma dU{u:ℝ}(h0:0≤u)(h1:u≤1/2):2*u≤Ġ (Ï*u):=by
 have Hg:0≤Ï*u:=by positivity
 have Dx:Ï*u≤Ï/2:=by nlinarith[ŝ]
 have G2:=Real.mul_le_sin Hg Dx;have Dv:Ï≠0:=ŝ.ne';have ϭ:2/Ï*(Ï*u)=2*u:=by field_simp[Dv]
 linarith
lemma dV{u θ:ℝ}(jq:0<θ)(o3:θ≤1/2)(zj:θ≤u)(vU:u≤1-θ):2*θ≤Ġ (Ï*u):=by
 by_cases qJ:u≤1/2
 ·have h1:Ġ (Ï*θ)≤Ġ (Ï*u):=by
   apply jP;·nlinarith[ŝ]
   ·nlinarith[ŝ]
   ·nlinarith[ŝ]
  exact(dU jq.le o3).trans h1
 ·push Not at qJ;have RD:1-u≤1/2:=by linarith
  have NL:θ≤1-u:=by linarith
  have o6:Ġ (Ï*u)=Ġ (Ï*(1-u)):=by
   have:Ï*u=Ï-Ï*(1-u):=by ring
   rw[this,Real.sin_pi_sub]
  rw[o6];have h1:Ġ (Ï*θ)≤Ġ (Ï*(1-u)):=by
   apply jP;·nlinarith[ŝ]
   ·nlinarith[ŝ]
   ·nlinarith[ŝ]
  exact(dU jq.le o3).trans h1
lemma fY{u:ℝ}(ua:0<u)(zj:u<1):Ù u-1≠0:=by
 intro h;have h1:Ù u=1:=pZ.mp h;have g_:2*(Ï:ℂ)*Â*(u:ℂ)=((2*Ï*u:ℝ):ℂ)*Â:=by push_cast;ring
 unfold Ù at h1;rw[g_,gh]at h1;have kz:ϥ (2*Ï*u)=1:=by
  have sI:Æ (((2*Ï*u:ℝ):ℂ)*Â)=1:=by simpa[gh]using h1
  have wr:=ŭ nM sI;rw[Complex.exp_ofReal_mul_I_re,fJ]at wr;exact wr
 have FP:Ġ (Ï*u)=0:=by
  have EE:=mJ (Ï*u);have h2:2*Ï*u=2*(Ï*u):=by ring
  rw[h2,EE]at kz;have f7:=d3 (Ï*u);nlinarith
 have dB:0<Ġ (Ï*u):=ca (by nlinarith[ŝ]) (by nlinarith[ŝ]);linarith
lemma bj{u:ℝ}(ua:0<u)(zj:u<1):(Ù u-1)⁻¹=-(1/2:ℂ)-Â*((ϥ (Ï*u)/(2*Ġ (Ï*u)):ℝ):ℂ):=by
 have kw:0<Ġ (Ï*u):=ca (by nlinarith[ŝ]) (by nlinarith[ŝ]);refine inv_eq_of_mul_eq_one_right ?_;have Qv:Ù u=(ϥ (2*Ï*u):ℂ)+(Ġ (2*Ï*u):ℂ)*Â:=by
  unfold Ù;have h:2*(Ï:ℂ)*Â*(u:ℂ)=((2*Ï*u:ℝ):ℂ)*Â:=by push_cast;ring
  rw[h,gh];simp
 rw[Qv];have Ru:2*Ï*u=2*(Ï*u):=by ring
 rw[Ru,mJ,yY];set c:ℝ:=ϥ (Ï*u);set s:ℝ:=Ġ (Ï*u);have f7:c^2+s^2=1:=by linarith[d3 (Ï*u)]
 have GZ:(c:ℂ)^2+(s:ℂ)^2=1:=by exact_mod_cast f7
 have G0:(s:ℂ)≠0:=by exact_mod_cast kw.ne'
 have h1:(((2*c^2-1:ℝ):ℂ)+((2*s*c:ℝ):ℂ)*Â-1)=2*(s:ℂ)*(-(s:ℂ)+(c:ℂ)*Â):=by push_cast;linear_combination 2*GZ
 have h2:(-(1/2:ℂ)-Â*((c/(2*s):ℝ):ℂ))=(-(s:ℂ)-(c:ℂ)*Â)/(2*(s:ℂ)):=by push_cast;field_simp[G0]
 have AS:2*(s:ℂ)*(-(s:ℂ)+(c:ℂ)*Â)*((-(s:ℂ)-(c:ℂ)*Â)/(2*(s:ℂ)))=(-(s:ℂ)+(c:ℂ)*Â)*(-(s:ℂ)-(c:ℂ)*Â):=by field_simp[G0]
 rw[h1,h2,AS];linear_combination-(c:ℂ)^2*BF+GZ
lemma el{u θ:ℝ}(jq:0<θ)(o3:θ≤1/2)(zj:θ≤u)(vU:u≤1-θ):‖(Ù u-1)⁻¹‖≤1/(4*θ):=by
 have ua:0<u:=ä jq zj;have Lk:u<1:=bo vU (by linarith);have o9:2*θ≤Ġ (Ï*u):=dV jq o3 zj vU;have kw:0<Ġ (Ï*u):=ä (by linarith) o9;rw[bj ua Lk];have wT:‖-(1/2:ℂ)-Â*((ϥ (Ï*u)/(2*Ġ (Ï*u)):ℝ):ℂ)‖^2=(1/(2*Ġ (Ï*u)))^2:=by rw[Ϧ,ū];simp only[fH,yG,Complex.div_ofNat_re,fJ,cq,pW,BG,Ϝ,cc,bC,ϕ,lE,jz,fI,Complex.neg_im,Complex.div_ofNat_im,ja,nN,Ċ,dS];have f7:=d3 (Ï*u);field_simp[kw.ne'];nlinarith[f7]
 have er:‖-(1/2:ℂ)-Â*((ϥ (Ï*u)/(2*Ġ (Ï*u)):ℝ):ℂ)‖=1/(2*Ġ (Ï*u)):=by
  have Hs:0≤‖-(1/2:ℂ)-Â*((ϥ (Ï*u)/(2*Ġ (Ï*u)):ℝ):ℂ)‖:=ô _;have Hr:0≤1/(2*Ġ (Ï*u)):=by positivity
  nlinarith[wT]
 rw[er];exact ï (by positivity) (by linarith)
lemma jw{u v:ℝ}(ua:0<u)(Od:u≤v)(RZ:v<1):ϥ (Ï*v)/Ġ (Ï*v)≤ϥ (Ï*u)/Ġ (Ï*u):=by
 have Lt:0<Ġ (Ï*u):=ca (by nlinarith[ŝ]) (by nlinarith[ŝ]);have PY:0<Ġ (Ï*v):=ca (by nlinarith[ŝ]) (by nlinarith[ŝ]);rw[ĳ PY Lt];have ņ:Ġ (Ï*v-Ï*u)=Ġ (Ï*v)*ϥ (Ï*u)-ϥ (Ï*v)*Ġ (Ï*u):=Real.sin_sub _ _;have gA:0≤Ġ (Ï*v-Ï*u):=by
  apply Real.sin_nonneg_of_nonneg_of_le_pi;·nlinarith[ŝ]
  ·nlinarith[ŝ]
 linarith
lemma iu{N:ℕ}{f:ℕ→ℝ}{θ:ℝ}(jq:0<θ)(o3:θ≤1/2)(w5:∀n,1≤n→n+2≤N→f (n+1)-f n≤f (n+2)-f (n+1))(mf:∀n,1≤n→n+1≤N→θ≤f (n+1)-f n∧f (n+1)-f n≤1-θ):‖∑n∈À 1 N,Ù (f n)‖≤2/θ:=by
 by_cases hN:N≤1
 ·have al:‖∑n∈À 1 N,Ù (f n)‖≤1:=by
   calc‖∑n∈À 1 N,Ù (f n)‖≤∑n∈À 1 N,‖Ù (f n)‖:=Ħ _ _
   _=(À 1 N).card:=by simp[ϴ]
   _≤1:=by
    have:(À 1 N).card≤1:=by simp;omega
    exact_mod_cast this
  have h2:(1:ℝ)≤2/θ:=by rw[Ţ jq];linarith
  linarith
 push Not at hN;let u:ℕ→ℝ:=fun n=>f (n+1)-f n;let c:ℕ→ℂ:=fun n=>(Ù (u n)-1)⁻¹;have a':∀n∈À 1 (N-1),Ù (f n)=c n*(Ù (f (n+1))-Ù (f n)):=by
  intro n hn;rw[Ã]at hn;have Cb:=mf n hn.1 (by omega);have bQ:=fY (ä jq Cb.1) (bo Cb.2 (by linarith));have dg:Ù (f (n+1))-Ù (f n)=Ù (f n)*(Ù (u n)-1):=by
   have hf:f (n+1)=f n+u n:=by dsimp[u];ring
   rw[hf,oa];ring
  rw[dg];dsimp[c];rw[Ľ (Ù (u n)-1)⁻¹,ř,oh bQ,ž]
 have fw:∑n∈À 1 N,Ù (f n)=(∑n∈À 1 (N-1),Ù (f n))+Ù (f N):=by
  have Sa:1≤N:=by omega
  have cv:À 1 N=insert N (À 1 (N-1)):=by ext k;simp only[Ã,Ć];omega
  rw[cv,û (by simp;omega),sO]
 have kR:∑n∈À 1 (N-1),c n*(Ù (f (n+1))-Ù (f n))=c (N-1)*Ù (f N)-c 1*Ù (f 1)+∑n∈À 1 (N-2),(c n-c (n+1))*Ù (f (n+1)):=by
  have E4:2≤N:=hN;clear a' fw w5 mf hN;induction N,E4 using Ś with
  |base=>simp;ring
  |succ m hm ih=>
   have h1:À 1 m=insert m (À 1 (m-1)):=by ext k;simp only[Ã,Ć];omega
   have h2:À 1 (m-1)=insert (m-1) (À 1 (m-2)):=by ext k;simp only[Ã,Ć];omega
   simp only[gx];rw[h1,û (by simp;omega),ih];have ņ:m+1-2=m-1:=by omega
   rw[ņ,h2,û (by simp;omega)];have et:m-1+1=m:=by omega
   rw[et];ring
 have ee:∑n∈À 1 (N-1),Ù (f n)=c (N-1)*Ù (f N)-c 1*Ù (f 1)+∑n∈À 1 (N-2),(c n-c (n+1))*Ù (f (n+1)):=by rw[Å rfl a',kR]
 let gP:ℕ→ℝ:=fun n=>ϥ (Ï*u n)/(2*Ġ (Ï*u n));have no:∀n∈À 1 (N-2),‖(c n-c (n+1))*Ù (f (n+1))‖=gP n-gP (n+1):=by
  intro n hn;rw[Ã]at hn;have h1:=mf n hn.1 (by omega);have h2:=mf (n+1) (by omega) (by omega);have hm:=w5 n hn.1 (by omega);have me:=bj (ä jq h1.1) (bo h1.2 (by linarith));have vp:=bj (ä jq h2.1) (bo h2.2 (by linarith));rw[ç,ϴ,ž];dsimp[c];rw[me,vp];have BN:(-(1/2:ℂ)-Â*(gP n:ℂ))-(-(1/2:ℂ)-Â*(gP (n+1):ℂ))=Â*(((gP (n+1)-gP n:ℝ):ℂ)):=by push_cast;ring
  dsimp[gP]at BN⊢;rw[BN,ç,dH,Ċ,á,Ω];have QF:gP (n+1)≤gP n:=by
   dsimp[gP];have al:=jw (ä jq h1.1) hm (bo h2.2 (by linarith));have B_:ϥ (Ï*u (n+1))/(2*Ġ (Ï*u (n+1)))=(ϥ (Ï*u (n+1))/Ġ (Ï*u (n+1)))/2:=by ring
   have Er:ϥ (Ï*u n)/(2*Ġ (Ï*u n))=(ϥ (Ï*u n)/Ġ (Ï*u n))/2:=by ring
   rw[B_,Er];linarith
  rw[mH (by linarith)];ring
 have jH:∑n∈À 1 (N-2),(gP n-gP (n+1))=gP 1-gP (N-1):=by
  by_cases E4:N=2;·subst E4;simp
  ·have Re:3≤N:=by omega
   clear a' fw kR ee no w5 mf hN E4;induction N,Re using Ś with
   |base=>simp
   |succ m hm ih=>
    have h1:À 1 (m+1-2)=insert (m-1) (À 1 (m-2)):=by ext k;simp only[Ã,Ć];omega
    rw[h1,û (by simp;omega),ih];have et:m-1+1=m:=by omega
    have qA:m+1-1=m:=by omega
    rw[et,qA];ring
 have tE:∀n,1≤n→n+1≤N→|gP n|≤1/(4*θ):=by
  intro n gm k8;have Cb:=mf n gm k8;have o9:=dV jq o3 Cb.1 Cb.2;have kw:0<Ġ (Ï*u n):=ä (by linarith) o9;dsimp[gP];rw[bB,Į (by positivity:0<2*Ġ (Ï*u n))];calc|ϥ (Ï*u n)|/(2*Ġ (Ï*u n))≤1/(2*Ġ (Ï*u n)):=ý (Real.abs_cos_le_one _) (by positivity)
  _≤1/(4*θ):=ï (by positivity) (by linarith)
 have tG:∀n,1≤n→n+1≤N→‖c n‖≤1/(4*θ):=by intro n gm k8;have Cb:=mf n gm k8;exact el jq o3 Cb.1 Cb.2
 have gJ:‖∑n∈À 1 N,Ù (f n)‖≤‖c (N-1)‖+‖c 1‖+(gP 1-gP (N-1))+1:=by
  rw[fw,ee];calc‖c (N-1)*Ù (f N)-c 1*Ù (f 1)+(∑n∈À 1 (N-2),(c n-c (n+1))*Ù (f (n+1)))+Ù (f N)‖≤‖c (N-1)*Ù (f N)-c 1*Ù (f 1)+∑n∈À 1 (N-2),(c n-c (n+1))*Ù (f (n+1))‖+‖Ù (f N)‖:=ŷ _ _
  _≤(‖c (N-1)*Ù (f N)-c 1*Ù (f 1)‖+‖∑n∈À 1 (N-2),(c n-c (n+1))*Ù (f (n+1))‖)+1:=by rw[ϴ];gcongr;exact ŷ _ _
  _≤(‖c (N-1)*Ù (f N)‖+‖c 1*Ù (f 1)‖)+(∑n∈À 1 (N-2),‖(c n-c (n+1))*Ù (f (n+1))‖)+1:=by
   gcongr;·exact bA _ _
   ·exact Ħ _ _
  _=‖c (N-1)‖+‖c 1‖+(gP 1-gP (N-1))+1:=by rw[ç,ϴ,ž,ç,ϴ,ž,Å rfl no,jH]
 have h1:=tG (N-1) (by omega) (by omega);have h2:=tG 1 (by omega) (by omega);have h3:=b4.mp (tE 1 (by omega) (by omega));have h4:=b4.mp (tE (N-1) (by omega) (by omega));have Qb:(1:ℝ)≤1/(2*θ):=by rw[Ţ (by positivity)];linarith
 have Ol:1/(4*θ)+1/(4*θ)+(1/(4*θ)+1/(4*θ))+1/(2*θ)≤2/θ:=by
  have BI:θ≠0:=jq.ne';have ϭ:1/(4*θ)+1/(4*θ)+(1/(4*θ)+1/(4*θ))+1/(2*θ)=3/(2*θ):=by field_simp[BI];ring
  rw[ϭ];have:3/(2*θ)≤4/(2*θ):=ý (by norm_num) (by positivity);have Qx:4/(2*θ)=2/θ:=by field_simp[BI];ring
  linarith
 linarith
lemma cN{f:ℝ→ℝ}(x:ℝ):í 2 f x=Μ (Μ f) x:=by simp[h9]
lemma eQ{k m:ℕ}{f:ℝ→ℝ}{x:ℝ}(hf:Ζ ℝ ((m+k:ℕ):RR ℕ∞) f x):Ζ ℝ (m:RR ℕ∞) (í k f) x:=by induction k generalizing m with|zero=>simpa using hf|succ k ih=>have h1:Ζ ℝ (((m+1:ℕ):RR ℕ∞)) (í k f) x:=ih (hf.of_le (by norm_cast;omega));have h2:í (k+1) f=Μ (í k f):=h9;rw[h2];exact h1.derivWithin (by norm_cast)
lemma c7{f:ℝ→ℝ}{a b lam:ℝ}(qE:0<lam)(hf:∀x∈ò a b,Ζ ℝ 2 f x)(h2:∀x∈ò a b,lam≤í 2 f x):∀x y,x∈ò a b→y∈ò a b→x≤y→lam*(y-x)≤Μ f y-Μ f x:=by
 intro x y hx hy nZ;by_cases ϭ:x=y;·subst ϭ;simp
 have bD:x<y:=bn nZ ϭ;have ņ:ò x y⊆ò a b:=gv hx.1 hy.2;have kM:∀z∈ò a b,bd ℝ (Μ f) z:=by intro z hz;have h1:Ζ ℝ 1 (Μ f) z:=(hf z hz).derivWithin (by norm_num);exact h1.differentiableAt (by norm_num)
 have st:Ą (Μ f) (ò x y):=fun z hz=>(kM z (ņ hz)).continuousAt.continuousWithinAt;have iA:bc ℝ (Μ f) (i3 x y):=fun z hz=>(kM z (ņ (Ι hz))).differentiableWithinAt;obtain⟨c,hc,nq⟩:=fm (Μ f) bD st iA;have ls:c∈ò a b:=ņ (Ι hc);have ig:=h2 c ls;rw[cN]at ig;rw[nq,Ţ (F6.mpr bD)]at ig;exact ig
lemma ex{f:ℝ→ℝ}{a b U:ℝ}(hf:∀x∈ò a b,Ζ ℝ 2 f x)(h2:∀x∈ò a b,í 2 f x≤U):∀x y,x∈ò a b→y∈ò a b→x≤y→Μ f y-Μ f x≤U*(y-x):=by
 intro x y hx hy nZ;by_cases ϭ:x=y;·subst ϭ;simp
 have bD:x<y:=bn nZ ϭ;have ņ:ò x y⊆ò a b:=gv hx.1 hy.2;have kM:∀z∈ò a b,bd ℝ (Μ f) z:=by intro z hz;have h1:Ζ ℝ 1 (Μ f) z:=(hf z hz).derivWithin (by norm_num);exact h1.differentiableAt (by norm_num)
 have st:Ą (Μ f) (ò x y):=fun z hz=>(kM z (ņ hz)).continuousAt.continuousWithinAt;have iA:bc ℝ (Μ f) (i3 x y):=fun z hz=>(kM z (ņ (Ι hz))).differentiableWithinAt;obtain⟨c,hc,nq⟩:=fm (Μ f) bD st iA;have ls:c∈ò a b:=ņ (Ι hc);have al:=h2 c ls;rw[cN]at al;rw[nq,ĩ (F6.mpr bD)]at al;exact al
lemma iG{N:ℕ}(hN:1≤N){a lam α:ℝ}(ϊ:0<lam)(fx:lam≤1)(rD:1≤α){f:ℝ→ℝ}(hf:∀x∈ò a (a+(N:ℝ)+1),Ζ ℝ 2 f x)(h2:∀x∈ò a (a+(N:ℝ)+1),lam≤í 2 f x∧í 2 f x≤α*lam):‖∑n∈À 1 N,Ù (f (a+(n:ℝ)))‖≤45*α*((N:ℝ)*lam^(1/2:ℝ)+lam^(-(1/2:ℝ))):=by
 let b:ℝ:=a+(N:ℝ)+1;have dp:a<b:=by dsimp[b];linarith[È (α:=ℝ) N]
 have D_:=c7 ϊ hf (fun x hx=>(h2 x hx).1);have Mj:=ex hf (fun x hx=>(h2 x hx).2);have es:∀x y,x∈ò a b→y∈ò a b→x≤y→Μ f x≤Μ f y:=by intro x y hx hy nZ;have:=D_ x y hx hy nZ;have:0≤lam*(y-x):=aQ ϊ.le (bl.mpr nZ);linarith
 have AM:Ą f (ò a b):=fun x hx=>(hf x hx).continuousAt.continuousWithinAt;have AE:bc ℝ f (i3 a b):=fun x hx=>((hf x (Ι hx)).differentiableAt (by norm_num)).differentiableWithinAt;have lm:∀n:ℕ,1≤n→n≤N→Μ f (a+(n:ℝ))≤f (a+(n:ℝ)+1)-f (a+(n:ℝ))∧f (a+(n:ℝ)+1)-f (a+(n:ℝ))≤Μ f (a+(n:ℝ)+1):=by
  intro n gm k8;have hx:a+(n:ℝ)∈ò a b:=⟨by linarith[È (α:=ℝ) n],by dsimp[b];linarith[show(n:ℝ)≤N by exact_mod_cast k8]⟩;have hy:a+(n:ℝ)+1∈ò a b:=⟨by linarith[È (α:=ℝ) n],by dsimp[b];linarith[show(n:ℝ)≤N by exact_mod_cast k8]⟩;have bD:a+(n:ℝ)<a+(n:ℝ)+1:=by linarith
  obtain⟨c,hc,KH⟩:=fm f bD (AM.mono (gv hx.1 hy.2)) (AE.mono (Set.Ioo_subset_Ioo hx.1 hy.2));have ls:c∈ò a b:=gv hx.1 hy.2 (Ι hc);have iS:(f (a+(n:ℝ)+1)-f (a+(n:ℝ)))/((a+(n:ℝ)+1)-(a+(n:ℝ)))=f (a+(n:ℝ)+1)-f (a+(n:ℝ)):=by ring
  rw[iS]at KH;rw[←KH];exact⟨es _ _ hx ls hc.1.le,es _ _ ls hy hc.2.le⟩
 have sk:∀n:ℕ,1≤n→n+1≤N→f (a+(n:ℝ)+1)-f (a+(n:ℝ))≤f (a+((n+1:ℕ):ℝ)+1)-f (a+((n+1:ℕ):ℝ)):=by
  intro n gm k8;have h1:=(lm n gm (by omega)).2;have yQ:=(lm (n+1) (by omega) k8).1;have dh:a+((n+1:ℕ):ℝ)=a+(n:ℝ)+1:=by push_cast;ring
  rw[dh]at yQ⊢;linarith
 let θ:ℝ:=min (1/4) (Ê lam);have jq:0<θ:=lt_min (by norm_num) (dk.mpr ϊ);have o3:θ≤1/2:=(p0 _ _).trans (by norm_num);have qc:θ≤Ê lam:=kc _ _;have KB:1/θ≤4+1/Ê lam:=by
  dsimp[θ];by_cases h:Ê lam≤1/4;·rw[RK h];linarith
  ·push Not at h;rw[lI h.le];have:0≤1/Ê lam:=by positivity
   linarith
 let is:ℤ:=⌊Μ f a⌋;let it:ℤ:=⌊Μ f b⌋;have DT:∀n∈À 1 N,⌊Μ f (a+(n:ℝ))⌋∈À is it:=by intro n hn;rw[Ã]at hn⊢;have hx:a+(n:ℝ)∈ò a b:=⟨by linarith[È (α:=ℝ) n],by dsimp[b];linarith[show(n:ℝ)≤N by exact_mod_cast hn.2]⟩;exact⟨pQ (es _ _ ⟨ň,dp.le⟩ hx hx.1),pQ (es _ _ hx ⟨dp.le,ň⟩ hx.2)⟩
 have r4:∑n∈À 1 N,Ù (f (a+(n:ℝ)))=∑m∈À is it,∑n∈(À 1 N).filter (fun n:ℕ=>⌊Μ f (a+(n:ℝ))⌋=m),Ù (f (a+(n:ℝ))):=by rw[←Ϫ DT]
 have uR:∀m∈À is it,‖∑n∈(À 1 N).filter (fun n:ℕ=>⌊Μ f (a+(n:ℝ))⌋=m),Ù (f (a+(n:ℝ)))‖≤15/Ê lam:=by
  intro m _;let Sm:=(À 1 N).filter (fun n:ℕ=>⌊Μ f (a+(n:ℝ))⌋=m);let Am:=Sm.filter (fun n:ℕ=>Μ f (a+(n:ℝ))<(m:ℝ)+θ);let Cm:=Sm.filter (fun n:ℕ=>(m:ℝ)+θ≤Μ f (a+(n:ℝ))∧(m:ℝ)+1-θ<Μ f (a+(n:ℝ)+1));let Bm:=Sm.filter (fun n:ℕ=>(m:ℝ)+θ≤Μ f (a+(n:ℝ))∧Μ f (a+(n:ℝ)+1)≤(m:ℝ)+1-θ);have aI:∑n∈Sm,Ù (f (a+(n:ℝ)))=(∑n∈Am,Ù (f (a+(n:ℝ))))+(∑n∈Bm,Ù (f (a+(n:ℝ))))+(∑n∈Cm,Ù (f (a+(n:ℝ)))):=by
   have h1:Sm=Am∪(Bm∪Cm):=by
    ext n;simp only[Am,Bm,Cm,ŏ,Á];constructor
    ·intro hn;by_cases bD:Μ f (a+(n:ℝ))<(m:ℝ)+θ;·exact Or.inl ⟨hn,bD⟩
     ·push Not at bD;by_cases al:Μ f (a+(n:ℝ)+1)≤(m:ℝ)+1-θ;·exact Or.inr (Or.inl ⟨hn,bD,al⟩)
      ·push Not at al;exact Or.inr (Or.inr ⟨hn,bD,al⟩)
    ·rintro(⟨hn,_⟩|⟨hn,_⟩|⟨hn,_⟩)<;>exact hn
   have iA:eZ Am (Bm∪Cm):=by rw[Ŭ];intro n hA Ph;simp only[Am,Bm,Cm,ŏ,Á]at hA Ph;rcases Ph with⟨_,ig,_⟩|⟨_,ig,_⟩<;>linarith
   have pt:eZ Bm Cm:=by rw[Ŭ];intro n hB hC;simp only[Bm,Cm,Á]at hB hC;linarith
   rw[h1,Ŧ iA,Ŧ pt,add_assoc]
  have yl:(Am.card:ℝ)≤θ/lam+1:=by
   by_cases bQ:Am.Nonempty
   ·let n1:=Am.min' bQ;let n2:=Am.max' bQ;have gm:n1∈Am:=mM Am bQ;have k8:n2∈Am:=iz Am bQ;have uC:n1∈Sm:=(Á.mp gm).1;have uB:n2∈Sm:=(Á.mp k8).1;have r7:n1≤n2:=dO Am n2 k8;have kG:n1∈À 1 N:=(Á.mp uC).1;have kF:n2∈À 1 N:=(Á.mp uB).1;have pY:a+(n1:ℝ)∈ò a b:=⟨by linarith[È (α:=ℝ) n1],by dsimp[b];linarith[show(n1:ℝ)≤N by exact_mod_cast(Ã.mp kG).2]⟩;have rd:a+(n2:ℝ)∈ò a b:=⟨by linarith[È (α:=ℝ) n2],by dsimp[b];linarith[show(n2:ℝ)≤N by exact_mod_cast(Ã.mp kF).2]⟩;have n8:=D_ _ _ pY rd (by linarith[show(n1:ℝ)≤n2 by exact_mod_cast r7]);have OL:(m:ℝ)≤Μ f (a+(n1:ℝ)):=by have:=(Á.mp uC).2;rw[←this];exact ml _
    have OA:Μ f (a+(n2:ℝ))<(m:ℝ)+θ:=(Á.mp k8).2;have fy:(n2:ℝ)-(n1:ℝ)≤θ/lam:=by
     rw[Ţ ϊ];have:a+(n2:ℝ)-(a+(n1:ℝ))=(n2:ℝ)-(n1:ℝ):=by ring
     rw[this]at n8;linarith
    have iR:Am⊆À n1 n2:=fun k hk=>Ã.mpr ⟨dO Am k hk,fS Am k hk⟩;have ch:Am.card≤n2-n1+1:=by
     calc Am.card≤(À n1 n2).card:=Ĝ iR
     _=n2+1-n1:=ŀ n1 n2
     _=n2-n1+1:=by omega
    have AQ:(Am.card:ℝ)≤(n2:ℝ)-(n1:ℝ)+1:=by
     have dh:((n2-n1+1:ℕ):ℝ)=(n2:ℝ)-(n1:ℝ)+1:=by rw[Α,ſ r7,ϐ]
     exact_mod_cast ch|>fun h=>(dL.mpr h).trans_eq dh
    linarith
   ·rw[Ϟ.mp bQ];simp;positivity
  have yi:(Cm.card:ℝ)≤θ/lam+2:=by
   by_cases bQ:Cm.Nonempty
   ·let n1:=Cm.min' bQ;let n2:=Cm.max' bQ;by_cases Aa:n2≤n1+1
    ·have iR:Cm⊆À n1 n2:=fun k hk=>Ã.mpr ⟨dO Cm k hk,fS Cm k hk⟩;have ch:Cm.card≤2:=by
      calc Cm.card≤(À n1 n2).card:=Ĝ iR
      _=n2+1-n1:=ŀ n1 n2
      _≤2:=by omega
     have:(Cm.card:ℝ)≤2:=by exact_mod_cast ch
     have:0≤θ/lam:=by positivity
     linarith
    ·push Not at Aa;have gm:n1∈Cm:=mM Cm bQ;have k8:n2∈Cm:=iz Cm bQ;have uC:n1∈Sm:=(Á.mp gm).1;have uB:n2∈Sm:=(Á.mp k8).1;have kG:n1∈À 1 N:=(Á.mp uC).1;have kF:n2∈À 1 N:=(Á.mp uB).1;have pY:a+(n1:ℝ)+1∈ò a b:=⟨by linarith[È (α:=ℝ) n1],by dsimp[b];linarith[show(n1:ℝ)≤N by exact_mod_cast(Ã.mp kG).2]⟩;have rd:a+(n2:ℝ)∈ò a b:=⟨by linarith[È (α:=ℝ) n2],by dsimp[b];linarith[show(n2:ℝ)≤N by exact_mod_cast(Ã.mp kF).2]⟩;have n8:=D_ _ _ pY rd (by
      have:(n1:ℝ)+1≤(n2:ℝ):=by exact_mod_cast(by omega:n1+1≤n2)
      linarith);have e7:(m:ℝ)+1-θ<Μ f (a+(n1:ℝ)+1):=(Á.mp gm).2.2;have bD:Μ f (a+(n2:ℝ))<(m:ℝ)+1:=by have:=(Á.mp uB).2;have qN:=kg (Μ f (a+(n2:ℝ)));rw[this]at qN;exact_mod_cast qN
     have fy:(n2:ℝ)-(n1:ℝ)-1≤θ/lam:=by
      rw[Ţ ϊ];have:a+(n2:ℝ)-(a+(n1:ℝ)+1)=(n2:ℝ)-(n1:ℝ)-1:=by ring
      rw[this]at n8;linarith
     have iR:Cm⊆À n1 n2:=fun k hk=>Ã.mpr ⟨dO Cm k hk,fS Cm k hk⟩;have ch:Cm.card≤n2-n1+1:=by
      calc Cm.card≤(À n1 n2).card:=Ĝ iR
      _=n2+1-n1:=ŀ n1 n2
      _=n2-n1+1:=by omega
     have AQ:(Cm.card:ℝ)≤(n2:ℝ)-(n1:ℝ)+1:=by
      have dh:((n2-n1+1:ℕ):ℝ)=(n2:ℝ)-(n1:ℝ)+1:=by rw[Α,ſ (by omega:n1≤n2),ϐ]
      exact_mod_cast ch|>fun h=>(dL.mpr h).trans_eq dh
     linarith
   ·rw[Ϟ.mp bQ];simp;positivity
  have NF:‖∑n∈Bm,Ù (f (a+(n:ℝ)))‖≤2/θ:=by
   by_cases bQ:Bm.Nonempty
   ·let n1:=Bm.min' bQ;let n2:=Bm.max' bQ;have gm:n1∈Bm:=mM Bm bQ;have k8:n2∈Bm:=iz Bm bQ;have r7:n1≤n2:=dO Bm n2 k8;have yk:Bm=À n1 n2:=by
     ext k;constructor;·intro hk;exact Ã.mpr ⟨dO Bm k hk,fS Bm k hk⟩
     ·intro hk;rw[Ã]at hk;have uC:=(Á.mp gm).1;have uB:=(Á.mp k8).1;have kG:=Ã.mp (Á.mp uC).1;have kF:=Ã.mp (Á.mp uB).1;have lr:k∈À 1 N:=Ã.mpr ⟨by omega,by omega⟩;have pY:a+(n1:ℝ)∈ò a b:=⟨by linarith[È (α:=ℝ) n1],by dsimp[b];linarith[show(n1:ℝ)≤N by exact_mod_cast kG.2]⟩;have N_:a+(k:ℝ)∈ò a b:=⟨by linarith[È (α:=ℝ) k],by dsimp[b];linarith[show(k:ℝ)≤N by exact_mod_cast(Ã.mp lr).2]⟩;have Gu:a+(k:ℝ)+1∈ò a b:=⟨by linarith[È (α:=ℝ) k],by dsimp[b];linarith[show(k:ℝ)≤N by exact_mod_cast(Ã.mp lr).2]⟩;have rd:a+(n2:ℝ)+1∈ò a b:=⟨by linarith[È (α:=ℝ) n2],by dsimp[b];linarith[show(n2:ℝ)≤N by exact_mod_cast kF.2]⟩;have Mi:(m:ℝ)+θ≤Μ f (a+(k:ℝ)):=(Á.mp gm).2.1.trans (es _ _ pY N_ (by linarith[show(n1:ℝ)≤k by exact_mod_cast hk.1]));have Mx:Μ f (a+(k:ℝ)+1)≤(m:ℝ)+1-θ:=(es _ _ Gu rd (by linarith[show(k:ℝ)≤n2 by exact_mod_cast hk.2])).trans (Á.mp k8).2.2;have MD:Μ f (a+(k:ℝ))≤Μ f (a+(k:ℝ)+1):=es _ _ N_ Gu (by linarith);have qN:⌊Μ f (a+(k:ℝ))⌋=m:=by rw[Int.floor_eq_iff];exact⟨by linarith,by linarith⟩
      exact Á.mpr ⟨Á.mpr ⟨lr,qN⟩,Mi,Mx⟩
    let M:ℕ:=n2-n1+1;let g:ℕ→ℝ:=fun j=>f (a+((n1+j-1:ℕ):ℝ))-(m:ℝ)*(j:ℝ);have rU:‖∑n∈Bm,Ù (f (a+(n:ℝ)))‖=‖∑j∈À 1 M,Ù (g j)‖:=by
     rw[yk];have sy:∑n∈À n1 n2,Ù (f (a+(n:ℝ)))=∑j∈À 1 M,Ù (g j):=by
      refine υ (fun n _=>n-n1+1) ?_ ?_ ?_ ?_;·intro n hn;rw[Ã]at hn⊢;omega
      ·intro a1 oO a2 ri ϭ;rw[Ã]at oO ri;omega
      ·intro j hj;rw[Ã]at hj;refine⟨n1+j-1,Ã.mpr ⟨by omega,by omega⟩,by omega⟩
      ·intro n hn;rw[Ã]at hn;have Mw:n1+(n-n1)=n:=by omega
       dsimp[g];rw[Mw,gr];have hint:Ù ((m:ℝ)*((n-n1+1:ℕ):ℝ))=1:=by
        have:(m:ℝ)*((n-n1+1:ℕ):ℝ)=((m*((n-n1+1:ℕ):ℤ):ℤ):ℝ):=by push_cast;ring
        rw[this];exact kT _
       rw[hint,star_one,ž]
     rw[sy]
    rw[rU];refine iu jq o3 ?_ ?_
    ·intro j rh qG;have Hy:n1+j-1+1≤N:=by have:=(Ã.mp (Á.mp (Á.mp k8).1).1).2;omega
     have OO:=sk (n1+j-1) (by have:=(Ã.mp (Á.mp (Á.mp gm).1).1).1;omega) Hy;dsimp[g];have me:((n1+j:ℕ):ℝ)=((n1+j-1:ℕ):ℝ)+1:=by
      have:n1+j=(n1+j-1)+1:=by omega
      rw[this];push_cast;ring
     have vp:((n1+(j+1):ℕ):ℝ)=((n1+j-1+1:ℕ):ℝ)+1:=by
      have:n1+(j+1)=(n1+j-1+1)+1:=by omega
      rw[this];push_cast;ring
     have OX:((n1+j-1+1:ℕ):ℝ)=((n1+j:ℕ):ℝ):=by congr 1;omega
     have BP:((j+1:ℕ):ℝ)=(j:ℝ)+1:=by push_cast;ring
     have ta:((j+2:ℕ):ℝ)=(j:ℝ)+2:=by push_cast;ring
     rw[vp,OX,BP,ta];rw[OX]at OO;have M5:a+((n1+j:ℕ):ℝ)=a+((n1+j-1:ℕ):ℝ)+1:=by linarith
     have oO:a+(((n1+j:ℕ):ℝ)+1)=a+((n1+j:ℕ):ℝ)+1:=by ring
     rw[oO];rw[←M5]at OO;linarith
    ·intro j rh qG;have sb:n1+j-1∈Bm:=by rw[yk,Ã];omega
     have lr:=Ã.mp (Á.mp (Á.mp sb).1).1;have DP:=lm (n1+j-1) lr.1 lr.2;have Mi:=(Á.mp sb).2.1;have Mx:=(Á.mp sb).2.2;dsimp[g];have hc:((n1+j:ℕ):ℝ)=((n1+j-1:ℕ):ℝ)+1:=by
      have:n1+j=(n1+j-1)+1:=by omega
      rw[this];push_cast;ring
     rw[hc];have Qk:((j+1:ℕ):ℝ)=(j:ℝ)+1:=by push_cast;ring
     rw[Qk];have xW:a+(((n1+j-1:ℕ):ℝ)+1)=a+((n1+j-1:ℕ):ℝ)+1:=by ring
     rw[xW];constructor<;>linarith
   ·rw[Ϟ.mp bQ];simp;positivity
  have JM:‖∑n∈Am,Ù (f (a+(n:ℝ)))‖≤θ/lam+1:=by
   calc‖∑n∈Am,Ù (f (a+(n:ℝ)))‖≤∑n∈Am,‖Ù (f (a+(n:ℝ)))‖:=Ħ _ _
   _=(Am.card:ℝ):=by simp[ϴ]
   _≤θ/lam+1:=yl
  have JF:‖∑n∈Cm,Ù (f (a+(n:ℝ)))‖≤θ/lam+2:=by
   calc‖∑n∈Cm,Ù (f (a+(n:ℝ)))‖≤∑n∈Cm,‖Ù (f (a+(n:ℝ)))‖:=Ħ _ _
   _=(Cm.card:ℝ):=by simp[ϴ]
   _≤θ/lam+2:=yi
  have gL:Ê lam≤1:=by
   calc Ê lam≤Ê 1:=ck fx
   _=1:=p5
  have gK:0<Ê lam:=dk.mpr ϊ;have Co:(1:ℝ)≤1/Ê lam:=by rw[Ţ gK];linarith
  have Ke:θ/lam≤1/Ê lam:=by
   calc θ/lam≤Ê lam/lam:=ý qc ϊ.le
   _=1/Ê lam:=by rw[sN ϊ.ne' gK.ne',Ċ,bV ϊ.le]
  rw[aI];calc‖(∑n∈Am,Ù (f (a+(n:ℝ))))+(∑n∈Bm,Ù (f (a+(n:ℝ))))+(∑n∈Cm,Ù (f (a+(n:ℝ))))‖≤‖(∑n∈Am,Ù (f (a+(n:ℝ))))+(∑n∈Bm,Ù (f (a+(n:ℝ))))‖+‖∑n∈Cm,Ù (f (a+(n:ℝ)))‖:=ŷ _ _
  _≤‖∑n∈Am,Ù (f (a+(n:ℝ)))‖+‖∑n∈Bm,Ù (f (a+(n:ℝ)))‖+‖∑n∈Cm,Ù (f (a+(n:ℝ)))‖:=by gcongr;exact ŷ _ _
  _≤(θ/lam+1)+(2/θ)+(θ/lam+2):=by linarith
  _≤(1/Ê lam+1)+(2*(4+1/Ê lam))+(1/Ê lam+2):=by
   have:2/θ=2*(1/θ):=by ring
   linarith
  _=4/Ê lam+11:=by ring
  _≤15/Ê lam:=by
   have Sn:(11:ℝ)≤11/Ê lam:=by have:=Ç Co (by norm_num:(0:ℝ)≤11);linarith[show 11*(1/Ê lam)=11/Ê lam by ring]
   have Ls:4/Ê lam+11/Ê lam=15/Ê lam:=by ring
   linarith
 have z3:((À is it).card:ℝ)≤α*lam*((N:ℝ)+1)+2:=by
  have OE:is≤ it:=pQ (es _ _ ⟨ň,dp.le⟩ ⟨dp.le,ň⟩ dp.le);have xS:((À is it).card:ℝ)=(it:ℝ)-(is:ℝ)+1:=by
   have h1:(À is it).card=(it+1-is).toNat:=Int.card_Icc is it;rw[h1];have gA:0≤ it+1-is:=by omega
   have h2:(((it+1-is).toNat:ℕ):ℝ)=((it+1-is:ℤ):ℝ):=by exact_mod_cast Int.toNat_of_nonneg gA
   rw[h2];push_cast;ring
  rw[xS];have h1:(it:ℝ)≤Μ f b:=ml _;have yQ:Μ f a-1<(is:ℝ):=by linarith[kg (Μ f a)]
  have h3:Μ f b-Μ f a≤α*lam*(b-a):=Mj a b ⟨ň,dp.le⟩ ⟨dp.le,ň⟩ dp.le;have QN:b-a=(N:ℝ)+1:=by dsimp[b];ring
  rw[QN]at h3;linarith
 rw[r4];have qq:lam^(1/2:ℝ)=Ê lam:=(cl lam).symm;have uk:lam^(-(1/2:ℝ))=1/Ê lam:=by rw[ü ϊ.le,qq,Ť]
 rw[qq,uk];have gK:0<Ê lam:=dk.mpr ϊ;have xn:lam/Ê lam=Ê lam:=by rw[div_eq_iff gK.ne',bV ϊ.le]
 have gL:Ê lam≤1/Ê lam:=by have:Ê lam≤1:=(ck fx).trans_eq p5;rw[Ţ gK];nlinarith
 calc‖∑m∈À is it,∑n∈(À 1 N).filter (fun n:ℕ=>⌊Μ f (a+(n:ℝ))⌋=m),Ù (f (a+(n:ℝ)))‖≤∑m∈À is it,‖∑n∈(À 1 N).filter (fun n:ℕ=>⌊Μ f (a+(n:ℝ))⌋=m),Ù (f (a+(n:ℝ)))‖:=Ħ _ _
 _≤∑_m∈À is it,(15/Ê lam):=Í uR
 _=((À is it).card:ℝ)*(15/Ê lam):=by simp
 _≤(α*lam*((N:ℝ)+1)+2)*(15/Ê lam):=by exact Ë z3 (by positivity)
 _=15*α*(N:ℝ)*(lam/Ê lam)+15*α*(lam/Ê lam)+30*(1/Ê lam):=by ring
 _=15*α*(N:ℝ)*Ê lam+15*α*Ê lam+30*(1/Ê lam):=by rw[xn]
 _≤45*α*((N:ℝ)*Ê lam+1/Ê lam):=by
  have h1:15*α*Ê lam≤15*α*(1/Ê lam):=by exact Ç gL (by positivity)
  have h2:30*(1/Ê lam)≤30*α*(1/Ê lam):=by
   have:(30:ℝ)≤30*α:=by linarith
   exact Ë this (by positivity)
  have h3:0≤30*α*(N:ℝ)*Ê lam:=by positivity
  linarith
lemma mO{N H:ℕ}(Pb:1≤H)(Pa:H≤N){z:ℕ→ℂ}(hz:∀n,‖z n‖≤1):‖∑n∈À 1 N,z n‖^2≤2*(N:ℝ)^2/(H:ℝ)+4*(N:ℝ)/(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖:=by
 have e_:(0:ℝ)<(H:ℝ):=by exact_mod_cast(by omega:0<H)
 let Z:ℕ→ℂ:=fun n=>if 1≤n∧n≤N then z n else 0;have ee:(H:ℂ)*∑n∈À 1 N,z n=∑m∈À 1 (N+H),∑j∈À 1 H,Z (m-j):=by
  have ku:∑m∈À 1 (N+H),∑j∈À 1 H,Z (m-j)=∑j∈À 1 H,∑m∈À 1 (N+H),Z (m-j):=đ;rw[ku];have j0:∀j∈À 1 H,∑m∈À 1 (N+H),Z (m-j)=∑n∈À 1 N,z n:=by
   intro j hj;rw[Ã]at hj;have As:∑m∈À 1 (N+H),Z (m-j)=∑m∈(À 1 (N+H)).filter (fun m=>1+j≤ m∧m≤N+j),z (m-j):=by
    rw[ë];refine Å rfl fun m hm=>?_;rw[Ã]at hm;dsimp[Z];by_cases h:1+j≤ m∧m≤N+j;·rw[ĉ ⟨by omega,by omega⟩,ĉ h]
    ·rw[ø (by omega),ø h]
   rw[As];refine υ (fun m _=>m-j) ?_ ?_ ?_ ?_;·intro m hm;rw[Á]at hm;rw[Ã];omega
   ·intro m1 et m2 qA ϭ;rw[Á]at et qA;omega
   ·intro n hn;rw[Ã]at hn;exact⟨n+j,Á.mpr ⟨Ã.mpr ⟨by omega,by omega⟩,by omega,by omega⟩,by omega⟩
   ·intro m _;rfl
  rw[Å rfl j0,Ę,ŀ];simp[show H+1-1=H by omega]
 have ND:(H:ℝ)^2*‖∑n∈À 1 N,z n‖^2≤((N+H:ℕ):ℝ)*∑m∈À 1 (N+H),‖∑j∈À 1 H,Z (m-j)‖^2:=by
  have h1:(H:ℝ)*‖∑n∈À 1 N,z n‖=‖∑m∈À 1 (N+H),∑j∈À 1 H,Z (m-j)‖:=by rw[←ee,ç,Η]
  have h2:‖∑m∈À 1 (N+H),∑j∈À 1 H,Z (m-j)‖≤∑m∈À 1 (N+H),‖∑j∈À 1 H,Z (m-j)‖:=Ħ _ _;have h3:(∑m∈À 1 (N+H),‖∑j∈À 1 H,Z (m-j)‖)^2≤((À 1 (N+H)).card:ℝ)*∑m∈À 1 (N+H),‖∑j∈À 1 H,Z (m-j)‖^2:=sq_sum_le_card_mul_sum_sq;have ii:(À 1 (N+H)).card=N+H:=by rw[ŀ];omega
  rw[ii]at h3;have Lz:((H:ℝ)*‖∑n∈À 1 N,z n‖)^2≤(∑m∈À 1 (N+H),‖∑j∈À 1 H,Z (m-j)‖)^2:=by rw[h1];exact Þ (ô _) h2 2
  nlinarith[Lz,h3]
 have kK:∑m∈À 1 (N+H),‖∑j∈À 1 H,Z (m-j)‖^2≤(H:ℝ)*(N:ℝ)+2*(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖:=by
  have Dc:∀m,(‖∑j∈À 1 H,Z (m-j)‖^2:ℝ)=(∑j1∈À 1 H,∑j2∈À 1 H,Z (m-j1)*ľ (Z (m-j2))).re:=by
   intro m;have hC:((‖∑j∈À 1 H,Z (m-j)‖^2:ℝ):ℂ)=∑j1∈À 1 H,∑j2∈À 1 H,Z (m-j1)*ľ (Z (m-j2)):=by rw[bP,←bf,ŧ];have M1:(ó ℂ) (∑j∈À 1 H,Z (m-j))=∑j∈À 1 H,ľ (Z (m-j)):=gR (ó ℂ) _ _;rw[M1];simp_rw[Ü]
   rw[←Ϝ (‖∑j∈À 1 H,Z (m-j)‖^2),hC]
  have mv:∑m∈À 1 (N+H),‖∑j∈À 1 H,Z (m-j)‖^2=(∑j1∈À 1 H,∑j2∈À 1 H,∑m∈À 1 (N+H),Z (m-j1)*ľ (Z (m-j2))).re:=by simp_rw[Dc,←i'];congr 1;rw[đ];refine Å rfl fun j1 _=>?_;rw[đ]
  rw[mv];have Hl:∀j1∈À 1 H,∀j2∈À 1 H,(∑m∈À 1 (N+H),Z (m-j1)*ľ (Z (m-j2))).re≤ if j1=j2 then(N:ℝ)else‖∑n∈À 1 (N-(if j1<j2 then j2-j1 else j1-j2)),z (n+(if j1<j2 then j2-j1 else j1-j2))*ľ (z n)‖:=by
   intro j1 rh j2 qG;rw[Ã]at rh qG;split_ifs with ϭ bD
   ·subst ϭ;have h1:∀m∈À 1 (N+H),(Z (m-j1)*ľ (Z (m-j1))).re=‖Z (m-j1)‖^2:=by
     intro m _;rw[Ĺ,bf];have:(((‖Z (m-j1)‖:ℂ)^2)).re=‖Z (m-j1)‖^2:=by rw[←bP,Ϝ]
     exact this
    rw[i',Å rfl h1];have sg:∑m∈À 1 (N+H),‖Z (m-j1)‖^2=∑m∈(À 1 (N+H)).filter (fun m=>1+j1≤ m∧m≤N+j1),‖z (m-j1)‖^2:=by
     rw[ë];refine Å rfl fun m _=>?_;dsimp[Z];by_cases h:1+j1≤ m∧m≤N+j1;·rw[ĉ ⟨by omega,by omega⟩,ĉ h]
     ·rw[ø (by omega),ø h];simp
    rw[sg];calc∑m∈(À 1 (N+H)).filter (fun m=>1+j1≤ m∧m≤N+j1),‖z (m-j1)‖^2≤∑_m∈(À 1 (N+H)).filter (fun m=>1+j1≤ m∧m≤N+j1),(1:ℝ):=by refine Í fun m _=>?_;have:=hz (m-j1);nlinarith[ô (z (m-j1))]
    _=(((À 1 (N+H)).filter (fun m=>1+j1≤ m∧m≤N+j1)).card:ℝ):=by simp
    _=(N:ℝ):=by
     have Ix:(À 1 (N+H)).filter (fun m=>1+j1≤ m∧m≤N+j1)=À (1+j1) (N+j1):=by ext m;simp only[Á,Ã];omega
     rw[Ix,ŀ];exact_mod_cast(by omega:N+j1+1-(1+j1)=N)
   ·let h:=j2-j1;have m4:∑m∈À 1 (N+H),Z (m-j1)*ľ (Z (m-j2))=∑n∈À 1 (N-h),z (n+h)*ľ (z n):=by
     have sg:∑m∈À 1 (N+H),Z (m-j1)*ľ (Z (m-j2))=∑m∈(À 1 (N+H)).filter (fun m=>1+j2≤ m∧m≤N+j1),z (m-j1)*ľ (z (m-j2)):=by
      rw[ë];refine Å rfl fun m _=>?_;dsimp[Z];by_cases hc:1+j2≤ m∧m≤N+j1;·rw[ĉ ⟨by omega,by omega⟩,ĉ ⟨by omega,by omega⟩,ĉ hc]
      ·rw[ø hc];by_cases h1:1≤ m-j1∧m-j1≤N
       ·have h2:¬(1≤ m-j2∧m-j2≤N):=by omega
        rw[ĉ h1,ø h2,lJ,ϕ]
       ·rw[ø h1,bC]
     rw[sg];refine υ (fun m _=>m-j2) ?_ ?_ ?_ ?_;·intro m hm;rw[Á]at hm;rw[Ã];omega
     ·intro m1 et m2 qA Ep;rw[Á]at et qA;omega
     ·intro n hn;rw[Ã]at hn;exact⟨n+j2,Á.mpr ⟨Ã.mpr ⟨by omega,by omega⟩,by omega,by omega⟩,by omega⟩
     ·intro m hm;rw[Á]at hm;have:m-j1=m-j2+h:=by omega
      rw[this]
    rw[m4];exact aT _
   ·have e7:j2<j1:=by omega
    let h:=j1-j2;have m4:∑m∈À 1 (N+H),Z (m-j1)*ľ (Z (m-j2))=ľ (∑n∈À 1 (N-h),z (n+h)*ľ (z n)):=by
     have sg:∑m∈À 1 (N+H),Z (m-j1)*ľ (Z (m-j2))=∑m∈(À 1 (N+H)).filter (fun m=>1+j1≤ m∧m≤N+j2),z (m-j1)*ľ (z (m-j2)):=by
      rw[ë];refine Å rfl fun m _=>?_;dsimp[Z];by_cases hc:1+j1≤ m∧m≤N+j2;·rw[ĉ ⟨by omega,by omega⟩,ĉ ⟨by omega,by omega⟩,ĉ hc]
      ·rw[ø hc];by_cases h1:1≤ m-j1∧m-j1≤N
       ·have h2:¬(1≤ m-j2∧m-j2≤N):=by omega
        rw[ĉ h1,ø h2,lJ,ϕ]
       ·rw[ø h1,bC]
     rw[sg,Ĺ,gR (ó ℂ)];refine υ (fun m _=>m-j1) ?_ ?_ ?_ ?_;·intro m hm;rw[Á]at hm;rw[Ã];omega
     ·intro m1 et m2 qA Ep;rw[Á]at et qA;omega
     ·intro n hn;rw[Ã]at hn;exact⟨n+j1,Á.mpr ⟨Ã.mpr ⟨by omega,by omega⟩,by omega,by omega⟩,by omega⟩
     ·intro m hm;rw[Á]at hm;have:m-j2=m-j1+h:=by omega
      rw[this,←Ĺ,star_mul,star_star,Ľ]
    rw[m4];exact(aT _).trans_eq (pL _)
  rw[i'];calc∑j1∈À 1 H,(∑j2∈À 1 H,∑m∈À 1 (N+H),Z (m-j1)*ľ (Z (m-j2))).re=∑j1∈À 1 H,∑j2∈À 1 H,(∑m∈À 1 (N+H),Z (m-j1)*ľ (Z (m-j2))).re:=by refine Å rfl fun j1 _=>i' _ _
  _≤∑j1∈À 1 H,∑j2∈À 1 H,(if j1=j2 then(N:ℝ)else‖∑n∈À 1 (N-(if j1<j2 then j2-j1 else j1-j2)),z (n+(if j1<j2 then j2-j1 else j1-j2))*ľ (z n)‖):=by refine Í fun j1 rh=>Í fun j2 qG=>Hl j1 rh j2 qG
  _≤(H:ℝ)*(N:ℝ)+2*(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖:=by
   let g:ℕ→ℝ:=fun h=>‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖;have gA:∀h,0≤g h:=fun _=>ô _;have wi:∀j1∈À 1 H,∑j2∈À 1 H,(if j1=j2 then(N:ℝ)else g (if j1<j2 then j2-j1 else j1-j2))≤(N:ℝ)+2*∑h∈À 1 (H-1),g h:=by
    intro j1 rh;rw[Ã]at rh;have kN:À 1 H=insert j1 ((À 1 (j1-1))∪(À (j1+1) H)):=by ext k;simp only[Ã,Ć,ŏ];omega
    have zQ:j1∉À 1 (j1-1)∪À (j1+1) H:=by simp only[ŏ,Ã];omega
    have cR:eZ (À 1 (j1-1)) (À (j1+1) H):=by rw[Ŭ];intro k h1 h2;simp only[Ã]at h1 h2;omega
    rw[kN,û zQ,ĉ rfl,Ŧ cR];have OD:∑j2∈À 1 (j1-1),(if j1=j2 then(N:ℝ)else g (if j1<j2 then j2-j1 else j1-j2))≤∑h∈À 1 (H-1),g h:=by
     have MO:∑j2∈À 1 (j1-1),(if j1=j2 then(N:ℝ)else g (if j1<j2 then j2-j1 else j1-j2))=∑h∈À 1 (j1-1),g h:=by
      refine υ (fun j2 _=>j1-j2) ?_ ?_ ?_ ?_;·intro j2 qG;rw[Ã]at qG⊢;omega
      ·intro a1 oO a2 ri Ep;rw[Ã]at oO ri;omega
      ·intro h hh;rw[Ã]at hh;exact⟨j1-h,Ã.mpr ⟨by omega,by omega⟩,by omega⟩
      ·intro j2 qG;rw[Ã]at qG;rw[ø (by omega),ø (by omega)]
     rw[MO];exact Ð (fn (by omega)) (fun _ _ _=>gA _)
    have LH:∑j2∈À (j1+1) H,(if j1=j2 then(N:ℝ)else g (if j1<j2 then j2-j1 else j1-j2))≤∑h∈À 1 (H-1),g h:=by
     have MN:∑j2∈À (j1+1) H,(if j1=j2 then(N:ℝ)else g (if j1<j2 then j2-j1 else j1-j2))=∑h∈À 1 (H-j1),g h:=by
      refine υ (fun j2 _=>j2-j1) ?_ ?_ ?_ ?_;·intro j2 qG;rw[Ã]at qG⊢;omega
      ·intro a1 oO a2 ri Ep;rw[Ã]at oO ri;omega
      ·intro h hh;rw[Ã]at hh;exact⟨j1+h,Ã.mpr ⟨by omega,by omega⟩,by omega⟩
      ·intro j2 qG;rw[Ã]at qG;rw[ø (by omega),ĉ (by omega)]
     rw[MN];exact Ð (fn (by omega)) (fun _ _ _=>gA _)
    linarith
   calc∑j1∈À 1 H,∑j2∈À 1 H,(if j1=j2 then(N:ℝ)else g (if j1<j2 then j2-j1 else j1-j2))≤∑Sq∈À 1 H,((N:ℝ)+2*∑h∈À 1 (H-1),g h):=Í wi
   _=(H:ℝ)*((N:ℝ)+2*∑h∈À 1 (H-1),g h):=by rw[Ę,ŀ,show H+1-1=H by omega,ŗ]
   _=(H:ℝ)*(N:ℝ)+2*(H:ℝ)*∑h∈À 1 (H-1),g h:=by ring
 have Rc:((N+H:ℕ):ℝ)≤2*(N:ℝ):=by
  have:N+H≤2*N:=by omega
  exact_mod_cast this
 have xP:(H:ℝ)^2*‖∑n∈À 1 N,z n‖^2≤2*(N:ℝ)*((H:ℝ)*(N:ℝ)+2*(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖):=by
  have zS:0≤(H:ℝ)*(N:ℝ)+2*(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖:=by have:0≤∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖:=ą (fun _ _=>ô _);positivity
  calc(H:ℝ)^2*‖∑n∈À 1 N,z n‖^2≤((N+H:ℕ):ℝ)*∑m∈À 1 (N+H),‖∑j∈À 1 H,Z (m-j)‖^2:=ND
  _≤((N+H:ℕ):ℝ)*((H:ℝ)*(N:ℝ)+2*(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖):=Ç kK (È _)
  _≤2*(N:ℝ)*((H:ℝ)*(N:ℝ)+2*(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖):=Ë Rc zS
 have Fg:0<(H:ℝ)^2:=by positivity
 have eu:=(le_div_iff₀' Fg).mpr xP;have rV:2*(N:ℝ)*((H:ℝ)*(N:ℝ)+2*(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖)/(H:ℝ)^2=2*(N:ℝ)^2/(H:ℝ)+4*(N:ℝ)/(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),z (n+h)*ľ (z n)‖:=by field_simp[e_.ne'];ring
 linarith
def ú(k:ℕ):ℝ:=1/((2:ℝ)^k-2)
def à(k:ℕ):ℝ:=1/(2:ℝ)^(k-2)
def Ö(k:ℕ):ℝ:=1/(2:ℝ)^(k-1)
lemma g2{k:ℕ}(hk:2≤k):0<ú k:=by
 unfold ú;have Rx:(4:ℝ)≤(2:ℝ)^k:=by
  calc(4:ℝ)=(2:ℝ)^2:=by norm_num
  _≤(2:ℝ)^k:=Β (by norm_num) hk
 have dB:(0:ℝ)<(2:ℝ)^k-2:=by linarith
 positivity
lemma nY{k:ℕ}(hk:2≤k):ú (k+1)=(1/2)*(ú k/(ú k+1)):=by
 unfold ú;have Rx:(4:ℝ)≤(2:ℝ)^k:=by
  calc(4:ℝ)=(2:ℝ)^2:=by norm_num
  _≤(2:ℝ)^k:=Β (by norm_num) hk
 have h1:(2:ℝ)^k-2≠0:=by linarith
 have h2:(2:ℝ)^(k+1)-2≠0:=by rw[ag];linarith
 have h3:(2:ℝ)^k-1≠0:=by linarith
 have eM:(1:ℝ)/((2:ℝ)^k-2)+1=((2:ℝ)^k-1)/((2:ℝ)^k-2):=by rw[Ť,nI h1,add_mul,Gb h1];ring
 rw[eM,div_div_div_cancel_right₀ h1,ag,Cr];congr 1;ring
lemma nX{k:ℕ}(hk:2≤k):à (k+1)=à k/2:=by
 unfold à;have h:k+1-2=(k-2)+1:=by omega
 rw[h,ag];ring
lemma nW{k:ℕ}(hk:2≤k):Ö (k+1)=Ö k/2:=by
 unfold Ö;have h:k+1-1=(k-1)+1:=by omega
 rw[h,ag];ring
lemma eI{k:ℕ}(Sr:2≤k):à k≤1:=by unfold à;have h1:(1:ℝ)≤(2:ℝ)^(k-2):=cB (by norm_num);exact div_le_one_of_le₀ h1 (by positivity)
lemma fc{k:ℕ}{f:ℝ→ℝ}{a b h:ℝ}(hh:0<h)(hf:∀x∈ò a (b+h),Ζ ℝ (k+1) f x):(∀x∈ò a b,Ζ ℝ k (fun y=>f (y+h)-f y) x)∧∀x∈ò a b,∃ξ∈i3 x (x+h),í k (fun y=>f (y+h)-f y) x=h*í (k+1) f ξ:=by
 have tF:∀x∈ò a b,Ζ ℝ (k+1) (fun y=>f (y+h)) x:=by intro x hx;exact(hf (x+h) ⟨by linarith[hx.1],by linarith[hx.2]⟩).comp x (Pv.add jB)
 have xR:∀x∈ò a b,Ζ ℝ (k+1) f x:=fun x hx=>hf x ⟨hx.1,by linarith[hx.2]⟩;refine⟨fun x hx=>((tF x hx).sub (xR x hx)).of_le (by norm_cast;omega),?_⟩;intro x hx;have ņ:í k (fun y=>f (y+h)-f y) x=í k (fun y=>f (y+h)) x-í k f x:=by
  apply iteratedDeriv_sub;·exact((tF x hx).of_le (by norm_cast;omega))
  ·exact((xR x hx).of_le (by norm_cast;omega))
 have xN:í k (fun y=>f (y+h)) x=í k f (x+h):=congrFun (iteratedDeriv_comp_add_const k f h) x;rw[ņ,xN];have dg:∀y∈ò x (x+h),bd ℝ (í k f) y:=by intro y hy;have Gs:y∈ò a (b+h):=⟨by linarith[hx.1,hy.1],by linarith[hx.2,hy.2]⟩;have M2:Ζ ℝ 1 (í k f) y:=eQ ((hf y Gs).of_le (by norm_cast;omega));exact M2.differentiableAt (by norm_num)
 have kP:Ą (í k f) (ò x (x+h)):=fun y hy=>(dg y hy).continuousAt.continuousWithinAt;have xD:bc ℝ (í k f) (i3 x (x+h)):=fun y hy=>(dg y (Ι hy)).differentiableWithinAt;obtain⟨ξ,Kd,iS⟩:=fm (í k f) (by linarith:x<x+h) kP xD;refine⟨ξ,Kd,?_⟩;rw[h9];have GS:x+h-x=h:=by ring
 rw[GS,nI hh.ne']at iS;linarith
lemma km:∀k:ℕ,2≤k→∃C:ℝ,1≤C∧∀{N:ℕ},1≤N→∀{a lam α:ℝ},0<lam→lam≤1→1≤α→∀{f:ℝ→ℝ},(∀x∈ò a (a+(N:ℝ)+1),Ζ ℝ k f x)→(∀x∈ò a (a+(N:ℝ)+1),lam≤í k f x∧í k f x≤α*lam)→‖∑n∈À 1 N,Ù (f (a+(n:ℝ)))‖≤C*α*(N:ℝ)*(lam^ú k+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
 intro k hk;induction k,hk using Ś with
 |base=>
  refine⟨45,by norm_num,?_⟩;intro N hN a lam α ϊ fx rD f hf h2;have mf:=iG hN ϊ fx rD hf h2;have ij:(0:ℝ)<(N:ℝ):=by exact_mod_cast(by omega:0<N)
  have hA:ú 2=1/2:=by unfold ú;norm_num
  have hC:à 2=1:=by unfold à;norm_num
  have hD:Ö 2=1/2:=by unfold Ö;norm_num
  rw[hA,hC,hD,Ļ];have dn:(N:ℝ)*((N:ℝ)⁻¹*lam^(-(1/2:ℝ)))=lam^(-(1/2:ℝ)):=by field_simp[ij.ne']
  have rV:45*α*(N:ℝ)*(lam^(1/2:ℝ)+(N:ℝ)⁻¹*lam^(-(1/2:ℝ)))=45*α*((N:ℝ)*lam^(1/2:ℝ)+lam^(-(1/2:ℝ))):=by
   calc 45*α*(N:ℝ)*(lam^(1/2:ℝ)+(N:ℝ)⁻¹*lam^(-(1/2:ℝ)))=45*α*((N:ℝ)*lam^(1/2:ℝ)+(N:ℝ)*((N:ℝ)⁻¹*lam^(-(1/2:ℝ)))):=by ring
   _=45*α*((N:ℝ)*lam^(1/2:ℝ)+lam^(-(1/2:ℝ))):=by rw[dn]
  linarith
 |succ k hk ih=>
  obtain⟨Ck,NC,Ri⟩:=ih;refine⟨Ê (4+4*Ck)+2,by linarith[Ψ (4+4*Ck)],?_⟩;intro N hN a lam α ϊ fx rD f hf jZ;have ij:(0:ℝ)<(N:ℝ):=by exact_mod_cast(by omega:0<N)
  have mF:0<ú k:=g2 hk;let eH:ℝ:=ú k/(ú k+1);have Aw:0<eH:=by positivity
  have KF:eH<1:=by dsimp[eH];rw[div_lt_one (by linarith)];linarith
  have RB:2*ú (k+1)=eH:=by rw[nY hk];dsimp[eH];ring
  have wH:1≤lam^(-eH):=by rw[ü ϊ.le,Pt (ł ϊ _)];exact mI ϊ.le fx Aw.le
  let H0:ℕ:=⌊lam^(-eH)⌋₊;have tT:1≤H0:=aS (by simpa using wH);let H:ℕ:=min N H0;have Pb:1≤H:=le_min hN tT;have Pa:H≤N:=p0 N H0;have yc:H≤H0:=kc N H0;have e_:(0:ℝ)<(H:ℝ):=by exact_mod_cast(by omega:0<H)
  have oU:(H:ℝ)≤lam^(-eH):=(dL.mpr yc).trans (ŋ (by positivity));have u7:(H:ℝ)*lam≤1:=by
   calc(H:ℝ)*lam≤lam^(-eH)*lam:=Ë oU ϊ.le
   _=lam^(-eH)*lam^(1:ℝ):=by rw[Ξ]
   _=lam^(1-eH):=by rw[←Ŋ ϊ];congr 1;ring
   _≤1:=mI ϊ.le fx (by linarith)
  have yb:((H:ℝ)*lam)^ú k≤lam^eH:=by
   have h1:(H:ℝ)*lam≤lam^(1-eH):=by
    calc(H:ℝ)*lam≤lam^(-eH)*lam^(1:ℝ):=by rw[Ξ];exact Ë oU ϊ.le
    _=lam^(1-eH):=by rw[←Ŋ ϊ];congr 1;ring
   calc((H:ℝ)*lam)^ú k≤(lam^(1-eH))^ú k:=Ğ (by positivity) h1 mF.le
   _=lam^((1-eH)*ú k):=(ė ϊ.le _ _).symm
   _=lam^eH:=by congr 1;dsimp[eH];field_simp[(by linarith:ú k+1≠0)];ring
  have hA:=mO Pb Pa (z:=fun n=>Ù (f (a+(n:ℝ)))) (fun n=>(ϴ _).le);have j0:∀h∈À 1 (H-1),‖∑n∈À 1 (N-h),Ù (f (a+((n+h:ℕ):ℝ)))*ľ (Ù (f (a+(n:ℝ))))‖≤Ck*α*(N:ℝ)*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
   intro h hh;rw[Ã]at hh;have nh:(0:ℝ)<(h:ℝ):=by exact_mod_cast(by omega:0<h)
   have Nm:1≤N-h:=by omega
   have tP:(0:ℝ)<((N-h:ℕ):ℝ):=by exact_mod_cast(by omega:0<N-h)
   have E2:((N-h:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast pM N h
   have rT:∑n∈À 1 (N-h),Ù (f (a+((n+h:ℕ):ℝ)))*ľ (Ù (f (a+(n:ℝ))))=∑n∈À 1 (N-h),Ù ((fun y=>f (y+(h:ℝ))-f y) (a+(n:ℝ))):=by refine Å rfl fun n _=>?_;rw[←gr];congr 1;push_cast;ring
   rw[rT];have wf:∀x∈ò a (a+((N-h:ℕ):ℝ)+1+(h:ℝ)),Ζ ℝ (k+1) f x:=by
    intro x hx;refine hf x ⟨hx.1,?_⟩;have dh:((N-h:ℕ):ℝ)+(h:ℝ)=(N:ℝ):=by exact_mod_cast ő (by omega:h≤N)
    linarith[hx.2]
   obtain⟨If,Ef⟩:=fc nh wf;have HD:0<(h:ℝ)*lam:=rl nh ϊ;have L8:(h:ℝ)*lam≤1:=by
    calc(h:ℝ)*lam≤(H:ℝ)*lam:=Ë (by exact_mod_cast(by omega:h≤H)) ϊ.le
    _≤1:=u7
   have Ig:∀x∈ò a (a+((N-h:ℕ):ℝ)+1),(h:ℝ)*lam≤í k (fun y=>f (y+(h:ℝ))-f y) x∧í k (fun y=>f (y+(h:ℝ))-f y) x≤α*((h:ℝ)*lam):=by
    intro x hx;obtain⟨ξ,Kd,CJ⟩:=Ef x hx;have zb:ξ∈ò a (a+(N:ℝ)+1):=by
     have dh:((N-h:ℕ):ℝ)+(h:ℝ)=(N:ℝ):=by exact_mod_cast ő (by omega:h≤N)
     exact⟨by linarith[hx.1,Kd.1],by linarith[hx.2,Kd.2]⟩
    have KC:=jZ ξ zb;rw[CJ];constructor;·exact Ç KC.1 nh.le
    ·calc(h:ℝ)*í (k+1) f ξ≤(h:ℝ)*(α*lam):=Ç KC.2 nh.le
     _=α*((h:ℝ)*lam):=by ring
   have cy:=Ri Nm HD L8 rD If Ig;have rf:((N-h:ℕ):ℝ)*((h:ℝ)*lam)^ú k≤(N:ℝ)*lam^eH:=by
    calc((N-h:ℕ):ℝ)*((h:ℝ)*lam)^ú k≤(N:ℝ)*((H:ℝ)*lam)^ú k:=by gcongr;exact_mod_cast(by omega:h≤H)
    _≤(N:ℝ)*lam^eH:=Ç yb ij.le
   have qk:((N-h:ℕ):ℝ)*(((N-h:ℕ):ℝ)^(-à k)*((h:ℝ)*lam)^(-Ö k))≤(N:ℝ)*((N:ℝ)^(-à k)*lam^(-Ö k)):=by
    have Fs:0≤1-à k:=by linarith[eI hk]
    have E1:((N-h:ℕ):ℝ)*((N-h:ℕ):ℝ)^(-à k)=((N-h:ℕ):ℝ)^(1-à k):=by
     calc((N-h:ℕ):ℝ)*((N-h:ℕ):ℝ)^(-à k)=((N-h:ℕ):ℝ)^(1:ℝ)*((N-h:ℕ):ℝ)^(-à k):=by rw[Ξ]
     _=((N-h:ℕ):ℝ)^(1+-à k):=(Ŋ tP _ _).symm
     _=((N-h:ℕ):ℝ)^(1-à k):=by rw[eT]
    have E0:(N:ℝ)*(N:ℝ)^(-à k)=(N:ℝ)^(1-à k):=by
     calc(N:ℝ)*(N:ℝ)^(-à k)=(N:ℝ)^(1:ℝ)*(N:ℝ)^(-à k):=by rw[Ξ]
     _=(N:ℝ)^(1+-à k):=(Ŋ ij _ _).symm
     _=(N:ℝ)^(1-à k):=by rw[eT]
    have Nl:((N-h:ℕ):ℝ)^(1-à k)≤(N:ℝ)^(1-à k):=Ğ tP.le E2 Fs;have Ec:(1:ℝ)≤(h:ℝ):=by exact_mod_cast hh.1
    have ϧ:0<Ö k:=by unfold Ö;positivity
    have Eb:(h:ℝ)^(-Ö k)≤1:=by rw[ü nh.le,inv_le_one₀ (ł nh _)];exact eD Ec ϧ.le
    have w2:((h:ℝ)*lam)^(-Ö k)≤lam^(-Ö k):=by
     rw[ϡ nh.le ϊ.le];calc(h:ℝ)^(-Ö k)*lam^(-Ö k)≤1*lam^(-Ö k):=Ë Eb (Ó ϊ.le _)
     _=lam^(-Ö k):=Ċ _
    calc((N-h:ℕ):ℝ)*(((N-h:ℕ):ℝ)^(-à k)*((h:ℝ)*lam)^(-Ö k))=(((N-h:ℕ):ℝ)*((N-h:ℕ):ℝ)^(-à k))*((h:ℝ)*lam)^(-Ö k):=by ring
    _=((N-h:ℕ):ℝ)^(1-à k)*((h:ℝ)*lam)^(-Ö k):=by rw[E1]
    _≤(N:ℝ)^(1-à k)*lam^(-Ö k):=Ź Nl w2 (Ó HD.le _) (Ó ij.le _)
    _=(N:ℝ)*((N:ℝ)^(-à k)*lam^(-Ö k)):=by rw[←E0];ring
   calc‖∑n∈À 1 (N-h),Ù ((fun y=>f (y+(h:ℝ))-f y) (a+(n:ℝ)))‖≤Ck*α*((N-h:ℕ):ℝ)*(((h:ℝ)*lam)^ú k+((N-h:ℕ):ℝ)^(-à k)*((h:ℝ)*lam)^(-Ö k)):=cy
   _=Ck*α*(((N-h:ℕ):ℝ)*((h:ℝ)*lam)^ú k+((N-h:ℕ):ℝ)*(((N-h:ℕ):ℝ)^(-à k)*((h:ℝ)*lam)^(-Ö k))):=by ring
   _≤Ck*α*((N:ℝ)*lam^eH+(N:ℝ)*((N:ℝ)^(-à k)*lam^(-Ö k))):=by exact Ç (bK rf qk) (by positivity)
   _=Ck*α*(N:ℝ)*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by ring
  have H4:1/(H:ℝ)≤2*lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k):=by
   dsimp[H];by_cases DR:N≤H0
   ·rw[lI DR];have h1:1/(N:ℝ)≤(N:ℝ)^(-à k):=by rw[Ť,←Ļ];exact Ø (by exact_mod_cast hN) (by linarith[eI hk])
    have xm:1≤lam^(-Ö k):=by rw[ü ϊ.le,Pt (ł ϊ _)];exact mI ϊ.le fx (by unfold Ö;positivity)
    have h2:(N:ℝ)^(-à k)≤(N:ℝ)^(-à k)*lam^(-Ö k):=le_mul_of_one_le_right (Ó ij.le _) xm;have h3:0≤2*lam^eH:=by positivity
    linarith
   ·push Not at DR;rw[RK DR.le];have Ny:lam^(-eH)<(H0:ℝ)+1:=ϖ _;have Fh:lam^(-eH)≤2*(H0:ℝ):=by
     have:(1:ℝ)≤(H0:ℝ):=by exact_mod_cast tT
     linarith
    have h1:1/(H0:ℝ)≤2*lam^eH:=by
     have Bb:(0:ℝ)<(H0:ℝ):=by exact_mod_cast(by omega:0<H0)
     rw[ĩ Bb];have dn:lam^eH*lam^(-eH)=1:=by rw[←Ŋ ϊ,N0,jQ]
     calc(1:ℝ)=lam^eH*lam^(-eH):=dn.symm
     _≤lam^eH*(2*(H0:ℝ)):=Ç Fh (Ó ϊ.le _)
     _=2*lam^eH*(H0:ℝ):=by ring
    have h2:0≤(N:ℝ)^(-à k)*lam^(-Ö k):=by positivity
    linarith
  have mw:∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),Ù (f (a+((n+h:ℕ):ℝ)))*ľ (Ù (f (a+(n:ℝ))))‖≤(H:ℝ)*(Ck*α*(N:ℝ)*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k))):=by
   calc∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),Ù (f (a+((n+h:ℕ):ℝ)))*ľ (Ù (f (a+(n:ℝ))))‖≤∑_h∈À 1 (H-1),(Ck*α*(N:ℝ)*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k))):=Í j0
   _=((À 1 (H-1)).card:ℝ)*(Ck*α*(N:ℝ)*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k))):=by simp
   _≤(H:ℝ)*(Ck*α*(N:ℝ)*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k))):=by
    have ii:((À 1 (H-1)).card:ℝ)≤(H:ℝ):=by rw[ŀ];exact_mod_cast(by omega:H-1+1-1≤H)
    exact Ë ii (by positivity)
  have Dd:‖∑n∈À 1 N,Ù (f (a+(n:ℝ)))‖^2≤(4+4*Ck)*α^2*(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
   have FM:α≤α^2:=by nlinarith
   have JU:1≤α^2:=by nlinarith
   have o5:2*(N:ℝ)^2/(H:ℝ)≤4*α^2*(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
    have jX:2*(N:ℝ)^2/(H:ℝ)=2*(N:ℝ)^2*(1/(H:ℝ)):=by ring
    rw[jX];have gA:0≤lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k):=by positivity
    calc 2*(N:ℝ)^2*(1/(H:ℝ))≤2*(N:ℝ)^2*(2*lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=Ç H4 (by positivity)
    _≤4*(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
     have:0≤(N:ℝ)^(-à k)*lam^(-Ö k):=by positivity
     nlinarith
    _≤4*α^2*(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
     have:0≤(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by positivity
     nlinarith
   have v3:4*(N:ℝ)/(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),Ù (f (a+((n+h:ℕ):ℝ)))*ľ (Ù (f (a+(n:ℝ))))‖≤4*Ck*α^2*(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
    calc 4*(N:ℝ)/(H:ℝ)*∑h∈À 1 (H-1),‖∑n∈À 1 (N-h),Ù (f (a+((n+h:ℕ):ℝ)))*ľ (Ù (f (a+(n:ℝ))))‖≤4*(N:ℝ)/(H:ℝ)*((H:ℝ)*(Ck*α*(N:ℝ)*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)))):=Ç mw (by positivity)
    _=4*Ck*α*(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by field_simp[e_.ne']
    _≤4*Ck*α^2*(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
     have:0≤4*Ck*(N:ℝ)^2*(lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=by positivity
     nlinarith
   linarith
  have gL:Ê (lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k))≤lam^ú (k+1)+(N:ℝ)^(-à (k+1))*lam^(-Ö (k+1)):=by
   have rf:Ê (lam^eH)=lam^ú (k+1):=by rw[cl,←ė ϊ.le,←RB];congr 1;ring
   have qk:Ê ((N:ℝ)^(-à k)*lam^(-Ö k))=(N:ℝ)^(-à (k+1))*lam^(-Ö (k+1)):=by rw[eW (Ó ij.le _),cl,cl,←ė ij.le,←ė ϊ.le,nX hk,nW hk];congr 1<;>congr 1<;>ring
   rw[←rf,←qk];have Hs:0≤Ê (lam^eH):=Ψ _;have Hr:0≤Ê ((N:ℝ)^(-à k)*lam^(-Ö k)):=Ψ _;rw[dY (by positivity)];rw[add_sq,dZ (by positivity),dZ (by positivity)];nlinarith
  have kE:‖∑n∈À 1 N,Ù (f (a+(n:ℝ)))‖≤Ê (4+4*Ck)*α*(N:ℝ)*(lam^ú (k+1)+(N:ℝ)^(-à (k+1))*lam^(-Ö (k+1))):=by
   have h1:=ck Dd;rw[fO (ô _)]at h1;rw[eW (by positivity),eW (by positivity),eW (by positivity),fO (by linarith),fO ij.le]at h1;calc‖∑n∈À 1 N,Ù (f (a+(n:ℝ)))‖≤Ê (4+4*Ck)*α*(N:ℝ)*Ê (lam^eH+(N:ℝ)^(-à k)*lam^(-Ö k)):=h1
   _≤Ê (4+4*Ck)*α*(N:ℝ)*(lam^ú (k+1)+(N:ℝ)^(-à (k+1))*lam^(-Ö (k+1))):=Ç gL (by positivity)
  have gA:0≤α*(N:ℝ)*(lam^ú (k+1)+(N:ℝ)^(-à (k+1))*lam^(-Ö (k+1))):=by positivity
  nlinarith
lemma iq{k:ℕ}(hk:2≤k):∃C:ℝ,1≤C∧∀{N:ℕ},1≤N→∀{a lam α:ℝ},0<lam→lam≤1→1≤α→∀{f:ℝ→ℝ},(∀x∈ò a (a+(N:ℝ)+1),Ζ ℝ k f x)→((∀x∈ò a (a+(N:ℝ)+1),lam≤í k f x∧í k f x≤α*lam)∨(∀x∈ò a (a+(N:ℝ)+1),lam≤-(í k f x)∧-(í k f x)≤α*lam))→‖∑n∈À 1 N,Ù (f (a+(n:ℝ)))‖≤C*α*(N:ℝ)*(lam^ú k+(N:ℝ)^(-à k)*lam^(-Ö k)):=by
 obtain⟨C,KO,dB⟩:=km k hk;refine⟨C,KO,?_⟩;intro N hN a lam α ϊ fx rD f hf wl;rcases wl with hp|hn;·exact dB hN ϊ fx rD hf hp
 ·have zT:∀x∈ò a (a+(N:ℝ)+1),Ζ ℝ k (fun y=>-f y) x:=fun x hx=>(hf x hx).neg;have zU:∀x∈ò a (a+(N:ℝ)+1),lam≤í k (fun y=>-f y) x∧í k (fun y=>-f y) x≤α*lam:=by intro x hx;have r6:í k (fun y=>-f y) x=-(í k f x):=iteratedDeriv_neg k f x;rw[r6];exact hn x hx
  have n3:=dB hN ϊ fx rD zT zU;have wg:‖∑n∈À 1 N,Ù (f (a+(n:ℝ)))‖=‖∑n∈À 1 N,Ù (-f (a+(n:ℝ)))‖:=by
   have:∑n∈À 1 N,Ù (-f (a+(n:ℝ)))=ľ (∑n∈À 1 N,Ù (f (a+(n:ℝ)))):=by rw[Ĺ,gR (ó ℂ)];refine Å rfl fun n _=>n_ _
   rw[this,pL]
  rw[wg];exact n3
lemma eL(k:ℕ)(hk:1≤k){q r x:ℝ}(hq:0<q)(dB:0<q*x+r):í k (fun y:ℝ=>Real.log (q*y+r)) x=(-1:ℝ)^(k-1)*((k-1).factorial:ℝ)*q^k*(q*x+r)^(-(k:ℤ)):=by
 induction k,hk using Ś generalizing x with
 |base=>
  simp only[iteratedDeriv_one,Nat.sub_self,oe,yD,ϐ,Ċ,ys,zpow_neg_one];have hd:è (fun y:ℝ=>Real.log (q*y+r)) (q/(q*x+r)) x:=by
   have h1:è (fun y:ℝ=>q*y+r) q x:=by simpa using((ay x).const_mul q).add_const r
   exact h1.log dB.ne'
  rw[hd.deriv,ϒ]
 |succ k hk ih=>
  rw[h9];have MM:(í k (fun y:ℝ=>Real.log (q*y+r)))=ᶠ[𝓝 x](fun y:ℝ=>(-1:ℝ)^(k-1)*((k-1).factorial:ℝ)*q^k*(q*y+r)^(-(k:ℤ))):=by have Hp:IsOpen {y:ℝ|0<q*y+r}:=J3 Ĕ (by fun_prop);filter_upwards[Hp.mem_nhds dB]with y hy;exact ih hy
  rw[MM.deriv_eq];have iv:è (fun y:ℝ=>(q*y+r)^(-(k:ℤ))) (((-(k:ℤ):ℤ):ℝ)*(q*x+r)^(-(k:ℤ)-1)*q) x:=by
   have h1:è (fun y:ℝ=>q*y+r) q x:=by simpa using((ay x).const_mul q).add_const r
   exact(hasDerivAt_zpow (-(k:ℤ)) (q*x+r) (Or.inl dB.ne')).comp x h1
  have Ih:=iv.const_mul ((-1:ℝ)^(k-1)*((k-1).factorial:ℝ)*q^k);rw[Ih.deriv];have j3:((k:ℕ).factorial:ℝ)=(k:ℝ)*((k-1).factorial:ℝ):=by cases k with|zero=>omega|succ m=>simp only[gx,Nat.factorial_succ,Ŕ]
  have ņ:k+1-1=k:=by omega
  have wG:(-1:ℝ)^k=(-1:ℝ)^(k-1)*(-1:ℝ):=by cases k with|zero=>omega|succ m=>simp[ag]
  have Gn:-(k:ℤ)-1=-((k+1:ℕ):ℤ):=by omega
  rw[ņ,Gn,j3,wG,ag];push_cast;ring
lemma f0(k:ℕ){q r x:ℝ}(dB:0<q*x+r):Ζ ℝ k (fun y:ℝ=>Real.log (q*y+r)) x:=by have h1:Ζ ℝ k (fun y:ℝ=>q*y+r) x:=(jB.mul Pv).add jB;exact(Real.contDiffAt_log.mpr dB.ne').comp x h1
lemma i1{k:ℕ}(hk:2≤k):∃C:ℝ,1≤C∧∀{q:ℕ},1≤q→∀{r:ℕ},1≤r→ r≤q→∀{A N:ℕ},1≤N→q≤A→N≤A→∀{T:ℝ},1≤|T|→((k-1).factorial:ℝ)*|T| *(q:ℝ)^k/(2*Ï*((q:ℝ)*(A:ℝ))^k)≤1→‖∑m∈À 1 N,(((q*(A+m)+r:ℕ):ℂ)^(-(Â*(T:ℂ))))‖≤C*(A:ℝ)*((((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^ú k+(A:ℝ)^(-à k)*(((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^(-Ö k)):=by
 obtain⟨C0,Si,Le⟩:=iq hk;refine⟨C0*(5:ℝ)^k*(5:ℝ)^((k:ℝ)*Ö k)*(2*Ï)^Ö k+1,by
  have:0≤C0*(5:ℝ)^k*(5:ℝ)^((k:ℝ)*Ö k)*(2*Ï)^Ö k:=by
   have:0<Ö k:=by unfold Ö;positivity
   positivity
  linarith,?_⟩;intro q hq r k7 BS A N hN FS Rd T rj qD;have Nn:N≤2*A:=by omega
 have Ŗ:(0:ℝ)<(q:ℝ):=by exact_mod_cast(by omega:0<q)
 have gb:(0:ℝ)<(A:ℝ):=by exact_mod_cast(by omega:0<A)
 have ij:(0:ℝ)<(N:ℝ):=by exact_mod_cast(by omega:0<N)
 have x2:0< |T|:=by linarith
 let f:ℝ→ℝ:=fun x=>-(T/(2*Ï))*Real.log ((q:ℝ)*x+(r:ℝ));have ee:∑m∈À 1 N,(((q*(A+m)+r:ℕ):ℂ)^(-(Â*(T:ℂ))))=∑m∈À 1 N,Ù (f ((A:ℝ)+(m:ℝ))):=by
  refine Å rfl fun m _=>?_;have ll:(0:ℝ)<((q*(A+m)+r:ℕ):ℝ):=by exact_mod_cast(by omega:0<q*(A+m)+r)
  rw[Ė (by exact_mod_cast ll.ne')];unfold Ù f;have n6:Ϲ (((q*(A+m)+r:ℕ):ℂ))=(Real.log ((q:ℝ)*((A:ℝ)+(m:ℝ))+(r:ℝ)):ℂ):=by rw[←ĕ,←ύ ll.le];congr 1;push_cast;ring
  rw[n6];congr 1;have Hg:(Ï:ℂ)≠0:=by exact_mod_cast ŝ.ne'
  push_cast;field_simp[Hg]
 rw[ee];have I0:∀x∈ò (A:ℝ) ((A:ℝ)+(N:ℝ)+1),Ζ ℝ k f x:=by
  intro x hx;have wB:0<(q:ℝ)*x+(r:ℝ):=by
   have:(0:ℝ)≤(q:ℝ)*x:=by nlinarith[hx.1]
   have:(1:ℝ)≤(r:ℝ):=by exact_mod_cast k7
   linarith
  exact jB.mul (f0 k wB)
 let lam:ℝ:=((k-1).factorial:ℝ)*|T| *(q:ℝ)^k/(2*Ï*(5*(q:ℝ)*(A:ℝ))^k);let α:ℝ:=(5:ℝ)^k;have ϊ:0<lam:=by
  have:0<((k-1).factorial:ℝ):=by exact_mod_cast gW (k-1)
  positivity
 have mx:α*lam=((k-1).factorial:ℝ)*|T| *(q:ℝ)^k/(2*Ï*((q:ℝ)*(A:ℝ))^k):=by
  dsimp[α,lam];have h5:(5*(q:ℝ)*(A:ℝ))^k=(5:ℝ)^k*((q:ℝ)*(A:ℝ))^k:=by rw[ř,eV]
  rw[h5];have NI:(5:ℝ)^k≠0:=by positivity
  field_simp[NI]
 have rD:1≤α:=cB (by norm_num);have fx:lam≤1:=by have h1:lam≤α*lam:=kV ϊ.le rD;linarith[mx]
 have j4:∀x∈ò (A:ℝ) ((A:ℝ)+(N:ℝ)+1),í k f x=(-1:ℝ)^k*(T/(2*Ï))*((k-1).factorial:ℝ)*(q:ℝ)^k*((q:ℝ)*x+(r:ℝ))^(-(k:ℤ)):=by
  intro x hx;have wB:0<(q:ℝ)*x+(r:ℝ):=by
   have:(1:ℝ)≤(r:ℝ):=by exact_mod_cast k7
   nlinarith[hx.1]
  dsimp[f];rw[iteratedDeriv_const_mul_field,eL k (by omega) Ŗ wB];have iV:-(T/(2*Ï))*((-1:ℝ)^(k-1)*((k-1).factorial:ℝ)*(q:ℝ)^k*((q:ℝ)*x+(r:ℝ))^(-(k:ℤ)))=(-1:ℝ)^k*(T/(2*Ï))*((k-1).factorial:ℝ)*(q:ℝ)^k*((q:ℝ)*x+(r:ℝ))^(-(k:ℤ)):=by
   have hp:(-1:ℝ)^k=-((-1:ℝ)^(k-1)):=by cases k with|zero=>omega|succ m=>simp[ag]
   rw[hp];ring
  exact iV
 have m7:∀x∈ò (A:ℝ) ((A:ℝ)+(N:ℝ)+1),(q:ℝ)*(A:ℝ)≤(q:ℝ)*x+(r:ℝ)∧(q:ℝ)*x+(r:ℝ)≤5*(q:ℝ)*(A:ℝ):=by
  intro x hx;have BU:(r:ℝ)≤(q:ℝ):=by exact_mod_cast BS
  have O5:(N:ℝ)≤2*(A:ℝ):=by exact_mod_cast Nn
  have Co:(1:ℝ)≤(A:ℝ):=by exact_mod_cast(by omega:1≤A)
  constructor;·have:(0:ℝ)≤(r:ℝ):=È r;nlinarith[hx.1]
  ·nlinarith[hx.2]
 have wl:(∀x∈ò (A:ℝ) ((A:ℝ)+(N:ℝ)+1),lam≤í k f x∧í k f x≤α*lam)∨(∀x∈ò (A:ℝ) ((A:ℝ)+(N:ℝ)+1),lam≤-(í k f x)∧-(í k f x)≤α*lam):=by
  have HG:∀x∈ò (A:ℝ) ((A:ℝ)+(N:ℝ)+1),lam≤|í k f x|∧|í k f x|≤α*lam:=by
   intro x hx;rw[j4 x hx];have De:=m7 x hx;have wB:0<(q:ℝ)*x+(r:ℝ):=ä (by positivity) De.1;have uY:|(-1:ℝ)^k*(T/(2*Ï))*((k-1).factorial:ℝ)*(q:ℝ)^k*((q:ℝ)*x+(r:ℝ))^(-(k:ℤ))|=((k-1).factorial:ℝ)*|T| *(q:ℝ)^k/(2*Ï*((q:ℝ)*x+(r:ℝ))^k):=by
    have Ej:(0:ℝ)<((k-1).factorial:ℝ):=by exact_mod_cast gW (k-1)
    have G9:(0:ℝ)<(q:ℝ)^k:=by positivity
    have Fn:(0:ℝ)<2*Ï:=by positivity
    have ze:(0:ℝ)<((q:ℝ)*x+(r:ℝ))^(-(k:ℤ)):=zpow_pos wB _;rw[a7,a7,a7,a7,rm,Gd,RQ,fM,Ċ,bB,Į Fn,Į Ej,Į G9,Į ze,zpow_neg,zpow_natCast];ring
   rw[uY,mx];dsimp[lam];have Kt:((q:ℝ)*(A:ℝ))^k≤((q:ℝ)*x+(r:ℝ))^k:=Þ (by positivity) De.1 k;have Ku:((q:ℝ)*x+(r:ℝ))^k≤(5*(q:ℝ)*(A:ℝ))^k:=Þ wB.le De.2 k;constructor;·exact ď (by positivity) (by positivity) (by gcongr)
   ·exact ď (by positivity) (by positivity) (by gcongr)
  by_cases r2:0≤(-1:ℝ)^k*T
  ·left;intro x hx;have De:=m7 x hx;have wB:0<(q:ℝ)*x+(r:ℝ):=ä (by positivity) De.1;have gA:0≤í k f x:=by
    rw[j4 x hx];have j3:0≤((k-1).factorial:ℝ):=È _;have h1:(-1:ℝ)^k*(T/(2*Ï))*((k-1).factorial:ℝ)*(q:ℝ)^k*((q:ℝ)*x+(r:ℝ))^(-(k:ℤ))=((-1:ℝ)^k*T)*(((k-1).factorial:ℝ)*(q:ℝ)^k*((q:ℝ)*x+(r:ℝ))^(-(k:ℤ))/(2*Ï)):=by ring
    rw[h1];exact aQ r2 (by positivity)
   simpa[ă gA]using HG x hx
  ·right;push Not at r2;intro x hx;have De:=m7 x hx;have wB:0<(q:ℝ)*x+(r:ℝ):=ä (by positivity) De.1;have Qe:í k f x≤0:=by
    rw[j4 x hx];have h1:(-1:ℝ)^k*(T/(2*Ï))*((k-1).factorial:ℝ)*(q:ℝ)^k*((q:ℝ)*x+(r:ℝ))^(-(k:ℤ))=((-1:ℝ)^k*T)*(((k-1).factorial:ℝ)*(q:ℝ)^k*((q:ℝ)*x+(r:ℝ))^(-(k:ℤ))/(2*Ï)):=by ring
    rw[h1];exact mul_nonpos_of_nonpos_of_nonneg r2.le (by positivity)
   simpa[mH Qe]using HG x hx
 have n3:=Le hN ϊ fx rD I0 wl;let cT:ℝ:=((k-1).factorial:ℝ)*|T|/(A:ℝ)^k;have jN:0<cT:=by
  have:0<((k-1).factorial:ℝ):=by exact_mod_cast gW (k-1)
  positivity
 have oH:lam=cT/(2*Ï*(5:ℝ)^k):=by
  dsimp[lam,cT];have h5:(5*(q:ℝ)*(A:ℝ))^k=(5:ℝ)^k*(q:ℝ)^k*(A:ℝ)^k:=by rw[eV,eV]
  rw[h5];have r0:(q:ℝ)^k≠0:=by positivity
  field_simp[r0]
 have xG:1≤2*Ï*(5:ℝ)^k:=by have h1:1≤(5:ℝ)^k:=cB (by norm_num);nlinarith[cH]
 have uM:lam≤cT:=by rw[oH];exact p3 jN.le xG
 have Bg:lam^ú k≤cT^ú k:=Ğ ϊ.le uM (g2 hk).le;have Bf:lam^(-Ö k)=(2*Ï)^Ö k*(5:ℝ)^((k:ℝ)*Ö k)*cT^(-Ö k):=by rw[oH,kX jN.le (by positivity),ü jN.le,ü (by positivity),div_inv_eq_mul];rw[ϡ (by positivity) (by positivity),←Đ (5:ℝ) k,←ė (by norm_num:(0:ℝ)≤5)];ring
 have qO:1≤(2*Ï)^Ö k*(5:ℝ)^((k:ℝ)*Ö k):=by
  have ϧ:0<Ö k:=by unfold Ö;positivity
  have h1:1≤(2*Ï)^Ö k:=eD (by linarith[cH]) ϧ.le;have h2:1≤(5:ℝ)^((k:ℝ)*Ö k):=eD (by norm_num) (by positivity);nlinarith
 have xO:lam^ú k+(N:ℝ)^(-à k)*lam^(-Ö k)≤(2*Ï)^Ö k*(5:ℝ)^((k:ℝ)*Ö k)*(cT^ú k+(N:ℝ)^(-à k)*cT^(-Ö k)):=by rw[Bf];have h1:lam^ú k≤(2*Ï)^Ö k*(5:ℝ)^((k:ℝ)*Ö k)*cT^ú k:=Bg.trans (kV (Ó jN.le _) qO);linarith
 have tQ:(N:ℝ)≤(A:ℝ):=by exact_mod_cast Rd
 have Fs:0≤1-à k:=by linarith[eI hk]
 have E3:(N:ℝ)*(cT^ú k+(N:ℝ)^(-à k)*cT^(-Ö k))≤(A:ℝ)*(cT^ú k+(A:ℝ)^(-à k)*cT^(-Ö k)):=by
  have h1:(N:ℝ)*cT^ú k≤(A:ℝ)*cT^ú k:=Ë tQ (Ó jN.le _);have Jk:(N:ℝ)*(N:ℝ)^(-à k)=(N:ℝ)^(1-à k):=by
   calc(N:ℝ)*(N:ℝ)^(-à k)=(N:ℝ)^(1:ℝ)*(N:ℝ)^(-à k):=by rw[Ξ]
   _=(N:ℝ)^(1+-à k):=(Ŋ ij _ _).symm
   _=(N:ℝ)^(1-à k):=by rw[eT]
  have JL:(A:ℝ)*(A:ℝ)^(-à k)=(A:ℝ)^(1-à k):=by
   calc(A:ℝ)*(A:ℝ)^(-à k)=(A:ℝ)^(1:ℝ)*(A:ℝ)^(-à k):=by rw[Ξ]
   _=(A:ℝ)^(1+-à k):=(Ŋ gb _ _).symm
   _=(A:ℝ)^(1-à k):=by rw[eT]
  have h2:(N:ℝ)*((N:ℝ)^(-à k)*cT^(-Ö k))≤(A:ℝ)*((A:ℝ)^(-à k)*cT^(-Ö k)):=by
   calc(N:ℝ)*((N:ℝ)^(-à k)*cT^(-Ö k))=((N:ℝ)*(N:ℝ)^(-à k))*cT^(-Ö k):=by ring
   _=(N:ℝ)^(1-à k)*cT^(-Ö k):=by rw[Jk]
   _≤(A:ℝ)^(1-à k)*cT^(-Ö k):=Ë (Ğ ij.le tQ Fs) (Ó jN.le _)
   _=(A:ℝ)*((A:ℝ)^(-à k)*cT^(-Ö k)):=by rw[←JL];ring
  linarith
 calc‖∑m∈À 1 N,Ù (f ((A:ℝ)+(m:ℝ)))‖≤C0*α*(N:ℝ)*(lam^ú k+(N:ℝ)^(-à k)*lam^(-Ö k)):=n3
 _≤C0*α*(N:ℝ)*((2*Ï)^Ö k*(5:ℝ)^((k:ℝ)*Ö k)*(cT^ú k+(N:ℝ)^(-à k)*cT^(-Ö k))):=Ç xO (by positivity)
 _=(C0*(5:ℝ)^k*(5:ℝ)^((k:ℝ)*Ö k)*(2*Ï)^Ö k)*((N:ℝ)*(cT^ú k+(N:ℝ)^(-à k)*cT^(-Ö k))):=by dsimp[α];ring
 _≤(C0*(5:ℝ)^k*(5:ℝ)^((k:ℝ)*Ö k)*(2*Ï)^Ö k)*((A:ℝ)*(cT^ú k+(A:ℝ)^(-à k)*cT^(-Ö k))):=Ç E3 (by positivity)
 _≤(C0*(5:ℝ)^k*(5:ℝ)^((k:ℝ)*Ö k)*(2*Ï)^Ö k+1)*(A:ℝ)*(cT^ú k+(A:ℝ)^(-à k)*cT^(-Ö k)):=by
  have gA:0≤(A:ℝ)*(cT^ú k+(A:ℝ)^(-à k)*cT^(-Ö k)):=by positivity
  nlinarith
lemma bu{N:ℕ}(hN:1≤N){c:ℕ→ℂ}{w:ℕ→ℝ}{B:ℝ}(hB:0≤B)(f6:∀n,1≤n→n≤N→0≤w n)(o4:∀n,1≤n→n+1≤N→w (n+1)≤w n)(e6:∀m,1≤ m→m≤N→‖∑n∈À 1 m,c n‖≤B):‖∑n∈À 1 N,c n*(w n:ℂ)‖≤w 1*B:=by
 let S:ℕ→ℂ:=fun m=>∑n∈À 1 m,c n;have kR:∑n∈À 1 N,c n*(w n:ℂ)=S N*(w N:ℂ)+∑m∈À 1 (N-1),S m*((w m-w (m+1):ℝ):ℂ):=by
  clear f6 o4 e6;induction N,hN using Ś with
  |base=>simp[S]
  |succ M hM ih=>
   have h1:À 1 (M+1)=insert (M+1) (À 1 M):=by ext k;simp only[Ã,Ć];omega
   have h2:À 1 (M+1-1)=insert M (À 1 (M-1)):=by ext k;simp only[Ã,Ć];omega
   rw[h1,û (by simp),ih,h2,û (by simp;omega)];have Q7:S (M+1)=S M+c (M+1):=by dsimp[S];rw[h1,û (by simp),sO]
   rw[Q7];push_cast;ring
 rw[kR];have jH:w N+∑m∈À 1 (N-1),(w m-w (m+1))=w 1:=by
  clear f6 o4 e6 kR;induction N,hN using Ś with
  |base=>simp
  |succ M hM ih=>
   have h2:À 1 (M+1-1)=insert M (À 1 (M-1)):=by ext k;simp only[Ã,Ć];omega
   rw[h2,û (by simp;omega)];linarith
 calc‖S N*(w N:ℂ)+∑m∈À 1 (N-1),S m*((w m-w (m+1):ℝ):ℂ)‖≤‖S N*(w N:ℂ)‖+‖∑m∈À 1 (N-1),S m*((w m-w (m+1):ℝ):ℂ)‖:=ŷ _ _
 _≤‖S N‖*w N+∑m∈À 1 (N-1),‖S m*((w m-w (m+1):ℝ):ℂ)‖:=by rw[ç,á,ã (f6 N hN ň)];gcongr;exact Ħ _ _
 _≤B*w N+∑m∈À 1 (N-1),B*(w m-w (m+1)):=by
  have h1:‖S N‖*w N≤B*w N:=Ë (e6 N hN ň) (f6 N hN ň);have h2:∑m∈À 1 (N-1),‖S m*((w m-w (m+1):ℝ):ℂ)‖≤∑m∈À 1 (N-1),B*(w m-w (m+1)):=by refine Í fun m hm=>?_;rw[Ã]at hm;have dg:0≤w m-w (m+1):=bl.mpr (o4 m hm.1 (by omega));rw[ç,á,ã dg];exact Ë (e6 m hm.1 (by omega)) dg
  linarith
 _=B*(w N+∑m∈À 1 (N-1),(w m-w (m+1))):=by rw[←Ü];ring
 _=w 1*B:=by rw[jH,Ľ]
lemma aU{n:ℕ}(hn:1≤n)(σ T:ℝ):‖(n:ℂ)^(-(σ+Â*T))‖=(n:ℝ)^(-σ):=by
 have ak:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
 rw[←ĕ,Ŏ ak];congr 1;simp
lemma a3{σ T:ℝ}(fj:1<σ):ê (fun n:ℕ=>if n=0 then(0:ℂ)else(n:ℂ)^(-(σ+Â*T))):=by
 refine SA ?_;have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
 refine h1.congr fun n=>?_;by_cases hn:n=0;·subst hn;simp[gd (by linarith:-σ≠0)]
 ·rw[ø hn,aU (by omega)]
lemma Ũ{q:ℕ}[Ž q](χ:Ò ℂ q){x:Ñ q}(hx:kf x):‖χ x‖=1:=by
 obtain⟨u,rfl⟩:=hx;have LX:u^bb (Ñ q)ˣ=1:=pow_card_eq_one;have h1:χ (u:Ñ q)^bb (Ñ q)ˣ=1:=by rw[←map_pow,←Units.val_pow_eq_pow_val,LX,gT,l7]
 have h2:‖χ (u:Ñ q)‖^bb (Ñ q)ˣ=1:=by rw[←Bu,h1,dT]
 have dB:0<bb (Ñ q)ˣ:=Fintype.card_pos;have gA:0≤‖χ (u:Ñ q)‖:=ô _;by_contra bQ;rcases bm bQ with bD|e7;·have:‖χ (u:Ñ q)‖^bb (Ñ q)ˣ<1^bb (Ñ q)ˣ:=Fy bD gA dB.ne';rw[fM]at this;linarith
 ·have:(1:ℝ)^bb (Ñ q)ˣ<‖χ (u:Ñ q)‖^bb (Ñ q)ˣ:=Fy e7 (by norm_num) dB.ne';rw[fM]at this;linarith
lemma ñ{q:ℕ}[Ž q](χ:Ò ℂ q)(x:Ñ q):‖χ x‖≤1:=by
 by_cases hu:kf x;·exact(Ũ χ hu).le
 ·rw[cD _ hu,jA];norm_num
lemma ϑ{q:ℕ}[Ž q](χ:Ò ℂ q){σ T:ℝ}(fj:1<σ):ê (fun n:ℕ=>if n=0 then(0:ℂ)else χ (n:Ñ q)*(n:ℂ)^(-(σ+Â*T))):=by
 refine(a3 (T:=T) fj).norm.of_norm_bounded fun n=>?_;by_cases hn:n=0;·simp[hn]
 ·rw[ø hn,ø hn,ç];exact ļ (ô _) (ñ χ (n:Ñ q))
lemma kn{q r M:ℕ}(hq:1≤q)(k7:1≤r)(BS:r≤q)(hM:1≤M){σ T:ℝ}(fj:1<σ)(rC:σ≤2)(hT:1≤|T|):‖∑' m:ℕ,(((q*(M+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤1/((q:ℝ)*|T|)+2*(2+|T|)/((q:ℝ)*(M:ℝ)):=by
 let s:ℂ:=(σ:ℂ)+Â*(T:ℂ);have Ŗ:(0:ℝ)<(q:ℝ):=by exact_mod_cast(by omega:0<q)
 have jN:(0:ℝ)<(M:ℝ):=by exact_mod_cast(by omega:0<M)
 have x2:0< |T|:=by linarith
 have o_:‖s‖≤2+|T|:=by
  calc‖(σ:ℂ)+Â*(T:ℂ)‖≤‖(σ:ℂ)‖+‖Â*(T:ℂ)‖:=ŷ _ _
  _=|σ|+|T|:=by simp[á]
  _≤2+|T|:=by rw[Į (by linarith)];linarith
 have wo:|T|≤‖s-1‖:=by
  have Mv:(s-1).im=T:=by simp[s]
  calc|T|=|(s-1).im|:=by rw[Mv]
  _≤‖s-1‖:=pV _
 have wn:s-1≠0:=by intro h;rw[h,jA]at wo;linarith
 let x:ℕ→ℝ:=fun m=>(q:ℝ)*((M+m:ℕ):ℝ)+(r:ℝ);have Γ:∀m,0<x m:=fun m=>by dsimp[x];positivity
 have vM:∀m,(q:ℝ)*((M+m:ℕ):ℝ)≤x m:=fun m=>by dsimp[x];linarith[È (α:=ℝ) r]
 have g5:∀m,x (m+1)=x m+(q:ℝ):=fun m=>by dsimp[x];push_cast;ring
 have uP:∀m:ℕ,∫u in(x m)..(x (m+1)),(u:ℂ)^(-s)=((x m:ℂ)^(1-s)-(x (m+1):ℂ)^(1-s))/(s-1):=by
  intro m;have j5:∀u∈å (x m) (x (m+1)),è (fun t:ℝ=>-((t:ℂ)^(1-s))/(s-1)) ((u:ℂ)^(-s)) u:=by
   intro u hu;have g6:0<u:=by rw[Ē (by rw[g5];linarith)]at hu;exact ä (Γ m) hu.1
   have h1:è (fun t:ℝ=>(t:ℂ)^(1-s)) ((1-s)*(u:ℂ)^(1-s-1)) u:=by have pw:=(jU (c:=1-s) (x:=(u:ℂ)) (by left;simp[g6])).hasDerivAt;exact pw.comp_ofReal
   have h2:=(h1.neg).div_const (s-1);have sn:-((1-s)*(u:ℂ)^(1-s-1))/(s-1)=(u:ℂ)^(-s):=by rw[show(1-s-1:ℂ)=-s by ring];field_simp[wn];ring
   exact sn▸h2
  have pl:Ĵ (fun u:ℝ=>(u:ℂ)^(-s)) î (x m) (x (m+1)):=by
   refine ı ?_;intro u hu;have g6:0<u:=by rw[Ē (by rw[g5];linarith)]at hu;exact ä (Γ m) hu.1
   have pw:cp (fun z:ℂ=>z^(-s)) (u:ℂ):=vq (Or.inl (by simp[g6]));exact(pw.comp Ģ.continuousAt).continuousWithinAt
  rw[Ď j5 pl];ring
 have uS:∀m:ℕ,‖(x m:ℂ)^(-s)-(1/(q:ℂ))*∫u in(x m)..(x (m+1)),(u:ℂ)^(-s)‖≤‖s‖*(q:ℝ)*(x m)^(-σ-1):=by
  intro m;have su:(x m:ℂ)^(-s)=(1/(q:ℂ))*∫_u in(x m)..(x (m+1)),(x m:ℂ)^(-s):=by
   rw[Ņ,g5];simp only[Ū,be,ĕ];have r0:(q:ℂ)≠0:=by exact_mod_cast Ŗ.ne'
   field_simp[r0]
  have H7:Ĵ (fun _u:ℝ=>(x m:ℂ)^(-s)) î (x m) (x (m+1)):=ţ;have H6:Ĵ (fun u:ℝ=>(u:ℂ)^(-s)) î (x m) (x (m+1)):=by
   refine ı ?_;intro u hu;have g6:0<u:=by rw[Ē (by rw[g5];linarith)]at hu;exact ä (Γ m) hu.1
   have pw:cp (fun z:ℂ=>z^(-s)) (u:ℂ):=vq (Or.inl (by simp[g6]));exact(pw.comp Ģ.continuousAt).continuousWithinAt
  rw[su,←RI,←i2 H7 H6,ç,Ť,eU,Η];have th:∀u∈ò (x m) (x (m+1)),‖(x m:ℂ)^(-s)-(u:ℂ)^(-s)‖≤‖s‖*(q:ℝ)*(x m)^(-σ-1):=by
   intro u hu;have nn:∀t∈ò (x m) u,è (fun y:ℝ=>(y:ℂ)^(-s)) ((-s)*(t:ℂ)^(-s-1)) t:=by intro t ht;have rO:0<t:=ä (Γ m) ht.1;have pw:=(jU (c:=-s) (x:=(t:ℂ)) (by left;simp[rO])).hasDerivAt;exact pw.comp_ofReal
   have mf:∀t∈ò (x m) u,‖(-s)*(t:ℂ)^(-s-1)‖≤‖s‖*(x m)^(-σ-1):=by
    intro t ht;have rO:0<t:=ä (Γ m) ht.1;rw[ç,og,Ŏ rO];have kz:(-s-1).re=-σ-1:=by simp[s]
    rw[kz];exact Ç (ÿ (Γ m) ht.1 (by linarith)) (ô _)
   have DP:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun y:ℝ=>(y:ℂ)^(-s)) (f':=fun t:ℝ=>(-s)*(t:ℂ)^(-s-1)) (s:=ò (x m) u) (fun t ht=>(nn t ht).hasDerivWithinAt) (fun t ht=>mf t ht) (convex_Icc _ _) ⟨ň,hu.1⟩ ⟨hu.1,ň⟩;rw[yt]at DP;have CY:u-x m≤(q:ℝ):=by linarith[hu.2,g5 m]
   calc‖(x m:ℂ)^(-s)-(u:ℂ)^(-s)‖≤‖s‖*(x m)^(-σ-1)*‖u-x m‖:=DP
   _=‖s‖*(x m)^(-σ-1)*(u-x m):=by rw[ã (bl.mpr hu.1)]
   _≤‖s‖*(x m)^(-σ-1)*(q:ℝ):=Ç CY (by positivity)
   _=‖s‖*(q:ℝ)*(x m)^(-σ-1):=by ring
  have ty:=aj (a:=x m) (b:=x (m+1)) (f:=fun u:ℝ=>(x m:ℂ)^(-s)-(u:ℂ)^(-s)) (C:=‖s‖*(q:ℝ)*(x m)^(-σ-1)) (fun u hu=>th u (by rw[bL (by rw[g5];linarith)]at hu;exact⟨hu.1.le,hu.2⟩));have ph:|x (m+1)-x m|=(q:ℝ):=by rw[g5,Ū,Į Ŗ]
  rw[ph]at ty;calc(q:ℝ)⁻¹*‖∫u in(x m)..(x (m+1)),((x m:ℂ)^(-s)-(u:ℂ)^(-s))‖≤(q:ℝ)⁻¹*(‖s‖*(q:ℝ)*(x m)^(-σ-1)*(q:ℝ)):=Ç ty (by positivity)
  _=‖s‖*(q:ℝ)*(x m)^(-σ-1):=by field_simp[Ŗ.ne']
 have e6:∀L:ℕ,‖∑m∈É L,(((q*(M+m)+r:ℕ):ℂ)^(-s))‖≤1/((q:ℝ)*|T|)+‖(x L:ℂ)^(1-s)‖/((q:ℝ)*|T|)+2*(2+|T|)/((q:ℝ)*(M:ℝ)):=by
  intro L;have ug:∑m∈É L,((1/(q:ℂ))*∫u in(x m)..(x (m+1)),(u:ℂ)^(-s))=((x 0:ℂ)^(1-s)-(x L:ℂ)^(1-s))/((q:ℂ)*(s-1)):=by
   induction L with
   |zero=>simp
   |succ L ih=>
    rw[aY,ih,uP L];have r0:(q:ℂ)≠0:=by exact_mod_cast Ŗ.ne'
    field_simp[r0,wn];ring
  have kN:∑m∈É L,(((q*(M+m)+r:ℕ):ℂ)^(-s))=((x 0:ℂ)^(1-s)-(x L:ℂ)^(1-s))/((q:ℂ)*(s-1))+∑m∈É L,((x m:ℂ)^(-s)-(1/(q:ℂ))*∫u in(x m)..(x (m+1)),(u:ℂ)^(-s)):=by
   rw[←ug,←ā];refine Å rfl fun m _=>?_;have CQ:((q*(M+m)+r:ℕ):ℂ)=(x m:ℂ):=by dsimp[x];push_cast;ring
   rw[CQ];ring
  rw[kN];have B4:‖((x 0:ℂ)^(1-s)-(x L:ℂ)^(1-s))/((q:ℂ)*(s-1))‖≤1/((q:ℝ)*|T|)+‖(x L:ℂ)^(1-s)‖/((q:ℝ)*|T|):=by
   rw[norm_div,ç,Η];have zg:1≤x 0:=by
    have:(1:ℝ)≤(q:ℝ)*((M+0:ℕ):ℝ):=by have:1≤q*M:=bY (by omega) (by omega);exact_mod_cast this
    linarith[vM 0]
   have Gw:‖(x 0:ℂ)^(1-s)‖≤1:=by
    rw[Ŏ (Γ 0)];have kz:(1-s).re=1-σ:=by simp[s]
    rw[kz];exact ki zg (by linarith)
   have AF:(q:ℝ)*|T|≤(q:ℝ)*‖s-1‖:=Ç wo Ŗ.le;calc‖(x 0:ℂ)^(1-s)-(x L:ℂ)^(1-s)‖/((q:ℝ)*‖s-1‖)≤(‖(x 0:ℂ)^(1-s)‖+‖(x L:ℂ)^(1-s)‖)/((q:ℝ)*‖s-1‖):=ý (bA _ _) (by positivity)
   _≤(1+‖(x L:ℂ)^(1-s)‖)/((q:ℝ)*|T|):=by
    calc(‖(x 0:ℂ)^(1-s)‖+‖(x L:ℂ)^(1-s)‖)/((q:ℝ)*‖s-1‖)≤(1+‖(x L:ℂ)^(1-s)‖)/((q:ℝ)*‖s-1‖):=by gcongr
    _≤(1+‖(x L:ℂ)^(1-s)‖)/((q:ℝ)*|T|):=ď (by positivity) (by positivity) AF
   _=1/((q:ℝ)*|T|)+‖(x L:ℂ)^(1-s)‖/((q:ℝ)*|T|):=RP _ _ _
  have Iv:∑m∈É L,‖s‖*(q:ℝ)*(x m)^(-σ-1)≤2*(2+|T|)/((q:ℝ)*(M:ℝ)):=by
   have a':∀m,(x m)^(-σ-1)≤1/((q:ℝ)^2*((M+m:ℕ):ℝ)^2):=by
    intro m;have td:(0:ℝ)<(q:ℝ)*((M+m:ℕ):ℝ):=by have:0<q*(M+m):=bY (by omega) (by omega);exact_mod_cast this
    have zD:(1:ℝ)≤(q:ℝ)*((M+m:ℕ):ℝ):=by have:1≤q*(M+m):=bY (by omega) (by omega);exact_mod_cast this
    calc(x m)^(-σ-1)≤((q:ℝ)*((M+m:ℕ):ℝ))^(-σ-1):=ÿ td (vM m) (by linarith)
    _≤((q:ℝ)*((M+m:ℕ):ℝ))^(-2:ℝ):=Ø zD (by linarith)
    _=1/((q:ℝ)^2*((M+m:ℕ):ℝ)^2):=by rw[ü td.le,show(2:ℝ)=((2:ℕ):ℝ)by norm_num,Đ,eV,Ť]
   have Aj:∑m∈É L,(1:ℝ)/((M+m:ℕ):ℝ)^2≤2/(M:ℝ):=by
    cases L with
    |zero=>simp;positivity
    |succ L=>
     rw[dN];have Op:∑k∈É L,(1:ℝ)/((M+(k+1):ℕ):ℝ)^2≤1/(M:ℝ):=by
      have HV:∀k∈É L,(1:ℝ)/((M+(k+1):ℕ):ℝ)^2≤1/((M+k:ℕ):ℝ)-1/((M+k+1:ℕ):ℝ):=by
       intro k _;have h1:(0:ℝ)<((M+k:ℕ):ℝ):=by exact_mod_cast(by omega:0<M+k)
       have h2:(0:ℝ)<((M+k+1:ℕ):ℝ):=by exact_mod_cast(by omega:0<M+k+1)
       have dh:((M+(k+1):ℕ):ℝ)=((M+k+1:ℕ):ℝ):=by push_cast;ring
       rw[dh];have dg:1/((M+k:ℕ):ℝ)-1/((M+k+1:ℕ):ℝ)=1/(((M+k:ℕ):ℝ)*((M+k+1:ℕ):ℝ)):=by
        have ņ:((M+k+1:ℕ):ℝ)-((M+k:ℕ):ℝ)=1:=by push_cast;ring
        field_simp[h1.ne',h2.ne'];linarith
       rw[dg];exact ï (by positivity) (by nlinarith[show((M+k:ℕ):ℝ)≤((M+k+1:ℕ):ℝ)by push_cast;linarith])
      have jH:∀n:ℕ,∑k∈É n,(1/((M+k:ℕ):ℝ)-1/((M+k+1:ℕ):ℝ))=1/(M:ℝ)-1/((M+n:ℕ):ℝ):=by
       intro n;induction n with
       |zero=>simp
       |succ n ih=>
        rw[aY,ih];have hc:((M+(n+1):ℕ):ℝ)=((M+n+1:ℕ):ℝ):=by push_cast;ring
        rw[hc];ring
      calc∑k∈É L,(1:ℝ)/((M+(k+1):ℕ):ℝ)^2≤∑k∈É L,(1/((M+k:ℕ):ℝ)-1/((M+k+1:ℕ):ℝ)):=Í HV
      _=1/(M:ℝ)-1/((M+L:ℕ):ℝ):=jH L
      _≤1/(M:ℝ):=by
       have:0≤1/((M+L:ℕ):ℝ):=by positivity
       linarith
     have h0:(1:ℝ)/((M+0:ℕ):ℝ)^2≤1/(M:ℝ):=by
      simp only[ϓ];have Sc:(1:ℝ)≤(M:ℝ):=by exact_mod_cast hM
      exact ï jN (by nlinarith)
     have Sl:1/(M:ℝ)+1/(M:ℝ)=2/(M:ℝ):=by ring
     linarith
   calc∑m∈É L,‖s‖*(q:ℝ)*(x m)^(-σ-1)≤∑m∈É L,‖s‖*(q:ℝ)*(1/((q:ℝ)^2*((M+m:ℕ):ℝ)^2)):=Í fun m _=>Ç (a' m) (by positivity)
   _=(‖s‖/(q:ℝ))*∑m∈É L,(1:ℝ)/((M+m:ℕ):ℝ)^2:=by rw[Ü];refine Å rfl fun m _=>?_;field_simp[Ŗ.ne']
   _≤((2+|T|)/(q:ℝ))*(2/(M:ℝ)):=Ź (ý o_ Ŗ.le) Aj (ą fun _ _=>by positivity) (by positivity)
   _=2*(2+|T|)/((q:ℝ)*(M:ℝ)):=by ring
  calc‖((x 0:ℂ)^(1-s)-(x L:ℂ)^(1-s))/((q:ℂ)*(s-1))+∑m∈É L,((x m:ℂ)^(-s)-(1/(q:ℂ))*∫u in(x m)..(x (m+1)),(u:ℂ)^(-s))‖≤‖((x 0:ℂ)^(1-s)-(x L:ℂ)^(1-s))/((q:ℂ)*(s-1))‖+‖∑m∈É L,((x m:ℂ)^(-s)-(1/(q:ℂ))*∫u in(x m)..(x (m+1)),(u:ℂ)^(-s))‖:=ŷ _ _
  _≤(1/((q:ℝ)*|T|)+‖(x L:ℂ)^(1-s)‖/((q:ℝ)*|T|))+∑m∈É L,‖s‖*(q:ℝ)*(x m)^(-σ-1):=by gcongr;exact(Ħ _ _).trans (Í fun m _=>uS m)
  _≤1/((q:ℝ)*|T|)+‖(x L:ℂ)^(1-s)‖/((q:ℝ)*|T|)+2*(2+|T|)/((q:ℝ)*(M:ℝ)):=by linarith
 have C7:ê (fun m:ℕ=>(((q*(M+m)+r:ℕ):ℂ)^(-s))):=by
  have gn:ru (fun m:ℕ=>q*(M+m)+r):=by intro m1 m2 h;have h1:q*(M+m1)=q*(M+m2):=vf h;have h2:M+m1=M+m2:=ρ (by omega:0<q) h1;omega
  have xN:=(a3 (T:=T) fj).comp_injective gn;refine xN.congr fun m=>?_;simp only[aq];rw[ø (by omega:q*(M+m)+r≠0)]
 have ue:ab (fun L:ℕ=>‖∑m∈É L,(((q*(M+m)+r:ℕ):ℂ)^(-s))‖) ϙ (𝓝 ‖∑' m:ℕ,(((q*(M+m)+r:ℕ):ℂ)^(-s))‖):=C7.hasSum.tendsto_sum_nat.norm;have v4:ab (fun L:ℕ=>‖(x L:ℂ)^(1-s)‖) ϙ (𝓝 0):=by
  have m6:(fun L:ℕ=>‖(x L:ℂ)^(1-s)‖)=fun L:ℕ=>(x L)^(1-σ):=by ext L;rw[Ŏ (Γ L)];congr 1;simp[s]
  rw[m6];have CR:ab x ϙ ϙ:=by refine FL (fun L=>vM L) ?_;have h1:ab (fun L:ℕ=>(M:ℝ)+(L:ℝ)) ϙ ϙ:=tendsto_atTop_add_const_left ϙ (M:ℝ) cF;have h2:=h1.const_mul_atTop Ŗ;refine h2.congr fun L=>?_;push_cast;ring
  exact(j' (by linarith:0<σ-1)).comp CR|>.congr fun L=>by simp[show-(σ-1)=1-σ by ring]
 have uf:ab (fun L:ℕ=>1/((q:ℝ)*|T|)+‖(x L:ℂ)^(1-s)‖/((q:ℝ)*|T|)+2*(2+|T|)/((q:ℝ)*(M:ℝ))) ϙ (𝓝 (1/((q:ℝ)*|T|)+2*(2+|T|)/((q:ℝ)*(M:ℝ)))):=by
  have h0:ab (fun L:ℕ=>‖(x L:ℂ)^(1-s)‖/((q:ℝ)*|T|)) ϙ (𝓝 0):=by simpa using v4.div_const ((q:ℝ)*|T|)
  have h1:=((an (x:=1/((q:ℝ)*|T|))).add h0).add (an (x:=2*(2+|T|)/((q:ℝ)*(M:ℝ))));simpa using h1
 exact aw ue uf (Ú e6)
lemma Ϩ(N:ℕ):∑n∈À 1 N,(1:ℝ)/(n:ℝ)≤Real.log (max 1 (N:ℝ))+1:=by
 induction N with
 |zero=>simp
 |succ N ih=>
  cases N with
  |zero=>simp
  |succ M=>
   have cv:À 1 (M+2)=insert (M+2) (À 1 (M+1)):=by ext k;simp only[Ã,Ć];omega
   rw[cv,û (by simp)];have h1:max (1:ℝ) ((M+1:ℕ):ℝ)=((M+1:ℕ):ℝ):=kd (by exact_mod_cast(by omega:1≤M+1));have h2:max (1:ℝ) ((M+2:ℕ):ℝ)=((M+2:ℕ):ℝ):=kd (by exact_mod_cast(by omega:1≤M+2));rw[h1]at ih;rw[h2];have FV:(1:ℝ)/((M+2:ℕ):ℝ)≤Real.log ((M+2:ℕ):ℝ)-Real.log ((M+1:ℕ):ℝ):=by
    have BX:(0:ℝ)<((M+1:ℕ):ℝ):=by positivity
    have oD:(0:ℝ)<((M+2:ℕ):ℝ):=by positivity
    rw[←cI oD.ne' BX.ne'];have eu:((M+1:ℕ):ℝ)/((M+2:ℕ):ℝ)=1-1/((M+2:ℕ):ℝ):=by
     have hc:((M+2:ℕ):ℝ)=((M+1:ℕ):ℝ)+1:=by push_cast;ring
     field_simp[oD.ne'];linarith
    have eg:=Ń (RO BX oD);have iV:Real.log (((M+2:ℕ):ℝ)/((M+1:ℕ):ℝ))=-Real.log (((M+1:ℕ):ℝ)/((M+2:ℕ):ℝ)):=by rw[←Gf,inv_div]
    rw[iV];linarith[eu,eg]
   linarith
lemma eP{k:ℕ}(hk:2≤k):∃C:ℝ,1≤C∧∀{q r A:ℕ},1≤q→1≤r→ r≤q→q≤A→∀{σ T:ℝ},1<σ→1≤|T|→((k-1).factorial:ℝ)*|T|/((A:ℝ)^k)≤2*Ï→‖∑m∈À 1 A,(((q*(A+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤C*((((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^ú k+(A:ℝ)^(-à k)*(((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^(-Ö k)):=by
 obtain⟨C,KO,g_⟩:=i1 hk;refine⟨C,KO,?_⟩;intro q r A hq k7 BS FS σ T fj rj f9;have KQ:1≤A:=by omega
 have Ŗ:(0:ℝ)<(q:ℝ):=by exact_mod_cast(by omega:0<q)
 have gb:(0:ℝ)<(A:ℝ):=by exact_mod_cast(by omega:0<A)
 have qD:((k-1).factorial:ℝ)*|T| *(q:ℝ)^k/(2*Ï*((q:ℝ)*(A:ℝ))^k)≤1:=by
  have r0:(q:ℝ)^k≠0:=by positivity
  have f8:((k-1).factorial:ℝ)*|T| *(q:ℝ)^k/(2*Ï*((q:ℝ)*(A:ℝ))^k)=(((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))/(2*Ï):=by rw[eV];field_simp[r0]
  rw[f8,ό (by positivity)];exact f9
 let c:ℕ→ℂ:=fun m=>(((q*(A+m)+r:ℕ):ℂ)^(-(Â*(T:ℂ))));let w:ℕ→ℝ:=fun m=>((q*(A+m)+r:ℕ):ℝ)^(-σ);have m6:∑m∈À 1 A,(((q*(A+m)+r:ℕ):ℂ)^(-(σ+Â*T)))=∑m∈À 1 A,c m*(w m:ℂ):=by
  refine Å rfl fun m _=>?_;have dB:(0:ℝ)<((q*(A+m)+r:ℕ):ℝ):=by exact_mod_cast(by omega:0<q*(A+m)+r)
  dsimp[c,w];rw[←ĕ,Complex.ofReal_cpow dB.le,←vl _ _ (by exact_mod_cast dB.ne')];congr 1;push_cast;ring
 rw[m6];let B:ℝ:=C*(A:ℝ)*((((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^ú k+(A:ℝ)^(-à k)*(((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^(-Ö k));have hB:0≤B:=by
  have:0≤((k-1).factorial:ℝ)*|T|/((A:ℝ)^k):=by positivity
  have:0≤(((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^ú k:=Ó this _;have:0≤(A:ℝ)^(-à k):=Ó gb.le _;have:0≤(((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^(-Ö k):=Ó (by positivity) _;positivity
 have kR:=bu KQ hB (c:=c) (w:=w) (fun m _ _=>Ó (È _) _) (fun m _ _=>by
  dsimp[w];have dB:(0:ℝ)<((q*(A+m)+r:ℕ):ℝ):=by exact_mod_cast(by omega:0<q*(A+m)+r)
  have al:((q*(A+m)+r:ℕ):ℝ)≤((q*(A+(m+1))+r:ℕ):ℝ):=by exact_mod_cast(by nlinarith:q*(A+m)+r≤q*(A+(m+1))+r)
  exact ÿ dB al (by linarith)) (fun m et Qg=>g_ hq k7 BS et FS Qg rj qD);have Km:w 1≤1/(A:ℝ):=by
  dsimp[w];have MA:(A:ℝ)≤((q*(A+1)+r:ℕ):ℝ):=by
   have:A≤q*(A+1)+r:=by nlinarith
   exact_mod_cast this
  have n7:(1:ℝ)≤(A:ℝ):=by exact_mod_cast KQ
  calc((q*(A+1)+r:ℕ):ℝ)^(-σ)≤(A:ℝ)^(-σ):=ÿ gb MA (by linarith)
  _≤(A:ℝ)^(-1:ℝ):=Ø n7 (by linarith)
  _=1/(A:ℝ):=by rw[Ļ,Ť]
 calc‖∑m∈À 1 A,c m*(w m:ℂ)‖≤w 1*B:=kR
 _≤(1/(A:ℝ))*B:=Ë Km hB
 _=C*((((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^ú k+(A:ℝ)^(-à k)*(((k-1).factorial:ℝ)*|T|/((A:ℝ)^k))^(-Ö k)):=by dsimp[B];field_simp[gb.ne']
lemma ew{k:ℕ}(hk:2≤k)(q:ℕ)(hq:1≤q):∃(C η hW:ℝ),0<η∧1≤hW∧0≤C∧∀{r A:ℕ},1≤r→ r≤q→∀{σ T:ℝ},1<σ→hW≤|T|→(if k=2 then|T|^(2/3:ℝ)≤(A:ℝ)∧(A:ℝ)≤|T|^(2:ℝ)else|T|^(1/((k:ℝ)-1/2))≤(A:ℝ)∧(A:ℝ)≤|T|^(1/((k:ℝ)-3/2)))→‖∑m∈À 1 A,(((q*(A+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤C*|T|^(-η):=by
 obtain⟨Ck,NC,B'⟩:=eP hk;have kJ:(0:ℝ)<((k-1).factorial:ℝ):=by exact_mod_cast gW (k-1)
 have mF:0<ú k:=g2 hk;have tW:0<Ö k:=by unfold Ö;positivity
 by_cases vo:k=2
 ·subst vo;let η:ℝ:=1/6;let hW:ℝ:=max (max ((q:ℝ)^2+10) 100) 100;refine⟨Ck*2,η,hW,by positivity,by dsimp[hW];exact Ĉ (by norm_num) (ę _ _),by positivity,?_⟩;intro r A k7 BS σ T fj hT gq;simp only[↓ĵ]at gq;have qZ:100≤|T|:=Ĉ (by dsimp[hW];exact ę _ _) hT;have ϋ:0< |T|:=by linarith
  have bH:1≤|T|:=by linarith
  have FS:q≤A:=by
   have LQ:(q:ℝ)≤|T|^(2/3:ℝ):=by
    have zI:(q:ℝ)^2≤|T|:=by have:(q:ℝ)^2+10≤|T|:=Ĉ (Ĉ (Ě _ _) (Ě _ _)) hT;linarith
    calc(q:ℝ)=((q:ℝ)^2)^(1/2:ℝ):=by rw[←Đ,←ė (È q)];norm_num
    _≤|T|^(1/2:ℝ):=Ğ (by positivity) zI (by norm_num)
    _≤|T|^(2/3:ℝ):=Ø bH (by norm_num)
   exact_mod_cast LQ.trans gq.1
  have gb:(0:ℝ)<(A:ℝ):=ä (ł ϋ _) gq.1;have Jp:((2-1).factorial:ℝ)*|T|/(A:ℝ)^2≤|T|^(-(1/3:ℝ)):=by
   have qP:((2-1).factorial:ℝ)=1:=by norm_num
   rw[qP,Ċ];have NG:|T|^(4/3:ℝ)≤(A:ℝ)^2:=by
    calc|T|^(4/3:ℝ)=(|T|^(2/3:ℝ))^(2:ℕ):=by rw[←Đ,←ė ϋ.le];congr 1;norm_num
    _≤(A:ℝ)^2:=Þ (by positivity) gq.1 2
   calc|T|/(A:ℝ)^2≤|T|/|T|^(4/3:ℝ):=ď ϋ.le (by positivity) NG
   _=|T|^(1-4/3:ℝ):=by rw[p7 ϋ,Ξ]
   _=|T|^(-(1/3:ℝ)):=by congr 1;norm_num
  have f9:((2-1).factorial:ℝ)*|T|/(A:ℝ)^2≤2*Ï:=by have h1:|T|^(-(1/3:ℝ))≤1:=ki bH (by norm_num);linarith[cH]
  have n3:=B' hq k7 BS FS fj bH f9;have NG:ú 2=1/2:=by unfold ú;norm_num
  have Rn:à 2=1:=by unfold à;norm_num
  have Rm:Ö 2=1/2:=by unfold Ö;norm_num
  rw[NG,Rn,Rm]at n3;have rf:(((2-1).factorial:ℝ)*|T|/(A:ℝ)^2)^(1/2:ℝ)≤|T|^(-η):=by
   calc(((2-1).factorial:ℝ)*|T|/(A:ℝ)^2)^(1/2:ℝ)≤(|T|^(-(1/3:ℝ)))^(1/2:ℝ):=Ğ (by positivity) Jp (by norm_num)
   _=|T|^(-η):=by rw[←ė ϋ.le];congr 1;dsimp[η];norm_num
  have qk:(A:ℝ)^(-1:ℝ)*(((2-1).factorial:ℝ)*|T|/(A:ℝ)^2)^(-(1/2:ℝ))≤|T|^(-η):=by
   have qP:((2-1).factorial:ℝ)=1:=by norm_num
   rw[qP,Ċ];have f8:(A:ℝ)^(-1:ℝ)*(|T|/(A:ℝ)^2)^(-(1/2:ℝ))=|T|^(-(1/2:ℝ)):=by
    rw[kX ϋ.le (by positivity),←Đ (A:ℝ) 2,←ė gb.le];have ϭ:((2:ℕ):ℝ)*-(1/2:ℝ)=-1:=by norm_num
    rw[ϭ,ϒ,Ļ,yu];field_simp[gb.ne']
   rw[f8];exact Ø bH (by dsimp[η];norm_num)
  calc‖∑m∈À 1 A,(((q*(A+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤Ck*((((2-1).factorial:ℝ)*|T|/(A:ℝ)^2)^(1/2:ℝ)+(A:ℝ)^(-1:ℝ)*(((2-1).factorial:ℝ)*|T|/(A:ℝ)^2)^(-(1/2:ℝ))):=n3
  _≤Ck*(|T|^(-η)+|T|^(-η)):=Ç (bK rf qk) (by positivity)
  _=Ck*2*|T|^(-η):=by ring
 ·have Mt:3≤k:=by omega
  have R4:(3:ℝ)≤(k:ℝ):=by exact_mod_cast Mt
  let e1:ℝ:=1/(2*(k:ℝ)-1);let e2:ℝ:=1/(2*(k:ℝ)-3);have Ay:0<e1:=by
   dsimp[e1];have:0<2*(k:ℝ)-1:=by linarith
   positivity
  have Ax:0<e2:=by
   dsimp[e2];have:0<2*(k:ℝ)-3:=by linarith
   positivity
  let η:ℝ:=min (e1*ú k) (e2*Ö k);have zc:0<η:=lt_min (rl Ay mF) (rl Ax tW);let hW:ℝ:=max (max ((q:ℝ)^k+10) (((k-1).factorial:ℝ)^(2*k)+10)) 100;refine⟨Ck*(((k-1).factorial:ℝ)^ú k+((k-1).factorial:ℝ)^(-Ö k)),η,hW,zc,by dsimp[hW];exact Ĉ (by norm_num) (ę _ _),by positivity,?_⟩;intro r A k7 BS σ T fj hT gq;rw[ø vo]at gq;have qZ:100≤|T|:=Ĉ (ę _ _) hT;have ϋ:0< |T|:=by linarith
  have bH:1≤|T|:=by linarith
  have FS:q≤A:=by
   have P2:(q:ℝ)^k≤|T|:=by have:(q:ℝ)^k+10≤|T|:=Ĉ (Ĉ (Ě _ _) (Ě _ _)) hT;linarith
   have LQ:(q:ℝ)≤|T|^(1/((k:ℝ)-1/2)):=by
    calc
    (q:ℝ)=((q:ℝ)^k)^(1/(k:ℝ)):=by
     rw[←Đ,←ė (È q)];have Ae:(k:ℝ)≠0:=by linarith
     rw[FB Ae,Ξ]
    _≤|T|^(1/(k:ℝ)):=Ğ (by positivity) P2 (by positivity)
    _≤|T|^(1/((k:ℝ)-1/2)):=Ø bH (ï (by linarith) (by linarith))
   exact_mod_cast LQ.trans gq.1
  have gb:(0:ℝ)<(A:ℝ):=ä (ł ϋ _) gq.1;have oQ:|T|/(A:ℝ)^k≤|T|^(-e1):=by
   have Rq:|T|^((k:ℝ)/((k:ℝ)-1/2))≤(A:ℝ)^k:=by
    calc|T|^((k:ℝ)/((k:ℝ)-1/2))=(|T|^(1/((k:ℝ)-1/2)))^(k:ℕ):=by rw[←Đ,←ė ϋ.le];congr 1;ring
    _≤(A:ℝ)^k:=Þ (by positivity) gq.1 k
   have e8:1-(k:ℝ)/((k:ℝ)-1/2)=-e1:=by
    dsimp[e1];have h1:(k:ℝ)-1/2≠0:=by linarith
    have h2:2*(k:ℝ)-1≠0:=by linarith
    have md:1-(k:ℝ)/((k:ℝ)-1/2)=(-1/2)/((k:ℝ)-1/2):=by rw[nI h1,RF,Ċ,ol _ h1];ring
    rw[md,←RH,sN h1 h2];ring
   calc|T|/(A:ℝ)^k≤|T|/|T|^((k:ℝ)/((k:ℝ)-1/2)):=ď ϋ.le (by positivity) Rq
   _=|T|^(1-(k:ℝ)/((k:ℝ)-1/2)):=by rw[p7 ϋ,Ξ]
   _=|T|^(-e1):=by rw[e8]
  have f9:((k-1).factorial:ℝ)*|T|/(A:ℝ)^k≤2*Ï:=by
   have At:((k-1).factorial:ℝ)≤|T|^e1:=by
    have KC:((k-1).factorial:ℝ)^(2*k)≤|T|:=by have:((k-1).factorial:ℝ)^(2*k)+10≤|T|:=Ĉ (Ĉ (ę _ _) (Ě _ _)) hT;linarith
    calc
    ((k-1).factorial:ℝ)=(((k-1).factorial:ℝ)^(2*k))^(1/(2*(k:ℝ))):=by
     rw[←Đ,←ė kJ.le];have bQ:2*(k:ℝ)≠0:=by linarith
     have hc:((2*k:ℕ):ℝ)=2*(k:ℝ):=by push_cast;ring
     rw[hc,FB bQ,Ξ]
    _≤|T|^(1/(2*(k:ℝ))):=Ğ (by positivity) KC (by positivity)
    _≤|T|^e1:=Ø bH (by dsimp[e1];exact ï (by linarith) (by linarith))
   calc((k-1).factorial:ℝ)*|T|/(A:ℝ)^k=((k-1).factorial:ℝ)*(|T|/(A:ℝ)^k):=by ring
   _≤|T|^e1*|T|^(-e1):=Ź At oQ (by positivity) (by positivity)
   _=1:=by rw[←Ŋ ϋ,N0,jQ]
   _≤2*Ï:=by linarith[cH]
  have n3:=B' hq k7 BS FS fj bH f9;have rf:(((k-1).factorial:ℝ)*|T|/(A:ℝ)^k)^ú k≤((k-1).factorial:ℝ)^ú k*|T|^(-η):=by
   have m6:((k-1).factorial:ℝ)*|T|/(A:ℝ)^k=((k-1).factorial:ℝ)*(|T|/(A:ℝ)^k):=by ring
   rw[m6,ϡ kJ.le (by positivity)];refine Ç ?_ (Ó kJ.le _);calc(|T|/(A:ℝ)^k)^ú k≤(|T|^(-e1))^ú k:=Ğ (by positivity) oQ mF.le
   _=|T|^(-(e1*ú k)):=by rw[←ė ϋ.le];congr 1;ring
   _≤|T|^(-η):=Ø bH (by have:η≤e1*ú k:=p0 _ _;linarith)
  have qk:(A:ℝ)^(-à k)*(((k-1).factorial:ℝ)*|T|/(A:ℝ)^k)^(-Ö k)≤((k-1).factorial:ℝ)^(-Ö k)*|T|^(-η):=by
   have m6:((k-1).factorial:ℝ)*|T|/(A:ℝ)^k=((k-1).factorial:ℝ)*(|T|/(A:ℝ)^k):=by ring
   rw[m6,ϡ kJ.le (by positivity)];have yj:à k=2*Ö k:=by
    unfold à Ö;have ņ:k-1=(k-2)+1:=by omega
    rw[ņ,ag];field_simp
   have f8:(A:ℝ)^(-à k)*(|T|/(A:ℝ)^k)^(-Ö k)=((A:ℝ)^(k-2)/|T|)^Ö k:=by
    rw[yj,kX ϋ.le (by positivity),kX (by positivity) ϋ.le,←Đ (A:ℝ) k,←Đ (A:ℝ) (k-2),←ė gb.le,←ė gb.le];have D5:((k-2:ℕ):ℝ)=(k:ℝ)-2:=by rw[ſ (by omega:2≤k)];norm_num
    rw[D5,ϒ,ϒ,ü ϋ.le];have Fl:((A:ℝ)^((k:ℝ)*-Ö k))⁻¹=(A:ℝ)^((k:ℝ)*Ö k):=by rw[RJ,ü gb.le,yu]
    rw[Fl];have g_:(A:ℝ)^(-(2*Ö k))*(A:ℝ)^((k:ℝ)*Ö k)=(A:ℝ)^(((k:ℝ)-2)*Ö k):=by rw[←Ŋ gb];congr 1;ring
    calc(A:ℝ)^(-(2*Ö k))*((|T|^Ö k)⁻¹*(A:ℝ)^((k:ℝ)*Ö k))=((A:ℝ)^(-(2*Ö k))*(A:ℝ)^((k:ℝ)*Ö k))*(|T|^Ö k)⁻¹:=by ring
    _=(A:ℝ)^(((k:ℝ)-2)*Ö k)*(|T|^Ö k)⁻¹:=by rw[g_]
   have rX:(A:ℝ)^(k-2)/|T|≤|T|^(-e2):=by
    have JN:(A:ℝ)^(k-2)≤|T|^(((k:ℝ)-2)/((k:ℝ)-3/2)):=by
     have D5:((k-2:ℕ):ℝ)=(k:ℝ)-2:=by rw[ſ (by omega:2≤k)];norm_num
     calc(A:ℝ)^(k-2)≤(|T|^(1/((k:ℝ)-3/2)))^(k-2):=Þ gb.le gq.2 (k-2)
     _=|T|^(((k:ℝ)-2)/((k:ℝ)-3/2)):=by rw[←Đ,←ė ϋ.le,D5];congr 1;ring
    have B9:((k:ℝ)-2)/((k:ℝ)-3/2)-1=-e2:=by
     dsimp[e2];have h1:(k:ℝ)-3/2≠0:=by linarith
     have h2:2*(k:ℝ)-3≠0:=by linarith
     have md:((k:ℝ)-2)/((k:ℝ)-3/2)-1=(-1/2)/((k:ℝ)-3/2):=by rw[nI h1,RF,Ċ,ol _ h1];ring
     rw[md,←RH,sN h1 h2];ring
    calc(A:ℝ)^(k-2)/|T|≤|T|^(((k:ℝ)-2)/((k:ℝ)-3/2))/|T|:=ý JN ϋ.le
    _=|T|^(((k:ℝ)-2)/((k:ℝ)-3/2)-1):=by rw[p7 ϋ,Ξ]
    _=|T|^(-e2):=by rw[B9]
   calc(A:ℝ)^(-à k)*(((k-1).factorial:ℝ)^(-Ö k)*(|T|/(A:ℝ)^k)^(-Ö k))=((k-1).factorial:ℝ)^(-Ö k)*((A:ℝ)^(-à k)*(|T|/(A:ℝ)^k)^(-Ö k)):=by ring
   _=((k-1).factorial:ℝ)^(-Ö k)*((A:ℝ)^(k-2)/|T|)^Ö k:=by rw[f8]
   _≤((k-1).factorial:ℝ)^(-Ö k)*(|T|^(-e2))^Ö k:=Ç (Ğ (by positivity) rX tW.le) (by positivity)
   _=((k-1).factorial:ℝ)^(-Ö k)*|T|^(-(e2*Ö k)):=by rw[←ė ϋ.le];congr 2;ring
   _≤((k-1).factorial:ℝ)^(-Ö k)*|T|^(-η):=Ç (Ø bH (by have:η≤e2*Ö k:=kc _ _;linarith)) (by positivity)
  calc‖∑m∈À 1 A,(((q*(A+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤Ck*((((k-1).factorial:ℝ)*|T|/(A:ℝ)^k)^ú k+(A:ℝ)^(-à k)*(((k-1).factorial:ℝ)*|T|/(A:ℝ)^k)^(-Ö k)):=n3
  _≤Ck*(((k-1).factorial:ℝ)^ú k*|T|^(-η)+((k-1).factorial:ℝ)^(-Ö k)*|T|^(-η)):=Ç (bK rf qk) (by positivity)
  _=Ck*(((k-1).factorial:ℝ)^ú k+((k-1).factorial:ℝ)^(-Ö k))*|T|^(-η):=by ring
lemma fr(J0 J1:ℕ)(hJ:J0≤J1)(g:ℕ→ℂ):∑u∈À (2^J0+1) (2^J1),g u=∑j∈pT J0 J1,∑m∈À 1 (2^j),g (2^j+m):=by
 induction J1,hJ using Ś with
 |base=>simp
 |succ J hJ ih=>
  have Nu:pT J0 (J+1)=insert J (pT J0 J):=by ext j;simp only[cK,Ć];omega
  rw[Nu,û (by simp)];have cv:À (2^J0+1) (2^(J+1))=À (2^J0+1) (2^J)∪À (2^J+1) (2^(J+1)):=by ext u;simp only[Ã,ŏ];have:2^J0≤2^J:=Ο (by norm_num) hJ;omega
  have cR:eZ (À (2^J0+1) (2^J)) (À (2^J+1) (2^(J+1))):=by rw[Ŭ];intro u h1 h2;simp only[Ã]at h1 h2;omega
  rw[cv,Ŧ cR,ih,sO];congr 1;refine υ (fun u _=>u-2^J) ?_ ?_ ?_ ?_;·intro u hu;rw[Ã]at hu⊢;rw[ag]at hu;omega
  ·intro u1 zj u2 vU ϭ;rw[Ã]at zj vU;omega
  ·intro m hm;rw[Ã]at hm;refine⟨2^J+m,Ã.mpr ⟨by omega,by rw[ag];omega⟩,by omega⟩
  ·intro u hu;rw[Ã]at hu;have:2^J+(u-2^J)=u:=by omega
   rw[this]
lemma iJ{q A0 A1:ℕ}(hq:1≤q)(hA:A0≤A1)(f:ℕ→ℂ):∑n∈À (q*(A0+1)+1) (q*(A1+1)),f n=∑r∈À 1 q,∑u∈À (A0+1) A1,f (q*u+r):=by
 rw[←jS];refine υ (fun n _=>(if n%q=0 then q else n%q,(n-1)/q)) ?_ ?_ ?_ ?_
 ·intro n hn;rw[Ã]at hn;rw[į,Ã,Ã];have Kw:n%q<q:=ϔ n (by omega);have AB:A0+1≤(n-1)/q:=by rw[ō (by omega),Ľ];omega
  have AC:(n-1)/q≤A1:=by
   have:(n-1)/q<A1+1:=by rw[jE (by omega),Ľ];omega
   omega
  refine⟨⟨?_,?_⟩,AB,AC⟩<;>split_ifs<;>omega
 ·intro n1 gm n2 k8 ϭ;rw[Ã]at gm k8;have h1:=ŭ Px ϭ;have h2:=ŭ Pw ϭ;dsimp only at h1 h2;have G5:∀n,1≤n→n=q*((n-1)/q)+(if n%q=0 then q else n%q):=by
   intro n hn;have hd:=ś (n-1) q;have bD:(n-1)%q<q:=ϔ _ (by omega);have qw:n=q*((n-1)/q)+((n-1)%q+1):=by omega
   by_cases hc:(n-1)%q+1=q
   ·have wz:n%q=0:=by
     have:n=q*((n-1)/q+1):=by nlinarith
     rw[this,gV]
    rw[ĉ wz];nlinarith
   ·have ww:n%q=(n-1)%q+1:=by
     conv_lhs=>rw[qw]
     rw[jl,ġ (by omega)]
    rw[ø (by omega),ww];exact qw
  have zW:1≤n1:=by omega
  have zV:1≤n2:=by omega
  rw[G5 n1 zW,G5 n2 zV,h1,h2]
 ·intro p hp;rw[į,Ã,Ã]at hp;refine⟨q*p.2+p.1,Ã.mpr ⟨by nlinarith,by nlinarith⟩,?_⟩;apply Prod.ext
  ·dsimp only;by_cases hc:p.1=q
   ·have hm:(q*p.2+p.1)%q=0:=by rw[hc,show q*p.2+q=q*(p.2+1)by ring,gV]
    rw[ĉ hm,hc]
   ·have hm:(q*p.2+p.1)%q=p.1:=by rw[jl,ġ (by omega)]
    rw[ø (by omega),hm]
  ·dsimp only;have ņ:q*p.2+p.1-1=q*p.2+(p.1-1):=by omega
   rw[ņ,oq (by omega),eX (by omega),ϓ]
 ·intro n hn;rw[Ã]at hn;dsimp only;congr 1;have hd:=ś (n-1) q;have bD:(n-1)%q<q:=ϔ _ (by omega);have qw:n=q*((n-1)/q)+((n-1)%q+1):=by omega
  by_cases hc:(n-1)%q+1=q
  ·have wz:n%q=0:=by
    have:n=q*((n-1)/q+1):=by nlinarith
    rw[this,gV]
   rw[ĉ wz];nlinarith
  ·have ww:n%q=(n-1)%q+1:=by
    conv_lhs=>rw[qw]
    rw[jl,ġ (by omega)]
   rw[ø (by omega),ww];exact qw
lemma dz{q:ℕ}[Ž q](χ:Ò ℂ q){σ T:ℝ}(rC:2<σ):‖∑' n:ℕ,if n=0 then(0:ℂ)else χ (n:Ñ q)*((n:ℂ)^(-(σ+Â*T)))‖≤2:=by
 have fj:1<σ:=by linarith
 have s':ê (fun n:ℕ=>if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ)):=by
  have h1:ê (fun n:ℕ=>(n:ℝ)^(-2:ℝ)):=by simpa[ü (È _)]using(ì.mpr (by norm_num:(1:ℝ)<2))
  refine h1.congr fun n=>?_;by_cases hn:n=0<;>simp[hn]
 have ks:‖∑' n:ℕ,if n=0 then(0:ℂ)else χ (n:Ñ q)*((n:ℂ)^(-(σ+Â*T)))‖≤∑' n:ℕ,if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ):=by
  calc‖∑' n:ℕ,if n=0 then(0:ℂ)else χ (n:Ñ q)*((n:ℂ)^(-(σ+Â*T)))‖≤∑' n:ℕ,‖if n=0 then(0:ℂ)else χ (n:Ñ q)*((n:ℂ)^(-(σ+Â*T)))‖:=a5 (ϑ χ fj).norm
  _≤∑' n:ℕ,if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ):=by
   refine ο (fun n=>?_) (ϑ χ fj).norm s';by_cases hn:n=0;·simp[hn]
   ·rw[ø hn,ø hn,ç,aU (by omega)];have iv:(n:ℝ)^(-σ)≤(n:ℝ)^(-2:ℝ):=Ø (by exact_mod_cast(by omega:1≤n)) (by linarith);exact(ļ (Ó (È _) _) (ñ χ (n:Ñ q))).trans iv
 have JS:∑' n:ℕ,(if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ))≤2:=by
  refine mG s'.hasSum.tendsto_sum_nat (Ú fun L=>?_);cases L with
  |zero=>simp
  |succ L=>
   cases L with
   |zero=>simp
   |succ L=>
    have h1:∑n∈É (L+2),(if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ))=1+∑k∈É L,((k+2:ℕ):ℝ)^(-2:ℝ):=by rw[dN,dN];rw[ĉ rfl,ϓ,ø (by omega),ϐ,FF,sO];congr 1
    rw[h1];have jH:∑k∈É L,((k+2:ℕ):ℝ)^(-2:ℝ)≤1:=by
     have cy:∀k∈É L,((k+2:ℕ):ℝ)^(-2:ℝ)≤1/((k+1:ℕ):ℝ)-1/((k+2:ℕ):ℝ):=by
      intro k _;have sI:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
      have yQ:(0:ℝ)<((k+2:ℕ):ℝ):=by positivity
      have iv:((k+2:ℕ):ℝ)^(-2:ℝ)=1/((k+2:ℕ):ℝ)^2:=by rw[ü yQ.le,show(2:ℝ)=((2:ℕ):ℝ)by norm_num,Đ,Ť]
      rw[iv];have hd:1/((k+1:ℕ):ℝ)-1/((k+2:ℕ):ℝ)=1/(((k+1:ℕ):ℝ)*((k+2:ℕ):ℝ)):=by
       have ņ:((k+2:ℕ):ℝ)-((k+1:ℕ):ℝ)=1:=by push_cast;ring
       field_simp[sI.ne',yQ.ne'];linarith
      rw[hd];exact ï (by positivity) (by nlinarith[show((k+1:ℕ):ℝ)≤((k+2:ℕ):ℝ)by push_cast;linarith])
     have ht:∀n:ℕ,∑k∈É n,(1/((k+1:ℕ):ℝ)-1/((k+2:ℕ):ℝ))=1-1/((n+1:ℕ):ℝ):=by
      intro n;induction n with
      |zero=>simp
      |succ n ih=>
       rw[aY,ih];have hc:((n+1+1:ℕ):ℝ)=((n+2:ℕ):ℝ):=by push_cast;ring
       rw[hc];ring
     calc∑k∈É L,((k+2:ℕ):ℝ)^(-2:ℝ)≤∑k∈É L,(1/((k+1:ℕ):ℝ)-1/((k+2:ℕ):ℝ)):=Í cy
     _=1-1/((L+1:ℕ):ℝ):=ht L
     _≤1:=by linarith[show(0:ℝ)≤1/((L+1:ℕ):ℝ)by positivity]
    linarith
 exact ks.trans JS
lemma gk{q:ℕ}[Ž q](χ:Ò ℂ q){A1:ℕ}{σ T:ℝ}(fj:1<σ)(rC:σ≤2)(bH:1≤|T|)(ly:|T|^(2:ℝ)≤(A1:ℝ)):‖∑' k:ℕ,(if q*(A1+1)+1+k=0 then(0:ℂ)else χ ((q*(A1+1)+1+k:ℕ):Ñ q)*(((q*(A1+1)+1+k:ℕ):ℂ)^(-(σ+Â*T))))‖≤10*(q:ℝ):=by
 have hq:1≤q:=BA;have Ŗ:(0:ℝ)<(q:ℝ):=by exact_mod_cast(by omega:0<q)
 let f:ℕ→ℂ:=fun n=>if n=0 then(0:ℂ)else χ (n:Ñ q)*((n:ℂ)^(-(σ+Â*T)));have si:ê f:=ϑ χ fj;have C8:ê (fun k:ℕ=>f (q*(A1+1)+1+k)):=si.comp_injective (fun k1 k2 h=>by omega);have C6:∀r∈À 1 q,ê (fun m:ℕ=>(((q*(A1+1+m)+r:ℕ):ℂ)^(-(σ+Â*T)))):=by
  intro r hr;rw[Ã]at hr;have gn:ru (fun m:ℕ=>q*(A1+1+m)+r):=by intro m1 m2 h;have h1:q*(A1+1+m1)=q*(A1+1+m2):=vf h;have h2:=ρ (by omega:0<q) h1;omega
  refine(a3 (T:=T) fj).comp_injective gn|>.congr fun m=>?_;simp only[aq];rw[ø (by omega:q*(A1+1+m)+r≠0)]
 have iQ:∑' k:ℕ,f (q*(A1+1)+1+k)=∑r∈À 1 q,χ (r:Ñ q)*∑' m:ℕ,(((q*(A1+1+m)+r:ℕ):ℂ)^(-(σ+Â*T))):=by
  have wN:∀L:ℕ,∑k∈É (q*L),f (q*(A1+1)+1+k)=∑r∈À 1 q,χ (r:Ñ q)*∑m∈É L,(((q*(A1+1+m)+r:ℕ):ℂ)^(-(σ+Â*T))):=by
   intro L;have h1:∑r∈À 1 q,χ (r:Ñ q)*∑m∈É L,(((q*(A1+1+m)+r:ℕ):ℂ)^(-(σ+Â*T)))=∑r∈À 1 q,∑m∈É L,f (q*(A1+1+m)+r):=by
    refine Å rfl fun r hr=>?_;rw[Ã]at hr;rw[Ü];refine Å rfl fun m _=>?_;dsimp[f];rw[ø (by omega:q*(A1+1+m)+r≠0)];have jr:((q*(A1+1+m)+r:ℕ):Ñ q)=(r:Ñ q):=by push_cast;simp
    rw[jr]
   rw[h1,←jS];refine υ (fun k _=>(k%q+1,k/q)) ?_ ?_ ?_ ?_;·intro k hk;rw[ð]at hk;rw[į,Ã,ð];have jr:k%q<q:=ϔ k (by omega);have eu:k/q<L:=(jE (by omega)).mpr (by rw[Ľ];exact hk);exact⟨⟨by omega,by omega⟩,eu⟩
   ·intro k1 _ k2 _ ϭ;have sI:=ŭ Px ϭ;have yQ:=ŭ Pw ϭ;dsimp only at sI yQ;have iA:=ś k1 q;have pt:=ś k2 q;nlinarith
   ·intro p hp;rw[į,Ã,ð]at hp;have DV:q*p.2+(p.1-1)<q*L:=by
     have al:q*(p.2+1)≤q*L:=da q hp.2;have dn:q*(p.2+1)=q*p.2+q:=by ring
     omega
    refine⟨q*p.2+(p.1-1),ð.mpr DV,?_⟩;apply Prod.ext;·dsimp only;rw[jl,ġ (by omega)];omega
    ·dsimp only;rw[oq (by omega),eX (by omega),ϓ]
   ·intro k _;dsimp only;congr 1;have hd:=ś k q;nlinarith
  have rf:ab (fun L:ℕ=>∑k∈É (q*L),f (q*(A1+1)+1+k)) ϙ (𝓝 (∑' k:ℕ,f (q*(A1+1)+1+k))):=by have w0:ab (fun L:ℕ=>q*L) ϙ ϙ:=FL (fun L=>by nlinarith:∀L,L≤q*L) tendsto_id;exact C8.hasSum.tendsto_sum_nat.comp w0
  have qk:ab (fun L:ℕ=>∑r∈À 1 q,χ (r:Ñ q)*∑m∈É L,(((q*(A1+1+m)+r:ℕ):ℂ)^(-(σ+Â*T)))) ϙ (𝓝 (∑r∈À 1 q,χ (r:Ñ q)*∑' m:ℕ,(((q*(A1+1+m)+r:ℕ):ℂ)^(-(σ+Â*T))))):=by refine tendsto_finset_sum _ fun r hr=>?_;exact an.mul (C6 r hr).hasSum.tendsto_sum_nat
  exact Cp (rf.congr wN) qk
 change‖∑' k:ℕ,f (q*(A1+1)+1+k)‖≤10*(q:ℝ);rw[iQ];calc‖∑r∈À 1 q,χ (r:Ñ q)*∑' m:ℕ,(((q*(A1+1+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤∑r∈À 1 q,‖χ (r:Ñ q)*∑' m:ℕ,(((q*(A1+1+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖:=Ħ _ _
 _≤∑r∈À 1 q,(1/((q:ℝ)*|T|)+2*(2+|T|)/((q:ℝ)*((A1+1:ℕ):ℝ))):=by refine Í fun r hr=>?_;rw[Ã]at hr;rw[ç];exact(ļ (ô _) (ñ χ (r:Ñ q))).trans (kn hq hr.1 hr.2 (by omega:1≤A1+1) fj rC bH)
 _=(q:ℝ)*(1/((q:ℝ)*|T|)+2*(2+|T|)/((q:ℝ)*((A1+1:ℕ):ℝ))):=by simp[ŀ,show q+1-1=q by omega];ring
 _≤10*(q:ℝ):=by
  have h1:1/((q:ℝ)*|T|)≤1:=by
   rw[ό (by positivity)];have:(1:ℝ)≤(q:ℝ):=by exact_mod_cast hq
   nlinarith
  have JQ:|T|≤((A1+1:ℕ):ℝ):=by
   have Q6:|T|≤|T|^(2:ℝ):=by
    have:|T|≤|T| *|T|:=by nlinarith
    simpa[p6,sq]using this
   have:(A1:ℝ)≤((A1+1:ℕ):ℝ):=by push_cast;linarith
   linarith[Q6,ly]
  have h2:2*(2+|T|)/((q:ℝ)*((A1+1:ℕ):ℝ))≤6:=by
   rw[ĩ (by positivity)];have:(1:ℝ)≤(q:ℝ):=by exact_mod_cast hq
   nlinarith
  nlinarith
lemma eK{q:ℕ}[Ž q](χ:Ò ℂ q)(K:ℕ)(hK:3≤K):∃C sJ:ℝ,1≤ sJ∧0≤C∧∀(σ T:ℝ),1<σ→sJ≤|T|→‖∑' n:ℕ,if n=0 then(0:ℂ)else χ (n:Ñ q)*((n:ℂ)^(-(σ+Â*T)))‖≤(2/(K:ℝ))*Real.log |T|+C:=by
 have hq:1≤q:=BA;have Ŗ:(0:ℝ)<(q:ℝ):=by exact_mod_cast(by omega:0<q)
 have LI:∀k∈À 2 K,∃(C η hW:ℝ),0<η∧1≤hW∧0≤C∧∀{r A:ℕ},1≤r→ r≤q→∀{σ T:ℝ},1<σ→hW≤|T|→(if k=2 then|T|^(2/3:ℝ)≤(A:ℝ)∧(A:ℝ)≤|T|^(2:ℝ)else|T|^(1/((k:ℝ)-1/2))≤(A:ℝ)∧(A:ℝ)≤|T|^(1/((k:ℝ)-3/2)))→‖∑m∈À 1 A,(((q*(A+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤C*|T|^(-η):=fun k hk=>ew (Ã.mp hk).1 q hq;choose Cf Kc Tf K1 Q5 Pg I7 using LI;let S_k:=À 2 K;have EV:S_k.Nonempty:=⟨2,Ã.mpr ⟨ň,by omega⟩⟩;let Ų:ℝ:=S_k.inf' EV (fun k=>if hk:k∈S_k then Kc k hk else 1);have mV:0<Ų:=by dsimp[Ų];rw[Finset.lt_inf'_iff];intro k hk;simp only[hk,↓bI];exact K1 k hk
 let fh:ℝ:=∑k∈S_k,if hk:k∈S_k then Cf k hk else 0;have yh:0≤fh:=ą fun k hk=>by simp only[hk,↓bI];exact Pg k hk
 let yp:ℝ:=max (max (100*(q:ℝ)+100) (∑k∈S_k,if hk:k∈S_k then Tf k hk else 0)) ((4*(q:ℝ)*(fh+1)/Ų+10)^(2/Ų)+100);let sJ:ℝ:=max yp (Ä ((4*(K:ℝ))*(Real.log (q:ℝ)+2)));refine⟨10*(q:ℝ)+Real.log (q:ℝ)+20,sJ,?_,by positivity,?_⟩;·have:100≤yp:=Ĉ (Ĉ (by linarith) (Ě _ _)) (Ě _ _);exact Ĉ (by norm_num) (Ĉ this (Ě _ _))
 intro σ T fj hT;have qZ:100≤|T|:=by have:100≤yp:=Ĉ (Ĉ (by linarith) (Ě _ _)) (Ě _ _);exact Ĉ this (Ĉ (Ě _ _) hT)
 have ϋ:0< |T|:=by linarith
 have bH:1≤|T|:=by linarith
 by_cases rC:σ≤2;swap;·push Not at rC;have h2:=dz χ (T:=T) rC;have tr:0≤(2/(K:ℝ))*Real.log |T|:=aQ (by positivity) (Č bH);have HM:0≤Real.log (q:ℝ):=Č (by exact_mod_cast hq);linarith
 let X0:ℝ:=|T|^(1/((K:ℝ)-1/2));let J0:ℕ:=Ϙ 2 ⌈X0⌉₊;let A0:ℕ:=2^J0;let J1:ℕ:=max J0 (Ϙ 2 ⌈|T|^(2:ℝ)⌉₊);let A1:ℕ:=2^J1;have Se:(3:ℝ)≤(K:ℝ):=by exact_mod_cast hK
 have tM:0<X0:=ł ϋ _;have pA:2≤X0:=by
  have HO:4*(K:ℝ)*(Real.log (q:ℝ)+2)≤Real.log |T|:=by have h1:Ä (4*(K:ℝ)*(Real.log (q:ℝ)+2))≤|T|:=Ĉ (ę _ _) hT;have h2:=é (ö _) h1;rwa[ķ]at h2
  have HM:0≤Real.log (q:ℝ):=Č (by exact_mod_cast hq);have xe:Real.log 2≤Real.log X0:=by
   dsimp[X0];rw[aR ϋ];have h1:Real.log 2≤1:=by linarith[k9]
   have h2:(K:ℝ)-1/2≤4*(K:ℝ)*(Real.log (q:ℝ)+2):=by nlinarith
   have h3:(1:ℝ)≤(1/((K:ℝ)-1/2))*Real.log |T|:=by rw[nG,one_le_div (by linarith)];linarith
   linarith
  exact(Real.log_le_log_iff (by norm_num) tM).mp xe
 have oT:J0≤J1:=Ě _ _;have oV:A0≤A1:=Ο (by norm_num) oT;have u8:X0≤(A0:ℝ):=by have h1:⌈X0⌉₊≤2^J0:=du (by norm_num) _;exact(Υ X0).trans (by exact_mod_cast h1)
 have Fm:(A0:ℝ)≤2*X0+2:=by
  by_cases Rh:J0=0;·simp only[A0,Rh,oe,ϐ];linarith
  ·have bD:2^(J0-1)<⌈X0⌉₊:=bp (by norm_num) (by
    have:(2:ℝ)≤(⌈X0⌉₊:ℝ):=pA.trans (Υ X0);have:2≤⌈X0⌉₊:=by exact_mod_cast this
    omega);have HK:((2^(J0-1):ℕ):ℝ)<X0:=by exact_mod_cast ve.mp bD
   have iv:(A0:ℝ)=2*((2^(J0-1):ℕ):ℝ):=by
    dsimp[A0];have:2^J0=2*2^(J0-1):=by cases hJ:J0 with|zero=>omega|succ m=>simp[ag,Ľ]
    exact_mod_cast this
   linarith
 have ly:|T|^(2:ℝ)≤(A1:ℝ):=by have h1:⌈|T|^(2:ℝ)⌉₊≤2^(Ϙ 2 ⌈|T|^(2:ℝ)⌉₊):=du (by norm_num) _;have h2:2^(Ϙ 2 ⌈|T|^(2:ℝ)⌉₊)≤A1:=Ο (by norm_num) (ę _ _);exact(Υ _).trans (by exact_mod_cast h1.trans h2)
 let f:ℕ→ℂ:=fun n=>if n=0 then(0:ℂ)else χ (n:Ñ q)*((n:ℂ)^(-(σ+Â*T)));have si:ê f:=ϑ χ fj;have li:∑' n:ℕ,f n=(∑n∈À 1 (q*(A0+1)),f n)+(∑n∈À (q*(A0+1)+1) (q*(A1+1)),f n)+(∑' k:ℕ,f (q*(A1+1)+1+k)):=by
  have h1:=si.sum_add_tsum_nat_add (q*(A1+1)+1);rw[←h1];have mY:∑' k:ℕ,f (k+(q*(A1+1)+1))=∑' k:ℕ,f (q*(A1+1)+1+k):=j_ fun k=>by rw[sO]
  rw[mY];congr 1;have m7:É (q*(A1+1)+1)=insert 0 (À 1 (q*(A0+1))∪À (q*(A0+1)+1) (q*(A1+1))):=by ext n;simp only[ð,Ć,ŏ,Ã];have wA:q*(A0+1)≤q*(A1+1):=da q (Nat.add_le_add_right oV 1);omega
  rw[m7,û (by simp)];have Qu:f 0=0:=by simp[f]
  rw[Qu,dS];exact Ŧ (by rw[Ŭ];intro n h1 h2;simp only[Ã]at h1 h2;omega)
 have Ib:‖∑n∈À 1 (q*(A0+1)),f n‖≤(2/(K:ℝ))*Real.log |T|+Real.log (q:ℝ)+4:=by
  have h1:‖∑n∈À 1 (q*(A0+1)),f n‖≤∑n∈À 1 (q*(A0+1)),(1:ℝ)/(n:ℝ):=by
   calc‖∑n∈À 1 (q*(A0+1)),f n‖≤∑n∈À 1 (q*(A0+1)),‖f n‖:=Ħ _ _
   _≤∑n∈À 1 (q*(A0+1)),(1:ℝ)/(n:ℝ):=by
    refine Í fun n hn=>?_;rw[Ã]at hn;dsimp[f];rw[ø (by omega),ç,aU hn.1];have iv:(n:ℝ)^(-σ)≤1/(n:ℝ):=by rw[Ť,←Ļ];exact Ø (by exact_mod_cast hn.1) (by linarith)
    exact(ļ (Ó (È _) _) (ñ χ (n:Ñ q))).trans iv
  have B8:=Ϩ (q*(A0+1));have zH:(1:ℝ)≤((q*(A0+1):ℕ):ℝ):=by have:1≤q*(A0+1):=Nat.succ_le_of_lt (bY (by omega) (mi A0));exact_mod_cast this
  rw[kd zH]at B8;have wA:((q*(A0+1):ℕ):ℝ)≤(q:ℝ)*(4*X0):=by
   push_cast;have Bh:(A0:ℝ)+1≤4*X0:=by linarith[Fm,pA]
   exact Ç Bh Ŗ.le
  have eg:Real.log ((q*(A0+1):ℕ):ℝ)≤Real.log (q:ℝ)+Real.log 4+Real.log X0:=by
   calc Real.log ((q*(A0+1):ℕ):ℝ)≤Real.log ((q:ℝ)*(4*X0)):=é (by positivity) wA
   _=Real.log (q:ℝ)+Real.log (4*X0):=bX Ŗ.ne' (by positivity)
   _=Real.log (q:ℝ)+(Real.log 4+Real.log X0):=by rw[bX (by norm_num) tM.ne']
   _=Real.log (q:ℝ)+Real.log 4+Real.log X0:=by ring
  have xi:Real.log 4≤3:=by
   have h1:(4:ℝ)≤Ä 3:=by linarith[æ (3:ℝ)]
   have h2:=é (by norm_num) h1;rwa[ķ]at h2
  have xe:Real.log X0≤(2/(K:ℝ))*Real.log |T|:=by
   dsimp[X0];rw[aR ϋ];have IY:1/((K:ℝ)-1/2)≤2/(K:ℝ):=by rw[ĳ (by linarith) (by linarith)];linarith
   exact Ë IY (Č bH)
  linarith
 have Kx:‖∑n∈À (q*(A0+1)+1) (q*(A1+1)),f n‖≤2:=by
  have kN:∑n∈À (q*(A0+1)+1) (q*(A1+1)),f n=∑r∈À 1 q,χ (r:Ñ q)*∑j∈pT J0 J1,∑m∈À 1 (2^j),(((q*(2^j+m)+r:ℕ):ℂ)^(-(σ+Â*T))):=by
   rw[iJ hq oV f];refine Å rfl fun r hr=>?_;rw[Ã]at hr;have cu:∀u∈À (A0+1) A1,f (q*u+r)=χ (r:Ñ q)*(((q*u+r:ℕ):ℂ)^(-(σ+Â*T))):=by
    intro u _;dsimp[f];rw[ø (by omega:q*u+r≠0)];have jr:((q*u+r:ℕ):Ñ q)=(r:Ñ q):=by push_cast;simp
    rw[jr]
   rw[Å rfl cu,←Ü];congr 1;exact fr J0 J1 oT (fun u=>(((q*u+r:ℕ):ℂ)^(-(σ+Â*T))))
  rw[kN];have sx:∀r∈À 1 q,∀j∈pT J0 J1,‖∑m∈À 1 (2^j),(((q*(2^j+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤fh*|T|^(-Ų):=by
   intro r hr j hj;rw[Ã]at hr;rw[cK]at hj;have JO:X0≤((2^j:ℕ):ℝ):=u8.trans (by exact_mod_cast Ο (by norm_num) hj.1);have JP:((2^j:ℕ):ℝ)≤|T|^(2:ℝ):=by
    have ya:J1=Ϙ 2 ⌈|T|^(2:ℝ)⌉₊:=by dsimp[J1]at hj⊢;omega
    have H3:j<Ϙ 2 ⌈|T|^(2:ℝ)⌉₊:=by omega
    have pc:2^j<⌈|T|^(2:ℝ)⌉₊:=by
     have h1:2^j≤2^(Ϙ 2 ⌈|T|^(2:ℝ)⌉₊-1):=Ο (by norm_num) (by omega);have h2:2^(Ϙ 2 ⌈|T|^(2:ℝ)⌉₊-1)<⌈|T|^(2:ℝ)⌉₊:=bp (by norm_num) (by
      have:(2:ℝ)≤|T|^(2:ℝ):=by
       have:(2:ℝ)≤|T| *|T|:=by nlinarith
       simpa[p6,sq]using this
      have:(2:ℝ)≤(⌈|T|^(2:ℝ)⌉₊:ℝ):=this.trans (Υ _);have:2≤⌈|T|^(2:ℝ)⌉₊:=by exact_mod_cast this
      omega);omega
    exact(ve.mp pc).le
   have Iq:∃k∈S_k,if k=2 then|T|^(2/3:ℝ)≤((2^j:ℕ):ℝ)∧((2^j:ℕ):ℝ)≤|T|^(2:ℝ)else|T|^(1/((k:ℝ)-1/2))≤((2^j:ℕ):ℝ)∧((2^j:ℕ):ℝ)≤|T|^(1/((k:ℝ)-3/2)):=by
    by_cases h2:|T|^(2/3:ℝ)≤((2^j:ℕ):ℝ);·refine⟨2,Ã.mpr ⟨ň,by omega⟩,?_⟩;simp only[↓ĵ];exact⟨h2,JP⟩
    ·push Not at h2;let P:ℕ→Prop:=fun k=>3≤k∧k≤K∧|T|^(1/((k:ℝ)-1/2))≤((2^j:ℕ):ℝ);have Nk:P K:=⟨hK,ň,JO⟩;let k0:=Nat.find (⟨K,Nk⟩:∃k,P k);have qF:P k0:=Nat.find_spec (⟨K,Nk⟩:∃k,P k);refine⟨k0,Ã.mpr ⟨by omega,qF.2.1⟩,?_⟩;rw[ø (by omega)];refine⟨qF.2.2,?_⟩;by_cases Mt:k0=3
     ·rw[Mt];have ϭ:(1:ℝ)/(((3:ℕ):ℝ)-3/2)=2/3:=by norm_num
      rw[ϭ];exact h2.le
     ·have iw:¬P (k0-1):=Nat.find_min (⟨K,Nk⟩:∃k,P k) (by omega);have bD:((2^j:ℕ):ℝ)< |T|^(1/(((k0-1:ℕ):ℝ)-1/2)):=by by_contra ig;push Not at ig;exact iw ⟨by omega,by omega,ig⟩
      have ϭ:((k0-1:ℕ):ℝ)-1/2=(k0:ℝ)-3/2:=by rw[ſ (by omega:1≤k0)];norm_num;ring
      rw[ϭ]at bD;exact bD.le
   obtain⟨k,vn,D6⟩:=Iq;have x5:Tf k vn≤|T|:=by
    have h1:Tf k vn≤∑k'∈S_k,if uN:k'∈S_k then Tf k' uN else 0:=by have:=a_ (f:=fun k'=>if uN:k'∈S_k then Tf k' uN else 0) (fun k' uN=>by simp only[uN,↓bI];linarith[Q5 k' uN]) vn;simpa only[vn,↓bI]using this
    exact Ĉ h1 (Ĉ (ę _ _) (Ĉ (Ě _ _) (Ĉ (Ě _ _) hT)))
   have n3:=I7 k vn hr.1 hr.2 fj x5 D6;have Fj:Cf k vn≤fh:=by have:=a_ (f:=fun k'=>if uN:k'∈S_k then Cf k' uN else 0) (fun k' uN=>by simp only[uN,↓bI];exact Pg k' uN) vn;simpa only[vn,↓bI]using this
   have K2:Ų≤Kc k vn:=by have:=Finset.inf'_le (f:=fun k'=>if uN:k'∈S_k then Kc k' uN else 1) vn;simpa only[vn,↓bI]using this
   have jd:|T|^(-Kc k vn)≤|T|^(-Ų):=Ø bH (by linarith);exact n3.trans (Ź Fj jd (Ó ϋ.le _) yh)
  have AR:((pT J0 J1).card:ℝ)≤4*Real.log |T|:=by
   rw[Nat.card_Ico];by_cases hJ:J1≤J0
   ·have:J1-J0=0:=by omega
    rw[this,ce];exact aQ (by norm_num) (Č bH)
   ·push Not at hJ;have ya:J1=Ϙ 2 ⌈|T|^(2:ℝ)⌉₊:=by dsimp[J1]at hJ⊢;omega
    have pc:2^(J1-1)<⌈|T|^(2:ℝ)⌉₊:=by
     rw[ya];exact bp (by norm_num) (by
      have:(2:ℝ)≤|T|^(2:ℝ):=by
       have:(2:ℝ)≤|T| *|T|:=by nlinarith
       simpa[p6,sq]using this
      have:(2:ℝ)≤(⌈|T|^(2:ℝ)⌉₊:ℝ):=this.trans (Υ _);have:2≤⌈|T|^(2:ℝ)⌉₊:=by exact_mod_cast this
      omega)
    have HK:(2:ℝ)^(J1-1)< |T|^(2:ℝ):=by exact_mod_cast ve.mp pc
    have z7:=nP (by positivity) HK;rw[bW,aR ϋ]at z7;have qB:(1/2:ℝ)≤Real.log 2:=by linarith[ge]
    have A9:((J1-1:ℕ):ℝ)≤4*Real.log |T|:=by nlinarith[Č bH]
    have KM:1≤J0:=by
     have:(2:ℝ)≤(⌈X0⌉₊:ℝ):=pA.trans (Υ _);have:2≤⌈X0⌉₊:=by exact_mod_cast this
     have h1:1≤Ϙ 2 2:=by decide
     exact h1.trans (fQ 2 this)
    exact(dL.mpr (by omega:J1-J0≤J1-1)).trans A9
  have uH:Real.log |T|≤(2/Ų)*|T|^(Ų/2):=by
   have h1:Real.log (|T|^(Ų/2))≤|T|^(Ų/2):=(Ń (ł ϋ _)).trans (by linarith);rw[aR ϋ]at h1;have h2:Real.log |T|=(2/Ų)*((Ų/2)*Real.log |T|):=by field_simp[mV.ne']
   rw[h2];exact Ç h1 (by positivity)
  have AX:4*(q:ℝ)*(fh+1)/Ų+10≤|T|^(Ų/2):=by
   have xU:(4*(q:ℝ)*(fh+1)/Ų+10)^(2/Ų)≤|T|:=by have h1:(4*(q:ℝ)*(fh+1)/Ų+10)^(2/Ų)+100≤yp:=ę _ _;have h2:yp≤|T|:=Ĉ (Ě _ _) hT;linarith
   calc
   4*(q:ℝ)*(fh+1)/Ų+10=((4*(q:ℝ)*(fh+1)/Ų+10)^(2/Ų))^(Ų/2):=by
    rw[←ė (by positivity)];have:(2/Ų)*(Ų/2)=1:=by field_simp[mV.ne']
    rw[this,Ξ]
   _≤|T|^(Ų/2):=Ğ (by positivity) xU (by positivity)
  have ut:(q:ℝ)*(4*Real.log |T|)*(fh*|T|^(-Ų))≤2:=by
   have wh:|T|^(Ų/2)*|T|^(-Ų)=(|T|^(Ų/2))⁻¹:=by rw[←Ŋ ϋ,←ü ϋ.le];congr 1;ring
   have Pk:2*(4*(q:ℝ)*(fh+1)/Ų+10)=8*(q:ℝ)*(fh+1)/Ų+20:=by ring
   calc(q:ℝ)*(4*Real.log |T|)*(fh*|T|^(-Ų))≤(q:ℝ)*(4*((2/Ų)*|T|^(Ų/2)))*((fh+1)*|T|^(-Ų)):=by have h1:Real.log |T|≤(2/Ų)*|T|^(Ų/2):=uH;have h2:fh*|T|^(-Ų)≤(fh+1)*|T|^(-Ų):=Ë (by linarith) (Ó ϋ.le _);gcongr
   _=(8*(q:ℝ)*(fh+1)/Ų)*(|T|^(Ų/2)*|T|^(-Ų)):=by ring
   _=(8*(q:ℝ)*(fh+1)/Ų)/|T|^(Ų/2):=by rw[wh,←ϒ]
   _≤(8*(q:ℝ)*(fh+1)/Ų)/(4*(q:ℝ)*(fh+1)/Ų+10):=ď (by positivity) (by positivity) AX
   _≤2:=by rw[ĩ (by positivity)];linarith
  calc‖∑r∈À 1 q,χ (r:Ñ q)*∑j∈pT J0 J1,∑m∈À 1 (2^j),(((q*(2^j+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖≤∑r∈À 1 q,‖χ (r:Ñ q)*∑j∈pT J0 J1,∑m∈À 1 (2^j),(((q*(2^j+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖:=Ħ _ _
  _≤∑r∈À 1 q,∑j∈pT J0 J1,‖∑m∈À 1 (2^j),(((q*(2^j+m)+r:ℕ):ℂ)^(-(σ+Â*T)))‖:=by refine Í fun r _=>?_;rw[ç];exact(ļ (ô _) (ñ χ (r:Ñ q))).trans (Ħ _ _)
  _≤∑_r∈À 1 q,∑_j∈pT J0 J1,(fh*|T|^(-Ų)):=Í fun r hr=>Í fun j hj=>sx r hr j hj
  _=(q:ℝ)*((pT J0 J1).card:ℝ)*(fh*|T|^(-Ų)):=by simp[ŀ,show q+1-1=q by omega,ř]
  _≤(q:ℝ)*(4*Real.log |T|)*(fh*|T|^(-Ų)):=by
   have gA:0≤fh*|T|^(-Ų):=by positivity
   exact Ë (Ç AR Ŗ.le) gA
  _≤2:=ut
 have GN:‖∑' k:ℕ,f (q*(A1+1)+1+k)‖≤10*(q:ℝ):=gk χ fj rC bH ly;change‖∑' n:ℕ,f n‖≤(2/(K:ℝ))*Real.log |T|+(10*(q:ℝ)+Real.log (q:ℝ)+20);rw[li];calc‖(∑n∈À 1 (q*(A0+1)),f n)+(∑n∈À (q*(A0+1)+1) (q*(A1+1)),f n)+(∑' k:ℕ,f (q*(A1+1)+1+k))‖≤‖(∑n∈À 1 (q*(A0+1)),f n)+(∑n∈À (q*(A0+1)+1) (q*(A1+1)),f n)‖+‖∑' k:ℕ,f (q*(A1+1)+1+k)‖:=ŷ _ _
 _≤‖∑n∈À 1 (q*(A0+1)),f n‖+‖∑n∈À (q*(A0+1)+1) (q*(A1+1)),f n‖+‖∑' k:ℕ,f (q*(A1+1)+1+k)‖:=by gcongr;exact ŷ _ _
 _≤((2/(K:ℝ))*Real.log |T|+Real.log (q:ℝ)+4)+2+10*(q:ℝ):=by linarith
 _≤(2/(K:ℝ))*Real.log |T|+(10*(q:ℝ)+Real.log (q:ℝ)+20):=by linarith
end
section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
lemma ej{α:Type*}[SE α]{s t:ĥ α}{f:α→ℝ}(hf:∀x,0≤f x):∑x∈s∪t,f x≤(∑x∈s,f x)+∑x∈t,f x:=by have h:=p_ (s₁:=s) (s₂:=t) (f:=f);have gA:0≤∑x∈s∩t,f x:=ą fun x _=>hf x;linarith
lemma dx{α β:Type*}[SE β]{s:ĥ α}{t:α→ĥ β}{f:β→ℝ}(hf:∀x,0≤f x):∑x∈s.biUnion t,f x≤∑i∈s,∑x∈t i,f x:=by classical induction s using sU with|empty=>simp|insert a s ha ih=>rw[Finset.biUnion_insert,û ha];exact(ej hf).trans (bK ň ih)
lemma aH(r:ℝ):‖Æ (-Â*(r:ℂ))‖=1:=by
 rw[lS];have kz:(-Â*(r:ℂ)).re=0:=by simp
 rw[kz,kW]
lemma fs(r:ℝ):‖Æ (Â*(r:ℂ))‖=1:=by
 rw[lS];have kz:(Â*(r:ℂ)).re=0:=by simp
 rw[kz,kW]
lemma jV(r:ℝ):ľ (Æ (Â*(r:ℂ)))=Æ (-Â*(r:ℂ)):=by rw[Ĺ,←cx];congr 1;simp[ť,yH,ϟ]
lemma gi{j:ℕ}(hj:1≤j):(((Ô (2^j) (2^(j+1))).filter Õ).card:ℝ)≤(4:ℝ)*(2:ℝ)^j/(j:ℝ):=by
 have H2:(0:ℝ)<(j:ℝ):=by exact_mod_cast(by omega:0<j)
 have uJ:0<Real.log 2:=fP (by norm_num);have uc:=k_ (x:=((2^(j+1):ℕ):ℝ)) (È _);have xi:Real.log 4=2*Real.log 2:=by rw[show(4:ℝ)=(2:ℝ)^(2:ℕ)by norm_num,bW];norm_num
 have ud:(((Ô (2^j) (2^(j+1))).filter Õ).card:ℝ)*((j:ℝ)*Real.log 2)≤g1 ((2^(j+1):ℕ):ℝ):=by
  unfold g1;have ņ:(Ô (2^j) (2^(j+1))).filter Õ⊆(nT ⌊((2^(j+1):ℕ):ℝ)⌋₊).filter Õ:=by intro p hp;simp only[Á,ċ,y2,yZ]at hp⊢;exact⟨hp.1.2,hp.2⟩
  have Aa:∑p∈(Ô (2^j) (2^(j+1))).filter Õ,Real.log (p:ℝ)≤∑p∈(nT ⌊((2^(j+1):ℕ):ℝ)⌋₊).filter Õ,Real.log (p:ℝ):=Ð ņ fun p hp _=>Č (by exact_mod_cast(Á.mp hp).2.one_le);have Ml:(((Ô (2^j) (2^(j+1))).filter Õ).card:ℝ)*((j:ℝ)*Real.log 2)≤∑p∈(Ô (2^j) (2^(j+1))).filter Õ,Real.log (p:ℝ):=by
   calc(((Ô (2^j) (2^(j+1))).filter Õ).card:ℝ)*((j:ℝ)*Real.log 2)=∑_p∈(Ô (2^j) (2^(j+1))).filter Õ,((j:ℝ)*Real.log 2):=by simp
   _≤∑p∈(Ô (2^j) (2^(j+1))).filter Õ,Real.log (p:ℝ):=by
    refine Í fun p hp=>?_;have m_:((2^j:ℕ):ℝ)<(p:ℝ):=by exact_mod_cast(ċ.mp (Á.mp hp).1).1
    have xa:(j:ℝ)*Real.log 2=Real.log ((2^j:ℕ):ℝ):=by push_cast;rw[bW]
    rw[xa];exact é (by positivity) m_.le
  exact Ml.trans Aa
 have xP:(((Ô (2^j) (2^(j+1))).filter Õ).card:ℝ)*((j:ℝ)*Real.log 2)≤(2*Real.log 2)*(2*(2:ℝ)^j):=by
  have dh:((2^(j+1):ℕ):ℝ)=2*(2:ℝ)^j:=by rw[ag];push_cast;ring
  rw[xi,dh]at uc;rw[dh]at ud;linarith
 rw[Ţ H2];nlinarith[uJ]
lemma ir{X:ℕ}(hX:3≤X):∑p∈(À 1 X).filter Õ,(1:ℝ)/(p:ℝ)≤20*Real.log (Real.log (X:ℝ))+20:=by
 let J:ℕ:=Ϙ 2 X;have O2:X≤2^J:=du (by norm_num) X;have Jx:1≤J:=by
  have:1≤Ϙ 2 2:=by decide
  exact this.trans (fQ 2 (by omega))
 have ņ:(À 1 X).filter Õ⊆({2}:ĥ ℕ)∪(pT 1 J).biUnion (fun j=>(Ô (2^j) (2^(j+1))).filter Õ):=by
  intro p hp;simp only[Á,Ã,ŏ,ct,dl,cK,ċ]at hp⊢;by_cases qv:p=2;·exact Or.inl qv
  ·right;have P_:3≤p:=by have:=hp.2.two_le;omega
   let j:=Ϙ 2 p-1;have F0:2≤Ϙ 2 p:=by
    have:2≤Ϙ 2 3:=by decide
    exact this.trans (fQ 2 P_)
   have rh:1≤j:=by omega
   have Ql:j<J:=by have:Ϙ 2 p≤J:=fQ 2 hp.1.2;omega
   refine⟨j,⟨rh,Ql⟩,⟨?_,?_⟩,hp.2⟩;·exact bp (by norm_num) (by omega)
   ·have ϭ:j+1=Ϙ 2 p:=by omega
    rw[ϭ];exact du (by norm_num) p
 have mw:∑p∈(À 1 X).filter Õ,(1:ℝ)/(p:ℝ)≤1/2+∑j∈pT 1 J,∑p∈(Ô (2^j) (2^(j+1))).filter Õ,(1:ℝ)/(p:ℝ):=by
  calc∑p∈(À 1 X).filter Õ,(1:ℝ)/(p:ℝ)≤∑p∈({2}:ĥ ℕ)∪(pT 1 J).biUnion (fun j=>(Ô (2^j) (2^(j+1))).filter Õ),(1:ℝ)/(p:ℝ):=Ð ņ (fun _ _ _=>by positivity)
  _≤(∑p∈({2}:ĥ ℕ),(1:ℝ)/(p:ℝ))+∑p∈(pT 1 J).biUnion (fun j=>(Ô (2^j) (2^(j+1))).filter Õ),(1:ℝ)/(p:ℝ):=ej (fun _=>by positivity)
  _≤1/2+∑j∈pT 1 J,∑p∈(Ô (2^j) (2^(j+1))).filter Õ,(1:ℝ)/(p:ℝ):=by simp only[cs,FI];gcongr;exact dx (fun _=>by positivity)
 have sx:∀j∈pT 1 J,∑p∈(Ô (2^j) (2^(j+1))).filter Õ,(1:ℝ)/(p:ℝ)≤4/(j:ℝ):=by
  intro j hj;rw[cK]at hj;have NJ:(0:ℝ)<(2:ℝ)^j:=by positivity
  calc
  ∑p∈(Ô (2^j) (2^(j+1))).filter Õ,(1:ℝ)/(p:ℝ)≤∑_p∈(Ô (2^j) (2^(j+1))).filter Õ,(1:ℝ)/((2:ℝ)^j):=by
   refine Í fun p hp=>?_;have m_:(2:ℝ)^j<(p:ℝ):=by exact_mod_cast(ċ.mp (Á.mp hp).1).1
   exact ï NJ m_.le
  _=(((Ô (2^j) (2^(j+1))).filter Õ).card:ℝ)/((2:ℝ)^j):=by simp[ϒ]
  _≤((4:ℝ)*(2:ℝ)^j/(j:ℝ))/((2:ℝ)^j):=ý (gi hj.1) NJ.le
  _=4/(j:ℝ):=by field_simp[NJ.ne']
 have B8:∑j∈pT 1 J,(4:ℝ)/(j:ℝ)≤4*(Real.log (max 1 ((J:ℝ)))+1):=by
  have GU:pT 1 J⊆À 1 J:=fun j hj=>by simp only[cK,Ã]at hj⊢;omega
  calc∑j∈pT 1 J,(4:ℝ)/(j:ℝ)≤∑j∈À 1 J,(4:ℝ)/(j:ℝ):=Ð GU (fun _ _ _=>by positivity)
  _=4*∑j∈À 1 J,(1:ℝ)/(j:ℝ):=by rw[Ü];refine Å rfl fun j _=>by ring
  _≤4*(Real.log (max 1 (J:ℝ))+1):=Ç (Ϩ J) (by norm_num)
 have lo:(1:ℝ)≤Real.log (X:ℝ):=by
  have h3:Ä 1≤(X:ℝ):=by
   have he:=Š;have O3:(3:ℝ)≤(X:ℝ):=by exact_mod_cast hX
   linarith
  have:=é (ö 1) h3;rwa[ķ]at this
 have Ce:(J:ℝ)≤4*Real.log (X:ℝ):=by
  have h2:2^(J-1)<X:=bp (by norm_num) (by omega);have Rz:(2:ℝ)^(J-1)<(X:ℝ):=by exact_mod_cast h2
  have n6:=nP (by positivity) Rz;rw[bW]at n6;have tt:(1/2:ℝ)≤Real.log 2:=by linarith[ge]
  have Jw:((J-1:ℕ):ℝ)=(J:ℝ)-1:=by rw[ſ Jx,ϐ]
  rw[Jw]at n6;nlinarith
 have HE:max 1 (J:ℝ)=(J:ℝ):=kd (by exact_mod_cast Jx);have OC:Real.log (max 1 (J:ℝ))≤Real.log 4+Real.log (Real.log (X:ℝ)):=by
  rw[HE];calc Real.log (J:ℝ)≤Real.log (4*Real.log (X:ℝ)):=é (by exact_mod_cast(by omega:0<J)) Ce
  _=Real.log 4+Real.log (Real.log (X:ℝ)):=bX (by norm_num) (by linarith)
 have xi:Real.log 4≤2:=by
  have h1:(4:ℝ)≤Ä 2:=by have:=æ (1:ℝ);rw[show(2:ℝ)=1+1 by norm_num,ϻ];nlinarith[ö (1:ℝ)]
  have:=é (by norm_num) h1;rwa[ķ]at this
 have r8:0≤Real.log (Real.log (X:ℝ)):=Č lo;have GQ:∑j∈pT 1 J,∑p∈(Ô (2^j) (2^(j+1))).filter Õ,(1:ℝ)/(p:ℝ)≤∑j∈pT 1 J,(4:ℝ)/(j:ℝ):=Í sx;linarith
lemma Ŷ{σ:ℝ}(fj:1<σ):ê (fun p:ß=>((p:ℕ):ℝ)^(-σ)):=by
 have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
 exact h1.comp_injective Subtype.val_injective
lemma aO{Y:ℕ}(hY:3≤Y):∑' p:ß,(if(p:ℕ)≤Y then(0:ℝ)else((p:ℕ):ℝ)^(-(1+1/Real.log (Y:ℝ))))≤20:=by
 have oG:(1:ℝ)≤Real.log (Y:ℝ):=by
  have h3:Ä 1≤(Y:ℝ):=by
   have:=Š;have:(3:ℝ)≤(Y:ℝ):=by exact_mod_cast hY
   linarith
  have:=é (ö 1) h3;rwa[ķ]at this
 have d8:0<Real.log (Y:ℝ):=by linarith
 let σ:ℝ:=1+1/Real.log (Y:ℝ);have fj:1<σ:=by dsimp[σ];linarith[show(0:ℝ)<1/Real.log (Y:ℝ)by positivity]
 have sh:∀F:ĥ ß,∑p∈F,(if(p:ℕ)≤Y then(0:ℝ)else((p:ℕ):ℝ)^(-σ))≤20:=by
  intro F;let M:ℕ:=F.sup (fun p=>(p:ℕ))+1;let K:ℕ:=Ϙ 2 M+1;have Fd:∀p∈F,(p:ℕ)≤2^K*Y:=by intro p hp;have h1:(p:ℕ)≤M:=Nat.le_succ_of_le (eA (f:=fun p:ß=>(p:ℕ)) hp);have h2:M≤2^(Ϙ 2 M):=du (by norm_num) M;have h3:2^(Ϙ 2 M)≤2^K:=Ο (by norm_num) (by omega);nlinarith
  have z_:∑p∈F,(if(p:ℕ)≤Y then(0:ℝ)else((p:ℕ):ℝ)^(-σ))≤∑p∈(Ô Y (2^K*Y)).filter Õ,(p:ℝ)^(-σ):=by
   rw[←Finset.sum_filter_not_add_sum_filter F (fun p:ß=>(p:ℕ)≤Y)];have f5:∑p∈F.filter (fun p:ß=>(p:ℕ)≤Y),(if(p:ℕ)≤Y then(0:ℝ)else((p:ℕ):ℝ)^(-σ))=0:=Ş fun p hp=>ĉ (Á.mp hp).2;rw[f5,ϓ];have m6:∑p∈F.filter (fun p:ß=>¬(p:ℕ)≤Y),(if(p:ℕ)≤Y then(0:ℝ)else((p:ℕ):ℝ)^(-σ))=∑p∈F.filter (fun p:ß=>¬(p:ℕ)≤Y),((p:ℕ):ℝ)^(-σ):=Å rfl fun p hp=>ø (Á.mp hp).2;rw[m6];have pm:∑p∈F.filter (fun p:ß=>¬(p:ℕ)≤Y),((p:ℕ):ℝ)^(-σ)=∑n∈(F.filter (fun p:ß=>¬(p:ℕ)≤Y)).image (fun p:ß=>(p:ℕ)),(n:ℝ)^(-σ):=by symm;exact Ĭ (f:=fun n:ℕ=>(n:ℝ)^(-σ)) (fun _ _ _ _ h=>Subtype.ext h)
   rw[pm];refine Ð ?_ (fun _ _ _=>Ó (È _) _);intro n hn;rcases ù.mp hn with⟨p,hp,rfl⟩;rw[Á]at hp;exact Á.mpr ⟨ċ.mpr ⟨by omega,Fd p hp.1⟩,p.prop⟩
  have e6:(Ô Y (2^K*Y)).filter Õ⊆(É K).biUnion (fun j=>(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ):=by
   intro p hp;simp only[Á,ċ,dl,ð]at hp⊢;let q0:=(p-1)/Y;have tg:1≤q0:=by dsimp[q0];rw[ō (by omega)];omega
   let j:=Nat.log 2 q0;have xp:2^j≤q0:=Nat.pow_log_le_self 2 (by omega);have H3:q0<2^(j+1):=Nat.lt_pow_succ_log_self (by norm_num) q0;have Ai:j<K:=by by_contra ig;push Not at ig;have h1:2^K≤2^j:=Ο (by norm_num) ig;have h2:2^K*Y≤q0*Y:=ao Y (h1.trans xp);have h3:q0*Y≤p-1:=k3 (p-1) Y;omega
   refine⟨j,Ai,⟨?_,?_⟩,hp.2⟩;·have h1:2^j*Y≤q0*Y:=ao Y xp;have h2:q0*Y≤p-1:=k3 (p-1) Y;omega
   ·have h1:p-1<(q0+1)*Y:=by have:=kZ (p-1) (by omega:0<Y);rw[Ľ]at this;exact this
    have h2:(q0+1)*Y≤2^(j+1)*Y:=ao Y (by omega);omega
  have M6:∀j∈É K,∑p∈(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ,(p:ℝ)^(-σ)≤(4/(Ä 1*Real.log (Y:ℝ)))*(2^(-(1/Real.log (Y:ℝ))))^j:=by
   intro j _;have nD:(0:ℝ)<(2:ℝ)^j*(Y:ℝ):=by positivity
   have vZ:=k_ (x:=((2^(j+1)*Y:ℕ):ℝ)) (È _);have ch:(((Ô (2^j*Y) (2^(j+1)*Y)).filter Õ).card:ℝ)≤(4*(2:ℝ)^j*(Y:ℝ))/Real.log (Y:ℝ):=by
    have Mo:(((Ô (2^j*Y) (2^(j+1)*Y)).filter Õ).card:ℝ)*Real.log (Y:ℝ)≤g1 ((2^(j+1)*Y:ℕ):ℝ):=by
     unfold g1;have ņ:(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ⊆(nT ⌊((2^(j+1)*Y:ℕ):ℝ)⌋₊).filter Õ:=by intro p hp;simp only[Á,ċ,y2,yZ]at hp⊢;exact⟨hp.1.2,hp.2⟩
     calc(((Ô (2^j*Y) (2^(j+1)*Y)).filter Õ).card:ℝ)*Real.log (Y:ℝ)=∑_p∈(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ,Real.log (Y:ℝ):=by simp
     _≤∑p∈(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ,Real.log (p:ℝ):=by
      refine Í fun p hp=>?_;have m_:(Y:ℝ)<(p:ℝ):=by have h1:Y≤2^j*Y:=i5 Y (by positivity);have h2:2^j*Y<p:=(ċ.mp (Á.mp hp).1).1;exact_mod_cast(by omega:Y<p)
      exact é (by positivity) m_.le
     _≤∑p∈(nT ⌊((2^(j+1)*Y:ℕ):ℝ)⌋₊).filter Õ,Real.log (p:ℝ):=Ð ņ fun p hp _=>Č (by exact_mod_cast(Á.mp hp).2.one_le)
    have uI:Real.log 4≤2:=by
     have h1:(4:ℝ)≤Ä 2:=by have:=æ (1:ℝ);rw[show(2:ℝ)=1+1 by norm_num,ϻ];nlinarith[ö (1:ℝ)]
     have:=é (by norm_num) h1;rwa[ķ]at this
    have dh:((2^(j+1)*Y:ℕ):ℝ)=2*(2:ℝ)^j*(Y:ℝ):=by rw[ag];push_cast;ring
    rw[dh]at vZ Mo;rw[Ţ d8];nlinarith[Mo,vZ,uI]
   have iP:∀p∈(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ,(p:ℝ)^(-σ)≤((2:ℝ)^j*(Y:ℝ))^(-σ):=by
    intro p hp;have m_:(2:ℝ)^j*(Y:ℝ)<(p:ℝ):=by exact_mod_cast(ċ.mp (Á.mp hp).1).1
    exact ÿ nD m_.le (by linarith)
   have uv:((2:ℝ)^j*(Y:ℝ))^(-σ)=(1/((2:ℝ)^j*(Y:ℝ)))*(1/Ä 1)*(2^(-(1/Real.log (Y:ℝ))))^j:=by
    dsimp[σ];rw[show-(1+1/Real.log (Y:ℝ))=-1+(-(1/Real.log (Y:ℝ)))by ring,Ŋ nD,Ļ,ϡ (by positivity) (by positivity)];have ER:(Y:ℝ)^(-(1/Real.log (Y:ℝ)))=1/Ä 1:=by
     rw[ů (by positivity:(0:ℝ)<(Y:ℝ))];have:Real.log (Y:ℝ)*-(1/Real.log (Y:ℝ))=-1:=by field_simp[d8.ne']
     rw[this,d4,Ť]
    have Fp:((2:ℝ)^j)^(-(1/Real.log (Y:ℝ)))=(2^(-(1/Real.log (Y:ℝ))))^j:=by rw[←Đ (2:ℝ) j,←ė (by norm_num:(0:ℝ)≤2),←Đ (2^(-(1/Real.log (Y:ℝ)))) j,←ė (by norm_num:(0:ℝ)≤2)];congr 1;ring
    rw[ER,Fp,Ť];ring
   calc∑p∈(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ,(p:ℝ)^(-σ)≤∑_p∈(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ,((2:ℝ)^j*(Y:ℝ))^(-σ):=Í iP
   _=(((Ô (2^j*Y) (2^(j+1)*Y)).filter Õ).card:ℝ)*((2:ℝ)^j*(Y:ℝ))^(-σ):=by simp
   _≤((4*(2:ℝ)^j*(Y:ℝ))/Real.log (Y:ℝ))*((1/((2:ℝ)^j*(Y:ℝ)))*(1/Ä 1)*(2^(-(1/Real.log (Y:ℝ))))^j):=by rw[uv];exact Ë ch (by positivity)
   _=(4/(Ä 1*Real.log (Y:ℝ)))*(2^(-(1/Real.log (Y:ℝ))))^j:=by field_simp[nD.ne',d8.ne',(ö 1).ne']
  let r:ℝ:=2^(-(1/Real.log (Y:ℝ)));have Di:r<1:=by dsimp[r];exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  have tc:0≤r:=by dsimp[r];positivity
  have ym:(1/4:ℝ)/Real.log (Y:ℝ)≤1-r:=by
   let u:ℝ:=Real.log 2/Real.log (Y:ℝ);have g6:0<u:=RO (fP (by norm_num)) d8;have Li:u≤1:=by dsimp[u];rw[ό d8];linarith[k9]
   have G6:r=Ä (-u):=by dsimp[r,u];rw[ů (by norm_num:(0:ℝ)<2)];congr 1;ring
   have pq:Ä (-u)≤1/(1+u):=by rw[d4,Ť];exact iE (by linarith) (by linarith[æ u])
   have RD:u/2≤1-1/(1+u):=by
    have h1:1-1/(1+u)=u/(1+u):=by field_simp[(by linarith:1+u≠0)];ring
    rw[h1];exact ď g6.le (by linarith) (by linarith)
   have qB:(1/2:ℝ)≤Real.log 2:=by linarith[ge]
   have Oi:(1/2:ℝ)/Real.log (Y:ℝ)≤u:=ý qB d8.le;have Ca:(1/4:ℝ)/Real.log (Y:ℝ)=((1/2:ℝ)/Real.log (Y:ℝ))/2:=by ring
   rw[G6];linarith
  have xs:∑j∈É K,r^j≤1/(1-r):=by
   rw[By Di.ne];have ϭ:(r^K-1)/(r-1)=(1-r^K)/(1-r):=by
    have bQ:1-r≠0:=by linarith
    field_simp[bQ,(by linarith:r-1≠0)];ring
   rw[ϭ];exact ý (by linarith[ka tc K]) (by linarith)
  calc∑p∈F,(if(p:ℕ)≤Y then(0:ℝ)else((p:ℕ):ℝ)^(-σ))≤∑p∈(Ô Y (2^K*Y)).filter Õ,(p:ℝ)^(-σ):=z_
  _≤∑p∈(É K).biUnion (fun j=>(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ),(p:ℝ)^(-σ):=Ð e6 (fun _ _ _=>Ó (È _) _)
  _≤∑j∈É K,∑p∈(Ô (2^j*Y) (2^(j+1)*Y)).filter Õ,(p:ℝ)^(-σ):=dx (fun _=>Ó (È _) _)
  _≤∑j∈É K,(4/(Ä 1*Real.log (Y:ℝ)))*r^j:=Í M6
  _=(4/(Ä 1*Real.log (Y:ℝ)))*∑j∈É K,r^j:=(Ü _ _ _).symm
  _≤(4/(Ä 1*Real.log (Y:ℝ)))*(1/(1-r)):=Ç xs (by positivity)
  _≤(4/(Ä 1*Real.log (Y:ℝ)))*(1/((1/4:ℝ)/Real.log (Y:ℝ))):=Ç (ï (by positivity) ym) (by positivity)
  _=16/Ä 1:=by field_simp[d8.ne',(ö 1).ne'];ring
  _≤20:=by
   have he:(2:ℝ)≤Ä 1:=by linarith[æ (1:ℝ)]
   rw[ĩ (ö 1)];linarith
 exact rp (fun p=>by split_ifs<;>positivity) sh
lemma fb{w:ℂ}(hw:‖w‖≤1/2):Ä (w.re-‖w‖^2)≤‖(1-w)⁻¹‖:=by
 have Fq:1-w≠0:=by intro h;have:w=1:=(pZ.mp h).symm;rw[this,dT]at hw;linarith
 have f7:‖1-w‖^2=1-2*w.re+‖w‖^2:=by rw[Ϧ,ū,Ϧ,ū];simp only[fH,fJ,fI,ja,Bs,neg_mul,RJ,neg_neg];ring
 have pr:‖1-w‖^2≤Ä (-2*w.re+‖w‖^2):=by rw[f7];linarith[æ (-2*w.re+‖w‖^2)]
 have kE:‖1-w‖≤Ä (-w.re+‖w‖^2/2):=by have h1:=ck pr;rw[fO (ô _),cl,←Real.exp_mul]at h1;convert h1 using 2;ring
 have uz:‖1-w‖≤Ä (-(w.re-‖w‖^2)):=kE.trans (Ő.mpr (by nlinarith[ĝ ‖w‖]));rw[eU];have Ak:Ä (w.re-‖w‖^2)=(Ä (-(w.re-‖w‖^2)))⁻¹:=by rw[d4,yu]
 rw[Ak];exact iE (norm_pos_iff.mpr Fq) uz
lemma fa{w:ℂ}(hw:‖w‖≤1/2):‖(1-w)⁻¹‖≤Ä (w.re+2*‖w‖^2):=by
 have LK:w.re≤1/2:=(aT w).trans hw;have Dg:-(1/2:ℝ)≤w.re:=by linarith[(b4.mp ((ĭ w).trans hw)).1]
 have jO:0<1-w.re:=by linarith
 have tj:(1:ℝ)≤(1+w.re+2*w.re^2)*(1-w.re):=by
  have:(1+w.re+2*w.re^2)*(1-w.re)-1=w.re^2*(1-2*w.re):=by ring
  nlinarith[ĝ w.re]
 have pr:1≤Ä (w.re+2*w.re^2)*(1-w.re):=by have h1:=æ (w.re+2*w.re^2);nlinarith
 have Fr:Ä (-(w.re+2*‖w‖^2))≤‖1-w‖:=by
  have LJ:w.re^2≤‖w‖^2:=by rw[←lG w.re];exact Þ (ź _) (ĭ w) 2
  have h1:Ä (-(w.re+2*‖w‖^2))≤Ä (-(w.re+2*w.re^2)):=Ő.mpr (by linarith);have h2:Ä (-(w.re+2*w.re^2))≤1-w.re:=by rw[d4,inv_le_comm₀ (ö _) jO,inv_le_iff_one_le_mul₀' jO];linarith
  have h3:1-w.re≤‖1-w‖:=by
   have:(1-w).re=1-w.re:=by simp
   rw[←this];exact aT _
  exact h1.trans (h2.trans h3)
 rw[eU];have:=iE (ö _) Fr;rwa[d4,yu]at this
lemma ei:∑' p:ß,((p:ℕ):ℝ)^(-2:ℝ)≤2:=by
 refine rp (fun _=>Ó (È _) _) fun F=>?_;let M:ℕ:=F.sup (fun p=>(p:ℕ))+2;have pm:∑p∈F,((p:ℕ):ℝ)^(-2:ℝ)=∑n∈F.image (fun p:ß=>(p:ℕ)),(n:ℝ)^(-2:ℝ):=by symm;exact Ĭ (f:=fun n:ℕ=>(n:ℝ)^(-2:ℝ)) (fun _ _ _ _ h=>Subtype.ext h)
 rw[pm];have ņ:F.image (fun p:ß=>(p:ℕ))⊆À 2 M:=by intro n hn;rcases ù.mp hn with⟨p,hp,rfl⟩;exact Ã.mpr ⟨p.prop.two_le,Ĉ (eA (f:=fun p:ß=>(p:ℕ)) hp) (by omega)⟩
 calc∑n∈F.image (fun p:ß=>(p:ℕ)),(n:ℝ)^(-2:ℝ)≤∑n∈À 2 M,(n:ℝ)^(-2:ℝ):=Ð ņ (fun _ _ _=>Ó (È _) _)
 _≤∑n∈À 2 M,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
  refine Í fun n hn=>?_;rw[Ã]at hn;have gm:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
  have k8:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
  have iv:(n:ℝ)^(-2:ℝ)=1/(n:ℝ)^2:=by rw[ü k8.le,show(2:ℝ)=((2:ℕ):ℝ)by norm_num,Đ,Ť]
  rw[iv];have dg:1/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ)):=by
   have hs:(n:ℝ)-((n-1:ℕ):ℝ)=1:=by rw[ſ (by omega:1≤n)];norm_num
   field_simp[gm.ne',k8.ne'];linarith
  rw[dg];exact ï (by positivity) (by nlinarith[show((n-1:ℕ):ℝ)≤(n:ℝ)by exact_mod_cast pM n 1])
 _=1-1/(M:ℝ):=by
  have jH:∀K:ℕ,2≤K→∑n∈À 2 K,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))=1-1/(K:ℝ):=by
   intro K hK;induction K,hK using Ś with
   |base=>simp
   |succ m hm ih=>
    have cv:À 2 (m+1)=insert (m+1) (À 2 m):=by ext k;simp only[Ã,Ć];omega
    rw[cv,û (by simp),ih];simp only[gx];ring
  exact jH M (by omega)
 _≤2:=by linarith[show(0:ℝ)≤1/(M:ℝ)by positivity]
lemma b2{f:ℕ→*₀ ℂ}{σ:ℝ}(fj:1<σ)(mf:∀n:ℕ,1≤n→‖f n‖≤(n:ℝ)^(-σ)):Ä ((∑' p:ß,(f p).re)-2)≤‖∑' n:ℕ,f n‖∧‖∑' n:ℕ,f n‖≤Ä ((∑' p:ß,(f p).re)+4):=by
 have o7:ê (fun n=>‖f n‖):=by
  have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
  refine h1.of_nonneg_of_le (fun _=>ô _) fun n=>?_;by_cases hn:n=0;·subst hn;simp[lJ,gd (by linarith:-σ≠0)]
  ·exact mf n (by omega)
 have Em:=ar o7;have qM:∀p:ß,‖f p‖≤1/2:=by
  intro p;have qv:(2:ℝ)≤(p:ℕ):=by exact_mod_cast p.prop.two_le
  calc‖f p‖≤((p:ℕ):ℝ)^(-σ):=mf p p.prop.one_le
  _≤(2:ℝ)^(-σ):=ÿ (by norm_num) qv (by linarith)
  _≤(2:ℝ)^(-1:ℝ):=Ø (by norm_num) (by linarith)
  _=1/2:=by rw[Ļ,Ť]
 have kB:∀N:ℕ,Ä ((∑p∈N.primesBelow,(f p).re)-2)≤‖∏p∈N.primesBelow,(1-f p)⁻¹‖∧‖∏p∈N.primesBelow,(1-f p)⁻¹‖≤Ä ((∑p∈N.primesBelow,(f p).re)+4):=by
  intro N;rw[l6];have Kq:∑p∈N.primesBelow,‖f p‖^2≤2:=by
   have ņ:∑p∈N.primesBelow,‖f p‖^2≤∑p∈N.primesBelow,((p:ℕ):ℝ)^(-2:ℝ):=by
    refine Í fun p hp=>?_;have iU:=Ż hp;have h1:‖f p‖≤(p:ℝ)^(-1:ℝ):=(mf p iU.one_le).trans (Ø (by exact_mod_cast iU.one_le) (by linarith));have h2:((p:ℝ)^(-1:ℝ))^2=(p:ℝ)^(-2:ℝ):=by rw[←Đ,←ė (È _)];norm_num
    rw[←h2];exact Þ (ô _) h1 2
   have xl:∑p∈N.primesBelow,((p:ℕ):ℝ)^(-2:ℝ)≤∑' p:ß,((p:ℕ):ℝ)^(-2:ℝ):=by
    let S:ĥ ß:=N.primesBelow.attach.map ⟨fun p=>⟨p.1,Ż p.2⟩,fun _ _ h=>Subtype.ext (by injection h)⟩;have Eo:∑p∈S,((p:ℕ):ℝ)^(-2:ℝ)=∑p∈N.primesBelow,((p:ℕ):ℝ)^(-2:ℝ):=by rw[rv];exact sT N.primesBelow (fun p=>((p:ℕ):ℝ)^(-2:ℝ))
    rw[←Eo];exact iF S (fun _ _=>Ó (È _) _) (Ŷ (by norm_num))
   exact ņ.trans (xl.trans ei)
  constructor
  ·calc Ä ((∑p∈N.primesBelow,(f p).re)-2)≤Ä (∑p∈N.primesBelow,((f p).re-‖f p‖^2)):=by rw[aK];exact Ő.mpr (by linarith)
   _=∏p∈N.primesBelow,Ä ((f p).re-‖f p‖^2):=rq _ _
   _≤∏p∈N.primesBelow,‖(1-f p)⁻¹‖:=prod_le_prod (fun _ _=>(ö _).le) fun p hp=>fb (qM ⟨p,Ż hp⟩)
  ·calc∏p∈N.primesBelow,‖(1-f p)⁻¹‖≤∏p∈N.primesBelow,Ä ((f p).re+2*‖f p‖^2):=prod_le_prod (fun _ _=>ô _) fun p hp=>fa (qM ⟨p,Ż hp⟩)
   _=Ä (∑p∈N.primesBelow,((f p).re+2*‖f p‖^2)):=(rq _ _).symm
   _≤Ä ((∑p∈N.primesBelow,(f p).re)+4):=by rw[ā,←Ü];exact Ő.mpr (by linarith)
 have qh:ab (fun N:ℕ=>∑p∈N.primesBelow,(f p).re) ϙ (𝓝 (∑' p:ß,(f p).re)):=by
  have v_:ê (fun n:ℕ=>if n.Prime then(f n).re else 0):=by
   have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
   refine h1.of_norm_bounded fun n=>?_;by_cases hn:n.Prime;·rw[ĉ hn,Ω];exact(ĭ _).trans (mf n hn.one_le)
   ·rw[ø hn,jA];exact Ó (È _) _
  have mY:∑' p:ß,(f p).re=∑' n:ℕ,if n.Prime then(f n).re else 0:=by have ņ:=tsum_subtype_eq_of_support_subset (f:=fun n:ℕ=>if n.Prime then(f n).re else 0) (s:={n:ℕ|n.Prime}) (fun n hn=>by simp only[SC,Su,ite_eq_right_iff,not_forall]at hn;exact hn.1);rw[←ņ];refine j_ fun p=>(ĉ p.prop).symm
  rw[mY];have ht:=v_.hasSum.tendsto_sum_nat;refine ht.congr fun N=>?_;rw[←ë];rfl
 have mZ:=Em.norm;constructor;·exact aw (vc.continuousAt.tendsto.comp (qh.sub (an (x:=(2:ℝ))))) mZ (Ú fun N=>(kB N).1)
 ·exact aw mZ (vc.continuousAt.tendsto.comp (qh.add (an (x:=(4:ℝ))))) (Ú fun N=>(kB N).2)
lemma dd{σ:ℝ}(fj:1<σ):Real.log (1/(σ-1))-4≤∑' p:ß,((p:ℕ):ℝ)^(-σ):=by
 let f:ℕ→*₀ ℂ:={
  toFun:=fun n=>if n=0 then 0 else(((n:ℝ)^(-σ):ℝ):ℂ),map_zero':=by simp
  map_one':=by simp
  map_mul':=fun a b=>by
   by_cases ha:a=0;·simp[ha]
   by_cases hb:b=0;·simp[hb]
   rw[ø (c9 ha hb),ø ha,ø hb];rw[Ŕ,ϡ (È a) (È b),Ů]};have mf:∀n:ℕ,1≤n→‖f n‖≤(n:ℝ)^(-σ):=by intro n hn;dsimp[f];rw[ø (by omega),á,ã (Ó (È _) _)]
 have Of:=(b2 fj mf).2;have kz:(fun p:ß=>(f p).re)=fun p:ß=>((p:ℕ):ℝ)^(-σ):=by ext p;dsimp[f];rw[ø p.prop.ne_zero,Ϝ]
 rw[kz]at Of;have vH:1/(σ-1)≤‖∑' n:ℕ,f n‖:=by
  have g7:ê (fun n:ℕ=>if n=0 then(0:ℝ)else(n:ℝ)^(-σ)):=by
   have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
   refine h1.congr fun n=>?_;by_cases hn:n=0;·subst hn;simp[gd (by linarith:-σ≠0)]
   ·rw[ø hn]
  have ns:∑' n:ℕ,f n=((∑' n:ℕ,if n=0 then(0:ℝ)else(n:ℝ)^(-σ):ℝ):ℂ):=by rw[Complex.ofReal_tsum];refine j_ fun n=>?_;dsimp[f];split_ifs<;>simp
  rw[ns,á,ã (Bt fun n=>by split_ifs<;>positivity)];have e6:∀N:ℕ,(1-((N+1:ℕ):ℝ)^(1-σ))/(σ-1)≤∑n∈É (N+1),if n=0 then(0:ℝ)else(n:ℝ)^(-σ):=by
   intro N;have h1:∑n∈É (N+1),(if n=0 then(0:ℝ)else(n:ℝ)^(-σ))=∑n∈À 1 N,(n:ℝ)^(-σ):=by
    rw[dN,ĉ rfl,ϓ];refine υ (fun k _=>k+1) ?_ ?_ ?_ ?_;·intro k hk;rw[ð]at hk;rw[Ã];omega
    ·intro k1 _ k2 _ h;omega
    ·intro n hn;rw[Ã]at hn;exact⟨n-1,ð.mpr (by omega),by omega⟩
    ·intro k _;rw[ø (by omega)]
   rw[h1];have cy:∀n∈À 1 N,(((n:ℝ)^(1-σ)-((n+1:ℕ):ℝ)^(1-σ))/(σ-1))≤(n:ℝ)^(-σ):=by
    intro n hn;rw[Ã]at hn;have ak:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
    have j5:∀x∈å (n:ℝ) ((n+1:ℕ):ℝ),è (fun t:ℝ=>-(t^(1-σ))/(σ-1)) (x^(-σ)) x:=by
     intro x hx;have Γ:0<x:=by rw[Ē (by push_cast;linarith)]at hx;exact ä ak hx.1
     have sI:=(gf (p:=1-σ) (Or.inl Γ.ne')).neg.div_const (σ-1);have lf:-((1-σ)*x^(1-σ-1))/(σ-1)=x^(-σ):=by
      rw[show 1-σ-1=-σ by ring];have bQ:σ-1≠0:=by linarith
      field_simp[bQ];ring
     exact lf▸sI
    have pl:Ĵ (fun x:ℝ=>x^(-σ)) î (n:ℝ) ((n+1:ℕ):ℝ):=by refine ı ?_;intro x hx;rw[Ē (by push_cast;linarith)]at hx;exact(cb x (-σ) (Or.inl (ä ak hx.1).ne')).continuousWithinAt
    have tz:=Ď j5 pl;have tu:∫x in(n:ℝ)..((n+1:ℕ):ℝ),x^(-σ)≤∫_x in(n:ℝ)..((n+1:ℕ):ℝ),(n:ℝ)^(-σ):=ax (by push_cast;linarith) pl ţ fun x hx=>ÿ ak hx.1 (by linarith);rw[Ņ,γ]at tu;have ph:((n+1:ℕ):ℝ)-(n:ℝ)=1:=by push_cast;ring
    rw[ph,Ċ,tz]at tu;have md:-(((n+1:ℕ):ℝ)^(1-σ))/(σ-1)- -((n:ℝ)^(1-σ))/(σ-1)=((n:ℝ)^(1-σ)-((n+1:ℕ):ℝ)^(1-σ))/(σ-1):=by ring
    linarith
   have jH:∀K:ℕ,∑n∈À 1 K,(((n:ℝ)^(1-σ)-((n+1:ℕ):ℝ)^(1-σ))/(σ-1))=(1-((K+1:ℕ):ℝ)^(1-σ))/(σ-1):=by
    intro K;induction K with
    |zero=>simp
    |succ m ih=>
     have cv:À 1 (m+1)=insert (m+1) (À 1 m):=by ext k;simp only[Ã,Ć];omega
     rw[cv,û (by simp),ih];ring
   calc(1-((N+1:ℕ):ℝ)^(1-σ))/(σ-1)=∑n∈À 1 N,(((n:ℝ)^(1-σ)-((n+1:ℕ):ℝ)^(1-σ))/(σ-1)):=(jH N).symm
   _≤∑n∈À 1 N,(n:ℝ)^(-σ):=Í cy
  have rf:ab (fun N:ℕ=>(1-((N+1:ℕ):ℝ)^(1-σ))/(σ-1)) ϙ (𝓝 (1/(σ-1))):=by
   have h0:ab (fun N:ℕ=>((N+1:ℕ):ℝ)^(1-σ)) ϙ (𝓝 0):=by have Ll:ab (fun N:ℕ=>((N+1:ℕ):ℝ)) ϙ ϙ:=cF.comp (ai 1);exact(j' (by linarith:0<σ-1)).comp Ll|>.congr fun N=>by simp[show-(σ-1)=1-σ by ring]
   simpa using((an (x:=(1:ℝ))).sub h0).div_const (σ-1)
  have qk:ab (fun N:ℕ=>∑n∈É (N+1),if n=0 then(0:ℝ)else(n:ℝ)^(-σ)) ϙ (𝓝 (∑' n:ℕ,if n=0 then(0:ℝ)else(n:ℝ)^(-σ))):=g7.hasSum.tendsto_sum_nat.comp (ai 1);exact aw rf qk (Ú e6)
 have eg:=é (by positivity:0<1/(σ-1)) (vH.trans Of);rw[ķ]at eg;linarith
lemma gN{af aW:ℕ→*₀ ℂ}{σ:ℝ}(fj:1<σ)(nv:∀n:ℕ,1≤n→‖af n‖≤(n:ℝ)^(-σ))(nu:∀n:ℕ,1≤n→‖aW n‖≤(n:ℝ)^(-σ)):‖∑' n:ℕ,af n‖≤‖∑' n:ℕ,aW n‖*Ä (∑' p:ß,2*‖af p-aW p‖):=by
 have GR:ê (fun n=>‖af n‖):=by
  have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
  refine h1.of_nonneg_of_le (fun _=>ô _) fun n=>?_;by_cases hn:n=0;·subst hn;simp[lJ,gd (by linarith:-σ≠0)]
  ·exact nv n (by omega)
 have s':ê (fun n=>‖aW n‖):=by
  have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
  refine h1.of_nonneg_of_le (fun _=>ô _) fun n=>?_;by_cases hn:n=0;·subst hn;simp[lJ,gd (by linarith:-σ≠0)]
  ·exact nu n (by omega)
 have B_:=ar GR;have Er:=ar s';have lg:ê (fun p:ß=>2*‖af p-aW p‖):=by refine((Ŷ fj).mul_left 4).of_nonneg_of_le (fun _=>by positivity) fun p=>?_;have gJ:‖af p-aW p‖≤‖af p‖+‖aW p‖:=bA _ _;have h1:=nv p p.prop.one_le;have h2:=nu p p.prop.one_le;linarith
 have sh:∀N:ℕ,‖∏p∈N.primesBelow,(1-af p)⁻¹‖≤‖∏p∈N.primesBelow,(1-aW p)⁻¹‖*Ä (∑' p:ß,2*‖af p-aW p‖):=by
  intro N;have Ij:∀p∈N.primesBelow,‖af p‖≤1/2:=by
   intro p hp;have iU:=Ż hp;calc‖af p‖≤(p:ℝ)^(-σ):=nv p iU.one_le
   _≤(2:ℝ)^(-σ):=ÿ (by norm_num) (by exact_mod_cast iU.two_le) (by linarith)
   _≤(2:ℝ)^(-1:ℝ):=Ø (by norm_num) (by linarith)
   _=1/2:=by rw[Ļ,Ť]
  have DN:∀p∈N.primesBelow,1-af p≠0:=by intro p hp h;have h1:af p=1:=(pZ.mp h).symm;have Qr:=Ij p hp;rw[h1,dT]at Qr;linarith
  have L3:∀p∈N.primesBelow,1-aW p≠0:=by
   intro p hp h;have iU:=Ż hp;have NK:aW p=1:=(pZ.mp h).symm;have h1:‖aW p‖≤1/2:=by
    calc‖aW p‖≤(p:ℝ)^(-σ):=nu p iU.one_le
    _≤(2:ℝ)^(-σ):=ÿ (by norm_num) (by exact_mod_cast iU.two_le) (by linarith)
    _≤(2:ℝ)^(-1:ℝ):=Ø (by norm_num) (by linarith)
    _=1/2:=by rw[Ļ,Ť]
   rw[NK,dT]at h1;linarith
  have cu:∏p∈N.primesBelow,(1-af p)⁻¹=(∏p∈N.primesBelow,(1-aW p)⁻¹)*∏p∈N.primesBelow,((1-aW p)*(1-af p)⁻¹):=by rw[←gZ];refine ϝ rfl fun p hp=>?_;rw[←ř,Gb (L3 p hp),Ċ]
  rw[cu,ç];refine Ç ?_ (ô _);rw[l6];have cy:∀p∈N.primesBelow,‖(1-aW p)*(1-af p)⁻¹‖≤Ä (2*‖af p-aW p‖):=by
   intro p hp;have Qm:(1-aW p)*(1-af p)⁻¹=1+(af p-aW p)*(1-af p)⁻¹:=by field_simp[DN p hp];ring
   rw[Qm];have sH:1/2≤‖1-af p‖:=by have gJ:=norm_sub_norm_le (1:ℂ) (af p);rw[dT]at gJ;linarith[Ij p hp]
   have nf:‖(1-af p)⁻¹‖≤2:=by rw[eU];have:=iE (by norm_num:(0:ℝ)<1/2) sH;linarith
   calc‖1+(af p-aW p)*(1-af p)⁻¹‖≤‖(1:ℂ)‖+‖(af p-aW p)*(1-af p)⁻¹‖:=ŷ _ _
   _=1+‖af p-aW p‖*‖(1-af p)⁻¹‖:=by rw[dT,ç]
   _≤1+‖af p-aW p‖*2:=by gcongr
   _=2*‖af p-aW p‖+1:=by ring
   _≤Ä (2*‖af p-aW p‖):=æ _
  calc∏p∈N.primesBelow,‖(1-aW p)*(1-af p)⁻¹‖≤∏p∈N.primesBelow,Ä (2*‖af p-aW p‖):=prod_le_prod (fun _ _=>ô _) cy
  _=Ä (∑p∈N.primesBelow,2*‖af p-aW p‖):=(rq _ _).symm
  _≤Ä (∑' p:ß,2*‖af p-aW p‖):=by
   apply Ő.mpr;let S:ĥ ß:=N.primesBelow.attach.map ⟨fun p=>⟨p.1,Ż p.2⟩,fun _ _ h=>Subtype.ext (by injection h)⟩;have Eo:∑p∈S,2*‖af p-aW p‖=∑p∈N.primesBelow,2*‖af p-aW p‖:=by rw[rv];exact sT N.primesBelow (fun p=>2*‖af p-aW p‖)
   rw[←Eo];exact iF S (fun _ _=>by positivity) lg
 exact aw B_.norm (Er.norm.mul_const _) (Ú sh)
lemma c4{u v w:ℂ}(hu:‖u‖=1)(hv:‖v‖=1)(hw:‖w‖=1):1-(v*ľ w).re≤2*(1-(u*ľ v).re)+2*(1-(u*ľ w).re):=by
 have h1:∀a b:ℂ,‖a‖=1→‖b‖=1→‖a-b‖^2=2*(1-(a*ľ b).re):=by
  intro a b ha hb;have f7:‖a-b‖^2=‖a‖^2+‖b‖^2-2*(a*ľ b).re:=by rw[Ϧ,Ϧ,Ϧ,ū,ū,ū];simp only[fH,fI,cq,Ĺ,Complex.conj_re,Complex.conj_im,RJ,sub_neg_eq_add];ring
  rw[f7,ha,hb];ring
 have gJ:‖v-w‖≤‖v-u‖+‖u-w‖:=by
  have:v-w=(v-u)+(u-w):=by ring
  rw[this];exact ŷ _ _
 have rS:‖v-w‖^2≤2*‖v-u‖^2+2*‖u-w‖^2:=by nlinarith[ĝ (‖v-u‖-‖u-w‖),ô (v-w),ô (v-u),ô (u-w)]
 have o6:‖v-u‖=‖u-v‖:=yt v u;rw[o6,h1 v w hv hw,h1 u v hu hv,h1 u w hu hw]at rS;linarith
lemma d5{X Y q q':ℕ}[Ž q][Ž q'][Ž (q*q')](QW:Y≤X){Q:ℝ}(Dm:(q:ℝ)≤Q)(zJ:(q':ℝ)≤Q){g:ℕ→ℂ}(hg:∀p,p.Prime→‖g p‖=1)(χ:Ò ℂ q)(t:ℝ)(tD:∑p∈(À 1 X).filter Õ,(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ)≤Q)(jF:Ò ℂ q')(t':ℝ)(xC:∑p∈(À 1 Y).filter Õ,(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*t'*Real.log (p:ℝ))).re)/(p:ℝ)≤Q):let ψ:Ò ℂ (q*q'):=ŉ (cr q q') χ*ľ (ŉ (cV q' q) jF);∑p∈(À 1 Y).filter Õ,(1-(ψ (p:Ñ (q*q'))*Æ (-Â*((t'-t:ℝ):ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)≤4*Q+2*Q^2:=by
 intro ψ;have rZ:0<q*q':=aV (q*q');have aI:∀p∈(À 1 Y).filter Õ,(1-(ψ (p:Ñ (q*q'))*Æ (-Â*((t'-t:ℝ):ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)≤(if p∣q*q' then(2:ℝ)else 2*(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)+2*(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)):=by
  intro p hp;have iU:=(Á.mp hp).2;have c6:(0:ℝ)<(p:ℝ):=by exact_mod_cast iU.pos
  have wP:(1:ℝ)≤(p:ℝ):=by exact_mod_cast iU.one_le
  by_cases jt:p∣q*q'
  ·rw[ĉ jt];have Dg:-1≤(ψ (p:Ñ (q*q'))*Æ (-Â*((t'-t:ℝ):ℂ)*Real.log (p:ℝ))).re:=by
    have er:‖ψ (p:Ñ (q*q'))*Æ (-Â*((t'-t:ℝ):ℂ)*Real.log (p:ℝ))‖≤1:=by
     rw[ç];have h2:‖Æ (-Â*((t'-t:ℝ):ℂ)*Real.log (p:ℝ))‖=1:=by rw[ř,←Ů];exact aH _
     rw[h2,ž];exact ñ ψ _
    linarith[(b4.mp ((ĭ _).trans er)).1]
   rw[ĩ c6];nlinarith
  ·rw[ø jt];have sp:Ā p (q*q'):=iU.coprime_iff_not_dvd.mpr jt;have EF:Ā p q:=sp.coprime_dvd_right (cr q q');have AL:Ā p q':=sp.coprime_dvd_right (cV q' q);have Lg:kf (p:Ñ q):=(œ p q).mpr EF;have GG:kf (p:Ñ q'):=(œ p q').mpr AL;have za:ψ (p:Ñ (q*q'))=χ (p:Ñ q)*ľ (jF (p:Ñ q')):=by
    change(ŉ (cr q q') χ (p:Ñ (q*q')))*ľ (ŉ (cV q' q) jF (p:Ñ (q*q')))=_;have oN:Kb (p:ℤ) (q*q':ℕ):=by exact_mod_cast sp
    have h1:ŉ (cr q q') χ (p:Ñ (q*q'))=χ (p:Ñ q):=by simpa using aL χ (cr q q') oN
    have h2:ŉ (cV q' q) jF (p:Ñ (q*q'))=jF (p:Ñ q'):=by simpa using aL jF (cV q' q) oN
    rw[h1,h2]
   let u:ℂ:=g p;let v:ℂ:=χ (p:Ñ q)*Æ (Â*(t:ℂ)*Real.log (p:ℝ));let w:ℂ:=jF (p:Ñ q')*Æ (Â*(t':ℂ)*Real.log (p:ℝ));have Lh:‖u‖=1:=hg p iU;have Lf:‖v‖=1:=by dsimp[v];rw[ç,Ũ χ Lg,ř,←Ů,fs,ž]
   have La:‖w‖=1:=by dsimp[w];rw[ç,Ũ jF GG,ř,←Ů,fs,ž]
   have th:=c4 Lh Lf La;have o8:∀r:ℝ,ľ (Æ (Â*(r:ℂ)*Real.log (p:ℝ)))=Æ (-Â*(r:ℂ)*Real.log (p:ℝ)):=by intro r;rw[ř,←Ů,jV,Ů,ř]
   have PR:v*ľ w=ψ (p:Ñ (q*q'))*Æ (-Â*((t'-t:ℝ):ℂ)*Real.log (p:ℝ)):=by
    rw[za];dsimp[v,w];rw[ť (ó ℂ),←Ĺ,o8 t'];have g_:Æ (Â*(t:ℂ)*Real.log (p:ℝ))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))=Æ (-Â*((t'-t:ℝ):ℂ)*Real.log (p:ℝ)):=by rw[←Ř];congr 1;push_cast;ring
    calc χ (p:Ñ q)*Æ (Â*(t:ℂ)*Real.log (p:ℝ))*(ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ)))=χ (p:Ñ q)*ľ (jF (p:Ñ q'))*(Æ (Â*(t:ℂ)*Real.log (p:ℝ))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))):=by ring
    _=_:=by rw[g_]
   have Od:u*ľ v=g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ)):=by dsimp[u,v];rw[ť (ó ℂ),←Ĺ,o8 t];ring
   have PT:u*ľ w=g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ)):=by dsimp[u,w];rw[ť (ó ℂ),←Ĺ,o8 t'];ring
   rw[PR,Od,PT]at th;have eu:=ý th c6.le;linarith[show(2*(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))).re)+2*(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))).re))/(p:ℝ)=2*(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)+2*(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)by ring]
 have oW:∀p∈(À 1 X).filter Õ,0≤(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ):=by
  intro p hp;have iU:=(Á.mp hp).2;have er:‖g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))‖≤1:=by rw[ç,ç,hg p iU,Ċ,pL,ř,←Ů,aH,ž];exact ñ χ _
  exact fF (by linarith[(aT _).trans er]) (È _)
 have u9:∀p∈(À 1 Y).filter Õ,0≤(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))).re)/(p:ℝ):=by
  intro p hp;have iU:=(Á.mp hp).2;have er:‖g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))‖≤1:=by rw[ç,ç,hg p iU,Ċ,pL,ř,←Ů,aH,ž];exact ñ jF _
  exact fF (by linarith[(aT _).trans er]) (È _)
 have Iy:∑p∈(À 1 Y).filter Õ,(if p∣q*q' then(2:ℝ)else 0)≤2*Q^2:=by
  rw[←ë];have ņ:((À 1 Y).filter Õ).filter (fun p=>p∣q*q')⊆À 1 (q*q'):=by intro p hp;simp only[Á,Ã]at hp⊢;exact⟨hp.1.1.1,ē rZ hp.2⟩
  calc∑_p∈((À 1 Y).filter Õ).filter (fun p=>p∣q*q'),(2:ℝ)=((((À 1 Y).filter Õ).filter (fun p=>p∣q*q')).card:ℝ)*2:=by simp
  _≤((À 1 (q*q')).card:ℝ)*2:=Ë (by exact_mod_cast Ĝ ņ) (by norm_num)
  _=2*((q*q':ℕ):ℝ):=by rw[ŀ];simp[show q*q'+1-1=q*q' by omega];ring
  _≤2*Q^2:=by push_cast;nlinarith
 have BO:(À 1 Y).filter Õ⊆(À 1 X).filter Õ:=Finset.filter_subset_filter _ (fn QW);calc
 ∑p∈(À 1 Y).filter Õ,(1-(ψ (p:Ñ (q*q'))*Æ (-Â*((t'-t:ℝ):ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)≤∑p∈(À 1 Y).filter Õ,((if p∣q*q' then(2:ℝ)else 0)+2*(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)+2*(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)):=by
  refine Í fun p hp=>?_;have FO:=aI p hp;have Hs:=oW p (BO hp);have Hr:=u9 p hp;have Sk:0≤2*(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ):=by rw[u_];positivity
  have Sj:0≤2*(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))).re)/(p:ℝ):=by rw[u_];positivity
  by_cases hd:p∣q*q';·rw[ĉ hd]at FO⊢;linarith
  ·rw[ø hd]at FO⊢;linarith
 _=(∑p∈(À 1 Y).filter Õ,if p∣q*q' then(2:ℝ)else 0)+2*(∑p∈(À 1 Y).filter Õ,(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ))+2*(∑p∈(À 1 Y).filter Õ,(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*(t':ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)):=by
  rw[ā,ā,Ü,Ü];congr 1;congr 1;·refine Å rfl fun p _=>by ring
  ·refine Å rfl fun p _=>by ring
 _≤2*Q^2+2*Q+2*Q:=by have h1:∑p∈(À 1 Y).filter Õ,(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*(t:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)≤Q:=(Ð BO (fun p hp _=>oW p hp)).trans tD;linarith
 _=4*Q+2*Q^2:=by ring
lemma cS{ũ Y:ℕ}[Ž ũ](hY:3≤Y)(ψ:Ò ℂ ũ){T D:ℝ}(mT:∑p∈(À 1 Y).filter Õ,(1-(ψ (p:Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ)≤D):let σ:ℝ:=1+1/Real.log (Y:ℝ);Ä (-(D+50))*Real.log (Y:ℝ)≤‖∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ ũ)*((n:ℂ)^(-(σ+Â*T)))‖:=by
 intro σ;have oG:(1:ℝ)≤Real.log (Y:ℝ):=by
  have h3:Ä 1≤(Y:ℝ):=by linarith[Š,show(3:ℝ)≤(Y:ℝ)by exact_mod_cast hY]
  have:=é (ö 1) h3;rwa[ķ]at this
 have fj:1<σ:=by dsimp[σ];linarith[show(0:ℝ)<1/Real.log (Y:ℝ)by positivity]
 let Bk:ℕ→*₀ ℂ:={
  toFun:=fun n=>if n=0 then 0 else ψ (n:Ñ ũ)*((n:ℂ)^(-(σ+Â*T))),map_zero':=by simp
  map_one':=by simp
  map_mul':=fun a b=>by
   by_cases ha:a=0;·simp[ha]
   by_cases hb:b=0;·simp[hb]
   rw[ø (c9 ha hb),ø ha,ø hb];rw[Ŕ,Ŕ,ť,←ĕ a,←ĕ b,lT (È a) (È b)];ring};have po:∀n:ℕ,1≤n→‖Bk n‖≤(n:ℝ)^(-σ):=by intro n hn;dsimp[Bk];rw[ø (by omega),ç,aU hn];exact ļ (Ó (È _) _) (ñ ψ _)
 have En:=(b2 fj po).1;have kv:ê (fun p:ß=>((p:ℕ):ℝ)^(-σ)):=Ŷ fj;have o7:ê (fun p:ß=>(Bk p).re):=kv.of_norm_bounded fun p=>by rw[Ω];exact(ĭ _).trans (po p p.prop.one_le)
 let S:ĥ ß:=((À 1 Y).filter Õ).attach.map ⟨fun p=>⟨p.1,(Á.mp p.2).2⟩,fun _ _ h=>Subtype.ext (by injection h)⟩;have fy:∑' p:ß,(((p:ℕ):ℝ)^(-σ)-(Bk p).re)≤D+40:=by
  have lg:ê (fun p:ß=>((p:ℕ):ℝ)^(-σ)-(Bk p).re):=kv.sub o7;have ox:ê (fun p:ß=>if(p:ℕ)≤Y then(0:ℝ)else 2*((p:ℕ):ℝ)^(-σ)):=(kv.mul_left 2).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun p=>by
   split_ifs;·positivity
   ·exact ň);have jK:∀p:ß,p∉S→(if(p:ℕ)≤Y then(1-(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re)/((p:ℕ):ℝ)else 0)=0:=by
   intro p hp;by_cases al:(p:ℕ)≤Y;·exfalso;apply hp;simp only[S,ŵ,co,h7];exact⟨⟨(p:ℕ),Á.mpr ⟨Ã.mpr ⟨p.prop.one_le,al⟩,p.prop⟩⟩,rfl⟩
   ·exact ø al
  have oJ:ê (fun p:ß=>if(p:ℕ)≤Y then(1-(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re)/((p:ℕ):ℝ)else 0):=sK jK;have Dp:∀p:ß,((p:ℕ):ℝ)^(-σ)-(Bk p).re≤(if(p:ℕ)≤Y then(1-(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re)/((p:ℕ):ℝ)else 0)+(if(p:ℕ)≤Y then(0:ℝ)else 2*((p:ℕ):ℝ)^(-σ)):=by
   intro p;have c6:(0:ℝ)<((p:ℕ):ℝ):=by exact_mod_cast p.prop.pos
   have wP:(1:ℝ)≤((p:ℕ):ℝ):=by exact_mod_cast p.prop.one_le
   have xL:(((p:ℕ):ℂ)^(-(σ+Â*T)))=((((p:ℕ):ℝ)^(-σ):ℝ):ℂ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ)):=by rw[←ĕ,Ė (by exact_mod_cast c6.ne'),ύ c6.le,ů c6,dc,←Ř];congr 1;push_cast;ring
   have Im:(Bk p).re=((p:ℕ):ℝ)^(-σ)*(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re:=by
    dsimp[Bk];rw[ø p.prop.ne_zero,xL];have dn:ψ ((p:ℕ):Ñ ũ)*(((((p:ℕ):ℝ)^(-σ):ℝ):ℂ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ)))=((((p:ℕ):ℝ)^(-σ):ℝ):ℂ)*(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))):=by ring
    rw[dn,Complex.re_ofReal_mul]
   by_cases al:(p:ℕ)≤Y
   ·rw[ĉ al,ĉ al,ϓ,Im];have jj:0≤1-(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re:=by
     have er:‖ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))‖≤1:=by rw[ç,ř,←Ů,aH,ž];exact ñ ψ _
     linarith[(aT _).trans er]
    have jd:((p:ℕ):ℝ)^(-σ)≤1/((p:ℕ):ℝ):=by rw[Ť,←Ļ];exact Ø wP (by linarith)
    calc((p:ℕ):ℝ)^(-σ)-((p:ℕ):ℝ)^(-σ)*(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re=((p:ℕ):ℝ)^(-σ)*(1-(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re):=by ring
    _≤(1/((p:ℕ):ℝ))*(1-(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re):=Ë jd jj
    _=_:=by ring
   ·rw[ø al,ø al,dS];have h1:=(ĭ (Bk p)).trans (po p p.prop.one_le);linarith[(b4.mp h1).1]
  have ks:=ο Dp lg (oJ.add ox);rw[Sy oJ ox]at ks;have xr:∑' p:ß,(if(p:ℕ)≤Y then(1-(ψ ((p:ℕ):Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log ((p:ℕ):ℝ))).re)/((p:ℕ):ℝ)else 0)=∑p∈(À 1 Y).filter Õ,(1-(ψ (p:Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ):=by
   rw[lD (s:=S) jK];simp only[S,rv];trans∑p∈((À 1 Y).filter Õ).attach,(1-(ψ (p.1:Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log (p.1:ℝ))).re)/(p.1:ℝ);·refine Å rfl fun p _=>ĉ (Ã.mp (Á.mp p.2).1).2
   ·exact sT ((À 1 Y).filter Õ) (fun p:ℕ=>(1-(ψ (p:Ñ ũ)*Æ (-Â*(T:ℂ)*Real.log (p:ℝ))).re)/(p:ℝ))
  have v6:∑' p:ß,(if(p:ℕ)≤Y then(0:ℝ)else 2*((p:ℕ):ℝ)^(-σ))≤40:=by
   have m6:(fun p:ß=>if(p:ℕ)≤Y then(0:ℝ)else 2*((p:ℕ):ℝ)^(-σ))=fun p:ß=>2*(if(p:ℕ)≤Y then(0:ℝ)else((p:ℕ):ℝ)^(-σ)):=by ext p;split_ifs<;>ring
   rw[m6,au];linarith[aO hY]
  linarith[ks,xr,mT,v6]
 have ub:=dd fj;have sH:1/(σ-1)=Real.log (Y:ℝ):=by dsimp[σ];rw[Ū,gt]
 rw[sH]at ub;rw[Sx kv o7]at fy;have kL:Ä (-(D+50))*Real.log (Y:ℝ)=Ä (Real.log (Real.log (Y:ℝ))-(D+50)):=by rw[eT,ϻ,Ϻ (by linarith),Ľ]
 rw[kL];exact(Ő.mpr (by linarith)).trans En
lemma fu(Q δ:ℝ)(hQ:1≤Q)(kr:0<δ)(Gl:δ≤1/2):∃Bo:ℝ,max Q 100≤Bo∧∀(X:ℕ),Bo≤(X:ℝ)→∀(g:ℕ→ℂ),(∀p,p.Prime→‖g p‖=1)→∀(q:ℕ)(χ:Ò ℂ q)(t:ℝ),1≤q→(q:ℝ)≤Q→|t|≤Q*(X:ℝ)→∑p∈(À 1 X).filter Õ,(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ)≤Q→∀(q':ℕ)(jF:Ò ℂ q')(t':ℝ),1≤q'→(q':ℝ)≤Q→|t'|≤Q*(⌊(X:ℝ)^δ⌋₊:ℝ)→∑p∈(À 1 ⌊(X:ℝ)^δ⌋₊).filter Õ,(1-(g p*ľ (jF (p:Ñ q'))*Æ (-Â*t'*Real.log (p:ℝ))).re)/(p:ℝ)≤Q→|t|≤2*Q*(X:ℝ)^δ:=by
 let cQ:ℝ:=Ä (-(4*Q+2*Q^2+50));have AT:0<cQ:=ö _;let K:ℕ:=max 3 ⌈16/(cQ*δ)⌉₊;have O_:3≤K:=Ě _ _;have Jv:16/(cQ*δ)≤(K:ℝ):=(Υ _).trans (by exact_mod_cast ę 3 _);let aM:ℕ:=⌊Q^2⌋₊;have E':∀ũ∈À 1 aM,∃Ps Pq:ℝ,1≤Pq∧0≤Ps∧∀(ψ:Ò ℂ ũ)(σ T:ℝ),1<σ→Pq≤|T|→‖∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ ũ)*((n:ℂ)^(-(σ+Â*T)))‖≤(2/(K:ℝ))*Real.log |T|+Ps:=by intro ũ Dk;have:Ž ũ:=⟨by have:=(Ã.mp Dk).1;omega⟩;have LV:∀ψ:Ò ℂ ũ,∃C sJ:ℝ,1≤ sJ∧0≤C∧∀(σ T:ℝ),1<σ→sJ≤|T|→‖∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ ũ)*((n:ℂ)^(-(σ+Â*T)))‖≤(2/(K:ℝ))*Real.log |T|+C:=fun ψ=>eK ψ K O_;choose NU Pp Nh JE I5 using LV;refine⟨∑ψ:Ò ℂ ũ,NU ψ,max 1 (∑ψ:Ò ℂ ũ,Pp ψ),Ě _ _,ą (fun ψ _=>JE ψ),?_⟩;intro ψ σ T fj hT;have rj:Pp ψ≤|T|:=Ĉ (a_ (fun vm _=>by linarith[Nh vm]) (bZ ψ)) (Ĉ (ę _ _) hT);have KO:NU ψ≤∑vm:Ò ℂ ũ,NU vm:=a_ (fun vm _=>JE vm) (bZ ψ);exact(I5 ψ σ T fj rj).trans (by linarith)
 choose Cq Tq Q4 Pf M8 using E';let CL:ℝ:=∑ũ∈À 1 aM,if h:ũ∈À 1 aM then Cq ũ h else 0;let TL:ℝ:=max 10 (∑ũ∈À 1 aM,if h:ũ∈À 1 aM then Tq ũ h else 0);have NE:0≤CL:=ą fun ũ h=>by simp only[h,↓bI];exact Pf ũ h
 have x6:10≤TL:=Ě _ _;let Bo:ℝ:=max (max Q 100) (max ((TL+10)^(1/δ)) (Ä (100*(CL+Real.log (2*Q)+10)/(cQ*δ)+10/δ)));refine⟨Bo,Ě _ _,?_⟩;intro X hX g hg q χ t BV Dm Lo tD q' jF t' G' zJ zn xC;by_contra M7;push Not at M7;let Y:ℕ:=⌊(X:ℝ)^δ⌋₊;have Jb:100≤(X:ℝ):=Ĉ (ę _ _) (Ĉ (Ě _ _) hX);have bk:(0:ℝ)<(X:ℝ):=by linarith
 have x1:(1:ℝ)≤(X:ℝ):=by linarith
 have tL:TL+10≤(X:ℝ)^δ:=by
  have h1:(TL+10)^(1/δ)≤(X:ℝ):=Ĉ (Ě _ _) (Ĉ (ę _ _) hX);have AY:0<TL+10:=by linarith
  calc TL+10=((TL+10)^(1/δ))^δ:=by rw[←ė AY.le,FA kr.ne',Ξ]
  _≤(X:ℝ)^δ:=Ğ (by positivity) h1 kr.le
 have x0:3≤Y:=aS (by norm_num;linarith[tL,x6]);have sC:(1/2:ℝ)*(X:ℝ)^δ≤(Y:ℝ):=by linarith[ϖ ((X:ℝ)^δ)]
 have Cc:(Y:ℝ)≤(X:ℝ)^δ:=ŋ (by positivity);have tK:Y≤X:=by have h1:(X:ℝ)^δ≤(X:ℝ):=(Ø x1 (by linarith)).trans_eq (Ξ _);exact_mod_cast Cc.trans h1
 let T:ℝ:=t'-t;have Je:(X:ℝ)^δ≤|T|:=by
  have v8:|t'|≤Q*(X:ℝ)^δ:=zn.trans (Ç Cc (by linarith));have gJ:=abs_sub_abs_le_abs_sub t t';have o6:|t-t'|=|T|:=by dsimp[T];rw[gS]
  rw[o6]at gJ;have A3:(X:ℝ)^δ≤Q*(X:ℝ)^δ:=kV (by positivity) hQ;linarith
 have Jd:|T|≤2*Q*(X:ℝ):=by
  have v8:|t'|≤Q*(X:ℝ):=zn.trans (Ç (by exact_mod_cast tK) (by linarith));dsimp[T];calc|t'-t|≤|t'|+|t|:=yw _ _
  _≤Q*(X:ℝ)+Q*(X:ℝ):=bK v8 Lo
  _=2*Q*(X:ℝ):=by ring
 let ũ:ℕ:=q*q';have zC:1≤ũ:=bY (by omega) (by omega);have uo:ũ≤aM:=by
  refine aS ?_;have:(ũ:ℝ)=(q:ℝ)*(q':ℝ):=by dsimp[ũ];push_cast;rfl
  rw[this];nlinarith
 have bG:ũ∈À 1 aM:=Ã.mpr ⟨zC,uo⟩;have:Ž ũ:=⟨by omega⟩;have:Ž q:=⟨by omega⟩;have:Ž q':=⟨by omega⟩;let ψ:Ò ℂ ũ:=ŉ (cr q q') χ*ľ (ŉ (cV q' q) jF);have mT:=d5 tK Dm zJ hg χ t tD jF t' xC;have Js:=cS x0 ψ mT;let σ:ℝ:=1+1/Real.log (Y:ℝ);have oG:(1:ℝ)≤Real.log (Y:ℝ):=by
  have h3:Ä 1≤(Y:ℝ):=by linarith[Š,show(3:ℝ)≤(Y:ℝ)by exact_mod_cast x0]
  have:=é (ö 1) h3;rwa[ķ]at this
 have fj:1<σ:=by dsimp[σ];linarith[show(0:ℝ)<1/Real.log (Y:ℝ)by positivity]
 have x4:Tq ũ bG≤|T|:=by
  have h1:Tq ũ bG≤∑q'∈À 1 aM,if h:q'∈À 1 aM then Tq q' h else 0:=by have:=a_ (f:=fun q'=>if h:q'∈À 1 aM then Tq q' h else 0) (fun q' Ha=>by simp only[Ha,↓bI];linarith[Q4 q' Ha]) bG;simpa only[bG,↓bI]using this
  have h2:Tq ũ bG≤TL:=h1.trans (ę _ _);linarith[tL,Je]
 have Jr:‖∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ ũ)*((n:ℂ)^(-(σ+Â*T)))‖≤(2/(K:ℝ))*Real.log |T|+CL:=by
  have h1:=M8 ũ bG ψ σ T fj x4;have NB:Cq ũ bG≤CL:=by have:=a_ (f:=fun q'=>if h:q'∈À 1 aM then Cq q' h else 0) (fun q' Ha=>by simp only[Ha,↓bI];exact Pf q' Ha) bG;simpa only[bG,↓bI]using this
  exact h1.trans (by linarith)
 have ϵ:100*(CL+Real.log (2*Q)+10)/(cQ*δ)+10/δ≤Real.log (X:ℝ):=by have h1:Ä (100*(CL+Real.log (2*Q)+10)/(cQ*δ)+10/δ)≤(X:ℝ):=Ĉ (ę _ _) (Ĉ (ę _ _) hX);have h2:=é (ö _) h1;rwa[ķ]at h2
 have xc:(δ/2)*Real.log (X:ℝ)≤Real.log (Y:ℝ):=by
  have h1:Real.log ((1/2:ℝ)*(X:ℝ)^δ)≤Real.log (Y:ℝ):=é (by positivity) sC;rw[bX (by norm_num) (by positivity),aR bk]at h1;have FW:-(1:ℝ)≤Real.log (1/2:ℝ):=by rw[Ť,Gf];linarith[k9]
  have Kh:10≤δ*Real.log (X:ℝ):=by
   have Pn:10/δ≤Real.log (X:ℝ):=by
    have:0≤100*(CL+Real.log (2*Q)+10)/(cQ*δ):=by have:0≤Real.log (2*Q):=Č (by linarith);positivity
    linarith
   rwa[ĩ kr,Ľ]at Pn
  linarith
 have xf:Real.log |T|≤Real.log (2*Q)+Real.log (X:ℝ):=by
  calc Real.log |T|≤Real.log (2*Q*(X:ℝ)):=é (by linarith) Jd
  _=Real.log (2*Q)+Real.log (X:ℝ):=bX (by positivity) bk.ne'
 have RA:2/(K:ℝ)≤(cQ*δ)/8:=by
  have Ju:(0:ℝ)<(K:ℝ):=by exact_mod_cast(by omega:0<K)
  rw[ĩ Ju];have h1:16≤(K:ℝ)*(cQ*δ):=(ĩ (by positivity)).mp Jv;linarith
 have uL:0≤Real.log (2*Q):=Č (by linarith);have xd:0≤Real.log (X:ℝ):=Č x1;have Bi:2/(K:ℝ)≤1:=by
  have Rf:(3:ℝ)≤(K:ℝ):=by exact_mod_cast O_
  rw[ό (by linarith)];linarith
 have IW:(cQ*δ/2)*Real.log (X:ℝ)≤(cQ*δ/8)*Real.log (X:ℝ)+Real.log (2*Q)+CL:=by
  have h1:(cQ*δ/2)*Real.log (X:ℝ)≤cQ*Real.log (Y:ℝ):=by have:=Ç xc AT.le;linarith
  have h2:(2/(K:ℝ))*Real.log |T|≤(cQ*δ/8)*Real.log (X:ℝ)+Real.log (2*Q):=by
   calc(2/(K:ℝ))*Real.log |T|≤(2/(K:ℝ))*(Real.log (2*Q)+Real.log (X:ℝ)):=Ç xf (by positivity)
   _=(2/(K:ℝ))*Real.log (2*Q)+(2/(K:ℝ))*Real.log (X:ℝ):=by ring
   _≤1*Real.log (2*Q)+(cQ*δ/8)*Real.log (X:ℝ):=by have ha:=Ë Bi uL;have hb:=Ë RA xd;linarith
   _=(cQ*δ/8)*Real.log (X:ℝ)+Real.log (2*Q):=by ring
  have Mn:cQ*Real.log (Y:ℝ)≤‖∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ ũ)*((n:ℂ)^(-(σ+Â*T)))‖:=Js;linarith[h1,Mn,Jr,h2]
 have IV:100*(CL+Real.log (2*Q)+10)≤(cQ*δ)*Real.log (X:ℝ):=by
  have h1:100*(CL+Real.log (2*Q)+10)/(cQ*δ)≤Real.log (X:ℝ):=by linarith[ϵ,show(0:ℝ)≤10/δ by positivity]
  rw[ĩ (by positivity)]at h1;linarith
 linarith
end
section
open Filter Finset Complex Real Classical
open scoped BigOperators
lemma fB{q:ℕ}[Ž q](χ:Ò ℂ q)(u:(Ñ q)ˣ):χ (u:Ñ q)≠0:=by
 intro h0;have h1:χ (u:Ñ q)*χ ((u⁻¹:(Ñ q)ˣ):Ñ q)=1:=by rw[←ť,←eC,lH,gT,l7]
 rw[h0,bC]at h1;exact zero_ne_one h1
lemma cd{q p:ℕ}[Ž q](χ:Ò ℂ q)(e5:χ.IsPrimitive)(hp:p.Prime)(ώ:p∣q):∃u:(Ñ q)ˣ,rn (Χ ώ) (Ñ (q/p)) (u:Ñ q)=1∧χ (u:Ñ q)≠1:=by
 have Ŗ:0<q:=aV q;have jb:0<q/p:=bs (ē Ŗ ώ) hp.pos;have:Ž (q/p):=⟨jb.ne'⟩;have zR:¬χ.FactorsThrough (q/p):=by intro Qq;have al:χ.conductor≤q/p:=Nat.sInf_le Qq;have bE:χ.conductor=q:=e5;have bD:q/p<q:=Nat.div_lt_self Ŗ hp.one_lt;omega
 by_contra Ou;push Not at Ou;apply zR;refine⟨Χ ώ,?_⟩;let φ:(Ñ q)ˣ→*(Ñ (q/p))ˣ:=p4 (Χ ώ);have jI:SD φ:=ZMod.unitsMap_surjective (Χ ώ);have sa:∀u:(Ñ q)ˣ,φ u=1→χ (u:Ñ q)=1:=by
  intro u hu;have h1:rn (Χ ώ) (Ñ (q/p)) (u:Ñ q)=1:=by have:=ŭ yy hu;simpa[φ,p4]using this
  exact Ou u h1
 let fU:(Ñ (q/p))ˣ→*ℂˣ:={
  toFun:=fun v=>let u:=(jI v).choose;Units.mk0 (χ (u:Ñ q)) (fB χ u),map_one':=by apply Units.ext;dsimp only[Cy,gT];exact sa _ (jI 1).choose_spec
  map_mul':=fun v1 v2=>by
   apply Units.ext;dsimp only[Cy,eC];let u1:=(jI v1).choose;let u2:=(jI v2).choose;let CD:=(jI (v1*v2)).choose;have Df:φ (CD*(u1*u2)⁻¹)=1:=by rw[ť,map_inv,ť,(jI (v1*v2)).choose_spec,(jI v1).choose_spec,(jI v2).choose_spec,lH]
   have rB:χ ((CD*(u1*u2)⁻¹:(Ñ q)ˣ):Ñ q)=1:=sa _ Df;have qg:CD=(CD*(u1*u2)⁻¹)*(u1*u2):=(Bx CD (u1*u2)).symm;have dn:(CD:Ñ q)=((CD*(u1*u2)⁻¹:(Ñ q)ˣ):Ñ q)*((u1:Ñ q)*(u2:Ñ q)):=by have:=ŭ yy qg;simpa[eC]using this
   rw[dn,ť,rB,Ċ,ť]};let Ϣ:Ò ℂ (q/p):=MulChar.ofUnitHom fU;refine⟨Ϣ,?_⟩;ext u;rw[y3];have AP:ZMod.cast (u:Ñ q)=(φ u:Ñ (q/p)):=by simp[φ,p4,ZMod.castHom_apply]
 rw[AP];have vB:Ϣ (φ u:Ñ (q/p))=(fU (φ u):ℂ):=by
  have h1:MulChar.equivToUnitHom Ϣ=fU:=by dsimp[Ϣ];exact Equiv.apply_symm_apply _ _
  exact ŭ (fun g=>((g (φ u):ℂˣ):ℂ)) h1
 rw[vB];dsimp[fU];let u':=(jI (φ u)).choose;have Df:φ (u'*u⁻¹)=1:=by rw[ť,map_inv,(jI (φ u)).choose_spec,lH]
 have rB:χ ((u'*u⁻¹:(Ñ q)ˣ):Ñ q)=1:=sa _ Df;have qg:u'=(u'*u⁻¹)*u:=(Bx u' u).symm;have ϭ:(u':Ñ q)=((u'*u⁻¹:(Ñ q)ˣ):Ñ q)*(u:Ñ q):=by have:=ŭ yy qg;simpa[eC]using this
 rw[ϭ,ť,rB,Ċ]
lemma dR{q p M:ℕ}[Ž q](χ:Ò ℂ q)(e5:χ.IsPrimitive)(hp:p.Prime)(ώ:p∣q)(KK:Ā M p)(x:ℕ):∑t∈É p,χ (((x+t*M*(q/p):ℕ):Ñ q))=0:=by
 have Ŗ:0<q:=aV q;have jb:0<q/p:=bs (ē Ŗ ώ) hp.pos;have:Ž (q/p):=⟨jb.ne'⟩;have:Ž p:=⟨hp.ne_zero⟩;obtain⟨u,CZ,GI⟩:=cd χ e5 hp ώ;by_cases go:Ā x (q/p);swap;·refine Ş fun t _=>?_;apply cD;rw[œ];intro QE;apply go;have Az:q/p∣q:=Χ ώ;have M0:Ā (x+t*M*(q/p)) (q/p):=QE.coprime_dvd_right Az;rwa[Nat.coprime_add_mul_right_left]at M0
 have wL:∃σ:ℕ→ℕ,(∀t∈É p,σ t∈É p)∧(∀t1∈É p,∀t2∈É p,σ t1=σ t2→t1=t2)∧(∀t∈É p,(u:Ñ q)*((x+t*M*(q/p):ℕ):Ñ q)=((x+σ t*M*(q/p):ℕ):Ñ q)):=by
  have rK:((u:Ñ q).val:Ñ (q/p))=1:=by
   have h1:rn (Χ ώ) (Ñ (q/p)) (((u:Ñ q).val:ℕ):Ñ q)=1:=by simpa[ey]using CZ
   simpa using h1
  have Ey:(q/p)∣((u:Ñ q).val+q-1):=by
   have h1:((((u:Ñ q).val:ℤ)-1:ℤ):Ñ (q/p))=0:=by push_cast;rw[rK,jz]
   rw[lL]at h1;have h2:(((q/p:ℕ):ℤ))∣(((u:Ñ q).val+q-1:ℕ):ℤ):=by
    have dh:(((u:Ñ q).val+q-1:ℕ):ℤ)=(((u:Ñ q).val:ℤ)-1)+(q:ℤ):=by omega
    rw[dh];exact RN h1 (by exact_mod_cast Χ ώ)
   exact_mod_cast h2
  obtain⟨c,hc⟩:=Ey;have mD:kf (M:Ñ p):=(œ M p).mpr KK;let Bq:ℕ:=((mD.unit⁻¹:(Ñ p)ˣ):Ñ p).val;have Jn:(M:Ñ p)*(Bq:Ñ p)=1:=by dsimp[Bq];rw[ey];have Jq:(M:Ñ p)=(mD.unit:Ñ p):=mD.unit_spec.symm;exact(ŭ (·*((mD.unit⁻¹:(Ñ p)ˣ):Ñ p)) Jq).trans (by rw[←eC,lH,gT])
  let σ:ℕ→ℕ:=fun t=>((x*c+(u:Ñ q).val*t*M)*Bq)%p;have mq:∀t∈É p,σ t∈É p:=fun t _=>ð.mpr (ϔ _ hp.pos);have mU:∀t∈É p,(u:Ñ q)*((x+t*M*(q/p):ℕ):Ñ q)=((x+σ t*M*(q/p):ℕ):Ñ q):=by
   intro t _;have zi:(u:Ñ q)=(((u:Ñ q).val+q:ℕ):Ñ q):=by push_cast;simp[ey]
   have qg:(u:Ñ q).val+q=1+c*(q/p):=by
    have ig:1≤(u:Ñ q).val+q:=by omega
    have:=ő ig;linarith[hc]
   have No:((σ t*M:ℕ):Ñ p)=((x*c+(u:Ñ q).val*t*M:ℕ):Ñ p):=by dsimp[σ];push_cast;rw[cG];push_cast;rw[ř,Ľ (Bq:Ñ p) (M:Ñ p),Jn,ž]
   have Ie:σ t*M≤(x*c+(u:Ñ q).val*t*M)+p*(σ t*M):=by have:σ t*M≤p*(σ t*M):=i5 _ hp.pos;omega
   have AD:p∣((x*c+(u:Ñ q).val*t*M)+p*(σ t*M)-σ t*M):=by
    have h1:(((x*c+(u:Ñ q).val*t*M:ℕ):Ñ p)-((σ t*M:ℕ):Ñ p))=0:=by rw[No,jz]
    have h2:(((((x*c+(u:Ñ q).val*t*M)+p*(σ t*M)-σ t*M:ℕ):ℕ):Ñ p))=0:=by
     have dh:(((x*c+(u:Ñ q).val*t*M)+p*(σ t*M)-σ t*M:ℕ):Ñ p)=((x*c+(u:Ñ q).val*t*M:ℕ):Ñ p)+(p:Ñ p)*((σ t*M:ℕ):Ñ p)-((σ t*M:ℕ):Ñ p):=by rw[ſ Ie];push_cast;ring
     rw[dh,aA,bC,ϓ,h1]
    exact(dj _ _).mp h2
   have zY:((x*c+(u:Ñ q).val*t*M:ℕ):Ñ q)*((q/p:ℕ):Ñ q)=((σ t*M:ℕ):Ñ q)*((q/p:ℕ):Ñ q):=by
    obtain⟨k,hk⟩:=AD;have wW:(x*c+(u:Ñ q).val*t*M)+p*(σ t*M)=σ t*M+p*k:=by omega
    have Hv:=ŭ (·*(q/p)) wW;have oB:p*(q/p)=q:=ς ώ;have hC:(((x*c+(u:Ñ q).val*t*M)*(q/p)+(σ t*M)*q:ℕ):Ñ q)=(((σ t*M)*(q/p)+k*q:ℕ):Ñ q):=by
     congr 1;calc(x*c+(u:Ñ q).val*t*M)*(q/p)+σ t*M*q=(x*c+(u:Ñ q).val*t*M)*(q/p)+(σ t*M)*(p*(q/p)):=by rw[oB]
     _=((x*c+(u:Ñ q).val*t*M)+p*(σ t*M))*(q/p):=by ring
     _=(σ t*M+p*k)*(q/p):=Hv
     _=σ t*M*(q/p)+k*(p*(q/p)):=by ring
     _=σ t*M*(q/p)+k*q:=by rw[oB]
    push_cast at hC⊢;simp only[aA,ϕ,ϓ]at hC;exact hC
   rw[zi];have h1:(((u:Ñ q).val+q:ℕ):Ñ q)*((x+t*M*(q/p):ℕ):Ñ q)=((x:Ñ q)+(((x*c+(u:Ñ q).val*t*M:ℕ):Ñ q)*((q/p:ℕ):Ñ q))):=by
    have zF:(q:Ñ q)=0:=aA q;have hl:(((u:Ñ q).val+q:ℕ):Ñ q)*(x:Ñ q)=(x:Ñ q)+((x*c:ℕ):Ñ q)*((q/p:ℕ):Ñ q):=by rw[qg];push_cast;ring
    have hr:(((u:Ñ q).val+q:ℕ):Ñ q)*(((t*M*(q/p):ℕ):Ñ q))=(((u:Ñ q).val*t*M:ℕ):Ñ q)*((q/p:ℕ):Ñ q):=by push_cast;rw[zF,ϓ];ring
    push_cast at hl hr⊢;calc(((u:Ñ q).val:Ñ q)+(q:Ñ q))*((x:Ñ q)+(t:Ñ q)*(M:Ñ q)*((q/p:ℕ):Ñ q))=(((u:Ñ q).val:Ñ q)+(q:Ñ q))*(x:Ñ q)+(((u:Ñ q).val:Ñ q)+(q:Ñ q))*((t:Ñ q)*(M:Ñ q)*((q/p:ℕ):Ñ q)):=by ring
    _=((x:Ñ q)+(x:Ñ q)*(c:Ñ q)*((q/p:ℕ):Ñ q))+((u:Ñ q).val:Ñ q)*(t:Ñ q)*(M:Ñ q)*((q/p:ℕ):Ñ q):=by rw[hl,hr]
    _=(x:Ñ q)+((x:Ñ q)*(c:Ñ q)+((u:Ñ q).val:Ñ q)*(t:Ñ q)*(M:Ñ q))*((q/p:ℕ):Ñ q):=by ring
   rw[h1,zY];push_cast;ring
  have mr:∀t1∈É p,∀t2∈É p,σ t1=σ t2→t1=t2:=by
   intro t1 rf t2 qk Cl;have h1:=mU t1 rf;have h2:=mU t2 qk;rw[Cl]at h1;have Av:(u:Ñ q)*((x+t1*M*(q/p):ℕ):Ñ q)=(u:Ñ q)*((x+t2*M*(q/p):ℕ):Ñ q):=h1.trans h2.symm;have xx:=ŭ (((u⁻¹:(Ñ q)ˣ):Ñ q)*·) Av;simp only[←ř,←eC,inv_mul_cancel,gT,Ċ]at xx;have ņ:((t1*M*(q/p):ℕ):Ñ q)=((t2*M*(q/p):ℕ):Ñ q):=by push_cast at xx⊢;exact add_left_cancel xx
   have xA:(q:ℤ)∣(((t1:ℤ)-(t2:ℤ))*(M:ℤ)*((q/p:ℕ):ℤ)):=by
    rw[←lL];simp only[Int.cast_mul,Int.cast_sub,eY];have GX:(t1:Ñ q)*(M:Ñ q)*((q/p:ℕ):Ñ q)=(t2:Ñ q)*(M:Ñ q)*((q/p:ℕ):Ñ q):=by simpa using ņ
    linear_combination GX
   have oB:(q:ℤ)=(p:ℤ)*((q/p:ℕ):ℤ):=by exact_mod_cast(ς ώ).symm
   rw[oB]at xA;have Ez:(p:ℤ)∣(((t1:ℤ)-(t2:ℤ))*(M:ℤ)):=by
    have bQ:((q/p:ℕ):ℤ)≠0:=by exact_mod_cast jb.ne'
    rcases xA with⟨k,hk⟩;refine⟨k,?_⟩;have sI:(((t1:ℤ)-(t2:ℤ))*(M:ℤ))*((q/p:ℕ):ℤ)=((p:ℤ)*k)*((q/p:ℕ):ℤ):=by linarith
    exact mul_right_cancel₀ bQ sI
   have oN:Kb (p:ℤ) (M:ℤ):=by exact_mod_cast KK.symm
   have uT:(p:ℤ)∣((t1:ℤ)-(t2:ℤ)):=oN.dvd_of_dvd_mul_right Ez;rw[ð]at rf qk;rcases uT with⟨k,hk⟩;have rg:k=0:=by nlinarith
   rw[rg,ϕ]at hk;omega
  exact⟨σ,mq,mr,mU⟩
 obtain⟨σ,mq,mr,mU⟩:=wL;have sy:∑t∈É p,χ (((x+σ t*M*(q/p):ℕ):Ñ q))=∑t∈É p,χ (((x+t*M*(q/p):ℕ):Ñ q)):=by
  refine υ (fun t _=>σ t) mq mr ?_ (fun _ _=>rfl);have pm:(É p).image σ=É p:=by refine Finset.eq_of_subset_of_card_le (fun y hy=>by rcases ù.mp hy with⟨t,ht,rfl⟩;exact mq t ht) ?_;rw[nS (fun a ha b hb h=>mr a ha b hb h)]
  intro b hb;rw[←pm]at hb;rcases ù.mp hb with⟨t,ht,rfl⟩;exact⟨t,ht,rfl⟩
 have tm:χ (u:Ñ q)*∑t∈É p,χ (((x+t*M*(q/p):ℕ):Ñ q))=∑t∈É p,χ (((x+t*M*(q/p):ℕ):Ñ q)):=by
  rw[Ü];have cy:∑t∈É p,χ (u:Ñ q)*χ (((x+t*M*(q/p):ℕ):Ñ q))=∑t∈É p,χ (((x+σ t*M*(q/p):ℕ):Ñ q)):=by refine Å rfl fun t ht=>?_;rw[←ť,mU t ht]
  rw[cy,sy]
 exact eq_zero_of_mul_eq_self_left GI tm
lemma ff{q k ģ ħ m₁ m₂:ℕ}[Ž q](zI:2≤q)(hk:2≤k)(χ:Ò ℂ q)(e5:χ.IsPrimitive)(iA:ģ∣q^(k-1))(pt:ħ∣q^(k-1))(bQ:ģ≠ħ):∑a∈(À 1 (q^k)).filter (fun a:ℕ=>ģ∣a+m₁∧ħ∣a+m₂),χ (((a+m₁)/ģ:ℕ):Ñ q)*ľ (χ (((a+m₂)/ħ:ℕ):Ñ q))=0:=by
 have Ŗ:0<q:=by omega
 have Ĳ:0<q^k:=ű Ŗ k;have:Ž (q^k):=⟨Ĳ.ne'⟩;have pv:0<ģ:=Ō iA (ű Ŗ _);have AH:0<ħ:=Ō pt (ű Ŗ _);suffices Cd:∀{ģ ħ m₁ m₂:ℕ}(χ:Ò ℂ q),χ.IsPrimitive→ģ∣q^(k-1)→ħ∣q^(k-1)→(∃p,p.Prime∧p∣q∧ģ.factorization p<ħ.factorization p)→∑a∈(À 1 (q^k)).filter (fun a:ℕ=>ģ∣a+m₁∧ħ∣a+m₂),χ (((a+m₁)/ģ:ℕ):Ñ q)*ľ (χ (((a+m₂)/ħ:ℕ):Ñ q))=0 by
  have Ip:∃p,p.Prime∧p∣q∧ģ.factorization p≠ħ.factorization p:=by
   by_contra nx;push Not at nx;apply bQ;apply pO pv.ne' AH.ne';intro p;by_cases hp:p.Prime∧p∣q;·exact nx p hp.1 hp.2
   ·have f5:∀d,d∣q^(k-1)→d.factorization p=0:=by
     intro d hd;by_cases n4:p.Prime;·have r6:¬p∣q:=fun h=>hp ⟨n4,h⟩;have L5:¬p∣d:=fun h=>r6 (n4.dvd_of_dvd_pow (h.trans hd));exact db L5
     ·exact ap d n4
    rw[f5 ģ iA,f5 ħ pt]
  obtain⟨p,hp,ώ,CX⟩:=Ip;rcases bm CX with bD|e7;·exact Cd χ e5 iA pt ⟨p,hp,ώ,bD⟩
  ·have qS:ľ (∑a∈(À 1 (q^k)).filter (fun a:ℕ=>ģ∣a+m₁∧ħ∣a+m₂),χ (((a+m₁)/ģ:ℕ):Ñ q)*ľ (χ (((a+m₂)/ħ:ℕ):Ñ q)))=∑a∈(À 1 (q^k)).filter (fun a:ℕ=>ħ∣a+m₂∧ģ∣a+m₁),χ (((a+m₂)/ħ:ℕ):Ñ q)*ľ (χ (((a+m₁)/ģ:ℕ):Ñ q)):=by
    rw[Ĺ,gR (ó ℂ)];have sg:(À 1 (q^k)).filter (fun a:ℕ=>ģ∣a+m₁∧ħ∣a+m₂)=(À 1 (q^k)).filter (fun a:ℕ=>ħ∣a+m₂∧ģ∣a+m₁):=by ext a;simp only[Á];tauto
    rw[sg];refine Å rfl fun a _=>?_;rw[ť,←Ĺ,star_star,Ľ]
   have h0:=Cd (m₁:=m₂) (m₂:=m₁) χ e5 pt iA ⟨p,hp,ώ,e7⟩;rw[←qS]at h0;have:=ŭ ľ h0;simpa using this
 intro ģ ħ m₁ m₂ χ e5 iA pt⟨p,hp,ώ,Ob⟩;have iX:0<ģ:=Ō iA (ű Ŗ _);have kO:0<ħ:=Ō pt (ű Ŗ _);let M:ℕ:=q^k/p^((q^k).factorization p);have E9:M∣q^k:=Χ (bq (q^k) p);have nz:0<M:=Ō E9 Ĳ;have KK:Ā M p:=by rw[Nat.coprime_comm,hp.coprime_iff_not_dvd];exact Nat.not_dvd_ordCompl hp Ĳ.ne'
 let Δ:ℕ:=M*ħ*(q/p);have rG:ħ∣Δ:=⟨M*(q/p),by dsimp[Δ];ring⟩;have sZ:ģ*q∣Δ:=by
  rw[←Ϗ (bY iX Ŗ).ne' (by have FR:0<q/p:=bs (ē Ŗ ώ) hp.pos;dsimp[Δ];positivity)];intro r;by_cases hr:r.Prime
  ·rw[cm iX.ne' Ŗ.ne',k5];have jb:0<q/p:=bs (ē Ŗ ώ) hp.pos;have zd:Δ.factorization r=M.factorization r+ħ.factorization r+(q/p).factorization r:=by dsimp[Δ];rw[cm (bY nz kO).ne' jb.ne',cm nz.ne' kO.ne',k5,k5]
   rw[zd];by_cases Oo:r=p
   ·rw[Oo];have G8:(q/p).factorization p=q.factorization p-1:=by rw[t5 ώ,sR,hp.factorization_self]
    have te:1≤q.factorization p:=cW hp Ŗ.ne' ώ;rw[G8];omega
   ·have Np:M.factorization r=(q^k).factorization r:=by dsimp[M];rw[t5 (bq (q^k) p),sR,hp.factorization_pow,Finsupp.single_apply,ø (Ne.symm Oo),Nat.sub_zero]
    have IN:ģ.factorization r≤(q^(k-1)).factorization r:=(Ϗ iX.ne' (ű Ŗ _).ne').mpr iA r;rw[Np,eE,fG,γ];rw[eE,fG,γ]at IN;have xo:k*q.factorization r=(k-1)*q.factorization r+q.factorization r:=by cases k with|zero=>omega|succ m=>simp[Nat.add_mul]
    omega
  ·simp[ap _ hr]
 let F:ℕ→ℂ:=fun a=>if ģ∣a+m₁∧ħ∣a+m₂ then χ (((a+m₁)/ģ:ℕ):Ñ q)*ľ (χ (((a+m₂)/ħ:ℕ):Ñ q))else 0;have ye:∀a:ℕ,F (a+q^k)=F a:=by
  intro a;have xK:ģ∣q^k:=iA.trans (f1 q (by omega));have xJ:ħ∣q^k:=pt.trans (f1 q (by omega));have AI:ģ*q∣q^k:=by
   have:q^k=q^(k-1)*q:=by cases k with|zero=>omega|succ m=>simp[ag]
   rw[this];exact t4 iA q
  have AG:ħ*q∣q^k:=by
   have:q^k=q^(k-1)*q:=by cases k with|zero=>omega|succ m=>simp[ag]
   rw[this];exact t4 pt q
  dsimp[F];have H_:ģ∣(a+q^k+m₁)↔ģ∣(a+m₁):=by rw[show a+q^k+m₁=(a+m₁)+q^k by ring];exact iy xK
  have H9:ħ∣(a+q^k+m₂)↔ħ∣(a+m₂):=by rw[show a+q^k+m₂=(a+m₂)+q^k by ring];exact iy xJ
  by_cases hc:ģ∣a+m₁∧ħ∣a+m₂
  ·rw[ĉ ⟨H_.mpr hc.1,H9.mpr hc.2⟩,ĉ hc];have BV:((a+q^k+m₁)/ģ:ℕ)=(a+m₁)/ģ+(q^k/ģ):=by rw[show a+q^k+m₁=(a+m₁)+q^k by ring,dM xK]
   have LR:((a+q^k+m₂)/ħ:ℕ)=(a+m₂)/ħ+(q^k/ħ):=by rw[show a+q^k+m₂=(a+m₂)+q^k by ring,dM xJ]
   have IA:q∣(q^k/ģ):=by
    obtain⟨c,hc'⟩:=AI;refine⟨c,?_⟩;have:q^k=ģ*(q*c):=by linarith
    rw[this,aD _ iX]
   have Iz:q∣(q^k/ħ):=by
    obtain⟨c,hc'⟩:=AG;refine⟨c,?_⟩;have:q^k=ħ*(q*c):=by linarith
    rw[this,aD _ kO]
   rw[BV,LR];push_cast;rw[(dj _ _).mpr IA,(dj _ _).mpr Iz,ϓ,ϓ]
  ·rw[ø (by tauto),ø hc]
 have ul:∀t:ℕ,∑a∈À 1 (q^k),F (a+t*Δ)=∑a∈À 1 (q^k),F a:=by
  intro t;have yf:∀a:ℕ,F (a%q^k)=F a:=by
   intro a;have eu:=ś a (q^k);have cy:∀s:ℕ,F (a%q^k+s*q^k)=F (a%q^k):=by intro s;induction s with|zero=>simp|succ s ih=>rw[show a%q^k+(s+1)*q^k=(a%q^k+s*q^k)+q^k by ring,ye,ih]
   have GM:=cy (a/q^k);rw[show a%q^k+a/q^k*q^k=q^k*(a/q^k)+a%q^k by ring,eu]at GM;exact GM.symm
  refine υ (fun a _=>if(a+t*Δ)%q^k=0 then q^k else(a+t*Δ)%q^k) ?_ ?_ ?_ ?_
  ·intro a _;rw[Ã];have bD:=ϔ (a+t*Δ) Ĳ;split_ifs with h0;·exact⟨Ĳ,ň⟩
   ·exact⟨Ρ h0,bD.le⟩
  ·intro a1 oO a2 ri ϭ;rw[Ã]at oO ri;have jr:(a1+t*Δ)%q^k=(a2+t*Δ)%q^k:=by have h1:=ϔ (a1+t*Δ) Ĳ;have h2:=ϔ (a2+t*Δ) Ĳ;split_ifs at ϭ with c1 c2<;>omega
   have hz:((a1+t*Δ:ℕ):Ñ (q^k))=((a2+t*Δ:ℕ):Ñ (q^k)):=by rw[←cG (a1+t*Δ),←cG (a2+t*Δ),jr]
   push_cast at hz;have Nb:(a1:Ñ (q^k))=(a2:Ñ (q^k)):=jC hz;have Ky:a1%q^k=a2%q^k:=by have:=ŭ Cx Nb;simpa[il]using this
   have Mf:a1<q^k∨a1=q^k:=by omega
   have Me:a2<q^k∨a2=q^k:=by omega
   rcases Mf with h1|rfl<;>rcases Me with h2|rfl;·rw[ġ h1,ġ h2]at Ky;exact Ky
   ·rw[ġ h1,ec]at Ky;omega
   ·rw[ec,ġ h2]at Ky;omega
   ·rfl
  ·intro b hb;rw[Ã]at hb;let a0:=(b+q^k*(t*Δ+1)-t*Δ)%q^k;let a:=if a0=0 then q^k else a0;refine⟨a,Ã.mpr (by
    dsimp[a];have bD:=ϔ (b+q^k*(t*Δ+1)-t*Δ) Ĳ;split_ifs with h0;·exact⟨Ĳ,ň⟩
    ·exact⟨Ρ h0,bD.le⟩),?_⟩;have DQ:(a+t*Δ)%q^k=b%q^k:=by
    have PK:(a:Ñ (q^k))=(a0:Ñ (q^k)):=by
     dsimp[a];split_ifs with h0;·rw[h0,aA,ce]
     ·rfl
    have K5:(a0:Ñ (q^k))=(b:Ñ (q^k))-((t*Δ:ℕ):Ñ (q^k)):=by
     dsimp[a0];rw[cG];have n7:t*Δ≤q^k*(t*Δ+1):=by
      calc t*Δ≤t*Δ+1:=fi _
      _=1*(t*Δ+1):=(Ċ _).symm
      _≤q^k*(t*Δ+1):=ao _ Ĳ
     have ig:t*Δ≤b+q^k*(t*Δ+1):=FD n7;rw[ſ ig,Α,Ŕ,aA,bC,ϓ]
    have CN:((a+t*Δ:ℕ):Ñ (q^k))=(b:Ñ (q^k)):=by rw[Α,PK,K5];ring
    have lf:=ŭ Cx CN;rw[il,il]at lf;exact lf
   rw[DQ];by_cases QJ:b=q^k;·subst QJ;simp
   ·rw[ġ (by omega),ø (by omega)]
  ·intro a _;split_ifs with h0
   ·have h1:=yf (a+t*Δ);rw[h0]at h1;have h2:F (q^k)=F 0:=by simpa using ye 0
    rw[h2,h1]
   ·exact(yf (a+t*Δ)).symm
 have qH:∀a:ℕ,∑t∈É p,F (a+t*Δ)=0:=by
  intro a;have pu:ģ∣Δ:=fE (bJ ģ q) sZ;by_cases hc:ģ∣a+m₁∧ħ∣a+m₂
  ·have a':∀t∈É p,F (a+t*Δ)=χ (((a+m₁)/ģ:ℕ):Ñ q)*ľ (χ ((((a+m₂)/ħ+t*M*(q/p):ℕ):Ñ q))):=by
    intro t _;dsimp[F];have h1:ģ∣a+t*Δ+m₁:=by rw[show a+t*Δ+m₁=(a+m₁)+t*Δ by ring];exact RN hc.1 (Ÿ pu t)
    have h2:ħ∣a+t*Δ+m₂:=by rw[show a+t*Δ+m₂=(a+m₂)+t*Δ by ring];exact RN hc.2 (Ÿ rG t)
    rw[ĉ ⟨h1,h2⟩];have IE:((a+t*Δ+m₁)/ģ:ℕ)=(a+m₁)/ģ+t*(Δ/ģ):=by rw[show a+t*Δ+m₁=(a+m₁)+t*Δ by ring,dM (Ÿ pu t),Nat.mul_div_assoc t pu]
    have qt:q∣(Δ/ģ):=by
     obtain⟨c,hc'⟩:=sZ;refine⟨c,?_⟩;have:Δ=ģ*(q*c):=by linarith
     rw[this,aD _ iX]
    have rB:χ (((a+t*Δ+m₁)/ģ:ℕ):Ñ q)=χ (((a+m₁)/ģ:ℕ):Ñ q):=by rw[IE];push_cast;rw[(dj _ _).mpr qt,ϕ,ϓ]
    have Ca:((a+t*Δ+m₂)/ħ:ℕ)=(a+m₂)/ħ+t*M*(q/p):=by
     rw[show a+t*Δ+m₂=(a+m₂)+t*Δ by ring,dM (Ÿ rG t)];congr 1;have dn:t*Δ=ħ*(t*M*(q/p)):=by dsimp[Δ];ring
     rw[dn,aD _ kO]
    rw[rB,Ca]
   rw[Å rfl a',←Ü];have uj:∑t∈É p,ľ (χ ((((a+m₂)/ħ+t*M*(q/p):ℕ):Ñ q)))=ľ (∑t∈É p,χ ((((a+m₂)/ħ+t*M*(q/p):ℕ):Ñ q))):=by rw[Ĺ,gR (ó ℂ)]
   rw[uj,dR χ e5 hp ώ KK ((a+m₂)/ħ),star_zero,ϕ]
  ·refine Ş fun t _=>?_;dsimp[F];have iV:¬(ģ∣a+t*Δ+m₁∧ħ∣a+t*Δ+m₂):=by rintro⟨h1,h2⟩;apply hc;rw[show a+t*Δ+m₁=(a+m₁)+t*Δ by ring]at h1;rw[show a+t*Δ+m₂=(a+m₂)+t*Δ by ring]at h2;exact⟨(iy (Ÿ pu t)).mp h1,(iy (Ÿ rG t)).mp h2⟩
   exact ø iV
 have P8:(p:ℂ)*∑a∈À 1 (q^k),F a=0:=by
  calc(p:ℂ)*∑a∈À 1 (q^k),F a=∑_t∈É p,∑a∈À 1 (q^k),F a:=by rw[Ę,gz,ŗ]
  _=∑t∈É p,∑a∈À 1 (q^k),F (a+t*Δ):=Å rfl fun t _=>(ul t).symm
  _=∑a∈À 1 (q^k),∑t∈É p,F (a+t*Δ):=đ
  _=0:=Ş fun a _=>qH a
 have hS0:∑a∈À 1 (q^k),F a=0:=by
  have Hm:(p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
  exact(Bv.mp P8).resolve_left Hm
 rw[←ë]at hS0;exact hS0
def Œ(q k H a:ℕ):Prop:=∀p:ℕ,p.Prime→p∣q→∀m∈À 1 (2*H),¬(p^k∣a+m)
def õ(q k H:ℕ):ĥ ℕ:=(À 1 (q^k)).filter (fun a=>Œ q k H a)
lemma bh{q k H a m:ℕ}[Ž q](hk:2≤k)(χ:Ò ℂ q)(â:ℕ→*₀ ℂ)(Ϭ:∀p,p.Prime→¬p∣q→â p=χ (p:Ñ q))(kH:Œ q k H a)(hm:m∈À 1 (2*H)):let d:=cU (a+m) (q^k);d∣q^(k-1)∧â (a+m)=â d*χ (((a+m)/d:ℕ):Ñ q):=by
 have Ŗ:0<q:=aV q;have et:1≤ m:=(Ã.mp hm).1;have py:0<a+m:=by omega
 let d:=cU (a+m) (q^k);have ϧ:0<d:=bM _ py;have d9:d∣a+m:=ϸ _ _;have aN:d∣q^k:=ed _ _;have cg:d∣q^(k-1):=by
  rw[←Ϗ ϧ.ne' (ű Ŗ _).ne'];intro p;by_cases hp:p.Prime
  ·by_cases ώ:p∣q
   ·have iw:¬(p^k∣a+m):=kH p hp ώ m hm;have bD:(a+m).factorization p<k:=by by_contra ig;push Not at ig;exact iw ((f1 p ig).trans (bq (a+m) p))
    have xI:d.factorization p≤(a+m).factorization p:=(Ϗ ϧ.ne' py.ne').mpr d9 p;have te:1≤q.factorization p:=cW hp Ŗ.ne' ώ;rw[eE,fG,γ];have D0:d.factorization p≤k-1:=by omega
    exact D0.trans (rr _ te)
   ·have r6:¬p∣d:=fun h=>ώ (hp.dvd_of_dvd_pow (h.trans aN));rw[db r6];exact nQ _
  ·simp[ap _ hp]
 refine⟨cg,?_⟩;let u:=(a+m)/d;have g6:0<u:=bs (ē py d9) ϧ;have xX:a+m=d*u:=(ς d9).symm;have C1:Ā u q:=by
  rw[pP];by_contra DN;obtain⟨p,hp,ώ⟩:=š DN;have LW:p∣u:=ώ.trans (ϸ _ _);have DE:p∣q:=ώ.trans (ed _ _);have Ev:d*p∣a+m:=by rw[xX];exact Nat.mul_dvd_mul_left d LW
  have Eu:d*p∣q^k:=by
   have:q^k=q^(k-1)*q:=by cases k with|zero=>omega|succ m=>simp[ag]
   rw[this];exact Nat.mul_dvd_mul cg DE
  have al:d*p≤d:=ē ϧ (nR Ev Eu);have:=hp.two_le;nlinarith
 have vY:â u=χ (u:Ñ q):=by
  have m9:∀n:ℕ,1≤n→Ā n q→â n=χ (n:Ñ q):=by
   intro n;induction n using dt with
   |ind n ih=>
    intro gm B3;by_cases wX:n=1;·subst wX;simp
    ·obtain⟨p,hp,He⟩:=š wX;obtain⟨r,rfl⟩:=He;have k7:1≤r:=by
      by_contra h0;push Not at h0;have:r=0:=by omega
      subst this;simp at gm
     have wv:r<p*r:=by have:=hp.two_le;nlinarith
     have DG:Ā p q:=B3.coprime_dvd_left (bJ p r);have Dj:Ā r q:=B3.coprime_dvd_left (dvd_mul_left r p);have Hn:¬p∣q:=hp.coprime_iff_not_dvd.mp DG;rw[ť,Ŕ,ť,Ϭ p hp Hn,ih r wv k7 Dj]
  exact m9 u g6 C1
 conv_lhs=>rw[xX]
 rw[ť,vY]
lemma eO{q k H:ℕ}(Ŗ:0<q):(((À 1 (q^k)).filter (fun a:ℕ=>¬Œ q k H a)).card:ℝ)≤(2*(H:ℝ)*(q:ℝ))*(((q^k:ℕ):ℝ)/((2:ℝ)^k)):=by
 have Ĳ:(0:ℝ)<((q^k:ℕ):ℝ):=by exact_mod_cast ű Ŗ k
 let pG:=(À 1 (q^k)).filter (fun a:ℕ=>¬Œ q k H a);have ņ:pG⊆((À 1 q).filter (fun p:ℕ=>p.Prime∧p∣q)).biUnion fun p=>(À 1 (2*H)).biUnion fun m=>(À 1 (q^k)).filter (fun a:ℕ=>p^k∣a+m):=by intro a ha;rw[Á]at ha;have EO:=ha.1;have sB:=ha.2;unfold Œ at sB;push Not at sB;obtain⟨p,hp,ώ,m,hm,Hf⟩:=sB;rw[dl];refine⟨p,Á.mpr ⟨Ã.mpr ⟨hp.one_le,ē Ŗ ώ⟩,hp,ώ⟩,?_⟩;rw[dl];exact⟨m,hm,Á.mpr ⟨EO,Hf⟩⟩
 have zN:∀p∈(À 1 q).filter (fun p:ℕ=>p.Prime∧p∣q),∀m∈À 1 (2*H),(((À 1 (q^k)).filter (fun a:ℕ=>p^k∣a+m)).card:ℝ)≤((q^k:ℕ):ℝ)/((2:ℝ)^k):=by
  intro p hp m _;have n4:=(Á.mp hp).2.1;have ώ:=(Á.mp hp).2.2;have kD:p^k∣q^k:=Fz ώ k;have pd:0<p^k:=ű n4.pos k;have ch:((À 1 (q^k)).filter (fun a:ℕ=>p^k∣a+m)).card≤q^k/p^k:=by
   let S:=(À 1 (q^k)).filter (fun a:ℕ=>p^k∣a+m);let f:ℕ→ℕ:=fun a=>(a-1)/p^k;have w9:∀a∈S,f a∈É (q^k/p^k):=by intro a ha;rw[Á,Ã]at ha;rw[ð,jE pd];have:q^k/p^k*p^k=q^k:=lO kD;omega
   have gn:dI f S:=by
    intro a1 oO a2 ri ϭ;rw[aa,Á,Ã]at oO ri;have iA:=ś (a1-1) (p^k);have pt:=ś (a2-1) (p^k);have et:=ϔ (a1-1) pd;have qA:=ϔ (a2-1) pd;dsimp[f]at ϭ;rw[ϭ]at iA;set Q0:ℕ:=p^k*((a2-1)/p^k);have Mz:Q0≤a1-1:=Nat.le.intro iA;have My:Q0≤a2-1:=Nat.le.intro pt;have Mc:a1-1<Q0+p^k:=by rw[←iA];exact vu et Q0
    have Mb:a2-1<Q0+p^k:=by rw[←pt];exact vu qA Q0
    have O1:1≤a1:=oO.1.1;have O0:1≤a2:=ri.1.1;rcases le_total a1 a2 with OG|OF
    ·have dg:p^k∣a2-a1:=by
      have:(a2+m)-(a1+m)=a2-a1:=by omega
      rw[←this];exact KT ri.2 oO.2
     by_contra L4;have ig:=ē (by omega) dg;have xE:a2-a1<p^k:=by omega
     omega
    ·have dg:p^k∣a1-a2:=by
      have:(a1+m)-(a2+m)=a1-a2:=by omega
      rw[←this];exact KT oO.2 ri.2
     by_contra L4;have ig:=ē (by omega) dg;have xE:a1-a2<p^k:=by omega
     omega
   calc S.card≤(É (q^k/p^k)).card:=Finset.card_le_card_of_injOn f w9 gn
   _=q^k/p^k:=gz _
  have tC:((q^k/p^k:ℕ):ℝ)≤((q^k:ℕ):ℝ)/((2:ℝ)^k):=by
   have h1:((q^k/p^k:ℕ):ℝ)=((q^k:ℕ):ℝ)/((p^k:ℕ):ℝ):=by rw[Nat.cast_div kD (by positivity)]
   rw[h1];have Rw:(2:ℝ)^k≤((p^k:ℕ):ℝ):=by exact_mod_cast c' n4.two_le k
   exact ď Ĳ.le (by positivity) Rw
  exact(dL.mpr ch).trans tC
 have qT:(pG.card:ℝ)≤∑p∈(À 1 q).filter (fun p:ℕ=>p.Prime∧p∣q),∑m∈À 1 (2*H),(((À 1 (q^k)).filter (fun a:ℕ=>p^k∣a+m)).card:ℝ):=by have wW:pG.card≤∑p∈(À 1 q).filter (fun p:ℕ=>p.Prime∧p∣q),∑m∈À 1 (2*H),((À 1 (q^k)).filter (fun a:ℕ=>p^k∣a+m)).card:=(Ĝ ņ).trans (ip.trans (Í fun _ _=>ip));exact_mod_cast wW
 calc(pG.card:ℝ)≤∑p∈(À 1 q).filter (fun p:ℕ=>p.Prime∧p∣q),∑m∈À 1 (2*H),(((q^k:ℕ):ℝ)/((2:ℝ)^k)):=qT.trans (Í fun p hp=>Í fun m hm=>zN p hp m hm)
 _=(((À 1 q).filter (fun p:ℕ=>p.Prime∧p∣q)).card:ℝ)*(2*(H:ℝ))*(((q^k:ℕ):ℝ)/((2:ℝ)^k)):=by simp[ŀ,show 2*H+1-1=2*H by omega,ř]
 _≤(q:ℝ)*(2*(H:ℝ))*(((q^k:ℕ):ℝ)/((2:ℝ)^k)):=by
  have hc:(((À 1 q).filter (fun p:ℕ=>p.Prime∧p∣q)).card:ℝ)≤(q:ℝ):=by have:((À 1 q).filter (fun p:ℕ=>p.Prime∧p∣q)).card≤(À 1 q).card:=Finset.card_filter_le _ _;rw[ŀ,show q+1-1=q by omega]at this;exact_mod_cast this
  have gA:0≤(2*(H:ℝ))*(((q^k:ℕ):ℝ)/((2:ℝ)^k)):=by positivity
  have:=Ë hc gA;linarith
 _=(2*(H:ℝ)*(q:ℝ))*(((q^k:ℕ):ℝ)/((2:ℝ)^k)):=by ring
lemma fg{q k H':ℕ}[Ž q](zI:2≤q)(vo:2≤k)(χ:Ò ℂ q)(e5:χ.IsPrimitive)(â:ℕ→*₀ ℂ)(ι:∀n,1≤n→‖â n‖=1):let Sd:ℕ→ℕ→ℂ:=fun d a=>∑m∈(À 1 H').filter (fun m:ℕ=>d∣a+m),χ (((a+m)/d:ℕ):Ñ q);let bF:ℕ→ℂ:=fun a=>∑d∈(q^(k-1)).divisors,â d*Sd d a;∑a∈À 1 (q^k),‖bF a‖^2=∑d∈(q^(k-1)).divisors,∑a∈À 1 (q^k),‖Sd d a‖^2:=by
 intro Sd bF;have Ŗ:0<q:=by omega
 apply Complex.ofReal_injective;have ti:∀(a d1 d2:ℕ),Sd d1 a*ľ (Sd d2 a)=∑m1∈À 1 H',∑m2∈À 1 H',if d1∣a+m1∧d2∣a+m2 then χ (((a+m1)/d1:ℕ):Ñ q)*ľ (χ (((a+m2)/d2:ℕ):Ñ q))else 0:=by intro a d1 d2;dsimp[Sd];rw[gR (ó ℂ),ë,ë,ŧ];refine Å rfl fun m1 _=>?_;rw[Ü];refine Å rfl fun m2 _=>?_;by_cases h1:d1∣a+m1<;>by_cases h2:d2∣a+m2<;>simp[h1,h2]
 have md:((∑a∈À 1 (q^k),‖bF a‖^2:ℝ):ℂ)=∑d1∈(q^(k-1)).divisors,∑d2∈(q^(k-1)).divisors,â d1*ľ (â d2)*∑m1∈À 1 H',∑m2∈À 1 H',∑a∈(À 1 (q^k)).filter (fun a:ℕ=>d1∣a+m1∧d2∣a+m2),χ (((a+m1)/d1:ℕ):Ñ q)*ľ (χ (((a+m2)/d2:ℕ):Ñ q)):=by
  rw[fK];have th:∀a∈À 1 (q^k),((‖bF a‖^2:ℝ):ℂ)=∑d1∈(q^(k-1)).divisors,∑d2∈(q^(k-1)).divisors,â d1*ľ (â d2)*∑m1∈À 1 H',∑m2∈À 1 H',if d1∣a+m1∧d2∣a+m2 then χ (((a+m1)/d1:ℕ):Ñ q)*ľ (χ (((a+m2)/d2:ℕ):Ñ q))else 0:=by intro a _;rw[bP,←bf];dsimp[bF];rw[gR (ó ℂ),ŧ];refine Å rfl fun d1 _=>?_;rw[Ü];refine Å rfl fun d2 _=>?_;rw[ť,←Ĺ,←ti a d1 d2];ring
  rw[Å rfl th,đ];refine Å rfl fun d1 _=>?_;rw[đ];refine Å rfl fun d2 _=>?_;rw[←Ü];congr 1;rw[đ];refine Å rfl fun m1 _=>?_;rw[đ];refine Å rfl fun m2 _=>?_;rw[ë]
 rw[md];have sl:∑d1∈(q^(k-1)).divisors,∑d2∈(q^(k-1)).divisors,â d1*ľ (â d2)*∑m1∈À 1 H',∑m2∈À 1 H',∑a∈(À 1 (q^k)).filter (fun a:ℕ=>d1∣a+m1∧d2∣a+m2),χ (((a+m1)/d1:ℕ):Ñ q)*ľ (χ (((a+m2)/d2:ℕ):Ñ q))=∑d∈(q^(k-1)).divisors,∑m1∈À 1 H',∑m2∈À 1 H',∑a∈(À 1 (q^k)).filter (fun a:ℕ=>d∣a+m1∧d∣a+m2),χ (((a+m1)/d:ℕ):Ñ q)*ľ (χ (((a+m2)/d:ℕ):Ñ q)):=by
  refine Å rfl fun d1 iA=>?_;rw[bg d1]
  ·have pv:1≤d1:=Ō (Ϸ.mp iA).1 (ű Ŗ _);have qf:â d1*ľ (â d1)=1:=by rw[Ĺ,bf,ι d1 pv];simp
   rw[qf,Ċ]
  ·intro d2 pt sj;have h0:∑m1∈À 1 H',∑m2∈À 1 H',∑a∈(À 1 (q^k)).filter (fun a:ℕ=>d1∣a+m1∧d2∣a+m2),χ (((a+m1)/d1:ℕ):Ñ q)*ľ (χ (((a+m2)/d2:ℕ):Ñ q))=0:=by refine Ş fun m1 _=>Ş fun m2 _=>?_;exact ff zI vo χ e5 (Ϸ.mp iA).1 (Ϸ.mp pt).1 sj.symm
   rw[h0,ϕ]
  ·intro h;exact(h iA).elim
 rw[sl,fK];refine Å rfl fun d _=>?_;rw[fK];simp_rw[ë];trans∑a∈À 1 (q^k),∑m1∈À 1 H',∑m2∈À 1 H',if d∣a+m1∧d∣a+m2 then χ (((a+m1)/d:ℕ):Ñ q)*ľ (χ (((a+m2)/d:ℕ):Ñ q))else 0
 ·trans∑m1∈À 1 H',∑a∈À 1 (q^k),∑m2∈À 1 H',if d∣a+m1∧d∣a+m2 then χ (((a+m1)/d:ℕ):Ñ q)*ľ (χ (((a+m2)/d:ℕ):Ñ q))else 0;·refine Å rfl fun _ _=>đ
  ·exact đ
 ·refine Å rfl fun a _=>?_;rw[bP,←bf,←Ĺ,ti a d d]
lemma eN{q k i H0':ℕ}[Ž q](Ŗ:0<q)(Qh:1≤k-i)(χ:Ò ℂ q):let Sd:ℕ→ℕ→ℕ→ℂ:=fun d a H'=>∑m∈(À 1 H').filter (fun m:ℕ=>d∣a+m),χ (((a+m)/d:ℕ):Ñ q);((q^k:ℕ):ℝ)/(2*(q:ℝ))≤∑a∈À 1 (q^k),‖Sd (q^i) a (H0'+q^i)-Sd (q^i) a H0'‖^2:=by
 intro Sd;have Ĳ:(0:ℝ)<((q^k:ℕ):ℝ):=by exact_mod_cast ű Ŗ k
 have:Ž (q^k):=⟨(ű Ŗ k).ne'⟩;let qi:=q^i;have jc:0<qi:=ű Ŗ i;have kt:∀a:ℕ,Sd qi a (H0'+qi)-Sd qi a H0'=χ ((((a+H0')/qi+1:ℕ):Ñ q)):=by
  intro a;dsimp[Sd];have ņ:(À 1 (H0'+qi)).filter (fun m:ℕ=>qi∣a+m)=((À 1 H0').filter (fun m:ℕ=>qi∣a+m))∪((Ô H0' (H0'+qi)).filter (fun m:ℕ=>qi∣a+m)):=by ext m;simp only[Á,ŏ,Ã,ċ];omega
  have cR:eZ ((À 1 H0').filter (fun m:ℕ=>qi∣a+m)) ((Ô H0' (H0'+qi)).filter (fun m:ℕ=>qi∣a+m)):=by rw[Ŭ];intro m h1 h2;simp only[Á,Ã,ċ]at h1 h2;omega
  rw[ņ,Ŧ cR,Ū];let m0:=((a+H0')/qi+1)*qi-a;have tp:a+m0=((a+H0')/qi+1)*qi:=by
   have bD:a+H0'<((a+H0')/qi+1)*qi:=by have:=kZ (a+H0') jc;rw[Ľ]at this;exact this
   omega
  have z4:m0∈(Ô H0' (H0'+qi)).filter (fun m:ℕ=>qi∣a+m):=by
   rw[Á,ċ];have eu:=ś (a+H0') qi;have jr:=ϔ (a+H0') jc;have tm:((a+H0')/qi+1)*qi=qi*((a+H0')/qi)+qi:=by ring
   have e7:a+H0'<a+m0:=by omega
   have al:a+m0≤a+(H0'+qi):=by omega
   refine⟨⟨by omega,by omega⟩,⟨(a+H0')/qi+1,by rw[tp,Ľ]⟩⟩
  have G1:(Ô H0' (H0'+qi)).filter (fun m:ℕ=>qi∣a+m)={m0}:=by
   ext m;rw[ct];constructor
   ·intro hm;rw[Á,ċ]at hm;obtain⟨c,hc⟩:=hm.2;have h1:(a+H0')/qi<c:=by by_contra al;push Not at al;have:qi*c≤qi*((a+H0')/qi):=da qi al;have:=k3 (a+H0') qi;nlinarith
    have h2:c≤(a+H0')/qi+1:=by by_contra e7;push Not at e7;have:qi*((a+H0')/qi+2)≤qi*c:=da qi (by omega);have bD:=kZ (a+H0') jc;nlinarith
    have I4:c=(a+H0')/qi+1:=by omega
    rw[I4,Ľ]at hc;omega
   ·rintro rfl;exact z4
  rw[G1,cs,tp,yC _ jc]
 dsimp only[qi]at kt;simp_rw[kt];let M:=q^(k-i-1);have sE:M*q*qi=q^k:=by dsimp[M,qi];rw[←ag,←RG];congr 1;omega
 let g:ℕ×ℕ→ℕ:=fun p=>let target:=(q*p.1)*qi+p.2;let s:=(target+q^k*(H0'+1)-H0')%q^k;if s=0 then q^k else s;have Aq:∀p∈É M×ˢÉ qi,g p∈À 1 (q^k):=by
  intro p _;dsimp[g];have bD:=ϔ ((q*p.1)*qi+p.2+q^k*(H0'+1)-H0') (ű Ŗ k);rw[Ã];split_ifs with h0;·exact⟨ű Ŗ k,ň⟩
  ·exact⟨Ρ h0,bD.le⟩
 have se:∀p∈É M×ˢÉ qi,(g p+H0')%q^k=(q*p.1)*qi+p.2:=by
  intro p hp;rw[į,ð,ð]at hp;have rM:(q*p.1)*qi+p.2<q^k:=by have h1:(q*p.1+1)*qi≤M*q*qi:=ao qi (by nlinarith);nlinarith[sE]
  have hz:((g p+H0':ℕ):Ñ (q^k))=(((q*p.1)*qi+p.2:ℕ):Ñ (q^k)):=by
   dsimp[g];have h1:((if((q*p.1)*qi+p.2+q^k*(H0'+1)-H0')%q^k=0 then q^k else((q*p.1)*qi+p.2+q^k*(H0'+1)-H0')%q^k:ℕ):Ñ (q^k))=((((q*p.1)*qi+p.2+q^k*(H0'+1)-H0')%q^k:ℕ):Ñ (q^k)):=by
    split_ifs with h0;·rw[h0,aA,ce]
    ·rfl
   rw[Α,h1,cG];have ig:H0'≤(q*p.1)*qi+p.2+q^k*(H0'+1):=by
    have sI:H0'≤q^k*(H0'+1):=by
     calc H0'≤H0'+1:=fi _
     _=1*(H0'+1):=(Ċ _).symm
     _≤q^k*(H0'+1):=ao _ (ű Ŗ k)
    exact FD sI
   rw[ſ ig,Α,Ŕ,aA,bC,ϓ,sub_add_cancel]
  have lf:=ŭ Cx hz;simp only[il]at lf;rw[lf,ġ rM]
 have Eh:dI g ((É M×ˢÉ qi:ĥ (ℕ×ℕ)):q9 (ℕ×ℕ)):=by
  intro p1 wR p2 qv ϭ;have et:=se p1 (aa.mp wR);have qA:=se p2 (aa.mp qv);rw[ϭ]at et;have Ln:(q*p1.1)*qi+p1.2=(q*p2.1)*qi+p2.2:=et.symm.trans qA;rw[aa,į,ð,ð]at wR qv;have DI:p1.2=p2.2:=by have h1:=ŭ (·%qi) Ln;rw[pN,pN,ġ wR.2,ġ qv.2]at h1;exact h1
  have DJ:p1.1=p2.1:=by
   have h1:(q*p1.1)*qi=(q*p2.1)*qi:=by omega
   exact ρ Ŗ (Nat.eq_of_mul_eq_mul_right jc h1)
  exact Prod.ext DJ DI
 have Ee:∀p∈É M×ˢÉ qi,‖χ ((((g p+H0')/qi+1:ℕ):Ñ q))‖^2=1:=by
  intro p hp;have hm:=se p hp;rw[į,ð,ð]at hp;have nm:((g p+H0')/qi)%q=0:=by
   have eu:=ś (g p+H0') (q^k);have h1:g p+H0'=q^k*((g p+H0')/q^k)+((q*p.1)*qi+p.2):=by rw[←hm];exact eu.symm
   have h2:g p+H0'=qi*(M*q*((g p+H0')/q^k)+q*p.1)+p.2:=by
    have h3:q^k*((g p+H0')/q^k)=(M*q*qi)*((g p+H0')/q^k):=by rw[sE]
    linarith[h1,h3]
   rw[h2,oq jc,eX hp.2,ϓ];have h3:M*q*((g p+H0')/q^k)+q*p.1=q*(M*((g p+H0')/q^k)+p.1):=by ring
   rw[h3,gV]
  have K7:(((g p+H0')/qi+1:ℕ):Ñ q)=1:=by push_cast;rw[←cG,nm,ce,dS]
  rw[K7,l7,dT,fM]
 have uW:((É M×ˢÉ qi).image g).card=M*qi:=by rw[nS Eh,Finset.card_product,gz,gz]
 have A5:((M*qi:ℕ):ℝ)=((q^k:ℕ):ℝ)/(q:ℝ):=by
  have zG:(0:ℝ)<(q:ℝ):=by exact_mod_cast Ŗ
  rw[nI zG.ne'];exact_mod_cast(by rw[←sE];ring:M*qi*q=q^k)
 calc
 ((q^k:ℕ):ℝ)/(2*(q:ℝ))≤((q^k:ℕ):ℝ)/(q:ℝ):=by
  have:(q:ℝ)≤2*(q:ℝ):=by linarith[show(0:ℝ)<(q:ℝ)by exact_mod_cast Ŗ]
  exact ď Ĳ.le (by exact_mod_cast Ŗ) this
 _=((M*qi:ℕ):ℝ):=A5.symm
 _=∑_a∈(É M×ˢÉ qi).image g,(1:ℝ):=by simp[uW]
 _=∑a∈(É M×ˢÉ qi).image g,‖χ ((((a+H0')/qi+1:ℕ):Ñ q))‖^2:=by refine Å rfl fun a ha=>?_;rcases ù.mp ha with⟨p,hp,rfl⟩;exact(Ee p hp).symm
 _≤∑a∈À 1 (q^k),‖χ ((((a+H0')/qi+1:ℕ):Ñ q))‖^2:=Ð (fun a ha=>by rcases ù.mp ha with⟨p,hp,rfl⟩;exact Aq p hp) (fun _ _ _=>ĝ _)
lemma dQ(q:ℕ)[Ž q](bS:ℝ)(hC:1≤bS):∃pK:ℕ,4≤pK∧∀H:ℕ,pK≤H→∃kq:ℕ,2≤kq∧∀k:ℕ,kq≤k→∀(χ:Ò ℂ q),χ.IsPrimitive→∀(â:ℕ→*₀ ℂ),(∀n,1≤n→‖â n‖=1)→(∀p,p.Prime→¬p∣q→â p=χ (p:Ñ q))→¬((1/((q^k:ℕ):ℝ))*∑a∈õ q k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (a+m)‖^2≤bS):=by
 have Ŗ:0<q:=aV q;by_cases BV:q=1
 ·subst BV;let pK:=max 4 (⌈bS⌉₊+2);refine⟨pK,Ě _ _,fun H hH=>⟨2,ň,fun k _ χ _ â _ Ϭ al=>?_⟩⟩;have zl:∀n,1≤n→â n=1:=by
   intro n;induction n using dt with
   |ind n ih=>
    intro gm;by_cases h1:n=1;·subst h1;exact l7 â
    ·obtain⟨p,hp,ώ⟩:=š h1;obtain⟨r,rfl⟩:=ώ;have k7:1≤r:=by
      by_contra h0;push Not at h0;have:r=0:=by omega
      subst this;simp at gm
     have wR:¬p∣1:=by intro h;have:=ē (by norm_num) h;have:=hp.two_le;omega
     have rB:χ (p:Ñ 1)=1:=by have:(p:Ñ 1)=1:=Subsingleton.elim _ _;rw[this,l7]
     rw[ť,Ϭ p hp wR,rB,Ċ,ih r (by have:=hp.two_le;nlinarith) k7]
  have Ed:õ 1 k H={1}:=by
   ext a;simp only[õ,Á,Ã,fM,ct];constructor;·intro h;omega
   ·rintro rfl;refine⟨⟨ň,ň⟩,fun p hp ώ _ _=>?_⟩;have:=ē (by norm_num) ώ;have:=hp.two_le;omega
  rw[Ed,fM,ϐ,Gc,Ċ,cs]at al;have e_:(0:ℝ)<(H:ℝ):=by exact_mod_cast(by omega:0<H)
  have Mo:(H:ℝ)^2≤(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (1+m)‖^2:=by
   have a':∀H'∈Ô H (2*H),(H:ℝ)^2≤‖∑m∈À 1 H',â (1+m)‖^2:=by
    intro H' lx;rw[ċ]at lx;have eM:∑m∈À 1 H',â (1+m)=(H':ℂ):=by have:∑m∈À 1 H',â (1+m)=∑_m∈À 1 H',(1:ℂ):=Å rfl fun m _=>zl (1+m) (by omega);rw[this,Ę,ŀ,show H'+1-1=H' by omega,ŗ,ž]
    rw[eM,Η];have:(H:ℝ)≤(H':ℝ):=by exact_mod_cast lx.1.le
    nlinarith
   calc(H:ℝ)^2=(1/(H:ℝ))*((H:ℝ)*(H:ℝ)^2):=by field_simp[e_.ne']
   _=(1/(H:ℝ))*∑KR∈Ô H (2*H),(H:ℝ)^2:=by rw[Ę,i6,show 2*H-H=H by omega,ŗ]
   _≤(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (1+m)‖^2:=Ç (Í a') (by positivity)
  have Ci:bS+1≤(H:ℝ):=by
   have h1:⌈bS⌉₊+2≤H:=Ĉ (ę _ _) hH;have h2:bS≤(⌈bS⌉₊:ℝ):=Υ bS;have h3:((⌈bS⌉₊+2:ℕ):ℝ)≤(H:ℝ):=by exact_mod_cast h1
   push_cast at h3;linarith
  nlinarith
 have zI:2≤q:=by omega
 let L:ℕ:=⌈32*(q:ℝ)*(bS+1)⌉₊+4;let pK:ℕ:=max 4 (q^(2*L)+4);refine⟨pK,Ě _ _,fun H hH=>?_⟩;let kq:ℕ:=max (2*L+10) (Ϙ 2 (64*H^3*q+10));refine⟨kq,by dsimp[kq];omega,fun k hk χ e5 â ι Ϭ al=>?_⟩;have vo:2≤k:=by dsimp[kq]at hk;omega
 have Sh:4≤H:=Ĉ (Ě _ _) hH;have e_:(0:ℝ)<(H:ℝ):=by exact_mod_cast(by omega:0<H)
 have Ĳ:(0:ℝ)<((q^k:ℕ):ℝ):=by exact_mod_cast ű Ŗ k
 have qK:∑a∈õ q k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (a+m)‖^2≤bS*((q^k:ℕ):ℝ):=by rwa[nG,ĩ Ĳ]at al
 let Sd:ℕ→ℕ→ℕ→ℂ:=fun d a H'=>∑m∈(À 1 H').filter (fun m:ℕ=>d∣a+m),χ (((a+m)/d:ℕ):Ñ q);let bF:ℕ→ℕ→ℂ:=fun a H'=>∑d∈(q^(k-1)).divisors,â d*Sd d a H';have l0:∀a H',bF a H'=∑m∈À 1 H',∑d∈(q^(k-1)).divisors,if d∣a+m then â d*χ (((a+m)/d:ℕ):Ñ q)else 0:=by
  intro a H';dsimp[bF,Sd];have h1:∀d∈(q^(k-1)).divisors,â d*∑m∈(À 1 H').filter (fun m:ℕ=>d∣a+m),χ (((a+m)/d:ℕ):Ñ q)=∑m∈À 1 H',if d∣a+m then â d*χ (((a+m)/d:ℕ):Ñ q)else 0:=by intro d _;rw[Ü,ë]
  rw[Å rfl h1,đ]
 have dC:∀(a m d:ℕ),1≤ m→d∈(q^(k-1)).divisors→d≠cU (a+m) (q^k)→(if d∣a+m then â d*χ (((a+m)/d:ℕ):Ñ q)else 0)=0:=by
  intro a m d et hd sj;by_cases jt:d∣a+m
  ·rw[ĉ jt];let d0:=cU (a+m) (q^k);have cg:d∣q^(k-1):=(Ϸ.mp hd).1;have aN:d∣q^k:=cg.trans (f1 q (by omega));have jg:d∣d0:=nR jt aN;have ϧ:0<d:=Ō aN (ű Ŗ _);have AJ:0<d0:=bM _ (by omega);have bD:d<d0:=bn (ē AJ jg) sj;have Dl:d0/d≠1:=by have:d*(d0/d)=d0:=ς jg;intro h1;rw[h1,ž]at this;omega
   obtain⟨p,hp,wQ⟩:=š Dl;have DE:p∣q:=hp.dvd_of_dvd_pow ((wQ.trans (Χ jg)).trans (ed _ _));have DH:p∣(a+m)/d:=by
    obtain⟨c,hc⟩:=ϸ (a+m) (q^k);obtain⟨e,he⟩:=jg;dsimp only[d0]at he;have h1:d0/d∣(a+m)/d:=⟨c,by
     have h2:a+m=d*(e*c):=by rw[hc,he];ring
     have h3:(a+m)/d=e*c:=by rw[h2,aD _ ϧ]
     have h4:d0/d=e:=by dsimp[d0];rw[he,aD _ ϧ]
     rw[h3,h4]⟩;exact wQ.trans h1
   have wV:¬kf (((a+m)/d:ℕ):Ñ q):=by rw[œ];intro go;have:=nR DH DE;rw[go.gcd_eq_one]at this;have:=ē (by norm_num) this;have:=hp.two_le;omega
   rw[cD _ wV,ϕ]
  ·rw[ø jt]
 have q2:∀a∈õ q k H,∀H'∈Ô H (2*H),bF a H'=∑m∈À 1 H',â (a+m):=by intro a ha H' lx;have kH:Œ q k H a:=(Á.mp ha).2;rw[ċ]at lx;rw[l0 a H'];refine Å rfl fun m hm=>?_;have et:=(Ã.mp hm).1;have n5:m∈À 1 (2*H):=Ã.mpr ⟨et,(Ã.mp hm).2.trans lx.2⟩;obtain⟨AK,j3⟩:=bh vo χ â Ϭ kH n5;let d0:=cU (a+m) (q^k);have mz:d0∈(q^(k-1)).divisors:=Ϸ.mpr ⟨AK,(ű Ŗ _).ne'⟩;rw[bg d0 (fun d hd sj=>dC a m d et hd sj) (fun h=>(h mz).elim)];rw[ĉ (ϸ _ _),←j3]
 have q1:∀a H',H'∈Ô H (2*H)→‖bF a H'‖≤2*(H:ℝ):=by
  intro a H' lx;rw[ċ]at lx;rw[l0 a H'];have DB:∀m∈À 1 H',‖∑d∈(q^(k-1)).divisors,if d∣a+m then â d*χ (((a+m)/d:ℕ):Ñ q)else 0‖≤1:=by
   intro m hm;have et:=(Ã.mp hm).1;let d0:=cU (a+m) (q^k);by_cases mz:d0∈(q^(k-1)).divisors;·rw[bg d0 (fun d hd sj=>dC a m d et hd sj) (fun h=>(h mz).elim),ĉ (ϸ _ _),ç,ι d0 (bM _ (by omega)),Ċ];exact ñ χ _
   ·have f5:∑d∈(q^(k-1)).divisors,(if d∣a+m then â d*χ (((a+m)/d:ℕ):Ñ q)else 0)=0:=Ş fun d hd=>dC a m d et hd (fun ϭ=>mz (by dsimp[d0];rwa[←ϭ]));rw[f5,jA];norm_num
  calc‖∑m∈À 1 H',∑d∈(q^(k-1)).divisors,if d∣a+m then â d*χ (((a+m)/d:ℕ):Ñ q)else 0‖≤∑m∈À 1 H',‖∑d∈(q^(k-1)).divisors,if d∣a+m then â d*χ (((a+m)/d:ℕ):Ñ q)else 0‖:=Ħ _ _
  _≤∑_m∈À 1 H',(1:ℝ):=Í DB
  _=(H':ℝ):=by simp[ŀ,show H'+1-1=H' by omega]
  _≤2*(H:ℝ):=by exact_mod_cast lx.2
 have uX:=eO (k:=k) (H:=H) Ŗ;have qL:(1/(H:ℝ))*∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖bF a H'‖^2≤(bS+1)*((q^k:ℕ):ℝ):=by
  have aI:∑a∈À 1 (q^k),(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2=(∑a∈õ q k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2)+(∑a∈(À 1 (q^k)).filter (fun a:ℕ=>¬Œ q k H a),(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2):=(f3 (À 1 (q^k)) (fun a=>Œ q k H a) _).symm;have Ic:∑a∈õ q k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2≤bS*((q^k:ℕ):ℝ):=by have ϭ:∑a∈õ q k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2=∑a∈õ q k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (a+m)‖^2:=Å rfl fun a ha=>ŭ ((1/(H:ℝ))*·) (Å rfl fun H' lx=>by rw[q2 a ha H' lx]);rw[ϭ];exact qK
  have EM:∑a∈(À 1 (q^k)).filter (fun a:ℕ=>¬Œ q k H a),(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2≤((q^k:ℕ):ℝ):=by
   have a':∀a∈(À 1 (q^k)).filter (fun a:ℕ=>¬Œ q k H a),(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2≤4*(H:ℝ)^2:=by
    intro a _;calc(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2≤(1/(H:ℝ))*∑KR∈Ô H (2*H),(4*(H:ℝ)^2):=by refine Ç (Í fun H' lx=>?_) (by positivity);have h1:=q1 a H' lx;nlinarith[ô (bF a H')]
    _=(1/(H:ℝ))*((H:ℝ)*(4*(H:ℝ)^2)):=by rw[Ę,i6,show 2*H-H=H by omega,ŗ]
    _=4*(H:ℝ)^2:=by field_simp[e_.ne']
   have Fo:8*(H:ℝ)^3*(q:ℝ)≤(2:ℝ)^k:=by
    have Ag:Ϙ 2 (64*H^3*q+10)≤k:=Ĉ (ę _ _) hk;have h1:64*H^3*q+10≤2^k:=(du (by norm_num) _).trans (Ο (by norm_num) Ag);have Pm:(64*(H:ℝ)^3*(q:ℝ)+10)≤(2:ℝ)^k:=by exact_mod_cast h1
    have gA:0≤(H:ℝ)^3*(q:ℝ):=by positivity
    linarith
   calc
   ∑a∈(À 1 (q^k)).filter (fun a:ℕ=>¬Œ q k H a),(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2≤(((À 1 (q^k)).filter (fun a:ℕ=>¬Œ q k H a)).card:ℝ)*(4*(H:ℝ)^2):=by
    calc _≤∑_a∈(À 1 (q^k)).filter (fun a:ℕ=>¬Œ q k H a),(4*(H:ℝ)^2):=Í a'
    _=_:=by simp
   _≤((2*(H:ℝ)*(q:ℝ))*(((q^k:ℕ):ℝ)/((2:ℝ)^k)))*(4*(H:ℝ)^2):=Ë uX (by positivity)
   _=(8*(H:ℝ)^3*(q:ℝ)/(2:ℝ)^k)*((q^k:ℕ):ℝ):=by ring
   _≤1*((q^k:ℕ):ℝ):=by refine Ë ?_ Ĳ.le;rw[ό (by positivity)];exact Fo
   _=((q^k:ℕ):ℝ):=Ċ _
  have IX:(1/(H:ℝ))*∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖bF a H'‖^2=∑a∈À 1 (q^k),(1/(H:ℝ))*∑H'∈Ô H (2*H),‖bF a H'‖^2:=by rw[đ,Ü]
  rw[IX,aI];linarith
 have xF:∀H':ℕ,∑a∈À 1 (q^k),‖bF a H'‖^2=∑d∈(q^(k-1)).divisors,∑a∈À 1 (q^k),‖Sd d a H'‖^2:=fun H'=>fg zI vo χ e5 â ι;have uq:∀i∈É L,q^i≤H/2:=by
  intro i hi;rw[ð]at hi;have Nw:q^(2*L)+4≤H:=Ĉ (ę _ _) hH;have jd:2*q^i≤q^(2*L):=by
   have h1:q^i*q≤q^(2*L):=by rw[←ag];exact Ο Ŗ (by omega)
   calc 2*q^i=q^i*2:=by ring
   _≤q^i*q:=da _ zI
   _≤q^(2*L):=h1
  omega
 have zE:∀i∈É L,q^i∈(q^(k-1)).divisors:=by intro i hi;rw[ð]at hi;exact Ϸ.mpr ⟨f1 q (by dsimp[kq]at hk;omega),(ű Ŗ _).ne'⟩
 have Da:∑i∈É L,(1/(H:ℝ))*∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2≤(bS+1)*((q^k:ℕ):ℝ):=by
  have h1:∀H'∈Ô H (2*H),∑i∈É L,∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2≤∑a∈À 1 (q^k),‖bF a H'‖^2:=by
   intro H' _;rw[xF H'];have pm:∑i∈É L,∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2=∑d∈(É L).image (fun i:ℕ=>q^i),∑a∈À 1 (q^k),‖Sd d a H'‖^2:=by symm;exact Ĭ fun _ _ _ _ ϭ=>Nat.pow_right_injective (by omega:2≤q) ϭ
   rw[pm];refine Ð (fun d hd=>?_) (fun _ _ _=>ą fun _ _=>ĝ _);rcases ù.mp hd with⟨i,hi,rfl⟩;exact zE i hi
  calc∑i∈É L,(1/(H:ℝ))*∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2=(1/(H:ℝ))*∑H'∈Ô H (2*H),∑i∈É L,∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2:=by rw[←Ü,đ]
  _≤(1/(H:ℝ))*∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖bF a H'‖^2:=Ç (Í h1) (by positivity)
  _≤(bS+1)*((q^k:ℕ):ℝ):=qL
 let cA:=Ô H (H+H/2);have Ch:(H/2:ℕ)=cA.card:=by dsimp[cA];rw[i6];omega
 have Ff:1≤cA.card:=by omega
 have FZ:∑H'∈cA,∑i∈É L,∑a∈À 1 (q^k),‖Sd (q^i) a (H'+q^i)-Sd (q^i) a H'‖^2≤4*(H:ℝ)*(bS+1)*((q^k:ℕ):ℝ):=by
  have DC:∀i∈É L,∑H'∈cA,∑a∈À 1 (q^k),‖Sd (q^i) a (H'+q^i)-Sd (q^i) a H'‖^2≤4*∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2:=by
   intro i hi;have R2:=uq i hi;have h1:∑H'∈cA,∑a∈À 1 (q^k),‖Sd (q^i) a (H'+q^i)-Sd (q^i) a H'‖^2≤2*(∑H'∈cA,∑a∈À 1 (q^k),‖Sd (q^i) a (H'+q^i)‖^2)+2*(∑H'∈cA,∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2):=by rw[Ü,Ü,←ā];refine Í fun H' _=>?_;rw[Ü,Ü,←ā];refine Í fun a _=>?_;have gJ:=bA (Sd (q^i) a (H'+q^i)) (Sd (q^i) a H');nlinarith[ĝ (‖Sd (q^i) a (H'+q^i)‖-‖Sd (q^i) a H'‖),ô (Sd (q^i) a (H'+q^i)-Sd (q^i) a H')]
   have BP:∑H'∈cA,∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2≤∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2:=Ð (Finset.Ioc_subset_Ioc_right (by omega)) (fun _ _ _=>ą fun _ _=>ĝ _);have ta:∑H'∈cA,∑a∈À 1 (q^k),‖Sd (q^i) a (H'+q^i)‖^2≤∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2:=by
    have pm:∑H'∈cA,∑a∈À 1 (q^k),‖Sd (q^i) a (H'+q^i)‖^2=∑Pr∈cA.image (fun H'=>H'+q^i),∑a∈À 1 (q^k),‖Sd (q^i) a Pr‖^2:=by symm;exact Ĭ (fun _ _ _ _ h=>by omega)
    rw[pm];refine Ð (fun Pr NA=>?_) (fun _ _ _=>ą fun _ _=>ĝ _);rcases ù.mp NA with⟨H',lx,rfl⟩;rw[ċ]at lx⊢;omega
   linarith
  rw[đ];calc∑i∈É L,∑H'∈cA,∑a∈À 1 (q^k),‖Sd (q^i) a (H'+q^i)-Sd (q^i) a H'‖^2≤∑i∈É L,4*∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2:=Í DC
  _=4*(H:ℝ)*∑i∈É L,(1/(H:ℝ))*∑H'∈Ô H (2*H),∑a∈À 1 (q^k),‖Sd (q^i) a H'‖^2:=by rw[Ü];refine Å rfl fun _ _=>by field_simp[e_.ne']
  _≤4*(H:ℝ)*((bS+1)*((q^k:ℕ):ℝ)):=Ç Da (by positivity)
  _=4*(H:ℝ)*(bS+1)*((q^k:ℕ):ℝ):=by ring
 have El:∃H0'∈cA,∑i∈É L,∑a∈À 1 (q^k),‖Sd (q^i) a (H0'+q^i)-Sd (q^i) a H0'‖^2≤16*(bS+1)*((q^k:ℕ):ℝ):=by
  by_contra nx;push Not at nx;have e7:(cA.card:ℝ)*(16*(bS+1)*((q^k:ℕ):ℝ))<∑H'∈cA,∑i∈É L,∑a∈À 1 (q^k),‖Sd (q^i) a (H'+q^i)-Sd (q^i) a H'‖^2:=by
   calc(cA.card:ℝ)*(16*(bS+1)*((q^k:ℕ):ℝ))=∑KR∈cA,(16*(bS+1)*((q^k:ℕ):ℝ)):=by simp
   _<_:=Finset.sum_lt_sum_of_nonempty (yF.mp (by omega)) nx
  have I3:(H:ℝ)/4≤(cA.card:ℝ):=by
   have:H≤4*cA.card:=by omega
   have hR:(H:ℝ)≤4*(cA.card:ℝ):=by exact_mod_cast this
   linarith
  have gA:0≤16*(bS+1)*((q^k:ℕ):ℝ):=by positivity
  have QG:4*(H:ℝ)*(bS+1)*((q^k:ℕ):ℝ)≤(cA.card:ℝ)*(16*(bS+1)*((q^k:ℕ):ℝ)):=by nlinarith
  linarith
 obtain⟨H0',_,Bc⟩:=El;have Lr:(L:ℝ)*(((q^k:ℕ):ℝ)/(2*(q:ℝ)))≤16*(bS+1)*((q^k:ℕ):ℝ):=by
  calc(L:ℝ)*(((q^k:ℕ):ℝ)/(2*(q:ℝ)))=∑_i∈É L,(((q^k:ℕ):ℝ)/(2*(q:ℝ))):=by simp
  _≤∑i∈É L,∑a∈À 1 (q^k),‖Sd (q^i) a (H0'+q^i)-Sd (q^i) a H0'‖^2:=by refine Í fun i hi=>?_;rw[ð]at hi;exact eN (k:=k) (i:=i) (H0':=H0') Ŗ (by dsimp[kq]at hk;omega) χ
  _≤16*(bS+1)*((q^k:ℕ):ℝ):=Bc
 have O8:(L:ℝ)≤32*(q:ℝ)*(bS+1):=by
  have h1:(L:ℝ)/(2*(q:ℝ))≤16*(bS+1):=by
   have dn:((L:ℝ)/(2*(q:ℝ)))*((q^k:ℕ):ℝ)≤(16*(bS+1))*((q^k:ℕ):ℝ):=by linarith[show(L:ℝ)*(((q^k:ℕ):ℝ)/(2*(q:ℝ)))=((L:ℝ)/(2*(q:ℝ)))*((q^k:ℕ):ℝ)by ring]
   exact le_of_mul_le_mul_right dn Ĳ
  have Rv:(0:ℝ)<2*(q:ℝ):=by positivity
  rw[ĩ Rv]at h1;linarith
 have O9:32*(q:ℝ)*(bS+1)<(L:ℝ):=by dsimp[L];push_cast;linarith[Υ (32*(q:ℝ)*(bS+1))]
 linarith
end
section
open scoped BigOperators Topology
open Filter MeasureTheory
open Classical
abbrev Ŀ:=ℕ→ez (0:ℂ) 1
def Ý(z:Ŀ)(n:ℕ):ℂ:=if n=0 then 0 else n.factorization.prod fun p a=>(z p).1^a
lemma ft(z:Ŀ):Ý z 0=0:=by simp[Ý]
lemma ko(z:Ŀ):Ý z 1=1:=by simp[Ý]
lemma kp(z:Ŀ)(m n:ℕ):Ý z (m*n)=Ý z m*Ý z n:=by
 by_cases hm:m=0;·subst hm;simp[Ý]
 by_cases hn:n=0;·subst hn;simp[Ý]
 have pg:m*n≠0:=c9 hm hn;simp only[Ý,hm,hn,pg,↓ĵ,cm hm hn];exact o0 (fun _=>oe _) (fun _ _ _=>RG _ _ _)
def mS(z:Ŀ):ℕ→*₀ ℂ where toFun:=Ý z;map_zero':=ft z;map_one':=ko z;map_mul':=kp z
lemma a4(z:Ŀ){n:ℕ}(hn:1≤n):‖Ý z n‖=1:=by
 have kh:n≠0:=by omega
 simp only[Ý,kh,↓ĵ,pR,l6];refine BE fun p _=>?_;rw[Bu];have K7:‖(z p).1‖=1:=by simpa[Metric.mem_sphere,dist_zero_right]using(z p).2
 rw[K7,fM]
lemma bi(n:ℕ):Ł (fun z:Ŀ=>Ý z n):=by
 by_cases kh:n=0;·subst kh;simp only[ft];exact Ĕ
 ·simp only[Ý,kh,↓ĵ,pR];exact continuous_finset_prod _ fun p _=>(ke.comp (continuous_apply p)).pow _
lemma iI(f:ℕ→ℂ)(n H':ℕ):∑m∈À 1 H',f (n+m)=(∑k∈À 1 (n+H'),f k)-∑k∈À 1 n,f k:=by
 have aI:À 1 (n+H')=À 1 n∪(À 1 H').map (jD n):=by
  ext k;simp only[Ã,ŏ,ŵ,a6];constructor
  ·intro⟨jZ,vo⟩;by_cases B6:k≤n;·exact Or.inl ⟨jZ,B6⟩
   ·exact Or.inr ⟨k-n,⟨by omega,by omega⟩,by omega⟩
  ·rintro(⟨h1,h2⟩|⟨m,⟨et,qA⟩,rfl⟩)<;>omega
 have cR:eZ (À 1 n) ((À 1 H').map (jD n)):=by rw[Ŭ];intro k jZ vo;simp only[Ã,ŵ,a6]at jZ vo;rcases vo with⟨m,⟨et,_⟩,rfl⟩;omega
 rw[aI,Ŧ cR,rv];simp only[a6,Ū]
lemma ϱ{σ:ℝ}(fj:1<σ):∑' n:ℕ,(if n=0 then(0:ℝ)else(n:ℝ)^(-σ))≤1+1/(σ-1):=by
 have eM:ê (fun n:ℕ=>if n=0 then(0:ℝ)else(n:ℝ)^(-σ)):=by
  have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
  exact h1.of_nonneg_of_le (fun n=>by split_ifs<;>positivity) (fun n=>by split_ifs<;>[positivity;exact ň])
 have cy:∀k:ℕ,2≤k→(k:ℝ)^(-σ)≤(((k-1:ℕ):ℝ)^(1-σ)-(k:ℝ)^(1-σ))/(σ-1):=by
  intro k hk;have pj:(0:ℝ)<((k-1:ℕ):ℝ):=by exact_mod_cast(show 0<k-1 by omega)
  have xo:(k:ℝ)=((k-1:ℕ):ℝ)+1:=by exact_mod_cast(show k=(k-1)+1 by omega)
  have bD:((k-1:ℕ):ℝ)<(k:ℝ):=by linarith
  have kP:Ą (fun x:ℝ=>x^(1-σ)) (ò ((k-1:ℕ):ℝ) (k:ℝ)):=fun x hx=>(cb x (1-σ) (Or.inl (ä pj hx.1).ne')).continuousWithinAt;have dg:∀x∈i3 ((k-1:ℕ):ℝ) (k:ℝ),è (fun t:ℝ=>t^(1-σ)) ((1-σ)*x^(-σ)) x:=by intro x hx;have Gt:0<x:=ä pj hx.1.le;have h:=gf (p:=1-σ) (Or.inl Gt.ne');convert h using 1;ring
  obtain⟨c,⟨me,vp⟩,iS⟩:=sM (fun x:ℝ=>x^(1-σ)) (fun x=>(1-σ)*x^(-σ)) bD kP dg;have ps:(k:ℝ)-((k-1:ℕ):ℝ)=1:=by linarith
  rw[ps,Gc]at iS;have ig:(k:ℝ)^(-σ)≤c^(-σ):=ÿ (ä pj me.le) vp.le (by linarith);rw[Ţ (by linarith:0<σ-1)];nlinarith
 have e6:∀N:ℕ,∑n∈É (N+1),(if n=0 then(0:ℝ)else(n:ℝ)^(-σ))≤1+1/(σ-1):=by
  intro N;rcases Nat.eq_zero_or_pos N with rfl|hN;·simp;positivity
  have aI:∑n∈É (N+1),(if n=0 then(0:ℝ)else(n:ℝ)^(-σ))=1+∑k∈À 2 N,(k:ℝ)^(-σ):=by
   have h1:É (N+1)=insert 0 (insert 1 (À 2 N)):=by ext k;simp only[ð,Ć,Ã];omega
   rw[h1,û (by simp),û (by simp)];simp only[↓ĵ,one_ne_zero,ϐ,FF,dS];congr 1;refine Å rfl fun k hk=>?_;have rg:k≠0:=by have:=(Ã.mp hk).1;omega
   simp[rg]
  rw[aI];have FN:∑k∈À 2 N,(k:ℝ)^(-σ)≤1/(σ-1):=by
   by_cases E4:N<2;·have MQ:À 2 N=∅:=RW (by omega);rw[MQ,sum_empty];positivity
   push Not at E4;calc∑k∈À 2 N,(k:ℝ)^(-σ)≤∑k∈À 2 N,(((k-1:ℕ):ℝ)^(1-σ)-(k:ℝ)^(1-σ))/(σ-1):=Í fun k hk=>cy k (Ã.mp hk).1
   _=(∑k∈À 2 N,(((k-1:ℕ):ℝ)^(1-σ)-(k:ℝ)^(1-σ)))/(σ-1):=by rw[jn]
   _=(1-(N:ℝ)^(1-σ))/(σ-1):=by
    congr 1;have v5:∀M:ℕ,2≤M→∑k∈À 2 M,(((k-1:ℕ):ℝ)^(1-σ)-(k:ℝ)^(1-σ))=1-(M:ℝ)^(1-σ):=by
     intro M hM;induction M,hM using Ś with
     |base=>simp
     |succ m hm ih=>
      have cv:À 2 (m+1)=insert (m+1) (À 2 m):=by ext j;simp only[Ã,Ć];omega
      rw[cv,û (by simp),ih];simp only[gx];ring
    exact v5 N E4
   _≤1/(σ-1):=by apply ý _ (by linarith);linarith[Ó (È N) (1-σ)]
  linarith
 have ht:=eM.hasSum.tendsto_sum_nat.comp (ai 1);exact mG ht (Ú e6)
lemma gC(μ:i7 Ŀ)(B:ℝ)(KP:0≤B)(hB:∀n:ℕ,∫z,‖∑k∈À 1 n,Ý z k‖^2∂(μ:aG Ŀ)≤B)(Q:ℝ)(hQ:1≤Q)(pb:∀X:ℕ,Q≤(X:ℝ)→(μ:aG Ŀ) {z:Ŀ|¬∃(q:ℕ)(χ:Ò ℂ q)(t:ℝ),1≤q∧(q:ℝ)≤Q∧|t|≤Q*(X:ℝ)∧∑p∈(À 1 X).filter Õ,(1-(Ý z p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ)≤Q}≤Ă (1/8))(H:ℕ)(hH:4≤H)(δ:ℝ)(kr:0<δ)(X:ℕ)(b_:100≤X)(A3:Q≤(X:ℝ))(Q8:Q≤(⌊(X:ℝ)^δ⌋₊:ℝ)):let Û:ℝ:=1+1/Real.log (X:ℝ);let Ķ:ℕ:=max 1 ⌈(X:ℝ)^(2*δ)⌉₊;∃cZ:Ŀ,(∀H'∈Ô H (2*H),ê (fun n:ℕ=>if n<Ķ then(0:ℝ)else‖∑m∈À 1 H',Ý cZ (n+m)‖^2*(n:ℝ)^(-Û)))∧((1/(H:ℝ))*∑H'∈Ô H (2*H),∑' n:ℕ,(if n<Ķ then(0:ℝ)else‖∑m∈À 1 H',Ý cZ (n+m)‖^2*(n:ℝ)^(-Û))≤16*(B+1)*Real.log (X:ℝ))∧(∃(q:ℕ)(χ:Ò ℂ q)(t:ℝ),1≤q∧(q:ℝ)≤Q∧|t|≤Q*(X:ℝ)∧∑p∈(À 1 X).filter Õ,(1-(Ý cZ p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ)≤Q)∧(∃(q':ℕ)(jF:Ò ℂ q')(t':ℝ),1≤q'∧(q':ℝ)≤Q∧|t'|≤Q*(⌊(X:ℝ)^δ⌋₊:ℝ)∧∑p∈(À 1 ⌊(X:ℝ)^δ⌋₊).filter Õ,(1-(Ý cZ p*ľ (jF (p:Ñ q'))*Æ (-Â*t'*Real.log (p:ℝ))).re)/(p:ℝ)≤Q):=by
 intro Û Ķ;have df:1<Real.log (X:ℝ):=by
  have lv:(100:ℝ)≤(X:ℝ):=by exact_mod_cast b_
  have h1:Ä 1<(X:ℝ):=by linarith[Š]
  exact(Ϥ (by exact_mod_cast(show 0<X by omega))).mpr h1
 have Ī:0<Real.log (X:ℝ):=by linarith
 have lj:1<Û:=by simp only[Û];linarith[show 0<1/Real.log (X:ℝ)by positivity]
 let ν:aG Ŀ:=(μ:aG Ŀ);have je:∀M:ℕ,bO (fun z:Ŀ=>‖∑k∈À 1 M,Ý z k‖^2) ν:=by
  intro M;have kP:Ł (fun z:Ŀ=>‖∑k∈À 1 M,Ý z k‖^2):=((ah _ fun k _=>bi k).norm).pow 2;refine rt (Ka ((M:ℝ)^2)) kP.aestronglyMeasurable (Ú fun z=>?_);rw[ã (ĝ _)];have gJ:‖∑k∈À 1 M,Ý z k‖≤(M:ℝ):=by
   calc‖∑k∈À 1 M,Ý z k‖≤∑k∈À 1 M,‖Ý z k‖:=Ħ _ _
   _=∑_k∈À 1 M,(1:ℝ):=Å rfl fun k hk=>a4 z (Ã.mp hk).1
   _=(M:ℝ):=by simp
  exact Þ (ô _) gJ 2
 have jY:∀n H':ℕ,bO (fun z:Ŀ=>‖∑m∈À 1 H',Ý z (n+m)‖^2) ν∧∫z,‖∑m∈À 1 H',Ý z (n+m)‖^2∂ν≤4*B:=by
  intro n H';have kP:Ł (fun z:Ŀ=>‖∑m∈À 1 H',Ý z (n+m)‖^2):=((ah _ fun m _=>bi (n+m)).norm).pow 2;have hint:bO (fun z:Ŀ=>‖∑m∈À 1 H',Ý z (n+m)‖^2) ν:=by
   refine rt (Ka ((H':ℝ)^2)) kP.aestronglyMeasurable (Ú fun z=>?_);rw[ã (ĝ _)];have gJ:‖∑m∈À 1 H',Ý z (n+m)‖≤(H':ℝ):=by
    calc‖∑m∈À 1 H',Ý z (n+m)‖≤∑m∈À 1 H',‖Ý z (n+m)‖:=Ħ _ _
    _=∑_m∈À 1 H',(1:ℝ):=Å rfl fun m hm=>a4 z (by have:=(Ã.mp hm).1;omega)
    _=(H':ℝ):=by simp
   exact Þ (ô _) gJ 2
  refine⟨hint,?_⟩;have yL:∀z:Ŀ,‖∑m∈À 1 H',Ý z (n+m)‖^2≤2*‖∑k∈À 1 (n+H'),Ý z k‖^2+2*‖∑k∈À 1 n,Ý z k‖^2:=by intro z;rw[iI];have gJ:=bA (∑k∈À 1 (n+H'),Ý z k) (∑k∈À 1 n,Ý z k);nlinarith[ĝ (‖∑k∈À 1 (n+H'),Ý z k‖-‖∑k∈À 1 n,Ý z k‖),ô (∑k∈À 1 (n+H'),Ý z k-∑k∈À 1 n,Ý z k)]
  have ng:bO (fun z:Ŀ=>2*‖∑k∈À 1 (n+H'),Ý z k‖^2+2*‖∑k∈À 1 n,Ý z k‖^2) ν:=((je (n+H')).const_mul 2).add ((je n).const_mul 2);calc∫z,‖∑m∈À 1 H',Ý z (n+m)‖^2∂ν≤∫z,(2*‖∑k∈À 1 (n+H'),Ý z k‖^2+2*‖∑k∈À 1 n,Ý z k‖^2)∂ν:=integral_mono hint ng yL
  _=2*(∫z,‖∑k∈À 1 (n+H'),Ý z k‖^2∂ν)+2*(∫z,‖∑k∈À 1 n,Ý z k‖^2∂ν):=by rw[integral_add ((je _).const_mul 2) ((je _).const_mul 2),ŕ,ŕ]
  _≤2*B+2*B:=by linarith[hB (n+H'),hB n]
  _=4*B:=by ring
 let pH:ℕ→Ŀ→ℝ:=fun n z=>if n<Ķ then 0 else((1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',Ý z (n+m)‖^2)*(n:ℝ)^(-Û);let l4:Ŀ→ENNReal:=fun z=>∑' n:ℕ,Ă (pH n z);have tI:∀n z,0≤pH n z:=by
  intro n z;simp only[pH];split_ifs;·exact ň
  ·exact aQ (aQ (by positivity) (ą fun _ _=>ĝ _)) (Ó (È _) _)
 have tJ:∀n,Ł (pH n):=by
  intro n;simp only[pH];split_ifs;·exact Ĕ
  ·exact((Ĕ.mul (ah _ fun H' _=>((ah _ fun m _=>bi (n+m)).norm).pow 2))).mul Ĕ
 have EN:∀n,bO (pH n) ν:=by
  intro n;simp only[pH];split_ifs;·exact integrable_zero _ _ _
  ·exact((y0 _ fun H' _=>(jY n H').1).const_mul _).mul_const _
 have Bd:AEMeasurable l4 ν:=KU fun n=>(nU.comp (tJ n)).aemeasurable;have Be:∫⁻z,l4 z∂ν≤Ă (8*(B+1)*Real.log (X:ℝ)):=by
  have Lm:∫⁻z,l4 z∂ν=∑' n:ℕ,∫⁻z,Ă (pH n z)∂ν:=lintegral_tsum fun n=>(nU.comp (tJ n)).aemeasurable;rw[Lm];have iP:∀n:ℕ,∫⁻z,Ă (pH n z)∂ν≤Ă (if n=0 then 0 else(4*B)*(n:ℝ)^(-Û)):=by
   intro n;rw[←ofReal_integral_eq_lintegral_ofReal (EN n) (Ú (tI n))];apply os;by_cases bD:n<Ķ;·simp only[pH,bD,↓ĵ,integral_zero];split_ifs<;>positivity
   ·have kh:n≠0:=by have:1≤Ķ:=Ě _ _;omega
    simp only[pH,bD,kh,↓ĵ];rw[integral_mul_const,ŕ,mj _ fun H' _=>(jY n H').1];have M_:(1/(H:ℝ))*∑H'∈Ô H (2*H),∫z,‖∑m∈À 1 H',Ý z (n+m)‖^2∂ν≤4*B:=by
     calc(1/(H:ℝ))*∑H'∈Ô H (2*H),∫z,‖∑m∈À 1 H',Ý z (n+m)‖^2∂ν≤(1/(H:ℝ))*∑KR∈Ô H (2*H),(4*B):=by apply Ç _ (by positivity);exact Í fun H' _=>(jY n H').2
     _=(1/(H:ℝ))*((H:ℝ)*(4*B)):=by rw[Ę,i6,show 2*H-H=H by omega,ŗ]
     _=4*B:=by
      have e_:(H:ℝ)≠0:=by exact_mod_cast(show H≠0 by omega)
      field_simp[e_]
    exact Ë M_ (Ó (È _) _)
  have v9:ê (fun n:ℕ=>if n=0 then(0:ℝ)else(4*B)*(n:ℝ)^(-Û)):=by
   have h1:ê (fun n:ℕ=>(n:ℝ)^(-Û)):=by simpa[ü (È _)]using(ì.mpr lj)
   exact(h1.mul_left (4*B)).of_nonneg_of_le (fun n=>by split_ifs<;>positivity) (fun n=>by split_ifs<;>[positivity;exact ň])
  calc∑' n:ℕ,∫⁻z,Ă (pH n z)∂ν≤∑' n:ℕ,Ă (if n=0 then(0:ℝ)else(4*B)*(n:ℝ)^(-Û)):=ENNReal.tsum_le_tsum iP
  _=Ă (∑' n:ℕ,if n=0 then(0:ℝ)else(4*B)*(n:ℝ)^(-Û)):=(eB (fun n=>by split_ifs<;>positivity) v9).symm
  _≤Ă (8*(B+1)*Real.log (X:ℝ)):=by
   apply os;have j3:(∑' n:ℕ,if n=0 then(0:ℝ)else(4*B)*(n:ℝ)^(-Û))=(4*B)*∑' n:ℕ,if n=0 then(0:ℝ)else(n:ℝ)^(-Û):=by rw[←au];congr 1;ext n;split_ifs<;>ring
   rw[j3];have vI:=ϱ lj;have kx:1/(Û-1)=Real.log (X:ℝ):=by simp only[Û,Ū,gt]
   rw[kx]at vI;nlinarith
 let ik:ENNReal:=Ă (16*(B+1)*Real.log (X:ℝ));let od:q9 Ŀ:={z:Ŀ|ik≤l4 z};let oc:q9 Ŀ:={z:Ŀ|¬∃(q:ℕ)(χ:Ò ℂ q)(t:ℝ),1≤q∧(q:ℝ)≤Q∧|t|≤Q*(X:ℝ)∧∑p∈(À 1 X).filter Õ,(1-(Ý z p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ)≤Q};let ob:q9 Ŀ:={z:Ŀ|¬∃(q':ℕ)(jF:Ò ℂ q')(t':ℝ),1≤q'∧(q':ℝ)≤Q∧|t'|≤Q*(⌊(X:ℝ)^δ⌋₊:ℝ)∧∑p∈(À 1 ⌊(X:ℝ)^δ⌋₊).filter Õ,(1-(Ý z p*ľ (jF (p:Ñ q'))*Æ (-Â*t'*Real.log (p:ℝ))).re)/(p:ℝ)≤Q};have JK:ν od≤Ă (1/2):=by
  have HF:=mul_meas_ge_le_lintegral₀ Bd ik;have x2:(0:ℝ)<16*(B+1)*Real.log (X:ℝ):=by positivity
  have ET:ik≠0:=by simp[ik,x2]
  have x3:ik≠⊤:=ENNReal.ofReal_ne_top;have qJ:Ă (8*(B+1)*Real.log (X:ℝ))=ik*Ă (1/2):=by rw[←ENNReal.ofReal_mul (by positivity)];congr 1;ring
  have al:ik*ν od≤ ik*Ă (1/2):=by
   calc ik*ν od≤∫⁻z,l4 z∂ν:=HF
   _≤Ă (8*(B+1)*Real.log (X:ℝ)):=Be
   _=ik*Ă (1/2):=qJ
  exact(ENNReal.mul_le_mul_iff_right ET x3).mp al
 have JJ:ν oc≤Ă (1/8):=pb X A3;have JI:ν ob≤Ă (1/8):=pb ⌊(X:ℝ)^δ⌋₊ Q8;have gl:ν (od∪oc∪ob)<1:=by
  have h1:ν (od∪oc∪ob)≤ν od+ν oc+ν ob:=(J8 _ _).trans (bK (J8 _ _) ň);have h2:ν od+ν oc+ν ob≤Ă (3/4):=by
   calc ν od+ν oc+ν ob≤Ă (1/2)+Ă (1/8)+Ă (1/8):=bK (bK JK JJ) JI
   _=Ă (3/4):=by rw[←sV (by norm_num) (by norm_num),←sV (by norm_num) (by norm_num)];congr 1;norm_num
  have h3:Ă (3/4)<Ă 1:=ENNReal.ofReal_lt_ofReal_iff (by norm_num)|>.mpr (by norm_num);rw[ENNReal.ofReal_one]at h3;exact bo (h1.trans h2) h3
 have Ir:∃cZ:Ŀ,cZ∉od∪oc∪ob:=by by_contra nx;push Not at nx;have GD:od∪oc∪ob=Set.univ:=Set.eq_univ_iff_forall.mpr nx;rw[GD,measure_univ]at gl;exact lt_irrefl 1 gl
 rcases Ir with⟨cZ,vG⟩;have B2:l4 cZ< ik:=RL (fun h=>vG (Or.inl (Or.inl h)));have B1:cZ∉oc:=fun h=>vG (Or.inl (Or.inr h));have B0:cZ∉ob:=fun h=>vG (Or.inr h);simp only[oc,ob,nJ,not_not]at B1 B0;have lZ:ê (fun n:ℕ=>pH n cZ):=by have DL:l4 cZ≠⊤:=ne_top_of_lt B2;exact(eB (fun n=>tI n cZ)|>fun _=>ENNReal.summable_toReal DL).congr fun n=>ENNReal.toReal_ofReal (tI n cZ)
 have sA:∑' n:ℕ,pH n cZ≤16*(B+1)*Real.log (X:ℝ):=by have ϭ:Ă (∑' n:ℕ,pH n cZ)=l4 cZ:=eB (fun n=>tI n cZ) lZ;have z':Ă (∑' n:ℕ,pH n cZ)≤ ik:=ϭ▸B2.le;exact(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp z'
 have tU:∀H'∈Ô H (2*H),ê (fun n:ℕ=>if n<Ķ then(0:ℝ)else‖∑m∈À 1 H',Ý cZ (n+m)‖^2*(n:ℝ)^(-Û)):=by
  intro H' lx;refine(lZ.mul_left (H:ℝ)).of_nonneg_of_le (fun n=>by split_ifs<;>positivity) (fun n=>?_);simp only[pH];split_ifs;·simp
  ·have e_:(0:ℝ)<(H:ℝ):=by exact_mod_cast(show 0<H by omega)
   have z9:‖∑m∈À 1 H',Ý cZ (n+m)‖^2≤∑j∈Ô H (2*H),‖∑m∈À 1 j,Ý cZ (n+m)‖^2:=a_ (f:=fun j=>‖∑m∈À 1 j,Ý cZ (n+m)‖^2) (fun _ _=>ĝ _) lx;have ϭ:(H:ℝ)*(((1/(H:ℝ))*∑j∈Ô H (2*H),‖∑m∈À 1 j,Ý cZ (n+m)‖^2)*(n:ℝ)^(-Û))=(∑j∈Ô H (2*H),‖∑m∈À 1 j,Ý cZ (n+m)‖^2)*(n:ℝ)^(-Û):=by field_simp[e_.ne']
   rw[ϭ];exact Ë z9 (Ó (È _) _)
 refine⟨cZ,tU,?_,B1,B0⟩;have ku:(1/(H:ℝ))*∑H'∈Ô H (2*H),∑' n:ℕ,(if n<Ķ then(0:ℝ)else‖∑m∈À 1 H',Ý cZ (n+m)‖^2*(n:ℝ)^(-Û))=∑' n:ℕ,pH n cZ:=by
  rw[←c_ tU,←au];congr 1;ext n;simp only[pH];split_ifs;·simp
  ·rw[←ŧ,ř]
 rw[ku];exact sA
def bU(v:ℕ→ℂ):ℕ→*₀ ℂ where
 toFun n:=if n=0 then 0 else n.factorization.prod fun p a=>(v p)^a;map_zero':=by simp
 map_one':=by simp
 map_mul' m n:=by
  by_cases hm:m=0;·subst hm;simp
  by_cases hn:n=0;·subst hn;simp
  have pg:m*n≠0:=c9 hm hn;simp only[hm,hn,pg,↓ĵ,cm hm hn];exact o0 (fun _=>oe _) (fun _ _ _=>RG _ _ _)
lemma as(v:ℕ→ℂ){p:ℕ}(hp:p.Prime):bU v p=v p:=by simp only[bU,Ν,cj,hp.ne_zero,↓ĵ,hp.factorization];rw[Finsupp.prod_single_index (h:=fun q a=>(v q)^a) (oe _),ys]
lemma cz(v:ℕ→ℂ)(hv:∀p,p.Prime→‖v p‖=1){n:ℕ}(hn:1≤n):‖bU v n‖=1:=by
 have kh:n≠0:=by omega
 simp only[bU,Ν,cj,kh,↓ĵ,pR,l6];refine BE fun p hp=>?_;have kC:p.Prime:=č (by simpa[gU]using hp);rw[Bu,hv p kC,fM]
lemma gQ{af aW:ℕ→*₀ ℂ}(Dq:∀p:ℕ,p.Prime→af p=aW p){n:ℕ}(hn:1≤n):af n=aW n:=by
 induction n using dt with
 |ind n ih=>
  by_cases h1:n=1;·subst h1;simp[l7]
  ·obtain⟨p,hp,ώ⟩:=š h1;rcases ώ with⟨m,rfl⟩;have et:1≤ m:=by
    by_contra mc;have:m=0:=by omega
    subst this;simp at hn
   have L':m<p*m:=fl (by omega) hp.one_lt;rw[ť,ť,Dq p hp,ih m L' et]
lemma gD(g:ℕ→*₀ ℂ)(hg:∀n,1≤n→‖g n‖=1)(q:ℕ)(BV:1≤q)(χ:Ò ℂ q)(t Q:ℝ)(X:ℕ)(Dm:(q:ℝ)≤Q)(tD:∑p∈(À 1 X).filter Õ,(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ)≤Q):∃(Ì:ℕ)(_:Ž Ì)(Ϣ:Ò ℂ Ì)(â h:ℕ→*₀ ℂ),1≤Ì∧Ì∣q∧(Ì:ℝ)≤Q∧Ϣ.IsPrimitive∧(∀n,1≤n→‖â n‖=1)∧(∀p,p.Prime→¬p∣Ì→â p=Ϣ (p:Ñ Ì))∧(∀n,1≤n→‖h n‖=1)∧(∀p,p.Prime→p∣Ì→h p=1)∧(∀n,1≤n→ g n=â n*Æ (Â*t*Real.log (n:ℝ))*h n)∧∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ)≤2*Q:=by
 haveI:Ž q:=⟨by omega⟩;let Ì:ℕ:=χ.conductor;have kA:Ì∣q:=χ.conductor_dvd_level;have ef:0<Ì:=Ō kA (by omega);haveI DO:Ž Ì:=⟨ef.ne'⟩;have Do:Ì≤q:=ē (by omega) kA;let Ϣ:Ò ℂ Ì:=χ.primitiveCharacter;have e5:Ϣ.IsPrimitive:=χ.primitiveCharacter_isPrimitive;let tv:ℕ→ℂ:=fun p=>if¬p∣Ì then Ϣ (p:Ñ Ì)else g p*Æ (-Â*t*Real.log (p:ℝ));let hv:ℕ→ℂ:=fun p=>if¬p∣Ì then g p*ľ (Ϣ (p:Ñ Ì))*Æ (-Â*t*Real.log (p:ℝ))else 1;let â:ℕ→*₀ ℂ:=bU tv;let h:ℕ→*₀ ℂ:=bU hv;have j7:∀p:ℕ,p.Prime→¬p∣Ì→‖Ϣ (p:Ñ Ì)‖=1:=by intro p hp r6;have go:Ā p Ì:=(hp.coprime_iff_not_dvd).mpr r6;exact Ũ Ϣ ((œ p Ì).mpr go)
 have FY:∀x:ℝ,‖Æ (Â*x)‖=1:=by intro x;simpa[Ľ]using Ĩ x
 have jL:∀x:ℝ,‖Æ (-Â*x)‖=1:=by
  intro x;have:-Â*(x:ℂ)=((-x:ℝ):ℂ)*Â:=by push_cast;ring
  rw[this];exact Ĩ (-x)
 have vW:∀p,p.Prime→‖tv p‖=1:=by
  intro p hp;by_cases ic:p∣Ì
  ·simp only[tv,ic,of,↓ĵ];rw[ç,hg p hp.one_le,Ċ];have:-Â*(t:ℂ)*(Real.log (p:ℝ):ℂ)=-Â*((t*Real.log (p:ℝ):ℝ):ℂ):=by push_cast;ring
   rw[this];exact jL _
  ·simp only[tv,ic,iD,↓ĵ];exact j7 p hp ic
 have qI:∀p,p.Prime→‖hv p‖=1:=by
  intro p hp;by_cases ic:p∣Ì;·simp only[hv,ic,of,↓ĵ];exact dT
  ·simp only[hv,ic,iD,↓ĵ];rw[ç,ç,hg p hp.one_le,pL,j7 p hp ic,Ċ,Ċ];have:-Â*(t:ℂ)*(Real.log (p:ℝ):ℂ)=-Â*((t*Real.log (p:ℝ):ℝ):ℂ):=by push_cast;ring
   rw[this];exact jL _
 have cu:∀n,1≤n→ g n=â n*Æ (Â*t*Real.log (n:ℝ))*h n:=by
  let JV:ℕ→*₀ ℂ:={
   toFun:=fun n=>if n=0 then 0 else Æ (Â*t*Real.log (n:ℝ)),map_zero':=by simp
   map_one':=by simp
   map_mul':=fun m n=>by
    by_cases hm:m=0;·subst hm;simp
    by_cases hn:n=0;·subst hn;simp
    have pg:m*n≠0:=c9 hm hn;simp only[hm,hn,pg,↓ĵ,Ŕ];rw[bX (by exact_mod_cast hm) (by exact_mod_cast hn)];push_cast;rw[←Ř];congr 1;ring};let vA:ℕ→*₀ ℂ:={
   toFun:=fun n=>â n*JV n*h n,map_zero':=by simp
   map_one':=by simp
   map_mul':=fun m n=>by simp only[ť];ring};have uu:∀p:ℕ,p.Prime→ g p=vA p:=by
   intro p hp;change g p=â p*(if p=0 then 0 else Æ (Â*↑t*↑(Real.log ↑p)))*h p;rw[ø hp.ne_zero,as tv hp,as hv hp];by_cases ic:p∣Ì
   ·simp only[tv,hv,ic,of,↓ĵ];have e8:Æ (-Â*↑t*↑(Real.log ↑p))*Æ (Â*↑t*↑(Real.log ↑p))=1:=by rw[←Ř];convert lV;ring
    calc g p=g p*(Æ (-Â*↑t*↑(Real.log ↑p))*Æ (Â*↑t*↑(Real.log ↑p)))*1:=by rw[e8];ring
    _=g p*Æ (-Â*↑t*↑(Real.log ↑p))*Æ (Â*↑t*↑(Real.log ↑p))*1:=by ring
   ·simp only[tv,hv,ic,iD,↓ĵ];have qf:Ϣ (p:Ñ Ì)*ľ (Ϣ (p:Ñ Ì))=1:=by rw[Ĺ,vk,nV,j7 p hp ic];norm_num
    have e8:Æ (Â*↑t*↑(Real.log ↑p))*Æ (-Â*↑t*↑(Real.log ↑p))=1:=by rw[←Ř];convert lV;ring
    calc g p=g p*(Ϣ (p:Ñ Ì)*ľ (Ϣ (p:Ñ Ì)))*(Æ (Â*↑t*↑(Real.log ↑p))*Æ (-Â*↑t*↑(Real.log ↑p))):=by rw[qf,e8];ring
    _=Ϣ (p:Ñ Ì)*Æ (Â*↑t*↑(Real.log ↑p))*(g p*ľ (Ϣ (p:Ñ Ì))*Æ (-Â*↑t*↑(Real.log ↑p))):=by ring
  intro n hn;have ϭ:=gQ uu hn;have kh:n≠0:=by omega
  simpa[vA,JV,kh]using ϭ
 have b9:∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ)≤2*Q:=by
  have fy:∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ)-∑p∈(À 1 X).filter Õ,(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ)≤(q:ℝ):=by
   rw[←aK];calc
   ∑p∈(À 1 X).filter Õ,((1-(h p).re)/(p:ℝ)-(1-(g p*ľ (χ (p:Ñ q))*Æ (-Â*t*Real.log (p:ℝ))).re)/(p:ℝ))≤∑p∈(À 1 X).filter Õ,(if p∣q then(1:ℝ)else 0):=by
    refine Í fun p hp=>?_;have kC:p.Prime:=(Á.mp hp).2;rw[as hv kC];by_cases wM:p∣q
    ·rw[ĉ wM];have wr:-1≤(hv p).re:=by have:=neg_le_of_abs_le (ĭ (hv p));rw[qI p kC]at this;linarith
     have uV:χ (p:Ñ q)=0:=by apply cD;rw[œ];exact fun go=>kC.not_dvd_one (go.gcd_eq_one▸nR dvd_rfl wM)
     simp only[uV,star_zero,ϕ,bC,vx,lE];have qv:(2:ℝ)≤(p:ℝ):=by exact_mod_cast kC.two_le
     have h1:(1-(hv p).re)/(p:ℝ)-1/(p:ℝ)=-(hv p).re/(p:ℝ):=by ring
     rw[h1];exact(ό (by linarith)).mpr (by linarith)
    ·rw[ø wM];have L6:¬p∣Ì:=fun h=>wM (h.trans kA);have AO:χ (p:Ñ q)=Ϣ (p:Ñ Ì):=by have oN:Kb (p:ℤ) (q:ℤ):=Nat.isCoprime_iff_coprime.mpr ((kC.coprime_iff_not_dvd).mpr wM);have AN:=aL Ϣ kA oN;rw[χ.changeLevel_primitiveCharacter]at AN;simpa using AN
     simp only[hv,L6,iD,↓ĵ,AO,jz,le_refl]
   _≤∑_p∈À 1 q,(1:ℝ):=by
    have ņ:((À 1 X).filter Õ).filter (fun p=>p∣q)⊆À 1 q:=by intro p hp;have kC:p.Prime:=(Á.mp (Á.mp hp).1).2;have ic:p∣q:=(Á.mp hp).2;exact Ã.mpr ⟨kC.one_le,ē (by omega) ic⟩
    rw[←ë];exact Ð ņ fun _ _ _=>iB
   _=(q:ℝ):=by simp
  linarith
 exact⟨Ì,DO,Ϣ,â,h,ef,kA,Ĉ (by exact_mod_cast Do) Dm,e5,fun n hn=>cz tv vW hn,fun p hp r6=>by rw[as tv hp];simp[tv,r6],fun n hn=>cz hv qI hn,fun p hp jt=>by rw[as hv hp];simp[hv,jt],cu,b9⟩
lemma d6{r:ℕ}[Ž r](ψ:Ò ℂ r)(Gj:ψ≠1){σ:ℝ}(fj:1<σ):‖∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ r)*Î ((n:ℝ)^(-σ))‖≤(r:ℝ):=by
 have BT:0<r:=aV r;have uh:∑x:Ñ r,ψ x=0:=by
  have Ir:∃u:(Ñ r)ˣ,ψ (u:Ñ r)≠1:=by by_contra nx;push Not at nx;apply Gj;ext u;rw[nx u,k4 u.isUnit]
  rcases Ir with⟨u,hu⟩;let KW:Ñ r≃Ñ r:=⟨fun x=>(u:Ñ r)*x,fun x=>((u⁻¹:(Ñ r)ˣ):Ñ r)*x,fun x=>by simp[←ř],fun x=>by simp[←ř]⟩;have dn:ψ (u:Ñ r)*∑x:Ñ r,ψ x=∑x:Ñ r,ψ x:=by
   rw[Ü];calc∑x:Ñ r,ψ (u:Ñ r)*ψ x=∑x:Ñ r,ψ ((u:Ñ r)*x):=Å rfl fun x _=>(ť ψ _ _).symm
   _=∑x:Ñ r,ψ x:=gg KW _ _ fun _=>rfl
  have f5:(ψ (u:Ñ r)-1)*∑x:Ñ r,ψ x=0:=by linear_combination dn
  exact(Bv.mp f5).resolve_left (lF.mpr hu)
 have rQ:∀a:ℕ,∑m∈À 1 r,ψ ((a+m:ℕ):Ñ r)=0:=by
  intro a;let e:fo r≃Ñ r:=ZMod.finEquiv r;have sy:∑m∈À 1 r,ψ ((a+m:ℕ):Ñ r)=∑x:Ñ r,ψ ((a:Ñ r)+x):=by
   calc
   ∑m∈À 1 r,ψ ((a+m:ℕ):Ñ r)=∑m∈É r,ψ ((a:Ñ r)+((m+1:ℕ):Ñ r)):=by
    refine BD (fun m=>m-1) ?_ ?_ ?_ ?_;·intro m hm;simp only[Ã]at hm;simp only[ð];omega
    ·intro m₁ wZ m₂ wY h;simp only[aa,Ã]at wZ wY;dsimp at h;omega
    ·intro m hm;simp only[aa,ð]at hm;exact⟨m+1,aa.mpr (Ã.mpr ⟨by omega,by omega⟩),rfl⟩
    ·intro m hm;simp only[Ã]at hm;have:m-1+1=m:=by omega
     rw[this,Α]
   _=∑i:fo r,ψ ((a:Ñ r)+((i.1+1:ℕ):Ñ r)):=(Fin.sum_univ_eq_sum_range _ r).symm
   _=∑x:Ñ r,ψ ((a:Ñ r)+(x+1)):=by let JW:fo r≃Ñ r:=⟨fun i=>(i.1:Ñ r),fun x=>⟨x.val,x.val_lt⟩,fun i=>Fin.ext (ZMod.val_natCast_of_lt i.2),fun x=>ey x⟩;refine gg JW _ _ fun i=>?_;simp only[Α,ϐ,JW,Equiv.coe_fn_mk]
   _=∑x:Ñ r,ψ ((a:Ñ r)+x):=gg (Equiv.addRight (1:Ñ r)) _ _ fun _=>rfl
  rw[sy];have rU:∑x:Ñ r,ψ ((a:Ñ r)+x)=∑x:Ñ r,ψ x:=gg (Equiv.addLeft (a:Ñ r)) _ _ fun _=>rfl;rw[rU,uh]
 have wO:∀M:ℕ,‖∑n∈À 1 M,ψ (n:Ñ r)‖≤(r:ℝ):=by
  intro M;have eu:∀q' t:ℕ,t<r→∑n∈À 1 (q'*r+t),ψ (n:Ñ r)=∑m∈À 1 t,ψ ((q'*r+m:ℕ):Ñ r):=by
   intro q' t _;induction q' with
   |zero=>simp
   |succ k ih=>
    have aI:À 1 ((k+1)*r+t)=À 1 (k*r+t)∪(À 1 r).map (jD (k*r+t)):=by
     ext j;simp only[Ã,ŏ,ŵ,a6];constructor
     ·intro⟨rh,qG⟩;by_cases al:j≤k*r+t;·exact Or.inl ⟨rh,al⟩
      ·exact Or.inr ⟨j-(k*r+t),⟨by omega,Nat.sub_le_iff_le_add.mpr (by nlinarith)⟩,by omega⟩
     ·rintro(⟨h1,h2⟩|⟨m,⟨et,qA⟩,rfl⟩);·exact⟨h1,by nlinarith⟩
      ·exact⟨by omega,by nlinarith⟩
    have cR:eZ (À 1 (k*r+t)) ((À 1 r).map (jD (k*r+t))):=by rw[Ŭ];intro j rh qG;simp only[Ã,ŵ,a6]at rh qG;rcases qG with⟨m,⟨et,_⟩,rfl⟩;omega
    rw[aI,Ŧ cR,rv,ih];simp only[a6];rw[rQ (k*r+t),ϓ];refine Å rfl fun m _=>?_;congr 1;push_cast;simp[aA]
  have hM:=eu (M/r) (M%r) (ϔ M BT);have E8:M/r*r+M%r=M:=by linarith[ś M r]
  rw[E8]at hM;rw[hM];calc‖∑m∈À 1 (M%r),ψ ((M/r*r+m:ℕ):Ñ r)‖≤∑m∈À 1 (M%r),‖ψ ((M/r*r+m:ℕ):Ñ r)‖:=Ħ _ _
  _≤∑_m∈À 1 (M%r),(1:ℝ):=Í fun _ _=>ñ ψ _
  _=((M%r:ℕ):ℝ):=by simp
  _≤(r:ℝ):=by exact_mod_cast(ϔ M BT).le
 have kR:∀N:ℕ,1≤N→‖∑n∈À 1 N,ψ (n:Ñ r)*Î ((n:ℝ)^(-σ))‖≤(r:ℝ):=by intro N hN;have h1:=bu hN (È r) (c:=fun n=>ψ (n:Ñ r)) (w:=fun n=>(n:ℝ)^(-σ)) (fun n _ _=>Ó (È _) _) (fun n hn _=>ÿ (by exact_mod_cast hn) (by exact_mod_cast fi n) (by linarith)) (fun k _ _=>wO k);simpa using h1
 have eM:ê (fun n:ℕ=>if n=0 then(0:ℂ)else ψ (n:Ñ r)*Î ((n:ℝ)^(-σ))):=by
  have h1:ê (fun n:ℕ=>(n:ℝ)^(-σ)):=by simpa[ü (È _)]using(ì.mpr fj)
  refine ī (g:=fun n:ℕ=>(n:ℝ)^(-σ)) h1 fun n=>?_;split_ifs with hn;·simp;positivity
  ·rw[ç,á,ã (Ó (È _) _)];exact ļ (Ó (È _) _) (ñ ψ _)
 have ht:=(eM.hasSum.tendsto_sum_nat.comp (ai 1)).norm;refine mG ht (ds.mpr ⟨1,fun N hN=>?_⟩);have ϭ:∑n∈É (N+1),(if n=0 then(0:ℂ)else ψ (n:Ñ r)*Î ((n:ℝ)^(-σ)))=∑n∈À 1 N,ψ (n:Ñ r)*Î ((n:ℝ)^(-σ)):=by
  have h1:É (N+1)=insert 0 (À 1 N):=by ext k;simp only[ð,Ć,Ã];omega
  rw[h1,û (by simp)];simp only[↓ĵ,dS];refine Å rfl fun k hk=>?_;have rg:k≠0:=by have:=(Ã.mp hk).1;omega
  simp[rg]
 dsimp only[aq];rw[ϭ];exact kR N hN
lemma bx:∀(d M:ℕ),1≤d→(∀p:ℕ,p.Prime→p∣d→p∣M)→(d*M).totient=d*M.totient:=by
 intro d;induction d using dt with
 |ind d ih=>
  intro M hd j3;by_cases h1:d=1;·subst h1;simp
  ·obtain⟨p,hp,ic⟩:=š h1;rcases ic with⟨d',rfl⟩;have MZ:1≤d':=Ρ (by rintro rfl;simp at hd);have IQ:d'<p*d':=fl (by omega) hp.one_lt;have P9:p∣M:=j3 p hp (bJ p d');have DF:p∣d'*M:=Ÿ P9 d';rw[ř,Nat.totient_mul_of_prime_of_dvd hp DF,ih d' IQ M MZ (fun q hq LP=>j3 q hq (Ÿ LP p)),ř]
lemma c8{Ì:ℕ}[Ž Ì]{Q:ℝ}(hQ:1≤Q)(pa:(Ì:ℝ)≤Q){X:ℕ}(b_:100≤X){h:ℕ→*₀ ℂ}(ų:∀n,1≤n→‖h n‖=1)(b9:∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ)≤2*Q):let Û:ℝ:=1+1/Real.log (X:ℝ);let j9:ℕ→*₀ ℂ:={
 toFun:=fun n=>if n=0 then 0 else if Ā n Ì then h n*Î ((n:ℝ)^(-Û))else 0,map_zero':=by simp
 map_one':=by simp
 map_mul':=fun m n=>by
  by_cases hm:m=0;·subst hm;simp
  by_cases hn:n=0;·subst hn;simp
  have pg:m*n≠0:=c9 hm hn;simp only[hm,hn,pg,↓ĵ,Nat.coprime_mul_iff_left];by_cases EH:Ā m Ì<;>by_cases KG:Ā n Ì;·rw[ĉ ⟨EH,KG⟩,ĉ EH,ĉ KG,ť,Ŕ,ϡ (È m) (È n),Ů];ring
  ·rw[ø (fun h=>KG h.2),ĉ EH,ø KG,ϕ]
  ·rw[ø (fun h=>EH h.1),ø EH,bC]
  ·rw[ø (fun h=>EH h.1),ø EH,bC]};Ä (-(3*Q+47))*Real.log (X:ℝ)≤‖∑' n:ℕ,j9 n‖∧‖∑' n:ℕ,j9 n‖≤2*Real.log (X:ℝ):=by
 intro Û j9;have df:1<Real.log (X:ℝ):=by
  have lv:(100:ℝ)≤(X:ℝ):=by exact_mod_cast b_
  have h1:Ä 1<(X:ℝ):=by linarith[Š]
  exact(Ϥ (by exact_mod_cast(show 0<X by omega))).mpr h1
 have Ī:0<Real.log (X:ℝ):=by linarith
 have lj:1<Û:=by simp only[Û];linarith[show 0<1/Real.log (X:ℝ)by positivity]
 have nj:∀n:ℕ,1≤n→‖j9 n‖≤(n:ℝ)^(-Û):=by
  intro n hn;have kh:n≠0:=by omega
  simp only[j9,Ν,cj,kh,↓ĵ];split_ifs;·rw[ç,ų n hn,Ċ,á,ã (Ó (È _) _)]
  ·simp;positivity
 constructor
 ·have En:=(b2 lj nj).1;have FO:=dd lj;have kx:1/(Û-1)=Real.log (X:ℝ):=by simp only[Û,Ū,gt]
  rw[kx]at FO;have fd:ê (fun p:ß=>((p:ℕ):ℝ)^(-Û)):=Ŷ lj;have mv:ê (fun p:ß=>(j9 p).re):=by refine ī (g:=fun p:ß=>((p:ℕ):ℝ)^(-Û)) fd fun p=>?_;exact(ĭ (j9 p)).trans (nj p p.prop.one_le)
  have fy:(∑' p:ß,((p:ℕ):ℝ)^(-Û))-∑' p:ß,(j9 p).re≤3*Q+40:=by
   rw[←fd.tsum_sub mv];have iP:∀p:ß,((p:ℕ):ℝ)^(-Û)-(j9 p).re≤(if(p:ℕ)≤X then(1-(h p).re)/((p:ℕ):ℝ)+(if(p:ℕ)∣Ì then(1:ℝ)else 0)else 0)+(if X<(p:ℕ)then 2*((p:ℕ):ℝ)^(-Û)else 0):=by
    intro p;have kC:(p:ℕ).Prime:=p.prop;have c6:(0:ℝ)<((p:ℕ):ℝ):=by exact_mod_cast kC.pos
    have ky:((p:ℕ):ℝ)^(-Û)≤1/((p:ℕ):ℝ):=by rw[Ť,←Ļ];exact Ø (by exact_mod_cast kC.one_le) (by linarith)
    have Dh:|(j9 p).re|≤((p:ℕ):ℝ)^(-Û):=(ĭ _).trans (nj p kC.one_le);by_cases js:(p:ℕ)≤X
    ·have DK:¬X<(p:ℕ):=yB.mpr js;simp only[j9,Ν,cj,kC.ne_zero,↓ĵ,js,DK,ϓ];by_cases go:Ā (p:ℕ) Ì
     ·have r6:¬(p:ℕ)∣Ì:=(kC.coprime_iff_not_dvd).mp go;rw[ĉ go,ø r6,ϓ];have rW:(h p*Î (((p:ℕ):ℝ)^(-Û))).re=(h p).re*((p:ℕ):ℝ)^(-Û):=by rw[cq,Ϝ,cc,ϕ,lE]
      rw[rW];have jj:0≤1-(h p).re:=by have:=(ĭ (h p)).trans_eq (ų p kC.one_le);linarith[(b4.mp this).2]
      calc((p:ℕ):ℝ)^(-Û)-(h p).re*((p:ℕ):ℝ)^(-Û)=(1-(h p).re)*((p:ℕ):ℝ)^(-Û):=by ring
      _≤(1-(h p).re)*(1/((p:ℕ):ℝ)):=Ç ky jj
      _=(1-(h p).re)/((p:ℕ):ℝ):=by ring
     ·have jt:(p:ℕ)∣Ì:=by by_contra r6;exact go ((kC.coprime_iff_not_dvd).mpr r6)
      rw[ø go,ĉ jt,vx,lE];have jj:0≤(1-(h p).re)/((p:ℕ):ℝ):=by apply fF _ c6.le;have:=(ĭ (h p)).trans_eq (ų p kC.one_le);linarith[(b4.mp this).2]
      have LF:((p:ℕ):ℝ)^(-Û)≤1:=ky.trans ((ό c6).mpr (by exact_mod_cast kC.one_le));linarith
    ·have Md:X<(p:ℕ):=ix js;simp only[js,Md,↓ĵ,dS];linarith[(b4.mp Dh).1]
   have oA:ê (fun p:ß=>if(p:ℕ)≤X then(1-(h p).re)/((p:ℕ):ℝ)+(if(p:ℕ)∣Ì then(1:ℝ)else 0)else 0):=by
    apply sK (s:=((À 1 X).filter Õ).attach.map ⟨fun p=>⟨p.1,(Á.mp p.2).2⟩,fun _ _ h=>Subtype.ext (by injection h)⟩);intro p hp;by_contra bQ;have js:(p:ℕ)≤X:=by by_contra e7;simp[e7]at bQ
    apply hp;simp only[ŵ,co,h7,i9];exact⟨⟨p.1,Á.mpr ⟨Ã.mpr ⟨p.prop.one_le,js⟩,p.prop⟩⟩,rfl⟩
   have m3:ê (fun p:ß=>if X<(p:ℕ)then 2*((p:ℕ):ℝ)^(-Û)else 0):=(fd.mul_left 2).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun _=>by split_ifs<;>[exact ň;positivity]);calc∑' p:ß,(((p:ℕ):ℝ)^(-Û)-(j9 p).re)≤∑' p:ß,((if(p:ℕ)≤X then(1-(h p).re)/((p:ℕ):ℝ)+(if(p:ℕ)∣Ì then(1:ℝ)else 0)else 0)+(if X<(p:ℕ)then 2*((p:ℕ):ℝ)^(-Û)else 0)):=ο iP (fd.sub mv) (oA.add m3)
   _=(∑' p:ß,if(p:ℕ)≤X then(1-(h p).re)/((p:ℕ):ℝ)+(if(p:ℕ)∣Ì then(1:ℝ)else 0)else 0)+(∑' p:ß,if X<(p:ℕ)then 2*((p:ℕ):ℝ)^(-Û)else 0):=oA.tsum_add m3
   _≤(2*Q+Q)+40:=by
    have h1:(∑' p:ß,if(p:ℕ)≤X then(1-(h p).re)/((p:ℕ):ℝ)+(if(p:ℕ)∣Ì then(1:ℝ)else 0)else 0)≤2*Q+Q:=by
     let S:ĥ ß:=((À 1 X).filter Õ).attach.map ⟨fun p=>⟨p.1,(Á.mp p.2).2⟩,fun _ _ h=>Subtype.ext (by injection h)⟩;rw[lD (s:=S) (fun p hp=>by
      by_cases js:(p:ℕ)≤X;·exfalso;apply hp;simp only[S,ŵ,co,h7,i9];exact⟨⟨p.1,Á.mpr ⟨Ã.mpr ⟨p.prop.one_le,js⟩,p.prop⟩⟩,rfl⟩
      ·simp[js])];have f8:∑p∈S,(if(p:ℕ)≤X then(1-(h p).re)/((p:ℕ):ℝ)+(if(p:ℕ)∣Ì then(1:ℝ)else 0)else 0)=∑p∈(À 1 X).filter Õ,((1-(h p).re)/(p:ℝ)+(if p∣Ì then(1:ℝ)else 0)):=by
      refine BD (fun p=>(p:ℕ)) ?_ ?_ ?_ ?_;·intro p hp;simp only[S,ŵ,co,h7]at hp;rcases hp with⟨q,hq⟩;rw[←hq];exact q.2
      ·intro KV _ p₂ _ h;exact Subtype.ext h
      ·intro p hp;refine⟨⟨p,(Á.mp hp).2⟩,?_,rfl⟩;exact aa.mpr (ŵ.mpr ⟨⟨p,hp⟩,co _ _,rfl⟩)
      ·intro p hp;simp only[S,ŵ,co,h7]at hp;rcases hp with⟨q,hq⟩;have js:(p:ℕ)≤X:=by rw[←hq];exact(Ã.mp (Á.mp q.2).1).2
       simp[js]
     rw[f8,ā];have Ks:∑p∈(À 1 X).filter Õ,(if p∣Ì then(1:ℝ)else 0)≤Q:=by
      rw[←ë];have ņ:((À 1 X).filter Õ).filter (fun p=>p∣Ì)⊆À 1 Ì:=by intro p hp;have kC:p.Prime:=(Á.mp (Á.mp hp).1).2;have ic:p∣Ì:=(Á.mp hp).2;exact Ã.mpr ⟨kC.one_le,ē (aV Ì) ic⟩
      calc∑_p∈((À 1 X).filter Õ).filter (fun p=>p∣Ì),(1:ℝ)≤∑_p∈À 1 Ì,(1:ℝ):=Ð ņ fun _ _ _=>iB
      _=(Ì:ℝ):=by simp
      _≤Q:=pa
     linarith
    have h2:(∑' p:ß,if X<(p:ℕ)then 2*((p:ℕ):ℝ)^(-Û)else 0)≤40:=by
     have j3:(∑' p:ß,if X<(p:ℕ)then 2*((p:ℕ):ℝ)^(-Û)else 0)=2*∑' p:ß,if X<(p:ℕ)then((p:ℕ):ℝ)^(-Û)else 0:=by rw[←au];congr 1;ext p;split_ifs<;>ring
     rw[j3];have v7:=aO (show 3≤X by omega);have iQ:(∑' p:ß,if X<(p:ℕ)then((p:ℕ):ℝ)^(-Û)else 0)=∑' p:ß,if(p:ℕ)≤X then(0:ℝ)else((p:ℕ):ℝ)^(-(1+1/Real.log (X:ℝ))):=by
      congr 1;ext p;by_cases al:(p:ℕ)≤X;·simp[al,show¬X<(p:ℕ)by omega]
      ·simp[al,show X<(p:ℕ)by omega,Û]
     rw[iQ];linarith
    linarith
   _=3*Q+40:=by ring
  have kL:Ä (-(3*Q+47))*Real.log (X:ℝ)=Ä (Real.log (Real.log (X:ℝ))-(3*Q+47)):=by rw[eT,ϻ,Ϻ Ī,Ľ]
  rw[kL];exact(Ő.mpr (by linarith)).trans En
 ·have g7:ê (fun n:ℕ=>if n=0 then(0:ℝ)else(n:ℝ)^(-Û)):=by
   have h1:ê (fun n:ℕ=>(n:ℝ)^(-Û)):=by simpa[ü (È _)]using(ì.mpr lj)
   exact h1.of_nonneg_of_le (fun n=>by split_ifs<;>positivity) (fun n=>by split_ifs<;>[positivity;exact ň])
  have s_:ê (fun n:ℕ=>‖j9 n‖):=by
   refine g7.of_nonneg_of_le (fun _=>ô _) fun n=>?_;by_cases kh:n=0;·subst kh;simp[lJ]
   ·simp only[kh,↓ĵ];exact nj n (by omega)
  calc‖∑' n:ℕ,j9 n‖≤∑' n:ℕ,‖j9 n‖:=a5 s_
  _≤∑' n:ℕ,if n=0 then(0:ℝ)else(n:ℝ)^(-Û):=ο (fun n=>by
   by_cases kh:n=0;·subst kh;simp[lJ]
   ·simp only[kh,↓ĵ];exact nj n (by omega)) s_ g7
  _≤1+1/(Û-1):=ϱ lj
  _=1+Real.log (X:ℝ):=by simp only[Û,Ū,gt]
  _≤2*Real.log (X:ℝ):=by linarith
lemma fW{Ì M b:ℕ}[Ž Ì][Ž M](jh:∀n:ℕ,Ā n M↔Ā n Ì)(sz:Ā b Ì){Q:ℝ}(hQ:1≤Q){X:ℕ}(b_:100≤X){h:ℕ→*₀ ℂ}(ų:∀n,1≤n→‖h n‖=1)(b9:∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ)≤2*Q):let Û:ℝ:=1+1/Real.log (X:ℝ);let bz:ℂ:=∑' n:ℕ,if n=0 then(0:ℂ)else if Ā n Ì then h n*Î ((n:ℝ)^(-Û))else 0;‖(∑' n:ℕ,if 1≤n∧n%M=b%M then h n*Î ((n:ℝ)^(-Û))else 0)-(1/(M.totient:ℝ):ℂ)*bz‖≤(M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=by
 intro Û bz;have df:1<Real.log (X:ℝ):=by
  have lv:(100:ℝ)≤(X:ℝ):=by exact_mod_cast b_
  have h1:Ä 1<(X:ℝ):=by linarith[Š]
  exact(Ϥ (by exact_mod_cast(show 0<X by omega))).mpr h1
 have Ī:0<Real.log (X:ℝ):=by linarith
 have lj:1<Û:=by simp only[Û];linarith[show 0<1/Real.log (X:ℝ)by positivity]
 have r8:0≤Real.log (Real.log (X:ℝ)):=Č df.le;have jN:0<M:=aV M;have cP:(0:ℝ)<(M.totient:ℝ):=by exact_mod_cast ϫ.mpr jN
 have tH:kf (b:Ñ M):=(œ b M).mpr ((jh b).mpr sz);have m5:∀ψ:Ò ℂ M,ê (fun n:ℕ=>if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û))):=by
  intro ψ;have h1:ê (fun n:ℕ=>(n:ℝ)^(-Û)):=by simpa[ü (È _)]using(ì.mpr lj)
  refine ī (g:=fun n:ℕ=>(n:ℝ)^(-Û)) h1 fun n=>?_;split_ifs with hn;·simp;positivity
  ·rw[ç,ç,ų n (by omega),ž,á,ã (Ó (È _) _)];exact ļ (Ó (È _) _) (ñ ψ _)
 have Ho:(M.totient:ℂ)*(∑' n:ℕ,if 1≤n∧n%M=b%M then h n*Î ((n:ℝ)^(-Û))else 0)=∑ψ:Ò ℂ M,ψ ((b:Ñ M)⁻¹)*∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û)):=by
  have ku:∑ψ:Ò ℂ M,ψ ((b:Ñ M)⁻¹)*∑' n:ℕ,(if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û)))=∑' n:ℕ,∑ψ:Ò ℂ M,ψ ((b:Ñ M)⁻¹)*(if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û))):=by
   trans∑ψ:Ò ℂ M,∑' n:ℕ,ψ ((b:Ñ M)⁻¹)*(if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û)));·refine Å rfl fun ψ _=>(au).symm
   ·exact(c_ fun ψ _=>(m5 ψ).mul_left _).symm
  rw[ku,←au];congr 1;ext n;by_cases kh:n=0;·subst kh;simp
  ·have gm:1≤n:=by omega
   simp only[kh,gm,h7,↓ĵ];have cu:∑ψ:Ò ℂ M,ψ ((b:Ñ M)⁻¹)*(ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û)))=(∑ψ:Ò ℂ M,ψ ((b:Ñ M)⁻¹)*ψ (n:Ñ M))*(h n*Î ((n:ℝ)^(-Û))):=by rw[ŧ];refine Å rfl fun ψ _=>by ring
   rw[cu,e0 ℂ tH (n:Ñ M)];have qy:((b:Ñ M)=(n:Ñ M))↔n%M=b%M:=by rw[eq_comm,aB]
   split_ifs with h1 h2 h3;·rfl
   ·exact absurd (qy.mpr h1) h2
   ·exact absurd (qy.mp h3) h1
   ·simp
 have Bj:(1:Ò ℂ M) ((b:Ñ M)⁻¹)*∑' n:ℕ,(if n=0 then(0:ℂ)else(1:Ò ℂ M) (n:Ñ M)*h n*Î ((n:ℝ)^(-Û)))=bz:=by
  have qU:kf ((b:Ñ M)⁻¹):=by exact isUnit_iff_exists_inv.mpr ⟨(b:Ñ M),t0 _ tH⟩
  rw[k4 qU,Ċ];congr 1;ext n;by_cases kh:n=0;·simp[kh]
  ·simp only[kh,↓ĵ];by_cases go:Ā n Ì;·have qf:kf (n:Ñ M):=(œ n M).mpr ((jh n).mpr go);rw[ĉ go,k4 qf,Ċ]
   ·have Qd:¬kf (n:Ñ M):=fun hu=>go ((jh n).mp ((œ n M).mp hu));rw[ø go,cD _ Qd,bC,bC]
 have ma:∑' p:ß,2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)≤(1/4:ℝ)*Real.log (Real.log (X:ℝ))+(640*Q+100):=by
  have fd:ê (fun p:ß=>((p:ℕ):ℝ)^(-Û)):=Ŷ lj;have qm:ê (fun p:ß=>2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)):=by
   refine(fd.mul_left 4).of_nonneg_of_le (fun _=>by positivity) fun p=>?_;have mf:‖h p-1‖≤2:=by
    calc‖h p-1‖≤‖h p‖+‖(1:ℂ)‖:=bA _ _
    _=2:=by rw[ų p p.prop.one_le,dT];norm_num
   have:2*‖h p-1‖≤4:=by linarith
   exact Ë this (Ó (È _) _)
  have v':ê (fun p:ß=>if(p:ℕ)≤X then 2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)else 0):=by exact qm.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun _=>by split_ifs<;>[exact ň;positivity])
  have qo:ê (fun p:ß=>if X<(p:ℕ)then 2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)else 0):=by exact qm.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun _=>by split_ifs<;>[exact ň;positivity])
  have aI:(∑' p:ß,2*‖h p-1‖*((p:ℕ):ℝ)^(-Û))=(∑' p:ß,if(p:ℕ)≤X then 2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)else 0)+(∑' p:ß,if X<(p:ℕ)then 2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)else 0):=by
   rw[←v'.tsum_add qo];congr 1;ext p;by_cases al:(p:ℕ)≤X;·have L1:¬X<(p:ℕ):=yB.mpr al;simp[al,L1]
   ·have bD:X<(p:ℕ):=ix al;simp[al,bD]
  rw[aI];have OJ:(∑' p:ß,if(p:ℕ)≤X then 2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)else 0)≤(1/4:ℝ)*Real.log (Real.log (X:ℝ))+(640*Q+20):=by
   let S:ĥ ß:=((À 1 X).filter Õ).attach.map ⟨fun p=>⟨p.1,(Á.mp p.2).2⟩,fun _ _ h=>Subtype.ext (by injection h)⟩;rw[lD (s:=S) (fun p hp=>by
    by_cases js:(p:ℕ)≤X;·exfalso;apply hp;simp only[S,ŵ,co,h7];exact⟨⟨p.1,Á.mpr ⟨Ã.mpr ⟨p.prop.one_le,js⟩,p.prop⟩⟩,rfl⟩
    ·simp[js])];have f8:∑p∈S,(if(p:ℕ)≤X then 2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)else 0)=∑p∈(À 1 X).filter Õ,2*‖h p-1‖*(p:ℝ)^(-Û):=by
    refine BD (fun p=>(p:ℕ)) ?_ ?_ ?_ ?_;·intro p hp;simp only[S,ŵ,co,h7]at hp;rcases hp with⟨q,hq⟩;rw[←hq];exact q.2
    ·intro KV _ p₂ _ h;exact Subtype.ext h
    ·intro p hp;refine⟨⟨p,(Á.mp hp).2⟩,?_,rfl⟩;exact aa.mpr (ŵ.mpr ⟨⟨p,hp⟩,co _ _,rfl⟩)
    ·intro p hp;simp only[S,ŵ,co,h7]at hp;rcases hp with⟨q,hq⟩;have js:(p:ℕ)≤X:=by rw[←hq];exact(Ã.mp (Á.mp q.2).1).2
     simp[js]
   rw[f8];let u:ℝ:=∑p∈(À 1 X).filter Õ,2*‖h p-1‖*(p:ℝ)^(-Û);have GH:0≤u:=ą fun _ _=>by positivity
   have GJ:u≤∑p∈(À 1 X).filter Õ,(2*‖h p-1‖/Ê (p:ℝ))*(1/Ê (p:ℝ)):=by
    refine Í fun p hp=>?_;have kC:p.Prime:=(Á.mp hp).2;have c6:(0:ℝ)<(p:ℝ):=by exact_mod_cast kC.pos
    have ky:(p:ℝ)^(-Û)≤1/(p:ℝ):=by rw[Ť,←Ļ];exact Ø (by exact_mod_cast kC.one_le) (by linarith)
    have zX:(2*‖h p-1‖/Ê (p:ℝ))*(1/Ê (p:ℝ))=2*‖h p-1‖*(1/(p:ℝ)):=by rw[div_mul_div_comm,ž,bV c6.le];ring
    rw[zX];exact Ç ky (by positivity)
   have OW:u^2≤(∑p∈(À 1 X).filter Õ,(2*‖h p-1‖/Ê (p:ℝ))^2)*(∑p∈(À 1 X).filter Õ,(1/Ê (p:ℝ))^2):=(Þ GH GJ 2).trans (bv _ _ _);have qP:∑p∈(À 1 X).filter Õ,(2*‖h p-1‖/Ê (p:ℝ))^2≤16*Q:=by
    calc
    ∑p∈(À 1 X).filter Õ,(2*‖h p-1‖/Ê (p:ℝ))^2=8*∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ):=by
     rw[Ü];refine Å rfl fun p hp=>?_;have kC:p.Prime:=(Á.mp hp).2;have c6:(0:ℝ)<(p:ℝ):=by exact_mod_cast kC.pos
     have f7:‖h p-1‖^2=2*(1-(h p).re):=by
      have h1:‖h p-1‖^2=‖h p‖^2+‖(1:ℂ)‖^2-2*(h p).re:=by rw[Ϧ,Ϧ,Ϧ,ū,ū,ū];simp only[fH,fI,fJ,ja];ring
      rw[h1,ų p kC.one_le,dT];ring
     rw[ok,eV,dZ c6.le,f7];ring
    _≤8*(2*Q):=by linarith
    _=16*Q:=by ring
   have Il:∑p∈(À 1 X).filter Õ,(1/Ê (p:ℝ))^2≤20*Real.log (Real.log (X:ℝ))+20:=by
    have ϭ:∑p∈(À 1 X).filter Õ,(1/Ê (p:ℝ))^2=∑p∈(À 1 X).filter Õ,1/(p:ℝ):=by
     refine Å rfl fun p hp=>?_;have c6:(0:ℝ)<(p:ℝ):=by exact_mod_cast(Á.mp hp).2.pos
     rw[ok,fM,dZ c6.le]
    rw[ϭ];exact ir (by omega)
   have Oh:u^2≤(16*Q)*(20*Real.log (Real.log (X:ℝ))+20):=OW.trans (Ź qP Il (ą fun _ _=>ĝ _) (by positivity));nlinarith
  have v7:(∑' p:ß,if X<(p:ℕ)then 2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)else 0)≤80:=by
   have al:∑' p:ß,(if X<(p:ℕ)then 2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)else 0)≤4*∑' p:ß,if X<(p:ℕ)then((p:ℕ):ℝ)^(-Û)else 0:=by
    rw[←au];refine ο (fun p=>?_) qo ((fd.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun _=>by split_ifs<;>[exact ň;positivity])).mul_left 4);split_ifs
    ·have mf:‖h p-1‖≤2:=by
      calc‖h p-1‖≤‖h p‖+‖(1:ℂ)‖:=bA _ _
      _=2:=by rw[ų p p.prop.one_le,dT];norm_num
     exact Ë (by linarith) (Ó (È _) _)
    ·simp
   have iQ:(∑' p:ß,if X<(p:ℕ)then((p:ℕ):ℝ)^(-Û)else 0)=∑' p:ß,if(p:ℕ)≤X then(0:ℝ)else((p:ℕ):ℝ)^(-(1+1/Real.log (X:ℝ))):=by
    congr 1;ext p;by_cases al:(p:ℕ)≤X;·have L1:¬X<(p:ℕ):=yB.mpr al;simp[al,L1]
    ·have bD:X<(p:ℕ):=ix al;simp[al,bD,Û]
   rw[iQ]at al;linarith[aO (show 3≤X by omega)]
  linarith
 have uA:∀ψ:Ò ℂ M,ψ≠1→‖∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û))‖≤(M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=by
  intro ψ Gj;let af:ℕ→*₀ ℂ:={
   toFun:=fun n=>if n=0 then 0 else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û)),map_zero':=by simp
   map_one':=by simp
   map_mul':=fun m n=>by
    by_cases hm:m=0;·subst hm;simp
    by_cases hn:n=0;·subst hn;simp
    have pg:m*n≠0:=c9 hm hn;simp only[hm,hn,pg,↓ĵ,Ŕ,ť];rw[ϡ (È m) (È n)];push_cast;ring};let aW:ℕ→*₀ ℂ:={
   toFun:=fun n=>if n=0 then 0 else ψ (n:Ñ M)*Î ((n:ℝ)^(-Û)),map_zero':=by simp
   map_one':=by simp
   map_mul':=fun m n=>by
    by_cases hm:m=0;·subst hm;simp
    by_cases hn:n=0;·subst hn;simp
    have pg:m*n≠0:=c9 hm hn;simp only[hm,hn,pg,↓ĵ,Ŕ,ť];rw[ϡ (È m) (È n)];push_cast;ring};have nv:∀n,1≤n→‖af n‖≤(n:ℝ)^(-Û):=by intro n hn;simp only[af,Ν,cj,show n≠0 by omega,↓ĵ];rw[ç,ç,ų n hn,ž,á,ã (Ó (È _) _)];exact ļ (Ó (È _) _) (ñ ψ _)
  have nu:∀n,1≤n→‖aW n‖≤(n:ℝ)^(-Û):=by intro n hn;simp only[aW,Ν,cj,show n≠0 by omega,↓ĵ];rw[ç,á,ã (Ó (È _) _)];exact ļ (Ó (È _) _) (ñ ψ _)
  have un:=gN lj nv nu;have Ns:‖∑' n:ℕ,aW n‖≤(M:ℝ):=d6 ψ Gj lj;have fy:∑' p:ß,2*‖af p-aW p‖≤∑' p:ß,2*‖h p-1‖*((p:ℕ):ℝ)^(-Û):=by
   have fd:ê (fun p:ß=>((p:ℕ):ℝ)^(-Û)):=Ŷ lj;have g7:ê (fun p:ß=>2*‖h p-1‖*((p:ℕ):ℝ)^(-Û)):=by
    refine(fd.mul_left 4).of_nonneg_of_le (fun _=>by positivity) fun p=>?_;have mf:‖h p-1‖≤2:=by
     calc‖h p-1‖≤‖h p‖+‖(1:ℂ)‖:=bA _ _
     _=2:=by rw[ų p p.prop.one_le,dT];norm_num
    exact Ë (by linarith) (Ó (È _) _)
   have yL:∀p:ß,2*‖af p-aW p‖≤2*‖h p-1‖*((p:ℕ):ℝ)^(-Û):=by
    intro p;simp only[af,aW,Ν,cj,p.prop.ne_zero,↓ĵ];have ϭ:ψ ((p:ℕ):Ñ M)*h p*Î (((p:ℕ):ℝ)^(-Û))-ψ ((p:ℕ):Ñ M)*Î (((p:ℕ):ℝ)^(-Û))=ψ ((p:ℕ):Ñ M)*((h p-1)*Î (((p:ℕ):ℝ)^(-Û))):=by ring
    rw[ϭ,ç,ç,á,ã (Ó (È _) _)];have h1:‖ψ ((p:ℕ):Ñ M)‖*(‖h p-1‖*((p:ℕ):ℝ)^(-Û))≤1*(‖h p-1‖*((p:ℕ):ℝ)^(-Û)):=Ë (ñ ψ _) (by positivity);linarith
   exact ο yL (g7.of_nonneg_of_le (fun _=>by positivity) yL) g7
  have Au:Ä (∑' p:ß,2*‖af p-aW p‖)≤Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=by
   calc Ä (∑' p:ß,2*‖af p-aW p‖)≤Ä ((1/4:ℝ)*Real.log (Real.log (X:ℝ))+(640*Q+100)):=Ő.mpr (fy.trans ma)
   _=Ä (640*Q+100)*Ä ((1/4:ℝ)*Real.log (Real.log (X:ℝ))):=by rw[ϻ,Ľ]
   _=Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=by congr 1;rw[ů Ī,Ľ]
  calc‖∑' n:ℕ,af n‖≤‖∑' n:ℕ,aW n‖*Ä (∑' p:ß,2*‖af p-aW p‖):=un
  _≤(M:ℝ)*(Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)):=Ź Ns Au (ö _).le (È M)
  _=(M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=by ring
 have ņ:(M.totient:ℂ)*((∑' n:ℕ,if 1≤n∧n%M=b%M then h n*Î ((n:ℝ)^(-Û))else 0)-(1/(M.totient:ℝ):ℂ)*bz)=∑ψ∈İ.erase (1:Ò ℂ M),ψ ((b:Ñ M)⁻¹)*∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û)):=by
  have zL:(M.totient:ℂ)≠0:=by exact_mod_cast cP.ne'
  have w1:(M.totient:ℂ)*((∑' n:ℕ,if 1≤n∧n%M=b%M then h n*Î ((n:ℝ)^(-Û))else 0)-(1/(M.totient:ℝ):ℂ)*bz)=(M.totient:ℂ)*(∑' n:ℕ,if 1≤n∧n%M=b%M then h n*Î ((n:ℝ)^(-Û))else 0)-bz:=by
   have:(M.totient:ℂ)*((1/(M.totient:ℝ):ℂ)*bz)=bz:=by simp only[Ť,sW,ĕ];rw[←ř,oh zL,Ċ]
   rw[RI,this]
  rw[w1,Ho,←jo _ _ (bZ (1:Ò ℂ M)),Bj];ring
 have uy:(M.totient:ℝ)*‖(∑' n:ℕ,if 1≤n∧n%M=b%M then h n*Î ((n:ℝ)^(-Û))else 0)-(1/(M.totient:ℝ):ℂ)*bz‖≤(M.totient:ℝ)*((M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)):=by
  have md:(M.totient:ℝ)*‖(∑' n:ℕ,if 1≤n∧n%M=b%M then h n*Î ((n:ℝ)^(-Û))else 0)-(1/(M.totient:ℝ):ℂ)*bz‖=‖(M.totient:ℂ)*((∑' n:ℕ,if 1≤n∧n%M=b%M then h n*Î ((n:ℝ)^(-Û))else 0)-(1/(M.totient:ℝ):ℂ)*bz)‖:=by rw[ç,Η]
  rw[md,ņ];calc‖∑ψ∈İ.erase (1:Ò ℂ M),ψ ((b:Ñ M)⁻¹)*∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û))‖≤∑ψ∈İ.erase (1:Ò ℂ M),‖ψ ((b:Ñ M)⁻¹)*∑' n:ℕ,if n=0 then(0:ℂ)else ψ (n:Ñ M)*h n*Î ((n:ℝ)^(-Û))‖:=Ħ _ _
  _≤∑So∈İ.erase (1:Ò ℂ M),((M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)):=by
   refine Í fun ψ Gj=>?_;rw[ç];calc‖ψ ((b:Ñ M)⁻¹)‖*_≤1*((M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)):=Ź (ñ ψ _) (uA ψ (bR Gj)) (ô _) iB
   _=_:=Ċ _
  _=((İ.erase (1:Ò ℂ M)).card:ℝ)*((M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)):=by rw[Ę,ŗ]
  _≤(M.totient:ℝ)*((M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)):=by
   apply Ë _ (by positivity);have ii:(İ.erase (1:Ò ℂ M)).card≤bb (Ò ℂ M):=RV _;have C3:bb (Ò ℂ M)≤M.totient:=by
    have h1:=e0 ℂ (isUnit_one:kf (1:Ñ M)) 1;have H5:(1:Ñ M)⁻¹=1:=by simpa using t0 (1:Ñ M) isUnit_one
    rw[H5]at h1;simp only[l7,ž,Ę,l8,ŗ,↓ĵ]at h1;exact((Nat.cast_inj (R:=ℂ)).mp h1).le
   exact_mod_cast ii.trans C3
 exact yT uy cP
lemma fV{Ì k H a m Ķ X:ℕ}[Ž Ì](hk:2≤k)(hH:4≤H)(b_:100≤X)(Sb:1≤Ķ)(kH:Œ Ì k H a)(hm:m∈À 1 (2*H)){Q:ℝ}(hQ:1≤Q)(pa:(Ì:ℝ)≤Q){h:ℕ→*₀ ℂ}(ų:∀n,1≤n→‖h n‖=1)(ni:∀p,p.Prime→p∣Ì→h p=1)(b9:∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ)≤2*Q):let Û:ℝ:=1+1/Real.log (X:ℝ);let bz:ℂ:=∑' n:ℕ,if n=0 then(0:ℂ)else if Ā n Ì then h n*Î ((n:ℝ)^(-Û))else 0;‖(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0)-(1/((Ì^k).totient:ℝ):ℂ)*bz‖≤8*(H:ℝ)+(1+(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1))+((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)+2*Real.log ((Ì^k:ℕ):ℝ):=by
 intro Û bz;have df:1<Real.log (X:ℝ):=by
  have lv:(100:ℝ)≤(X:ℝ):=by exact_mod_cast b_
  have h1:Ä 1<(X:ℝ):=by linarith[Š]
  exact(Ϥ (by exact_mod_cast(show 0<X by omega))).mpr h1
 have Ī:0<Real.log (X:ℝ):=by linarith
 have lj:1<Û:=by simp only[Û];linarith[show 0<1/Real.log (X:ℝ)by positivity]
 have zy:Û≤2:=by simp only[Û];have:1/Real.log (X:ℝ)≤1:=(ό Ī).mpr df.le;linarith
 have ef:0<Ì:=aV Ì;have Ĳ:0<Ì^k:=ű ef k;have et:1≤ m:=(Ã.mp hm).1;have n5:m≤2*H:=(Ã.mp hm).2;have a8:ê (fun n:ℕ=>(n:ℝ)^(-Û)):=by simpa[ü (È _)]using(ì.mpr lj)
 let T1:ℂ:=∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0;let T2:ℂ:=∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î (((n+m:ℕ):ℝ)^(-Û))else 0;have zt:ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0):=by
  refine ī (g:=fun n:ℕ=>(n:ℝ)^(-Û)) a8 fun n=>?_;split_ifs with hc;·rw[ç,ų (n+m) (by omega),Ċ,á,ã (Ó (È _) _)]
  ·simp;positivity
 have zs:ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î (((n+m:ℕ):ℝ)^(-Û))else 0):=by
  refine ī (g:=fun n:ℕ=>(n:ℝ)^(-Û)) a8 fun n=>?_;split_ifs with hc;·rw[ç,ų (n+m) (by omega),Ċ,á,ã (Ó (È _) _)];exact ÿ (by exact_mod_cast(show 0<n by omega)) (by exact_mod_cast Nat.le_add_right n m) (by linarith)
  ·simp;positivity
 have Lx:‖T1-T2‖≤8*(H:ℝ):=by
  have ņ:T1-T2=∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*((((n:ℝ)^(-Û)-((n+m:ℕ):ℝ)^(-Û)):ℝ):ℂ)else 0:=by rw[←zt.tsum_sub zs];congr 1;ext n;split_ifs<;>[push_cast;skip]<;>ring
  rw[ņ];have oz:ê (fun n:ℕ=>if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ)):=by
   have h1:ê (fun n:ℕ=>(n:ℝ)^(-2:ℝ)):=by simpa[ü (È _)]using(ì.mpr (by norm_num:(1:ℝ)<2))
   exact h1.of_nonneg_of_le (fun n=>by split_ifs<;>positivity) (fun n=>by split_ifs<;>[positivity;exact ň])
  have yL:∀n:ℕ,‖if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*((((n:ℝ)^(-Û)-((n+m:ℕ):ℝ)^(-Û)):ℝ):ℂ)else 0‖≤(4*(H:ℝ))*(if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ)):=by
   intro n;split_ifs with hc kh;·omega
   ·rw[ç,ų (n+m) (by omega),Ċ,á];have ak:(0:ℝ)<(n:ℝ):=by exact_mod_cast(show 0<n by omega)
    have bD:(n:ℝ)<((n+m:ℕ):ℝ):=by exact_mod_cast(show n<n+m by omega)
    have kP:Ą (fun x:ℝ=>x^(-Û)) (ò (n:ℝ) ((n+m:ℕ):ℝ)):=fun x hx=>(cb x (-Û) (Or.inl (ä ak hx.1).ne')).continuousWithinAt;have dg:∀x∈i3 (n:ℝ) ((n+m:ℕ):ℝ),è (fun t:ℝ=>t^(-Û)) ((-Û)*x^(-Û-1)) x:=fun x hx=>gf (p:=-Û) (Or.inl (ä ak hx.1.le).ne');obtain⟨c,⟨me,_⟩,iS⟩:=sM (fun x:ℝ=>x^(-Û)) (fun x=>(-Û)*x^(-Û-1)) bD kP dg;have ps:((n+m:ℕ):ℝ)-(n:ℝ)=(m:ℝ):=by push_cast;ring
    rw[ps]at iS;have np:(n:ℝ)^(-Û)-((n+m:ℕ):ℝ)^(-Û)=(m:ℝ)*(Û*c^(-Û-1)):=by have:=(div_eq_iff (show(m:ℝ)≠0 by exact_mod_cast(show m≠0 by omega))).mp iS.symm;linarith
    have M4:0<c:=ä ak me.le;rw[np,ã (by positivity)];have tG:c^(-Û-1)≤(n:ℝ)^(-2:ℝ):=by
     calc c^(-Û-1)≤(n:ℝ)^(-Û-1):=ÿ ak me.le (by linarith)
     _≤(n:ℝ)^(-2:ℝ):=Ø (by exact_mod_cast(show 1≤n by omega)) (by linarith)
    have B5:(m:ℝ)≤2*(H:ℝ):=by exact_mod_cast n5
    calc(m:ℝ)*(Û*c^(-Û-1))≤(2*(H:ℝ))*(2*(n:ℝ)^(-2:ℝ)):=Ź B5 (Ź zy tG (Ó (ä ak me.le).le _) (by norm_num)) (by positivity) (by positivity)
    _=4*(H:ℝ)*(n:ℝ)^(-2:ℝ):=by ring
   ·simp
   ·simp;positivity
  have oy:ê (fun n:ℕ=>‖if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*((((n:ℝ)^(-Û)-((n+m:ℕ):ℝ)^(-Û)):ℝ):ℂ)else 0‖):=(oz.mul_left (4*(H:ℝ))).of_nonneg_of_le (fun _=>ô _) yL;calc‖∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*((((n:ℝ)^(-Û)-((n+m:ℕ):ℝ)^(-Û)):ℝ):ℂ)else 0‖≤∑' n:ℕ,‖if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*((((n:ℝ)^(-Û)-((n+m:ℕ):ℝ)^(-Û)):ℝ):ℂ)else 0‖:=a5 oy
  _≤∑' n:ℕ,(4*(H:ℝ))*(if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ)):=ο yL oy (oz.mul_left _)
  _=(4*(H:ℝ))*∑' n:ℕ,(if n=0 then(0:ℝ)else(n:ℝ)^(-2:ℝ)):=au
  _≤(4*(H:ℝ))*(1+1/(2-1:ℝ)):=Ç (ϱ (by norm_num)) (by positivity)
  _=8*(H:ℝ):=by ring
 let T3:ℂ:=∑' n':ℕ,if 1≤n'∧n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0;have zr:ê (fun n':ℕ=>if 1≤n'∧n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0):=by
  refine ī (g:=fun n':ℕ=>(n':ℝ)^(-Û)) a8 fun n'=>?_;split_ifs with hc;·rw[ç,ų n' hc.1,Ċ,á,ã (Ó (È _) _)]
  ·simp;positivity
 have u0:T2=∑' n':ℕ,if Ķ+m≤n'∧n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0:=by
  have ϭ:=rk (i:=fun x:{n:ℕ//(if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î (((n+m:ℕ):ℝ)^(-Û))else 0)≠0}=>x.1+m) (f:=fun n':ℕ=>if Ķ+m≤n'∧n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0) (g:=fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î (((n+m:ℕ):ℝ)^(-Û))else 0) (fun x y nZ=>Subtype.ext (by dsimp at nZ;omega)) (fun n' oE=>by
   have bE:Ķ+m≤n'∧n'%(Ì^k)=(a+m)%(Ì^k):=by by_contra hc;simp[hc]at oE
   have jr:(n'-m)%(Ì^k)=a%(Ì^k):=by
    rw[←aB]at bE⊢;have ņ:((n'-m:ℕ):Ñ (Ì^k))+(m:Ñ (Ì^k))=(n':Ñ (Ì^k)):=by rw[←Α,ő (by omega)]
    have h2:((n'-m:ℕ):Ñ (Ì^k))+(m:Ñ (Ì^k))=(a:Ñ (Ì^k))+(m:Ñ (Ì^k)):=by rw[ņ,bE.2,Α]
    exact jC h2
   have Hu:(if Ķ≤n'-m∧(n'-m)%(Ì^k)=a%(Ì^k)then h (n'-m+m)*Î (((n'-m+m:ℕ):ℝ)^(-Û))else 0)≠0:=by rw[ĉ ⟨by omega,jr⟩,ő (by omega)];simpa[bE]using oE
   exact⟨⟨n'-m,Hu⟩,ő (by omega)⟩) (fun x=>by
   have bE:Ķ≤x.1∧x.1%(Ì^k)=a%(Ì^k):=by by_contra hc;exact x.2 (by simp[hc])
   have jr:(x.1+m)%(Ì^k)=(a+m)%(Ì^k):=by rw[gX,bE.2,←gX]
   rw[ĉ ⟨by omega,jr⟩,ĉ ⟨bE.1,bE.2⟩]);exact ϭ.symm
 have Lw:‖T2-T3‖≤1+(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1):=by
  have wc:ê (fun n':ℕ=>if Ķ+m≤n'∧n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0):=by
   refine ī (g:=fun n':ℕ=>(n':ℝ)^(-Û)) a8 fun n'=>?_;split_ifs with hc;·rw[ç,ų n' (by omega),Ċ,á,ã (Ó (È _) _)]
   ·simp;positivity
  have np:T3-T2=∑n'∈pT 1 (Ķ+m),if n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0:=by
   rw[u0,←zr.tsum_sub wc];rw[lD (s:=pT 1 (Ķ+m))]
   ·refine Å rfl fun n' oE=>?_;have h1:1≤n':=(cK.mp oE).1;have h2:¬Ķ+m≤n':=by have:=(cK.mp oE).2;omega
    by_cases Oz:n'%(Ì^k)=(a+m)%(Ì^k)<;>simp[h1,h2,Oz]
   ·intro n' oE;simp only[cK,not_and_or,nH,sL]at oE;rcases oE with h0|ig
    ·have:¬1≤n':=by omega
     have:¬Ķ+m≤n':=by omega
     simp[*]
    ·have:1≤n':=by omega
     by_cases Oz:n'%(Ì^k)=(a+m)%(Ì^k)<;>simp[*,ig]
  rw[yt,np];calc‖∑n'∈pT 1 (Ķ+m),if n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0‖≤∑n'∈pT 1 (Ķ+m),‖if n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0‖:=Ħ _ _
  _=∑n'∈(pT 1 (Ķ+m)).filter (fun n'=>n'%(Ì^k)=(a+m)%(Ì^k)),(n':ℝ)^(-Û):=by
   rw[ë];refine Å rfl fun n' oE=>?_;split_ifs;·rw[ç,ų n' (cK.mp oE).1,Ċ,á,ã (Ó (È _) _)]
   ·simp
  _≤1+(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1):=by
   let S_all:=(pT 1 (Ķ+m)).filter (fun n'=>n'%(Ì^k)=(a+m)%(Ì^k));let S_lo:=S_all.filter (fun n'=>n'≤Ì^k);let S_hi:=S_all.filter (fun n'=>¬n'≤Ì^k);have zO:∑n'∈S_all,(n':ℝ)^(-Û)=(∑n'∈S_lo,(n':ℝ)^(-Û))+∑n'∈S_hi,(n':ℝ)^(-Û):=(f3 S_all (fun n'=>n'≤Ì^k) _).symm;rw[zO];have Mi:∑n'∈S_lo,(n':ℝ)^(-Û)≤1:=by
    have ii:S_lo.card≤1:=by
     refine card_le_one.mpr fun x hx y hy=>?_;have pY:1≤x:=(cK.mp (Á.mp (Á.mp hx).1).1).1;have rd:x≤Ì^k:=(Á.mp hx).2;have l':x%(Ì^k)=(a+m)%(Ì^k):=(Á.mp (Á.mp hx).1).2;have Ki:1≤y:=(cK.mp (Á.mp (Á.mp hy).1).1).1;have PM:y≤Ì^k:=(Á.mp hy).2;have CO:y%(Ì^k)=(a+m)%(Ì^k):=(Á.mp (Á.mp hy).1).2;have OQ:x/(Ì^k)=if x=Ì^k then 1 else 0:=by
      split_ifs with h;·rw[h,J5 Ĳ]
      ·exact eX (by omega)
     have OP:y/(Ì^k)=if y=Ì^k then 1 else 0:=by
      split_ifs with h;·rw[h,J5 Ĳ]
      ·exact eX (by omega)
     have xw:x%(Ì^k)=y%(Ì^k):=l'.trans CO.symm;by_cases K_:x=Ì^k<;>by_cases K8:y=Ì^k;·omega
     ·rw[K_,ec]at xw;have:y%(Ì^k)=y:=ġ (by omega);omega
     ·rw[K8,ec]at xw;have:x%(Ì^k)=x:=ġ (by omega);omega
     ·have N9:x%(Ì^k)=x:=ġ (by omega);have N6:y%(Ì^k)=y:=ġ (by omega);omega
    calc
    ∑n'∈S_lo,(n':ℝ)^(-Û)≤∑Sp∈S_lo,(1:ℝ):=Í fun n' oE=>by
     have h1:(1:ℝ)≤(n':ℝ):=by exact_mod_cast(cK.mp (Á.mp (Á.mp oE).1).1).1
     exact(Ø h1 (by linarith:-Û≤0)).trans_eq (jQ _)
    _=(S_lo.card:ℝ):=by simp
    _≤1:=by exact_mod_cast ii
   have Mx:∑n'∈S_hi,(n':ℝ)^(-Û)≤(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1):=by
    let lW:ℕ→ℕ:=fun n'=>(n'-1)/(Ì^k);have w9:∀n'∈S_hi,lW n'∈À 1 (Ķ+2*H):=by
     intro n' oE;have bD:n'<Ķ+m:=(cK.mp (Á.mp (Á.mp oE).1).1).2;have e7:Ì^k<n':=by have:=(Á.mp oE).2;omega
     refine Ã.mpr ⟨?_,?_⟩;·exact bs (by omega) Ĳ
     ·exact(CB _ _).trans (by omega)
    have gn:dI lW S_hi:=by
     intro x hx y hy nZ;have pY:1≤x:=(cK.mp (Á.mp (Á.mp hx).1).1).1;have Ki:1≤y:=(cK.mp (Á.mp (Á.mp hy).1).1).1;have l':x%(Ì^k)=(a+m)%(Ì^k):=(Á.mp (Á.mp hx).1).2;have CO:y%(Ì^k)=(a+m)%(Ì^k):=(Á.mp (Á.mp hy).1).2;have w8:(x-1)%(Ì^k)=(y-1)%(Ì^k):=by
      rw[←aB]at l' CO⊢;have K':((x-1:ℕ):Ñ (Ì^k))+1=(x:Ñ (Ì^k)):=by have:=ŭ (fun z:ℕ=>(z:Ñ (Ì^k))) (ő pY);simpa[Α]using this
      have Gs:((y-1:ℕ):Ñ (Ì^k))+1=(y:Ñ (Ì^k)):=by have:=ŭ (fun z:ℕ=>(z:Ñ (Ì^k))) (ő Ki);simpa[Α]using this
      have:((x-1:ℕ):Ñ (Ì^k))+1=((y-1:ℕ):Ñ (Ì^k))+1:=by rw[K',Gs,l',CO]
      exact jC this
     have Kp:x-1=y-1:=by have h1:=ś (x-1) (Ì^k);have h2:=ś (y-1) (Ì^k);dsimp[lW]at nZ;rw[nZ,w8]at h1;omega
     omega
    have HW:∑n'∈S_hi,(n':ℝ)^(-Û)≤∑n'∈S_hi,(1/((Ì^k:ℕ):ℝ))*(1/((lW n':ℕ):ℝ)):=by
     refine Í fun n' oE=>?_;have e7:Ì^k<n':=by have:=(Á.mp oE).2;omega
     have cP:1≤lW n':=bs (by omega) Ĳ;have pf:(Ì^k)*lW n'≤n':=(FH (n'-1) (Ì^k)).trans (pM n' 1);have ll:(0:ℝ)<(((Ì^k)*lW n':ℕ):ℝ):=by exact_mod_cast bY Ĳ cP
     calc(n':ℝ)^(-Û)≤(n':ℝ)^(-1:ℝ):=Ø (by exact_mod_cast(show 1≤n' by omega)) (by linarith)
     _=1/(n':ℝ):=by rw[Ļ,Ť]
     _≤1/(((Ì^k)*lW n':ℕ):ℝ):=ï ll (by exact_mod_cast pf)
     _=(1/((Ì^k:ℕ):ℝ))*(1/((lW n':ℕ):ℝ)):=by push_cast;rw[Cr]
    calc∑n'∈S_hi,(n':ℝ)^(-Û)≤∑n'∈S_hi,(1/((Ì^k:ℕ):ℝ))*(1/((lW n':ℕ):ℝ)):=HW
    _≤∑j∈À 1 (Ķ+2*H),(1/((Ì^k:ℕ):ℝ))*(1/(j:ℝ)):=by rw[←Ĭ (f:=fun j:ℕ=>(1/((Ì^k:ℕ):ℝ))*(1/(j:ℝ))) gn];exact Ð (image_subset_iff.mpr w9) (fun _ _ _=>by positivity)
    _=(1/((Ì^k:ℕ):ℝ))*∑j∈À 1 (Ķ+2*H),(1/(j:ℝ)):=by rw[←Ü]
    _≤(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1):=by apply Ç _ (by positivity);have hh:=Ϩ (Ķ+2*H);have z1:max (1:ℝ) ((Ķ+2*H:ℕ):ℝ)=((Ķ+2*H:ℕ):ℝ):=kd (by exact_mod_cast(show 1≤Ķ+2*H by omega));rw[z1]at hh;exact hh
   linarith
 let d:ℕ:=cU (a+m) (Ì^k);let M:ℕ:=Ì^k/d;let b:ℕ:=(a+m)/d;have ϧ:0<d:=bM _ (by omega);have d9:d∣a+m:=ϸ _ _;have aN:d∣Ì^k:=ed _ _;have cg:d∣Ì^(k-1):=by
  rw[←Ϗ ϧ.ne' (ű ef _).ne'];intro p;by_cases hp:p.Prime
  ·by_cases ic:p∣Ì
   ·have iw:¬p^k∣a+m:=kH p hp ic m hm;have bD:(a+m).factorization p<k:=by by_contra ig;push Not at ig;exact iw ((f1 p ig).trans (bq (a+m) p))
    have xI:d.factorization p≤(a+m).factorization p:=(Ϗ ϧ.ne' (by omega)).mpr d9 p;have te:1≤Ì.factorization p:=cW hp ef.ne' ic;rw[eE,fG,γ];exact(show d.factorization p≤k-1 by omega).trans (rr _ te)
   ·have r6:¬p∣d:=fun h=>ic (hp.dvd_of_dvd_pow (h.trans aN));rw[db r6];exact nQ _
  ·simp[ap _ hp]
 have IL:d*M=Ì^k:=ς aN;have nz:0<M:=bs (ē Ĳ aN) ϧ;haveI:Ž M:=⟨nz.ne'⟩;have oC:Ì∣M:=by
  rcases cg with⟨r,hr⟩;have iv:Ì^k=Ì^(k-1)*Ì:=by rw[←ag,ő (by omega)]
  have dn:d*M=d*(r*Ì):=by rw[IL,iv,hr];ring
  have E8:M=r*Ì:=ρ ϧ dn;exact⟨r,by rw[E8,Ľ]⟩
 have oS:M∣Ì^k:=⟨d,by rw[←IL,Ľ]⟩;have jh:∀n:ℕ,Ā n M↔Ā n Ì:=by
  intro n;constructor;·exact fun hc=>hc.coprime_dvd_right oC
  ·intro hc;have iv:Ā n (Ì^k):=hc.pow_right k;exact iv.coprime_dvd_right oS
 have sz:Ā b Ì:=by have h1:Ā b M:=Nat.coprime_div_gcd_div_gcd ϧ;exact(jh b).mp h1
 have OT:d*b=a+m:=ς d9;have tA:h d=1:=by
  have r1:∀p:ℕ,p.Prime→p∣d→p∣Ì:=fun p hp ic=>hp.dvd_of_dvd_pow (ic.trans aN);have h1:∀n:ℕ,1≤n→(∀p:ℕ,p.Prime→p∣n→p∣Ì)→h n=1:=by
   intro n;induction n using dt with
   |ind n ih=>
    intro gm FX;by_cases h1:n=1;·subst h1;exact l7 h
    ·obtain⟨p,hp,He⟩:=š h1;rcases He with⟨n',rfl⟩;have L7:1≤n':=Ρ (by rintro rfl;simp at gm);have Hz:n'<p*n':=fl (by omega) hp.one_lt;rw[ť,ni p hp (FX p hp (bJ p n')),Ċ];exact ih n' Hz L7 (fun q hq LO=>FX q hq (Ÿ LO p))
  exact h1 d ϧ r1
 let S_ap:ℂ:=∑' u:ℕ,if 1≤u∧u%M=b%M then h u*Î ((u:ℝ)^(-Û))else 0;have EU:T3=Î ((d:ℝ)^(-Û))*S_ap:=by
  rw[←au];refine rk (f:=fun n':ℕ=>if 1≤n'∧n'%(Ì^k)=(a+m)%(Ì^k)then h n'*Î ((n':ℝ)^(-Û))else 0) (g:=fun u:ℕ=>Î ((d:ℝ)^(-Û))*(if 1≤u∧u%M=b%M then h u*Î ((u:ℝ)^(-Û))else 0)) (i:=fun x=>d*x.1) (fun x y nZ=>Subtype.ext (ρ ϧ nZ)) (fun n' oE=>?_) (fun x=>?_)
  ·have bE:1≤n'∧n'%(Ì^k)=(a+m)%(Ì^k):=by by_contra hc;exact oE (by simp[hc])
   have oM:d∣n':=by
    have h1:n'%d=(a+m)%d:=by have:=ŭ (fun z=>z%d) bE.2;rwa[b5 n' aN,b5 (a+m) aN]at this
    rw[dJ,h1,←dJ];exact d9
   let u:=n'/d;have MV:d*u=n':=ς oM;have zj:1≤u:=bs (ē (by omega) oM) ϧ;have GF:u%M=b%M:=by
    have h1:(d*u)%(d*M)=(d*b)%(d*M):=by rw[MV,OT,IL];exact bE.2
    rw[br,br]at h1;exact ρ ϧ h1
   have Ht:Î ((d:ℝ)^(-Û))*(if 1≤u∧u%M=b%M then h u*Î ((u:ℝ)^(-Û))else 0)≠0:=by
    rw[ĉ ⟨zj,GF⟩];have dn:Î ((d:ℝ)^(-Û))*(h u*Î ((u:ℝ)^(-Û)))=h n'*Î ((n':ℝ)^(-Û)):=by rw[←MV,ť,tA,Ċ,Ŕ,ϡ (È d) (È u)];push_cast;ring
    rw[dn];simpa[bE]using oE
   exact⟨⟨u,Ht⟩,MV⟩
  ·have bE:1≤x.1∧x.1%M=b%M:=by by_contra hc;exact x.2 (by simp[hc])
   have MU:1≤d*x.1:=bY ϧ bE.1;have Et:(d*x.1)%(Ì^k)=(a+m)%(Ì^k):=by
    have h1:(d*x.1)%(d*M)=(d*b)%(d*M):=by rw[br,br,bE.2]
    rwa[IL,OT]at h1
   rw[ĉ ⟨MU,Et⟩,ĉ ⟨bE.1,bE.2⟩,ť,tA,Ċ,Ŕ,ϡ (È d) (È x.1)];push_cast;ring
 have Iw:=fW jh sz hQ b_ ų b9;have zk:d*M.totient=(Ì^k).totient:=by rw[←IL];exact(bx d M ϧ (fun p hp ic=>(hp.dvd_of_dvd_pow (ic.trans aN)).trans oC)).symm
 have Lv:‖T3-Î ((d:ℝ)^(-Û))*((1/(M.totient:ℝ):ℂ)*bz)‖≤((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=by
  rw[EU,←RI,ç,á,ã (Ó (È _) _)];have xH:(d:ℝ)^(-Û)≤1:=(Ø (by exact_mod_cast ϧ) (by linarith:-Û≤0)).trans_eq (jQ _);have Jo:(M:ℝ)≤((Ì^k:ℕ):ℝ):=by exact_mod_cast ē Ĳ oS
  calc(d:ℝ)^(-Û)*‖S_ap-(1/(M.totient:ℝ):ℂ)*bz‖≤1*((M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)):=Ź xH Iw (ô _) iB
  _=(M:ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=Ċ _
  _≤((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=by gcongr
 have Lu:‖Î ((d:ℝ)^(-Û))*((1/(M.totient:ℝ):ℂ)*bz)-(1/((Ì^k).totient:ℝ):ℂ)*bz‖≤2*Real.log ((Ì^k:ℕ):ℝ):=by
  have qu:(0:ℝ)<((Ì^k).totient:ℝ):=by exact_mod_cast ϫ.mpr Ĳ
  have r3:(0:ℝ)<(M.totient:ℝ):=by exact_mod_cast ϫ.mpr nz
  have my:(0:ℝ)<(d:ℝ):=by exact_mod_cast ϧ
  have nr:(d:ℝ)^(-Û)*(1/(M.totient:ℝ))-1/((Ì^k).totient:ℝ)=(((d:ℝ)^(-(1/Real.log (X:ℝ)))-1)/((Ì^k).totient:ℝ)):=by
   have vX:(d:ℝ)*(M.totient:ℝ)=((Ì^k).totient:ℝ):=by exact_mod_cast zk
   have qr:(d:ℝ)^(-Û)=(d:ℝ)^(-1:ℝ)*(d:ℝ)^(-(1/Real.log (X:ℝ))):=by rw[←Ŋ my];congr 1;simp only[Û];ring
   rw[qr,Ļ,←vX];field_simp[my.ne',r3.ne']
  have j3:Î ((d:ℝ)^(-Û))*((1/(M.totient:ℝ):ℂ)*bz)-(1/((Ì^k).totient:ℝ):ℂ)*bz=((((d:ℝ)^(-(1/Real.log (X:ℝ)))-1)/((Ì^k).totient:ℝ):ℝ):ℂ)*bz:=by rw[←nr];push_cast;ring
  rw[j3,ç,á];have Fb:‖bz‖≤2*Real.log (X:ℝ):=(c8 hQ pa b_ ų b9).2;have sG:|(d:ℝ)^(-(1/Real.log (X:ℝ)))-1|≤Real.log ((Ì^k:ℕ):ℝ)/Real.log (X:ℝ):=by
   rw[ů my];have xV:Real.log (d:ℝ)*-(1/Real.log (X:ℝ))≤0:=by
    have Mm:0≤Real.log (d:ℝ):=Č (by exact_mod_cast ϧ);have:-(1/Real.log (X:ℝ))≤0:=by
     have:0<1/Real.log (X:ℝ):=by positivity
     linarith
    exact mul_nonpos_of_nonneg_of_nonpos Mm this
   have Io:Ä (Real.log (d:ℝ)*-(1/Real.log (X:ℝ)))≤1:=Real.exp_le_one_iff.mpr xV;have pr:1+Real.log (d:ℝ)*-(1/Real.log (X:ℝ))≤Ä (Real.log (d:ℝ)*-(1/Real.log (X:ℝ))):=by linarith[æ (Real.log (d:ℝ)*-(1/Real.log (X:ℝ)))]
   rw[mH (by linarith)];have D1:Real.log (d:ℝ)≤Real.log ((Ì^k:ℕ):ℝ):=é my (by exact_mod_cast ē Ĳ aN);have HC:Real.log (d:ℝ)*-(1/Real.log (X:ℝ))=-(Real.log (d:ℝ)/Real.log (X:ℝ)):=by ring
   calc-(Ä (Real.log (d:ℝ)*-(1/Real.log (X:ℝ)))-1)≤Real.log (d:ℝ)/Real.log (X:ℝ):=by linarith
   _≤Real.log ((Ì^k:ℕ):ℝ)/Real.log (X:ℝ):=ý D1 Ī.le
  have wJ:(1:ℝ)≤((Ì^k).totient:ℝ):=by exact_mod_cast ϫ.mpr Ĳ
  calc‖((d:ℝ)^(-(1/Real.log (X:ℝ)))-1)/((Ì^k).totient:ℝ)‖*‖bz‖=(|(d:ℝ)^(-(1/Real.log (X:ℝ)))-1|/((Ì^k).totient:ℝ))*‖bz‖:=by rw[Ω,bB,Į qu]
  _≤(Real.log ((Ì^k:ℕ):ℝ)/Real.log (X:ℝ)/1)*(2*Real.log (X:ℝ)):=by refine Ź (az (by positivity) sG Ss wJ) Fb (ô _) (by positivity)
  _=2*Real.log ((Ì^k:ℕ):ℝ):=by field_simp[Ī.ne']
 have gJ:T1-(1/((Ì^k).totient:ℝ):ℂ)*bz=(T1-T2)+(T2-T3)+(T3-Î ((d:ℝ)^(-Û))*((1/(M.totient:ℝ):ℂ)*bz))+(Î ((d:ℝ)^(-Û))*((1/(M.totient:ℝ):ℂ)*bz)-(1/((Ì^k).totient:ℝ):ℂ)*bz):=by ring
 rw[gJ];have h1:=ŷ ((T1-T2)+(T2-T3)+(T3-Î ((d:ℝ)^(-Û))*((1/(M.totient:ℝ):ℂ)*bz))) (Î ((d:ℝ)^(-Û))*((1/(M.totient:ℝ):ℂ)*bz)-(1/((Ì^k).totient:ℝ):ℂ)*bz);have h2:=ŷ ((T1-T2)+(T2-T3)) (T3-Î ((d:ℝ)^(-Û))*((1/(M.totient:ℝ):ℂ)*bz));have h3:=ŷ (T1-T2) (T2-T3);linarith
lemma fq(P:ℕ→Prop)[DecidablePred P](a:ℕ→ℂ){Û:ℝ}(RE:1<Û)(C5:ê (fun n:ℕ=>if P n then(n:ℝ)^(-Û)else 0))(zq:ê (fun n:ℕ=>if P n then‖a n‖^2*(n:ℝ)^(-Û)else 0))(zp:ê (fun n:ℕ=>if P n then a n*Î ((n:ℝ)^(-Û))else 0)):‖∑' n:ℕ,if P n then a n*Î ((n:ℝ)^(-Û))else 0‖^2≤(∑' n:ℕ,if P n then(n:ℝ)^(-Û)else 0)*(∑' n:ℕ,if P n then‖a n‖^2*(n:ℝ)^(-Û)else 0):=by
 have e6:∀N:ℕ,‖∑n∈É N,if P n then a n*Î ((n:ℝ)^(-Û))else 0‖^2≤(∑n∈É N,if P n then(n:ℝ)^(-Û)else 0)*(∑n∈É N,if P n then‖a n‖^2*(n:ℝ)^(-Û)else 0):=by
  intro N;have gJ:‖∑n∈É N,if P n then a n*Î ((n:ℝ)^(-Û))else 0‖≤∑n∈É N,(if P n then Ê ((n:ℝ)^(-Û))else 0)*(if P n then‖a n‖*Ê ((n:ℝ)^(-Û))else 0):=by
   calc‖∑n∈É N,if P n then a n*Î ((n:ℝ)^(-Û))else 0‖≤∑n∈É N,‖if P n then a n*Î ((n:ℝ)^(-Û))else 0‖:=Ħ _ _
   _=∑n∈É N,(if P n then Ê ((n:ℝ)^(-Û))else 0)*(if P n then‖a n‖*Ê ((n:ℝ)^(-Û))else 0):=by
    refine Å rfl fun n _=>?_;split_ifs
    ·rw[ç,á,ã (Ó (È _) _)];have f7:Ê ((n:ℝ)^(-Û))*Ê ((n:ℝ)^(-Û))=(n:ℝ)^(-Û):=bV (Ó (È _) _);calc‖a n‖*(n:ℝ)^(-Û)=‖a n‖*(Ê ((n:ℝ)^(-Û))*Ê ((n:ℝ)^(-Û))):=by rw[f7]
     _=Ê ((n:ℝ)^(-Û))*(‖a n‖*Ê ((n:ℝ)^(-Û))):=by ring
    ·simp
  calc‖∑n∈É N,if P n then a n*Î ((n:ℝ)^(-Û))else 0‖^2≤(∑n∈É N,(if P n then Ê ((n:ℝ)^(-Û))else 0)*(if P n then‖a n‖*Ê ((n:ℝ)^(-Û))else 0))^2:=Þ (ô _) gJ 2
  _≤(∑n∈É N,(if P n then Ê ((n:ℝ)^(-Û))else 0)^2)*(∑n∈É N,(if P n then‖a n‖*Ê ((n:ℝ)^(-Û))else 0)^2):=bv _ _ _
  _=(∑n∈É N,if P n then(n:ℝ)^(-Û)else 0)*(∑n∈É N,if P n then‖a n‖^2*(n:ℝ)^(-Û)else 0):=by
   congr 1<;>refine Å rfl fun n _=>?_
   ·split_ifs;·exact dZ (Ó (È _) _)
    ·simp
   ·split_ifs;·rw[eV,dZ (Ó (È _) _)]
    ·simp
 have rf:ab (fun N:ℕ=>‖∑n∈É N,if P n then a n*Î ((n:ℝ)^(-Û))else 0‖^2) ϙ (𝓝 (‖∑' n:ℕ,if P n then a n*Î ((n:ℝ)^(-Û))else 0‖^2)):=(zp.hasSum.tendsto_sum_nat.norm).pow 2;have qk:ab (fun N:ℕ=>(∑n∈É N,if P n then(n:ℝ)^(-Û)else 0)*(∑n∈É N,if P n then‖a n‖^2*(n:ℝ)^(-Û)else 0)) ϙ (𝓝 ((∑' n:ℕ,if P n then(n:ℝ)^(-Û)else 0)*(∑' n:ℕ,if P n then‖a n‖^2*(n:ℝ)^(-Û)else 0))):=C5.hasSum.tendsto_sum_nat.mul zq.hasSum.tendsto_sum_nat;exact aw rf qk (Ú e6)
lemma en(θ:ℝ):‖Æ (Â*(θ:ℂ))-1‖≤|θ|:=by
 have h1:Æ (Â*(θ:ℂ))-1=Æ ((θ:ℂ)*Â)-1:=by congr 2;ring
 rw[h1,gh];have er:‖rc θ+rb θ*Â-1‖^2=(ϥ θ-1)^2+(Ġ θ)^2:=by rw[Ϧ,ū];simp only[fH,fL,cq,Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.sin_ofReal_im,pW,BG,fJ,fI,yI,nN,Complex.cos_ofReal_im,ja];ring
 have GK:(ϥ θ-1)^2+(Ġ θ)^2=4*(Ġ (θ/2))^2:=by
  have R0:=d3 (θ/2);have EE:ϥ θ=1-2*(Ġ (θ/2))^2:=by have:=mJ (θ/2);rw[show 2*(θ/2)=θ by ring]at this;nlinarith
  have G2:Ġ θ=2*Ġ (θ/2)*ϥ (θ/2):=by have:=yY (θ/2);rw[show 2*(θ/2)=θ by ring]at this;exact this
  rw[EE,G2];nlinarith
 have zw:|Ġ (θ/2)|≤|θ/2|:=Real.abs_sin_le_abs;have Ly:(Ġ (θ/2))^2≤(θ/2)^2:=by rw[←lG (Ġ (θ/2)),←lG (θ/2)];exact Þ (ź _) zw 2
 have Mk:‖rc θ+rb θ*Â-1‖^2≤|θ|^2:=by rw[er,GK,lG];linarith
 nlinarith[ô (rc θ+rb θ*Â-1),ź θ]
lemma b'{Ì k X Ķ:ℕ}[Ž Ì](b_:100≤X)(gM:Ì^k<Ķ)(a:ℕ):let Û:ℝ:=1+1/Real.log (X:ℝ);ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(n:ℝ)^(-Û)else 0)∧(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(n:ℝ)^(-Û)else 0)≤(2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ):=by
 intro Û;have df:1<Real.log (X:ℝ):=by
  have lv:(100:ℝ)≤(X:ℝ):=by exact_mod_cast b_
  have h1:Ä 1<(X:ℝ):=by linarith[Š]
  exact(Ϥ (by exact_mod_cast(show 0<X by omega))).mpr h1
 have Ī:0<Real.log (X:ℝ):=by linarith
 have lj:1<Û:=by simp only[Û];linarith[show 0<1/Real.log (X:ℝ)by positivity]
 have Ĳ:0<Ì^k:=ű (aV Ì) k;have a8:ê (fun n:ℕ=>(n:ℝ)^(-Û)):=by simpa[ü (È _)]using(ì.mpr lj)
 have GO:ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(n:ℝ)^(-Û)else 0):=a8.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun _=>by split_ifs<;>[exact ň;positivity]);refine⟨GO,?_⟩;have e6:∀N:ℕ,∑n∈É N,(if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(n:ℝ)^(-Û)else 0)≤(1/((Ì^k:ℕ):ℝ))*(1+1/(Û-1)):=by
  intro N;let S:=(É N).filter (fun n=>Ķ≤n∧n%(Ì^k)=a%(Ì^k));rw[←ë];let lW:ℕ→ℕ:=fun n=>(n-1)/(Ì^k);have gn:dI lW S:=by
   intro x hx y hy nZ;have pY:1≤x:=by have:=(Á.mp hx).2.1;omega
   have Ki:1≤y:=by have:=(Á.mp hy).2.1;omega
   have l':x%(Ì^k)=a%(Ì^k):=(Á.mp hx).2.2;have CO:y%(Ì^k)=a%(Ì^k):=(Á.mp hy).2.2;have w8:(x-1)%(Ì^k)=(y-1)%(Ì^k):=by
    rw[←aB]at l' CO⊢;have K':((x-1:ℕ):Ñ (Ì^k))+1=(x:Ñ (Ì^k)):=by have:=ŭ (fun z:ℕ=>(z:Ñ (Ì^k))) (ő pY);simpa[Α]using this
    have Gs:((y-1:ℕ):Ñ (Ì^k))+1=(y:Ñ (Ì^k)):=by have:=ŭ (fun z:ℕ=>(z:Ñ (Ì^k))) (ő Ki);simpa[Α]using this
    exact jC (by rw[K',Gs,l',CO])
   have h1:=ś (x-1) (Ì^k);have h2:=ś (y-1) (Ì^k);dsimp[lW]at nZ;rw[nZ,w8]at h1;omega
  have a':∀n∈S,(n:ℝ)^(-Û)≤(1/((Ì^k:ℕ):ℝ))*(if lW n=0 then(0:ℝ)else((lW n:ℕ):ℝ)^(-Û)):=by
   intro n hn;have hN:Ķ≤n:=(Á.mp hn).2.1;have e7:Ì^k<n:=ä gM hN;have cP:1≤lW n:=bs (by omega) Ĳ;rw[ø (by omega)];have pf:(Ì^k)*lW n≤n:=(FH (n-1) (Ì^k)).trans (pM n 1);have ll:(0:ℝ)<(((Ì^k)*lW n:ℕ):ℝ):=by exact_mod_cast bY Ĳ cP
   have wx:((Ì^k:ℕ):ℝ)^(-Û)≤1/((Ì^k:ℕ):ℝ):=by rw[Ť,←Ļ];exact Ø (by exact_mod_cast Ĳ) (by linarith)
   calc(n:ℝ)^(-Û)≤(((Ì^k)*lW n:ℕ):ℝ)^(-Û):=ÿ ll (by exact_mod_cast pf) (by linarith)
   _=((Ì^k:ℕ):ℝ)^(-Û)*((lW n:ℕ):ℝ)^(-Û):=by rw[Ŕ,ϡ (È _) (È _)]
   _≤(1/((Ì^k:ℕ):ℝ))*((lW n:ℕ):ℝ)^(-Û):=Ë wx (Ó (È _) _)
  have g7:ê (fun j:ℕ=>if j=0 then(0:ℝ)else(j:ℝ)^(-Û)):=a8.of_nonneg_of_le (fun _=>by split_ifs<;>positivity) (fun _=>by split_ifs<;>[positivity;exact ň]);calc∑n∈S,(n:ℝ)^(-Û)≤∑n∈S,(1/((Ì^k:ℕ):ℝ))*(if lW n=0 then(0:ℝ)else((lW n:ℕ):ℝ)^(-Û)):=Í a'
  _=(1/((Ì^k:ℕ):ℝ))*∑n∈S,(if lW n=0 then(0:ℝ)else((lW n:ℕ):ℝ)^(-Û)):=by rw[←Ü]
  _=(1/((Ì^k:ℕ):ℝ))*∑j∈S.image lW,(if j=0 then(0:ℝ)else(j:ℝ)^(-Û)):=by congr 1;exact(Ĭ (f:=fun j:ℕ=>if j=0 then(0:ℝ)else(j:ℝ)^(-Û)) gn).symm
  _≤(1/((Ì^k:ℕ):ℝ))*∑' j:ℕ,(if j=0 then(0:ℝ)else(j:ℝ)^(-Û)):=Ç (iF _ (fun _ _=>by split_ifs<;>positivity) g7) (by positivity)
  _≤(1/((Ì^k:ℕ):ℝ))*(1+1/(Û-1)):=Ç (ϱ lj) (by positivity)
 have HT:=mG GO.hasSum.tendsto_sum_nat (Ú e6);have kx:1/(Û-1)=Real.log (X:ℝ):=by simp only[Û,Ū,gt]
 rw[kx]at HT;calc(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(n:ℝ)^(-Û)else 0)≤(1/((Ì^k:ℕ):ℝ))*(1+Real.log (X:ℝ)):=HT
 _≤(1/((Ì^k:ℕ):ℝ))*(2*Real.log (X:ℝ)):=Ç (by linarith) (by positivity)
 _=(2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ):=by ring
lemma dq{Ì k H X a H':ℕ}[Ž Ì](hk:2≤k)(hH:4≤H)(b_:100≤X){Q δ t:ℝ}(hQ:1≤Q)(pa:(Ì:ℝ)≤Q)(kr:0<δ)(gG:6*(H:ℝ)*δ≤(6/64:ℝ)*Ä (-(3*Q+47)))(qj:|t|≤2*Q*(X:ℝ)^δ)(kS:((Ì^k:ℕ):ℝ)<(X:ℝ)^(2*δ))(ny:Real.log ((max 1 ⌈(X:ℝ)^(2*δ)⌉₊+2*H:ℕ):ℝ)+1≤3*δ*Real.log (X:ℝ))(mB:(2*(H:ℝ))*(8*(H:ℝ)+1+2*Real.log ((Ì^k:ℕ):ℝ))≤(1/16:ℝ)*(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ))(mA:(2*(H:ℝ))*((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)≤(1/16:ℝ)*(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ))(pz:16*Q*(H:ℝ)^2*(X:ℝ)^(-δ)≤(1/16:ℝ)*Ä (-(3*Q+47)))(Ϣ:Ò ℂ Ì)(g â h:ℕ→*₀ ℂ)(g9:∀n,1≤n→‖g n‖=1)(ι:∀n,1≤n→‖â n‖=1)(Ϭ:∀p,p.Prime→¬p∣Ì→â p=Ϣ (p:Ñ Ì))(ų:∀n,1≤n→‖h n‖=1)(ni:∀p,p.Prime→p∣Ì→h p=1)(cu:∀n,1≤n→ g n=â n*Æ (Â*t*Real.log (n:ℝ))*h n)(b9:∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ)≤2*Q)(ha:a∈õ Ì k H)(lx:H'∈Ô H (2*H))(sF:ê (fun n:ℕ=>if n< max 1 ⌈(X:ℝ)^(2*δ)⌉₊then(0:ℝ)else‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-(1+1/Real.log (X:ℝ))))):let Û:ℝ:=1+1/Real.log (X:ℝ);let Ķ:ℕ:=max 1 ⌈(X:ℝ)^(2*δ)⌉₊;let Ϡ:ℂ:=(1/((Ì^k).totient:ℝ):ℂ)*∑' n:ℕ,if n=0 then(0:ℂ)else if Ā n Ì then h n*Î ((n:ℝ)^(-Û))else 0;‖∑m∈À 1 H',â (a+m)‖^2≤2*((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))/‖Ϡ‖^2*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0)+1/2:=by
 intro Û Ķ Ϡ;have tR:1≤Ķ:=Ě _ _;have mC:(X:ℝ)^(2*δ)≤(Ķ:ℝ):=(Υ _).trans (by exact_mod_cast ę 1 ⌈(X:ℝ)^(2*δ)⌉₊);have df:1<Real.log (X:ℝ):=by
  have lv:(100:ℝ)≤(X:ℝ):=by exact_mod_cast b_
  have h1:Ä 1<(X:ℝ):=by linarith[Š]
  exact(Ϥ (by exact_mod_cast(show 0<X by omega))).mpr h1
 have Ī:0<Real.log (X:ℝ):=by linarith
 have lj:1<Û:=by simp only[Û];linarith[show 0<1/Real.log (X:ℝ)by positivity]
 have ef:0<Ì:=aV Ì;have Ĳ:0<Ì^k:=ű ef k;have gM:Ì^k<Ķ:=by exact_mod_cast ä kS mC
 let bz:ℂ:=∑' n:ℕ,if n=0 then(0:ℂ)else if Ā n Ì then h n*Î ((n:ℝ)^(-Û))else 0;have pE:=(c8 hQ pa b_ ų b9).1;have kQ:(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ)≤‖Ϡ‖:=by
  have pe:((Ì^k).totient:ℝ)≤((Ì^k:ℕ):ℝ):=by exact_mod_cast FG _
  have cP:(0:ℝ)<((Ì^k).totient:ℝ):=by exact_mod_cast ϫ.mpr Ĳ
  have pk:1/((Ì^k:ℕ):ℝ)≤1/((Ì^k).totient:ℝ):=ï cP pe;have nt:‖Ϡ‖=(1/((Ì^k).totient:ℝ))*‖bz‖:=by simp only[Ϡ,bz,ç,Ť,eU,á,yA]
  rw[nt];calc(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ)=(1/((Ì^k:ℕ):ℝ))*(Ä (-(3*Q+47))*Real.log (X:ℝ)):=by ring
  _≤(1/((Ì^k).totient:ℝ))*‖bz‖:=Ź pk pE (by positivity) (by positivity)
 have px:0<‖Ϡ‖:=ä (by positivity) kQ;have a8:ê (fun n:ℕ=>(n:ℝ)^(-Û)):=by simpa[ü (È _)]using(ì.mpr lj)
 have qY:=fun a=>b' b_ gM a;have kH:Œ Ì k H a:=(Á.mp ha).2;have q6:H'≤2*H:=(ċ.mp lx).2;have rL:∀n m:ℕ,Ķ≤n→n%(Ì^k)=a%(Ì^k)→m∈À 1 H'→â (n+m)=â (a+m):=by
  intro n m R' jr hm;have n5:m∈À 1 (2*H):=Ã.mpr ⟨(Ã.mp hm).1,(Ã.mp hm).2.trans q6⟩;have Ap:Œ Ì k H n:=by
   intro p hp ic j hj Hf;apply kH p hp ic j hj;have kD:p^k∣Ì^k:=Fz ic k;have h1:(n+j)%(p^k)=(a+j)%(p^k):=by have:=ŭ (fun z=>z%(p^k)) (by rw[gX,jr,←gX]:(n+j)%(Ì^k)=(a+j)%(Ì^k));rwa[b5 (n+j) kD,b5 (a+j) kD]at this
   rw[dJ,←h1,←dJ];exact Hf
  have OM:=bh hk Ϣ â Ϭ kH n5;have FX:=bh hk Ϣ â Ϭ Ap n5;have w6:(n+m)%(Ì^k)=(a+m)%(Ì^k):=by rw[gX,jr,←gX]
  have tB:cU (n+m) (Ì^k)=cU (a+m) (Ì^k):=by rw[J4 (n+m),KS,w6,←KS,J4]
  let d:=cU (a+m) (Ì^k);have cg:d∣Ì^(k-1):=OM.1;have ϧ:0<d:=bM _ (by have:=(Ã.mp hm).1;omega);have nm:(((n+m)/d:ℕ):Ñ Ì)=(((a+m)/d:ℕ):Ñ Ì):=by
   rw[aB];have IC:d*Ì∣Ì^k:=by
    have iv:Ì^k=Ì^(k-1)*Ì:=by rw[←ag,ő (by omega)]
    rw[iv];exact mul_dvd_mul_right cg Ì
   have w7:(n+m)%(d*Ì)=(a+m)%(d*Ì):=by have:=ŭ (fun z=>z%(d*Ì)) w6;rwa[b5 _ IC,b5 _ IC]at this
   have QB:d∣n+m:=by dsimp only[d];rw[←tB];exact ϸ (n+m) (Ì^k)
   have QC:d∣a+m:=ϸ (a+m) (Ì^k);have h1:(d*((n+m)/d))%(d*Ì)=(d*((a+m)/d))%(d*Ì):=by rw[ς QB,ς QC];exact w7
   rw[br,br]at h1;exact ρ ϧ h1
  rw[FX.2,OM.2,tB,nm]
 let nO:ℂ:=∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',g (n+m)*Æ (-Â*t*Real.log (n:ℝ)))*Î ((n:ℝ)^(-Û))else 0;let yR:ℂ:=∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',â (a+m)*h (n+m))*Î ((n:ℝ)^(-Û))else 0;have wd:ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',g (n+m)*Æ (-Â*t*Real.log (n:ℝ)))*Î ((n:ℝ)^(-Û))else 0):=by
  refine ī (g:=fun n:ℕ=>(H':ℝ)*(n:ℝ)^(-Û)) (a8.mul_left _) fun n=>?_;split_ifs with hc
  ·rw[ç,á,ã (Ó (È _) _)];apply Ë _ (Ó (È _) _);calc‖∑m∈À 1 H',g (n+m)*Æ (-Â*t*Real.log (n:ℝ))‖≤∑m∈À 1 H',‖g (n+m)*Æ (-Â*t*Real.log (n:ℝ))‖:=Ħ _ _
   _=∑_m∈À 1 H',(1:ℝ):=Å rfl fun m hm=>by
    rw[ç,g9 (n+m) (by have:=(Ã.mp hm).1;omega),Ċ];have:-Â*(t:ℂ)*(Real.log (n:ℝ):ℂ)=((-(t*Real.log (n:ℝ)):ℝ):ℂ)*Â:=by push_cast;ring
    rw[this];exact Ĩ _
   _=(H':ℝ):=by simp
  ·simp;positivity
 have C_:ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',â (a+m)*h (n+m))*Î ((n:ℝ)^(-Û))else 0):=by
  refine ī (g:=fun n:ℕ=>(H':ℝ)*(n:ℝ)^(-Û)) (a8.mul_left _) fun n=>?_;split_ifs with hc
  ·rw[ç,á,ã (Ó (È _) _)];apply Ë _ (Ó (È _) _);calc‖∑m∈À 1 H',â (a+m)*h (n+m)‖≤∑m∈À 1 H',‖â (a+m)*h (n+m)‖:=Ħ _ _
   _=∑_m∈À 1 H',(1:ℝ):=Å rfl fun m hm=>by have et:1≤ m:=(Ã.mp hm).1;rw[ç,ι (a+m) (by omega),ų (n+m) (by omega),Ċ]
   _=(H':ℝ):=by simp
  ·simp;positivity
 have JA:‖nO-yR‖≤(1/16:ℝ)*‖Ϡ‖:=by
  have ņ:nO-yR=∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',â (a+m)*h (n+m)*(Æ (Â*t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)))-1))*Î ((n:ℝ)^(-Û))else 0:=by
   rw[←wd.tsum_sub C_];congr 1;ext n;split_ifs with hc
   ·rw[←RF,←aK];congr 1;refine Å rfl fun m hm=>?_;have et:1≤ m:=(Ã.mp hm).1;rw[cu (n+m) (by omega),rL n m hc.1 hc.2 hm];have g_:Æ (Â*t*Real.log ((n+m:ℕ):ℝ))*Æ (-Â*t*Real.log (n:ℝ))=Æ (Â*t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ))):=by rw[←Ř];congr 1;push_cast;ring
    calc â (a+m)*Æ (Â*↑t*↑(Real.log ↑(n+m)))*h (n+m)*Æ (-Â*↑t*↑(Real.log ↑n))-â (a+m)*h (n+m)=â (a+m)*h (n+m)*(Æ (Â*↑t*↑(Real.log ↑(n+m)))*Æ (-Â*↑t*↑(Real.log ↑n))-1):=by ring
    _=_:=by rw[g_]
   ·simp
  rw[ņ];have yL:∀n:ℕ,‖if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',â (a+m)*h (n+m)*(Æ (Â*t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)))-1))*Î ((n:ℝ)^(-Û))else 0‖≤(8*Q*(H:ℝ)^2*(X:ℝ)^(-δ))*(if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(n:ℝ)^(-Û)else 0):=by
   intro n;split_ifs with hc
   ·rw[ç,á,ã (Ó (È _) _)];apply Ë _ (Ó (È _) _);have ak:(0:ℝ)<(n:ℝ):=by exact_mod_cast(show 0<n by omega)
    have bk:(0:ℝ)<(X:ℝ):=by exact_mod_cast(show 0<X by omega)
    have Mu:1/(n:ℝ)≤(X:ℝ)^(-(2*δ)):=by rw[ü bk.le,←Ť];exact ï (ł bk _) (mC.trans (by exact_mod_cast hc.1))
    calc‖∑m∈À 1 H',â (a+m)*h (n+m)*(Æ (Â*t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)))-1)‖≤∑m∈À 1 H',‖â (a+m)*h (n+m)*(Æ (Â*t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)))-1)‖:=Ħ _ _
    _≤∑_m∈À 1 H',(4*Q*(H:ℝ)*(X:ℝ)^(-δ)):=by
     refine Í fun m hm=>?_;have et:1≤ m:=(Ã.mp hm).1;have n5:m≤2*H:=(Ã.mp hm).2.trans q6;rw[ç,ç,ι (a+m) (by omega),ų (n+m) (by omega),Ċ,Ċ];let θ:ℝ:=t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ));have pq:‖Æ (Â*(θ:ℂ))-1‖≤|θ|:=en θ;have ns:Â*(t:ℂ)*((Real.log ((n+m:ℕ):ℝ):ℂ)-(Real.log (n:ℝ):ℂ))=Â*(θ:ℂ):=by simp only[θ];push_cast;ring
     rw[ns];have nc:0≤Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)∧Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)≤(m:ℝ)/(n:ℝ):=by
      have eu:Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)=Real.log (((n+m:ℕ):ℝ)/(n:ℝ)):=(cI (by positivity) ak.ne').symm;rw[eu];have un:((n+m:ℕ):ℝ)/(n:ℝ)=1+(m:ℝ)/(n:ℝ):=by push_cast;field_simp[ak.ne']
      rw[un];constructor;·exact Č (by linarith[show 0≤(m:ℝ)/(n:ℝ)by positivity])
      ·linarith[Ń (show 0<1+(m:ℝ)/(n:ℝ)by positivity)]
     have CK:|θ|≤4*Q*(H:ℝ)*(X:ℝ)^(-δ):=by
      simp only[θ,a7,ă nc.1];have B5:(m:ℝ)≤2*(H:ℝ):=by exact_mod_cast n5
      have zK:(X:ℝ)^δ*(X:ℝ)^(-(2*δ))=(X:ℝ)^(-δ):=by rw[←Ŋ bk];congr 1;ring
      calc|t| *(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ))≤(2*Q*(X:ℝ)^δ)*((m:ℝ)*(1/(n:ℝ))):=by rw[Sv];exact Ź qj nc.2 nc.1 (by positivity)
      _≤(2*Q*(X:ℝ)^δ)*((2*(H:ℝ))*(X:ℝ)^(-(2*δ))):=by gcongr
      _=4*Q*(H:ℝ)*((X:ℝ)^δ*(X:ℝ)^(-(2*δ))):=by ring
      _=4*Q*(H:ℝ)*(X:ℝ)^(-δ):=by rw[zK]
     exact pq.trans CK
    _=(H':ℝ)*(4*Q*(H:ℝ)*(X:ℝ)^(-δ)):=by simp
    _≤(2*(H:ℝ))*(4*Q*(H:ℝ)*(X:ℝ)^(-δ)):=by apply Ë (by exact_mod_cast q6) (by positivity)
    _=8*Q*(H:ℝ)^2*(X:ℝ)^(-δ):=by ring
   ·simp
  have GO:=(qY a).1;have qp:ê (fun n:ℕ=>‖if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',â (a+m)*h (n+m)*(Æ (Â*t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)))-1))*Î ((n:ℝ)^(-Û))else 0‖):=(GO.mul_left _).of_nonneg_of_le (fun _=>ô _) yL;calc‖∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',â (a+m)*h (n+m)*(Æ (Â*t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)))-1))*Î ((n:ℝ)^(-Û))else 0‖≤∑' n:ℕ,‖if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(∑m∈À 1 H',â (a+m)*h (n+m)*(Æ (Â*t*(Real.log ((n+m:ℕ):ℝ)-Real.log (n:ℝ)))-1))*Î ((n:ℝ)^(-Û))else 0‖:=a5 qp
  _≤∑' n:ℕ,(8*Q*(H:ℝ)^2*(X:ℝ)^(-δ))*(if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(n:ℝ)^(-Û)else 0):=ο yL qp (GO.mul_left _)
  _=(8*Q*(H:ℝ)^2*(X:ℝ)^(-δ))*∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then(n:ℝ)^(-Û)else 0:=au
  _≤(8*Q*(H:ℝ)^2*(X:ℝ)^(-δ))*((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ)):=Ç (qY a).2 (by positivity)
  _=(16*Q*(H:ℝ)^2*(X:ℝ)^(-δ))*((1/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ)):=by ring
  _≤((1/16:ℝ)*Ä (-(3*Q+47)))*((1/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ)):=Ë pz (by positivity)
  _=(1/16:ℝ)*((1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ)):=by ring
  _≤(1/16:ℝ)*‖Ϡ‖:=Ç kQ (by norm_num)
 have Sf:‖yR-Ϡ*∑m∈À 1 H',â (a+m)‖≤(7/16:ℝ)*‖Ϡ‖:=by
  have ku:yR=∑m∈À 1 H',â (a+m)*∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0:=by
   have LA:∀m∈À 1 H',ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then â (a+m)*h (n+m)*Î ((n:ℝ)^(-Û))else 0):=by
    intro m hm;refine ī (g:=fun n:ℕ=>(n:ℝ)^(-Û)) a8 fun n=>?_;split_ifs;·have et:1≤ m:=(Ã.mp hm).1;rw[ç,ç,ι (a+m) (by omega),ų (n+m) (by omega),Ċ,Ċ,á,ã (Ó (È _) _)]
    ·simp;positivity
   have h1:yR=∑m∈À 1 H',∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then â (a+m)*h (n+m)*Î ((n:ℝ)^(-Û))else 0:=by
    dsimp only[yR];rw[←c_ LA];congr 1;ext n;split_ifs;·rw[ŧ]
    ·simp
   rw[h1];refine Å rfl fun m _=>?_;rw[←au];congr 1;ext n;split_ifs<;>ring
  rw[ku,Ü,←aK];have xT:∀m∈À 1 H',‖â (a+m)*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0)-Ϡ*â (a+m)‖≤8*(H:ℝ)+(1+(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1))+((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)+2*Real.log ((Ì^k:ℕ):ℝ):=by
   intro m hm;have et:1≤ m:=(Ã.mp hm).1;have n5:m∈À 1 (2*H):=Ã.mpr ⟨et,(Ã.mp hm).2.trans q6⟩;have j3:â (a+m)*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0)-Ϡ*â (a+m)=â (a+m)*((∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0)-Ϡ):=by ring
   rw[j3,ç,ι (a+m) (by omega),Ċ];exact fV hk hH b_ tR kH n5 hQ pa ų ni b9
  calc‖∑m∈À 1 H',(â (a+m)*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0)-Ϡ*â (a+m))‖≤∑m∈À 1 H',‖â (a+m)*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then h (n+m)*Î ((n:ℝ)^(-Û))else 0)-Ϡ*â (a+m)‖:=Ħ _ _
  _≤(H':ℝ)*(8*(H:ℝ)+(1+(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1))+((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)+2*Real.log ((Ì^k:ℕ):ℝ)):=by
   calc∑m∈À 1 H',_≤∑_m∈À 1 H',_:=Í xT
   _=(H':ℝ)*_:=by rw[Ę,ŀ,show H'+1-1=H' by omega,ŗ]
  _≤(2*(H:ℝ))*(8*(H:ℝ)+1+2*Real.log ((Ì^k:ℕ):ℝ))+(2*(H:ℝ))*((1/((Ì^k:ℕ):ℝ))*(3*δ*Real.log (X:ℝ)))+(2*(H:ℝ))*(((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)):=by
   have Nz:(H':ℝ)≤2*(H:ℝ):=by exact_mod_cast q6
   have DX:0≤Real.log ((Ì^k:ℕ):ℝ):=Č (by exact_mod_cast Ĳ);have v0:0≤8*(H:ℝ)+(1+(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1))+((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)+2*Real.log ((Ì^k:ℕ):ℝ):=by have:0≤Real.log ((Ķ+2*H:ℕ):ℝ):=Č (by exact_mod_cast(show 1≤Ķ+2*H by omega));positivity
   have h1:=Ë Nz v0;have h2:(1/((Ì^k:ℕ):ℝ))*(Real.log ((Ķ+2*H:ℕ):ℝ)+1)≤(1/((Ì^k:ℕ):ℝ))*(3*δ*Real.log (X:ℝ)):=Ç ny (by positivity);nlinarith
  _≤(1/16+6/64+1/16:ℝ)*((1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ)):=by
   have DS:(2*(H:ℝ))*((1/((Ì^k:ℕ):ℝ))*(3*δ*Real.log (X:ℝ)))=(6*(H:ℝ)*δ)*((1/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ)):=by ring
   have Ox:(6*(H:ℝ)*δ)*((1/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))≤((6/64:ℝ)*Ä (-(3*Q+47)))*((1/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ)):=Ë gG (by positivity);linarith
  _≤(7/16:ℝ)*‖Ϡ‖:=by
   have:(1/16+6/64+1/16:ℝ)≤7/16:=by norm_num
   nlinarith
 have Sg:‖nO-Ϡ*∑m∈À 1 H',â (a+m)‖≤(1/2:ℝ)*‖Ϡ‖:=by
  have:nO-Ϡ*∑m∈À 1 H',â (a+m)=(nO-yR)+(yR-Ϡ*∑m∈À 1 H',â (a+m)):=by ring
  rw[this];linarith[ŷ (nO-yR) (yR-Ϡ*∑m∈À 1 H',â (a+m))]
 have C':ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0):=by
  refine(sF).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) fun n=>?_;split_ifs with h1 h2;·omega
  ·exact ň
  ·exact ň
  ·positivity
 have na:∀n:ℕ,‖∑m∈À 1 H',g (n+m)*Æ (-Â*t*Real.log (n:ℝ))‖=‖∑m∈À 1 H',g (n+m)‖:=by
  intro n;rw[←ŧ,ç];have:-Â*(t:ℂ)*(Real.log (n:ℝ):ℂ)=((-(t*Real.log (n:ℝ)):ℝ):ℂ)*Â:=by push_cast;ring
  rw[this,Ĩ,ž]
 have OV:‖nO‖^2≤((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0):=by have h1:=fq (fun n=>Ķ≤n∧n%(Ì^k)=a%(Ì^k)) (fun n=>∑m∈À 1 H',g (n+m)*Æ (-Â*t*Real.log (n:ℝ))) lj (qY a).1 (by simpa only[na]using C') wd;simp only[na]at h1;exact h1.trans (Ë (qY a).2 (Bt fun _=>by split_ifs<;>positivity))
 have C2:‖Ϡ‖*‖∑m∈À 1 H',â (a+m)‖≤‖nO‖+(1/2:ℝ)*‖Ϡ‖:=by
  have h1:Ϡ*∑m∈À 1 H',â (a+m)=nO-(nO-Ϡ*∑m∈À 1 H',â (a+m)):=by ring
  calc‖Ϡ‖*‖∑m∈À 1 H',â (a+m)‖=‖Ϡ*∑m∈À 1 H',â (a+m)‖:=(ç _ _).symm
  _≤‖nO‖+‖nO-Ϡ*∑m∈À 1 H',â (a+m)‖:=by
   have wU:‖Ϡ*∑m∈À 1 H',â (a+m)‖=‖nO-(nO-Ϡ*∑m∈À 1 H',â (a+m))‖:=by congr 1
   rw[wU];exact bA _ _
  _≤‖nO‖+(1/2:ℝ)*‖Ϡ‖:=by linarith
 have Om:‖Ϡ‖^2*‖∑m∈À 1 H',â (a+m)‖^2≤2*‖nO‖^2+(1/2:ℝ)*‖Ϡ‖^2:=by have h2:(‖Ϡ‖*‖∑m∈À 1 H',â (a+m)‖)^2≤(‖nO‖+(1/2:ℝ)*‖Ϡ‖)^2:=Þ (by positivity) C2 2;nlinarith only[h2,ĝ (‖nO‖-(1/2:ℝ)*‖Ϡ‖)]
 have EA:‖∑m∈À 1 H',â (a+m)‖^2≤2*‖nO‖^2/‖Ϡ‖^2+1/2:=by
  have oD:0<‖Ϡ‖^2:=av px;rw[←mul_le_mul_iff_left₀ oD];have:‖Ϡ‖^2*(2*‖nO‖^2/‖Ϡ‖^2+1/2)=2*‖nO‖^2+(1/2:ℝ)*‖Ϡ‖^2:=by field_simp[oD.ne']
  linarith
 calc‖∑m∈À 1 H',â (a+m)‖^2≤2*‖nO‖^2/‖Ϡ‖^2+1/2:=EA
 _≤2*(((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0))/‖Ϡ‖^2+1/2:=by gcongr
 _=2*((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))/‖Ϡ‖^2*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0)+1/2:=by ring
lemma fC{Ì k H X:ℕ}[Ž Ì](hk:2≤k)(hH:4≤H)(b_:100≤X){B Q δ t:ℝ}(KP:0≤B)(hQ:1≤Q)(pa:(Ì:ℝ)≤Q)(kr:0<δ)(gG:6*(H:ℝ)*δ≤(6/64:ℝ)*Ä (-(3*Q+47)))(qj:|t|≤2*Q*(X:ℝ)^δ)(kS:((Ì^k:ℕ):ℝ)<(X:ℝ)^(2*δ))(ny:Real.log ((max 1 ⌈(X:ℝ)^(2*δ)⌉₊+2*H:ℕ):ℝ)+1≤3*δ*Real.log (X:ℝ))(mB:(2*(H:ℝ))*(8*(H:ℝ)+1+2*Real.log ((Ì^k:ℕ):ℝ))≤(1/16:ℝ)*(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ))(mA:(2*(H:ℝ))*((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)≤(1/16:ℝ)*(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ))(pz:16*Q*(H:ℝ)^2*(X:ℝ)^(-δ)≤(1/16:ℝ)*Ä (-(3*Q+47)))(Ϣ:Ò ℂ Ì)(g â h:ℕ→*₀ ℂ)(g9:∀n,1≤n→‖g n‖=1)(ι:∀n,1≤n→‖â n‖=1)(Ϭ:∀p,p.Prime→¬p∣Ì→â p=Ϣ (p:Ñ Ì))(ų:∀n,1≤n→‖h n‖=1)(ni:∀p,p.Prime→p∣Ì→h p=1)(cu:∀n,1≤n→ g n=â n*Æ (Â*t*Real.log (n:ℝ))*h n)(b9:∑p∈(À 1 X).filter Õ,(1-(h p).re)/(p:ℝ)≤2*Q)(mE:∀H'∈Ô H (2*H),ê (fun n:ℕ=>if n< max 1 ⌈(X:ℝ)^(2*δ)⌉₊then(0:ℝ)else‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-(1+1/Real.log (X:ℝ)))))(nA:(1/(H:ℝ))*∑H'∈Ô H (2*H),∑' n:ℕ,(if n< max 1 ⌈(X:ℝ)^(2*δ)⌉₊then(0:ℝ)else‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-(1+1/Real.log (X:ℝ))))≤16*(B+1)*Real.log (X:ℝ)):(1/((Ì^k:ℕ):ℝ))*∑a∈õ Ì k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (a+m)‖^2≤64*(B+1)*Ä (6*Q+94)+1:=by
 let Û:ℝ:=1+1/Real.log (X:ℝ);let Ķ:ℕ:=max 1 ⌈(X:ℝ)^(2*δ)⌉₊;have tR:1≤Ķ:=Ě _ _;have mC:(X:ℝ)^(2*δ)≤(Ķ:ℝ):=(Υ _).trans (by exact_mod_cast ę 1 ⌈(X:ℝ)^(2*δ)⌉₊);have df:1<Real.log (X:ℝ):=by
  have lv:(100:ℝ)≤(X:ℝ):=by exact_mod_cast b_
  have h1:Ä 1<(X:ℝ):=by linarith[Š]
  exact(Ϥ (by exact_mod_cast(show 0<X by omega))).mpr h1
 have Ī:0<Real.log (X:ℝ):=by linarith
 have lj:1<Û:=by simp only[Û];linarith[show 0<1/Real.log (X:ℝ)by positivity]
 have ef:0<Ì:=aV Ì;have Ĳ:0<Ì^k:=ű ef k;have gM:Ì^k<Ķ:=by exact_mod_cast ä kS mC
 let bz:ℂ:=∑' n:ℕ,if n=0 then(0:ℂ)else if Ā n Ì then h n*Î ((n:ℝ)^(-Û))else 0;let Ϡ:ℂ:=(1/((Ì^k).totient:ℝ):ℂ)*bz;have pE:=(c8 hQ pa b_ ų b9).1;have kQ:(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ)≤‖Ϡ‖:=by
  have pe:((Ì^k).totient:ℝ)≤((Ì^k:ℕ):ℝ):=by exact_mod_cast FG _
  have cP:(0:ℝ)<((Ì^k).totient:ℝ):=by exact_mod_cast ϫ.mpr Ĳ
  have pk:1/((Ì^k:ℕ):ℝ)≤1/((Ì^k).totient:ℝ):=ï cP pe;have nt:‖Ϡ‖=(1/((Ì^k).totient:ℝ))*‖bz‖:=by simp only[Ϡ,ç,Ť,eU,á,yA]
  rw[nt];calc(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ)=(1/((Ì^k:ℕ):ℝ))*(Ä (-(3*Q+47))*Real.log (X:ℝ)):=by ring
  _≤(1/((Ì^k).totient:ℝ))*‖bz‖:=Ź pk pE (by positivity) (by positivity)
 have px:0<‖Ϡ‖:=ä (by positivity) kQ;have a8:ê (fun n:ℕ=>(n:ℝ)^(-Û)):=by simpa[ü (È _)]using(ì.mpr lj)
 have qY:=fun a=>b' b_ gM a;have Ds:∀a∈õ Ì k H,∀H'∈Ô H (2*H),‖∑m∈À 1 H',â (a+m)‖^2≤2*((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))/‖Ϡ‖^2*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0)+1/2:=fun a ha H' lx=>dq hk hH b_ hQ pa kr gG qj kS ny mB mA pz Ϣ g â h g9 ι Ϭ ų ni cu b9 ha lx (mE H' lx);have wb:∀H'∈Ô H (2*H),∑a∈õ Ì k H,(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0)≤∑' n:ℕ,(if n<Ķ then(0:ℝ)else‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)):=by
  intro H' lx;have LA:∀a∈À 1 (Ì^k),ê (fun n:ℕ=>if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0):=by intro a _;refine(mE H' lx).of_nonneg_of_le (fun _=>by split_ifs<;>positivity) fun n=>?_;split_ifs with h1 h2<;>[omega;exact ň;exact ň;positivity]
  calc∑a∈õ Ì k H,(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0)≤∑a∈À 1 (Ì^k),(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0):=Ð (Κ _ _) fun _ _ _=>Bt fun _=>by split_ifs<;>positivity
  _=∑' n:ℕ,∑a∈À 1 (Ì^k),if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0:=(c_ LA).symm
  _=∑' n:ℕ,(if n<Ķ then(0:ℝ)else‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)):=by
   congr 1;ext n;by_cases bD:n<Ķ;·rw[ĉ bD];exact Ş fun a _=>by rw[ø (by omega)]
   ·rw[ø bD];let r:ℕ:=if n%(Ì^k)=0 then Ì^k else n%(Ì^k);have iT:r∈À 1 (Ì^k):=by
     simp only[r];split_ifs with hz;·exact Ã.mpr ⟨Ĳ,ň⟩
     ·exact Ã.mpr ⟨Ρ hz,(ϔ n Ĳ).le⟩
    have wu:r%(Ì^k)=n%(Ì^k):=by
     simp only[r];split_ifs with hz;·rw[ec,hz]
     ·exact ġ (ϔ n Ĳ)
    rw[bg r];·rw[ĉ ⟨by omega,wu.symm⟩]
    ·intro a ha M';rw[ø];intro⟨_,jr⟩;apply M';have oO:1≤a:=(Ã.mp ha).1;have ri:a≤Ì^k:=(Ã.mp ha).2;have xw:a%(Ì^k)=r%(Ì^k):=jr.symm.trans wu.symm;by_cases Nc:a=Ì^k<;>by_cases LN:r=Ì^k;·omega
     ·rw[Nc,ec]at xw;have k7:1≤r:=(Ã.mp iT).1;have G7:r≤Ì^k:=(Ã.mp iT).2;have:r%(Ì^k)=r:=ġ (by omega);omega
     ·rw[LN,ec]at xw;have:a%(Ì^k)=a:=ġ (by omega);omega
     ·have k7:1≤r:=(Ã.mp iT).1;have G7:r≤Ì^k:=(Ã.mp iT).2;have:a%(Ì^k)=a:=ġ (by omega);have:r%(Ì^k)=r:=ġ (by omega);omega
    ·intro iw;exact absurd iT iw
 have e_:(0:ℝ)<(H:ℝ):=by exact_mod_cast(show 0<H by omega)
 have wy:(0:ℝ)<((Ì^k:ℕ):ℝ):=by exact_mod_cast Ĳ
 have sd:((õ Ì k H).card:ℝ)≤((Ì^k:ℕ):ℝ):=by have h1:(õ Ì k H).card≤(À 1 (Ì^k)).card:=Ĝ (Κ _ _);simpa using(show((õ Ì k H).card:ℝ)≤((À 1 (Ì^k)).card:ℝ)by exact_mod_cast h1)
 have rX:(Real.log (X:ℝ)/((Ì^k:ℕ):ℝ))/‖Ϡ‖≤Ä (3*Q+47):=by
  rw[ĩ px];have dn:=Ç kQ (ö (3*Q+47)).le;have e8:Ä (3*Q+47)*Ä (-(3*Q+47))=1:=by rw[←ϻ];simp
  have f8:Ä (3*Q+47)*((1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ))=Real.log (X:ℝ)/((Ì^k:ℕ):ℝ):=by
   calc _=(Ä (3*Q+47)*Ä (-(3*Q+47)))*(Real.log (X:ℝ)/((Ì^k:ℕ):ℝ)):=by ring
   _=Real.log (X:ℝ)/((Ì^k:ℕ):ℝ):=by rw[e8,Ċ]
  linarith
 have FQ:(Real.log (X:ℝ)/((Ì^k:ℕ):ℝ))^2/‖Ϡ‖^2≤Ä (6*Q+94):=by
  have h1:((Real.log (X:ℝ)/((Ì^k:ℕ):ℝ))/‖Ϡ‖)^2≤(Ä (3*Q+47))^2:=Þ (by positivity) rX 2;rw[ok]at h1;have h2:(Ä (3*Q+47))^2=Ä (6*Q+94):=by rw[sq,←ϻ];congr 1;ring
  linarith
 calc(1/((Ì^k:ℕ):ℝ))*∑a∈õ Ì k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (a+m)‖^2≤(1/((Ì^k:ℕ):ℝ))*∑a∈õ Ì k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),(2*((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))/‖Ϡ‖^2*(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0)+1/2):=by apply Ç _ (by positivity);refine Í fun a ha=>Ç ?_ (by positivity);exact Í fun H' lx=>Ds a ha H' lx
 _=(1/((Ì^k:ℕ):ℝ))*(2*((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))/‖Ϡ‖^2)*((1/(H:ℝ))*∑H'∈Ô H (2*H),∑a∈õ Ì k H,(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0))+(1/((Ì^k:ℕ):ℝ))*((õ Ì k H).card:ℝ)*(1/2):=by
  have su:∀a∈õ Ì k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),(1/2:ℝ)=1/2:=by intro a _;rw[Ę,i6,show 2*H-H=H by omega,ŗ];field_simp[e_.ne']
  simp_rw[ā,mul_add,ā];have DD:(1/((Ì^k:ℕ):ℝ))*∑a∈õ Ì k H,(1/(H:ℝ))*∑KR∈Ô H (2*H),(1/2:ℝ)=(1/((Ì^k:ℕ):ℝ))*((õ Ì k H).card:ℝ)*(1/2):=by rw[Å rfl su,Ę,ŗ];ring
  rw[mul_add,DD];congr 1;simp_rw[←Ü];rw[đ (s:=õ Ì k H) (t:=Ô H (2*H))];ring
 _≤(1/((Ì^k:ℕ):ℝ))*(2*((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))/‖Ϡ‖^2)*(16*(B+1)*Real.log (X:ℝ))+1/2:=by
  have h1:(1/(H:ℝ))*∑H'∈Ô H (2*H),∑a∈õ Ì k H,(∑' n:ℕ,if Ķ≤n∧n%(Ì^k)=a%(Ì^k)then‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)else 0)≤16*(B+1)*Real.log (X:ℝ):=by
   calc _≤(1/(H:ℝ))*∑H'∈Ô H (2*H),∑' n:ℕ,(if n<Ķ then(0:ℝ)else‖∑m∈À 1 H',g (n+m)‖^2*(n:ℝ)^(-Û)):=by apply Ç _ (by positivity);exact Í fun H' lx=>wb H' lx
   _≤16*(B+1)*Real.log (X:ℝ):=nA
  have h2:(1/((Ì^k:ℕ):ℝ))*((õ Ì k H).card:ℝ)*(1/2)≤1/2:=by
   have:(1/((Ì^k:ℕ):ℝ))*((õ Ì k H).card:ℝ)≤1:=by rw[nG,ό wy];exact sd
   linarith
  have h3:=Ç h1 (show 0≤(1/((Ì^k:ℕ):ℝ))*(2*((2/((Ì^k:ℕ):ℝ))*Real.log (X:ℝ))/‖Ϡ‖^2)by positivity);linarith
 _=64*(B+1)*((Real.log (X:ℝ)/((Ì^k:ℕ):ℝ))^2/‖Ϡ‖^2)+1/2:=by ring
 _≤64*(B+1)*Ä (6*Q+94)+1:=by nlinarith
lemma lX:Br:=by
 intro μ B KP hB Hc;obtain⟨Q,hQ,pb⟩:=Hc (1/8) (by norm_num);let bS:ℝ:=64*(B+1)*Ä (6*Q+94)+1;have JH:1≤bS:=by simp only[bS];linarith[show 0≤64*(B+1)*Ä (6*Q+94)by positivity]
 let aM:ℕ:=max 1 ⌊Q⌋₊;have ur:0<aM:=by positivity
 have uQ:∀Ì∈À 1 aM,∃pK:ℕ,4≤pK∧∀H:ℕ,pK≤H→∃kq:ℕ,2≤kq∧∀k:ℕ,kq≤k→∀(Ϣ:Ò ℂ Ì),Ϣ.IsPrimitive→∀(â:ℕ→*₀ ℂ),(∀n,1≤n→‖â n‖=1)→(∀p,p.Prime→¬p∣Ì→â p=Ϣ (p:Ñ Ì))→¬((1/((Ì^k:ℕ):ℝ))*∑a∈õ Ì k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (a+m)‖^2≤bS):=by intro Ì ep;haveI:Ž Ì:=⟨by have:=(Ã.mp ep).1;omega⟩;exact dQ Ì bS JH
 choose H0 KN Ao using uQ;let H:ℕ:=max 4 (∑Ì∈À 1 aM,if h:Ì∈À 1 aM then H0 Ì h else 0);have yd:4≤H:=Ě _ _;have Ci:∀Ì(ep:Ì∈À 1 aM),H0 Ì ep≤H:=by
  intro Ì ep;have h1:H0 Ì ep≤∑r∈À 1 aM,if h:r∈À 1 aM then H0 r h else 0:=by have al:=a_ (f:=fun r=>if h:r∈À 1 aM then H0 r h else 0) (fun _ _=>nQ _) ep;simpa[ep]using al
  exact h1.trans (ę _ _)
 have D8:∀Ì(ep:Ì∈À 1 aM),∃kq:ℕ,2≤kq∧∀k:ℕ,kq≤k→∀(Ϣ:Ò ℂ Ì),Ϣ.IsPrimitive→∀(â:ℕ→*₀ ℂ),(∀n,1≤n→‖â n‖=1)→(∀p,p.Prime→¬p∣Ì→â p=Ϣ (p:Ñ Ì))→¬((1/((Ì^k:ℕ):ℝ))*∑a∈õ Ì k H,(1/(H:ℝ))*∑H'∈Ô H (2*H),‖∑m∈À 1 H',â (a+m)‖^2≤bS):=fun Ì ep=>Ao Ì ep H (Ci Ì ep);choose K0 KL An using D8;let k:ℕ:=max 2 (∑Ì∈À 1 aM,if h:Ì∈À 1 aM then K0 Ì h else 0);have D7:2≤k:=Ě _ _;have H1:∀Ì(ep:Ì∈À 1 aM),K0 Ì ep≤k:=by
  intro Ì ep;have h1:K0 Ì ep≤∑r∈À 1 aM,if h:r∈À 1 aM then K0 r h else 0:=by have al:=a_ (f:=fun r=>if h:r∈À 1 aM then K0 r h else 0) (fun _ _=>nQ _) ep;simpa[ep]using al
  exact h1.trans (ę _ _)
 let δ:ℝ:=min (1/2) (Ä (-(3*Q+47))/(64*(H:ℝ)));have kr:0<δ:=lt_min (by norm_num) (by positivity);have Gl:δ≤1/2:=p0 _ _;have gG:6*(H:ℝ)*δ≤(6/64:ℝ)*Ä (-(3*Q+47)):=by
  have e_:(0:ℝ)<(H:ℝ):=by exact_mod_cast(show 0<H by omega)
  have h1:δ≤Ä (-(3*Q+47))/(64*(H:ℝ)):=kc _ _;calc 6*(H:ℝ)*δ≤6*(H:ℝ)*(Ä (-(3*Q+47))/(64*(H:ℝ))):=Ç h1 (by positivity)
  _=(6/64:ℝ)*Ä (-(3*Q+47)):=by field_simp[e_.ne']
 obtain⟨JY,qX,PX⟩:=fu Q δ hQ kr Gl;have fA:ab (fun X:ℕ=>(X:ℝ)) ϙ ϙ:=cF;have f_:∀α:ℝ,0<α→ab (fun X:ℕ=>(X:ℝ)^α) ϙ ϙ:=fun α rD=>(Fx rD).comp fA;have g':ab (fun X:ℕ=>Real.log (X:ℝ)) ϙ ϙ:=Real.tendsto_log_atTop.comp fA;have ML:∀ᶠX:ℕ in ϙ,JY≤(X:ℝ):=(fA.eventually (ϰ JY));have MK:∀ᶠX:ℕ in ϙ,Q≤(⌊(X:ℝ)^δ⌋₊:ℝ):=by filter_upwards[(f_ δ kr).eventually (ϰ (Q+1))]with X hX;linarith[ϖ ((X:ℝ)^δ)]
 have MJ:∀ᶠX:ℕ in ϙ,((aM^k:ℕ):ℝ)<(X:ℝ)^(2*δ):=(f_ (2*δ) (by positivity)).eventually (mn ((aM^k:ℕ):ℝ));have MI:∀ᶠX:ℕ in ϙ,Real.log ((max 1 ⌈(X:ℝ)^(2*δ)⌉₊+2*H:ℕ):ℝ)+1≤3*δ*Real.log (X:ℝ):=by
  have Iu:∀ᶠX:ℕ in ϙ,(2*H+2:ℝ)≤(X:ℝ)^(2*δ):=(f_ (2*δ) (by positivity)).eventually (ϰ (2*H+2:ℝ));have It:∀ᶠX:ℕ in ϙ,Real.log 2+1≤δ*Real.log (X:ℝ):=by have h1:=(g'.eventually (ϰ ((Real.log 2+1)/δ)));filter_upwards[h1]with X hX;have:=(ĩ kr).mp hX;linarith
  have Is:∀ᶠX:ℕ in ϙ,(1:ℝ)≤(X:ℝ):=fA.eventually (ϰ 1);filter_upwards[Iu,It,Is]with X R9 R8 R7;have qW:0<(X:ℝ):=by linarith
  have xQ:(⌈(X:ℝ)^(2*δ)⌉₊:ℝ)≤(X:ℝ)^(2*δ)+1:=(fR (by positivity)).le;have z0:((max 1 ⌈(X:ℝ)^(2*δ)⌉₊+2*H:ℕ):ℝ)≤2*(X:ℝ)^(2*δ):=by push_cast;have h1:max (1:ℝ) (⌈(X:ℝ)^(2*δ)⌉₊:ℝ)≤(X:ℝ)^(2*δ)+1:=max_le (by linarith) xQ;linarith
  have eg:Real.log ((max 1 ⌈(X:ℝ)^(2*δ)⌉₊+2*H:ℕ):ℝ)≤Real.log (2*(X:ℝ)^(2*δ)):=é (by exact_mod_cast(show 0< max 1 ⌈(X:ℝ)^(2*δ)⌉₊+2*H by omega)) z0;rw[bX (by norm_num) (ł qW _).ne',aR qW]at eg;linarith
 have MH:∀ᶠX:ℕ in ϙ,(2*(H:ℝ))*(8*(H:ℝ)+1+2*Real.log ((aM^k:ℕ):ℝ))≤(1/16:ℝ)*(1/((aM^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ):=by
  let c1:ℝ:=(1/16:ℝ)*(1/((aM^k:ℕ):ℝ))*Ä (-(3*Q+47));have me:0<c1:=by positivity
  filter_upwards[g'.eventually (ϰ (((2*(H:ℝ))*(8*(H:ℝ)+1+2*Real.log ((aM^k:ℕ):ℝ)))/c1))]with X hX;exact(ĩ me).mp hX|>.trans_eq (by ring)
 have MG:∀ᶠX:ℕ in ϙ,(2*(H:ℝ))*((aM^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)≤(1/16:ℝ)*(1/((aM^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ):=by
  let A:ℝ:=(2*(H:ℝ))*((aM^k:ℕ):ℝ)*Ä (640*Q+100);let c1:ℝ:=(1/16:ℝ)*(1/((aM^k:ℕ):ℝ))*Ä (-(3*Q+47));have me:0<c1:=by positivity
  have Dr:ab (fun X:ℕ=>(Real.log (X:ℝ))^(3/4:ℝ)) ϙ ϙ:=(Fx (by norm_num:(0:ℝ)<3/4)).comp g';filter_upwards[Dr.eventually (ϰ (A/c1)),g'.eventually (mn (0:ℝ))]with X hX tq;have dn:A≤c1*(Real.log (X:ℝ))^(3/4:ℝ):=by have:=(ĩ me).mp hX;linarith
  have wI:(Real.log (X:ℝ))^(3/4:ℝ)*(Real.log (X:ℝ))^(1/4:ℝ)=Real.log (X:ℝ):=by rw[←Ŋ tq];norm_num
  calc A*(Real.log (X:ℝ))^(1/4:ℝ)≤(c1*(Real.log (X:ℝ))^(3/4:ℝ))*(Real.log (X:ℝ))^(1/4:ℝ):=Ë dn (Ó tq.le _)
  _=c1*((Real.log (X:ℝ))^(3/4:ℝ)*(Real.log (X:ℝ))^(1/4:ℝ)):=by ring
  _=c1*Real.log (X:ℝ):=by rw[wI]
 have MF:∀ᶠX:ℕ in ϙ,16*Q*(H:ℝ)^2*(X:ℝ)^(-δ)≤(1/16:ℝ)*Ä (-(3*Q+47)):=by
  let c2:ℝ:=(1/16:ℝ)*Ä (-(3*Q+47));have vp:0<c2:=by positivity
  filter_upwards[(f_ δ kr).eventually (ϰ ((16*Q*(H:ℝ)^2)/c2)),fA.eventually (mn (0:ℝ))]with X hX qW;have h1:16*Q*(H:ℝ)^2≤c2*(X:ℝ)^δ:=by have:=(ĩ vp).mp hX;linarith
  rw[ü qW.le,←ϒ,ĩ (ł qW _)];exact h1
 obtain⟨X,Jc,Q3,O3,Q2,Q1,QZ,QY⟩:=(ML.and (MK.and (MJ.and (MI.and (MH.and (MG.and MF)))))).exists;have b_:100≤X:=by exact_mod_cast Ĉ (ę Q 100) (qX.trans Jc)
 have A3:Q≤(X:ℝ):=Ĉ (Ě Q 100) (qX.trans Jc);obtain⟨cZ,mE,nA,⟨q,χ,t,BV,Dm,Lo,xB⟩,⟨q',jF,t',G',zJ,zn,EB⟩⟩:=gC μ B KP hB Q hQ pb H yd δ kr X b_ A3 Q3;let g:ℕ→*₀ ℂ:=mS cZ;have g9:∀n,1≤n→‖g n‖=1:=fun n hn=>a4 cZ hn;have qj:|t|≤2*Q*(X:ℝ)^δ:=PX X Jc (fun n=>g n) (fun p hp=>g9 p hp.one_le) q χ t BV Dm Lo xB q' jF t' G' zJ zn EB;obtain⟨Ì,DO,Ϣ,â,h,tg,JX,BW,e5,ι,Ϭ,ų,ni,cu,b9⟩:=gD g g9 q BV χ t Q X Dm xB;haveI:=DO;have lY:Ì≤aM:=(aS BW).trans (ę _ _);have tf:Ì∈À 1 aM:=Ã.mpr ⟨tg,lY⟩;have o':((Ì^k:ℕ):ℝ)≤((aM^k:ℕ):ℝ):=by exact_mod_cast c' lY k
 have Ĳ:(0:ℝ)<((Ì^k:ℕ):ℝ):=by exact_mod_cast ű (aV Ì) k
 have Dn:(0:ℝ)<((aM^k:ℕ):ℝ):=by exact_mod_cast ű ur k
 have Ī:0<Real.log (X:ℝ):=by
  have h1:(1:ℝ)<(X:ℝ):=by exact_mod_cast(show 1<X by omega)
  exact fP h1
 have mB:(2*(H:ℝ))*(8*(H:ℝ)+1+2*Real.log ((Ì^k:ℕ):ℝ))≤(1/16:ℝ)*(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ):=by
  have eg:Real.log ((Ì^k:ℕ):ℝ)≤Real.log ((aM^k:ℕ):ℝ):=é Ĳ o';have tx:1/((aM^k:ℕ):ℝ)≤1/((Ì^k:ℕ):ℝ):=ï Ĳ o';calc(2*(H:ℝ))*(8*(H:ℝ)+1+2*Real.log ((Ì^k:ℕ):ℝ))≤(2*(H:ℝ))*(8*(H:ℝ)+1+2*Real.log ((aM^k:ℕ):ℝ)):=by gcongr
  _≤(1/16:ℝ)*(1/((aM^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ):=Q1
  _≤(1/16:ℝ)*(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ):=by gcongr
 have mA:(2*(H:ℝ))*((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)≤(1/16:ℝ)*(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ):=by
  have tx:1/((aM^k:ℕ):ℝ)≤1/((Ì^k:ℕ):ℝ):=ï Ĳ o';calc(2*(H:ℝ))*((Ì^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ)≤(2*(H:ℝ))*((aM^k:ℕ):ℝ)*Ä (640*Q+100)*(Real.log (X:ℝ))^(1/4:ℝ):=by gcongr
  _≤(1/16:ℝ)*(1/((aM^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ):=QZ
  _≤(1/16:ℝ)*(1/((Ì^k:ℕ):ℝ))*Ä (-(3*Q+47))*Real.log (X:ℝ):=by gcongr
 have sr:=fC D7 yd b_ KP hQ BW kr gG qj (bo o' O3) Q2 mB mA QY Ϣ g â h g9 ι Ϭ ų ni cu b9 mE nA;exact An Ì tf k (H1 Ì tf) Ϣ e5 â ι Ϭ sr
end
end
end
lemma sol_L20:type_of%@iM:=@iM
lemma sol_L21:type_of%@iL:=@iL
lemma sol_L25:type_of%@iK:=@iK
lemma sol_LBC:type_of%@lX:=@lX
end
theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R3.H1 := by
  unfold OMA.R_Erdos67_erdos_67_variants_complex_R3.H1
  refine And.intro (main_R13 sol_L20 sol_L21) ?_
  refine And.intro sol_L25 ?_
  refine And.intro sol_L35 ?_
  exact sol_LBC
