import OMAReductions.R_Erdos67_erdos_67_variants_complex_R3_H4_R1
import Mathlib
-- Problem: Erdős Problem 67 (the Erdős discrepancy problem), complex variant
-- Proof of the step Erdos67.erdos_67.variants.complex.R3.H4.R1.H2
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/c105b9ba5ecb2fb4a274f29894cdea056c3da215 (files named below)
/-!
# Proof of the step Erdos67.erdos_67.variants.complex.R3.H4.R1.H2

What is proved, in the order of the statement:
* **First scale `𝒯_1`**: bounded via Ramaré decomposition + Dirichlet polynomial MVT.
* the exponential sum bound behind the Richert type bound.
* **Exceptional set `𝒰`** (for `f = 1` on `[(log X)^(1/15), T]`).

Most of this file is not new. It repeats accepted files of this repository for Erdős Problem 67 (the Erdős discrepancy
problem), because a proof for one problem cannot import the files of another. With `E` for
`Erdos67.erdos_67.R2.H2.R1.H1` the repeated files are the reductions
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1, E.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1
and the proofs E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2,
E.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1, E.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2,
E.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3, E.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4.

Changes: merged into one file, one copy of repeated lemmas, unused lemmas dropped, shorter names and layout, named
hypotheses in slow `nlinarith` calls.
-/
noncomputable section
open ArithmeticFunction renaming isMultiplicative_moebius→wb,moebius_apply_of_squarefree→c7,moebius_apply_prime→wa,moebius_eq_zero_of_not_squarefree→cm,moebius→Ô,vonMangoldt_apply_prime→v',vonMangoldt_nonneg→ő,vonMangoldt_sum→v_
open Chebyshev renaming psi_le_const_mul_self→Pa,psi_sub_theta_eq_sum_not_prime→O',psi_sub_theta_le→O_,psi→lq,theta→O9
open Classical renaming choose_spec→cH
open Complex renaming I_im→fR,I_ne_zero→jm,I_re→fQ,I_sq→jl,I→À,abs_im_le_norm→cE,add_im→vM,add_re→lo,conj_I→ak,conj_ofReal→Θ,conj_re→kh,cpow_add→aM,cpow_def_of_ne_zero→ñ,cpow_neg_one→dj,cpow_zero→jk,exp_add→ę,exp_conj→κ,exp_int_mul_two_pi_mul_I→ϑ,exp_mul_I→eN,exp_nat_mul→ g9,exp_sum→kg,exp_zero→fm,exp→Ë,log→bn,mul_conj'→ rD,mul_conj→aL,mul_cpow_ofReal_nonneg→jN,mul_im→ gP,mul_re→ gO,neg_im→ gN,neg_re→ gM,normSq_eq_norm_sq→ũ,norm_I→cD,norm_conj→cC,norm_cpow_eq_rpow_re_of_pos→ē,norm_exp_ofReal_mul_I→ý,norm_natCast→ģ,norm_ofNat→aj,norm_real→Ġ,ofReal_add→d',ofReal_cos→iI,ofReal_div→d_,ofReal_exp→iH,ofReal_im→cB,ofReal_inv→qo,ofReal_log→Ĺ,ofReal_mul→Ϟ,ofReal_natCast→Β,ofReal_neg→b_,ofReal_one→iG,ofReal_pow→Ś,ofReal_re→ŵ,ofReal_sin→b9,ofReal_sub→iF,ofReal_sum→ai,ofReal_zero→ o0,ofReal→ gL,one_re→vL,re_le_norm→qn,re_sum→ gK,real_smul→ rC,re→cZ,sin→y',sub_im→ gJ,sub_re→ln
open Continuous renaming fourierInv_fourier_eq→Mp,inv₀→ oE,mul→dL,pow→ rB,smul→Mo
open ContinuousOn renaming div→ib,mul→nw
open Fact renaming out→Mn
open Filter.Eventually renaming of_forall→ú
open Fin renaming sum_univ_eq_sum_range→bX
open Finset renaming Icc_eq_empty→qm,Icc→Â,Ico→ó,Ioc→Î,abs_sum_le_sum_abs→eM,card_biUnion_le→Ů,card_biUnion→ϔ,card_empty→jp,card_eq_sum_card_fiberwise→jj,card_eq_zero→qk,card_filter_le→Ō,card_image_le→Ũ,card_image_of_injOn→Ľ,card_insert_of_notMem→ϰ,card_le_card_of_injOn→dK,card_le_card→ą,card_le_one→iL,card_pos→dJ,card_powersetCard→aF,card_product→Ő,card_range→e4,card_sdiff_of_subset→lm,card_union_le→dq,card_univ→Γ,cons_induction→ oD,disjoint_filter→ŗ,disjoint_left→į,disjoint_sdiff_inter→ll,dvd_prod_of_mem→aW,dvd_sum→ g1,erase_insert→qj,filter_eq_empty_iff→lu,filter_insert→Mk,filter_subset→ϫ,induction_on→ϓ,insert_erase→O8,inter_comm→sH,inter_subset_left→mx,inter_subset_right→lX,le_max'→ei,le_sup→iE,max'_mem→a5,measurableSet_biInter→dI,mem_Icc→Ä,mem_Ico→ô,mem_Ioc→ğ,mem_biUnion→ð,mem_coe→Ϫ,mem_cons_of_mem→cG,mem_cons_self→ oZ,mem_erase→fs,mem_filter→Á,mem_image→Ö,mem_insert_of_mem→bW,mem_insert_self→fW,mem_insert→ċ,mem_inter→sR,mem_powersetCard→Ø,mem_powerset→qi,mem_product→Õ,mem_range→á,mem_sdiff→Ϣ,mem_sigma→bA,mem_singleton→bq,mem_union_left→ oC,mem_union_right→nv,mem_union→ĺ,mem_univ→Ļ,min'_le→ g0,min'_mem→vK,mul_prod_erase→cY,mul_sum→Ï,notMem_empty→vJ,not_nonempty_iff_eq_empty→Ĳ,prod_add→vI,prod_coe_sort→aw,prod_congr→Ŷ,prod_const_one→ oB,prod_const→Ι,prod_cons→sQ,prod_insert→ś,prod_inv_distrib→cj,prod_le_prod→ŏ,prod_mul_distrib→ci,prod_ne_zero_iff→fr,prod_nonneg→Ψ,prod_pos→ŕ,prod_primes_dvd→nu,prod_sdiff→sG,prod_subset→iK,prod_univ_sum→bp,range→Æ,sdiff_union_inter→mw,subset_union_left→bV,subset_union_right→eL,subset_univ→ϡ,sum_Ico_succ_top→fq,sum_add_distrib→ü,sum_apply'→jo,sum_biUnion→ao,sum_bij→aN,sum_boole→j0,sum_coe_sort→dT,sum_comm→ÿ,sum_congr→Å,sum_const_zero→ oA,sum_const→ù,sum_div→Ξ,sum_empty→ĳ,sum_eq_single→av,sum_eq_zero→Ϡ,sum_fiberwise_of_maps_to→ŝ,sum_filter→Ŀ,sum_fin_eq_sum_range→lk,sum_image→Ĩ,sum_insert→Ċ,sum_ite→v9,sum_le_sum_of_subset_of_nonneg→à,sum_le_sum→È,sum_le_univ_sum_of_nonneg→jn,sum_mul_sq_le_sq_mul_sq→c6,sum_mul_sum→eh,sum_mul→ĸ,sum_neg_distrib→nt,sum_nonneg→ā,sum_product'→ϴ,sum_range_succ'→ns,sum_range_succ→Ā,sum_sdiff→sP,sum_sigma→jZ,sum_singleton→ gZ,sum_sub_distrib→Ę,sum_subset→ϒ,sum_union→υ,univ→ì
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ_mk→Mm,sum_antidiagonal_swap→Ml
open Finset.Nonempty renaming image→Cs
open Finsupp renaming add_apply→cA,single_apply→Ż
open Fintype renaming card_coe→fl,card_fin→Š,card_fun→sF,card_piFinset→an,equivFinOfCardEq→aB,mem_piFinset→Ģ,piFinset→õ,prod_sum→fk,sum_equiv→ rA
open Function renaming Injective→bU,comp_def→P6,onFun→sO
open HasDerivAt renaming fun_sum→Mj
open Int renaming card_Icc→ gI,cast_natCast→ gc,cast_pow→qh,cast_sub→Gz,cast_sum→Gy,floor_le→qg,floor_mono→bK,lt_floor_add_one→iD,natAbs→a_,natCast_ediv→lj,one_le_abs→Cr,toNat_of_nonneg→sN
open MeasureTheory renaming IntegrableOn→Ĥ,Integrable→fP,integrableOn_const→lh,integrable_finsetSum→Gx,integrable_finset_sum→v8,integral_Icc_eq_integral_Ioc→Ť,integral_add→aZ,integral_biUnion_finset→Gw,integral_const_mul→Ē,integral_finsetSum→Gv,integral_finset_sum→bJ,measure_mono→O7,setIntegral_congr_fun→v7,setIntegral_const→b8,setIntegral_mono_on→ĭ,setIntegral_mono_set→ŉ,setIntegral_union→ gY
open MeasureTheory.Integrable renaming const_mul→Mi
open MeasureTheory.Measure renaming integral_comp_mul_left→jM
open MeasureTheory.MeasureSpace renaming volume→Û
open MulZeroClass renaming mul_zero→bu,zero_mul→lW
open Multiset renaming card_map→P5,map_map→P3,map→P4,mem_map→ rz,toFinset_card_of_nodup→P2
open Nat renaming Coprime→sE,Prime→ŋ,add_le_add_right→sD,add_sub_cancel'→sM,add_sub_cancel_left→ oY,add_sub_cancel→ş,card_Icc→Ŏ,card_Ioc→bT,cast_add→ţ,cast_id→HC,cast_mul→Ğ,cast_nonneg→ħ,cast_ofNat→Α,cast_one→Ţ,cast_pow→a9,cast_prod→ oz,cast_sub→η,cast_sum→qf,cast_zero→ oy,ceil_le→č,ceil_lt_add_one→aQ,ceil_pos→Ī,choose_le_pow→kf,coprime_primes→e3,div_add_mod→ζ,div_le_div_right→dS,div_mul_cancel→a8,div_mul_le_self→eg,div_pos→sC,dvd_of_mem_primeFactors→ev,even_or_odd→y_,factorial_succ→vH,factorial→Ó,factorization_eq_zero_of_not_dvd→b6,factorization_mul→bm,factorization_prod→cX,floor_le→þ,floor_mono→e0,floor_natCast→v6,lcm→bo,le_add_right→yd,le_ceil→am,le_div_iff_mul_le→dp,le_floor_iff→ã,le_floor→cW,le_induction→ϧ,le_of_dvd→bd,le_succ→sB,log→P1,lt_floor_add_one→ö,lt_pow_self→y9,lt_succ_iff→y8,lt_succ_of_le→ke,lt_succ_self→yc,mem_primeFactors→sA,mod_add_div→lV,mod_eq_of_lt→aq,mod_lt→cz,mod_mod_of_dvd→vG,mod_self→Gu,mul_div_cancel'→đ,mul_div_cancel_left→cF,mul_le_mul_right→aH,mul_pos→a4,ordProj_dvd→ gX,pos_of_mul_pos_left→ oX,pos_of_ne_zero→cy,pow_le_pow_left→Ϛ,pow_le_pow_right→aG,prime_dvd_prime_iff_eq→ľ,prime_of_mem_primeFactors→dR,strong_induction_on→ oW,sub_add_cancel→Į,sub_eq_zero_of_le→ ry,sub_le→dD,sub_zero→Gt,succ_pos→kd,zero_le→ů,zero_lt_one→lU
open Nat.Coprime renaming prod_right→b7
open NormOneClass renaming norm_one→jL
open Pi renaming sub_apply→ gW
open Polynomial renaming C_mul→ oV,C_pow→ oU,C→í,X_sub_C_ne_zero→Mh,X→ò,coeff_C_mul→ce,coeff_X_pow_mul'→dn,coeff_X_pow→lt,coeff_add→Mg,coeff_derivative→Mf,coeff_eq_zero_of_natDegree_lt→ϕ,coeff_mul→Me,coeff_neg→Md,coeff_sub→mv,coeff_zero_eq_eval_zero→Mc,derivative_mul→kc,derivative_sub→Mb,eval_C→Ma,eval_X→L',eval_mul→L_,eval_one→L9,eval_prod→L8,eval_sub→L7,finset_sum_coeff→L6,natDegree_C→e5,natDegree_X_le→dW,natDegree_mul_le→L5,natDegree_one→L4,natDegree_prod_le→c5,natDegree_sub_le→dm,roots_X_sub_C→L2,roots_prod→L1,roots→L3
open Prod.mk renaming injEq→lT
open Real renaming add_one_le_exp→å,cos_nonneg_of_mem_Icc→mu,cos_two_mul'→vF,exp_add→ī,exp_bound→y7,exp_le_exp→ï,exp_log→ō,exp_lt_exp→ls,exp_mul→CV,exp_nat_mul→ĕ,exp_neg→aE,exp_one_lt_d9→cl,exp_pos→ß,exp_sum→ oT,exp_zero→Cp,exp→Ã,fourier_real_eq_integral_exp_smul→ia,hasDerivAt_log→sz,le_sqrt→ gg,log_div→Ě,log_exp→ķ,log_le_iff_le_exp→cR,log_le_log→ç,log_le_self→fV,log_le_sub_one_of_pos→Ú,log_lt_log→yb,log_mul→ϩ,log_nonneg→ϳ,log_one→ef,log_pos→Ź,log_pow→ϸ,log_rpow→bb,mul_le_sin→lr,mul_rpow→ Co,mul_self_sqrt→ϣ,norm_eq_abs→ť,norm_of_nonneg→ļ,one_le_exp→ſ,one_le_rpow→aP,pi_gt_three→dl,pi_lt_four→ gH,pi_pos→Ņ,pi→Ê,pow_div_factorial_le_exp→Μ,rpow_add→æ,rpow_def_of_pos→ê,rpow_le_rpow_of_exponent_le→Ì,rpow_le_rpow→Ă,rpow_le_self_of_one_le→ό,rpow_mul→û,rpow_natCast→Ñ,rpow_neg_one→Ÿ,rpow_neg→Ŝ,rpow_nonneg→ϋ,rpow_one→İ,rpow_pos_of_pos→bz,rpow_sub→ba,rpow_zero→y6,sin_le_sin_of_le_of_le_pi_div_two→bx,sin_neg→ oS,sin_nonneg_of_nonneg_of_le_pi→ck,sin_pos_of_pos_of_lt_pi→Ł,sin_sq_add_cos_sq→a3,sin_two_mul→v5,sin→ć,sq_sqrt→ oR,sqrt_div→Cn,sqrt_eq_rpow→ϲ,sqrt_le_iff→v4,sqrt_le_left→cQ,sqrt_le_sqrt→vE,sqrt_nonneg→Ε,sqrt_pos→dC,sqrt_sq→CU,sqrt→É,sum_le_exp_of_nonneg→ń,two_le_pi→y5,volume_real_Icc_of_le→ms
open Set renaming Icc→ĝ,Iic→v3,InjOn→ap,Ioc→v2,Ioi→v1,PairwiseDisjoint→bI,disjoint_left→vZ,indicator_of_mem→sy,indicator_of_notMem→ gb,indicator→fO,inter_subset_left→bl,mem_Icc→HB,mem_Iic→HA,mem_Ioi→Hz,mem_biUnion→ gV,mem_iUnion→iC,mem_setOf_eq→ya,mem_union→CT,sdiff_subset→x',uIcc_of_le→aV,uIcc→bH,uIoc_of_le→iB
open Sigma.mk renaming inj_iff→P0
open Star renaming star→jK
open Subtype renaming coe_eta→kb
open ZMod renaming intCast_zmod_eq_zero_iff_dvd→jJ,natCast_eq_zero_iff→nr,natCast_mod→vY,val_natCast→dk,val→ rx
open _root_ renaming ContinuousOn→Ν,Continuous→ŭ,DecidableEq→P7,Disjoint→Ϯ,False→KN,Finset→Ĉ,Fin→ä,HasDerivAt→Œ,IntervalIntegrable→li,MeasurableSet→cO,Polynomial→Cq,Set→ oQ,ZMod→ϗ,abs_add_le→lg,abs_div→jY,abs_eq_zero→x_,abs_le→bG,abs_lt→vD,abs_mul→ gf,abs_neg→dB,abs_nonneg→ah,abs_of_neg→fN,abs_of_nonneg→ĩ,abs_of_nonpos→sx,abs_of_pos→Ŭ,abs_one→O6,abs_pow→CS,abs_sub_abs_le_abs_sub→iA,abs_sub_comm→dA,abs_sub_round→cN,abs_zero→x9,add_comm→qe,add_div→O5,add_le_add→b5,add_mul→O4,add_neg_cancel→qd,add_pow→CR,add_zero→eu,congrArg→Τ,congrFun→ϊ,continuousOn_const→aA,continuousOn_id→Hy,continuousOn_pow→Gs,continuous_const→ch,continuous_finsetSum→jI,continuous_finset_sum→ς,continuous_id→L0,convexOn_pow→O3,dif_pos→aD,div_div_eq_mul_div→Cm,div_eq_iff→lf,div_eq_inv_mul→KM,div_eq_mul_inv→ϝ,div_le_div_iff₀→ĵ,div_le_div_of_nonneg_left→ë,div_le_div_of_nonneg_right→Ò,div_le_div₀→aU,div_le_iff₀→Č,div_le_one_of_le₀→ϟ,div_le_one→d9,div_le_self→bc,div_lt_iff₀→LZ,div_lt_one→Cl,div_mul_cancel₀→CQ,div_mul_eq_div_div→fM,div_nonneg→d8,div_one→CP,div_pos→ϱ,div_pow→ee,dvd_mul_of_dvd_left→ka,dvd_mul_of_dvd_right→x8,dvd_mul_right→ks,dvd_pow_self→iz,dvd_trans→c4,eq_or_lt_of_le→qc,geom_sum_eq→jH,hasDerivAt_id→sw,if_neg→Ŧ,if_pos→Η,iff_false→Gr,integrable_inv_one_add_sq→ rv,intervalIntegrable_const→sv,inv_anti₀→et,inv_eq_one_div→KL,inv_pow→O2,ite_true→x7,le_antisymm→x6,le_div_iff₀→ě,le_max_left→Ζ,le_max_right→Ž,le_min→ld,le_of_eq→ g8,le_of_mul_le_mul_left→vX,le_or_gt→dz,le_rfl→b4,le_trans→Þ,lt_div_iff₀→su,lt_of_le_of_lt→jG,lt_of_le_of_ne→KK,lt_of_lt_of_le→î,lt_or_gt_of_ne→jF,map_div₀→Ck,map_mul→bO,map_natCast→x5,map_neg→O1,map_ofNat→Gq,map_pow→O0,map_sum→bN,max_le→ni,measurableSet_Icc→bM,measurableSet_Iic→lS,measurableSet_Ioi→dy,measurableSet_le→Go,measurable_const→Gn,measure_Icc_lt_top→lc,min_eq_left→jE,min_eq_right→lR,min_le_left→b3,min_le_right→bk,mul_add→dx,mul_assoc→ρ,mul_comm→ġ,mul_div_assoc→ed,mul_div_cancel_left₀→iy,mul_eq_zero→nq,mul_geom_sum→OZ,mul_le_mul_of_nonneg_left→Ç,mul_le_mul_of_nonneg_right→Ð,mul_le_mul→Ė,mul_le_of_le_one_left→vW,mul_left_cancel₀→cV,mul_ne_zero→x4,mul_neg→ CO,mul_nonneg→ag,mul_one_div_cancel→lb,mul_one_div→b2,mul_one→œ,mul_pow→š,mul_sub→bj,neg_add_cancel→qb,neg_div→CN,neg_mul→CM,norm_add_le→Ų,norm_div→ϭ,norm_inv→lQ,norm_mul→Đ,norm_neg→x3,norm_nonneg→Ć,norm_pow→x2,norm_sub_le→ŧ,norm_sub_rev→OY,norm_sum_le→ď,norm_zero→fp,nsmul_eq_mul→Ħ,one_div_le_one_div_of_le→Ý,one_div_mul_cancel→Cj,one_div→ř,one_le_div→fL,one_le_pow₀→ec,one_mul→ŀ,one_ne_zero→PZ,one_pow→ oP,pow_add→eb,pow_dvd_pow_of_dvd→Ci,pow_dvd_pow→x1,pow_le_pow_left₀→Í,pow_le_pow_right₀→Ķ,pow_mul→aC,pow_ne_zero→np,pow_nonneg→af,pow_one→lP,pow_pos→Ş,pow_succ'→jX,pow_succ→b1,pow_zero→fK,round→Χ,smul_eq_mul→Υ,sq_abs→jD,sq_nonneg→ĥ,sq_sum_le_card_mul_sum_sq→ ru,starRingEnd_self_apply→vC,starRingEnd→Ŕ,sub_add_cancel→qa,sub_div→jW,sub_eq_add_neg→fJ,sub_eq_zero→ ge,sub_le_iff_le_add→CL,sub_left_injective→Ch,sub_mul→OX,sub_ne_zero→PY,sub_nonneg→cU,sub_self→lO,sub_zero→es,two_mul→vB,zero_add→lN,zero_le_one→PX,zero_pow→fI,zero_sub→er
open intervalIntegral renaming integral_add_adjacent_intervals→ŷ,integral_add→y4,integral_congr→y3,integral_const_mul→y2,integral_const→ ga,integral_eq_sub_of_hasDerivAt→ž,integral_mono_on→y1,integral_mul_deriv_eq_deriv_mul→c0,integral_of_le→ų,integral_sub→y0,integral_zero→yZ,norm_integral_le_integral_norm→yY,norm_integral_le_of_norm_le_const→Ŵ
section
open Finset
lemma jz(I:Ĉ ℕ)(c:ℕ→ℂ)(hI:∀m∈I,0< m):ŭ (fun t:ℝ=>‖∑m∈I,c m*(m:ℂ)^(-(1+À*t))‖^2):=by
 apply rB;apply Continuous.norm;apply ς;intro m hm;apply dL ch;have f4:(m:ℂ)≠0:=by exact_mod_cast(hI m hm).ne'
 have:(fun t:ℝ=>(m:ℂ)^(-(1+À*t)))=fun t:ℝ=>Ë (bn m*(-(1+À*t))):=by funext t;rw[ñ f4]
 rw[this];fun_prop
end
section
open Finset MeasureTheory Set
def Cg:Prop:=∃C p7 k_:ℝ,0<C∧∀X Ü Ù T:ℝ,k_≤X→p7≤Ü→Real.log Ù^(480:ℕ)≤Ü→Ü≤Ù→Ù≤Ã (É (Real.log X))→1≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then Ü else Ã ((j:ℝ)^(4*j)*Real.log Ù^(j-1)*Real.log Ü);let Qj:ℕ→ℝ:=fun j=>if j=1 then Ù else Ã ((j:ℝ)^(4*j+2)*Real.log Ù^j);let S:oQ ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→Qj j≤Ã (É (Real.log X))→∃p:ℕ,p.Prime∧p∣n∧Pj j≤p∧(p:ℝ)≤Qj j};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀jh:oQ ℝ,cO jh→jh⊆ĝ (-T) T→let vx:ℝ:=Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ);let I1:Ĉ ℕ:=Â ⌊vx*Real.log Ü⌋₊ ⌊vx*Real.log Ù⌋₊;let Gk:oQ ℝ:={t∈jh|∀v∈I1,‖∑p∈((Â ⌈max Ü (Ã ((v:ℝ)/vx))⌉₊ ⌊min Ù (Ã (((v+1:ℕ):ℝ)/vx))⌋₊).filter ŋ),f p*(p:ℂ)^(-(1+À*t))‖≤Ã (-(1/8:ℝ)*(v:ℝ)/vx)};∫t in Gk,‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+À*t))‖^2≤C*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ))
def KJ:Prop:=∃C p7 k_:ℝ,0<C∧∀X Ü Ù T:ℝ,k_≤X→p7≤Ü→Real.log Ù^(480:ℕ)≤Ü→Ü≤Ù→Ù≤Ã (É (Real.log X))→1≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then Ü else Ã ((j:ℝ)^(4*j)*Real.log Ù^(j-1)*Real.log Ü);let Qj:ℕ→ℝ:=fun j=>if j=1 then Ù else Ã ((j:ℝ)^(4*j+2)*Real.log Ù^j);let p8:Ĉ ℕ:=(Â 1 ⌊É (Real.log X)⌋₊).filter (fun j=>Qj j≤Ã (É (Real.log X)));let S:oQ ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→Qj j≤Ã (É (Real.log X))→∃p:ℕ,p.Prime∧p∣n∧Pj j≤p∧(p:ℝ)≤Qj j};∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀jh:oQ ℝ,cO jh→jh⊆ĝ (-T) T→let cp:ℕ→ℝ→Prop:=fun j t=>let Hj:ℝ:=(j:ℝ)^2*Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ);let jO:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Â ⌊Hj*Real.log (Pj j)⌋₊ ⌊Hj*Real.log (Qj j)⌋₊,‖∑p∈((Â ⌈max (Pj j) (Ã ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ã (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ŋ),f p*(p:ℂ)^(-(1+À*t))‖≤Ã (-jO*(v:ℝ)/Hj);∀j∈p8,2≤j→∫t in{t∈jh|cp j t∧∀i∈p8,i<j→¬cp i t},‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+À*t))‖^2≤C*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ))*(1/(j:ℝ)^2)
lemma fv(f:ℕ→ℂ)(a b:ℕ):ŭ (fun t:ℝ=>‖∑p∈(Â a b).filter ŋ,f p*(p:ℂ)^(-(1+À*t))‖):=by
 apply Continuous.norm;apply ς;intro p hp;apply dL ch;have M6:(p:ℂ)≠0:=by exact_mod_cast(Á.1 hp).2.pos.ne'
 have:(fun t:ℝ=>(p:ℂ)^(-(1+À*t)))=fun t:ℝ=>Ë (bn p*(-(1+À*t))):=by funext t;rw[ñ M6]
 rw[this];fun_prop
lemma fZ(s:Ĉ ℕ)(hs:∀j∈s,2≤j):∑j∈s,(1:ℝ)/(j:ℝ)^2≤1:=by
 by_cases ϯ:s.Nonempty
 ·set M:=s.max' ϯ;have χ:s⊆Â 2 M:=fun j hj=>Ä.2 ⟨hs j hj,ei s j hj⟩;calc∑j∈s,(1:ℝ)/(j:ℝ)^2≤∑j∈Â 2 M,(1:ℝ)/(j:ℝ)^2:=à χ fun _ _ _=>by positivity
  _≤∑j∈Â 2 M,(1/((j-1:ℕ):ℝ)-1/(j:ℝ)):=by
   refine È fun j hj=>?_;rw[Ä]at hj;have kl:(0:ℝ)<(j-1:ℕ):=by exact_mod_cast(by omega:0<j-1)
   have wU:(0:ℝ)<j:=by exact_mod_cast(by omega:0<j)
   have cr:(1:ℝ)/((j-1:ℕ):ℝ)-1/(j:ℝ)=1/(((j-1:ℕ):ℝ)*(j:ℝ)):=by
    have h1:((j-1:ℕ):ℝ)+1=(j:ℝ):=by exact_mod_cast Į (by omega:1≤j)
    field_simp;linarith
   rw[cr];refine Ý (by positivity) ?_;have bL:((j-1:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast dD j 1
   nlinarith
  _≤1:=by
   have Oa:2≤M:=hs M (a5 s ϯ);have ii:∀M':ℕ,2≤M'→∑j∈Â 2 M',(1/((j-1:ℕ):ℝ)-1/(j:ℝ))=1-1/(M':ℝ):=by
    intro M' Ob;induction M',Ob using ϧ with
    |base=>norm_num
    |succ k hk ih=>
     have gA:Â 2 (k+1)=insert (k+1) (Â 2 k):=by ext x;simp only[Ä,ċ];omega
     rw[gA,Ċ (by simp),ih,ş];ring
   rw[ii M Oa];have:(0:ℝ)≤1/(M:ℝ):=by positivity
   linarith
 ·rw[Ĳ.1 ϯ];norm_num
def Ce:Prop:=∃C p7 k_:ℝ,0<C∧∀X Ü Ù T:ℝ,k_≤X→p7≤Ü→Real.log Ù^(480:ℕ)≤Ü→Ü≤Ù→Ù≤Ã (É (Real.log X))→Real.log X^(1/15:ℝ)≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then Ü else Ã ((j:ℝ)^(4*j)*Real.log Ù^(j-1)*Real.log Ü);let Qj:ℕ→ℝ:=fun j=>if j=1 then Ù else Ã ((j:ℝ)^(4*j+2)*Real.log Ù^j);let p8:Ĉ ℕ:=(Â 1 ⌊É (Real.log X)⌋₊).filter (fun j=>Qj j≤Ã (É (Real.log X)));let S:oQ ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j:ℕ,1≤j→Qj j≤Ã (É (Real.log X))→∃p:ℕ,p.Prime∧p∣n∧Pj j≤p∧(p:ℝ)≤Qj j};let jh:oQ ℝ:=ĝ (Real.log X^(1/15:ℝ)) T;let cp:ℕ→ℝ→Prop:=fun j t=>let Hj:ℝ:=(j:ℝ)^2*Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ);let jO:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Â ⌊Hj*Real.log (Pj j)⌋₊ ⌊Hj*Real.log (Qj j)⌋₊,‖∑p∈((Â ⌈max (Pj j) (Ã ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ã (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ŋ),(1:ℂ)*(p:ℂ)^(-(1+À*t))‖≤Ã (-jO*(v:ℝ)/Hj);∫t in{t∈jh|∀j∈p8,¬cp j t},‖∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+À*t))‖^2≤C*(T/(X/Ù)+1)*(1/Real.log X^(1/50:ℝ))
end
section
open Finset MeasureTheory Set
open scoped Classical
lemma ň(I:Ĉ ℕ)(c:ℕ→ℂ)(hI:∀m∈I,0< m):ŭ (fun t:ℝ=>∑m∈I,c m*(m:ℂ)^(-(1+À*t))):=by
 apply ς;intro m hm;apply dL ch;have f4:(m:ℂ)≠0:=by exact_mod_cast(hI m hm).ne'
 have:(fun t:ℝ=>(m:ℂ)^(-(1+À*t)))=fun t:ℝ=>Ë (bn m*(-(1+À*t))):=by funext t;rw[ñ f4]
 rw[this];fun_prop
def vz:Prop:=∃p7 k_:ℝ,∀X Ü Ù T:ℝ,k_≤X→p7≤Ü→Real.log Ù^(480:ℕ)≤Ü→Ü≤Ù→Ù≤Ã (É (Real.log X))→1≤T→T≤X/2→let Pj:=fun j:ℕ=>if j=1 then Ü else Ã ((j:ℝ)^(4*j)*Real.log Ù^(j-1)*Real.log Ü);let Qj:=fun j:ℕ=>if j=1 then Ù else Ã ((j:ℝ)^(4*j+2)*Real.log Ù^j);let Js:=(Â 1 ⌊É (Real.log X)⌋₊).filter (fun j=>Qj j≤Ã (É (Real.log X)));∀f:ℕ→ℂ,(∀n,‖f n‖≤1)→let sm:=fun(j:ℕ)(t:ℝ)=>let Hj:=(j:ℝ)^2*Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ);let jO:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Â ⌊Hj*Real.log (Pj j)⌋₊ ⌊Hj*Real.log (Qj j)⌋₊,‖∑p∈(Â ⌈max (Pj j) (Ã ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ã (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ŋ,f p*(p:ℂ)^(-(1+À*t))‖≤Ã (-jO*(v:ℝ)/Hj);∀S:Ĉ ℤ,(∀k∈S,-(⌈T⌉₊:ℤ)-1≤k∧k≤(⌈T⌉₊:ℤ)+1∧∃t:ℝ,(k:ℝ)≤t∧t≤(k:ℝ)+1∧|t|≤T∧∀j∈Js,¬sm j t)→(S.card:ℝ)≤X^(9/25:ℝ)
def vw:Prop:=∃C k_:ℝ,0<C∧∀X T M:ℝ,k_≤X→1≤T→T≤X/2→X/Ã (Real.log X/Real.log (Real.log X))≤M→M≤X→∀b:ℕ→ℂ,∀(τ:Ĉ ℝ),(∀t∈τ,|t|≤T)→(∀ă∈τ,∀ė∈τ,ă≠ė→1≤|ă-ė|)→(τ.card:ℝ)≤X^(9/25:ℝ)→∑t∈τ,‖∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,b m*(m:ℂ)^(-(1+À*t))‖^2≤C*((1/M)*∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖b m‖^2)
def vu:Prop:=∃C:ℝ,0<C∧(∀M t:ℝ,2≤M→1≤t→‖(∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,(m:ℂ)^(-(1+À*t)))-(((2*M:ℂ)^(-(À*t))-(M:ℂ)^(-(À*t)))/(-(À*t)))‖≤C*(1+t)/M)∧(∀M t:ℝ,2≤M→1≤t→t≤M^2→‖∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,(m:ℂ)^(-(1+À*t))‖≤C*(É t/M+1/É t))
def vt:Prop:=∃C k_:ℝ,0<C∧∀X:ℝ,k_≤X→let z:ℝ:=Ã (É (Real.log X));let A:ℝ:=Ã (Real.log X^(3/4:ℝ));let L:ℕ:=60*⌊Real.log (Real.log X)⌋₊;let è:Ĉ ℕ:=(Â 1 ⌊z⌋₊).filter ŋ;let ĉ:ℕ→ℕ:=fun n=>∏p∈è,p^(n.factorization p);let ϐ:Ĉ ℕ:=(Â 1 ⌊A⌋₊).filter (fun a=>∀p:ℕ,p.Prime→p∣a→p∈è);let Ϭ:Ĉ ℕ:=(Â 0 L).biUnion (fun k=>(è.powersetCard k).image (fun s=>∏p∈s,p));let EL:ℕ→ℂ:=fun b=>(∑d∈Ϭ.filter (fun d=>d∣b),(Ô d:ℂ))-(if∀p∈è,¬p∣b then(1:ℂ)else 0);(((Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>A<(ĉ n:ℝ))).card:ℝ)/X≤C/Real.log X^(1/50:ℝ)∧(∀M:ℝ,X/A≤M→M≤X→(1/M)*∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖EL b‖^2≤C/Real.log X^(10:ℕ))∧(∑a∈ϐ,(1:ℝ)/(a:ℝ))*|∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)|≤C∧(∑a∈ϐ,(1:ℝ)/(a:ℝ))≤C*Real.log X∧(∑d∈Ϭ,(1:ℝ)/(d:ℝ))≤C*Real.log X∧(ϐ.card:ℝ)*(Ϭ.card:ℝ)≤X^(1/100:ℝ)∧(∀a∈ϐ,∀d∈Ϭ,(a:ℝ)*(d:ℝ)≤X^(1/100:ℝ))
lemma aI{T X M C₂:ℝ}(fE:0<M){U:oQ ℝ}(aR:U⊆ĝ (-T) T){eH:Ĉ ℤ}(gz:(eH.card:ℝ)≤X^(9/25:ℝ))(m6:∀k∈eH,∃t∈U,(k:ℝ)≤t∧t≤(k:ℝ)+1)(kV:∀t∈U,∃k∈eH,(k:ℝ)≤t∧t≤(k:ℝ)+1)(b:ℕ→ℂ)(Hq:∀(τ:Ĉ ℝ),(∀t∈τ,|t|≤T)→(∀ă∈τ,∀ė∈τ,ă≠ė→1≤|ă-ė|)→(τ.card:ℝ)≤X^(9/25:ℝ)→∑t∈τ,‖∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,b m*(m:ℂ)^(-(1+À*t))‖^2≤C₂*((1/M)*∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖b m‖^2)):∫t in U,‖∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,b m*(m:ℂ)^(-(1+À*t))‖^2≤2*C₂*((1/M)*∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖b m‖^2):=by
 set D:ℝ→ℂ:=fun t=>∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,b m*(m:ℂ)^(-(1+À*t));set B:ℝ:=C₂*((1/M)*∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖b m‖^2);have na:ŭ D:=ň _ _ fun m hm=>î (Ī.2 fE) (Ä.1 hm).1;have wJ:∀k∈eH,∃HD∈ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1)),∀t∈ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1)),‖D t‖^2≤‖D HD‖^2:=by intro k hk;obtain⟨t,GN,nl,oM⟩:=m6 k hk;have vN:=aR GN;have ϯ:(ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1))).Nonempty:=⟨t,ni vN.1 nl,ld vN.2 oM⟩;exact isCompact_Icc.exists_isMaxOn ϯ (na.norm.pow 2).continuousOn
 choose tk ex wg using wJ;have m1:U⊆⋃k∈eH,ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1)):=by intro t ht;obtain⟨k,hk,nl,oM⟩:=kV t ht;have vN:=aR ht;exact gV hk ⟨ni vN.1 nl,ld vN.2 oM⟩
 have os:Ĥ (fun t=>‖D t‖^2) (ĝ (-T) T) Û:=(na.norm.pow 2).continuousOn.integrableOn_Icc;have BV:Ĥ (fun t=>‖D t‖^2) (⋃k∈eH,ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1))) Û:=os.mono_set (fun t ht=>by simp only[iC]at ht;obtain⟨k,_,h1,h2⟩:=ht;exact⟨Þ (Ζ _ _) h1,Þ h2 (b3 _ _)⟩);have h1:∫t in U,‖D t‖^2≤∫t in⋃k∈eH,ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1)),‖D t‖^2:=ŉ BV (ú fun _=>ĥ _) (ú m1);have h2:∀(S:Ĉ ℤ),∫t in⋃k∈S,ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1)),‖D t‖^2≤∑k∈S,∫t in ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1)),‖D t‖^2:=by
  intro S;induction S using ϓ with
  |empty=>simp
  |@insert a s ha ih=>
   rw[Ċ ha];set A:=ĝ (max (-T) (a:ℝ)) (min T ((a:ℝ)+1));set Bs:=⋃k∈s,ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1));have zv:(⋃k∈insert a s,ĝ (max (-T) (k:ℝ)) (min T ((k:ℝ)+1)))=A∪(Bs\A):=by
    ext x;simp only[iC,ċ,CT,Set.mem_diff,A,Bs];constructor
    ·rintro⟨i,rfl|hi,Ct⟩;·exact Or.inl Ct
     ·by_cases GF:x∈ĝ (max (-T) (a:ℝ)) (min T ((a:ℝ)+1));·exact Or.inl GF
      ·exact Or.inr ⟨⟨i,hi,Ct⟩,GF⟩
    ·rintro(GF|⟨⟨i,hi,Ct⟩,_⟩);·exact⟨a,Or.inl rfl,GF⟩
     ·exact⟨i,Or.inr hi,Ct⟩
   have B1:Ĥ (fun t=>‖D t‖^2) A Û:=(na.norm.pow 2).continuousOn.integrableOn_Icc;have u':Ĥ (fun t=>‖D t‖^2) Bs Û:=os.mono_set (fun t ht=>by simp only[Bs,iC]at ht;obtain⟨k,_,kr,vV⟩:=ht;exact⟨Þ (Ζ _ _) kr,Þ vV (b3 _ _)⟩);have xV:cO Bs:=Finset.measurableSet_biUnion s fun _ _=>bM;rw[zv,gY disjoint_sdiff_self_right (xV.diff bM) B1 (u'.mono_set x')];have aO:∫t in Bs\A,‖D t‖^2≤∫t in Bs,‖D t‖^2:=ŉ u' (ú fun _=>ĥ _) (ú x');linarith
 have yI:∫t in U,‖D t‖^2≤∑k∈eH,if hk:k∈eH then‖D (tk k hk)‖^2 else 0:=by
  refine(h1.trans (h2 eH)).trans (È fun k hk=>?_);rw[aD hk];set a:=max (-T) (k:ℝ);set b':=min T ((k:ℝ)+1);have gd:a≤b':=Þ (ex k hk).1 (ex k hk).2;have JC:b'-a≤1:=by have ha:(k:ℝ)≤a:=Ž _ _;have hb:b'≤(k:ℝ)+1:=bk _ _;linarith
  calc∫t in ĝ a b',‖D t‖^2≤∫_t in ĝ a b',‖D (tk k hk)‖^2:=ĭ (na.norm.pow 2).continuousOn.integrableOn_Icc (lh (hs:=lc.ne)) bM (wg k hk)
  _=(b'-a)*‖D (tk k hk)‖^2:=by rw[b8,Υ,ms gd]
  _≤1*‖D (tk k hk)‖^2:=Ð JC (ĥ _)
  _=‖D (tk k hk)‖^2:=ŀ _
 have kD:∀r:ℤ,(∑k∈eH.filter (fun k=>k%2=r),if hk:k∈eH then‖D (tk k hk)‖^2 else 0)≤B:=by
  intro r;set Kr:=eH.filter (fun k=>k%2=r);let g:ℤ→ℝ:=fun k=>if hk:k∈eH then tk k hk else 0;have qG:∀cL∈Kr,∀cK∈Kr,cL≠cK→1≤|g cL-g cK|:=by
   intro cL i2 cK i1 ϯ;have wT:cL∈eH:=(Á.1 i2).1;have wS:cK∈eH:=(Á.1 i1).1;have fo:cL%2=r:=(Á.1 i2).2;have oJ:cK%2=r:=(Á.1 i1).2;have Gd:(cL:ℝ)≤g cL:=by simp only[g,aD wT];exact Þ (Ž _ _) (ex cL wT).1
   have Ge:g cL≤(cL:ℝ)+1:=by simp only[g,aD wT];exact Þ (ex cL wT).2 (bk _ _)
   have F9:(cK:ℝ)≤g cK:=by simp only[g,aD wS];exact Þ (Ž _ _) (ex cK wS).1
   have F_:g cK≤(cK:ℝ)+1:=by simp only[g,aD wS];exact Þ (ex cK wS).2 (bk _ _)
   rcases jF ϯ with iJ|lE
   ·have aO:cL+2≤cK:=by omega
    have:(cL:ℝ)+2≤(cK:ℝ):=by exact_mod_cast aO
    rw[sx (by linarith)];linarith
   ·have aO:cK+2≤cL:=by omega
    have:(cK:ℝ)+2≤(cL:ℝ):=by exact_mod_cast aO
    rw[ĩ (by linarith)];linarith
  have dt:ap g Kr:=by intro cL i2 cK i1 ψ;by_contra ϯ;have:=qG cL i2 cK i1 ϯ;rw[ψ,lO,x9]at this;linarith
  set τ:=Kr.image g;have zj:∀t∈τ,|t|≤T:=by intro t ht;obtain⟨k,hk,rfl⟩:=Ö.1 ht;have Em:k∈eH:=(Á.1 hk).1;simp only[g,aD Em];exact bG.2 ⟨Þ (Ζ _ _) (ex k Em).1,Þ (ex k Em).2 (b3 _ _)⟩
  have mB:∀ă∈τ,∀ė∈τ,ă≠ė→1≤|ă-ė|:=by intro ă ho ė qB ϯ;obtain⟨cL,i2,rfl⟩:=Ö.1 ho;obtain⟨cK,i1,rfl⟩:=Ö.1 qB;exact qG cL i2 cK i1 (fun ψ=>ϯ (by rw[ψ]))
  have kw:(τ.card:ℝ)≤X^(9/25:ℝ):=by have hc:τ.card≤eH.card:=(Ũ).trans (Ō _ _);exact Þ (by exact_mod_cast hc) gz
  have Ϙ:(∑k∈Kr,if hk:k∈eH then‖D (tk k hk)‖^2 else 0)=∑t∈τ,‖D t‖^2:=by rw[Ĩ dt];refine Å rfl fun k hk=>?_;have Em:k∈eH:=(Á.1 hk).1;simp[g,aD Em]
  rw[Ϙ];exact Hq τ zj mB kw
 have ij:(∑k∈eH,if hk:k∈eH then‖D (tk k hk)‖^2 else 0)=(∑k∈eH.filter (fun k=>k%2=0),if hk:k∈eH then‖D (tk k hk)‖^2 else 0)+(∑k∈eH.filter (fun k=>k%2=1),if hk:k∈eH then‖D (tk k hk)‖^2 else 0):=by
  have df:Ϯ (eH.filter (fun k=>k%2=0)) (eH.filter (fun k=>k%2=1)):=by rw[ŗ];intro k _ h0 h1;omega
  have kx:eH=eH.filter (fun k=>k%2=0)∪eH.filter (fun k=>k%2=1):=by
   ext k;simp only[ĺ,Á];constructor
   ·intro hk;have:k%2=0∨k%2=1:=by omega
    rcases this with h|h;exact Or.inl ⟨hk,h⟩;exact Or.inr ⟨hk,h⟩
   ·rintro(⟨hk,_⟩|⟨hk,_⟩)<;>exact hk
  rw[←υ df,←kx]
 have h0:=kD 0;have kr:=kD 1;linarith
lemma Ű{z:ℝ}{n:ℕ}(hn:0<n):let è:=(Â 1 ⌊z⌋₊).filter ŋ;let a:=∏p∈è,p^(n.factorization p);0<a∧a∣n∧(∀q:ℕ,q.Prime→q∣a→q∈è)∧(∀p∈è,¬p∣(n/a)):=by
 intro è a;have Ϧ:0<a:=ŕ fun p hp=>Ş (Á.1 hp).2.pos _;have fC:a∣n:=by
  have JE:∀s:Ĉ ℕ,(∀p∈s,p.Prime)→(∏p∈s,p^(n.factorization p))∣n:=by intro s;induction s using oD with|empty=>intro _;simp|cons p s M3 ih=>intro hs;rw[sQ];have hV:p.Prime:=hs p (oZ p s);have lF:sE (p^(n.factorization p)) (∏q∈s,q^(n.factorization q)):=b7 fun q hq=>((e3 hV (hs q (cG hq))).2 (fun h=>M3 (h▸hq))).pow _ _;exact lF.mul_dvd_of_dvd_of_dvd (gX n p) (ih fun q hq=>hs q (cG hq))
  exact JE è (fun p hp=>(Á.1 hp).2)
 have sd:∀q:ℕ,q.Prime→q∣a→q∈è:=by intro q hq In;obtain⟨p,hp,pf⟩:=(hq.prime.dvd_finsetProd_iff _).1 In;have DI:q=p:=(ľ hq (Á.1 hp).2).1 (hq.dvd_of_dvd_pow pf);rwa[DI]
 have kQ:∀p∈è,¬p∣(n/a):=by
  intro p hp bg;have hV:p.Prime:=(Á.1 hp).2;have M_:n≠0:=hn.ne';have z':n=a*(n/a):=(đ fC).symm;have Jo:a.factorization p=n.factorization p:=by
   rw[cX (fun q hq=>(Ş (Á.1 hq).2.pos _).ne')];simp only[Finsupp.finsetSum_apply,Nat.factorization_pow,Finsupp.smul_apply,Υ];rw[av p];·rw[hV.factorization_self,œ]
   ·intro q hq pf;have nN:¬p∣q:=fun h=>pf ((ľ hV (Á.1 hq).2).1 h).symm;rw[b6 nN,bu]
   ·intro h;exact absurd hp h
  have is:0<n/a:=sC (bd hn fC) Ϧ;have Jn:n.factorization p=a.factorization p+(n/a).factorization p:=by
   conv_lhs=>rw[z']
   rw[bm Ϧ.ne' is.ne',cA]
  have AF:0<(n/a).factorization p:=hV.factorization_pos_of_dvd is.ne' bg;omega
 exact⟨Ϧ,fC,sd,kQ⟩
lemma f1{z:ℝ}{a b:ℕ}(ha:0<a)(hb:0<b)(n8:∀q:ℕ,q.Prime→q∣a→q∈(Â 1 ⌊z⌋₊).filter ŋ)(n6:∀p∈(Â 1 ⌊z⌋₊).filter ŋ,¬p∣b):∏p∈(Â 1 ⌊z⌋₊).filter ŋ,p^((a*b).factorization p)=a:=by
 set è:=(Â 1 ⌊z⌋₊).filter ŋ;have h1:∀p∈è,(a*b).factorization p=a.factorization p:=by intro p hp;rw[bm ha.ne' hb.ne',cA];have Pv:b.factorization p=0:=b6 (n6 p hp);omega
 calc∏p∈è,p^((a*b).factorization p)=∏p∈è,p^(a.factorization p):=Ŷ rfl fun p hp=>by rw[h1 p hp]
 _=∏p∈a.primeFactors,p^(a.factorization p):=by
  refine(iK ?_ ?_).symm;·intro p hp;exact n8 p (dR hp) (ev hp)
  ·intro p hp tD;have:a.factorization p=0:=by by_contra ϯ;exact tD (sA.2 ⟨(Á.1 hp).2,Nat.dvd_of_factorization_pos ϯ,ha.ne'⟩)
   rw[this,fK]
 _=a:=Nat.prod_factorization_pow_eq_self ha.ne'
set_option maxHeartbeats 1600000 in lemma main_R12:vz→vw→vu→vt→Ce:=by
 rintro⟨rt,rq,BW⟩⟨C₂,rp,FY,Hq⟩⟨Ρ,yV,Ol,JN⟩⟨ź,ro,LP,BZ⟩;set C:ℝ:=3*(64*(ź^2+Ρ^2)+8*Ρ^2*ź^4+2*C₂*ź+2*C₂*ź^3)with F0;refine⟨C,max rt 3,max (max rq rp) (max ro (Ã (Ã 20))),by positivity,fun X Ü Ù T hX ar l8 ja Bm Fi ff=>?_⟩;intro Pj Qj p8 S jh cp;have JK:rq≤X:=Þ (Þ (Ζ _ _) (Ζ _ _)) hX;have xo:rp≤X:=Þ (Þ (Ž _ _) (Ζ _ _)) hX;have JI:ro≤X:=Þ (Þ (Ζ _ _) (Ž _ _)) hX;have Fe:Ã (Ã 20)≤X:=Þ (Þ (Ž _ _) (Ž _ _)) hX;have JZ:rt≤Ü:=Þ (Ζ _ _) ar;have ax:0<X:=î (ß _) Fe;have jt:Ã 20≤Real.log X:=by rw[←ķ (Ã 20)];exact ç (ß _) Fe
 have Cz:(100:ℝ)≤Real.log X:=by
  have h1:(21:ℝ)≤Ã 20:=by linarith[å (20:ℝ)]
  have h2:(100:ℝ)≤Ã 20:=by
   have nm:(2:ℝ)≤Ã 1:=by linarith[å (1:ℝ)]
   have:(2:ℝ)^20≤(Ã 1)^20:=Í (by norm_num) nm 20;rw[←ĕ]at this;norm_num at this;linarith
  linarith
 have bS:0<Real.log X:=by linarith
 have ο:(20:ℝ)≤Real.log (Real.log X):=by rw[←ķ 20];exact ç (ß 20) jt
 have qU:0<Real.log (Real.log X):=by linarith
 have kW:1≤Real.log X^(1/15:ℝ):=aP (by linarith) (by positivity);have j9:1≤T:=Þ kW Fi;have CH:0<T:=by linarith
 have CG:(100:ℝ)≤X:=Þ (by linarith) (fV ax.le);have ez:∀α:ℝ,0<α→Real.log X≤(1/α)*X^α:=by
  intro α GC;have h1:Real.log X*α≤Ã (Real.log X*α):=by linarith[å (Real.log X*α)]
  rw[←ê ax]at h1;rw[ř,inv_mul_eq_div,ě GC];exact h1
 set z:ℝ:=Ã (É (Real.log X));set A:ℝ:=Ã (Real.log X^(3/4:ℝ));set L:ℕ:=60*⌊Real.log (Real.log X)⌋₊;set è:Ĉ ℕ:=(Â 1 ⌊z⌋₊).filter ŋ;set ĉ:ℕ→ℕ:=fun n=>∏p∈è,p^(n.factorization p);set ϐ:Ĉ ℕ:=(Â 1 ⌊A⌋₊).filter (fun a=>∀p:ℕ,p.Prime→p∣a→p∈è);set Ϭ:Ĉ ℕ:=(Â 0 L).biUnion (fun k=>(è.powersetCard k).image (fun s=>∏p∈s,p));set EL:ℕ→ℂ:=fun b=>(∑d∈Ϭ.filter (fun d=>d∣b),(Ô d:ℂ))-(if∀p∈è,¬p∣b then(1:ℂ)else 0);obtain⟨xs,F1,xT,u4,BN,xS,xv⟩:=BZ X JI;set Ϸ:oQ ℝ:={t∈jh|∀j∈p8,¬cp j t};have aR:Ϸ⊆ĝ (-T) T:=fun t ht=>⟨by linarith[ht.1.1],ht.1.2⟩;set N:ℤ:=(⌈T⌉₊:ℤ)+1;set eH:Ĉ ℤ:=(Â (-N) N).filter (fun k=>∃t∈Ϸ,(k:ℝ)≤t∧t≤(k:ℝ)+1);have gz:(eH.card:ℝ)≤X^(9/25:ℝ):=by refine BW X Ü Ù T JK JZ l8 ja Bm j9 ff (fun _=>1) (fun _=>by simp) eH ?_;intro k hk;obtain⟨Nv,t,GN,nl,oM⟩:=Á.1 hk;have CA:=Ä.1 Nv;refine⟨by omega,by omega,t,nl,oM,bG.2 (aR GN),fun j hj=>?_⟩;have Iz:=GN.2 j hj;simpa[cp]using Iz
 have m6:∀k∈eH,∃t∈Ϸ,(k:ℝ)≤t∧t≤(k:ℝ)+1:=fun k hk=>(Á.1 hk).2;have kV:∀t∈Ϸ,∃k∈eH,(k:ℝ)≤t∧t≤(k:ℝ)+1:=by
  intro t ht;set k:ℤ:=⌊t⌋;have kN:(k:ℝ)≤t:=qg t;have nU:t<(k:ℝ)+1:=iD t;have vN:=aR ht;have Ek:k∈eH:=by
   refine Á.2 ⟨Ä.2 ⟨?_,?_⟩,t,ht,kN,nU.le⟩
   ·have:(-N:ℝ)≤(k:ℝ):=by have:(T:ℝ)≤(⌈T⌉₊:ℝ):=am T;push_cast[N];linarith[vN.1]
    exact_mod_cast this
   ·have:(k:ℝ)≤(N:ℝ):=by have:(T:ℝ)≤(⌈T⌉₊:ℝ):=am T;push_cast[N];linarith[vN.2]
    exact_mod_cast this
  exact⟨k,Ek,kN,nU.le⟩
 have gy:cO Ϸ:=by
  have tp:∀j:ℕ,cO {t:ℝ|cp j t}:=by
   intro j;let Hj:=(j:ℝ)^2*Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ);let jO:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));have ψ:{t:ℝ|cp j t}=⋂v∈Â ⌊Hj*Real.log (Pj j)⌋₊ ⌊Hj*Real.log (Qj j)⌋₊,{t:ℝ|‖∑p∈(Â ⌈max (Pj j) (Ã ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ã (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ŋ,(p:ℂ)^(-(1+À*t))‖≤Ã (-jO*(v:ℝ)/Hj)}:=by ext t;simp[cp,Hj,jO]
   rw[ψ];exact dI _ fun v _=>Go (by have:=ň ((Â ⌈max (Pj j) (Ã ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ã (((v+1:ℕ):ℝ)/Hj))⌋₊).filter ŋ) (fun _=>1) (fun p hp=>(Á.1 hp).2.pos);simpa using this.norm.measurable) Gn
  have ψ:Ϸ=jh∩(⋂j∈p8,({t|cp j t})ᶜ):=by ext t;simp[Ϸ]
  rw[ψ];exact bM.inter (dI _ fun j _=>(tp j).compl)
 set ow:oQ ℕ:={n|∀j:ℕ,1≤j→Qj j≤z→∃p:ℕ,p.Prime∧p∣n∧Pj j≤(p:ℝ)∧(p:ℝ)≤Qj j};set AS:Ĉ ℕ:=ϐ.filter (fun a=>a∈ow);have i9:∀n∈Â ⌈X⌉₊ ⌊2*X⌋₊,n∈S↔n∈ow:=by intro n hn;have nl:X≤(n:ℝ):=č.1 (Ä.1 hn).1;have oM:(n:ℝ)≤2*X:=(ã (by linarith)).1 (Ä.1 hn).2;simp only[S,ow,ya,z];tauto
 have h7:∀n:ℕ,0<n→(n∈ow↔ĉ n∈ow):=by
  intro n hn;obtain⟨_,fC,_,kQ⟩:=Ű (z:=z) hn;constructor
  ·intro h j hj Hf;obtain⟨p,hV,K2,lB,il⟩:=h j hj Hf;have z1:p∈è:=Á.2 ⟨Ä.2 ⟨hV.one_lt.le,(ã (ß _).le).2 (Þ il Hf)⟩,hV⟩;have Ir:p∣ĉ n:=by have a7:ĉ n*(n/ĉ n)=n:=đ fC;rw[←a7]at K2;exact(hV.dvd_mul.1 K2).resolve_right (kQ p z1)
   exact⟨p,hV,Ir,lB,il⟩
  ·intro h j hj Hf;obtain⟨p,hV,Ir,lB,il⟩:=h j hj Hf;exact⟨p,hV,c4 Ir fC,lB,il⟩
 set F:ℝ→ℂ:=fun t=>∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator (fun _=>(1:ℂ)) n*(n:ℂ)^(-(1+À*t));set ε:ℝ→ℂ:=fun t=>∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,(if n∈S∧A<(ĉ n:ℝ)then(1:ℂ)else 0)*(n:ℂ)^(-(1+À*t));set ϙ:ℝ→ℂ:=fun t=>∑a∈AS,(a:ℂ)^(-(1+À*t))*(∑b∈Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊,EL b*(b:ℂ)^(-(1+À*t)));set ű:ℝ→ℂ:=fun t=>∑a∈AS,(a:ℂ)^(-(1+À*t))*(∑d∈Ϭ,(Ô d:ℂ)*(d:ℂ)^(-(1+À*t))*(∑m∈Â ⌈X/((a:ℝ)*(d:ℝ))⌉₊ ⌊2*X/((a:ℝ)*(d:ℝ))⌋₊,(m:ℂ)^(-(1+À*t))));have gB:∀d∈Ϭ,0<d:=by intro d hd;simp only[Ϭ,ð,Ö,Ø]at hd;obtain⟨_,_,s,⟨hs,_⟩,rfl⟩:=hd;exact ŕ fun p hp=>(Á.1 (hs hp)).2.pos
 have ay:∀a∈AS,0<a:=fun a ha=>î lU (Ä.1 (Á.1 (Á.1 ha).1).1).1;have sl:∀t:ℝ,F t=ű t+ε t-ϙ t:=by
  intro t;have Ϻ:F t-ε t=∑n∈(Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>n∈S∧(ĉ n:ℝ)≤A),(n:ℂ)^(-(1+À*t)):=by simp only[F,ε,←Ę,Ŀ];refine Å rfl fun n _=>?_;by_cases yC:n∈S<;>by_cases GT:A<(ĉ n:ℝ)<;>simp[fO,yC,GT,not_lt.1,not_le.2]
  have pG:(∑n∈(Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>n∈S∧(ĉ n:ℝ)≤A),(n:ℂ)^(-(1+À*t)))=∑a∈AS,(a:ℂ)^(-(1+À*t))*(∑b∈Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊,(if∀p∈è,¬p∣b then(1:ℂ)else 0)*(b:ℂ)^(-(1+À*t))):=by
   have tS:∀a∈AS,(a:ℂ)^(-(1+À*t))*(∑b∈Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊,(if∀p∈è,¬p∣b then(1:ℂ)else 0)*(b:ℂ)^(-(1+À*t)))=∑b∈(Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊).filter (fun b=>∀p∈è,¬p∣b),((a*b:ℕ):ℂ)^(-(1+À*t)):=by
    intro a ha;rw[Ï,Ŀ];refine Å rfl fun b hb=>?_;split_ifs with Pe;·rw[ŀ,Ğ,show(a:ℂ)*(b:ℂ)=((a:ℝ):ℂ)*((b:ℝ):ℂ)by push_cast;rfl,jN (ħ a) (ħ b)];push_cast;rfl
    ·simp
   trans(∑a∈AS,∑b∈(Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊).filter (fun b=>∀p∈è,¬p∣b),((a*b:ℕ):ℂ)^(-(1+À*t)))
   ·have H7:(∑a∈AS,∑b∈(Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊).filter (fun b=>∀p∈è,¬p∣b),((a*b:ℕ):ℂ)^(-(1+À*t)))=∑x∈AS.sigma (fun a=>(Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊).filter (fun b=>∀p∈è,¬p∣b)),((x.1*x.2:ℕ):ℂ)^(-(1+À*t)):=(jZ AS (fun a=>(Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊).filter (fun b=>∀p∈è,¬p∣b)) (fun x=>((x.1*x.2:ℕ):ℂ)^(-(1+À*t)))).symm;rw[H7];refine aN (fun n _=>⟨ĉ n,n/ĉ n⟩) ?_ ?_ ?_ ?_
    ·intro n hn;obtain⟨wG,yC,zJ⟩:=Á.1 hn;have Ň:0<n:=î (Ī.2 ax) (Ä.1 wG).1;obtain⟨Ϧ,fC,n8,n6⟩:=Ű (z:=z) Ň;have A8:ĉ n∈AS:=by refine Á.2 ⟨Á.2 ⟨Ä.2 ⟨Ϧ,(ã (ß _).le).2 zJ⟩,n8⟩,(h7 n Ň).1 ((i9 n wG).1 yC)⟩
     have A3:n/ĉ n∈(Â ⌈X/(ĉ n:ℝ)⌉₊ ⌊2*X/(ĉ n:ℝ)⌋₊).filter (fun b=>∀p∈è,¬p∣b):=by
      refine Á.2 ⟨Ä.2 ⟨?_,?_⟩,n6⟩
      ·have f5:(0:ℝ)<ĉ n:=by exact_mod_cast Ϧ
       rw[č,Č f5,←Ğ,a8 fC];exact č.1 (Ä.1 wG).1
      ·have f5:(0:ℝ)<ĉ n:=by exact_mod_cast Ϧ
       rw[ã (by positivity),ě f5,←Ğ,a8 fC];exact(ã (by linarith)).1 (Ä.1 wG).2
     exact bA.2 ⟨A8,A3⟩
    ·intro lw tM lv tL ψ;have iV:0<lw:=î (Ī.2 ax) (Ä.1 (Á.1 tM).1).1;have wH:0<lv:=î (Ī.2 ax) (Ä.1 (Á.1 tL).1).1;have oN:ĉ lw∣lw:=(Ű (z:=z) iV).2.1;have q5:ĉ lv∣lv:=(Ű (z:=z) wH).2.1;have h1:ĉ lw=ĉ lv:=(Sigma.mk.inj ψ).1;have h2:lw/ĉ lw=lv/ĉ lv:=eq_of_heq (Sigma.mk.inj ψ).2;rw[←đ oN,←đ q5,h2,h1]
    ·intro⟨a,b⟩gd;obtain⟨ha,hb⟩:=bA.1 gd;have Ϧ:0<a:=ay a ha;have f5:(0:ℝ)<a:=by exact_mod_cast Ϧ
     have is:0<b:=î (Ī.2 (ϱ ax f5)) (Ä.1 (Á.1 hb).1).1;have n8:=(Á.1 (Á.1 ha).1).2;have n6:=(Á.1 hb).2;have sI:ĉ (a*b)=a:=f1 Ϧ is n8 n6;have jx:(a*b)/ĉ (a*b)=b:=by rw[sI,cF _ Ϧ]
     have uE:X≤(a:ℝ)*(b:ℝ):=by rw[ġ];exact(Č f5).1 (č.1 (Ä.1 (Á.1 hb).1).1)
     have uF:(a:ℝ)*(b:ℝ)≤2*X:=by rw[ġ];exact(ě f5).1 ((ã (by positivity)).1 (Ä.1 (Á.1 hb).1).2)
     refine⟨a*b,Á.2 ⟨Ä.2 ⟨?_,?_⟩,?_,?_⟩,Sigma.ext sI (heq_of_eq jx)⟩;·rw[č,Ğ];exact uE
     ·rw[ã (by linarith),Ğ];exact uF
     ·have A7:a*b∈Â ⌈X⌉₊ ⌊2*X⌋₊:=Ä.2 ⟨by rw[č,Ğ];exact uE,by rw[ã (by linarith),Ğ];exact uF⟩;rw[i9 _ A7,h7 _ (a4 Ϧ is),sI];exact(Á.1 ha).2
     ·rw[sI];exact(ã (ß _).le).1 (Ä.1 (Á.1 (Á.1 ha).1).1).2
    ·intro n hn;have Ň:0<n:=î (Ī.2 ax) (Ä.1 (Á.1 hn).1).1;rw[đ (Ű (z:=z) Ň).2.1]
   ·exact(Å rfl fun a ha=>tS a ha).symm
  have rQ:∀a∈AS,(∑b∈Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊,(if∀p∈è,¬p∣b then(1:ℂ)else 0)*(b:ℂ)^(-(1+À*t)))+(∑b∈Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊,EL b*(b:ℂ)^(-(1+À*t)))=∑d∈Ϭ,(Ô d:ℂ)*(d:ℂ)^(-(1+À*t))*(∑m∈Â ⌈X/((a:ℝ)*(d:ℝ))⌉₊ ⌊2*X/((a:ℝ)*(d:ℝ))⌋₊,(m:ℂ)^(-(1+À*t))):=by
   intro a ha;rw[←ü];have pX:∀b,(if∀p∈è,¬p∣b then(1:ℂ)else 0)*(b:ℂ)^(-(1+À*t))+EL b*(b:ℂ)^(-(1+À*t))=(∑d∈Ϭ.filter (fun d=>d∣b),(Ô d:ℂ))*(b:ℂ)^(-(1+À*t)):=by intro b;simp only[EL];ring
   simp_rw[pX,ĸ,Ŀ];rw[ÿ];refine Å rfl fun d hd=>?_;have ct:0<d:=gB d hd;have iq:(0:ℝ)<d:=by exact_mod_cast ct
   have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
   rw[Ï,←Ŀ];refine aN (fun b _=>b/d) ?_ ?_ ?_ ?_
   ·intro b hb;obtain⟨E3,yL⟩:=Á.1 hb;refine Ä.2 ⟨?_,?_⟩;·rw[č,fM,Č iq,←Ğ,a8 yL];exact č.1 (Ä.1 E3).1
    ·rw[ã (by positivity),fM,ě iq,←Ğ,a8 yL];exact(ã (by positivity)).1 (Ä.1 E3).2
   ·intro nd uA Cb uz ψ;have oN:=(Á.1 uA).2;have q5:=(Á.1 uz).2;rw[←đ oN,←đ q5,ψ]
   ·intro m hm;refine⟨d*m,Á.2 ⟨Ä.2 ⟨?_,?_⟩,ks d m⟩,cF m ct⟩;·rw[č,Ğ,ġ (d:ℝ)];have:=č.1 (Ä.1 hm).1;rw[fM,Č iq]at this;exact this
    ·rw[ã (by positivity),Ğ,ġ (d:ℝ)];have:=(ã (by positivity)).1 (Ä.1 hm).2;rw[fM,ě iq]at this;exact this
   ·intro b hb;have yL:=(Á.1 hb).2;conv_lhs=>rw[←đ yL]
    rw[Ğ,show(d:ℂ)*((b/d:ℕ):ℂ)=((d:ℝ):ℂ)*(((b/d:ℕ):ℝ):ℂ)by push_cast;rfl,jN (ħ d) (ħ (b/d))];push_cast;ring
  have uu:F t-ε t+ϙ t=ű t:=by rw[Ϻ,pG];simp only[ϙ,ű,←ü];refine Å rfl fun a ha=>?_;rw[←dx,rQ a ha]
  linear_combination uu
 have xM:ŭ F:=ň _ _ fun n hn=>î (Ī.2 ax) (Ä.1 hn).1;have lH:ŭ ε:=ň _ _ fun n hn=>î (Ī.2 ax) (Ä.1 hn).1;have jd:ŭ ϙ:=by
  apply jI;intro a ha;have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
  have h1:ŭ (fun t:ℝ=>(a:ℂ)^(-(1+À*t))):=by have:=ň {a} (fun _=>1) (by simp[ay a ha]);simpa using this
  exact h1.mul (ň (Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊) EL fun b hb=>î (Ī.2 (ϱ ax f5)) (Ä.1 hb).1)
 have eC:ŭ ű:=by
  apply jI;intro a ha;have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
  have h1:ŭ (fun t:ℝ=>(a:ℂ)^(-(1+À*t))):=by have:=ň {a} (fun _=>1) (by simp[ay a ha]);simpa using this
  refine h1.mul (jI _ fun d hd=>?_);have iq:(0:ℝ)<d:=by exact_mod_cast gB d hd
  have h2:ŭ (fun t:ℝ=>(Ô d:ℂ)*(d:ℂ)^(-(1+À*t))):=by have:=ň {d} (fun _=>(Ô d:ℂ)) (by simp[gB d hd]);simpa using this
  have h3:ŭ (fun t:ℝ=>∑m∈Â ⌈X/((a:ℝ)*(d:ℝ))⌉₊ ⌊2*X/((a:ℝ)*(d:ℝ))⌋₊,(m:ℂ)^(-(1+À*t))):=by have:=ň (Â ⌈X/((a:ℝ)*(d:ℝ))⌉₊ ⌊2*X/((a:ℝ)*(d:ℝ))⌋₊) (fun _=>1) fun m hm=>î (Ī.2 (ϱ ax (mul_pos f5 iq))) (Ä.1 hm).1;simpa using this
  exact h2.mul h3
 have mK:∫t in Ϸ,‖F t‖^2≤(3*∫t in Ϸ,‖ű t‖^2)+(3*∫t in Ϸ,‖ε t‖^2)+(3*∫t in Ϸ,‖ϙ t‖^2):=by
  have J9:Ĥ (fun t=>‖F t‖^2) Ϸ Û:=(xM.norm.pow 2).continuousOn.integrableOn_Icc.mono_set aR;have xH:Ĥ (fun t=>‖ű t‖^2) Ϸ Û:=(eC.norm.pow 2).continuousOn.integrableOn_Icc.mono_set aR;have FK:Ĥ (fun t=>‖ε t‖^2) Ϸ Û:=(lH.norm.pow 2).continuousOn.integrableOn_Icc.mono_set aR;have u1:Ĥ (fun t=>‖ϙ t‖^2) Ϸ Û:=(jd.norm.pow 2).continuousOn.integrableOn_Icc.mono_set aR;have tz:∀t,‖F t‖^2≤3*‖ű t‖^2+3*‖ε t‖^2+3*‖ϙ t‖^2:=by
   intro t;have h1:‖F t‖≤‖ű t‖+‖ε t‖+‖ϙ t‖:=by rw[sl t];exact(ŧ _ _).trans (by linarith[Ų (ű t) (ε t)])
   nlinarith[ĥ (‖ű t‖-‖ε t‖),ĥ (‖ű t‖-‖ϙ t‖),ĥ (‖ε t‖-‖ϙ t‖),Ć (F t),Ć (ű t),Ć (ε t),Ć (ϙ t)]
  have LJ:Ĥ (fun t=>3*‖ű t‖^2) Ϸ Û:=xH.const_mul 3;have Ho:Ĥ (fun t=>3*‖ε t‖^2) Ϸ Û:=FK.const_mul 3;have LI:Ĥ (fun t=>3*‖ϙ t‖^2) Ϸ Û:=u1.const_mul 3;have FP:Ĥ (fun t=>3*‖ű t‖^2+3*‖ε t‖^2) Ϸ Û:=LJ.add Ho;have FO:Ĥ (fun t=>3*‖ű t‖^2+3*‖ε t‖^2+3*‖ϙ t‖^2) Ϸ Û:=FP.add LI;calc∫t in Ϸ,‖F t‖^2≤∫t in Ϸ,(3*‖ű t‖^2+3*‖ε t‖^2+3*‖ϙ t‖^2):=ĭ J9 FO gy (fun t _=>tz t)
  _=(3*∫t in Ϸ,‖ű t‖^2)+(3*∫t in Ϸ,‖ε t‖^2)+(3*∫t in Ϸ,‖ϙ t‖^2):=by rw[aZ FP LI,aZ LJ Ho,Ē,Ē,Ē]
 have kT:X/Ã (Real.log X/Real.log (Real.log X))≤X:=bc ax.le (ſ (by positivity));have pJ:∫t in Ϸ,‖ε t‖^2≤2*C₂*ź/Real.log X^(1/50:ℝ):=by
  have h1:=aI (T:=T) (X:=X) (M:=X) (C₂:=C₂) ax aR gz m6 kV (fun n=>if n∈S∧A<(ĉ n:ℝ)then(1:ℂ)else 0) (fun τ zh zf zg=>Hq X T X xo j9 ff kT b4 _ τ zh zf zg);have gQ:(1/X)*∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,‖if n∈S∧A<(ĉ n:ℝ)then(1:ℂ)else 0‖^2≤ź/Real.log X^(1/50:ℝ):=by
   have ϥ:∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,‖if n∈S∧A<(ĉ n:ℝ)then(1:ℂ)else 0‖^2≤(((Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>A<(ĉ n:ℝ))).card:ℝ):=by rw[Finset.card_eq_sum_ones,qf,Ŀ];refine È fun n _=>?_;by_cases hA:A<(ĉ n:ℝ)<;>by_cases hS:n∈S<;>simp[hA,hS]
   calc(1/X)*_≤(1/X)*(((Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>A<(ĉ n:ℝ))).card:ℝ):=Ç ϥ (by positivity)
   _=(((Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>A<(ĉ n:ℝ))).card:ℝ)/X:=by ring
   _≤ź/Real.log X^(1/50:ℝ):=xs
  calc∫t in Ϸ,‖ε t‖^2≤2*C₂*((1/X)*∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,‖if n∈S∧A<(ĉ n:ℝ)then(1:ℂ)else 0‖^2):=h1
  _≤2*C₂*(ź/Real.log X^(1/50:ℝ)):=Ç gQ (by positivity)
  _=2*C₂*ź/Real.log X^(1/50:ℝ):=by ring
 have vc:A≤Ã (Real.log X/Real.log (Real.log X)):=by
  apply ï.2;rw[ě qU];have wM:Real.log (Real.log X)≤Real.log X^(1/4:ℝ):=by
   have h1:(1/8:ℝ)*Real.log (Real.log X)≤Ã ((1/8:ℝ)*Real.log (Real.log X)):=by linarith[å ((1/8:ℝ)*Real.log (Real.log X))]
   rw[ġ (1/8:ℝ),←ê bS]at h1;have h8:(8:ℝ)≤Real.log X^(1/8:ℝ):=by
    have Kw:(8:ℝ)^8≤Real.log X:=by
     have nm:(3:ℝ)^16≤Ã 20:=by
      have um:(2.5:ℝ)≤Ã 1:=by have:=ń (by norm_num:(0:ℝ)≤1) 4;norm_num[Ā,Ó]at this;linarith
      have ϵ:(2.5:ℝ)^20≤(Ã 1)^20:=Í (by norm_num) um 20;rw[←ĕ]at ϵ;norm_num at ϵ;linarith
     linarith
    calc(8:ℝ)=((8:ℝ)^8)^(1/8:ℝ):=by rw[←Ñ,←û (by norm_num)];norm_num
    _≤Real.log X^(1/8:ℝ):=Ă (by norm_num) Kw (by norm_num)
   have a7:Real.log X^(1/8:ℝ)*Real.log X^(1/8:ℝ)=Real.log X^(1/4:ℝ):=by rw[←æ bS];norm_num
   nlinarith[ϋ bS.le (1/8:ℝ)]
  calc Real.log X^(3/4:ℝ)*Real.log (Real.log X)≤Real.log X^(3/4:ℝ)*Real.log X^(1/4:ℝ):=Ç wM (ϋ bS.le _)
  _=Real.log X^(1:ℝ):=by rw[←æ bS];norm_num
  _=Real.log X:=İ _
 have si:∫t in Ϸ,‖ϙ t‖^2≤2*C₂*ź^3/Real.log X^(1/50:ℝ):=by
  set Ga:ℕ→ℝ→ℂ:=fun a t=>∑b∈Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊,EL b*(b:ℂ)^(-(1+À*t));have pg:∀t:ℝ,‖ϙ t‖^2≤(∑a∈AS,(1:ℝ)/(a:ℝ))*(∑a∈AS,(1/(a:ℝ))*‖Ga a t‖^2):=by
   intro t;have h1:‖ϙ t‖≤∑a∈AS,(1/(a:ℝ))*‖Ga a t‖:=by
    refine(ď _ _).trans (È fun a ha=>?_);rw[Đ];have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
    have z':‖(a:ℂ)^(-(1+À*t))‖=1/(a:ℝ):=by rw[show(a:ℂ)=((a:ℝ):ℂ)from by push_cast;rfl,ē f5];simp[Ÿ,ř]
    rw[z']
   have AQ:=c6 AS (fun a=>É (1/(a:ℝ))) (fun a=>É (1/(a:ℝ))*‖Ga a t‖);have rO:∑a∈AS,É (1/(a:ℝ))^2=∑a∈AS,(1:ℝ)/(a:ℝ):=Å rfl fun a ha=>oR (by positivity);have tl:∑a∈AS,(É (1/(a:ℝ))*‖Ga a t‖)^2=∑a∈AS,(1/(a:ℝ))*‖Ga a t‖^2:=Å rfl fun a ha=>by rw[š,oR (by positivity)]
   have t5:∑a∈AS,É (1/(a:ℝ))*(É (1/(a:ℝ))*‖Ga a t‖)=∑a∈AS,(1/(a:ℝ))*‖Ga a t‖:=Å rfl fun a ha=>by rw[←ρ,ϣ (by positivity)]
   rw[t5,rO,tl]at AQ;exact(Í (Ć _) h1 2).trans AQ
  have rj:∀a∈AS,Ĥ (fun t=>(1/(a:ℝ))*‖Ga a t‖^2) Ϸ Û:=by
   intro a ha;have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
   have us:=ň (Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊) EL fun b hb=>î (Ī.2 (ϱ ax f5)) (Ä.1 hb).1;exact((us.norm.pow 2).continuousOn.integrableOn_Icc.mono_set aR).const_mul (1/(a:ℝ))
  have mV:∫t in Ϸ,‖ϙ t‖^2≤(∑a∈AS,(1:ℝ)/(a:ℝ))*(∑a∈AS,(1/(a:ℝ))*∫t in Ϸ,‖Ga a t‖^2):=by
   have u1:Ĥ (fun t=>‖ϙ t‖^2) Ϸ Û:=(jd.norm.pow 2).continuousOn.integrableOn_Icc.mono_set aR;have J8:Ĥ (fun t=>(∑a∈AS,(1:ℝ)/(a:ℝ))*∑a∈AS,(1/(a:ℝ))*‖Ga a t‖^2) Ϸ Û:=(Gx AS rj).const_mul _;calc∫t in Ϸ,‖ϙ t‖^2≤∫t in Ϸ,(∑a∈AS,(1:ℝ)/(a:ℝ))*∑a∈AS,(1/(a:ℝ))*‖Ga a t‖^2:=ĭ u1 J8 gy (fun t _=>pg t)
   _=(∑a∈AS,(1:ℝ)/(a:ℝ))*∑a∈AS,(1/(a:ℝ))*∫t in Ϸ,‖Ga a t‖^2:=by rw[Ē,Gv AS rj];congr 1;refine Å rfl fun a ha=>?_;rw[Ē]
  have BP:∀a∈AS,∫t in Ϸ,‖Ga a t‖^2≤2*C₂*ź/Real.log X^(10:ℕ):=by
   intro a ha;have Ϧ:0<a:=ay a ha;have f5:(0:ℝ)<a:=by exact_mod_cast Ϧ
   have Ba:(1:ℝ)≤a:=by exact_mod_cast Ϧ
   have A9:(a:ℝ)≤A:=(ã (ß _).le).1 (Ä.1 (Á.1 (Á.1 ha).1).1).2;have uU:X/A≤X/(a:ℝ):=ë ax.le f5 A9;have BC:X/Ã (Real.log X/Real.log (Real.log X))≤X/(a:ℝ):=Þ (ë ax.le (ß _) vc) uU;have mg:X/(a:ℝ)≤X:=bc ax.le Ba;have h1:=aI (T:=T) (X:=X) (M:=X/(a:ℝ)) (C₂:=C₂) (by positivity) aR gz m6 kV EL (fun τ zh zf zg=>Hq X T (X/(a:ℝ)) xo j9 ff BC mg EL τ zh zf zg);have h2:=F1 (X/(a:ℝ)) uU mg;have F':2*X/(a:ℝ)=2*(X/(a:ℝ)):=by ring
   calc∫t in Ϸ,‖Ga a t‖^2≤2*C₂*((1/(X/(a:ℝ)))*∑b∈Â ⌈X/(a:ℝ)⌉₊ ⌊2*X/(a:ℝ)⌋₊,‖EL b‖^2):=by simp only[Ga,F'];exact h1
   _≤2*C₂*(ź/Real.log X^(10:ℕ)):=Ç (by simp only[F'];exact h2) (by positivity)
   _=2*C₂*ź/Real.log X^(10:ℕ):=by ring
  have p4:∑a∈AS,(1:ℝ)/(a:ℝ)≤ź*Real.log X:=(à (ϫ _ _) fun _ _ _=>by positivity).trans u4;have nS:Real.log X^2/Real.log X^(10:ℕ)≤1/Real.log X^(1/50:ℝ):=by
   have h1:Real.log X^(1/50:ℝ)≤Real.log X^(8:ℕ):=by rw[←Ñ];exact Ì (by linarith) (by norm_num)
   rw[ĵ (by positivity) (by positivity),ŀ];calc Real.log X^2*Real.log X^(1/50:ℝ)≤Real.log X^2*Real.log X^(8:ℕ):=Ç h1 (by positivity)
   _=Real.log X^(10:ℕ):=by ring
  calc∫t in Ϸ,‖ϙ t‖^2≤(∑a∈AS,(1:ℝ)/(a:ℝ))*(∑a∈AS,(1/(a:ℝ))*(2*C₂*ź/Real.log X^(10:ℕ))):=mV.trans (Ç (È fun a ha=>Ç (BP a ha) (by positivity)) (ā fun _ _=>by positivity))
  _=(∑a∈AS,(1:ℝ)/(a:ℝ))^2*(2*C₂*ź/Real.log X^(10:ℕ)):=by rw[←ĸ];ring
  _≤(ź*Real.log X)^2*(2*C₂*ź/Real.log X^(10:ℕ)):=Ð (Í (ā fun _ _=>by positivity) p4 2) (by positivity)
  _=2*C₂*ź^3*(Real.log X^2/Real.log X^(10:ℕ)):=by ring
  _≤2*C₂*ź^3*(1/Real.log X^(1/50:ℝ)):=Ç nS (by positivity)
  _=2*C₂*ź^3/Real.log X^(1/50:ℝ):=by ring
 set bs:ℝ:=X^(9/20:ℝ);set j':oQ ℝ:=Ϸ∩v3 bs;set g6:oQ ℝ:=Ϸ∩v1 bs;have of:∫t in Ϸ,‖ű t‖^2=(∫t in j',‖ű t‖^2)+(∫t in g6,‖ű t‖^2):=by
  have zv:Ϸ=j'∪g6:=by ext t;simp only[j',g6,CT,Set.mem_inter_iff,HA,Hz];exact⟨fun ht=>(dz t bs).imp (fun h=>⟨ht,h⟩) (fun h=>⟨ht,h⟩),fun h=>h.elim And.left And.left⟩
  have df:Ϯ j' g6:=vZ.2 fun _ h1 h2=>not_lt_of_ge (HA.1 h1.2) (Hz.1 h2.2);have xH:Ĥ (fun t=>‖ű t‖^2) Ϸ Û:=(eC.norm.pow 2).continuousOn.integrableOn_Icc.mono_set aR;conv_lhs=>rw[zv]
  exact gY df (gy.inter dy) (xH.mono_set bl) (xH.mono_set bl)
 have rd:∀a∈AS,∀d∈Ϭ,X^(99/100:ℝ)≤X/((a:ℝ)*(d:ℝ)):=by
  intro a ha d hd;have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
  have iq:(0:ℝ)<d:=by exact_mod_cast gB d hd
  have dH:=xv a (Á.1 ha).1 d hd;calc X^(99/100:ℝ)=X/X^(1/100:ℝ):=by rw[eq_div_iff (bz ax _).ne',←æ ax];norm_num
  _≤X/((a:ℝ)*(d:ℝ)):=ë ax.le (by positivity) dH
 have n9:(2:ℝ)≤X^(99/100:ℝ):=by
  have:(2:ℝ)^2≤X:=by linarith
  calc(2:ℝ)≤X^(1/2:ℝ):=by have:=Ă (by norm_num) this (by norm_num:(0:ℝ)≤1/2);rwa[←Ñ,←û (by norm_num),show((2:ℕ):ℝ)*(1/2)=1 by norm_num,İ]at this
  _≤X^(99/100:ℝ):=Ì (by linarith) (by norm_num)
 have og:∀t∈j',‖ű t‖≤2*ź/t+2*Ρ*X^(-(54/100:ℝ)):=by
  intro t ht;have Cv:1≤t:=Þ kW ht.1.1.1;have l2:0<t:=by linarith
  have Do:t≤bs:=ht.2;set x0:ℂ:=(((2*X:ℂ)^(-(À*t))-(X:ℂ)^(-(À*t)))/(-(À*t)))*((∑a∈AS,(1:ℂ)/(a:ℂ))*(∑d∈Ϭ,(Ô d:ℂ)/(d:ℂ)));have wB:x0=∑a∈AS,(a:ℂ)^(-(1+À*t))*(∑d∈Ϭ,(Ô d:ℂ)*(d:ℂ)^(-(1+À*t))*(((2*(X/((a:ℝ)*(d:ℝ))):ℂ)^(-(À*t))-((X/((a:ℝ)*(d:ℝ)):ℝ):ℂ)^(-(À*t)))/(-(À*t)))):=by
   simp only[x0];rw[ĸ,Ï];refine Å rfl fun a ha=>?_;rw[Ï,Ï,Ï];refine Å rfl fun d hd=>?_;have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
   have iq:(0:ℝ)<d:=by exact_mod_cast gB d hd
   have E8:(0:ℝ)<(a:ℝ)*(d:ℝ):=mul_pos f5 iq;have i8:∀Y:ℝ,0<Y→(a:ℂ)^(-(1+À*t))*((d:ℂ)^(-(1+À*t))*((Y/((a:ℝ)*(d:ℝ)):ℝ):ℂ)^(-(À*t)))=(1/(a:ℂ))*(1/(d:ℂ))*(Y:ℂ)^(-(À*t)):=by
    intro Y hY;have h1:(a:ℂ)^(-(1+À*t))=(1/(a:ℂ))*(a:ℂ)^(-(À*t)):=by rw[neg_add,aM _ _ (by exact_mod_cast f5.ne'),dj,ř]
    have h2:(d:ℂ)^(-(1+À*t))=(1/(d:ℂ))*(d:ℂ)^(-(À*t)):=by rw[neg_add,aM _ _ (by exact_mod_cast iq.ne'),dj,ř]
    have h3:((Y/((a:ℝ)*(d:ℝ)):ℝ):ℂ)^(-(À*t))=(Y:ℂ)^(-(À*t))*((a:ℂ)^(À*t)*(d:ℂ)^(À*t)):=by
     have Fc:0<Y/((a:ℝ)*(d:ℝ)):=ϱ hY E8;rw[ñ (by exact_mod_cast Fc.ne'),←Ĺ Fc.le,Ě hY.ne' E8.ne',ϩ f5.ne' iq.ne',iF,d',Ĺ hY.le,Ĺ f5.le,Ĺ iq.le,Β,Β];have dM:(bn (Y:ℂ)-(bn (a:ℂ)+bn (d:ℂ)))*-(À*t)=bn (Y:ℂ)*-(À*t)+(bn (a:ℂ)*(À*t)+bn (d:ℂ)*(À*t)):=by ring
     rw[dM,ę,ę,←ñ (by exact_mod_cast hY.ne'),←ñ (by exact_mod_cast f5.ne'),←ñ (by exact_mod_cast iq.ne')]
    have A_:(a:ℂ)^(-(À*t))*(a:ℂ)^(À*t)=1:=by rw[←aM _ _ (by exact_mod_cast f5.ne'),qb,jk]
    have AP:(d:ℂ)^(-(À*t))*(d:ℂ)^(À*t)=1:=by rw[←aM _ _ (by exact_mod_cast iq.ne'),qb,jk]
    rw[h1,h2,h3];calc(1/(a:ℂ))*(a:ℂ)^(-(À*t))*((1/(d:ℂ))*(d:ℂ)^(-(À*t))*((Y:ℂ)^(-(À*t))*((a:ℂ)^(À*t)*(d:ℂ)^(À*t))))=(1/(a:ℂ))*(1/(d:ℂ))*(Y:ℂ)^(-(À*t))*((a:ℂ)^(-(À*t))*(a:ℂ)^(À*t))*((d:ℂ)^(-(À*t))*(d:ℂ)^(À*t)):=by ring
    _=(1/(a:ℂ))*(1/(d:ℂ))*(Y:ℂ)^(-(À*t)):=by rw[A_,AP];ring
   have EY:=i8 (2*X) (by linarith);have Jz:=i8 X ax;have OL:(2*(X/((a:ℝ)*(d:ℝ))):ℂ)=(((2*X)/((a:ℝ)*(d:ℝ)):ℝ):ℂ):=by push_cast;ring
   rw[OL,jW,jW,bj,bj,OX];have t1:(a:ℂ)^(-(1+À*t))*((Ô d:ℂ)*(d:ℂ)^(-(1+À*t))*((((2*X)/((a:ℝ)*(d:ℝ)):ℝ):ℂ)^(-(À*t))/ -(À*t)))=((2*X:ℂ)^(-(À*t))/ -(À*t))*((1/(a:ℂ))*((Ô d:ℂ)/(d:ℂ))):=by
    calc _=(Ô d:ℂ)/ -(À*t)*((a:ℂ)^(-(1+À*t))*((d:ℂ)^(-(1+À*t))*((((2*X)/((a:ℝ)*(d:ℝ)):ℝ):ℂ)^(-(À*t))))):=by ring
    _=(Ô d:ℂ)/ -(À*t)*((1/(a:ℂ))*(1/(d:ℂ))*((2*X:ℝ):ℂ)^(-(À*t))):=by rw[EY]
    _=_:=by push_cast;ring
   have t2:(a:ℂ)^(-(1+À*t))*((Ô d:ℂ)*(d:ℂ)^(-(1+À*t))*(((X/((a:ℝ)*(d:ℝ)):ℝ):ℂ)^(-(À*t))/ -(À*t)))=((X:ℂ)^(-(À*t))/ -(À*t))*((1/(a:ℂ))*((Ô d:ℂ)/(d:ℂ))):=by
    calc _=(Ô d:ℂ)/ -(À*t)*((a:ℂ)^(-(1+À*t))*((d:ℂ)^(-(1+À*t))*(((X/((a:ℝ)*(d:ℝ)):ℝ):ℂ)^(-(À*t))))):=by ring
    _=(Ô d:ℂ)/ -(À*t)*((1/(a:ℂ))*(1/(d:ℂ))*(X:ℂ)^(-(À*t))):=by rw[Jz]
    _=_:=by ring
   rw[t1,t2]
  have sk:‖x0‖≤2*ź/t:=by
   simp only[x0,Đ,ϭ];have kH:‖(2*X:ℂ)^(-(À*t))-(X:ℂ)^(-(À*t))‖≤2:=by
    have h1:‖(2*X:ℂ)^(-(À*t))‖=1:=by rw[show(2*X:ℂ)=((2*X:ℝ):ℂ)by push_cast;rfl,ē (by linarith)];simp
    have h2:‖(X:ℂ)^(-(À*t))‖=1:=by rw[ē ax];simp
    exact(ŧ _ _).trans (by linarith)
   have mZ:‖-(À*(t:ℂ))‖=t:=by rw[x3,Đ,cD,ŀ,Ġ,ļ l2.le]
   have vg:‖∑a∈AS,(1:ℂ)/(a:ℂ)‖=∑a∈AS,(1:ℝ)/(a:ℝ):=by
    have:(∑a∈AS,(1:ℂ)/(a:ℂ))=((∑a∈AS,(1:ℝ)/(a:ℝ):ℝ):ℂ):=by push_cast;rfl
    rw[this,Ġ,ļ (ā fun _ _=>by positivity)]
   have xQ:‖∑d∈Ϭ,(Ô d:ℂ)/(d:ℂ)‖=|∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)|:=by
    have:(∑d∈Ϭ,(Ô d:ℂ)/(d:ℂ))=((∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ):ℝ):ℂ):=by push_cast;rfl
    rw[this,Ġ,ť]
   have aJ:(∑a∈AS,(1:ℝ)/(a:ℝ))*|∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)|≤ź:=(Ð (à (ϫ _ _) fun _ _ _=>by positivity) (ah _)).trans xT;rw[mZ,vg,xQ];calc(‖(2*X:ℂ)^(-(À*t))-(X:ℂ)^(-(À*t))‖/t)*((∑a∈AS,(1:ℝ)/(a:ℝ))*|∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)|)≤(2/t)*ź:=Ė (Ò kH l2.le) aJ (by positivity) (by positivity)
   _=2*ź/t:=by ring
  have pZ:‖ű t-x0‖≤2*Ρ*X^(-(54/100:ℝ)):=by
   rw[wB];simp only[ű,←Ę];calc
   ‖∑a∈AS,_‖≤∑a∈AS,∑d∈Ϭ,(1/(a:ℝ))*((1/(d:ℝ))*(Ρ*(1+t)/(X/((a:ℝ)*(d:ℝ))))):=by
    refine(ď _ _).trans (È fun a ha=>?_);rw[←bj,Đ,←Ę];have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
    have z':‖(a:ℂ)^(-(1+À*t))‖=1/(a:ℝ):=by rw[show(a:ℂ)=((a:ℝ):ℂ)from by push_cast;rfl,ē f5];simp[Ÿ,ř]
    rw[z',←Ï];refine Ç ((ď _ _).trans (È fun d hd=>?_)) (by positivity);rw[←bj,Đ,Đ];have iq:(0:ℝ)<d:=by exact_mod_cast gB d hd
    have IE:‖(d:ℂ)^(-(1+À*t))‖=1/(d:ℝ):=by rw[show(d:ℂ)=((d:ℝ):ℂ)from by push_cast;rfl,ē iq];simp[Ÿ,ř]
    have IF:‖(Ô d:ℂ)‖≤1:=by
     by_cases fn:Squarefree d;·rw[c7 fn];simp
     ·rw[cm fn];simp
    have uT:=rd a ha d hd;have Lm:=Ol (X/((a:ℝ)*(d:ℝ))) t (Þ n9 uT) Cv;rw[IE];have tT:‖(Ô d:ℂ)‖*(1/(d:ℝ))≤1/(d:ℝ):=vW (by positivity) IF;rw[←ed]at Lm;have Jt:‖(∑m∈Â ⌈X/((a:ℝ)*(d:ℝ))⌉₊ ⌊2*X/((a:ℝ)*(d:ℝ))⌋₊,(m:ℂ)^(-(1+À*t)))-(((2*((X:ℂ)/(((a:ℝ):ℂ)*((d:ℝ):ℂ))))^(-(À*t))-((X/((a:ℝ)*(d:ℝ)):ℝ):ℂ)^(-(À*t)))/ -(À*t))‖≤Ρ*(1+t)/(X/((a:ℝ)*(d:ℝ))):=by simpa only[d_,Ϟ,Β]using Lm
    exact Ė tT Jt (Ć _) (by positivity)
   _=(AS.card:ℝ)*(Ϭ.card:ℝ)*(Ρ*(1+t)/X):=by
    have iR:∀a∈AS,∀d∈Ϭ,(1/(a:ℝ))*((1/(d:ℝ))*(Ρ*(1+t)/(X/((a:ℝ)*(d:ℝ)))))=Ρ*(1+t)/X:=by
     intro a ha d hd;have f5:(a:ℝ)≠0:=by exact_mod_cast(ay a ha).ne'
     have iq:(d:ℝ)≠0:=by exact_mod_cast(gB d hd).ne'
     field_simp
    rw[Å rfl fun a ha=>Å rfl fun d hd=>iR a ha d hd];simp[ù];ring
   _≤X^(1/100:ℝ)*(Ρ*(2*bs)/X):=by
    have dg:(AS.card:ℝ)*(Ϭ.card:ℝ)≤X^(1/100:ℝ):=Þ (Ð (by exact_mod_cast Ō _ _) (ħ _)) xS;have KU:1+t≤2*bs:=by linarith
    exact Ė dg (Ò (Ç KU yV.le) ax.le) (by positivity) (by positivity)
   _=2*Ρ*X^(-(54/100:ℝ)):=by
    simp only[bs];have ϵ:X^(1/100:ℝ)*X^(9/20:ℝ)/X=X^(-(54/100:ℝ)):=by rw[←æ ax,ϝ,←Ÿ,←æ ax];norm_num
    calc X^(1/100:ℝ)*(Ρ*(2*X^(9/20:ℝ))/X)=2*Ρ*(X^(1/100:ℝ)*X^(9/20:ℝ)/X):=by ring
    _=2*Ρ*X^(-(54/100:ℝ)):=by rw[ϵ]
  calc‖ű t‖=‖x0+(ű t-x0)‖:=by ring_nf
  _≤‖x0‖+‖ű t-x0‖:=Ų _ _
  _≤2*ź/t+2*Ρ*X^(-(54/100:ℝ)):=b5 sk pZ
 have oh:∫t in j',‖ű t‖^2≤64*(ź^2+Ρ^2)/Real.log X^(1/50:ℝ):=by
  have FI:Ĥ (fun t=>‖ű t‖^2) j' Û:=(eC.norm.pow 2).continuousOn.integrableOn_Icc.mono_set (bl.trans aR);set a0:ℝ:=Real.log X^(1/15:ℝ);have q_:0<a0:=by positivity
  have n_:j'⊆ĝ a0 bs:=fun t ht=>⟨ht.1.1.1,ht.2⟩;have eB:a0≤bs:=by
   have h1:Real.log X^(1/15:ℝ)≤Real.log X:=ό (by linarith) (by norm_num);have h2:=ez (9/20) (by norm_num);have h3:=ez (1/4) (by norm_num);have h4:(4:ℝ)≤X^(1/5:ℝ):=by
    have Ks:(4:ℝ)^5≤X:=by
     have:(1024:ℝ)≤Ã 20:=by
      have nm:(2:ℝ)≤Ã 1:=by linarith[å (1:ℝ)]
      have:(2:ℝ)^20≤(Ã 1)^20:=Í (by norm_num) nm 20;rw[←ĕ]at this;norm_num at this;linarith
     linarith[fV ax.le]
    calc(4:ℝ)=((4:ℝ)^5)^(1/5:ℝ):=by rw[←Ñ,←û (by norm_num)];norm_num
    _≤X^(1/5:ℝ):=Ă (by norm_num) Ks (by norm_num)
   calc a0≤Real.log X:=h1
   _≤4*X^(1/4:ℝ):=by norm_num at h3;exact h3
   _≤X^(1/5:ℝ)*X^(1/4:ℝ):=Ð h4 (by positivity)
   _=X^(9/20:ℝ):=by rw[←æ ax];norm_num
  have gT:Ν (fun t:ℝ=>8*ź^2/t^2+8*Ρ^2*X^(-(108/100:ℝ))) (ĝ a0 bs):=by refine ContinuousOn.add (ib aA (Gs 2) fun t ht=>?_) aA;exact np 2 (î q_ ht.1).ne'
  have zV:∀t∈j',‖ű t‖^2≤8*ź^2/t^2+8*Ρ^2*X^(-(108/100:ℝ)):=by
   intro t ht;have h1:=og t ht;have h2:(2*ź/t+2*Ρ*X^(-(54/100:ℝ)))^2≤2*(2*ź/t)^2+2*(2*Ρ*X^(-(54/100:ℝ)))^2:=by nlinarith[ĥ (2*ź/t-2*Ρ*X^(-(54/100:ℝ)))]
   have ϵ:(X^(-(54/100:ℝ)))^2=X^(-(108/100:ℝ)):=by rw[←Ñ,←û ax.le];norm_num
   calc‖ű t‖^2≤(2*ź/t+2*Ρ*X^(-(54/100:ℝ)))^2:=Í (Ć _) h1 2
   _≤2*(2*ź/t)^2+2*(2*Ρ*X^(-(54/100:ℝ)))^2:=h2
   _=8*ź^2/t^2+8*Ρ^2*X^(-(108/100:ℝ)):=by simp only[ee,š,ϵ];ring
  have Eu:∫t in j',‖ű t‖^2≤∫t in ĝ a0 bs,(8*ź^2/t^2+8*Ρ^2*X^(-(108/100:ℝ))):=by
   calc∫t in j',‖ű t‖^2≤∫t in j',(8*ź^2/t^2+8*Ρ^2*X^(-(108/100:ℝ))):=ĭ FI (gT.integrableOn_Icc.mono_set n_) (gy.inter lS) zV
   _≤∫t in ĝ a0 bs,(8*ź^2/t^2+8*Ρ^2*X^(-(108/100:ℝ))):=ŉ gT.integrableOn_Icc (ú fun _=>by positivity) (ú n_)
  have Et:∫t in ĝ a0 bs,(8*ź^2/t^2+8*Ρ^2*X^(-(108/100:ℝ)))≤8*ź^2/a0+8*Ρ^2*X^(-(63/100:ℝ)):=by
   rw[Ť,←ų eB];have h1:li (fun t:ℝ=>8*ź^2/t^2) Û a0 bs:=(ib aA (Gs 2) fun t ht=>np 2 (î q_ ht.1).ne').intervalIntegrable_of_Icc eB;have h2:li (fun _:ℝ=>8*Ρ^2*X^(-(108/100:ℝ))) Û a0 bs:=sv;rw[y4 h1 h2,ga,Υ];have gw:∫t in a0..bs,8*ź^2/t^2≤8*ź^2/a0:=by
    have ψ:(fun t:ℝ=>8*ź^2/t^2)=fun t=>(8*ź^2)*(t^(-2:ℤ)):=by ext t;simp only[zpow_neg,zpow_two,ϝ,sq]
    rw[ψ,y2,integral_zpow (Or.inr ⟨by norm_num,fun h=>by rw[aV eB]at h;linarith[h.1]⟩)];have:(bs^(-2+1:ℤ)-a0^(-2+1:ℤ))/((-2:ℤ)+1:ℝ)=1/a0-1/bs:=by norm_num[zpow_neg_one];ring
    rw[this];have sg:0<bs:=by positivity
    rw[bj,b2];linarith[ag (show(0:ℝ)≤8*ź^2 by positivity) (d8 (by norm_num:(0:ℝ)≤1) sg.le)]
   have zy:(bs-a0)*(8*Ρ^2*X^(-(108/100:ℝ)))≤8*Ρ^2*X^(-(63/100:ℝ)):=by
    have kr:bs-a0≤bs:=by linarith
    have ϵ:bs*X^(-(108/100:ℝ))=X^(-(63/100:ℝ)):=by simp only[bs];rw[←æ ax];norm_num
    calc(bs-a0)*(8*Ρ^2*X^(-(108/100:ℝ)))≤bs*(8*Ρ^2*X^(-(108/100:ℝ))):=Ð kr (by positivity)
    _=8*Ρ^2*(bs*X^(-(108/100:ℝ))):=by ring
    _=8*Ρ^2*X^(-(63/100:ℝ)):=by rw[ϵ]
   linarith
  have Bb:1/a0≤1/Real.log X^(1/50:ℝ):=Ý (by positivity) (Ì (by linarith) (by norm_num));have xn:X^(-(63/100:ℝ))≤1/Real.log X^(1/50:ℝ):=by
   rw[Ŝ ax.le,←ř];refine Ý (by positivity) ?_;calc Real.log X^(1/50:ℝ)≤Real.log X:=ό (by linarith) (by norm_num)
   _≤bs:=eB|>fun _=>by
    have h3:=ez (1/4) (by norm_num);have h4:(4:ℝ)≤X^(1/5:ℝ):=by
     have Ks:(4:ℝ)^5≤X:=by
      have:(1024:ℝ)≤Ã 20:=by
       have nm:(2:ℝ)≤Ã 1:=by linarith[å (1:ℝ)]
       have:(2:ℝ)^20≤(Ã 1)^20:=Í (by norm_num) nm 20;rw[←ĕ]at this;norm_num at this;linarith
      linarith[fV ax.le]
     calc(4:ℝ)=((4:ℝ)^5)^(1/5:ℝ):=by rw[←Ñ,←û (by norm_num)];norm_num
     _≤X^(1/5:ℝ):=Ă (by norm_num) Ks (by norm_num)
    calc Real.log X≤4*X^(1/4:ℝ):=by norm_num at h3;exact h3
    _≤X^(1/5:ℝ)*X^(1/4:ℝ):=Ð h4 (by positivity)
    _=bs:=by simp only[bs];rw[←æ ax];norm_num
   _≤X^(63/100:ℝ):=Ì (by linarith) (by norm_num)
  have pv:8*ź^2/a0+8*Ρ^2*X^(-(63/100:ℝ))≤64*(ź^2+Ρ^2)/Real.log X^(1/50:ℝ):=by
   have h1:8*ź^2/a0≤8*ź^2/Real.log X^(1/50:ℝ):=by rw[ϝ,ϝ];exact Ç (by simpa[ř]using Bb) (by positivity)
   have h2:8*Ρ^2*X^(-(63/100:ℝ))≤8*Ρ^2/Real.log X^(1/50:ℝ):=by have:=Ç xn (show(0:ℝ)≤8*Ρ^2 by positivity);rwa[b2]at this
   have h3:8*ź^2/Real.log X^(1/50:ℝ)+8*Ρ^2/Real.log X^(1/50:ℝ)≤64*(ź^2+Ρ^2)/Real.log X^(1/50:ℝ):=by rw[←O5];exact Ò (by nlinarith) (by positivity)
   linarith
  exact(Eu.trans Et).trans pv
 have oj:∫t in g6,‖ű t‖^2≤8*Ρ^2*ź^4/Real.log X^(1/50:ℝ):=by
  have oi:∀t∈g6,‖ű t‖≤2*Ρ*ź^2*Real.log X^2*X^(-(9/40:ℝ)):=by
   intro t ht;have Dn:bs<t:=ht.2;have Do:t≤X/2:=Þ ht.1.1.2 ff;have Cv:1≤t:=Þ kW ht.1.1.1;have Fh:1≤bs:=aP (by linarith) (by positivity);calc
   ‖ű t‖≤∑a∈AS,(1/(a:ℝ))*∑d∈Ϭ,(1/(d:ℝ))*(2*Ρ*X^(-(9/40:ℝ))):=by
    refine(ď _ _).trans (È fun a ha=>?_);rw[Đ];have f5:(0:ℝ)<a:=by exact_mod_cast ay a ha
    have z':‖(a:ℂ)^(-(1+À*t))‖=1/(a:ℝ):=by rw[show(a:ℂ)=((a:ℝ):ℂ)from by push_cast;rfl,ē f5];simp[Ÿ,ř]
    rw[z'];refine Ç ((ď _ _).trans (È fun d hd=>?_)) (by positivity);rw[Đ,Đ];have iq:(0:ℝ)<d:=by exact_mod_cast gB d hd
    have IE:‖(d:ℂ)^(-(1+À*t))‖=1/(d:ℝ):=by rw[show(d:ℂ)=((d:ℝ):ℂ)from by push_cast;rfl,ē iq];simp[Ÿ,ř]
    have IF:‖(Ô d:ℂ)‖≤1:=by
     by_cases fn:Squarefree d;·rw[c7 fn];simp
     ·rw[cm fn];simp
    have uT:=rd a ha d hd;have o_:t≤(X/((a:ℝ)*(d:ℝ)))^2:=by
     have Ly:X≤(X^(99/100:ℝ))^2:=by
      rw[←Ñ,←û ax.le];conv_lhs=>rw[←İ X]
      exact Ì (by linarith) (by norm_num)
     have fn:(X^(99/100:ℝ))^2≤(X/((a:ℝ)*(d:ℝ)))^2:=Í (by positivity) uT 2;linarith
    have ly:=JN (X/((a:ℝ)*(d:ℝ))) t (Þ n9 uT) Cv o_;have Dd:É t/(X/((a:ℝ)*(d:ℝ)))+1/É t≤2*X^(-(9/40:ℝ)):=by
     have h1:É t/(X/((a:ℝ)*(d:ℝ)))≤X^(-(9/40:ℝ)):=by
      have GS:É t≤X^(1/2:ℝ):=by rw[ϲ];exact Ă (by linarith) (by linarith) (by norm_num)
      calc É t/(X/((a:ℝ)*(d:ℝ)))≤X^(1/2:ℝ)/X^(99/100:ℝ):=aU (by positivity) GS (bz ax _) uT
      _=X^(-(49/100:ℝ)):=by rw[←ba ax];norm_num
      _≤X^(-(9/40:ℝ)):=Ì (by linarith) (by norm_num)
     have h2:1/É t≤X^(-(9/40:ℝ)):=by
      have GS:X^(9/40:ℝ)≤É t:=by
       rw[ϲ];calc X^(9/40:ℝ)=bs^(1/2:ℝ):=by simp only[bs];rw[←û ax.le];norm_num
       _≤t^(1/2:ℝ):=Ă (by positivity) Dn.le (by norm_num)
      rw[Ŝ ax.le,←ř];exact Ý (by positivity) GS
     linarith
    rw[IE];have tT:‖(Ô d:ℂ)‖*(1/(d:ℝ))≤1/(d:ℝ):=vW (by positivity) IF;rw[←ed]at ly;calc _≤(1/(d:ℝ))*(Ρ*(É t/(X/((a:ℝ)*(d:ℝ)))+1/É t)):=Ė tT ly (Ć _) (by positivity)
    _≤(1/(d:ℝ))*(Ρ*(2*X^(-(9/40:ℝ)))):=Ç (Ç Dd yV.le) (by positivity)
    _=(1/(d:ℝ))*(2*Ρ*X^(-(9/40:ℝ))):=by ring
   _=(∑a∈AS,(1:ℝ)/(a:ℝ))*(∑d∈Ϭ,(1:ℝ)/(d:ℝ))*(2*Ρ*X^(-(9/40:ℝ))):=by have h1:∑d∈Ϭ,(1/(d:ℝ))*(2*Ρ*X^(-(9/40:ℝ)))=(∑d∈Ϭ,(1:ℝ)/(d:ℝ))*(2*Ρ*X^(-(9/40:ℝ))):=(ĸ _ _ _).symm;rw[h1,←ĸ];ring
   _≤(ź*Real.log X)*(ź*Real.log X)*(2*Ρ*X^(-(9/40:ℝ))):=by have p4:∑a∈AS,(1:ℝ)/(a:ℝ)≤ź*Real.log X:=(à (ϫ _ _) fun _ _ _=>by positivity).trans u4;exact Ð (Ė p4 BN (ā fun _ _=>by positivity) (by positivity)) (by positivity)
   _=2*Ρ*ź^2*Real.log X^2*X^(-(9/40:ℝ)):=by ring
  have s0:Û.real g6≤X^(9/25:ℝ):=by
   have χ:g6⊆⋃k∈eH,ĝ (k:ℝ) ((k:ℝ)+1):=by intro t ht;obtain⟨k,hk,nl,oM⟩:=kV t ht.1;exact gV hk ⟨nl,oM⟩
   have h1:Û g6≤∑k∈eH,Û (ĝ (k:ℝ) ((k:ℝ)+1)):=(O7 χ).trans (measure_biUnion_finset_le eH _);have h2:∑k∈eH,Û (ĝ (k:ℝ) ((k:ℝ)+1))=(eH.card:ENNReal):=by simp[Real.volume_Icc]
   rw[h2]at h1;calc Û.real g6=(Û g6).toReal:=rfl
   _≤((eH.card:ENNReal)).toReal:=ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h1
   _=(eH.card:ℝ):=by simp
   _≤X^(9/25:ℝ):=gz
  have FJ:Ĥ (fun t=>‖ű t‖^2) g6 Û:=(eC.norm.pow 2).continuousOn.integrableOn_Icc.mono_set (bl.trans aR);have uI:Û g6≠⊤:=ne_top_of_le_ne_top lc.ne (O7 (bl.trans aR));have rW:X^(9/25:ℝ)*(Real.log X^4*X^(-(9/20:ℝ)))≤2/Real.log X^(1/50:ℝ):=by
   have h1:X^(9/25:ℝ)*X^(-(9/20:ℝ))=X^(-(9/100:ℝ)):=by rw[←æ ax];norm_num
   have t3:Real.log X^4*Real.log X^(1/50:ℝ)≤X^(9/100:ℝ):=by
    have IQ:Real.log X^4*Real.log X^(1/50:ℝ)≤Real.log X^5:=by have:Real.log X^(1/50:ℝ)≤Real.log X:=ό (by linarith) (by norm_num);nlinarith[af bS.le 4]
    have La:=ez (1/100) (by norm_num);have JL:(100:ℝ)^5≤X^(4/100:ℝ):=by
     have vn:(100:ℝ)^5≤Ã 26:=by
      have PO:(100:ℝ)^5≤(2.5:ℝ)^26:=by norm_num
      have um:(2.5:ℝ)≤Ã 1:=by have:=ń (by norm_num:(0:ℝ)≤1) 4;norm_num[Ā,Ó]at this;linarith
      have hp:=Í (by norm_num) um 26;rw[←ĕ]at hp;norm_num at hp;linarith
     have B9:(26:ℝ)≤(4/100:ℝ)*Real.log X:=by
      have nm:(2:ℝ)≤Ã 1:=by linarith[å (1:ℝ)]
      have:(2:ℝ)^20≤(Ã 1)^20:=Í (by norm_num) nm 20;rw[←ĕ]at this;norm_num at this;linarith
     calc(100:ℝ)^5≤Ã 26:=vn
     _≤Ã ((4/100:ℝ)*Real.log X):=ï.2 B9
     _=X^(4/100:ℝ):=by rw[ê ax,ġ]
    calc Real.log X^4*Real.log X^(1/50:ℝ)≤Real.log X^5:=IQ
    _≤(100*X^(1/100:ℝ))^5:=Í bS.le (by norm_num at La;exact La) 5
    _=(100:ℝ)^5*X^(5/100:ℝ):=by rw[š];congr 1;rw[←Ñ,←û ax.le];norm_num
    _≤X^(4/100:ℝ)*X^(5/100:ℝ):=Ð JL (by positivity)
    _=X^(9/100:ℝ):=by rw[←æ ax];norm_num
   calc X^(9/25:ℝ)*(Real.log X^4*X^(-(9/20:ℝ)))=Real.log X^4*(X^(9/25:ℝ)*X^(-(9/20:ℝ))):=by ring
   _=Real.log X^4/X^(9/100:ℝ):=by rw[h1,Ŝ ax.le,←ϝ]
   _≤1/Real.log X^(1/50:ℝ):=by rw[ĵ (by positivity) (by positivity),ŀ];exact t3
   _≤2/Real.log X^(1/50:ℝ):=Ò (by norm_num) (by positivity)
  calc∫t in g6,‖ű t‖^2≤∫_t in g6,(2*Ρ*ź^2*Real.log X^2*X^(-(9/40:ℝ)))^2:=ĭ FJ (lh (hs:=uI)) (gy.inter dy) (fun t ht=>Í (Ć _) (oi t ht) 2)
  _=Û.real g6*(2*Ρ*ź^2*Real.log X^2*X^(-(9/40:ℝ)))^2:=by rw[b8,Υ]
  _≤X^(9/25:ℝ)*(4*Ρ^2*ź^4*(Real.log X^4*X^(-(9/20:ℝ)))):=by
   have ϵ:(X^(-(9/40:ℝ)))^2=X^(-(9/20:ℝ)):=by rw[←Ñ,←û ax.le];norm_num
   have ψ:(2*Ρ*ź^2*Real.log X^2*X^(-(9/40:ℝ)))^2=4*Ρ^2*ź^4*(Real.log X^4*X^(-(9/20:ℝ))):=by rw[š,š,š,š,ϵ];ring
   rw[ψ];exact Ð s0 (by positivity)
  _=4*Ρ^2*ź^4*(X^(9/25:ℝ)*(Real.log X^4*X^(-(9/20:ℝ)))):=by ring
  _≤4*Ρ^2*ź^4*(2/Real.log X^(1/50:ℝ)):=Ç rW (by positivity)
  _=8*Ρ^2*ź^4/Real.log X^(1/50:ℝ):=by ring
 have pW:∫t in Ϸ,‖F t‖^2≤C/Real.log X^(1/50:ℝ):=by
  have h1:∫t in Ϸ,‖F t‖^2≤3*(64*(ź^2+Ρ^2)/Real.log X^(1/50:ℝ)+8*Ρ^2*ź^4/Real.log X^(1/50:ℝ))+3*(2*C₂*ź/Real.log X^(1/50:ℝ))+3*(2*C₂*ź^3/Real.log X^(1/50:ℝ)):=by linarith[mK,of,oh,oj,pJ,si]
  calc∫t in Ϸ,‖F t‖^2≤_:=h1
  _=C/Real.log X^(1/50:ℝ):=by rw[F0];ring
 calc∫t in Ϸ,‖F t‖^2≤C/Real.log X^(1/50:ℝ):=pW
 _=C*(0+1)*(1/Real.log X^(1/50:ℝ)):=by ring
 _≤C*(T/(X/Ù)+1)*(1/Real.log X^(1/50:ℝ)):=by
  have CI:(3:ℝ)≤Ü:=Þ (Ž _ _) ar;have pN:0<Ù:=by linarith
  have Py:0≤T/(X/Ù):=by positivity
  exact Ð (Ç (by linarith) (by positivity)) (by positivity)
end
section
open Finset Real
open scoped BigOperators
def Cf:Prop:=∃c C:ℝ,0<c∧0<C∧∀(τ:ℝ)(N M:ℕ),3≤|τ|→2≤N→N≤M→M≤2*N→(N:ℝ)≤|τ|^2→‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖≤C*(N:ℝ)*Ã (-c*(Real.log (N:ℝ))^3/(Real.log |τ|)^2)
def p9:Prop:=∃c C:ℝ,0<c∧0<C∧∀(τ:ℝ)(N M:ℕ),3≤|τ|→2≤N→N≤M→M≤2*N→(N:ℝ)≤|τ|^(2/3:ℝ)→‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖≤C*(N:ℝ)*Ã (-c*(Real.log (N:ℝ))^3/(Real.log |τ|)^2)
def vv:Prop:=∃c C:ℝ,0<c∧0<C∧∀(τ:ℝ)(N M:ℕ),3≤|τ|→2≤N→N≤M→M≤2*N→|τ|^(2/3:ℝ)≤(N:ℝ)→(N:ℝ)≤|τ|^2→‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖≤C*(N:ℝ)*Ã (-c*(Real.log (N:ℝ))^3/(Real.log |τ|)^2)
lemma main_R28:p9→vv→Cf:=by
 rintro⟨c₁,la,ER,FZ,h1⟩⟨c₂,C₂,EQ,FY,h2⟩;refine⟨min c₁ c₂,max la C₂,lt_min ER EQ,lt_max_of_lt_left FZ,?_⟩;intro τ N M mD hN od j_ jb;have t0:0≤Real.log (N:ℝ):=ϳ (by exact_mod_cast(by omega:1≤N));have q1:0≤(Real.log (N:ℝ))^3/(Real.log |τ|)^2:=by positivity
 by_cases bL:(N:ℝ)≤|τ|^(2/3:ℝ)
 ·have hb:=h1 τ N M mD hN od j_ bL;have hC:la≤ max la C₂:=Ζ _ _;have cS:Ã (-c₁*(Real.log (N:ℝ))^3/(Real.log |τ|)^2)≤Ã (-min c₁ c₂*(Real.log (N:ℝ))^3/(Real.log |τ|)^2):=by apply ï.mpr;have Ae:min c₁ c₂≤c₁:=b3 _ _;have:-(c₁*((Real.log (N:ℝ))^3/(Real.log |τ|)^2))≤-(min c₁ c₂*((Real.log (N:ℝ))^3/(Real.log |τ|)^2)):=neg_le_neg (Ð Ae q1);linarith[show-c₁*(Real.log (N:ℝ))^3/(Real.log |τ|)^2=-(c₁*((Real.log (N:ℝ))^3/(Real.log |τ|)^2))by ring,show-min c₁ c₂*(Real.log (N:ℝ))^3/(Real.log |τ|)^2=-(min c₁ c₂*((Real.log (N:ℝ))^3/(Real.log |τ|)^2))by ring]
  exact hb.trans (Ė (Ð hC (ħ N)) cS (ß _).le (by positivity))
 ·push Not at bL;have hb:=h2 τ N M mD hN od j_ bL.le jb;have hC:C₂≤ max la C₂:=Ž _ _;have cS:Ã (-c₂*(Real.log (N:ℝ))^3/(Real.log |τ|)^2)≤Ã (-min c₁ c₂*(Real.log (N:ℝ))^3/(Real.log |τ|)^2):=by apply ï.mpr;have Ae:min c₁ c₂≤c₂:=bk _ _;have:-(c₂*((Real.log (N:ℝ))^3/(Real.log |τ|)^2))≤-(min c₁ c₂*((Real.log (N:ℝ))^3/(Real.log |τ|)^2)):=neg_le_neg (Ð Ae q1);linarith[show-c₂*(Real.log (N:ℝ))^3/(Real.log |τ|)^2=-(c₂*((Real.log (N:ℝ))^3/(Real.log |τ|)^2))by ring,show-min c₁ c₂*(Real.log (N:ℝ))^3/(Real.log |τ|)^2=-(min c₁ c₂*((Real.log (N:ℝ))^3/(Real.log |τ|)^2))by ring]
  exact hb.trans (Ė (Ð hC (ħ N)) cS (ß _).le (by positivity))
end
section
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
lemma gl(a':ℕ→ℝ)(ts:∀k:ℕ,a' k=(k:ℝ)*log (k:ℝ)-(k:ℝ))(k:ℕ)(hk:1≤k):a' k-a' (k-1)≤log (k:ℝ):=by
 rcases qc hk with rfl|CB;·simp[ts]
 ·have oK:(1:ℝ)≤(k-1:ℕ):=by exact_mod_cast(show 1≤k-1 by omega)
  have bE:(0:ℝ)<(k:ℝ):=by positivity
  have i4:(0:ℝ)<((k-1:ℕ):ℝ):=by positivity
  have as:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw[η (by omega:1≤k),Ţ]
  have dM:log ((k:ℝ)/((k-1:ℕ):ℝ))≤(k:ℝ)/((k-1:ℕ):ℝ)-1:=Ú (ϱ bE i4);have a7:((k-1:ℕ):ℝ)*log ((k:ℝ)/((k-1:ℕ):ℝ))≤1:=by
   have h1:=Ç dM i4.le;have h2:((k-1:ℕ):ℝ)*((k:ℝ)/((k-1:ℕ):ℝ)-1)=1:=by field_simp[i4.ne'];linarith[as]
   linarith
  rw[Ě bE.ne' i4.ne']at a7;simp only[ts];rw[as]at a7⊢;linarith
lemma gk(a':ℕ→ℝ)(ts:∀k:ℕ,a' k=(k:ℝ)*log (k:ℝ)-(k:ℝ))(k:ℕ)(hk:1≤k):log (k:ℝ)≤a' (k+1)-a' k:=by
 have bE:(0:ℝ)<(k:ℝ):=by positivity
 have i3:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
 have dM:log ((k:ℝ)/((k+1:ℕ):ℝ))≤(k:ℝ)/((k+1:ℕ):ℝ)-1:=Ú (ϱ bE i3);have a7:((k+1:ℕ):ℝ)*log ((k:ℝ)/((k+1:ℕ):ℝ))≤-1:=by
  have h1:=Ç dM i3.le;have h2:((k+1:ℕ):ℝ)*((k:ℝ)/((k+1:ℕ):ℝ)-1)=-1:=by field_simp[i3.ne'];push_cast;ring
  linarith
 rw[Ě bE.ne' i3.ne']at a7;simp only[ts];push_cast at a7⊢;linarith
lemma ic(N:ℕ)(hN:1≤N):(N:ℝ)*log (N:ℝ)-(N:ℝ)≤∑n∈Â 1 N,log (n:ℝ)∧∑n∈Â 1 N,log (n:ℝ)≤(N:ℝ)*log (N:ℝ)-(N:ℝ)+log (N:ℝ)+2:=by
 obtain⟨a',ts⟩:∃s:ℕ→ℝ,∀k:ℕ,s k=(k:ℝ)*log (k:ℝ)-(k:ℝ):=⟨_,fun _=>rfl⟩;have Ai:∑n∈Â 1 N,(a' n-a' (n-1))≤∑n∈Â 1 N,log (n:ℝ):=È fun k hk=>gl a' ts k (Ä.mp hk).1;have qX:∑n∈Â 1 N,log (n:ℝ)≤∑n∈Â 1 N,(a' (n+1)-a' n):=È fun k hk=>gk a' ts k (Ä.mp hk).1;have rH:∀M:ℕ,∑n∈Â 1 M,(a' n-a' (n-1))=a' M-a' 0:=by
  intro M;induction M with
  |zero=>simp
  |succ m ih=>
   have gA:Â 1 (m+1)=insert (m+1) (Â 1 m):=by ext k;simp only[Ä,ċ];omega
   rw[gA,Ċ (by simp only[Ä];omega),ih];simp only[ş];ring
 have rG:∀M:ℕ,∑n∈Â 1 M,(a' (n+1)-a' n)=a' (M+1)-a' 1:=by
  intro M;induction M with
  |zero=>simp
  |succ m ih=>
   have gA:Â 1 (m+1)=insert (m+1) (Â 1 m):=by ext k;simp only[Ä,ċ];omega
   rw[gA,Ċ (by simp only[Ä];omega),ih];ring
 have Dk:=rH N;have Dj:=rG N;have Oj:a' 0=0:=by simp[ts]
 have Oi:a' 1=-1:=by simp[ts]
 constructor;·rw[Dk,Oj,es]at Ai;rw[←ts];exact Ai
 ·rw[Dj,Oi]at qX;have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
  have r7:log ((N:ℝ)+1)-log (N:ℝ)≤1/(N:ℝ):=by
   rw[←Ě (by positivity) Ĝ.ne'];have:=Ú (ϱ (by positivity:(0:ℝ)<(N:ℝ)+1) Ĝ);have jx:((N:ℝ)+1)/(N:ℝ)-1=1/(N:ℝ):=by field_simp[Ĝ.ne'];ring
   linarith
  have J0:(N:ℝ)*(log ((N:ℝ)+1)-log (N:ℝ))≤1:=by have:=Ç r7 Ĝ.le;rwa[lb Ĝ.ne']at this
  have PQ:(1:ℝ)/(N:ℝ)≤1:=by rw[d9 Ĝ];exact_mod_cast hN
  simp only[ts]at qX;push_cast at qX;nlinarith
lemma be(N:ℕ):∑n∈Â 1 N,log (n:ℝ)=∑d∈Â 1 N,Λ d*((N/d:ℕ):ℝ):=by
 have h1:∑n∈Â 1 N,log (n:ℝ)=∑n∈Â 1 N,∑d∈Â 1 N,if d∣n then Λ d else 0:=by
  refine Å rfl fun n hn=>?_;have Ň:0<n:=(Ä.mp hn).1;have tR:n≤N:=(Ä.mp hn).2;rw[←v_,←Ŀ];refine Å ?_ fun _ _=>rfl;ext d;simp only[Nat.mem_divisors,Á,Ä];constructor;·rintro⟨EK,-⟩;exact⟨⟨Nat.pos_of_dvd_of_pos EK Ň,Þ (bd Ň EK) tR⟩,EK⟩
  ·rintro⟨-,EK⟩;exact⟨EK,Ň.ne'⟩
 rw[h1,ÿ];refine Å rfl fun d hd=>?_;rw[←Ŀ,ù,Ħ,ġ];congr 1;norm_cast;have ct:0<d:=(Ä.mp hd).1;have ϥ:((Â 1 N).filter (fun n=>d∣n)).card=N/d:=by
  have pG:((Â 1 N).filter (fun n=>d∣n))=(Â 1 (N/d)).image (fun k=>d*k):=by
   ext n;simp only[Á,Ä,Ö];constructor
   ·rintro⟨⟨iW,Nd⟩,k,rfl⟩;refine⟨k,⟨?_,?_⟩,rfl⟩;·by_contra CC;push Not at CC;interval_cases k;simp at iW
    ·exact(dp ct).mpr (by rw[ġ];exact Nd)
   ·rintro⟨k,⟨oK,Ej⟩,rfl⟩;exact⟨⟨a4 ct oK,by rw[ġ];exact(dp ct).mp Ej⟩,ks d k⟩
  rw[pG,card_image_of_injective _ (mul_right_injective₀ ct.ne'),Ŏ];exact ş (N/d) 1
 exact ϥ
lemma c'(N:ℕ)(hN:1≤N):|∑d∈Â 1 N,Λ d/(d:ℝ)-log (N:ℝ)|≤12:=by
 have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
 have g3:=be N;have q8:=ic N hN;have Io:∑d∈Â 1 N,Λ d≤(log 4+4)*(N:ℝ):=by
  have u8:∑d∈Â 1 N,Λ d=lq (N:ℝ):=by rw[lq,v6];refine Å ?_ fun _ _=>rfl;ext d;simp only[Ä,ğ];omega
  rw[u8];exact Pa Ĝ.le
 have D':log 4≤2:=by
  have h4:(4:ℝ)=(2:ℝ)^2:=by norm_num
  rw[h4,ϸ];push_cast;have h2:log 2≤1:=by have:=Ú (by norm_num:(0:ℝ)<2);linarith
  linarith
 have o5:∑d∈Â 1 N,Λ d*((N/d:ℕ):ℝ)≤(N:ℝ)*∑d∈Â 1 N,Λ d/(d:ℝ):=by
  rw[Ï];refine È fun d hd=>?_;have ct:(0:ℝ)<(d:ℝ):=by have:=(Ä.mp hd).1;positivity
  have w9:((N/d:ℕ):ℝ)≤(N:ℝ)/(d:ℝ):=by rw[ě ct];exact_mod_cast eg N d
  have HH:0≤Λ d:=ő;calc Λ d*((N/d:ℕ):ℝ)≤Λ d*((N:ℝ)/(d:ℝ)):=Ç w9 HH
  _=(N:ℝ)*(Λ d/(d:ℝ)):=by ring
 have pr:(N:ℝ)*∑d∈Â 1 N,Λ d/(d:ℝ)-∑d∈Â 1 N,Λ d≤∑d∈Â 1 N,Λ d*((N/d:ℕ):ℝ):=by
  rw[Ï,←Ę];refine È fun d hd=>?_;have ct:(0:ℝ)<(d:ℝ):=by have:=(Ä.mp hd).1;positivity
  have w_:(N:ℝ)/(d:ℝ)-1≤((N/d:ℕ):ℝ):=by
   have h1:N<(N/d+1)*d:=by have:=ζ N d;have r5:N%d<d:=cz N (Ä.mp hd).1;nlinarith
   have h2:(N:ℝ)<(((N/d:ℕ):ℝ)+1)*(d:ℝ):=by exact_mod_cast h1
   have h3:(N:ℝ)/(d:ℝ)<((N/d:ℕ):ℝ)+1:=(LZ ct).mpr h2;linarith
  have HH:0≤Λ d:=ő;calc(N:ℝ)*(Λ d/(d:ℝ))-Λ d=Λ d*((N:ℝ)/(d:ℝ)-1):=by ring
  _≤Λ d*((N/d:ℕ):ℝ):=Ç w_ HH
 have kL:log (N:ℝ)≤(N:ℝ):=by have:=Ú Ĝ;linarith
 have h1:(N:ℝ)*log (N:ℝ)-(N:ℝ)≤(N:ℝ)*∑d∈Â 1 N,Λ d/(d:ℝ):=by linarith[q8.1,g3,o5]
 have h2:(N:ℝ)*∑d∈Â 1 N,Λ d/(d:ℝ)≤(N:ℝ)*log (N:ℝ)+10*(N:ℝ):=by
  have OM:(2:ℝ)≤2*(N:ℝ):=by
   have:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
   linarith
  nlinarith[q8.2,g3,pr,Io,D',kL,OM]
 rw[bG];constructor
 ·have:(N:ℝ)*(-12)≤(N:ℝ)*(∑d∈Â 1 N,Λ d/(d:ℝ)-log (N:ℝ)):=by nlinarith
  exact vX this Ĝ
 ·have:(N:ℝ)*(∑d∈Â 1 N,Λ d/(d:ℝ)-log (N:ℝ))≤(N:ℝ)*12:=by nlinarith
  exact vX this Ĝ
lemma bB(N:ℕ):∑d∈(Â 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤40:=by
 have AU:(Â 1 N).filter (fun d=>¬d.Prime)⊆(Æ (N+1)).biUnion fun k=>(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime):=by intro d hd;simp only[Á,Ä]at hd;simp only[ð,á,Á,ô];refine⟨P1 2 d,?_,⟨Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) d⟩,hd.2⟩;have iJ:P1 2 d<d:=Nat.log_lt_self 2 (by omega);omega
 have df:bI (Æ (N+1):oQ ℕ) fun k=>(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime):=by
  intro a _ b _ gd;change Ϯ _ _;rw[į];intro d NQ yL;simp only[Á,ô]at NQ yL;rcases jF gd with iJ|iJ;·have:2^(a+1)≤2^b:=aG (by norm_num) iJ;omega
  ·have:2^(b+1)≤2^a:=aG (by norm_num) iJ;omega
 have h1:∑d∈(Â 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤∑k∈Æ (N+1),∑d∈(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ):=by rw[←ao df];exact à AU fun d _ _=>d8 ő (ħ d)
 have dG:∀k:ℕ,∑d∈(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤2*É 2*((k+1:ℝ)*(É 2)⁻¹^k):=by
  intro k;have kC:(0:ℝ)<((2^k:ℕ):ℝ):=by positivity
  have wN:∑d∈(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤(∑d∈(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d)/((2^k:ℕ):ℝ):=by rw[Ξ];refine È fun d hd=>?_;have EP:2^k≤d:=(ô.mp (Á.mp hd).1).1;exact ë ő kC (by exact_mod_cast EP)
  have tg:∑d∈(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d≤lq ((2^(k+1):ℕ):ℝ)-O9 ((2^(k+1):ℕ):ℝ):=by rw[O',v6];refine à ?_ fun _ _ _=>ő;intro d hd;simp only[Á,ô,ğ]at hd⊢;have PL:0<2^k:=Nat.two_pow_pos k;exact⟨⟨by omega,le_of_lt hd.1.2⟩,hd.2⟩
  have aO:=O_ (x:=((2^(k+1):ℕ):ℝ)) (by have:1≤2^(k+1):=Nat.one_le_pow _ _ (by norm_num);exact_mod_cast this);have qT:log 2≤1:=by have:=Ú (by norm_num:(0:ℝ)<2);linarith
  have lz:∀j:ℕ,É ((2:ℝ)^j)=(É 2)^j:=by intro j;induction j with|zero=>simp|succ m ih=>rw[b1,sqrt_mul (by positivity),ih,b1]
  have rM:É ((2^(k+1):ℕ):ℝ)=É 2*(É 2)^k:=by rw[a9,Α,jX,sqrt_mul (by norm_num),lz]
  have DM:((2^k:ℕ):ℝ)=(É 2)^k*(É 2)^k:=by rw[←š,ϣ (by norm_num)];norm_cast
  have nS:log ((2^(k+1):ℕ):ℝ)≤(k+1:ℝ):=by rw[a9,Α,ϸ];push_cast;nlinarith
  have kH:2*É ((2^(k+1):ℕ):ℝ)*log ((2^(k+1):ℕ):ℝ)≤2*É 2*(É 2)^k*(k+1:ℝ):=by
   rw[rM];have K1:0≤2*(É 2*(É 2)^k):=by positivity
   nlinarith
  calc∑d∈(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤(2*É ((2^(k+1):ℕ):ℝ)*log ((2^(k+1):ℕ):ℝ))/((2^k:ℕ):ℝ):=by exact Þ wN (Ò (Þ tg aO) kC.le)
  _≤(2*É 2*(É 2)^k*(k+1:ℝ))/((2^k:ℕ):ℝ):=Ò kH kC.le
  _=2*É 2*((k+1:ℝ)*(É 2)⁻¹^k):=by
   rw[DM,O2];have tr:(É 2)^k≠0:=by positivity
   field_simp[tr]
 set r:ℝ:=(É 2)⁻¹;have H':(7:ℝ)/5<É 2:=(lt_sqrt (by norm_num)).mpr (by norm_num);have H_:É 2<(3:ℝ)/2:=(sqrt_lt' (by norm_num)).mpr (by norm_num);have gt:0<r:=by positivity
 have yv:r<5/7:=by rw[show r=(É 2)⁻¹from rfl,inv_lt_comm₀ (by positivity) (by norm_num)];linarith
 have Hv:(2:ℝ)/7<1-r:=by linarith
 have k4:0<1-r:=by linarith
 have Av:∀M:ℕ,(1-r)*∑k∈Æ M,((k+1:ℝ)*r^k)=(∑k∈Æ M,r^k)-(M:ℝ)*r^M:=by intro M;induction M with|zero=>simp|succ m ih=>rw[Ā,Ā,dx,ih];push_cast;rw[b1];ring
 have Ay:∀M:ℕ,(1-r)*∑k∈Æ M,r^k=1-r^M:=by intro M;induction M with|zero=>simp|succ m ih=>rw[Ā,dx,ih,b1];ring
 have i5:∑k∈Æ (N+1),((k+1:ℝ)*r^k)≤1/(1-r)^2:=by
  rw[ě (Ş k4 2)];have hA:(1-r)*∑k∈Æ (N+1),((k+1:ℝ)*r^k)≤∑k∈Æ (N+1),r^k:=by
   rw[Av];have:(0:ℝ)≤((N+1:ℕ):ℝ)*r^(N+1):=by positivity
   linarith
  have hB:(1-r)*∑k∈Æ (N+1),r^k≤1:=by
   rw[Ay];have:(0:ℝ)≤r^(N+1):=by positivity
   linarith
  have a7:=Ç hA k4.le;calc(∑k∈Æ (N+1),((k+1:ℝ)*r^k))*(1-r)^2=(1-r)*((1-r)*∑k∈Æ (N+1),((k+1:ℝ)*r^k)):=by ring
  _≤(1-r)*∑k∈Æ (N+1),r^k:=a7
  _≤1:=hB
 have rJ:∑k∈Æ (N+1),∑d∈(ó (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤2*É 2*(1/(1-r)^2):=by
  calc _≤∑k∈Æ (N+1),(2*É 2*((k+1:ℝ)*r^k)):=È fun k _=>dG k
  _=2*É 2*∑k∈Æ (N+1),((k+1:ℝ)*r^k):=by rw[Ï]
  _≤2*É 2*(1/(1-r)^2):=Ç i5 (by positivity)
 have pv:2*É 2*(1/(1-r)^2)≤40:=by
  have fn:(4:ℝ)/49≤(1-r)^2:=by nlinarith
  have gw:1/(1-r)^2≤49/4:=by rw[Č (Ş k4 2)];nlinarith
  nlinarith
 exact Þ (Þ h1 rJ) pv
lemma f2(N:ℕ)(hN:1≤N):|∑p∈(Â 1 N).filter ŋ,log (p:ℝ)/(p:ℝ)-log (N:ℝ)|≤52:=by
 have Ϻ:∑d∈Â 1 N,Λ d/(d:ℝ)=(∑p∈(Â 1 N).filter ŋ,log (p:ℝ)/(p:ℝ))+(∑d∈(Â 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)):=by rw[←sum_filter_add_sum_filter_not (Â 1 N) ŋ (fun d=>Λ d/(d:ℝ))];congr 1;refine Å rfl fun p hp=>?_;rw[v' (Á.mp hp).2]
 have h1:=c' N hN;have h2:=bB N;have h3:0≤∑d∈(Â 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ):=ā fun d _=>d8 ő (ħ d);rw[Ϻ]at h1;rw[bG]at h1⊢;constructor<;>linarith
lemma d3{a b:ℕ}(ha:2≤a)(gd:a≤b):|∑p∈(Î a b).filter ŋ,(1:ℝ)/(p:ℝ)-log (log (b:ℝ)/log (a:ℝ))|≤160/log (a:ℝ):=by
 have Ϧ:(0:ℝ)<(a:ℝ):=by positivity
 have a2:0<log (a:ℝ):=Ź (by exact_mod_cast(by omega:1<a));rcases qc gd with rfl|iJ;·simp[div_self a2.ne'];positivity
 let A:ℕ→ℝ:=fun n=>∑p∈(Â 1 n).filter ŋ,log (p:ℝ)/(p:ℝ);let R:ℕ→ℝ:=fun n=>A n-log (n:ℝ);have hR:∀n:ℕ,1≤n→|R n|≤52:=fun n hn=>f2 n hn;have aO:∀n:ℕ,2≤n→(if n.Prime then(1:ℝ)/(n:ℝ)else 0)=(A n-A (n-1))/log (n:ℝ):=by
  intro n hn;have tZ:log (n:ℝ)≠0:=(Ź (by exact_mod_cast(by omega:1<n))).ne';have gA:Â 1 n=insert n (Â 1 (n-1)):=by ext k;simp only[Ä,ċ];omega
  have mP:n∉Â 1 (n-1):=by simp only[Ä];omega
  have B0:A n-A (n-1)=if n.Prime then log (n:ℝ)/(n:ℝ)else 0:=by
   simp only[A,gA];by_cases hp:n.Prime
   ·rw[Mk,Η hp,Ċ];·simp[hp]
    ·intro h;exact mP (Á.mp h).1
   ·rw[Mk,Ŧ hp];simp[hp]
  rw[B0];split_ifs with hp;·field_simp[tZ]
  ·simp
 have Ϙ:∑p∈(Î a b).filter ŋ,(1:ℝ)/(p:ℝ)=∑n∈Â (a+1) b,(A n-A (n-1))/log (n:ℝ):=by
  rw[Ŀ];have J6:Î a b=Â (a+1) b:=by ext k;simp only[ğ,Ä];omega
  rw[J6];refine Å rfl fun n hn=>?_;exact aO n (by have:=(Ä.mp hn).1;omega)
 have sc:∀m:ℕ,∑n∈Â (a+1) (a+1+m),(A n-A (n-1))/log (n:ℝ)=A (a+1+m)/log ((a+1+m:ℕ):ℝ)-A a/log ((a+1:ℕ):ℝ)+∑n∈Â (a+1) (a+m),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  intro m;induction m with
  |zero=>
   simp only[eu,Icc_self,gZ,ş];have pU:Â (a+1) a=∅:=by ext k;simp only[Ä,vJ,Gr];omega
   rw[pU,ĳ,eu];ring
  |succ m ih=>
   have h1:Â (a+1) (a+1+(m+1))=insert (a+1+(m+1)) (Â (a+1) (a+1+m)):=by ext k;simp only[Ä,ċ];omega
   have h2:Â (a+1) (a+(m+1))=insert (a+1+m) (Â (a+1) (a+m)):=by ext k;simp only[Ä,ċ];omega
   rw[h1,Ċ (by simp only[Ä];omega),ih];rw[h2,Ċ (by simp only[Ä];omega)];have Du:a+1+(m+1)-1=a+1+m:=by omega
   have n7:a+1+m+1=a+1+(m+1):=by omega
   rw[Du,n7];ring
 have kR:∑n∈Â (a+1) b,(A n-A (n-1))/log (n:ℝ)=A b/log (b:ℝ)-A a/log ((a+1:ℕ):ℝ)+∑n∈Â (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  have hm:=sc (b-(a+1));have EZ:a+1+(b-(a+1))=b:=by omega
  have uB:a+(b-(a+1))=b-1:=by omega
  rwa[EZ,uB]at hm
 have ve:∀n,A n=log (n:ℝ)+R n:=fun n=>by simp[R]
 have gS:0<log (b:ℝ):=Ź (by exact_mod_cast(by omega:1<b));have bh:0<log ((a+1:ℕ):ℝ):=Ź (by exact_mod_cast(by omega:1<a+1));have l3:∀n∈Â (a+1) (b-1),0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
  intro n hn;have l7:2≤n:=by have:=(Ä.mp hn).1;omega
  have Nj:0<log (n:ℝ):=Ź (by exact_mod_cast(by omega:1<n));have bL:log (n:ℝ)≤log ((n+1:ℕ):ℝ):=ç (by positivity) (by exact_mod_cast(by omega:n≤n+1));exact cU.mpr (Ý Nj bL)
 have mI:∀m:ℕ,∑n∈Â (a+1) (a+m),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1/log ((a+1:ℕ):ℝ)-1/log ((a+1+m:ℕ):ℝ):=by
  intro m;induction m with
  |zero=>
   have:Â (a+1) (a+0)=∅:=by ext k;simp only[Ä,vJ,Gr];omega
   rw[this,ĳ];simp
  |succ m ih=>
   have h2:Â (a+1) (a+(m+1))=insert (a+1+m) (Â (a+1) (a+m)):=by ext k;simp only[Ä,ċ];omega
   rw[h2,Ċ (by simp only[Ä];omega),ih];have n7:a+1+m+1=a+1+(m+1):=by omega
   rw[n7];ring
 have nD:∑n∈Â (a+1) (b-1),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ):=by
  have hm:=mI (b-(a+1));have EZ:a+1+(b-(a+1))=b:=by omega
  have uB:a+(b-(a+1))=b-1:=by omega
  rwa[EZ,uB]at hm
 have nC:∀m:ℕ,∑n∈Â (a+1) (a+m),(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))=log (log ((a+1+m:ℕ):ℝ))-log (log ((a+1:ℕ):ℝ)):=by
  intro m;induction m with
  |zero=>
   have:Â (a+1) (a+0)=∅:=by ext k;simp only[Ä,vJ,Gr];omega
   rw[this,ĳ];simp
  |succ m ih=>
   have h2:Â (a+1) (a+(m+1))=insert (a+1+m) (Â (a+1) (a+m)):=by ext k;simp only[Ä,ċ];omega
   rw[h2,Ċ (by simp only[Ä];omega),ih];have n7:a+1+m+1=a+1+(m+1):=by omega
   rw[n7];ring
 have wh:∑n∈Â (a+1) (b-1),(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))=log (log (b:ℝ))-log (log ((a+1:ℕ):ℝ)):=by
  have hm:=nC (b-(a+1));have EZ:a+1+(b-(a+1))=b:=by omega
  have uB:a+(b-(a+1))=b-1:=by omega
  rwa[EZ,uB]at hm
 have rF:∀n∈Â (a+1) (b-1),|log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))|≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
  intro n hn;have l7:2≤n:=by have:=(Ä.mp hn).1;omega
  have dN:0<log (n:ℝ):=Ź (by exact_mod_cast(by omega:1<n));have de:0<log ((n+1:ℕ):ℝ):=Ź (by exact_mod_cast(by omega:1<n+1));have Ak:log (n:ℝ)≤log ((n+1:ℕ):ℝ):=ç (by positivity) (by exact_mod_cast(by omega:n≤n+1));have Ai:1-log (n:ℝ)/log ((n+1:ℕ):ℝ)≤log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)):=by rw[←Ě de.ne' dN.ne'];have h1:=Ú (ϱ dN de);rw[Ě dN.ne' de.ne']at h1;rw[Ě de.ne' dN.ne'];linarith
  have qX:log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))≤log ((n+1:ℕ):ℝ)/log (n:ℝ)-1:=by rw[←Ě de.ne' dN.ne'];exact Ú (ϱ de dN)
  have BE:log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1-log (n:ℝ)/log ((n+1:ℕ):ℝ):=by field_simp[dN.ne',de.ne']
  have EB:log ((n+1:ℕ):ℝ)-log (n:ℝ)≤1:=by
   rw[←Ě (by positivity:((n+1:ℕ):ℝ)≠0) (by positivity:(n:ℝ)≠0)];have h1:=Ú (ϱ (by positivity:(0:ℝ)<((n+1:ℕ):ℝ)) (by positivity:(0:ℝ)<(n:ℝ)));have h2:((n+1:ℕ):ℝ)/(n:ℝ)-1≤1:=by rw[CL,Č (by positivity:(0:ℝ)<(n:ℝ))];push_cast;linarith[show(2:ℝ)≤(n:ℝ)by exact_mod_cast l7]
   linarith
  have yK:(log ((n+1:ℕ):ℝ)/log (n:ℝ)-1)-(1-log (n:ℝ)/log ((n+1:ℕ):ℝ))≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
   have Jb:(log ((n+1:ℕ):ℝ)/log (n:ℝ)-1)-(1-log (n:ℝ)/log ((n+1:ℕ):ℝ))=(log ((n+1:ℕ):ℝ)-log (n:ℝ))*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by field_simp[dN.ne',de.ne']
   rw[Jb];have GW:0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=cU.mpr (Ý dN Ak);nlinarith
  rw[BE,bG];constructor<;>linarith
 have jR:log ((a+1:ℕ):ℝ)-log (a:ℝ)≤1:=by
  rw[←Ě (by positivity:((a+1:ℕ):ℝ)≠0) Ϧ.ne'];have h1:=Ú (ϱ (by positivity:(0:ℝ)<((a+1:ℕ):ℝ)) Ϧ);have h2:((a+1:ℕ):ℝ)/(a:ℝ)-1≤1:=by rw[CL,Č Ϧ];push_cast;linarith[show(2:ℝ)≤(a:ℝ)by exact_mod_cast ha]
  linarith
 have yF:0≤log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))∧log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))≤1/log (a:ℝ):=by
  have bL:log (a:ℝ)≤log ((a+1:ℕ):ℝ):=ç Ϧ (by exact_mod_cast(by omega:a≤a+1));constructor;·exact cU.mpr (ç a2 bL)
  ·rw[←Ě bh.ne' a2.ne'];have h1:=Ú (ϱ bh a2);have h2:log ((a+1:ℕ):ℝ)/log (a:ℝ)-1=(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log (a:ℝ):=by field_simp[a2.ne']
   rw[h2]at h1;exact Þ h1 (Ò jR a2.le)
 have yN:0≤1-log (a:ℝ)/log ((a+1:ℕ):ℝ)∧1-log (a:ℝ)/log ((a+1:ℕ):ℝ)≤1/log (a:ℝ):=by
  have bL:log (a:ℝ)≤log ((a+1:ℕ):ℝ):=ç Ϧ (by exact_mod_cast(by omega:a≤a+1));constructor;·rw[cU,d9 bh];exact bL
  ·have h1:1-log (a:ℝ)/log ((a+1:ℕ):ℝ)=(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log ((a+1:ℕ):ℝ):=by field_simp[bh.ne']
   rw[h1];calc(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log ((a+1:ℕ):ℝ)≤1/log ((a+1:ℕ):ℝ):=Ò jR bh.le
   _≤1/log (a:ℝ):=Ý a2 bL
 have kK:log (log (b:ℝ)/log (a:ℝ))=log (log (b:ℝ))-log (log (a:ℝ)):=Ě gS.ne' a2.ne';rw[Ϙ,kR,kK];have i6:A b/log (b:ℝ)-A a/log ((a+1:ℕ):ℝ)+(∑n∈Â (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))-(log (log (b:ℝ))-log (log (a:ℝ)))=(R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Â (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))))+∑n∈Â (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))):=by
  have pa:∑n∈Â (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=(∑n∈Â (a+1) (b-1),log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+(∑n∈Â (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))):=by rw[←ü];refine Å rfl fun n _=>?_;rw[ve n];ring
  rw[pa,Ę,wh,ve b,ve a];have NX:(log (b:ℝ)+R b)/log (b:ℝ)=1+R b/log (b:ℝ):=by field_simp[gS.ne']
  have NZ:(log (a:ℝ)+R a)/log ((a+1:ℕ):ℝ)=log (a:ℝ)/log ((a+1:ℕ):ℝ)+R a/log ((a+1:ℕ):ℝ):=by ring
  rw[NX,NZ];ring
 rw[i6];have G2:1/log (b:ℝ)≤1/log (a:ℝ):=Ý a2 (ç Ϧ (by exact_mod_cast gd));have yH:1/log ((a+1:ℕ):ℝ)≤1/log (a:ℝ):=Ý a2 (ç Ϧ (by exact_mod_cast(by omega:a≤a+1)));have uL:|∑n∈Â (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|≤52/log (a:ℝ):=by
  calc _≤∑n∈Â (a+1) (b-1),|R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|:=eM _ _
  _≤∑n∈Â (a+1) (b-1),52*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by refine È fun n hn=>?_;rw[gf,ĩ (l3 n hn)];exact Ð (hR n (by have:=(Ä.mp hn).1;omega)) (l3 n hn)
  _=52*(1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ)):=by rw[←Ï,nD]
  _≤52/log (a:ℝ):=by
   have:0≤1/log (b:ℝ):=by positivity
   linarith[show 52*(1/log ((a+1:ℕ):ℝ))≤52*(1/log (a:ℝ))by linarith,show 52*(1/log (a:ℝ))=52/log (a:ℝ)by ring]
 have Cw:|∑n∈Â (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))))|≤1/log (a:ℝ):=by
  calc _≤∑n∈Â (a+1) (b-1),|log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))|:=eM _ _
  _≤∑n∈Â (a+1) (b-1),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=È rF
  _=1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ):=nD
  _≤1/log (a:ℝ):=by
   have:0≤1/log (b:ℝ):=by positivity
   linarith
 have Pz:|R b/log (b:ℝ)|≤52/log (a:ℝ):=by
  rw[jY,Ŭ gS];calc|R b|/log (b:ℝ)≤52/log (b:ℝ):=Ò (hR b (by omega)) gS.le
  _≤52/log (a:ℝ):=by
   have:52/log (b:ℝ)=52*(1/log (b:ℝ)):=by ring
   have:52/log (a:ℝ)=52*(1/log (a:ℝ)):=by ring
   linarith
 have PA:|R a/log ((a+1:ℕ):ℝ)|≤52/log (a:ℝ):=by
  rw[jY,Ŭ bh];calc|R a|/log ((a+1:ℕ):ℝ)≤52/log ((a+1:ℕ):ℝ):=Ò (hR a (by omega)) bh.le
  _≤52/log (a:ℝ):=by
   have:52/log ((a+1:ℕ):ℝ)=52*(1/log ((a+1:ℕ):ℝ)):=by ring
   have:52/log (a:ℝ)=52*(1/log (a:ℝ)):=by ring
   linarith
 have tU:|(1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ)))|≤1/log (a:ℝ):=by rw[bG];constructor<;>linarith[yN.1,yN.2,yF.1,yF.2]
 have yp:=lg ((R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Â (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))))) (∑n∈Â (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))));have s4:=lg (R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Â (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))) ((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))));have yo:=lg (R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)) (∑n∈Â (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)));have yn:=abs_sub (R b/log (b:ℝ)) (R a/log ((a+1:ℕ):ℝ));have OT:52/log (a:ℝ)+52/log (a:ℝ)+52/log (a:ℝ)+1/log (a:ℝ)+1/log (a:ℝ)≤160/log (a:ℝ):=by
  have:0≤(log (a:ℝ))⁻¹:=by positivity
  ring_nf;linarith
 linarith
lemma f0(N:ℕ)(hN:3≤N):∑p∈(Â 1 N).filter ŋ,(1:ℝ)/(p:ℝ)≤log (log (N:ℝ))+400:=by
 have Ϻ:(Â 1 N).filter ŋ=insert 2 ((Î 2 N).filter ŋ):=by
  ext p;simp only[Á,Ä,ċ,ğ];constructor
  ·rintro⟨⟨lB,It⟩,hp⟩;rcases qc hp.two_le with rfl|lE;·left;rfl
   ·right;exact⟨⟨lE,It⟩,hp⟩
  ·rintro(rfl|⟨⟨lE,It⟩,hp⟩);·exact⟨⟨by omega,by omega⟩,Nat.prime_two⟩
   ·exact⟨⟨by omega,It⟩,hp⟩
 rw[Ϻ,Ċ (by simp)];have hm:=d3 (a:=2) (b:=N) b4 (by omega);rw[bG]at hm;have fa:0<log (2:ℝ):=Ź (by norm_num);have Ec:(1:ℝ)/2≤log (2:ℝ):=by have h:=Ú (by norm_num:(0:ℝ)<(1:ℝ)/2);rw[Ě (by norm_num) (by norm_num),ef,er]at h;linarith
 have Eb:log (2:ℝ)≤1:=by have:=Ú (by norm_num:(0:ℝ)<2);linarith
 have cc:0<log (N:ℝ):=Ź (by exact_mod_cast(by omega:1<N));have IN:-log (log (2:ℝ))≤1:=by
  have:=Ú (ϱ one_pos fa);rw[Ě PZ fa.ne',ef,er]at this;have gw:1/log (2:ℝ)≤2:=by rw[Č fa];linarith
  linarith
 have w':160/log (2:ℝ)≤320:=by rw[Č fa];linarith
 have kK:log (log (N:ℝ)/log (2:ℝ))=log (log (N:ℝ))-log (log (2:ℝ)):=Ě cc.ne' fa.ne';push_cast at hm⊢;linarith[hm.2,kK,IN,w']
lemma ix(r m:ℕ)(hr:1≤r):∑k∈Æ (m+1),((-1:ℝ)^k*(Nat.choose r k:ℝ))=(-1:ℝ)^m*(Nat.choose (r-1) m:ℝ):=by
 induction m with
 |zero=>simp
 |succ m ih=>
  rw[Ā,ih];have wx:Nat.choose r (m+1)=Nat.choose (r-1) m+Nat.choose (r-1) (m+1):=by
   have:r=(r-1)+1:=by omega
   conv_lhs=>rw[this]
   rw[Nat.choose_succ_succ,qe]
  rw[wx,ţ,b1];ring
lemma aX{α:Type*}[P7 α](S:Ĉ α)(f:α→ℝ)(hf:∀x∈S,0≤f x)(k:ℕ):∑A∈S.powersetCard k,(∏x∈A,f x)≤(∑x∈S,f x)^k/(Ó k:ℝ):=by
 rw[ě (by positivity:(0:ℝ)<(Ó k:ℝ))];induction k with
 |zero=>simp
 |succ k ih=>
  have dG:((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)≤(∑x∈S,f x)*∑B∈S.powersetCard k,(∏x∈B,f x):=by
   have h1:((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)=∑A∈S.powersetCard (k+1),∑x∈A,f x*∏y∈A.erase x,f y:=by rw[Ï];refine Å rfl fun A hA=>?_;have ϥ:A.card=k+1:=(Ø.mp hA).2;have bR:∀x∈A,f x*∏y∈A.erase x,f y=∏y∈A,f y:=fun x hx=>cY A f hx;rw[Å rfl bR,ù,ϥ,Ħ]
   rw[h1,ĸ];have h2:∑A∈S.powersetCard (k+1),∑x∈A,f x*∏y∈A.erase x,f y=∑x∈S,f x*∑B∈(S.erase x).powersetCard k,(∏y∈B,f y):=by
    trans∑p∈(S.powersetCard (k+1)).sigma (fun A=>A),f p.2*∏y∈p.1.erase p.2,f y;·rw[jZ]
    trans∑p∈S.sigma (fun x=>(S.erase x).powersetCard k),f p.1*∏y∈p.2,f y
    ·refine sum_nbij (fun p=>⟨p.2,p.1.erase p.2⟩) ?_ ?_ ?_ ?_
     ·intro⟨A,x⟩hp;simp only[bA,Ø]at hp⊢;refine⟨hp.1.1 hp.2,?_,?_⟩;·intro y hy;rw[fs]at hy⊢;exact⟨hy.1,hp.1.1 hy.2⟩
      ·rw[card_erase_of_mem hp.2,hp.1.2];omega
     ·intro⟨Gm,my⟩hp₁⟨Gl,o1⟩hp₂ ψ;simp only[Ϫ,bA,Ø]at hp₁ hp₂;simp only[P0]at ψ;obtain⟨rfl,hB⟩:=ψ;have Os:Gm.erase my=Gl.erase my:=eq_of_heq hB;have hA:Gm=Gl:=by rw[←O8 hp₁.2,Os,O8 hp₂.2]
      subst hA;rfl
     ·intro⟨x,B⟩hp;simp only[Ϫ,bA,Ø]at hp;have GG:x∉B:=fun hx=>(fs.mp (hp.2.1 hx)).1 rfl;refine⟨⟨insert x B,x⟩,?_,?_⟩
      ·simp only[Ϫ,bA,Ø,ċ,true_or,and_true];refine⟨?_,?_⟩
       ·intro y hy;rcases ċ.mp hy with rfl|HN;·exact hp.1
        ·exact(fs.mp (hp.2.1 HN)).2
       ·rw[ϰ GG,hp.2.2]
      ·simp[qj GG]
     ·intro⟨A,x⟩_;rfl
    ·rw[jZ];refine Å rfl fun x _=>?_;rw[Ï]
   rw[h2];refine È fun x hx=>?_;refine Ç ?_ (hf x hx);refine à ?_ fun B hB _=>Ψ fun y hy=>hf y ((Ø.mp hB).1 hy);intro B hB;simp only[Ø]at hB⊢;exact⟨Subset.trans hB.1 (erase_subset x S),hB.2⟩
  have j8:(Ó (k+1):ℝ)=((k+1:ℕ):ℝ)*(Ó k:ℝ):=by rw[vH,Ğ]
  rw[j8,jX];calc(∑A∈S.powersetCard (k+1),(∏x∈A,f x))*(((k+1:ℕ):ℝ)*(Ó k:ℝ))=(Ó k:ℝ)*(((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)):=by ring
  _≤(Ó k:ℝ)*((∑x∈S,f x)*∑B∈S.powersetCard k,(∏x∈B,f x)):=Ç dG (ħ _)
  _=(∑x∈S,f x)*((∑B∈S.powersetCard k,(∏x∈B,f x))*(Ó k:ℝ)):=by ring
  _≤(∑x∈S,f x)*(∑x∈S,f x)^k:=Ç ih (ā hf)
lemma bD{α:Type*}[P7 α](S:Ĉ α)(f:α→ℝ):∏x∈S,(1-f x)=∑k∈Æ (S.card+1),(-1:ℝ)^k*∑A∈S.powersetCard k,(∏x∈A,f x):=by
 have h1:∏x∈S,(1-f x)=∑A∈S.powerset,(-1:ℝ)^A.card*(∏x∈A,f x):=by
  have χ:∀x,(1-f x)=(-f x)+1:=fun x=>by ring
  simp_rw[χ,vI];refine Å rfl fun A _=>?_;simp only[oB,œ,prod_neg]
 rw[h1];have NW:S.powerset=(Æ (S.card+1)).biUnion (fun k=>S.powersetCard k):=by
  ext A;simp only[qi,ð,á,Ø];constructor;·intro hA;exact⟨A.card,ke (ą hA),hA,rfl⟩
  ·rintro⟨_,_,hA,_⟩;exact hA
 have df:bI (Æ (S.card+1):oQ ℕ) (fun k=>S.powersetCard k):=by intro a _ b _ gd;change Ϯ _ _;rw[į];intro A Ov Ou;exact gd ((Ø.mp Ov).2.symm.trans (Ø.mp Ou).2)
 rw[NW,ao df];refine Å rfl fun k _=>?_;rw[Ï];refine Å rfl fun A hA=>?_;rw[(Ø.mp hA).2]
lemma g_(L:ℝ)(hL:0≤L)(k:ℕ)(hk:2*Ã 1*L≤k)(oK:1≤k):L^k/(Ó k:ℝ)≤(1/2)^k:=by
 have yG:(0:ℝ)<k:=by exact_mod_cast oK
 have j8:(k:ℝ)^k/(Ó k:ℝ)≤Ã k:=Μ (x:=(k:ℝ)) yG.le k;have qZ:(0:ℝ)<Ó k:=by exact_mod_cast Nat.factorial_pos k
 have h1:L^k/(Ó k:ℝ)≤L^k*Ã k/(k:ℝ)^k:=by
  rw[ĵ qZ (by positivity)];rw[Č qZ]at j8;calc L^k*(k:ℝ)^k≤L^k*(Ã k*Ó k):=by gcongr
  _=L^k*Ã k*Ó k:=by ring
 refine h1.trans ?_;have NL:Ã (k:ℝ)=Ã 1^k:=by rw[←ĕ,œ]
 rw[NL,←š,←ee];apply Í (by positivity);rw[Č yG];linarith
lemma kt(L:ℝ)(hL:0≤L)(s n:ℕ)(hs:2*Ã 1*L≤ s)(nk:1≤ s):∑k∈Â s n,L^k/(Ó k:ℝ)≤2*(1/2)^s:=by
 calc∑k∈Â s n,L^k/(Ó k:ℝ)≤∑k∈Â s n,((1:ℝ)/2)^k:=by refine È fun k hk=>?_;rw[Ä]at hk;exact g_ L hL k (Þ hs (by exact_mod_cast hk.1)) (Þ nk hk.1)
 _≤2*(1/2)^s:=by
  rcases dz s n with MY|MY
  ·have e:∑k∈Â s n,((1:ℝ)/2)^k=(1/2)^s*∑i∈Æ (n+1-s),((1:ℝ)/2)^i:=by
    have gA:Â s n=ó s (n+1):=by ext x;simp only[Ä,ô];omega
    rw[Ï,gA,Finset.sum_Ico_eq_sum_range];refine Å rfl fun i _=>by rw[eb]
   rw[e,ġ 2];gcongr;rw[jH (by norm_num)];have:(0:ℝ)≤(1/2)^(n+1-s):=by positivity
   rw[div_le_iff_of_neg (by norm_num)];linarith
  ·rw[qm (by omega),ĳ];positivity
end
section
open MeasureTheory Set Complex
open scoped FourierTransform
lemma kv(c:ℝ):(1:ℂ)+c*I≠0:=by intro h;have:=Τ cZ h;simp at this
lemma ku(c:ℝ):(1:ℂ)-c*I≠0:=by intro h;have:=Τ cZ h;simp at this
lemma jT:ŭ (fun x:ℝ=>((Ã (-|x|):ℝ):ℂ)):=by fun_prop
lemma k5(x:ℝ)(hx:0<x):(fun x:ℝ=>((Ã (-|x|):ℝ):ℂ)) x=Ë ((-1:ℂ)*x):=by simp[Ŭ hx,iH]
lemma k6(x:ℝ)(hx:x≤0):(fun x:ℝ=>((Ã (-|x|):ℝ):ℂ)) x=Ë ((1:ℂ)*x):=by simp[sx hx,iH]
lemma eE:fP (fun x:ℝ=>((Ã (-|x|):ℝ):ℂ)):=by
 have h1:Ĥ (fun x:ℝ=>((Ã (-|x|):ℝ):ℂ)) (v1 0):=by have:=integrableOn_exp_mul_complex_Ioi (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(k5 x hx).symm) dy
 have h2:Ĥ (fun x:ℝ=>((Ã (-|x|):ℝ):ℂ)) (v3 0):=by have:=integrableOn_exp_mul_complex_Iic (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(k6 x hx).symm) lS
 have:=h2.union h1;rwa[Iic_union_Ioi,integrableOn_univ]at this
lemma gC(ξ:ℝ):𝓕 (fun x:ℝ=>((Ã (-|x|):ℝ):ℂ)) ξ=((2/(1+(2*Ê*ξ)^2):ℝ):ℂ):=by
 rw[ia];set g:ℝ→ℂ:=fun v=>Ë (↑(-2*Ê*v*ξ)*À)•(fun x:ℝ=>((Ã (-|x|):ℝ):ℂ)) v with hg;have AC:fP g:=by
  refine eE.norm.mono' ?_ (ú fun v=>?_);·exact(Mo (by fun_prop:ŭ fun v:ℝ=>Ë (↑(-2*Ê*v*ξ)*À)) jT).aestronglyMeasurable
  ·simp only[hg,Υ,Đ];rw[ý,ŀ]
 rw[←integral_add_compl (dy (a:=(0:ℝ))) AC,compl_Ioi];set c:ℝ:=2*Ê*ξ with hc;have e1:∫v in v1 (0:ℝ),g v=∫v in v1 (0:ℝ),Ë ((-1-c*I)*v):=by refine v7 dy fun v hv=>?_;simp only[hg,Υ,k5 v hv,←ę];congr 1;rw[hc];push_cast;ring
 have e2:∫v in v3 (0:ℝ),g v=∫v in v3 (0:ℝ),Ë ((1-c*I)*v):=by refine v7 lS fun v hv=>?_;simp only[hg,Υ,k6 v hv,←ę];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,integral_exp_mul_complex_Ioi (by simp) 0,integral_exp_mul_complex_Iic (by simp) 0];have h1:=kv c;have h2:=ku c;have h3:(-1:ℂ)-c*I≠0:=by intro h;apply h1;linear_combination-h
 have mZ:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have Ln:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast mZ
 have NV:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[NV];simp only[o0,bu,fm];field_simp;linear_combination(-2*(c:ℂ)^2)*jl
lemma ep:fP (𝓕 (fun x:ℝ=>((Ã (-|x|):ℝ):ℂ))):=by
 have h:fP fun ξ:ℝ=>((2*(1+(2*Ê*ξ)^2)⁻¹:ℝ):ℂ):=by have:=(rv.comp_mul_left' (by positivity:(2*Ê)≠0));exact(this.const_mul 2).ofReal
 refine h.congr (ú fun ξ=>?_);rw[gC];push_cast;ring
lemma g5(x:ℝ):∫t:ℝ,Ë (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹=Ê*Ã (-|x|):=by
 have gw:=ϊ (Mp jT eE ep) x;rw[Real.fourierInv_eq_fourier_neg,ia]at gw;simp only[gC,Υ]at gw;set G:ℝ→ℂ:=fun t=>Ë (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹with hG;have χ:(fun v:ℝ=>Ë (↑(-2*Ê*v*-x)*I)*((2/(1+(2*Ê*v)^2):ℝ):ℂ))=fun v=>2*G (2*Ê*v):=by funext v;simp only[hG];push_cast;ring_nf
 rw[χ,Ē,jM G (2*Ê)]at gw;have vO:0<Ê:=Ņ;rw[Ŭ (inv_pos.2 (by positivity:(0:ℝ)<2*Ê))]at gw;rw[rC]at gw;have ϯ:((2*Ê)⁻¹:ℝ)≠0:=by positivity
 have:(2:ℂ)*(((2*Ê)⁻¹:ℝ):ℂ)=((Ê:ℝ):ℂ)⁻¹:=by push_cast;field_simp
 calc∫t,G t=(Ê:ℂ)*(2*((((2*Ê)⁻¹:ℝ):ℂ)*∫t,G t)):=by rw[←ρ,←ρ,ρ (Ê:ℂ),this,mul_inv_cancel₀ (by exact_mod_cast vO.ne'),ŀ]
 _=_:=by rw[gw]
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform
lemma d7(T x:ℝ)(hT:0<T):∫t:ℝ,Ë (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹=(T:ℂ)*Ê*Ã (-(T*|x|)):=by
 have χ:=jM (fun u:ℝ=>Ë (↑(u*(T*x))*I)*((1+u^2:ℝ):ℂ)⁻¹) T⁻¹;have iR:(fun t:ℝ=>Ë (↑(T⁻¹*t*(T*x))*I)*((1+(T⁻¹*t)^2:ℝ):ℂ)⁻¹)=fun t:ℝ=>Ë (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹:=by
  funext t;have h1:T⁻¹*t*(T*x)=t*x:=by field_simp
  have h2:T⁻¹*t=t/T:=by ring
  rw[h1,h2]
 rw[iR]at χ;rw[χ,inv_inv,Ŭ hT,g5 (T*x),gf,Ŭ hT,rC];push_cast;ring
lemma ż(m:ℕ)(hm:0< m)(t:ℝ):(m:ℂ)^(-(1+À*t))=(m:ℂ)⁻¹*Ë (↑(-(t*Real.log m))*I):=by
 have f4:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 have K8:(0:ℝ)< m:=by exact_mod_cast hm
 rw[ñ f4,←Β,←Ĺ K8.le];have he:(Real.log m:ℂ)*-(1+À*t)=(-(Real.log m:ℝ):ℂ)+↑(-(t*Real.log m))*I:=by push_cast;ring
 rw[he,ę,←b_,←iH,aE,ō K8,qo]
lemma fg(α:ℝ)(GC:0<α)(N:ℕ):∑k∈Æ N,Ã (-(α*k))≤1+1/α:=by
 have yu:0≤Ã (-α):=(ß _).le;have yv:Ã (-α)<1:=by rw[Real.exp_lt_one_iff];linarith
 have bR:∀k∈Æ N,Ã (-(α*k))=(Ã (-α))^k:=by intro k _;rw[←ĕ];congr 1;ring
 rw[Å rfl bR,jH yv.ne];have kH:(Ã (-α))^N-1≥-1:=by have:0≤(Ã (-α))^N:=af yu N;linarith
 have EN:0<1-Ã (-α):=by linarith
 have bL:((Ã (-α))^N-1)/(Ã (-α)-1)≤1/(1-Ã (-α)):=by
  have ψ:((Ã (-α))^N-1)/(Ã (-α)-1)=(1-(Ã (-α))^N)/(1-Ã (-α)):=by rw[←neg_div_neg_eq];congr 1<;>ring
  rw[ψ];have:0≤(Ã (-α))^N:=af yu N;gcongr;linarith
 refine bL.trans ?_;have cS:1+α≤Ã α:=by linarith[å α]
 have gw:Ã (-α)≤1/(1+α):=by rw[aE,ř];exact et (by positivity) cS
 have Gc:α/(1+α)≤1-Ã (-α):=by
  have:1-1/(1+α)=α/(1+α):=by field_simp;ring
  linarith
 calc 1/(1-Ã (-α))≤1/(α/(1+α)):=Ý (by positivity) Gc
 _=1+1/α:=by field_simp;ring
lemma g4(I:Ĉ ℕ)(m:ℕ)(α:ℝ)(GC:0<α):∑n∈I,Ã (-(α*|(n:ℝ)-m|))≤2*(1+1/α):=by
 set I1:=I.filter (fun n=>m≤n);set I2:=I.filter (fun n=>n< m);have df:Ϯ I1 I2:=ŗ.2 fun _ _ h1 h2=>not_lt.2 h1 h2;have kx:I=I1∪I2:=by
  ext n;simp only[I1,I2,ĺ,Á];constructor;·intro hn;rcases dz m n with h|h;exact Or.inl ⟨hn,h⟩;exact Or.inr ⟨hn,h⟩
  ·rintro(⟨hn,_⟩|⟨hn,_⟩)<;>exact hn
 rw[kx,υ df];set N:=(I.sup id)+m+1;have h1:∑n∈I1,Ã (-(α*|(n:ℝ)-m|))≤∑k∈Æ N,Ã (-(α*k)):=by
  refine Þ ?_ (à (s:=I1.image (fun n:ℕ=>n-m)) (t:=Æ N) (f:=fun k:ℕ=>Ã (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(ß _).le))
  ·rw[Ĩ]
   ·refine g8 (Å rfl fun n hn=>?_);have Ac:m≤n:=(Á.1 hn).2;have IG:(m:ℝ)≤n:=by exact_mod_cast Ac
    rw[ĩ (cU.2 IG),η Ac]
   ·intro a ha b hb gd;dsimp only at gd;have N2:m≤a:=(Á.1 ha).2;have NY:m≤b:=(Á.1 hb).2;omega
  ·intro k hk;rcases Ö.1 hk with⟨n,hn,rfl⟩;rw[á];have wG:n∈I:=(Á.1 hn).1;have bL:n≤I.sup id:=iE (f:=id) wG;omega
 have h2:∑n∈I2,Ã (-(α*|(n:ℝ)-m|))≤∑k∈Æ N,Ã (-(α*k)):=by
  refine Þ ?_ (à (s:=I2.image (fun n:ℕ=>m-n)) (t:=Æ N) (f:=fun k:ℕ=>Ã (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(ß _).le))
  ·rw[Ĩ]
   ·refine g8 (Å rfl fun n hn=>?_);have K5:n< m:=(Á.1 hn).2;have IA:(n:ℝ)≤ m:=by exact_mod_cast K5.le
    rw[dA,ĩ (cU.2 IA),η K5.le]
   ·intro a ha b hb gd;dsimp only at gd;have N2:a< m:=(Á.1 ha).2;have NY:b< m:=(Á.1 hb).2;omega
  ·intro k hk;rcases Ö.1 hk with⟨n,hn,rfl⟩;rw[á];omega
 linarith[fg α GC N]
lemma j6{A B:ℝ}(hA:0<A)(hB:0<B){m n:ℕ}(fo:A≤ m)(oJ:(m:ℝ)≤B)(iW:A≤n)(l7:(n:ℝ)≤B):|(n:ℝ)-m|/B≤|Real.log n-Real.log m|:=by
 wlog Ac:(m:ℝ)≤n generalizing m n;·push_neg at Ac;have:=this iW l7 fo oJ Ac.le;rwa[dA (m:ℝ) n,dA (Real.log m) (Real.log n)]at this
 rw[ĩ (cU.2 Ac)];have f4:(0:ℝ)< m:=by linarith
 have r3:(0:ℝ)<n:=by linarith
 have fA:Real.log m≤Real.log n:=ç f4 Ac;rw[ĩ (cU.2 fA)];have h1:((n:ℝ)-m)/(n:ℝ)≤Real.log ((n:ℝ)/m):=by
  have gw:=Ú (show 0<(m:ℝ)/n by positivity);have D1:-Real.log ((m:ℝ)/n)=Real.log ((n:ℝ)/m):=by rw[Ě f4.ne' r3.ne',Ě r3.ne' f4.ne'];ring
  have χ:1-(m:ℝ)/n=((n:ℝ)-m)/n:=by field_simp
  linarith
 rw[Ě r3.ne' f4.ne']at h1;calc((n:ℝ)-m)/B≤((n:ℝ)-m)/(n:ℝ):=by gcongr
 _≤Real.log n-Real.log m:=h1
lemma d0(J:Ĉ ℕ)(A B T:ℝ)(hA:0<A)(hB:0<B)(hT:0<T)(hI:∀m∈J,A≤(m:ℝ)∧(m:ℝ)≤B)(c:ℕ→ℂ):∫t in(-T)..T,‖∑n∈J,c n*(n:ℂ)^(-(1+À*t))‖^2≤16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
 have uX:∀m∈J,0< m:=fun m hm=>by have:(0:ℝ)< m:=î hA (hI m hm).1;exact_mod_cast this
 set D:ℝ→ℂ:=fun t=>∑n∈J,c n*(n:ℂ)^(-(1+À*t))with LO;set w:ℝ→ℝ:=fun t=>(1+(t/T)^2)⁻¹with sY;have qx:∀t,0≤w t:=fun t=>by positivity
 have Dc:∀t∈v2 (-T) T,(1:ℝ)/2≤w t:=by
  intro t ht;have KU:(t/T)^2≤1:=by
   have:|t/T|≤1:=by rw[jY,Ŭ hT,d9 hT,bG];exact⟨ht.1.le,ht.2⟩
   nlinarith only[jD (t/T),ah (t/T),this]
  rw[sY,ř];exact et (by positivity) (by linarith)
 have rl:ŭ D:=by apply ς;intro m hm;apply dL ch;have:(fun t:ℝ=>(m:ℂ)^(-(1+À*t)))=fun t=>(m:ℂ)⁻¹*Ë (↑(-(t*Real.log m))*À):=funext (ż m (uX m hm));rw[this];fun_prop
 set KH:ℝ:=∑n∈J,‖c n‖/(n:ℝ);have FX:∀t:ℝ,‖D t‖≤KH:=fun t=>by
  calc‖D t‖≤∑n∈J,‖c n*(n:ℂ)^(-(1+À*t))‖:=ď _ _
  _=KH:=by refine Å rfl fun n hn=>?_;rw[ż n (uX n hn),Đ,Đ,ý,œ,lQ,ģ,ϝ]
 have we:ŭ w:=oE (ch.add ((L0.div_const T).pow 2)) (fun t=>by positivity);have sZ:fP w:=by simpa[sY,KM]using rv.comp_mul_left' (inv_ne_zero hT.ne')
 have qy:fP (fun t=>w t*‖D t‖^2):=by refine(sZ.const_mul (KH^2)).mono' ((we.mul (rl.norm.pow 2)).aestronglyMeasurable) (ú fun t=>?_);rw[ļ (ag (qx t) (ĥ _)),ġ (w t)];exact Ð (Í (Ć _) (FX t) 2) (qx t)
 have d5:∫t in(-T)..T,‖D t‖^2≤2*∫t:ℝ,w t*‖D t‖^2:=by
  rw[ų (by linarith)];have h1:∫t in v2 (-T) T,‖D t‖^2≤∫t in v2 (-T) T,2*(w t*‖D t‖^2):=by refine ĭ ((rl.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ((qy.const_mul 2).integrableOn) measurableSet_Ioc fun t ht=>?_;have:=Dc t ht;nlinarith only[ĥ ‖D t‖,this]
  rw[Ē]at h1;refine h1.trans (Ç ?_ (by norm_num));exact setIntegral_le_integral qy (ú fun t=>ag (qx t) (ĥ _))
 have fB:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(Ŕ ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*Ê*Ã (-(T*|Real.log n-Real.log m|))):=by
  have Iy:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∫t:ℝ,((w t*‖D t‖^2:ℝ):ℂ):=(integral_ofReal (f:=fun t=>w t*‖D t‖^2)).symm;rw[Iy];have tz:∀t:ℝ,((w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(Ŕ ℂ (c n)*(n:ℂ)⁻¹))*(Ë (↑(t*(Real.log n-Real.log m))*À)*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by
   intro t;have u_:D t=∑m∈J,(c m*(m:ℂ)⁻¹)*Ë (↑(-(t*Real.log m))*À):=by refine Å rfl fun m hm=>?_;rw[ż m (uX m hm)];ring
   have tQ:((‖D t‖^2:ℝ):ℂ)=D t*Ŕ ℂ (D t):=by rw[aL,ũ,Ś]
   rw[Ϟ,tQ,u_,bN,ĸ,Ï];refine Å rfl fun m _=>?_;rw[Ï,Ï];refine Å rfl fun n _=>?_;rw[bO,bO,map_inv₀,Complex.conj_natCast,←κ];have fd:Ŕ ℂ (↑(-(t*Real.log n))*À)=↑(t*Real.log n)*À:=by rw[bO,Θ,ak];push_cast;ring
   rw[fd];have uj:Ë (↑(-(t*Real.log m))*À)*Ë (↑(t*Real.log n)*À)=Ë (↑(t*(Real.log n-Real.log m))*À):=by rw[←ę];congr 1;push_cast;ring
   have MJ:(w t:ℂ)=((1+(t/T)^2:ℝ):ℂ)⁻¹:=by simp[sY]
   rw[MJ];calc((1+(t/T)^2:ℝ):ℂ)⁻¹*(c m*(m:ℂ)⁻¹*Ë (↑(-(t*Real.log m))*À)*(Ŕ ℂ (c n)*(n:ℂ)⁻¹*Ë (↑(t*Real.log n)*À)))=(c m*(m:ℂ)⁻¹*(Ŕ ℂ (c n)*(n:ℂ)⁻¹))*((Ë (↑(-(t*Real.log m))*À)*Ë (↑(t*Real.log n)*À))*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by ring
   _=_:=by rw[uj]
  simp_rw[tz];have l1:∀m∈J,∀n∈J,fP (fun t:ℝ=>(c m*(m:ℂ)⁻¹*(Ŕ ℂ (c n)*(n:ℂ)⁻¹))*(Ë (↑(t*(Real.log n-Real.log m))*À)*((1+(t/T)^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _;refine Mi ?_ _;have NU:ŭ (fun t:ℝ=>Ë (↑(t*(Real.log n-Real.log m))*À)):=by fun_prop
   have gT:ŭ (fun t:ℝ=>((1+(t/T)^2:ℝ):ℂ)⁻¹):=oE (Complex.continuous_ofReal.comp (ch.add ((L0.div_const T).pow 2))) (fun t=>by exact_mod_cast(by positivity:(1+(t/T)^2:ℝ)≠0));refine sZ.mono' ?_ (ú fun t=>?_);·exact(NU.mul gT).aestronglyMeasurable
   ·rw[Đ,ý,ŀ,lQ,Ġ,ļ (by positivity)]
  rw[bJ J fun m hm=>v8 J (l1 m hm)];refine Å rfl fun m hm=>?_;rw[bJ J (l1 m hm)];refine Å rfl fun n hn=>?_;rw[Ē,d7 T (Real.log n-Real.log m) hT]
 have kB:∫t:ℝ,w t*‖D t‖^2≤Ê*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T)):=by
  have lC:0≤∫t:ℝ,w t*‖D t‖^2:=integral_nonneg fun t=>ag (qx t) (ĥ _);have rZ:∫t:ℝ,w t*‖D t‖^2≤Ê*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ã (-(T/B*|(n:ℝ)-m|)):=by
   calc∫t:ℝ,w t*‖D t‖^2=‖((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)‖:=by rw[Ġ,ļ lC]
   _≤∑m∈J,∑n∈J,‖(c m*(m:ℂ)⁻¹*(Ŕ ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*Ê*Ã (-(T*|Real.log n-Real.log m|)))‖:=by rw[fB];exact(ď _ _).trans (È fun m _=>ď _ _)
   _≤∑m∈J,∑n∈J,Ê*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ã (-(T/B*|(n:ℝ)-m|))):=by
    refine È fun m hm=>È fun n hn=>?_;obtain⟨fo,oJ⟩:=hI m hm;obtain⟨iW,l7⟩:=hI n hn;rw[Đ,Đ,Đ,Đ,Đ,Đ,cC,lQ,lQ,ģ,ģ,Ġ,Ġ,Ġ,ļ hT.le,ļ Ņ.le,ļ (ß _).le];have Lu:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)≤(‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2:=by
     have fn:0≤(‖c m‖/(m:ℝ)-‖c n‖/(n:ℝ))^2:=ĥ _;have G8:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)=(‖c m‖/(m:ℝ))*(‖c n‖/(n:ℝ)):=by ring
     have nm:‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2=(‖c m‖/(m:ℝ))^2+(‖c n‖/(n:ℝ))^2:=by ring
     rw[G8,nm];nlinarith
    have km:Ã (-(T*|Real.log n-Real.log m|))≤Ã (-(T/B*|(n:ℝ)-m|)):=by
     apply ï.2;have No:=j6 hA hB fo oJ iW l7;have:T/B*|(n:ℝ)-m|=T*(|(n:ℝ)-m|/B):=by ring
     rw[this];nlinarith only[hT,No]
    calc‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)*(T*Ê*Ã (-(T*|Real.log n-Real.log m|)))≤((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*(T*Ê*Ã (-(T/B*|(n:ℝ)-m|))):=by gcongr
    _=Ê*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ã (-(T/B*|(n:ℝ)-m|))):=by ring
   _=Ê*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ã (-(T/B*|(n:ℝ)-m|)):=by simp_rw[←Ï]
  refine rZ.trans (Ç ?_ (by positivity));have tb:∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ã (-(T/B*|(n:ℝ)-m|))=∑m∈J,(‖c m‖^2/(m:ℝ)^2)*∑n∈J,Ã (-(T/B*|(n:ℝ)-m|)):=by
   have sI:∀m∈J,∀n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Ã (-(T/B*|(n:ℝ)-m|))=(1/2)*(‖c m‖^2/(m:ℝ)^2*Ã (-(T/B*|(n:ℝ)-m|)))+(1/2)*(‖c n‖^2/(n:ℝ)^2*Ã (-(T/B*|(m:ℝ)-n|))):=by intro m _ n _;rw[dA (m:ℝ) n];ring
   rw[Å rfl fun m hm=>Å rfl fun n hn=>sI m hm n hn];simp_rw[ü];rw[ÿ (s:=J) (t:=J) (f:=fun m n=>(1/2)*(‖c n‖^2/(n:ℝ)^2*Ã (-(T/B*|(m:ℝ)-n|))))];simp_rw[←Ï];ring
  rw[tb];refine È fun m _=>Ç ?_ (by positivity);have h1:=g4 J m (T/B) (by positivity);have h2:1/(T/B)=B/T:=by field_simp
  rwa[h2]at h1
 have Iq:Ê≤4:=by have:=gH;linarith only[this]
 have GP:0≤∑n∈J,‖c n‖^2/(n:ℝ)^2:=ā fun _ _=>by positivity
 calc∫t in(-T)..T,‖D t‖^2≤2*(Ê*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T))):=d5.trans (Ç kB (by norm_num))
 _=4*Ê*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by rw[←ĸ];field_simp;ring
 _≤4*4*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by gcongr
 _=16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by ring
def cx(Ü Ù:ℝ)(j:ℕ):ℝ:=if j=1 then Ü else Ã ((j:ℝ)^(4*j)*Real.log Ù^(j-1)*Real.log Ü)
def b0(Ù:ℝ)(j:ℕ):ℝ:=if j=1 then Ù else Ã ((j:ℝ)^(4*j+2)*Real.log Ù^j)
def Cc(j:ℕ):ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)))
def gG(Ü Ù:ℝ)(j:ℕ):ℝ:=(j:ℝ)^2*Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ)
def jC(Ü Ù:ℝ)(j:ℕ):Ĉ ℕ:=Â ⌊gG Ü Ù j*Real.log (cx Ü Ù j)⌋₊ ⌊gG Ü Ù j*Real.log (b0 Ù j)⌋₊
def bt(f:ℕ→ℂ)(Ü Ù:ℝ)(j v:ℕ)(t:ℝ):ℂ:=∑p∈((Â ⌈max (cx Ü Ù j) (Ã ((v:ℝ)/gG Ü Ù j))⌉₊ ⌊min (b0 Ù j) (Ã (((v+1:ℕ):ℝ)/gG Ü Ù j))⌋₊).filter ŋ),f p*(p:ℂ)^(-(1+À*t))
def Ď(Ü Ù:ℝ):Ĉ ℕ:=(Â ⌈Ü⌉₊ ⌊Ù⌋₊).filter ŋ
def â(Ü Ù:ℝ)(n:ℕ):ℕ:=((Ď Ü Ù).filter (fun p=>p∣n)).card
def Ŗ(X Ü Ù:ℝ):oQ ℕ:={m|∀j:ℕ,2≤j→b0 Ù j≤Ã (É (Real.log X))→∃q:ℕ,q.Prime∧q∣m∧cx Ü Ù j≤(q:ℝ)∧(q:ℝ)≤b0 Ù j}
lemma fG{Ü Ù:ℝ}(CI:3≤Ü)(ja:Ü≤Ù){j:ℕ}(hj:2≤j):Ù<cx Ü Ù j:=by
 have I3:j≠1:=by omega
 rw[cx,Ŧ I3];have pN:0<Ù:=by linarith
 have vT:Ã 1≤3:=by have:=cl;linarith
 have Eg:1≤Real.log Ü:=by rw[←ķ 1];exact ç (ß 1) (Þ vT CI)
 have vQ:1≤Real.log Ù:=Þ Eg (ç (by linarith) ja);rw[←ō pN];apply ls.2;have vR:(2:ℝ)≤j:=by exact_mod_cast hj
 have zW:(2:ℝ)^(4*j)≤(j:ℝ)^(4*j):=Í (by norm_num) vR _;have Kv:(256:ℝ)≤(2:ℝ)^(4*j):=by
  have:(256:ℝ)=(2:ℝ)^8:=by norm_num
  rw[this];exact Ķ (by norm_num) (by omega)
 have zX:Real.log Ù≤Real.log Ù^(j-1):=by
  calc Real.log Ù=Real.log Ù^1:=(lP _).symm
  _≤Real.log Ù^(j-1):=Ķ vQ (by omega)
 have h1:256*Real.log Ù≤(j:ℝ)^(4*j)*Real.log Ù^(j-1)*Real.log Ü:=by
  have OQ:256*Real.log Ù≤(j:ℝ)^(4*j)*Real.log Ù^(j-1):=by nlinarith only[zW,Kv,zX,vQ]
  nlinarith only[Eg,OQ,vQ]
 rw[ķ];linarith[vQ,h1]
lemma bv{Ü Ù:ℝ}{p m:ℕ}(hp:p∈Ď Ü Ù)(nN:¬p∣m):â Ü Ù (p*m)=â Ü Ù m+1:=by
 have aK:p.Prime:=(Á.1 hp).2;have nY:(Ď Ü Ù).filter (fun q=>q∣p*m)=insert p ((Ď Ü Ù).filter (fun q=>q∣m)):=by
  ext q;simp only[Á,ċ];constructor
  ·rintro⟨hq,eo⟩;have Ϝ:q.Prime:=(Á.1 hq).2;rcases Ϝ.dvd_mul.1 eo with pf|ty;·left;exact((ľ Ϝ aK).1 pf)
   ·right;exact⟨hq,ty⟩
  ·rintro(rfl|⟨hq,ty⟩);·exact⟨hp,ks _ m⟩
   ·exact⟨hq,x8 ty p⟩
 have mP:p∉(Ď Ü Ù).filter (fun q=>q∣m):=by simp[nN]
 rw[â,nY,ϰ mP,â]
lemma c9{Ü Ù:ℝ}{p m:ℕ}(hp:p∈Ď Ü Ù)(eo:p∣m):â Ü Ù (p*m)=â Ü Ù m:=by
 have aK:p.Prime:=(Á.1 hp).2;have nY:(Ď Ü Ù).filter (fun q=>q∣p*m)=(Ď Ü Ù).filter (fun q=>q∣m):=by
  ext q;simp only[Á];constructor
  ·rintro⟨hq,Il⟩;have Ϝ:q.Prime:=(Á.1 hq).2;rcases Ϝ.dvd_mul.1 Il with pf|ty;·have u8:=(ľ Ϝ aK).1 pf;exact⟨hq,u8▸eo⟩
   ·exact⟨hq,ty⟩
  ·rintro⟨hq,ty⟩;exact⟨hq,x8 ty p⟩
 rw[â,nY,â]
lemma eO{Ü:ℝ}(hP:2≤Ü)(Ù:ℝ):∑p∈Ď Ü Ù,(1:ℝ)/(p:ℝ)^2≤2/Ü:=by
 have oO:0<Ü:=by linarith
 by_cases ϯ:(Ď Ü Ù).Nonempty
 ·set M:=(Ď Ü Ù).max' ϯ;have B8:2≤⌈Ü⌉₊:=by have:(2:ℝ)≤(⌈Ü⌉₊:ℝ):=Þ hP (am Ü);exact_mod_cast this
  have χ:Ď Ü Ù⊆Â ⌈Ü⌉₊ M:=fun p hp=>Ä.2 ⟨(Ä.1 (Á.1 hp).1).1,ei _ _ hp⟩;calc∑p∈Ď Ü Ù,(1:ℝ)/(p:ℝ)^2≤∑n∈Â ⌈Ü⌉₊ M,(1:ℝ)/(n:ℝ)^2:=à χ fun _ _ _=>by positivity
  _≤∑n∈Â ⌈Ü⌉₊ M,(1/((n-1:ℕ):ℝ)-1/(n:ℝ)):=by
   refine È fun n hn=>?_;rw[Ä]at hn;have l7:2≤n:=Þ B8 hn.1;have iW:(0:ℝ)<(n-1:ℕ):=by exact_mod_cast(by omega:0<n-1)
   have r3:(0:ℝ)<n:=by exact_mod_cast(by omega:0<n)
   have cr:(1:ℝ)/((n-1:ℕ):ℝ)-1/(n:ℝ)=1/(((n-1:ℕ):ℝ)*(n:ℝ)):=by
    have h1:((n-1:ℕ):ℝ)+1=(n:ℝ):=by exact_mod_cast Į (by omega:1≤n)
    field_simp;linarith only[h1]
   rw[cr];refine Ý (by positivity) ?_;have bL:((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast dD n 1
   nlinarith only[bL]
  _≤1/((⌈Ü⌉₊-1:ℕ):ℝ):=by
   have Kn:⌈Ü⌉₊≤M:=(Ä.1 (Á.1 (a5 _ ϯ)).1).1;have ii:∀m:ℕ,⌈Ü⌉₊≤ m→∑n∈Â ⌈Ü⌉₊ m,(1/((n-1:ℕ):ℝ)-1/(n:ℝ))=1/((⌈Ü⌉₊-1:ℕ):ℝ)-1/(m:ℝ):=by
    intro m hm;induction m,hm using ϧ with
    |base=>simp
    |succ k hk ih=>
     have gA:Â ⌈Ü⌉₊ (k+1)=insert (k+1) (Â ⌈Ü⌉₊ k):=by ext x;simp only[Ä,ċ];omega
     rw[gA,Ċ (by simp),ih,ş];ring
   rw[ii M Kn];have:(0:ℝ)≤1/(M:ℝ):=by positivity
   linarith only[this]
  _≤2/Ü:=by
   have h1:Ü/2≤((⌈Ü⌉₊-1:ℕ):ℝ):=by
    have EW:(⌈Ü⌉₊:ℝ)=((⌈Ü⌉₊-1:ℕ):ℝ)+1:=by exact_mod_cast(Į (by omega:1≤⌈Ü⌉₊)).symm
    linarith only[am Ü,hP,EW]
   calc 1/((⌈Ü⌉₊-1:ℕ):ℝ)≤1/(Ü/2):=Ý (by positivity) h1
   _=2/Ü:=by ring
 ·rw[Ĳ.1 ϯ,ĳ];positivity
lemma ώ{u:ℝ}(oG:0≤u)(oF:u≤1):Ã u-1≤2*u:=by have:=y7 (x:=u) (n:=2) (by rw[ĩ oG];exact oF) (by norm_num);simp only[Ā,Finset.sum_range_zero,Ó,fK,lP,Ţ,CP,lN]at this;have lG:=bG.1 this;nlinarith[ĩ oG]
lemma g2(a b c:ℂ):‖a+b+c‖^2≤3*‖a‖^2+3*‖b‖^2+3*‖c‖^2:=by have h1:‖a+b+c‖≤‖a‖+‖b‖+‖c‖:=(Ų _ _).trans (by linarith[Ų a b]);have h0:0≤‖a+b+c‖:=Ć _;nlinarith only[ĥ (‖a‖-‖b‖),ĥ (‖b‖-‖c‖),ĥ (‖c‖-‖a‖),h1,h0]
lemma cT(p m:ℕ)(hp:0<p)(hm:0< m)(t:ℝ):((p*m:ℕ):ℂ)^(-(1+À*t))=(p:ℂ)^(-(1+À*t))*(m:ℂ)^(-(1+À*t)):=by
 rw[ż (p*m) (a4 hp hm) t,ż p hp t,ż m hm t];have j7:(0:ℝ)<p:=by exact_mod_cast hp
 have f4:(0:ℝ)< m:=by exact_mod_cast hm
 rw[Ğ,Ğ,ϩ j7.ne' f4.ne',mul_inv];have he:Ë (↑(-(t*(Real.log p+Real.log m)))*I)=Ë (↑(-(t*Real.log p))*I)*Ë (↑(-(t*Real.log m))*I):=by rw[←ę];congr 1;push_cast;ring
 rw[he];ring
set_option maxHeartbeats 2400000 in lemma gq:Cg:=by
 refine⟨1000000,1000,Ã 100,by norm_num,fun X Ü Ù T hX ar l8 ja Bm j9 ff=>?_⟩;intro KF KE S f Pq Jj px jh pI se vx KI lJ;have ax:0<X:=î (ß 100) hX;have pt:100≤Real.log X:=by rw[←ķ 100];exact ç (ß 100) hX
 have CI:3≤Ü:=by linarith only[ar]
 have oO:0<Ü:=by linarith
 have PC:3≤Ù:=Þ CI ja;have pN:0<Ù:=by linarith
 have CH:0<T:=by linarith
 have IS:1≤Real.log Ü:=by
  have vT:Ã 1≤3:=by have:=cl;linarith
  rw[←ķ 1];exact ç (ß 1) (Þ vT CI)
 have mT:1≤Real.log Ù:=Þ IS (ç oO ja);set H:ℝ:=gG Ü Ù 1 with mi;have xJ:H=Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ):=by simp[mi,gG]
 have eX:1≤H:=by
  rw[xJ,fL (by positivity)];have h1:Real.log Ù^(1/3:ℝ)≤Real.log Ù^(40:ℝ):=Ì mT (by norm_num);have h2:Real.log Ù^(40:ℝ)≤Ü^(1/12:ℝ):=by
   have hr:Real.log Ù^(40:ℝ)=(Real.log Ù^(480:ℕ))^(1/12:ℝ):=by rw[←Ñ,←û (by linarith only[mT])];norm_num
   rw[hr];exact Ă (by positivity) l8 (by norm_num)
  exact Þ h1 h2
 have h9:0<H:=by linarith only[eX]
 have aa:Ù≤X/4:=by
  have fn:É (Real.log X)≤Real.log X/10:=by rw[cQ (by linarith only[pt])];nlinarith only[pt]
  have bL:Ã (É (Real.log X))≤Ã (Real.log X-Real.log 4):=by
   apply ï.2;have IT:Real.log 4≤2:=by
    have h4:(4:ℝ)≤Ã 2:=by
     have:=å (1:ℝ);have h2:Ã 2=Ã 1*Ã 1:=by rw[←ī];norm_num
     nlinarith only[ß 1,this,h2]
    rw[←ķ 2];exact ç (by norm_num) h4
   linarith only[pt,fn,IT]
  rw[Real.exp_sub,ō ax,ō (by norm_num:(0:ℝ)<4)]at bL;exact Þ Bm bL
 have xK:H≤X:=by
  have h1:Ü^(1/12:ℝ)≤Ü:=by
   calc Ü^(1/12:ℝ)≤Ü^(1:ℝ):=Ì (by linarith) (by norm_num)
   _=Ü:=İ _
  have h2:1≤Real.log Ù^(1/3:ℝ):=aP mT (by norm_num);calc H=Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ):=xJ
  _≤Ü/1:=aU (by positivity) h1 (by norm_num) h2
  _=Ü:=CP _
  _≤Ù:=ja
  _≤X:=by linarith only[ar,ja,aa]
 set I1:=jC Ü Ù 1 with k3;set rs:ℕ→ℝ→ℂ:=fun v t=>∑p∈(Ď Ü Ù).filter (fun p:ℕ=>⌊H*Real.log (p:ℝ)⌋₊=v),f p*(p:ℂ)^(-(1+À*t))with Ft;set sL:ℕ→ℝ→ℂ:=fun v t=>∑m∈Â ⌈X*Ã (-(v:ℝ)/H)⌉₊ ⌊2*X*Ã (-(v:ℝ)/H)⌋₊,((Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ))*(m:ℂ)^(-(1+À*t))with Fr;set au:ℝ→ℂ:=fun t=>∑v∈I1,rs v t*sL v t with uS;set ss:ℝ→ℂ:=fun t=>∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+À*t))with LM;set no:ℕ→ℂ:=fun n=>∑p∈(Ď Ü Ù).filter (fun p=>p^2∣n),(S.indicator f n/((â Ü Ù n:ℕ):ℂ)-f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ))with AJ;set ox:Ĉ ℕ:=Â ⌈X⌉₊ ⌊X*Ã (1/H)⌋₊∪Â ⌈2*X⌉₊ ⌊2*X*Ã (1/H)⌋₊with mm;set sp:ℕ→ℂ:=fun n=>∑p∈(Ď Ü Ù).filter (fun p=>p∣n),let m:=n/p;let v:=⌊H*Real.log (p:ℝ)⌋₊;let Mx:=X≤(n:ℝ)∧(n:ℝ)≤2*X;let My:=X*Ã (-(v:ℝ)/H)≤(m:ℝ)∧(m:ℝ)≤2*X*Ã (-(v:ℝ)/H);((if Mx then(1:ℂ)else 0)-(if My then(1:ℂ)else 0))*(f p*(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ))with w8;set st:ℝ→ℂ:=fun t=>∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,no n*(n:ℂ)^(-(1+À*t))with Ok;set vA:ℝ→ℂ:=fun t=>∑n∈ox,sp n*(n:ℂ)^(-(1+À*t))with Om;have i6:∀t:ℝ,ss t=au t+st t+vA t:=by
  intro t;set KG:=⌊2*X*Ã (1/H)⌋₊;set ov:=Â ⌈X⌉₊ KG;have J':ss t=∑n∈ov,(if(n:ℝ)≤2*X then S.indicator f n else 0)*(n:ℂ)^(-(1+À*t)):=by
   simp only[ss];calc∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+À*t))=∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,(if(n:ℝ)≤2*X then S.indicator f n else 0)*(n:ℂ)^(-(1+À*t)):=Å rfl fun n hn=>by rw[Η ((ã (by linarith only[ar,ja,aa])).1 (Ä.1 hn).2)]
   _=∑n∈ov,(if(n:ℝ)≤2*X then S.indicator f n else 0)*(n:ℂ)^(-(1+À*t)):=by
    refine ϒ (fun n hn=>?_) (fun n hn sK=>?_);·rw[Ä]at hn⊢;refine⟨hn.1,Þ hn.2 (e0 ?_)⟩;have h1:1≤Ã (1/H):=ſ (by positivity);nlinarith only[h1,j9,ff]
    ·rw[Ä]at hn sK;have lE:¬(n:ℝ)≤2*X:=by intro bL;exact sK ⟨hn.1,(ã (by linarith only[ar,ja,aa])).2 bL⟩
     simp[lE]
  have BS:st t=∑n∈ov,(if(n:ℝ)≤2*X then no n else 0)*(n:ℂ)^(-(1+À*t)):=by
   simp only[st];calc∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,no n*(n:ℂ)^(-(1+À*t))=∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,(if(n:ℝ)≤2*X then no n else 0)*(n:ℂ)^(-(1+À*t)):=Å rfl fun n hn=>by rw[Η ((ã (by linarith only[ar,ja,aa])).1 (Ä.1 hn).2)]
   _=∑n∈ov,(if(n:ℝ)≤2*X then no n else 0)*(n:ℂ)^(-(1+À*t)):=by
    refine ϒ (fun n hn=>?_) (fun n hn sK=>?_);·rw[Ä]at hn⊢;refine⟨hn.1,Þ hn.2 (e0 ?_)⟩;have h1:1≤Ã (1/H):=ſ (by positivity);nlinarith only[h1,j9,ff]
    ·rw[Ä]at hn sK;have lE:¬(n:ℝ)≤2*X:=fun bL=>sK ⟨hn.1,(ã (by linarith only[ar,ja,aa])).2 bL⟩;simp[lE]
  have BT:vA t=∑n∈ov,sp n*(n:ℂ)^(-(1+À*t)):=by
   refine ϒ (fun n hn=>?_) (fun n hn sK=>?_)
   ·rw[mm,ĺ]at hn;rw[Ä];rcases hn with h1|h2;·rw[Ä]at h1;exact⟨h1.1,Þ h1.2 (e0 (by nlinarith only[ß (1/H),j9,ff]))⟩
    ·rw[Ä]at h2;exact⟨Þ (Nat.ceil_mono (by linarith only[ar,ja,aa])) h2.1,h2.2⟩
   ·suffices NN:sp n=0 by simp[NN]
    rw[w8];refine Ϡ fun p hp=>?_;have hV:p∈Ď Ü Ù:=(Á.1 hp).1;have bg:p∣n:=(Á.1 hp).2;have Κ:(0:ℝ)<p:=by exact_mod_cast(Á.1 hV).2.pos
    have iU:X≤(n:ℝ):=č.1 (Ä.1 hn).1;have fS:(n:ℝ)≤2*X*Ã (1/H):=(ã (by positivity)).1 (Ä.1 hn).2;have qL:(p:ℝ)*((n/p:ℕ):ℝ)=(n:ℝ):=by exact_mod_cast đ bg
    set v:=⌊H*Real.log (p:ℝ)⌋₊;have s1:(v:ℝ)/H≤Real.log (p:ℝ):=by
     rw[Č h9];have D7:0≤H*Real.log (p:ℝ):=by
      have lB:1≤(p:ℝ):=by exact_mod_cast(Á.1 hV).2.one_lt.le
      exact ag h9.le (ϳ lB)
     linarith only[þ D7,D7]
    have nB:Real.log (p:ℝ)<((v:ℝ)+1)/H:=by rw[su h9];have:=ö (H*Real.log (p:ℝ));linarith only[this]
    have kE:Ã ((v:ℝ)/H)≤(p:ℝ):=by rw[←ō Κ];exact ï.2 s1
    have tI:(p:ℝ)<Ã (((v:ℝ)+1)/H):=by rw[←ō Κ];exact ls.2 nB
    have tO:¬(n:ℝ)≤X*Ã (1/H):=by intro bL;apply sK;rw[mm,ĺ];left;exact Ä.2 ⟨(Ä.1 hn).1,(ã (by positivity)).2 bL⟩
    have pp:¬2*X≤(n:ℝ):=by intro wY;apply sK;rw[mm,ĺ];right;exact Ä.2 ⟨č.2 wY,(Ä.1 hn).2⟩
    push_neg at tO pp;have At:X≤(n:ℝ)∧(n:ℝ)≤2*X:=⟨iU,pp.le⟩;have Ja:X*Ã (-(v:ℝ)/H)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Ã (-(v:ℝ)/H):=by
     constructor
     ·have h1:X*Ã (-(v:ℝ)/H)*(p:ℝ)≤X*Ã (1/H):=by
       have K3:Ã (-(v:ℝ)/H)*(p:ℝ)≤Ã (1/H):=by
        have ψ:Ã (-(v:ℝ)/H)*Ã (((v:ℝ)+1)/H)=Ã (1/H):=by rw[←ī];congr 1;ring
        calc Ã (-(v:ℝ)/H)*(p:ℝ)≤Ã (-(v:ℝ)/H)*Ã (((v:ℝ)+1)/H):=by gcongr
        _=Ã (1/H):=ψ
       calc X*Ã (-(v:ℝ)/H)*(p:ℝ)=X*(Ã (-(v:ℝ)/H)*(p:ℝ)):=by ring
       _≤X*Ã (1/H):=by gcongr
      nlinarith only[qL,tO,h1]
     ·have h2:(n:ℝ)≤2*X*Ã (-(v:ℝ)/H)*(p:ℝ):=by
       have K3:(1:ℝ)≤Ã (-(v:ℝ)/H)*(p:ℝ):=by
        have ψ:Ã (-(v:ℝ)/H)*Ã ((v:ℝ)/H)=1:=by rw[←ī];simp[CN]
        calc(1:ℝ)=Ã (-(v:ℝ)/H)*Ã ((v:ℝ)/H):=ψ.symm
        _≤Ã (-(v:ℝ)/H)*(p:ℝ):=by gcongr
       nlinarith only[pp,K3,j9,ff]
      nlinarith only[qL,h2,Κ]
    simp[At,Ja]
  have xA:au t=∑n∈ov,(∑p∈(Ď Ü Ù).filter (fun p=>p∣n),let m:=n/p;let v:=⌊H*Real.log (p:ℝ)⌋₊;(if X*Ã (-(v:ℝ)/H)≤(m:ℝ)∧(m:ℝ)≤2*X*Ã (-(v:ℝ)/H)then f p*(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)else 0))*(n:ℂ)^(-(1+À*t)):=by
   have wy:∀p∈Ď Ü Ù,⌊H*Real.log (p:ℝ)⌋₊∈I1:=by intro p hp;have qL:=Ä.1 (Á.1 hp).1;have lB:Ü≤(p:ℝ):=č.1 qL.1;have il:(p:ℝ)≤Ù:=(ã pN.le).1 qL.2;rw[k3,jC,Ä];simp only[cx,b0,x7];exact⟨e0 (Ç (ç oO lB) h9.le),e0 (Ç (ç (by linarith only[ar,lB]) il) h9.le)⟩
   have LD:au t=∑p∈Ď Ü Ù,let v:=⌊H*Real.log (p:ℝ)⌋₊;∑m∈Â ⌈X*Ã (-(v:ℝ)/H)⌉₊ ⌊2*X*Ã (-(v:ℝ)/H)⌋₊,(f p*(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+À*t)):=by
    rw[uS];have dG:∀v∈I1,rs v t*sL v t=∑p∈(Ď Ü Ù).filter (fun p:ℕ=>⌊H*Real.log (p:ℝ)⌋₊=v),∑m∈Â ⌈X*Ã (-(v:ℝ)/H)⌉₊ ⌊2*X*Ã (-(v:ℝ)/H)⌋₊,(f p*(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+À*t)):=by intro v _;rw[Ft,ĸ];refine Å rfl fun p hp=>?_;rw[Fr,Ï];refine Å rfl fun m hm=>?_;have j7:0<p:=(Á.1 (Á.1 hp).1).2.pos;have f4:0< m:=î (Ī.2 (by positivity)) (Ä.1 hm).1;rw[cT p m j7 f4 t];ring
    dsimp only[au];rw[Å rfl dG];rw[←ŝ wy];refine Å rfl fun v _=>Å rfl fun p hp=>?_;have hv:⌊H*Real.log (p:ℝ)⌋₊=v:=(Á.1 hp).2;simp only[hv]
   rw[LD];have kz:∀p∈Ď Ü Ù,let v:=⌊H*Real.log (p:ℝ)⌋₊;(∑m∈Â ⌈X*Ã (-(v:ℝ)/H)⌉₊ ⌊2*X*Ã (-(v:ℝ)/H)⌋₊,(f p*(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+À*t)))=∑n∈ov,if p∣n then let m:=n/p;(if X*Ã (-(v:ℝ)/H)≤(m:ℝ)∧(m:ℝ)≤2*X*Ã (-(v:ℝ)/H)then f p*(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)else 0)*(n:ℂ)^(-(1+À*t))else 0:=by
    intro p hp;dsimp only;set v:=⌊H*Real.log (p:ℝ)⌋₊;have Κ:0<p:=(Á.1 hp).2.pos;have iS:(0:ℝ)<p:=by exact_mod_cast Κ
    have kE:Ã ((v:ℝ)/H)≤(p:ℝ):=by
     rw[←ō iS];apply ï.2;rw[Č h9];have lB:1≤(p:ℝ):=by exact_mod_cast(Á.1 hp).2.one_lt.le
     have G6:=þ (ag h9.le (ϳ lB));linarith only[G6]
    have tI:(p:ℝ)<Ã (((v:ℝ)+1)/H):=by rw[←ō iS];apply ls.2;rw[su h9];have iJ:=ö (H*Real.log (p:ℝ));linarith only[iJ]
    set fH:=Â ⌈X*Ã (-(v:ℝ)/H)⌉₊ ⌊2*X*Ã (-(v:ℝ)/H)⌋₊;have ua:fH.image (fun m=>p*m)⊆ov:=by
     intro n hn;rcases Ö.1 hn with⟨m,hm,rfl⟩;rw[Ä]at hm⊢;have fo:X*Ã (-(v:ℝ)/H)≤(m:ℝ):=č.1 hm.1;have oJ:(m:ℝ)≤2*X*Ã (-(v:ℝ)/H):=(ã (by positivity)).1 hm.2;constructor
     ·apply č.2;push_cast;have h1:(1:ℝ)≤(p:ℝ)*Ã (-(v:ℝ)/H):=by
       have ψ:Ã ((v:ℝ)/H)*Ã (-(v:ℝ)/H)=1:=by rw[←ī];simp[CN]
       calc(1:ℝ)=Ã ((v:ℝ)/H)*Ã (-(v:ℝ)/H):=ψ.symm
       _≤(p:ℝ)*Ã (-(v:ℝ)/H):=by gcongr
      nlinarith only[h1,fo,j9,ff]
     ·apply(ã (by positivity)).2;push_cast;have h2:(p:ℝ)*Ã (-(v:ℝ)/H)≤Ã (1/H):=by
       have ψ:Ã (((v:ℝ)+1)/H)*Ã (-(v:ℝ)/H)=Ã (1/H):=by rw[←ī];congr 1;ring
       calc(p:ℝ)*Ã (-(v:ℝ)/H)≤Ã (((v:ℝ)+1)/H)*Ã (-(v:ℝ)/H):=by gcongr
       _=Ã (1/H):=ψ
      nlinarith only[h2,oJ,j9,ff]
    symm;rw[←ϒ ua];·rw[Ĩ (fun a _ b _ gd=>cV Κ.ne' gd)];refine Å rfl fun m hm=>?_;rw[Ä]at hm;have fo:X*Ã (-(v:ℝ)/H)≤(m:ℝ):=č.1 hm.1;have oJ:(m:ℝ)≤2*X*Ã (-(v:ℝ)/H):=(ã (by positivity)).1 hm.2;simp[ks,cF m Κ,fo,oJ]
    ·intro n _ sK;by_cases bg:p∣n
     ·rw[Η bg];have DY:¬(X*Ã (-(v:ℝ)/H)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Ã (-(v:ℝ)/H)):=by rintro⟨h1,h2⟩;apply sK;exact Ö.2 ⟨n/p,Ä.2 ⟨č.2 h1,(ã (by positivity)).2 h2⟩,đ bg⟩
      simp[DY]
     ·simp[bg]
   rw[Å rfl kz,ÿ];refine Å rfl fun n _=>?_;rw[ĸ,Ŀ]
  rw[J',xA,BS,BT,←ü,←ü];refine Å rfl fun n hn=>?_;rw[←O4,←O4];congr 1;have iU:X≤(n:ℝ):=č.1 (Ä.1 hn).1;by_cases fS:(n:ℝ)≤2*X
  ·rw[Η fS,Η fS];have N':(∑p∈(Ď Ü Ù).filter (fun p=>p∣n),let m:=n/p;let v:=⌊H*Real.log (p:ℝ)⌋₊;if X*Ã (-(v:ℝ)/H)≤(m:ℝ)∧(m:ℝ)≤2*X*Ã (-(v:ℝ)/H)then f p*(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)else 0)+sp n=∑p∈(Ď Ü Ù).filter (fun p=>p∣n),f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ):=by rw[w8,←ü];refine Å rfl fun p _=>?_;have At:X≤(n:ℝ)∧(n:ℝ)≤2*X:=⟨iU,fS⟩;dsimp only;rw[Η At];split_ifs<;>ring
   have q6:(∑p∈(Ď Ü Ù).filter (fun p=>p∣n),let m:=n/p;let v:=⌊H*Real.log (p:ℝ)⌋₊;if X*Ã (-(v:ℝ)/H)≤(m:ℝ)∧(m:ℝ)≤2*X*Ã (-(v:ℝ)/H)then f p*(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)else 0)+no n+sp n=(∑p∈(Ď Ü Ù).filter (fun p=>p∣n),f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ))+no n:=by linear_combination N'
   rw[q6];have wl:(Ď Ü Ù).filter (fun p=>p^2∣n)⊆(Ď Ü Ù).filter (fun p=>p∣n):=by intro p hp;rw[Á]at hp⊢;exact⟨hp.1,c4 (iz p (by norm_num)) hp.2⟩
   have w7:no n=∑p∈(Ď Ü Ù).filter (fun p=>p∣n),if p^2∣n then S.indicator f n/((â Ü Ù n:ℕ):ℂ)-f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ)else 0:=by
    rw[AJ,←ϒ wl];·refine Å rfl fun p hp=>by rw[Η (Á.1 hp).2]
    ·intro p hp Iw;have dc:¬p^2∣n:=fun h=>Iw (Á.2 ⟨(Á.1 hp).1,h⟩);rw[Ŧ dc]
   rw[w7,←ü];have s9:∀p∈(Ď Ü Ù).filter (fun p=>p∣n),f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ)+(if p^2∣n then S.indicator f n/((â Ü Ù n:ℕ):ℂ)-f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ)else 0)=S.indicator f n/((â Ü Ù n:ℕ):ℂ):=by
    intro p hp;by_cases fn:p^2∣n;·rw[Η fn];ring
    ·rw[Ŧ fn,eu];have hV:p∈Ď Ü Ù:=(Á.1 hp).1;have bg:p∣n:=(Á.1 hp).2;have aK:p.Prime:=(Á.1 hV).2;have nN:¬p∣n/p:=by intro h;apply fn;rcases h with⟨k,hk⟩;refine⟨k,?_⟩;have h1:=đ bg;rw[hk]at h1;linarith only[h1]
     have M7:â Ü Ù n=â Ü Ù (n/p)+1:=by
      conv_lhs=>rw[←đ bg]
      exact bv hV nN
     rw[M7];congr 1;have qN:n∈S↔n/p∈Ŗ X Ü Ù:=by
      simp only[S,Ŗ,ya];constructor
      ·intro h j vR hQ;obtain⟨q,hq,K0,GV,GU⟩:=h.2.2 j (by omega) hQ;have Im:q≠p:=by intro ψ;subst ψ;have M5:(q:ℝ)≤Ù:=(ã pN.le).1 (Ä.1 (Á.1 hV).1).2;have iJ:=fG CI ja vR;have ww:KF j=cx Ü Ù j:=rfl;linarith only[GV,M5,iJ,ww]
       have DH:q∣n/p:=by
        rw[←đ bg]at K0;rcases hq.dvd_mul.1 K0 with pf|ty;·exact absurd ((ľ hq aK).1 pf) Im
        ·exact ty
       exact⟨q,hq,DH,GV,GU⟩
      ·intro h;refine⟨iU,fS,fun j kl hQ=>?_⟩;by_cases hj:j=1;·subst hj;have qL:=Ä.1 (Á.1 hV).1;exact⟨p,aK,bg,by simpa[KF]using č.1 qL.1,by simpa[KE]using(ã pN.le).1 qL.2⟩
       ·obtain⟨q,hq,ty,GV,GU⟩:=h j (by omega) hQ;exact⟨q,hq,c4 ty (Nat.div_dvd_of_dvd bg),GV,GU⟩
     by_cases wK:n/p∈Ŗ X Ü Ù;·rw[sy wK,sy (qN.2 wK),←Jj p (n/p),đ bg]
     ·rw[gb wK,gb (fun h=>wK (qN.1 h)),bu]
   rw[Å rfl s9,ù,Ħ];change S.indicator f n=((â Ü Ù n:ℕ):ℂ)*(S.indicator f n/((â Ü Ù n:ℕ):ℂ));by_cases yC:n∈S
   ·have iT:0<â Ü Ù n:=by obtain⟨p,hp,bg,lB,il⟩:=yC.2.2 1 b4 (by simpa[KE]using Bm);simp only[KF,KE,x7]at lB il;refine dJ.2 ⟨p,Á.2 ⟨Á.2 ⟨Ä.2 ⟨č.2 lB,(ã pN.le).2 il⟩,hp⟩,bg⟩⟩
    have Ix:((â Ü Ù n:ℕ):ℂ)≠0:=by exact_mod_cast iT.ne'
    rw[mul_div_cancel₀ _ Ix]
   ·simp[gb yC]
  ·rw[Ŧ fS,Ŧ fS,eu,w8,←ü];symm;refine Ϡ fun p _=>?_;have DZ:¬(X≤(n:ℝ)∧(n:ℝ)≤2*X):=fun h=>fS h.2;dsimp only;rw[Ŧ DZ];split_ifs<;>ring
 have md:cO lJ:=by
  have ψ:lJ=jh∩⋂v∈KI,{t:ℝ|‖∑p∈((Â ⌈max Ü (Ã ((v:ℝ)/vx))⌉₊ ⌊min Ù (Ã (((v+1:ℕ):ℝ)/vx))⌋₊).filter ŋ),f p*(p:ℂ)^(-(1+À*t))‖≤Ã (-(1/8:ℝ)*(v:ℝ)/vx)}:=by ext t;simp[lJ]
  rw[ψ];exact pI.inter (dI _ fun v _=>Go (fv f _ _).measurable Gn)
 have cu:lJ⊆ĝ (-T) T:=fun t ht=>se ht.1;have gU:∀(I:Ĉ ℕ)(c:ℕ→ℂ),(∀m∈I,0< m)→ŭ (fun t:ℝ=>‖∑m∈I,c m*(m:ℂ)^(-(1+À*t))‖^2):=fun I c hI=>jz I c hI;have BR:Ĥ (fun t=>‖ss t‖^2) lJ Û:=(gU _ _ fun m hm=>î (Ī.2 ax) (Ä.1 hm).1).continuousOn.integrableOn_Icc.mono_set cu;have oo:Ĥ (fun t=>‖st t‖^2) (ĝ (-T) T) Û:=(gU _ _ fun m hm=>î (Ī.2 ax) (Ä.1 hm).1).continuousOn.integrableOn_Icc;have or:Ĥ (fun t=>‖vA t‖^2) (ĝ (-T) T) Û:=(gU _ _ fun m hm=>by
  rw[mm,ĺ]at hm;rcases hm with h1|h2;·exact î (Ī.2 ax) (Ä.1 h1).1
  ·exact î (Ī.2 (by linarith only[ar,ja,aa])) (Ä.1 h2).1).continuousOn.integrableOn_Icc;have pS:ŭ (fun t=>‖au t‖^2):=by
  apply rB _ 2;apply Continuous.norm;apply ς;intro v _;apply dL
  ·apply ς;intro p hp;have j7:0<p:=(Á.1 (Á.1 hp).1).2.pos;have:(fun t:ℝ=>f p*(p:ℂ)^(-(1+À*t)))=fun t=>f p*((p:ℂ)⁻¹*Ë (↑(-(t*Real.log p))*I)):=funext fun t=>by rw[ż p j7 t]
   rw[this];fun_prop
  ·apply ς;intro m hm;have f4:0< m:=î (Ī.2 (by positivity)) (Ä.1 hm).1;have:(fun t:ℝ=>((Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ))*(m:ℂ)^(-(1+À*t)))=fun t=>((Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ))*((m:ℂ)⁻¹*Ë (↑(-(t*Real.log m))*I)):=funext fun t=>by rw[ż m f4 t]
   rw[this];fun_prop
 have mf:Ĥ (fun t=>‖au t‖^2) lJ Û:=pS.continuousOn.integrableOn_Icc.mono_set cu;have mK:∫t in lJ,‖ss t‖^2≤3*(∫t in lJ,‖au t‖^2)+3*(∫t in(-T)..T,‖st t‖^2)+3*(∫t in(-T)..T,‖vA t‖^2):=by
  have tz:∀t∈lJ,‖ss t‖^2≤3*‖au t‖^2+3*‖st t‖^2+3*‖vA t‖^2:=by intro t _;rw[i6 t];exact g2 _ _ _
  have Jd:Ĥ (fun t=>3*‖au t‖^2) lJ Û:=mf.const_mul 3;have Jc:Ĥ (fun t=>3*‖st t‖^2) lJ Û:=(oo.mono_set cu).const_mul 3;have Lh:Ĥ (fun t=>3*‖vA t‖^2) lJ Û:=(or.mono_set cu).const_mul 3;have Ew:Ĥ (fun t=>3*‖au t‖^2+3*‖st t‖^2) lJ Û:=Jd.add Jc;have Ev:Ĥ (fun t=>3*‖au t‖^2+3*‖st t‖^2+3*‖vA t‖^2) lJ Û:=Ew.add Lh;have h1:=ĭ BR Ev md tz;rw[aZ Ew Lh,aZ Jd Jc,Ē,Ē,Ē]at h1;have Kh:∫t in lJ,‖st t‖^2≤∫t in(-T)..T,‖st t‖^2:=by rw[ų (by linarith only[j9]),←Ť];exact ŉ oo (ú fun _=>ĥ _) (ú cu)
  have Hs:∫t in lJ,‖vA t‖^2≤∫t in(-T)..T,‖vA t‖^2:=by rw[ų (by linarith only[j9]),←Ť];exact ŉ or (ú fun _=>ĥ _) (ú cu)
  linarith only[h1,Kh,Hs]
 have xO:∫t in(-T)..T,‖st t‖^2≤1024*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by
  have iX:=d0 (Â ⌈X⌉₊ ⌊2*X⌋₊) X (2*X) T ax (by linarith only[ar,ja,aa]) CH (fun m hm=>⟨č.1 (Ä.1 hm).1,(ã (by linarith only[ar,ja,aa])).1 (Ä.1 hm).2⟩) no;have l_:∀n,‖no n‖≤2:=fun n=>by
   by_cases ϯ:((Ď Ü Ù).filter (fun p=>p^2∣n)).Nonempty
   ·have χ:(Ď Ü Ù).filter (fun p=>p^2∣n)⊆(Ď Ü Ù).filter (fun p=>p∣n):=by intro p hp;rw[Á]at hp⊢;exact⟨hp.1,c4 (iz p (by norm_num)) hp.2⟩
    have dg:((Ď Ü Ù).filter (fun p=>p^2∣n)).card≤â Ü Ù n:=ą χ;have iT:(0:ℝ)<â Ü Ù n:=by have:0<((Ď Ü Ù).filter (fun p=>p^2∣n)).card:=dJ.2 ϯ;exact_mod_cast(î this dg)
    calc‖no n‖≤∑p∈(Ď Ü Ù).filter (fun p=>p^2∣n),‖S.indicator f n/((â Ü Ù n:ℕ):ℂ)-f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ)‖:=ď _ _
    _≤∑_p∈(Ď Ü Ù).filter (fun p=>p^2∣n),(2/(â Ü Ù n:ℝ)):=by
     refine È fun p hp=>?_;have hV:p∈Ď Ü Ù:=(Á.1 hp).1;have fn:p^2∣n:=(Á.1 hp).2;have bg:p∣n:=c4 (iz p (by norm_num)) fn;have zZ:p∣n/p:=by
      rcases fn with⟨k,hk⟩;refine⟨k,?_⟩;have j7:0<p:=(Á.1 hV).2.pos;have h1:p*(n/p)=p*(p*k):=by rw[đ bg,hk];ring
      exact cV j7.ne' h1
     have z8:â Ü Ù n=â Ü Ù (n/p):=by
      conv_lhs=>rw[←đ bg]
      exact c9 hV zZ
     have h1:‖S.indicator f n/((â Ü Ù n:ℕ):ℂ)‖≤1/(â Ü Ù n:ℝ):=by
      rw[ϭ,ģ];have Pf:‖S.indicator f n‖≤1:=by by_cases h:n∈S<;>simp[fO,h,px n]
      gcongr
     have h2:‖f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ)‖≤1/(â Ü Ù n:ℝ):=by
      rw[ϭ,Đ,ģ];have IB:‖f p‖*‖(Ŗ X Ü Ù).indicator f (n/p)‖≤1:=by
       have ha:‖(Ŗ X Ü Ù).indicator f (n/p)‖≤1:=by by_cases h:n/p∈Ŗ X Ü Ù<;>simp[fO,h,px _]
       nlinarith only[px p,Ć (f p),Ć ((Ŗ X Ü Ù).indicator f (n/p)),px,ha]
      have bL:(â Ü Ù n:ℝ)≤((â Ü Ù (n/p)+1:ℕ):ℝ):=by rw[z8];push_cast;linarith only[]
      calc‖f p‖*‖(Ŗ X Ü Ù).indicator f (n/p)‖/((â Ü Ù (n/p)+1:ℕ):ℝ)≤1/((â Ü Ù (n/p)+1:ℕ):ℝ):=by gcongr
      _≤1/(â Ü Ù n:ℝ):=Ý iT bL
     have Hx:1/(â Ü Ù n:ℝ)+1/(â Ü Ù n:ℝ)=2/(â Ü Ù n:ℝ):=by ring
     exact(ŧ _ _).trans (by linarith only[h1,h2,Hx])
    _=(((Ď Ü Ù).filter (fun p=>p^2∣n)).card:ℝ)*(2/(â Ü Ù n:ℝ)):=by simp
    _≤(â Ü Ù n:ℝ)*(2/(â Ü Ù n:ℝ)):=by gcongr
    _=2:=by field_simp
   ·simp only[AJ,Ĳ.1 ϯ,ĳ,fp];norm_num
  have wi:∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,‖no n‖^2/(n:ℝ)^2≤16/(X*Ü):=by
   have bR:∀n∈Â ⌈X⌉₊ ⌊2*X⌋₊,‖no n‖^2/(n:ℝ)^2≤∑p∈Ď Ü Ù,if p^2∣n then(4:ℝ)/X^2 else 0:=by
    intro n hn;by_cases Jp:∃p∈Ď Ü Ù,p^2∣n
    ·rcases Jp with⟨fu,DK,zH⟩;have h1:(4:ℝ)/X^2≤∑p∈Ď Ü Ù,if p^2∣n then(4:ℝ)/X^2 else 0:=by have:=Finset.single_le_sum (f:=fun p=>if p^2∣n then(4:ℝ)/X^2 else 0) (fun p _=>by split_ifs<;>positivity) DK;simpa[zH]using this
     refine Þ ?_ h1;have Nc:X≤(n:ℝ):=č.1 (Ä.1 hn).1;have h2:‖no n‖^2≤4:=by nlinarith only[l_ n,Ć (no n),l_]
     calc‖no n‖^2/(n:ℝ)^2≤4/(n:ℝ)^2:=by gcongr
     _≤4/X^2:=by gcongr
    ·push_neg at Jp;have h0:no n=0:=by rw[AJ];refine Ϡ fun p hp=>?_;exact absurd (Á.1 hp).2 (Jp p (Á.1 hp).1)
     rw[h0,fp,fI (by norm_num),zero_div];exact ā fun p _=>by split_ifs<;>positivity
   calc∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,‖no n‖^2/(n:ℝ)^2≤∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,∑p∈Ď Ü Ù,if p^2∣n then(4:ℝ)/X^2 else 0:=È bR
   _=∑p∈Ď Ü Ù,∑n∈Â ⌈X⌉₊ ⌊2*X⌋₊,if p^2∣n then(4:ℝ)/X^2 else 0:=ÿ
   _≤∑p∈Ď Ü Ù,(2*X/(p:ℝ)^2)*(4/X^2):=by
    refine È fun p hp=>?_;rw[←Ŀ,ù,Ħ];refine Ð ?_ (by positivity);have j7:0<p^2:=Ş (Á.1 hp).2.pos 2;have ϥ:((Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>p^2∣n)).card≤⌊2*X⌋₊/p^2:=by
     have χ:(Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>p^2∣n)⊆(Â 1 (⌊2*X⌋₊/p^2)).image (fun k=>p^2*k):=by
      intro n hn;rw[Á,Ä]at hn;rcases hn.2 with⟨k,rfl⟩;refine Ö.2 ⟨k,Ä.2 ⟨?_,?_⟩,rfl⟩;·have tN:0<p^2*k:=î (Ī.2 ax) hn.1.1;exact oX tN
      ·exact(dp j7).2 (by linarith only[hn.1.2,hn])
     exact(ą χ).trans (Ũ.trans (by simp))
    have as:((⌊2*X⌋₊/p^2:ℕ):ℝ)≤2*X/(p:ℝ)^2:=by
     have Iv:(0:ℝ)<(p:ℝ)^2:=by exact_mod_cast j7
     rw[ě Iv];have h1:((⌊2*X⌋₊/p^2:ℕ):ℝ)*((p^2:ℕ):ℝ)≤(⌊2*X⌋₊:ℝ):=by exact_mod_cast eg ⌊2*X⌋₊ (p^2)
     have h2:(⌊2*X⌋₊:ℝ)≤2*X:=þ (by linarith only[ar,ja,aa]);push_cast at h1;linarith only[h2,h1]
    exact Þ (by exact_mod_cast ϥ) as
   _=(8/X)*∑p∈Ď Ü Ù,(1:ℝ)/(p:ℝ)^2:=by rw[Ï];refine Å rfl fun p _=>by field_simp;ring
   _≤(8/X)*(2/Ü):=by gcongr;exact eO (by linarith only[ar]) Ù
   _=16/(X*Ü):=by ring
  have JY:1/Ü≤Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ):=by
   have h1:Ü^(1/12:ℝ)≤Ü:=by
    calc Ü^(1/12:ℝ)≤Ü^(1:ℝ):=Ì (by linarith only[ar]) (by norm_num)
    _=Ü:=İ _
   have h2:(1:ℝ)≤Real.log Ù^(1/3:ℝ):=aP mT (by norm_num);calc 1/Ü≤1/Ü^(1/12:ℝ):=Ý (by positivity) h1
   _≤Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ):=by gcongr
  have Bd:T/X+2≤2*(T/(X/Ù)+1):=by
   have h1:T/X≤T/(X/Ù):=by rw[ĵ ax (by positivity)];have:X/Ù≤X:=bc ax.le (by linarith only[ar,ja]);nlinarith only[this,j9]
   have h2:0≤T/(X/Ù):=by positivity
   linarith only[h1,h2]
  calc∫t in(-T)..T,‖st t‖^2≤16*(T+2*X)*(16/(X*Ü)):=iX.trans (Ç wi (by positivity))
  _=256*(T/X+2)*(1/Ü):=by field_simp;ring
  _≤256*(2*(T/(X/Ù)+1))*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by gcongr
  _≤1024*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by
   have:0≤(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by positivity
   linarith only[this]
 have xP:∫t in(-T)..T,‖vA t‖^2≤10000*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by
  have EI:Ã (1/H)≤3:=by have:=ώ (u:=1/H) (by positivity) (ϟ eX h9.le);have h1:1/H≤1:=ϟ eX h9.le;linarith only[this,h1]
  have iX:=d0 ox X (6*X) T ax (by linarith only[ar,ja,aa]) CH (fun m hm=>by
   rw[mm,ĺ]at hm;rcases hm with h1|h2;·rw[Ä]at h1;exact⟨č.1 h1.1,Þ ((ã (by positivity)).1 h1.2) (by nlinarith only[ar,ja,aa,EI,j9,ff])⟩
   ·rw[Ä]at h2;exact⟨Þ (by linarith only[ar,ja,aa]) (č.1 h2.1),Þ ((ã (by positivity)).1 h2.2) (by nlinarith only[EI,j9,ff])⟩) sp;have l':∀n,‖sp n‖≤1:=fun n=>by
   by_cases ϯ:((Ď Ü Ù).filter (fun p=>p∣n)).Nonempty
   ·have iT:(0:ℝ)<â Ü Ù n:=by exact_mod_cast dJ.2 ϯ
    calc‖sp n‖≤∑p∈(Ď Ü Ù).filter (fun p=>p∣n),‖((if X≤(n:ℝ)∧(n:ℝ)≤2*X then(1:ℂ)else 0)-(if X*Ã (-(⌊H*Real.log (p:ℝ)⌋₊:ℝ)/H)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Ã (-(⌊H*Real.log (p:ℝ)⌋₊:ℝ)/H)then(1:ℂ)else 0))*(f p*(Ŗ X Ü Ù).indicator f (n/p)/((â Ü Ù (n/p)+1:ℕ):ℂ))‖:=ď _ _
    _≤∑_p∈(Ď Ü Ù).filter (fun p=>p∣n),(1/(â Ü Ù n:ℝ)):=by
     refine È fun p hp=>?_;rw[Đ,ϭ,Đ,ģ];have Jv:‖(if X≤(n:ℝ)∧(n:ℝ)≤2*X then(1:ℂ)else 0)-(if X*Ã (-(⌊H*Real.log (p:ℝ)⌋₊:ℝ)/H)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Ã (-(⌊H*Real.log (p:ℝ)⌋₊:ℝ)/H)then(1:ℂ)else 0)‖≤1:=by split_ifs<;>simp
     have IB:‖f p‖*‖(Ŗ X Ü Ù).indicator f (n/p)‖≤1:=by
      have ha:‖(Ŗ X Ü Ù).indicator f (n/p)‖≤1:=by by_cases h:n/p∈Ŗ X Ü Ù<;>simp[fO,h,px _]
      nlinarith only[px p,Ć (f p),Ć ((Ŗ X Ü Ù).indicator f (n/p)),px,ha]
     have z7:â Ü Ù n≤â Ü Ù (n/p)+1:=by
      have hV:p∈Ď Ü Ù:=(Á.1 hp).1;have bg:p∣n:=(Á.1 hp).2;conv_lhs=>rw[←đ bg]
      by_cases h:p∣n/p;·rw[c9 hV h];omega
      ·rw[bv hV h]
     have wC:(â Ü Ù n:ℝ)≤((â Ü Ù (n/p)+1:ℕ):ℝ):=by exact_mod_cast z7
     calc‖(if X≤(n:ℝ)∧(n:ℝ)≤2*X then(1:ℂ)else 0)-(if X*Ã (-(⌊H*Real.log (p:ℝ)⌋₊:ℝ)/H)≤((n/p:ℕ):ℝ)∧((n/p:ℕ):ℝ)≤2*X*Ã (-(⌊H*Real.log (p:ℝ)⌋₊:ℝ)/H)then(1:ℂ)else 0)‖*(‖f p‖*‖(Ŗ X Ü Ù).indicator f (n/p)‖/((â Ü Ù (n/p)+1:ℕ):ℝ))≤1*(1/((â Ü Ù (n/p)+1:ℕ):ℝ)):=by gcongr
     _=1/((â Ü Ù (n/p)+1:ℕ):ℝ):=ŀ _
     _≤1/(â Ü Ù n:ℝ):=Ý iT wC
    _=(â Ü Ù n:ℝ)*(1/(â Ü Ù n:ℝ)):=by simp[â]
    _=1:=by field_simp
   ·simp only[w8,Ĳ.1 ϯ,ĳ,fp];norm_num
  have Ki:(ox.card:ℝ)≤8*X/H:=by
   have fe:∀a b:ℝ,0≤a→a≤b→((Â ⌈a⌉₊ ⌊b⌋₊).card:ℝ)≤b-a+1:=by
    intro a b ha gd;rw[Ŏ];by_cases bL:⌈a⌉₊≤⌊b⌋₊+1;·rw[η bL,ţ,Ţ];linarith only[am a,þ (Þ ha gd),ha,gd]
    ·have:⌊b⌋₊+1-⌈a⌉₊=0:=ry (le_of_not_ge bL);rw[this,oy];linarith only[gd]
   have h1:((Â ⌈X⌉₊ ⌊X*Ã (1/H)⌋₊).card:ℝ)≤X*(Ã (1/H)-1)+1:=by have:=fe X (X*Ã (1/H)) ax.le (by nlinarith only[ſ (show(0:ℝ)≤1/H by positivity),eX,j9,ff]);linarith only[this]
   have h2:((Â ⌈2*X⌉₊ ⌊2*X*Ã (1/H)⌋₊).card:ℝ)≤2*X*(Ã (1/H)-1)+1:=by have:=fe (2*X) (2*X*Ã (1/H)) (by linarith only[ar,ja,aa]) (by nlinarith only[ſ (show(0:ℝ)≤1/H by positivity),eX,j9,ff]);linarith only[this]
   have Ll:Ã (1/H)-1≤2/H:=by have h:=ώ (u:=1/H) (by positivity) (ϟ eX h9.le);linarith only[show 2*(1/H)=2/H by ring,h]
   have Ky:(1:ℝ)≤X/H:=(fL h9).2 xK;have zv:(ox.card:ℝ)≤((Â ⌈X⌉₊ ⌊X*Ã (1/H)⌋₊).card:ℝ)+((Â ⌈2*X⌉₊ ⌊2*X*Ã (1/H)⌋₊).card:ℝ):=by exact_mod_cast dq _ _
   have a7:3*X*(Ã (1/H)-1)≤6*X/H:=by
    calc 3*X*(Ã (1/H)-1)≤3*X*(2/H):=by gcongr
    _=6*X/H:=by ring
   have PJ:X*(Ã (1/H)-1)+2*X*(Ã (1/H)-1)=3*X*(Ã (1/H)-1):=by ring
   have OE:6*X/H+2*(X/H)=8*X/H:=by ring
   linarith only[h1,h2,Ky,zv,a7,OE]
  have wj:∑n∈ox,‖sp n‖^2/(n:ℝ)^2≤8/(X*H):=by
   calc
   ∑n∈ox,‖sp n‖^2/(n:ℝ)^2≤∑_n∈ox,(1/X^2):=by
    refine È fun n hn=>?_;have Nc:X≤(n:ℝ):=by
     rw[mm,ĺ]at hn;rcases hn with h1|h2;·exact č.1 (Ä.1 h1).1
     ·linarith only[č.1 (Ä.1 h2).1,ar,ja,aa,h2]
    have h1:‖sp n‖^2≤1:=by nlinarith only[l' n,Ć (sp n),l']
    calc‖sp n‖^2/(n:ℝ)^2≤1/(n:ℝ)^2:=by gcongr
    _≤1/X^2:=by gcongr
   _=(ox.card:ℝ)*(1/X^2):=by simp
   _≤(8*X/H)*(1/X^2):=by gcongr
   _=8/(X*H):=by field_simp
  have Kz:1/H=Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ):=by rw[xJ];field_simp
  have Bd:T/X+6≤6*(T/(X/Ù)+1):=by
   have h1:T/X≤T/(X/Ù):=by rw[ĵ ax (by positivity)];have:X/Ù≤X:=bc ax.le (by linarith only[ar,ja]);nlinarith only[this,j9]
   have h2:0≤T/(X/Ù):=by positivity
   linarith only[h1,h2]
  calc∫t in(-T)..T,‖vA t‖^2≤16*(T+6*X)*(8/(X*H)):=iX.trans (Ç wj (by positivity))
  _=128*(T/X+6)*(1/H):=by field_simp;ring
  _≤128*(6*(T/(X/Ù)+1))*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by rw[Kz];gcongr
  _≤10000*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by
   have:0≤(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by positivity
   linarith only[this]
 have uR:∫t in lJ,‖au t‖^2≤100000*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by
  have xu:∀t∈lJ,∀v∈I1,‖rs v t‖≤2*Ã (-(1/8:ℝ)*(v:ℝ)/H):=by
   intro t ht v hv;have ik:‖bt f Ü Ù 1 v t‖≤Ã (-(1/8:ℝ)*(v:ℝ)/H):=by
    have MQ:v∈KI:=by simpa[k3,jC,cx,b0,mi,gG,vx,KI]using hv
    have:=ht.2 v MQ;simpa[bt,cx,b0,mi,gG,vx]using this
   set S_half:=(Ď Ü Ù).filter (fun p:ℕ=>⌊H*Real.log (p:ℝ)⌋₊=v);set S_poly:=(Â ⌈max (cx Ü Ù 1) (Ã ((v:ℝ)/H))⌉₊ ⌊min (b0 Ù 1) (Ã (((v+1:ℕ):ℝ)/H))⌋₊).filter ŋ;have wm:S_half⊆S_poly:=by
    intro p hp;have hV:=(Á.1 hp).1;have l0:=(Á.1 hp).2;have aK:=(Á.1 hV).2;have qL:=Ä.1 (Á.1 hV).1;have lB:Ü≤(p:ℝ):=č.1 qL.1;have il:(p:ℝ)≤Ù:=(ã pN.le).1 qL.2;have iS:(0:ℝ)<p:=by linarith only[ar,lB]
    have s1:Ã ((v:ℝ)/H)≤(p:ℝ):=by
     rw[←ō iS];apply ï.2;rw[Č h9,←l0];have DW:(1:ℝ)≤(p:ℝ):=by exact_mod_cast aK.one_lt.le
     linarith only[þ (ag h9.le (ϳ DW)),h9,DW]
    have nB:(p:ℝ)≤Ã (((v+1:ℕ):ℝ)/H):=by rw[←ō iS];apply ï.2;rw[ě h9,ţ,Ţ,←l0,ġ];exact(ö _).le
    refine Á.2 ⟨Ä.2 ⟨č.2 (ni (by simpa[cx]using lB) s1),(ã (ld (by simpa[b0]using pN.le) (ß _).le)).2 (ld (by simpa[b0]using il) nB)⟩,aK⟩
   have pA:(S_poly\S_half).card≤1:=by
    rw[iL];intro p hp q hq;have ww:∀r∈S_poly\S_half,(r:ℝ)=Ã (((v+1:ℕ):ℝ)/H):=by
     intro r hr;have KX:=(Ϣ.1 hr).1;have M0:=(Ϣ.1 hr).2;have tx:=(Á.1 KX).2;have KW:=Ä.1 (Á.1 KX).1;have oI:max Ü (Ã ((v:ℝ)/H))≤(r:ℝ):=by simpa[cx]using č.1 KW.1
     have Ii:(r:ℝ)≤ min Ù (Ã (((v+1:ℕ):ℝ)/H)):=by simpa[b0]using(ã (ld (by simpa[b0]using pN.le) (ß _).le)).1 KW.2
     have gt:(0:ℝ)<r:=by linarith only[Þ (Ζ _ _) oI,ar,oI]
     have qS:(v:ℝ)≤H*Real.log (r:ℝ):=by have:=ç (ß _) (Þ (Ž _ _) oI);rw[ķ,Č h9]at this;linarith only[this]
     have wL:H*Real.log (r:ℝ)≤(v:ℝ)+1:=by have:=ç gt (Þ Ii (bk _ _));rw[ķ,ě h9]at this;push_cast at this;linarith only[this]
     have D2:⌊H*Real.log (r:ℝ)⌋₊≠v:=by intro ψ;apply M0;refine Á.2 ⟨Á.2 ⟨Ä.2 ⟨č.2 (Þ (Ζ _ _) oI),(ã pN.le).2 (Þ Ii (b3 _ _))⟩,tx⟩,ψ⟩
     have AA:(v:ℝ)+1≤H*Real.log (r:ℝ):=by by_contra iJ;push_neg at iJ;apply D2;exact x6 (Nat.le_of_lt_succ ((Nat.floor_lt (by linarith only[qS])).2 (by push_cast;linarith only[iJ]))) (cW qS)
     have w6:Real.log (r:ℝ)=((v+1:ℕ):ℝ)/H:=by rw[eq_div_iff h9.ne'];push_cast;linarith only[AA,wL]
     rw[←ō gt,w6]
    have Kf:(p:ℝ)=(q:ℝ):=(ww p hp).trans (ww q hq).symm;exact_mod_cast Kf
   have ip:‖bt f Ü Ù 1 v t-rs v t‖≤Ã (-(v:ℝ)/H):=by
    have cr:bt f Ü Ù 1 v t-rs v t=∑p∈S_poly\S_half,f p*(p:ℂ)^(-(1+À*t)):=by rw[bt,Ft,←sP wm];ring
    rw[cr];calc‖∑p∈S_poly\S_half,f p*(p:ℂ)^(-(1+À*t))‖≤∑p∈S_poly\S_half,‖f p*(p:ℂ)^(-(1+À*t))‖:=ď _ _
    _≤∑_p∈S_poly\S_half,Ã (-(v:ℝ)/H):=by
     refine È fun p hp=>?_;have hV:=(Ϣ.1 hp).1;have aK:=(Á.1 hV).2;have qL:=Ä.1 (Á.1 hV).1;have DQ:Ã ((v:ℝ)/H)≤(p:ℝ):=Þ (Ž _ _) (č.1 qL.1);rw[ż p aK.pos t,Đ,Đ,ý,œ,lQ,ģ];have gw:(p:ℝ)⁻¹≤Ã (-(v:ℝ)/H):=by rw[CN,aE];exact et (ß _) DQ
     have rY:(0:ℝ)≤(p:ℝ)⁻¹:=by positivity
     nlinarith only[px p,Ć (f p),gw,rY,px]
    _=((S_poly\S_half).card:ℝ)*Ã (-(v:ℝ)/H):=by simp
    _≤1*Ã (-(v:ℝ)/H):=by gcongr;exact_mod_cast pA
    _=Ã (-(v:ℝ)/H):=ŀ _
   have km:Ã (-(v:ℝ)/H)≤Ã (-(1/8:ℝ)*(v:ℝ)/H):=by
    apply ï.2;have:(0:ℝ)≤(v:ℝ)/H:=by positivity
    linarith only[show-(v:ℝ)/H=-((v:ℝ)/H)by ring,show-(1/8:ℝ)*(v:ℝ)/H=-(1/8:ℝ)*((v:ℝ)/H)by ring,this]
   have fz:‖rs v t‖≤‖bt f Ü Ù 1 v t‖+‖bt f Ü Ù 1 v t-rs v t‖:=by have:=ŧ (bt f Ü Ù 1 v t) (bt f Ü Ù 1 v t-rs v t);simpa using this
   linarith only[ik,ip,km,fz]
  have pg:∀t∈lJ,‖au t‖^2≤(I1.card:ℝ)*∑v∈I1,4*Ã (-(1/4:ℝ)*(v:ℝ)/H)*‖sL v t‖^2:=by
   intro t ht;have h1:‖au t‖^2≤(I1.card:ℝ)*∑v∈I1,‖rs v t*sL v t‖^2:=by
    calc‖au t‖^2≤(∑v∈I1,‖rs v t*sL v t‖)^2:=Í (Ć _) (ď _ _) 2
    _≤(I1.card:ℝ)*∑v∈I1,‖rs v t*sL v t‖^2:=by have:=ru (s:=I1) (f:=fun v=>‖rs v t*sL v t‖);simpa[Ħ]using this
   refine h1.trans (Ç (È fun v hv=>?_) (by positivity));rw[Đ,š];have hq:=xu t ht v hv;have GU:‖rs v t‖^2≤4*Ã (-(1/4:ℝ)*(v:ℝ)/H):=by
    have nm:Ã (-(1/8:ℝ)*(v:ℝ)/H)^2=Ã (-(1/4:ℝ)*(v:ℝ)/H):=by rw[sq,←ī];congr 1;ring
    calc‖rs v t‖^2≤(2*Ã (-(1/8:ℝ)*(v:ℝ)/H))^2:=Í (Ć _) hq 2
    _=4*Ã (-(1/8:ℝ)*(v:ℝ)/H)^2:=by ring
    _=4*Ã (-(1/4:ℝ)*(v:ℝ)/H):=by rw[nm]
   gcongr
  have m3:∀v∈I1,Ĥ (fun t=>‖sL v t‖^2) (ĝ (-T) T) Û:=fun v _=>(gU _ _ fun m hm=>î (Ī.2 (by positivity)) (Ä.1 hm).1).continuousOn.integrableOn_Icc;have mV:∫t in lJ,‖au t‖^2≤(I1.card:ℝ)*∑v∈I1,4*Ã (-(1/4:ℝ)*(v:ℝ)/H)*∫t in(-T)..T,‖sL v t‖^2:=by have qQ:=ĭ mf ((v8 I1 fun v hv=>((m3 v hv).mono_set cu).const_mul _).const_mul (I1.card:ℝ)) md pg;rw[Ē,bJ I1 fun v hv=>((m3 v hv).mono_set cu).const_mul _]at qQ;refine qQ.trans (Ç (È fun v hv=>?_) (by positivity));rw[Ē];refine Ç ?_ (by positivity);rw[ų (by linarith),←Ť];exact ŉ (m3 v hv) (ú fun _=>ĥ _) (ú cu)
  have Bk:∀v∈I1,∫t in(-T)..T,‖sL v t‖^2≤64*(T/(X/Ù)+1):=by
   intro v hv;set A:=X*Ã (-(v:ℝ)/H)with F3;have p5:0<A:=by positivity
   have nB:(v:ℝ)/H≤Real.log Ù:=by
    rw[Č h9];have h1:(v:ℝ)≤(⌊H*Real.log Ù⌋₊:ℝ):=by exact_mod_cast(Ä.1 (by simpa[k3,jC,b0]using hv)).2
    linarith[þ (ag h9.le (Þ PX mT))]
   have ou:X/Ù≤A:=by rw[F3,ϝ];refine Ç ?_ ax.le;rw[CN,aE];exact et (ß _) (by rw[←ō pN];exact ï.2 nB)
   have B3:4≤A:=by
    have:4≤X/Ù:=by rw[ě pN];linarith
    linarith
   have iX:=d0 (Â ⌈A⌉₊ ⌊2*A⌋₊) A (2*A) T p5 (by linarith) CH (fun m hm=>⟨č.1 (Ä.1 hm).1,(ã (by linarith)).1 (Ä.1 hm).2⟩) (fun m=>(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ));have zD:∑m∈Â ⌈A⌉₊ ⌊2*A⌋₊,‖(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)‖^2/(m:ℝ)^2≤2/A:=by
    calc
    ∑m∈Â ⌈A⌉₊ ⌊2*A⌋₊,‖(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)‖^2/(m:ℝ)^2≤∑_m∈Â ⌈A⌉₊ ⌊2*A⌋₊,(1/A^2):=by
     refine È fun m hm=>?_;have Ph:A≤(m:ℝ):=č.1 (Ä.1 hm).1;have Nb:‖(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)‖≤1:=by
      rw[ϭ,ģ];have h1:‖(Ŗ X Ü Ù).indicator f m‖≤1:=by by_cases h:m∈Ŗ X Ü Ù<;>simp[fO,h,px m]
      have h2:(1:ℝ)≤((â Ü Ù m+1:ℕ):ℝ):=by exact_mod_cast kd _
      exact ϟ (Þ h1 h2) (by positivity)
     have Na:‖(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)‖^2≤1:=by nlinarith only[Ć ((Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)),Nb]
     calc‖(Ŗ X Ü Ù).indicator f m/((â Ü Ù m+1:ℕ):ℂ)‖^2/(m:ℝ)^2≤1/(m:ℝ)^2:=by gcongr
     _≤1/A^2:=by gcongr
    _=((Â ⌈A⌉₊ ⌊2*A⌋₊).card:ℝ)*(1/A^2):=by simp
    _≤(2*A)*(1/A^2):=by
     have ϥ:((Â ⌈A⌉₊ ⌊2*A⌋₊).card:ℝ)≤2*A:=by have χ:Â ⌈A⌉₊ ⌊2*A⌋₊⊆Â 1 ⌊2*A⌋₊:=fun m hm=>Ä.2 ⟨Þ (Ī.2 p5) (Ä.1 hm).1,(Ä.1 hm).2⟩;exact Þ (by exact_mod_cast(ą χ).trans (by simp)) (þ (by linarith only[B3]))
     gcongr
    _=2/A:=by field_simp
   have xt:∀t:ℝ,sL v t=∑n∈Â ⌈A⌉₊ ⌊2*A⌋₊,(Ŗ X Ü Ù).indicator f n/((â Ü Ù n+1:ℕ):ℂ)*(n:ℂ)^(-(1+I*t)):=by
    intro t;simp only[Fr,A];have Hu:2*(X*Ã (-(v:ℝ)/H))=2*X*Ã (-(v:ℝ)/H):=by ring
    rw[Hu]
   have N5:T/A≤T/(X/Ù):=ë CH.le (by positivity) ou;calc∫t in(-T)..T,‖sL v t‖^2=∫t in(-T)..T,‖∑n∈Â ⌈A⌉₊ ⌊2*A⌋₊,(Ŗ X Ü Ù).indicator f n/((â Ü Ù n+1:ℕ):ℂ)*(n:ℂ)^(-(1+I*t))‖^2:=y3 fun t _=>by rw[xt t]
   _≤16*(T+2*A)*(2/A):=iX.trans (Ç zD (by positivity))
   _=32*(T/A+2):=by field_simp;ring
   _≤64*(T/(X/Ù)+1):=by
    have lC:0≤T/(X/Ù):=by positivity
    linarith only[N5,lC]
  set v0:=⌊H*Real.log Ü⌋₊with zt;have i5:∑v∈I1,Ã (-(1/4:ℝ)*(v:ℝ)/H)≤10*H*Ü^(-(1/4:ℝ)):=by
   have zu:H*Real.log Ü-1≤(v0:ℝ):=by linarith[ö (H*Real.log Ü)]
   have cs:∑v∈I1,Ã (-(1/4:ℝ)*(v:ℝ)/H)≤Ã (-(1/4:ℝ)*(v0:ℝ)/H)*∑k∈Æ (I1.card),Ã (-(1/(4*H)*(k:ℝ))):=by
    have BM:I1=(Æ I1.card).image (fun k=>v0+k):=by
     ext v;simp only[k3,jC,cx,b0,x7,←mi,Ä,Ö,á,Ŏ,zt];constructor;·intro⟨h1,h2⟩;exact⟨v-v0,by omega,by omega⟩
     ·rintro⟨k,hk,rfl⟩;omega
    conv_lhs=>rw[BM]
    rw[Ĩ (fun a _ b _ gd=>by omega),Ï];refine g8 (Å rfl fun k _=>?_);rw[←ī];congr 1;push_cast;ring
   have NC:=fg (1/(4*H)) (by positivity) I1.card;have KB:1+1/(1/(4*H))≤5*H:=by
    have:1/(1/(4*H))=4*H:=by field_simp
    linarith only[eX]
   have GJ:Ã (-(1/4:ℝ)*(v0:ℝ)/H)≤2*Ü^(-(1/4:ℝ)):=by
    have By:Ü^(-(1/4:ℝ))=Ã (-(1/4:ℝ)*Real.log Ü):=by rw[ê oO];congr 1;ring
    rw[By];have NM:Ã (1/4:ℝ)≤2:=by have:=ώ (u:=1/4) (by norm_num) (by norm_num);linarith only[this]
    have aO:-(1/4:ℝ)*(v0:ℝ)/H≤-(1/4:ℝ)*Real.log Ü+1/4:=by
     have h1:-(1/4:ℝ)*(v0:ℝ)/H≤-(1/4:ℝ)*(H*Real.log Ü-1)/H:=Ò (by linarith only[zu]) h9.le;have h2:-(1/4:ℝ)*(H*Real.log Ü-1)/H=-(1/4:ℝ)*Real.log Ü+(1/4)/H:=by field_simp;ring
     have h3:(1/4:ℝ)/H≤1/4:=bc (by norm_num) eX;linarith only[h1,h2,h3]
    calc Ã (-(1/4:ℝ)*(v0:ℝ)/H)≤Ã (-(1/4:ℝ)*Real.log Ü+1/4):=ï.2 aO
    _=Ã (1/4)*Ã (-(1/4:ℝ)*Real.log Ü):=by rw[ī];ring
    _≤2*Ã (-(1/4:ℝ)*Real.log Ü):=by gcongr
   calc∑v∈I1,Ã (-(1/4:ℝ)*(v:ℝ)/H)≤Ã (-(1/4:ℝ)*(v0:ℝ)/H)*(5*H):=cs.trans (Ç (NC.trans KB) (ß _).le)
   _≤(2*Ü^(-(1/4:ℝ)))*(5*H):=by gcongr
   _=10*H*Ü^(-(1/4:ℝ)):=by ring
  have FN:(I1.card:ℝ)≤2*H*Real.log Ù:=by
   rw[k3,jC,cx,b0];simp only[x7,←mi,Ŏ];have h1:(⌊H*Real.log Ù⌋₊+1-⌊H*Real.log Ü⌋₊:ℕ)≤⌊H*Real.log Ù⌋₊+1:=dD _ _;have h2:((⌊H*Real.log Ù⌋₊+1:ℕ):ℝ)≤H*Real.log Ù+1:=by push_cast;linarith only[þ (by positivity:(0:ℝ)≤H*Real.log Ù),eX,mT]
   have h3:(1:ℝ)≤H*Real.log Ù:=by nlinarith only[mT,eX]
   calc((⌊H*Real.log Ù⌋₊+1-⌊H*Real.log Ü⌋₊:ℕ):ℝ)≤((⌊H*Real.log Ù⌋₊+1:ℕ):ℝ):=by exact_mod_cast h1
   _≤H*Real.log Ù+1:=h2
   _≤2*H*Real.log Ù:=by linarith only[h3]
  have tB:H^2*Real.log Ù*Ü^(-(1/4:ℝ))=Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ):=by
   rw[xJ,ee];have vU:(Ü^(1/12:ℝ))^2=Ü^(1/6:ℝ):=by rw[←Ñ,←û oO.le];norm_num
   have N8:Ü^(1/6:ℝ)*Ü^(-(1/4:ℝ))=1/Ü^(1/12:ℝ):=by rw[←æ oO,show(1/6:ℝ)+-(1/4:ℝ)=-(1/12:ℝ)by norm_num,Ŝ oO.le,←ř]
   have Bo:(Real.log Ù^(1/3:ℝ))^2=Real.log Ù^(2/3:ℝ):=by rw[←Ñ,←û (by linarith only[mT])];norm_num
   have JU:Real.log Ù/Real.log Ù^(2/3:ℝ)=Real.log Ù^(1/3:ℝ):=by rw[lf (by positivity),←æ (by linarith only[mT]),show(1/3:ℝ)+2/3=1 by norm_num,İ]
   rw[vU,Bo];calc Ü^(1/6:ℝ)/Real.log Ù^(2/3:ℝ)*Real.log Ù*Ü^(-(1/4:ℝ))=(Real.log Ù/Real.log Ù^(2/3:ℝ))*(Ü^(1/6:ℝ)*Ü^(-(1/4:ℝ))):=by ring
   _=Real.log Ù^(1/3:ℝ)*(1/Ü^(1/12:ℝ)):=by rw[JU,N8]
   _=Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ):=by ring
  calc∫t in lJ,‖au t‖^2≤(I1.card:ℝ)*∑v∈I1,4*Ã (-(1/4:ℝ)*(v:ℝ)/H)*(64*(T/(X/Ù)+1)):=mV.trans (Ç (È fun v hv=>Ç (Bk v hv) (by positivity)) (by positivity))
  _=(I1.card:ℝ)*(256*(T/(X/Ù)+1))*∑v∈I1,Ã (-(1/4:ℝ)*(v:ℝ)/H):=by rw[←ĸ,←Ï];ring
  _≤(2*H*Real.log Ù)*(256*(T/(X/Ù)+1))*(10*H*Ü^(-(1/4:ℝ))):=by gcongr
  _=5120*(T/(X/Ù)+1)*(H^2*Real.log Ù*Ü^(-(1/4:ℝ))):=by ring
  _=5120*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by rw[tB]
  _≤100000*(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by
   have:0≤(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by positivity
   linarith only[this]
 have tC:0≤(T/(X/Ù)+1)*(Real.log Ù^(1/3:ℝ)/Ü^(1/12:ℝ)):=by positivity
 linarith only[mK,xO,xP,uR,tC]
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical
lemma iM(A M:ℕ)(hA:1≤A):∑k∈Â A M,(1:ℝ)/(k:ℝ)^2≤2/(A:ℝ):=by
 by_cases Kn:A≤M
 ·by_cases Ko:A=1
  ·subst Ko;have Ϻ:Â 1 M=insert 1 (Â 2 M):=by ext k;simp only[Ä,ċ];omega
   rw[Ϻ,Ċ (by simp)];have h2:∑k∈Â 2 M,(1:ℝ)/(k:ℝ)^2≤1:=by exact fZ (Â 2 M) fun j hj=>(Ä.1 hj).1
   rw[show(1:ℝ)/((1:ℕ):ℝ)^2=1 by norm_num,show(2:ℝ)/((1:ℕ):ℝ)=2 by norm_num];linarith
  ·have B8:2≤A:=by omega
   have ii:∑k∈Â A M,(1:ℝ)/(k:ℝ)^2≤1/((A-1:ℕ):ℝ)-1/(M:ℝ):=by
    calc
    ∑k∈Â A M,(1:ℝ)/(k:ℝ)^2≤∑k∈Â A M,(1/((k-1:ℕ):ℝ)-1/(k:ℝ)):=by
     refine È fun k hk=>?_;rw[Ä]at hk;have CB:2≤k:=Þ B8 hk.1;have oK:(0:ℝ)<(k-1:ℕ):=by exact_mod_cast(by omega:0<k-1)
     have CC:(0:ℝ)<k:=by exact_mod_cast(by omega:0<k)
     have cr:(1:ℝ)/((k-1:ℕ):ℝ)-1/(k:ℝ)=1/(((k-1:ℕ):ℝ)*(k:ℝ)):=by
      have h1:((k-1:ℕ):ℝ)+1=(k:ℝ):=by exact_mod_cast Į (by omega:1≤k)
      field_simp;linarith only[h1]
     rw[cr];refine Ý (by positivity) ?_;have bL:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast dD k 1
     nlinarith only[bL]
    _=1/((A-1:ℕ):ℝ)-1/(M:ℝ):=by
     induction M,Kn using ϧ with
     |base=>simp
     |succ m hm ih=>
      have gA:Â A (m+1)=insert (m+1) (Â A m):=by ext x;simp only[Ä,ċ];omega
      rw[gA,Ċ (by simp),ih,ş];ring
   have h1:(A:ℝ)/2≤((A-1:ℕ):ℝ):=by
    have Oy:(2:ℝ)≤A:=by exact_mod_cast B8
    have χ:((A-1:ℕ):ℝ)=(A:ℝ)-1:=by rw[η (by omega:1≤A),Ţ]
    linarith
   have fE:(0:ℝ)≤1/(M:ℝ):=by positivity
   calc∑k∈Â A M,(1:ℝ)/(k:ℝ)^2≤1/((A-1:ℕ):ℝ):=by linarith
   _≤1/((A:ℝ)/2):=Ý (by positivity) h1
   _=2/(A:ℝ):=by ring
 ·have:Â A M=∅:=qm (by omega);rw[this,ĳ];positivity
lemma eP(X:ℝ)(hX:1≤X)(N L:ℕ)(hL:1≤L):∑n∈(Â ⌈X⌉₊ N).filter (fun n=>L∣n),(1:ℝ)/(n:ℝ)^2≤2/(X*(L:ℝ)):=by
 have ax:0<X:=by linarith
 have nn:(0:ℝ)<L:=by exact_mod_cast hL
 set A:=max 1 ⌈X/(L:ℝ)⌉₊;have χ:(Â ⌈X⌉₊ N).filter (fun n=>L∣n)⊆(Â A (N/L)).image (fun k=>L*k):=by
  intro n hn;rw[Á,Ä]at hn;rcases hn.2 with⟨k,rfl⟩;refine Ö.2 ⟨k,Ä.2 ⟨?_,?_⟩,rfl⟩
  ·apply ni;·have tN:0<L*k:=î (Ī.2 ax) hn.1.1;exact oX tN
   ·apply č.2;rw[Č nn];have:X≤((L*k:ℕ):ℝ):=č.1 hn.1.1;push_cast at this;linarith
  ·exact(dp hL).2 (by linarith[hn.1.2])
 calc∑n∈(Â ⌈X⌉₊ N).filter (fun n=>L∣n),(1:ℝ)/(n:ℝ)^2≤∑n∈(Â A (N/L)).image (fun k=>L*k),(1:ℝ)/(n:ℝ)^2:=à χ fun _ _ _=>by positivity
 _=∑k∈Â A (N/L),(1:ℝ)/((L*k:ℕ):ℝ)^2:=by rw[Ĩ (fun a _ b _ gd=>cV (by omega:L≠0) gd)]
 _=(1/(L:ℝ)^2)*∑k∈Â A (N/L),(1:ℝ)/(k:ℝ)^2:=by rw[Ï];refine Å rfl fun k _=>by push_cast;ring
 _≤(1/(L:ℝ)^2)*(2/(A:ℝ)):=by gcongr;exact iM A (N/L) (Ζ _ _)
 _≤2/(X*(L:ℝ)):=by
  have ou:X/(L:ℝ)≤(A:ℝ):=by
   have:(⌈X/(L:ℝ)⌉₊:ℝ)≤(A:ℝ):=by exact_mod_cast Ž 1 ⌈X/(L:ℝ)⌉₊
   exact Þ (am _) this
  have p5:(0:ℝ)<A:=by exact_mod_cast(î lU (Ζ 1 _))
  have jx:2/(A:ℝ)≤2/(X/(L:ℝ)):=by gcongr
  calc(1/(L:ℝ)^2)*(2/(A:ℝ))≤(1/(L:ℝ)^2)*(2/(X/(L:ℝ))):=by gcongr
  _=2/(X*(L:ℝ)):=by field_simp
lemma gm(p:ℕ)(hp:2≤p)(K:ℕ):∑a∈Æ K,∑b∈Æ K,(1:ℝ)/(p:ℝ)^(max a b)≤1+12/(p:ℝ):=by
 have Is:(2:ℝ)≤p:=by exact_mod_cast hp
 have j7:(0:ℝ)<p:=by linarith
 have Aw:∑a∈Æ K,∑b∈Æ K,(1:ℝ)/(p:ℝ)^(max a b)≤∑m∈Æ K,((2*m+1:ℕ):ℝ)/(p:ℝ)^m:=by
  have ϥ:∀m∈Æ K,(((Æ K×ˢÆ K).filter (fun ab=>max ab.1 ab.2=m)).card:ℝ)≤((2*m+1:ℕ):ℝ):=by
   intro m _;have χ:(Æ K×ˢÆ K).filter (fun ab=>max ab.1 ab.2=m)⊆((Æ (m+1)).image (fun a=>(a,m)))∪((Æ m).image (fun b=>(m,b))):=by
    intro ab gd;rw[Á]at gd;have IH:max ab.1 ab.2=m:=gd.2;rw[ĺ];by_cases h2:ab.2=m;·left;refine Ö.2 ⟨ab.1,á.2 (by omega),Prod.ext rfl h2.symm⟩
    ·right;have h1:ab.1=m:=by omega
     refine Ö.2 ⟨ab.2,á.2 (by omega),Prod.ext h1.symm rfl⟩
   have hc:((Æ K×ˢÆ K).filter (fun ab=>max ab.1 ab.2=m)).card≤2*m+1:=by
    calc _≤(((Æ (m+1)).image (fun a=>(a,m)))∪((Æ m).image (fun b=>(m,b)))).card:=ą χ
    _≤((Æ (m+1)).image (fun a=>(a,m))).card+((Æ m).image (fun b=>(m,b))).card:=dq _ _
    _≤(Æ (m+1)).card+(Æ m).card:=b5 Ũ Ũ
    _=2*m+1:=by simp;omega
   exact_mod_cast hc
  rw[←ϴ];have d6:∀ab∈Æ K×ˢÆ K,max ab.1 ab.2∈Æ K:=by intro ab gd;rw[Õ,á,á]at gd;rw[á];omega
  rw[←ŝ d6];refine È fun m hm=>?_;have pF:∑ab∈(Æ K×ˢÆ K).filter (fun ab=>max ab.1 ab.2=m),(1:ℝ)/(p:ℝ)^(max ab.1 ab.2)=(((Æ K×ˢÆ K).filter (fun ab=>max ab.1 ab.2=m)).card:ℝ)*((1:ℝ)/(p:ℝ)^m):=by rw[Å rfl fun ab gd=>by rw[(Á.1 gd).2],ù,Ħ]
  rw[pF];calc _≤((2*m+1:ℕ):ℝ)*((1:ℝ)/(p:ℝ)^m):=by gcongr;exact_mod_cast ϥ m hm
  _=((2*m+1:ℕ):ℝ)/(p:ℝ)^m:=by ring
 refine Aw.trans ?_;cases K with
 |zero=>simp;positivity
 |succ K'=>
  rw[ns];simp only[Nat.mul_zero,lN,Ţ,fK,CP];have qD:∑m∈Æ K',((2*(m+1)+1:ℕ):ℝ)/(p:ℝ)^(m+1)≤12/(p:ℝ):=by
   cases K' with
   |zero=>simp;positivity
   |succ Cd=>
    rw[ns];have f4:((2*(0+1)+1:ℕ):ℝ)/(p:ℝ)^(0+1)=3/(p:ℝ):=by norm_num
    rw[f4];have bR:∀k:ℕ,((2*(k+1+1)+1:ℕ):ℝ)/(p:ℝ)^(k+1+1)≤(5/(p:ℝ)^2)*((7/10:ℝ)^k):=by
     intro k;have Nk:((2*(k+1+1)+1:ℕ):ℝ)≤5*((7/5:ℝ)^k):=by induction k with|zero=>norm_num|succ n ih=>push_cast at ih⊢;have h1:(1:ℝ)≤(7/5:ℝ)^n:=ec (by norm_num);have h2:(7/5:ℝ)^(n+1)=(7/5:ℝ)^n*(7/5:ℝ):=b1 _ n;rw[h2];nlinarith only[ih]
     have qL:(7/5:ℝ)^k/(p:ℝ)^k≤(7/10:ℝ)^k:=by rw[←ee];exact Í (by positivity) (by rw[Č j7];linarith) k
     calc
     ((2*(k+1+1)+1:ℕ):ℝ)/(p:ℝ)^(k+1+1)≤(5*(7/5:ℝ)^k)/((p:ℝ)^2*(p:ℝ)^k):=by
      have il:(p:ℝ)^(k+1+1)=(p:ℝ)^2*(p:ℝ)^k:=by ring
      rw[il];gcongr
     _=(5/(p:ℝ)^2)*((7/5:ℝ)^k/(p:ℝ)^k):=by ring
     _≤(5/(p:ℝ)^2)*((7/10:ℝ)^k):=by gcongr
    have yt:∑k∈Æ Cd,((2*(k+1+1)+1:ℕ):ℝ)/(p:ℝ)^(k+1+1)≤9/(p:ℝ):=by
     calc∑k∈Æ Cd,((2*(k+1+1)+1:ℕ):ℝ)/(p:ℝ)^(k+1+1)≤∑k∈Æ Cd,(5/(p:ℝ)^2)*((7/10:ℝ)^k):=È fun k _=>bR k
     _=(5/(p:ℝ)^2)*∑k∈Æ Cd,(7/10:ℝ)^k:=(Ï _ _ _).symm
     _≤(5/(p:ℝ)^2)*(10/3):=by
      gcongr;rw[jH (by norm_num)];have lC:(0:ℝ)≤(7/10:ℝ)^Cd:=by positivity
      have ψ:((7/10:ℝ)^Cd-1)/(7/10-1)=(10/3:ℝ)*(1-(7/10:ℝ)^Cd):=by ring
      linarith
     _≤9/(p:ℝ):=by
      have:5/(p:ℝ)^2*(10/3)=(50/3:ℝ)/((p:ℝ)*(p:ℝ)):=by ring
      rw[this,ĵ (by positivity) j7];nlinarith only[Is]
    have H5:(9:ℝ)/(p:ℝ)+3/(p:ℝ)=12/(p:ℝ):=by ring
    linarith
  linarith
lemma fx(P:Ĉ ℕ)(hP:∀p∈P,p.Prime)(a b:ℕ→ℕ):bo (∏p∈P,p^a p) (∏p∈P,p^b p)=∏p∈P,p^max (a p) (b p):=by
 classical
  induction P using ϓ with
  |empty=>simp
  |@insert q s hq ih=>
   have Ϝ:q.Prime:=hP q (fW q s);have ϻ:∀p∈s,p.Prime:=fun p hp=>hP p (bW hp);rw[ś hq,ś hq,ś hq];have lF:∀e1 e2:ℕ→ℕ,sE (q^e1 q) (∏p∈s,p^e2 p):=by intro e1 e2;refine b7 fun p hp=>?_;have aK:p.Prime:=ϻ p hp;have ϯ:q≠p:=fun h=>hq (h▸hp);exact((e3 Ϝ aK).2 ϯ).pow _ _
   have h1:=lF a a;have h2:=lF b b;have h3:=lF a b;have h4:=lF b a;have kM:0<bo (q^a q*∏p∈s,p^a p) (q^b q*∏p∈s,p^b p):=by
    apply Nat.lcm_pos;·exact a4 (Ş Ϝ.pos _) (ŕ fun p hp=>Ş (ϻ p hp).pos _)
    ·exact a4 (Ş Ϝ.pos _) (ŕ fun p hp=>Ş (ϻ p hp).pos _)
   have tv:0<q^max (a q) (b q)*∏p∈s,p^max (a p) (b p):=a4 (Ş Ϝ.pos _) (ŕ fun p hp=>Ş (ϻ p hp).pos _);apply Nat.eq_of_factorization_eq kM.ne' tv.ne';intro r;have NH:(q^a q*∏p∈s,p^a p).factorization r=(if r=q then a q else 0)+(if r∈s then a r else 0):=by
    rw[bm (Ş Ϝ.pos _).ne' (ŕ fun p hp=>Ş (ϻ p hp).pos _).ne',cA,Ϝ.factorization_pow,Ż,cX (fun p hp=>(Ş (ϻ p hp).pos _).ne'),jo];congr 1
    ·by_cases qI:r=q;·subst qI;simp
     ·simp[qI,Ne.symm qI]
    ·rw[Å rfl fun p hp=>by rw[(ϻ p hp).factorization_pow]];by_cases oH:r∈s
     ·rw[av r];·simp[oH]
      ·intro p hp rT;simp[Ż,rT]
      ·intro h;exact absurd oH h
     ·rw[Ŧ oH];refine Ϡ fun p hp=>?_;have rT:p≠r:=fun h=>oH (h▸hp);simp[Ż,rT]
   have px:(q^b q*∏p∈s,p^b p).factorization r=(if r=q then b q else 0)+(if r∈s then b r else 0):=by
    rw[bm (Ş Ϝ.pos _).ne' (ŕ fun p hp=>Ş (ϻ p hp).pos _).ne',cA,Ϝ.factorization_pow,Ż,cX (fun p hp=>(Ş (ϻ p hp).pos _).ne'),jo];congr 1
    ·by_cases qI:r=q;·subst qI;simp
     ·simp[qI,Ne.symm qI]
    ·rw[Å rfl fun p hp=>by rw[(ϻ p hp).factorization_pow]];by_cases oH:r∈s
     ·rw[av r];·simp[oH]
      ·intro p hp rT;simp[Ż,rT]
      ·intro h;exact absurd oH h
     ·rw[Ŧ oH];refine Ϡ fun p hp=>?_;have rT:p≠r:=fun h=>oH (h▸hp);simp[Ż,rT]
   have Jj:(q^max (a q) (b q)*∏p∈s,p^max (a p) (b p)).factorization r=(if r=q then max (a q) (b q)else 0)+(if r∈s then max (a r) (b r)else 0):=by
    rw[bm (Ş Ϝ.pos _).ne' (ŕ fun p hp=>Ş (ϻ p hp).pos _).ne',cA,Ϝ.factorization_pow,Ż,cX (fun p hp=>(Ş (ϻ p hp).pos _).ne'),jo];congr 1
    ·by_cases qI:r=q;·subst qI;simp
     ·simp[qI,Ne.symm qI]
    ·rw[Å rfl fun p hp=>by rw[(ϻ p hp).factorization_pow]];by_cases oH:r∈s
     ·rw[av r];·simp[oH]
      ·intro p hp rT;simp[Ż,rT]
      ·intro h;exact absurd oH h
     ·rw[Ŧ oH];refine Ϡ fun p hp=>?_;have rT:p≠r:=fun h=>oH (h▸hp);simp[Ż,rT]
   rw[Nat.factorization_lcm (a4 (Ş Ϝ.pos _) (ŕ fun p hp=>Ş (ϻ p hp).pos _)).ne' (a4 (Ş Ϝ.pos _) (ŕ fun p hp=>Ş (ϻ p hp).pos _)).ne',Finsupp.sup_apply,NH,px,Jj];by_cases qI:r=q;·subst qI;simp[hq]
   ·by_cases oH:r∈s<;>simp[qI,oH]
lemma ft(P:Ĉ ℕ)(hP:∀p∈P,p.Prime)(D:Ĉ ℕ)(hD:∀d∈D,0<d∧∀p:ℕ,p.Prime→p∣d→p∈P):∑aT∈D,∑aS∈D,(1:ℝ)/(bo aT aS:ℝ)≤Ã (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by
 classical
  set K:=D.sup id+1;let nj:ℕ→(P→ä K):=fun d p=>⟨min (d.factorization p.1) (K-1),by omega⟩;have gR:∀d∈D,∏p:P,(p.1:ℕ)^(nj d p).1=d:=by
   intro d hd;have iq:0<d:=(hD d hd).1;have w3:∀p:P,d.factorization p.1≤K-1:=by intro p;have h1:d.factorization p.1≤d:=Þ (y9 (hP p.1 p.2).one_lt).le (bd iq (gX d p.1));have h2:d≤D.sup id:=iE (f:=id) hd;omega
   have ψ:∏p:P,(p.1:ℕ)^(nj d p).1=∏p∈P,p^d.factorization p:=by rw[←aw P (fun p=>p^d.factorization p)];refine Ŷ rfl fun p _=>?_;simp[nj,Nat.min_eq_left (w3 p)]
   rw[ψ];have χ:d.primeFactors⊆P:=fun p hp=>(hD d hd).2 p (dR hp) (ev hp);rw[←iK χ];·exact(Nat.prod_primeFactors_pow_factorization iq.ne').symm
   ·intro p hp Iw;have h0:d.factorization p=0:=b6 fun eo=>Iw (sA.mpr ⟨hP p hp,eo,iq.ne'⟩);rw[h0,fK]
  have nJ:ap nj D:=by intro aT n1 aS n0 ψ;rw[←gR aT n1,←gR aS n0,ψ]
  have wO:∀aT∈D,∀aS∈D,(bo aT aS:ℝ)=∏p:P,(p.1:ℝ)^max (nj aT p).1 (nj aS p).1:=by
   intro aT n1 aS n0;have h1:=fx P hP (fun p=>if hp:p∈P then(nj aT ⟨p,hp⟩).1 else 0) (fun p=>if hp:p∈P then(nj aS ⟨p,hp⟩).1 else 0);have lB:∏p∈P,p^(if hp:p∈P then(nj aT ⟨p,hp⟩).1 else 0)=aT:=by
    conv_rhs=>rw[←gR aT n1]
    rw[←aw P (fun p=>p^(if hp:p∈P then(nj aT ⟨p,hp⟩).1 else 0))];refine Ŷ rfl fun p _=>by simp only[aD p.2,kb]
   have il:∏p∈P,p^(if hp:p∈P then(nj aS ⟨p,hp⟩).1 else 0)=aS:=by
    conv_rhs=>rw[←gR aS n0]
    rw[←aw P (fun p=>p^(if hp:p∈P then(nj aS ⟨p,hp⟩).1 else 0))];refine Ŷ rfl fun p _=>by simp only[aD p.2,kb]
   rw[lB,il]at h1;rw[h1,←aw P];push_cast;refine Ŷ rfl fun p _=>by simp only[aD p.2,kb]
  let sS:ℕ×ℕ→(P→ä K×ä K):=fun dd p=>(nj dd.1 p,nj dd.2 p);have rX:ap sS (D×ˢD:Ĉ (ℕ×ℕ)):=by intro x hx y hy ea;rw[Ϫ,Õ]at hx hy;have h1:nj x.1=nj y.1:=funext fun p=>Τ Prod.fst (ϊ ea p);have h2:nj x.2=nj y.2:=funext fun p=>Τ Prod.snd (ϊ ea p);exact Prod.ext (nJ hx.1 hy.1 h1) (nJ hx.2 hy.2 h2)
  have d5:∑aT∈D,∑aS∈D,(1:ℝ)/(bo aT aS:ℝ)≤∑ab:P→ä K×ä K,∏p:P,(1:ℝ)/(p.1:ℝ)^max (ab p).1.1 (ab p).2.1:=by
   rw[←ϴ];have pF:∑dd∈D×ˢD,(1:ℝ)/(bo dd.1 dd.2:ℝ)=∑dd∈D×ˢD,∏p:P,(1:ℝ)/(p.1:ℝ)^max (sS dd p).1.1 (sS dd p).2.1:=by refine Å rfl fun dd Jw=>?_;rw[Õ]at Jw;rw[wO dd.1 Jw.1 dd.2 Jw.2,ř,←cj];refine Ŷ rfl fun p _=>by simp only[sS,ř]
   rw[pF,←Ĩ (f:=fun ab:P→ä K×ä K=>∏p:P,(1:ℝ)/(p.1:ℝ)^max (ab p).1.1 (ab p).2.1) (g:=sS) (fun x hx y hy ea=>rX hx hy ea)];exact jn fun ab=>Ψ fun p _=>by positivity
  have w2:∑ab:P→ä K×ä K,∏p:P,(1:ℝ)/(p.1:ℝ)^max (ab p).1.1 (ab p).2.1=∏p:P,∑a:ä K,∑b:ä K,(1:ℝ)/(p.1:ℝ)^max a.1 b.1:=by rw[(fk (fun(p:P)(x:ä K×ä K)=>(1:ℝ)/(p.1:ℝ)^max x.1.1 x.2.1)).symm];refine Ŷ rfl fun p _=>Fintype.sum_prod_type _
  calc∑aT∈D,∑aS∈D,(1:ℝ)/(bo aT aS:ℝ)≤∏p:P,∑a:ä K,∑b:ä K,(1:ℝ)/(p.1:ℝ)^max a.1 b.1:=d5.trans (g8 w2)
  _≤∏p:P,Ã (12/(p.1:ℝ)):=by
   refine ŏ (fun p _=>ā fun _ _=>ā fun _ _=>by positivity) fun p _=>?_;have h1:∑a:ä K,∑b:ä K,(1:ℝ)/(p.1:ℝ)^max a.1 b.1=∑a∈Æ K,∑b∈Æ K,(1:ℝ)/(p.1:ℝ)^max a b:=by have Nz:∀a:ä K,∑b:ä K,(1:ℝ)/(p.1:ℝ)^max a.1 b.1=∑b∈Æ K,(1:ℝ)/(p.1:ℝ)^max a.1 b:=fun a=>bX (fun b=>(1:ℝ)/(p.1:ℝ)^max a.1 b) K;simp_rw[Nz];exact bX (fun a=>∑b∈Æ K,(1:ℝ)/(p.1:ℝ)^max a b) K
   rw[h1];exact(gm p.1 (hP p.1 p.2).two_le K).trans (by linarith[å (12/(p.1:ℝ))])
  _=Ã (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by rw[←oT,Ï,←dT P];congr 1;refine Å rfl fun p _=>by ring
lemma cg(P:Ĉ ℕ)(hP:∀p∈P,p.Prime):∀(r d:ℕ),(ì.filter (fun g:ä r→P=>∏i:ä r,(g i).1=d)).card≤Ó r:=by
 intro r;induction r with
 |zero=>
  intro d;calc(ì.filter (fun g:ä 0→P=>∏i:ä 0,(g i).1=d)).card≤(ì:Ĉ (ä 0→P)).card:=Ō _ _
  _=1:=by simp
  _=Ó 0:=rfl
 |succ r ih=>
  intro d;set S:=ì.filter (fun g:ä (r+1)→P=>∏i:ä (r+1),(g i).1=d);by_cases ϯ:S.Nonempty
  ·obtain⟨g₀,hg₀⟩:=ϯ;have pu:∏i:ä (r+1),(g₀ i).1=d:=(Á.1 hg₀).2;set fu:P:=g₀ 0;have gu:fu.1.Prime:=hP fu.1 fu.2;have χ:S⊆ì.biUnion (fun k:ä (r+1)=>S.filter (fun g=>g k=fu)):=by
    intro g hg;have mX:∏i:ä (r+1),(g i).1=d:=(Á.1 hg).2;have eo:fu.1∣∏i:ä (r+1),(g i).1:=by rw[mX,←pu];exact aW (fun i=>(g₀ i).1) (Ļ (0:ä (r+1)))
    obtain⟨k,_,hk⟩:=gu.prime.dvd_finset_prod_iff _|>.1 eo;have Ax:(g k).1=fu.1:=((ľ gu (hP (g k).1 (g k).2)).1 hk).symm;exact ð.2 ⟨k,Ļ k,Á.2 ⟨hg,Subtype.ext Ax⟩⟩
   have ug:∀k:ä (r+1),(S.filter (fun g=>g k=fu)).card≤Ó r:=by
    intro k;let f:(ä (r+1)→P)→(ä r→P):=fun g j=>g (k.succAbove j);have dt:ap f (S.filter (fun g=>g k=fu)):=by
     intro OW Ez OV Ey kP;funext i;by_cases Lg:i=k;·subst Lg;rw[(Á.1 Ez).2,(Á.1 Ey).2]
     ·obtain⟨j,rfl⟩:=Fin.exists_succAbove_eq Lg;exact ϊ kP j
    have Au:(S.filter (fun g=>g k=fu)).image f⊆ì.filter (fun h:ä r→P=>∏j:ä r,(h j).1=d/fu.1):=by
     intro h hh;obtain⟨g,hg,rfl⟩:=Ö.1 hh;have ND:g k=fu:=(Á.1 hg).2;have mX:∏i:ä (r+1),(g i).1=d:=(Á.1 (Á.1 hg).1).2;have Ϻ:fu.1*∏j:ä r,(g (k.succAbove j)).1=d:=by rw[←ND,←Fin.prod_univ_succAbove (fun i=>(g i).1) k,mX]
     refine Á.2 ⟨Ļ _,?_⟩;rw[←Ϻ,cF _ gu.pos]
    calc(S.filter (fun g=>g k=fu)).card=((S.filter (fun g=>g k=fu)).image f).card:=(Ľ dt).symm
    _≤(ì.filter (fun h:ä r→P=>∏j:ä r,(h j).1=d/fu.1)).card:=ą Au
    _≤Ó r:=ih (d/fu.1)
   calc S.card≤(ì.biUnion (fun k:ä (r+1)=>S.filter (fun g=>g k=fu))).card:=ą χ
   _≤∑k:ä (r+1),(S.filter (fun g=>g k=fu)).card:=Ů
   _≤∑_k:ä (r+1),Ó r:=È fun k _=>ug k
   _=(r+1)*Ó r:=by simp
   _=Ó (r+1):=(vH r).symm
  ·rw[Ĳ.1 ϯ,jp];exact ů _
lemma gF(ι:Type*)(s:Ĉ ι)(g:ι→ℕ)(hg:∀i∈s,0<g i)(t:ℝ):((∏i∈s,g i:ℕ):ℂ)^(-(1+À*t))=∏i∈s,(g i:ℂ)^(-(1+À*t)):=by classical induction s using ϓ with|empty=>simp|insert a s ha ih=>rw[ś ha,ś ha];have f5:0<g a:=hg a (fW a s);have Ia:0<∏i∈s,g i:=ŕ fun i hi=>hg i (bW hi);rw[cT (g a) (∏i∈s,g i) f5 Ia t,ih fun i hi=>hg i (bW hi)]
lemma fw(P:Ĉ ℕ)(hP:∀p∈P,p.Prime)(Ϲ cJ:ℝ)(kE:0<Ϲ)(tH:Ϲ≤cJ)(k0:∀p∈P,Ϲ≤(p:ℝ)∧(p:ℝ)≤cJ)(r:ℕ)(M T:ℝ)(hM:0<M)(hT:0<T)(JH:1≤M*Ϲ^r)(b f:ℕ→ℂ)(hb:∀m,‖b m‖≤1)(hf:∀p,‖f p‖≤1):∫t in(-T)..T,‖(∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,b m*(m:ℂ)^(-(1+À*t)))*(∑p∈P,f p*(p:ℂ)^(-(1+À*t)))^r‖^2≤32*(T+2*M*cJ^r)*((Ó r:ℝ)^2/(M*Ϲ^r))*Ã (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by
 classical
  set fH:=Â ⌈M⌉₊ ⌊2*M⌋₊;set ng:=M*Ϲ^r;set vr:=2*M*cJ^r;have z4:0<cJ:=î kE tH;by_cases oc:P=∅
  ·by_cases qK:r=0
   ·subst qK;simp only[ng,vr,oc,fK,œ,ĳ,bu,Cp,Nat.factorial_zero,Ţ,oP,ř];have iX:=d0 fH M (2*M) T hM (by linarith) hT (fun m hm=>⟨č.1 (Ä.1 hm).1,(ã (by linarith)).1 (Ä.1 hm).2⟩) b;have g3:∑m∈fH,‖b m‖^2/(m:ℝ)^2≤2/M:=by
     calc
     ∑m∈fH,‖b m‖^2/(m:ℝ)^2≤∑_m∈fH,(1/M^2):=by
      refine È fun m hm=>?_;have GY:M≤(m:ℝ):=č.1 (Ä.1 hm).1;have h1:‖b m‖^2≤1:=by nlinarith only[hb m,Ć (b m),hb]
      calc‖b m‖^2/(m:ℝ)^2≤1/(m:ℝ)^2:=by gcongr
      _≤1/M^2:=by gcongr
     _=(fH.card:ℝ)*(1/M^2):=by simp
     _≤(2*M)*(1/M^2):=by have χ:fH⊆Â 1 ⌊2*M⌋₊:=fun m hm=>Ä.2 ⟨Þ (Ī.2 hM) (Ä.1 hm).1,(Ä.1 hm).2⟩;have hc:(fH.card:ℝ)≤2*M:=Þ (by exact_mod_cast(ą χ).trans (by simp)) (þ (by linarith));gcongr
     _=2/M:=by field_simp
    calc∫t in(-T)..T,‖∑m∈fH,b m*(m:ℂ)^(-(1+À*t))‖^2≤16*(T+2*M)*(2/M):=iX.trans (Ç g3 (by positivity))
    _=32*(T+2*M)*(M⁻¹):=by ring
   ·have oI:1≤r:=cy qK;have h0:∀t:ℝ,(∑p∈P,f p*(p:ℂ)^(-(1+À*t)))^r=0:=fun t=>by rw[oc,ĳ,fI qK]
    simp only[h0,bu,fp,fI (by norm_num:2≠0),yZ];positivity
  ·set D:Ĉ ℕ:=(ì:Ĉ (ä r→P)).image (fun g=>∏i:ä r,(g i).1);set c:ℕ→ℂ:=fun d=>∑g∈ì.filter (fun g:ä r→P=>∏i:ä r,(g i).1=d),∏i:ä r,f (g i).1;have eD:∀d∈D,0<d∧(∀p:ℕ,p.Prime→p∣d→p∈P)∧Ϲ^r≤(d:ℝ)∧(d:ℝ)≤cJ^r:=by
    intro d hd;obtain⟨g,_,rfl⟩:=Ö.1 hd;refine⟨ŕ fun i _=>(hP (g i).1 (g i).2).pos,?_,?_,?_⟩;·intro p hp bg;obtain⟨i,_,vO⟩:=hp.prime.dvd_finset_prod_iff _|>.1 bg;have ψ:p=(g i).1:=(ľ hp (hP (g i).1 (g i).2)).1 vO;rw[ψ];exact(g i).2
    ·push_cast;calc Ϲ^r=∏_i:ä r,Ϲ:=by simp
     _≤∏i:ä r,((g i).1:ℝ):=ŏ (fun _ _=>kE.le) (fun i _=>(k0 (g i).1 (g i).2).1)
    ·push_cast;calc∏i:ä r,((g i).1:ℝ)≤∏_i:ä r,cJ:=ŏ (fun i _=>by positivity) (fun i _=>(k0 (g i).1 (g i).2).2)
     _=cJ^r:=by simp
   have q7:∀d,‖c d‖≤(Ó r:ℝ):=fun d=>by
    calc‖c d‖≤∑g∈ì.filter (fun g:ä r→P=>∏i:ä r,(g i).1=d),‖∏i:ä r,f (g i).1‖:=ď _ _
    _≤∑_g∈ì.filter (fun g:ä r→P=>∏i:ä r,(g i).1=d),(1:ℝ):=by
     refine È fun g _=>?_;rw[norm_prod];calc∏i:ä r,‖f (g i).1‖≤∏_i:ä r,(1:ℝ):=ŏ (fun _ _=>Ć _) (fun i _=>hf (g i).1)
     _=1:=by simp
    _=((ì.filter (fun g:ä r→P=>∏i:ä r,(g i).1=d)).card:ℝ):=by simp
    _≤(Ó r:ℝ):=by exact_mod_cast cg P hP r d
   have Fs:∀t:ℝ,(∑p∈P,f p*(p:ℂ)^(-(1+À*t)))^r=∑d∈D,c d*(d:ℂ)^(-(1+À*t)):=by
    intro t;have h1:(∑p∈P,f p*(p:ℂ)^(-(1+À*t)))^r=∏_i:ä r,∑p:P,f p.1*(p.1:ℂ)^(-(1+À*t)):=by rw[Ι,Γ,Š,←dT P]
    rw[h1,fk];have bR:∀g:ä r→P,(∏i:ä r,f (g i).1*((g i).1:ℂ)^(-(1+À*t)))=(∏i:ä r,f (g i).1)*((∏i:ä r,(g i).1:ℕ):ℂ)^(-(1+À*t)):=by intro g;rw[ci,gF _ _ _ (fun i _=>(hP (g i).1 (g i).2).pos) t]
    simp_rw[bR];rw[←ŝ (g:=fun g:ä r→P=>∏i:ä r,(g i).1) (fun g _=>Ö.2 ⟨g,Ļ g,rfl⟩)];refine Å rfl fun d _=>?_;rw[ĸ];refine Å rfl fun g hg=>?_;rw[(Á.1 hg).2]
   set lK:=Â ⌈ng⌉₊ ⌊vr⌋₊;set a:ℕ→ℂ:=fun n=>∑d∈D.filter (fun d=>d∣n∧n/d∈fH),c d*b (n/d);have tA:∀t:ℝ,(∑m∈fH,b m*(m:ℂ)^(-(1+À*t)))*(∑p∈P,f p*(p:ℂ)^(-(1+À*t)))^r=∑n∈lK,a n*(n:ℂ)^(-(1+À*t)):=by
    intro t;rw[Fs t,ĸ];have kz:∀m∈fH,b m*(m:ℂ)^(-(1+À*t))*(∑d∈D,c d*(d:ℂ)^(-(1+À*t)))=∑d∈D,(c d*b m)*((m*d:ℕ):ℂ)^(-(1+À*t)):=by intro m hm;rw[Ï];refine Å rfl fun d hd=>?_;have f4:0< m:=î (Ī.2 hM) (Ä.1 hm).1;have iq:0<d:=(eD d hd).1;rw[cT m d f4 iq t];ring
    rw[Å rfl kz,ÿ];have bZ:∀d∈D,∑m∈fH,(c d*b m)*((m*d:ℕ):ℂ)^(-(1+À*t))=∑n∈lK,if d∣n∧n/d∈fH then(c d*b (n/d))*(n:ℂ)^(-(1+À*t))else 0:=by
     intro d hd;have iq:0<d:=(eD d hd).1;have Au:fH.image (fun m=>m*d)⊆lK:=by intro n hn;obtain⟨m,hm,rfl⟩:=Ö.1 hn;rw[Ä]at hm⊢;have fo:M≤(m:ℝ):=č.1 hm.1;have oJ:(m:ℝ)≤2*M:=(ã (by linarith)).1 hm.2;have oN:Ϲ^r≤(d:ℝ):=(eD d hd).2.2.1;have q5:(d:ℝ)≤cJ^r:=(eD d hd).2.2.2;refine⟨č.2 (by push_cast;nlinarith only[Ş kE r,fo,hM,oN]),(ã (by positivity)).2 (by push_cast;nlinarith only[Ş z4 r,oJ,hM,q5])⟩
     symm;rw[←ϒ Au];·rw[Ĩ (fun x _ y _ ea=>mul_right_cancel₀ iq.ne' ea)];refine Å rfl fun m hm=>?_;simp[dvd_mul_left,Nat.mul_div_cancel m iq,hm]
     ·intro n _ sK;by_cases ut:d∣n∧n/d∈fH;·exfalso;apply sK;exact Ö.2 ⟨n/d,ut.2,a8 ut.1⟩
      ·simp[ut]
    rw[Å rfl bZ,ÿ];refine Å rfl fun n _=>?_;rw[ĸ,Ŀ]
   simp_rw[tA];have iX:=d0 lK ng vr T (by positivity) (by positivity) hT (fun n hn=>⟨č.1 (Ä.1 hn).1,(ã (by positivity)).1 (Ä.1 hn).2⟩) a;have zC:∑n∈lK,‖a n‖^2/(n:ℝ)^2≤2*((Ó r:ℝ)^2/ng)*Ã (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by
    have E9:∀n,‖a n‖^2≤(Ó r:ℝ)^2*∑aT∈D,∑aS∈D,if bo aT aS∣n then(1:ℝ)else 0:=by
     intro n;have CF:‖a n‖≤(Ó r:ℝ)*∑d∈D,if d∣n then(1:ℝ)else 0:=by
      calc‖a n‖≤∑d∈D.filter (fun d=>d∣n∧n/d∈fH),‖c d*b (n/d)‖:=ď _ _
      _≤∑_d∈D.filter (fun d=>d∣n∧n/d∈fH),(Ó r:ℝ):=by refine È fun d _=>?_;rw[Đ];nlinarith only[q7 d,hb (n/d),Ć (c d),Ć (b (n/d)),hb,q7]
      _≤∑_d∈D.filter (fun d=>d∣n),(Ó r:ℝ):=by refine à (fun d hd=>?_) (fun _ _ _=>by positivity);rw[Á]at hd⊢;exact⟨hd.1,hd.2.1⟩
      _=(Ó r:ℝ)*∑d∈D,if d∣n then(1:ℝ)else 0:=by rw[ù,Ħ,j0];ring
     have rO:‖a n‖^2≤((Ó r:ℝ)*∑d∈D,if d∣n then(1:ℝ)else 0)^2:=Í (Ć _) CF 2;have tl:(∑d∈D,if d∣n then(1:ℝ)else 0)^2=∑aT∈D,∑aS∈D,if bo aT aS∣n then(1:ℝ)else 0:=by rw[sq,ĸ];refine Å rfl fun aT _=>?_;rw[Ï];refine Å rfl fun aS _=>?_;by_cases h1:aT∣n<;>by_cases h2:aS∣n<;>simp[h1,h2,Nat.lcm_dvd_iff]
     rw[š,tl]at rO;exact rO
    calc∑n∈lK,‖a n‖^2/(n:ℝ)^2≤∑n∈lK,((Ó r:ℝ)^2*∑aT∈D,∑aS∈D,if bo aT aS∣n then(1:ℝ)else 0)/(n:ℝ)^2:=È fun n _=>Ò (E9 n) (ĥ _)
    _=(Ó r:ℝ)^2*∑n∈lK,∑aT∈D,∑aS∈D,if bo aT aS∣n then(1:ℝ)/(n:ℝ)^2 else 0:=by rw[Ï];refine Å rfl fun n _=>?_;rw[ed,Ξ];congr 1;refine Å rfl fun aT _=>?_;rw[Ξ];refine Å rfl fun aS _=>by split_ifs<;>ring
    _=(Ó r:ℝ)^2*∑aT∈D,∑aS∈D,∑n∈lK.filter (fun n=>bo aT aS∣n),(1:ℝ)/(n:ℝ)^2:=by congr 1;rw[ÿ];refine Å rfl fun aT _=>?_;rw[ÿ];refine Å rfl fun aS _=>by rw[Ŀ]
    _≤(Ó r:ℝ)^2*∑aT∈D,∑aS∈D,2/(ng*(bo aT aS:ℝ)):=by refine Ç (È fun aT n1=>È fun aS n0=>?_) (ĥ _);have Ef:1≤bo aT aS:=cy (Nat.lcm_ne_zero (eD aT n1).1.ne' (eD aS n0).1.ne');exact eP ng JH ⌊vr⌋₊ (bo aT aS) Ef
    _=2*((Ó r:ℝ)^2/ng)*∑aT∈D,∑aS∈D,(1:ℝ)/(bo aT aS:ℝ):=by rw[Ï,Ï];refine Å rfl fun aT _=>?_;rw[Ï,Ï];refine Å rfl fun aS _=>by ring
    _≤2*((Ó r:ℝ)^2/ng)*Ã (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by gcongr;exact ft P hP D (fun d hd=>⟨(eD d hd).1,(eD d hd).2.1⟩)
   calc∫t in(-T)..T,‖∑n∈lK,a n*(n:ℂ)^(-(1+À*t))‖^2≤16*(T+vr)*(2*((Ó r:ℝ)^2/ng)*Ã (12*∑p∈P,(1:ℝ)/(p:ℝ))):=iX.trans (Ç zC (by positivity))
   _=32*(T+2*M*cJ^r)*((Ó r:ℝ)^2/(M*Ϲ^r))*Ã (12*∑p∈P,(1:ℝ)/(p:ℝ)):=by ring
lemma f6{u:ℝ}(hu:0≤u):u^2/2≤Ã u:=by have h:=Μ u hu 2;simpa[Ó]using h
lemma gD(r:ℕ):(Ó r:ℝ)≤(r:ℝ)^r:=by have h:Ó r≤r^r:=Nat.factorial_le_pow r;exact_mod_cast h
lemma dZ(m:ℕ)(hm:1≤ m):((m+1:ℝ)/(m:ℝ))^m≤Ã 1:=by
 have f4:(0:ℝ)< m:=by exact_mod_cast hm
 have h1:(m+1:ℝ)/(m:ℝ)=1+1/(m:ℝ):=by field_simp
 rw[h1];calc(1+1/(m:ℝ))^m≤(Ã (1/(m:ℝ)))^m:=Í (by positivity) (by linarith[å (1/(m:ℝ))]) m
 _=Ã ((m:ℝ)*(1/(m:ℝ))):=(ĕ _ _).symm
 _=Ã 1:=by congr 1;field_simp
lemma bP{Ϲ cJ H:ℝ}(kE:1≤Ϲ)(hH:1≤H)(tI:cJ≤Ϲ*Ã (1/H))(P:Ĉ ℕ)(hP:∀p∈P,Ϲ≤(p:ℝ)∧(p:ℝ)≤cJ):∑p∈P,(1:ℝ)/(p:ℝ)≤3:=by
 have z2:0<Ϲ:=by linarith
 have χ:P⊆Â ⌈Ϲ⌉₊ ⌊cJ⌋₊:=fun p hp=>Ä.2 ⟨č.2 (hP p hp).1,(ã (by linarith[(hP p hp).1,(hP p hp).2])).2 (hP p hp).2⟩;have ϥ:(P.card:ℝ)≤3*Ϲ:=by
  have h1:(P.card:ℝ)≤((Â ⌈Ϲ⌉₊ ⌊cJ⌋₊).card:ℝ):=by exact_mod_cast ą χ
  rw[Ŏ]at h1;by_cases bL:⌈Ϲ⌉₊≤⌊cJ⌋₊+1
  ·rw[η bL]at h1;push_cast at h1;have ha:Ϲ≤(⌈Ϲ⌉₊:ℝ):=am Ϲ;have hb:(⌊cJ⌋₊:ℝ)≤Ϲ*Ã (1/H):=by
    by_cases h0:0≤cJ;·exact(þ h0).trans tI
    ·rw[Nat.floor_of_nonpos (by linarith)];push_cast;positivity
   have he:Ã (1/H)-1≤2*(1/H):=ώ (by positivity) (ϟ hH (by linarith));have nm:Ã (1/H)≤3:=by have:(1:ℝ)/H≤1:=ϟ hH (by linarith);linarith
   have Hr:(1:ℝ)/H≤1:=ϟ hH (by linarith);have dH:Ϲ*(Ã (1/H)-1)≤Ϲ*2:=Ç (by linarith) (by linarith);nlinarith only[kE,h1,ha,hb,dH]
  ·have:⌊cJ⌋₊+1-⌈Ϲ⌉₊=0:=ry (by omega);rw[this]at h1;push_cast at h1;linarith
 calc∑p∈P,(1:ℝ)/(p:ℝ)≤∑_p∈P,(1/Ϲ):=È fun p hp=>Ý z2 (hP p hp).1
 _=(P.card:ℝ)*(1/Ϲ):=by simp
 _≤(3*Ϲ)*(1/Ϲ):=by gcongr
 _=3:=by field_simp
lemma lI:Ã 36≤(10:ℝ)^18:=by
 have h1:Ã 36=(Ã 1)^36:=by rw[←ĕ];norm_num
 rw[h1];have vT:Ã 1≤3:=by have:=cl;linarith
 calc(Ã 1)^36≤(3:ℝ)^36:=Í (ß _).le vT 36
 _≤(10:ℝ)^18:=by norm_num
lemma gn(p:ℕ)(hp:0<p)(s t:ℝ):‖(p:ℂ)^(-(1+À*s))-(p:ℂ)^(-(1+À*t))‖≤|s-t| *Real.log (p:ℝ)/(p:ℝ):=by
 have j7:(0:ℝ)<p:=by exact_mod_cast hp
 rw[ż p hp s,ż p hp t,←bj,Đ,lQ,ģ];have h1:‖Ë (↑(-(s*Real.log (p:ℝ)))*À)-Ë (↑(-(t*Real.log (p:ℝ)))*À)‖≤|-(s*Real.log (p:ℝ))- -(t*Real.log (p:ℝ))|:=by
  have Mu:∀a b:ℝ,‖Ë (↑a*À)-Ë (↑b*À)‖≤|a-b|:=by
   intro a b;have e:Ë (↑a*À)-Ë (↑b*À)=Ë (↑b*À)*(Ë (À*↑(a-b))-1):=by rw[bj,←ę,œ];congr 2;push_cast;ring
   rw[e,Đ,ý,ŀ];simpa[ť]using(Real.norm_exp_I_mul_ofReal_sub_one_le (x:=a-b))
  exact Mu _ _
 have h2:|-(s*Real.log (p:ℝ))- -(t*Real.log (p:ℝ))|=|s-t| *Real.log (p:ℝ):=by have dM:0≤Real.log (p:ℝ):=ϳ (by exact_mod_cast hp);rw[show-(s*Real.log (p:ℝ))- -(t*Real.log (p:ℝ))=-((s-t)*Real.log (p:ℝ))by ring,dB,gf,ĩ dM]
 rw[h2]at h1;calc(p:ℝ)⁻¹*‖Ë (↑(-(s*Real.log (p:ℝ)))*À)-Ë (↑(-(t*Real.log (p:ℝ)))*À)‖≤(p:ℝ)⁻¹*(|s-t| *Real.log (p:ℝ)):=Ç h1 (by positivity)
 _=|s-t| *Real.log (p:ℝ)/(p:ℝ):=by ring
lemma eT(P:Ĉ ℕ)(hP:∀p∈P,p.Prime)(f:ℕ→ℂ)(hf:∀n,‖f n‖≤1)(B:ℝ)(hB:0≤B)(pO:∀p∈P,Real.log (p:ℝ)≤B)(g3:∑p∈P,(1:ℝ)/(p:ℝ)≤3)(s t:ℝ):‖(∑p∈P,f p*(p:ℂ)^(-(1+À*s)))-(∑p∈P,f p*(p:ℂ)^(-(1+À*t)))‖≤3*B*|s-t|:=by
 rw[←Ę];calc‖∑p∈P,(f p*(p:ℂ)^(-(1+À*s))-f p*(p:ℂ)^(-(1+À*t)))‖≤∑p∈P,‖f p*(p:ℂ)^(-(1+À*s))-f p*(p:ℂ)^(-(1+À*t))‖:=ď _ _
 _≤∑p∈P,(B*|s-t| *(1/(p:ℝ))):=by
  refine È fun p hp=>?_;rw[←bj,Đ];have j7:0<p:=(hP p hp).pos;have h1:=gn p j7 s t;have h2:|s-t| *Real.log (p:ℝ)/(p:ℝ)≤B*|s-t| *(1/(p:ℝ)):=by
   have:=pO p hp;have Is:(0:ℝ)<p:=by exact_mod_cast j7
   rw[b2];exact Ò (by nlinarith only[ah (s-t),this]) Is.le
  calc‖f p‖*‖(p:ℂ)^(-(1+À*s))-(p:ℂ)^(-(1+À*t))‖≤1*(B*|s-t| *(1/(p:ℝ))):=Ė (hf p) (h1.trans h2) (Ć _) (by norm_num)
  _=B*|s-t| *(1/(p:ℝ)):=ŀ _
 _=B*|s-t| *∑p∈P,(1:ℝ)/(p:ℝ):=(Ï _ _ _).symm
 _≤B*|s-t| *3:=by gcongr
 _=3*B*|s-t|:=by ring
lemma β{u:ℝ}(hu:0≤u):u^3/6≤Ã u:=by have h:=Μ u hu 3;simpa[Ó]using h
set_option maxHeartbeats 2400000 in lemma fU:vz:=by
 refine⟨Ã 10000,Ã (Ã 10000),fun X Ü Ù T hX ar l8 ja Bm j9 ff=>?_⟩;intro Pj Qj Js f px sm S hS;set L:=Real.log X with rg;set LL:=Real.log L with pT;have ax:0<X:=î (ß _) hX;have fT:Ã 10000≤L:=by rw[rg,←ķ (Ã 10000)];exact ç (ß _) hX
 have cv:(10000:ℝ)≤LL:=by rw[pT,←ķ 10000];exact ç (ß _) fT
 have yT:1≤L:=Þ (by linarith only[å (10000:ℝ)]) fT;have nn:0<L:=by linarith
 have xC:0<LL:=by linarith
 have oO:0<Ü:=î (ß _) ar;have pN:0<Ù:=î oO ja;have Eg:10000≤Real.log Ü:=by rw[←ķ 10000];exact ç (ß _) ar
 have vQ:10000≤Real.log Ù:=Þ Eg (ç oO ja);have Np:0<Real.log Ü:=by linarith
 have IR:0<Real.log Ù:=by linarith
 have CH:0<T:=by linarith
 have dV:(1000:ℝ)≤É L:=by rw[gg (by norm_num) nn.le];have h1:=β (u:=(10000:ℝ)) (by norm_num);linarith only[fT,h1]
 have so:1∈Js:=by rw[Á,Ä];refine⟨⟨b4,cW (by rw[Ţ,←rg];linarith[dV])⟩,?_⟩;simpa[Qj]using Bm
 have uW:Js.Nonempty:=⟨1,so⟩;set j:ℕ:=Js.max' uW with Ld;have mU:j∈Js:=a5 Js uW;have kl:1≤j:=(Ä.1 (Á.1 mU).1).1;have jv:(0:ℝ)<j:=by exact_mod_cast kl
 have pM:Qj j≤Ã (É L):=(Á.1 mU).2;have rc:∀k:ℕ,1≤k→Real.log (Pj k)=if k=1 then Real.log Ü else(k:ℝ)^(4*k)*Real.log Ù^(k-1)*Real.log Ü:=by intro k _;by_cases hk:k=1<;>simp[Pj,hk]
 have fD:∀k:ℕ,1≤k→Real.log (Qj k)=if k=1 then Real.log Ù else(k:ℝ)^(4*k+2)*Real.log Ù^k:=by intro k _;by_cases hk:k=1<;>simp[Qj,hk]
 have Hg:∀k:ℕ,1≤k→0<Pj k:=by intro k _;by_cases hk:k=1<;>simp[Pj,hk,oO,ß]
 have kp:∀k:ℕ,1≤k→0<Qj k:=by intro k _;by_cases hk:k=1<;>simp[Qj,hk,pN,ß]
 have dh:É L<Real.log (Qj (j+1)):=by
  by_cases HW:j+1≤⌊É L⌋₊
  ·have dc:j+1∉Js:=fun h=>by have:=ei Js (j+1) h;omega
   rw[Á,Ä]at dc;push Not at dc;have lE:Ã (É L)<Qj (j+1):=dc ⟨by omega,HW⟩;rw[←ķ (É L)];exact yb (ß _) lE
  ·rw[fD (j+1) (by omega),Ŧ (by omega)];have iJ:É L<(j+1:ℝ):=by
    have:⌊É L⌋₊<j+1:=by omega
    have:=ö (É L);have as:((⌊É L⌋₊+1:ℕ):ℝ)≤((j+1:ℕ):ℝ):=by exact_mod_cast(by omega:⌊É L⌋₊+1≤j+1)
    push_cast at as;linarith only[this,as]
   have h1:(j+1:ℝ)≤((j+1:ℕ):ℝ)^(4*(j+1)+2):=by
    push_cast;calc(j:ℝ)+1=((j:ℝ)+1)^1:=(lP _).symm
    _≤((j:ℝ)+1)^(4*(j+1)+2):=Ķ (by linarith only[dV,iJ]) (by omega)
   have h2:(1:ℝ)≤Real.log Ù^(j+1):=ec (by linarith only[vQ]);nlinarith only[iJ,h1,h2]
 have wP:110*LL≤Real.log (Pj j):=by
  have mR:480*Real.log (Real.log Ù)≤Real.log Ü:=by have h1:=ç (by positivity) l8;rw[ϸ]at h1;push_cast at h1;exact h1
  by_cases t9:j=1
  ·rw[t9]at dh⊢;rw[rc 1 b4,Η rfl];rw[fD 2 (by norm_num),Ŧ (by norm_num)]at dh;have h1:Real.log (É L)<Real.log ((2:ℝ)^10*Real.log Ù^2):=yb (by positivity) (by simpa using dh);rw[ϲ,bb nn,ϩ (by norm_num) (by positivity),ϸ,ϸ]at h1;have Nr:Real.log 2≤1:=by linarith only[Ú (by norm_num:(0:ℝ)<2)]
   push_cast at h1;linarith only[cv,mR,h1,Nr]
  ·have vR:2≤j:=by omega
   rw[rc j kl,Ŧ t9];rw[fD (j+1) (by omega),Ŧ (by omega)]at dh;set A:=(j:ℝ)^(4*j)*Real.log Ù^(j-1)*Real.log Ü;have ay:0<A:=by positivity
   have tw:((j+1:ℕ):ℝ)^(4*(j+1)+2)≤3*Ã 4*((j:ℝ)^(4*j))^2:=by
    have h1:((j+1:ℕ):ℝ)^(4*(j+1)+2)=((j+1:ℕ):ℝ)^(4*j)*((j+1:ℕ):ℝ)^6:=by rw[←eb,show 4*(j+1)+2=4*j+6 by omega]
    have h2:((j+1:ℕ):ℝ)^(4*j)≤Ã 4*(j:ℝ)^(4*j):=by
     have hd:(((j+1:ℕ):ℝ)/(j:ℝ))^j≤Ã 1:=by push_cast;exact dZ j kl
     have Lo:(((j+1:ℕ):ℝ)/(j:ℝ))^(4*j)≤Ã 4:=by
      rw[ġ,aC];calc _≤(Ã 1)^4:=Í (by positivity) hd 4
      _=Ã 4:=by rw[←ĕ];norm_num
     rw[ee,Č (Ş jv _)]at Lo;exact Lo
    have h3:((j+1:ℕ):ℝ)^6≤3*(j:ℝ)^(4*j):=by
     have Ar:((j+1:ℕ):ℝ)≤(3/2:ℝ)*(j:ℝ):=by
      push_cast;have:(2:ℝ)≤(j:ℝ):=by exact_mod_cast vR
      linarith only[this]
     have yB:((j+1:ℕ):ℝ)^6≤((3/2:ℝ)*(j:ℝ))^6:=Í (by positivity) Ar 6;have LU:(j:ℝ)^6≤(j:ℝ)^(4*j)/4:=by
      have kr:(j:ℝ)^(4*j)=(j:ℝ)^6*(j:ℝ)^(4*j-6):=by rw[←eb];congr 1;omega
      have vV:(4:ℝ)≤(j:ℝ)^(4*j-6):=by
       calc(4:ℝ)=(2:ℝ)^2:=by norm_num
       _≤(j:ℝ)^2:=Í (by norm_num) (by exact_mod_cast vR) 2
       _≤(j:ℝ)^(4*j-6):=Ķ (by exact_mod_cast kl) (by omega)
      rw[kr,ě (by norm_num)];nlinarith only[af jv.le 6,vV,jv]
     calc((j+1:ℕ):ℝ)^6≤(3/2:ℝ)^6*(j:ℝ)^6:=by rw[š]at yB;exact yB
     _≤(3/2:ℝ)^6*((j:ℝ)^(4*j)/4):=by gcongr
     _≤3*(j:ℝ)^(4*j):=by norm_num;nlinarith only[af jv.le (4*j),jv]
    rw[h1];calc((j+1:ℕ):ℝ)^(4*j)*((j+1:ℕ):ℝ)^6≤(Ã 4*(j:ℝ)^(4*j))*(3*(j:ℝ)^(4*j)):=by gcongr
    _=3*Ã 4*((j:ℝ)^(4*j))^2:=by ring
   have KZ:Real.log Ù^(j+1)≤(Real.log Ù^(j-1))^3:=by rw[←aC];exact Ķ (by linarith only[vQ]) (by omega)
   have tj:É L≤3*Ã 4*A^4:=by
    have B8:((j:ℝ)^(4*j))^2*(Real.log Ù^(j-1))^3≤A^4:=by
     have h1:((j:ℝ)^(4*j))^2≤((j:ℝ)^(4*j))^4:=Ķ (ec (by exact_mod_cast kl)) (by norm_num);have h2:(Real.log Ù^(j-1))^3≤(Real.log Ù^(j-1))^4:=Ķ (ec (by linarith only[vQ])) (by norm_num);have h3:(1:ℝ)≤Real.log Ü^4:=ec (by linarith);have Hx:((j:ℝ)^(4*j))^2*(Real.log Ù^(j-1))^3≤((j:ℝ)^(4*j))^4*(Real.log Ù^(j-1))^4:=Ė h1 h2 (by positivity) (by positivity);calc((j:ℝ)^(4*j))^2*(Real.log Ù^(j-1))^3≤((j:ℝ)^(4*j))^4*(Real.log Ù^(j-1))^4*1:=by linarith only[Hx]
     _≤((j:ℝ)^(4*j))^4*(Real.log Ù^(j-1))^4*Real.log Ü^4:=Ç h3 (by positivity)
     _=A^4:=by simp only[A];ring
    calc É L≤((j+1:ℕ):ℝ)^(4*(j+1)+2)*Real.log Ù^(j+1):=dh.le
    _≤(3*Ã 4*((j:ℝ)^(4*j))^2)*(Real.log Ù^(j-1))^3:=by gcongr
    _=3*Ã 4*(((j:ℝ)^(4*j))^2*(Real.log Ù^(j-1))^3):=by ring
    _≤3*Ã 4*A^4:=by gcongr
   have D_:(1/8:ℝ)*LL-2≤Real.log A:=by
    have h1:=ç (by positivity) tj;rw[ϲ,bb nn,ϩ (by positivity) (by positivity),ϩ (by norm_num) (ß _).ne',ķ,ϸ]at h1;have Nq:Real.log 3≤2:=by linarith only[Ú (by norm_num:(0:ℝ)<3)]
    push_cast at h1;linarith only[h1,Nq]
   have B5:Ã ((1/8:ℝ)*LL-2)≤A:=by rw[←ō ay];exact ï.2 D_
   have Jy:((1/8:ℝ)*LL-2)^3/6≤Ã ((1/8:ℝ)*LL-2):=by have h:=Μ ((1/8:ℝ)*LL-2) (by linarith only[cv]) 3;simpa[Ó]using h
   have hu:(1000:ℝ)≤(1/8:ℝ)*LL-2:=by linarith only[cv]
   have ym:(1000000:ℝ)≤((1/8:ℝ)*LL-2)^2:=by nlinarith only[hu]
   have MU:1000000*((1/8:ℝ)*LL-2)≤((1/8:ℝ)*LL-2)^3:=by
    have ϵ:((1/8:ℝ)*LL-2)^3=((1/8:ℝ)*LL-2)^2*((1/8:ℝ)*LL-2):=by ring
    rw[ϵ];nlinarith only[hu,ym]
   linarith only[B5,Jy,MU,cv]
 set Hj:ℝ:=(j:ℝ)^2*Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ)with u2;set jO:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)))with qu;set Ij:Ĉ ℕ:=Â ⌊Hj*Real.log (Pj j)⌋₊ ⌊Hj*Real.log (Qj j)⌋₊with BL;have BO:100≤Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ):=by
  rw[ě (by positivity)];have h1:Real.log Ù^(1/3:ℝ)≤Ü^(1/1440:ℝ):=by
   have KY:Real.log Ù^(1/3:ℝ)=(Real.log Ù^(480:ℕ))^(1/1440:ℝ):=by rw[←Ñ,←û IR.le];norm_num
   rw[KY];exact Ă (by positivity) l8 (by norm_num)
  have h2:100*Ü^(1/1440:ℝ)≤Ü^(1/12:ℝ):=by
   have B':(100:ℝ)≤Ü^(119/1440:ℝ):=by rw[ê oO];linarith only[å (Real.log Ü*(119/1440:ℝ)),Eg]
   calc 100*Ü^(1/1440:ℝ)≤Ü^(119/1440:ℝ)*Ü^(1/1440:ℝ):=by gcongr
   _=Ü^((119/1440:ℝ)+1/1440):=(æ oO _ _).symm
   _=Ü^(1/12:ℝ):=by congr 1;norm_num
  nlinarith only[h1,h2]
 have m':100≤Hj:=by rw[u2,ed];have:(1:ℝ)≤(j:ℝ)^2:=ec (by exact_mod_cast kl);nlinarith only[this,BO]
 have xI:0<Hj:=by linarith only[m']
 have ł:0<jO:=by
  simp only[qu];have I8:(1:ℝ)≤j:=by exact_mod_cast kl
  have:1/(2*(j:ℝ))≤1/2:=by rw[ĵ (by positivity) (by norm_num)];linarith only[I8]
  linarith only[this]
 have Ń:2*jO≤1/3:=by
  simp only[qu];have:(0:ℝ)≤1/(2*(j:ℝ)):=by positivity
  linarith only[this]
 have Al:∀k∈S,∃tk:ℝ,∃w∈Ij,(k:ℝ)≤tk∧tk≤(k:ℝ)+1∧|tk|≤T∧Ã (-jO*(w:ℝ)/Hj)<‖∑p∈(Â ⌈max (Pj j) (Ã ((w:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Ã (((w+1:ℕ):ℝ)/Hj))⌋₊).filter ŋ,f p*(p:ℂ)^(-(1+À*tk))‖:=by intro k hk;obtain⟨_,_,tk,oK,CB,vN,hU⟩:=hS k hk;have dc:=hU j mU;simp only[sm,not_forall,not_le]at dc;obtain⟨w,hw,lE⟩:=dc;exact⟨tk,w,hw,oK,CB,vN,lE⟩
 choose tk wk wd s6 s7 Dh zx using Al;have w1:∀(C0:ℤ),∀w∈Ij,((S.filter (fun k=>k%2=C0∧if hk:k∈S then wk k hk=w else KN)).card:ℝ)≤X^(355/1000:ℝ):=by
  intro C0 w hw;set F:=S.filter (fun k=>k%2=C0∧if hk:k∈S then wk k hk=w else KN);set gi:=(w:ℝ)/Hj;have ig:108*LL≤gi:=by
   have h1:(⌊Hj*Real.log (Pj j)⌋₊:ℝ)≤(w:ℝ):=by exact_mod_cast(Ä.1 hw).1
   have h2:Hj*Real.log (Pj j)-1≤(w:ℝ):=by linarith only[ö (Hj*Real.log (Pj j)),h1]
   have h3:Real.log (Pj j)-1/Hj≤gi:=by
    have:(Hj*Real.log (Pj j)-1)/Hj≤gi:=Ò h2 xI.le;have cM:(Hj*Real.log (Pj j)-1)/Hj=Real.log (Pj j)-1/Hj:=by field_simp
    linarith only[this,cM]
   have gw:1/Hj≤1:=ϟ (by linarith only[m',ł,Ń]) xI.le;linarith only[cv,wP,ł,Ń,h3,gw]
  have fy:0<gi:=by linarith only[cv,ł,Ń,ig]
  have js:gi≤É L:=by
   have h1:(w:ℝ)≤(⌊Hj*Real.log (Qj j)⌋₊:ℝ):=by exact_mod_cast(Ä.1 hw).2
   have ki:0≤Real.log (Qj j):=by rw[fD j kl];split_ifs<;>positivity
   have h2:(w:ℝ)≤Hj*Real.log (Qj j):=Þ h1 (þ (ag xI.le ki));have h3:gi≤Real.log (Qj j):=(Č xI).2 (by linarith only[h2]);have h4:Real.log (Qj j)≤É L:=by rw[←ķ (É L)];exact ç (kp j kl) pM
   linarith only[h3,h4]
  set xZ:=(Â ⌈max (Pj j) (Ã gi)⌉₊ ⌊min (Qj j) (Ã (((w+1:ℕ):ℝ)/Hj))⌋₊).filter ŋ;set Ϲ:=Ã gi;set cJ:=Ã (((w+1:ℕ):ℝ)/Hj);have kF:cJ=Ϲ*Ã (1/Hj):=by simp only[cJ,Ϲ,gi,←ī];congr 1;push_cast;ring
  have tH:Ϲ≤cJ:=by rw[kF];exact le_mul_of_one_le_right (ß _).le (ſ (by positivity))
  have k0:∀p∈xZ,Ϲ≤(p:ℝ)∧(p:ℝ)≤cJ:=fun p hp=>by have hi:=Ä.1 (Á.1 hp).1;exact⟨Þ (Ž _ _) (č.1 hi.1),Þ ((ã (ld (kp j kl).le (ß _).le)).1 hi.2) (bk _ _)⟩
  have pO:∀p∈xZ,Real.log (p:ℝ)≤É L:=fun p hp=>by
   have hi:=Ä.1 (Á.1 hp).1;have z3:(p:ℝ)≤Qj j:=Þ ((ã (ld (kp j kl).le (ß _).le)).1 hi.2) (b3 _ _);have j7:(0:ℝ)<p:=by exact_mod_cast(Á.1 hp).2.pos
   rw[←ķ (É L)];exact ç j7 (Þ z3 pM)
  have td:∑p∈xZ,(1:ℝ)/(p:ℝ)≤3:=bP (ſ fy.le) (by linarith only[m',ł,Ń]) kF.le xZ k0;set Qw:ℝ→ℂ:=fun s=>∑p∈xZ,f p*(p:ℂ)^(-(1+À*s));set V:ℝ:=Ã (-jO*gi);set δ:ℝ:=V/(6*É L);have JO:0<V:=ß _;have Bc:V≤1:=Real.exp_le_one_iff.2 (by nlinarith only[cv,ł,Ń,ig]);have qt:0<δ:=by positivity
  have mE:δ≤1/6:=by simp only[δ];rw[ĵ (by positivity) (by norm_num)];nlinarith only[cv,ł,Ń,ig,js,Bc]
  set r:ℕ:=⌈L/gi⌉₊;have oI:1≤r:=Ī.2 (ϱ nn fy);have wr:L≤(r:ℝ)*gi:=(Č fy).1 (am _);have mN:(r:ℝ)*gi≤L+gi:=by have h1:(r:ℝ)<L/gi+1:=aQ (d8 nn.le fy.le);have h2:=mul_lt_mul_of_pos_right h1 fy;rw[O4,CQ _ fy.ne',ŀ]at h2;exact h2.le
  let Ik:ℤ→ oQ ℝ:=fun k=>if hk:k∈S then ĝ (tk k hk-δ) (tk k hk+δ)else∅;have uY:∀k∈F,cO (Ik k):=fun k hk=>by have io:k∈S:=(Á.1 hk).1;simp only[Ik,aD io];exact bM
  have uZ:(F:oQ ℤ).PairwiseDisjoint Ik:=by
   intro cL i2 cK i1 ϯ;have t8:cL∈S:=(Á.1 i2).1;have t7:cK∈S:=(Á.1 i1).1;have fo:cL%2=C0:=(Á.1 i2).2.1;have oJ:cK%2=C0:=(Á.1 i1).2.1;rw[sO,vZ];intro s nk zO;simp only[Ik,aD t8,aD t7,HB]at nk zO;have Gd:=s6 cL t8;have Ge:=s7 cL t8;have F9:=s6 cK t7;have F_:=s7 cK t7;rcases jF ϯ with iJ|lE
   ·have:(cL:ℝ)+2≤(cK:ℝ):=by exact_mod_cast(by omega:cL+2≤cK)
    linarith only[t8,t7,ł,Ń,mE,nk,zO,Ge,F9,this]
   ·have:(cK:ℝ)+2≤(cL:ℝ):=by exact_mod_cast(by omega:cK+2≤cL)
    linarith only[t8,t7,ł,Ń,mE,nk,zO,Gd,F_,this]
  have m9:(⋃k∈F,Ik k)⊆ĝ (-(T+1)) (T+1):=by intro s hs;simp only[iC]at hs;obtain⟨k,hk,Dw⟩:=hs;have io:k∈S:=(Á.1 hk).1;simp only[Ik,aD io,HB]at Dw;have hT:=bG.1 (Dh k io);exact⟨by linarith only[io,ł,Ń,mE,Dw,hT],by linarith only[io,ł,Ń,mE,Dw,hT]⟩
  have uN:ŭ Qw:=by
   apply ς;intro p hp;have j7:0<p:=(Á.1 hp).2.pos;have:(fun t:ℝ=>f p*(p:ℂ)^(-(1+À*t)))=fun t=>f p*((p:ℂ)⁻¹*Ë (↑(-(t*Real.log p))*I)):=funext fun t=>by rw[ż p j7 t]
   rw[this];fun_prop
  have m4:Ĥ (fun s=>‖Qw s^r‖^2) (ĝ (-(T+1)) (T+1)) Û:=(((uN.pow r).norm).pow 2).continuousOn.integrableOn_Icc;have BK:∀k∈F,(2*δ)*(V/2)^(2*r)≤∫s in Ik k,‖Qw s^r‖^2:=by
   intro k hk;have io:k∈S:=(Á.1 hk).1;have MI:wk k io=w:=by simpa[aD io]using(Á.1 hk).2.2
   simp only[Ik,aD io];have tz:∀s∈ĝ (tk k io-δ) (tk k io+δ),(V/2)^(2*r)≤‖Qw s^r‖^2:=by
    intro s hs;have aO:=eT xZ (fun p hp=>(Á.1 hp).2) f px (É L) (Ε _) pO td s (tk k io);have GS:|s-tk k io|≤δ:=bG.2 ⟨by linarith only[hs.1,io,hs],by linarith only[hs.2,io,hs]⟩;have IP:‖Qw s-Qw (tk k io)‖≤V/2:=by
     calc‖Qw s-Qw (tk k io)‖≤3*É L*|s-tk k io|:=aO
     _≤3*É L*δ:=by gcongr
     _=V/2:=by simp only[δ];field_simp;ring
    have lE:V<‖Qw (tk k io)‖:=by
     have h0:=zx k io;rw[MI]at h0;have JM:V=Ã (-jO*(w:ℝ)/Hj):=by simp only[V,gi];congr 1;ring
     rw[JM];exact h0
    have fz:‖Qw (tk k io)‖≤‖Qw s‖+‖Qw s-Qw (tk k io)‖:=by have:=ŧ (Qw s) (Qw s-Qw (tk k io));simpa using this
    have GZ:V/2≤‖Qw s‖:=by linarith only[io,IP,lE,fz]
    rw[x2,←aC,ġ r 2];exact Í (by positivity) GZ (2*r)
   calc(2*δ)*(V/2)^(2*r)=∫_s in ĝ (tk k io-δ) (tk k io+δ),(V/2)^(2*r):=by rw[b8,Υ,ms (by linarith only[io,qt])];ring
   _≤∫s in ĝ (tk k io-δ) (tk k io+δ),‖Qw s^r‖^2:=ĭ (lh (hs:=lc.ne)) (m4.mono_set (fun s hs=>m9 (gV hk (by simpa[Ik,aD io]using hs)))) bM tz
  have o5:∫s in(-(T+1))..(T+1),‖Qw s^r‖^2≤96*(10:ℝ)^18*((Ó r:ℝ)^2)*Ã ((r:ℝ)/Hj):=by
   have k2:X≤1*Ϲ^r:=by rw[ŀ,show Ϲ^r=Ã ((r:ℝ)*gi)from(ĕ gi r).symm,←ō ax];exact ï.2 wr
   have Fd:1≤1*Ϲ^r:=Þ (by linarith only[å (Ã 10000),j9,ff,ł,Ń]) k2;have iX:=fw xZ (fun p hp=>(Á.1 hp).2) Ϲ cJ (ß _) tH k0 r 1 (T+1) (by norm_num) (by linarith only[j9,ł,Ń]) Fd (fun m=>if m=1 then(1:ℂ)else 0) f (fun m=>by split_ifs<;>simp) px;have Gb:∀s:ℝ,(∑m∈Â ⌈(1:ℝ)⌉₊ ⌊2*(1:ℝ)⌋₊,(if m=1 then(1:ℂ)else 0)*(m:ℂ)^(-(1+À*s)))=1:=by
    intro s;have hI:Â ⌈(1:ℝ)⌉₊ ⌊2*(1:ℝ)⌋₊={1,2}:=by
     have h1:⌈(1:ℝ)⌉₊=1:=by norm_num
     have h2:⌊2*(1:ℝ)⌋₊=2:=by norm_num
     rw[h1,h2];decide
    rw[hI];simp
   simp_rw[Gb,ŀ]at iX;have ul:Ã (12*∑p∈xZ,(1:ℝ)/(p:ℝ))≤(10:ℝ)^18:=(ï.2 (by linarith only[td])).trans lI;have Lz:(T+1)+2*1*cJ^r≤3*(1*Ϲ^r)*Ã ((r:ℝ)/Hj):=by
    have rT:cJ^r=Ϲ^r*Ã ((r:ℝ)/Hj):=by rw[kF,š];congr 1;rw[←ĕ,b2]
    rw[rT];have h1:1≤Ã ((r:ℝ)/Hj):=ſ (by positivity);have h2:T+1≤1*Ϲ^r:=by linarith only[å (Ã 10000),j9,ff,k2]
    nlinarith only[Ş (ß gi) r,j9,ff,k2,h1,ł,Ń]
   calc∫s in(-(T+1))..(T+1),‖Qw s^r‖^2≤32*((T+1)+2*1*cJ^r)*((Ó r:ℝ)^2/(1*Ϲ^r))*Ã (12*∑p∈xZ,(1:ℝ)/(p:ℝ)):=by simpa only[ŀ]using iX
   _≤32*(3*(1*Ϲ^r)*Ã ((r:ℝ)/Hj))*((Ó r:ℝ)^2/(1*Ϲ^r))*(10:ℝ)^18:=by gcongr
   _=96*(10:ℝ)^18*((Ó r:ℝ)^2)*Ã ((r:ℝ)/Hj):=by have DP:Ϲ≠0:=(ß _).ne';field_simp[DP];ring
  have rk:(F.card:ℝ)*(2*δ)*(V/2)^(2*r)≤96*(10:ℝ)^18*((Ó r:ℝ)^2)*Ã ((r:ℝ)/Hj):=by
   have h1:(F.card:ℝ)*((2*δ)*(V/2)^(2*r))≤∑k∈F,∫s in Ik k,‖Qw s^r‖^2:=by
    calc(F.card:ℝ)*((2*δ)*(V/2)^(2*r))=∑_k∈F,((2*δ)*(V/2)^(2*r)):=by simp
    _≤∑k∈F,∫s in Ik k,‖Qw s^r‖^2:=È BK
   have h2:∑k∈F,∫s in Ik k,‖Qw s^r‖^2=∫s in(⋃k∈F,Ik k),‖Qw s^r‖^2:=(Gw F uY uZ (fun k hk=>m4.mono_set (fun s hs=>m9 (gV hk hs)))).symm;have h3:∫s in(⋃k∈F,Ik k),‖Qw s^r‖^2≤∫s in(-(T+1))..(T+1),‖Qw s^r‖^2:=by rw[ų (by linarith only[j9,ł,Ń]),←Ť];exact ŉ m4 (ú fun _=>ĥ _) (ú m9)
   linarith only[h1,h2,h3,o5]
  have FS:(F.card:ℝ)≤(96*(10:ℝ)^18/(2*δ))*(4:ℝ)^r*Ã (2*jO*(r:ℝ)*gi)*((Ó r:ℝ)^2)*Ã ((r:ℝ)/Hj):=by
   have N3:(V/2)^(2*r)=Ã (-2*jO*(r:ℝ)*gi)/(4:ℝ)^r:=by rw[ee,show V^(2*r)=Ã (-2*jO*(r:ℝ)*gi)by simp only[V,←ĕ];push_cast;congr 1;ring,show(2:ℝ)^(2*r)=(4:ℝ)^r by rw[aC];norm_num]
   rw[N3]at rk;have db:0<2*δ*(Ã (-2*jO*(r:ℝ)*gi)/(4:ℝ)^r):=by positivity
   have jx:(F.card:ℝ)≤(96*(10:ℝ)^18*((Ó r:ℝ)^2)*Ã ((r:ℝ)/Hj))/(2*δ*(Ã (-2*jO*(r:ℝ)*gi)/(4:ℝ)^r)):=(ě db).2 (by linarith only[rk]);refine jx.trans (g8 ?_);have lx:δ≠0:=qt.ne';have EG:Ã (-2*jO*(r:ℝ)*gi)≠0:=(ß _).ne';field_simp[lx,EG];rw[←ī];symm;rw[Real.exp_eq_one_iff];ring
  have gt:(0:ℝ)<r:=by exact_mod_cast oI
  have ED:((Ó r:ℝ)^2)≤Ã (2*(r:ℝ)*Real.log (r:ℝ)):=by
   have h1:(Ó r:ℝ)^2≤((r:ℝ)^r)^2:=Í (by positivity) (gD r) 2;have h2:((r:ℝ)^r)^2=Ã (2*(r:ℝ)*Real.log (r:ℝ)):=by rw[←aC,←Ñ,ê gt];congr 1;push_cast;ring
   rw[←h2];exact h1
  have yx:(r:ℝ)≤L/(105*LL):=by
   have h1:(r:ℝ)≤L/gi+1:=(aQ (d8 nn.le fy.le)).le;have h2:L/gi≤L/(108*LL):=ë nn.le (by positivity) ig;have h3:(1:ℝ)≤L/(5000*LL):=by
    rw[fL (by positivity)];have:LL^2/2≤L:=by rw[←ō nn];exact f6 xC.le
    nlinarith only[this,cv]
   calc(r:ℝ)≤L/gi+1:=h1
   _≤L/(108*LL)+L/(5000*LL):=b5 h2 h3
   _≤L/(105*LL):=by
    have ha:L/(108*LL)+L/(5000*LL)=(1/108+1/5000:ℝ)*(L/LL):=by ring
    have hb:L/(105*LL)=(1/105:ℝ)*(L/LL):=by ring
    nlinarith only[ϱ nn xC,gt,h1,h2,h3,ha,hb]
  have tY:Real.log (r:ℝ)≤LL:=by have h1:(r:ℝ)≤L:=Þ yx (bc nn.le (by linarith only[cv,ł,Ń]));exact ç gt h1
  have OG:(4:ℝ)^r=Ã ((r:ℝ)*Real.log 4):=by rw[←Ñ,ê (by norm_num:(0:ℝ)<4)];ring_nf
  have AO:96*(10:ℝ)^18/(2*δ)≤Ã (2*É L):=by
   have h1:96*(10:ℝ)^18/(2*δ)=288*(10:ℝ)^18*É L*Ã (jO*gi):=by simp only[δ,V,CM,aE];field_simp;ring
   rw[h1];have h2:288*(10:ℝ)^18*É L≤Ã (É L):=by
    have Lq:=β (u:=É L) (Ε _);have fn:=gg (by norm_num:(0:ℝ)≤10^12) nn.le;have zM:(10:ℝ)^12≤É L:=by
     rw[gg (by norm_num) nn.le];have vn:=Μ (10000:ℝ) (by norm_num) 10;have OU:(10:ℝ)^24≤Ã 10000:=by
      have:(10000:ℝ)^10/(Ó 10:ℝ)≥(10:ℝ)^24:=by norm_num[Ó]
      linarith only[ł,Ń,vn]
     linarith only[fT,ł,Ń,vn]
    nlinarith only[ĥ (É L),ł,Ń,Lq,zM,dV]
   have h3:Ã (jO*gi)≤Ã (É L):=ï.2 (by nlinarith only[cv,Ń,ig,js,dV,ł]);calc 288*(10:ℝ)^18*É L*Ã (jO*gi)≤Ã (É L)*Ã (É L):=by gcongr
   _=Ã (2*É L):=by rw[←ī];congr 1;ring
  have da:É L≤L/10000:=by
   rw[cQ (by positivity)];have h1:(10:ℝ)^8≤L:=by have:=β (u:=(10000:ℝ)) (by norm_num);linarith only[fT,ł,Ń,this]
   nlinarith only[h1,yT]
  calc(F.card:ℝ)≤Ã (2*É L)*Ã ((r:ℝ)*Real.log 4)*Ã (2*jO*(r:ℝ)*gi)*Ã (2*(r:ℝ)*Real.log (r:ℝ))*Ã ((r:ℝ)/Hj):=FS.trans (by rw[←OG];gcongr)
  _=Ã (2*É L+(r:ℝ)*Real.log 4+2*jO*((r:ℝ)*gi)+2*(r:ℝ)*Real.log (r:ℝ)+(r:ℝ)/Hj):=by rw[←ī,←ī,←ī,←ī];congr 1;ring
  _≤Ã ((355/1000:ℝ)*L):=by
   apply ï.2;have IT:Real.log 4≤4:=by linarith only[Ú (by norm_num:(0:ℝ)<4),ł,Ń]
   have yw:(r:ℝ)*LL≤L/105:=by have:=(ě (by positivity:(0:ℝ)<105*LL)).1 yx;rw[ě (by norm_num)];linarith only[this]
   have wt:2*(r:ℝ)*Real.log (r:ℝ)≤2*L/105:=by have:=Ç tY (by positivity:0≤(r:ℝ));linarith only[yw,this]
   have Ig:(r:ℝ)*Real.log 4≤L/10000:=by nlinarith only[cv,ł,Ń,ig,js,mN,da,IT]
   have If:(r:ℝ)/Hj≤L/10000:=by have:(r:ℝ)/Hj≤(r:ℝ):=bc gt.le (by linarith only[m',ł,Ń]);nlinarith only[cv,ł,Ń,ig,js,da,yw,this]
   have OJ:2*jO*((r:ℝ)*gi)≤(1/3:ℝ)*(L+É L):=by
    have h1:(r:ℝ)*gi≤L+É L:=by linarith only[js,mN]
    nlinarith only[Ń,yT,dV,ł,js,mN]
   linarith only[da,wt,Ig,If,OJ,nn]
  _=X^(355/1000:ℝ):=by rw[ê ax,ġ]
 have Bi:S⊆(({0,1}:Ĉ ℤ).product Ij).biUnion (fun pw=>S.filter (fun k=>k%2=pw.1∧if hk:k∈S then wk k hk=pw.2 else KN)):=by
  intro k hk;refine ð.2 ⟨(k%2,wk k hk),Õ.2 ⟨?_,wd k hk⟩,?_⟩;·simp only[ċ,bq];omega
  ·simp[hk]
 have u0:(Ij.card:ℝ)≤X^(4/1000:ℝ):=by
  rw[BL,Ŏ];have h1:((⌊Hj*Real.log (Qj j)⌋₊+1-⌊Hj*Real.log (Pj j)⌋₊:ℕ):ℝ)≤Hj*Real.log (Qj j)+1:=by
   have bL:⌊Hj*Real.log (Qj j)⌋₊+1-⌊Hj*Real.log (Pj j)⌋₊≤⌊Hj*Real.log (Qj j)⌋₊+1:=dD _ _;have h2:((⌊Hj*Real.log (Qj j)⌋₊+1:ℕ):ℝ)≤Hj*Real.log (Qj j)+1:=by push_cast;linarith only[þ (by rw[fD j kl];split_ifs<;>positivity:(0:ℝ)≤Hj*Real.log (Qj j)),fD,kl,oO,vQ]
   exact Þ (by exact_mod_cast bL) h2
  have u3:Hj≤L*Ã (É L):=by
   have ob:Ü^(1/12:ℝ)≤Ã (É L):=by
    have kr:Ü^(1/12:ℝ)≤Ü:=by
     calc Ü^(1/12:ℝ)≤Ü^(1:ℝ):=Ì (by linarith only[å (10000:ℝ),ar,ł,Ń]) (by norm_num)
     _=Ü:=İ _
    exact Þ kr (Þ ja Bm)
   have I6:(j:ℝ)^2≤L:=by have kr:(j:ℝ)≤É L:=Þ (by exact_mod_cast(Ä.1 (Á.1 mU).1).2) (þ (Ε _));have vV:=Ė kr kr jv.le (Ε _);rw[ϣ nn.le]at vV;nlinarith only[vV]
   have Bo:(1:ℝ)≤Real.log Ù^(1/3:ℝ):=aP (by linarith only[vQ,ł,Ń]) (by norm_num);rw[u2];calc(j:ℝ)^2*Ü^(1/12:ℝ)/Real.log Ù^(1/3:ℝ)≤(j:ℝ)^2*Ü^(1/12:ℝ):=bc (by positivity) Bo
   _≤L*Ã (É L):=by gcongr
  have qV:Real.log (Qj j)≤É L:=by rw[←ķ (É L)];exact ç (kp j kl) pM
  have aJ:Hj*Real.log (Qj j)+1≤Ã (3*É L):=by
   have LF:L*É L+1≤Ã (2*É L):=by
    have Lq:=β (u:=É L) (Ε _);have h2:=Μ (2*É L) (by positivity) 4;norm_num[Ó]at h2;have DL:(2*É L)^4=16*L^2:=by rw[š,show(É L)^4=((É L)^2)^2 by ring,oR nn.le];ring
    rw[DL]at h2;have uV:(100:ℝ)≤L:=by linarith only[å (10000:ℝ),fT,ł,Ń]
    have mJ:É L≤L/10:=by rw[cQ (by linarith only[ł,Ń,uV])];nlinarith only[uV,yT]
    nlinarith only[h2,mJ,uV]
   have ki:0≤Real.log (Qj j):=by rw[fD j kl];split_ifs<;>positivity
   calc Hj*Real.log (Qj j)+1≤(L*Ã (É L))*É L+1:=by linarith only[Ė u3 qV ki (by positivity),u3,qV,ki,yT]
   _≤(L*É L+1)*Ã (É L):=by have:=ſ (Ε L);nlinarith only[this]
   _≤Ã (2*É L)*Ã (É L):=by gcongr
   _=Ã (3*É L):=by rw[←ī];congr 1;ring
  have da:3*É L≤(4/1000:ℝ)*L:=by
   have:É L≤L/1000:=by
    rw[cQ (by positivity)];have:(10:ℝ)^6≤L:=by have:=β (u:=(10000:ℝ)) (by norm_num);linarith only[fT,ł,Ń,this]
    nlinarith only[this,yT]
   linarith only[dV,ł,Ń,this]
  calc((⌊Hj*Real.log (Qj j)⌋₊+1-⌊Hj*Real.log (Pj j)⌋₊:ℕ):ℝ)≤Ã (3*É L):=h1.trans aJ
  _≤Ã ((4/1000:ℝ)*L):=ï.2 da
  _=X^(4/1000:ℝ):=by rw[ê ax,ġ]
 have vk:(2:ℝ)≤X^(1/1000:ℝ):=by
  rw[ê ax];have:(2:ℝ)≤L*(1/1000:ℝ):=by linarith only[å (10000:ℝ),fT,ł,Ń]
  linarith only[å (L*(1/1000:ℝ)),ł,Ń,this]
 calc(S.card:ℝ)≤((({0,1}:Ĉ ℤ).product Ij).biUnion (fun pw=>S.filter (fun k=>k%2=pw.1∧if hk:k∈S then wk k hk=pw.2 else KN))).card:=by exact_mod_cast ą Bi
 _≤∑pw∈({0,1}:Ĉ ℤ).product Ij,((S.filter (fun k=>k%2=pw.1∧if hk:k∈S then wk k hk=pw.2 else KN)).card:ℝ):=by exact_mod_cast Ů
 _≤∑PU∈({0,1}:Ĉ ℤ).product Ij,X^(355/1000:ℝ):=È fun pw M2=>w1 pw.1 pw.2 (Õ.1 M2).2
 _=2*(Ij.card:ℝ)*X^(355/1000:ℝ):=by simp[Ő]
 _≤X^(1/1000:ℝ)*X^(4/1000:ℝ)*X^(355/1000:ℝ):=Ð (Ė vk u0 (ħ _) (by positivity)) (by positivity)
 _=X^(9/25:ℝ):=by rw[←æ ax,←æ ax];congr 1;norm_num
end
section
open Finset MeasureTheory Set Complex
open scoped Classical
lemma gj(g g' jU:ℝ→ℂ)(a B:ℝ)(ue:∀x∈bH a (a+1),Œ g (g' x) x)(vS:∀x∈bH a (a+1),Œ g' (jU x) x)(nX:Ν g' (bH a (a+1)))(jS:Ν jU (bH a (a+1)))(hB:∀x∈ĝ a (a+1),‖jU x‖≤B):‖(∫x in a..(a+1),g x)-(g a+g (a+1))/2‖≤B/8:=by
 have gd:a≤a+1:=by linarith
 let p1:ℝ→ℂ:=fun x=>((x-(a+1/2):ℝ):ℂ);have DU:∀x∈bH a (a+1),Œ p1 1 x:=fun x _=>by have h1:Œ (fun t:ℝ=>t-(a+1/2)) 1 x:=(sw x).sub_const _;simpa[p1]using h1.ofReal_comp
 have h1:=c0 DU ue (aA.intervalIntegrable) (nX.intervalIntegrable);simp only[ŀ]at h1;have wA:p1 (a+1)*g (a+1)-p1 a*g a=(g a+g (a+1))/2:=by simp only[p1];push_cast;ring
 let p2:ℝ→ℂ:=fun x=>((((x-(a+1/2))^2-1/4)/2:ℝ):ℂ);have DR:∀x∈bH a (a+1),Œ p2 (p1 x) x:=fun x _=>by
  have χ:Œ (fun t:ℝ=>t-(a+1/2)) 1 x:=(sw x).sub_const _;have fn:Œ (fun t:ℝ=>(t-(a+1/2))^2) (2*(x-(a+1/2))^1*1) x:=χ.pow 2;have ys:Œ (fun t:ℝ=>((t-(a+1/2))^2-1/4)/2) ((2*(x-(a+1/2))^1*1)/2) x:=(fn.sub_const _).div_const 2;have pc:(2*(x-(a+1/2))^1*1)/2=x-(a+1/2):=by ring
  rw[pc]at ys;simpa[p1,p2]using ys.ofReal_comp
 have DV:Ν p1 (bH a (a+1)):=by
  have:ŭ p1:=by unfold p1;fun_prop
  exact this.continuousOn
 have h2:=c0 DR vS (DV.intervalIntegrable) (jS.intervalIntegrable);have DT:p2 a=0:=by simp only[p2];norm_num
 have DS:p2 (a+1)=0:=by simp only[p2];ring_nf;norm_num
 rw[DT,DS,lW,lW,es,er]at h2;have aO:(∫x in a..(a+1),g x)-(g a+g (a+1))/2=∫x in a..(a+1),p2 x*jU x:=by rw[wA]at h1;rw[h2,h1];ring
 rw[aO];have A2:∀x∈v2 a (a+1),‖p2 x*jU x‖≤B/8:=by
  intro x hx;have sW:x∈ĝ a (a+1):=⟨hx.1.le,hx.2⟩;rw[Đ];have z6:‖p2 x‖≤1/8:=by
   simp only[p2,Ġ,ť];rw[bG];have kr:-(1/2:ℝ)≤x-(a+1/2):=by linarith[sW.1]
   have vV:x-(a+1/2)≤1/2:=by linarith[sW.2]
   have rO:0≤(x-(a+1/2))^2:=ĥ _;have tl:(x-(a+1/2))^2≤1/4:=by nlinarith
   constructor<;>linarith
  have qY:‖jU x‖≤B:=hB x sW;have Ht:0≤B:=Þ (Ć _) qY;calc‖p2 x‖*‖jU x‖≤(1/8)*B:=Ė z6 qY (Ć _) (by norm_num)
  _=B/8:=by ring
 have hint:=Ŵ (a:=a) (b:=a+1) (C:=B/8) (fun x hx=>A2 x (by rwa[iB gd]at hx));simpa[gd,ĩ (by norm_num:(0:ℝ)≤1)]using hint
lemma dE(g g' jU:ℝ→ℂ)(a:ℝ)(H:ℕ)(B:ℝ)(Ht:0≤B)(ue:∀x∈ĝ a (a+H),Œ g (g' x) x)(vS:∀x∈ĝ a (a+H),Œ g' (jU x) x)(nX:Ν g' (ĝ a (a+H)))(jS:Ν jU (ĝ a (a+H)))(hB:∀x∈ĝ a (a+H),‖jU x‖≤B):‖(∑j∈Æ H,g (a+j))-((∫x in a..(a+H),g x)+(g a-g (a+H))/2)‖≤(H:ℝ)*B/8:=by
 induction H with
 |zero=>simp
 |succ k ih=>
  have ju:ĝ a (a+k)⊆ĝ a (a+(k+1:ℕ)):=fun x hx=>⟨hx.1,by push_cast;linarith[hx.2]⟩;have G5:=ih (fun x hx=>ue x (ju hx)) (fun x hx=>vS x (ju hx)) (nX.mono ju) (jS.mono ju) (fun x hx=>hB x (ju hx));have dU:ĝ (a+k) (a+k+1)⊆ĝ a (a+(k+1:ℕ)):=fun x hx=>⟨by linarith[hx.1],by push_cast;linarith[hx.2]⟩;have qz:bH (a+k) (a+k+1)=ĝ (a+k) (a+k+1):=aV (by linarith);have dG:=gj g g' jU (a+k) B (fun x hx=>ue x (dU (qz▸hx))) (fun x hx=>vS x (dU (qz▸hx))) (nX.mono (qz▸dU)) (jS.mono (qz▸dU)) (fun x hx=>hB x (dU hx));have CD:Ν g (ĝ a (a+(k+1:ℕ))):=fun x hx=>(ue x hx).continuousAt.continuousWithinAt;have t':∫x in a..(a+(k+1:ℕ)),g x=(∫x in a..(a+k),g x)+∫x in(a+k)..(a+k+1),g x:=by
   have as:a+((k+1:ℕ):ℝ)=a+k+1:=by push_cast;ring
   rw[as];exact(ŷ ((CD.mono ju).intervalIntegrable_of_Icc (by linarith)) ((CD.mono dU).intervalIntegrable_of_Icc (by linarith))).symm
  have as:a+((k+1:ℕ):ℝ)=a+k+1:=by push_cast;ring
  have ψ:(∑j∈Æ (k+1),g (a+j))-((∫x in a..(a+(k+1:ℕ)),g x)+(g a-g (a+(k+1:ℕ)))/2)=((∑j∈Æ k,g (a+j))-((∫x in a..(a+k),g x)+(g a-g (a+k))/2))-((∫x in(a+k)..(a+k+1),g x)-(g (a+k)+g (a+k+1))/2):=by rw[Ā,t',as];ring
  rw[ψ];calc‖_‖≤‖(∑j∈Æ k,g (a+j))-((∫x in a..(a+k),g x)+(g a-g (a+k))/2)‖+‖(∫x in(a+k)..(a+k+1),g x)-(g (a+k)+g (a+k+1))/2‖:=ŧ _ _
  _≤(k:ℝ)*B/8+B/8:=b5 G5 dG
  _=((k+1:ℕ):ℝ)*B/8:=by push_cast;ring
lemma Ĭ(s:ℂ){x:ℝ}(hx:0<x):Œ (fun t:ℝ=>(t:ℂ)^s) (s*(x:ℂ)^(s-1)) x:=by
 have sX:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 have dM:Œ (fun t:ℝ=>(Real.log t:ℂ)) ((x:ℂ)⁻¹) x:=by simpa[qo]using(sz hx.ne').ofReal_comp
 have cS:Œ (fun t:ℝ=>Ë (s*(Real.log t:ℂ))) (Ë (s*(Real.log x:ℂ))*(s*(x:ℂ)⁻¹)) x:=(dM.const_mul s).cexp;have Ji:(fun t:ℝ=>(t:ℂ)^s)=ᶠ[nhds x](fun t:ℝ=>Ë (s*(Real.log t:ℂ))):=by filter_upwards[lt_mem_nhds hx]with t ht;rw[ñ (by exact_mod_cast ht.ne'),←Ĺ ht.le,ġ]
 have nA:Ë (s*(Real.log x:ℂ))*(s*(x:ℂ)⁻¹)=s*(x:ℂ)^(s-1):=by rw[Ĺ hx.le,ġ s,←ñ sX,Complex.cpow_sub _ _ sX,Complex.cpow_one];ring
 rw[nA]at cS;exact cS.congr_of_eventuallyEq Ji
lemma Ĵ(x:ℝ)(hx:0<x)(s:ℂ):‖(x:ℂ)^s‖=x^s.re:=by rw[ē hx]
lemma c8(a:ℝ)(ha:1≤a)(H:ℕ)(u:ℝ)(hu:1≤|u|):‖(∑j∈Æ H,((a+j:ℝ):ℂ)^(-À*u))-((((a+H:ℝ):ℂ)^(1-À*u)-(a:ℂ)^(1-À*u))/(1-À*u)+((a:ℂ)^(-À*u)-((a+H:ℝ):ℂ)^(-À*u))/2)‖≤(H:ℝ)*(2*u^2/a^2)/8:=by
 set s:ℂ:=-À*u;let g:ℝ→ℂ:=fun x=>(x:ℂ)^s;let g':ℝ→ℂ:=fun x=>s*(x:ℂ)^(s-1);let jU:ℝ→ℂ:=fun x=>s*(s-1)*(x:ℂ)^(s-2);have db:∀x∈ĝ a (a+H),0<x:=fun x hx=>by linarith[hx.1]
 have ue:∀x∈ĝ a (a+H),Œ g (g' x) x:=fun x hx=>Ĭ s (db x hx);have vS:∀x∈ĝ a (a+H),Œ g' (jU x) x:=fun x hx=>by
  have h:=(Ĭ (s-1) (db x hx)).const_mul s;have h2:s-1-1=s-2:=by ring
  simpa[g',jU,ρ,h2]using h
 have nX:Ν g' (ĝ a (a+H)):=fun x hx=>(vS x hx).continuousAt.continuousWithinAt;have jS:Ν jU (ĝ a (a+H)):=nw aA fun x hx=>(Ĭ (s-2) (db x hx)).continuousAt.continuousWithinAt;have hB:∀x∈ĝ a (a+H),‖jU x‖≤2*u^2/a^2:=fun x hx=>by
  simp only[jU,Đ];have sX:0<x:=db x hx;have nk:‖s‖=|u|:=by simp[s]
  have zO:‖s-1‖≤|u|+1:=by have:=ŧ s 1;simp only[nk,jL]at this;exact this
  have ϵ:‖(x:ℂ)^(s-2)‖=1/x^2:=by rw[Ĵ x sX,show(s-2).re=-2 by simp[s],Ŝ sX.le,show(2:ℝ)=((2:ℕ):ℝ)by norm_num,Ñ,ř]
  rw[nk,ϵ];have dH:|u| *‖s-1‖≤2*u^2:=by
   have:|u| *(|u|+1)≤2*u^2:=by nlinarith[jD u]
   nlinarith[ah u]
  calc|u| *‖s-1‖*(1/x^2)≤(2*u^2)*(1/x^2):=by gcongr
  _=2*u^2/x^2:=by ring
  _≤2*u^2/a^2:=by gcongr;exact hx.1
 have s5:=dE g g' jU a H (2*u^2/a^2) (by positivity) ue vS nX jS hB;have zP:(1:ℂ)-À*u≠0:=by intro h;have:=Τ cZ h;simp at this
 have hint:∫x in a..(a+H),g x=(((a+H:ℝ):ℂ)^(1-À*u)-(a:ℂ)^(1-À*u))/(1-À*u):=by
  have hF:∀x∈bH a (a+H),Œ (fun t:ℝ=>(t:ℂ)^(1-À*u)/(1-À*u)) (g x) x:=by
   intro x hx;rw[aV (by linarith:a≤a+H)]at hx;have h:=(Ĭ (1-À*u) (db x hx)).div_const (1-À*u);have iR:(1-À*u)*(x:ℂ)^(1-À*u-1)/(1-À*u)=g x:=by rw[iy _ zP];simp[g,s]
   rwa[iR]at h
  have CD:Ν g (bH a (a+H)):=by rw[aV (by linarith:a≤a+H)];exact fun x hx=>(ue x hx).continuousAt.continuousWithinAt
  rw[ž hF CD.intervalIntegrable,jW]
 rw[hint]at s5;exact s5
lemma eQ(a:ℝ)(ha:1≤a)(H:ℕ)(u:ℝ)(hu:1≤|u|):‖(∑k∈Æ H,((a+k:ℝ):ℂ)^(1-À*u))/(1-À*u)‖≤2*(a+H)^2/u^2+(a+H)/|u|+(H:ℝ)*(2*|u|/a)/8:=by
 set s:ℂ:=1-À*u;have tr:s≠0:=by intro h;have:=Τ cZ h;simp[s]at this
 have ey:|u|≤‖s‖:=by have h1:|s.im|≤‖s‖:=cE s;simpa[s,dB]using h1
 let g:ℝ→ℂ:=fun x=>(x:ℂ)^s/s;let g':ℝ→ℂ:=fun x=>(x:ℂ)^(s-1);let jU:ℝ→ℂ:=fun x=>(s-1)*(x:ℂ)^(s-2);have db:∀x∈ĝ a (a+H),0<x:=fun x hx=>by linarith[hx.1]
 have ue:∀x∈ĝ a (a+H),Œ g (g' x) x:=fun x hx=>by have h:=(Ĭ s (db x hx)).div_const s;rwa[iy _ tr]at h
 have vS:∀x∈ĝ a (a+H),Œ g' (jU x) x:=fun x hx=>by
  have h:=Ĭ (s-1) (db x hx);have h2:s-1-1=s-2:=by ring
  simpa[g',jU,h2]using h
 have nX:Ν g' (ĝ a (a+H)):=fun x hx=>(vS x hx).continuousAt.continuousWithinAt;have jS:Ν jU (ĝ a (a+H)):=nw aA fun x hx=>(Ĭ (s-2) (db x hx)).continuousAt.continuousWithinAt;have hB:∀x∈ĝ a (a+H),‖jU x‖≤2*|u|/a:=fun x hx=>by
  simp only[jU,Đ];have sX:0<x:=db x hx;have nk:‖s-1‖=|u|:=by simp[s]
  have ϵ:‖(x:ℂ)^(s-2)‖=1/x:=by rw[Ĵ x sX,show(s-2).re=-1 by simp[s];norm_num,Ÿ,ř]
  rw[nk,ϵ];calc|u| *(1/x)=|u|/x:=by ring
  _≤|u|/a:=by gcongr;exact hx.1
  _≤2*|u|/a:=by gcongr;linarith
 have s5:=dE g g' jU a H (2*|u|/a) (by positivity) ue vS nX jS hB;have zN:(2:ℂ)-À*u≠0:=by intro h;have:=Τ cZ h;simp at this
 have tt:|u|≤‖(2:ℂ)-À*u‖:=by have h1:|((2:ℂ)-À*u).im|≤‖(2:ℂ)-À*u‖:=cE _;simpa[dB]using h1
 have hint:∫x in a..(a+H),g x=(((a+H:ℝ):ℂ)^(2-À*u)-(a:ℂ)^(2-À*u))/(s*(2-À*u)):=by
  have hF:∀x∈bH a (a+H),Œ (fun t:ℝ=>(t:ℂ)^(2-À*u)/(s*(2-À*u))) (g x) x:=by
   intro x hx;rw[aV (by linarith:a≤a+H)]at hx;have h:=(Ĭ (2-À*u) (db x hx)).div_const (s*(2-À*u));have iR:(2-À*u)*(x:ℂ)^(2-À*u-1)/(s*(2-À*u))=g x:=by
    have h1:(2:ℂ)-À*u-1=s:=by simp[s];ring
    rw[h1,ġ s,mul_div_mul_left _ _ zN]
   rwa[iR]at h
  have CD:Ν g (bH a (a+H)):=by rw[aV (by linarith:a≤a+H)];exact fun x hx=>(ue x hx).continuousAt.continuousWithinAt
  rw[ž hF CD.intervalIntegrable,jW]
 have G4:‖∫x in a..(a+H),g x‖≤2*(a+H)^2/u^2:=by
  rw[hint,ϭ,Đ];have kH:‖((a+H:ℝ):ℂ)^(2-À*u)-(a:ℂ)^(2-À*u)‖≤2*(a+H)^2:=by
   calc _≤‖((a+H:ℝ):ℂ)^(2-À*u)‖+‖(a:ℂ)^(2-À*u)‖:=ŧ _ _
   _=(a+H)^(2:ℝ)+a^(2:ℝ):=by rw[Ĵ (a+H) (by linarith),Ĵ a (by linarith)];simp
   _=(a+H)^2+a^2:=by rw[show(2:ℝ)=((2:ℕ):ℝ)by norm_num,Ñ,Ñ]
   _≤2*(a+H)^2:=by nlinarith only[ha,(ħ H:(0:ℝ)≤H)]
  have mZ:u^2≤‖s‖*‖(2:ℂ)-À*u‖:=by
   have:u^2=|u| *|u|:=by rw[←sq,jD]
   rw[this];exact Ė ey tt (by positivity) (Ć _)
  exact aU (by positivity) kH (by rw[←jD u];positivity) mZ
 have G7:‖(g a-g (a+H))/2‖≤(a+H)/|u|:=by
  simp only[g,ϭ];have kH:‖(a:ℂ)^s/s-((a+H:ℝ):ℂ)^s/s‖≤2*(a+H)/|u|:=by
   rw[←jW,ϭ];have h1:‖(a:ℂ)^s-((a+H:ℝ):ℂ)^s‖≤2*(a+H):=by
    calc _≤‖(a:ℂ)^s‖+‖((a+H:ℝ):ℂ)^s‖:=ŧ _ _
    _=a+(a+H):=by rw[Ĵ a (by linarith),Ĵ (a+H) (by linarith)];simp[s]
    _≤2*(a+H):=by linarith
   exact aU (by positivity) h1 (by positivity) ey
  calc‖(a:ℂ)^s/s-((a+H:ℝ):ℂ)^s/s‖/‖(2:ℂ)‖≤(2*(a+H)/|u|)/2:=by rw[aj];gcongr
  _=(a+H)/|u|:=by ring
 have Ϙ:(∑k∈Æ H,((a+k:ℝ):ℂ)^s)/s=∑k∈Æ H,g (a+k):=by rw[Ξ]
 rw[Ϙ];have fz:‖∑k∈Æ H,g (a+k)‖≤‖(∑k∈Æ H,g (a+k))-((∫x in a..(a+H),g x)+(g a-g (a+H))/2)‖+‖∫x in a..(a+H),g x‖+‖(g a-g (a+H))/2‖:=by have h1:=Ų ((∑k∈Æ H,g (a+k))-((∫x in a..(a+H),g x)+(g a-g (a+H))/2)) ((∫x in a..(a+H),g x)+(g a-g (a+H))/2);have h2:=Ų (∫x in a..(a+H),g x) ((g a-g (a+H))/2);simp only[qa]at h1;linarith
 linarith
lemma e8(ņ H:ℕ)(M:ℝ)(hM:10≤M)(iu:M/3≤ņ)(k1:(ņ:ℝ)≤M)(mj:M≤H)(ml:(H:ℝ)≤2*M)(u:ℝ)(oF:1≤|u|)(ym:|u|≤M):‖((1:ℂ)/(H:ℂ))*∑k∈Æ H,∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u)‖≤400*(M/u^2+u^2/M):=by
 have h9:(0:ℝ)<H:=by linarith
 have Hi:(1:ℝ)≤ņ:=by linarith
 have bZ:∀k∈Æ H,‖(∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u))-(((((ņ+H+k:ℕ):ℝ):ℂ)^(1-À*u)-(((ņ+k:ℕ):ℝ):ℂ)^(1-À*u))/(1-À*u)+((((ņ+k:ℕ):ℝ):ℂ)^(-À*u)-(((ņ+H+k:ℕ):ℝ):ℂ)^(-À*u))/2)‖≤6*u^2/M:=by
  intro k _;have h1:=c8 ((ņ+k:ℕ):ℝ) (by push_cast;linarith) H u oF;have Jr:∀j,((ņ+k+j:ℕ):ℝ)=((ņ+k:ℕ):ℝ)+j:=fun j=>by push_cast;ring
  have Jq:((ņ+H+k:ℕ):ℝ)=((ņ+k:ℕ):ℝ)+H:=by push_cast;ring
  simp_rw[Jr,Jq];refine h1.trans ?_;have N9:M/3≤((ņ+k:ℕ):ℝ):=by push_cast;linarith
  calc(H:ℝ)*(2*u^2/((ņ+k:ℕ):ℝ)^2)/8≤(2*M)*(2*u^2/(M/3)^2)/8:=by gcongr
  _=9/2*(u^2/M):=by field_simp;ring
  _≤6*u^2/M:=by
   have lC:0≤u^2/M:=by positivity
   linarith[show 6*u^2/M=6*(u^2/M)by ring]
 have vl:∀A:ℕ,M/3≤(A:ℝ)→(A:ℝ)≤3*M→‖(∑k∈Æ H,(((A+k:ℕ):ℝ):ℂ)^(1-À*u))/(1-À*u)‖≤80*M^2/u^2+10*M/|u|+2*M*|u|/M:=by
  intro A Kk Kl;have h:=eQ (A:ℝ) (by linarith) H u oF;have cM:∀k,((A+k:ℕ):ℝ)=(A:ℝ)+k:=fun k=>by push_cast;ring
  simp_rw[cM];refine h.trans ?_;have PH:(A:ℝ)+H≤5*M:=by linarith
  have h1:2*((A:ℝ)+H)^2/u^2≤80*M^2/u^2:=by
   calc 2*((A:ℝ)+H)^2/u^2≤2*(5*M)^2/u^2:=by gcongr
   _=50*M^2/u^2:=by ring
   _≤80*M^2/u^2:=by gcongr;norm_num
  have h2:((A:ℝ)+H)/|u|≤10*M/|u|:=by
   calc((A:ℝ)+H)/|u|≤5*M/|u|:=by gcongr
   _≤10*M/|u|:=by gcongr;norm_num
  have h3:(H:ℝ)*(2*|u|/(A:ℝ))/8≤2*M*|u|/M:=by
   calc(H:ℝ)*(2*|u|/(A:ℝ))/8≤(2*M)*(2*|u|/(M/3))/8:=by gcongr
   _=(3/2)*|u|:=by field_simp;ring
   _≤2*M*|u|/M:=by field_simp;linarith[ah u]
  linarith
 have vj:∀A:ℕ,M/3≤(A:ℝ)→(A:ℝ)≤3*M→‖∑k∈Æ H,(((A+k:ℕ):ℝ):ℂ)^(-À*u)‖≤10*M/|u|+1+6*u^2/M:=by
  intro A Kk Kl;have h:=c8 (A:ℝ) (by linarith) H u oF;have cM:∀k,((A+k:ℕ):ℝ)=(A:ℝ)+k:=fun k=>by push_cast;ring
  simp_rw[cM];have NJ:(H:ℝ)*(2*u^2/(A:ℝ)^2)/8≤6*u^2/M:=by
   calc(H:ℝ)*(2*u^2/(A:ℝ)^2)/8≤(2*M)*(2*u^2/(M/3)^2)/8:=by gcongr
   _=9/2*(u^2/M):=by field_simp;ring
   _≤6*u^2/M:=by
    have lC:0≤u^2/M:=by positivity
    linarith[show 6*u^2/M=6*(u^2/M)by ring]
  have ey:|u|≤‖(1:ℂ)-À*u‖:=by have:=cE ((1:ℂ)-À*u);simpa[dB]using this
  have nR:‖((((A:ℝ)+H:ℝ):ℂ)^(1-À*u)-((A:ℝ):ℂ)^(1-À*u))/(1-À*u)‖≤10*M/|u|:=by
   rw[ϭ];have kH:‖(((A:ℝ)+H:ℝ):ℂ)^(1-À*u)-((A:ℝ):ℂ)^(1-À*u)‖≤10*M:=by
    calc _≤‖(((A:ℝ)+H:ℝ):ℂ)^(1-À*u)‖+‖((A:ℝ):ℂ)^(1-À*u)‖:=ŧ _ _
    _=((A:ℝ)+H)+(A:ℝ):=by rw[Ĵ ((A:ℝ)+H) (by linarith),Ĵ (A:ℝ) (by linarith)];simp
    _≤10*M:=by linarith
   exact aU (by positivity) kH (by positivity) ey
  have NK:‖(((A:ℝ):ℂ)^(-À*u)-(((A:ℝ)+H:ℝ):ℂ)^(-À*u))/2‖≤1:=by
   rw[ϭ,aj];have h1:‖((A:ℝ):ℂ)^(-À*u)-(((A:ℝ)+H:ℝ):ℂ)^(-À*u)‖≤2:=by
    calc _≤‖((A:ℝ):ℂ)^(-À*u)‖+‖(((A:ℝ)+H:ℝ):ℂ)^(-À*u)‖:=ŧ _ _
    _=1+1:=by rw[Ĵ (A:ℝ) (by linarith),Ĵ ((A:ℝ)+H) (by linarith)];simp
    _=2:=by norm_num
   linarith
  have fz:=Ų ((∑k∈Æ H,(((A:ℝ)+k:ℝ):ℂ)^(-À*u))-(((((A:ℝ)+H:ℝ):ℂ)^(1-À*u)-((A:ℝ):ℂ)^(1-À*u))/(1-À*u)+(((A:ℝ):ℂ)^(-À*u)-(((A:ℝ)+H:ℝ):ℂ)^(-À*u))/2)) (((((A:ℝ)+H:ℝ):ℂ)^(1-À*u)-((A:ℝ):ℂ)^(1-À*u))/(1-À*u)+(((A:ℝ):ℂ)^(-À*u)-(((A:ℝ)+H:ℝ):ℂ)^(-À*u))/2);simp only[qa]at fz;have s4:=Ų (((((A:ℝ)+H:ℝ):ℂ)^(1-À*u)-((A:ℝ):ℂ)^(1-À*u))/(1-À*u)) ((((A:ℝ):ℂ)^(-À*u)-(((A:ℝ)+H:ℝ):ℂ)^(-À*u))/2);linarith
 set S1:=∑k∈Æ H,(((ņ+H+k:ℕ):ℝ):ℂ)^(1-À*u);set S2:=∑k∈Æ H,(((ņ+k:ℕ):ℝ):ℂ)^(1-À*u);set E1:=∑k∈Æ H,(((ņ+k:ℕ):ℝ):ℂ)^(-À*u);set E2:=∑k∈Æ H,(((ņ+H+k:ℕ):ℝ):ℂ)^(-À*u);set sr:ℂ:=∑k∈Æ H,((∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u))-(((((ņ+H+k:ℕ):ℝ):ℂ)^(1-À*u)-(((ņ+k:ℕ):ℝ):ℂ)^(1-À*u))/(1-À*u)+((((ņ+k:ℕ):ℝ):ℂ)^(-À*u)-(((ņ+H+k:ℕ):ℝ):ℂ)^(-À*u))/2));have tm:(∑k∈Æ H,∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u))=(S1/(1-À*u)-S2/(1-À*u)+(E1-E2)/2)+sr:=by simp only[S1,S2,E1,E2,sr,Ξ,←Ę,←ü];refine Å rfl fun k _=>by ring
 rw[Đ,ϭ,jL,ģ,tm];have hS1:=vl (ņ+H) (by push_cast;linarith) (by push_cast;linarith);have hS2:=vl ņ iu (by linarith);have Kh:=vj ņ iu (by linarith);have Hs:=vj (ņ+H) (by push_cast;linarith) (by push_cast;linarith);have uL:‖sr‖≤(H:ℝ)*(6*u^2/M):=by
  calc‖sr‖≤∑k∈Æ H,‖(∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u))-(((((ņ+H+k:ℕ):ℝ):ℂ)^(1-À*u)-(((ņ+k:ℕ):ℝ):ℂ)^(1-À*u))/(1-À*u)+((((ņ+k:ℕ):ℝ):ℂ)^(-À*u)-(((ņ+H+k:ℕ):ℝ):ℂ)^(-À*u))/2)‖:=ď _ _
  _≤∑_k∈Æ H,(6*u^2/M):=È bZ
  _=(H:ℝ)*(6*u^2/M):=by simp
 have HV:‖(S1/(1-À*u)-S2/(1-À*u)+(E1-E2)/2)+sr‖≤160*M^2/u^2+30*M/|u|+4*M*|u|/M+1+6*u^2/M+(H:ℝ)*(6*u^2/M):=by
  have yp:=Ų (S1/(1-À*u)-S2/(1-À*u)+(E1-E2)/2) sr;have s4:=Ų (S1/(1-À*u)-S2/(1-À*u)) ((E1-E2)/2);have yo:=ŧ (S1/(1-À*u)) (S2/(1-À*u));have yn:‖(E1-E2)/2‖≤(‖E1‖+‖E2‖)/2:=by rw[ϭ,aj];linarith[ŧ E1 E2]
  linarith[hS1,hS2,Kh,Hs,uL,yp,s4,yo,yn,show 80*M^2/u^2+80*M^2/u^2=160*M^2/u^2 by ring,show 10*M/|u|+10*M/|u|+10*M/|u|=30*M/|u|by ring,show 2*M*|u|/M+2*M*|u|/M=4*M*|u|/M by ring]
 have o7:0< |u|:=by linarith
 have qA:0<u^2:=by rw[←jD u];positivity
 have GK:1/|u|≤M/u^2:=by rw[ĵ o7 qA,ŀ,←jD u];nlinarith[ah u]
 have Hw:1/M≤M/u^2:=by rw[ĵ (by linarith) qA,ŀ];nlinarith[jD u]
 have s3:|u|≤u^2:=by nlinarith[jD u]
 calc
 (1:ℝ)/(H:ℝ)*‖_‖≤(1/M)*(160*M^2/u^2+30*M/|u|+4*M*|u|/M+1+6*u^2/M+(2*M)*(6*u^2/M)):=by
  have Kz:(1:ℝ)/(H:ℝ)≤1/M:=Ý (by linarith) mj;have lC:0≤160*M^2/u^2+30*M/|u|+4*M*|u|/M+1+6*u^2/M+(H:ℝ)*(6*u^2/M):=by positivity
  have h2:160*M^2/u^2+30*M/|u|+4*M*|u|/M+1+6*u^2/M+(H:ℝ)*(6*u^2/M)≤160*M^2/u^2+30*M/|u|+4*M*|u|/M+1+6*u^2/M+(2*M)*(6*u^2/M):=by gcongr
  exact Ė Kz (HV.trans h2) (Ć _) (by positivity)
 _=160*(M/u^2)+30*(1/|u|)+4*(|u|/M)+1/M+6*(u^2/M^2)+12*(u^2/M):=by field_simp;ring
 _≤400*(M/u^2+u^2/M):=by
  have h3:|u|/M≤u^2/M:=Ò s3 (by linarith);have h4:u^2/M^2≤u^2/M:=ë (ĥ u) (by linarith) (by nlinarith);have h5:0≤M/u^2:=by positivity
  have h6:0≤u^2/M:=by positivity
  linarith
lemma ek{x:ℝ}(sX:0≤x)(Cu:x≤Ê/2):(2/Ê)*x≤ć x:=lr sX Cu
lemma f3(Δ:ℝ)(lA:ć (Δ/2)≠0):(Ë (↑Δ*À)-1)*((-1/2:ℂ)-(À/2)*((Real.cos (Δ/2)/ć (Δ/2):ℝ):ℂ))=1:=by
 have h1:Ë (↑Δ*À)=((Real.cos Δ:ℝ):ℂ)+((ć Δ:ℝ):ℂ)*À:=by rw[eN,iI,b9]
 rw[h1];have AW:Real.cos Δ=1-2*ć (Δ/2)^2:=by
  have:=vF (Δ/2);have h2:2*(Δ/2)=Δ:=by ring
  rw[h2]at this;have yA:=a3 (Δ/2);linarith
 have tq:ć Δ=2*ć (Δ/2)*Real.cos (Δ/2):=by
  have:=v5 (Δ/2);have h2:2*(Δ/2)=Δ:=by ring
  rw[h2]at this;exact this
 have Dy:((ć (Δ/2):ℝ):ℂ)≠0:=by exact_mod_cast lA
 set s:ℂ:=((ć (Δ/2):ℝ):ℂ);set c:ℂ:=((Real.cos (Δ/2):ℝ):ℂ);have yA:s^2+c^2=1:=by simp only[s,c];exact_mod_cast a3 (Δ/2)
 have Ho:À^2+1=0:=by rw[jl];ring
 rw[AW,tq];simp only[iF,iG,Ϟ,Complex.ofReal_ofNat,Ś,d_];change(1-2*s^2+2*s*c*À-1)*(-1/2-À/2*(c/s))=1;field_simp[Dy];linear_combination 2*s*yA-2*s*c^2*Ho
lemma f7{x y:ℝ}(sX:0<x)(ea:x≤y)(hy:y<2*Ê):Real.cos (y/2)/ć (y/2)≤Real.cos (x/2)/ć (x/2):=by
 have MX:0<ć (x/2):=Ł (by linarith) (by linarith);have MW:0<ć (y/2):=Ł (by linarith) (by linarith);rw[ĵ MW MX];have χ:ć (y/2)*Real.cos (x/2)-Real.cos (y/2)*ć (x/2)=ć ((y-x)/2):=by rw[show(y-x)/2=y/2-x/2 by ring,Real.sin_sub]
 have lC:0≤ć ((y-x)/2):=ck (by linarith) (by linarith);linarith
lemma bF{Δ δ:ℝ}(lx:0<δ)(GB:δ≤Ê)(h1:δ≤Δ)(h2:Δ≤2*Ê-δ):|Real.cos (Δ/2)/ć (Δ/2)|≤4/δ:=by
 have iQ:0<ć (Δ/2):=Ł (by linarith) (by linarith);have mM:ć (δ/2)≤ć (Δ/2):=by
  by_cases tU:Δ/2≤Ê/2;·exact bx (by linarith) tU (by linarith)
  ·push Not at tU;have tb:ć (Δ/2)=ć (Ê-Δ/2):=(Real.sin_pi_sub _).symm;rw[tb];exact bx (by linarith) (by linarith) (by linarith)
 have wp:δ/Ê≤ć (δ/2):=by have:=ek (by linarith:0≤δ/2) (by linarith:δ/2≤Ê/2);linarith[show(2/Ê)*(δ/2)=δ/Ê by ring]
 have vO:Ê≤4:=by linarith[gH]
 rw[jY,Ŭ iQ];calc|Real.cos (Δ/2)|/ć (Δ/2)≤1/ć (Δ/2):=Ò (Real.abs_cos_le_one _) iQ.le
 _≤1/(δ/Ê):=Ý (by positivity) (Þ wp mM)
 _=Ê/δ:=by field_simp
 _≤4/δ:=Ò vO lx.le
lemma ew(θ:ℕ→ℝ)(A B:ℕ)(δ:ℝ)(lx:0<δ)(GB:δ≤Ê)(qQ:MonotoneOn (fun n=>θ (n+1)-θ n) {n|A≤n∧n<B})(q9:∀n,A≤n→n<B→δ≤θ (n+1)-θ n∧θ (n+1)-θ n≤2*Ê-δ):‖∑n∈ó A B,Ë (↑(θ n)*À)‖≤8/δ+2:=by
 by_cases B6:B≤A;·rw[Finset.Ico_eq_empty (by omega),ĳ,fp];positivity
 push Not at B6;let w:ℕ→ℂ:=fun n=>(-1/2:ℂ)-(À/2)*((Real.cos ((θ (n+1)-θ n)/2)/ć ((θ (n+1)-θ n)/2):ℝ):ℂ);let s:ℕ→ℂ:=fun n=>Ë (↑(θ n)*À);have bR:∀n∈ó A B,s n=w n*(s (n+1)-s n):=by
  intro n hn;have h1:=q9 n (ô.1 hn).1 (ô.1 hn).2;have lA:ć ((θ (n+1)-θ n)/2)≠0:=(Ł (by linarith) (by linarith)).ne';have j8:s (n+1)-s n=s n*(Ë (↑(θ (n+1)-θ n)*À)-1):=by simp only[s,bj,œ,←ę];congr 1;push_cast;congr 1;ring
  rw[j8,←ρ,ġ (w n),ρ,ġ (w n)];dsimp only[w];rw[f3 _ lA,œ]
 have kR:∑n∈ó A B,w n*(s (n+1)-s n)=w (B-1)*s B-w A*s A-∑n∈ó A (B-1),(w (n+1)-w n)*s (n+1):=by
  have LS:B=(B-1)+1:=by omega
  have I':∀m:ℕ,A≤ m→∑n∈ó A (m+1),w n*(s (n+1)-s n)=w m*s (m+1)-w A*s A-∑n∈ó A m,(w (n+1)-w n)*s (n+1):=by intro m hm;induction m,hm using ϧ with|base=>simp;ring|succ k hk ih=>rw[fq (by omega:A≤k+1),ih,fq hk];ring
  conv_lhs=>rw[LS]
  rw[I' (B-1) (by omega),←LS]
 have qw:∀n,A≤n→n<B→‖w n‖≤1/2+2/δ:=by
  intro n iW l7;have h1:=q9 n iW l7;have NS:=bF lx GB h1.1 h1.2;simp only[w];calc‖(-1/2:ℂ)-(À/2)*((Real.cos ((θ (n+1)-θ n)/2)/ć ((θ (n+1)-θ n)/2):ℝ):ℂ)‖≤‖(-1/2:ℂ)‖+‖(À/2)*((Real.cos ((θ (n+1)-θ n)/2)/ć ((θ (n+1)-θ n)/2):ℝ):ℂ)‖:=ŧ _ _
  _=1/2+(1/2)*|Real.cos ((θ (n+1)-θ n)/2)/ć ((θ (n+1)-θ n)/2)|:=by rw[Đ,ϭ,x3,ϭ,jL,cD,aj,Ġ,ť]
  _≤1/2+(1/2)*(4/δ):=by gcongr
  _=1/2+2/δ:=by ring
 have ey:∀n,‖s n‖=1:=fun n=>ý (θ n);let c:ℕ→ℝ:=fun n=>Real.cos ((θ (n+1)-θ n)/2)/ć ((θ (n+1)-θ n)/2);have ma:‖∑n∈ó A (B-1),(w (n+1)-w n)*s (n+1)‖≤4/δ:=by
  calc‖∑n∈ó A (B-1),(w (n+1)-w n)*s (n+1)‖≤∑n∈ó A (B-1),‖(w (n+1)-w n)*s (n+1)‖:=ď _ _
  _=∑n∈ó A (B-1),(1/2)*(c n-c (n+1)):=by
   refine Å rfl fun n hn=>?_;rw[Đ,ey,œ];have iW:A≤n:=(ô.1 hn).1;have l7:n+1<B:=by have:=(ô.1 hn).2;omega
   have sV:θ (n+1)-θ n≤θ (n+2)-θ (n+1):=qQ ⟨iW,by omega⟩ ⟨by omega,l7⟩ (sB n);have JB:=q9 n iW (by omega);have JA:=q9 (n+1) (by omega) l7;have EX:c (n+1)≤c n:=f7 (by linarith) sV (by linarith);have zq:w (n+1)-w n=(À/2)*((c n-c (n+1):ℝ):ℂ):=by simp only[w,c];push_cast;ring
   rw[zq,Đ,ϭ,cD,aj,Ġ,ť,ĩ (by linarith)]
  _=(1/2)*(c A-c (B-1)):=by
   rw[←Ï];congr 1;have ii:∀m:ℕ,A≤ m→∑n∈ó A m,(c n-c (n+1))=c A-c m:=by intro m hm;induction m,hm using ϧ with|base=>simp|succ k hk ih=>rw[fq hk,ih];ring
   exact ii (B-1) (by omega)
  _≤(1/2)*(4/δ+4/δ):=by have Ps:=bG.1 (bF lx GB (q9 A b4 B6).1 (q9 A b4 B6).2);have Pr:=bG.1 (bF lx GB (q9 (B-1) (by omega) (by omega)).1 (q9 (B-1) (by omega) (by omega)).2);linarith
  _=4/δ:=by ring
 rw[Å rfl bR,kR];have h1:=ŧ (w (B-1)*s B-w A*s A) (∑n∈ó A (B-1),(w (n+1)-w n)*s (n+1));have h2:=ŧ (w (B-1)*s B) (w A*s A);rw[Đ,Đ,ey,ey,œ,œ]at h2;have h3:=qw (B-1) (by omega) (by omega);have h4:=qw A b4 B6;linarith[show 2/δ+2/δ+4/δ=8/δ by ring]
set_option maxHeartbeats 800000 in lemma a6(a:ℝ)(ha:1≤a)(H:ℕ)(u:ℝ)(hu:0<u):let a1:=u/(a+H+1)^2;‖∑j∈Æ H,((a+j:ℝ):ℂ)^(-À*u)‖≤(u/(a^2)*(H:ℝ)/(2*Ê)+2)*(24/É a1+20):=by
 intro a1;have l9:0<a1:=by positivity
 let θ:ℕ→ℝ:=fun j=>-u*Real.log (a+j);have Ϙ:∑j∈Æ H,((a+j:ℝ):ℂ)^(-À*u)=∑j∈ó 0 H,Ë (↑(θ j)*À):=by
  rw[Finset.range_eq_Ico];refine Å rfl fun j _=>?_;have wU:0<a+j:=by positivity
  rw[ñ (by exact_mod_cast wU.ne'),←Ĺ wU.le];congr 1;simp only[θ];push_cast;ring
 rw[Ϙ];let Δ:ℕ→ℝ:=fun j=>θ (j+1)-θ j;have nx:∀j<H,a1≤Δ (j+1)-Δ j:=by
  intro j hj;have h1:Δ (j+1)-Δ j=u*(Real.log ((a+j+1)/(a+j))-Real.log ((a+j+2)/(a+j+1))):=by simp only[Δ,θ];push_cast;rw[Ě (by positivity) (by positivity),Ě (by positivity) (by positivity)];ring
  rw[h1];have iZ:1/(a+H+1)^2≤Real.log ((a+j+1)/(a+j))-Real.log ((a+j+2)/(a+j+1)):=by
   have hr:(a+j+1)/(a+j)/((a+j+2)/(a+j+1))=1+1/((a+j)*(a+j+2)):=by
    have D3:a+j≠0:=by positivity
    have ID:a+j+2≠0:=by positivity
    have IC:a+j+1≠0:=by positivity
    field_simp;ring
   rw[←Ě (by positivity) (by positivity),hr];have sX:0<1/((a+j)*(a+j+2)):=by positivity
   have GZ:(1/((a+j)*(a+j+2)))/(1+1/((a+j)*(a+j+2)))≤Real.log (1+1/((a+j)*(a+j+2))):=by
    have gw:=Ú (by positivity:0<(1+1/((a+j)*(a+j+2)))⁻¹);rw[Real.log_inv]at gw;have cM:1-(1+1/((a+j)*(a+j+2)))⁻¹=(1/((a+j)*(a+j+2)))/(1+1/((a+j)*(a+j+2))):=by
     have ϯ:(1:ℝ)+1/((a+j)*(a+j+2))≠0:=by positivity
     field_simp;ring
    linarith
   have mZ:(1/((a+j)*(a+j+2)))/(1+1/((a+j)*(a+j+2)))=1/(a+j+1)^2:=by
    have D3:(a+j)*(a+j+2)≠0:=by positivity
    field_simp;ring
   rw[mZ]at GZ;have bL:a+j+1≤a+H+1:=by
    have:(j:ℝ)≤(H:ℝ):=by exact_mod_cast hj.le
    linarith
   exact Þ (Ý (by positivity) (Í (by positivity) bL 2)) GZ
  have a7:=Ç iZ hu.le;rwa[b2]at a7
 have cq:MonotoneOn Δ {n|0≤n∧n<H}:=by
  intro x hx y hy ea;induction y,ea using ϧ with
  |base=>exact b4
  |succ k hk ih=>
   have Lc:k<H:=by have:=hy.2;omega
   have h1:=ih ⟨ů k,Lc⟩;have h2:=nx k Lc;linarith
 have rE:Δ (H-1)-Δ 0≤u/a^2*(H:ℝ):=by
  by_cases h9:H=0;·subst h9;simp
  have ti:∀j,Δ (j+1)-Δ j≤u/a^2:=by
   intro j;have h1:Δ (j+1)-Δ j=u*Real.log (1+1/((a+j)*(a+j+2))):=by
    simp only[Δ,θ];push_cast;have hr:(a+j+1)/(a+j)/((a+j+2)/(a+j+1))=1+1/((a+j)*(a+j+2)):=by
     have D3:a+j≠0:=by positivity
     have ID:a+j+2≠0:=by positivity
     have IC:a+j+1≠0:=by positivity
     field_simp;ring
    rw[←hr,Ě (by positivity) (by positivity),Ě (by positivity) (by positivity),Ě (by positivity) (by positivity)];ring
   rw[h1];have h2:Real.log (1+1/((a+j)*(a+j+2)))≤1/((a+j)*(a+j+2)):=by linarith[Ú (by positivity:0<1+1/((a+j)*(a+j+2)))]
   have h3:1/((a+j)*(a+j+2))≤1/a^2:=by refine Ý (by positivity) ?_;nlinarith[ħ (α:=ℝ) j]
   have h4:=Ç (h2.trans h3) hu.le;rwa[b2]at h4
  have ii:∀m:ℕ,Δ m-Δ 0≤(m:ℝ)*(u/a^2):=by intro m;induction m with|zero=>simp|succ k ih=>have:=ti k;push_cast;linarith
  calc Δ (H-1)-Δ 0≤((H-1:ℕ):ℝ)*(u/a^2):=ii (H-1)
  _≤(H:ℝ)*(u/a^2):=by gcongr;exact_mod_cast dD H 1
  _=u/a^2*(H:ℝ):=by ring
 by_cases h9:H=0;·subst h9;simp;positivity
 set en:ℤ:=⌊(Δ 0+Ê)/(2*Ê)⌋;set eW:ℤ:=⌊(Δ (H-1)+Ê)/(2*Ê)⌋;have Hm:((Â en eW).card:ℝ)≤u/a^2*(H:ℝ)/(2*Ê)+2:=by
  have kN:en≤eW:=bK (Ò (by linarith[cq ⟨b4,by omega⟩ ⟨ů _,by omega⟩ (ů (H-1))]) (by positivity));rw[gI];have as:((eW+1-en).toNat:ℝ)=(eW:ℝ)+1-(en:ℝ):=by
   have:(0:ℤ)≤eW+1-en:=by omega
   have h1:(((eW+1-en).toNat:ℤ):ℝ)=((eW+1-en:ℤ):ℝ):=by exact_mod_cast sN this
   push_cast at h1⊢;linarith
  rw[as];have h1:(eW:ℝ)≤(Δ (H-1)+Ê)/(2*Ê):=qg _;have h2:(Δ 0+Ê)/(2*Ê)-1<(en:ℝ):=by linarith[iD ((Δ 0+Ê)/(2*Ê))]
  have h3:(Δ (H-1)+Ê)/(2*Ê)-(Δ 0+Ê)/(2*Ê)=(Δ (H-1)-Δ 0)/(2*Ê):=by ring
  have h4:(Δ (H-1)-Δ 0)/(2*Ê)≤u/a^2*(H:ℝ)/(2*Ê):=Ò rE (by positivity);linarith
 have d6:∀j∈ó 0 H,⌊(Δ j+Ê)/(2*Ê)⌋∈Â en eW:=by
  intro j hj;rw[ô]at hj;rw[Ä];constructor;·exact bK (Ò (by linarith[cq ⟨b4,by omega⟩ ⟨hj.1,hj.2⟩ hj.1]) (by positivity))
  ·exact bK (Ò (by linarith[cq ⟨hj.1,hj.2⟩ ⟨ů _,by omega⟩ (by omega:j≤H-1)]) (by positivity))
 set δ:ℝ:=min (Ê/2) (É a1);have lx:0<δ:=lt_min (by positivity) (dC.2 l9);have lZ:δ≤Ê:=Þ (b3 _ _) (by linarith[Ņ]);have ug:∀k∈Â en eW,‖∑j∈(ó 0 H).filter (fun j=>⌊(Δ j+Ê)/(2*Ê)⌋=k),Ë (↑(θ j)*À)‖≤24/É a1+20:=by
  intro k _;set Fk:=(ó 0 H).filter (fun j=>⌊(Δ j+Ê)/(2*Ê)⌋=k);set FL:=Fk.filter (fun j=>Δ j≤2*Ê*k-δ);set FM:=Fk.filter (fun j=>2*Ê*k-δ<Δ j∧Δ j<2*Ê*k+δ);set FR:=Fk.filter (fun j=>2*Ê*k+δ≤Δ j);have tE:Fk=FL∪FM∪FR:=by
   ext j;simp only[FL,FM,FR,ĺ,Á];constructor
   ·intro hj;rcases dz (Δ j) (2*Ê*k-δ)with h1|h1;·exact Or.inl (Or.inl ⟨hj,h1⟩)
    ·rcases lt_or_ge (Δ j) (2*Ê*k+δ)with h2|h2;·exact Or.inl (Or.inr ⟨hj,h1,h2⟩)
     ·exact Or.inr ⟨hj,h2⟩
   ·rintro((⟨hj,_⟩|⟨hj,_⟩)|⟨hj,_⟩)<;>exact hj
  have oN:Ϯ FL FM:=by rw[ŗ];intro j _ h1 h2;linarith[h2.1]
  have q5:Ϯ (FL∪FM) FR:=by rw[Finset.disjoint_union_left];exact⟨by rw[ŗ];intro j _ h1 h2;linarith,by rw[ŗ];intro j _ h1 h2;linarith[h1.2]⟩
  have qW:∀(S:Ĉ ℕ),S⊆ó 0 H→(∀x∈S,∀y∈S,∀z,x≤z→z≤y→z∈S)→S=∅∨∃A B,A<B∧B≤H∧S=ó A B:=by
   intro S χ fc;by_cases ϯ:S.Nonempty
   ·right;set A:=S.min' ϯ;set B:=S.max' ϯ+1;have B6:A≤S.max' ϯ:=g0 S _ (a5 S ϯ);refine⟨A,B,by omega,?_,?_⟩;·have:=(ô.1 (χ (a5 S ϯ))).2;omega
    ·ext z;simp only[ô];constructor;·intro hz;exact⟨g0 S z hz,by have:=ei S z hz;omega⟩
     ·rintro⟨h1,h2⟩;exact fc A (vK S ϯ) (S.max' ϯ) (a5 S ϯ) z h1 (by omega)
   ·left;exact Ĳ.1 ϯ
  have u5:∀j∈Fk,2*Ê*k-Ê≤Δ j∧Δ j<2*Ê*k+Ê:=by
   intro j hj;have hk:=(Á.1 hj).2;have h1:(k:ℝ)≤(Δ j+Ê)/(2*Ê):=by rw[←hk];exact qg _
   have h2:(Δ j+Ê)/(2*Ê)<(k:ℝ)+1:=by rw[←hk];exact iD _
   rw[ě (by positivity)]at h1;rw[LZ (by positivity)]at h2;constructor<;>linarith
  have Kd:‖∑j∈FL,Ë (↑(θ j)*À)‖≤8/δ+2:=by
   have fc:∀x∈FL,∀y∈FL,∀z,x≤z→z≤y→z∈FL:=by intro x hx y hy z HO HI;have Da:=(Á.1 hx).1;have C7:=(Á.1 hy).1;have C':=ô.1 (Á.1 Da).1;have C6:=ô.1 (Á.1 C7).1;have HK:z∈ó 0 H:=ô.2 ⟨ů z,by omega⟩;have C3:Δ x≤Δ z:=cq ⟨C'.1,C'.2⟩ ⟨ů z,by omega⟩ HO;have C2:Δ z≤Δ y:=cq ⟨ů z,by omega⟩ ⟨C6.1,C6.2⟩ HI;have zm:z∈Fk:=Á.2 ⟨HK,x6 (by rw[←(Á.1 C7).2];exact bK (Ò (by linarith) (by positivity))) (by rw[←(Á.1 Da).2];exact bK (Ò (by linarith) (by positivity)))⟩;exact Á.2 ⟨zm,Þ C2 (Á.1 hy).2⟩
   rcases qW FL (fun j hj=>(Á.1 (Á.1 hj).1).1) fc with hE|⟨A,B,B6,Oq,u8⟩;·rw[hE,ĳ,fp];positivity
   rw[u8];have cs:∀j,Ë (↑(θ j)*À)=Ë (↑(θ j-2*Ê*((k-1:ℤ):ℝ)*(j:ℝ))*À):=by
    intro j;have ψ:(↑(θ j)*À)=↑(θ j-2*Ê*((k-1:ℤ):ℝ)*(j:ℝ))*À+(((k-1:ℤ)*(j:ℤ):ℤ):ℂ)*(2*Ê*À):=by push_cast;ring
    rw[ψ,ę,ϑ,œ]
   simp_rw[cs];refine ew (fun j=>θ j-2*Ê*((k-1:ℤ):ℝ)*(j:ℝ)) A B δ lx lZ ?_ ?_;·intro x hx y hy ea;have GG:x<B:=hx.2;have HN:y<B:=hy.2;have h1:=cq ⟨ů x,by omega⟩ ⟨ů y,by omega⟩ ea;simp only[Δ]at h1;push_cast;linarith
   ·intro j kl vR;have Es:j∈FL:=u8▸ô.2 ⟨kl,vR⟩;have E5:=u5 j (Á.1 Es).1;have JD:=(Á.1 Es).2;simp only[Δ]at E5 JD;push_cast;constructor<;>linarith[Ņ]
  have Kb:‖∑j∈FR,Ë (↑(θ j)*À)‖≤8/δ+2:=by
   have fc:∀x∈FR,∀y∈FR,∀z,x≤z→z≤y→z∈FR:=by intro x hx y hy z HO HI;have Da:=(Á.1 hx).1;have C7:=(Á.1 hy).1;have C':=ô.1 (Á.1 Da).1;have C6:=ô.1 (Á.1 C7).1;have HK:z∈ó 0 H:=ô.2 ⟨ů z,by omega⟩;have C3:Δ x≤Δ z:=cq ⟨C'.1,C'.2⟩ ⟨ů z,by omega⟩ HO;have C2:Δ z≤Δ y:=cq ⟨ů z,by omega⟩ ⟨C6.1,C6.2⟩ HI;have zm:z∈Fk:=Á.2 ⟨HK,x6 (by rw[←(Á.1 C7).2];exact bK (Ò (by linarith) (by positivity))) (by rw[←(Á.1 Da).2];exact bK (Ò (by linarith) (by positivity)))⟩;exact Á.2 ⟨zm,Þ (Á.1 hx).2 C3⟩
   rcases qW FR (fun j hj=>(Á.1 (Á.1 hj).1).1) fc with hE|⟨A,B,B6,Oq,u8⟩;·rw[hE,ĳ,fp];positivity
   rw[u8];have cs:∀j,Ë (↑(θ j)*À)=Ë (↑(θ j-2*Ê*(k:ℝ)*(j:ℝ))*À):=by
    intro j;have ψ:(↑(θ j)*À)=↑(θ j-2*Ê*(k:ℝ)*(j:ℝ))*À+((k*(j:ℤ):ℤ):ℂ)*(2*Ê*À):=by push_cast;ring
    rw[ψ,ę,ϑ,œ]
   simp_rw[cs];refine ew (fun j=>θ j-2*Ê*(k:ℝ)*(j:ℝ)) A B δ lx lZ ?_ ?_;·intro x hx y hy ea;have GG:x<B:=hx.2;have HN:y<B:=hy.2;have h1:=cq ⟨ů x,by omega⟩ ⟨ů y,by omega⟩ ea;simp only[Δ]at h1;push_cast;linarith
   ·intro j kl vR;have Er:j∈FR:=u8▸ô.2 ⟨kl,vR⟩;have E5:=u5 j (Á.1 Er).1;have JD:=(Á.1 Er).2;simp only[Δ]at E5 JD;push_cast;constructor<;>linarith[Ņ]
  have Kc:‖∑j∈FM,Ë (↑(θ j)*À)‖≤2*δ/a1+1:=by
   have ϥ:(FM.card:ℝ)≤2*δ/a1+1:=by
    by_cases ϯ:FM.Nonempty
    ·set j1:=FM.min' ϯ;set j2:=FM.max' ϯ;have I9:j1∈FM:=vK FM ϯ;have Aq:j2∈FM:=a5 FM ϯ;have I_:j1≤j2:=g0 FM j2 Aq;have I7:j2<H:=(ô.1 (Á.1 (Á.1 Aq).1).1).2;have χ:FM⊆Â j1 j2:=fun j hj=>Ä.2 ⟨g0 FM j hj,ei FM j hj⟩;have EY:(FM.card:ℝ)≤((j2-j1:ℕ):ℝ)+1:=by have bL:FM.card≤j2-j1+1:=(ą χ).trans (by rw[Ŏ];omega);exact_mod_cast bL
     have NF:((j2-j1:ℕ):ℝ)*a1≤Δ j2-Δ j1:=by
      have ii:∀m:ℕ,j1≤ m→m<H→((m-j1:ℕ):ℝ)*a1≤Δ m-Δ j1:=by
       intro m fo Pg;induction m,fo using ϧ with
       |base=>simp
       |succ r hr ih=>
        have h1:=ih (by omega);have h2:=nx r (by omega);have as:((r+1-j1:ℕ):ℝ)=((r-j1:ℕ):ℝ)+1:=by exact_mod_cast(by omega:r+1-j1=r-j1+1)
        rw[as];linarith
      exact ii j2 I_ I7
     have JB:=(Á.1 I9).2;have JA:=(Á.1 Aq).2;have Lj:((j2-j1:ℕ):ℝ)≤2*δ/a1:=(ě l9).2 (by linarith);linarith
    ·rw[Ĳ.1 ϯ,jp,oy];positivity
   calc‖∑j∈FM,Ë (↑(θ j)*À)‖≤∑j∈FM,‖Ë (↑(θ j)*À)‖:=ď _ _
   _=(FM.card:ℝ):=by simp[ý]
   _≤2*δ/a1+1:=ϥ
  have rK:∑j∈Fk,Ë (↑(θ j)*À)=(∑j∈FL,Ë (↑(θ j)*À))+(∑j∈FM,Ë (↑(θ j)*À))+(∑j∈FR,Ë (↑(θ j)*À)):=by rw[tE,υ q5,υ oN]
  set SL:ℂ:=∑j∈FL,Ë (↑(θ j)*À);set SM:ℂ:=∑j∈FM,Ë (↑(θ j)*À);set SR:ℂ:=∑j∈FR,Ë (↑(θ j)*À);rw[rK];have fz:‖SL+SM+SR‖≤‖SL‖+‖SM‖+‖SR‖:=(Ų (SL+SM) SR).trans (b5 (Ų SL SM) (le_refl ‖SR‖));have GA:16/δ+2*δ/a1≤24/É a1+15:=by
   rcases le_total (Ê/2) (É a1)with bL|bL
   ·have sU:δ=Ê/2:=jE bL;rw[sU];have h1:16/(Ê/2)≤11:=by rw[Č (by positivity)];linarith[dl]
    have h2:2*(Ê/2)/a1≤2/É a1:=by
     have ϯ:É a1≠0:=(dC.2 l9).ne';calc 2*(Ê/2)/a1≤2*É a1/a1:=by gcongr
     _=2*É a1/(É a1*É a1):=by rw[ϣ l9.le]
     _=2/É a1:=by field_simp[ϯ]
    have db:0≤1/É a1:=by positivity
    linarith[show 2/É a1=2*(1/É a1)by ring,show 24/É a1=24*(1/É a1)by ring]
   ·have sU:δ=É a1:=lR bL;rw[sU];have h2:2*É a1/a1=2/É a1:=by
     have ϯ:É a1≠0:=(dC.2 l9).ne';calc 2*É a1/a1=2*É a1/(É a1*É a1):=by rw[ϣ l9.le]
     _=2/É a1:=by field_simp[ϯ]
    rw[h2];have db:0≤1/É a1:=by positivity
    linarith[show 16/É a1+2/É a1=18*(1/É a1)by ring,show 24/É a1=24*(1/É a1)by ring]
  linarith[show 8/δ+8/δ=16/δ by ring]
 rw[←ŝ d6];calc‖∑k∈Â en eW,∑j∈(ó 0 H).filter (fun j=>⌊(Δ j+Ê)/(2*Ê)⌋=k),Ë (↑(θ j)*À)‖≤∑k∈Â en eW,‖∑j∈(ó 0 H).filter (fun j=>⌊(Δ j+Ê)/(2*Ê)⌋=k),Ë (↑(θ j)*À)‖:=ď _ _
 _≤∑_k∈Â en eW,(24/É a1+20):=È ug
 _=((Â en eW).card:ℝ)*(24/É a1+20):=by rw[ù,Ħ]
 _≤(u/a^2*(H:ℝ)/(2*Ê)+2)*(24/É a1+20):=by gcongr
lemma fX(a:ℝ)(ha:1≤a)(H:ℕ)(u:ℝ)(hu:0< |u|):let a1:=|u|/(a+H+1)^2;‖∑j∈Æ H,((a+j:ℝ):ℂ)^(-À*u)‖≤(|u|/a^2*(H:ℝ)/(2*Ê)+2)*(24/É a1+20):=by
 rcases jF (abs_pos.1 hu)with D1|db
 ·have DN:0< -u:=by linarith
  have lG:|u|=-u:=fN D1;have fd:‖∑j∈Æ H,((a+j:ℝ):ℂ)^(-À*u)‖=‖∑j∈Æ H,((a+j:ℝ):ℂ)^(-À*(-u))‖:=by
   rw[←cC,bN];congr 1;refine Å rfl fun j _=>?_;have wU:0<a+j:=by positivity
   rw[ñ (by exact_mod_cast wU.ne'),ñ (by exact_mod_cast wU.ne'),←Ĺ wU.le,←κ];congr 1;simp only[bO,O1,Θ,ak,b_];ring
  rw[fd,lG];simpa only[b_]using a6 a ha H (-u) DN
 ·rw[Ŭ db];exact a6 a ha H u db
lemma e9(ņ H:ℕ)(M:ℝ)(hM:10≤M)(iu:M/3≤ņ)(k1:(ņ:ℝ)≤M)(mj:M≤H)(ml:(H:ℝ)≤2*M)(u:ℝ)(oF:1≤|u|)(ym:|u|≤M^2):‖((1:ℂ)/(H:ℂ))*∑k∈Æ H,∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u)‖≤5000*(É |u|+M/É |u|):=by
 have h9:(0:ℝ)<H:=by linarith
 have oG:0< |u|:=by linarith
 have bZ:∀k∈Æ H,‖∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u)‖≤5000*(É |u|+M/É |u|):=by
  intro k hk;have nU:(k:ℝ)≤(H:ℝ):=by exact_mod_cast(á.1 hk).le
  have Lv:M/3≤((ņ+k:ℕ):ℝ):=by push_cast;linarith
  have Lw:((ņ+k:ℕ):ℝ)≤3*M:=by push_cast;linarith
  have cM:∀j,((ņ+k+j:ℕ):ℝ)=((ņ+k:ℕ):ℝ)+j:=fun j=>by push_cast;ring
  simp_rw[cM];have ly:=fX ((ņ+k:ℕ):ℝ) (by linarith) H u oG;refine ly.trans ?_;set a:=((ņ+k:ℕ):ℝ);set a1:=|u|/(a+H+1)^2;have Px:a+H+1≤6*M:=by linarith
  have mS:|u|/(36*M^2)≤a1:=by simp only[a1];exact ë oG.le (by positivity) (by nlinarith)
  have rN:É |u|/(6*M)≤É a1:=by
   have h1:É (|u|/(36*M^2))=É |u|/(6*M):=by rw[Cn oG.le,show 36*M^2=(6*M)^2 by ring,CU (by linarith)]
   rw[←h1];exact vE mS
  have LV:24/É a1≤144*M/É |u|:=by
   calc 24/É a1≤24/(É |u|/(6*M)):=ë (by norm_num) (by positivity) rN
   _=144*M/É |u|:=by field_simp;ring
  have yJ:|u|/a^2*(H:ℝ)/(2*Ê)+2≤3*|u|/M+2:=by
   have vO:(6:ℝ)≤2*Ê:=by linarith[dl]
   have h1:|u|/a^2*(H:ℝ)/(2*Ê)≤|u|/(M/3)^2*(2*M)/6:=by gcongr
   have h2:|u|/(M/3)^2*(2*M)/6=3*|u|/M:=by field_simp;ring
   linarith
  have Dv:|u|/É |u|=É |u|:=by rw[lf (dC.2 oG).ne',ϣ oG.le]
  have Gf:1≤É |u|:=Real.one_le_sqrt.2 oF;have HS:|u|/M≤É |u|:=by
   rw[Č (by linarith)];have:É |u|≤M:=by rw[cQ (by linarith)];exact ym
   have:=Ç this (Ε |u|);rw[ϣ oG.le]at this;exact this
  have dH:(3*|u|/M+2)*(144*M/É |u|+20)≤5000*(É |u|+M/É |u|):=by
   have h1:(3*|u|/M)*(144*M/É |u|)=432*É |u|:=by
    calc(3*|u|/M)*(144*M/É |u|)=432*(|u|/É |u|):=by field_simp;ring
    _=432*É |u|:=by rw[Dv]
   have h2:(3*|u|/M)*20≤60*É |u|:=by linarith[show(3*|u|/M)*20=60*(|u|/M)by ring]
   have h3:2*(144*M/É |u|)=288*(M/É |u|):=by ring
   have h4:(40:ℝ)≤40*É |u|:=by linarith
   have M9:0≤É |u|:=Ε _;have M8:0≤M/É |u|:=by positivity
   linarith[show(3*|u|/M+2)*(144*M/É |u|+20)=(3*|u|/M)*(144*M/É |u|)+(3*|u|/M)*20+2*(144*M/É |u|)+40 by ring]
  calc(|u|/a^2*(H:ℝ)/(2*Ê)+2)*(24/É a1+20)≤(3*|u|/M+2)*(144*M/É |u|+20):=by gcongr
  _≤5000*(É |u|+M/É |u|):=dH
 rw[Đ,ϭ,jL,ģ];calc(1:ℝ)/(H:ℝ)*‖∑k∈Æ H,∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u)‖≤(1/(H:ℝ))*∑k∈Æ H,‖∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u)‖:=by gcongr;exact ď _ _
 _≤(1/(H:ℝ))*∑_k∈Æ H,(5000*(É |u|+M/É |u|)):=Ç (È bZ) (by positivity)
 _=5000*(É |u|+M/É |u|):=by simp;field_simp
lemma fY(τ:Ĉ ℝ)(ă:ℝ)(ho:ă∈τ)(sI:∀a∈τ,∀b∈τ,a≠b→1≤|a-b|):∑ė∈τ.filter (fun t=>t≠ă),(1:ℝ)/(ă-ė)^2≤4:=by
 set ye:=τ.filter (fun t=>t≠ă);by_cases ϯ:ye.Nonempty
 ·set K:=ye.sup (fun t=>⌊|ă-t|⌋₊);have d6:∀t∈ye,⌊|ă-t|⌋₊∈Â 1 K:=fun t ht=>Ä.2 ⟨cW (by push_cast;exact sI ă ho t (Á.1 ht).1 (Ne.symm (Á.1 ht).2)),iE (f:=fun t=>⌊|ă-t|⌋₊) ht⟩;have r':∀k∈Â 1 K,(ye.filter (fun t=>⌊|ă-t|⌋₊=k)).card≤2:=by
   intro k _;set F:=ye.filter (fun t=>⌊|ă-t|⌋₊=k);set FL:=F.filter (fun t=>t<ă);set FR:=F.filter (fun t=>ă≤t);have χ:F⊆FL∪FR:=fun t ht=>by simp only[FL,FR,ĺ,Á];rcases lt_or_ge t ă with h|h;exact Or.inl ⟨ht,h⟩;exact Or.inr ⟨ht,h⟩
   have yT:FL.card≤1:=iL.2 fun a ha b hb=>by
    by_contra ϯ;have Fb:=(Á.1 ha).1;have E4:=(Á.1 hb).1;have A4:a∈τ:=(Á.1 (Á.1 Fb).1).1;have A1:b∈τ:=(Á.1 (Á.1 E4).1).1;have zI:=sI a A4 b A1 ϯ;have Nu:(k:ℝ)≤ă-a∧ă-a<(k:ℝ)+1:=by have hk:=(Á.1 Fb).2;have lG:|ă-a|=ă-a:=Ŭ (by linarith[(Á.1 ha).2]);rw[←lG];exact⟨by rw[←hk];exact þ (ah _),by rw[←hk];exact ö _⟩
    have Nt:(k:ℝ)≤ă-b∧ă-b<(k:ℝ)+1:=by have hk:=(Á.1 E4).2;have lG:|ă-b|=ă-b:=Ŭ (by linarith[(Á.1 hb).2]);rw[←lG];exact⟨by rw[←hk];exact þ (ah _),by rw[←hk];exact ö _⟩
    have:|a-b|<1:=vD.2 ⟨by linarith,by linarith⟩;linarith
   have PB:FR.card≤1:=iL.2 fun a ha b hb=>by
    by_contra ϯ;have Fb:=(Á.1 ha).1;have E4:=(Á.1 hb).1;have A4:a∈τ:=(Á.1 (Á.1 Fb).1).1;have A1:b∈τ:=(Á.1 (Á.1 E4).1).1;have zI:=sI a A4 b A1 ϯ;have Nu:(k:ℝ)≤a-ă∧a-ă<(k:ℝ)+1:=by
     have hk:=(Á.1 Fb).2;have lG:|ă-a|=a-ă:=by rw[dA];exact ĩ (by linarith[(Á.1 ha).2])
     rw[←lG];exact⟨by rw[←hk];exact þ (ah _),by rw[←hk];exact ö _⟩
    have Nt:(k:ℝ)≤b-ă∧b-ă<(k:ℝ)+1:=by
     have hk:=(Á.1 E4).2;have lG:|ă-b|=b-ă:=by rw[dA];exact ĩ (by linarith[(Á.1 hb).2])
     rw[←lG];exact⟨by rw[←hk];exact þ (ah _),by rw[←hk];exact ö _⟩
    have:|a-b|<1:=vD.2 ⟨by linarith,by linarith⟩;linarith
   exact(ą χ).trans ((dq FL FR).trans (by omega))
  have H3:∑k∈Â 1 K,(1:ℝ)/(k:ℝ)^2≤2:=by
   have ii:∀n:ℕ,1≤n→∑k∈Â 1 n,(1:ℝ)/(k:ℝ)^2≤2-1/(n:ℝ):=by
    intro n hn;induction n,hn using ϧ with
    |base=>norm_num
    |succ m hm ih=>
     have gA:Â 1 (m+1)=insert (m+1) (Â 1 m):=by ext x;simp only[Ä,ċ];omega
     rw[gA,Ċ (by simp)];have f4:(0:ℝ)< m:=by exact_mod_cast hm
     have dG:(1:ℝ)/((m+1:ℕ):ℝ)^2≤1/(m:ℝ)-1/((m+1:ℕ):ℝ):=by
      push_cast;have h1:1/(m:ℝ)-1/((m:ℝ)+1)=1/((m:ℝ)*((m:ℝ)+1)):=by field_simp;ring
      rw[h1];exact Ý (by positivity) (by nlinarith)
     linarith
   have Oc:1≤K:=by obtain⟨t,ht⟩:=ϯ;exact Þ (Ä.1 (d6 t ht)).1 (Ä.1 (d6 t ht)).2
   linarith[ii K Oc,show(0:ℝ)≤1/(K:ℝ)by positivity]
  rw[←ŝ d6];calc
  ∑k∈Â 1 K,∑t∈ye.filter (fun t=>⌊|ă-t|⌋₊=k),(1:ℝ)/(ă-t)^2≤∑k∈Â 1 K,∑_t∈ye.filter (fun t=>⌊|ă-t|⌋₊=k),(1:ℝ)/(k:ℝ)^2:=by
   refine È fun k hk=>È fun t ht=>?_;have CC:(0:ℝ)<k:=by exact_mod_cast(Ä.1 hk).1
   have bL:(k:ℝ)≤|ă-t|:=by rw[←(Á.1 ht).2];exact þ (ah _)
   rw[←jD (ă-t)];exact Ý (by positivity) (Í CC.le bL 2)
  _=∑k∈Â 1 K,((ye.filter (fun t=>⌊|ă-t|⌋₊=k)).card:ℝ)*((1:ℝ)/(k:ℝ)^2):=by simp
  _≤∑k∈Â 1 K,2*((1:ℝ)/(k:ℝ)^2):=by refine È fun k hk=>Ð (by exact_mod_cast r' k hk) (by positivity)
  _=2*∑k∈Â 1 K,(1:ℝ)/(k:ℝ)^2:=(Ï _ _ _).symm
  _≤2*2:=by gcongr
  _=4:=by norm_num
 ·rw[Ĳ.1 ϯ,ĳ];norm_num
lemma ej(ņ H:ℕ)(M:ℝ)(hM:10≤M)(CK:ņ=⌊M/2⌋₊)(hH:H=⌈M⌉₊)(m:ℕ)(hm:m∈Â ⌈M⌉₊ ⌊2*M⌋₊):(H:ℝ)/4≤((Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m)).card:=by
 have fo:M≤(m:ℝ):=č.1 (Ä.1 hm).1;have oJ:(m:ℝ)≤2*M:=(ã (by linarith)).1 (Ä.1 hm).2;have iu:M/2-1<(ņ:ℝ):=by rw[CK];linarith[ö (M/2)]
 have k1:(ņ:ℝ)≤M/2:=by rw[CK];exact þ (by linarith)
 have mj:M≤(H:ℝ):=by rw[hH];exact am M
 have ml:(H:ℝ)<M+1:=by rw[hH];exact aQ (by linarith)
 have IJ:ņ≤ m:=by
  have:(ņ:ℝ)≤(m:ℝ):=by linarith
  exact_mod_cast this
 set d:=m-ņ;have G_:(d:ℝ)=(m:ℝ)-(ņ:ℝ):=η IJ;set en:=if d<H then 0 else d-(H-1);set eW:=min d (H-1);have χ:(Â en eW).image (fun k=>(k,d-k))⊆(Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m):=by
  intro kj Ei;obtain⟨k,hk,rfl⟩:=Ö.1 Ei;rw[Ä]at hk;rw[Á,Õ,á,á];have Hr:1≤H:=by
   have:(1:ℝ)≤(H:ℝ):=by linarith
   exact_mod_cast this
  have nU:k<H:=by have:=Þ hk.2 (bk d (H-1));omega
  have AL:d-k<H:=by
   by_cases h:d<H;·omega
   ·simp only[en,Ŧ h]at hk;omega
  have G0:k≤d:=Þ hk.2 (b3 d (H-1));exact⟨⟨nU,AL⟩,by omega⟩
 have dt:ap (fun k=>(k,d-k)) (Â en eW):=fun a _ b _ h=>(Prod.mk.inj h).1;have A0:(Â en eW).card≤((Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m)).card:=by rw[←Ľ dt];exact ą χ
 have AZ:(H:ℝ)/4≤((Â en eW).card:ℝ):=by
  rw[Ŏ];by_cases h:d<H;·have An:en=0:=Η h;have Ao:eW=d:=jE (by omega);rw[An,Ao,Gt];push_cast;linarith
  ·have An:en=d-(H-1):=Ŧ h;have Ao:eW=H-1:=lR (by omega);rw[An,Ao];have Hr:1≤H:=by
    have:(1:ℝ)≤(H:ℝ):=by linarith
    exact_mod_cast this
   have yM:d≤2*(H-1):=by
    have:(d:ℝ)≤2*((H:ℝ)-1):=by linarith
    have as:((2*(H-1):ℕ):ℝ)=2*((H:ℝ)-1):=by
     have:((H-1:ℕ):ℝ)=(H:ℝ)-1:=by rw[η Hr];simp
     push_cast;linarith
    exact_mod_cast(as▸this)
   have cr:H-1+1-(d-(H-1))=2*H-1-d:=by omega
   rw[cr];have as:((2*H-1-d:ℕ):ℝ)=2*(H:ℝ)-1-(d:ℝ):=by
    have bL:d≤2*H-1:=by omega
    have h1:((2*H-1-d:ℕ):ℝ)=((2*H-1:ℕ):ℝ)-(d:ℝ):=η bL;have h2:((2*H-1:ℕ):ℝ)=2*(H:ℝ)-1:=by rw[η (by omega:1≤2*H)];push_cast;ring
    rw[h1,h2]
   rw[as];linarith
 exact Þ AZ (by exact_mod_cast A0)
set_option maxHeartbeats 1200000 in lemma iY:vw:=by
 refine⟨100000,Ã (Ã 1000),by norm_num,fun X T M hX j9 ff rf mg b τ yg mB kw=>?_⟩;set L:=Real.log X with rg;set LL:=Real.log L with pT;have ax:0<X:=î (ß _) hX;have fT:Ã 1000≤L:=by rw[rg,←ķ (Ã 1000)];exact ç (ß _) hX
 have cv:(1000:ℝ)≤LL:=by rw[pT,←ķ 1000];exact ç (ß _) fT
 have nn:0<L:=by linarith[å (1000:ℝ)]
 have xC:0<LL:=by linarith
 have yP:Ã 1000≤X:=Þ fT (by linarith[Ú ax]);have mh:X^(99/100:ℝ)≤M:=by
  have h1:X^(99/100:ℝ)≤X/Ã (L/LL):=by
   rw[ě (ß _),ê ax,←ī];conv_rhs=>rw[←ō ax]
   apply ï.2;have:L/LL≤(1/100:ℝ)*L:=by rw[Č xC];nlinarith
   linarith
  exact Þ h1 rf
 have BD:10≤M:=by
  have h1:(10:ℝ)≤X^(99/100:ℝ):=by
   rw[ê ax];have:(10:ℝ)≤L*(99/100:ℝ):=by linarith[å (1000:ℝ)]
   linarith[å (L*(99/100:ℝ))]
  linarith
 have fE:0<M:=by linarith
 set S:ℝ→ℂ:=fun t=>∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,b m*(m:ℂ)^(-(1+À*t));set E:ℝ:=∑t∈τ,‖S t‖^2;set B2:ℝ:=∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖b m‖^2;have Kj:0≤B2:=ā fun _ _=>ĥ _;by_cases LN:E=0;·rw[LN];positivity
 have BU:0<E:=KK (ā fun _ _=>ĥ _) (Ne.symm LN);set ņ:ℕ:=⌊M/2⌋₊;set H:ℕ:=⌈M⌉₊;have iu:M/3≤(ņ:ℝ):=by have:=ö (M/2);linarith
 have k1:(ņ:ℝ)≤M:=by have:=þ (by linarith:0≤M/2);linarith
 have mj:M≤(H:ℝ):=am M;have ml:(H:ℝ)≤2*M:=by have:=aQ fE.le;linarith
 have h9:(0:ℝ)<H:=by linarith
 set c:ℝ→ℂ:=fun t=>jK (S t);set K:ℝ→ℂ:=fun u=>((1:ℂ)/(H:ℂ))*∑k∈Æ H,∑j∈Æ H,(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*u);have uo:E^2≤(4*B2/M^2)*∑ă∈τ,∑ė∈τ,‖c ă‖*‖c ė‖*‖K (ă-ė)‖:=by
  have FW:(E:ℂ)=∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,(b m/(m:ℂ))*∑t∈τ,c t*(m:ℂ)^(-À*t):=by
   have h1:(E:ℂ)=∑t∈τ,c t*S t:=by simp only[E,c,ai];refine Å rfl fun t _=>?_;rw[Ś,←rD,ġ];rfl
   rw[h1];simp_rw[S,Ï];rw[ÿ];refine Å rfl fun m hm=>?_;refine Å rfl fun t _=>?_;have f4:0< m:=î (Ī.2 fE) (Ä.1 hm).1;have ϵ:(m:ℂ)^(-(1+À*t))=(m:ℂ)⁻¹*(m:ℂ)^(-À*t):=by
    have Nh:(m:ℂ)≠0:=by exact_mod_cast f4.ne'
    rw[show-(1+À*t)=(-1:ℂ)+(-À*t)by ring,aM _ _ Nh,dj]
   rw[ϵ,ϝ];ring
  have Oo:E^2≤(∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖b m/(m:ℂ)‖^2)*(∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2):=by
   have xN:E=‖(E:ℂ)‖:=by rw[Ġ,ť,Ŭ BU]
   rw[xN,FW];calc‖∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,(b m/(m:ℂ))*∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2≤(∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖b m/(m:ℂ)‖*‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖)^2:=by refine Í (Ć _) ?_ 2;exact(ď _ _).trans (È fun m _=>by rw[Đ])
   _≤_:=c6 _ _ _
  have pH:∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖b m/(m:ℂ)‖^2≤B2/M^2:=by simp only[B2,Ξ];refine È fun m hm=>?_;rw[ϭ,ģ,ee];have GY:M≤(m:ℝ):=č.1 (Ä.1 hm).1;exact ë (ĥ _) (by positivity) (Í fE.le GY 2)
  have s_:∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2≤4*((1/(H:ℝ))*∑k∈Æ H,∑j∈Æ H,‖∑t∈τ,c t*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*t)‖^2):=by
   have h1:∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2≤(4/(H:ℝ))*∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,(((Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m)).card:ℝ)*‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2:=by
    rw[Ï];refine È fun m hm=>?_;have hw:=ej ņ H M BD rfl rfl m hm;have j8:(1:ℝ)≤(4/(H:ℝ))*(((Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m)).card:ℝ):=by rw[div_mul_eq_mul_div,fL h9];linarith
    calc‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2=1*‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2:=(ŀ _).symm
    _≤((4/(H:ℝ))*(((Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m)).card:ℝ))*‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2:=by gcongr
    _=_:=by ring
   have h2:∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,(((Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m)).card:ℝ)*‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2≤∑k∈Æ H,∑j∈Æ H,‖∑t∈τ,c t*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*t)‖^2:=by
    have kO:∀m,(((Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m)).card:ℝ)*‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2=∑kj∈(Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m),‖∑t∈τ,c t*(((ņ+kj.1+kj.2:ℕ):ℝ):ℂ)^(-À*t)‖^2:=by
     intro m;symm;calc∑kj∈(Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m),‖∑t∈τ,c t*(((ņ+kj.1+kj.2:ℕ):ℝ):ℂ)^(-À*t)‖^2=∑PV∈(Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m),‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2:=Å rfl fun kj Ei=>by rw[(Á.1 Ei).2];simp
     _=(((Æ H×ˢÆ H).filter (fun kj=>ņ+kj.1+kj.2=m)).card:ℝ)*‖∑t∈τ,c t*(m:ℂ)^(-À*t)‖^2:=by simp
    simp_rw[kO];rw[←ao (fun zc _ zb _ ϯ=>by dsimp only[sO];rw[ŗ];intro kj _ h1 h2;exact ϯ (h1.symm.trans h2))];rw[←ϴ];refine à (fun kj Ei=>?_) (fun _ _ _=>ĥ _);obtain⟨m,_,IW⟩:=ð.1 Ei;exact(Á.1 IW).1
   calc _≤(4/(H:ℝ))*_:=h1
   _≤(4/(H:ℝ))*_:=Ç h2 (by positivity)
   _=_:=by ring
  have fB:((1/(H:ℝ))*∑k∈Æ H,∑j∈Æ H,‖∑t∈τ,c t*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*t)‖^2)≤∑ă∈τ,∑ė∈τ,‖c ă‖*‖c ė‖*‖K (ă-ė)‖:=by
   have hC:(((1/(H:ℝ))*∑k∈Æ H,∑j∈Æ H,‖∑t∈τ,c t*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*t)‖^2:ℝ):ℂ)=∑ă∈τ,∑ė∈τ,c ă*jK (c ė)*K (ă-ė):=by
    rw[Ϟ,d_,iG,Β,ai];simp_rw[ai];have fn:∀(n:ℕ),0<n→((‖∑t∈τ,c t*((n:ℝ):ℂ)^(-À*t)‖^2:ℝ):ℂ)=∑ă∈τ,∑ė∈τ,c ă*jK (c ė)*((n:ℝ):ℂ)^(-À*(ă-ė)):=by
     intro n hn;rw[Ś,←rD,bN,ĸ];refine Å rfl fun ă _=>?_;rw[Ï];refine Å rfl fun ė _=>?_;have r3:(0:ℝ)<n:=by exact_mod_cast hn
     have fd:Ŕ ℂ (((n:ℝ):ℂ)^(-À*ė))=((n:ℝ):ℂ)^(À*ė):=by rw[ñ (by exact_mod_cast r3.ne'),ñ (by exact_mod_cast r3.ne'),←Ĺ r3.le,←κ];congr 1;simp only[bO,O1,Θ,ak];ring
     have a7:((n:ℝ):ℂ)^(-À*ă)*((n:ℝ):ℂ)^(À*ė)=((n:ℝ):ℂ)^(-À*(ă-ė)):=by rw[←aM _ _ (by exact_mod_cast r3.ne')];congr 1;push_cast;ring
     rw[bO,fd];change c ă*((n:ℝ):ℂ)^(-À*ă)*(jK (c ė)*((n:ℝ):ℂ)^(À*ė))=_;calc c ă*((n:ℝ):ℂ)^(-À*ă)*(jK (c ė)*((n:ℝ):ℂ)^(À*ė))=c ă*jK (c ė)*(((n:ℝ):ℂ)^(-À*ă)*((n:ℝ):ℂ)^(À*ė)):=by ring
     _=c ă*jK (c ė)*((n:ℝ):ℂ)^(-À*(ă-ė)):=by rw[a7]
    have xz:0<ņ:=by
     have:(0:ℝ)<(ņ:ℝ):=by linarith
     exact_mod_cast this
    have cM:∑k∈Æ H,∑j∈Æ H,((‖∑t∈τ,c t*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*t)‖^2:ℝ):ℂ)=∑k∈Æ H,∑j∈Æ H,∑ă∈τ,∑ė∈τ,c ă*jK (c ė)*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*(ă-ė)):=Å rfl fun k _=>Å rfl fun j _=>fn (ņ+k+j) (by omega);rw[cM];calc
    ((1:ℂ)/(H:ℂ))*∑k∈Æ H,∑j∈Æ H,∑ă∈τ,∑ė∈τ,c ă*jK (c ė)*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*(ă-ė))=((1:ℂ)/(H:ℂ))*∑ă∈τ,∑ė∈τ,∑k∈Æ H,∑j∈Æ H,c ă*jK (c ė)*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*(ă-ė)):=by
     congr 1;calc∑k∈Æ H,∑j∈Æ H,∑ă∈τ,∑ė∈τ,c ă*jK (c ė)*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*(ă-ė))=∑k∈Æ H,∑ă∈τ,∑j∈Æ H,∑ė∈τ,c ă*jK (c ė)*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*(ă-ė)):=Å rfl fun k _=>ÿ
     _=∑ă∈τ,∑k∈Æ H,∑j∈Æ H,∑ė∈τ,c ă*jK (c ė)*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*(ă-ė)):=ÿ
     _=∑ă∈τ,∑k∈Æ H,∑ė∈τ,∑j∈Æ H,c ă*jK (c ė)*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*(ă-ė)):=Å rfl fun ă _=>Å rfl fun k _=>ÿ
     _=∑ă∈τ,∑ė∈τ,∑k∈Æ H,∑j∈Æ H,c ă*jK (c ė)*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*(ă-ė)):=Å rfl fun ă _=>ÿ
    _=∑ă∈τ,∑ė∈τ,c ă*jK (c ė)*K (ă-ė):=by rw[Ï];refine Å rfl fun ă _=>?_;rw[Ï];refine Å rfl fun ė _=>?_;simp only[K,iF,←Ï];ring
   have lC:0≤(1/(H:ℝ))*∑k∈Æ H,∑j∈Æ H,‖∑t∈τ,c t*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*t)‖^2:=by positivity
   rw[←ĩ lC,←ť,←Ġ,hC];calc‖∑ă∈τ,∑ė∈τ,c ă*jK (c ė)*K (ă-ė)‖≤∑ă∈τ,‖∑ė∈τ,c ă*jK (c ė)*K (ă-ė)‖:=ď _ _
   _≤∑ă∈τ,∑ė∈τ,‖c ă*jK (c ė)*K (ă-ė)‖:=È fun _ _=>ď _ _
   _=∑ă∈τ,∑ė∈τ,‖c ă‖*‖c ė‖*‖K (ă-ė)‖:=by refine Å rfl fun ă _=>Å rfl fun ė _=>by simp[Đ]
  calc E^2≤(B2/M^2)*(4*((1/(H:ℝ))*∑k∈Æ H,∑j∈Æ H,‖∑t∈τ,c t*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*t)‖^2)):=Oo.trans (Ė pH s_ (ā fun _ _=>ĥ _) (by positivity))
  _=(4*B2/M^2)*((1/(H:ℝ))*∑k∈Æ H,∑j∈Æ H,‖∑t∈τ,c t*(((ņ+k+j:ℕ):ℝ):ℂ)^(-À*t)‖^2):=by ring
  _≤(4*B2/M^2)*∑ă∈τ,∑ė∈τ,‖c ă‖*‖c ė‖*‖K (ă-ė)‖:=Ç fB (by positivity)
 have zQ:∀ă∈τ,∑ė∈τ,‖K (ă-ė)‖≤25000*M:=by
  intro ă ho;have PE:‖K 0‖≤2*M:=by
   simp only[K,o0,bu,jk,ù,e4,Ħ,œ];have Og:(H:ℂ)≠0:=by exact_mod_cast h9.ne'
   rw[show((1:ℂ)/(H:ℂ))*((H:ℂ)*(H:ℂ))=(H:ℂ)by field_simp];rw[ģ];exact ml
  have BG:∀ė∈τ.filter (fun t=>t≠ă),‖K (ă-ė)‖≤400*M/(ă-ė)^2+10000*X^(3/5:ℝ):=by
   intro ė qB;have qE:ė∈τ:=(Á.1 qB).1;have ϯ:ă≠ė:=Ne.symm (Á.1 qB).2;have oF:1≤|ă-ė|:=mB ă ho ė qE ϯ;have MS:|ă-ė|≤X:=by have h1:=bG.1 (yg ă ho);have h2:=bG.1 (yg ė qE);exact bG.2 ⟨by linarith,by linarith⟩
   rcases dz |ă-ė| (M^(4/5:ℝ))with GT|Nl
   ·have MT:|ă-ė|≤M:=by
     refine Þ GT ?_;calc M^(4/5:ℝ)≤M^(1:ℝ):=Ì (by linarith) (by norm_num)
     _=M:=İ _
    have h:=e8 ņ H M BD iu k1 mj ml (ă-ė) oF MT;refine h.trans ?_;have MV:(ă-ė)^2/M≤X^(3/5:ℝ):=by
     rw[←jD (ă-ė)];have h1:|ă-ė|^2≤M^(8/5:ℝ):=by
      calc|ă-ė|^2≤(M^(4/5:ℝ))^2:=Í (ah _) GT 2
      _=M^(8/5:ℝ):=by rw[←Ñ,←û fE.le];norm_num
     have h2:M^(8/5:ℝ)/M=M^(3/5:ℝ):=by rw[lf fE.ne',←Real.rpow_add_one fE.ne'];congr 1;norm_num
     have h3:M^(3/5:ℝ)≤X^(3/5:ℝ):=Ă fE.le mg (by norm_num);calc|ă-ė|^2/M≤M^(8/5:ℝ)/M:=by gcongr
     _=M^(3/5:ℝ):=h2
     _≤X^(3/5:ℝ):=h3
    have lC:0≤X^(3/5:ℝ):=by positivity
    linarith[show 400*(M/(ă-ė)^2+(ă-ė)^2/M)=400*M/(ă-ė)^2+400*((ă-ė)^2/M)by ring]
   ·have HT:|ă-ė|≤M^2:=by
     have h1:X≤M^2:=by
      have h2:X=(X^(1/2:ℝ))^2:=by rw[←Ñ,←û ax.le];norm_num
      rw[h2];refine Í (by positivity) (Þ (Ì (by linarith) (by norm_num)) mh) 2
     linarith
    have h:=e9 ņ H M BD iu k1 mj ml (ă-ė) oF HT;refine h.trans ?_;have rO:É |ă-ė|≤X^(3/5:ℝ):=by
     rw[ϲ];calc|ă-ė|^(1/2:ℝ)≤X^(1/2:ℝ):=Ă (ah _) MS (by norm_num)
     _≤X^(3/5:ℝ):=Ì (by linarith) (by norm_num)
    have tl:M/É |ă-ė|≤X^(3/5:ℝ):=by
     have h1:M^(2/5:ℝ)≤É |ă-ė|:=by
      rw[ϲ];calc M^(2/5:ℝ)=(M^(4/5:ℝ))^(1/2:ℝ):=by rw[←û fE.le];norm_num
      _≤|ă-ė|^(1/2:ℝ):=Ă (by positivity) Nl.le (by norm_num)
     have h2:M/M^(2/5:ℝ)=M^(3/5:ℝ):=by rw[lf (by positivity),←æ fE,show(3/5:ℝ)+2/5=1 by norm_num,İ]
     calc M/É |ă-ė|≤M/M^(2/5:ℝ):=ë fE.le (by positivity) h1
     _=M^(3/5:ℝ):=h2
     _≤X^(3/5:ℝ):=Ă fE.le mg (by norm_num)
    have lC:0≤400*M/(ă-ė)^2:=by positivity
    linarith
  have Ϻ:∑ė∈τ,‖K (ă-ė)‖=‖K 0‖+∑ė∈τ.filter (fun t=>t≠ă),‖K (ă-ė)‖:=by
   have h1:=(Finset.add_sum_erase τ (fun ė=>‖K (ă-ė)‖) ho).symm;rw[lO]at h1;have h2:τ.erase ă=τ.filter (fun t=>t≠ă):=by ext t;simp[fs,Á,and_comm]
   rw[h1,h2]
  rw[Ϻ];have DX:∑ė∈τ.filter (fun t=>t≠ă),‖K (ă-ė)‖≤1600*M+10000*M:=by
   calc∑ė∈τ.filter (fun t=>t≠ă),‖K (ă-ė)‖≤∑ė∈τ.filter (fun t=>t≠ă),(400*M/(ă-ė)^2+10000*X^(3/5:ℝ)):=È BG
   _=400*M*(∑ė∈τ.filter (fun t=>t≠ă),(1:ℝ)/(ă-ė)^2)+((τ.filter (fun t=>t≠ă)).card:ℝ)*(10000*X^(3/5:ℝ)):=by rw[ü,ù,Ħ,Ï];congr 1;refine Å rfl fun ė _=>by ring
   _≤400*M*4+X^(9/25:ℝ)*(10000*X^(3/5:ℝ)):=by refine b5 (Ç (fY τ ă ho mB) (by positivity)) ?_;have hc:((τ.filter (fun t=>t≠ă)).card:ℝ)≤X^(9/25:ℝ):=Þ (by exact_mod_cast Ō _ _) kw;gcongr
   _=1600*M+10000*X^(24/25:ℝ):=by
    have:X^(9/25:ℝ)*X^(3/5:ℝ)=X^(24/25:ℝ):=by rw[←æ ax];congr 1;norm_num
    linarith[show X^(9/25:ℝ)*(10000*X^(3/5:ℝ))=10000*(X^(9/25:ℝ)*X^(3/5:ℝ))by ring]
   _≤1600*M+10000*M:=by have:X^(24/25:ℝ)≤M:=Þ (Ì (by linarith) (by norm_num)) mh;gcongr
  linarith
 have xD:∀u:ℝ,‖K (-u)‖=‖K u‖:=by
  intro u;rw[←cC];congr 1;simp only[K,bO,Ck,map_one,x5,bN];congr 1;refine Å rfl fun k _=>Å rfl fun j _=>?_;have xz:0<ņ:=by
   have:(0:ℝ)<(ņ:ℝ):=by linarith
   exact_mod_cast this
  have r3:(0:ℝ)<(ņ+k+j:ℕ):=by exact_mod_cast(by omega:0<ņ+k+j)
  rw[ñ (by exact_mod_cast r3.ne'),ñ (by exact_mod_cast r3.ne'),←Ĺ r3.le,←κ];congr 1;simp only[bO,O1,Θ,ak,b_];ring
 have tb:∑ă∈τ,∑ė∈τ,‖c ă‖*‖c ė‖*‖K (ă-ė)‖≤25000*M*E:=by
  have h1:∑ă∈τ,∑ė∈τ,‖c ă‖*‖c ė‖*‖K (ă-ė)‖≤∑ă∈τ,∑ė∈τ,((‖c ă‖^2+‖c ė‖^2)/2)*‖K (ă-ė)‖:=by
   refine È fun ă _=>È fun ė _=>?_;have:‖c ă‖*‖c ė‖≤(‖c ă‖^2+‖c ė‖^2)/2:=by nlinarith[ĥ (‖c ă‖-‖c ė‖)]
   gcongr
  have h2:∑ă∈τ,∑ė∈τ,((‖c ă‖^2+‖c ė‖^2)/2)*‖K (ă-ė)‖=∑ă∈τ,‖c ă‖^2*∑ė∈τ,‖K (ă-ė)‖:=by
   have Ϻ:∑ă∈τ,∑ė∈τ,((‖c ă‖^2+‖c ė‖^2)/2)*‖K (ă-ė)‖=(1/2)*(∑ă∈τ,∑ė∈τ,‖c ă‖^2*‖K (ă-ė)‖)+(1/2)*(∑ă∈τ,∑ė∈τ,‖c ė‖^2*‖K (ă-ė)‖):=by rw[Ï,Ï,←ü];refine Å rfl fun ă _=>?_;rw[Ï,Ï,←ü];refine Å rfl fun ė _=>by ring
   have kz:∑ă∈τ,∑ė∈τ,‖c ė‖^2*‖K (ă-ė)‖=∑ă∈τ,∑ė∈τ,‖c ă‖^2*‖K (ă-ė)‖:=by rw[ÿ];refine Å rfl fun ă _=>Å rfl fun ė _=>?_;rw[show ė-ă=-(ă-ė)by ring,xD]
   rw[Ϻ,kz];have j8:∀ă∈τ,∑ė∈τ,‖c ă‖^2*‖K (ă-ė)‖=‖c ă‖^2*∑ė∈τ,‖K (ă-ė)‖:=fun ă _=>(Ï _ _ _).symm;rw[Å rfl j8];ring
  rw[h2]at h1;calc∑ă∈τ,∑ė∈τ,‖c ă‖*‖c ė‖*‖K (ă-ė)‖≤∑ă∈τ,‖c ă‖^2*(25000*M):=h1.trans (È fun ă ho=>Ç (zQ ă ho) (ĥ _))
  _=25000*M*∑ă∈τ,‖c ă‖^2:=by rw[←ĸ];ring
  _=25000*M*E:=by congr 1;refine Å rfl fun t _=>by simp[c]
 have Hs:E^2≤100000*((1/M)*B2)*E:=by
  calc E^2≤(4*B2/M^2)*(25000*M*E):=uo.trans (Ç tb (by positivity))
  _=100000*((1/M)*B2)*E:=by field_simp;ring
 nlinarith
lemma fi{H:ℕ}(c:ℕ→ℝ)(z:ℕ→ℂ)(B:ℝ)(hB:0≤B)(mc:∀k,k<H→0≤c k)(xk:∀k,k+1<H→c (k+1)≤c k)(hS:∀k,k≤H→‖∑j∈Æ k,z j‖≤B):‖∑j∈Æ H,(c j:ℂ)*z j‖≤(if H=0 then 0 else c 0*B):=by
 induction H with
 |zero=>simp
 |succ n _=>
  simp only[Nat.succ_ne_zero,↓reduceIte];let S:ℕ→ℂ:=fun k=>∑j∈Æ k,z j;have Jb:∀m:ℕ,∑j∈Æ (m+1),(c j:ℂ)*z j=(c m:ℂ)*S (m+1)+∑k∈Æ m,((c k-c (k+1):ℝ):ℂ)*S (k+1):=by intro m;induction m with|zero=>simp[S]|succ m Mz=>rw[Ā,Mz,Ā];have Be:S (m+2)=S (m+1)+z (m+1):=Ā z (m+1);rw[Be];push_cast;ring
  rw[Jb n];have h1:‖(c n:ℂ)*S (n+1)‖≤c n*B:=by rw[Đ,Ġ,ļ (mc n (yc n))];exact Ç (hS (n+1) b4) (mc n (yc n))
  have h2:‖∑k∈Æ n,((c k-c (k+1):ℝ):ℂ)*S (k+1)‖≤∑k∈Æ n,(c k-c (k+1))*B:=by refine(ď _ _).trans (È fun k hk=>?_);have Pl:k<n:=á.1 hk;have aO:0≤c k-c (k+1):=cU.2 (xk k (by omega));rw[Đ,Ġ,ļ aO];exact Ç (hS (k+1) (by omega)) aO
  have ii:∑k∈Æ n,(c k-c (k+1))*B=(c 0-c n)*B:=by
   rw[←ĸ];congr 1;have Dl:∀m:ℕ,∑k∈Æ m,(c k-c (k+1))=c 0-c m:=by intro m;induction m with|zero=>simp|succ m ih=>rw[Ā,ih];ring
   exact Dl n
  calc‖(c n:ℂ)*S (n+1)+∑k∈Æ n,((c k-c (k+1):ℝ):ℂ)*S (k+1)‖≤‖(c n:ℂ)*S (n+1)‖+‖∑k∈Æ n,((c k-c (k+1):ℝ):ℂ)*S (k+1)‖:=Ų _ _
  _≤c n*B+(c 0-c n)*B:=by linarith
  _=c 0*B:=by ring
lemma du(M t:ℝ)(hM:2≤M)(ht:1≤t):‖(∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,(m:ℂ)^(-(1+À*t)))-(((2*M:ℂ)^(-(À*t))-(M:ℂ)^(-(À*t)))/(-(À*t)))‖≤8*(1+t)/M:=by
 have fE:0<M:=by linarith
 have l2:0<t:=by linarith
 set f:ℝ→ℂ:=fun x=>(x:ℂ)^(-(1+À*t));set F:ℝ→ℂ:=fun x=>(x:ℂ)^(-(À*t))/(-(À*t));have As:-(À*(t:ℂ))≠0:=by simp[jm,l2.ne']
 have u7:∀x:ℝ,0<x→Œ F (f x) x:=by
  intro x hx;have h1:=(Ĭ (-(À*t)) hx).div_const (-(À*t));have h2:-(À*(t:ℂ))*(x:ℂ)^(-(À*(t:ℂ))-1)/ -(À*(t:ℂ))=f x:=by rw[iy _ As];simp only[f];congr 1;ring
  rwa[h2]at h1
 have nZ:∀x:ℝ,0<x→Œ f (-(1+À*t)*(x:ℂ)^(-(2+À*t))) x:=by intro x hx;have h1:=Ĭ (-(1+À*t)) hx;convert h1 using 1;congr 2;ring
 have eA:∀a b:ℝ,0<a→a≤b→Ν f (ĝ a b):=fun a b ha _ x hx=>(nZ x (î ha hx.1)).continuousAt.continuousWithinAt;have q0:∀x:ℝ,0<x→‖f x‖=1/x:=fun x hx=>by simp only[f,Ĵ x hx,gM,lo,vL,gO,fQ,fR,ŵ,cB];norm_num[Ÿ,ř]
 have uh:∀x:ℝ,0<x→‖-(1+À*t)*(x:ℂ)^(-(2+À*t))‖≤(1+t)/x^2:=by
  intro x hx;rw[Đ,x3];have h1:‖(1:ℂ)+À*t‖≤1+t:=by refine(Ų _ _).trans ?_;simp[Ġ,ļ l2.le]
  have h2:‖(x:ℂ)^(-(2+À*t))‖=1/x^2:=by
   rw[Ĵ x hx];have sJ:(-(2+À*(t:ℂ))).re=-2:=by simp
   rw[sJ,Ŝ hx.le,show(2:ℝ)=((2:ℕ):ℝ)by norm_num,Ñ,ř]
  rw[h2,b2];exact Ò h1 (by positivity)
 have Ka:∫x in M..(2*M),f x=F (2*M)-F M:=by
  refine ž (fun x hx=>?_) ?_;·rw[aV (by linarith)]at hx;exact u7 x (by linarith[hx.1])
  ·exact(eA M (2*M) fE (by linarith)).intervalIntegrable_of_Icc (by linarith)
 have FT:F (2*M)-F M=(((2*M:ℂ)^(-(À*t))-(M:ℂ)^(-(À*t)))/(-(À*t))):=by simp only[F,jW];push_cast;rfl
 rw[←FT,←Ka];have De:∀m:ℕ,1≤ m→‖f m-∫x in(m:ℝ)..((m:ℝ)+1),f x‖≤(1+t)/(m:ℝ)^2:=by
  intro m hm;have f4:(0:ℝ)< m:=by exact_mod_cast hm
  have χ:f m-∫x in(m:ℝ)..((m:ℝ)+1),f x=∫x in(m:ℝ)..((m:ℝ)+1),(f m-f x):=by rw[y0 sv ((eA m ((m:ℝ)+1) f4 (by linarith)).intervalIntegrable_of_Icc (by linarith)),ga,show((m:ℝ)+1-(m:ℝ))=1 by ring,one_smul]
  rw[χ];have tz:∀x∈ĝ (m:ℝ) ((m:ℝ)+1),‖f m-f x‖≤(1+t)/(m:ℝ)^2:=by
   intro x hx;rw[OY];have iX:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (f':=fun y=>-(1+À*t)*(y:ℂ)^(-(2+À*t))) (s:=ĝ (m:ℝ) ((m:ℝ)+1)) (C:=(1+t)/(m:ℝ)^2) (fun y hy=>(nZ y (by linarith[hy.1])).hasDerivWithinAt) (fun y hy=>(uh y (by linarith[hy.1])).trans (ë (by positivity) (by positivity) (Í f4.le hy.1 2))) (convex_Icc _ _) (Set.left_mem_Icc.2 (by linarith)) hx;have q3:‖x-(m:ℝ)‖≤1:=by rw[ļ (by linarith[hx.1])];linarith[hx.2]
   calc‖f x-f m‖≤(1+t)/(m:ℝ)^2*‖x-(m:ℝ)‖:=iX
   _≤(1+t)/(m:ℝ)^2*1:=Ç q3 (by positivity)
   _=(1+t)/(m:ℝ)^2:=œ _
  calc‖∫x in(m:ℝ)..((m:ℝ)+1),(f m-f x)‖≤((1+t)/(m:ℝ)^2)*|(m:ℝ)+1-(m:ℝ)|:=Ŵ (fun x hx=>by rw[iB (by linarith)]at hx;exact tz x ⟨hx.1.le,hx.2⟩)
  _=(1+t)/(m:ℝ)^2:=by norm_num
 set a:ℕ:=⌈M⌉₊;set b:ℕ:=⌊2*M⌋₊;have kS:M≤(a:ℝ):=am M;have E_:(a:ℝ)<M+1:=aQ fE.le;have uD:(b:ℝ)≤2*M:=þ (by linarith);have Ls:2*M-1<(b:ℝ):=by linarith[ö (2*M)]
 have gd:a≤b:=by
  have:(a:ℝ)≤(b:ℝ)+1:=by linarith
  have iJ:(a:ℝ)<(b:ℝ)+1:=by linarith
  have:a<b+1:=by exact_mod_cast iJ
  omega
 have CF:1≤a:=Ī.2 fE;have t_:∑m∈Â a b,∫x in(m:ℝ)..((m:ℝ)+1),f x=∫x in(a:ℝ)..((b:ℝ)+1),f x:=by
  have Ie:∀k:ℕ,∑m∈Â a (a+k),∫x in(m:ℝ)..((m:ℝ)+1),f x=∫x in(a:ℝ)..((a+k:ℕ)+1:ℝ),f x:=by
   intro k;induction k with
   |zero=>simp
   |succ k ih=>
    have Ϻ:Â a (a+(k+1))=insert (a+k+1) (Â a (a+k)):=by ext x;simp only[Ä,ċ];omega
    rw[Ϻ,Ċ (by simp only[Ä];omega),ih,qe];have h1:=ŷ (μ:=Û) ((eA a ((a+k:ℕ)+1:ℝ) (by positivity) (by push_cast;linarith)).intervalIntegrable_of_Icc (by push_cast;linarith)) ((eA ((a+k:ℕ)+1:ℝ) ((a+(k+1):ℕ)+1:ℝ) (by positivity) (by push_cast;linarith)).intervalIntegrable_of_Icc (by push_cast;linarith));convert h1 using 2<;>push_cast<;>ring
  have yO:b=a+(b-a):=(sM gd).symm;conv_lhs=>rw[yO]
  rw[Ie (b-a),←yO]
 have uC:‖(∫x in(a:ℝ)..((b:ℝ)+1),f x)-(∫x in M..(2*M),f x)‖≤2/M:=by
  have h1:=ŷ (μ:=Û) ((eA M a fE kS).intervalIntegrable_of_Icc kS) ((eA a (2*M) (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith));have h2:=ŷ (μ:=Û) ((eA a (2*M) (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith)) ((eA (2*M) ((b:ℝ)+1) (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith));have ψ:(∫x in(a:ℝ)..((b:ℝ)+1),f x)-(∫x in M..(2*M),f x)=(∫x in(2*M)..((b:ℝ)+1),f x)-(∫x in M..(a:ℝ),f x):=by rw[←h1,←h2];ring
  rw[ψ];have iW:‖∫x in(2*M)..((b:ℝ)+1),f x‖≤1/M:=by
   calc‖∫x in(2*M)..((b:ℝ)+1),f x‖≤(1/M)*|((b:ℝ)+1)-2*M|:=Ŵ (fun x hx=>by rw[iB (by linarith)]at hx;rw[q0 x (by linarith[hx.1])];exact Ý fE (by linarith[hx.1]))
   _≤(1/M)*1:=by apply Ç _ (by positivity);rw[ĩ (by linarith)];linarith
   _=1/M:=œ _
  have l7:‖∫x in M..(a:ℝ),f x‖≤1/M:=by
   calc‖∫x in M..(a:ℝ),f x‖≤(1/M)*|(a:ℝ)-M|:=Ŵ (fun x hx=>by rw[iB kS]at hx;rw[q0 x (by linarith[hx.1])];exact Ý fE hx.1.le)
   _≤(1/M)*1:=by apply Ç _ (by positivity);rw[ĩ (by linarith)];linarith
   _=1/M:=œ _
  have ON:1/M+1/M=2/M:=by ring
  exact(ŧ _ _).trans (by linarith)
 have tc:‖(∑m∈Â a b,f m)-(∫x in(a:ℝ)..((b:ℝ)+1),f x)‖≤2*(1+t)/M:=by
  rw[←t_,←Ę];calc‖∑m∈Â a b,(f m-∫x in(m:ℝ)..((m:ℝ)+1),f x)‖≤∑m∈Â a b,‖f m-∫x in(m:ℝ)..((m:ℝ)+1),f x‖:=ď _ _
  _≤∑m∈Â a b,((1+t)/M^2):=by refine È fun m hm=>?_;have fo:1≤ m:=Þ CF (Ä.1 hm).1;have GY:M≤(m:ℝ):=Þ kS (by exact_mod_cast(Ä.1 hm).1);exact(De m fo).trans (ë (by positivity) (by positivity) (Í fE.le GY 2))
  _=((Â a b).card:ℝ)*((1+t)/M^2):=by simp
  _≤(2*M)*((1+t)/M^2):=by
   have ϥ:((Â a b).card:ℝ)≤2*M:=by
    have h1:(Â a b).card≤b:=by rw[Ŏ];omega
    exact Þ (by exact_mod_cast h1) uD
   exact Ð ϥ (by positivity)
  _=2*(1+t)/M:=by field_simp
 have PM:2/M≤2*(1+t)/M:=Ò (by linarith) fE.le;calc‖(∑m∈Â a b,f m)-∫x in M..(2*M),f x‖=‖((∑m∈Â a b,f m)-∫x in(a:ℝ)..((b:ℝ)+1),f x)+((∫x in(a:ℝ)..((b:ℝ)+1),f x)-∫x in M..(2*M),f x)‖:=by ring_nf
 _≤‖(∑m∈Â a b,f m)-∫x in(a:ℝ)..((b:ℝ)+1),f x‖+‖(∫x in(a:ℝ)..((b:ℝ)+1),f x)-∫x in M..(2*M),f x‖:=Ų _ _
 _≤2*(1+t)/M+2/M:=b5 tc uC
 _≤8*(1+t)/M:=by
  have:2*(1+t)/M+2*(1+t)/M≤8*(1+t)/M:=by rw[←O5];exact Ò (by linarith) fE.le
  linarith
lemma gh(M t:ℝ)(hM:2≤M)(ht:1≤t)(GO:t≤M^2):‖∑m∈Â ⌈M⌉₊ ⌊2*M⌋₊,(m:ℂ)^(-(1+À*t))‖≤400*(É t/M+1/É t):=by
 have fE:0<M:=by linarith
 have l2:0<t:=by linarith
 set a:ℕ:=⌈M⌉₊;set b:ℕ:=⌊2*M⌋₊;have kS:M≤(a:ℝ):=am M;have E_:(a:ℝ)<M+1:=aQ fE.le;have uD:(b:ℝ)≤2*M:=þ (by linarith);have gd:a≤b:=by
  have iJ:(a:ℝ)<(b:ℝ)+1:=by linarith[ö (2*M)]
  have:a<b+1:=by exact_mod_cast iJ
  omega
 have CF:1≤a:=by exact_mod_cast(by linarith:(1:ℝ)≤a)
 set H:ℕ:=b+1-a;have ri:(H:ℝ)≤2*M:=by
  have h1:H≤b:=by omega
  exact Þ (by exact_mod_cast h1) uD
 have cM:∑m∈Â a b,(m:ℂ)^(-(1+À*t))=∑j∈Æ H,((1/((a:ℝ)+(j:ℝ)):ℝ):ℂ)*(((a:ℝ)+(j:ℝ)):ℂ)^(-À*t):=by
  refine aN (fun m _=>m-a) ?_ ?_ ?_ ?_;·intro m hm;rw[á];have:=Ä.1 hm;omega
  ·intro zc qP zb qO ψ;have:=Ä.1 qP;have:=Ä.1 qO;omega
  ·intro j hj;have mi:H=b+1-a:=rfl;have oL:j<H:=á.1 hj;refine⟨a+j,Ä.2 ⟨by omega,by omega⟩,by omega⟩
  ·intro m hm;have Nf:a≤ m:=(Ä.1 hm).1;have yE:(m:ℝ)=(a:ℝ)+((m-a:ℕ):ℝ):=by exact_mod_cast(sM Nf).symm
   have f4:(0:ℝ)< m:=by linarith
   have Af:(m:ℂ)=((a:ℝ):ℂ)+(((m-a:ℕ):ℝ):ℂ):=by rw[←d',←yE,Β]
   rw[←yE,←Af];have h1:(m:ℂ)^(-(1+À*t))=(m:ℂ)^(-1:ℂ)*(m:ℂ)^(-À*t):=by rw[←aM _ _ (by exact_mod_cast f4.ne')];congr 1;ring
   rw[h1,dj,d_,iG,ř,Β]
 rw[cM];set B:ℝ:=400*(É t+M/É t);have Ht:0≤B:=by positivity
 have hS:∀k,k≤H→‖∑j∈Æ k,(((a:ℝ)+(j:ℝ)):ℂ)^(-À*t)‖≤B:=by
  intro k hk;have kN:(k:ℝ)≤2*M:=Þ (by exact_mod_cast hk) ri;have ly:=a6 (a:ℝ) (by linarith) k t l2;have mS:t/(5*M)^2≤t/((a:ℝ)+(k:ℝ)+1)^2:=by
   have g3:(a:ℝ)+(k:ℝ)+1≤5*M:=by linarith
   exact ë l2.le (by positivity) (Í (by positivity) g3 2)
  have r9:1/É (t/((a:ℝ)+(k:ℝ)+1)^2)≤5*M/É t:=by
   have h1:É t/(5*M)≤É (t/((a:ℝ)+(k:ℝ)+1)^2):=by
    calc É t/(5*M)=É (t/(5*M)^2):=by rw[Cn l2.le,CU (by positivity)]
    _≤É (t/((a:ℝ)+(k:ℝ)+1)^2):=vE mS
   calc 1/É (t/((a:ℝ)+(k:ℝ)+1)^2)≤1/(É t/(5*M)):=Ý (by positivity) h1
   _=5*M/É t:=by field_simp
  have yJ:t/(a:ℝ)^2*(k:ℝ)/(2*Ê)+2≤t/M+2:=by
   have h1:t/(a:ℝ)^2*(k:ℝ)≤2*t/M:=by
    calc t/(a:ℝ)^2*(k:ℝ)≤t/M^2*(2*M):=Ė (ë l2.le (by positivity) (Í fE.le kS 2)) kN (ħ k) (by positivity)
    _=2*t/M:=by field_simp
   have h2:2*t/M/(2*Ê)≤t/M:=by
    have vO:(1:ℝ)≤Ê:=by linarith[dl]
    rw[Č (by positivity)];calc 2*t/M=t/M*2:=by ring
    _≤t/M*(2*Ê):=by nlinarith[d8 l2.le fE.le]
   linarith[Ò h1 (by positivity:(0:ℝ)≤2*Ê)]
  have EE:24/É (t/((a:ℝ)+(k:ℝ)+1)^2)+20≤120*M/É t+20:=by
   have h1:24/É (t/((a:ℝ)+(k:ℝ)+1)^2)=24*(1/É (t/((a:ℝ)+(k:ℝ)+1)^2)):=by ring
   have h2:24*(5*M/É t)=120*M/É t:=by ring
   have h3:=Ç r9 (by norm_num:(0:ℝ)≤24);linarith
  have dH:(t/M+2)*(120*M/É t+20)≤B:=by
   have zG:É t*É t=t:=ϣ l2.le;have H2:t/M≤É t:=by
    rw[Č fE];have:É t≤M:=by rw[v4];exact⟨fE.le,GO⟩
    nlinarith[Ε t]
   have Gg:(1:ℝ)≤M/É t:=by rw[ě (dC.2 l2),ŀ];rw[v4];exact⟨fE.le,GO⟩
   have cS:(t/M+2)*(120*M/É t+20)=120*É t+20*(t/M)+240*(M/É t)+40:=by
    have H6:É t≠0:=(dC.2 l2).ne';have h1:t/M*(120*M/É t)=120*É t:=by field_simp[fE.ne',H6];linarith[zG]
    calc(t/M+2)*(120*M/É t+20)=t/M*(120*M/É t)+20*(t/M)+240*(M/É t)+40:=by ring
    _=120*É t+20*(t/M)+240*(M/É t)+40:=by rw[h1]
   rw[cS];simp only[B];linarith[Ε t]
  dsimp only at ly;simp only[d']at ly;exact ly.trans ((Ė yJ EE (by positivity) (by positivity)).trans dH)
 have kR:=fi (H:=H) (fun j=>1/((a:ℝ)+(j:ℝ))) (fun j=>(((a:ℝ)+(j:ℝ)):ℂ)^(-À*t)) B Ht (fun j _=>by positivity) (fun j _=>Ý (by positivity) (by push_cast;linarith)) hS;split_ifs at kR with h9;·exact kR.trans (by positivity)
 ·calc‖∑j∈Æ H,((1/((a:ℝ)+(j:ℝ)):ℝ):ℂ)*(((a:ℝ)+(j:ℝ)):ℂ)^(-À*t)‖≤(1/((a:ℝ)+(0:ℕ)))*B:=kR
  _≤(1/M)*B:=Ð (Ý fE (by simp[kS])) Ht
  _=400*(É t/M+1/É t):=by simp only[B];field_simp
lemma gp:vu:=⟨400,by norm_num,fun M t hM ht=>(du M t hM ht).trans (Ò (by linarith) (by linarith)),fun M t hM ht GO=>gh M t hM ht GO⟩
end
section
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
section
open Finset Real
open scoped ArithmeticFunction.omega Classical
lemma bC{P:Ĉ ℕ}(hP:∀p∈P,p.Prime){s₁ s₂:Ĉ ℕ}(jQ:s₁⊆P)(jP:s₂⊆P)(ψ:∏p∈s₁,p=∏p∈s₂,p):s₁=s₂:=by
 ext q;constructor;·intro hq;have DJ:q.Prime:=hP q (jQ hq);have eo:q∣∏p∈s₂,p:=ψ▸aW _ hq;obtain⟨p,hp,pf⟩:=(DJ.prime.dvd_finset_prod_iff _).1 eo;rwa[(ľ DJ (hP p (jP hp))).1 pf]
 ·intro hq;have DJ:q.Prime:=hP q (jP hq);have eo:q∣∏p∈s₁,p:=ψ.symm▸aW _ hq;obtain⟨p,hp,pf⟩:=(DJ.prime.dvd_finset_prod_iff _).1 eo;rwa[(ľ DJ (hP p (jQ hp))).1 pf]
lemma ca{P:Ĉ ℕ}(hP:∀p∈P,p.Prime){s:Ĉ ℕ}(hs:s⊆P):Ô (∏p∈s,p)=(-1:ℤ)^s.card:=by
 induction s using ϓ with
 |empty=>simp
 |@insert a t ha ih=>
  have Lx:a.Prime:=hP a (hs (fW a t));have ht:t⊆P:=fun x hx=>hs (bW hx);have lF:sE a (∏p∈t,p):=by refine b7 fun p hp=>?_;exact(e3 Lx (hP p (ht hp))).2 (fun h=>ha (h▸hp))
  rw[ś ha,wb.map_mul_of_coprime lF,wa Lx,ih ht,ϰ ha,jX]
lemma cn{P S:Ĉ ℕ}(hP:∀p∈P,p.Prime)(pK:∀a∈S,0<a)(Fl:∀a∈S,∀q:ℕ,q.Prime→q∣a→q∈P)(σ:ℝ)(MC:∀p∈P,(p:ℝ)^(σ-1)<1):∑a∈S,(a:ℝ)^(σ-1)≤∏p∈P,(1-(p:ℝ)^(σ-1))⁻¹:=by
 set N:ℕ:=S.sup id;let φ:ℕ→(P→ä (N+1)):=fun a p=>⟨min (a.factorization p.1) N,ke (bk _ _)⟩;have w4:∀a∈S,∀p∈P,a.factorization p≤N:=by
  intro a ha p hp;have h1:a.factorization p≤a:=by have ϯ:a≠0:=(pK a ha).ne';have h2:p^a.factorization p≤a:=bd (pK a ha) (gX a p);have h3:a.factorization p<p^a.factorization p:=y9 (hP p hp).one_lt;omega
  exact Þ h1 (iE (f:=id) ha)
 have uG:∀a∈S,a=∏p:P,p.1^(φ a p).1:=by
  intro a ha;have h1:∀p:P,(φ a p).1=a.factorization p.1:=fun p=>jE (w4 a ha p.1 p.2);simp_rw[h1];rw[aw P (fun p=>p^a.factorization p)];calc a=∏p∈a.primeFactors,p^a.factorization p:=(Nat.factorization_prod_pow_eq_self (pK a ha).ne').symm
  _=∏p∈P,p^a.factorization p:=by
   refine iK (fun p hp=>Fl a ha p (dR hp) (ev hp)) fun p _ tD=>?_;have h0:a.factorization p=0:=by by_contra ϯ;have lD:p∈a.factorization.support:=Finsupp.mem_support_iff.2 ϯ;rw[Nat.support_factorization]at lD;exact tD lD
   rw[h0,fK]
 have dt:ap φ S:=by intro f9 E7 jA E6 ψ;rw[uG f9 E7,uG jA E6,ψ]
 have bR:∀a∈S,(a:ℝ)^(σ-1)=∏p:P,((p.1:ℝ)^(σ-1))^(φ a p).1:=by
  intro a ha;conv_lhs=>rw[uG a ha]
  push_cast;rw[←Real.finset_prod_rpow ì (fun p:P=>((p.1:ℝ)^(φ a p).1)) (fun p _=>by positivity)];refine Ŷ rfl fun p _=>?_;rw[←Ñ,←û (by positivity),←Ñ,←û (by positivity),ġ]
 calc∑a∈S,(a:ℝ)^(σ-1)=∑a∈S,∏p:P,((p.1:ℝ)^(σ-1))^(φ a p).1:=Å rfl bR
 _=∑e∈S.image φ,∏p:P,((p.1:ℝ)^(σ-1))^(e p).1:=(Ĩ (f:=fun e:P→ä (N+1)=>∏p:P,((p.1:ℝ)^(σ-1))^(e p).1) (g:=φ) (fun x hx y hy ea=>dt hx hy ea)).symm
 _≤∑e:(P→ä (N+1)),∏p:P,((p.1:ℝ)^(σ-1))^(e p).1:=jn fun e=>Ψ fun p _=>by positivity
 _=∏p:P,∑k:ä (N+1),((p.1:ℝ)^(σ-1))^k.1:=(fk (fun(p:P)(k:ä (N+1))=>((p.1:ℝ)^(σ-1))^k.1)).symm
 _=∏p∈P,∑k∈Æ (N+1),((p:ℝ)^(σ-1))^k:=by rw[aw P (fun p=>∑k:ä (N+1),((p:ℝ)^(σ-1))^k.1)];refine Ŷ rfl fun p _=>bX (fun k=>((p:ℝ)^(σ-1))^k) (N+1)
 _≤∏p∈P,(1-(p:ℝ)^(σ-1))⁻¹:=by
  refine ŏ (fun p _=>ā fun _ _=>by positivity) fun p hp=>?_;set r:ℝ:=(p:ℝ)^(σ-1);have qK:0≤r:=by positivity
  have oI:r<1:=MC p hp;rw[jH oI.ne];have h1:(r^(N+1)-1)/(r-1)=(1-r^(N+1))/(1-r):=by
   have:r-1≠0:=by linarith
   have:1-r≠0:=by linarith
   field_simp;ring
  rw[h1,KL];exact Ò (by linarith only[af qK (N+1),qK]) (by linarith)
lemma cf(r L:ℕ):(Nat.choose r L:ℝ)^2≤(9:ℝ)^L*∑j∈Â L (2*L),(Nat.choose r j:ℝ):=by
 set S:=Æ r;set P:=S.powersetCard L;have i':P.card=Nat.choose r L:=by simp[P,S]
 have w0:∀u:Ĉ ℕ,((P×ˢP).filter (fun x=>x.1∪x.2=u)).card≤3^u.card:=by
  intro u;let g:Ĉ ℕ×Ĉ ℕ→(u→ä 3):=fun x a=>if a.1∈x.1 then(if a.1∈x.2 then 0 else 1)else 2;have dt:ap g ((P×ˢP).filter (fun x=>x.1∪x.2=u)):=by
   intro my C9 o1 C8 ψ;have oF:my.1∪my.2=u:=(Á.1 C9).2;have ym:o1.1∪o1.2=u:=(Á.1 C8).2;ext a
   ·constructor;·intro ha;have xl:a∈u:=oF▸oC _ ha;have h:=ϊ ψ ⟨a,xl⟩;simp only[g,Η ha]at h;by_contra dc;simp only[Ŧ dc]at h;split_ifs at h<;>cases h
    ·intro ha;have xl:a∈u:=ym▸oC _ ha;have h:=ϊ ψ ⟨a,xl⟩;simp only[g,Η ha]at h;by_contra dc;simp only[Ŧ dc]at h;split_ifs at h<;>cases h
   ·constructor;·intro ha;have xl:a∈u:=oF▸nv _ ha;have h:=ϊ ψ ⟨a,xl⟩;simp only[g,Η ha]at h;by_contra dc;simp only[Ŧ dc]at h;by_cases h1:a∈my.1<;>by_cases h2:a∈o1.1<;>simp[h1,h2]at h;·exact absurd (ym▸xl) (by simp[h2,dc])
    ·intro ha;have xl:a∈u:=ym▸nv _ ha;have h:=ϊ ψ ⟨a,xl⟩;simp only[g,Η ha]at h;by_contra dc;simp only[Ŧ dc]at h;by_cases h1:a∈my.1<;>by_cases h2:a∈o1.1<;>simp[h1,h2]at h;·exact absurd (oF▸xl) (by simp[h1,dc])
  calc((P×ˢP).filter (fun x=>x.1∪x.2=u)).card=(((P×ˢP).filter (fun x=>x.1∪x.2=u)).image g).card:=(Ľ dt).symm
  _≤(ì:Ĉ (u→ä 3)).card:=ą (ϡ _)
  _=3^u.card:=by simp
 set U:=(Â L (2*L)).biUnion (fun j=>S.powersetCard j);have d6:∀x∈P×ˢP,x.1∪x.2∈U:=by
  intro x hx;obtain⟨h1,h2⟩:=Õ.1 hx;obtain⟨nk,EY⟩:=Ø.1 h1;obtain⟨zO,Jz⟩:=Ø.1 h2;refine ð.2 ⟨(x.1∪x.2).card,Ä.2 ⟨?_,?_⟩,Ø.2 ⟨Finset.union_subset nk zO,rfl⟩⟩;·rw[←EY];exact ą bV
  ·have:=dq x.1 x.2;omega
 have mb:P.card^2≤9^L*∑j∈Â L (2*L),Nat.choose r j:=by
  calc P.card^2=(P×ˢP).card:=by rw[Ő,sq]
  _=∑u∈U,((P×ˢP).filter (fun x=>x.1∪x.2=u)).card:=jj d6
  _≤∑u∈U,9^L:=by
   refine È fun u hu=>?_;obtain⟨j,hj,zw⟩:=ð.1 hu;have MR:u.card≤2*L:=(Ø.1 zw).2▸(Ä.1 hj).2;calc((P×ˢP).filter (fun x=>x.1∪x.2=u)).card≤3^u.card:=w0 u
   _≤3^(2*L):=aG (by norm_num) MR
   _=9^L:=by rw[aC];norm_num
  _=U.card*9^L:=by simp
  _≤(∑j∈Â L (2*L),(S.powersetCard j).card)*9^L:=aH _ Ů
  _=9^L*∑j∈Â L (2*L),Nat.choose r j:=by rw[ġ];congr 1;refine Å rfl fun j _=>by simp[S]
 rw[i']at mb;exact_mod_cast mb
lemma dP(N:ℕ)(hN:1≤N):∑a∈Â 1 N,(1:ℝ)/(a:ℝ)≤Real.log (N:ℝ)+1:=by
 induction N with
 |zero=>omega
 |succ k ih=>
  rcases eq_or_ne k 0 with rfl|CC;·simp
  ·have oK:1≤k:=cy CC;have Ϻ:Â 1 (k+1)=insert (k+1) (Â 1 k):=by ext x;simp only[Ä,ċ];omega
   rw[Ϻ,Ċ (by simp only[Ä];omega)];have dG:(1:ℝ)/((k+1:ℕ):ℝ)≤Real.log ((k+1:ℕ):ℝ)-Real.log (k:ℝ):=by
    have En:(0:ℝ)<k:=by exact_mod_cast oK
    have h1:=Ú (ϱ En (by positivity:(0:ℝ)<(k+1:ℕ)));rw[Ě En.ne' (by positivity)]at h1;have h2:(k:ℝ)/((k+1:ℕ):ℝ)-1=-(1/((k+1:ℕ):ℝ)):=by push_cast;field_simp;ring
    linarith
   linarith only[ih oK,dG,ih,oK]
lemma ds(u:ℝ)(oG:0≤u)(hu:u≤2/3):(1-u)⁻¹≤Ã (3*u):=by
 have h1:1≤(1-u)*(1+3*u):=by nlinarith
 have h2:1+3*u≤Ã (3*u):=by linarith[å (3*u)]
 have db:0<1-u:=by linarith
 rw[KL,Č db];nlinarith only[h1,h2,hu]
set_option maxHeartbeats 1600000 in lemma go:vt:=by
 refine⟨Ã 1700,Ã (Ã 1000),ß _,fun X hX=>?_⟩;intro z A L è ĉ ϐ Ϭ EL;have ax:0<X:=î (ß _) hX;have jt:Ã 1000≤Real.log X:=by rw[←ķ (Ã 1000)];exact ç (ß _) hX
 have ο:(1000:ℝ)≤Real.log (Real.log X):=by rw[←ķ 1000];exact ç (ß 1000) jt
 have qU:0<Real.log (Real.log X):=by linarith
 have bi:(1000:ℝ)≤Real.log X:=Þ (by linarith[å (1000:ℝ)]) jt;have bS:0<Real.log X:=by linarith
 have Ω:∀p∈è,p.Prime:=fun p hp=>(Á.1 hp).2;have mF:(3:ℝ)≤z:=by
  have:(2:ℝ)≤É (Real.log X):=by rw[gg (by norm_num) bS.le];linarith
  calc(3:ℝ)≤Ã 2:=by linarith[å (2:ℝ)]
  _≤z:=ï.2 this
 have wZ:3≤⌊z⌋₊:=(ã (ß _).le).2 mF;have oe:∑p∈è,(1:ℝ)/(p:ℝ)≤(1/2:ℝ)*Real.log (Real.log X)+400:=by
  have h1:=f0 ⌊z⌋₊ wZ;have fA:Real.log (Real.log (⌊z⌋₊:ℝ))≤(1/2:ℝ)*Real.log (Real.log X):=by
   have qZ:(0:ℝ)<⌊z⌋₊:=by exact_mod_cast(by omega:0<⌊z⌋₊)
   have Jk:Real.log (⌊z⌋₊:ℝ)≤É (Real.log X):=by
    calc Real.log (⌊z⌋₊:ℝ)≤Real.log z:=ç qZ (þ (ß _).le)
    _=É (Real.log X):=ķ _
   have Ea:0<Real.log (⌊z⌋₊:ℝ):=Ź (by exact_mod_cast(by omega:1<⌊z⌋₊));calc Real.log (Real.log (⌊z⌋₊:ℝ))≤Real.log (É (Real.log X)):=ç Ea Jk
   _=(1/2:ℝ)*Real.log (Real.log X):=by rw[Real.log_sqrt bS.le];ring
  linarith only[h1,fA]
 have me:∑p∈è,(1:ℝ)/(p:ℝ)≤(9/10:ℝ)*Real.log (Real.log X):=by linarith
 have rh:(L:ℝ)≤60*Real.log (Real.log X):=by simp only[L,Ğ,Α];linarith only[þ qU.le,qU]
 have ok:59*Real.log (Real.log X)≤(L:ℝ):=by simp only[L,Ğ,Α];have:=ö (Real.log (Real.log X));linarith only[ο,this]
 have fT:59000≤L:=by
  have:(59000:ℝ)≤(L:ℝ):=by linarith only[ο,ok]
  exact_mod_cast this
 have Hl:Even L:=⟨30*⌊Real.log (Real.log X)⌋₊,by simp only[L];ring⟩;have i0:(10000:ℝ)≤Real.log X^(1/4:ℝ):=by
  have h1:(10000:ℝ)^4≤Ã 1000:=by
   have nm:(2:ℝ)≤Ã 1:=by linarith only[å (1:ℝ)]
   have h2:(2:ℝ)^1000≤(Ã 1)^1000:=Í (by norm_num) nm 1000;rw[←ĕ]at h2;norm_num at h2;have h3:(10000:ℝ)^4≤(2:ℝ)^60:=by norm_num
   have h4:(2:ℝ)^60≤(2:ℝ)^1000:=Ķ (by norm_num) (by norm_num);exact Þ h3 (Þ h4 h2)
  calc(10000:ℝ)=((10000:ℝ)^4)^(1/4:ℝ):=by rw[←Ñ,←û (by norm_num)];norm_num
  _≤Real.log X^(1/4:ℝ):=Ă (by norm_num) (Þ h1 jt) (by norm_num)
 have Ο:100*Real.log (Real.log X)≤Real.log X^(1/4:ℝ):=by
  have h1:(1/8:ℝ)*Real.log (Real.log X)≤Ã ((1/8:ℝ)*Real.log (Real.log X)):=by linarith only[å ((1/8:ℝ)*Real.log (Real.log X))]
  rw[ġ (1/8:ℝ),←ê bS]at h1;have h2:(800:ℝ)≤Real.log X^(1/8:ℝ):=by
   have h3:(800:ℝ)^8≤Real.log X:=by
    have nm:(2:ℝ)≤Ã 1:=by linarith only[å (1:ℝ)]
    have ϵ:(2:ℝ)^1000≤(Ã 1)^1000:=Í (by norm_num) nm 1000;rw[←ĕ]at ϵ;norm_num at ϵ;have Kp:(800:ℝ)^8≤(2:ℝ)^80:=by norm_num
    have OD:(2:ℝ)^80≤(2:ℝ)^1000:=Ķ (by norm_num) (by norm_num);exact Þ Kp (Þ OD (Þ ϵ jt))
   calc(800:ℝ)=((800:ℝ)^8)^(1/8:ℝ):=by rw[←Ñ,←û (by norm_num)];norm_num
   _≤Real.log X^(1/8:ℝ):=Ă (by norm_num) h3 (by norm_num)
  have a7:Real.log X^(1/8:ℝ)*Real.log X^(1/8:ℝ)=Real.log X^(1/4:ℝ):=by rw[←æ bS];norm_num
  nlinarith only[ϋ bS.le (1/8:ℝ),h1,h2,a7,ο]
 have gv:2*Real.log X^(3/4:ℝ)≤(1/100:ℝ)*Real.log X:=by
  have a7:Real.log X^(3/4:ℝ)*Real.log X^(1/4:ℝ)=Real.log X:=by rw[←æ bS];norm_num
  nlinarith only[ϋ bS.le (3/4:ℝ),ο,bi,Ο,a7,i0]
 have Bx:(((Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>A<(ĉ n:ℝ))).card:ℝ)/X≤Ã 1700/Real.log X^(1/50:ℝ):=by
  set jB:=(Â ⌈X⌉₊ ⌊2*X⌋₊).filter (fun n=>A<(ĉ n:ℝ));set Sa:=jB.image ĉ;have m2:∀a∈Sa,0<a:=by intro a ha;obtain⟨n,_,rfl⟩:=Ö.1 ha;exact ŕ fun p hp=>Ş (Ω p hp).pos _
  have Bh:∀a∈Sa,∀q:ℕ,q.Prime→q∣a→q∈è:=by intro a ha q hq In;obtain⟨n,_,rfl⟩:=Ö.1 ha;obtain⟨p,hp,pf⟩:=(hq.prime.dvd_finset_prod_iff _).1 In;rwa[(ľ hq (Ω p hp)).1 (hq.dvd_of_dvd_pow pf)]
  have xr:∀a∈Sa,A<(a:ℝ):=by intro a ha;obtain⟨n,hn,rfl⟩:=Ö.1 ha;exact(Á.1 hn).2
  have mL:∀n:ℕ,ĉ n∣n:=by
   intro n;have:∀S:Ĉ ℕ,(∀p∈S,p.Prime)→(∏p∈S,p^n.factorization p)∣n:=by intro S;induction S using oD with|empty=>intro _;simp|cons q s M1 ih=>intro hS;rw[sQ];have lF:(q^n.factorization q).Coprime (∏p∈s,p^n.factorization p):=b7 fun p hp=>((e3 (hS q (oZ q s)) (hS p (cG hp))).2 (fun h=>M1 (h▸hp))).pow _ _;exact lF.mul_dvd_of_dvd_of_dvd (gX n q) (ih fun p hp=>hS p (cG hp))
   exact this è Ω
  set σ:ℝ:=1/(4*É (Real.log X));have C1:0<σ:=by positivity
  have ug:∀a∈Sa,((jB.filter (fun n=>ĉ n=a)).card:ℝ)≤2*X/(a:ℝ):=by
   intro a ha;have Ϧ:0<a:=m2 a ha;have f5:(0:ℝ)<a:=by exact_mod_cast Ϧ
   have χ:(jB.filter (fun n=>ĉ n=a)).image (fun n=>n/a)⊆Â 1 ⌊2*X/(a:ℝ)⌋₊:=by intro m hm;obtain⟨n,hn,rfl⟩:=Ö.1 hm;obtain⟨yC,sI⟩:=Á.1 hn;have wG:=(Á.1 yC).1;have Ň:0<n:=î (Ī.2 ax) (Ä.1 wG).1;have eo:a∣n:=sI▸mL n;refine Ä.2 ⟨sC (bd Ň eo) Ϧ,?_⟩;rw[ã (by positivity),ě f5,←Ğ,a8 eo];exact(ã (by linarith only[ax])).1 (Ä.1 wG).2
   have dt:ap (fun n=>n/a) (jB.filter (fun n=>ĉ n=a)):=by intro lw tM lv tL ψ;dsimp only at ψ;have oN:a∣lw:=(Á.1 tM).2▸mL lw;have q5:a∣lv:=(Á.1 tL).2▸mL lv;rw[←đ oN,←đ q5,ψ]
   have dg:(jB.filter (fun n=>ĉ n=a)).card≤⌊2*X/(a:ℝ)⌋₊:=by
    calc(jB.filter (fun n=>ĉ n=a)).card=((jB.filter (fun n=>ĉ n=a)).image (fun n=>n/a)).card:=(Ľ dt).symm
    _≤(Â 1 ⌊2*X/(a:ℝ)⌋₊).card:=ą χ
    _=⌊2*X/(a:ℝ)⌋₊:=by simp
   exact Þ (by exact_mod_cast dg) (þ (by positivity))
  have DF:(jB.card:ℝ)/X≤2*A^(-σ)*∑a∈Sa,(a:ℝ)^(σ-1):=by
   have h1:(jB.card:ℝ)=∑a∈Sa,((jB.filter (fun n=>ĉ n=a)).card:ℝ):=by exact_mod_cast jj (fun n hn=>Finset.mem_image_of_mem ĉ hn)
   have h2:(jB.card:ℝ)≤∑a∈Sa,2*X*A^(-σ)*(a:ℝ)^(σ-1):=by
    rw[h1];refine È fun a ha=>?_;have f5:(0:ℝ)<a:=by exact_mod_cast m2 a ha
    have F4:A<(a:ℝ):=xr a ha;have wv:1≤A^(-σ)*(a:ℝ)^σ:=by rw[Ŝ (ß _).le,←KM,fL (bz (ß _) _)];exact Ă (ß _).le F4.le C1.le
    have Ϻ:(a:ℝ)^(σ-1)=(a:ℝ)^σ/(a:ℝ):=by rw[ba f5,İ]
    calc((jB.filter (fun n=>ĉ n=a)).card:ℝ)≤2*X/(a:ℝ):=ug a ha
    _=(2*X/(a:ℝ))*1:=(œ _).symm
    _≤(2*X/(a:ℝ))*(A^(-σ)*(a:ℝ)^σ):=Ç wv (by positivity)
    _=2*X*A^(-σ)*(a:ℝ)^(σ-1):=by rw[Ϻ];ring
   rw[←Ï]at h2;rw[Č ax];linarith only[h2]
  have mO:∀p∈è,(p:ℝ)^(σ-1)≤(4/3:ℝ)/(p:ℝ):=by
   intro p hp;have j7:(0:ℝ)<p:=by exact_mod_cast(Ω p hp).pos
   have wz:(p:ℝ)≤z:=Þ (by exact_mod_cast(Ä.1 (Á.1 hp).1).2) (þ (ß _).le);have z0:(p:ℝ)^σ≤4/3:=by
    have h1:(p:ℝ)^σ≤z^σ:=Ă j7.le wz C1.le;have h2:z^σ=Ã (1/4):=by simp only[z,σ,←CV];congr 1;field_simp
    have h3:Ã (1/4:ℝ)≤4/3:=by have:=y7 (x:=(1/4:ℝ)) (by norm_num) (n:=3) (by norm_num);rw[bG]at this;norm_num[Ā,Ó]at this;linarith only[this]
    linarith only[h1,h2,h3]
   rw[ba j7,İ];exact Ò z0 j7.le
  have aJ:∏p∈è,(1-(p:ℝ)^(σ-1))⁻¹≤Ã 1600*Real.log X^4:=by
   calc
   ∏p∈è,(1-(p:ℝ)^(σ-1))⁻¹≤∏p∈è,Ã (3*(p:ℝ)^(σ-1)):=by
    refine ŏ (fun p hp=>?_) (fun p hp=>?_)
    ·have il:(2:ℝ)≤p:=by exact_mod_cast(Ω p hp).two_le
     have bL:(p:ℝ)^(σ-1)≤2/3:=(mO p hp).trans (by rw[Č (by linarith only[il])];linarith only[il]);exact inv_nonneg.2 (by linarith only[bL])
    ·have il:(2:ℝ)≤p:=by exact_mod_cast(Ω p hp).two_le
     have bL:(p:ℝ)^(σ-1)≤2/3:=(mO p hp).trans (by rw[Č (by linarith only[il])];linarith only[il]);exact ds _ (by positivity) bL
   _=Ã (∑p∈è,3*(p:ℝ)^(σ-1)):=(oT è _).symm
   _≤Ã (4*∑p∈è,(1:ℝ)/(p:ℝ)):=by
    apply ï.2;rw[Ï];refine È fun p hp=>?_;have h1:=mO p hp;have h2:3*((4/3:ℝ)/(p:ℝ))=4*(1/(p:ℝ)):=by ring
    linarith only[h1,h2]
   _≤Ã (4*(Real.log (Real.log X)+400)):=ï.2 (by linarith only[ο,oe])
   _=Ã 1600*Ã (4*Real.log (Real.log X)):=by rw[←ī];congr 1;ring
   _=Ã 1600*Real.log X^4:=by congr 1;rw[ġ (4:ℝ),←ê bS,show(4:ℝ)=((4:ℕ):ℝ)by norm_num,Ñ]
  have F2:A^(-σ)=Ã (-(1/4:ℝ)*Real.log X^(1/4:ℝ)):=by
   simp only[A,σ,←CV];congr 1;have fn:Real.log X^(3/4:ℝ)=Real.log X^(1/4:ℝ)*É (Real.log X):=by rw[ϲ,←æ bS];norm_num
   rw[fn];field_simp
  have sa:2*A^(-σ)*Real.log X^4≤1/Real.log X^(1/50:ℝ):=by
   rw[F2,ě (by positivity)];have t3:Real.log X^4*Real.log X^(1/50:ℝ)≤Real.log X^5:=by have:Real.log X^(1/50:ℝ)≤Real.log X:=ό (by linarith only[bi]) (by norm_num);nlinarith only[af bS.le 4,this,bS]
   have r8:2*Real.log X^5≤Ã ((1/4:ℝ)*Real.log X^(1/4:ℝ)):=by
    have h1:Real.log X^5=Ã (5*Real.log (Real.log X)):=by rw[ġ (5:ℝ),←ê bS,show(5:ℝ)=((5:ℕ):ℝ)by norm_num,Ñ]
    have h2:(2:ℝ)≤Ã 1:=by linarith only[å (1:ℝ)]
    calc 2*Real.log X^5=2*Ã (5*Real.log (Real.log X)):=by rw[h1]
    _≤Ã 1*Ã (5*Real.log (Real.log X)):=Ð h2 (by positivity)
    _=Ã (1+5*Real.log (Real.log X)):=(ī _ _).symm
    _≤Ã ((1/4:ℝ)*Real.log X^(1/4:ℝ)):=ï.2 (by linarith only[Ο,i0,ο])
   calc 2*Ã (-(1/4:ℝ)*Real.log X^(1/4:ℝ))*Real.log X^4*Real.log X^(1/50:ℝ)=Ã (-(1/4:ℝ)*Real.log X^(1/4:ℝ))*(2*(Real.log X^4*Real.log X^(1/50:ℝ))):=by ring
   _≤Ã (-(1/4:ℝ)*Real.log X^(1/4:ℝ))*(2*Real.log X^5):=Ç (by linarith only[t3]) (ß _).le
   _≤Ã (-(1/4:ℝ)*Real.log X^(1/4:ℝ))*Ã ((1/4:ℝ)*Real.log X^(1/4:ℝ)):=Ç r8 (ß _).le
   _=1:=by rw[←ī,CM,qb,Cp]
  have gQ:=cn Ω m2 Bh σ fun p hp=>by
   have il:(2:ℝ)≤p:=by exact_mod_cast(Ω p hp).two_le
   have bL:(p:ℝ)^(σ-1)≤2/3:=(mO p hp).trans (by rw[Č (by linarith only[il])];linarith only[il]);linarith only[bL]
  calc(jB.card:ℝ)/X≤2*A^(-σ)*∑a∈Sa,(a:ℝ)^(σ-1):=DF
  _≤2*A^(-σ)*(Ã 1600*Real.log X^4):=Ç (gQ.trans aJ) (by positivity)
  _=Ã 1600*(2*A^(-σ)*Real.log X^4):=by ring
  _≤Ã 1600*(1/Real.log X^(1/50:ℝ)):=Ç sa (ß _).le
  _≤Ã 1700/Real.log X^(1/50:ℝ):=by rw[b2];exact Ò (ï.2 (by norm_num)) (by positivity)
 have p0:(Ϭ.card:ℝ)≤(L+1:ℝ)*z^L:=by
  have i':(è.card:ℝ)≤z:=by have h1:è.card≤⌊z⌋₊:=(Ō _ _).trans (by simp);exact Þ (by exact_mod_cast h1) (þ (ß _).le)
  have h1:Ϭ.card≤∑k∈Â 0 L,(è.powersetCard k).card:=by refine Ů.trans (È fun k _=>Ũ)
  have h2:∀k∈Â 0 L,((è.powersetCard k).card:ℝ)≤z^L:=by
   intro k hk;rw[aF];have IZ:k≤L:=(Ä.1 hk).2;have NT:(Nat.choose è.card k:ℝ)≤(è.card:ℝ)^k:=by exact_mod_cast kf è.card k
   calc(Nat.choose è.card k:ℝ)≤(è.card:ℝ)^k:=NT
   _≤z^k:=Í (ħ _) i' k
   _≤z^L:=Ķ (by linarith only[mF]) IZ
  calc(Ϭ.card:ℝ)≤∑k∈Â 0 L,((è.powersetCard k).card:ℝ):=by exact_mod_cast h1
  _≤∑_k∈Â 0 L,z^L:=È h2
  _=(L+1:ℝ)*z^L:=by simp[Ŏ]
 have gs:z^L≤A:=by
  have h1:z^L=Ã ((L:ℝ)*É (Real.log X)):=by simp only[z,←ĕ]
  rw[h1];apply ï.2;have a7:Real.log X^(1/4:ℝ)*É (Real.log X)=Real.log X^(3/4:ℝ):=by rw[ϲ,←æ bS];norm_num
  nlinarith only[Ε (Real.log X),rh,Ο,a7,ο]
 have yh:z^(2*L)≤X^(1/100:ℝ):=by
  calc z^(2*L)=(z^L)^2:=by rw[ġ 2 L,aC]
  _≤A^2:=Í (af (ß _).le L) gs 2
  _=Ã (2*Real.log X^(3/4:ℝ)):=by simp only[A,sq,←ī];congr 1;ring
  _≤Ã ((1/100:ℝ)*Real.log X):=ï.2 gv
  _=X^(1/100:ℝ):=by rw[ê ax,ġ]
 have oq:∀b:ℕ,1≤b→‖EL b‖≤(Nat.choose (è.filter (fun p=>p∣b)).card L:ℝ):=by
  intro b hb;set Pb:=è.filter (fun p=>p∣b);set r:=Pb.card;have Ϙ:∑d∈Ϭ.filter (fun d=>d∣b),(Ô d:ℂ)=((∑k∈Æ (L+1),((-1:ℝ)^k*(Nat.choose r k:ℝ)):ℝ):ℂ):=by
   set U:=(Â 0 L).biUnion (fun k=>Pb.powersetCard k);have pG:Ϭ.filter (fun d=>d∣b)=U.image (fun s=>∏p∈s,p):=by
    ext d;simp only[Á,Ϭ,U,Ö,ð,Ø];constructor;·rintro⟨⟨k,hk,s,⟨MZ,rR⟩,rfl⟩,eo⟩;refine⟨s,⟨k,hk,fun p hp=>Á.2 ⟨MZ hp,c4 (aW _ hp) eo⟩,rR⟩,rfl⟩
    ·rintro⟨s,⟨k,hk,pe,rR⟩,rfl⟩;refine⟨⟨k,hk,s,⟨fun p hp=>(Á.1 (pe hp)).1,rR⟩,rfl⟩,?_⟩;exact nu b (fun p hp=>(Ω p (Á.1 (pe hp)).1).prime) (fun p hp=>(Á.1 (pe hp)).2)
   have dt:ap (fun s:Ĉ ℕ=>∏p∈s,p) U:=by intro s₁ jQ s₂ jP ψ;obtain⟨_,_,h1⟩:=ð.1 jQ;obtain⟨_,_,h2⟩:=ð.1 jP;exact bC Ω (fun p hp=>(Á.1 ((Ø.1 h1).1 hp)).1) (fun p hp=>(Á.1 ((Ø.1 h2).1 hp)).1) ψ
   rw[pG,Ĩ dt];have df:bI (Â 0 L:oQ ℕ) (fun k=>Pb.powersetCard k):=by intro a _ c _ JG;change Ϯ _ _;rw[į];intro s H9 rR;exact JG ((Ø.1 H9).2.symm.trans (Ø.1 rR).2)
   rw[ao df];have m_:Â 0 L=Æ (L+1):=by ext k;simp[Ä,á]
   rw[m_];push_cast;refine Å rfl fun k _=>?_;have bR:∀s∈Pb.powersetCard k,(Ô (∏p∈s,p):ℂ)=(-1:ℂ)^k:=by intro s hs;rw[ca Ω (fun p hp=>(Á.1 ((Ø.1 hs).1 hp)).1),(Ø.1 hs).2];push_cast;rfl
   rw[Å rfl bR,ù,aF,Ħ,ġ]
  rcases eq_or_ne r 0 with qK|qK
  ·have zR:∀p∈è,¬p∣b:=by intro p hp M4;have:p∈Pb:=Á.2 ⟨hp,M4⟩;have:0<r:=dJ.2 ⟨p,this⟩;omega
   simp only[EL,Ϙ,Η zR,qK];have h1:∑k∈Æ (L+1),((-1:ℝ)^k*(Nat.choose 0 k:ℝ))=1:=by
    rw[av 0];·simp
    ·intro k _ hk;simp[Nat.choose_eq_zero_of_lt (cy hk)]
    ·simp
   rw[h1];simp
  ·have oI:1≤r:=cy qK;have po:¬∀p∈è,¬p∣b:=by intro h;obtain⟨p,hp⟩:=dJ.1 oI;exact h p (Á.1 hp).1 (Á.1 hp).2
   simp only[EL,Ϙ,Ŧ po,es];rw[ix r L oI,Ġ,ť,gf,CS,dB,O6,oP,ŀ,ĩ (ħ _)];exact_mod_cast Nat.choose_le_choose L (dD r 1)
 have Bw:∀M:ℝ,X/A≤M→M≤X→(1/M)*∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖EL b‖^2≤Ã 1700/Real.log X^(10:ℕ):=by
  intro M rf mg;have fE:0<M:=î (ϱ ax (ß _)) rf;have Dp:∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖EL b‖^2≤(9:ℝ)^L*∑j∈Â L (2*L),∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,(Nat.choose (è.filter (fun p=>p∣b)).card j:ℝ):=by rw[ÿ,Ï];refine È fun b hb=>?_;have E5:1≤b:=Þ (Ī.2 fE) (Ä.1 hb).1;exact(Í (Ć _) (oq b E5) 2).trans (cf _ L)
  have zB:∀j∈Â L (2*L),∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,(Nat.choose (è.filter (fun p=>p∣b)).card j:ℝ)≤2*M*((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ)+z^(2*L):=by
   intro j hj;have AV:∀b:ℕ,(Nat.choose (è.filter (fun p=>p∣b)).card j:ℝ)=∑s∈è.powersetCard j,if(∏p∈s,p)∣b then(1:ℝ)else 0:=by
    intro b;rw[←aF,j0];congr 2;ext s;simp only[Ø,Á];constructor;·rintro⟨pe,rR⟩;refine⟨⟨fun p hp=>(Á.1 (pe hp)).1,rR⟩,?_⟩;exact nu b (fun p hp=>(Ω p (Á.1 (pe hp)).1).prime) (fun p hp=>(Á.1 (pe hp)).2)
    ·rintro⟨⟨DC,rR⟩,eo⟩;exact⟨fun p hp=>Á.2 ⟨DC hp,c4 (aW _ hp) eo⟩,rR⟩
   simp_rw[AV];rw[ÿ];have D4:∀s∈è.powersetCard j,(∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,if(∏p∈s,p)∣b then(1:ℝ)else 0)≤2*M*(∏p∈s,(1:ℝ)/(p:ℝ))+1:=by
    intro s hs;set d:=∏p∈s,p;have ct:0<d:=ŕ fun p hp=>(Ω p ((Ø.1 hs).1 hp)).pos;have iq:(0:ℝ)<d:=by exact_mod_cast ct
    rw[j0];have dg:((Â ⌈M⌉₊ ⌊2*M⌋₊).filter (fun b=>d∣b)).card≤⌊2*M⌋₊/d:=by
     have χ:((Â ⌈M⌉₊ ⌊2*M⌋₊).filter (fun b=>d∣b)).image (fun b=>b/d)⊆Â 1 (⌊2*M⌋₊/d):=by intro q hq;obtain⟨b,hb,rfl⟩:=Ö.1 hq;obtain⟨E3,yL⟩:=Á.1 hb;have is:0<b:=î (Ī.2 fE) (Ä.1 E3).1;exact Ä.2 ⟨sC (bd is yL) ct,dS (Ä.1 E3).2⟩
     have dt:ap (fun b=>b/d) ((Â ⌈M⌉₊ ⌊2*M⌋₊).filter (fun b=>d∣b)):=by intro nd uA Cb uz ψ;dsimp only at ψ;rw[←đ (Á.1 uA).2,←đ (Á.1 uz).2,ψ]
     calc((Â ⌈M⌉₊ ⌊2*M⌋₊).filter (fun b=>d∣b)).card=(((Â ⌈M⌉₊ ⌊2*M⌋₊).filter (fun b=>d∣b)).image (fun b=>b/d)).card:=(Ľ dt).symm
     _≤(Â 1 (⌊2*M⌋₊/d)).card:=ą χ
     _=⌊2*M⌋₊/d:=by simp
    have jx:((⌊2*M⌋₊/d:ℕ):ℝ)≤2*M/(d:ℝ):=by rw[ě iq];have h1:(⌊2*M⌋₊/d)*d≤⌊2*M⌋₊:=eg _ _;exact Þ (by exact_mod_cast h1) (þ (by linarith only[fE]))
    have rS:(∏p∈s,(1:ℝ)/(p:ℝ))=1/(d:ℝ):=by simp only[d,ř,cj,oz]
    rw[rS,b2];linarith only[(by exact_mod_cast dg:(((Â ⌈M⌉₊ ⌊2*M⌋₊).filter (fun b=>d∣b)).card:ℝ)≤(⌊2*M⌋₊/d:ℕ)),jx,dg]
   calc∑s∈è.powersetCard j,∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,(if(∏p∈s,p)∣b then(1:ℝ)else 0)≤∑s∈è.powersetCard j,(2*M*(∏p∈s,(1:ℝ)/(p:ℝ))+1):=È D4
   _=2*M*(∑s∈è.powersetCard j,∏p∈s,(1:ℝ)/(p:ℝ))+((è.powersetCard j).card:ℝ):=by rw[ü,←Ï];simp
   _≤2*M*((∑p∈è,(1:ℝ)/(p:ℝ))^j/(Ó j:ℝ))+z^(2*L):=by
    have h1:=aX è (fun p=>(1:ℝ)/(p:ℝ)) (fun _ _=>by positivity) j;have h2:((è.powersetCard j).card:ℝ)≤z^(2*L):=by
     rw[aF];have i':(è.card:ℝ)≤z:=Þ (by exact_mod_cast((Ō _ _).trans (by simp))) (þ (ß _).le);calc(Nat.choose è.card j:ℝ)≤(è.card:ℝ)^j:=by exact_mod_cast kf _ _
     _≤z^j:=Í (ħ _) i' j
     _≤z^(2*L):=Ķ (by linarith only[mF]) (Ä.1 hj).2
    linarith only[Ç h1 (by positivity:(0:ℝ)≤2*M),h2,h1,fE]
   _≤2*M*(((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ))+z^(2*L):=by have h1:=Í (ā fun _ _=>by positivity) me j;linarith only[Ç (Ò h1 (by positivity:(0:ℝ)≤Ó j)) (by positivity:(0:ℝ)≤2*M),h1,fE]
   _=2*M*((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ)+z^(2*L):=by ring
  have qC:∀j∈Â L (2*L),(9:ℝ)^L*(((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ))≤(1/2:ℝ)^L:=by
   intro j hj;have I5:L≤j:=(Ä.1 hj).1;have OA:(9:ℝ)^L≤(9:ℝ)^j:=Ķ (by norm_num) I5;have FA:2*Ã 1*((81/10:ℝ)*Real.log (Real.log X))≤(j:ℝ):=by
    have vT:Ã 1≤3:=by linarith only[cl]
    have h1:2*Ã 1*((81/10:ℝ)*Real.log (Real.log X))≤50*Real.log (Real.log X):=by nlinarith only[ο,vT]
    have h2:(L:ℝ)≤(j:ℝ):=by exact_mod_cast I5
    linarith only[ok,ο,h1,h2]
   have qD:=g_ ((81/10:ℝ)*Real.log (Real.log X)) (by positivity) j FA (by omega);calc(9:ℝ)^L*(((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ))≤(9:ℝ)^j*(((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ)):=Ð OA (by positivity)
   _=((81/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ):=by rw[←ed,←š];congr 2;ring
   _≤(1/2:ℝ)^j:=qD
   _≤(1/2:ℝ)^L:=pow_le_pow_of_le_one (by norm_num) (by norm_num) I5
  have wX:(L+1:ℝ)*(1/2:ℝ)^L≤1/Real.log X^(10:ℕ):=by
   have qT:(1/2:ℝ)≤Real.log 2:=by have h:=Ú (by norm_num:(0:ℝ)<1/2);rw[Ě (by norm_num) (by norm_num),ef,er]at h;linarith only[h]
   have h1:(1/2:ℝ)^L≤Ã (-(25:ℝ)*Real.log (Real.log X)):=by rw[ř,O2,←Ñ,ê (by norm_num:(0:ℝ)<2),←aE];apply ï.2;nlinarith only[ok,qT,ο]
   have yT:(L+1:ℝ)≤Real.log X^(15:ℕ):=by
    have kr:(L+1:ℝ)≤Real.log X:=by
     have:Real.log (Real.log X)≤Real.log X^(1/4:ℝ):=by linarith only[Ο,ο]
     have:Real.log X^(1/4:ℝ)≤Real.log X:=ό (by linarith) (by norm_num);have PI:(61:ℝ)≤Real.log X^(1/4:ℝ):=by linarith only[i0,ο,Ο]
     have fn:Real.log X^(1/4:ℝ)*Real.log X^(1/4:ℝ)≤Real.log X:=by rw[←æ bS];norm_num;exact ό (by linarith only[ο,Ο,this]) (by norm_num)
     nlinarith only[rh,Ο,ο,this]
    calc(L+1:ℝ)≤Real.log X:=kr
    _=Real.log X^(1:ℕ):=(lP _).symm
    _≤Real.log X^(15:ℕ):=Ķ (by linarith) (by norm_num)
   have AG:Ã (-(25:ℝ)*Real.log (Real.log X))=1/Real.log X^(25:ℕ):=by rw[CM,aE,←ř,ġ (25:ℝ),←ê bS,show(25:ℝ)=((25:ℕ):ℝ)by norm_num,Ñ]
   rw[AG]at h1;calc(L+1:ℝ)*(1/2:ℝ)^L≤Real.log X^(15:ℕ)*(1/Real.log X^(25:ℕ)):=Ė yT h1 (by positivity) (by positivity)
   _=1/Real.log X^(10:ℕ):=by field_simp
  have zS:(9:ℝ)^L*((L+1:ℝ)*(z^(2*L)/M))≤1/Real.log X^(10:ℕ):=by
   have OB:(9:ℝ)^L≤A:=by
    have Oz:(9:ℝ)≤z:=by
     have:(3:ℝ)≤É (Real.log X):=by rw[gg (by norm_num) bS.le];linarith
     calc
     (9:ℝ)≤Ã 3:=by
      have um:(2.5:ℝ)≤Ã 1:=by have:=ń (by norm_num:(0:ℝ)≤1) 4;norm_num[Ā,Ó]at this;linarith only[this]
      have h3:=Í (by norm_num) um 3;rw[←ĕ]at h3;norm_num at h3;linarith only[h3]
     _≤z:=ï.2 this
    exact(Í (by norm_num) Oz L).trans gs
   have m5:(L+1:ℝ)≤A:=by
    calc(L+1:ℝ)≤Real.log X^(3/4:ℝ):=by have h1:Real.log X^(1/4:ℝ)≤Real.log X^(3/4:ℝ):=Ì (by linarith) (by norm_num);linarith only[rh,Ο,ο,h1]
    _≤A:=by linarith only[å (Real.log X^(3/4:ℝ))]
   have Ox:A^5≤X^(1/2:ℝ):=by
    have h1:A^5=Ã (5*Real.log X^(3/4:ℝ)):=by simp only[A,←ĕ];push_cast;ring_nf
    rw[h1,ê ax];apply ï.2;linarith only[gv,bi]
   have xo:Real.log X^(10:ℕ)≤X^(1/2:ℝ):=by
    have h1:Real.log X^(10:ℕ)=Ã (10*Real.log (Real.log X)):=by rw[ġ (10:ℝ),←ê bS,show(10:ℝ)=((10:ℕ):ℝ)by norm_num,Ñ]
    rw[h1,ê ax];apply ï.2;have:Real.log (Real.log X)≤Real.log X:=fV bS.le;have:10*Real.log (Real.log X)≤Real.log X^(1/4:ℝ):=by linarith only[Ο,ο]
    have:Real.log X^(1/4:ℝ)≤Real.log X^(3/4:ℝ):=Ì (by linarith only[bi]) (by norm_num);linarith only[gv,ο,Ο,this]
   have kH:(9:ℝ)^L*((L+1:ℝ)*z^(2*L))≤A^4:=by
    have MF:z^(2*L)≤A^2:=by rw[ġ 2 L,aC];exact Í (af (ß _).le L) gs 2
    calc(9:ℝ)^L*((L+1:ℝ)*z^(2*L))≤A*(A*A^2):=Ė OB (Ė m5 MF (by positivity) (by positivity)) (by positivity) (by positivity)
    _=A^4:=by ring
   calc(9:ℝ)^L*((L+1:ℝ)*(z^(2*L)/M))=(9:ℝ)^L*((L+1:ℝ)*z^(2*L))/M:=by ring
   _≤A^4/(X/A):=aU (by positivity) kH (by positivity) rf
   _=A^5/X:=by field_simp
   _≤X^(1/2:ℝ)/X:=Ò Ox ax.le
   _=1/X^(1/2:ℝ):=by rw[div_eq_div_iff ax.ne' (bz ax _).ne',ŀ,←æ ax];norm_num
   _≤1/Real.log X^(10:ℕ):=Ý (by positivity) xo
  have fe:((Â L (2*L)).card:ℝ)=(L+1:ℝ):=by
   rw[Ŏ];have:2*L+1-L=L+1:=by omega
   rw[this];push_cast;ring
  have nR:(1/M)*∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖EL b‖^2≤2*((L+1:ℝ)*(1/2:ℝ)^L)+(9:ℝ)^L*((L+1:ℝ)*(z^(2*L)/M)):=by
   calc(1/M)*∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖EL b‖^2≤(1/M)*((9:ℝ)^L*∑j∈Â L (2*L),(2*M*((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ)+z^(2*L))):=Ç (Dp.trans (Ç (È zB) (by positivity))) (by positivity)
   _=2*(∑j∈Â L (2*L),(9:ℝ)^L*(((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ)))+(9:ℝ)^L*(((Â L (2*L)).card:ℝ)*(z^(2*L)/M)):=by
    rw[ü,ù,Ħ,dx,dx,Ï];have iR:∀j∈Â L (2*L),(1/M)*((9:ℝ)^L*(2*M*((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ)))=2*((9:ℝ)^L*(((9/10:ℝ)*Real.log (Real.log X))^j/(Ó j:ℝ))):=by intro j _;field_simp
    rw[Ï,Å rfl iR,←Ï];ring
   _≤2*(∑_j∈Â L (2*L),(1/2:ℝ)^L)+(9:ℝ)^L*((L+1:ℝ)*(z^(2*L)/M)):=by rw[fe];linarith only[È qC,qC]
   _=2*((L+1:ℝ)*(1/2:ℝ)^L)+(9:ℝ)^L*((L+1:ℝ)*(z^(2*L)/M)):=by rw[ù,Ħ,fe]
  have F5:(3:ℝ)≤Ã 1700:=by linarith only[å (1700:ℝ)]
  calc(1/M)*∑b∈Â ⌈M⌉₊ ⌊2*M⌋₊,‖EL b‖^2≤2*(1/Real.log X^(10:ℕ))+1/Real.log X^(10:ℕ):=by linarith only[nR,wX,zS]
  _=3/Real.log X^(10:ℕ):=by ring
  _≤Ã 1700/Real.log X^(10:ℕ):=Ò F5 (by positivity)
 have nb:∀a∈ϐ,0<a:=fun a ha=>î lU (Ä.1 (Á.1 ha).1).1;have ot:∀a∈ϐ,∀q:ℕ,q.Prime→q∣a→q∈è:=fun a ha=>(Á.1 ha).2;have n':∑a∈ϐ,(1:ℝ)/(a:ℝ)≤∏p∈è,(1-(1:ℝ)/(p:ℝ))⁻¹:=by
  have h1:=cn Ω nb ot 0 fun p hp=>by
   have il:(2:ℝ)≤p:=by exact_mod_cast(Ω p hp).two_le
   rw[er,Ÿ,←ř];rw[Cl (by linarith only[il])];linarith
  convert h1 using 1;·refine Å rfl fun a ha=>by rw[er,Ÿ,ř]
  ·refine Ŷ rfl fun p hp=>by rw[er,Ÿ,ř]
 have kX:∑a∈ϐ,(1:ℝ)/(a:ℝ)≤Real.log X:=by
  have B4:(1:ℝ)≤A:=ſ (by positivity);have EF:1≤⌊A⌋₊:=(ã (ß _).le).2 (by rw[Ţ];exact B4);calc∑a∈ϐ,(1:ℝ)/(a:ℝ)≤∑a∈Â 1 ⌊A⌋₊,(1:ℝ)/(a:ℝ):=à (ϫ _ _) fun _ _ _=>by positivity
  _≤Real.log (⌊A⌋₊:ℝ)+1:=dP ⌊A⌋₊ EF
  _≤Real.log A+1:=by
   have Lk:(0:ℝ)<⌊A⌋₊:=by exact_mod_cast EF
   linarith only[ç Lk (þ (ß _).le),Lk]
  _=Real.log X^(3/4:ℝ)+1:=by simp only[A,ķ]
  _≤Real.log X:=by linarith only[gv,bi]
 have pY:|∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)-∏p∈è,(1-(1:ℝ)/(p:ℝ))|≤1/Real.log X:=by
  have u_:∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)=∑k∈Æ (min (L+1) (è.card+1)),(-1:ℝ)^k*∑s∈è.powersetCard k,∏p∈s,(1:ℝ)/(p:ℝ):=by
   set U:=(Â 0 L).biUnion (fun k=>è.powersetCard k);have u9:Ϭ=U.image (fun s=>∏p∈s,p):=by ext d;simp only[Ϭ,U,Ö,ð];tauto
   have dt:ap (fun s:Ĉ ℕ=>∏p∈s,p) U:=by intro s₁ jQ s₂ jP ψ;obtain⟨_,_,h1⟩:=ð.1 jQ;obtain⟨_,_,h2⟩:=ð.1 jP;exact bC Ω (Ø.1 h1).1 (Ø.1 h2).1 ψ
   rw[u9,Ĩ dt];have df:bI (Â 0 L:oQ ℕ) (fun k=>è.powersetCard k):=by intro a _ c _ JG;change Ϯ _ _;rw[į];intro s H9 rR;exact JG ((Ø.1 H9).2.symm.trans (Ø.1 rR).2)
   rw[ao df];have m_:Â 0 L=Æ (L+1):=by ext k;simp[Ä,á]
   rw[m_];have bR:∀k,∑s∈è.powersetCard k,(Ô (∏p∈s,p):ℝ)/((∏p∈s,p:ℕ):ℝ)=(-1:ℝ)^k*∑s∈è.powersetCard k,∏p∈s,(1:ℝ)/(p:ℝ):=by intro k;rw[Ï];refine Å rfl fun s hs=>?_;rw[ca Ω (Ø.1 hs).1,(Ø.1 hs).2];simp only[qh,Int.cast_neg,Int.cast_one,oz,ϝ,ŀ,cj]
   simp_rw[bR];rcases dz (L+1) (è.card+1)with bL|lE;·rw[jE bL]
   ·rw[lR lE.le];symm;refine ϒ (Finset.range_mono lE.le) fun k hk Eh=>?_;rw[á]at hk Eh;rw[Finset.powersetCard_eq_empty.2 (by omega),ĳ,bu]
  rw[u_,bD è (fun p=>(1:ℝ)/(p:ℝ))];rcases dz (è.card+1) (L+1)with bL|lE;·rw[lR bL,lO,x9];positivity
  ·rw[jE lE.le];have aO:∑k∈Æ (L+1),(-1:ℝ)^k*∑s∈è.powersetCard k,(∏p∈s,(1:ℝ)/(p:ℝ))-∑k∈Æ (è.card+1),(-1:ℝ)^k*∑s∈è.powersetCard k,(∏p∈s,(1:ℝ)/(p:ℝ))=-(∑k∈Â (L+1) è.card,(-1:ℝ)^k*∑s∈è.powersetCard k,(∏p∈s,(1:ℝ)/(p:ℝ))):=by
    have zv:Æ (è.card+1)=Æ (L+1)∪Â (L+1) è.card:=by ext k;simp only[á,ĺ,Ä];omega
    have df:Ϯ (Æ (L+1)) (Â (L+1) è.card):=by rw[į];intro k oK CB;simp only[á,Ä]at oK CB;omega
    rw[zv,υ df];ring
   rw[aO,dB];have h1:|∑k∈Â (L+1) è.card,(-1:ℝ)^k*∑s∈è.powersetCard k,(∏p∈s,(1:ℝ)/(p:ℝ))|≤∑k∈Â (L+1) è.card,((9/10:ℝ)*Real.log (Real.log X))^k/(Ó k:ℝ):=by refine(eM _ _).trans (È fun k _=>?_);rw[gf,CS,dB,O6,oP,ŀ,ĩ (ā fun _ _=>Ψ fun _ _=>by positivity)];exact(aX è (fun p=>(1:ℝ)/(p:ℝ)) (fun _ _=>by positivity) k).trans (Ò (Í (ā fun _ _=>by positivity) me k) (by positivity))
   have qD:=kt ((9/10:ℝ)*Real.log (Real.log X)) (by positivity) (L+1) è.card (by
    have vT:Ã 1≤3:=by linarith only[cl]
    have:2*Ã 1*((9/10:ℝ)*Real.log (Real.log X))≤6*Real.log (Real.log X):=by nlinarith only[ο,vT]
    push_cast;linarith only[ok,ο,this]) (by omega);have vk:2*(1/2:ℝ)^(L+1)≤1/Real.log X:=by
    have qT:(1/2:ℝ)≤Real.log 2:=by have h:=Ú (by norm_num:(0:ℝ)<1/2);rw[Ě (by norm_num) (by norm_num),ef,er]at h;linarith only[h]
    have:2*(1/2:ℝ)^(L+1)=(1/2:ℝ)^L:=by rw[b1];ring
    rw[this,ř,O2,←Ñ,ê (by norm_num:(0:ℝ)<2),←aE,ř,←ō bS,←aE];apply ï.2;nlinarith only[ok,qT,ο]
   exact h1.trans (qD.trans vk)
 have Bv:(∑a∈ϐ,(1:ℝ)/(a:ℝ))*|∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)|≤Ã 1700:=by
  have l4:0<∏p∈è,(1-(1:ℝ)/(p:ℝ)):=ŕ fun p hp=>by
   have il:(2:ℝ)≤p:=by exact_mod_cast(Ω p hp).two_le
   rw[sub_pos,Cl (by linarith only[il])];linarith only[il]
  have A6:|∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)|≤(∏p∈è,(1-(1:ℝ)/(p:ℝ)))+1/Real.log X:=by have h1:=iA (∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)) (∏p∈è,(1-(1:ℝ)/(p:ℝ)));rw[Ŭ l4]at h1;linarith only[pY,h1]
  have nP:(∏p∈è,(1-(1:ℝ)/(p:ℝ))⁻¹)*(∏p∈è,(1-(1:ℝ)/(p:ℝ)))=1:=by
   rw[←ci];refine Finset.prod_eq_one fun p hp=>?_;have il:(2:ℝ)≤p:=by exact_mod_cast(Ω p hp).two_le
   have ϯ:1-(1:ℝ)/(p:ℝ)≠0:=by
    have:(1:ℝ)/(p:ℝ)<1:=by rw[Cl (by linarith)];linarith only[il]
    linarith only[this]
   exact inv_mul_cancel₀ ϯ
  have h2:(∑a∈ϐ,(1:ℝ)/(a:ℝ))*|∑d∈Ϭ,(Ô d:ℝ)/(d:ℝ)|≤2:=by
   calc _≤(∑a∈ϐ,(1:ℝ)/(a:ℝ))*((∏p∈è,(1-(1:ℝ)/(p:ℝ)))+1/Real.log X):=Ç A6 (ā fun _ _=>by positivity)
   _=(∑a∈ϐ,(1:ℝ)/(a:ℝ))*(∏p∈è,(1-(1:ℝ)/(p:ℝ)))+(∑a∈ϐ,(1:ℝ)/(a:ℝ))*(1/Real.log X):=by ring
   _≤(∏p∈è,(1-(1:ℝ)/(p:ℝ))⁻¹)*(∏p∈è,(1-(1:ℝ)/(p:ℝ)))+Real.log X*(1/Real.log X):=b5 (Ð n' l4.le) (Ð kX (by positivity))
   _=1+1:=by rw[nP,lb bS.ne']
   _=2:=by norm_num
  linarith only[å (1700:ℝ),h2]
 have Bu:∑a∈ϐ,(1:ℝ)/(a:ℝ)≤Ã 1700*Real.log X:=by have:(1:ℝ)≤Ã 1700:=ſ (by norm_num);nlinarith only[kX,this,bi]
 have Bt:∑d∈Ϭ,(1:ℝ)/(d:ℝ)≤Ã 1700*Real.log X:=by
  set U:=(Â 0 L).biUnion (fun k=>è.powersetCard k);have u9:Ϭ=U.image (fun s=>∏p∈s,p):=by ext d;simp only[Ϭ,U,Ö,ð];tauto
  have dt:ap (fun s:Ĉ ℕ=>∏p∈s,p) U:=by intro s₁ jQ s₂ jP ψ;obtain⟨_,_,h1⟩:=ð.1 jQ;obtain⟨_,_,h2⟩:=ð.1 jP;exact bC Ω (Ø.1 h1).1 (Ø.1 h2).1 ψ
  have aR:U⊆è.powerset:=by intro s hs;obtain⟨_,_,h1⟩:=ð.1 hs;exact qi.2 (Ø.1 h1).1
  calc∑d∈Ϭ,(1:ℝ)/(d:ℝ)=∑s∈U,∏p∈s,(1:ℝ)/(p:ℝ):=by rw[u9,Ĩ dt];refine Å rfl fun s _=>by simp[ř,cj,oz]
  _≤∑s∈è.powerset,∏p∈s,(1:ℝ)/(p:ℝ):=à aR fun _ _ _=>Ψ fun _ _=>by positivity
  _=∏p∈è,((1:ℝ)/(p:ℝ)+1):=by rw[vI];refine Å rfl fun s _=>by simp
  _≤∏p∈è,Ã ((1:ℝ)/(p:ℝ)):=ŏ (fun _ _=>by positivity) fun p _=>å _
  _=Ã (∑p∈è,(1:ℝ)/(p:ℝ)):=(oT è _).symm
  _≤Ã (Real.log (Real.log X)+400):=ï.2 (by linarith only[oe,ο])
  _=Ã 400*Real.log X:=by rw[ī,ō bS];ring
  _≤Ã 1700*Real.log X:=Ð (ï.2 (by norm_num)) bS.le
 have Bq:(ϐ.card:ℝ)*(Ϭ.card:ℝ)≤X^(1/100:ℝ):=by
  have Ot:(ϐ.card:ℝ)≤A:=by have h1:ϐ.card≤⌊A⌋₊:=(Ō _ _).trans (by simp);exact Þ (by exact_mod_cast h1) (þ (ß _).le)
  have m5:(L+1:ℝ)≤A:=by
   calc(L+1:ℝ)≤Real.log X^(3/4:ℝ):=by have h1:Real.log X^(1/4:ℝ)≤Real.log X^(3/4:ℝ):=Ì (by linarith only[bi]) (by norm_num);linarith only[rh,Ο,ο,h1]
   _≤A:=by linarith only[å (Real.log X^(3/4:ℝ))]
  have B7:A^3≤X^(1/100:ℝ):=by
   have h1:A^3=Ã (3*Real.log X^(3/4:ℝ)):=by simp only[A,←ĕ];push_cast;ring_nf
   rw[h1,ê ax];apply ï.2;have a7:Real.log X^(3/4:ℝ)*Real.log X^(1/4:ℝ)=Real.log X:=by rw[←æ bS];norm_num
   nlinarith only[ϋ bS.le (3/4:ℝ),i0,ο,bi,Ο,a7]
  calc(ϐ.card:ℝ)*(Ϭ.card:ℝ)≤A*((L+1:ℝ)*z^L):=Ė Ot p0 (ħ _) (ß _).le
  _≤A*(A*A):=Ç (Ė m5 gs (by positivity) (ß _).le) (ß _).le
  _=A^3:=by ring
  _≤X^(1/100:ℝ):=B7
 have Bp:∀a∈ϐ,∀d∈Ϭ,(a:ℝ)*(d:ℝ)≤X^(1/100:ℝ):=by
  intro a ha d hd;have E':(a:ℝ)≤A:=Þ (by exact_mod_cast(Ä.1 (Á.1 ha).1).2) (þ (ß _).le);have yM:(d:ℝ)≤z^L:=by
   simp only[Ϭ,ð,Ö,Ø]at hd;obtain⟨k,hk,s,⟨hs,rR⟩,rfl⟩:=hd;have IZ:k≤L:=(Ä.1 hk).2;calc((∏p∈s,p:ℕ):ℝ)=∏p∈s,(p:ℝ):=by push_cast;rfl
   _≤∏_p∈s,z:=ŏ (fun _ _=>ħ _) fun p hp=>Þ (by exact_mod_cast(Ä.1 (Á.1 (hs hp)).1).2) (þ (ß _).le)
   _=z^k:=by rw[Ι,rR]
   _≤z^L:=Ķ (by linarith only[mF]) IZ
  calc(a:ℝ)*(d:ℝ)≤A*z^L:=Ė E' yM (ħ d) (ß _).le
  _≤A*A:=Ç gs (ß _).le
  _=Ã (2*Real.log X^(3/4:ℝ)):=by simp only[A,←ī];congr 1;ring
  _≤Ã ((1/100:ℝ)*Real.log X):=ï.2 gv
  _=X^(1/100:ℝ):=by rw[ê ax,ġ]
 exact⟨Bx,Bw,Bv,Bu,Bt,Bq,Bp⟩
end
end
section
open Finset Real Complex
open scoped Classical BigOperators
def jg:Prop:=∃C:ℝ,1≤C∧∀(k P:ℕ),3≤k→1≤P→let s:=13*k^2;let Ϩ:=õ (fun _:ä s=>Â 1 P);let J:=((Ϩ×ˢϨ).filter (fun xy=>∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j)).card;(J:ℝ)≤(C*(k:ℝ))^(C*(k:ℝ)^3)*(P:ℝ)^(2*(s:ℝ)-(k:ℝ)*((k:ℝ)+1)/2+(k:ℝ)^2/160000)
def Ą(Q:ℕ)(θ:ℝ):ℝ:=if θ-(Χ θ:ℝ)=0 then 2*(Q:ℝ)+1 else min (2*(Q:ℝ)+1) (1/(2*|θ-(Χ θ:ℝ)|))
lemma di(Q:ℕ)(θ:ℝ):0≤Ą Q θ:=by
 unfold Ą;split_ifs;·positivity
 ·exact ld (by positivity) (by positivity)
lemma cP(Q:ℕ)(θ:ℝ):Ą Q θ≤2*(Q:ℝ)+1:=by
 unfold Ą;split_ifs;·exact b4
 ·exact b3 _ _
lemma eG(t:ℝ)(ht:|t|≤1/2):2*|t|≤|ć (Ê*t)|:=by
 have db:∀u:ℝ,0≤u→u≤Ê/2→(2/Ê)*u≤ć u:=fun u oG oF=>lr oG oF;have xm:Ê*|t|≤Ê/2:=by nlinarith[Ņ]
 have h1:=db (Ê*|t|) (by positivity) xm;have h2:(2/Ê)*(Ê*|t|)=2*|t|:=by field_simp[Ņ.ne']
 rw[h2]at h1;have Dx:ć (Ê*|t|)=|ć (Ê*t)|:=by
  rcases dz 0 t with l2|l2;·rw[ĩ l2,ĩ (ck (by positivity) (by nlinarith[Ņ,ĩ l2]))]
  ·rw[fN l2,CO,oS,sx (by have h:=ck (by nlinarith[Ņ]:0≤Ê*(-t)) (by nlinarith[Ņ,fN l2]);rw[CO,oS]at h;linarith)]
 linarith
lemma eV(Q:ℕ)(θ:ℝ):‖∑m∈Â (-(Q:ℤ)) (Q:ℤ),Ë (2*Ê*À*(θ:ℂ)*(m:ℂ))‖≤Ą Q θ:=by
 have hO:‖∑m∈Â (-(Q:ℤ)) (Q:ℤ),Ë (2*Ê*À*(θ:ℂ)*(m:ℂ))‖≤2*(Q:ℝ)+1:=by
  calc _≤∑m∈Â (-(Q:ℤ)) (Q:ℤ),‖Ë (2*Ê*À*(θ:ℂ)*(m:ℂ))‖:=ď _ _
  _=∑_m∈Â (-(Q:ℤ)) (Q:ℤ),(1:ℝ):=by
   refine Å rfl fun m _=>?_;have ψ:2*(Ê:ℂ)*À*(θ:ℂ)*(m:ℂ)=((2*Ê*θ*(m:ℝ):ℝ):ℂ)*À:=by push_cast;ring
   rw[ψ,ý]
  _=((Â (-(Q:ℤ)) (Q:ℤ)).card:ℝ):=by simp
  _=2*(Q:ℝ)+1:=by
   rw[gI];have:(((Q:ℤ)+1- -(Q:ℤ)).toNat:ℤ)=2*(Q:ℤ)+1:=by omega
   have h1:(((Q:ℤ)+1- -(Q:ℤ)).toNat:ℝ)=((2*(Q:ℤ)+1:ℤ):ℝ):=by exact_mod_cast this
   rw[h1];push_cast;ring
 unfold Ą;split_ifs with h0;·exact hO
 ·refine ld hO ?_;set t:=θ-(Χ θ:ℝ);have yr:|t|≤1/2:=cN θ;have yq:t≠0:=h0;set z:ℂ:=Ë (2*Ê*À*(θ:ℂ));have zl:z≠1:=by
   intro GE;have Dz:ć (Ê*t)=0:=by
    have h1:Ë (2*Ê*À*(t:ℂ))=1:=by
     have:2*Ê*À*(t:ℂ)=2*Ê*À*(θ:ℂ)-((Χ θ:ℤ):ℂ)*(2*Ê*À):=by simp only[t];push_cast;ring
     have HL:Ë (2*Ê*À*(θ:ℂ))=1:=GE;rw[this,Complex.exp_sub,HL,ϑ,CP]
    have h2:Ë (2*Ê*À*(t:ℂ))-1=Ë (Ê*À*(t:ℂ))*(2*À*(ć (Ê*t):ℂ)):=by
     have h3:Ë (Ê*À*(t:ℂ))*Ë (Ê*À*(t:ℂ))=Ë (2*Ê*À*(t:ℂ)):=by rw[←ę];congr 1;ring
     have h4:Ë (Ê*À*(t:ℂ))*Ë (-(Ê*À*(t:ℂ)))=1:=by rw[←ę,qd,fm]
     have h5:(gL (Ê*t)*À)=Ê*À*(t:ℂ):=by simp only[Ϟ];ring
     have h6:(-gL (Ê*t)*À)=-(Ê*À*(t:ℂ)):=by simp only[Ϟ];ring
     rw[b9,y',h5,h6];rw[show Ë (Ê*À*(t:ℂ))*(2*À*((Ë (-(Ê*À*(t:ℂ)))-Ë (Ê*À*(t:ℂ)))*À/2))=À^2*(Ë (Ê*À*(t:ℂ))*Ë (-(Ê*À*(t:ℂ)))-Ë (Ê*À*(t:ℂ))*Ë (Ê*À*(t:ℂ)))by ring,jl,h3,h4];ring
    rw[h1,lO]at h2;have wF:Ë (Ê*À*(t:ℂ))≠0:=Complex.exp_ne_zero _;have z_:(2:ℂ)*À≠0:=x4 (by norm_num) jm;have ny:(ć (Ê*t):ℂ)=0:=by
     have:=nq.1 h2.symm;rcases this with h'|h';·exact absurd h' wF
     ·exact(nq.1 h').resolve_left z_
    exact_mod_cast ny
   have wY:=eG t yr;rw[Dz,x9]at wY;exact yq (x_.1 (by linarith[ah t]))
  have Ϙ:∑m∈Â (-(Q:ℤ)) (Q:ℤ),Ë (2*Ê*À*(θ:ℂ)*(m:ℂ))=Ë (-(2*Ê*À*(θ:ℂ)*(Q:ℂ)))*∑j∈Æ (2*Q+1),z^j:=by
   rw[Ï];refine aN (fun m _=>(m+Q).toNat) ?_ ?_ ?_ ?_;·intro m hm;simp only[Ä,á]at hm⊢;omega
   ·intro zc qP zb qO ψ;simp only[Ä]at qP qO;omega
   ·intro j hj;simp only[á]at hj;refine⟨(j:ℤ)-Q,Ä.2 ⟨by omega,by omega⟩,by omega⟩
   ·intro m hm;simp only[Ä]at hm;have as:((m+(Q:ℤ)).toNat:ℂ)=(m:ℂ)+(Q:ℂ):=by have:((m+(Q:ℤ)).toNat:ℤ)=m+Q:=sN (by omega);exact_mod_cast this
    simp only[z,←g9,←ę,as];congr 1;ring
  rw[Ϙ,jH zl,Đ,ϭ];have pq:‖Ë (-(2*Ê*À*(θ:ℂ)*(Q:ℂ)))‖=1:=by
   have:-(2*Ê*À*(θ:ℂ)*(Q:ℂ))=((-(2*Ê*θ*(Q:ℝ)):ℝ):ℂ)*À:=by push_cast;ring
   rw[this,ý]
  have r0:‖z^(2*Q+1)-1‖≤2:=by
   refine(ŧ _ _).trans ?_;have GE:‖z‖=1:=by
    have:2*Ê*À*(θ:ℂ)=((2*Ê*θ:ℝ):ℂ)*À:=by push_cast;ring
    simp only[z,this,ý]
   rw[x2,GE,oP,jL];norm_num
  have r1:‖z-1‖=2*|ć (Ê*t)|:=by
   have HJ:z=Ë (2*Ê*À*(t:ℂ)):=by
    have:2*Ê*À*(θ:ℂ)=2*Ê*À*(t:ℂ)+((Χ θ:ℤ):ℂ)*(2*Ê*À):=by simp only[t];push_cast;ring
    simp only[z,this,ę,ϑ,œ]
   rw[HJ];have j8:Ë (2*Ê*À*(t:ℂ))-1=Ë (Ê*À*(t:ℂ))*(2*À*(ć (Ê*t):ℂ)):=by
    have h3:Ë (Ê*À*(t:ℂ))*Ë (Ê*À*(t:ℂ))=Ë (2*Ê*À*(t:ℂ)):=by rw[←ę];congr 1;ring
    have h4:Ë (Ê*À*(t:ℂ))*Ë (-(Ê*À*(t:ℂ)))=1:=by rw[←ę,qd,fm]
    have h5:(gL (Ê*t)*À)=Ê*À*(t:ℂ):=by simp only[Ϟ];ring
    have h6:(-gL (Ê*t)*À)=-(Ê*À*(t:ℂ)):=by simp only[Ϟ];ring
    rw[b9,y',h5,h6];rw[show Ë (Ê*À*(t:ℂ))*(2*À*((Ë (-(Ê*À*(t:ℂ)))-Ë (Ê*À*(t:ℂ)))*À/2))=À^2*(Ë (Ê*À*(t:ℂ))*Ë (-(Ê*À*(t:ℂ)))-Ë (Ê*À*(t:ℂ))*Ë (Ê*À*(t:ℂ)))by ring,jl,h3,h4];ring
   rw[j8,Đ,Đ,Đ];have h1:‖Ë (Ê*À*(t:ℂ))‖=1:=by
    have:Ê*À*(t:ℂ)=((Ê*t:ℝ):ℂ)*À:=by push_cast;ring
    rw[this,ý]
   rw[h1,ŀ,aj,cD,œ,Ġ,ť]
  rw[pq,ŀ,r1];have mM:2*|t|≤|ć (Ê*t)|:=eG t yr;have s':0< |t|:=abs_pos.2 yq;calc‖z^(2*Q+1)-1‖/(2*|ć (Ê*t)|)≤2/(2*(2*|t|)):=aU (by norm_num) r0 (by positivity) (by linarith)
  _=1/(2*|t|):=by field_simp[s'.ne']
lemma e_(A:ℝ)(Q:ℕ)(p5:0<A)(vd:A≤1/2)(hQ:1≤Q):∑m∈Â (-(Q:ℤ)) (Q:ℤ),Ą Q (A*(m:ℝ))≤64*(A*(Q:ℝ)+1)*((Q:ℝ)+(1/A)*(Real.log (2/A)+2)):=by
 set K:ℕ:=⌊A*(Q:ℝ)⌋₊+1;have d6:∀m∈Â (-(Q:ℤ)) (Q:ℤ),Χ (A*(m:ℝ))∈Â (-(K:ℤ)) (K:ℤ):=by
  intro m hm;simp only[Ä]at hm⊢;have Ag:|(m:ℝ)|≤(Q:ℝ):=bG.2 ⟨by exact_mod_cast hm.1,by exact_mod_cast hm.2⟩;have PG:|A*(m:ℝ)|≤A*(Q:ℝ):=by rw[gf,Ŭ p5];exact Ç Ag p5.le
  have hr:|(Χ (A*(m:ℝ)):ℝ)|≤A*(Q:ℝ)+1/2:=by have h1:=cN (A*(m:ℝ));linarith[iA (Χ (A*(m:ℝ)):ℝ) (A*(m:ℝ)),dA (Χ (A*(m:ℝ)):ℝ) (A*(m:ℝ))]
  have FC:A*(Q:ℝ)+1/2<(K:ℝ)+1:=by have:=ö (A*(Q:ℝ));simp only[K];push_cast;linarith
  have Ed:|(Χ (A*(m:ℝ)):ℝ)|<(K:ℝ)+1:=jG hr FC;have⟨hl,hu⟩:=vD.1 Ed;have Ns:(-(K:ℤ)-1:ℤ)<Χ (A*(m:ℝ)):=by exact_mod_cast(by push_cast;linarith:(-(K:ℝ)-1)<(Χ (A*(m:ℝ)):ℝ))
  have HU:Χ (A*(m:ℝ))<((K:ℤ)+1:ℤ):=by exact_mod_cast(by push_cast;linarith:(Χ (A*(m:ℝ)):ℝ)<(K:ℝ)+1)
  omega
 rw[←ŝ d6];have AE:∀k∈Â (-(K:ℤ)) (K:ℤ),∑m∈(Â (-(Q:ℤ)) (Q:ℤ)).filter (fun m:ℤ=>Χ (A*(m:ℝ))=k),Ą Q (A*(m:ℝ))≤6*(Q:ℝ)+3+(2/A)*(Real.log (2/A)+2):=by
  intro k _;set F:Ĉ ℤ:=(Â (-(Q:ℤ)) (Q:ℤ)).filter (fun m:ℤ=>Χ (A*(m:ℝ))=k);set ϛ:ℤ:=Χ ((k:ℝ)/A);set R:ℕ:=⌊1/(2*A)⌋₊+2;have BQ:F⊆Â (ϛ-(R:ℤ)) (ϛ+(R:ℤ)):=by
   intro m hm;simp only[F,Á,Ä]at hm⊢;have h1:|A*(m:ℝ)-(k:ℝ)|≤1/2:=hm.2▸cN (A*(m:ℝ));have h2:|(m:ℝ)-(k:ℝ)/A|≤1/(2*A):=by
    rw[show(m:ℝ)-(k:ℝ)/A=(A*(m:ℝ)-(k:ℝ))/A by field_simp[p5.ne'],jY,Ŭ p5];calc|A*(m:ℝ)-(k:ℝ)|/A≤(1/2)/A:=Ò h1 p5.le
    _=1/(2*A):=by ring
   have h3:|(k:ℝ)/A-(ϛ:ℝ)|≤1/2:=cN ((k:ℝ)/A);have h4:|(m:ℝ)-(ϛ:ℝ)|≤1/(2*A)+1/2:=by
    calc|(m:ℝ)-(ϛ:ℝ)|=|((m:ℝ)-(k:ℝ)/A)+((k:ℝ)/A-(ϛ:ℝ))|:=by ring_nf
    _≤|(m:ℝ)-(k:ℝ)/A|+|(k:ℝ)/A-(ϛ:ℝ)|:=lg _ _
    _≤1/(2*A)+1/2:=by linarith
   have Fp:1/(2*A)+1/2<(R:ℝ):=by have:=ö (1/(2*A));simp only[R];push_cast;linarith
   have⟨hl,hu⟩:=vD.1 (jG h4 Fp);have Ns:ϛ-(R:ℤ)< m:=by exact_mod_cast(by push_cast;linarith:(ϛ:ℝ)-(R:ℝ)<(m:ℝ))
   have HU:m<ϛ+(R:ℤ):=by exact_mod_cast(by push_cast;linarith:(m:ℝ)<(ϛ:ℝ)+(R:ℝ))
   omega
  set eZ:=F.filter (fun m=>|m-ϛ|≤1);set jV:=F.filter (fun m=>1< |m-ϛ|);have u6:∑m∈F,Ą Q (A*(m:ℝ))=(∑m∈eZ,Ą Q (A*(m:ℝ)))+(∑m∈jV,Ą Q (A*(m:ℝ))):=by
   rw[←υ (ŗ.2 fun _ _ h1 h2=>by omega)];congr 1;ext m;simp only[eZ,jV,ĺ,Á];constructor
   ·intro hm;by_cases bL:|m-ϛ|≤1;·exact Or.inl ⟨hm,bL⟩
    ·exact Or.inr ⟨hm,by omega⟩
   ·rintro(⟨hm,_⟩|⟨hm,_⟩)<;>exact hm
  rw[u6];have K6:∑m∈eZ,Ą Q (A*(m:ℝ))≤6*(Q:ℝ)+3:=by
   have Dt:eZ⊆Â (ϛ-1) (ϛ+1):=by intro m hm;simp only[eZ,Á,Ä]at hm⊢;have:=bG.1 hm.2;omega
   calc∑m∈eZ,Ą Q (A*(m:ℝ))≤∑_m∈eZ,(2*(Q:ℝ)+1):=È fun m _=>cP Q _
   _=(eZ.card:ℝ)*(2*(Q:ℝ)+1):=by rw[ù,Ħ]
   _≤3*(2*(Q:ℝ)+1):=by
    have ϥ:eZ.card≤3:=(ą Dt).trans (by rw[gI];omega);have:(eZ.card:ℝ)≤3:=by exact_mod_cast ϥ
    nlinarith
   _=6*(Q:ℝ)+3:=by ring
  have NG:∑m∈jV,Ą Q (A*(m:ℝ))≤(2/A)*(Real.log (2/A)+2):=by
   have tz:∀m∈jV,Ą Q (A*(m:ℝ))≤(1/A)*(1/((a_ (m-ϛ):ℕ):ℝ)):=by
    intro m hm;simp only[jV,F,Á]at hm;have EM:(2:ℝ)≤|(m:ℝ)-(ϛ:ℝ)|:=by
     have:(2:ℤ)≤|m-ϛ|:=by omega
     exact_mod_cast this
    have h1:|(k:ℝ)/A-(ϛ:ℝ)|≤1/2:=cN ((k:ℝ)/A);have h2:|(m:ℝ)-(k:ℝ)/A|≥|(m:ℝ)-(ϛ:ℝ)|-1/2:=by have:=iA ((m:ℝ)-(ϛ:ℝ)) ((k:ℝ)/A-(ϛ:ℝ));rw[show((m:ℝ)-(ϛ:ℝ))-((k:ℝ)/A-(ϛ:ℝ))=(m:ℝ)-(k:ℝ)/A by ring]at this;linarith
    have h3:(1/2:ℝ)*|(m:ℝ)-(ϛ:ℝ)|≤|(m:ℝ)-(k:ℝ)/A|:=by linarith
    have h4:(A/2)*|(m:ℝ)-(ϛ:ℝ)|≤|A*(m:ℝ)-(Χ (A*(m:ℝ)):ℝ)|:=by rw[hm.1.2,show A*(m:ℝ)-(k:ℝ)=A*((m:ℝ)-(k:ℝ)/A)by field_simp[p5.ne'],gf,Ŭ p5];nlinarith
    have ϯ:A*(m:ℝ)-(Χ (A*(m:ℝ)):ℝ)≠0:=by intro h0;rw[h0,x9]at h4;nlinarith
    unfold Ą;rw[Ŧ ϯ];refine(bk _ _).trans ?_;have as:((a_ (m-ϛ):ℕ):ℝ)=|(m:ℝ)-(ϛ:ℝ)|:=by
     have:((a_ (m-ϛ):ℤ):ℝ)=|(m:ℝ)-(ϛ:ℝ)|:=by rw[Int.natCast_natAbs];exact_mod_cast rfl
     simpa using this
    rw[as,one_div_mul_one_div];exact Ý (by positivity) (by linarith)
   have th:jV⊆(Â 2 R).image (fun j:ℕ=>ϛ+(j:ℤ))∪(Â 2 R).image (fun j:ℕ=>ϛ-(j:ℤ)):=by
    intro m hm;have Ng:=BQ (Á.mp hm).1;have EA:=(Á.mp hm).2;simp only[Ä,ĺ,Ö]at Ng⊢;by_cases wY:ϛ≤ m;·left;rw[ĩ (by omega)]at EA;refine⟨(m-ϛ).toNat,⟨by omega,by omega⟩,by omega⟩
    ·right;rw[fN (by omega)]at EA;refine⟨(ϛ-m).toNat,⟨by omega,by omega⟩,by omega⟩
   have uc:∑j∈Â 1 R,(1:ℝ)/(j:ℝ)≤Real.log (R:ℝ)+1:=by
    have Az:∀m:ℕ,1≤ m→∑j∈Â 1 m,(1:ℝ)/(j:ℝ)≤Real.log (m:ℝ)+1:=by
     intro m;induction m with
     |zero=>intro h0;omega
     |succ n ih=>
      intro _;by_cases hn:n=0;·subst hn;simp
      ·have hI:Â 1 (n+1)=insert (n+1) (Â 1 n):=by ext j;simp only[Ä,ċ];omega
       rw[hI,Ċ (by simp only[Ä];omega)];have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
       have iV:(0:ℝ)<(n:ℝ)+1:=by positivity
       have dM:=Ú (ϱ Ň iV);rw[Ě Ň.ne' iV.ne']at dM;have hd:(n:ℝ)/((n:ℝ)+1)-1=-(1/((n:ℝ)+1)):=by field_simp[iV.ne'];ring
       push_cast;linarith[ih (by omega)]
    exact Az R (by simp only[R];omega)
   have D8:Real.log (R:ℝ)+1≤Real.log (2/A)+2:=by
    have Fo:(R:ℝ)≤2/A:=by
     have h1:(⌊1/(2*A)⌋₊:ℝ)≤1/(2*A):=þ (by positivity);have kr:1/(2*A)=(1/A)/2:=by ring
     have Hu:2/A=2*(1/A):=by ring
     have h2:(2:ℝ)≤1/A:=by rw[ě p5];linarith
     simp only[R];push_cast;linarith
    have Bj:(0:ℝ)<(R:ℝ):=by simp only[R];positivity
    linarith[ç Bj Fo]
   calc∑m∈jV,Ą Q (A*(m:ℝ))≤∑m∈jV,(1/A)*(1/((a_ (m-ϛ):ℕ):ℝ)):=È tz
   _≤∑m∈(Â 2 R).image (fun j:ℕ=>ϛ+(j:ℤ))∪(Â 2 R).image (fun j:ℕ=>ϛ-(j:ℤ)),(1/A)*(1/((a_ (m-ϛ):ℕ):ℝ)):=à th (fun _ _ _=>by positivity)
   _≤(∑m∈(Â 2 R).image (fun j:ℕ=>ϛ+(j:ℤ)),(1/A)*(1/((a_ (m-ϛ):ℕ):ℝ)))+(∑m∈(Â 2 R).image (fun j:ℕ=>ϛ-(j:ℤ)),(1/A)*(1/((a_ (m-ϛ):ℕ):ℝ))):=by
    have h:=Finset.sum_union_inter (s₁:=(Â 2 R).image (fun j:ℕ=>ϛ+(j:ℤ))) (s₂:=(Â 2 R).image (fun j:ℕ=>ϛ-(j:ℤ))) (f:=fun m=>(1/A)*(1/((a_ (m-ϛ):ℕ):ℝ)));have lC:0≤∑m∈(Â 2 R).image (fun j:ℕ=>ϛ+(j:ℤ))∩(Â 2 R).image (fun j:ℕ=>ϛ-(j:ℤ)),(1/A)*(1/((a_ (m-ϛ):ℕ):ℝ)):=ā fun _ _=>by positivity
    linarith
   _=(2/A)*∑j∈Â 2 R,(1:ℝ)/(j:ℝ):=by
    rw[Ĩ (fun a _ b _ h=>by omega),Ĩ (fun a _ b _ h=>by omega)];have h1:∑j∈Â 2 R,(1/A)*(1/((a_ (ϛ+(j:ℤ)-ϛ):ℕ):ℝ))=(1/A)*∑j∈Â 2 R,(1:ℝ)/(j:ℝ):=by rw[Ï];refine Å rfl fun j _=>by simp
    have h2:∑j∈Â 2 R,(1/A)*(1/((a_ (ϛ-(j:ℤ)-ϛ):ℕ):ℝ))=(1/A)*∑j∈Â 2 R,(1:ℝ)/(j:ℝ):=by
     rw[Ï];refine Å rfl fun j _=>by
      have:ϛ-(j:ℤ)-ϛ=-(j:ℤ):=by ring
      rw[this,Int.natAbs_neg,Int.natAbs_natCast]
    rw[h1,h2];ring
   _≤(2/A)*∑j∈Â 1 R,(1:ℝ)/(j:ℝ):=Ç (à (fun j hj=>Ä.2 ⟨by have:=(Ä.mp hj).1;omega,(Ä.mp hj).2⟩) (fun _ _ _=>by positivity)) (by positivity)
   _≤(2/A)*(Real.log (2/A)+2):=by gcongr;exact uc.trans D8
  linarith
 calc∑k∈Â (-(K:ℤ)) (K:ℤ),∑m∈(Â (-(Q:ℤ)) (Q:ℤ)).filter (fun m:ℤ=>Χ (A*(m:ℝ))=k),Ą Q (A*(m:ℝ))≤∑_k∈Â (-(K:ℤ)) (K:ℤ),(6*(Q:ℝ)+3+(2/A)*(Real.log (2/A)+2)):=È AE
 _=((Â (-(K:ℤ)) (K:ℤ)).card:ℝ)*(6*(Q:ℝ)+3+(2/A)*(Real.log (2/A)+2)):=by rw[ù,Ħ]
 _≤(4*(A*(Q:ℝ)+1))*(9*((Q:ℝ)+(1/A)*(Real.log (2/A)+2))):=by
  have ϥ:((Â (-(K:ℤ)) (K:ℤ)).card:ℝ)≤4*(A*(Q:ℝ)+1):=by
   rw[gI];push_cast;have h1:(K:ℝ)≤A*(Q:ℝ)+1:=by simp only[K];push_cast;linarith[þ (by positivity:0≤A*(Q:ℝ))]
   have h2:(-(K:ℤ):ℝ)=-(K:ℝ):=by push_cast;rfl
   have h3:(((K:ℤ)+1- -(K:ℤ)).toNat:ℝ)=2*(K:ℝ)+1:=by
    have:(((K:ℤ)+1- -(K:ℤ)).toNat:ℤ)=2*(K:ℤ)+1:=by omega
    exact_mod_cast this
   rw[h3];linarith[ag p5.le (ħ Q)]
  have Bo:(1:ℝ)≤(Q:ℝ):=by exact_mod_cast hQ
  have qR:0≤Real.log (2/A)+2:=by
   have:(4:ℝ)≤2/A:=by rw[ě p5];linarith
   linarith[ϳ (by linarith:(1:ℝ)≤2/A)]
  have Kt:6*(Q:ℝ)+3+(2/A)*(Real.log (2/A)+2)≤9*((Q:ℝ)+(1/A)*(Real.log (2/A)+2)):=by
   have:(2/A)*(Real.log (2/A)+2)=2*((1/A)*(Real.log (2/A)+2)):=by ring
   nlinarith[ag (by positivity:(0:ℝ)≤1/A) qR]
  exact Ė ϥ Kt (by positivity) (by positivity)
 _≤64*(A*(Q:ℝ)+1)*((Q:ℝ)+(1/A)*(Real.log (2/A)+2)):=by
  have qR:0≤Real.log (2/A)+2:=by
   have:(4:ℝ)≤2/A:=by rw[ě p5];linarith
   linarith[ϳ (by linarith:(1:ℝ)≤2/A)]
  have db:0≤(A*(Q:ℝ)+1)*((Q:ℝ)+(1/A)*(Real.log (2/A)+2)):=by positivity
  nlinarith
lemma d4(z:ℝ)(zn:0≤z)(GE:z≤1/4)(k:ℕ)(hk:1≤k):|Real.log (1+z)-∑j∈Â 1 k,(-1:ℝ)^(j-1)*z^j/(j:ℝ)|≤z^(k+1):=by
 have pD:∀t∈bH (0:ℝ) z,Œ (fun x=>Real.log (1+x)-∑j∈Â 1 k,(-1:ℝ)^(j-1)*x^j/(j:ℝ)) ((-t)^k/(1+t)) t:=by
  intro t ht;rw[aV zn]at ht;have Cv:1+t≠0:=by linarith[ht.1]
  have dM:Œ (fun x:ℝ=>Real.log (1+x)) (1/(1+t)) t:=by have h1:Œ (fun x:ℝ=>(1:ℝ)+x) 1 t:=(sw t).const_add 1;have h2:=(sz Cv).comp t h1;rw[œ,←ř]at h2;exact h2
  have g3:Œ (fun x:ℝ=>∑j∈Â 1 k,(-1:ℝ)^(j-1)*x^j/(j:ℝ)) (∑j∈Â 1 k,(-t)^(j-1)) t:=by
   have h1:=Mj (u:=Â 1 k) (A:=fun j x=>(-1:ℝ)^(j-1)*x^j/(j:ℝ)) (A':=fun j=>(-t)^(j-1)) fun j hj=>by
    have kl:1≤j:=(Ä.mp hj).1;have Ep:(j:ℝ)≠0:=by positivity
    have hp:=((hasDerivAt_pow j t).const_mul ((-1:ℝ)^(j-1))).div_const (j:ℝ);rw[show(-1:ℝ)^(j-1)*((j:ℝ)*t^(j-1))/(j:ℝ)=(-t)^(j-1)by rw[neg_eq_neg_one_mul,š];field_simp[Ep];ring]at hp;exact hp
   exact h1
  have i5:1/(1+t)-∑j∈Â 1 k,(-t)^(j-1)=(-t)^k/(1+t):=by
   have zT:∑j∈Â 1 k,(-t)^(j-1)=∑j∈Æ k,(-t)^j:=by refine aN (fun j _=>j-1) (fun j hj=>á.2 (by have:=Ä.mp hj;omega)) (fun Mw Ř Mv Ŋ he=>by have:=Ä.mp Ř;have:=Ä.mp Ŋ;omega) (fun j hj=>⟨j+1,Ä.2 ⟨by omega,by have:=á.mp hj;omega⟩,by omega⟩) (fun _ _=>rfl)
   rw[zT];have a7:(1+t)*∑j∈Æ k,(-t)^j=1-(-t)^k:=by have:=OZ (-t) k;linarith[show(-t-1)*∑j∈Æ k,(-t)^j=-((1+t)*∑j∈Æ k,(-t)^j)by ring]
   field_simp[Cv];linarith
  exact i5▸dM.sub g3
 have hint:li (fun t:ℝ=>(-t)^k/(1+t)) Û 0 z:=by
  have us:Ν (fun t:ℝ=>(-t)^k/(1+t)) (ĝ 0 z):=ib (Hy.neg.pow k) (aA.add Hy) fun t ht=>by linarith[ht.1]
  exact us.intervalIntegrable_of_Icc zn
 have EC:=ž pD hint;have Gi:Real.log (1+0)-∑j∈Â 1 k,(-1:ℝ)^(j-1)*(0:ℝ)^j/(j:ℝ)=0:=by rw[eu,ef,er,neg_eq_zero];exact Ϡ fun j hj=>by rw[fI (by have:=(Ä.mp hj).1;omega)];ring
 rw[Gi,es]at EC;rw[←EC];have bL:|∫t in(0:ℝ)..z,(-t)^k/(1+t)|≤∫t in(0:ℝ)..z,t^k:=by
  calc|∫t in(0:ℝ)..z,(-t)^k/(1+t)|=‖∫t in(0:ℝ)..z,(-t)^k/(1+t)‖:=(ť _).symm
  _≤∫t in(0:ℝ)..z,‖(-t)^k/(1+t)‖:=yY zn
  _≤∫t in(0:ℝ)..z,t^k:=by refine y1 zn hint.norm (continuous_pow k|>.intervalIntegrable 0 z) fun t ht=>?_;rw[ť,jY,CS,dB,ĩ ht.1,Ŭ (by linarith[ht.1]:0<1+t)];exact bc (af ht.1 k) (by linarith[ht.1])
 refine bL.trans ?_;rw[integral_pow,fI (by omega),es];exact bc (af zn (k+1)) (by exact_mod_cast(by omega:1≤k+1))
lemma cb{ι:Type*}(S:Ĉ ι)(w a:ι→ℝ)(hw:∀i∈S,0≤w i)(ha:∀i∈S,0≤a i)(m:ℕ)(hm:1≤ m):(∑i∈S,w i*a i)^m≤(∑i∈S,w i)^(m-1)*∑i∈S,w i*(a i)^m:=by
 by_cases hW:∑i∈S,w i=0
 ·have MM:∀i∈S,w i=0:=(Finset.sum_eq_zero_iff_of_nonneg hw).1 hW;have t5:∑i∈S,w i*a i=0:=Ϡ fun i hi=>by rw[MM i hi,lW]
  rw[t5,fI (by omega),hW];exact ag (by positivity) (ā fun i hi=>ag (hw i hi) (af (ha i hi) m))
 ·have kU:0<∑i∈S,w i:=KK (ā hw) (Ne.symm hW);have fc:=(O3 m).map_sum_le (t:=S) (w:=fun i=>w i/∑j∈S,w j) (p:=a) (fun i hi=>d8 (hw i hi) kU.le) (by rw[←Ξ,div_self kU.ne']) (fun i hi=>ha i hi);simp only[Υ]at fc;have h1:∑i∈S,w i/(∑j∈S,w j)*a i=(∑i∈S,w i*a i)/(∑j∈S,w j):=by rw[Ξ];refine Å rfl fun i _=>by ring
  have h2:∑i∈S,w i/(∑j∈S,w j)*(a i)^m=(∑i∈S,w i*(a i)^m)/(∑j∈S,w j):=by rw[Ξ];refine Å rfl fun i _=>by ring
  rw[h1,h2,ee,ĵ (Ş kU m) kU]at fc;have ϵ:(∑j∈S,w j)^m=(∑j∈S,w j)^(m-1)*(∑j∈S,w j):=by rw[←b1,Į hm]
  rw[ϵ]at fc;have h3:(∑i∈S,w i*a i)^m*(∑j∈S,w j)≤((∑j∈S,w j)^(m-1)*∑i∈S,w i*(a i)^m)*(∑j∈S,w j):=by linarith
  exact le_of_mul_le_mul_right h3 kU
def ı(t:ℝ):ℂ:=Ë (2*Ê*À*(t:ℂ))
lemma k9(a b:ℝ):ı (a+b)=ı a*ı b:=by simp only[ı,d',dx,ę]
lemma p6(a:ℝ):ı (-a)=Ŕ ℂ (ı a):=by simp only[ı,b_,CO,←κ];congr 1;simp[Gq,ġ]
lemma k8{ι:Type*}(S:Ĉ ι)(f:ι→ℝ):ı (∑i∈S,f i)=∏i∈S,ı (f i):=by induction S using ϓ with|empty=>simp[ı]|insert a s ha ih=>rw[Ċ ha,ś ha,k9,ih]
lemma co(s k P:ℕ)(γ:ä k→ℝ):let Ϩ:=õ (fun _:ä s=>Â 1 P);let Λ:=õ (fun j:ä k=>Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)));let φ:(ä s→ℕ)→(ä k→ℤ):=fun y j=>∑i:ä s,((y i)^(j.1+1):ℤ);let r:(ä k→ℤ)→ℕ:=fun l=>((Ϩ×ˢϨ).filter (fun yz=>φ yz.1-φ yz.2=l)).card;((‖∑y∈Â 1 P,ı (∑j:ä k,γ j*(y:ℝ)^(j.1+1))‖^(2*s):ℝ):ℂ)=∑l∈Λ,(r l:ℂ)*ı (∑j:ä k,γ j*(l j:ℝ)):=by
 intro Ϩ Λ φ r;set S:ℂ:=∑y∈Â 1 P,ı (∑j:ä k,γ j*(y:ℝ)^(j.1+1));have h1:((‖S‖^(2*s):ℝ):ℂ)=(S^s)*(Ŕ ℂ S)^s:=by
  have Iz:((‖S‖^2:ℝ):ℂ)=S*Ŕ ℂ S:=by rw[aL,ũ,Ś]
  rw[aC,Ś,Iz,š]
 rw[h1];have LA:S^s=∑y∈Ϩ,ı (∑j:ä k,γ j*((φ y j:ℤ):ℝ)):=by
  have ϵ:S^s=∏_i:ä s,∑y∈Â 1 P,ı (∑j:ä k,γ j*(y:ℝ)^(j.1+1)):=by simp[S,Ι]
  have vO:∏_i:ä s,(∑y∈Â 1 P,ı (∑j:ä k,γ j*(y:ℝ)^(j.1+1)))=∑y∈Ϩ,∏i:ä s,ı (∑j:ä k,γ j*((y i:ℕ):ℝ)^(j.1+1)):=bp (fun _:ä s=>Â 1 P) (fun _ y=>ı (∑j:ä k,γ j*(y:ℝ)^(j.1+1)));rw[ϵ,vO];refine Å rfl fun y _=>?_;rw[←k8];congr 1;simp only[φ,Gy,qh,gc,Ï];rw[ÿ]
 have JQ:(Ŕ ℂ S)^s=∑z∈Ϩ,ı (-(∑j:ä k,γ j*((φ z j:ℤ):ℝ))):=by rw[←O0,LA,bN];refine Å rfl fun z _=>(p6 _).symm
 rw[LA,JQ,eh,←ϴ];have d6:∀yz∈Ϩ×ˢϨ,φ yz.1-φ yz.2∈Λ:=by
  intro yz mG;simp only[Õ,Ϩ,Ģ,Ä]at mG;simp only[Λ,Ģ,Ä,gW];intro j;have Nn:φ yz.1 j≤(s*P^(j.1+1):ℤ):=by
   have h1:φ yz.1 j≤∑_i:ä s,((P^(j.1+1):ℕ):ℤ):=È fun i _=>by exact_mod_cast Ϛ (mG.1 i).2 _
   simpa using h1
  have Jh:0≤φ yz.1 j:=ā fun i _=>by positivity
  have Nm:φ yz.2 j≤(s*P^(j.1+1):ℤ):=by
   have h1:φ yz.2 j≤∑_i:ä s,((P^(j.1+1):ℕ):ℤ):=È fun i _=>by exact_mod_cast Ϛ (mG.2 i).2 _
   simpa using h1
  have Jg:0≤φ yz.2 j:=ā fun i _=>by positivity
  omega
 rw[←ŝ d6];refine Å rfl fun l _=>?_;have bR:∀yz∈(Ϩ×ˢϨ).filter (fun yz=>φ yz.1-φ yz.2=l),ı (∑j:ä k,γ j*((φ yz.1 j:ℤ):ℝ))*ı (-(∑j:ä k,γ j*((φ yz.2 j:ℤ):ℝ)))=ı (∑j:ä k,γ j*(l j:ℝ)):=by
  intro yz mG;have hl:φ yz.1-φ yz.2=l:=(Á.mp mG).2;rw[←k9];congr 1;rw[←fJ,←Ę];refine Å rfl fun j _=>?_;have hj:φ yz.1 j-φ yz.2 j=l j:=ϊ hl j;have Ny:((φ yz.1 j:ℤ):ℝ)-((φ yz.2 j:ℤ):ℝ)=(l j:ℝ):=by exact_mod_cast hj
  rw[←bj,Ny]
 rw[Å rfl bR,ù,Ħ]
lemma dY(s k P:ℕ)(l:ä k→ℤ):let Ϩ:=õ (fun _:ä s=>Â 1 P);let φ:(ä s→ℕ)→(ä k→ℤ):=fun y j=>∑i:ä s,((y i)^(j.1+1):ℤ);let r:(ä k→ℤ)→ℕ:=fun l=>((Ϩ×ˢϨ).filter (fun yz=>φ yz.1-φ yz.2=l)).card;let J:=((Ϩ×ˢϨ).filter (fun xy=>∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j)).card;(r l:ℝ)≤(J:ℝ):=by
 intro Ϩ φ r J;set V:=Ϩ.image φ;let c:(ä k→ℤ)→ℝ:=fun a=>((Ϩ.filter (fun y=>φ y=a)).card:ℝ);have FE:(J:ℝ)=∑a∈V,(c a)^2:=by
  have nY:(Ϩ×ˢϨ).filter (fun xy=>∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j)=(Ϩ×ˢϨ).filter (fun xy=>φ xy.1=φ xy.2):=by
   ext xy;simp only[Á];constructor;·rintro⟨ea,h⟩;refine⟨ea,funext fun j=>?_⟩;have:=h (j.1+1) (Ä.2 ⟨by omega,by omega⟩);simp only[φ];exact_mod_cast this
   ·rintro⟨ea,h⟩;refine⟨ea,fun j hj=>?_⟩;have h1:=ϊ h ⟨j-1,by have:=Ä.mp hj;omega⟩;simp only[φ,Į (Ä.mp hj).1]at h1;exact_mod_cast h1
  rw[show(J:ℝ)=(((Ϩ×ˢϨ).filter (fun xy=>φ xy.1=φ xy.2)).card:ℝ)by simp only[J,nY]];have ϥ:((Ϩ×ˢϨ).filter (fun xy=>φ xy.1=φ xy.2)).card=∑a∈V,(Ϩ.filter (fun y=>φ y=a)).card*(Ϩ.filter (fun y=>φ y=a)).card:=by
   have h1:∑a∈V,((Ϩ×ˢϨ).filter (fun xy=>φ xy.1=φ xy.2∧φ xy.1=a)).card=((Ϩ×ˢϨ).filter (fun xy=>φ xy.1=φ xy.2)).card:=by
    rw[←ϔ]
    ·congr 1;ext xy;simp only[ð,Á,Õ,V,Ö];constructor;·rintro⟨a,_,ea,h1,_⟩;exact⟨ea,h1⟩
     ·rintro⟨ea,h1⟩;exact⟨φ xy.1,⟨xy.1,ea.1,rfl⟩,ea,h1,rfl⟩
    ·intro f9 _ jA _ ϯ;show Ϯ _ _;rw[į];intro xy h1 h2;simp only[Á]at h1 h2;exact ϯ (h1.2.2.symm.trans h2.2.2)
   rw[←h1];refine Å rfl fun a _=>?_;rw[←Ő];congr 1;ext xy;simp only[Á,Õ];exact⟨fun⟨⟨h1,h2⟩,h3,h4⟩=>⟨⟨h1,h4⟩,h2,h3.symm.trans h4⟩,fun⟨⟨h1,h4⟩,h2,h5⟩=>⟨⟨h1,h2⟩,h4.trans h5.symm,h4⟩⟩
  rw[ϥ,qf];refine Å rfl fun a _=>by simp only[c,sq,Ğ]
 have DG:(r l:ℝ)=∑a∈V,c a*c (a-l):=by
  have ϥ:r l=∑a∈V,(Ϩ.filter (fun y=>φ y=a)).card*(Ϩ.filter (fun z=>φ z=a-l)).card:=by
   have h1:∑a∈V,((Ϩ×ˢϨ).filter (fun yz=>φ yz.1-φ yz.2=l∧φ yz.1=a)).card=r l:=by
    rw[←ϔ]
    ·congr 1;ext yz;simp only[ð,Á,Õ,V,Ö];constructor;·rintro⟨a,_,mG,h1,_⟩;exact⟨mG,h1⟩
     ·rintro⟨mG,h1⟩;exact⟨φ yz.1,⟨yz.1,mG.1,rfl⟩,mG,h1,rfl⟩
    ·intro f9 _ jA _ ϯ;show Ϯ _ _;rw[į];intro yz h1 h2;simp only[Á]at h1 h2;exact ϯ (h1.2.2.symm.trans h2.2.2)
   rw[←h1];refine Å rfl fun a _=>?_;rw[←Ő];congr 1;ext yz;simp only[Á,Õ];constructor;·rintro⟨⟨h1,h2⟩,χ,ha⟩;exact⟨⟨h1,ha⟩,⟨h2,by rw[←ha,←χ];abel⟩⟩
   ·rintro⟨⟨h1,ha⟩,⟨h2,hb⟩⟩;exact⟨⟨h1,h2⟩,by rw[ha,hb];abel,ha⟩
  rw[ϥ,qf];refine Å rfl fun a _=>by simp only[c,Ğ]
 have AQ:(∑a∈V,c a*c (a-l))^2≤(∑a∈V,(c a)^2)*(∑a∈V,(c (a-l))^2):=c6 V c (fun a=>c (a-l));have cs:∑a∈V,(c (a-l))^2≤∑a∈V,(c a)^2:=by
  have h1:∑a∈V,(c (a-l))^2=∑b∈V.image (fun a=>a-l),(c b)^2:=(Ĩ (f:=fun b=>(c b)^2) (fun f9 _ jA _ h=>sub_left_inj.1 h)).symm;rw[h1];have h2:∑b∈V.image (fun a=>a-l),(c b)^2=∑b∈(V.image (fun a=>a-l))∩V,(c b)^2:=by
   symm;refine ϒ mx fun b hb dc=>?_;have Lr:c b=0:=by simp only[c,Nat.cast_eq_zero,qk,lu];intro y hy MA;exact dc (sR.2 ⟨hb,Ö.2 ⟨y,hy,MA⟩⟩)
   rw[Lr,fI (by norm_num)]
  rw[h2];exact à lX (fun _ _ _=>ĥ _)
 have fn:(r l:ℝ)^2≤(J:ℝ)^2:=by
  rw[DG,FE];calc(∑a∈V,c a*c (a-l))^2≤(∑a∈V,(c a)^2)*(∑a∈V,(c (a-l))^2):=AQ
  _≤(∑a∈V,(c a)^2)*(∑a∈V,(c a)^2):=Ç cs (ā fun _ _=>ĥ _)
  _=(∑a∈V,(c a)^2)^2:=(sq _).symm
 nlinarith[show(0:ℝ)≤(r l:ℝ)by positivity,show(0:ℝ)≤(J:ℝ)by positivity]
set_option maxHeartbeats 800000 in lemma dv(s k P:ℕ)(hs:1≤ s)(hk:1≤k)(hP:1≤P)(α:ä k→ℝ):let Ϩ:=õ (fun _:ä s=>Â 1 P);let J:=((Ϩ×ˢϨ).filter (fun xy=>∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j)).card;‖∑x∈Â 1 P,∑y∈Â 1 P,ı (∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1))‖^(4*s^2)≤(P:ℝ)^(8*s^2-4*s)*(J:ℝ)^2*∏j:ä k,∑μ∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ą (s*P^(j.1+1)) (α j*(μ:ℝ)):=by
 intro Ϩ J;set Λ:=õ (fun j:ä k=>Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)));let φ:(ä s→ℕ)→(ä k→ℤ):=fun y j=>∑i:ä s,((y i)^(j.1+1):ℤ);let r:(ä k→ℤ)→ℕ:=fun l=>((Ϩ×ˢϨ).filter (fun yz=>φ yz.1-φ yz.2=l)).card;set W:ℂ:=∑x∈Â 1 P,∑y∈Â 1 P,ı (∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1));have d5:‖W‖^(2*s)≤(P:ℝ)^(2*s-1)*∑x∈Â 1 P,‖∑y∈Â 1 P,ı (∑j:ä k,(α j*(x:ℝ)^(j.1+1))*(y:ℝ)^(j.1+1))‖^(2*s):=by
  have fz:‖W‖≤∑x∈Â 1 P,‖∑y∈Â 1 P,ı (∑j:ä k,(α j*(x:ℝ)^(j.1+1))*(y:ℝ)^(j.1+1))‖:=by refine(ď _ _).trans (È fun x _=>?_);apply g8;congr 1;refine Å rfl fun y _=>by congr 1;refine Å rfl fun j _=>by rw[Ğ,š];ring
  have hh:=cb (Â 1 P) (fun _=>(1:ℝ)) (fun x=>‖∑y∈Â 1 P,ı (∑j:ä k,(α j*(x:ℝ)^(j.1+1))*(y:ℝ)^(j.1+1))‖) (fun _ _=>PX) (fun _ _=>Ć _) (2*s) (by omega);simp only[ù,Ŏ,ş,Ħ,œ,ŀ]at hh;exact(Í (Ć _) fz _).trans hh
 have rI:(∑x∈Â 1 P,‖∑y∈Â 1 P,ı (∑j:ä k,(α j*(x:ℝ)^(j.1+1))*(y:ℝ)^(j.1+1))‖^(2*s))≤∑l∈Λ,(r l:ℝ)*‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖:=by
  have hC:((∑x∈Â 1 P,‖∑y∈Â 1 P,ı (∑j:ä k,(α j*(x:ℝ)^(j.1+1))*(y:ℝ)^(j.1+1))‖^(2*s):ℝ):ℂ)=∑l∈Λ,(r l:ℂ)*∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1)):=by
   rw[ai];calc∑x∈Â 1 P,((‖∑y∈Â 1 P,ı (∑j:ä k,(α j*(x:ℝ)^(j.1+1))*(y:ℝ)^(j.1+1))‖^(2*s):ℝ):ℂ)=∑x∈Â 1 P,∑l∈Λ,(r l:ℂ)*ı (∑j:ä k,(α j*(x:ℝ)^(j.1+1))*(l j:ℝ)):=Å rfl fun x _=>co s k P (fun j=>α j*(x:ℝ)^(j.1+1))
   _=∑l∈Λ,∑x∈Â 1 P,(r l:ℂ)*ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1)):=by rw[ÿ];refine Å rfl fun l _=>Å rfl fun x _=>by congr 2;refine Å rfl fun j _=>by ring
   _=∑l∈Λ,(r l:ℂ)*∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1)):=Å rfl fun l _=>(Ï _ _ _).symm
  have lC:0≤∑x∈Â 1 P,‖∑y∈Â 1 P,ı (∑j:ä k,(α j*(x:ℝ)^(j.1+1))*(y:ℝ)^(j.1+1))‖^(2*s):=ā fun _ _=>by positivity
  rw[←ļ lC,←Ġ,hC];refine(ď _ _).trans (È fun l _=>?_);rw[Đ,ģ]
 have zz:∑l∈Λ,(r l:ℝ)=(P:ℝ)^(2*s):=by
  have d6:∀yz∈Ϩ×ˢϨ,φ yz.1-φ yz.2∈Λ:=by
   intro yz mG;simp only[Õ,Ϩ,Ģ,Ä]at mG;simp only[Λ,Ģ,Ä,gW];intro j;have h1:φ yz.1 j≤(s*P^(j.1+1):ℤ):=by simpa using È (s:=ì) fun i:ä s=>fun _=>(by exact_mod_cast Ϛ (mG.1 i).2 _:((yz.1 i)^(j.1+1):ℤ)≤((P^(j.1+1):ℕ):ℤ))
   have h2:φ yz.2 j≤(s*P^(j.1+1):ℤ):=by simpa using È (s:=ì) fun i:ä s=>fun _=>(by exact_mod_cast Ϛ (mG.2 i).2 _:((yz.2 i)^(j.1+1):ℤ)≤((P^(j.1+1):ℕ):ℤ))
   have h3:0≤φ yz.1 j:=ā fun i _=>by positivity
   have h4:0≤φ yz.2 j:=ā fun i _=>by positivity
   omega
  have ϥ:∑l∈Λ,r l=(Ϩ×ˢϨ).card:=by
   rw[←ϔ];·congr 1;ext yz;simp only[ð,Á];exact⟨fun⟨_,_,mG,_⟩=>mG,fun mG=>⟨φ yz.1-φ yz.2,d6 yz mG,mG,rfl⟩⟩
   ·intro Mt _ Ms _ ϯ;show Ϯ _ _;rw[į];intro yz h1 h2;simp only[Á]at h1 h2;exact ϯ (h1.2.symm.trans h2.2)
  have sb:Ϩ.card=P^s:=by simp[Ϩ,an,Ŏ]
  have pj:(Ϩ×ˢϨ).card=P^(2*s):=by rw[Ő,sb,←eb,vB]
  exact_mod_cast(ϥ.trans pj)
 have zF:(∑l∈Λ,(r l:ℝ)*‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖)^(2*s)≤((P:ℝ)^(2*s))^(2*s-1)*(J:ℝ)*∑l∈Λ,‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖^(2*s):=by have hh:=cb Λ (fun l=>(r l:ℝ)) (fun l=>‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖) (fun _ _=>by positivity) (fun _ _=>Ć _) (2*s) (by omega);rw[zz]at hh;refine hh.trans ?_;rw[ρ];refine Ç ?_ (by positivity);rw[Ï];exact È fun l _=>Ð (dY s k P l) (by positivity)
 have zE:∑l∈Λ,‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖^(2*s)≤(J:ℝ)*∏j:ä k,∑μ∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ą (s*P^(j.1+1)) (α j*(μ:ℝ)):=by
  have hC:((∑l∈Λ,‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖^(2*s):ℝ):ℂ)=∑μ∈Λ,(r μ:ℂ)*∏j:ä k,∑m∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),ı (α j*(μ j:ℝ)*(m:ℝ)):=by
   rw[ai];calc∑l∈Λ,((‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖^(2*s):ℝ):ℂ)=∑l∈Λ,∑μ∈Λ,(r μ:ℂ)*ı (∑j:ä k,(α j*(l j:ℝ))*(μ j:ℝ)):=Å rfl fun l _=>co s k P (fun j=>α j*(l j:ℝ))
   _=∑μ∈Λ,(r μ:ℂ)*∑l∈Λ,∏j:ä k,ı (α j*(μ j:ℝ)*(l j:ℝ)):=by rw[ÿ];refine Å rfl fun μ _=>?_;rw[Ï];refine Å rfl fun l _=>?_;congr 1;rw[←k8];congr 1;refine Å rfl fun j _=>by ring
   _=∑μ∈Λ,(r μ:ℂ)*∏j:ä k,∑m∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),ı (α j*(μ j:ℝ)*(m:ℝ)):=by refine Å rfl fun μ _=>by congr 1;symm;exact bp (fun j:ä k=>Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1))) (fun j m=>ı (α j*(μ j:ℝ)*(m:ℝ)))
  have lC:0≤∑l∈Λ,‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖^(2*s):=ā fun _ _=>by positivity
  rw[←ļ lC,←Ġ,hC];calc
  ‖∑μ∈Λ,(r μ:ℂ)*∏j:ä k,∑m∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),ı (α j*(μ j:ℝ)*(m:ℝ))‖≤∑μ∈Λ,(J:ℝ)*∏j:ä k,Ą (s*P^(j.1+1)) (α j*(μ j:ℝ)):=by
   refine(ď _ _).trans (È fun μ _=>?_);rw[Đ,ģ,norm_prod];refine Ė (dY s k P μ) (ŏ (fun _ _=>Ć _) fun j _=>?_) (Ψ fun _ _=>Ć _) (by positivity);have Ϙ:∑m∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),ı (α j*(μ j:ℝ)*(m:ℝ))=∑m∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ë (2*Ê*À*((α j*(μ j:ℝ):ℝ):ℂ)*(m:ℂ)):=Å rfl fun m _=>by simp only[ı];congr 1;push_cast;ring
   rw[Ϙ];exact eV (s*P^(j.1+1)) (α j*(μ j:ℝ))
  _=(J:ℝ)*∑μ∈Λ,∏j:ä k,Ą (s*P^(j.1+1)) (α j*(μ j:ℝ)):=(Ï _ _ _).symm
  _=(J:ℝ)*∏j:ä k,∑μ∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ą (s*P^(j.1+1)) (α j*(μ:ℝ)):=by congr 1;symm;exact bp (fun j:ä k=>Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1))) (fun j μ=>Ą (s*P^(j.1+1)) (α j*(μ:ℝ)))
 have AY:‖W‖^(2*s)≤(P:ℝ)^(2*s-1)*∑l∈Λ,(r l:ℝ)*‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖:=d5.trans (Ç rI (by positivity));have ϵ:4*s^2=(2*s)*(2*s):=by ring
 rw[ϵ,aC];calc(‖W‖^(2*s))^(2*s)≤((P:ℝ)^(2*s-1)*∑l∈Λ,(r l:ℝ)*‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖)^(2*s):=Í (by positivity) AY (2*s)
 _=((P:ℝ)^(2*s-1))^(2*s)*(∑l∈Λ,(r l:ℝ)*‖∑x∈Â 1 P,ı (∑j:ä k,(α j*(l j:ℝ))*(x:ℝ)^(j.1+1))‖)^(2*s):=š _ _ _
 _≤((P:ℝ)^(2*s-1))^(2*s)*(((P:ℝ)^(2*s))^(2*s-1)*(J:ℝ)*((J:ℝ)*∏j:ä k,∑μ∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ą (s*P^(j.1+1)) (α j*(μ:ℝ)))):=Ç (zF.trans (Ç zE (by positivity))) (by positivity)
 _=(P:ℝ)^(8*s^2-4*s)*(J:ℝ)^2*∏j:ä k,∑μ∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ą (s*P^(j.1+1)) (α j*(μ:ℝ)):=by
  rw[←aC,←aC];have cS:(2*s-1)*(2*s)+(2*s)*(2*s-1)=8*s^2-4*s:=by zify[show 1≤2*s by omega,show 4*s≤8*s^2 by nlinarith];ring
  have q6:(P:ℝ)^((2*s-1)*(2*s))*((P:ℝ)^((2*s)*(2*s-1))*(J:ℝ)*((J:ℝ)*∏j:ä k,∑μ∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ą (s*P^(j.1+1)) (α j*(μ:ℝ))))=((P:ℝ)^((2*s-1)*(2*s))*(P:ℝ)^((2*s)*(2*s-1)))*(J:ℝ)^2*∏j:ä k,∑μ∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ą (s*P^(j.1+1)) (α j*(μ:ℝ)):=by ring
  rw[q6,←eb,cS]
lemma je(Q:ℕ)(θ:ℝ):Ą Q (-θ)=Ą Q θ:=by
 have q3:|-θ-(Χ (-θ):ℝ)|=|θ-(Χ θ:ℝ)|:=by
  have h1:|-θ-(Χ (-θ):ℝ)|≤1/2:=cN (-θ);have h2:|θ-(Χ θ:ℝ)|≤1/2:=cN θ;by_cases ψ:Χ (-θ)=-Χ θ;·rw[ψ];push_cast;rw[show-θ- -(Χ θ:ℝ)=-(θ-(Χ θ:ℝ))by ring,dB]
  ·have Jh:(1:ℝ)≤|(Χ (-θ):ℝ)+(Χ θ:ℝ)|:=by
    have ϯ:Χ (-θ)+Χ θ≠0:=by omega
    have kr:(1:ℤ)≤|Χ (-θ)+Χ θ|:=Cr ϯ;exact_mod_cast kr
   have fz:|(Χ (-θ):ℝ)+(Χ θ:ℝ)|≤|-θ-(Χ (-θ):ℝ)|+|θ-(Χ θ:ℝ)|:=by
    have:(Χ (-θ):ℝ)+(Χ θ:ℝ)=-((-θ-(Χ (-θ):ℝ))+(θ-(Χ θ:ℝ))):=by ring
    rw[this,dB];exact lg _ _
   linarith
 unfold Ą;have nV:-θ-(Χ (-θ):ℝ)=0↔θ-(Χ θ:ℝ)=0:=by rw[←x_ (a:=-θ-(Χ (-θ):ℝ)),q3,x_]
 by_cases ha:-θ-(Χ (-θ):ℝ)=0;·rw[Η ha,Η (nV.1 ha)]
 ·rw[Ŧ ha,Ŧ (mt nV.2 ha),q3]
lemma eR(τ:ℝ)(N M d:ℕ)(hN:1≤N)(od:N≤M):‖(∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ)))-(∑n∈Î N M,((n+d:ℕ):ℂ)^(-À*(τ:ℂ)))‖≤2*(d:ℝ):=by
 have tP:∀n:ℕ,1≤n→‖(n:ℂ)^(-À*(τ:ℂ))‖=1:=fun n hn=>by
  have Ň:(0:ℝ)<(n:ℝ):=by positivity
  rw[show(n:ℂ)=((n:ℝ):ℂ)from rfl,ē Ň];simp
 have cM:∑n∈Î N M,((n+d:ℕ):ℂ)^(-À*(τ:ℂ))=∑m∈Î (N+d) (M+d),(m:ℂ)^(-À*(τ:ℂ)):=by refine aN (fun n _=>n+d) (fun n hn=>ğ.2 ⟨by have:=(ğ.mp hn).1;omega,by have:=(ğ.mp hn).2;omega⟩) (fun lw _ lv _ h=>by omega) (fun m hm=>⟨m-d,ğ.2 ⟨by have:=ğ.mp hm;omega,by have:=ğ.mp hm;omega⟩,by have:=ğ.mp hm;omega⟩) (fun _ _=>rfl)
 rw[cM];set A:=Î N M;set B:=Î (N+d) (M+d);have aO:(∑n∈A,(n:ℂ)^(-À*(τ:ℂ)))-(∑m∈B,(m:ℂ)^(-À*(τ:ℂ)))=(∑n∈A\B,(n:ℂ)^(-À*(τ:ℂ)))-(∑m∈B\A,(m:ℂ)^(-À*(τ:ℂ))):=by
  have hA:∑n∈A,(n:ℂ)^(-À*(τ:ℂ))=(∑n∈A\B,(n:ℂ)^(-À*(τ:ℂ)))+(∑n∈A∩B,(n:ℂ)^(-À*(τ:ℂ))):=by rw[←υ (ll A B),mw]
  have hB:∑m∈B,(m:ℂ)^(-À*(τ:ℂ))=(∑m∈B\A,(m:ℂ)^(-À*(τ:ℂ)))+(∑m∈A∩B,(m:ℂ)^(-À*(τ:ℂ))):=by rw[←υ ((ll B A).mono_right (by rw[sH])),sH A B,mw]
  rw[hA,hB];ring
 rw[aO];have Ds:A\B⊆Î N (N+d):=by intro n hn;simp only[A,B,Ϣ,ğ]at hn⊢;omega
 have Dr:B\A⊆Î M (M+d):=by intro m hm;simp only[A,B,Ϣ,ğ]at hm⊢;omega
 have h1:‖∑n∈A\B,(n:ℂ)^(-À*(τ:ℂ))‖≤(d:ℝ):=by
  calc _≤∑n∈A\B,‖(n:ℂ)^(-À*(τ:ℂ))‖:=ď _ _
  _=((A\B).card:ℝ):=by rw[Å rfl fun n hn=>tP n (by have:=(ğ.mp (Ϣ.mp hn).1).1;omega)];simp
  _≤((Î N (N+d)).card:ℝ):=by exact_mod_cast ą Ds
  _=(d:ℝ):=by rw[bT,oY]
 have h2:‖∑m∈B\A,(m:ℂ)^(-À*(τ:ℂ))‖≤(d:ℝ):=by
  calc _≤∑m∈B\A,‖(m:ℂ)^(-À*(τ:ℂ))‖:=ď _ _
  _=((B\A).card:ℝ):=by rw[Å rfl fun m hm=>tP m (by have:=(ğ.mp (Ϣ.mp hm).1).1;omega)];simp
  _≤((Î M (M+d)).card:ℝ):=by exact_mod_cast ą Dr
  _=(d:ℝ):=by rw[bT,oY]
 exact(ŧ _ _).trans (by linarith)
set_option maxHeartbeats 1600000 in lemma cI(τ:ℝ)(N n k P:ℕ)(mD:3≤τ)(hN:2≤N)(iU:N<n)(fS:n≤2*N)(nT:10^6*(Real.log τ/Real.log (N:ℝ))^2<Real.log (N:ℝ))(yy:3/2≤Real.log τ/Real.log (N:ℝ))(t6:k=⌊4*(Real.log τ/Real.log (N:ℝ))⌋₊+4)(uO:P=⌊(N:ℝ)^(1/4:ℝ)⌋₊):let s:ℕ:=13*k^2;let α:ä k→ℝ:=fun j=>(-1:ℝ)^j.1*(-τ)/(2*Ê*((j.1+1:ℕ):ℝ)*(n:ℝ)^(j.1+1));(∏j:ä k,∑μ∈Â (-((s*P^(j.1+1):ℕ):ℤ)) ((s*P^(j.1+1):ℕ):ℤ),Ą (s*P^(j.1+1)) (α j*(μ:ℝ)))≤(100*(s:ℝ))^(2*k)*(P:ℝ)^(k*(k+1))*(P:ℝ)^(-(k:ℝ)^2/40000):=by
 intro s α;set r:=Real.log τ/Real.log (N:ℝ);have cc:0<Real.log (N:ℝ):=Ź (by exact_mod_cast(by omega:1<N));have Cy:2*10^6<Real.log (N:ℝ):=by nlinarith
 have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
 have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
 have ob:(P:ℝ)≤(N:ℝ)^(1/4:ℝ):=uO▸þ (by positivity);have kq:(1000:ℝ)≤(N:ℝ)^(1/4:ℝ):=by
  rw[ê Ĝ];have h1:(10:ℝ)≤Real.log (N:ℝ)*(1/4):=by linarith
  have h2:(1000:ℝ)≤Ã 10:=by
   have:(2:ℝ)≤Ã 1:=by linarith[å (1:ℝ)]
   have vn:Ã 10=(Ã 1)^10:=by rw[←ĕ];norm_num
   rw[vn];calc(1000:ℝ)≤2^10:=by norm_num
   _≤(Ã 1)^10:=Í (by norm_num) this 10
  exact h2.trans (ï.2 h1)
 have kZ:(N:ℝ)^(1/4:ℝ)/2≤(P:ℝ):=by have:=ö ((N:ℝ)^(1/4:ℝ));rw[←uO]at this;linarith
 have ϖ:(0:ℝ)<(P:ℝ):=by linarith
 have it:1≤P:=by
  have:(1:ℝ)≤(P:ℝ):=by linarith
  exact_mod_cast this
 have kk:10≤k:=by have h1:6≤⌊4*r⌋₊:=cW (by norm_num;linarith);omega
 have kN:(k:ℝ)≤4*r+4:=by rw[t6];push_cast;linarith[þ (by linarith:0≤4*r)]
 have El:4*r+3≤(k:ℝ):=by rw[t6];push_cast;linarith[ö (4*r)]
 let S:ä k→ℝ:=fun j=>∑μ∈Â (-((s*P^(j.1+1):ℕ):ℤ)) ((s*P^(j.1+1):ℕ):ℤ),Ą (s*P^(j.1+1)) (α j*(μ:ℝ));have oa:∀j:ä k,0≤S j:=fun j=>ā fun _ _=>di _ _;have ra:∀j:ä k,S j≤9*(s:ℝ)^2*(P:ℝ)^(2*(j.1+1)):=fun j=>by
  set Q:=s*P^(j.1+1);have Bo:(1:ℝ)≤(Q:ℝ):=by have:1≤Q:=a4 (by simp only[s];positivity) (Ş it _);exact_mod_cast this
  calc S j≤∑PS∈Â (-(Q:ℤ)) (Q:ℤ),(2*(Q:ℝ)+1):=È fun _ _=>cP Q _
  _=(2*(Q:ℝ)+1)^2:=by
   rw[ù,Ħ,gI];have h1:(((Q:ℤ)+1- -(Q:ℤ)).toNat:ℤ)=2*(Q:ℤ)+1:=by omega
   have h2:(((Q:ℤ)+1- -(Q:ℤ)).toNat:ℝ)=2*(Q:ℝ)+1:=by
    have:(((Q:ℤ)+1- -(Q:ℤ)).toNat:ℝ)=((2*(Q:ℤ)+1:ℤ):ℝ):=by exact_mod_cast h1
    rw[this];push_cast;ring
   rw[h2,sq]
  _≤(3*(Q:ℝ))^2:=Í (by positivity) (by linarith) 2
  _=9*(s:ℝ)^2*(P:ℝ)^(2*(j.1+1)):=by simp only[Q,Ğ,a9];ring
 have wu:(∏j:ä k,(P:ℝ)^(2*(j.1+1)))=(P:ℝ)^(k*(k+1)):=by
  rw[Finset.prod_pow_eq_pow_sum];congr 1;have g3:∑j:ä k,(2*(j.1+1))=k*(k+1):=by
   have h1:∑j:ä k,(j.1+1)=∑j∈Æ k,(j+1):=by rw[lk];refine Å rfl fun i hi=>by rw[aD (á.1 hi)]
   have h2:∀m:ℕ,2*∑j∈Æ m,(j+1)=m*(m+1):=by intro m;induction m with|zero=>simp|succ m ih=>rw[Ā,dx,ih];ring
   rw[←Ï,h1,h2 k]
  exact g3
 have rb:∀(j:ä k)(e:ℝ),r+1/4≤((j.1+1:ℕ):ℝ)→((j.1+1:ℕ):ℝ)≤2*r→e≤((j.1+1:ℕ):ℝ)-r→e≤((j.1+1:ℕ):ℝ)/4-1/32→e≤r-((j.1+1:ℕ):ℝ)/2-1/32→S j≤(100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))*(N:ℝ)^(-e):=by
  intro j e Le Lf G8 nm vT;set d:ℕ:=j.1+1;set Q:=s*P^d;have oN:(1:ℝ)≤(d:ℝ):=by exact_mod_cast(by omega:1≤d)
  have Bo:1≤Q:=a4 (by simp only[s];nlinarith[kk]) (Ş it _);have Bl:(0:ℝ)<(Q:ℝ):=by positivity
  set A:=τ/(2*Ê*(d:ℝ)*(n:ℝ)^d);have ay:0<A:=by positivity
  have vf:|α j|=A:=by simp only[α,A,d,jY,gf,CS,dB,O6,oP,ŀ,Ŭ (by linarith:0<τ),Ŭ (by positivity:(0:ℝ)<2*Ê*((j.1+1:ℕ):ℝ)*(n:ℝ)^(j.1+1))]
  have Fn:S j=∑μ∈Â (-(Q:ℤ)) (Q:ℤ),Ą Q (A*(μ:ℝ)):=by
   refine Å rfl fun μ _=>?_;rcases dz 0 (α j)with h0|h0;·rw[←vf,ĩ h0]
   ·rw[←vf,fN h0,CM,je]
  have mC:τ=(N:ℝ)^r:=by
   rw[ê Ĝ];have:Real.log (N:ℝ)*r=Real.log τ:=by simp only[r];field_simp[cc.ne']
   rw[this,ō (by linarith)]
  have rm:A≤(N:ℝ)^(-((d:ℝ)-r)):=by
   have h1:(N:ℝ)^d≤(n:ℝ)^d:=Í Ĝ.le (by exact_mod_cast iU.le) d;have h2:(1:ℝ)≤2*Ê*(d:ℝ):=by nlinarith[dl]
   calc A=τ/(2*Ê*(d:ℝ)*(n:ℝ)^d):=rfl
   _≤τ/(1*(N:ℝ)^d):=ë (by linarith) (by positivity) (Ė h2 h1 (by positivity) (by positivity))
   _=(N:ℝ)^r/(N:ℝ)^(d:ℝ):=by rw[ŀ,mC,Ñ]
   _=(N:ℝ)^(-((d:ℝ)-r)):=by rw[←ba Ĝ];congr 1;ring
  have p3:A≤1/2:=by refine rm.trans ?_;have h1:(N:ℝ)^(-((d:ℝ)-r))≤(N:ℝ)^(-(1/4:ℝ)):=Ì (by exact_mod_cast(by omega:1≤N)) (by linarith);refine h1.trans ?_;rw[Ŝ Ĝ.le,←ř];exact(ĵ (by positivity) (by norm_num)).2 (by linarith)
  have ou:(N:ℝ)^(-((d:ℝ)-r))/(2*Ê*(d:ℝ)*(2:ℝ)^d)≤A:=by
   have tR:(n:ℝ)^d≤(2:ℝ)^d*(N:ℝ)^d:=by rw[←š];exact Í Ň.le (by exact_mod_cast fS) d
   have mZ:2*Ê*(d:ℝ)*(n:ℝ)^d≤(2*Ê*(d:ℝ)*(2:ℝ)^d)*(N:ℝ)^d:=by have:=Ç tR (by positivity:(0:ℝ)≤2*Ê*(d:ℝ));linarith
   calc(N:ℝ)^(-((d:ℝ)-r))/(2*Ê*(d:ℝ)*(2:ℝ)^d)=(N:ℝ)^r/((2*Ê*(d:ℝ)*(2:ℝ)^d)*(N:ℝ)^d):=by rw[show-((d:ℝ)-r)=r-(d:ℝ)by ring,ba Ĝ,Ñ,div_div,ġ ((N:ℝ)^d)]
   _=τ/((2*Ê*(d:ℝ)*(2:ℝ)^d)*(N:ℝ)^d):=by rw[mC]
   _≤τ/(2*Ê*(d:ℝ)*(n:ℝ)^d):=ë (by linarith) (by positivity) mZ
  set k':=Real.log (2/A)+2;have BF:0≤k':=by
   have:(1:ℝ)≤2/A:=by rw[fL ay];linarith
   have:=ϳ this;linarith
  have J4:k'≤4*(d:ℝ)*Real.log (N:ℝ):=by
   have Hu:2/A≤(N:ℝ)^(2*(d:ℝ)):=by
    have h1:2/A≤2*(2*Ê*(d:ℝ)*(2:ℝ)^d)*(N:ℝ)^((d:ℝ)-r):=by
     rw[Č ay];have wY:=Ð ou (by positivity:(0:ℝ)≤2*Ê*(d:ℝ)*(2:ℝ)^d);rw[CQ _ (by positivity)]at wY;have dH:(N:ℝ)^(-((d:ℝ)-r))*(N:ℝ)^((d:ℝ)-r)=1:=by rw[←æ Ĝ];simp
     have a7:=Ð wY (by positivity:(0:ℝ)≤2*(N:ℝ)^((d:ℝ)-r));calc(2:ℝ)=2*((N:ℝ)^(-((d:ℝ)-r))*(N:ℝ)^((d:ℝ)-r)):=by rw[dH,œ]
     _=(N:ℝ)^(-((d:ℝ)-r))*(2*(N:ℝ)^((d:ℝ)-r)):=by ring
     _≤(A*(2*Ê*(d:ℝ)*(2:ℝ)^d))*(2*(N:ℝ)^((d:ℝ)-r)):=a7
     _=2*(2*Ê*(d:ℝ)*(2:ℝ)^d)*(N:ℝ)^((d:ℝ)-r)*A:=by ring
    have h2:2*(2*Ê*(d:ℝ)*(2:ℝ)^d)≤(N:ℝ)^(d:ℝ):=by
     have xX:(16:ℝ)≤(N:ℝ):=by
      have PR:(1000:ℝ)^4≤((N:ℝ)^(1/4:ℝ))^4:=Í (by norm_num) kq 4;have ϵ:((N:ℝ)^(1/4:ℝ))^4=(N:ℝ):=by rw[←Ñ,←û Ĝ.le];norm_num
      linarith
     have KA:2*(2*Ê*(d:ℝ)*(2:ℝ)^d)≤(16:ℝ)^d:=by
      have vO:4*Ê≤16:=by linarith[gH]
      have q5:(d:ℝ)≤(2:ℝ)^d:=by have:d<2^d:=Nat.lt_two_pow_self;exact_mod_cast this.le
      have B_:(16:ℝ)^d=(4:ℝ)^d*(4:ℝ)^d:=by rw[←š];norm_num
      have OH:(16:ℝ)*(2:ℝ)^d*(2:ℝ)^d≤(16:ℝ)^d:=by
       have h4:(4:ℝ)^d=(2:ℝ)^d*(2:ℝ)^d:=by rw[←š];norm_num
       have Kq:(16:ℝ)≤(4:ℝ)^d:=by
        have Jx:2≤d:=by
         have:(7/4:ℝ)≤(d:ℝ):=by linarith
         exact_mod_cast(by linarith:(1:ℝ)<(d:ℝ))
        calc(16:ℝ)=(4:ℝ)^2:=by norm_num
        _≤(4:ℝ)^d:=Ķ (by norm_num) Jx
       rw[B_,ρ,←h4];exact Ð Kq (by positivity)
      calc 2*(2*Ê*(d:ℝ)*(2:ℝ)^d)=(4*Ê)*(d:ℝ)*(2:ℝ)^d:=by ring
      _≤16*(2:ℝ)^d*(2:ℝ)^d:=by gcongr
      _≤(16:ℝ)^d:=OH
     calc 2*(2*Ê*(d:ℝ)*(2:ℝ)^d)≤(16:ℝ)^d:=KA
     _≤(N:ℝ)^d:=Í (by norm_num) xX d
     _=(N:ℝ)^(d:ℝ):=(Ñ (N:ℝ) d).symm
    calc 2/A≤2*(2*Ê*(d:ℝ)*(2:ℝ)^d)*(N:ℝ)^((d:ℝ)-r):=h1
    _≤(N:ℝ)^(d:ℝ)*(N:ℝ)^(d:ℝ):=by refine Ė h2 ?_ (by positivity) (by positivity);exact Ì (by exact_mod_cast(by omega:1≤N)) (by linarith)
    _=(N:ℝ)^(2*(d:ℝ)):=by rw[←æ Ĝ];congr 1;ring
   have dM:=ç (by positivity) Hu;rw[bb Ĝ]at dM;nlinarith
  have ik:(k'+1)*(2*Ê*(d:ℝ)*(8:ℝ)^d)≤(N:ℝ)^(1/32:ℝ):=by
   have kJ:Real.log ((k'+1)*(2*Ê*(d:ℝ)*(8:ℝ)^d))≤(1/32:ℝ)*Real.log (N:ℝ):=by
    have h1:k'+1≤5*(d:ℝ)*Real.log (N:ℝ):=by nlinarith
    have h2:2*Ê*(d:ℝ)*(8:ℝ)^d≤Ã (3*(d:ℝ)+4):=by
     have h8:(8:ℝ)^d≤Ã (2.1*(d:ℝ)):=by
      rw[show(8:ℝ)^d=Ã ((d:ℝ)*Real.log 8)by rw[ġ,←ê (by norm_num:(0:ℝ)<8),Ñ]];refine ï.2 ?_;have Lb:Real.log 8≤2.1:=by
       have OC:(8:ℝ)≤Ã 2.1:=by have pd:=ń (by norm_num:(0:ℝ)≤2.1) 7;norm_num[Ā,Ó]at pd;linarith
       exact(cR (by norm_num)).2 OC
      nlinarith
     have F8:2*Ê*(d:ℝ)≤Ã (0.9*(d:ℝ)+4):=by
      have kr:2*Ê*(d:ℝ)≤8*(d:ℝ):=by nlinarith[gH]
      have vV:(8:ℝ)≤Ã 4:=by have:=ń (by norm_num:(0:ℝ)≤4) 3;norm_num[Ā,Ó]at this;linarith
      have PK:(d:ℝ)≤Ã (0.9*(d:ℝ))*2:=by have:=å (0.9*(d:ℝ));linarith
      calc 2*Ê*(d:ℝ)≤8*(d:ℝ):=kr
      _≤16*Ã (0.9*(d:ℝ)):=by nlinarith
      _≤Ã 4*Ã (0.9*(d:ℝ)):=by
       have KA:(16:ℝ)≤Ã 4:=by have:=ń (by norm_num:(0:ℝ)≤4) 4;norm_num[Ā,Ó]at this;linarith
       exact Ð KA (by positivity)
      _=Ã (0.9*(d:ℝ)+4):=by rw[←ī];ring_nf
     calc 2*Ê*(d:ℝ)*(8:ℝ)^d≤Ã (0.9*(d:ℝ)+4)*Ã (2.1*(d:ℝ)):=Ė F8 h8 (by positivity) (by positivity)
     _=Ã (3*(d:ℝ)+4):=by rw[←ī];ring_nf
    have h3:5*(d:ℝ)*Real.log (N:ℝ)≤Ã (0.01*Real.log (N:ℝ)+2*(d:ℝ)+3):=by
     have OF:5*(d:ℝ)≤Ã (2*(d:ℝ)+3):=by
      have:=å (2*(d:ℝ)+3);have PP:5*(d:ℝ)≤(2*(d:ℝ)+3)^2/2+(2*(d:ℝ)+3)+1:=by nlinarith
      have pd:=ń (by positivity:(0:ℝ)≤2*(d:ℝ)+3) 3;norm_num[Ā,Ó]at pd;linarith
     have dM:Real.log (N:ℝ)≤Ã (0.01*Real.log (N:ℝ)):=by have pd:=ń (by positivity:(0:ℝ)≤0.01*Real.log (N:ℝ)) 3;norm_num[Ā,Ó]at pd;nlinarith
     calc 5*(d:ℝ)*Real.log (N:ℝ)≤Ã (2*(d:ℝ)+3)*Ã (0.01*Real.log (N:ℝ)):=Ė OF dM (by positivity) (by positivity)
     _=Ã (0.01*Real.log (N:ℝ)+2*(d:ℝ)+3):=by rw[←ī];ring_nf
    have aJ:(k'+1)*(2*Ê*(d:ℝ)*(8:ℝ)^d)≤Ã (0.01*Real.log (N:ℝ)+5*(d:ℝ)+7):=by
     calc _≤(5*(d:ℝ)*Real.log (N:ℝ))*Ã (3*(d:ℝ)+4):=Ė h1 h2 (by positivity) (by positivity)
     _≤Ã (0.01*Real.log (N:ℝ)+2*(d:ℝ)+3)*Ã (3*(d:ℝ)+4):=Ð h3 (by positivity)
     _=Ã (0.01*Real.log (N:ℝ)+5*(d:ℝ)+7):=by rw[←ī];ring_nf
    calc Real.log ((k'+1)*(2*Ê*(d:ℝ)*(8:ℝ)^d))≤Real.log (Ã (0.01*Real.log (N:ℝ)+5*(d:ℝ)+7)):=ç (by positivity) aJ
    _=0.01*Real.log (N:ℝ)+5*(d:ℝ)+7:=ķ _
    _≤(1/32:ℝ)*Real.log (N:ℝ):=by nlinarith
   rw[ê Ĝ,ġ (Real.log (N:ℝ))];exact(cR (by positivity)).1 kJ
  rw[Fn];have LW:=e_ A Q ay p3 Bo;have j8:(A*(Q:ℝ)+1)*((Q:ℝ)+1/A*k')=(Q:ℝ)^2*(A+(k'+1)/(Q:ℝ)+k'/(A*(Q:ℝ)^2)):=by field_simp[ay.ne',Bl.ne'];ring
  have FB:Real.log (2/A)+2=k':=rfl;rw[FB,ρ,j8]at LW;have HZ:A≤(N:ℝ)^(-e):=rm.trans (Ì (by exact_mod_cast(by omega:1≤N)) (by linarith));have yR:(N:ℝ)^((d:ℝ)/4)/(2:ℝ)^d≤(Q:ℝ):=by
   have JW:((N:ℝ)^(1/4:ℝ)/2)^d≤(P:ℝ)^d:=Í (by positivity) kZ d;rw[ee,←Ñ ((N:ℝ)^(1/4:ℝ)),←û Ĝ.le]at JW;have h1:(1/4:ℝ)*(d:ℝ)=(d:ℝ)/4:=by ring
   rw[h1]at JW;have nk:(1:ℝ)≤(s:ℝ):=by exact_mod_cast(show 1≤ s by simp only[s];nlinarith[kk])
   calc(N:ℝ)^((d:ℝ)/4)/(2:ℝ)^d≤(P:ℝ)^d:=JW
   _=1*(P:ℝ)^d:=(ŀ _).symm
   _≤(s:ℝ)*(P:ℝ)^d:=Ð nk (by positivity)
   _=(Q:ℝ):=by simp only[Q,Ğ,a9]
  have zy:(k'+1)/(Q:ℝ)≤(N:ℝ)^(-e):=by
   have Ku:(2:ℝ)^d≤2*Ê*(d:ℝ)*(8:ℝ)^d:=by
    have PN:(2:ℝ)^d≤(8:ℝ)^d:=Í (by norm_num) (by norm_num) d;have OI:(1:ℝ)≤2*Ê*(d:ℝ):=by nlinarith[dl]
    nlinarith[Ş (by norm_num:(0:ℝ)<2) d]
   calc(k'+1)/(Q:ℝ)≤(k'+1)/((N:ℝ)^((d:ℝ)/4)/(2:ℝ)^d):=ë (by positivity) (by positivity) yR
   _=((k'+1)*(2:ℝ)^d)/(N:ℝ)^((d:ℝ)/4):=Cm _ _ _
   _≤(N:ℝ)^(1/32:ℝ)/(N:ℝ)^((d:ℝ)/4):=by refine Ò ?_ (by positivity);exact(Ç Ku (by positivity)).trans ik
   _=(N:ℝ)^((1/32:ℝ)-(d:ℝ)/4):=(ba Ĝ _ _).symm
   _≤(N:ℝ)^(-e):=Ì (by exact_mod_cast(by omega:1≤N)) (by linarith)
  have HY:k'/(A*(Q:ℝ)^2)≤(N:ℝ)^(-e):=by
   have JU:(N:ℝ)^((d:ℝ)/2)/(4:ℝ)^d≤(Q:ℝ)^2:=by
    have fn:=Í (by positivity) yR 2;rw[ee,←Ñ ((N:ℝ)^((d:ℝ)/4)),←û Ĝ.le,←aC,ġ d 2,aC]at fn;norm_num at fn;have h1:(d:ℝ)/4*2=(d:ℝ)/2:=by ring
    rwa[h1]at fn
   have Km:(N:ℝ)^(r-(d:ℝ)/2)/(2*Ê*(d:ℝ)*(8:ℝ)^d)≤A*(Q:ℝ)^2:=by
    have a7:=Ė ou JU (by positivity) (by positivity);have ϵ:(N:ℝ)^(-((d:ℝ)-r))*(N:ℝ)^((d:ℝ)/2)=(N:ℝ)^(r-(d:ℝ)/2):=by rw[←æ Ĝ];congr 1;ring
    have LV:(2:ℝ)^d*(4:ℝ)^d=(8:ℝ)^d:=by rw[←š];norm_num
    calc(N:ℝ)^(r-(d:ℝ)/2)/(2*Ê*(d:ℝ)*(8:ℝ)^d)=((N:ℝ)^(-((d:ℝ)-r))/(2*Ê*(d:ℝ)*(2:ℝ)^d))*((N:ℝ)^((d:ℝ)/2)/(4:ℝ)^d):=by rw[div_mul_div_comm,ϵ,ρ (2*Ê*(d:ℝ)),LV]
    _≤A*(Q:ℝ)^2:=a7
   calc k'/(A*(Q:ℝ)^2)≤k'/((N:ℝ)^(r-(d:ℝ)/2)/(2*Ê*(d:ℝ)*(8:ℝ)^d)):=ë BF (by positivity) Km
   _=(k'*(2*Ê*(d:ℝ)*(8:ℝ)^d))/(N:ℝ)^(r-(d:ℝ)/2):=Cm _ _ _
   _≤(N:ℝ)^(1/32:ℝ)/(N:ℝ)^(r-(d:ℝ)/2):=by refine Ò ?_ (by positivity);exact(Ð (by linarith:k'≤k'+1) (by positivity)).trans ik
   _=(N:ℝ)^((1/32:ℝ)-(r-(d:ℝ)/2)):=(ba Ĝ _ _).symm
   _≤(N:ℝ)^(-e):=Ì (by exact_mod_cast(by omega:1≤N)) (by linarith)
  have Bn:(Q:ℝ)^2=(s:ℝ)^2*(P:ℝ)^(2*d):=by simp only[Q,Ğ,a9];ring
  calc∑μ∈Â (-(Q:ℤ)) (Q:ℤ),Ą Q (A*(μ:ℝ))≤64*((Q:ℝ)^2*(A+(k'+1)/(Q:ℝ)+k'/(A*(Q:ℝ)^2))):=LW
  _≤64*((Q:ℝ)^2*((N:ℝ)^(-e)+(N:ℝ)^(-e)+(N:ℝ)^(-e))):=by gcongr
  _=192*(s:ℝ)^2*(P:ℝ)^(2*d)*(N:ℝ)^(-e):=by rw[Bn];ring
  _≤(100*(s:ℝ))^2*(P:ℝ)^(2*d)*(N:ℝ)^(-e):=by
   have OS:192*(s:ℝ)^2≤(100*(s:ℝ))^2:=by nlinarith[ĥ (s:ℝ)]
   gcongr
 have rn:∀j:ä k,9*(s:ℝ)^2≤(100*(s:ℝ))^2:=fun _=>by nlinarith[ĥ (s:ℝ)]
 have nG:(∏j:ä k,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))=(100*(s:ℝ))^(2*k)*(P:ℝ)^(k*(k+1)):=by rw[ci,Ι,Γ,Š,←aC,wu]
 have uQ:(P:ℝ)^4≤(N:ℝ):=by
  calc(P:ℝ)^4≤((N:ℝ)^(1/4:ℝ))^4:=Í ϖ.le ob 4
  _=(N:ℝ):=by rw[←Ñ,←û Ĝ.le];norm_num
 have jc:∀e:ℝ,0≤e→(N:ℝ)^(-e)≤(P:ℝ)^(-4*e):=fun e he=>by
  rw[Ŝ Ĝ.le,show-4*e=-(4*e)by ring,Ŝ ϖ.le];refine et (by positivity) ?_;calc(P:ℝ)^(4*e)=((P:ℝ)^(4:ℕ))^e:=by rw[←Ñ,←û ϖ.le];norm_num
  _≤(N:ℝ)^e:=Ă (by positivity) uQ he
 by_cases Ih:r<20
 ·set nc:=⌊r+1/4⌋₊+1;have un:r+1/4≤(nc:ℝ):=by simp only[nc,ţ,Ţ];linarith[ö (r+1/4)]
  have EJ:(nc:ℝ)≤r+5/4:=by simp only[nc,ţ,Ţ];linarith[þ (by linarith:0≤r+1/4)]
  have py:nc-1<k:=by
   have:(nc:ℝ)≤(k:ℝ):=by linarith
   have AK:nc≤k:=by exact_mod_cast this
   omega
  let gr:ä k:=⟨nc-1,py⟩;have fb:gr.1+1=nc:=by simp only[gr];omega
  have ud:S gr≤(100*(s:ℝ))^2*(P:ℝ)^(2*(gr.1+1))*(N:ℝ)^(-(1/16:ℝ)):=rb gr (1/16) (by rw[fb];exact un) (by rw[fb];linarith) (by rw[fb];linarith) (by rw[fb];linarith) (by rw[fb];linarith);have aJ:(∏j:ä k,S j)≤(∏j:ä k,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))*(N:ℝ)^(-(1/16:ℝ)):=by
   rw[←cY ì S (Ļ gr),←cY ì (fun j:ä k=>(100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))) (Ļ gr)];have yt:(∏j∈ì.erase gr,S j)≤∏j∈ì.erase gr,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))):=ŏ (fun j _=>oa j) (fun j _=>(ra j).trans (Ð (rn j) (by positivity)));calc S gr*∏j∈ì.erase gr,S j≤((100*(s:ℝ))^2*(P:ℝ)^(2*(gr.1+1))*(N:ℝ)^(-(1/16:ℝ)))*∏j∈ì.erase gr,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))):=Ė ud yt (Ψ fun j _=>oa j) (by positivity)
   _=(((100*(s:ℝ))^2*(P:ℝ)^(2*(gr.1+1)))*∏j∈ì.erase gr,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))*(N:ℝ)^(-(1/16:ℝ)):=by ring
  rw[nG]at aJ;refine aJ.trans (Ç ?_ (by positivity));have h1:(N:ℝ)^(-(1/16:ℝ))≤(P:ℝ)^(-(1/4:ℝ)):=by have:=jc (1/16) (by norm_num);norm_num at this;exact this
  refine h1.trans (Ì (by exact_mod_cast it) ?_);have Nw:(k:ℝ)≤84:=by linarith
  nlinarith
 ·push Not at Ih;set a:=⌊r⌋₊+2;set b:=⌊(6/5:ℝ)*r⌋₊;set G:Ĉ (ä k):=ì.filter (fun j:ä k=>a≤j.1+1∧j.1+1≤b);have xL:∀j∈G,S j≤(100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))*(N:ℝ)^(-(((j.1+1:ℕ):ℝ)-r)):=by
   intro j hj;have oL:=(Á.1 hj).2;have gx:r+1≤((j.1+1:ℕ):ℝ):=by
    have h1:(⌊r⌋₊:ℝ)+2≤((j.1+1:ℕ):ℝ):=by exact_mod_cast oL.1
    linarith[ö r]
   have i7:((j.1+1:ℕ):ℝ)≤(6/5:ℝ)*r:=by
    have h1:((j.1+1:ℕ):ℝ)≤(⌊(6/5:ℝ)*r⌋₊:ℝ):=by exact_mod_cast oL.2
    linarith[þ (by linarith:0≤(6/5:ℝ)*r)]
   exact rb j (((j.1+1:ℕ):ℝ)-r) (by linarith) (by linarith) b4 (by linarith) (by linarith)
  have aJ:(∏j:ä k,S j)≤(∏j:ä k,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))*∏j∈G,(N:ℝ)^(-(((j.1+1:ℕ):ℝ)-r)):=by
   have Ϻ:(∏j:ä k,S j)=(∏j∈G,S j)*(∏j∈ì\G,S j):=(sG (ϡ G)).symm.trans (ġ _ _);have wo:(∏j:ä k,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))=(∏j∈G,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))*(∏j∈ì\G,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1)))):=(sG (ϡ G)).symm.trans (ġ _ _);rw[Ϻ,wo];have h1:(∏j∈G,S j)≤(∏j∈G,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))*∏j∈G,(N:ℝ)^(-(((j.1+1:ℕ):ℝ)-r)):=by rw[←ci];exact ŏ (fun j _=>oa j) xL
   have h2:(∏j∈ì\G,S j)≤∏j∈ì\G,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))):=ŏ (fun j _=>oa j) (fun j _=>(ra j).trans (Ð (rn j) (by positivity)));calc(∏j∈G,S j)*(∏j∈ì\G,S j)≤((∏j∈G,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))*∏j∈G,(N:ℝ)^(-(((j.1+1:ℕ):ℝ)-r)))*(∏j∈ì\G,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1)))):=Ė h1 h2 (Ψ fun j _=>oa j) (by positivity)
   _=((∏j∈G,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1))))*(∏j∈ì\G,((100*(s:ℝ))^2*(P:ℝ)^(2*(j.1+1)))))*∏j∈G,(N:ℝ)^(-(((j.1+1:ℕ):ℝ)-r)):=by ring
  rw[nG]at aJ;refine aJ.trans (Ç ?_ (by positivity));have ph:(∏j∈G,(N:ℝ)^(-(((j.1+1:ℕ):ℝ)-r)))=(N:ℝ)^(-(∑j∈G,(((j.1+1:ℕ):ℝ)-r))):=by
   have h1:∀S':Ĉ (ä k),(∏j∈S',(N:ℝ)^(-(((j.1+1:ℕ):ℝ)-r)))=(N:ℝ)^(∑j∈S',-(((j.1+1:ℕ):ℝ)-r)):=by intro S';induction S' using ϓ with|empty=>simp|@insert x S' hx ih=>rw[ś hx,Ċ hx,ih,←æ Ĝ]
   rw[h1 G,nt]
  rw[ph];have Ha:b≤k:=by
   have:(b:ℝ)≤(k:ℝ):=by have:=þ (by linarith:0≤(6/5:ℝ)*r);linarith
   exact_mod_cast this
  have He:(a:ℝ)=(⌊r⌋₊:ℝ)+2:=by simp only[a,ţ,Α]
  have Hb:(b:ℝ)=(⌊(6/5:ℝ)*r⌋₊:ℝ):=rfl;have Hd:a≤b:=by
   have h1:(a:ℝ)≤(b:ℝ):=by have Jm:=þ (by linarith:0≤r);have Jl:=ö ((6/5:ℝ)*r);linarith
   exact_mod_cast h1
  set M:=b+1-a;have Fz:r/10≤(M:ℝ):=by
   have Jm:=þ (by linarith:0≤r);have Jl:=ö ((6/5:ℝ)*r);have as:(M:ℝ)=(b:ℝ)+1-(a:ℝ):=by simp only[M];rw[η (by omega:a≤b+1),ţ,Ţ]
   linarith
  have GQ:(k:ℝ)^2/10000≤∑j∈G,(((j.1+1:ℕ):ℝ)-r):=by
   have pG:∑m∈Æ M,(((a+m:ℕ):ℝ)-r)≤∑j∈G,(((j.1+1:ℕ):ℝ)-r):=by
    have ψ:∑m∈Æ M,(((a+m:ℕ):ℝ)-r)=∑j∈G,(((j.1+1:ℕ):ℝ)-r):=by refine aN (fun m hm=>⟨a+m-1,by have K_:=á.1 hm;omega⟩) (fun m hm=>by have K_:=á.1 hm;simp only[G,Á,Ļ,true_and];omega) (fun zc qP zb qO h=>by have nA:=Τ Fin.val h;dsimp at nA;omega) (fun j hj=>by have oL:=(Á.1 hj).2;refine⟨j.1+1-a,á.2 (by omega),Fin.ext (by dsimp;omega)⟩) (fun m hm=>by have K_:=á.1 hm;congr 1;exact_mod_cast(by omega:a+m=a+m-1+1))
    exact ψ.le
   have s8:∀m∈Æ M,(m:ℝ)+1≤((a+m:ℕ):ℝ)-r:=fun m _=>by simp only[a,ţ,Α];linarith[ö r]
   have zA:(M:ℝ)^2/2≤∑m∈Æ M,((m:ℝ)+1):=by
    have Az:∀n:ℕ,(n:ℝ)^2/2≤∑m∈Æ n,((m:ℝ)+1):=fun n=>by
     have nO:n*(n+1)=2*∑m∈Æ n,(m+1):=by induction n with|zero=>simp|succ t ih=>rw[Ā,dx 2,←ih];ring
     have qJ:(n:ℝ)*((n:ℝ)+1)=2*∑m∈Æ n,((m:ℝ)+1):=by exact_mod_cast nO
     nlinarith
    exact Az M
   have Nx:(k:ℝ)≤5*r:=by linarith
   calc(k:ℝ)^2/10000≤(5*r)^2/10000:=by gcongr
   _=(r/10)^2/4:=by ring
   _≤(M:ℝ)^2/2:=by nlinarith
   _≤∑m∈Æ M,((m:ℝ)+1):=zA
   _≤∑m∈Æ M,(((a+m:ℕ):ℝ)-r):=È s8
   _≤∑j∈G,(((j.1+1:ℕ):ℝ)-r):=pG
  have d5:(N:ℝ)^(-(∑j∈G,(((j.1+1:ℕ):ℝ)-r)))≤(N:ℝ)^(-((k:ℝ)^2/10000)):=Ì (by exact_mod_cast(by omega:1≤N)) (by linarith);refine d5.trans ?_;have kB:=jc ((k:ℝ)^2/10000) (by positivity);refine kB.trans (Ì (by exact_mod_cast it) ?_);nlinarith
set_option maxHeartbeats 4000000 in lemma jq:jg→p9:=by
 rintro⟨C,LR,Fg⟩;let c:ℝ:=1/(10^11);let nh:ℝ:=max (10^6) (10^11*(C*(C+1)+20));let mr:ℝ:=max 10 (Ã (c*nh));refine⟨c,mr,by positivity,î (by norm_num) (Ζ _ _),?_⟩;suffices db:∀(τ:ℝ)(N M:ℕ),3≤τ→2≤N→N≤M→M≤2*N→(N:ℝ)≤τ^(2/3:ℝ)→‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖≤ mr*(N:ℝ)*Ã (-c*(Real.log (N:ℝ))^3/(Real.log τ)^2)by
  intro τ N M mD hN od j_ jb;rcases dz 0 τ with o2|o2;·rw[ĩ o2]at mD jb⊢;exact db τ N M mD hN od j_ jb
  ·rw[fN o2]at mD jb⊢;have fd:‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖=‖∑n∈Î N M,(n:ℂ)^(-À*((-τ:ℝ):ℂ))‖:=by
    rw[←cC,bN];congr 1;refine Å rfl fun n hn=>?_;have Ň:(0:ℝ)<(n:ℝ):=by have:=(ğ.1 hn).1;exact_mod_cast(by omega:0<n)
    rw[show(n:ℂ)=((n:ℝ):ℂ)from rfl,ñ (by exact_mod_cast Ň.ne'),ñ (by exact_mod_cast Ň.ne'),←κ,bO,←Ĺ Ň.le,Θ];congr 1;simp[ak]
   rw[fd];exact db (-τ) N M mD hN od j_ jb
 intro τ N M mD hN od j_ jb;have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
 have cc:0<Real.log (N:ℝ):=Ź (by exact_mod_cast(by omega:1<N));have kI:0<Real.log τ:=Ź (by linarith);set r:=Real.log τ/Real.log (N:ℝ);have yy:3/2≤r:=by have h1:=ç Ĝ jb;rw[bb (by linarith:0<τ)]at h1;simp only[r];rw[ě cc];linarith
 have tw:(Real.log (N:ℝ))^3/(Real.log τ)^2=Real.log (N:ℝ)/r^2:=by simp only[r];field_simp[cc.ne',kI.ne']
 rw[show-c*(Real.log (N:ℝ))^3/(Real.log τ)^2=-(c*(Real.log (N:ℝ)/r^2))by rw[←tw];ring];by_cases ik:Real.log (N:ℝ)/r^2≤nh
 ·have hO:‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖≤(N:ℝ):=by
   calc _≤∑n∈Î N M,‖(n:ℂ)^(-À*(τ:ℂ))‖:=ď _ _
   _=((Î N M).card:ℝ):=by
    rw[Å rfl fun(n:ℕ)hn=>show‖(n:ℂ)^(-À*(τ:ℂ))‖=1 by
     have Ň:(0:ℝ)<(n:ℝ):=by have:=(ğ.1 hn).1;exact_mod_cast(by omega:0<n)
     rw[show(n:ℂ)=((n:ℝ):ℂ)from rfl,ē Ň];simp];simp
   _≤(N:ℝ):=by rw[bT];exact_mod_cast(by omega:M-N≤N)
  have LQ:Ã (c*nh)≤ mr:=Ž _ _;have kn:1≤Ã (c*nh)*Ã (-(c*(Real.log (N:ℝ)/r^2))):=by
   rw[←ī];have Lr:0<c:=by positivity
   exact ſ (by nlinarith)
  calc‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖≤(N:ℝ):=hO
  _=1*(N:ℝ):=(ŀ _).symm
  _≤(Ã (c*nh)*Ã (-(c*(Real.log (N:ℝ)/r^2))))*(N:ℝ):=Ð kn Ĝ.le
  _=Ã (c*nh)*(N:ℝ)*Ã (-(c*(Real.log (N:ℝ)/r^2))):=by ring
  _≤ mr*(N:ℝ)*Ã (-(c*(Real.log (N:ℝ)/r^2))):=by gcongr
 ·push Not at ik;have Aj:nh*r^2<Real.log (N:ℝ):=(su (by positivity)).1 ik;have nT:10^6*r^2<Real.log (N:ℝ):=by have:(10^6:ℝ)≤nh:=Ζ _ _;nlinarith[ĥ r]
  set k:=⌊4*r⌋₊+4;set P:=⌊(N:ℝ)^(1/4:ℝ)⌋₊;set s:=13*k^2;have kk:10≤k:=by have h1:6≤⌊4*r⌋₊:=cW (by norm_num;linarith);omega
  have kN:(k:ℝ)≤7*r:=by have G6:=þ (by linarith:0≤4*r);simp only[k,ţ,Α];linarith
  have El:4*r+3≤(k:ℝ):=by have G6:=ö (4*r);simp only[k,ţ,Α];linarith
  have ob:(P:ℝ)≤(N:ℝ)^(1/4:ℝ):=þ (by positivity);have kq:(1000:ℝ)≤(N:ℝ)^(1/4:ℝ):=by
   rw[ê Ĝ];have h1:(10:ℝ)≤Real.log (N:ℝ)*(1/4):=by nlinarith
   have h2:(1000:ℝ)≤Ã 10:=by
    have:(2:ℝ)≤Ã 1:=by linarith[å (1:ℝ)]
    have vn:Ã 10=(Ã 1)^10:=by rw[←ĕ];norm_num
    rw[vn];calc(1000:ℝ)≤2^10:=by norm_num
    _≤(Ã 1)^10:=Í (by norm_num) this 10
   exact h2.trans (ï.2 h1)
  have kZ:(N:ℝ)^(1/4:ℝ)/2≤(P:ℝ):=by linarith[ö ((N:ℝ)^(1/4:ℝ))]
  have ϖ:(0:ℝ)<(P:ℝ):=by linarith
  have it:1≤P:=by exact_mod_cast(by linarith:(1:ℝ)≤(P:ℝ))
  have sj:(N:ℝ)^(1/8:ℝ)≤(P:ℝ):=by
   have fn:((N:ℝ)^(1/8:ℝ))^2=(N:ℝ)^(1/4:ℝ):=by rw[←Ñ,←û Ĝ.le];norm_num
   have Jg:(2:ℝ)≤(N:ℝ)^(1/8:ℝ):=by nlinarith[ϋ Ĝ.le (1/8:ℝ)]
   nlinarith[ϋ Ĝ.le (1/8:ℝ)]
  set fj:=∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ));set az:=Â 1 P;have om:(az.card:ℝ)=(P:ℝ):=by simp[az,Ŏ]
  have cs:‖fj-(1/((P:ℂ)^2))*∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖≤2*(P:ℝ)^2:=by
   have h1:fj-(1/((P:ℂ)^2))*∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))=(1/((P:ℂ)^2))*∑x∈az,∑y∈az,(fj-∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))):=by
    have AX:∑_x∈az,∑_y∈az,fj=((P:ℂ)^2)*fj:=by simp only[ù,Ħ,az,Ŏ,ş];ring
    have xg:∑x∈az,(∑_y∈az,fj-∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))=((P:ℂ)^2)*fj-∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)):=by rw[Ę,AX]
    have BA:(P:ℂ)^2≠0:=by exact_mod_cast(np 2 ϖ.ne')
    calc fj-1/(P:ℂ)^2*∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))=1/(P:ℂ)^2*((P:ℂ)^2*fj-∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))):=by rw[bj,←ρ,Cj BA,ŀ]
    _=1/(P:ℂ)^2*∑x∈az,(∑_y∈az,fj-∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))):=by rw[xg]
    _=1/(P:ℂ)^2*∑x∈az,∑y∈az,(fj-∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))):=by congr 1;refine Å rfl fun x _=>by rw[Ę]
   rw[h1,Đ,ϭ,jL,x2,ģ];have gQ:‖∑x∈az,∑y∈az,(fj-∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))‖≤(P:ℝ)^2*(2*(P:ℝ)^2):=by
    calc _≤∑x∈az,‖∑y∈az,(fj-∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))‖:=ď _ _
    _≤∑x∈az,∑y∈az,‖fj-∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖:=È fun _ _=>ď _ _
    _≤∑_x∈az,∑_y∈az,(2*(P:ℝ)^2):=by
     refine È fun x hx=>È fun y hy=>?_;have ea:((x*y:ℕ):ℝ)≤(P:ℝ)^2:=by
      have GI:(x:ℝ)≤(P:ℝ):=by exact_mod_cast(Ä.1 hx).2
      have MH:(y:ℝ)≤(P:ℝ):=by exact_mod_cast(Ä.1 hy).2
      push_cast;nlinarith
     exact(eR τ N M (x*y) (by omega) od).trans (by linarith)
    _=(P:ℝ)^2*(2*(P:ℝ)^2):=by simp only[ù,Ħ,om];ring
   calc 1/(P:ℝ)^2*‖∑x∈az,∑y∈az,(fj-∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))‖≤1/(P:ℝ)^2*((P:ℝ)^2*(2*(P:ℝ)^2)):=by gcongr
   _=2*(P:ℝ)^2:=by field_simp[ϖ.ne']
  have bZ:∀n∈Î N M,‖∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖≤(P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2)))):=by
   intro n hn;have iU:N<n:=(ğ.1 hn).1;have fS:n≤2*N:=(ğ.1 hn).2.trans j_;have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   let α:ä k→ℝ:=fun j=>(-1:ℝ)^j.1*(-τ)/(2*Ê*((j.1+1:ℕ):ℝ)*(n:ℝ)^(j.1+1));have o9:∀x∈az,∀y∈az,‖((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))-(n:ℂ)^(-À*(τ:ℂ))*ı (∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1))‖≤2*(N:ℝ)^(-(1/2:ℝ)):=by
    intro x hx y hy;have GI:(x:ℝ)≤(P:ℝ):=by exact_mod_cast(Ä.1 hx).2
    have MH:(y:ℝ)≤(P:ℝ):=by exact_mod_cast(Ä.1 hy).2
    set u:ℝ:=((x*y:ℕ):ℝ)/(n:ℝ);have oG:0≤u:=by positivity
    have pQ:(P:ℝ)^2≤(N:ℝ)^(1/2:ℝ):=by
     calc(P:ℝ)^2≤((N:ℝ)^(1/4:ℝ))^2:=Í ϖ.le ob 2
     _=(N:ℝ)^(1/2:ℝ):=by rw[←Ñ,←û Ĝ.le];norm_num
    have mH:u≤(N:ℝ)^(-(1/2:ℝ)):=by
     have ea:((x*y:ℕ):ℝ)≤(P:ℝ)^2:=by push_cast;nlinarith
     calc u≤(N:ℝ)^(1/2:ℝ)/(N:ℝ)^(1:ℝ):=by rw[İ];exact aU (by positivity) (ea.trans pQ) Ĝ (by exact_mod_cast iU.le)
     _=(N:ℝ)^(-(1/2:ℝ)):=by rw[←ba Ĝ];norm_num
    have GM:u≤1/2:=by
     refine mH.trans ?_;rw[Ŝ Ĝ.le,←ř];have J1:(2:ℝ)≤(N:ℝ)^(1/2:ℝ):=by
      have h1:(1000:ℝ)^2≤((N:ℝ)^(1/4:ℝ))^2:=Í (by norm_num) kq 2;have h2:((N:ℝ)^(1/4:ℝ))^2=(N:ℝ)^(1/2:ℝ):=by rw[←Ñ,←û Ĝ.le];norm_num
      linarith
     exact(ĵ (by positivity) (by norm_num)).2 (by linarith)
    have nF:((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))=(n:ℂ)^(-À*(τ:ℂ))*Ë (À*((-τ*Real.log (1+u):ℝ):ℂ)):=by
     have nK:(0:ℝ)<((n+x*y:ℕ):ℝ):=by exact_mod_cast(by omega:0<n+x*y)
     have wD:((n+x*y:ℕ):ℝ)=(n:ℝ)*(1+u):=by simp only[u];push_cast;field_simp[Ň.ne']
     rw[show((n+x*y:ℕ):ℂ)=(((n+x*y:ℕ):ℝ):ℂ)from rfl,show(n:ℂ)=((n:ℝ):ℂ)from rfl,ñ (by exact_mod_cast nK.ne'),ñ (by exact_mod_cast Ň.ne'),←ę,←Ĺ nK.le,←Ĺ Ň.le,wD,ϩ Ň.ne' (by linarith:1+u≠0)];congr 1;push_cast;ring
    have zY:ı (∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1))=Ë (À*((-τ*∑j∈Æ k,(-1:ℝ)^j*u^(j+1)/((j+1:ℕ):ℝ):ℝ):ℂ)):=by
     unfold ı;congr 1;have Ϙ:2*Ê*∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1)=-τ*∑j∈Æ k,(-1:ℝ)^j*u^(j+1)/((j+1:ℕ):ℝ):=by rw[Ï,Ï,lk];refine Å rfl fun j hj=>?_;rw[aD (á.1 hj)];simp only[α,u,ee];field_simp[Ņ.ne',Ň.ne']
     have as:2*(Ê:ℂ)*À*((∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1):ℝ):ℂ)=À*((2*Ê*∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1):ℝ):ℂ):=by push_cast;ring
     rw[as,Ϙ]
    rw[nF,zY,←bj,Đ,show(n:ℂ)=((n:ℝ):ℂ)from rfl,ē Ň,show(-À*(τ:ℂ)).re=0 by simp,y6,ŀ];have uk:∀Ϥ ύ:ℝ,‖Ë (À*(Ϥ:ℂ))-Ë (À*(ύ:ℂ))‖≤|Ϥ-ύ|:=by
     intro Ϥ ύ;have h1:Ë (À*(Ϥ:ℂ))-Ë (À*(ύ:ℂ))=Ë (À*(ύ:ℂ))*(Ë (À*((Ϥ-ύ:ℝ):ℂ))-1):=by rw[bj,œ,←ę];congr 2;push_cast;ring
     rw[h1,Đ,show À*(ύ:ℂ)=(ύ:ℂ)*À by ring,ý,ŀ];have h2:Ë (À*((Ϥ-ύ:ℝ):ℂ))-1=Ë (À*(((Ϥ-ύ)/2:ℝ):ℂ))*(2*À*(ć ((Ϥ-ύ)/2):ℂ)):=by
      have lA:Ë (À*(((Ϥ-ύ)/2:ℝ):ℂ))-Ë (-(À*(((Ϥ-ύ)/2:ℝ):ℂ)))=2*À*(ć ((Ϥ-ύ)/2):ℂ):=by rw[show À*(((Ϥ-ύ)/2:ℝ):ℂ)=(((Ϥ-ύ)/2:ℝ):ℂ)*À by ring,show-((((Ϥ-ύ)/2:ℝ):ℂ)*À)=(((-((Ϥ-ύ)/2):ℝ):ℂ)*À)by push_cast;ring,eN,eN,←iI,←b9,←iI,←b9,Real.cos_neg,oS];push_cast;ring
      rw[←lA,bj,←ę,←ę];have g3:À*(((Ϥ-ύ)/2:ℝ):ℂ)+À*(((Ϥ-ύ)/2:ℝ):ℂ)=À*((Ϥ-ύ:ℝ):ℂ):=by push_cast;ring
      rw[g3,qd,fm]
     rw[h2,Đ,show À*(((Ϥ-ύ)/2:ℝ):ℂ)=(((Ϥ-ύ)/2:ℝ):ℂ)*À by ring,ý,ŀ,Đ,Đ,aj,cD,œ,Ġ,ť];have qH:=Real.abs_sin_le_abs (x:=(Ϥ-ύ)/2);rw[jY,Ŭ (by norm_num:(0:ℝ)<2)]at qH;linarith
    refine(uk _ _).trans ?_;have uq:-τ*Real.log (1+u)- -τ*∑j∈Æ k,(-1:ℝ)^j*u^(j+1)/((j+1:ℕ):ℝ)=-τ*(Real.log (1+u)-∑j∈Æ k,(-1:ℝ)^j*u^(j+1)/((j+1:ℕ):ℝ)):=by ring
    rw[uq,gf,dB,Ŭ (by linarith)];have o6:u≤1/4:=by
     refine mH.trans ?_;rw[Ŝ Ĝ.le,←ř];have J1:(4:ℝ)≤(N:ℝ)^(1/2:ℝ):=by
      have h1:(1000:ℝ)^2≤((N:ℝ)^(1/4:ℝ))^2:=Í (by norm_num) kq 2;have h2:((N:ℝ)^(1/4:ℝ))^2=(N:ℝ)^(1/2:ℝ):=by rw[←Ñ,←û Ĝ.le];norm_num
      linarith
     exact(ĵ (by positivity) (by norm_num)).2 (by linarith)
    have o':∑j∈Æ k,(-1:ℝ)^j*u^(j+1)/((j+1:ℕ):ℝ)=∑j∈Â 1 k,(-1:ℝ)^(j-1)*u^j/(j:ℝ):=by refine aN (fun j _=>j+1) (fun j hj=>Ä.2 ⟨by omega,by have:=á.1 hj;omega⟩) (fun _ _ _ _ h=>by omega) (fun j hj=>⟨j-1,á.2 (by have:=Ä.1 hj;omega),by have:=(Ä.1 hj).1;omega⟩) (fun _ _=>by simp)
    have H1:=o'▸d4 u oG o6 k (by omega);have mC:τ=(N:ℝ)^r:=by
     rw[ê Ĝ];have:Real.log (N:ℝ)*r=Real.log τ:=by simp only[r];field_simp[cc.ne']
     rw[this,ō (by linarith)]
    have Pc:u^(k+1)≤(N:ℝ)^(-(((k+1:ℕ):ℝ)/2)):=by
     calc u^(k+1)≤((N:ℝ)^(-(1/2:ℝ)))^(k+1):=Í oG mH (k+1)
     _=(N:ℝ)^(-(((k+1:ℕ):ℝ)/2)):=by rw[←Ñ,←û Ĝ.le];congr 1;ring
    calc τ*|Real.log (1+u)-∑j∈Æ k,(-1:ℝ)^j*u^(j+1)/((j+1:ℕ):ℝ)|≤τ*u^(k+1):=Ç H1 (by linarith)
    _≤τ*(2*u^(k+1)):=by nlinarith[af oG (k+1)]
    _≤(N:ℝ)^r*(2*(N:ℝ)^(-(((k+1:ℕ):ℝ)/2))):=by rw[mC];gcongr
    _=2*(N:ℝ)^(r-((k+1:ℕ):ℝ)/2):=by rw[show(N:ℝ)^r*(2*(N:ℝ)^(-(((k+1:ℕ):ℝ)/2)))=2*((N:ℝ)^r*(N:ℝ)^(-(((k+1:ℕ):ℝ)/2)))by ring,←æ Ĝ,←fJ]
    _≤2*(N:ℝ)^(-(1/2:ℝ)):=by
     refine Ç (Ì (by exact_mod_cast(by omega:1≤N)) ?_) (by norm_num);have:((k+1:ℕ):ℝ)=(k:ℝ)+1:=by push_cast;ring
     linarith
   set W:=∑x∈az,∑y∈az,ı (∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1));have uH:‖W‖≤(P:ℝ)^2*Ã (-(c*(Real.log (N:ℝ)/r^2))):=by
    have nk:1≤ s:=by simp only[s];nlinarith[kk]
    have MO:=dv s k P nk (by omega) it α;have hJ:=Fg k P (by omega) it;have hK:=cI τ N n k P mD hN iU fS nT yy rfl rfl;set Ϩ:=õ (fun _:ä s=>Â 1 P);set J:=((Ϩ×ˢϨ).filter (fun xy=>∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j)).card;set yX:=∏j:ä k,∑μ∈Â (-(s*P^(j.1+1):ℤ)) (s*P^(j.1+1)),Ą (s*P^(j.1+1)) (α j*(μ:ℝ));have FD:(J:ℝ)^2≤((C*(k:ℝ))^(C*(k:ℝ)^3))^2*(P:ℝ)^(4*(s:ℝ)-(k:ℝ)*((k:ℝ)+1)+(k:ℝ)^2/80000):=by have h1:=Í (ħ J) hJ 2;rw[š,←Ñ ((P:ℝ)^_),←û ϖ.le]at h1;refine h1.trans_eq ?_;congr 2;ring
    have sh:0≤yX:=Ψ fun _ _=>ā fun _ _=>di _ _;have Ff:‖W‖^(4*s^2)≤(((C*(k:ℝ))^(C*(k:ℝ)^3))^2*(100*(s:ℝ))^(2*k))*(P:ℝ)^(8*(s:ℝ)^2-(k:ℝ)^2/80000):=by
     have i_:(P:ℝ)^(8*s^2-4*s)*(P:ℝ)^(4*(s:ℝ)-(k:ℝ)*((k:ℝ)+1)+(k:ℝ)^2/80000)*((P:ℝ)^(k*(k+1))*(P:ℝ)^(-(k:ℝ)^2/40000))=(P:ℝ)^(8*(s:ℝ)^2-(k:ℝ)^2/80000):=by
      have Ee:4*s≤8*s^2:=by
       have h:∀m:ℕ,1≤ m→4*m≤8*m^2:=fun m hm=>by nlinarith
       exact h s nk
      rw[←Ñ (P:ℝ) (8*s^2-4*s),←Ñ (P:ℝ) (k*(k+1)),←æ ϖ,←æ ϖ,←æ ϖ];congr 1;rw[η Ee];push_cast;ring
     calc‖W‖^(4*s^2)≤(P:ℝ)^(8*s^2-4*s)*(J:ℝ)^2*yX:=MO
     _≤(P:ℝ)^(8*s^2-4*s)*(((C*(k:ℝ))^(C*(k:ℝ)^3))^2*(P:ℝ)^(4*(s:ℝ)-(k:ℝ)*((k:ℝ)+1)+(k:ℝ)^2/80000))*((100*(s:ℝ))^(2*k)*(P:ℝ)^(k*(k+1))*(P:ℝ)^(-(k:ℝ)^2/40000)):=by have h1:=Ç FD (by positivity:(0:ℝ)≤(P:ℝ)^(8*s^2-4*s));exact Ė h1 hK sh (by positivity)
     _=(((C*(k:ℝ))^(C*(k:ℝ)^3))^2*(100*(s:ℝ))^(2*k))*((P:ℝ)^(8*s^2-4*s)*(P:ℝ)^(4*(s:ℝ)-(k:ℝ)*((k:ℝ)+1)+(k:ℝ)^2/80000)*((P:ℝ)^(k*(k+1))*(P:ℝ)^(-(k:ℝ)^2/40000))):=by ring
     _=(((C*(k:ℝ))^(C*(k:ℝ)^3))^2*(100*(s:ℝ))^(2*k))*(P:ℝ)^(8*(s:ℝ)^2-(k:ℝ)^2/80000):=by rw[i_]
    have vh:0<4*s^2:=by simp only[s];positivity
    have xW:((4*s^2:ℕ):ℝ)=676*(k:ℝ)^4:=by simp only[s];push_cast;ring
    suffices ϵ:‖W‖^(4*s^2)≤((P:ℝ)^2*Ã (-(c*(Real.log (N:ℝ)/r^2))))^(4*s^2)by exact le_of_pow_le_pow_left₀ vh.ne' (by positivity) ϵ
    refine Ff.trans ?_;conv_rhs=>rw[š,←aC,←ĕ]
    have N7:(P:ℝ)^(8*(s:ℝ)^2-(k:ℝ)^2/80000)=(P:ℝ)^(2*(4*s^2))*(P:ℝ)^(-((k:ℝ)^2/80000)):=by rw[←Ñ (P:ℝ) (2*(4*s^2)),←æ ϖ];congr 1;push_cast;ring
    rw[N7,ġ ((P:ℝ)^(2*(4*s^2))),←ρ,ġ _ ((P:ℝ)^(2*(4*s^2))),ρ];refine Ç ?_ (by positivity);have kM:0<(((C*(k:ℝ))^(C*(k:ℝ)^3))^2*(100*(s:ℝ))^(2*k))*(P:ℝ)^(-((k:ℝ)^2/80000)):=by
     have zL:(0:ℝ)<(s:ℝ):=by simp only[s];positivity
     positivity
    rw[←ρ,←cR kM];have kJ:Real.log ((((C*(k:ℝ))^(C*(k:ℝ)^3))^2*(100*(s:ℝ))^(2*k))*(P:ℝ)^(-((k:ℝ)^2/80000)))=2*(C*(k:ℝ)^3)*Real.log (C*(k:ℝ))+(2*(k:ℝ))*Real.log (100*(s:ℝ))-((k:ℝ)^2/80000)*Real.log (P:ℝ):=by
     have zL:(0:ℝ)<(s:ℝ):=by simp only[s];positivity
     rw[ϩ (by positivity) (by positivity),ϩ (by positivity) (by positivity),ϸ,bb (by positivity),ϸ,bb ϖ];push_cast;ring
    rw[kJ,xW];have IM:Real.log (C*(k:ℝ))≤C+(k:ℝ):=by rw[ϩ (by linarith) (by positivity)];linarith[Ú (by linarith:0<C),Ú (by positivity:(0:ℝ)<(k:ℝ))]
    have t4:Real.log (100*(s:ℝ))≤2*(k:ℝ)+10:=by
     have Gh:100*(s:ℝ)=1300*(k:ℝ)^2:=by simp only[s];push_cast;ring
     rw[Gh,ϩ (by norm_num) (by positivity),ϸ];have LX:Real.log 1300≤10:=by
      rw[cR (by norm_num)];have:(2.7:ℝ)≤Ã 1:=by have:=ń (by norm_num:(0:ℝ)≤1) 5;norm_num[Ā,Ó]at this;linarith
      have vn:Ã 10=(Ã 1)^10:=by rw[←ĕ];norm_num
      rw[vn];calc(1300:ℝ)≤(2.7:ℝ)^10:=by norm_num
      _≤(Ã 1)^10:=Í (by norm_num) this 10
     have Pk:=Ú (by positivity:(0:ℝ)<(k:ℝ));push_cast;linarith
    have pl:2*(C*(k:ℝ)^3)*Real.log (C*(k:ℝ))+(2*(k:ℝ))*Real.log (100*(s:ℝ))≤676*(k:ℝ)^4*(C*(C+1)+20):=by
     have oK:(1:ℝ)≤(k:ℝ):=by exact_mod_cast(by omega:1≤k)
     have h1:2*(C*(k:ℝ)^3)*Real.log (C*(k:ℝ))≤2*C*(k:ℝ)^4*(C+1):=by
      have On:Real.log (C*(k:ℝ))≤(k:ℝ)*(C+1):=by nlinarith
      calc 2*(C*(k:ℝ)^3)*Real.log (C*(k:ℝ))≤2*(C*(k:ℝ)^3)*((k:ℝ)*(C+1)):=Ç On (by positivity)
      _=2*C*(k:ℝ)^4*(C+1):=by ring
     have h2:(2*(k:ℝ))*Real.log (100*(s:ℝ))≤24*(k:ℝ)^4:=by
      have B':Real.log (100*(s:ℝ))≤12*(k:ℝ):=by linarith[t4,oK]
      have wR:(1:ℝ)≤(k:ℝ)^2:=by nlinarith[oK]
      have CB:(k:ℝ)^2≤(k:ℝ)^4:=by nlinarith[wR,ĥ (k:ℝ)]
      calc(2*(k:ℝ))*Real.log (100*(s:ℝ))≤(2*(k:ℝ))*(12*(k:ℝ)):=Ç B' (by positivity)
      _=24*(k:ℝ)^2:=by ring
      _≤24*(k:ℝ)^4:=by linarith
     have I0:(0:ℝ)≤(k:ℝ)^4:=by positivity
     have PF:(0:ℝ)≤C*(C+1):=by positivity
     nlinarith
    have D9:(1/8:ℝ)*Real.log (N:ℝ)≤Real.log (P:ℝ):=by have h1:=ç (by positivity) sj;rwa[bb Ĝ]at h1
    have r2:(k:ℝ)^2/640000*Real.log (N:ℝ)≤((k:ℝ)^2/80000)*Real.log (P:ℝ):=by nlinarith[ĥ (k:ℝ)]
    have LG:10^11*(C*(C+1)+20)≤nh:=Ž _ _;have xU:676*(k:ℝ)^4*(C*(C+1)+20)≤676*(k:ℝ)^4*(c*(Real.log (N:ℝ)/r^2)):=by
     have h1:C*(C+1)+20≤c*(Real.log (N:ℝ)/r^2):=by have n4:c=1/(10^11):=rfl;rw[n4];nlinarith
     exact Ç h1 (by positivity)
    have r6:2*(676*(k:ℝ)^4*(c*(Real.log (N:ℝ)/r^2)))≤(k:ℝ)^2/640000*Real.log (N:ℝ):=by
     have n4:c=1/(10^11):=rfl;rw[n4];have Ap:(k:ℝ)^2≤49*r^2:=by nlinarith
     have jx:(k:ℝ)^2/r^2≤49:=(Č (by positivity)).2 Ap;have cM:2*(676*(k:ℝ)^4*(1/(10^11)*(Real.log (N:ℝ)/r^2)))=((k:ℝ)^2*Real.log (N:ℝ))*((1352/(10^11))*((k:ℝ)^2/r^2)):=by ring
     rw[cM];have uy:(1352/(10^11:ℝ))*((k:ℝ)^2/r^2)≤1/640000:=(Ç jx (by norm_num)).trans (by norm_num);exact(Ç uy (by positivity:0≤(k:ℝ)^2*Real.log (N:ℝ))).trans_eq (by ring)
    calc 2*(C*(k:ℝ)^3)*Real.log (C*(k:ℝ))+(2*(k:ℝ))*Real.log (100*(s:ℝ))-((k:ℝ)^2/80000)*Real.log (P:ℝ)≤676*(k:ℝ)^4*(C*(C+1)+20)-(k:ℝ)^2/640000*Real.log (N:ℝ):=sub_le_sub pl r2
    _≤676*(k:ℝ)^4*(c*(Real.log (N:ℝ)/r^2))-2*(676*(k:ℝ)^4*(c*(Real.log (N:ℝ)/r^2))):=sub_le_sub xU r6
    _=676*(k:ℝ)^4*-(c*(Real.log (N:ℝ)/r^2)):=by ring
   have ma:‖(∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))-(n:ℂ)^(-À*(τ:ℂ))*W‖≤(P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))):=by
    have cM:(∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))-(n:ℂ)^(-À*(τ:ℂ))*W=∑x∈az,∑y∈az,(((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))-(n:ℂ)^(-À*(τ:ℂ))*ı (∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1))):=by simp only[W,Ï,Ę]
    rw[cM];calc _≤∑x∈az,∑y∈az,‖((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))-(n:ℂ)^(-À*(τ:ℂ))*ı (∑j:ä k,α j*((x*y:ℕ):ℝ)^(j.1+1))‖:=(ď _ _).trans (È fun _ _=>ď _ _)
    _≤∑_x∈az,∑_y∈az,(2*(N:ℝ)^(-(1/2:ℝ))):=È fun x hx=>È fun y hy=>o9 x hx y hy
    _=(P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))):=by simp only[ù,Ħ,om];ring
   have fz:‖∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖≤‖(n:ℂ)^(-À*(τ:ℂ))*W‖+‖(∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))-(n:ℂ)^(-À*(τ:ℂ))*W‖:=by have:=Ų ((n:ℂ)^(-À*(τ:ℂ))*W) ((∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))-(n:ℂ)^(-À*(τ:ℂ))*W);simpa using this
   rw[Đ,show(n:ℂ)=((n:ℝ):ℂ)from rfl,ē Ň,show(-À*(τ:ℂ)).re=0 by simp,y6,ŀ]at fz;calc‖∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖≤‖W‖+‖(∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))-(n:ℂ)^(-À*(τ:ℂ))*W‖:=fz
   _≤(P:ℝ)^2*Ã (-(c*(Real.log (N:ℝ)/r^2)))+(P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))):=b5 uH ma
   _=(P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2)))):=by ring
  have kz:∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))=∑n∈Î N M,∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)):=by
   calc∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))=∑x∈az,∑n∈Î N M,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)):=Å rfl fun _ _=>ÿ
   _=∑n∈Î N M,∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)):=ÿ
  have Hc:‖(1/((P:ℂ)^2))*∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖≤(N:ℝ)*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2)))):=by
   rw[kz,Đ,ϭ,jL,x2,ģ];have g3:‖∑n∈Î N M,∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖≤(N:ℝ)*((P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2))))):=by
    calc _≤∑n∈Î N M,‖∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖:=ď _ _
    _≤∑_n∈Î N M,((P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2))))):=È bZ
    _=((Î N M).card:ℝ)*((P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2))))):=by simp[Ħ]
    _≤(N:ℝ)*((P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2))))):=by refine Ð ?_ (by positivity);rw[bT];exact_mod_cast(by omega:M-N≤N)
   calc 1/(P:ℝ)^2*‖∑n∈Î N M,∑x∈az,∑y∈az,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))‖≤1/(P:ℝ)^2*((N:ℝ)*((P:ℝ)^2*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2)))))):=by gcongr
   _=(N:ℝ)*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2)))):=by field_simp[ϖ.ne']
  have KT:‖fj‖≤2*(P:ℝ)^2+(N:ℝ)*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2)))):=by
   have h1:=Ų (fj-(1/((P:ℂ)^2))*∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ))) ((1/((P:ℂ)^2))*∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)));have h2:(fj-(1/((P:ℂ)^2))*∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))+((1/((P:ℂ)^2))*∑x∈az,∑y∈az,∑n∈Î N M,((n+x*y:ℕ):ℂ)^(-À*(τ:ℂ)))=fj:=by ring
   rw[h2]at h1;linarith
  have yS:(N:ℝ)^(-(1/2:ℝ))≤Ã (-(c*(Real.log (N:ℝ)/r^2))):=by
   rw[ê Ĝ];refine ï.2 ?_;have EX:c/r^2≤1/2:=by
    have oI:(1:ℝ)≤r^2:=by nlinarith
    have n4:c=1/(10^11):=rfl;rw[n4,Č (by positivity)];nlinarith
   have:c*(Real.log (N:ℝ)/r^2)=(c/r^2)*Real.log (N:ℝ):=by ring
   nlinarith
  have JX:(P:ℝ)^2≤(N:ℝ)*(N:ℝ)^(-(1/2:ℝ)):=by
   have h1:(P:ℝ)^2≤(N:ℝ)^(1/2:ℝ):=by
    calc(P:ℝ)^2≤((N:ℝ)^(1/4:ℝ))^2:=Í ϖ.le ob 2
    _=(N:ℝ)^(1/2:ℝ):=by rw[←Ñ,←û Ĝ.le];norm_num
   have h2:(N:ℝ)*(N:ℝ)^(-(1/2:ℝ))=(N:ℝ)^(1/2:ℝ):=by
    calc(N:ℝ)*(N:ℝ)^(-(1/2:ℝ))=(N:ℝ)^(1:ℝ)*(N:ℝ)^(-(1/2:ℝ)):=by rw[İ]
    _=(N:ℝ)^(1/2:ℝ):=by rw[←æ Ĝ];norm_num
   linarith
  have Op:(10:ℝ)≤ mr:=Ζ _ _;calc‖fj‖≤2*((N:ℝ)*(N:ℝ)^(-(1/2:ℝ)))+(N:ℝ)*(2*(N:ℝ)^(-(1/2:ℝ))+Ã (-(c*(Real.log (N:ℝ)/r^2)))):=by linarith
  _=4*(N:ℝ)*(N:ℝ)^(-(1/2:ℝ))+(N:ℝ)*Ã (-(c*(Real.log (N:ℝ)/r^2))):=by ring
  _≤4*(N:ℝ)*Ã (-(c*(Real.log (N:ℝ)/r^2)))+(N:ℝ)*Ã (-(c*(Real.log (N:ℝ)/r^2))):=by gcongr
  _=5*(N:ℝ)*Ã (-(c*(Real.log (N:ℝ)/r^2))):=by ring
  _≤ mr*(N:ℝ)*Ã (-(c*(Real.log (N:ℝ)/r^2))):=by gcongr;linarith
def é(s k:ℕ)(A:Ĉ ℕ):ℕ:=let Ϩ:=õ (fun _:ä s=>A);((Ϩ×ˢϨ).filter (fun xy=>∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j)).card
def ø(k N:ℕ)(A:Ĉ ℕ)(a:ä k→ä N):ℂ:=∑x∈A,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((x^(j.1+1):ℕ):ℂ))/(N:ℂ))
lemma jf(N:ℕ)(hN:1≤N)(v:ℤ)(hv:|v|<(N:ℤ)):(∑a:ä N,Ë (2*Ê*À*((a:ℕ):ℂ)*(v:ℂ)/(N:ℂ)))=if v=0 then(N:ℂ)else 0:=by
 split_ifs with h0;·subst h0;simp[ù,Š]
 ·set ω:ℂ:=Ë (2*Ê*À*(v:ℂ)/(N:ℂ));have g3:(∑a:ä N,Ë (2*Ê*À*((a:ℕ):ℂ)*(v:ℂ)/(N:ℂ)))=∑a∈Æ N,ω^a:=by rw[bX (fun a=>Ë (2*Ê*À*(a:ℂ)*(v:ℂ)/(N:ℂ)))];refine Å rfl fun a _=>?_;rw[←g9];congr 1;ring
  rw[g3];have ze:ω≠1:=by
   intro h1;rw[Complex.exp_eq_one_iff]at h1;rcases h1 with⟨m,hm⟩;have uP:(N:ℂ)≠0:=by exact_mod_cast(by omega:N≠0)
   have vi:(2*(Ê:ℂ)*À)≠0:=x4 (x4 two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) jm;have u8:(v:ℂ)=(m:ℂ)*(N:ℂ):=by
    have kr:(2*(Ê:ℂ)*À)*((v:ℂ)/(N:ℂ))=(2*(Ê:ℂ)*À)*(m:ℂ):=by
     have:2*(Ê:ℂ)*À*(v:ℂ)/(N:ℂ)=2*(Ê:ℂ)*À*((v:ℂ)/(N:ℂ)):=by ring
     rw[←this,hm];ring
    have vV:=cV vi kr;exact(lf uP).1 vV
   have l0:v=m*(N:ℤ):=by exact_mod_cast u8
   have tW:m≠0:=by intro f4;subst f4;simp at l0;exact h0 l0
   have h1:(N:ℤ)≤|m*(N:ℤ)|:=by rw[gf,Ŭ (by omega:(0:ℤ)<(N:ℤ))];have:1≤|m|:=Cr tW;nlinarith
   rw[←l0]at h1;omega
  have HF:ω^N=1:=by
   rw[←g9];have uP:(N:ℂ)≠0:=by exact_mod_cast(by omega:N≠0)
   have h1:(N:ℂ)*(2*(Ê:ℂ)*À*(v:ℂ)/(N:ℂ))=(v:ℂ)*(2*(Ê:ℂ)*À):=by field_simp[uP]
   rw[h1,ϑ]
  have i5:=geom_sum_mul ω N;rw[HF,lO]at i5;exact(nq.1 i5).resolve_right (PY.2 ze)
lemma eF(k N:ℕ)(hN:1≤N)(v:ä k→ℤ)(hv:∀j,|v j|<(N:ℤ)):(∑a:ä k→ä N,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*(v j:ℂ))/(N:ℂ)))=if∀j:ä k,v j=0 then((N:ℂ)^k)else 0:=by
 have dH:∀a:ä k→ä N,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*(v j:ℂ))/(N:ℂ))=∏j:ä k,Ë (2*Ê*À*((a j:ℕ):ℂ)*(v j:ℂ)/(N:ℂ)):=by intro a;rw[←kg,Ï,Ξ];congr 1;refine Å rfl fun j _=>by ring
 simp_rw[dH];rw[(fk (fun j(a:ä N)=>Ë (2*Ê*À*((a:ℕ):ℂ)*(v j:ℂ)/(N:ℂ)))).symm];have h1:(∏j:ä k,∑a:ä N,Ë (2*Ê*À*((a:ℕ):ℂ)*(v j:ℂ)/(N:ℂ)))=∏j:ä k,(if v j=0 then(N:ℂ)else 0):=Ŷ rfl fun j _=>jf N hN (v j) (hv j);rw[h1];split_ifs with A5;·simp[A5,Ι,Š]
 ·push Not at A5;rcases A5 with⟨gr,Eo⟩;exact Finset.prod_eq_zero (Ļ gr) (Ŧ Eo)
lemma eJ(s k P N:ℕ)(A:Ĉ ℕ)(hA:∀x∈A,x≤P)(hN:2*s*P^k+1≤N):(é s k A:ℝ)=(1/(N:ℝ)^k)*∑a:ä k→ä N,‖ø k N A a‖^(2*s):=by
 have CK:1≤N:=by omega
 have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
 set Ϩ:=õ (fun _:ä s=>A);have fB:∀a:ä k→ä N,((‖ø k N A a‖^(2*s):ℝ):ℂ)=∑xy∈Ϩ×ˢϨ,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*(((∑i:ä s,(xy.1 i)^(j.1+1):ℕ):ℤ)-((∑i:ä s,(xy.2 i)^(j.1+1):ℕ):ℤ):ℤ))/(N:ℂ)):=by
  intro a;have z9:((‖ø k N A a‖^(2*s):ℝ):ℂ)=(ø k N A a)^s*(Ŕ ℂ (ø k N A a))^s:=by rw[aC,Ś,←š,aL,ũ,Ś]
  rw[z9];have ϵ:(ø k N A a)^s=∑x∈Ϩ,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((∑i:ä s,(x i)^(j.1+1):ℕ):ℂ))/(N:ℂ)):=by
   unfold ø;have h1:(∑x∈A,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((x^(j.1+1):ℕ):ℂ))/(N:ℂ)))^s=∏_i:ä s,∑x∈A,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((x^(j.1+1):ℕ):ℂ))/(N:ℂ)):=by simp[Ι]
   rw[h1,bp];refine Å rfl fun x _=>?_;rw[←kg];congr 1;rw[←Ξ,←Ï,ÿ];congr 2;refine Å rfl fun j _=>?_;rw[←Ï];congr 1;push_cast;rfl
  have rV:(Ŕ ℂ (ø k N A a))^s=∑y∈Ϩ,Ë (-(2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((∑i:ä s,(y i)^(j.1+1):ℕ):ℂ))/(N:ℂ))):=by rw[←O0,ϵ,bN];refine Å rfl fun y _=>?_;rw[←κ];congr 1;simp only[Ck,bO,bN,Θ,ak,Gq,x5];ring
  rw[ϵ,rV,eh,←ϴ];refine Å rfl fun xy _=>?_;rw[←ę];congr 1;rw[←fJ,←jW,←bj,←Ę];congr 2;refine Å rfl fun j _=>?_;push_cast;ring
 have tf:((∑a:ä k→ä N,‖ø k N A a‖^(2*s):ℝ):ℂ)=(N:ℂ)^k*(é s k A:ℂ):=by
  rw[ai];simp_rw[fB];rw[ÿ];have bZ:∀xy∈Ϩ×ˢϨ,(∑a:ä k→ä N,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*(((∑i:ä s,(xy.1 i)^(j.1+1):ℕ):ℤ)-((∑i:ä s,(xy.2 i)^(j.1+1):ℕ):ℤ):ℤ))/(N:ℂ)))=if(∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j)then(N:ℂ)^k else 0:=by
   intro xy ea;have HQ:xy.1∈Ϩ:=(Õ.1 ea).1;have HP:xy.2∈Ϩ:=(Õ.1 ea).2;let v:ä k→ℤ:=fun j=>((∑i:ä s,(xy.1 i)^(j.1+1):ℕ):ℤ)-((∑i:ä s,(xy.2 i)^(j.1+1):ℕ):ℤ);have hv:∀j:ä k,|v j|<(N:ℤ):=fun j=>by
    have q9:∀z∈Ϩ,∑i:ä s,(z i)^(j.1+1)≤ s*P^k:=fun z hz=>by
     have MG:=Ģ.1 hz;calc
     ∑i:ä s,(z i)^(j.1+1)≤∑_i:ä s,P^k:=È fun i _=>by
      have MD:z i≤P:=hA (z i) (MG i);by_cases oO:P=0
      ·subst oO;have:z i=0:=by omega
       rw[this,fI (by omega)];exact ů _
      ·calc(z i)^(j.1+1)≤P^(j.1+1):=Ϛ MD _
       _≤P^k:=aG (by omega) (by omega)
     _=s*P^k:=by simp
    have OR:((∑i:ä s,(xy.1 i)^(j.1+1):ℕ):ℤ)≤((s*P^k:ℕ):ℤ):=by exact_mod_cast q9 xy.1 HQ
    have OK:((∑i:ä s,(xy.2 i)^(j.1+1):ℕ):ℤ)≤((s*P^k:ℕ):ℤ):=by exact_mod_cast q9 xy.2 HP
    have J2:2*(s*P^k)+1≤N:=by linarith
    have N_:2*((s*P^k:ℕ):ℤ)+1≤(N:ℤ):=by exact_mod_cast J2
    simp only[v];rw[vD];constructor<;>linarith
   rw[eF k N CK v hv];have nV:(∀j:ä k,v j=0)↔(∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j):=by
    constructor;·intro h j hj;have oL:=Ä.1 hj;have h0:=h ⟨j-1,by omega⟩;simp only[v,ge,Į oL.1]at h0;exact_mod_cast h0
    ·intro h j;simp only[v,ge];exact_mod_cast h (j.1+1) (Ä.2 ⟨by omega,by omega⟩)
   by_cases hc:∀j:ä k,v j=0;·rw[Η hc,Η (nV.1 hc)]
   ·rw[Ŧ hc,Ŧ (mt nV.2 hc)]
  rw[Å rfl bZ,v9,oA,eu,ù,Ħ];simp only[é];ring
 have te:(∑a:ä k→ä N,‖ø k N A a‖^(2*s))=(N:ℝ)^k*(é s k A:ℝ):=by
  have sJ:=Τ cZ tf;have ws:((N:ℂ)^k*(é s k A:ℂ)).re=(N:ℝ)^k*(é s k A:ℝ):=by
   have:((N:ℂ)^k*(é s k A:ℂ))=((((N:ℝ)^k*(é s k A:ℝ)):ℝ):ℂ):=by push_cast;ring
   rw[this,ŵ]
  rw[ŵ,ws]at sJ;exact sJ
 rw[te];field_simp[Ĝ.ne']
lemma dF{ι:Type*}(S:Ĉ ι)(z:ι→ℂ)(m:ℕ)(hm:1≤ m):‖∑r∈S,z r‖^m≤(S.card:ℝ)^(m-1)*∑r∈S,‖z r‖^m:=by
 by_cases hS:S.Nonempty
 ·have ϥ:(0:ℝ)<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have fc:=(O3 m).map_sum_le (t:=S) (w:=fun _=>(1:ℝ)/(S.card:ℝ)) (p:=fun r=>‖z r‖) (fun _ _=>by positivity) (by simp[ù,Ħ,ϥ.ne']) (fun _ _=>Ć _);simp only[Υ]at fc;rw[←Ï,←Ï,š]at fc;have fz:‖∑r∈S,z r‖^m≤(∑r∈S,‖z r‖)^m:=Í (Ć _) (ď _ _) m;have a7:=Ç fc (by positivity:(0:ℝ)≤(S.card:ℝ)^m);have h1:(S.card:ℝ)^m*((1/(S.card:ℝ))^m*(∑r∈S,‖z r‖)^m)=(∑r∈S,‖z r‖)^m:=by rw[one_div_pow];field_simp[ϥ.ne']
  have h2:(S.card:ℝ)^m*(1/(S.card:ℝ)*∑r∈S,‖z r‖^m)=(S.card:ℝ)^(m-1)*∑r∈S,‖z r‖^m:=by
   have fo:(S.card:ℝ)^m=(S.card:ℝ)^(m-1)*(S.card:ℝ):=by rw[←b1,Į hm]
   rw[fo];field_simp[ϥ.ne']
  rw[h1,h2]at a7;exact fz.trans a7
 ·rw[Ĳ.1 hS];simp[fI (by omega:m≠0)]
lemma eI(s k P p b:ℕ)(hp:1≤p)(A:Ĉ ℕ)(vd:∀x∈A,x≤P)(jy:∀x∈A,x%p=b):é s k A≤é s k (Â 1 (P/p+1)):=by
 set Gj:=õ (fun _:ä s=>A);set KC:=õ (fun _:ä s=>Â 1 (P/p+1));let f:(ä s→ℕ)×(ä s→ℕ)→(ä s→ℕ)×(ä s→ℕ):=fun xy=>(fun i=>xy.1 i/p+1,fun i=>xy.2 i/p+1);refine dK f ?_ ?_
 ·intro xy ea;simp only[Ϫ,Á,Õ,Gj,KC,Ģ]at ea⊢;rcases ea with⟨⟨h1,h2⟩,ψ⟩;refine⟨⟨fun i=>Ä.2 ⟨kd _,sD (dS (vd _ (h1 i))) 1⟩,fun i=>Ä.2 ⟨kd _,sD (dS (vd _ (h2 i))) 1⟩⟩,?_⟩;have jx:∀j:ℕ,j≤k→∑i:ä s,(xy.1 i/p)^j=∑i:ä s,(xy.2 i/p)^j:=by
   intro j;induction j using oW with
   |h j ih=>
    intro I4;by_cases wU:j=0;·subst wU;simp
    ·have C_:∀i:ä s,xy.1 i=b+p*(xy.1 i/p):=fun i=>by have:=lV (xy.1 i) p;rw[jy _ (h1 i)]at this;linarith
     have iP:∀i:ä s,xy.2 i=b+p*(xy.2 i/p):=fun i=>by have:=lV (xy.2 i) p;rw[jy _ (h2 i)]at this;linarith
     have E0:∀(z:ä s→ℕ),(∀i,z i=b+p*(z i/p))→∑i:ä s,(z i)^j=(∑r∈Æ j,(j.choose r)*b^(j-r)*p^r*∑i:ä s,(z i/p)^r)+p^j*∑i:ä s,(z i/p)^j:=by
      intro z hz;have kr:∑i:ä s,(z i)^j=∑i:ä s,∑r∈Æ (j+1),(p*(z i/p))^r*b^(j-r)*j.choose r:=by
       refine Å rfl fun i _=>?_;conv_lhs=>rw[hz i,qe,CR]
       simp only[HC]
      rw[kr,ÿ,Ā];congr 1;·refine Å rfl fun r _=>?_;rw[Ï];refine Å rfl fun i _=>?_;rw[š];ring
      ·rw[Ï];refine Å rfl fun i _=>?_;rw[š,Nat.sub_self,fK,Nat.choose_self];ring
     have Kg:=ψ j (Ä.2 ⟨by omega,I4⟩);rw[E0 xy.1 C_,E0 xy.2 iP]at Kg;have pr:∑r∈Æ j,(j.choose r)*b^(j-r)*p^r*∑i:ä s,(xy.1 i/p)^r=∑r∈Æ j,(j.choose r)*b^(j-r)*p^r*∑i:ä s,(xy.2 i/p)^r:=Å rfl fun r hr=>by have iJ:r<j:=á.1 hr;rw[ih r iJ (by omega)]
     rw[pr]at Kg;exact Nat.eq_of_mul_eq_mul_left (Ş (by omega:0<p) j) (Nat.add_left_cancel Kg)
  intro j hj;have oL:=Ä.1 hj;have cs:∀z:ä s→ℕ,∑i:ä s,(z i/p+1)^j=∑r∈Æ (j+1),(j.choose r)*∑i:ä s,(z i/p)^r:=by intro z;simp_rw[CR,oP,œ,HC];rw[ÿ];refine Å rfl fun r _=>by rw[Ï];refine Å rfl fun _ _=>by ring
  rw[cs xy.1,cs xy.2];refine Å rfl fun r hr=>?_;have KY:r≤j:=y8.1 (á.1 hr);rw[jx r (by omega)]
 ·intro qs o4 qr o3 kP;simp only[Ϫ,Á,Õ,Gj,Ģ]at o4 o3;simp only[f,lT]at kP;ext i
  ·have hd:qs.1 i/p=qr.1 i/p:=by have:=ϊ kP.1 i;omega
   have fo:=jy _ (o4.1.1 i);have oJ:=jy _ (o3.1.1 i);have h1:=ζ (qs.1 i) p;have h2:=ζ (qr.1 i) p;rw[←h1,←h2,hd,fo,oJ]
  ·have hd:qs.2 i/p=qr.2 i/p:=by have:=ϊ kP.2 i;omega
   have fo:=jy _ (o4.1.2 i);have oJ:=jy _ (o3.1.2 i);have h1:=ζ (qs.2 i) p;have h2:=ζ (qr.2 i) p;rw[←h1,←h2,hd,fo,oJ]
lemma Ϗ{R:Type*}[CommRing R]{ι:Type*}(S:Ĉ ι)(u:ι→R):∀m≤S.card,(∏i∈S,(ò-í (u i))).coeff (S.card-m)=(∏i∈S,(1-í (u i)*ò)).coeff m:=by
 induction S using ϓ with
 |empty=>
  intro m hm;simp only[jp]at hm;have f4:m=0:=by omega
  subst f4;simp
 |@insert a S ha ih=>
  intro m hm;rw[ϰ ha]at hm;rw[ϰ ha,ś ha,ś ha];set P:=∏i∈S,(ò-í (u i));set Q:=∏i∈S,(1-í (u i)*ò);have pP:P.natDegree≤S.card:=by refine(c5 S (fun i=>ò-í (u i))).trans ?_;refine(È (s:=S) (f:=fun i=>(ò-í (u i)).natDegree) (g:=fun _=>1) fun _ _=>(dm _ _).trans (ni dW (by rw[e5];exact ů _))).trans (by rw[ù,Υ,œ])
  have JS:Q.natDegree≤S.card:=by refine(c5 S (fun i=>1-í (u i)*ò)).trans ?_;refine(È (s:=S) (f:=fun i=>(1-í (u i)*ò).natDegree) (g:=fun _=>1) fun _ _=>(dm _ _).trans (ni (by rw[L4];exact ů _) ((L5).trans (by rw[e5,lN];exact dW)))).trans (by rw[ù,Υ,œ])
  have BE:((ò-í (u a))*P).coeff (S.card+1-m)=(if m≤S.card then P.coeff (S.card-m)else 0)-u a*(if 1≤ m then P.coeff (S.card-(m-1))else 0):=by
   rw[OX,mv,show ò*P=ò^1*P by simp,dn,ce];congr 1
   ·by_cases tX:m≤S.card;·rw[Η tX,Η (by omega:1≤S.card+1-m)];congr 1;omega
    ·rw[Ŧ tX,Ŧ (by omega:¬(1≤S.card+1-m))]
   ·by_cases fo:1≤ m;·rw[Η fo];congr 2;omega
    ·have f4:m=0:=by omega
     subst f4;rw[Ŧ (by omega),bu];have:P.coeff (S.card+1)=0:=ϕ (by omega);simp[this]
  have JR:((1-í (u a)*ò)*Q).coeff m=(if m≤S.card then Q.coeff m else 0)-u a*(if 1≤ m then Q.coeff (m-1)else 0):=by
   rw[OX,ŀ,ρ,mv,ce,show ò*Q=ò^1*Q by simp,dn];congr 1;by_cases tX:m≤S.card;·rw[Η tX]
   ·rw[Ŧ tX];exact ϕ (by omega)
  rw[BE,JR];congr 1
  ·by_cases tX:m≤S.card;·rw[Η tX,Η tX,ih m tX]
   ·rw[Ŧ tX,Ŧ tX]
  ·congr 1;by_cases fo:1≤ m;·rw[Η fo,Η fo,ih (m-1) (by omega)]
   ·rw[Ŧ fo,Ŧ fo]
lemma bQ(k p:ℕ)[Fact p.Prime](Am:k<p)(u w:ä k→ϗ p)(ϵ:∀j∈Â 1 k,∑i:ä k,(u i)^j=∑i:ä k,(w i)^j):ì.val.map u=ì.val.map w:=by
 let R:(ä k→ϗ p)→Cq (ϗ p):=fun v=>∏i:ä k,(1-í (v i)*ò);have qM:∀(v:ä k→ϗ p)(m:ℕ),1≤ m→m≤k→(m:ϗ p)*(R v).coeff m=-∑j∈Æ m,(R v).coeff (m-1-j)*(∑i:ä k,(v i)^(j+1)):=by
  intro v m fo Ad;let Q:ä k→Cq (ϗ p):=fun i=>∏r∈ì.erase i,(1-í (v r)*ò);have Fq:∀i:ä k,(1-í (v i)*ò)*Q i=R v:=fun i=>cY ì (fun r=>1-í (v r)*ò) (Ļ i);have pD:(R v).derivative=∑i:ä k,(-í (v i))*Q i:=by
   have nH:∀(S:Ĉ (ä k))(g:ä k→Cq (ϗ p)),(∏i∈S,g i).derivative=∑i∈S,(g i).derivative*∏r∈S.erase i,g r:=by intro S g;induction S using ϓ with|empty=>simp|@insert a s ha ih=>rw[ś ha,kc,ih,Ċ ha,qj ha,Ï];congr 1;refine Å rfl fun i hi=>?_;have NB:i≠a:=fun h=>ha (h▸hi);rw[Finset.erase_insert_of_ne NB.symm,ś (by simp[ha])];ring
   dsimp only[R];rw[nH];refine Å rfl fun i _=>?_;have hd:(1-í (v i)*ò).derivative=-í (v i):=by simp[Mb,kc]
   rw[hd]
  have i5:∀i:ä k,R v*(-∑j∈Æ k,í ((v i)^(j+1))*ò^j)=(-í (v i))*Q i+ò^k*(í ((v i)^(k+1))*Q i):=by
   intro i;have h1:(1-í (v i)*ò)*(∑j∈Æ k,(í (v i)*ò)^j)=1-(í (v i)*ò)^k:=by
    have:=OZ (í (v i)*ò) k;calc(1-í (v i)*ò)*(∑j∈Æ k,(í (v i)*ò)^j)=-((í (v i)*ò-1)*∑j∈Æ k,(í (v i)*ò)^j):=by ring
    _=-((í (v i)*ò)^k-1):=by rw[this]
    _=1-(í (v i)*ò)^k:=by ring
   have h2:∑j∈Æ k,í ((v i)^(j+1))*ò^j=í (v i)*∑j∈Æ k,(í (v i)*ò)^j:=by rw[Ï];refine Å rfl fun j _=>?_;rw[š,←oU,←ρ,←oV,jX]
   rw[h2,←Fq i];calc(1-í (v i)*ò)*Q i*(-(í (v i)*∑j∈Æ k,(í (v i)*ò)^j))=(-í (v i)*Q i)*((1-í (v i)*ò)*∑j∈Æ k,(í (v i)*ò)^j):=by ring
   _=(-í (v i)*Q i)*(1-(í (v i)*ò)^k):=by rw[h1]
   _=(-í (v i))*Q i+ò^k*(í ((v i)^(k+1))*Q i):=by rw[š,←oU,jX,oV];ring
  have DO:R v*(-∑j∈Æ k,í (∑i:ä k,(v i)^(j+1))*ò^j)=(R v).derivative+ò^k*(∑i:ä k,í ((v i)^(k+1))*Q i):=by
   have hL:R v*(-∑j∈Æ k,í (∑i:ä k,(v i)^(j+1))*ò^j)=∑i:ä k,R v*(-∑j∈Æ k,í ((v i)^(j+1))*ò^j):=by rw[←Ï];congr 1;rw[nt];congr 1;rw[ÿ];refine Å rfl fun j _=>?_;rw[bN,ĸ]
   rw[hL,Å rfl fun i _=>i5 i,ü,←pD,←Ï]
  have ux:=Τ (fun f=>f.coeff (m-1)) DO;have Ic:((R v).derivative+ò^k*∑i:ä k,í ((v i)^(k+1))*Q i).coeff (m-1)=(m:ϗ p)*(R v).coeff m:=by
   rw[Mg,Mf,dn,Ŧ (by omega:¬(k≤ m-1)),eu,Į fo,ġ];have as:((m-1:ℕ):ϗ p)+1=(m:ϗ p):=by rw[←Ţ (R:=ϗ p),←ţ,Į fo]
   rw[as]
  have t5:(R v*(-∑j∈Æ k,í (∑i:ä k,(v i)^(j+1))*ò^j)).coeff (m-1)=-∑j∈Æ m,(R v).coeff (m-1-j)*(∑i:ä k,(v i)^(j+1)):=by
   rw[CO,Md,Me,←Ml,Mm];congr 1;simp only[Prod.fst_swap,Prod.snd_swap,Nat.succ_eq_add_one,Į fo];refine Å rfl fun j hj=>?_;have G1:j< m:=á.1 hj;have I4:j<k:=î G1 Ad;congr 1;rw[L6,av j];·rw[ce,lt,Η rfl,œ]
   ·intro r _ Ib;rw[ce,lt,Ŧ Ib.symm,bu]
   ·intro dc;exact absurd (á.2 I4) dc
  rw[t5,Ic]at ux;exact ux.symm
 have uM:∀m≤k,(R u).coeff m=(R w).coeff m:=by
  intro m;induction m using oW with
  |h m ih=>
   intro Ad;by_cases f4:m=0;·subst f4;simp only[R,Mc,L8,L7,L9,L_,Ma,L',bu,es,oB]
   ·have fo:1≤ m:=by omega
    have h1:=qM u m fo Ad;have h2:=qM w m fo Ad;have Ϙ:∑j∈Æ m,(R u).coeff (m-1-j)*(∑i:ä k,(u i)^(j+1))=∑j∈Æ m,(R w).coeff (m-1-j)*(∑i:ä k,(w i)^(j+1)):=by refine Å rfl fun j hj=>?_;have G1:j< m:=á.1 hj;rw[ih (m-1-j) (by omega) (by omega),ϵ (j+1) (Ä.2 ⟨by omega,by omega⟩)]
    have tW:(m:ϗ p)≠0:=by intro h0;have eo:p∣m:=(nr m p).1 h0;have:=bd (by omega) eo;omega
    exact cV tW (by rw[h1,h2,Ϙ])
 set Pu:=∏i:ä k,(ò-í (u i));set Pw:=∏i:ä k,(ò-í (w i));have pP:∀v:ä k→ϗ p,(∏i:ä k,(ò-í (v i))).natDegree≤k:=fun v=>by refine(c5 ì (fun i=>ò-í (v i))).trans ?_;refine(È (f:=fun i=>(ò-í (v i)).natDegree) (g:=fun _=>1) fun _ _=>(dm _ _).trans (ni dW (by rw[e5];exact ů _))).trans (by rw[ù,Γ,Š,Υ,œ])
 have Fx:Pu=Pw:=by
  ext d;by_cases NP:d≤k;·have h1:=Ϗ ì u (k-d) (by simp);have h2:=Ϗ ì w (k-d) (by simp);simp only[Γ,Š,Nat.sub_sub_self NP]at h1 h2;rw[h1,h2,uM (k-d) (by omega)]
  ·rw[ϕ (jG (pP u) (by omega)),ϕ (jG (pP w) (by omega))]
 have tu:∀v:ä k→ϗ p,(∏i:ä k,(ò-í (v i))).roots=ì.val.map v:=by intro v;have ϯ:(∏i:ä k,(ò-í (v i)))≠0:=fr.2 fun i _=>Mh (v i);rw[L1 (fun i=>ò-í (v i)) ì ϯ];simp[L2]
 rw[←tu u,←tu w];exact Τ L3 Fx
lemma cd(k p P:ℕ)[Fact p.Prime](hk:1≤k)(Am:k<p)(Fu:P≤p^k)(b:ℤ)(u:ä k→ℕ)(ky:bU (fun i:ä k=>(u i:ϗ p))):let Ϩ:=õ (fun _:ä k=>Â 1 P);(Ϩ.filter (fun w=>∀j∈Â 1 k,((p:ℤ)^j)∣((∑i:ä k,((w i:ℤ)-b)^j)-(∑i:ä k,((u i:ℤ)-b)^j)))).card≤k^k*p^(k*(k-1)/2):=by
 intro Ϩ;classical
  have Κ:0<p:=(Mn:p.Prime).pos;set Sk:=Ϩ.filter (fun w=>∀j∈Â 1 k,((p:ℤ)^j)∣((∑i:ä k,((w i:ℤ)-b)^j)-(∑i:ä k,((u i:ℤ)-b)^j)));let proj:∀m:ℕ,(ä k→ℕ)→(ä k→ä (p^m)):=fun m w i=>⟨w i%p^m,cz _ (Ş Κ m)⟩;let T:∀m:ℕ,Ĉ (ä k→ä (p^m)):=fun m=>Sk.image (proj m);have Bf:Sk.card=(T k).card:=by
   symm;refine Ľ fun za yj wc yi ψ=>?_;simp only[Sk,Ϫ,Á]at yj yi;have h1:=Ģ.1 yj.1;have h2:=Ģ.1 yi.1;ext i;have Jd:=Ä.1 (h1 i);have Jc:=Ä.1 (h2 i);have r5:za i%p^k=wc i%p^k:=by have:=Τ (fun f=>(f i).1) ψ;exact this
   by_cases D6:za i<p^k
   ·by_cases Ah:wc i<p^k;·rwa[aq D6,aq Ah]at r5
    ·have MK:wc i=p^k:=by omega
     rw[MK,Gu,aq D6]at r5;omega
   ·have ML:za i=p^k:=by omega
    by_cases Ah:wc i<p^k;·rw[ML,Gu,aq Ah]at r5;omega
    ·omega
  have q':∀v∈T 1,bU (fun i:ä k=>((v i:ℕ):ϗ p))∧∀i:ä k,((v i:ℕ):ϗ p)∈ì.image (fun r:ä k=>(u r:ϗ p)):=by
   intro v hv;rcases Ö.1 hv with⟨w,hw,rfl⟩;simp only[Sk,Á]at hw;have wf:=hw.2;have rU:∀j∈Â 1 k,∑i:ä k,(((proj 1 w i:ℕ):ϗ p)-(b:ϗ p))^j=∑i:ä k,((u i:ϗ p)-(b:ϗ p))^j:=by intro j hj;have oL:=Ä.1 hj;have eo:=wf j hj;have pn:(p:ℤ)∣((∑i:ä k,((w i:ℤ)-b)^j)-(∑i:ä k,((u i:ℤ)-b)^j)):=c4 (iz (p:ℤ) (by omega)) eo;have h0:(((∑i:ä k,((w i:ℤ)-b)^j)-(∑i:ä k,((u i:ℤ)-b)^j):ℤ):ϗ p)=0:=(jJ _ _).2 pn;rw[Gz,ge]at h0;simp only[Gy,qh,Gz,gc]at h0;convert h0 using 1;refine Å rfl fun i _=>?_;simp only[proj,lP,vY]
   have D5:=bQ k p Am (fun i=>((proj 1 w i:ℕ):ϗ p)-(b:ϗ p)) (fun i=>(u i:ϗ p)-(b:ϗ p)) rU;have K7:ì.val.map (fun i:ä k=>((proj 1 w i:ℕ):ϗ p))=ì.val.map (fun i:ä k=>(u i:ϗ p)):=by have h1:=Τ (P4 (fun z:ϗ p=>z+(b:ϗ p))) D5;simp only[P3,P6,qa]at h1;exact h1
   constructor
   ·have nM:(ì.val.map (fun i:ä k=>(u i:ϗ p))).Nodup:=ì.nodup.map ky;rw[←K7]at nM;have ϥ:(ì.image (fun i:ä k=>((proj 1 w i:ℕ):ϗ p))).card=(ì:Ĉ (ä k)).card:=by change(ì.val.map (fun i:ä k=>((proj 1 w i:ℕ):ϗ p))).toFinset.card=_;rw[P2 nM,P5,Finset.card_val]
    intro iO iN ψ;exact Finset.card_image_iff.1 ϥ (Ļ iO) (Ļ iN) ψ
   ·intro i;have lD:((proj 1 w i:ℕ):ϗ p)∈ì.val.map (fun r:ä k=>(u r:ϗ p)):=by rw[←K7];exact rz.2 ⟨i,Ļ i,rfl⟩
    rcases rz.1 lD with⟨r,_,hr⟩;exact Ö.2 ⟨r,Ļ r,hr⟩
  have uJ:(T 1).card≤k^k:=by
   set U:=ì.image (fun r:ä k=>(u r:ϗ p));have xq:U.card≤k:=(Ũ).trans (by simp);let g:(ä k→ä (p^1))→(ä k→ϗ p):=fun v i=>((v i:ℕ):ϗ p);have AD:ap g (T 1):=fun e7 _ e6 _ ψ=>by
    ext i;have hi:=ϊ ψ i;simp only[g]at hi;have h1:(e7 i).1<p:=by have:=(e7 i).2;simpa using this
    have h2:(e6 i).1<p:=by have:=(e6 i).2;simpa using this
    have nA:=Τ rx hi;rw[dk,dk,aq h1,aq h2]at nA;exact nA
   have AB:(T 1).image g⊆õ (fun _:ä k=>U):=by intro z hz;rcases Ö.1 hz with⟨v,hv,rfl⟩;exact Ģ.2 fun i=>(q' v hv).2 i
   calc(T 1).card=((T 1).image g).card:=(Ľ AD).symm
    _≤(õ (fun _:ä k=>U)).card:=ą AB
    _=U.card^k:=by simp[an,Ι]
    _≤k^k:=Ϛ xq k
  have dG:∀m:ℕ,1≤ m→m<k→(T (m+1)).card≤p^m*(T m).card:=by
   intro m fo Ad;let lY:(ä k→ä (p^(m+1)))→(ä k→ä (p^m)):=fun v i=>⟨(v i).1%p^m,cz _ (Ş Κ m)⟩;have sT:∀v∈T (m+1),lY v∈T m:=fun v hv=>by rcases Ö.1 hv with⟨w,hw,rfl⟩;refine Ö.2 ⟨w,hw,?_⟩;ext i;simp only[lY,proj,vG _ (x1 p (sB m))]
   have kO:(T (m+1)).card=∑x∈T m,((T (m+1)).filter (fun v=>lY v=x)).card:=by
    rw[←ϔ];·congr 1;ext v;simp only[ð,Á];exact⟨fun hv=>⟨lY v,sT v hv,hv,rfl⟩,fun⟨_,_,hv,_⟩=>hv⟩
    ·intro my _ o1 _ ϯ;exact ŗ.2 fun _ _ h1 h2=>ϯ (h1.symm.trans h2)
   rw[kO];calc∑x∈T m,((T (m+1)).filter (fun v=>lY v=x)).card≤∑_x∈T m,p^m:=È fun x hx=>?_
    _=p^m*(T m).card:=by simp[ġ]
   set F:=(T (m+1)).filter (fun v=>lY v=x);have zp:bU (fun i:ä k=>((x i:ℕ):ϗ p)):=by
    rcases Ö.1 hx with⟨w,hw,rfl⟩;have MP:proj 1 w∈T 1:=Ö.2 ⟨w,hw,rfl⟩;have h1:=(q' (proj 1 w) MP).1;intro iO iN ψ;apply h1;have yD:∀i,(((proj m w i:ℕ):ϗ p))=((proj 1 w i:ℕ):ϗ p):=fun i=>by simp only[proj,lP];rw[←vY (w i%p^m) p,vG (w i) (iz p (by omega))]
    dsimp only at ψ;rw[yD iO,yD iN]at ψ;exact ψ
   let CZ:ä k→ϗ p:=fun i=>((x i:ℕ):ϗ p)-(b:ϗ p);let V:Matrix (ä k) (ä k) (ϗ p):=Matrix.vandermonde CZ;have JP:V.det≠0:=by rw[Matrix.det_vandermonde];refine fr.2 fun i _=>fr.2 fun j hj=>?_;have NA:i<j:=(Finset.mem_Ioi.1 hj);exact PY.2 fun h=>(ne_of_lt NA) (zp (Ch h.symm))
   have xp:V.transpose.det≠0:=by rwa[Matrix.det_transpose]
   let gE:(ä k→ä (p^(m+1)))→(ä k→ϗ p):=fun v i=>(((v i).1/p^m:ℕ):ϗ p);let trunc:(ä k→ä (p^(m+1)))→(ä m→ϗ p):=fun v j=>(V.transpose.mulVec (gE v)) ⟨j.1,lt_trans j.2 Ad⟩;have o8:ap trunc F:=by
    intro e7 yl e6 yk H0;have zs:=Á.1 yl;have zr:=Á.1 yk;have r4:V.transpose.mulVec (gE e7-gE e6)=0:=by
     ext j;by_cases G1:j.1< m
     ·have kl:(V.transpose.mulVec (gE e7)) j=(V.transpose.mulVec (gE e6)) j:=by have:=ϊ H0 ⟨j.1,G1⟩;exact this
      simp[Matrix.mulVec_sub,kl]
     ·set d:=j.1+1;have gx:m+1≤d:=by omega
      have i7:d≤k:=by omega
      have ui:∀v∈F,((p:ℤ)^(m+1))∣((∑i:ä k,(((x i).1:ℤ)-b)^d)+(d:ℤ)*(p:ℤ)^m*(∑i:ä k,(((x i).1:ℤ)-b)^j.1*((v i).1/p^m:ℤ))-(∑i:ä k,((u i:ℤ)-b)^d)):=by
       intro v hv;have KS:=Á.1 hv;rcases Ö.1 KS.1 with⟨w,hw,rfl⟩;simp only[Sk,Á]at hw;have Db:=hw.2 d (Ä.2 ⟨by omega,i7⟩);have nI:((p:ℤ)^(m+1))∣((p:ℤ)^d):=x1 (p:ℤ) gx;have h1:((p:ℤ)^(m+1))∣((∑i:ä k,((w i:ℤ)-b)^d)-(∑i:ä k,((u i:ℤ)-b)^d)):=c4 nI Db;have h2:((p:ℤ)^(m+1))∣((∑i:ä k,((w i:ℤ)-b)^d)-(∑i:ä k,(((proj (m+1) w i).1:ℤ)-b)^d)):=by
        rw[←Ę];refine g1 fun i _=>?_;have Aa:((p:ℤ)^(m+1))∣(((w i:ℤ)-b)-(((proj (m+1) w i).1:ℤ)-b)):=by
         rw[sub_sub_sub_cancel_right];simp only[proj];have CE:=Int.emod_add_mul_ediv (w i:ℤ) ((p:ℤ)^(m+1));refine⟨(w i:ℤ)/((p:ℤ)^(m+1)),?_⟩;have as:((w i%p^(m+1):ℕ):ℤ)=(w i:ℤ)%((p:ℤ)^(m+1)):=by push_cast;rfl
         linarith
        exact c4 Aa (sub_dvd_pow_sub_pow _ _ d)
       have h3:((p:ℤ)^(m+1))∣((∑i:ä k,(((proj (m+1) w i).1:ℤ)-b)^d)-((∑i:ä k,(((x i).1:ℤ)-b)^d)+(d:ℤ)*(p:ℤ)^m*(∑i:ä k,(((x i).1:ℤ)-b)^j.1*((proj (m+1) w i).1/p^m:ℤ)))):=by
        have Ϙ:(∑i:ä k,(((proj (m+1) w i).1:ℤ)-b)^d)-((∑i:ä k,(((x i).1:ℤ)-b)^d)+(d:ℤ)*(p:ℤ)^m*(∑i:ä k,(((x i).1:ℤ)-b)^j.1*((proj (m+1) w i).1/p^m:ℤ)))=∑i:ä k,((((proj (m+1) w i).1:ℤ)-b)^d-(((x i).1:ℤ)-b)^d-(d:ℤ)*(p:ℤ)^m*((((x i).1:ℤ)-b)^j.1*((proj (m+1) w i).1/p^m:ℤ))):=by rw[Ï,←ü,←Ę];refine Å rfl fun i _=>by ring
        rw[Ϙ];refine g1 fun i _=>?_;have Ct:(proj (m+1) w i).1%p^m=(x i).1:=by have:=Τ (fun f=>(f i).1) KS.2;exact this
        have i6:(((proj (m+1) w i).1:ℤ)-b)=(((x i).1:ℤ)-b)+(p:ℤ)^m*((proj (m+1) w i).1/p^m:ℤ):=by
         have nO:=lV (proj (m+1) w i).1 (p^m);rw[Ct]at nO;have hZ:(((x i).1+p^m*((proj (m+1) w i).1/p^m):ℕ):ℤ)=((proj (m+1) w i).1:ℤ):=by exact_mod_cast nO
         rw[ţ,Ğ,a9,lj,a9]at hZ;linarith
        rw[i6,qe (((x i).1:ℤ)-b),CR];have pb:∀(f9 nd:ℤ),(∑r∈Æ (d+1),f9^r*nd^(d-r)*(d.choose r:ℤ))=nd^d+(d:ℤ)*f9*nd^j.1+∑r∈(Æ (d+1)).filter (fun r=>2≤r),f9^r*nd^(d-r)*(d.choose r:ℤ):=by
         intro f9 nd;have tE:Æ (d+1)=insert 0 (insert 1 ((Æ (d+1)).filter (fun r=>2≤r))):=by ext r;simp only[á,ċ,Á];omega
         conv_lhs=>rw[tE]
         rw[Ċ (by simp),Ċ (by simp)];have oN:d-1=j.1:=by omega
         simp only[fK,ŀ,Gt,Nat.choose_zero_right,Ţ,œ,lP,oN,Nat.choose_one_right];ring
        rw[pb];have cr:((((x i).1:ℤ)-b)^d+(d:ℤ)*((p:ℤ)^m*((proj (m+1) w i).1/p^m:ℤ))*(((x i).1:ℤ)-b)^j.1+∑r∈(Æ (d+1)).filter (fun r=>2≤r),((p:ℤ)^m*((proj (m+1) w i).1/p^m:ℤ))^r*(((x i).1:ℤ)-b)^(d-r)*(d.choose r:ℤ))-(((x i).1:ℤ)-b)^d-(d:ℤ)*(p:ℤ)^m*((((x i).1:ℤ)-b)^j.1*((proj (m+1) w i).1/p^m:ℤ))=∑r∈(Æ (d+1)).filter (fun r=>2≤r),((p:ℤ)^m*((proj (m+1) w i).1/p^m:ℤ))^r*(((x i).1:ℤ)-b)^(d-r)*(d.choose r:ℤ):=by ring
        rw[cr];refine g1 fun r hr=>?_;have Ii:2≤r:=(Á.1 hr).2;rw[š,←aC];exact ka (ka (ka (x1 (p:ℤ) (by nlinarith)) _) _) _
       obtain⟨c1,EY⟩:=h1;obtain⟨c2,Jz⟩:=h2;obtain⟨c3,Pt⟩:=h3;exact⟨c1-c2-c3,by linarith⟩
      have nE:=dvd_sub (ui e7 yl) (ui e6 yk);have pc:((∑i:ä k,(((x i).1:ℤ)-b)^d)+(d:ℤ)*(p:ℤ)^m*(∑i:ä k,(((x i).1:ℤ)-b)^j.1*((e7 i).1/p^m:ℤ))-(∑i:ä k,((u i:ℤ)-b)^d))-((∑i:ä k,(((x i).1:ℤ)-b)^d)+(d:ℤ)*(p:ℤ)^m*(∑i:ä k,(((x i).1:ℤ)-b)^j.1*((e6 i).1/p^m:ℤ))-(∑i:ä k,((u i:ℤ)-b)^d))=(p:ℤ)^m*((d:ℤ)*∑i:ä k,(((x i).1:ℤ)-b)^j.1*(((e7 i).1/p^m:ℤ)-((e6 i).1/p^m:ℤ))):=by
       have d5:((∑i:ä k,(((x i).1:ℤ)-b)^d)+(d:ℤ)*(p:ℤ)^m*(∑i:ä k,(((x i).1:ℤ)-b)^j.1*((e7 i).1/p^m:ℤ))-(∑i:ä k,((u i:ℤ)-b)^d))-((∑i:ä k,(((x i).1:ℤ)-b)^d)+(d:ℤ)*(p:ℤ)^m*(∑i:ä k,(((x i).1:ℤ)-b)^j.1*((e6 i).1/p^m:ℤ))-(∑i:ä k,((u i:ℤ)-b)^d))=(p:ℤ)^m*((d:ℤ)*((∑i:ä k,(((x i).1:ℤ)-b)^j.1*((e7 i).1/p^m:ℤ))-(∑i:ä k,(((x i).1:ℤ)-b)^j.1*((e6 i).1/p^m:ℤ)))):=by ring
       rw[d5,←Ę];congr 2;refine Å rfl fun i _=>by ring
      rw[pc,b1]at nE;have z5:(p:ℤ)≠0:=by exact_mod_cast Κ.ne'
      have pn:(p:ℤ)∣((d:ℤ)*∑i:ä k,(((x i).1:ℤ)-b)^j.1*(((e7 i).1/p^m:ℤ)-((e6 i).1/p^m:ℤ))):=(mul_dvd_mul_iff_left (np m z5)).1 nE;have zn:(((d:ℤ)*∑i:ä k,(((x i).1:ℤ)-b)^j.1*(((e7 i).1/p^m:ℤ)-((e6 i).1/p^m:ℤ)):ℤ):ϗ p)=0:=(jJ _ _).2 pn;have EO:(d:ϗ p)≠0:=by intro h0;have:=bd (by omega) ((nr d p).1 h0);omega
      have HM:(d:ϗ p)*∑i:ä k,(((x i).1:ϗ p)-(b:ϗ p))^j.1*((((e7 i).1/p^m:ℕ):ϗ p)-(((e6 i).1/p^m:ℕ):ϗ p))=0:=by convert zn using 1;push_cast;congr 1;refine Å rfl fun i _=>?_;congr 1;rw[←a9,←lj,←lj,gc,gc]
      have Dq:(∑i:ä k,(((x i).1:ϗ p)-(b:ϗ p))^j.1*((((e7 i).1/p^m:ℕ):ϗ p)-(((e6 i).1/p^m:ℕ):ϗ p)))=0:=(nq.1 HM).resolve_left EO;simpa only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,V,Matrix.vandermonde_apply,CZ,gE,gW,Pi.zero_apply]using Dq
    have xa:gE e7=gE e6:=by
     have ny:gE e7-gE e6=0:=by have h1:=Τ (V.transpose⁻¹.mulVec) r4;rw[Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 xp),Matrix.one_mulVec,Matrix.mulVec_zero]at h1;exact h1
     exact ge.1 ny
    ext i;have q2:∀v:ä k→ä (p^(m+1)),(v i).1/p^m<p:=fun v=>by rw[Nat.div_lt_iff_lt_mul (Ş Κ m),←jX];exact(v i).2
    have mY:(e7 i).1/p^m=(e6 i).1/p^m:=by have hi:=Τ rx (ϊ xa i);simp only[gE,dk,aq (q2 e7),aq (q2 e6)]at hi;exact hi
    have wI:(e7 i).1%p^m=(e6 i).1%p^m:=by have h1:=Τ (fun f=>(f i).1) zs.2;have h2:=Τ (fun f=>(f i).1) zr.2;exact h1.trans h2.symm
    have oN:=ζ (e7 i).1 (p^m);have q5:=ζ (e6 i).1 (p^m);rw[←oN,←q5,mY,wI]
   calc F.card=(F.image trunc).card:=(Ľ o8).symm
    _≤Fintype.card (ä m→ϗ p):=Finset.card_le_univ _
    _=p^m:=by simp[sF,ZMod.card]
  have N4:∀m:ℕ,1≤ m→m≤k→(T m).card≤k^k*p^(m*(m-1)/2):=by
   intro m fo Ad;induction m with
   |zero=>omega
   |succ r ih=>
    by_cases qK:r=0;·subst qK;simpa using uJ
    ·have oI:1≤r:=by omega
     have h1:=dG r oI (by omega);have h2:=ih oI (by omega);have cS:r+r*(r-1)/2=(r+1)*r/2:=by
      have EH:2∣r*(r-1):=by
       rcases y_ r with⟨t,ht⟩|⟨t,ht⟩;·exact⟨t*(r-1),by rw[ht];ring⟩
       ·exact⟨r*t,by rw[show r-1=2*t by omega];ring⟩
      have a7:2*(r+r*(r-1)/2)=(r+1)*r:=by rw[dx,đ EH];cases r with|zero=>omega|succ q=>simp;ring
      omega
     calc(T (r+1)).card≤p^r*(T r).card:=h1
      _≤p^r*(k^k*p^(r*(r-1)/2)):=Nat.mul_le_mul_left _ h2
      _=k^k*p^(r+r*(r-1)/2):=by rw[eb];ring
      _=k^k*p^((r+1)*r/2):=by rw[cS]
  rw[Bf];exact N4 k hk b4
lemma f_(s k:ℕ)(A:Ĉ ℕ)(c:ä k→ℤ):let Ϩ:=õ (fun _:ä s=>A);((Ϩ×ˢϨ).filter (fun vy=>∀j:ä k,((∑i:ä s,(vy.1 i)^(j.1+1):ℕ):ℤ)-((∑i:ä s,(vy.2 i)^(j.1+1):ℕ):ℤ)=c j)).card≤é s k A:=by
 intro Ϩ;let Φ:(ä s→ℕ)→(ä k→ℤ):=fun v j=>((∑i:ä s,(v i)^(j.1+1):ℕ):ℤ);set br:=Ϩ.image Φ;let r:(ä k→ℤ)→ℕ:=fun μ=>(Ϩ.filter (fun v=>Φ v=μ)).card;have n3:((Ϩ×ˢϨ).filter (fun vy=>∀j:ä k,Φ vy.1 j-Φ vy.2 j=c j)).card=∑μ∈br,r μ*r (μ-c):=by
  have cM:(Ϩ×ˢϨ).filter (fun vy=>∀j:ä k,Φ vy.1 j-Φ vy.2 j=c j)=br.biUnion (fun μ=>(Ϩ.filter (fun v=>Φ v=μ))×ˢ(Ϩ.filter (fun y=>Φ y=μ-c))):=by
   ext⟨v,y⟩;simp only[Á,Õ,ð,br,Ö];constructor;·rintro⟨⟨hv,hy⟩,ψ⟩;refine⟨Φ v,⟨v,hv,rfl⟩,⟨hv,rfl⟩,⟨hy,?_⟩⟩;ext j;have:=ψ j;simp only[gW];linarith
   ·rintro⟨μ,_,⟨hv,rfl⟩,⟨hy,iP⟩⟩;refine⟨⟨hv,hy⟩,fun j=>?_⟩;have:=ϊ iP j;simp only[gW]at this;linarith
  rw[cM,ϔ];·refine Å rfl fun μ _=>Ő _ _
  ·intro qq _ qp _ ϯ;show Ϯ _ _;rw[į];intro⟨v,y⟩h1 h2;simp only[Õ,Á]at h1 h2;exact ϯ (h1.1.2.symm.trans h2.1.2)
 have xj:é s k A=∑μ∈br,r μ*r μ:=by
  have cM:(Ϩ×ˢϨ).filter (fun xy=>∀j∈Â 1 k,∑i:ä s,(xy.1 i)^j=∑i:ä s,(xy.2 i)^j)=br.biUnion (fun μ=>(Ϩ.filter (fun v=>Φ v=μ))×ˢ(Ϩ.filter (fun y=>Φ y=μ))):=by
   ext⟨v,y⟩;simp only[Á,Õ,ð,br,Ö];constructor;·rintro⟨⟨hv,hy⟩,ψ⟩;refine⟨Φ v,⟨v,hv,rfl⟩,⟨hv,rfl⟩,⟨hy,?_⟩⟩;ext j;simp only[Φ];exact_mod_cast(ψ (j.1+1) (Ä.2 ⟨by omega,by omega⟩)).symm
   ·rintro⟨μ,_,⟨hv,rfl⟩,⟨hy,iP⟩⟩;refine⟨⟨hv,hy⟩,fun j hj=>?_⟩;have oL:=Ä.1 hj;have:=ϊ iP ⟨j-1,by omega⟩;simp only[Φ,Į oL.1]at this;exact_mod_cast this.symm
  unfold é;dsimp only;rw[cM,ϔ];·refine Å rfl fun μ _=>Ő _ _
  ·intro qq _ qp _ ϯ;show Ϯ _ _;rw[į];intro⟨v,y⟩h1 h2;simp only[Õ,Á]at h1 h2;exact ϯ (h1.1.2.symm.trans h2.1.2)
 rw[n3,xj];have h2:2*∑μ∈br,r μ*r (μ-c)≤(∑μ∈br,r μ*r μ)+∑μ∈br,r (μ-c)*r (μ-c):=by
  rw[Ï,←ü];refine È fun μ _=>?_;have:(r μ:ℤ)*(r μ:ℤ)+(r (μ-c):ℤ)*(r (μ-c):ℤ)-2*((r μ:ℤ)*(r (μ-c):ℤ))=((r μ:ℤ)-(r (μ-c):ℤ))^2:=by ring
  have lC:0≤((r μ:ℤ)-(r (μ-c):ℤ))^2:=ĥ _;omega
 have zK:∑μ∈br,r (μ-c)*r (μ-c)≤∑μ∈br,r μ*r μ:=by
  have ny:∀μ,μ∉br→ r μ=0:=fun μ dc=>by simp only[r,qk,lu];intro v hv ψ;exact dc (Ö.2 ⟨v,hv,ψ⟩)
  calc∑μ∈br,r (μ-c)*r (μ-c)=∑ν∈br.image (fun μ=>μ-c),r ν*r ν:=(Ĩ (f:=fun ν=>r ν*r ν) (g:=fun μ=>μ-c) fun qq _ qp _ ψ=>Ch ψ).symm
  _=∑ν∈(br.image (fun μ=>μ-c))∩br,r ν*r ν:=by symm;refine ϒ mx fun ν _ dc=>?_;have:ν∉br:=fun hv=>dc (sR.2 ⟨‹_›,hv⟩);simp[ny ν this]
  _≤∑ν∈br,r ν*r ν:=Finset.sum_le_sum_of_subset lX
 omega
lemma g7(t k:ℕ)(p' p_:Ĉ ℕ):let iw:=õ (fun _:ä t=>p');let iv:=õ (fun _:ä t=>p_);((iw×ˢiv).filter (fun xy=>∀j∈Â 1 k,∑i:ä t,(xy.1 i)^j=∑i:ä t,(xy.2 i)^j)).card≤ max (é t k p') (é t k p_):=by
 intro iw iv;let Φ:(ä t→ℕ)→(ä k→ℕ):=fun x j=>∑i:ä t,(x i)^(j.1+1);set br:=iw.image Φ∪iv.image Φ;let j5:(ä k→ℕ)→ℕ:=fun μ=>(iw.filter (fun x=>Φ x=μ)).card;let j4:(ä k→ℕ)→ℕ:=fun μ=>(iv.filter (fun y=>Φ y=μ)).card;have pE:∀(la C₂:Ĉ (ä t→ℕ))(qF:la.image Φ⊆br)(GR:C₂.image Φ⊆br),((la×ˢC₂).filter (fun xy=>∀j∈Â 1 k,∑i:ä t,(xy.1 i)^j=∑i:ä t,(xy.2 i)^j)).card=∑μ∈br,(la.filter (fun x=>Φ x=μ)).card*(C₂.filter (fun y=>Φ y=μ)).card:=by
  intro la C₂ qF _;have cM:(la×ˢC₂).filter (fun xy=>∀j∈Â 1 k,∑i:ä t,(xy.1 i)^j=∑i:ä t,(xy.2 i)^j)=br.biUnion (fun μ=>(la.filter (fun x=>Φ x=μ))×ˢ(C₂.filter (fun y=>Φ y=μ))):=by
   ext⟨x,y⟩;simp only[Á,Õ,ð];constructor;·rintro⟨⟨hx,hy⟩,ψ⟩;refine⟨Φ x,qF (Ö.2 ⟨x,hx,rfl⟩),⟨hx,rfl⟩,⟨hy,?_⟩⟩;ext j;exact(ψ (j.1+1) (Ä.2 ⟨by omega,by omega⟩)).symm
   ·rintro⟨μ,_,⟨hx,rfl⟩,⟨hy,iP⟩⟩;refine⟨⟨hx,hy⟩,fun j hj=>?_⟩;have oL:=Ä.1 hj;have:=ϊ iP ⟨j-1,by omega⟩;simp only[Φ,Į oL.1]at this;exact this.symm
  rw[cM,ϔ];·refine Å rfl fun μ _=>Ő _ _
  ·intro qq _ qp _ ϯ;show Ϯ _ _;rw[į];intro⟨x,y⟩h1 h2;simp only[Õ,Á]at h1 h2;exact ϯ (h1.1.2.symm.trans h2.1.2)
 rw[pE iw iv bV eL];have Oe:é t k p'=∑μ∈br,j5 μ*j5 μ:=pE iw iw bV bV;have Od:é t k p_=∑μ∈br,j4 μ*j4 μ:=pE iv iv eL eL;have h2:2*∑μ∈br,j5 μ*j4 μ≤(∑μ∈br,j5 μ*j5 μ)+∑μ∈br,j4 μ*j4 μ:=by
  rw[Ï,←ü];refine È fun μ _=>?_;have lC:0≤((j5 μ:ℤ)-(j4 μ:ℤ))^2:=ĥ _;have:(j5 μ:ℤ)*(j5 μ:ℤ)+(j4 μ:ℤ)*(j4 μ:ℤ)-2*((j5 μ:ℤ)*(j4 μ:ℤ))=((j5 μ:ℤ)-(j4 μ:ℤ))^2:=by ring
  omega
 rw[←Oe,←Od]at h2;have IH:é t k p'+é t k p_≤2*max (é t k p') (é t k p_):=by have:=Ζ (é t k p') (é t k p_);have:=Ž (é t k p') (é t k p_);omega
 linarith
set_option maxHeartbeats 1600000 in lemma ie(k s P p:ℕ)[Fact p.Prime](hk:3≤k)(Am:k<p)(Fu:P≤p^k)(vU:1≤P):(é (s+k) k (Â 1 P):ℝ)≤2*(((s+k:ℝ)^(2*k)*(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2))+((p:ℝ)^(2*(k-1))*(k:ℝ)^(2*(s+k))*((P/p+1:ℕ):ℝ)^(2*k)))*(é s k (Â 1 (P/p+1)):ℝ):=by
 have Κ:0<p:=(Mn:p.Prime).pos;set I:=Â 1 P;set Q:=P/p+1;set N:=2*(s+k)*P^k+1;have CK:1≤N:=by omega
 have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
 set Ϩ:=õ (fun _:ä (s+k)=>I);let mA:(ä (s+k)→ℕ)→Prop:=fun x=>∃J:Ĉ (ä (s+k)),J.card=k∧∀i∈J,∀j∈J,i≠j→x i%p≠x j%p;set dQ:=Ϩ.filter mA;set f8:=Ϩ.filter (fun x=>¬mA x);let k7:(ä (s+k)→ℕ)×(ä (s+k)→ℕ)→Prop:=fun xy=>∀j∈Â 1 k,∑i:ä (s+k),(xy.1 i)^j=∑i:ä (s+k),(xy.2 i)^j;have rP:é (s+k) k I≤2*((dQ×ˢdQ).filter k7).card+2*((f8×ˢf8).filter k7).card:=by
  let Φ:(ä (s+k)→ℕ)→(ä k→ℕ):=fun x j=>∑i:ä (s+k),(x i)^(j.1+1);set br:=Ϩ.image Φ;have ir:∀C:Ĉ (ä (s+k)→ℕ),C⊆Ϩ→((C×ˢC).filter k7).card=∑μ∈br,(C.filter (fun x=>Φ x=μ)).card^2:=by
   intro C hC;have cM:(C×ˢC).filter k7=br.biUnion (fun μ=>(C.filter (fun x=>Φ x=μ))×ˢ(C.filter (fun y=>Φ y=μ))):=by
    ext⟨x,y⟩;simp only[Á,Õ,ð,k7];constructor;·rintro⟨⟨hx,hy⟩,ψ⟩;refine⟨Φ x,Ö.2 ⟨x,hC hx,rfl⟩,⟨hx,rfl⟩,⟨hy,?_⟩⟩;ext j;exact(ψ (j.1+1) (Ä.2 ⟨by omega,by omega⟩)).symm
    ·rintro⟨μ,_,⟨hx,rfl⟩,⟨hy,iP⟩⟩;refine⟨⟨hx,hy⟩,fun j hj=>?_⟩;have oL:=Ä.1 hj;have:=ϊ iP ⟨j-1,by omega⟩;simp only[Φ,Į oL.1]at this;exact this.symm
   rw[cM,ϔ];·refine Å rfl fun μ _=>by rw[Ő,sq]
   ·intro qq _ qp _ ϯ;show Ϯ _ _;rw[į];intro⟨x,y⟩h1 h2;simp only[Õ,Á]at h1 h2;exact ϯ (h1.1.2.symm.trans h2.1.2)
  have hJ:é (s+k) k I=∑μ∈br,(Ϩ.filter (fun x=>Φ x=μ)).card^2:=ir Ϩ Finset.Subset.rfl;have hG:((dQ×ˢdQ).filter k7).card=∑μ∈br,(dQ.filter (fun x=>Φ x=μ)).card^2:=ir dQ (ϫ _ _);have hB:((f8×ˢf8).filter k7).card=∑μ∈br,(f8.filter (fun x=>Φ x=μ)).card^2:=ir f8 (ϫ _ _);rw[hJ,hG,hB,Ï,Ï,←ü];refine È fun μ _=>?_;have JF:(Ϩ.filter (fun x=>Φ x=μ)).card=(dQ.filter (fun x=>Φ x=μ)).card+(f8.filter (fun x=>Φ x=μ)).card:=by have df:Ϯ (dQ.filter (fun x=>Φ x=μ)) (f8.filter (fun x=>Φ x=μ)):=į.2 fun x h1 h2=>(Á.1 (Á.1 h2).1).2 (Á.1 (Á.1 h1).1).2;rw[←Finset.card_union_of_disjoint df];congr 1;ext x;simp only[dQ,f8,ĺ,Á];by_cases hG:mA x<;>simp[hG]
  rw[JF];have fn:∀a b:ℕ,(a+b)^2≤2*a^2+2*b^2:=fun a b=>by have:0≤((a:ℤ)-(b:ℤ))^2:=ĥ _;nlinarith
  exact fn _ _
 have yU:(((dQ×ˢdQ).filter k7).card:ℝ)≤(s+k:ℝ)^(2*k)*(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2)*(é s k (Â 1 Q):ℝ):=by
  set nf:=õ (fun _:ä k=>I);set vq:=õ (fun _:ä s=>I);set Ĕ:=nf.filter (fun u=>∀iO iN:ä k,iO≠iN→u iO%p≠u iN%p);let cw:((ä k→ℕ)×(ä s→ℕ))×((ä k→ℕ)×(ä s→ℕ))→Prop:=fun el=>∀j∈Â 1 k,(∑i:ä k,(el.1.1 i)^j)+(∑i:ä s,(el.1.2 i)^j)=(∑i:ä k,(el.2.1 i)^j)+(∑i:ä s,(el.2.2 i)^j);set ji:=(((Ĕ×ˢvq)×ˢ(Ĕ×ˢvq)).filter cw).card;have s2:((dQ×ˢdQ).filter k7).card≤((s+k)^(2*k))*ji:=by
   set jr:=(ì:Ĉ (ä (s+k))).powersetCard k;have kA:jr.card≤(s+k)^k:=by rw[aF,Γ,Š];exact kf (s+k) k
   have AU:(dQ×ˢdQ).filter k7⊆(jr×ˢjr).biUnion (fun JJ=>(Ϩ×ˢϨ).filter (fun xy=>(∀i∈JJ.1,∀j∈JJ.1,i≠j→xy.1 i%p≠xy.1 j%p)∧(∀i∈JJ.2,∀j∈JJ.2,i≠j→xy.2 i%p≠xy.2 j%p)∧k7 xy)):=by intro⟨x,y⟩ea;simp only[Á,Õ,dQ,mA]at ea;rcases ea with⟨⟨⟨hx,lM,m8,BI⟩,⟨hy,lL,m7,BH⟩⟩,ψ⟩;exact ð.2 ⟨(lM,lL),Õ.2 ⟨Ø.2 ⟨ϡ _,m8⟩,Ø.2 ⟨ϡ _,m7⟩⟩,Á.2 ⟨Õ.2 ⟨hx,hy⟩,BI,BH,ψ⟩⟩
   have r_:∀JJ∈jr×ˢjr,((Ϩ×ˢϨ).filter (fun xy=>(∀i∈JJ.1,∀j∈JJ.1,i≠j→xy.1 i%p≠xy.1 j%p)∧(∀i∈JJ.2,∀j∈JJ.2,i≠j→xy.2 i%p≠xy.2 j%p)∧k7 xy)).card≤ji:=by
    intro⟨lM,lL⟩LH;have m8:lM.card=k:=(Ø.1 (Õ.1 LH).1).2;have m7:lL.card=k:=(Ø.1 (Õ.1 LH).2).2;have xi:(ì\lM).card=s:=by rw[lm (ϡ lM),Γ,Š,m8];omega
    have xh:(ì\lL).card=s:=by rw[lm (ϡ lL),Γ,Š,m7];omega
    let mq:ä k≃lM:=(aB (by rw[fl,m8])).symm;let vp:ä s≃(ì\lM:Ĉ (ä (s+k))):=(aB (by rw[fl,xi])).symm;let mo:ä k≃lL:=(aB (by rw[fl,m7])).symm;let vo:ä s≃(ì\lL:Ĉ (ä (s+k))):=(aB (by rw[fl,xh])).symm;let zd:(ä (s+k)→ℕ)×(ä (s+k)→ℕ)→((ä k→ℕ)×(ä s→ℕ))×((ä k→ℕ)×(ä s→ℕ)):=fun xy=>((fun i=>xy.1 (mq i).1,fun i=>xy.1 (vp i).1),(fun i=>xy.2 (mo i).1,fun i=>xy.2 (vo i).1));refine dK zd ?_ ?_
    ·intro⟨x,y⟩ea;simp only[Ϫ,Á,Õ,Ϩ,Ģ]at ea;rcases ea with⟨⟨hx,hy⟩,oN,q5,ψ⟩;simp only[Ϫ,Á,Õ,Ĕ,nf,vq,Ģ,zd,cw];refine⟨⟨⟨⟨fun i=>hx _,fun iO iN ϯ=>oN _ (mq iO).2 _ (mq iN).2 (fun h=>ϯ (mq.injective (Subtype.ext h)))⟩,fun i=>hx _⟩,⟨⟨fun i=>hy _,fun iO iN ϯ=>q5 _ (mo iO).2 _ (mo iN).2 (fun h=>ϯ (mo.injective (Subtype.ext h)))⟩,fun i=>hy _⟩⟩,fun j hj=>?_⟩;have ij:∀(z:ä (s+k)→ℕ)(J:Ĉ (ä (s+k)))(eK:ä k≃J)(eS:ä s≃(ì\J:Ĉ (ä (s+k)))),(∑i:ä k,(z (eK i).1)^j)+(∑i:ä s,(z (eS i).1)^j)=∑i:ä (s+k),(z i)^j:=by
      intro z J eK eS;have h1:∑i:ä k,(z (eK i).1)^j=∑i∈J,(z i)^j:=by rw[←dT J (fun i=>(z i)^j)];exact rA eK _ _ (fun _=>rfl)
      have h2:∑i:ä s,(z (eS i).1)^j=∑i∈ì\J,(z i)^j:=by rw[←dT (ì\J) (fun i=>(z i)^j)];exact rA eS _ _ (fun _=>rfl)
      rw[h1,h2,qe,sP (ϡ J)]
     rw[ij x lM mq vp,ij y lL mo vo];exact ψ j hj
    ·intro⟨my,Mr⟩_⟨o1,Mq⟩_ kP;simp only[zd,lT]at kP;ext i
     ·by_cases hi:i∈lM;·have:=ϊ kP.1.1 (mq.symm ⟨i,hi⟩);simpa using this
      ·have Je:i∈ì\lM:=Ϣ.2 ⟨Ļ i,hi⟩;have:=ϊ kP.1.2 (vp.symm ⟨i,Je⟩);simpa using this
     ·by_cases hi:i∈lL;·have:=ϊ kP.2.1 (mo.symm ⟨i,hi⟩);simpa using this
      ·have Je:i∈ì\lL:=Ϣ.2 ⟨Ļ i,hi⟩;have:=ϊ kP.2.2 (vo.symm ⟨i,Je⟩);simpa using this
   calc((dQ×ˢdQ).filter k7).card≤((jr×ˢjr).biUnion _).card:=ą AU
   _≤∑JJ∈jr×ˢjr,((Ϩ×ˢϨ).filter _).card:=Ů
   _≤∑PW∈jr×ˢjr,ji:=È r_
   _=(jr.card*jr.card)*ji:=by simp[Ő]
   _≤((s+k)^k*(s+k)^k)*ji:=aH _ (Nat.mul_le_mul kA kA)
   _=(s+k)^(2*k)*ji:=by rw[←eb,vB]
  have ol:(ji:ℝ)≤(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2)*(é s k (Â 1 Q):ℝ):=by
   let Gp:(ä k→ä N)→ℂ:=fun a=>∑u∈Ĕ,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((∑i:ä k,(u i)^(j.1+1):ℕ):ℂ))/(N:ℂ));have n2:∀A:Ĉ ℕ,A⊆I→let bw:=õ (fun _:ä s=>A);((((Ĕ×ˢbw)×ˢ(Ĕ×ˢbw)).filter cw).card:ℝ)=(1/(N:ℝ)^k)*∑a:ä k→ä N,‖Gp a‖^2*‖ø k N A a‖^(2*s):=by
    intro A Ow;set bw:=õ (fun _:ä s=>A);have tf:((∑a:ä k→ä N,‖Gp a‖^2*‖ø k N A a‖^(2*s):ℝ):ℂ)=(N:ℂ)^k*((((Ĕ×ˢbw)×ˢ(Ĕ×ˢbw)).filter cw).card:ℂ):=by
     rw[ai];have cS:∀a:ä k→ä N,((‖Gp a‖^2*‖ø k N A a‖^(2*s):ℝ):ℂ)=∑el∈(Ĕ×ˢbw)×ˢ(Ĕ×ˢbw),Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((((∑i:ä k,(el.1.1 i)^(j.1+1):ℕ)+(∑i:ä s,(el.1.2 i)^(j.1+1):ℕ):ℕ):ℤ)-(((∑i:ä k,(el.2.1 i)^(j.1+1):ℕ)+(∑i:ä s,(el.2.2 i)^(j.1+1):ℕ):ℕ):ℤ):ℤ))/(N:ℂ)):=by
      intro a;have h1:((‖Gp a‖^2*‖ø k N A a‖^(2*s):ℝ):ℂ)=(Gp a*(ø k N A a)^s)*(Ŕ ℂ (Gp a*(ø k N A a)^s)):=by
       rw[bO,O0];have Ko:Gp a*Ŕ ℂ (Gp a)=((‖Gp a‖^2:ℝ):ℂ):=by rw[aL,ũ,Ś]
       have B8:(ø k N A a)^s*(Ŕ ℂ (ø k N A a))^s=((‖ø k N A a‖^(2*s):ℝ):ℂ):=by rw[←š,aL,aC,Ś,ũ,Ś]
       calc((‖Gp a‖^2*‖ø k N A a‖^(2*s):ℝ):ℂ)=((‖Gp a‖^2:ℝ):ℂ)*((‖ø k N A a‖^(2*s):ℝ):ℂ):=by push_cast;ring
       _=(Gp a*Ŕ ℂ (Gp a))*((ø k N A a)^s*(Ŕ ℂ (ø k N A a))^s):=by rw[Ko,B8]
       _=(Gp a*(ø k N A a)^s)*(Ŕ ℂ (Gp a)*(Ŕ ℂ (ø k N A a))^s):=by ring
      have Ex:Gp a*(ø k N A a)^s=∑uv∈Ĕ×ˢbw,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*(((∑i:ä k,(uv.1 i)^(j.1+1):ℕ)+(∑i:ä s,(uv.2 i)^(j.1+1):ℕ):ℕ):ℂ))/(N:ℂ)):=by
       have ϵ:(ø k N A a)^s=∑v∈bw,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((∑i:ä s,(v i)^(j.1+1):ℕ):ℂ))/(N:ℂ)):=by
        unfold ø;have OO:(∑x∈A,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((x^(j.1+1):ℕ):ℂ))/(N:ℂ)))^s=∏_i:ä s,∑x∈A,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((x^(j.1+1):ℕ):ℂ))/(N:ℂ)):=by simp[Ι]
        rw[OO,bp];refine Å rfl fun v _=>?_;rw[←kg];congr 1;rw[←Ξ,←Ï,ÿ];congr 2;refine Å rfl fun j _=>by rw[←Ï];congr 1;push_cast;rfl
       rw[ϵ,show Gp a=∑u∈Ĕ,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((∑i:ä k,(u i)^(j.1+1):ℕ):ℂ))/(N:ℂ))from rfl,eh,←ϴ];refine Å rfl fun uv _=>?_;rw[←ę];congr 1;rw[←O5,←dx,←ü];congr 2;refine Å rfl fun j _=>by push_cast;ring
      rw[h1,Ex,bN,eh,←ϴ];refine Å rfl fun el _=>?_;rw[←κ,←ę];congr 1;simp only[Ck,bO,bN,Θ,ak,Gq,x5];rw[show 2*(Ê:ℂ)*-À*(∑j:ä k,((a j:ℕ):ℂ)*(((∑i:ä k,(el.2.1 i)^(j.1+1):ℕ)+(∑i:ä s,(el.2.2 i)^(j.1+1):ℕ):ℕ):ℂ))/(N:ℂ)=-(2*(Ê:ℂ)*À*(∑j:ä k,((a j:ℕ):ℂ)*(((∑i:ä k,(el.2.1 i)^(j.1+1):ℕ)+(∑i:ä s,(el.2.2 i)^(j.1+1):ℕ):ℕ):ℂ))/(N:ℂ))by ring,←fJ,←jW,←bj,←Ę];congr 2;refine Å rfl fun j _=>by push_cast;ring
     simp_rw[cS];rw[ÿ];have bZ:∀el∈(Ĕ×ˢbw)×ˢ(Ĕ×ˢbw),(∑a:ä k→ä N,Ë (2*Ê*À*(∑j:ä k,((a j:ℕ):ℂ)*((((∑i:ä k,(el.1.1 i)^(j.1+1):ℕ)+(∑i:ä s,(el.1.2 i)^(j.1+1):ℕ):ℕ):ℤ)-(((∑i:ä k,(el.2.1 i)^(j.1+1):ℕ)+(∑i:ä s,(el.2.2 i)^(j.1+1):ℕ):ℕ):ℤ):ℤ))/(N:ℂ)))=if cw el then(N:ℂ)^k else 0:=by
      intro el kG;let v:ä k→ℤ:=fun j=>(((∑i:ä k,(el.1.1 i)^(j.1+1):ℕ)+(∑i:ä s,(el.1.2 i)^(j.1+1):ℕ):ℕ):ℤ)-(((∑i:ä k,(el.2.1 i)^(j.1+1):ℕ)+(∑i:ä s,(el.2.2 i)^(j.1+1):ℕ):ℕ):ℤ);have hv:∀j:ä k,|v j|<(N:ℤ):=fun j=>by
       have q9:∀(u:ä k→ℕ)(w:ä s→ℕ),u∈Ĕ→w∈bw→(∑i:ä k,(u i)^(j.1+1))+(∑i:ä s,(w i)^(j.1+1))≤(s+k)*P^k:=by
        intro u w hu hw;have HU:=Ģ.1 (Á.1 hu).1;have MN:=Ģ.1 hw;have h1:∑i:ä k,(u i)^(j.1+1)≤k*P^k:=by
         calc _≤∑_i:ä k,P^k:=È fun i _=>(Ϛ (Ä.1 (HU i)).2 _).trans (aG vU (by omega))
         _=k*P^k:=by simp
        have h2:∑i:ä s,(w i)^(j.1+1)≤ s*P^k:=by
         calc _≤∑_i:ä s,P^k:=È fun i _=>(Ϛ (Ä.1 (Ow (MN i))).2 _).trans (aG vU (by omega))
         _=s*P^k:=by simp
        nlinarith
       have h1:=q9 el.1.1 el.1.2 (Õ.1 (Õ.1 kG).1).1 (Õ.1 (Õ.1 kG).1).2;have h2:=q9 el.2.1 el.2.2 (Õ.1 (Õ.1 kG).2).1 (Õ.1 (Õ.1 kG).2).2;have OR:(((∑i:ä k,(el.1.1 i)^(j.1+1))+(∑i:ä s,(el.1.2 i)^(j.1+1)):ℕ):ℤ)≤(((s+k)*P^k:ℕ):ℤ):=by exact_mod_cast h1
       have OK:(((∑i:ä k,(el.2.1 i)^(j.1+1))+(∑i:ä s,(el.2.2 i)^(j.1+1)):ℕ):ℤ)≤(((s+k)*P^k:ℕ):ℤ):=by exact_mod_cast h2
       have J2:2*((s+k)*P^k)+1≤N:=by simp only[N];linarith
       have N_:2*(((s+k)*P^k:ℕ):ℤ)+1≤(N:ℤ):=by exact_mod_cast J2
       simp only[v];rw[vD];constructor<;>linarith
      rw[eF k N CK v hv];have nV:(∀j:ä k,v j=0)↔cw el:=by
       constructor;·intro h j hj;have oL:=Ä.1 hj;have h0:=h ⟨j-1,by omega⟩;simp only[v,ge,Į oL.1]at h0;exact_mod_cast h0
       ·intro h j;simp only[v,ge];exact_mod_cast h (j.1+1) (Ä.2 ⟨by omega,by omega⟩)
      by_cases hc:∀j:ä k,v j=0;·rw[Η hc,Η (nV.1 hc)]
      ·rw[Ŧ hc,Ŧ (mt nV.2 hc)]
     rw[Å rfl bZ,v9,oA,eu,ù,Ħ];ring
    have te:(∑a:ä k→ä N,‖Gp a‖^2*‖ø k N A a‖^(2*s))=(N:ℝ)^k*((((Ĕ×ˢbw)×ˢ(Ĕ×ˢbw)).filter cw).card:ℝ):=by
     have sJ:=Τ cZ tf;have hr:((N:ℂ)^k*((((Ĕ×ˢbw)×ˢ(Ĕ×ˢbw)).filter cw).card:ℂ)).re=(N:ℝ)^k*((((Ĕ×ˢbw)×ˢ(Ĕ×ˢbw)).filter cw).card:ℝ):=by
      have:((N:ℂ)^k*((((Ĕ×ˢbw)×ˢ(Ĕ×ˢbw)).filter cw).card:ℂ))=((((N:ℝ)^k*((((Ĕ×ˢbw)×ˢ(Ĕ×ˢbw)).filter cw).card:ℝ)):ℝ):ℂ):=by push_cast;ring
      rw[this,ŵ]
     rw[ŵ,hr]at sJ;exact sJ
    rw[te];field_simp[Ĝ.ne']
   let Ab:ℕ→Ĉ ℕ:=fun b=>I.filter (fun x=>x%p=b);have pB:∀a:ä k→ä N,ø k N I a=∑b∈Æ p,ø k N (Ab b) a:=fun a=>by
    unfold ø;rw[←ao];·congr 1;ext x;simp only[ð,á,Ab,Á];exact⟨fun hx=>⟨x%p,cz x Κ,hx,rfl⟩,fun⟨_,_,hx,_⟩=>hx⟩
    ·intro nd _ Cb _ ϯ;exact ŗ.2 fun _ _ h1 h2=>ϯ (h1.symm.trans h2)
   by_cases Ia:s=0
   ·subst Ia;have Of:é 0 k (Â 1 Q)=1:=by simp[é,õ]
    have BJ:ji≤P^k*(k^k*p^(k*(k-1)/2)):=by
     have bL:ji≤∑u∈Ĕ,(nf.filter (fun w=>∀j∈Â 1 k,((p:ℤ)^j)∣((∑i:ä k,((w i:ℤ)-0)^j)-(∑i:ä k,((u i:ℤ)-0)^j)))).card:=by
      have II:(((Ĕ×ˢvq)×ˢ(Ĕ×ˢvq)).filter cw).card≤(Ĕ.biUnion (fun u=>(nf.filter (fun w=>∀j∈Â 1 k,((p:ℤ)^j)∣((∑i:ä k,((w i:ℤ)-0)^j)-(∑i:ä k,((u i:ℤ)-0)^j)))).image (fun w=>(u,w)))).card:=by
       refine dK (fun el=>(el.1.1,el.2.1)) ?_ ?_
       ·intro el kG;simp only[Ϫ,Á,Õ,cw,ĳ,eu]at kG;refine ð.2 ⟨el.1.1,kG.1.1.1,Ö.2 ⟨el.2.1,?_,rfl⟩⟩;simp only[Á];refine⟨(Á.1 kG.1.2.1).1,fun j hj=>?_⟩;have Ke:(∑i:ä k,(el.1.1 i:ℤ)^j)=∑i:ä k,(el.2.1 i:ℤ)^j:=by exact_mod_cast kG.2 j hj
        simp only[es];rw[Ke,lO];exact dvd_zero _
       ·intro p1 _ p2 _ ψ;simp only[lT]at ψ;exact Prod.ext (Prod.ext ψ.1 (funext fun i=>i.elim0)) (Prod.ext ψ.2 (funext fun i=>i.elim0))
      refine II.trans (Ů.trans (È fun u _=>Ũ))
     have m0:Ĕ.card≤P^k:=(Ō _ _).trans (by simp[nf,an,I,Ŏ]);calc ji≤∑u∈Ĕ,(nf.filter (fun w=>∀j∈Â 1 k,((p:ℤ)^j)∣((∑i:ä k,((w i:ℤ)-0)^j)-(∑i:ä k,((u i:ℤ)-0)^j)))).card:=bL
     _≤∑_u∈Ĕ,(k^k*p^(k*(k-1)/2)):=È fun u hu=>by
      have ky:bU (fun i:ä k=>(u i:ϗ p)):=fun iO iN ψ=>by by_contra ϯ;have hd:=(Á.1 hu).2 iO iN ϯ;have hv:=Τ rx ψ;simp only[dk]at hv;exact hd hv
      convert cd k p P (by omega) Am Fu 0 u ky
     _=Ĕ.card*(k^k*p^(k*(k-1)/2)):=by rw[ù,Υ]
     _≤P^k*(k^k*p^(k*(k-1)/2)):=aH _ m0
    rw[Of,Ţ,œ,bu,lN];have Hn:(ji:ℝ)≤(P:ℝ)^k*((k:ℝ)^k*(p:ℝ)^(k*(k-1)/2)):=by exact_mod_cast BJ
    linarith
   ·have F7:1≤2*s:=by omega
    have xE:(ji:ℝ)≤(p:ℝ)^(2*s-1)*∑b∈Æ p,((((Ĕ×ˢõ (fun _:ä s=>Ab b))×ˢ(Ĕ×ˢõ (fun _:ä s=>Ab b))).filter cw).card:ℝ):=by
     rw[n2 I Finset.Subset.rfl];have h1:∑a:ä k→ä N,‖Gp a‖^2*‖ø k N I a‖^(2*s)≤∑a:ä k→ä N,‖Gp a‖^2*((p:ℝ)^(2*s-1)*∑b∈Æ p,‖ø k N (Ab b) a‖^(2*s)):=by refine È fun a _=>Ç ?_ (ĥ _);rw[pB a];simpa[e4]using dF (Æ p) (fun b=>ø k N (Ab b) a) (2*s) F7
     calc(1/(N:ℝ)^k)*∑a:ä k→ä N,‖Gp a‖^2*‖ø k N I a‖^(2*s)≤(1/(N:ℝ)^k)*∑a:ä k→ä N,‖Gp a‖^2*((p:ℝ)^(2*s-1)*∑b∈Æ p,‖ø k N (Ab b) a‖^(2*s)):=Ç h1 (by positivity)
     _=(p:ℝ)^(2*s-1)*∑b∈Æ p,((1/(N:ℝ)^k)*∑a:ä k→ä N,‖Gp a‖^2*‖ø k N (Ab b) a‖^(2*s)):=by
      have jw:∑a:ä k→ä N,‖Gp a‖^2*((p:ℝ)^(2*s-1)*∑b∈Æ p,‖ø k N (Ab b) a‖^(2*s))=(p:ℝ)^(2*s-1)*∑b∈Æ p,∑a:ä k→ä N,‖Gp a‖^2*‖ø k N (Ab b) a‖^(2*s):=by
       calc∑a:ä k→ä N,‖Gp a‖^2*((p:ℝ)^(2*s-1)*∑b∈Æ p,‖ø k N (Ab b) a‖^(2*s))=∑a:ä k→ä N,∑b∈Æ p,(p:ℝ)^(2*s-1)*(‖Gp a‖^2*‖ø k N (Ab b) a‖^(2*s)):=Å rfl fun a _=>by rw[Ï,Ï];refine Å rfl fun b _=>by ring
       _=∑b∈Æ p,∑a:ä k→ä N,(p:ℝ)^(2*s-1)*(‖Gp a‖^2*‖ø k N (Ab b) a‖^(2*s)):=ÿ
       _=(p:ℝ)^(2*s-1)*∑b∈Æ p,∑a:ä k→ä N,‖Gp a‖^2*‖ø k N (Ab b) a‖^(2*s):=by simp_rw[←Ï]
      rw[jw,←Ï];ring
     _=(p:ℝ)^(2*s-1)*∑b∈Æ p,((((Ĕ×ˢõ (fun _:ä s=>Ab b))×ˢ(Ĕ×ˢõ (fun _:ä s=>Ab b))).filter cw).card:ℝ):=by congr 1;refine Å rfl fun b _=>(n2 (Ab b) (ϫ _ _)).symm
    have uf:∀b∈Æ p,(((Ĕ×ˢõ (fun _:ä s=>Ab b))×ˢ(Ĕ×ˢõ (fun _:ä s=>Ab b))).filter cw).card≤P^k*(k^k*p^(k*(k-1)/2))*é s k (Â 1 Q):=by
     intro b _;set h_:=õ (fun _:ä s=>Ab b);have EV:∀el∈((Ĕ×ˢh_)×ˢ(Ĕ×ˢh_)).filter cw,∀j∈Â 1 k,((p:ℤ)^j)∣((∑i:ä k,((el.2.1 i:ℤ)-(b:ℤ))^j)-(∑i:ä k,((el.1.1 i:ℤ)-(b:ℤ))^j)):=by
      intro⟨⟨u,v⟩,⟨w,y⟩⟩kG j hj;have tK:=Á.1 kG;have hv:=Ģ.1 (Õ.1 (Õ.1 tK.1).1).2;have hy:=Ģ.1 (Õ.1 (Õ.1 tK.1).2).2;have Pd:(∑i:ä k,((u i:ℤ)-(b:ℤ))^j)+(∑i:ä s,((v i:ℤ)-(b:ℤ))^j)=(∑i:ä k,((w i:ℤ)-(b:ℤ))^j)+(∑i:ä s,((y i:ℤ)-(b:ℤ))^j):=by
       have cS:∀{m:ℕ}(z:ä m→ℕ),∑i:ä m,((z i:ℤ)-(b:ℤ))^j=∑r∈Æ (j+1),(-(b:ℤ))^(j-r)*(j.choose r:ℤ)*(∑i:ä m,(z i:ℤ)^r):=fun z=>by simp_rw[fJ,CR];rw[ÿ];refine Å rfl fun r _=>by rw[Ï];refine Å rfl fun _ _=>by ring
       rw[cS u,cS v,cS w,cS y,←ü,←ü];refine Å rfl fun r hr=>?_;have Ib:r≤j:=y8.1 (á.1 hr);rw[←dx,←dx];congr 1;by_cases qK:r=0;·subst qK;simp
       ·have:=tK.2 r (Ä.2 ⟨by omega,Ib.trans (Ä.1 hj).2⟩);exact_mod_cast this
      have G9:((p:ℤ)^j)∣((∑i:ä s,((v i:ℤ)-(b:ℤ))^j)-(∑i:ä s,((y i:ℤ)-(b:ℤ))^j)):=by
       rw[←Ę];refine g1 fun i _=>dvd_sub ?_ ?_
       ·have hm:v i%p=b:=(Á.1 (hv i)).2;have hd:(p:ℤ)∣((v i:ℤ)-(b:ℤ)):=by
         refine⟨(v i/p:ℕ),?_⟩;have CE:=ζ (v i) p;rw[hm]at CE;have hZ:((p*(v i/p)+b:ℕ):ℤ)=(v i:ℤ):=by exact_mod_cast CE
         rw[ţ,Ğ]at hZ;linarith
        exact Ci hd j
       ·have hm:y i%p=b:=(Á.1 (hy i)).2;have hd:(p:ℤ)∣((y i:ℤ)-(b:ℤ)):=by
         refine⟨(y i/p:ℕ),?_⟩;have CE:=ζ (y i) p;rw[hm]at CE;have hZ:((p*(y i/p)+b:ℕ):ℤ)=(y i:ℤ):=by exact_mod_cast CE
         rw[ţ,Ğ]at hZ;linarith
        exact Ci hd j
      have w5:(∑i:ä k,((w i:ℤ)-(b:ℤ))^j)-(∑i:ä k,((u i:ℤ)-(b:ℤ))^j)=(∑i:ä s,((v i:ℤ)-(b:ℤ))^j)-(∑i:ä s,((y i:ℤ)-(b:ℤ))^j):=by linarith
      rwa[w5]
     set bY:=Ĕ.biUnion (fun u=>(nf.filter (fun w=>∀j∈Â 1 k,((p:ℤ)^j)∣((∑i:ä k,((w i:ℤ)-(b:ℤ))^j)-(∑i:ä k,((u i:ℤ)-(b:ℤ))^j)))).image (fun w=>(u,w)));have nz:bY.card≤P^k*(k^k*p^(k*(k-1)/2)):=by
      have m0:Ĕ.card≤P^k:=(Ō _ _).trans (by simp[nf,an,I,Ŏ]);calc bY.card≤∑u∈Ĕ,((nf.filter (fun w=>∀j∈Â 1 k,((p:ℤ)^j)∣((∑i:ä k,((w i:ℤ)-(b:ℤ))^j)-(∑i:ä k,((u i:ℤ)-(b:ℤ))^j)))).image (fun w=>(u,w))).card:=Ů
      _≤∑_u∈Ĕ,(k^k*p^(k*(k-1)/2)):=È fun u hu=>Ũ.trans (by
       have ky:bU (fun i:ä k=>(u i:ϗ p)):=fun iO iN ψ=>by by_contra ϯ;have hd:=(Á.1 hu).2 iO iN ϯ;have hv:=Τ rx ψ;simp only[dk]at hv;exact hd hv
       convert cd k p P (by omega) Am Fu (b:ℤ) u ky)
      _=Ĕ.card*(k^k*p^(k*(k-1)/2)):=by rw[ù,Υ]
      _≤P^k*(k^k*p^(k*(k-1)/2)):=aH _ m0
     have AR:((Ĕ×ˢh_)×ˢ(Ĕ×ˢh_)).filter cw⊆bY.biUnion (fun uw=>((h_×ˢh_).filter (fun vy=>∀j:ä k,((∑i:ä s,(vy.1 i)^(j.1+1):ℕ):ℤ)-((∑i:ä s,(vy.2 i)^(j.1+1):ℕ):ℤ)=((∑i:ä k,(uw.2 i)^(j.1+1):ℕ):ℤ)-((∑i:ä k,(uw.1 i)^(j.1+1):ℕ):ℤ))).image (fun vy=>((uw.1,vy.1),(uw.2,vy.2)))):=by
      intro⟨⟨u,v⟩,⟨w,y⟩⟩lD;have nQ:=Á.1 lD;refine ð.2 ⟨(u,w),?_,Ö.2 ⟨(v,y),?_,rfl⟩⟩;·exact ð.2 ⟨u,(Õ.1 (Õ.1 nQ.1).1).1,Ö.2 ⟨w,by simp only[Á];exact⟨(Á.1 (Õ.1 (Õ.1 nQ.1).2).1).1,EV _ lD⟩,rfl⟩⟩
      ·refine Á.2 ⟨Õ.2 ⟨(Õ.1 (Õ.1 nQ.1).1).2,(Õ.1 (Õ.1 nQ.1).2).2⟩,fun j=>?_⟩;have hj:=nQ.2 (j.1+1) (Ä.2 ⟨by omega,by omega⟩);have Pn:((∑i:ä k,(u i)^(j.1+1):ℕ):ℤ)+((∑i:ä s,(v i)^(j.1+1):ℕ):ℤ)=((∑i:ä k,(w i)^(j.1+1):ℕ):ℤ)+((∑i:ä s,(y i)^(j.1+1):ℕ):ℤ):=by exact_mod_cast hj
       linarith
     have FF:é s k (Ab b)≤é s k (Â 1 Q):=eI s k P p b Κ (Ab b) (fun x hx=>(Ä.1 (Á.1 hx).1).2) (fun x hx=>(Á.1 hx).2);calc(((Ĕ×ˢh_)×ˢ(Ĕ×ˢh_)).filter cw).card≤(bY.biUnion _).card:=ą AR
     _≤∑uw∈bY,((h_×ˢh_).filter _).card:=Ů.trans (È fun _ _=>Ũ)
     _≤∑PT∈bY,é s k (Â 1 Q):=È fun uw _=>(f_ s k (Ab b) _).trans FF
     _=bY.card*é s k (Â 1 Q):=by simp
     _≤P^k*(k^k*p^(k*(k-1)/2))*é s k (Â 1 Q):=aH _ nz
    calc(ji:ℝ)≤(p:ℝ)^(2*s-1)*∑_b∈Æ p,((P:ℝ)^k*((k:ℝ)^k*(p:ℝ)^(k*(k-1)/2))*(é s k (Â 1 Q):ℝ)):=by refine xE.trans (Ç (È fun b hb=>?_) (by positivity));exact_mod_cast uf b hb
    _=(p:ℝ)^(2*s-1)*((p:ℝ)*((P:ℝ)^k*((k:ℝ)^k*(p:ℝ)^(k*(k-1)/2))*(é s k (Â 1 Q):ℝ))):=by simp[ù,Ħ]
    _=(k:ℝ)^k*(P:ℝ)^k*((p:ℝ)^(2*s-1)*(p:ℝ)*(p:ℝ)^(k*(k-1)/2))*(é s k (Â 1 Q):ℝ):=by ring
    _=(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2)*(é s k (Â 1 Q):ℝ):=by rw[←b1,Į F7,←eb]
  have h1:(((dQ×ˢdQ).filter k7).card:ℝ)≤((s+k:ℝ)^(2*k))*(ji:ℝ):=by exact_mod_cast s2
  calc(((dQ×ˢdQ).filter k7).card:ℝ)≤(s+k:ℝ)^(2*k)*((k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2)*(é s k (Â 1 Q):ℝ)):=h1.trans (Ç ol (by positivity))
  _=(s+k:ℝ)^(2*k)*(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2)*(é s k (Â 1 Q):ℝ):=by ring
 have BY:(((f8×ˢf8).filter k7).card:ℝ)≤(p:ℝ)^(2*(k-1))*(k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k)*(é s k (Â 1 Q):ℝ):=by
  let Br:(ä (k-1)→ä p)→Ĉ ℕ:=fun r=>I.filter (fun z=>∃t:ä (k-1),z%p=(r t).1);have n5:∀x∈f8,∃r:ä (k-1)→ä p,x∈õ (fun _:ä (s+k)=>Br r):=by
   intro x hx;have GI:=Á.1 hx;set yf:=(ì:Ĉ (ä (s+k))).image (fun i=>(⟨x i%p,cz _ Κ⟩:ä p));have wW:yf.card≤k-1:=by
    by_contra lE;push Not at lE;have wY:k≤yf.card:=by omega
    rcases Finset.exists_subset_card_eq wY with⟨S,Fj,Bg⟩;have pk:∀a∈S,∃i:ä (s+k),(⟨x i%p,cz _ Κ⟩:ä p)=a:=fun a ha=>by rcases Ö.1 (Fj ha)with⟨i,_,hi⟩;exact⟨i,hi⟩
    let J:=S.attach.image (fun a=>Classical.choose (pk a.1 a.2));have xG:J.card=k:=by
     rw[Ľ];·simp[Bg]
     ·intro f9 _ jA _ ψ;have h1:=cH (pk f9.1 f9.2);have h2:=cH (pk jA.1 jA.2);have AH:Classical.choose (pk f9.1 f9.2)=Classical.choose (pk jA.1 jA.2):=ψ;rw[AH]at h1;exact Subtype.ext (h1.symm.trans h2)
    have xF:∀i∈J,∀j∈J,i≠j→x i%p≠x j%p:=by intro i hi j hj ϯ r5;rcases Ö.1 hi with⟨f9,_,rfl⟩;rcases Ö.1 hj with⟨jA,_,rfl⟩;have h1:=cH (pk f9.1 f9.2);have h2:=cH (pk jA.1 jA.2);have ha:f9=jA:=Subtype.ext (by rw[←h1,←h2];exact Fin.ext r5);subst ha;exact ϯ rfl
    exact GI.2 ⟨J,xG,xF⟩
   have wV:yf.Nonempty:=by have GX:Nonempty (ä (s+k)):=⟨⟨0,by omega⟩⟩;exact Cs Finset.univ_nonempty _
   rcases wV with⟨KD,Lt⟩;have wQ:1≤k-1:=by omega
   let Ca:ä yf.card≃yf:=(aB (by simp)).symm;let r:ä (k-1)→ä p:=fun t=>if h:t.1<yf.card then(Ca ⟨t.1,h⟩).1 else KD;refine⟨r,Ģ.2 fun i=>Á.2 ⟨Ģ.1 GI.1 i,?_⟩⟩;have lD:(⟨x i%p,cz _ Κ⟩:ä p)∈yf:=Ö.2 ⟨i,Ļ i,rfl⟩;let HE:=Ca.symm ⟨⟨x i%p,cz _ Κ⟩,lD⟩;refine⟨⟨HE.1,î HE.2 wW⟩,?_⟩;simp only[r,aD HE.2];have nA:=Τ (fun z:yf=>z.1.1) (Ca.apply_symm_apply ⟨⟨x i%p,cz _ Κ⟩,lD⟩);exact nA.symm
  have mn:∀r:ä (k-1)→ä p,(é (s+k) k (Br r):ℝ)≤(k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k)*(é s k (Â 1 Q):ℝ):=by
   intro r;set Sr:=(ì:Ĉ (ä (k-1))).image r;have uK:Sr.card≤k:=(Ũ).trans (by rw[Γ,Š];omega);let Ab:ä p→Ĉ ℕ:=fun b=>I.filter (fun z=>z%p=b.1);have BX:Br r=Sr.biUnion Ab:=by
    ext z;simp only[Br,Á,ð,Sr,Ö,Ļ,true_and,Ab];constructor;·rintro⟨hz,t,ht⟩;exact⟨r t,⟨t,rfl⟩,hz,ht⟩
    ·rintro⟨b,⟨t,rfl⟩,hz,ht⟩;exact⟨hz,t,ht⟩
   have va:bI (Sr:oQ (ä p)) Ab:=fun nd _ Cb _ ϯ=>ŗ.2 fun _ _ h1 h2=>ϯ (Fin.ext (h1.symm.trans h2));have xb:∀a:ä k→ä N,ø k N (Br r) a=∑b∈Sr,ø k N (Ab b) a:=fun a=>by unfold ø;rw[BX,ao va]
   have vb:∀b:ä p,(Ab b).card≤Q:=fun b=>by
    have dt:ap (fun z=>z/p) (Ab b):=fun CY C5 CX C4 ψ=>by have h1:=(Á.1 C5).2;have h2:=(Á.1 C4).2;have AH:CY/p=CX/p:=ψ;have d1:=ζ CY p;have d2:=ζ CX p;rw[←d1,←d2,AH,h1,h2]
    have χ:(Ab b).image (fun z=>z/p)⊆Æ Q:=by intro q hq;rcases Ö.1 hq with⟨z,hz,rfl⟩;have ME:z≤P:=(Ä.1 (Á.1 hz).1).2;exact á.2 (ke (dS ME))
    calc(Ab b).card=((Ab b).image (fun z=>z/p)).card:=(Ľ dt).symm
    _≤(Æ Q).card:=ą χ
    _=Q:=e4 Q
   have pC:∀(b:ä p)(a:ä k→ä N),‖ø k N (Ab b) a‖≤(Q:ℝ):=fun b a=>by
    unfold ø;calc‖∑x∈Ab b,Ë _‖≤∑x∈Ab b,‖Ë _‖:=ď _ _
    _=((Ab b).card:ℝ):=by
     rw[Å rfl fun x _=>by
      have cM:2*(Ê:ℂ)*À*(∑j:ä k,((a j:ℕ):ℂ)*((x^(j.1+1):ℕ):ℂ))/(N:ℂ)=((2*Ê*(∑j:ä k,((a j:ℕ):ℝ)*((x^(j.1+1):ℕ):ℝ))/(N:ℝ):ℝ):ℂ)*À:=by push_cast;ring
      rw[cM,ý]];simp
    _≤(Q:ℝ):=by exact_mod_cast vb b
   rw[eJ (s+k) k P N (Br r) (fun x hx=>(Ä.1 (Á.1 hx).1).2) b4];have F6:1≤2*(s+k):=by omega
   have gQ:∑a:ä k→ä N,‖ø k N (Br r) a‖^(2*(s+k))≤(Sr.card:ℝ)^(2*(s+k)-1)*(Q:ℝ)^(2*k)*∑b∈Sr,∑a:ä k→ä N,‖ø k N (Ab b) a‖^(2*s):=by
    calc∑a:ä k→ä N,‖ø k N (Br r) a‖^(2*(s+k))≤∑a:ä k→ä N,((Sr.card:ℝ)^(2*(s+k)-1)*∑b∈Sr,‖ø k N (Ab b) a‖^(2*(s+k))):=by refine È fun a _=>?_;rw[xb a];exact dF Sr (fun b=>ø k N (Ab b) a) (2*(s+k)) F6
    _=(Sr.card:ℝ)^(2*(s+k)-1)*∑b∈Sr,∑a:ä k→ä N,‖ø k N (Ab b) a‖^(2*(s+k)):=by rw[←Ï,ÿ]
    _≤(Sr.card:ℝ)^(2*(s+k)-1)*∑b∈Sr,∑a:ä k→ä N,((Q:ℝ)^(2*k)*‖ø k N (Ab b) a‖^(2*s)):=by refine Ç (È fun b _=>È fun a _=>?_) (by positivity);rw[dx,eb,ġ ((Q:ℝ)^(2*k))];exact Ç (Í (Ć _) (pC b a) (2*k)) (by positivity)
    _=(Sr.card:ℝ)^(2*(s+k)-1)*(Q:ℝ)^(2*k)*∑b∈Sr,∑a:ä k→ä N,‖ø k N (Ab b) a‖^(2*s):=by simp_rw[←Ï];ring
   calc(1/(N:ℝ)^k)*∑a:ä k→ä N,‖ø k N (Br r) a‖^(2*(s+k))≤(Sr.card:ℝ)^(2*(s+k)-1)*(Q:ℝ)^(2*k)*∑b∈Sr,((1/(N:ℝ)^k)*∑a:ä k→ä N,‖ø k N (Ab b) a‖^(2*s)):=by have:=Ç gQ (by positivity:(0:ℝ)≤1/(N:ℝ)^k);simpa only[Ï,ρ,mul_left_comm (1/(N:ℝ)^k)]using this
   _=(Sr.card:ℝ)^(2*(s+k)-1)*(Q:ℝ)^(2*k)*∑b∈Sr,(é s k (Ab b):ℝ):=by congr 1;refine Å rfl fun b _=>?_;exact(eJ s k P N (Ab b) (fun x hx=>(Ä.1 (Á.1 hx).1).2) (by have:2*s*P^k≤2*(s+k)*P^k:=aH _ (by omega);omega)).symm
   _≤(Sr.card:ℝ)^(2*(s+k)-1)*(Q:ℝ)^(2*k)*∑_b∈Sr,(é s k (Â 1 Q):ℝ):=by refine Ç (È fun b _=>?_) (by positivity);exact_mod_cast eI s k P p b.1 Κ (Ab b) (fun x hx=>(Ä.1 (Á.1 hx).1).2) (fun x hx=>(Á.1 hx).2)
   _=(Sr.card:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k)*(é s k (Â 1 Q):ℝ):=by
    rw[ù,Ħ];have ϵ:(Sr.card:ℝ)^(2*(s+k)-1)*(Sr.card:ℝ)=(Sr.card:ℝ)^(2*(s+k)):=by rw[←b1,Į F6]
    calc _=((Sr.card:ℝ)^(2*(s+k)-1)*(Sr.card:ℝ))*(Q:ℝ)^(2*k)*(é s k (Â 1 Q):ℝ):=by ring
    _=_:=by rw[ϵ]
   _≤(k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k)*(é s k (Â 1 Q):ℝ):=Ð (Ð (Í (by positivity) (by exact_mod_cast uK) _) (by positivity)) (by positivity)
  set vs:=(ì:Ĉ ((ä (k-1)→ä p)×(ä (k-1)→ä p)));have AT:(f8×ˢf8).filter k7⊆vs.biUnion (fun rr=>((õ (fun _:ä (s+k)=>Br rr.1))×ˢ(õ (fun _:ä (s+k)=>Br rr.2))).filter k7):=by intro⟨x,y⟩ea;have zo:=Á.1 ea;rcases n5 x (Õ.1 zo.1).1 with⟨j5,DE⟩;rcases n5 y (Õ.1 zo.1).2 with⟨j4,DD⟩;exact ð.2 ⟨(j5,j4),Ļ _,Á.2 ⟨Õ.2 ⟨DE,DD⟩,zo.2⟩⟩
  have pL:(vs.card:ℝ)=(p:ℝ)^(2*(k-1)):=by simp only[vs,Γ,Fintype.card_prod,sF,Š];push_cast;rw[vB,eb]
  calc(((f8×ˢf8).filter k7).card:ℝ)≤∑rr∈vs,((((õ (fun _:ä (s+k)=>Br rr.1))×ˢ(õ (fun _:ä (s+k)=>Br rr.2))).filter k7).card:ℝ):=by exact_mod_cast(ą AT).trans Ů
  _≤∑rr∈vs,((k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k)*(é s k (Â 1 Q):ℝ)):=by
   refine È fun rr _=>?_;have NR:((((õ (fun _:ä (s+k)=>Br rr.1))×ˢ(õ (fun _:ä (s+k)=>Br rr.2))).filter k7).card:ℝ)≤ max (é (s+k) k (Br rr.1):ℝ) (é (s+k) k (Br rr.2):ℝ):=by have:=g7 (s+k) k (Br rr.1) (Br rr.2);exact_mod_cast this
   exact NR.trans (ni (mn rr.1) (mn rr.2))
  _=(p:ℝ)^(2*(k-1))*(k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k)*(é s k (Â 1 Q):ℝ):=by rw[ù,Ħ,pL];ring
 have LK:(é (s+k) k I:ℝ)≤2*(((dQ×ˢdQ).filter k7).card:ℝ)+2*(((f8×ˢf8).filter k7).card:ℝ):=by exact_mod_cast rP
 linarith
set_option maxHeartbeats 1600000 in lemma e'(k:ℕ)(hk:3≤k):∀m:ℕ,m≤12*k→∀P:ℕ,1≤P→let s:=k^2+m*k;let Δ:=(k:ℝ)^2*(1-1/(k:ℝ))^m;(é s k (Â 1 P):ℝ)≤(60*(k:ℝ))^(60*(k:ℝ)^3+60*(m:ℝ)*(k:ℝ)^2)*(P:ℝ)^(2*(s:ℝ)-(k:ℝ)*((k:ℝ)+1)/2+Δ):=by
 intro m;induction m with
 |zero=>
  intro _ P vU;dsimp only;simp only[oy];have ϖ:(0:ℝ)<(P:ℝ):=by positivity
  have hO:(é (k^2+0*k) k (Â 1 P):ℝ)≤(P:ℝ)^(2*((k^2+0*k:ℕ):ℝ)):=by
   have nO:é (k^2+0*k) k (Â 1 P)≤P^(2*(k^2+0*k)):=by unfold é;refine(Ō _ _).trans (g8 ?_);rw[Ő,an,Ι,Γ,Š,Ŏ,ş,←eb,vB]
   have qJ:(é (k^2+0*k) k (Â 1 P):ℝ)≤(P:ℝ)^(2*(k^2+0*k)):=by exact_mod_cast nO
   rwa[←Ñ (P:ℝ),Ğ,Α]at qJ
  have LR:(1:ℝ)≤(60*(k:ℝ))^(60*(k:ℝ)^3+60*(0:ℝ)*(k:ℝ)^2):=aP (by exact_mod_cast(by omega:1≤60*k)) (by positivity);have cS:2*((k^2+0*k:ℕ):ℝ)≤2*((k^2+0*k:ℕ):ℝ)-(k:ℝ)*((k:ℝ)+1)/2+(k:ℝ)^2*(1-1/(k:ℝ))^0:=by
   have Pm:(3:ℝ)≤(k:ℝ):=by exact_mod_cast hk
   simp only[fK,œ];nlinarith
  calc(é (k^2+0*k) k (Â 1 P):ℝ)≤1*(P:ℝ)^(2*((k^2+0*k:ℕ):ℝ)):=by rw[ŀ];exact hO
  _≤(60*(k:ℝ))^(60*(k:ℝ)^3+60*(0:ℝ)*(k:ℝ)^2)*(P:ℝ)^(2*((k^2+0*k:ℕ):ℝ)-(k:ℝ)*((k:ℝ)+1)/2+(k:ℝ)^2*(1-1/(k:ℝ))^0):=Ė LR (Ì (by exact_mod_cast vU) cS) (by positivity) (by positivity)
 |succ m ih=>
  intro Ni P vU;set s:=k^2+m*k;have wq:k^2+(m+1)*k=s+k:=by simp only[s];ring
  rw[wq];set Δ:=(k:ℝ)^2*(1-1/(k:ℝ))^m;set CW:=(k:ℝ)^2*(1-1/(k:ℝ))^(m+1);have IY:(3:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have bE:(0:ℝ)<(k:ℝ):=by linarith
  have ϖ:(0:ℝ)<(P:ℝ):=by positivity
  have xY:0≤1-1/(k:ℝ):=by have:1/(k:ℝ)≤1:=(d9 bE).2 (by linarith);linarith
  have zk:0≤Δ:=by positivity
  have sV:Δ≤(k:ℝ)^2:=by have h1:(1-1/(k:ℝ))^m≤1:=pow_le_one₀ xY (by linarith[show(0:ℝ)≤1/(k:ℝ)by positivity]);nlinarith[ĥ (k:ℝ)]
  have qv:CW=Δ-Δ/(k:ℝ):=by simp only[CW,Δ,b1];ring
  have KV:(s:ℝ)≤13*(k:ℝ)^2:=by
   have K9:(m:ℝ)≤12*(k:ℝ):=by exact_mod_cast(by omega:m≤12*k)
   simp only[s,ţ,a9,Ğ];nlinarith
  by_cases kY:P<(4*k)^k
  ·have hO:(é (s+k) k (Â 1 P):ℝ)≤(P:ℝ)^(2*((s+k:ℕ):ℝ)):=by
    have nO:é (s+k) k (Â 1 P)≤P^(2*(s+k)):=by unfold é;refine(Ō _ _).trans (g8 ?_);rw[Ő,an,Ι,Γ,Š,Ŏ,ş,←eb,vB]
    have qJ:(é (s+k) k (Â 1 P):ℝ)≤(P:ℝ)^(2*(s+k)):=by exact_mod_cast nO
    rwa[←Ñ (P:ℝ),Ğ,Α]at qJ
   have Fv:(P:ℝ)^((k:ℝ)*((k:ℝ)+1)/2)≤(60*(k:ℝ))^(60*(k:ℝ)^3+60*((m+1:ℕ):ℝ)*(k:ℝ)^2):=by
    have JV:(P:ℝ)≤(4*(k:ℝ))^k:=by exact_mod_cast kY.le
    have h1:(P:ℝ)^((k:ℝ)*((k:ℝ)+1)/2)≤((4*(k:ℝ))^(k:ℝ))^((k:ℝ)*((k:ℝ)+1)/2):=by rw[Ñ];exact Ă ϖ.le JV (by positivity)
    rw[←û (by positivity)]at h1;have h2:(4*(k:ℝ))^((k:ℝ)*((k:ℝ)*((k:ℝ)+1)/2))≤(60*(k:ℝ))^((k:ℝ)*((k:ℝ)*((k:ℝ)+1)/2)):=Ă (by positivity) (by linarith) (by positivity);refine(h1.trans h2).trans (Ì (by linarith) ?_);nlinarith[af bE.le 2]
   have tn:(P:ℝ)^(2*((s+k:ℕ):ℝ))=(P:ℝ)^((k:ℝ)*((k:ℝ)+1)/2)*(P:ℝ)^(2*((s+k:ℕ):ℝ)-(k:ℝ)*((k:ℝ)+1)/2):=by rw[←æ ϖ];congr 1;ring
   have GD:0≤CW:=by positivity
   calc(é (s+k) k (Â 1 P):ℝ)≤(P:ℝ)^((k:ℝ)*((k:ℝ)+1)/2)*(P:ℝ)^(2*((s+k:ℕ):ℝ)-(k:ℝ)*((k:ℝ)+1)/2):=by rw[←tn];exact hO
   _≤(60*(k:ℝ))^(60*(k:ℝ)^3+60*((m+1:ℕ):ℝ)*(k:ℝ)^2)*(P:ℝ)^(2*((s+k:ℕ):ℝ)-(k:ℝ)*((k:ℝ)+1)/2+CW):=Ė Fv (Ì (by exact_mod_cast vU) (by linarith)) (by positivity) (by positivity)
  ·push Not at kY;set M:=⌊(P:ℝ)^(1/(k:ℝ))⌋₊;have xw:(4*(k:ℝ))≤(P:ℝ)^(1/(k:ℝ)):=by
    have h1:(4*(k:ℝ))^(k:ℝ)≤(P:ℝ):=by rw[Ñ];exact_mod_cast kY
    have h2:=Ă (by positivity) h1 (by positivity:0≤1/(k:ℝ));rw[←û (by positivity),lb bE.ne',İ]at h2;exact h2
   have Fz:4*k≤M:=cW (by exact_mod_cast xw);rcases Nat.exists_prime_lt_and_le_two_mul M (by omega)with⟨p,tG,PD,Iu⟩;haveI:Fact p.Prime:=⟨tG⟩;have l6:(P:ℝ)^(1/(k:ℝ))<(p:ℝ):=by
    have G6:=ö ((P:ℝ)^(1/(k:ℝ)));have LD:(M:ℝ)+1≤(p:ℝ):=by exact_mod_cast(show M+1≤p by omega)
    linarith
   have pm:(p:ℝ)≤2*(P:ℝ)^(1/(k:ℝ)):=by
    have h1:(p:ℝ)≤2*(M:ℝ):=by exact_mod_cast Iu
    have h2:(M:ℝ)≤(P:ℝ)^(1/(k:ℝ)):=þ (by positivity);linarith
   have Κ:(0:ℝ)<(p:ℝ):=by exact_mod_cast tG.pos
   have Am:k<p:=by omega
   have Fu:P≤p^k:=by
    have h1:(P:ℝ)≤(p:ℝ)^k:=by have ϵ:=Í (by positivity) l6.le k;rw[←Ñ ((P:ℝ)^_),←û ϖ.le,Cj bE.ne',İ]at ϵ;exact ϵ
    exact_mod_cast h1
   set Q:=P/p+1;have yQ:(Q:ℝ)≤2*(P:ℝ)/(p:ℝ):=by
    have Fw:2*(p:ℝ)≤(P:ℝ):=by
     have Bz:(P:ℝ)=(P:ℝ)^(1/(k:ℝ))*(P:ℝ)^(1-1/(k:ℝ)):=by rw[←æ ϖ];ring_nf;simp
     have NE:(4:ℝ)≤(P:ℝ)^(1-1/(k:ℝ)):=by have h1:(P:ℝ)^(1/(k:ℝ))≤(P:ℝ)^(1-1/(k:ℝ)):=Ì (by exact_mod_cast vU) (by have:1/(k:ℝ)≤1/3:=Ý (by norm_num) IY;linarith);linarith
     rw[Bz];nlinarith
    have jx:((P/p:ℕ):ℝ)≤(P:ℝ)/(p:ℝ):=by rw[ě Κ];exact_mod_cast eg P p
    have OP:(1:ℝ)≤(P:ℝ)/(p:ℝ):=(fL Κ).2 (by linarith);have OI:2*(P:ℝ)/(p:ℝ)=(P:ℝ)/(p:ℝ)+(P:ℝ)/(p:ℝ):=by ring
    simp only[Q,ţ,Ţ];linarith
   have dG:=ie k s P p hk Am Fu vU;have G5:=ih (by omega) Q (kd _);set E:=2*(s:ℝ)-(k:ℝ)*((k:ℝ)+1)/2+Δ;have FU:0≤E:=by
    have DA:(k:ℝ)^2≤(s:ℝ):=by simp only[s];exact_mod_cast yd (k^2) (m*k)
    simp only[E];nlinarith
   have FV:E≤27*(k:ℝ)^2:=by simp only[E];nlinarith
   set Dm:=(60*(k:ℝ))^(60*(k:ℝ)^3+60*(m:ℝ)*(k:ℝ)^2);have JT:(Q:ℝ)^E≤(2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E):=by
    calc(Q:ℝ)^E≤(2*(P:ℝ)/(p:ℝ))^E:=Ă (by positivity) yQ FU
    _=(2:ℝ)^E*((P:ℝ)^E/(p:ℝ)^E):=by rw[ed,Co (by norm_num) (by positivity),Real.div_rpow ϖ.le Κ.le]
    _=(2:ℝ)^E*(P:ℝ)^E*(p:ℝ)^(-E):=by rw[Ŝ Κ.le,ϝ];ring
    _≤(2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E):=Ð (Ð (Ì (by norm_num:(1:ℝ)≤2) FV) (by positivity)) (by positivity)
   set dw:=2*((s+k:ℕ):ℝ)-(k:ℝ)*((k:ℝ)+1)/2+CW;have pV:2*((s+k:ℝ)^(2*k)*(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2))*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E))≤(1/2:ℝ)*(60*(k:ℝ))^(60*(k:ℝ)^2)*(P:ℝ)^dw:=by
    have IV:((k*(k-1)/2:ℕ):ℝ)=(k:ℝ)*((k:ℝ)-1)/2:=by
     have NI:2∣k*(k-1):=by
      rcases y_ k with⟨t,ht⟩|⟨t,ht⟩;·exact⟨t*(k-1),by rw[ht];ring⟩
      ·exact⟨k*t,by rw[show k-1=2*t by omega];ring⟩
     have h1:2*(k*(k-1)/2)=k*(k-1):=đ NI;have h2:(2:ℝ)*((k*(k-1)/2:ℕ):ℝ)=(k:ℝ)*((k:ℝ)-1):=by
      have:((2*(k*(k-1)/2):ℕ):ℝ)=((k*(k-1):ℕ):ℝ):=by exact_mod_cast h1
      rw[Ğ,Α,Ğ,η (by omega:1≤k),Ţ]at this;exact this
     linarith
    have tJ:(p:ℝ)^(2*s+k*(k-1)/2)*(p:ℝ)^(-E)=(p:ℝ)^((k:ℝ)^2-Δ):=by rw[←Ñ (p:ℝ),←æ Κ];congr 1;push_cast;rw[IV];simp only[E];ring
    have K4:(p:ℝ)^((k:ℝ)^2-Δ)≤(2:ℝ)^((k:ℝ)^2)*(P:ℝ)^((k:ℝ)-Δ/(k:ℝ)):=by
     calc(p:ℝ)^((k:ℝ)^2-Δ)≤(2*(P:ℝ)^(1/(k:ℝ)))^((k:ℝ)^2-Δ):=Ă Κ.le pm (by linarith)
     _=(2:ℝ)^((k:ℝ)^2-Δ)*((P:ℝ)^(1/(k:ℝ)))^((k:ℝ)^2-Δ):=Co (by norm_num) (by positivity)
     _≤(2:ℝ)^((k:ℝ)^2)*(P:ℝ)^((k:ℝ)-Δ/(k:ℝ)):=by rw[←û ϖ.le,show(1/(k:ℝ))*((k:ℝ)^2-Δ)=(k:ℝ)-Δ/(k:ℝ)by field_simp[bE.ne']];exact Ð (Ì (by norm_num:(1:ℝ)≤2) (by linarith)) (by positivity)
    have i_:(P:ℝ)^k*(P:ℝ)^E*(P:ℝ)^((k:ℝ)-Δ/(k:ℝ))=(P:ℝ)^dw:=by rw[←Ñ (P:ℝ) k,←æ ϖ,←æ ϖ];congr 1;simp only[E,dw,qv,ţ];ring
    have uy:2*(s+k:ℝ)^(2*k)*(k:ℝ)^k*(2:ℝ)^(27*(k:ℝ)^2)*(2:ℝ)^((k:ℝ)^2)≤(1/2:ℝ)*(60*(k:ℝ))^(60*(k:ℝ)^2):=by
     have Dw:(s+k:ℝ)≤(60*(k:ℝ))^2:=by nlinarith
     have h1:(s+k:ℝ)^(2*k)≤(60*(k:ℝ))^(4*(k:ℝ)^2):=by
      calc(s+k:ℝ)^(2*k)≤((60*(k:ℝ))^2)^(2*k):=Í (by positivity) Dw _
      _=(60*(k:ℝ))^(4*k):=by rw[←aC];ring_nf
      _=(60*(k:ℝ))^((4*k:ℕ):ℝ):=(Ñ _ _).symm
      _≤(60*(k:ℝ))^(4*(k:ℝ)^2):=Ì (by linarith) (by push_cast;nlinarith)
     have h2:(k:ℝ)^k≤(60*(k:ℝ))^((k:ℝ)^2):=by
      calc(k:ℝ)^k≤(60*(k:ℝ))^k:=Í bE.le (by linarith) k
      _=(60*(k:ℝ))^(k:ℝ):=(Ñ _ _).symm
      _≤(60*(k:ℝ))^((k:ℝ)^2):=Ì (by linarith) (by nlinarith)
     have h3:(2:ℝ)^(27*(k:ℝ)^2)*(2:ℝ)^((k:ℝ)^2)≤(60*(k:ℝ))^(28*(k:ℝ)^2):=by rw[←æ (by norm_num),show 27*(k:ℝ)^2+(k:ℝ)^2=28*(k:ℝ)^2 by ring];exact Ă (by norm_num) (by linarith) (by positivity)
     have h4:(4:ℝ)≤(60*(k:ℝ))^(27*(k:ℝ)^2):=(by linarith:(4:ℝ)≤60*(k:ℝ)).trans (by
      conv_lhs=>rw[←İ (60*(k:ℝ))]
      exact Ì (by linarith) (by nlinarith));have dH:(60*(k:ℝ))^(4*(k:ℝ)^2)*(60*(k:ℝ))^((k:ℝ)^2)*(60*(k:ℝ))^(28*(k:ℝ)^2)*(60*(k:ℝ))^(27*(k:ℝ)^2)=(60*(k:ℝ))^(60*(k:ℝ)^2):=by rw[←æ (by positivity),←æ (by positivity),←æ (by positivity)];congr 1;ring
     have a7:4*((s+k:ℝ)^(2*k)*(k:ℝ)^k*((2:ℝ)^(27*(k:ℝ)^2)*(2:ℝ)^((k:ℝ)^2)))≤(60*(k:ℝ))^(60*(k:ℝ)^2):=by rw[←dH];have ha:=Ė h1 h2 (by positivity) (by positivity);have hb:=Ė ha h3 (by positivity) (by positivity);have hc:=Ė h4 hb (by positivity) (by positivity);linarith
     linarith
    calc 2*((s+k:ℝ)^(2*k)*(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2))*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E))=(2*(s+k:ℝ)^(2*k)*(k:ℝ)^k*(2:ℝ)^(27*(k:ℝ)^2))*((P:ℝ)^k*(P:ℝ)^E)*((p:ℝ)^(2*s+k*(k-1)/2)*(p:ℝ)^(-E)):=by ring
    _≤(2*(s+k:ℝ)^(2*k)*(k:ℝ)^k*(2:ℝ)^(27*(k:ℝ)^2))*((P:ℝ)^k*(P:ℝ)^E)*((2:ℝ)^((k:ℝ)^2)*(P:ℝ)^((k:ℝ)-Δ/(k:ℝ))):=by rw[tJ];gcongr
    _=(2*(s+k:ℝ)^(2*k)*(k:ℝ)^k*(2:ℝ)^(27*(k:ℝ)^2)*(2:ℝ)^((k:ℝ)^2))*((P:ℝ)^k*(P:ℝ)^E*(P:ℝ)^((k:ℝ)-Δ/(k:ℝ))):=by ring
    _≤(1/2:ℝ)*(60*(k:ℝ))^(60*(k:ℝ)^2)*(P:ℝ)^dw:=by rw[i_];gcongr
   have sn:2*((p:ℝ)^(2*(k-1))*(k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k))*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E))≤(1/2:ℝ)*(60*(k:ℝ))^(60*(k:ℝ)^2)*(P:ℝ)^dw:=by
    have N6:(Q:ℝ)^(2*k)≤(2:ℝ)^(2*k)*(P:ℝ)^(2*k)*(p:ℝ)^(-((2*k:ℕ):ℝ)):=by
     calc(Q:ℝ)^(2*k)≤(2*(P:ℝ)/(p:ℝ))^(2*k):=Í (by positivity) yQ _
     _=(2:ℝ)^(2*k)*(P:ℝ)^(2*k)*((p:ℝ)^(2*k))⁻¹:=by rw[ee,š,ϝ]
     _=(2:ℝ)^(2*k)*(P:ℝ)^(2*k)*(p:ℝ)^(-((2*k:ℕ):ℝ)):=by rw[Ŝ Κ.le,Ñ]
    have tJ:(p:ℝ)^(2*(k-1))*(p:ℝ)^(-((2*k:ℕ):ℝ))*(p:ℝ)^(-E)≤(P:ℝ)^(-Δ/(k:ℝ)):=by
     rw[←Ñ (p:ℝ) (2*(k-1)),←æ Κ,←æ Κ];have km:((2*(k-1):ℕ):ℝ)+-((2*k:ℕ):ℝ)+-E≤-Δ:=by
      have wQ:((2*(k-1):ℕ):ℝ)=2*(k:ℝ)-2:=by rw[Ğ,Α,η (by omega:1≤k),Ţ];ring
      have DA:(k:ℝ)^2≤(s:ℝ):=by simp only[s];exact_mod_cast yd (k^2) (m*k)
      rw[wQ];push_cast;simp only[E];nlinarith
     have lB:(1:ℝ)≤(p:ℝ):=by exact_mod_cast tG.one_le
     calc(p:ℝ)^(((2*(k-1):ℕ):ℝ)+-((2*k:ℕ):ℝ)+-E)≤(p:ℝ)^(-Δ):=Ì lB km
     _≤((P:ℝ)^(1/(k:ℝ)))^(-Δ):=by rw[Ŝ Κ.le,Ŝ (by positivity)];exact et (by positivity) (Ă (by positivity) l6.le zk)
     _=(P:ℝ)^(-Δ/(k:ℝ)):=by rw[←û ϖ.le];congr 1;ring
    have i_:(P:ℝ)^(2*k)*(P:ℝ)^E*(P:ℝ)^(-Δ/(k:ℝ))=(P:ℝ)^dw:=by rw[←Ñ (P:ℝ) (2*k),←æ ϖ,←æ ϖ];congr 1;simp only[E,dw,qv,ţ,Ğ,Α];ring
    have uy:2*(k:ℝ)^(2*(s+k))*(2:ℝ)^(2*k)*(2:ℝ)^(27*(k:ℝ)^2)≤(1/2:ℝ)*(60*(k:ℝ))^(60*(k:ℝ)^2):=by
     have h1:(k:ℝ)^(2*(s+k))≤(60*(k:ℝ))^(28*(k:ℝ)^2):=by
      calc(k:ℝ)^(2*(s+k))≤(60*(k:ℝ))^(2*(s+k)):=Í bE.le (by linarith) _
      _=(60*(k:ℝ))^((2*(s+k):ℕ):ℝ):=(Ñ _ _).symm
      _≤(60*(k:ℝ))^(28*(k:ℝ)^2):=Ì (by linarith) (by push_cast;nlinarith)
     have h2:(2:ℝ)^(2*k)*(2:ℝ)^(27*(k:ℝ)^2)≤(60*(k:ℝ))^(29*(k:ℝ)^2):=by
      rw[←Ñ (2:ℝ) (2*k),←æ (by norm_num)];calc(2:ℝ)^(((2*k:ℕ):ℝ)+27*(k:ℝ)^2)≤(2:ℝ)^(29*(k:ℝ)^2):=Ì (by norm_num) (by push_cast;nlinarith)
      _≤(60*(k:ℝ))^(29*(k:ℝ)^2):=Ă (by norm_num) (by linarith) (by positivity)
     have h3:(4:ℝ)≤(60*(k:ℝ))^(3*(k:ℝ)^2):=(by linarith:(4:ℝ)≤60*(k:ℝ)).trans (by
      conv_lhs=>rw[←İ (60*(k:ℝ))]
      exact Ì (by linarith) (by nlinarith));have dH:(60*(k:ℝ))^(28*(k:ℝ)^2)*(60*(k:ℝ))^(29*(k:ℝ)^2)*(60*(k:ℝ))^(3*(k:ℝ)^2)=(60*(k:ℝ))^(60*(k:ℝ)^2):=by rw[←æ (by positivity),←æ (by positivity)];congr 1;ring
     have a7:4*((k:ℝ)^(2*(s+k))*((2:ℝ)^(2*k)*(2:ℝ)^(27*(k:ℝ)^2)))≤(60*(k:ℝ))^(60*(k:ℝ)^2):=by rw[←dH];have ha:=Ė h1 h2 (by positivity) (by positivity);have hb:=Ė ha h3 (by positivity) (by positivity);linarith
     linarith
    calc 2*((p:ℝ)^(2*(k-1))*(k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k))*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E))≤2*((p:ℝ)^(2*(k-1))*(k:ℝ)^(2*(s+k))*((2:ℝ)^(2*k)*(P:ℝ)^(2*k)*(p:ℝ)^(-((2*k:ℕ):ℝ))))*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E)):=by gcongr
    _=(2*(k:ℝ)^(2*(s+k))*(2:ℝ)^(2*k)*(2:ℝ)^(27*(k:ℝ)^2))*((P:ℝ)^(2*k)*(P:ℝ)^E)*((p:ℝ)^(2*(k-1))*(p:ℝ)^(-((2*k:ℕ):ℝ))*(p:ℝ)^(-E)):=by ring
    _≤(2*(k:ℝ)^(2*(s+k))*(2:ℝ)^(2*k)*(2:ℝ)^(27*(k:ℝ)^2))*((P:ℝ)^(2*k)*(P:ℝ)^E)*(P:ℝ)^(-Δ/(k:ℝ)):=by gcongr
    _=(2*(k:ℝ)^(2*(s+k))*(2:ℝ)^(2*k)*(2:ℝ)^(27*(k:ℝ)^2))*((P:ℝ)^(2*k)*(P:ℝ)^E*(P:ℝ)^(-Δ/(k:ℝ))):=by ring
    _≤(1/2:ℝ)*(60*(k:ℝ))^(60*(k:ℝ)^2)*(P:ℝ)^dw:=by rw[i_];gcongr
   have J5:(é s k (Â 1 Q):ℝ)≤Dm*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E)):=G5.trans (Ç JT (by positivity));have xR:Dm*(60*(k:ℝ))^(60*(k:ℝ)^2)=(60*(k:ℝ))^(60*(k:ℝ)^3+60*((m+1:ℕ):ℝ)*(k:ℝ)^2):=by simp only[Dm];rw[←æ (by positivity)];congr 1;push_cast;ring
   calc(é (s+k) k (Â 1 P):ℝ)≤2*(((s+k:ℝ)^(2*k)*(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2))+((p:ℝ)^(2*(k-1))*(k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k)))*(Dm*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E))):=dG.trans (Ç J5 (by positivity))
   _=Dm*(2*((s+k:ℝ)^(2*k)*(k:ℝ)^k*(P:ℝ)^k*(p:ℝ)^(2*s+k*(k-1)/2))*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E))+2*((p:ℝ)^(2*(k-1))*(k:ℝ)^(2*(s+k))*(Q:ℝ)^(2*k))*((2:ℝ)^(27*(k:ℝ)^2)*(P:ℝ)^E*(p:ℝ)^(-E))):=by ring
   _≤Dm*((1/2:ℝ)*(60*(k:ℝ))^(60*(k:ℝ)^2)*(P:ℝ)^dw+(1/2:ℝ)*(60*(k:ℝ))^(60*(k:ℝ)^2)*(P:ℝ)^dw):=Ç (b5 pV sn) (by positivity)
   _=(Dm*(60*(k:ℝ))^(60*(k:ℝ)^2))*(P:ℝ)^dw:=by ring
   _=(60*(k:ℝ))^(60*(k:ℝ)^3+60*((m+1:ℕ):ℝ)*(k:ℝ)^2)*(P:ℝ)^dw:=by rw[xR]
lemma j3:jg:=by
 refine⟨780,by norm_num,fun k P hk hP=>?_⟩;have nR:=e' k hk (12*k) b4 P hP;have DB:k^2+12*k*k=13*k^2:=by ring
 rw[DB]at nR;have bE:(0:ℝ)<(k:ℝ):=by positivity
 have h1:(60*(k:ℝ))^(60*(k:ℝ)^3+60*((12*k:ℕ):ℝ)*(k:ℝ)^2)≤(780*(k:ℝ))^(780*(k:ℝ)^3):=by
  have cS:60*(k:ℝ)^3+60*((12*k:ℕ):ℝ)*(k:ℝ)^2=780*(k:ℝ)^3:=by push_cast;ring
  rw[cS];exact Ă (by positivity) (by linarith) (by positivity)
 have h2:(k:ℝ)^2*(1-1/(k:ℝ))^(12*k)≤(k:ℝ)^2/160000:=by
  have Kx:1-1/(k:ℝ)≤Ã (-(1/(k:ℝ))):=by have:=å (-(1/(k:ℝ)));linarith
  have lC:0≤1-1/(k:ℝ):=by have:1/(k:ℝ)≤1:=(d9 bE).2 (by exact_mod_cast(by omega:1≤k));linarith
  have ϵ:(1-1/(k:ℝ))^(12*k)≤Ã (-12):=by
   calc(1-1/(k:ℝ))^(12*k)≤(Ã (-(1/(k:ℝ))))^(12*k):=Í lC Kx _
   _=Ã (((12*k:ℕ):ℝ)*-(1/(k:ℝ))):=(ĕ _ _).symm
   _=Ã (-12):=by congr 1;push_cast;field_simp[bE.ne']
  have ul:Ã (-12)≤1/160000:=by
   rw[aE,←ř];refine Ý (by norm_num) ?_;have G8:(2.718:ℝ)≤Ã 1:=by have pd:=ń (by norm_num:(0:ℝ)≤1) 7;norm_num[Ā,Ó]at pd;linarith
   have Ju:Ã 12=(Ã 1)^12:=by rw[←ĕ];norm_num
   rw[Ju];calc(160000:ℝ)≤(2.718:ℝ)^12:=by norm_num
   _≤(Ã 1)^12:=Í (by norm_num) G8 12
  have bL:=ϵ.trans ul;calc(k:ℝ)^2*(1-1/(k:ℝ))^(12*k)≤(k:ℝ)^2*(1/160000):=Ç bL (ĥ _)
  _=(k:ℝ)^2/160000:=by ring
 refine nR.trans (Ė h1 (Ì (by exact_mod_cast hP) (by linarith)) (by positivity) (by positivity))
lemma sol_L37:p9:=jq j3
end
section
open Finset Real Complex
open scoped BigOperators ComplexConjugate
def ū(θ:ℝ):ℂ:=-((1/2:ℝ):ℂ)-À*((Real.cos (θ/2)/(2*ć (θ/2)):ℝ):ℂ)
lemma dr{θ:ℝ}(lA:ć (θ/2)≠0):ū θ*(Ë (À*(θ:ℂ))-1)=1:=by
 have KP:θ=2*(θ/2):=by ring
 have cS:Ë (À*(θ:ℂ))-1=(((Real.cos θ-1:ℝ):ℂ)+À*(ć θ:ℂ)):=by rw[ġ À (θ:ℂ),eN];push_cast;ring
 rw[cS];have AW:Real.cos θ-1=-2*ć (θ/2)^2:=by
  conv_lhs=>rw[KP,vF]
  have:=a3 (θ/2);linarith
 have tq:ć θ=2*ć (θ/2)*Real.cos (θ/2):=by conv_lhs=>rw[KP,v5]
 rw[AW,tq];apply Complex.ext;·simp only[ū,gO,ln,gM,ŵ,fQ,cB,fR,lo,gP,gJ,gN,vM,vL,lW,es,ŀ,lN,bu];field_simp[lA];linarith[a3 (θ/2)]
 ·simp only[ū,gP,ln,gM,ŵ,fQ,cB,fR,lo,gO,gJ,gN,vM,Complex.one_im,lW,es,ŀ,lN,bu];field_simp[lA];ring
lemma c_{θ:ℝ}(HG:0<θ)(KO:θ≤Ê):‖ū θ‖≤Ê/(2*θ):=by
 have iQ:0<ć (θ/2):=Ł (by linarith) (by linarith[Ņ]);have mM:θ/Ê≤ć (θ/2):=by have h:=lr (show 0≤θ/2 by linarith) (show θ/2≤Ê/2 by linarith);linarith[show(2/Ê)*(θ/2)=θ/Ê by field_simp[Ņ.ne']]
 have fn:‖ū θ‖^2=(1/(2*ć (θ/2)))^2:=by rw[←ũ,Complex.normSq_apply];simp only[ū,ln,gM,ŵ,gO,fQ,fR,cB,gJ,gN,gP,lW,es,ŀ,bu,eu];field_simp[iQ.ne'];nlinarith[a3 (θ/2)]
 have tQ:‖ū θ‖=1/(2*ć (θ/2)):=by
  have h1:0≤‖ū θ‖:=Ć _;have h2:0≤1/(2*ć (θ/2)):=by positivity
  nlinarith
 rw[tQ];calc 1/(2*ć (θ/2))≤1/(2*(θ/Ê)):=Ý (by positivity) (by linarith)
 _=Ê/(2*θ):=by field_simp[Ņ.ne',HG.ne']
lemma eU{Ϥ ύ:ℝ}(h1:0<Ϥ)(Hx:Ϥ≤ύ)(h2:ύ≤Ê):‖ū Ϥ-ū ύ‖=Real.cos (Ϥ/2)/(2*ć (Ϥ/2))-Real.cos (ύ/2)/(2*ć (ύ/2)):=by
 have nk:0<ć (Ϥ/2):=Ł (by linarith) (by linarith[Ņ]);have zO:0<ć (ύ/2):=Ł (by linarith) (by linarith[Ņ]);have aO:ū Ϥ-ū ύ=-À*(((Real.cos (Ϥ/2)/(2*ć (Ϥ/2))-Real.cos (ύ/2)/(2*ć (ύ/2)):ℝ):ℂ)):=by simp only[ū];push_cast;ring
 rw[aO,Đ,x3,cD,ŀ,Ġ,ť];apply ĩ;have xf:Real.cos (ύ/2)≤Real.cos (Ϥ/2):=Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith[Ņ]) (by linarith);have qH:ć (Ϥ/2)≤ć (ύ/2):=bx (by linarith[Ņ]) (by linarith) (by linarith);have G':0≤Real.cos (ύ/2):=mu ⟨by linarith[Ņ],by linarith⟩;have h1:Real.cos (ύ/2)/(2*ć (ύ/2))≤Real.cos (Ϥ/2)/(2*ć (Ϥ/2)):=aU (by linarith) xf (by positivity) (by linarith);linarith
lemma bf{N M:ℕ}(od:N≤M)(φ:ℕ→ℝ)(a1:ℝ)(ps:0<a1)(gx:∀n∈ó (N+1) M,a1≤φ (n+1)-φ n)(i7:∀n∈ó (N+1) M,φ (n+1)-φ n≤Ê)(xd:∀n∈ó (N+1) (M-1),φ (n+2)-φ (n+1)≤φ (n+1)-φ n):‖∑n∈Î N M,Ë (À*(φ n:ℂ))‖≤1+8/a1:=by
 by_cases hM:M≤N+1
 ·have ϥ:(Î N M).card≤1:=by rw[bT];omega
  calc‖∑n∈Î N M,Ë (À*(φ n:ℂ))‖≤∑n∈Î N M,‖Ë (À*(φ n:ℂ))‖:=ď _ _
  _=((Î N M).card:ℝ):=by
   have:∀n:ℕ,‖Ë (À*(φ n:ℂ))‖=1:=fun n=>by rw[ġ À,ý]
   simp[this]
  _≤1:=by exact_mod_cast ϥ
  _≤1+8/a1:=by linarith[show 0<8/a1 by positivity]
 ·push Not at hM;let e:ℕ→ℂ:=fun n=>Ë (À*(φ n:ℂ));let d:ℕ→ℝ:=fun n=>φ (n+1)-φ n;let w:ℕ→ℂ:=fun n=>ū (d n);have ko:∀n:ℕ,‖e n‖=1:=fun n=>by simp only[e];rw[ġ À,ý]
  have dG:∀n∈ó (N+1) M,e n=w n*(e (n+1)-e n):=by
   intro n hn;have iq:0<d n:=î ps (gx n hn);have NO:d n≤Ê:=i7 n hn;have lA:ć (d n/2)≠0:=(Ł (by linarith) (by linarith[Ņ])).ne';have aO:e (n+1)-e n=e n*(Ë (À*(d n:ℂ))-1):=by simp only[e,d,bj,←ę];push_cast;ring_nf
   rw[aO,←ρ,ġ (w n) (e n),ρ,dr lA,œ]
  have wn:Î N M=insert M (ó (N+1) M):=by ext x;simp only[ğ,ċ,ô];omega
  have D0:M∉ó (N+1) M:=by simp only[ô];omega
  have H8:∀K:ℕ,N+1<K→∑n∈ó (N+1) K,w n*(e (n+1)-e n)=w (K-1)*e K-w (N+1)*e (N+1)+∑n∈ó (N+1) (K-1),(w n-w (n+1))*e (n+1):=by
   intro K hK;induction K with
   |zero=>omega
   |succ k ih=>
    by_cases hk:k=N+1
    ·subst hk;have h1:ó (N+1) (N+1+1)={N+1}:=by ext x;simp only[ô,bq];omega
     have h2:ó (N+1) (N+1)=∅:=Finset.Ico_self _;rw[h1,ş,h2,gZ,ĳ];ring
    ·have IX:N+1<k:=by omega
     have FH:ó (N+1) (k+1)=insert k (ó (N+1) k):=by ext x;simp only[ô,ċ];omega
     have FG:ó (N+1) k=insert (k-1) (ó (N+1) (k-1)):=by ext x;simp only[ô,ċ];omega
     rw[FH,Ċ (by simp only[ô];omega),ih IX,ş,FG,Ċ (by simp only[ô];omega)];have wQ:k-1+1=k:=by omega
     rw[wQ];ring
  have Ϙ:∑n∈Î N M,e n=e M+(w (M-1)*e M-w (N+1)*e (N+1)+∑n∈ó (N+1) (M-1),(w n-w (n+1))*e (n+1)):=by rw[wn,Ċ D0,Å rfl dG,H8 M hM]
  let eY:ℕ→ℝ:=fun n=>Real.cos (d n/2)/(2*ć (d n/2));have ip:∀n∈ó (N+1) (M-1),‖w n-w (n+1)‖=eY (n+1)-eY n:=by
   intro n hn;have iW:n∈ó (N+1) M:=by simp only[ô]at hn⊢;omega
   have l7:n+1∈ó (N+1) M:=by simp only[ô]at hn⊢;omega
   rw[OY];exact eU (î ps (gx (n+1) l7)) (xd n hn) (i7 n iW)
  have ii:∑n∈ó (N+1) (M-1),(eY (n+1)-eY n)=eY (M-1)-eY (N+1):=by
   suffices∀K:ℕ,N+1≤K→∑n∈ó (N+1) K,(eY (n+1)-eY n)=eY K-eY (N+1)from this (M-1) (by omega);intro K hK;induction K,hK using ϧ with
   |base=>simp
   |succ k N9 ih=>
    have J7:ó (N+1) (k+1)=insert k (ó (N+1) k):=by ext x;simp only[ô,ċ];omega
    rw[J7,Ċ (by simp only[ô];omega),ih];ring
  have KR:‖w (M-1)‖≤Ê/(2*a1):=by have hm:M-1∈ó (N+1) M:=ô.mpr ⟨by omega,by omega⟩;exact(c_ (î ps (gx _ hm)) (i7 _ hm)).trans (ë Ņ.le (by positivity) (by linarith[gx _ hm]))
  have KQ:‖w (N+1)‖≤Ê/(2*a1):=by have hm:N+1∈ó (N+1) M:=ô.mpr ⟨b4,hM⟩;exact(c_ (î ps (gx _ hm)) (i7 _ hm)).trans (ë Ņ.le (by positivity) (by linarith[gx _ hm]))
  have xe:eY (M-1)-eY (N+1)≤Ê/(2*a1):=by
   have hm:M-1∈ó (N+1) M:=ô.mpr ⟨by omega,by omega⟩;have hn:N+1∈ó (N+1) M:=ô.mpr ⟨b4,hM⟩;have ET:0≤eY (N+1):=by
    apply d8;·exact mu ⟨by linarith[ps,gx _ hn,Ņ],by linarith[i7 _ hn]⟩
    ·exact ag (by norm_num) (Ł (by linarith[ps,gx _ hn]) (by linarith[i7 _ hn,Ņ])).le
   have EU:eY (M-1)≤‖w (M-1)‖:=by
    have h1:|eY (M-1)|≤‖w (M-1)‖:=by
     have:(w (M-1)).im=-eY (M-1):=by simp only[w,ū,eY,gJ,gN,cB,gP,fQ,fR,ŵ];ring
     have h2:=cE (w (M-1));rwa[this,dB]at h2
    exact(le_abs_self _).trans h1
   linarith
  have G3:‖∑n∈ó (N+1) (M-1),(w n-w (n+1))*e (n+1)‖≤Ê/(2*a1):=by
   calc‖∑n∈ó (N+1) (M-1),(w n-w (n+1))*e (n+1)‖≤∑n∈ó (N+1) (M-1),‖(w n-w (n+1))*e (n+1)‖:=ď _ _
   _=∑n∈ó (N+1) (M-1),(eY (n+1)-eY n):=by refine Å rfl fun n hn=>?_;rw[Đ,ko,œ,ip n hn]
   _=eY (M-1)-eY (N+1):=ii
   _≤Ê/(2*a1):=xe
  rw[Ϙ];have fz:‖e M+(w (M-1)*e M-w (N+1)*e (N+1)+∑n∈ó (N+1) (M-1),(w n-w (n+1))*e (n+1))‖≤‖e M‖+‖w (M-1)*e M‖+‖w (N+1)*e (N+1)‖+‖∑n∈ó (N+1) (M-1),(w n-w (n+1))*e (n+1)‖:=by have h1:=Ų (e M) (w (M-1)*e M-w (N+1)*e (N+1)+∑n∈ó (N+1) (M-1),(w n-w (n+1))*e (n+1));have h2:=Ų (w (M-1)*e M-w (N+1)*e (N+1)) (∑n∈ó (N+1) (M-1),(w n-w (n+1))*e (n+1));have h3:=ŧ (w (M-1)*e M) (w (N+1)*e (N+1));linarith
  rw[ko M,Đ,ko M,œ,Đ,ko (N+1),œ]at fz;have Ip:3*Ê/(2*a1)≤8/a1:=by have Iq:Ê≤4:=Real.pi_le_four;rw[ĵ (by positivity) ps];nlinarith
  linarith[show Ê/(2*a1)+Ê/(2*a1)+Ê/(2*a1)=3*Ê/(2*a1)by ring]
lemma mz{N M H:ℕ}(od:N≤M)(hH:1≤H)(a:ℕ→ℂ)(ha:∀n,‖a n‖≤1):(H:ℝ)*‖∑n∈Î N M,a n‖^2≤((M-N+H:ℕ):ℝ)*(((M-N:ℕ):ℝ)+2*∑h∈Â 1 (H-1),‖∑n∈Î N (M-h),a (n+h)*conj (a n)‖):=by
 let b:ℕ→ℂ:=fun n=>if n∈Î N M then a n else 0;have pH:(H:ℂ)*∑n∈Î N M,a n=∑m∈Î N (M+H),∑h∈Æ H,b (m-h):=by
  rw[ÿ];have bZ:∀h∈Æ H,∑m∈Î N (M+H),b (m-h)=∑n∈Î N M,a n:=by
   intro h hh;have Li:h<H:=á.mp hh;have χ:(Î N (M+H)).filter (fun m=>m-h∈Î N M)=(Î N M).image (fun n=>n+h):=by
    ext m;simp only[Á,ğ,Ö];constructor;·rintro⟨⟨_,_⟩,h1,h2⟩;exact⟨m-h,⟨h1,h2⟩,by omega⟩
    ·rintro⟨n,⟨iW,l7⟩,rfl⟩;exact⟨⟨by omega,by omega⟩,by omega,by omega⟩
   calc∑m∈Î N (M+H),b (m-h)=∑m∈(Î N (M+H)).filter (fun m=>m-h∈Î N M),a (m-h):=by rw[Ŀ]
   _=∑m∈(Î N M).image (fun n=>n+h),a (m-h):=by rw[χ]
   _=∑n∈Î N M,a n:=by rw[Ĩ (fun x _ y _ ea=>by omega)];refine Å rfl fun n _=>by simp
  rw[Å rfl bZ,ù,e4,Ħ]
 have AQ:(H:ℝ)^2*‖∑n∈Î N M,a n‖^2≤((M-N+H:ℕ):ℝ)*∑m∈Î N (M+H),‖∑h∈Æ H,b (m-h)‖^2:=by
  have h1:‖(H:ℂ)*∑n∈Î N M,a n‖^2=(H:ℝ)^2*‖∑n∈Î N M,a n‖^2:=by rw[Đ,ģ,š]
  rw[←h1,pH];have fz:‖∑m∈Î N (M+H),∑h∈Æ H,b (m-h)‖≤∑m∈Î N (M+H),‖∑h∈Æ H,b (m-h)‖:=ď _ _;have fn:=Í (Ć _) fz 2;have ES:=ru (s:=Î N (M+H)) (f:=fun m=>‖∑h∈Æ H,b (m-h)‖);have ϥ:(Î N (M+H)).card=M-N+H:=by rw[bT];omega
  rw[ϥ]at ES;exact fn.trans ES
 have fB:∑m∈Î N (M+H),‖∑h∈Æ H,b (m-h)‖^2=∑Ř∈Æ H,∑Ŋ∈Æ H,(∑m∈Î N (M+H),b (m-Ř)*conj (b (m-Ŋ))).re:=by
  have bR:∀m:ℕ,‖∑h∈Æ H,b (m-h)‖^2=∑Ř∈Æ H,∑Ŋ∈Æ H,(b (m-Ř)*conj (b (m-Ŋ))).re:=by
   intro m;have h1:((‖∑h∈Æ H,b (m-h)‖^2:ℝ):ℂ)=(∑h∈Æ H,b (m-h))*conj (∑h∈Æ H,b (m-h)):=by rw[aL,ũ,Ś]
   have sJ:=Τ cZ h1;rw[ŵ,bN,ĸ]at sJ;simp_rw[Ï]at sJ;rw[gK]at sJ;rw[sJ];refine Å rfl fun Ř _=>?_;rw[gK]
  simp_rw[bR];rw[ÿ];refine Å rfl fun Ř _=>?_;rw[ÿ];refine Å rfl fun Ŋ _=>?_;rw[gK]
 have tF:∀Ř∈Æ H,∀Ŋ∈Æ H,(∑m∈Î N (M+H),b (m-Ř)*conj (b (m-Ŋ))).re≤ if Ř=Ŋ then((M-N:ℕ):ℝ)else if Ŋ<Ř then‖∑n∈Î N (M-(Ř-Ŋ)),a (n+(Ř-Ŋ))*conj (a n)‖else‖∑n∈Î N (M-(Ŋ-Ř)),a (n+(Ŋ-Ř))*conj (a n)‖:=by
  intro Ř nW Ŋ ub;have vm:Ř<H:=á.mp nW;have yW:Ŋ<H:=á.mp ub;by_cases ψ:Ř=Ŋ
  ·subst ψ;rw[Η rfl];have χ:(Î N (M+H)).filter (fun m=>m-Ř∈Î N M)=(Î N M).image (fun n=>n+Ř):=by
    ext m;simp only[Á,ğ,Ö];constructor;·rintro⟨⟨_,_⟩,h1,h2⟩;exact⟨m-Ř,⟨h1,h2⟩,by omega⟩
    ·rintro⟨n,⟨iW,l7⟩,rfl⟩;exact⟨⟨by omega,by omega⟩,by omega,by omega⟩
   calc(∑m∈Î N (M+H),b (m-Ř)*conj (b (m-Ř))).re=∑m∈Î N (M+H),‖b (m-Ř)‖^2:=by rw[gK];refine Å rfl fun m _=>?_;rw[aL,ŵ,ũ]
   _=∑m∈(Î N (M+H)).filter (fun m=>m-Ř∈Î N M),‖a (m-Ř)‖^2:=by rw[Ŀ];refine Å rfl fun m _=>?_;simp only[b];split_ifs<;>simp
   _=∑n∈Î N M,‖a n‖^2:=by rw[χ,Ĩ (fun x _ y _ ea=>by omega)];refine Å rfl fun n _=>by simp
   _≤∑_n∈Î N M,(1:ℝ):=È fun n _=>by nlinarith[ha n,Ć (a n)]
   _=((M-N:ℕ):ℝ):=by simp[bT]
  ·rw[Ŧ ψ];have cs:∀p q:ℕ,p<H→q<H→p<q→∑m∈Î N (M+H),b (m-q)*conj (b (m-p))=∑n∈Î N (M-(q-p)),conj (a (n+(q-p))*conj (a n)):=by
    intro p q hp hq hpq;have χ:(Î N (M+H)).filter (fun m=>m-q∈Î N M∧m-p∈Î N M)=(Î N (M-(q-p))).image (fun n=>n+q):=by
     ext m;simp only[Á,ğ,Ö];constructor;·rintro⟨⟨_,_⟩,⟨h1,h2⟩,⟨h3,h4⟩⟩;exact⟨m-q,⟨h1,by omega⟩,by omega⟩
     ·rintro⟨n,⟨iW,l7⟩,rfl⟩;exact⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
    calc∑m∈Î N (M+H),b (m-q)*conj (b (m-p))=∑m∈(Î N (M+H)).filter (fun m=>m-q∈Î N M∧m-p∈Î N M),a (m-q)*conj (a (m-p)):=by rw[Ŀ];refine Å rfl fun m _=>?_;simp only[b];split_ifs<;>simp_all
    _=∑m∈(Î N (M-(q-p))).image (fun n=>n+q),a (m-q)*conj (a (m-p)):=by rw[χ]
    _=∑n∈Î N (M-(q-p)),conj (a (n+(q-p))*conj (a n)):=by
     rw[Ĩ (fun x _ y _ ea=>by omega)];refine Å rfl fun n _=>?_;have h1:n+q-q=n:=by omega
     have h2:n+q-p=n+(q-p):=by omega
     rw[h1,h2,bO,vC,ġ]
   by_cases iJ:Ŋ<Ř;·rw[Η iJ,cs Ŋ Ř yW vm iJ,←bN,kh];exact qn _
   ·rw[Ŧ iJ];have IL:Ř<Ŋ:=by omega
    have fd:∑m∈Î N (M+H),b (m-Ř)*conj (b (m-Ŋ))=conj (∑m∈Î N (M+H),b (m-Ŋ)*conj (b (m-Ř))):=by rw[bN];refine Å rfl fun m _=>?_;rw[bO,vC,ġ]
    rw[fd,kh,cs Ř Ŋ vm yW IL,←bN,kh];exact qn _
 have pz:∑Ř∈Æ H,∑Ŋ∈Æ H,(∑m∈Î N (M+H),b (m-Ř)*conj (b (m-Ŋ))).re≤(H:ℝ)*(((M-N:ℕ):ℝ)+2*∑h∈Â 1 (H-1),‖∑n∈Î N (M-h),a (n+h)*conj (a n)‖):=by
  let F:ℕ→ℝ:=fun h=>‖∑n∈Î N (M-h),a (n+h)*conj (a n)‖;have d5:∑Ř∈Æ H,∑Ŋ∈Æ H,(∑m∈Î N (M+H),b (m-Ř)*conj (b (m-Ŋ))).re≤∑Ř∈Æ H,∑Ŋ∈Æ H,(if Ř=Ŋ then((M-N:ℕ):ℝ)else if Ŋ<Ř then F (Ř-Ŋ)else F (Ŋ-Ř)):=È fun Ř nW=>È fun Ŋ ub=>tF Ř nW Ŋ ub;have kB:∑Ř∈Æ H,∑Ŋ∈Æ H,(if Ř=Ŋ then((M-N:ℕ):ℝ)else if Ŋ<Ř then F (Ř-Ŋ)else F (Ŋ-Ř))≤(H:ℝ)*(((M-N:ℕ):ℝ)+2*∑h∈Â 1 (H-1),F h):=by
   have zQ:∀Ř∈Æ H,∑Ŋ∈Æ H,(if Ř=Ŋ then((M-N:ℕ):ℝ)else if Ŋ<Ř then F (Ř-Ŋ)else F (Ŋ-Ř))≤((M-N:ℕ):ℝ)+2*∑h∈Â 1 (H-1),F h:=by
    intro Ř nW;have vm:Ř<H:=á.mp nW;have Ϻ:∑Ŋ∈Æ H,(if Ř=Ŋ then((M-N:ℕ):ℝ)else if Ŋ<Ř then F (Ř-Ŋ)else F (Ŋ-Ř))=((M-N:ℕ):ℝ)+(∑Ŋ∈(Æ H).filter (fun Ŋ=>Ŋ<Ř),F (Ř-Ŋ))+(∑Ŋ∈(Æ H).filter (fun Ŋ=>Ř<Ŋ),F (Ŋ-Ř)):=by
     have AN:Ϯ ({Ř}:Ĉ ℕ) ((Æ H).filter (fun Ŋ=>Ŋ<Ř)):=by rw[į];intro x Cu GH;simp only[bq]at Cu;simp only[Á]at GH;omega
     have AM:Ϯ ({Ř}∪(Æ H).filter (fun Ŋ=>Ŋ<Ř)) ((Æ H).filter (fun Ŋ=>Ř<Ŋ)):=by rw[į];intro x Cu GH;simp only[ĺ,bq,Á]at Cu GH;omega
     have kx:Æ H=({Ř}∪(Æ H).filter (fun Ŋ=>Ŋ<Ř))∪(Æ H).filter (fun Ŋ=>Ř<Ŋ):=by ext x;simp only[ĺ,bq,Á,á];omega
     conv_lhs=>rw[kx]
     rw[υ AM,υ AN,gZ,Η rfl];congr 1;congr 1;·refine Å rfl fun x hx=>?_;have:=(Á.mp hx).2;rw[Ŧ (by omega),Η this]
     ·refine Å rfl fun x hx=>?_;have:=(Á.mp hx).2;rw[Ŧ (by omega),Ŧ (by omega)]
    rw[Ϻ];have IK:∑Ŋ∈(Æ H).filter (fun Ŋ=>Ŋ<Ř),F (Ř-Ŋ)≤∑h∈Â 1 (H-1),F h:=by
     have dt:∑Ŋ∈(Æ H).filter (fun Ŋ=>Ŋ<Ř),F (Ř-Ŋ)=∑h∈((Æ H).filter (fun Ŋ=>Ŋ<Ř)).image (fun Ŋ=>Ř-Ŋ),F h:=by symm;refine Ĩ fun x hx y hy ea=>?_;have:=(Á.mp hx).2;have:=(Á.mp hy).2;omega
     rw[dt];refine à ?_ fun _ _ _=>Ć _;intro h hh;rcases Ö.mp hh with⟨x,hx,rfl⟩;have:=(Á.mp hx).2;exact Ä.mpr ⟨by omega,by omega⟩
    have Jf:∑Ŋ∈(Æ H).filter (fun Ŋ=>Ř<Ŋ),F (Ŋ-Ř)≤∑h∈Â 1 (H-1),F h:=by
     have dt:∑Ŋ∈(Æ H).filter (fun Ŋ=>Ř<Ŋ),F (Ŋ-Ř)=∑h∈((Æ H).filter (fun Ŋ=>Ř<Ŋ)).image (fun Ŋ=>Ŋ-Ř),F h:=by symm;refine Ĩ fun x hx y hy ea=>?_;have:=(Á.mp hx).2;have:=(Á.mp hy).2;omega
     rw[dt];refine à ?_ fun _ _ _=>Ć _;intro h hh;rcases Ö.mp hh with⟨x,hx,rfl⟩;have Cu:=á.mp (Á.mp hx).1;have GH:=(Á.mp hx).2;exact Ä.mpr ⟨by omega,by omega⟩
    linarith
   calc∑Ř∈Æ H,∑Ŋ∈Æ H,(if Ř=Ŋ then((M-N:ℕ):ℝ)else if Ŋ<Ř then F (Ř-Ŋ)else F (Ŋ-Ř))≤∑LY∈Æ H,(((M-N:ℕ):ℝ)+2*∑h∈Â 1 (H-1),F h):=È zQ
   _=(H:ℝ)*(((M-N:ℕ):ℝ)+2*∑h∈Â 1 (H-1),F h):=by simp;ring
  exact d5.trans kB
 have J_:(0:ℝ)<(H:ℝ):=by exact_mod_cast(by omega:0<H)
 have q6:(H:ℝ)^2*‖∑n∈Î N M,a n‖^2≤((M-N+H:ℕ):ℝ)*((H:ℝ)*(((M-N:ℕ):ℝ)+2*∑h∈Â 1 (H-1),‖∑n∈Î N (M-h),a (n+h)*conj (a n)‖)):=by rw[fB]at AQ;exact AQ.trans (Ç pz (ħ _))
 nlinarith
lemma dO(H:ℕ)(hH:1≤H):∑h∈Â 1 H,(1:ℝ)/(h:ℝ)≤Real.log (H:ℝ)+1:=by
 induction H with
 |zero=>omega
 |succ m ih=>
  by_cases hm:m=0;·subst hm;simp
  ·have fo:1≤ m:=by omega
   have gA:Â 1 (m+1)=insert (m+1) (Â 1 m):=by ext k;simp only[Ä,ċ];omega
   rw[gA,Ċ (by simp only[Ä];omega)];have G5:=ih fo;have tV:(0:ℝ)<(m:ℝ):=by positivity
   have mQ:(0:ℝ)<(m:ℝ)+1:=by positivity
   have dM:=Ú (ϱ tV mQ);rw[Ě tV.ne' mQ.ne']at dM;have aO:(m:ℝ)/((m:ℝ)+1)-1=-(1/((m:ℝ)+1)):=by field_simp[mQ.ne'];ring
   push_cast;linarith
lemma Ū(n:ℕ)(hn:1≤n)(τ:ℝ):(n:ℂ)^(-À*(τ:ℂ))=Ë (À*((-τ*Real.log (n:ℝ):ℝ):ℂ)):=by
 have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
 rw[ñ (Nat.cast_ne_zero.mpr (by omega)),←Β n,←Ĺ Ň.le];congr 1;push_cast;ring
lemma dX(N M:ℕ)(τ:ℝ):‖∑n∈Î N M,(n:ℂ)^(-À*((-τ:ℝ):ℂ))‖=‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖:=by
 have fd:∑n∈Î N M,(n:ℂ)^(-À*((-τ:ℝ):ℂ))=conj (∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))):=by
  rw[bN];refine Å rfl fun n hn=>?_;have iW:1≤n:=by have:=(ğ.mp hn).1;omega
  rw[Ū n iW (-τ),Ū n iW τ,←κ];congr 1;rw[bO,ak,Θ];push_cast;ring
 rw[fd,cC]
lemma fh(τ:ℝ)(N M:ℕ)(mD:1000≤τ)(hN:2≤N)(od:N≤M)(j_:M≤2*N)(nl:τ^(2/3:ℝ)≤(N:ℝ))(jb:(N:ℝ)<τ):‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖≤100*(N:ℝ)*(N:ℝ)^(-(1/4:ℝ)):=by
 have al:0<τ:=by linarith
 have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
 set H:ℕ:=⌊(N:ℝ)^2/τ⌋₊;have pR:10≤(N:ℝ)^2/τ:=by
  have h1:τ^(4/3:ℝ)≤(N:ℝ)^2:=by have h:=Ă (by positivity) nl (by norm_num:(0:ℝ)≤2);rw[←û al.le,show(2/3:ℝ)*2=4/3 by norm_num,Real.rpow_two]at h;exact h
  have h2:τ^(1/3:ℝ)≤(N:ℝ)^2/τ:=by
   rw[ě al];calc τ^(1/3:ℝ)*τ=τ^(1/3:ℝ)*τ^(1:ℝ):=by rw[İ]
   _=τ^(4/3:ℝ):=by rw[←æ al];norm_num
   _≤(N:ℝ)^2:=h1
  have h3:(10:ℝ)≤τ^(1/3:ℝ):=by
   have h:=Ă (by norm_num) mD (by norm_num:(0:ℝ)≤1/3);have vn:(1000:ℝ)^(1/3:ℝ)=10:=by rw[show(1000:ℝ)=(10:ℝ)^(3:ℕ)by norm_num,←Ñ,←û (by norm_num)];norm_num
   linarith
  linarith
 have Oh:10≤H:=cW (by exact_mod_cast pR);have ri:(H:ℝ)≤(N:ℝ)^2/τ:=þ (by positivity);have FQ:(N:ℝ)^2/(2*τ)≤(H:ℝ):=by
  have h1:(N:ℝ)^2/τ<(H:ℝ)+1:=ö _;have jx:(N:ℝ)^2/(2*τ)=((N:ℝ)^2/τ)/2:=by ring
  linarith
 have Hp:H≤N:=by
  have h1:(H:ℝ)≤(N:ℝ):=by
   calc(H:ℝ)≤(N:ℝ)^2/τ:=ri
   _≤(N:ℝ)^2/(N:ℝ):=ë (by positivity) Ĝ jb.le
   _=(N:ℝ):=by field_simp[Ĝ.ne']
  exact_mod_cast h1
 let a:ℕ→ℂ:=fun n=>if 1≤n then(n:ℂ)^(-À*(τ:ℂ))else 0;have Fa:∀n,‖a n‖≤1:=fun n=>by
  simp only[a];split_ifs with h;·rw[Ū n h τ,ġ À,ý]
  ·simp
 have rL:∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))=∑n∈Î N M,a n:=Å rfl fun n hn=>by simp[a,show 1≤n by have:=(ğ.mp hn).1;omega]
 rw[rL];have ly:=mz od (by omega:1≤H) a Fa;have bZ:∀h∈Â 1 (H-1),‖∑n∈Î N (M-h),a (n+h)*conj (a n)‖≤1+160*(N:ℝ)^2/(τ*(h:ℝ)):=by
  intro h hh;have Pp:1≤h:=(Ä.mp hh).1;have Po:h≤H-1:=(Ä.mp hh).2;have mW:(0:ℝ)<(h:ℝ):=by exact_mod_cast(by omega:0<h)
  by_cases LC:M-h≤N;·have AI:Î N (M-h)=∅:=Finset.Ioc_eq_empty (by omega);rw[AI,ĳ,fp];positivity
  ·push Not at LC;let φ:ℕ→ℝ:=fun n=>-τ*(Real.log ((n+h:ℕ):ℝ)-Real.log (n:ℝ));have jw:∑n∈Î N (M-h),a (n+h)*conj (a n)=∑n∈Î N (M-h),Ë (À*(φ n:ℂ)):=by
    refine Å rfl fun n hn=>?_;have iW:1≤n:=by have:=(ğ.mp hn).1;omega
    simp only[a,Η (by omega:1≤n+h),Η iW];rw[Ū (n+h) (by omega) τ,Ū n iW τ,←κ,←ę];congr 1;simp only[φ,bO,ak,Θ];push_cast;ring
   rw[jw];have q4:∀n:ℕ,1≤n→φ (n+1)-φ n=τ*Real.log (1+(h:ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ))):=by
    intro n iW;have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
    have h1:(0:ℝ)<((n+h:ℕ):ℝ):=by positivity
    have h2:(0:ℝ)<((n+1:ℕ):ℝ):=by positivity
    have h3:(0:ℝ)<((n+h+1:ℕ):ℝ):=by positivity
    have zU:((n+h:ℕ):ℝ)*((n+1:ℕ):ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ))=1+(h:ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ)):=by push_cast;field_simp[Ň.ne',h3.ne'];ring
    have dM:Real.log (1+(h:ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ)))=(Real.log ((n+h:ℕ):ℝ)-Real.log (n:ℝ))-(Real.log ((n+1+h:ℕ):ℝ)-Real.log ((n+1:ℕ):ℝ)):=by rw[←zU,Ě (by positivity) (by positivity),ϩ h1.ne' h2.ne',ϩ Ň.ne' h3.ne',show(n+1+h:ℕ)=n+h+1 by omega];ring
    simp only[φ];rw[dM];ring
   have IU:=bf LC.le φ (τ*(h:ℝ)/(20*(N:ℝ)^2)) (by positivity) (fun n hn=>by
    have iW:N+1≤n:=(ô.mp hn).1;have l7:n<M-h:=(ô.mp hn).2;have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
    rw[q4 n (by omega)];set u:ℝ:=(h:ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ));have o7:0<u:=by positivity
    have HR:u≤1:=by
     rw[d9 (by positivity)];have:(h:ℝ)≤(n:ℝ):=by exact_mod_cast(by omega:h≤n)
     have:(1:ℝ)≤((n+h+1:ℕ):ℝ):=by exact_mod_cast(by omega:1≤n+h+1)
     nlinarith
    have iZ:u/2≤Real.log (1+u):=by
     have h:=Ú (show 0<1/(1+u)by positivity);rw[Ě PZ (by positivity),ef,er]at h;have h1:u/(1+u)≤Real.log (1+u):=by
      have:1/(1+u)-1=-(u/(1+u)):=by field_simp[(by positivity:1+u≠0)];ring
      linarith
     have h2:u/2≤u/(1+u):=ë o7.le (by positivity) (by linarith);linarith
    have xc:(n:ℝ)*((n+h+1:ℕ):ℝ)≤10*(N:ℝ)^2:=by
     have h1:(n:ℝ)≤2*(N:ℝ):=by exact_mod_cast(by omega:n≤2*N)
     have h2:((n+h+1:ℕ):ℝ)≤5*(N:ℝ):=by exact_mod_cast(by omega:n+h+1≤5*N)
     nlinarith
    have Dg:(h:ℝ)/(10*(N:ℝ)^2)≤u:=ë mW.le (by positivity) xc;have h3:=Ç ((Ò Dg (by norm_num)).trans iZ) al.le;linarith[show τ*((h:ℝ)/(10*(N:ℝ)^2)/2)=τ*(h:ℝ)/(20*(N:ℝ)^2)by ring]) (fun n hn=>by
    have iW:N+1≤n:=(ô.mp hn).1;have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
    rw[q4 n (by omega)];set u:ℝ:=(h:ℝ)/((n:ℝ)*((n+h+1:ℕ):ℝ));have fA:Real.log (1+u)≤u:=by linarith[Ú (show 0<1+u by positivity)]
    have Df:u≤(h:ℝ)/(N:ℝ)^2:=by
     apply ë mW.le (by positivity);have h1:(N:ℝ)≤(n:ℝ):=by exact_mod_cast(by omega:N≤n)
     have h2:(N:ℝ)≤((n+h+1:ℕ):ℝ):=by exact_mod_cast(by omega:N≤n+h+1)
     nlinarith
    have h1:τ*Real.log (1+u)≤τ*((h:ℝ)/(N:ℝ)^2):=Ç (fA.trans Df) al.le;have h2:τ*((h:ℝ)/(N:ℝ)^2)≤1:=by
     have h3:(h:ℝ)≤(H:ℝ):=by exact_mod_cast(by omega:h≤H)
     have h4:(h:ℝ)≤(N:ℝ)^2/τ:=h3.trans ri;have h5:=(ě al).mp h4;rw[mul_div_assoc',d9 (by positivity)];linarith
    linarith[y5]) (fun n hn=>by
    have iW:N+1≤n:=(ô.mp hn).1;have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
    rw[q4 (n+1) (by omega),q4 n (by omega)];apply Ç _ al.le;apply ç (by positivity);apply add_le_add_right;apply ë mW.le (by positivity);exact Ė (by exact_mod_cast sB n) (by exact_mod_cast(by omega:n+h+1≤n+1+h+1)) (by positivity) (by positivity));calc‖∑n∈Î N (M-h),Ë (À*(φ n:ℂ))‖≤1+8/(τ*(h:ℝ)/(20*(N:ℝ)^2)):=IU
   _=1+160*(N:ℝ)^2/(τ*(h:ℝ)):=by field_simp[al.ne',mW.ne'];ring
 have H4:∑h∈Â 1 (H-1),‖∑n∈Î N (M-h),a (n+h)*conj (a n)‖≤(H:ℝ)+160*((N:ℝ)^2/τ)*(Real.log (N:ℝ)+1):=by
  have uc:∑h∈Â 1 (H-1),(1:ℝ)/(h:ℝ)≤Real.log (N:ℝ)+1:=by have h1:=dO (H-1) (by omega);have h2:Real.log ((H-1:ℕ):ℝ)≤Real.log (N:ℝ):=ç (by exact_mod_cast(by omega:0<H-1)) (by exact_mod_cast(by omega:H-1≤N));linarith
  calc∑h∈Â 1 (H-1),‖∑n∈Î N (M-h),a (n+h)*conj (a n)‖≤∑h∈Â 1 (H-1),(1+160*(N:ℝ)^2/(τ*(h:ℝ))):=È bZ
  _=((H-1:ℕ):ℝ)+160*((N:ℝ)^2/τ)*∑h∈Â 1 (H-1),(1:ℝ)/(h:ℝ):=by rw[ü,ù,Ŏ,Ħ,œ,Ï,show H-1+1-1=H-1 by omega];congr 1;refine Å rfl fun h _=>by ring
  _≤(H:ℝ)+160*((N:ℝ)^2/τ)*(Real.log (N:ℝ)+1):=by
   have Hr:((H-1:ℕ):ℝ)≤(H:ℝ):=by exact_mod_cast dD H 1
   have h2:=Ç uc (by positivity:0≤160*((N:ℝ)^2/τ));linarith
 have J3:((M-N:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast(by omega:M-N≤N)
 have xB:((M-N+H:ℕ):ℝ)≤2*(N:ℝ):=by exact_mod_cast(by omega:M-N+H≤2*N)
 have vP:Real.log (N:ℝ)≤4*(N:ℝ)^(1/4:ℝ):=by have h1:=Ú (bz Ĝ (1/4:ℝ));rw[bb Ĝ]at h1;linarith
 have zi:τ≤(N:ℝ)^(3/2:ℝ):=by have h:=Ă (by positivity) nl (by norm_num:(0:ℝ)≤3/2);rw[←û al.le,show(2/3:ℝ)*(3/2:ℝ)=1 by norm_num,İ]at h;exact h
 have CJ:(N:ℝ)≤(N:ℝ)^(3/2:ℝ):=by
  conv_lhs=>rw[←İ (N:ℝ)]
  exact Ì (by exact_mod_cast(by omega:1≤N)) (by norm_num)
 have BB:(N:ℝ)*(N:ℝ)^(1/4:ℝ)≤(N:ℝ)^(3/2:ℝ):=by
  rw[show(N:ℝ)*(N:ℝ)^(1/4:ℝ)=(N:ℝ)^(5/4:ℝ)by
   conv_lhs=>lhs;rw[←İ (N:ℝ)]
   rw[←æ Ĝ];norm_num];exact Ì (by exact_mod_cast(by omega:1≤N)) (by norm_num)
 have LB:‖∑n∈Î N M,a n‖^2≤10000*(N:ℝ)^(3/2:ℝ):=by
  have h1:((N:ℝ)^2/(2*τ))*‖∑n∈Î N M,a n‖^2≤2*(N:ℝ)*((N:ℝ)+2*((N:ℝ)^2/τ)+320*((N:ℝ)^2/τ)*(4*(N:ℝ)^(1/4:ℝ)+1)):=by
   have CF:((N:ℝ)^2/(2*τ))*‖∑n∈Î N M,a n‖^2≤(H:ℝ)*‖∑n∈Î N M,a n‖^2:=Ð FQ (ĥ _);have N1:((M-N:ℕ):ℝ)+2*∑h∈Â 1 (H-1),‖∑n∈Î N (M-h),a (n+h)*conj (a n)‖≤(N:ℝ)+2*((N:ℝ)^2/τ)+320*((N:ℝ)^2/τ)*(4*(N:ℝ)^(1/4:ℝ)+1):=by have kr:160*((N:ℝ)^2/τ)*(Real.log (N:ℝ)+1)≤160*((N:ℝ)^2/τ)*(4*(N:ℝ)^(1/4:ℝ)+1):=Ç (by linarith) (by positivity);linarith
   have N0:=Ė xB N1 (by positivity) (by positivity);exact CF.trans (ly.trans N0)
  have h2:‖∑n∈Î N M,a n‖^2≤4*τ+8*(N:ℝ)+1280*(N:ℝ)*(4*(N:ℝ)^(1/4:ℝ)+1):=by
   have a7:=Ç h1 (show 0≤2*τ/(N:ℝ)^2 by positivity);have hL:(2*τ/(N:ℝ)^2)*(((N:ℝ)^2/(2*τ))*‖∑n∈Î N M,a n‖^2)=‖∑n∈Î N M,a n‖^2:=by field_simp[al.ne',Ĝ.ne']
   have hR:(2*τ/(N:ℝ)^2)*(2*(N:ℝ)*((N:ℝ)+2*((N:ℝ)^2/τ)+320*((N:ℝ)^2/τ)*(4*(N:ℝ)^(1/4:ℝ)+1)))=4*τ+8*(N:ℝ)+1280*(N:ℝ)*(4*(N:ℝ)^(1/4:ℝ)+1):=by field_simp[al.ne',Ĝ.ne'];ring
   linarith
  linarith
 have Fm:‖∑n∈Î N M,a n‖≤100*(N:ℝ)^(3/4:ℝ):=by
  have fn:(100*(N:ℝ)^(3/4:ℝ))^2=10000*(N:ℝ)^(3/2:ℝ):=by rw[š,←Ñ ((N:ℝ)^(3/4:ℝ)),←û Ĝ.le];norm_num
  nlinarith[Ć (∑n∈Î N M,a n),ϋ Ĝ.le (3/4:ℝ)]
 have xx:(N:ℝ)^(3/4:ℝ)=(N:ℝ)*(N:ℝ)^(-(1/4:ℝ)):=by
  conv_rhs=>lhs;rw[←İ (N:ℝ)]
  rw[←æ Ĝ];norm_num
 rw[xx]at Fm;linarith[show 100*((N:ℝ)*(N:ℝ)^(-(1/4:ℝ)))=100*(N:ℝ)*(N:ℝ)^(-(1/4:ℝ))by ring]
lemma fF(τ:ℝ)(N M:ℕ)(mD:1000≤τ)(hN:2≤N)(od:N≤M)(j_:M≤2*N)(nl:τ^(2/3:ℝ)≤(N:ℝ))(oM:(N:ℝ)≤τ^2):‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖≤100*(N:ℝ)*Ã (-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log τ)^2):=by
 have al:0<τ:=by linarith
 have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
 have kI:0<Real.log τ:=Ź (by linarith);have cc:0<Real.log (N:ℝ):=Ź (by exact_mod_cast(by omega:1<N));have kL:Real.log (N:ℝ)≤2*Real.log τ:=by have:=ç Ĝ oM;rwa[ϸ]at this
 have ur:(Real.log (N:ℝ))^3/(Real.log τ)^2≤4*Real.log (N:ℝ):=by
  rw[Č (by positivity)];have fn:(Real.log (N:ℝ))^2≤4*(Real.log τ)^2:=by nlinarith
  nlinarith
 have kn:(N:ℝ)^(-(1/4:ℝ))≤Ã (-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log τ)^2):=by
  rw[ê Ĝ];apply ï.mpr;have h1:-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log τ)^2=-(1/32:ℝ)*((Real.log (N:ℝ))^3/(Real.log τ)^2):=by ring
  linarith
 by_cases jb:τ≤(N:ℝ)
 ·have fd:‖∑n∈Î N M,(n:ℂ)^(-À*(τ:ℂ))‖=‖∑n∈Î N M,Ë (À*((τ*Real.log (n:ℝ):ℝ):ℂ))‖:=by rw[←dX];congr 1;refine Å rfl fun n hn=>?_;rw[Ū n (by have:=(ğ.mp hn).1;omega) (-τ)];simp
  rw[fd];have IU:=bf od (fun n=>τ*Real.log (n:ℝ)) (τ/(3*(N:ℝ))) (by positivity) (fun n hn=>by
   have iW:N+1≤n:=(ô.mp hn).1;have l7:n<M:=(ô.mp hn).2;have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have aY:(0:ℝ)<((n+1:ℕ):ℝ):=by positivity
   have iZ:1/((n+1:ℕ):ℝ)≤Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):=by
    have h:=Ú (ϱ Ň aY);rw[Ě Ň.ne' aY.ne']at h;have χ:(n:ℝ)/((n+1:ℕ):ℝ)-1=-(1/((n+1:ℕ):ℝ)):=by push_cast;field_simp[aY.ne'];ring
    linarith
   have wE:((n+1:ℕ):ℝ)≤3*(N:ℝ):=by exact_mod_cast(by omega:n+1≤3*N)
   have h1:1/(3*(N:ℝ))≤1/((n+1:ℕ):ℝ):=Ý aY wE;have h2:τ*(1/(3*(N:ℝ)))≤τ*(Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ)):=Ç (h1.trans iZ) al.le;linarith[show τ*(1/(3*(N:ℝ)))=τ/(3*(N:ℝ))by ring]) (fun n hn=>by
   have iW:N+1≤n:=(ô.mp hn).1;have Ň:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have aY:(0:ℝ)<((n+1:ℕ):ℝ):=by positivity
   have fA:Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ)≤1/(n:ℝ):=by
    have h:=Ú (ϱ aY Ň);rw[Ě aY.ne' Ň.ne']at h;have χ:((n+1:ℕ):ℝ)/(n:ℝ)-1=1/(n:ℝ):=by push_cast;field_simp[Ň.ne'];ring
    linarith
   have h1:τ*(Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ))≤τ/(N:ℝ):=by have h2:1/(n:ℝ)≤1/(N:ℝ):=Ý Ĝ (by exact_mod_cast(by omega:N≤n));have h3:=Ç (fA.trans h2) al.le;linarith[show τ*(1/(N:ℝ))=τ/(N:ℝ)by ring]
   have MB:τ/(N:ℝ)≤1:=(d9 Ĝ).mpr jb;linarith[y5]) (fun n hn=>by
   have Ň:(0:ℝ)<(n:ℝ):=by have:=(ô.mp hn).1;exact_mod_cast(by omega:0<n)
   have aY:(0:ℝ)<((n+1:ℕ):ℝ):=by positivity
   have nL:(0:ℝ)<((n+2:ℕ):ℝ):=by positivity
   have zU:((n+2:ℕ):ℝ)/((n+1:ℕ):ℝ)≤((n+1:ℕ):ℝ)/(n:ℝ):=by rw[ĵ aY Ň];push_cast;nlinarith
   have dM:=ç (ϱ nL aY) zU;rw[Ě nL.ne' aY.ne',Ě aY.ne' Ň.ne']at dM;have:=Ç dM al.le;linarith);have Hh:(N:ℝ)/τ≤(N:ℝ)^(1/2:ℝ):=by
   rw[Č al];have fn:(N:ℝ)^(1/2:ℝ)≤τ:=by have h1:=Ă Ĝ.le oM (by norm_num:(0:ℝ)≤1/2);rw[←Ñ,←û al.le,show((2:ℕ):ℝ)*(1/2:ℝ)=1 by norm_num,İ]at h1;exact h1
   have a7:(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ)=(N:ℝ):=by rw[←æ Ĝ];norm_num
   nlinarith[ϋ Ĝ.le (1/2:ℝ)]
  have mY:8/(τ/(3*(N:ℝ)))=24*((N:ℝ)/τ):=by field_simp[al.ne',Ĝ.ne'];ring
  have Hk:(N:ℝ)^(1/2:ℝ)≤(N:ℝ)*(N:ℝ)^(-(1/4:ℝ)):=by
   rw[show(N:ℝ)*(N:ℝ)^(-(1/4:ℝ))=(N:ℝ)^(3/4:ℝ)by
    conv_lhs=>lhs;rw[←İ (N:ℝ)]
    rw[←æ Ĝ];norm_num];exact Ì (by exact_mod_cast(by omega:1≤N)) (by norm_num)
  have Gg:(1:ℝ)≤(N:ℝ)^(1/2:ℝ):=aP (by exact_mod_cast(by omega:1≤N)) (by norm_num);calc‖∑n∈Î N M,Ë (À*((τ*Real.log (n:ℝ):ℝ):ℂ))‖≤1+8/(τ/(3*(N:ℝ))):=IU
  _=1+24*((N:ℝ)/τ):=by rw[mY]
  _≤25*(N:ℝ)^(1/2:ℝ):=by linarith
  _≤100*((N:ℝ)*(N:ℝ)^(-(1/4:ℝ))):=by nlinarith[ϋ Ĝ.le (1/2:ℝ)]
  _≤100*((N:ℝ)*Ã (-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log τ)^2)):=by gcongr
  _=100*(N:ℝ)*Ã (-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log τ)^2):=by ring
 ·push Not at jb;have tU:=fh τ N M mD hN od j_ nl jb;exact tU.trans (Ç kn (by positivity))
lemma sol_L38:vv:=by
 refine⟨1/32,100,by norm_num,by norm_num,?_⟩;intro τ N M mD hN od j_ nl oM;have l5:∀t:ℝ,3≤t→t^(2/3:ℝ)≤(N:ℝ)→(N:ℝ)≤t^2→‖∑n∈Î N M,(n:ℂ)^(-À*(t:ℂ))‖≤100*(N:ℝ)*Ã (-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log t)^2):=by
  intro t ht HX Di;by_cases ta:1000≤t;·exact fF t N M ta hN od j_ HX Di
  ·push Not at ta;have Ĝ:(0:ℝ)<(N:ℝ):=by positivity
   have s':0<t:=by linarith
   have Cx:0<Real.log t:=Ź (by linarith);have kL:Real.log (N:ℝ)≤2*Real.log t:=by have:=ç Ĝ Di;rwa[ϸ]at this
   have ur:(Real.log (N:ℝ))^3/(Real.log t)^2≤4*Real.log (N:ℝ):=by
    rw[Č (by positivity)];have t0:0≤Real.log (N:ℝ):=ϳ (by exact_mod_cast(by omega:1≤N));have fn:(Real.log (N:ℝ))^2≤4*(Real.log t)^2:=by nlinarith
    nlinarith
   have kn:(1/100:ℝ)≤Ã (-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log t)^2):=by
    have h1:(N:ℝ)^(-(1/8:ℝ))≤Ã (-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log t)^2):=by
     rw[ê Ĝ];apply ï.mpr;have:-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log t)^2=-(1/32:ℝ)*((Real.log (N:ℝ))^3/(Real.log t)^2):=by ring
     linarith
    have h2:(1/100:ℝ)≤(N:ℝ)^(-(1/8:ℝ)):=by
     have Fy:(N:ℝ)≤1000000:=by nlinarith
     calc
     (1/100:ℝ)≤(1000000:ℝ)^(-(1/8:ℝ)):=by
      rw[Ŝ (by norm_num),ř,ř];apply et (by positivity);have ϵ:((1000000:ℝ)^(1/8:ℝ))^(8:ℕ)=1000000:=by rw[←Ñ,←û (by norm_num)];norm_num
      have B':(100:ℝ)^(8:ℕ)=10000000000000000:=by norm_num
      by_contra iJ;push Not at iJ;have:=pow_lt_pow_left₀ iJ (by norm_num) (show 8≠0 by norm_num);linarith
     _≤(N:ℝ)^(-(1/8:ℝ)):=Real.rpow_le_rpow_of_nonpos Ĝ Fy (by norm_num)
    exact h2.trans h1
   have hO:‖∑n∈Î N M,(n:ℂ)^(-À*(t:ℂ))‖≤(N:ℝ):=by
    calc‖∑n∈Î N M,(n:ℂ)^(-À*(t:ℂ))‖≤∑n∈Î N M,‖(n:ℂ)^(-À*(t:ℂ))‖:=ď _ _
    _=((Î N M).card:ℝ):=by
     have h1:∀n∈Î N M,‖(n:ℂ)^(-À*(t:ℂ))‖=1:=fun n hn=>by rw[Ū n (by have:=(ğ.mp hn).1;omega) t,ġ À,ý]
     rw[Å rfl h1];simp
    _≤(N:ℝ):=by rw[bT];exact_mod_cast(by omega:M-N≤N)
   calc‖∑n∈Î N M,(n:ℂ)^(-À*(t:ℂ))‖≤(N:ℝ):=hO
   _=100*(N:ℝ)*(1/100):=by ring
   _≤100*(N:ℝ)*Ã (-(1/32:ℝ)*(Real.log (N:ℝ))^3/(Real.log t)^2):=by gcongr
 rcases dz 0 τ with o2|o2;·rw[ĩ o2]at mD nl oM⊢;exact l5 τ mD nl oM
 ·rw[fN o2]at mD nl oM⊢;rw[←dX];exact l5 (-τ) mD nl oM
end
lemma sol_L09:type_of%@gq:=@gq
lemma sol_L16:type_of%@fU:=@fU
lemma sol_L17:type_of%@iY:=@iY
lemma sol_L18:type_of%@gp:=@gp
lemma sol_L19:type_of%@go:=@go
end
theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1.H2 := by
  unfold OMA.R_Erdos67_erdos_67_variants_complex_R3_H4_R1.H2
  refine And.intro sol_L09 ?_
  refine And.intro (main_R28 sol_L37 sol_L38) ?_
  exact (main_R12 sol_L16 sol_L17 sol_L18 sol_L19)
