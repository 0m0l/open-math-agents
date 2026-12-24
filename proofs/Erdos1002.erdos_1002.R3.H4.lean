import OMAReductions.R_Erdos1002_erdos_1002_R3
import Mathlib
-- Problem: Erdős Problem 1002, step R3.H4
-- Credit: @gearashi
-- Source: https://github.com/ronut01/erdos1002-lean/tree/60c60f2af44d6d57f8ec80889ae834064e0c7b72
-- Source: https://github.com/ShouqiaoW/erdos/tree/d28713ac8245ca86a686b8c67370a8d19d81b242
/-!
# The remainder is negligible

A port of a part of the public Lean development erdos1002-lean, which formalizes Sangyoon Kwon's proof (first source, Apache
License 2.0). It includes files by Shouqiao Wang (second source, MIT License, notice below).
Outline. The remainder at index j is a function of a window of digits, phases and iterates around j and of the carry. The
carry is recovered from the window, because the recursion for it forgets its past, and the squared error of this is
transferred to the stationary law of the natural extension of the Gauss map. There the window function is approximated in
mean square by functions with finitely many digit words and frequencies, and the mean square bound for alternating averages
applies to these.

Changes to the sources: ported from Lean 4.35 to this Mathlib version, only the needed parts, joined in one file, slow
arithmetic steps sped up, names and layout shortened to meet the size limit. The last lemmas are new; they bring the result to the
wording of the step.

Notice for the parts from the second source: MIT License, Copyright (c) 2026 Shouqiao Wang. Permission is hereby granted,
free of charge, to any person obtaining a copy of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do
so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software. THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR
OTHER DEALINGS IN THE SOFTWARE.
-/
open AddCircle renaming equivIco→ϱ,liftIco→Dv,measurableEquivIco→xq,norm_eq→Du
open BoundedContinuousFunction renaming ofNormedAddCommGroup→Da
open Circle renaming norm_coe→Jc
open Classical renaming not_forall→zu
open Complex renaming I_ne_zero→Fz,I→bN,abs_re_le_norm→ r7,continuous_ofReal→eL,exp_add→yo,exp_int_mul_two_pi_mul_I→wt,measurable_ofReal→jf,measurable_re→BV,norm_real→ϔ,ofReal_mul→EK,ofReal_sub→ oW,ofReal→Jb,real_smul→ws
open ContinuousAt renaming comp'→AC,continuousWithinAt→Tr
open ContinuousMap renaming coe_mk→SJ,dist_apply_le_dist→SI,one_apply→xO,starSubalgebra_topologicalClosure_eq_top_of_separatesPoints→SH,sub_apply→SG
open ContinuousOn renaming div→h7,intervalIntegrable_of_Icc→Tq,intervalIntegrable→kr
open Convex renaming lipschitzOnWith_of_nnnorm_deriv_le→ gG
open Denumerable renaming eqv→Wm
open ENNReal renaming add_lt_add_of_le_of_lt→xp,add_lt_add_right→jU,add_lt_add→vy,add_ne_top→vx,half_lt_self→mO,half_pos→xo,mul_lt_mul_right→qd,mul_rpow_of_nonneg→ oV,ofReal_add→ρ,ofReal_eq_zero→ϻ,ofReal_le_ofReal_iff→yn,ofReal_le_ofReal→ģ,ofReal_lt_ofReal_iff→Ŕ,ofReal_lt_top→cr,ofReal_mul→ĕ,ofReal_natCast→ gf,ofReal_ne_top→Ŝ,ofReal_one→EJ,ofReal_pos→eh,ofReal_pow→ oU,ofReal_toReal→ gY,ofReal_zero→uN,ofReal→À,one_rpow→Gs,rpow_le_one→Dt,rpow_le_rpow→tZ,rpow_lt_rpow→e8,rpow_mul→i3,rpow_natCast→bM,sub_lt_self→Ds,tendsto_toReal→ r6,toReal_add→EI,toReal_eq_one_iff→zD,toReal_le_of_le_ofReal→Ϧ,toReal_mono→Ϡ,toReal_ofNat→mN,toReal_ofReal→Ņ,toReal_pos→EH,toReal_zero→Dr,tsum_le_tsum→C',tsum_mul_left→BU
open Fact renaming out→XP
open Filter renaming Tendsto→ë,atTop→ĸ,eventuallyEq_set→q',eventually_atTop→ gX,eventually_ge_atTop→qg,tendsto_atTop_add_const_right→BT,tendsto_atTop→XO,tendsto_congr'→Wl
open Filter.Eventually renaming of_forall→Ê
open Filter.EventuallyEq renaming of_eq→uc,sub→u3
open Filter.Tendsto renaming eventually_lt_const→su
open Fin renaming addCases→l7,elim0→sQ,sum_univ_one→zt,val_mk→Ja,val_succ→SF
open Finset renaming Icc→î,Ico→mj,card_univ→xN,induction_on→EG,inf'_le→Jx,le_sup→mM,lt_inf'_iff→Fy,measurable_sum→ņ,mem_Icc→c6,mem_coe→ew,mem_filter→Ŗ,mem_image→d0,mem_insert_of_mem→qf,mem_of_mem_erase→BD,mem_range→aY,mem_union_left→C_,mem_union_right→BS,mem_univ→I',mul_sum→iN,ne_of_mem_erase→dU,prod_congr→wE,prod_empty→Gr,prod_image→Gq,prod_nonneg→vG,prod_range_succ→st,range→õ,single_le_sum→e_,sum_add_distrib→dT,sum_comm→e7,sum_congr→ė,sum_const_zero→s6,sum_const→je,sum_eq_single→e9,sum_eq_zero→ gg,sum_fiberwise_of_maps_to→xn,sum_le_sum→Ķ,sum_mul→c5,sum_nonneg→Ę,sum_product→Fx,sum_range_sub'→s5,sum_range_sub→Dq,sum_range_succ→CZ,sum_sub_distrib→aX,univ_nonempty→Dp,univ→mS
open Fintype renaming card_fin→xm,mem_piFinset→iL,piFinset→q5
open Function renaming comp_apply→ub,comp_def→ph,iterate_add_apply→ik,iterate_one→BR,iterate_succ_apply'→ü,iterate_succ_apply→Ġ,leftLim→Fw,onFun→s4,uncurry→Fv
open Int renaming abs_eq_natAbs→iM,cast_natCast→np,cast_ne_zero→sP,cast_zero→ r5,ceil_lt_add_one→GH,floor_add_fract→GG,floor_eq_iff→jT,floor_le→l6,floor_nonneg→jS,fract_add_intCast→mR,fract_eq_self→ck,fract_fract→ua,fract_lt_one→Ŧ,fract_natCast_add→uM,fract_nonneg→ŵ,fract→ç,le_ceil→Tp,le_floor→jR,lt_floor_add_one→Gp,one_le_abs→l5,sub_one_lt_floor→Go,toNat_natCast→ym,toNat_of_nonneg→Ϫ,toNat→K7
open Irrational renaming inv→XN,sub_intCast→XM
open IsCompact renaming prod→Gn
open List renaming cons_append→Jw,ext_getElem→yy,foldl_append→I_,getD_eq_getElem→nC,length_cons→ss,length_reverse→ oT,mem_ofFn→BQ,mem_reverse→mQ,ofFn_succ→L6,ofFn→bX,reverse→Do,take_append_drop→mL,take_take→u0,twoStepInduction→EF
open Matrix renaming cons_val_one→ oa,cons_val_zero→mP,head_cons→GF,mulVec_mulVec→Dn,mulVec_zero→Fu,mulVec→bo
open Measurable renaming ennreal_ofReal→XL,ennreal_tsum→XK,indicator→sr,ite→Ft,mul→aE,of_discrete→aP,prodMk→Ĥ,real_toNNReal→XJ
open MeasurableSet renaming biInter→qc,biUnion→yx,iInter→ň,iUnion→q4,inter→ii,of_discrete→no,univ→ŭ
open MeasurableSpace renaming induction_on_inter→OO
open MeasureTheory renaming AEStronglyMeasurable→ð,IntegrableOn→fD,Integrable→Ĕ,Ioo_ae_eq_Ioc→XG,IsFiniteMeasure→ϴ,IsProbabilityMeasure→İ,MeasurePreserving→ś,Measure→æ,MemLp→mi,ae_all_iff→EE,ae_eq_set_inter→To,ae_eq_set→jc,ae_iff→BB,ae_map_iff→l4,ae_restrict_iff'→SE,ae_restrict_mem→đ,ae_restrict_of_ae→Pp,aestronglyMeasurable_const→ rZ,eLpNorm_add_le→dJ,eLpNorm_congr_ae→kK,eLpNorm_const_smul→zs,eLpNorm_indicator_const→mh,eLpNorm_le_eLpNorm_of_exponent_le→zC,eLpNorm_le_of_ae_bound→vv,eLpNorm_map_measure→L5,eLpNorm_mono_ae→CX,eLpNorm_one_eq_lintegral_enorm→BA,eLpNorm_sub_comm→SD,eLpNorm_sub_le→ED,eLpNorm_sum_le→Wj,eLpNorm→Ü,integrable_const→ź,integral_Icc_eq_integral_Ioo→pg,integral_Ioc_eq_integral_Ioo→ϩ,integral_add→q3,integral_congr_ae→Ĩ,integral_const_mul→Ĝ,integral_const→Wi,integral_finset_sum→yl,integral_indicator_const→ű,integral_inter_add_diff→GD,integral_map→cE,integral_mono_ae→Bz,integral_mono→ oY,integral_nonneg→CW,integral_prod_mul→kd,integral_prod→vE,integral_smul→XF,integral_sub→ar,integral_zero→XE,lintegral_congr_ae→zr,lintegral_const_mul→L4,lintegral_iUnion→By,lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn→aR,lintegral_indicator→yk,lintegral_mono_ae→jx,lintegral_prod→xi,lintegral_zero_measure→I9,measureReal_def→Ř,measureReal_nonneg→ rY,measure_biUnion_finset→I8,measure_compl→XD,measure_congr→lD,measure_diff_lt_of_lt_add→Fs,measure_diff→Ac,measure_empty→yw,measure_eq_zero_iff_ae_notMem→Ž,measure_iUnion_le→Aa,measure_iUnion→EC,measure_mono_ae→vD,measure_mono_null→œ,measure_mono→Ğ,measure_ne_top→ŏ,measure_preimage_add_right→EB,measure_union_le→e6,measure_union_null→OM,measure_union→XC,memLp_finset_sum→SC,memLp_indicator_const→Jt,memLp_one_iff_integrable→Gl,mem_ae_iff_prob_eq_one→I7,norm_integral_le_integral_norm→dn,norm_integral_le_of_norm_le_const→ϗ,norm_setIntegral_le_of_norm_le_const→yj,ofReal_integral_eq_lintegral_ofReal→lC,prod_withDensity_left→SB,setIntegral_congr_ae→kc,setIntegral_congr_fun→Js,setLIntegral_congr_fun→iJ,setLIntegral_congr→zq,setLIntegral_const→ rX,setLIntegral_mono→Po,setLIntegral_withDensity_eq_setLIntegral_mul→ gV,tendsto_measure_iInter_atTop→SA,tendsto_measure_iUnion_accumulate→zA,withDensity_absolutelyContinuous→ϝ,withDensity_apply→Ė,withDensity_indicator_one→Sy,withDensity_indicator→Sz,withDensity_mul→Sx
open MeasureTheory.AEStronglyMeasurable renaming const_mul→GE
open MeasureTheory.HasFiniteIntegral renaming mono'→vF
open MeasureTheory.Integrable renaming const_mul→XI,mono'→XH,of_bound→b2
open MeasureTheory.Measure renaming ext_of_Iic→vw,isProbabilityMeasure_map→wr,map_apply_of_aemeasurable→aj,map_apply→Ħ,map_fst_prod→CY,map_map→dp,map→dS,measurePreserving_swap→dX,measure_inter_eq_of_ae→xk,measure_prod_null→jd,prod_prod→Ϭ,prod_restrict→ev,restrict_apply_univ→ay,restrict_apply→Ϻ,restrict_congr_set→iK,restrict_empty→BC,restrict_eq_zero→Ad,restrict_le_self→jQ,restrict_restrict→aZ,restrict_univ→ gW,volume_eq_prod→Į
open MeasureTheory.Measure.Regular renaming of_sigmaCompactSpace_of_isLocallyFiniteMeasure→ON
open MeasureTheory.MeasurePreserving renaming id→xj
open MeasureTheory.MemLp renaming of_bound→lE
open MeasureTheory.ProbabilityMeasure renaming coe_mk→uL,tendsto_iff_forall_integral_tendsto→Jv,tendsto_measure_of_null_frontier_of_tendsto'→Ju
open Metric renaming ball→OL,infDist_le_infDist_add_dist→Dm,infDist→ gF,mem_closure_iff→BP,tendsto_atTop→c4,thickening→zp,uniformContinuousOn_iff→xM
open NNReal renaming coe_div→t',coe_le_coe→wD,coe_ofNat→q_,coe_one→t_
open Nat renaming add_mul→Tn,cast_add→c9,cast_nonneg→ϫ,cast_ofNat→OK,cast_one→eg,cast_zero→ rW,eq_zero_or_pos→eK,even_or_odd→L3,fib_add_two→L2,fib_le_fib_succ→GC,fib_pos→q9,fib→ő,find_spec→Pn,floor_le→yi,le_add_left→ oS,le_add_right→á,le_floor→Sw,le_of_lt_succ→yh,le_of_succ_le→yg,le_succ→Gk,lt_iff_add_one_le→Fr,lt_succ_iff→z',lt_succ_of_le→l3,mul_le_mul_right→n',strong_induction_on→Dl,sub_le→Wg,succ_le_of_lt→Jr,succ_pos→tY,zero_add→EA,zero_le→Tm
open NormedAddGroup renaming tendsto_nhds_zero→Pm
open Pi renaming add_apply→eu,mul_apply→Fq,smul_apply→sp,sub_apply→et,zero_apply→so
open Prod renaming dist_eq→Pl,fst→fj,snd→Fp
open Prod.mk renaming injEq→Jq
open QuotientAddGroup renaming mk_sub→wq
open Real renaming coe_toNNReal→xL,dist_eq→a1,enorm_eq_ofReal_abs→q8,enorm_eq_ofReal→Fo,exp_add→ oX,exp_le_exp→fe,exp_pos→Β,log_div→Dk,log_exp→Pk,log_le_log→zz,log_le_sub_one_of_pos→AB,log_lt_log_iff→Gj,log_nonneg→dw,log_one→Pj,log_pos→Ϩ,log_two_gt_d9→kM,log_two_lt_d9→wC,log→Ë,norm_eq_abs→í,norm_of_nonneg→vC,pi_gt_d6→OJ,pi_ne_zero→K6,pi_pos→uZ,pi→Ż,rpow_add→BO,rpow_le_rpow→I6,rpow_mul→BN,rpow_natCast→q2,rpow_one→BM,rpow_pos_of_pos→nB,sq_sqrt→Ph,sqrt_eq_rpow→q1,sqrt_nonneg→Jp,sqrt_pos→OI,sqrt→ĝ,tendsto_exp_atBot→Dj,tendsto_log_atTop→s3,volume_Icc→tX,volume_Ioc→K5,volume_Ioo→Ŷ
open Set renaming Icc→Ï,Ico_disjoint_Ico_same→BL,Ico_union_Ico_eq_Ico→CV,Ico→kL,Iic→bn,Ioc_insert_left→Tl,Ioc→jP,Ioo_subset_Icc_self→Ś,Ioo_subset_Ico_self→ gE,Ioo→Â,accumulate_def→qb,accumulate→Ĭ,countable_range→Ι,diff_eq_empty→Jo,diff_subset→z9,disjoint_iUnion_right→BK,disjoint_left→ϳ,eq_empty_iff_forall_notMem→zm,ext_iff→Tk,iUnion_accumulate→Fn,iUnion_congr→K4,iUnion₂_subset→Gi,indicator_apply→ą,indicator_nonneg→vu,indicator_of_mem→Ă,indicator_of_notMem→ă,inter_comm→eJ,inter_eq_self_of_subset_left→l2,inter_iUnion→zl,inter_subset_left→ϧ,inter_subset_right→Ϙ,inter_union_distrib_left→ oR,mem_Icc→Tj,mem_Ico→Gh,mem_Iic→s0,mem_Ioc→q7,mem_Ioo→n_,mem_biUnion→L1,mem_compl_iff→l1,mem_empty_iff_false→dv,mem_iInter→ju,mem_iUnion→bB,mem_inter_iff→Ő,mem_preimage→ř,mem_prod→l0,mem_sep_iff→z8,mem_setOf_eq→č,mem_singleton_iff→jw,mem_uIcc→Sv,mem_union→Pg,mem_univ→jO,range→bt,setOf_and→Pf,subset_iUnion→Jn,to_countable→nm,uIcc_of_le→lZ,uIcc→jt,univ→Ň
open Set.Finite renaming isCompact→XB,mem_toFinset→zn,pi→XA
open Set.Subset renaming antisymm→Xz
open Submodule renaming add_mem→kJ,smul_mem→n9,span_induction→bc,span→Ā,sub_mem→Di,subset_span→ rV,zero_mem→jN
open Summable renaming of_norm_bounded→zy,tsum_le_tsum→Bw
open UnitAddTorus renaming mFourier_add→Ti,mFourier_neg→Th,mFourier_single→Tg,mFourier_zero→wB,mFourier→γ
open _root_ renaming AddCircle→cb,AntitoneOn→OP,BoundedContinuousFunction→Λ,ContinuousAt→ŧ,ContinuousOn→Ae,Continuous→ž,DifferentiableAt→BE,Disjoint→ gZ,Finset→aK,Fin→Ľ,HasDerivAt→cF,HasOuterApproxClosed→xl,IntervalIntegrable→ r0,Irrational→Ð,IsCompact→fy,IsPreconnected→Wk,List→Ŀ,MeasurableSet→Í,MeasurableSpace→ļ,Measurable→Ç,Monotone→Wh,NormedAddCommGroup→zo,OpensMeasurableSpace→pf,Pairwise→z_,Set→ū,Summable→nl,TopologicalSpace→Bv,UniformContinuousOn→L0,UnitAddCircle→ϥ,abs_add_le→OH,abs_div→q0,abs_le→az,abs_lt→Ez,abs_mul→Ϗ,abs_neg→sZ,abs_nonneg→ĥ,abs_of_nonneg→Ć,abs_of_nonpos→Gg,abs_of_pos→bA,abs_pow→Pe,abs_sub_comm→nk,abs_sub_le_iff→Wf,abs_sub_le→OG,abs_zero→We,add_assoc→GB,add_comm→z7,add_le_add→ο,add_left_comm→Gf,add_nonneg→Ey,add_pos_of_pos_of_nonneg→Ϥ,add_zero→dI,coe_nnnorm→OF,congrArg→a8,congrFun→ rU,continuousAt_const→dm,continuousAt_fst→Su,continuousOn_const→iI,continuous_apply→St,continuous_const→Ϲ,continuous_finset_sum→jr,continuous_fst→fd,continuous_id→Xy,continuous_of_discreteTopology→dl,continuous_snd→bU,continuous_subtype_val→vt,convex_Icc→OE,dif_neg→Pd,dif_pos→bZ,dist_eq_norm→nj,dist_pi_lt_iff→Wd,div_eq_mul_inv→ni,div_le_div_iff₀→bD,div_le_div_of_nonneg_left→Κ,div_le_iff₀→bT,div_le_one→ rT,div_le_self→BJ,div_lt_iff₀→ϖ,div_mul_eq_mul_div→OD,div_nonneg→cD,div_pos→qZ,eq_or_lt_of_le→Wc,eq_or_ne→z6,exists_congr→I5,exists_nat_gt→tW,exists_pow_lt_of_lt_one→GA,finProdFinEquiv→Ϝ,fourier_apply→Xx,fourier_coe_apply→sX,fourier→sY,frontier_compl→Wb,frontier→lB,funext_iff→Ex,half_pos→xh,hasDerivAt_const→ oQ,hasDerivAt_id→ ge,hasSum_iff_tendsto_nat_of_nonneg→z5,if_neg→a7,if_pos→dH,if_true→z3,iff_false→xK,iff_true→Wa,integral_complex_ofReal→mg,integral_exp_mul_complex→Ge,integral_withDensity_eq_integral_toReal_smul→ϸ,inv_anti₀→BI,inv_inv→ gD,inv_le_inv₀→Xw,inv_le_one_of_one_le₀→mf,inv_mul_cancel₀→sW,inv_mul_eq_div→V',inv_one→I4,inv_pos→xJ,isCompact_univ_pi→sV,isEmpty_or_nonempty→LW,le_add_of_nonneg_right→eI,le_antisymm→xg,le_div_iff₀→ gd,le_inv_comm₀→ rS,le_max_left→cR,le_max_of_le_left→Pc,le_max_of_le_right→OC,le_max_right→du,le_of_eq→Ew,le_of_lt→ka,le_of_not_gt→qY,le_or_gt→uK,le_refl→jv,le_rfl→ gU,le_trans→û,lt_div_iff₀→Xv,lt_inv_comm₀→ rR,lt_irrefl→Gz,lt_min→V_,lt_of_le_of_lt→ł,lt_of_le_of_ne→cC,lt_of_lt_of_le→Ł,lt_or_eq_of_le→V9,lt_or_ge→Ev,lt_top_iff_ne_top→sU,lt_trans→V8,lt_trichotomy→Gd,map_mul→Pb,measurableSet_Icc→Pa,measurableSet_Ico→cB,measurableSet_Iic→nh,measurableSet_Ioc→aQ,measurableSet_Ioo→Õ,measurableSet_eq_fun→am,measurableSet_le→Bu,measurableSet_lt→ oP,measurableSet_of_continuousAt→pe,measurable_const→Ù,measurable_fract→Ss,measurable_from_top→Υ,measurable_fst→ß,measurable_id→ gb,measurable_pi_apply→ĵ,measurable_pi_lambda→Đ,measurable_snd→Ö,measurable_swap→vB,mem_interior_iff_mem_nhds→Fm,min_eq_left→xf,min_le_left→sT,min_le_right→qX,mul_assoc→ gT,mul_comm→ng,mul_div_assoc→yv,mul_inv_cancel₀→sS,mul_le_mul'→me,mul_le_mul_of_nonneg_left→Î,mul_le_mul_of_nonneg_right→ę,mul_le_mul_right→Bt,mul_le_mul→ό,mul_le_of_le_one_right→I3,mul_le_one₀→lA,mul_left_comm→Gc,mul_lt_mul_of_pos_left→iH,mul_lt_mul_of_pos_right→Gy,mul_ne_zero→bC,mul_nonneg→ï,mul_one→ώ,mul_pos→a0,mul_pow→Dh,mul_sub→Dg,ne_of_gt→Ϸ,ne_top_of_le_ne_top→ϕ,neg_neg→Df,norm_add_le→pd,norm_add₃_le→Eu,norm_mul→br,norm_nonneg→ĭ,norm_sub_le→BH,norm_sub_rev→kI,norm_sum_le→cQ,norm_zero→q6,not_le_of_gt→z2,not_le→qa,nsmul_eq_mul→qW,null_frontier_inter→LV,ofReal_norm_eq_enorm→K3,one_add_one_eq_two→ rQ,one_div_le_one_div_of_le→bS,one_div_lt_one_div_of_lt→Gb,one_div_pos→BG,one_div→kH,one_le_mul_of_one_le_of_one_le→Bs,one_le_two→ rP,one_mul→bY,one_pos→ab,one_pow→I2,one_smul→V7,pow_le_pow_left₀→zk,pow_le_pow_of_le_one→pc,pow_ne_zero→sR,pow_pos→xI,pow_succ→xe,propext→O',round_eq_zero_iff→O_,smul_eq_mul→fC,sq_nonneg→ϋ,sq_pos_of_pos→Xu,starRingEnd→ij,sub_nonneg→vs,sub_self→K2,sub_zero→c8,summable_geometric_of_lt_one→CU,tendsto_const_nhds→fc,tendsto_natCast_atTop_atTop→eH,tendsto_pow_atTop_nhds_zero_of_lt_one→xH,tsub_le_iff_left→Sr,tsub_le_iff_right→O9,tsub_self→Sq,tsum_congr→zj,tsum_fintype→I1,tsum_mul_left→Xt,zero_add→uJ,zero_le_one→Ϯ,zero_lt_one→K1,zero_sub→V6
open intervalIntegral renaming integral_comp_add_left→LZ,integral_congr→LY,integral_const_mul→c2,integral_eq_sub_of_hasDerivAt→dZ,integral_of_le→ύ,integral_symm→LX
noncomputable section
namespace D4
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
def Þ(x:ℝ):ℝ:=ç x⁻¹
def È(α:ℝ)(j:ℕ):ℝ:=Þ^[j] α
def Ú(α:ℝ)(j:ℕ):ℕ:=⌊(È α j)⁻¹⌋.toNat
@[simp]lemma oA(α:ℝ):È α 0=α:=rfl
lemma bk(α:ℝ)(j:ℕ):È α (j+1)=Þ (È α j):=by simp[È,ü]
lemma a5{x:ℝ}(ö:Ð x):Ð (Þ x):=by have h:Þ x=x⁻¹-(⌊x⁻¹⌋:ℝ):=rfl;rw[h];exact XM (XN ö) ⌊x⁻¹⌋
lemma iy{α:ℝ}(ö:Ð α)(j:ℕ):Ð (È α j):=by induction j with|zero=>simpa using ö|succ j ih=>rw[bk];exact a5 ih
lemma cz{x:ℝ}(ö:Ð x):Þ x∈Â (0:ℝ) 1:=by refine⟨(ŵ _).lt_of_ne' ?_,Ŧ _⟩;intro h0;have hd:x⁻¹-(⌊x⁻¹⌋:ℝ)=0:=h0;exact(ö.inv.ne_int ⌊x⁻¹⌋) (by linarith)
lemma Ċ{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):È α j∈Â (0:ℝ) 1:=by cases j with|zero=>simpa using š|succ j=>rw[bk];exact cz (iy ö j)
lemma Ŭ{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):1≤Ú α j:=by
 have hj:=Ċ š ö j;have h1:(1:ℝ)≤(È α j)⁻¹:=by rw[rS ab hj.1];simpa using hj.2.le
 have DZ:(1:ℤ)≤⌊(È α j)⁻¹⌋:=by exact_mod_cast jR.mpr (by exact_mod_cast h1)
 simpa[Ú]using Int.toNat_le_toNat DZ
lemma dW{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):(È α j)⁻¹=(Ú α j:ℝ)+È α (j+1):=by
 have hj:=Ċ š ö j;have DZ:(0:ℤ)≤⌊(È α j)⁻¹⌋:=jS.mpr (inv_nonneg.mpr hj.1.le);have ba:((⌊(È α j)⁻¹⌋.toNat:ℕ):ℝ)=((⌊(È α j)⁻¹⌋:ℤ):ℝ):=by exact_mod_cast Ϫ DZ
 rw[bk];unfold Þ Ú;rw[ba];unfold ç;ring
def ż(α:ℝ)(n:ℕ):ℕ→ℕ|0=>n|j+1=>⌊(ż α n j:ℝ)*È α j⌋.toNat
def bL(α:ℝ)(n:ℕ)(j:ℕ):ℝ:=ç ((ż α n j:ℝ)*È α j)
def CR(x u:ℝ):ℝ:=u*(1-u)/(2*x)-u/2
def Ń(α:ℝ)(j:ℕ):ℝ:=∏i∈õ (j+1),È α i
def į(α:ℝ)(n:ℕ)(j:ℕ):ℝ:=ç ((n:ℝ)*Ń α j)
def ù(α:ℝ)(n:ℕ):ℕ→ℝ|0=>0|j+1=>į α n j
def ĩ(α:ℝ)(n:ℕ):ℕ→ℝ|0=>0|j+1=>(n:ℝ)*Ń α j-(ż α n (j+1):ℝ)
def xG:ℝ:=∑' dY:ℕ,((ő (dY+1):ℝ))⁻¹
def W(t:ℝ):ℝ:=ç t*(1-ç t)/2
def zi:ℝ:=xG/2+5/8
lemma pt(α:ℝ)(n:ℕ):ż α n 0=n:=rfl
lemma pu(α:ℝ)(n j:ℕ):ż α n (j+1)=⌊(ż α n j:ℝ)*È α j⌋.toNat:=rfl
lemma x2(α:ℝ)(j:ℕ):È α (j+1)=È (Þ α) j:=by unfold È;rw[Ġ]
lemma eW(α:ℝ)(n:ℕ):ĩ α n 0=0:=rfl
lemma eX(α:ℝ)(n j:ℕ):ĩ α n (j+1)=(n:ℝ)*Ń α j-(ż α n (j+1):ℝ):=rfl
lemma wo(α:ℝ):Ń α 0=È α 0:=by unfold Ń;rw[Finset.prod_range_one]
lemma zg(α:ℝ)(j:ℕ):Ń α (j+1)=Ń α j*È α (j+1):=by unfold Ń;rw[st]
lemma mF(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):((ż α n (j+1):ℕ):ℝ)=(ż α n j:ℝ)*È α j-bL α n j:=by
 have hx:=Ċ š ö j;have rC:(0:ℤ)≤⌊(ż α n j:ℝ)*È α j⌋:=jS.mpr (ï (ϫ _) hx.1.le);rw[pu];have hc:((⌊(ż α n j:ℝ)*È α j⌋.toNat:ℕ):ℝ)=((⌊(ż α n j:ℝ)*È α j⌋:ℤ):ℝ):=by exact_mod_cast Ϫ rC
 rw[hc];unfold bL ç;ring
lemma lU(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):ĩ α n (j+1)=È α j*ĩ α n j+bL α n j:=by cases j with|zero=>rw[eX α n 0,eW,mF α š ö n 0,pt,wo];ring|succ k=>rw[eX α n (k+1),eX α n k,mF α š ö n (k+1),zg α k];ring
lemma uB(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):0≤ĩ α n j:=by
 induction j with
 |zero=>simp[eW]
 |succ j ih=>
  rw[lU α š ö n j];have hx:=Ċ š ö j;have hu:0≤bL α n j:=by unfold bL;exact ŵ _
  have:=ï hx.1.le ih;linarith
def ť(α:ℝ)(r dY:ℕ):ℝ:=∏k∈õ dY,È α (r+k)
lemma pB(α:ℝ)(r:ℕ):ť α r 0=1:=by unfold ť;rw[Finset.range_zero,Gr]
lemma ld(α:ℝ)(r dY:ℕ):ť α r (dY+1)=ť α r dY*È α (r+dY):=by unfold ť;rw[st]
lemma jo(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(r dY:ℕ):0≤ť α r dY:=by unfold ť;exact vG fun k _=>(Ċ š ö _).1.le
lemma za(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(k:ℕ):È α k*(1+È α (k+1))≤1:=by
 have hx:=Ċ š ö k;have hd:(1:ℝ)≤(Ú α k:ℝ):=by exact_mod_cast Ŭ š ö k
 have wV:=dW š ö k;have h1:(1:ℝ)+È α (k+1)≤(È α k)⁻¹:=by rw[wV];linarith
 calc È α k*(1+È α (k+1))≤È α k*(È α k)⁻¹:=Î h1 hx.1.le
 _=1:=sS hx.1.ne'
lemma x5(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(r dY:ℕ):(ő (dY+1):ℝ)*ť α r dY+(ő dY:ℝ)*ť α r (dY+1)≤1:=by
 induction dY with
 |zero=>rw[pB];norm_num
 |succ dY ih=>
  have hA:0≤ť α r dY:=jo α š ö r dY;have Q1:(0:ℝ)≤(ő (dY+1):ℝ):=ϫ _;have jE:È α (r+dY)*(1+È α (r+dY+1))≤1:=za α š ö (r+dY);have h1:(ő (dY+1):ℝ)*(ť α r dY*(È α (r+dY)*(1+È α (r+dY+1))))≤(ő (dY+1):ℝ)*(ť α r dY*1):=Î (Î jE hA) Q1;have ba:((ő (dY+1+1):ℕ):ℝ)=(ő dY:ℝ)+(ő (dY+1):ℝ):=by have h2:ő (dY+1+1)=ő dY+ő (dY+1):=L2;rw[h2];push_cast;ring
  rw[ld α r dY]at ih;rw[ld α r (dY+1),ld α r dY,←Nat.add_assoc r dY 1,ba];linarith
lemma kn(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(r dY:ℕ):ť α r dY≤((ő (dY+1):ℝ))⁻¹:=by
 have h:=x5 α š ö r dY;have h2:0≤(ő dY:ℝ)*ť α r (dY+1):=ï (ϫ _) (jo α š ö r (dY+1));have Ī:(0:ℝ)<(ő (dY+1):ℝ):=by have:0<ő (dY+1):=q9.mpr (tY dY);exact_mod_cast this
 rw[←kH,gd Ī];linarith
lemma CL(dY:ℕ):((3:ℝ)/2)^dY≤(ő (dY+2):ℝ)∧((3:ℝ)/2)^(dY+1)≤(ő (dY+3):ℝ):=by
 induction dY with
 |zero=>have h3:ő 3=2:=rfl;refine⟨by norm_num,by norm_num[h3]⟩
 |succ k ih=>
  obtain⟨h1,h2⟩:=ih;refine⟨h2,?_⟩;have ba:((ő (k+1+3):ℕ):ℝ)=((ő (k+2):ℕ):ℝ)+((ő (k+3):ℕ):ℝ):=by have hf:ő (k+1+3)=ő (k+2)+ő (k+3):=L2;rw[hf];push_cast;ring
  have hp:(0:ℝ)<((3:ℝ)/2)^k:=by positivity
  have e1:((3:ℝ)/2)^(k+1)=((3:ℝ)/2)^k*(3/2):=by rw[xe]
  have e2:((3:ℝ)/2)^(k+1+1)=((3:ℝ)/2)^k*(3/2)*(3/2):=by rw[xe,xe]
  rw[e1]at h2;rw[ba,e2];linarith
lemma Bk(dY:ℕ):(2/3:ℝ)*((3:ℝ)/2)^dY≤(ő (dY+1):ℝ):=by
 cases dY with
 |zero=>norm_num
 |succ k=>
  have h:=(CL k).1;have e:((ő (k+1+1):ℕ):ℝ)=((ő (k+2):ℕ):ℝ):=rfl;have e2:(2/3:ℝ)*((3:ℝ)/2)^(k+1)=((3:ℝ)/2)^k:=by rw[xe];ring
  rw[e,e2];exact h
lemma lS(dY:ℕ):((ő (dY+1):ℝ))⁻¹≤(3/2:ℝ)*((2:ℝ)/3)^dY:=by
 have Ī:(0:ℝ)<(ő (dY+1):ℝ):=by have:0<ő (dY+1):=q9.mpr (tY dY);exact_mod_cast this
 have hg:(0:ℝ)<(3/2:ℝ)*((2:ℝ)/3)^dY:=by positivity
 have SZ:=Bk dY;have zR:=ę SZ hg.le;have yX:((2:ℝ)/3*((3:ℝ)/2)^dY)*((3/2:ℝ)*((2:ℝ)/3)^dY)=1:=by rw[show((2:ℝ)/3*((3:ℝ)/2)^dY)*((3/2:ℝ)*((2:ℝ)/3)^dY)=((2:ℝ)/3*(3/2:ℝ))*(((3:ℝ)/2)^dY*((2:ℝ)/3)^dY)from by ring,←Dh];norm_num
 rw[←kH,bT Ī];nlinarith[zR,yX]
lemma pl:nl (fun dY:ℕ=>((ő (dY+1):ℝ))⁻¹):=by
 refine Summable.of_nonneg_of_le (f:=fun dY:ℕ=>(3/2:ℝ)*((2:ℝ)/3)^dY) (fun b=>?_) (fun b=>lS b) ?_;·positivity
 ·exact(CU (by norm_num) (by norm_num)).mul_left _
lemma vQ(m:ℕ):∑dY∈õ m,((ő (dY+1):ℝ))⁻¹≤xG:=by unfold xG;exact Summable.sum_le_tsum (õ m) (fun i _=>by positivity) pl
lemma uC(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n m:ℕ):ĩ α n m=∑i∈õ m,(∏k∈mj (i+1) m,È α k)*bL α n i:=by
 induction m with
 |zero=>simp[eW]
 |succ m ih=>
  rw[lU α š ö n m,ih,CZ,iN];have HG:(∏k∈mj (m+1) (m+1),È α k)*bL α n m=bL α n m:=by simp
  rw[HG];congr 1;refine ė rfl fun i hi=>?_;rw[aY]at hi;rw[Finset.prod_Ico_succ_top (show i+1≤ m by omega)];ring
lemma qH(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n m:ℕ):ĩ α n m≤∑dY∈õ m,((ő (dY+1):ℝ))⁻¹:=by
 rw[uC α š ö n m];have Tv:∀i∈õ m,(∏k∈mj (i+1) m,È α k)*bL α n i≤((ő (m-i):ℝ))⁻¹:=by
  intro i hi;rw[aY]at hi;have Hl:(∏k∈mj (i+1) m,È α k)=ť α (i+1) (m-(i+1)):=by rw[Finset.prod_Ico_eq_prod_range];rfl
  have hb:ť α (i+1) (m-(i+1))≤((ő (m-(i+1)+1):ℝ))⁻¹:=kn α š ö (i+1) (m-(i+1));have kz:m-(i+1)+1=m-i:=by omega
  rw[kz]at hb;have rC:0≤(∏k∈mj (i+1) m,È α k):=vG fun k _=>(Ċ š ö k).1.le;have Le:bL α n i≤1:=by unfold bL;exact(Ŧ _).le
  calc(∏k∈mj (i+1) m,È α k)*bL α n i≤(∏k∈mj (i+1) m,È α k)*1:=Î Le rC
  _=ť α (i+1) (m-(i+1)):=by rw[ώ,Hl]
  _≤((ő (m-i):ℝ))⁻¹:=hb
 calc∑i∈õ m,(∏k∈mj (i+1) m,È α k)*bL α n i≤∑i∈õ m,((ő (m-i):ℝ))⁻¹:=Ķ Tv
 _=∑i∈õ m,((ő (m-1-i+1):ℝ))⁻¹:=by
  refine ė rfl fun i hi=>?_;rw[aY]at hi;have h:m-i=m-1-i+1:=by omega
  rw[h]
 _=∑dY∈õ m,((ő (dY+1):ℝ))⁻¹:=Finset.sum_range_reflect (fun dY=>((ő (dY+1):ℝ))⁻¹) m
lemma nv(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):ĩ α n j∈Ï (0:ℝ) xG:=Tj.mpr ⟨uB α š ö n j,û (qH α š ö n j) (vQ j)⟩
lemma oM(t:ℝ):0≤W t:=by have h1:=ŵ t;have h2:=Ŧ t;have h3:0≤ç t*(1-ç t):=ï h1 (by linarith);unfold W;linarith
lemma tS(t:ℝ):W t≤1/8:=by have h1:=ŵ t;have h2:=Ŧ t;unfold W;nlinarith[ϋ (ç t-1/2)]
lemma t9(t:ℝ)(k:ℤ):W (t+(k:ℝ))=W t:=by unfold W;rw[mR]
lemma kp{s:ℝ}(h0:0≤ s)(h1:s<1):W s=s*(1-s)/2:=by unfold W;rw[ck.mpr ⟨h0,h1⟩]
lemma Er{s:ℝ}(Uc:0≤ s)(OX:s<1){d:ℝ}(hd:|d|<1/4):|W (s+d)-W s|≤|d|/2:=by
 have E':-(1/4:ℝ)<d:=(Ez.mp hd).1;have Lw:d<1/4:=(Ez.mp hd).2;have Vk:W s=s*(1-s)/2:=kp Uc OX;rcases Ev (s+d) 0 with YH|M4
 ·have sg:d<0:=by linarith
  have Q6:(0:ℝ)≤ s+d+1:=by linarith
  have UU:s+d+1<1:=by linarith
  have h2:W (s+d)=W (s+d+1):=by
   have h3:s+d+1=(s+d)+((1:ℤ):ℝ):=by push_cast;ring
   rw[h3,t9]
  have hW:W (s+d)=(s+d+1)*(1-(s+d+1))/2:=by rw[h2];exact kp Q6 UU
  have Xo:0≤W (s+d):=oM _;have hA2:W (s+d)≤-d/2:=by rw[hW];nlinarith[ϋ (s+d)]
  have Ou:0≤W s:=oM _;have hB2:W s≤-d/2:=by rw[Vk];nlinarith[ϋ s]
  rw[abs_of_neg sg,az];constructor<;>linarith
 ·have rC:(0:ℝ)≤ s+d:=M4;rcases Ev (s+d) 1 with wx|W0
  ·have hW:W (s+d)=(s+d)*(1-(s+d))/2:=kp rC wx;rw[hW,Vk];rcases Ev d 0 with sg|NM
   ·have S4:(0:ℝ)≤-d:=by linarith
    rw[abs_of_neg sg,az];refine⟨?_,?_⟩;·nlinarith[ï S4 (show(0:ℝ)≤2*s+d by linarith)]
    ·nlinarith[ï S4 (show(0:ℝ)≤2-2*s-d by linarith)]
   ·have sg:(0:ℝ)≤d:=NM;rw[Ć sg,az];refine⟨?_,?_⟩;·nlinarith[ï sg (show(0:ℝ)≤2-2*s-d by linarith)]
    ·nlinarith[ï sg (show(0:ℝ)≤2*s+d by linarith)]
  ·have sg:0<d:=by linarith
   have Q6:(0:ℝ)≤ s+d-1:=by linarith
   have UU:s+d-1<1:=by linarith
   have h2:W (s+d)=W (s+d-1):=by
    have h3:s+d-1=(s+d)+((-1:ℤ):ℝ):=by push_cast;ring
    rw[h3,t9]
   have hW:W (s+d)=(s+d-1)*(1-(s+d-1))/2:=by rw[h2];exact kp Q6 UU
   have Xo:0≤W (s+d):=oM _;have hA2:W (s+d)≤d/2:=by rw[hW];nlinarith[ϋ (s+d-1)]
   have Ou:0≤W s:=oM _;have hB2:W s≤d/2:=by rw[Vk];nlinarith[ϋ (1-s)]
   rw[bA sg,az];constructor<;>linarith
lemma CQ(b d:ℝ):|W (b+d)-W b|≤|d|/2:=by
 rcases Ev |d| (1/4:ℝ)with hd|hd
 ·have Uc:0≤ç b:=ŵ b;have OX:ç b<1:=Ŧ b;have hb:W b=W (ç b):=by unfold W;rw[ua]
  have Gw:W (b+d)=W (ç b+d):=by
   have h:ç b+d=(b+d)+((-⌊b⌋:ℤ):ℝ):=by unfold ç;push_cast;ring
   rw[h,t9]
  rw[hb,Gw];exact Er Uc OX hd
 ·have h1:=oM (b+d);have h2:=tS (b+d);have h3:=oM b;have h4:=tS b;have UZ:(1/4:ℝ)≤|d|:=hd;rw[az];constructor<;>linarith
lemma wm(α:ℝ)(n j:ℕ):0≤bL α n j:=ŵ _
lemma wn(α:ℝ)(n j:ℕ):bL α n j<1:=Ŧ _
lemma xS(y:ℝ)(hy:0≤y):((⌊y⌋.toNat:ℕ):ℝ)+ç y=y:=by
 have h:(0:ℤ)≤⌊y⌋:=jS.mpr hy;have hc:((⌊y⌋.toNat:ℕ):ℝ)=((⌊y⌋:ℤ):ℝ):=by exact_mod_cast Ϫ h
 rw[hc];exact GG y
lemma mc(α:ℝ):Ń α 0=È α 0:=by unfold Ń;simp
lemma md(α:ℝ)(j:ℕ):Ń α (j+1)=Ń α j*È α (j+1):=by unfold Ń;rw[st]
lemma uz(α:ℝ)(n:ℕ):ĩ α n 0=0:=rfl
lemma uA(α:ℝ)(n j:ℕ):ĩ α n (j+1)=(n:ℝ)*Ń α j-(ż α n (j+1):ℝ):=rfl
lemma xA(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):(ż α n j:ℝ)*È α j=(ż α n (j+1):ℝ)+bL α n j:=by have hx:=Ċ š ö j;have hy:(0:ℝ)≤(ż α n j:ℝ)*È α j:=ï (ϫ _) hx.1.le;unfold bL;rw[pu];exact(xS _ hy).symm
lemma JC(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):(n:ℝ)*Ń α j=(ż α n (j+1):ℝ)+bL α n j+È α j*ĩ α n j:=by cases j with|zero=>have h:=xA α š ö n 0;rw[pt]at h;rw[mc,uz];linear_combination h|succ j=>have h:=xA α š ö n (j+1);rw[md,uA];linear_combination h
lemma yB(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):į α n j=ç (bL α n j+È α j*ĩ α n j):=by unfold į;refine Int.fract_eq_fract.mpr ⟨(ż α n (j+1):ℤ),?_⟩;rw[JC α š ö n j];push_cast;ring
lemma x8(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):∃k:ℤ,bL α n j=į α n j+-(È α j*ĩ α n j)+(k:ℝ):=by refine⟨⌊bL α n j+È α j*ĩ α n j⌋,?_⟩;rw[yB α š ö n j];unfold ç;ring
lemma uH(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):|W (bL α n j)-W (į α n j)|≤|È α j*ĩ α n j|/2:=by
 obtain⟨k,hk⟩:=x8 α š ö n j;have h1:W (bL α n j)=W (į α n j+-(È α j*ĩ α n j)):=by rw[hk,t9]
 rw[h1];have h2:=CQ (į α n j) (-(È α j*ĩ α n j));rwa[sZ]at h2
lemma r'(x x' u θ a E Es:ℝ)(hx:0<x)(PL:0<x')(Ye:x'<1)(G2:0≤u)(Le:u<1)(ha:0≤a)(wV:x⁻¹=a+x')(Tb:0≤E)(hEs:E≤Es)(ZY:W u=u*(1-u)/2)(hd:|W u-W θ|≤x*E/2):|CR x u-a*W θ|≤Es/2+5/8:=by
 have GV:x≠0:=Ϸ hx;have W':a=x⁻¹-x':=by linarith
 have Ve:a*x=1-x'*x:=by rw[W',sub_mul,sW GV]
 have hax:a*x≤1:=by linarith[a0 PL hx]
 have h1:u*(1-u)/(2*x)=u*(1-u)/2*x⁻¹:=by rw[←div_div,ni]
 have Ek:CR x u=W u*(a+x')-u/2:=by unfold CR;rw[h1,ZY,←wV]
 have NL:CR x u-a*W θ=a*(W u-W θ)+x'*W u-u/2:=by rw[Ek];ring
 have RD:0≤W u:=oM u;have ZX:W u≤1/8:=tS u;have hA:|a*(W u-W θ)|≤Es/2:=by rw[Ϗ,Ć ha];have s1:a*|W u-W θ|≤a*(x*E/2):=Î hd ha;nlinarith[ï (show(0:ℝ)≤1-a*x by linarith) Tb]
 have hB:|x'*W u|≤1/8:=by rw[Ϗ,Ć PL.le,Ć RD];nlinarith[ï (show(0:ℝ)≤1-x' by linarith) RD]
 have hC:|u/2|≤1/2:=by rw[Ć (by linarith:(0:ℝ)≤u/2)];linarith
 obtain⟨Fe,W_⟩:=az.mp hA;obtain⟨wa,Jl⟩:=az.mp hB;obtain⟨U9,W9⟩:=az.mp hC;rw[NL,az];constructor<;>linarith
lemma te(α:ℝ)(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ):|CR (È α j) (bL α n j)-(Ú α j:ℝ)*W (į α n j)|≤zi:=by
 have hx:=Ċ š ö j;have ww:=Ċ š ö (j+1);have G2:=wm α n j;have Le:=wn α n j;have hE:=nv α š ö n j;have hd:|W (bL α n j)-W (į α n j)|≤È α j*ĩ α n j/2:=by have h:=uH α š ö n j;rwa[Ć (ï hx.1.le hE.1)]at h
 have v6:=r' (È α j) (È α (j+1)) (bL α n j) (į α n j) (Ú α j:ℝ) (ĩ α n j) xG hx.1 ww.1 ww.2 G2 Le (ϫ _) (dW š ö j) hE.1 hE.2 (kp G2 Le) hd;have hCz:zi=xG/2+5/8:=rfl;rw[hCz];exact v6
def ô(α:ℝ):ℕ→ℕ|0=>1|1=>Ú α 0|j+2=>Ú α (j+1)*ô α (j+1)+ô α j
namespace A0
def aC(x:ℝ):ℝ:=max 0 (min x 1)
lemma iO(x:ℝ):0≤aC x:=by exact cR _ _
lemma yz:Wh aC:=by intro x y wv;unfold aC;exact max_le_max_left 0 (min_le_min_right 1 wv)
lemma aB{x:ℝ}(hx:x∈Ï (0:ℝ) 1):aC x=x:=by simp[aC,hx.1,hx.2]
lemma qh{x:ℝ}(hx:x≤0):aC x=0:=by simp[aC,hx]
lemma rd{x:ℝ}(hx:1≤x):aC x=1:=by simp[aC,hx]
def Ű(x:ℝ):ℝ:=Ë (1+aC x)/Ë 2
lemma nA:ž Ű:=by
 unfold Ű;have hc:ž (fun x:ℝ↦1+aC x):=by unfold aC;fun_prop
 exact(hc.log (fun x↦Ϸ (by linarith[iO x]))).div_const _
lemma uW:Wh Ű:=by
 intro x y wv;have U6:aC x≤aC y:=yz wv;have GU:0<1+aC x:=by linarith[iO x]
 have PE:0<1+aC y:=by linarith[iO y]
 have mE:Ë (1+aC x)≤Ë (1+aC y):=by exact(Real.strictMonoOn_log.le_iff_le (a:=1+aC x) (b:=1+aC y) GU PE).mpr (by linarith)
 exact(div_le_div_iff_of_pos_right (Ϩ (by norm_num:(1:ℝ)<2))).mpr mE
def bj:StieltjesFunction ℝ where toFun:=Ű;mono':=uW;right_continuous':=fun _↦nA.continuousWithinAt
lemma b6{x:ℝ}(hx:x≤0):Ű x=0:=by rw[Ű,qh hx];simp
lemma ep{x:ℝ}(hx:1≤x):Ű x=1:=by rw[Ű,rd hx];norm_num
lemma dx:ë Ű atBot (nhds 0):=by
 have h:Ű=ᶠ[atBot]fun _↦0:=by filter_upwards[eventually_le_atBot (0:ℝ)]with x hx;exact b6 hx
 rw[Wl h];exact fc
lemma rh:ë Ű ĸ (nhds 1):=by
 have h:Ű=ᶠ[ĸ]fun _↦1:=by filter_upwards[qg (1:ℝ)]with x hx;exact ep hx
 rw[Wl h];exact fc
def Å:æ ℝ:=bj.measure
instance vA:İ Å where measure_univ:=by rw[Å,bj.measure_univ dx rh];norm_num
lemma gO{a b:ℝ}(ha:0≤a)(tH:a≤b)(hb:b≤1):Å.real (jP a b)=(Ë (1+b)-Ë (1+a))/Ë 2:=by have ZQ:a∈Ï (0:ℝ) 1:=⟨ha,tH.trans hb⟩;have ZK:b∈Ï (0:ℝ) 1:=⟨ha.trans tH,hb⟩;have pw:0≤Ű b-Ű a:=vs.mpr (uW tH);rw[Ř,Å,bj.measure_Ioc,show((bj:ℝ→ℝ) b-(bj:ℝ→ℝ) a)=Ű b-Ű a by rfl,Ņ pw];rw[Ű,Ű,aB ZQ,aB ZK];ring
def ó(q:ℕ):ū ℝ:=jP (1/((q+1:ℕ):ℝ)) (1/(q:ℝ))
def Þ(x:ℝ):ℝ:=ç x⁻¹
def eP(x:ℝ):ℤ:=⌊x⁻¹⌋
def Á(q:ℕ)(y:ℝ):ℝ:=1/((q:ℝ)+y)
lemma a4:Ç Þ:=by exact measurable_inv.fract
lemma lv(q:ℕ)(hq:0<q):Ae (Á q) (Ï (0:ℝ) 1):=by
 unfold Á;apply h7 iI (Ϲ.add Xy).continuousOn;intro y hy;have nW:(0:ℝ)<q:=by exact_mod_cast hq
 change(q:ℝ)+y≠0;exact Ϸ (Ϥ nW hy.1)
lemma cU(q:ℕ):Ç (Á q):=Ù.div (Ù.add gb)
lemma ÿ{x:ℝ}(hx:x∈jP (0:ℝ) 1)(q:ℕ)(hq:0<q):eP x=(q:ℤ)↔x∈ó q:=by
 have qe:0<x:=hx.1;have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have Qh:(0:ℝ)<(q+1:ℕ):=by positivity
 rw[eP,jT];constructor
 ·rintro⟨hl,hu⟩;rw[ó];constructor;·apply(one_div_lt Qh qe).2;simpa only[kH,c9,eg,np]using hu
  ·apply(le_one_div qe nW).2;simpa only[kH,np]using hl
 ·rintro⟨hl,hu⟩;constructor;·have h:=(le_one_div qe nW).1 hu;simpa only[kH,np]using h
  ·have h:=(one_div_lt Qh qe).1 hl;simpa only[kH,c9,eg,np]using h
lemma Ρ(q:ℕ)(hq:0<q):ó q⊆jP (0:ℝ) 1:=by
 intro x hx;have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have MT:(1:ℝ)≤q:=by exact_mod_cast hq
 constructor;·exact Ł (by positivity:(0:ℝ)<1/((q+1:ℕ):ℝ)) hx.1.le
 ·exact hx.2.trans ((rT nW).2 MT)
lemma Ţ{y:ℝ}(hy:y∈kL (0:ℝ) 1)(q:ℕ)(hq:0<q):Á q y∈ó q:=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have dB:0<(q:ℝ)+y:=Ϥ nW hy.1;rw[Á,ó];constructor;·apply Gb dB;norm_num only[c9,eg];linarith[hy.2]
 ·exact bS nW (eI hy.1)
lemma hV{y:ℝ}(hy:y∈kL (0:ℝ) 1)(q:ℕ)(hq:0<q):Þ (Á q y)=y:=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have dB:(q:ℝ)+y≠0:=Ϸ (Ϥ nW hy.1);rw[Þ,Á];simp only[kH,gD];rw[uM];exact ck.mpr hy
lemma dD{x:ℝ}{q:ℕ}(hq:0<q)(hx:x∈ó q):Á q (Þ x)=x:=by have pT:=Ρ q hq hx;have H8:=(ÿ pT q hq).2 hx;have GV:x≠0:=Ϸ pT.1;change⌊x⁻¹⌋=(q:ℤ)at H8;unfold Á Þ;rw[ç,H8];norm_num only[np];field_simp;ring
lemma Ş(s:ū ℝ)(q:ℕ)(hq:0<q):Þ⁻¹' s∩ó q=Á q ''(s∩kL (0:ℝ) 1):=by
 ext x;constructor;·rintro⟨DA,Ak⟩;refine⟨Þ x,⟨DA,ŵ _,Ŧ _⟩,?_⟩;exact dD hq Ak
 ·rintro⟨y,⟨TM,vd⟩,rfl⟩;exact⟨by simpa[hV vd q hq]using TM,Ţ vd q hq⟩
lemma ff(q:ℕ)(hq:0<q):StrictAntiOn (Á q) (Ï (0:ℝ) 1):=by
 intro a ha b hb tH;have nW:(0:ℝ)<q:=by exact_mod_cast hq
 unfold Á;apply Gb;·exact Ϥ nW ha.1
 ·linarith
lemma m_{a b:ℝ}(ha:0≤a)(tH:a≤b)(hb:b<1)(q:ℕ)(hq:0<q):Á q '' jP a b=kL (Á q b) (Á q a):=by
 have Fc:=ff q hq;have Ip:Ï a b⊆Ï (0:ℝ) 1:=by intro y hy;exact⟨ha.trans hy.1,hy.2.trans hb.le⟩
 apply xg;·exact(Fc.mono Ip).image_Ioc_subset
 ·intro x hx;have Fd:a∈Ï (0:ℝ) 1:=⟨ha,tH.trans hb.le⟩;have Bd:b∈kL (0:ℝ) 1:=⟨ha.trans tH,hb⟩;have Ij:=Ţ Bd q hq;have S5:Á q a≤Á q 0:=Fc.antitoneOn (by simp) Fd ha;have Vb:Á q a≤1/(q:ℝ):=by simpa[Á]using S5
  have Ak:x∈ó q:=by
   rw[ó]at Ij⊢;constructor;·exact Ij.1.trans_le hx.1
   ·exact hx.2.le.trans Vb
  let y:=Þ x;have EN:y∈kL (0:ℝ) 1:=⟨ŵ _,Ŧ _⟩;have yO:y∈Ï (0:ℝ) 1:=⟨EN.1,EN.2.le⟩;have Ed:b∈Ï (0:ℝ) 1:=⟨Bd.1,Bd.2.le⟩;have Bc:Á q y=x:=dD hq Ak;refine⟨y,?_,Bc⟩;constructor;·by_contra S7;have X4:y≤a:=qY S7;have lq:Á q a≤Á q y:=Fc.antitoneOn yO Fd X4;rw[Bc]at lq;exact(z2 hx.2) lq
  ·by_contra OT;have ZG:b<y:=lt_of_not_ge OT;have wx:Á q y<Á q b:=Fc Ed yO ZG;rw[Bc]at wx;exact(not_lt_of_ge hx.1) wx
lemma kC{b:ℝ}(Ar:0≤b)(wa:b<1)(q:ℕ)(hq:0<q):Á q '' Ï (0:ℝ) b=Ï (Á q b) (Á q 0):=by
 have lq:Á q b≤Á q 0:=by
  have nW:(0:ℝ)<q:=by exact_mod_cast hq
  simpa[Á]using(bS nW (eI Ar))
 rw[←Tl Ar,Set.image_insert_eq,m_ (a:=0) (b:=b) (by positivity) Ar wa q hq,Ico_insert_right lq]
lemma a3:z_ fun m n:ℕ=>gZ (ó (m+1)) (ó (n+1)):=by intro m n Hv;apply ϳ.2;intro x SO TP;have Cd:=Ρ (m+1) (by omega) SO;have Zr:=(ÿ Cd (m+1) (by omega)).2 SO;have S4:=(ÿ Cd (n+1) (by omega)).2 TP;apply Hv;exact Nat.add_right_cancel (by exact_mod_cast Zr.symm.trans S4)
lemma o9:(⋃n:ℕ,ó (n+1))=jP (0:ℝ) 1:=by
 ext x;constructor;·rintro hx;rcases bB.1 hx with⟨n,hn⟩;exact Ρ (n+1) (by omega) hn
 ·intro hx;have Ce:(1:ℝ)≤x⁻¹:=by rw[rS (by positivity) hx.1];simpa only[I4]using hx.2
  have OS:(1:ℤ)≤⌊x⁻¹⌋:=by apply jR.mpr;simpa only[Int.cast_one]using Ce
  have Wu:(0:ℤ)≤⌊x⁻¹⌋:=Ϯ.trans OS;let k:ℕ:=⌊x⁻¹⌋.toNat;have QG:1≤k:=by rw[←Int.ofNat_le];simpa only[k,Ϫ Wu,eg]using OS
  have Nl:(k:ℤ)=⌊x⁻¹⌋:=Ϫ Wu;apply bB.2;refine⟨k-1,?_⟩;have Nk:k-1+1=k:=Nat.sub_add_cancel QG;rw[Nk];apply(ÿ hx k (by omega)).1;exact Nl.symm
lemma gq(s:ū ℝ):Þ⁻¹' s∩jP (0:ℝ) 1=⋃n:ℕ,Á (n+1)''(s∩kL (0:ℝ) 1):=by rw[←o9,zl];congr 1;funext n;exact Ş s (n+1) (by omega)
lemma k6{b:ℝ}(Ar:0≤b)(wa:b<1):Þ⁻¹' bn b∩jP (0:ℝ) 1=⋃n:ℕ,Ï (Á (n+1) b) (Á (n+1) 0):=by
 rw[gq];have lT:bn b∩kL (0:ℝ) 1=Ï 0 b:=by
  ext y;simp only[Ő,s0,Gh,Tj];constructor;·rintro⟨OT,EO,-⟩;exact⟨EO,OT⟩
  ·rintro⟨EO,OT⟩;exact⟨OT,EO,OT.trans_lt wa⟩
 rw[lT];congr 1;funext n;exact kC Ar wa (n+1) (by omega)
lemma vi(b:ℝ)(n:ℕ):(∑k∈õ n,((Ë ((k:ℝ)+2)-Ë ((k:ℝ)+1))-(Ë ((k:ℝ)+b+2)-Ë ((k:ℝ)+b+1))))=(Ë ((n:ℝ)+1)-Ë 1)-(Ë ((n:ℝ)+b+1)-Ë (b+1)):=by
 rw[aX];have dr:=Dq (fun k:ℕ=>Ë ((k:ℝ)+1)) n;have fk:=Dq (fun k:ℕ=>Ë ((k:ℝ)+b+1)) n;have GK:(∑k∈õ n,(Ë ((k:ℝ)+2)-Ë ((k:ℝ)+1)))=Ë ((n:ℝ)+1)-Ë 1:=by simpa only[c9,eg,rW,GB,z7,Gf,rQ,uJ]using dr
 have GJ:(∑k∈õ n,(Ë ((k:ℝ)+b+2)-Ë ((k:ℝ)+b+1)))=Ë ((n:ℝ)+b+1)-Ë (b+1):=by simpa only[c9,eg,rW,GB,z7,Gf,rQ,uJ]using fk
 rw[GK,GJ]
lemma f3(x:ℝ):Å {x}=0:=by rw[Å,bj.measure_singleton];have HF:Fw Ű x=Ű x:=nA.continuousAt.continuousWithinAt.leftLim_eq;change À (Ű x-Fw Ű x)=0;rw[HF,K2,uN]
lemma sK{a b:ℝ}(ha:0≤a)(tH:a≤b)(hb:b≤1):Å.real (Ï a b)=(Ë (1+b)-Ë (1+a))/Ë 2:=by rw[←Tl tH,insert_eq,measureReal_union (disjoint_singleton_left.2 fun h=>(Gz a h.1)) aQ];rw[Ř,f3,Dr,uJ];exact gO ha tH hb
lemma jG{b:ℝ}(Ar:0≤b)(q:ℕ)(hq:0<q):Å.real (Ï (Á q b) (Á q 0))=((Ë ((q:ℝ)+1)-Ë (q:ℝ))-(Ë ((q:ℝ)+b+1)-Ë ((q:ℝ)+b)))/Ë 2:=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have Yx:0<(q:ℝ)+b:=Ϥ nW Ar;have Vj:Á q b≤Á q 0:=by simpa[Á]using(bS nW (eI Ar))
 rw[sK (by simp[Á,Yx.le]) Vj (by simp only[Á,dI];exact(rT nW).2 (by exact_mod_cast hq))];have dr:1+Á q 0=((q:ℝ)+1)/(q:ℝ):=by simp only[Á,dI];field_simp
 have fk:1+Á q b=((q:ℝ)+b+1)/((q:ℝ)+b):=by unfold Á;field_simp
 rw[dr,fk,Dk (by positivity) (by positivity),Dk (by positivity) (by positivity)]
lemma bW{b:ℝ}(Ar:0≤b)(wa:b<1)(q:ℕ)(hq:0<q):Ï (Á q b) (Á q 0)⊆ó q:=by
 intro x hx;have Rq:b∈kL (0:ℝ) 1:=⟨Ar,wa⟩;have Sn:(0:ℝ)∈kL (0:ℝ) 1:=by simp
 have LA:=Ţ Rq q hq;have LO:=Ţ Sn q hq;rw[ó]at LA LO⊢;exact⟨LA.1.trans_le hx.1,hx.2.trans LO.2⟩
lemma jB{b:ℝ}(Ar:0≤b)(wa:b<1):z_ fun m n:ℕ=>gZ (Ï (Á (m+1) b) (Á (m+1) 0)) (Ï (Á (n+1) b) (Á (n+1) 0)):=by intro m n Hv;exact(a3 Hv).mono (bW Ar wa (m+1) (by omega)) (bW Ar wa (n+1) (by omega))
lemma gp{b:ℝ}(Ar:0≤b)(wa:b<1):Å.real (Þ⁻¹' bn b∩jP (0:ℝ) 1)=∑' n:ℕ,Å.real (Ï (Á (n+1) b) (Á (n+1) 0)):=by rw[k6 Ar wa,Ř,EC (jB Ar wa) (fun _=>Pa),ENNReal.tsum_toReal_eq (fun _=>by finiteness)];rfl
lemma bI{b:ℝ}(Ar:0≤b)(wa:b<1):Å.real (Þ⁻¹' bn b∩jP (0:ℝ) 1)=Ë (1+b)/Ë 2:=by
 rw[gp Ar wa];have tw:HasSum (fun n:ℕ=>Å.real (Ï (Á (n+1) b) (Á (n+1) 0))) (Ë (1+b)/Ë 2):=by
  rw[z5 (fun _=>rY)];have Hn(n:ℕ):(∑k∈õ n,Å.real (Ï (Á (k+1) b) (Á (k+1) 0)))=((Ë ((n:ℝ)+1)-Ë 1)-(Ë ((n:ℝ)+b+1)-Ë (b+1)))/Ë 2:=by
   calc _=∑k∈õ n,(((Ë (((k+1:ℕ):ℝ)+1)-Ë ((k+1:ℕ):ℝ))-(Ë (((k+1:ℕ):ℝ)+b+1)-Ë (((k+1:ℕ):ℝ)+b)))/Ë 2):=by apply ė rfl;intro k hk;exact jG Ar (k+1) (by omega)
   _=_:=by rw[←Finset.sum_div];congr 1;simpa only[c9,eg,GB,z7,Gf,rQ]using vi b n
  simp_rw[Hn];have hn:ë (fun n:ℕ=>(n:ℝ)+1) ĸ ĸ:=BT _ _ eH;have mE:=(Real.tendsto_log_comp_add_sub_log b).comp hn;have v6:ë (fun n:ℕ=>((Ë ((n:ℝ)+1)-Ë 1)-(Ë ((n:ℝ)+b+1)-Ë (b+1)))) ĸ (𝓝 (Ë (1+b))):=by
   convert mE.neg.add_const (Ë (b+1))using 1;·funext n;simp only[ub,Pj,c8];ring_nf
   ·simp[z7]
  exact v6.div_const (Ë 2)
 exact tw.tsum_eq
lemma k5:Å (jP (0:ℝ) 1)=1:=by have v1:=gO (a:=0) (b:=1) (by positivity) (by norm_num) (by norm_num);rw[Ř]at v1;norm_num at v1;exact(zD _).mp v1
lemma ĺ:∀ᵐx∂Å,x∈jP (0:ℝ) 1:=(I7 aQ).2 k5
lemma x3(x:ℝ):0≤Ű x:=by unfold Ű;exact cD (dw (by linarith[iO x])) (Ϩ (by norm_num:(1:ℝ)<2)).le
lemma kA(x:ℝ):Å.real (bn x)=Ű x:=by rw[Ř,Å,bj.measure_Iic dx];change(À (Ű x-0)).toReal=Ű x;rw[c8,Ņ (x3 x)]
lemma f4(b:ℝ):Å.real (Þ⁻¹' bn b)=Ű b:=by
 rcases Gd b 0 with Ly|Va|xB
 ·have vg:Þ⁻¹' bn b=∅:=by ext x;simp only[ř,s0,dv,xK,Þ];exact z2 (Ly.trans_le (ŵ x⁻¹))
  rw[vg,measureReal_empty,b6 Ly.le]
 ·subst b;have qE:=bI (b:=0) (by positivity) (by norm_num);have lT:Å (Þ⁻¹' bn 0∩jP (0:ℝ) 1)=Å (Þ⁻¹' bn 0):=by simpa[eJ]using(xk (s:=Þ⁻¹' bn 0) ĺ)
  rw[Ř,lT]at qE;rw[Ř,Ű,aB (by norm_num:(0:ℝ)∈Ï 0 1)];simpa using qE
 ·by_cases wa:b<1
  ·have qE:=bI xB.le wa;have lT:Å (Þ⁻¹' bn b∩jP (0:ℝ) 1)=Å (Þ⁻¹' bn b):=by simpa[eJ]using(xk (s:=Þ⁻¹' bn b) ĺ)
   rw[Ř,lT]at qE;rw[Ř,Ű,aB ⟨xB.le,wa.le⟩];exact qE
  ·have Rs:1≤b:=qY wa;have Ch:Þ⁻¹' bn b=Ň:=by ext x;simp only[ř,s0,jO,Wa];exact(Ŧ x⁻¹).le.trans Rs
   rw[Ch,ep Rs];exact probReal_univ
lemma o7:dS Þ Å=Å:=by apply vw;intro b;rw[Ħ a4 nh];apply(ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;change Å.real (Þ⁻¹' bn b)=Å.real (bn b);rw[f4,kA]
end A0
section
open scoped Interval
namespace A0
def Ē(x:ℝ):ℝ:=1/(Ë 2*(1+x))
def bJ(x:ℝ):ℝ≥0∞:=À (Ē x)
def χ(x:ℝ):ℝ≥0∞:=(jP (0:ℝ) 1).indicator bJ x
def ē(x:ℝ):ℝ:=Ë 2*(1+x)
def Ĳ(x:ℝ):ℝ≥0∞:=À (ē x)
lemma nP:Ç Ē:=by unfold Ē;fun_prop
lemma c':Ç χ:=by unfold χ bJ;exact nP.ennreal_ofReal.indicator aQ
lemma ic:ž ē:=by unfold ē;fun_prop
lemma cH:Ç ē:=ic.measurable
lemma dO:Ç Ĳ:=by exact cH.ennreal_ofReal
lemma bh{x:ℝ}(hx:x∈Ï (0:ℝ) 1):Ë 2≤ē x∧ē x≤2*Ë 2:=by have mE:0<Ë 2:=Ϩ (by norm_num);unfold ē;constructor<;>nlinarith[hx.1,hx.2]
lemma ci{x:ℝ}(hx:x∈jP (0:ℝ) 1):0≤Ē x:=by unfold Ē;have mE:0<Ë 2:=Ϩ (by norm_num);have dB:0<Ë 2*(1+x):=a0 mE (by linarith[hx.1]);exact(one_div_nonneg.mpr dB.le)
lemma mB{a b:ℝ}(ha:0≤a)(tH:a≤b):∫x in a..b,Ē x=(Ë (1+b)-Ë (1+a))/Ë 2:=by
 unfold Ē;have mE:Ë 2≠0:=Ϸ (Ϩ (by norm_num));calc∫x in a..b,1/(Ë 2*(1+x))=(Ë 2)⁻¹*∫x in a..b,(1+x)⁻¹:=by rw[←c2];apply LY;intro x _;field_simp
 _=(Ë 2)⁻¹*(Ë (1+b)-Ë (1+a)):=by
  rw[LZ,integral_inv_of_pos];·rw[Dk (Ϸ (by linarith)) (Ϸ (by linarith))]
  ·linarith
  ·linarith
 _=(Ë (1+b)-Ë (1+a))/Ë 2:=by field_simp
lemma jD{a b:ℝ}(ha:0≤a)(tH:a≤b):r0 Ē volume a b:=by
 apply Tq tH;intro x hx;apply Tr;unfold Ē;have GU:0<1+x:=by linarith[ha,hx.1]
 have mE:0<Ë 2:=Ϩ (by norm_num);have dB:Ë 2*(1+x)≠0:=Ϸ (a0 mE GU);exact dm.div (dm.mul (dm.add continuousAt_id)) dB
lemma fr{a b:ℝ}(ha:0≤a)(tH:a≤b)(hb:b≤1):∫⁻x in jP a b,bJ x∂volume=À ((Ë (1+b)-Ë (1+a))/Ë 2):=by
 have hint:fD Ē (jP a b) volume:=(intervalIntegrable_iff_integrableOn_Ioc_of_le tH).mp (jD ha tH);have ps:0≤ᵐ[volume.restrict (jP a b)]Ē:=by filter_upwards[đ aQ]with x hx;apply ci;exact⟨ha.trans_lt hx.1,hx.2.trans hb⟩
 unfold bJ;rw[←lC hint ps,←ύ tH,mB ha tH]
lemma jH(x:ℝ):Å (bn x)=À (Ű x):=by rw[Å,bj.measure_Iic dx];change À (Ű x-0)=À (Ű x);simp
lemma ξ:Å=volume.withDensity χ:=by
 rw[show volume.withDensity χ=(volume.restrict (jP (0:ℝ) 1)).withDensity bJ by exact Sz aQ bJ];apply vw;intro x;rw[jH,Ė _ nh,aZ nh];rcases Gd x 0 with hx|rfl|hx
 ·have lT:bn x∩jP (0:ℝ) 1=∅:=by ext y;simp only[Ő,s0,q7,dv,xK];intro hy;linarith
  rw[lT,BC,I9,b6 hx.le,uN]
 ·have lT:bn (0:ℝ)∩jP (0:ℝ) 1=∅:=by ext y;simp only[Ő,s0,q7,dv,xK];intro hy;exact(not_lt_of_ge hy.1) hy.2.1
  rw[lT,BC,I9,b6 (jv 0),uN]
 ·by_cases tt:x<1
  ·have lT:bn x∩jP (0:ℝ) 1=jP 0 x:=by
    ext y;simp only[Ő,s0,q7];constructor;·intro hy;exact⟨hy.2.1,hy.1⟩
    ·intro hy;exact⟨hy.2,hy.1,(hy.2.trans_lt tt).le⟩
   rw[lT,fr (a:=0) (b:=x) (by norm_num) hx.le tt.le];unfold Ű;rw[aB ⟨hx.le,tt.le⟩];simp
  ·have Mw:1≤x:=qY tt;have lT:bn x∩jP (0:ℝ) 1=jP 0 1:=by
    ext y;simp only[Ő,s0,q7];constructor;·exact fun hy↦hy.2
    ·intro hy;exact⟨hy.2.trans Mw,hy⟩
   rw[lT,fr (a:=0) (b:=1) (by norm_num) (by norm_num) (by norm_num),ep Mw];norm_num
lemma aW{x:ℝ}(hx:x∈jP (0:ℝ) 1):χ x=À (1/(Ë 2*(1+x))):=by simp[χ,bJ,Ē,hx]
lemma gr:χ*Ĳ=(jP (0:ℝ) 1).indicator 1:=by
 funext x;by_cases hx:x∈jP (0:ℝ) 1
 ·simp only[Fq,χ,Ă hx,bJ,Ĳ];rw[←ĕ (ci hx)];have sf:Ē x*ē x=1:=by unfold Ē ē;have X_:1+x≠0:=Ϸ (by linarith[hx.1]);field_simp[X_]
  rw[sf];simp
 ·simp[χ,hx]
lemma aS:Å.withDensity Ĳ=volume.restrict (jP (0:ℝ) 1):=by
 calc Å.withDensity Ĳ=(volume.withDensity χ).withDensity Ĳ:=by rw[ξ]
 _=volume.withDensity (χ*Ĳ):=by exact(Sx volume c' dO).symm
 _=volume.withDensity ((jP (0:ℝ) 1).indicator 1):=by rw[gr]
 _=volume.restrict (jP (0:ℝ) 1):=by exact Sy aQ
end A0
end
namespace A0
def Ã:Ŀ ℕ→ℝ→ℝ|[],x=>x|q::qs,x=>Á q (Ã qs x)
def κ:Ŀ ℕ→ℕ|[]=>0|[_]=>0|_::_::qs=>κ qs+1
lemma jj(qs:Ŀ ℕ):κ qs=qs.length/2:=by induction qs using EF with|nil=>simp[κ]|singleton q=>simp[κ]|cons_cons q r qs ih=>simp only[κ,ss,ih];omega
lemma iG(q:ℕ)(hq:0<q){x y:ℝ}(hx:0≤x)(hy:0≤y):|Á q x-Á q y|=|x-y|/(((q:ℝ)+x)*((q:ℝ)+y)):=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have Ld:0<(q:ℝ)+x:=Ϥ nW hx;have La:0<(q:ℝ)+y:=Ϥ nW hy;unfold Á;rw[show 1/((q:ℝ)+x)-1/((q:ℝ)+y)=(y-x)/(((q:ℝ)+x)*((q:ℝ)+y))by field_simp;ring,q0,Ϗ,bA Ld,bA La,nk]
lemma Œ(q:ℕ)(hq:0<q){x:ℝ}(hx:x∈Ï (0:ℝ) 1):Á q x∈Ï (0:ℝ) 1:=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have uS:(1:ℝ)≤q:=by exact_mod_cast hq
 unfold Á;constructor;·exact(BG.mpr (Ϥ nW hx.1)).le
 ·apply(rT (Ϥ nW hx.1)).2;exact uS.trans (eI hx.1)
lemma oD(q:ℕ)(hq:0<q){x y:ℝ}(hx:x∈Ï (0:ℝ) 1)(hy:y∈Ï (0:ℝ) 1):dist (Á q x) (Á q y)≤dist x y:=by
 rw[a1,a1,iG q hq hx.1 hy.1];have uS:(1:ℝ)≤q:=by exact_mod_cast hq
 have dB:1≤((q:ℝ)+x)*((q:ℝ)+y):=by nlinarith[hx.1,hy.1]
 exact BJ (ĥ _) dB
lemma lu(q r:ℕ)(hq:0<q)(hr:0<r){x y:ℝ}(hx:x∈Ï (0:ℝ) 1)(hy:y∈Ï (0:ℝ) 1):dist (Á q (Á r x)) (Á q (Á r y))≤(1/4:ℝ)*dist x y:=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have Yu:(0:ℝ)<r:=by exact_mod_cast hr
 have Uj:0<(q:ℝ)*((r:ℝ)+x)+1:=by nlinarith[hx.1]
 have Gv:0<(q:ℝ)*((r:ℝ)+y)+1:=by nlinarith[hy.1]
 rw[a1,a1];unfold Á;rw[show 1/((q:ℝ)+1/((r:ℝ)+x))-1/((q:ℝ)+1/((r:ℝ)+y))=(x-y)/(((q:ℝ)*((r:ℝ)+x)+1)*((q:ℝ)*((r:ℝ)+y)+1))by have Ld:(r:ℝ)+x≠0:=Ϸ (by nlinarith[hx.1]);have La:(r:ℝ)+y≠0:=Ϸ (by nlinarith[hy.1]);field_simp;ring,q0,Ϗ,bA Uj,bA Gv];have uS:(1:ℝ)≤q:=by exact_mod_cast hq
 have Li:(1:ℝ)≤r:=by exact_mod_cast hr
 have dB:4≤((q:ℝ)*((r:ℝ)+x)+1)*((q:ℝ)*((r:ℝ)+y)+1):=by
  have Yt:(1:ℝ)≤(r:ℝ)+x:=Li.trans (eI hx.1);have Ys:(1:ℝ)≤(r:ℝ)+y:=Li.trans (eI hy.1);have Q3:(2:ℝ)≤(q:ℝ)*((r:ℝ)+x)+1:=by have:=Bs uS Yt;linarith
  have Q2:(2:ℝ)≤(q:ℝ)*((r:ℝ)+y)+1:=by have:=Bs uS Ys;linarith
  nlinarith[ï (vs.mpr Q3) (vs.mpr Q2)]
 have ps:0≤|x-y|:=ĥ _;calc|x-y|/(((q:ℝ)*((r:ℝ)+x)+1)*((q:ℝ)*((r:ℝ)+y)+1))≤|x-y|/4:=Κ ps (by positivity) dB
 _=(1/4:ℝ)*|x-y|:=by ring
lemma cN{qs:Ŀ ℕ}(Ī:∀q∈qs,0<q){x:ℝ}(hx:x∈Ï (0:ℝ) 1):Ã qs x∈Ï (0:ℝ) 1:=by induction qs with|nil=>simpa[Ã]using hx|cons q qs ih=>simp only[Ã];apply Œ q (Ī q (by simp));apply ih;intro r hr;exact Ī r (by simp[hr])
lemma p5{qs:Ŀ ℕ}(Ī:∀q∈qs,0<q){x y:ℝ}(hx:x∈Ï (0:ℝ) 1)(hy:y∈Ï (0:ℝ) 1):dist (Ã qs x) (Ã qs y)≤(1/4:ℝ)^κ qs*dist x y:=by
 induction qs using EF generalizing x y with
 |nil=>simp[Ã,κ]
 |singleton q=>simpa[Ã,κ]using oD q (Ī q (by simp)) hx hy
 |cons_cons q r qs ih=>
  have hq:0<q:=Ī q (by simp);have hr:0<r:=Ī r (by simp);have aa:∀s∈qs,0<s:=by intro s hs;exact Ī s (by simp[hs])
  have Ya:=cN aa hx;have TN:=cN aa hy;calc dist (Ã (q::r::qs) x) (Ã (q::r::qs) y)≤(1/4:ℝ)*dist (Ã qs x) (Ã qs y):=by simpa only[Ã]using lu q r hq hr Ya TN
  _≤(1/4:ℝ)*((1/4:ℝ)^κ qs*dist x y):=Î (ih aa hx hy) (by positivity)
  _=(1/4:ℝ)^κ (q::r::qs)*dist x y:=by simp only[κ,xe];ring
lemma lt{qs:Ŀ ℕ}(Ī:∀q∈qs,0<q){x y:ℝ}(hx:x∈Ï (0:ℝ) 1)(hy:y∈Ï (0:ℝ) 1):dist (Ã qs x) (Ã qs y)≤(1/4:ℝ)^(qs.length/2)*dist x y:=by rw[←jj];exact p5 Ī hx hy
def ã(qs:Ŀ ℕ):ū ℝ:=Ã qs '' Ï (0:ℝ) 1
lemma iZ{qs:Ŀ ℕ}(Ī:∀q∈qs,0<q):ã qs⊆Ï (0:ℝ) 1:=by rintro z⟨x,hx,rfl⟩;exact cN Ī hx
lemma cq{qs:Ŀ ℕ}(Ī:∀q∈qs,0<q){u v:ℝ}(hu:u∈ã qs)(hv:v∈ã qs):dist u v≤(1/4:ℝ)^(qs.length/2):=by
 rcases hu with⟨x,hx,rfl⟩;rcases hv with⟨y,hy,rfl⟩;calc dist (Ã qs x) (Ã qs y)≤(1/4:ℝ)^(qs.length/2)*dist x y:=lt Ī hx hy
 _≤(1/4:ℝ)^(qs.length/2)*1:=by
  apply Î;·rw[a1];exact Wf.mpr ⟨by linarith[hx.2,hy.1],by linarith[hy.2,hx.1]⟩
  ·positivity
 _=(1/4:ℝ)^(qs.length/2):=ώ _
def Ä:Ŀ ℕ→ū ℝ|[]=>kL (0:ℝ) 1|q::qs=>ó q∩Þ⁻¹' Ä qs
lemma ķ(qs:Ŀ ℕ):Í (Ä qs):=by induction qs with|nil=>exact cB|cons q qs ih=>exact aQ.inter (ih.preimage a4)
lemma Ψ{qs:Ŀ ℕ}(Ī:∀q∈qs,0<q):Ä qs⊆ã qs:=by
 induction qs with
 |nil=>intro x hx;exact⟨x,⟨hx.1,hx.2.le⟩,by simp[Ã]⟩
 |cons q qs ih=>
  intro x hx;have hq:0<q:=Ī q (by simp);have aa:∀r∈qs,0<r:=by intro r hr;exact Ī r (by simp[hr])
  obtain⟨y,hy,TO⟩:=ih aa hx.2;refine⟨y,hy,?_⟩;change Á q (Ã qs y)=x;rw[TO];exact dD hq hx.1
lemma p1{qs:Ŀ ℕ}(Ī:∀q∈qs,0<q){x:ℝ}(hx:x∈Â (0:ℝ) 1):Ã qs x∈Â (0:ℝ) 1:=by
 induction qs with
 |nil=>simpa[Ã]using hx
 |cons q qs ih=>
  have hq:0<q:=Ī q (by simp);have aa:∀r∈qs,0<r:=by intro r hr;exact Ī r (by simp[hr])
  have hy:=ih aa;have nW:(0:ℝ)<q:=by exact_mod_cast hq
  have uS:(1:ℝ)≤q:=by exact_mod_cast hq
  change 0<1/((q:ℝ)+Ã qs x)∧1/((q:ℝ)+Ã qs x)<1;constructor;·exact BG.mpr (by linarith[hy.1])
  ·apply(div_lt_one (by linarith[hy.1])).2;linarith[hy.1,uS]
lemma ş{qs rs:Ŀ ℕ}(cM:qs.length=rs.length)(Hg:∀q∈qs,0<q)(Hd:∀r∈rs,0<r)(yt:qs≠rs):gZ (Ä qs) (Ä rs):=by
 induction qs generalizing rs with
 |nil=>cases rs with|nil=>exact(yt rfl).elim|cons r rs=>simp at cM
 |cons q qs ih=>
  cases rs with
  |nil=>simp at cM
  |cons r rs=>
   simp only[ss,Nat.succ.injEq]at cM;by_cases Yv:q=r
   ·subst r;have JV:qs≠rs:=by intro h;exact yt (by simp[h])
    have aa:=ih cM (fun s hs↦Hg s (by simp[hs])) (fun s hs↦Hd s (by simp[hs])) JV;rw[ϳ];intro x SN SM;exact(ϳ.mp aa SN.2) SM.2
   ·rw[ϳ];intro x SN SM;have MS:=Ρ q (Hg q (by simp)) SN.1;have Zq:=(ÿ MS q (Hg q (by simp))).2 SN.1;have UX:=Ρ r (Hd r (by simp)) SM.1;have Zp:=(ÿ UX r (Hd r (by simp))).2 SM.1;have ba:(q:ℤ)=(r:ℤ):=Zq.symm.trans Zp;exact Yv (by exact_mod_cast ba)
end A0
def CP(α:ℝ):ℕ→ℝ|0=>0|(j+1)=>(ô α j:ℝ)/(ô α (j+1):ℝ)
def fl(α:ℝ):ℕ→Ŀ ℕ|0=>[]|(j+1)=>Ú α j::fl α j
lemma yD(α:ℝ)(j:ℕ):(fl α j).length=j:=by induction j with|zero=>rfl|succ j ih=>simp[fl,ih]
lemma BY{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):∀q∈fl α j,0<q:=by
 induction j with
 |zero=>simp[fl]
 |succ j ih=>
  intro q hq;simp only[fl,List.mem_cons]at hq;rcases hq with h|h;·exact h▸Ŭ š ö j
  ·exact ih q h
lemma w9{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α):∀j:ℕ,0<ô α j∧0<ô α (j+1):=by intro j;induction j with|zero=>refine⟨by norm_num[ô],?_⟩;have h:ô α 1=Ú α 0:=rfl;rw[h];exact Ŭ š ö 0|succ j ih=>refine⟨ih.2,?_⟩;have h:ô α (j+1+1)=Ú α (j+1)*ô α (j+1)+ô α j:=rfl;rw[h];exact Ł ih.1 (oS _ _)
lemma rL{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):0<ô α j:=(w9 š ö j).1
lemma Ga{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):CP α (j+1)=A0.Á (Ú α j) (CP α j):=by
 cases j with
 |zero=>have h0:ô α 0=1:=rfl;have h1:ô α 1=Ú α 0:=rfl;simp[CP,A0.Á,h0,h1]
 |succ j=>
  have h:ô α (j+1+1)=Ú α (j+1)*ô α (j+1)+ô α j:=rfl;have hA:(0:ℝ)<(ô α (j+1):ℝ):=by exact_mod_cast rL š ö (j+1)
  have hC:(0:ℝ)<(ô α (j+1+1):ℝ):=by exact_mod_cast rL š ö (j+1+1)
  rw[h]at hC;push_cast at hC;simp only[CP,A0.Á,h,c9,Nat.cast_mul];have zP:(Ú α (j+1):ℝ)+(ô α j:ℝ)/(ô α (j+1):ℝ)=((Ú α (j+1):ℝ)*(ô α (j+1):ℝ)+(ô α j:ℝ))/(ô α (j+1):ℝ):=by field_simp
  rw[zP,one_div_div]
lemma p9{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):CP α j=A0.Ã (fl α j) 0:=by induction j with|zero=>simp[CP,fl,A0.Ã]|succ j ih=>rw[Ga š ö j,ih];simp[fl,A0.Ã]
lemma kB(u:Ŀ ℕ)(q:ℕ)(x:ℝ):A0.Ã (u++[q]) x=A0.Ã u (A0.Á q x):=by induction u with|nil=>simp[A0.Ã]|cons p u ih=>simp[A0.Ã,ih]
lemma oB{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):A0.Ã (fl α j).reverse (È α j)=α:=by
 induction j with
 |zero=>simp[fl,A0.Ã]
 |succ j ih=>
  have aI:A0.Á (Ú α j) (È α (j+1))=È α j:=by have h:=dW š ö j;rw[A0.Á,←h,kH,gD]
  have Ue:(fl α (j+1)).reverse=(fl α j).reverse++[Ú α j]:=by simp[fl]
  rw[Ue,kB,aI,ih]
lemma my{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):α∈A0.ã (fl α j).reverse:=by refine⟨È α j,?_,oB š ö j⟩;have h:=Ċ š ö j;exact⟨h.1.le,h.2.le⟩
lemma pF(P:ℝ→Prop):volume {α:ℝ|α∈Â (0:ℝ) 1∧P α}≠⊤:=by refine ϕ ?_ (Ğ (fun x hx=>hx.1));simp[Ŷ]
def cy(t δ:ℝ)(n:ℕ):ū (Ŀ ℕ):={w|w.length=n∧(∀q∈w,0<q)∧|A0.Ã w.reverse 0-t|<δ}
lemma rD{t δ:ℝ}{n:ℕ}{w:Ŀ ℕ}(hw:w∈cy t δ n):A0.Ä w.reverse⊆Ï (t-δ-(1/4:ℝ)^(n/2)) (t+δ+(1/4:ℝ)^(n/2)):=by
 obtain⟨cM,Ī,Cp⟩:=hw;have Cn:∀q∈w.reverse,0<q:=fun q hq=>Ī q (mQ.mp hq);intro x hx;have Yc:x∈A0.ã w.reverse:=A0.Ψ Cn hx;have Q6:A0.Ã w.reverse 0∈A0.ã w.reverse:=⟨0,by norm_num,rfl⟩;have tB:=A0.cq Cn Yc Q6;rw[a1]at tB;have QB:w.reverse.length=n:=by rw[oT];exact cM
 rw[QB]at tB;obtain⟨h1,h2⟩:=az.mp tB;obtain⟨h3,h4⟩:=Ez.mp Cp;exact⟨by linarith,by linarith⟩
def zJ:Ŀ ℕ→ℤ×ℤ×ℤ×ℤ|[]=>(1,0,0,1)|q::w=>((zJ w).2.2.1,(zJ w).2.2.2,(q:ℤ)*(zJ w).2.2.1+(zJ w).1,(q:ℤ)*(zJ w).2.2.2+(zJ w).2.1)
def qA(w:Ŀ ℕ):ℤ:=(zJ w).1
def qB(w:Ŀ ℕ):ℤ:=(zJ w).2.1
def qC(w:Ŀ ℕ):ℤ:=(zJ w).2.2.1
def qD(w:Ŀ ℕ):ℤ:=(zJ w).2.2.2
@[simp]lemma Mc:qA []=1:=rfl
@[simp]lemma Mb:qB []=0:=rfl
@[simp]lemma Ma:qC []=0:=rfl
@[simp]lemma L':qD []=1:=rfl
@[simp]lemma t3(q:ℕ)(w:Ŀ ℕ):qA (q::w)=qC w:=rfl
@[simp]lemma nJ(q:ℕ)(w:Ŀ ℕ):qB (q::w)=qD w:=rfl
@[simp]lemma nI(q:ℕ)(w:Ŀ ℕ):qC (q::w)=(q:ℤ)*qC w+qA w:=rfl
@[simp]lemma kT(q:ℕ)(w:Ŀ ℕ):qD (q::w)=(q:ℤ)*qD w+qB w:=rfl
lemma a_{w:Ŀ ℕ}(Ī:∀q∈w,0<q):0≤qA w∧0≤qB w∧0≤qC w∧0<qD w∧qB w≤qD w:=by
 induction w with
 |nil=>norm_num
 |cons q w ih=>
  have hq:0<q:=Ī q (by simp);have aa:∀p∈w,0<p:=fun p hp=>Ī p (by simp[hp]);obtain⟨hA,hB,hC,hD,VZ⟩:=ih aa;have DM:(1:ℤ)≤(q:ℤ):=by exact_mod_cast hq
  refine⟨by simpa using hC,by simpa using hD.le,?_,?_,?_⟩<;>simp only[nJ,nI,kT]<;>nlinarith
lemma BZ(w:Ŀ ℕ):qA w*qD w-qB w*qC w=(-1)^w.length:=by induction w with|nil=>norm_num|cons q w ih=>simp only[t3,nJ,nI,kT,ss,xe];rw[←ih];ring
lemma sy(w:Ŀ ℕ)(q:ℕ):qA (w++[q])=qB w∧qB (w++[q])=qA w+(q:ℤ)*qB w∧qC (w++[q])=qD w∧qD (w++[q])=qC w+(q:ℤ)*qD w:=by
 induction w with
 |nil=>refine⟨by simp,by simp,by simp,by simp⟩
 |cons p u ih=>
  obtain⟨h1,h2,h3,h4⟩:=ih;rw[Jw];refine⟨?_,?_,?_,?_⟩;·rw[t3,nJ,h3]
  ·rw[nJ,t3,nJ,h4]
  ·rw[nI,kT,h3,h1]
  ·rw[kT,nI,kT,h4,h2];ring
lemma AG(w:Ŀ ℕ):qA w.reverse=qA w∧qB w.reverse=qC w∧qC w.reverse=qB w∧qD w.reverse=qD w:=by
 induction w with
 |nil=>simp
 |cons q u ih=>
  obtain⟨h1,h2,h3,h4⟩:=ih;obtain⟨g1,g2,g3,g4⟩:=sy u.reverse q;rw[List.reverse_cons];refine⟨?_,?_,?_,?_⟩;·rw[g1,h2,t3]
  ·rw[g2,h1,h2,nI];ring
  ·rw[g3,h4,nJ]
  ·rw[g4,h3,h4,kT];ring
lemma cO{w:Ŀ ℕ}(Ī:∀q∈w,0<q){x:ℝ}(hx:0≤x):A0.Ã w x=((qA w:ℝ)*x+(qB w:ℝ))/((qC w:ℝ)*x+(qD w:ℝ)):=by
 induction w with
 |nil=>simp[A0.Ã]
 |cons q w ih=>
  have hq:0<q:=Ī q (by simp);have aa:∀p∈w,0<p:=fun p hp=>Ī p (by simp[hp]);obtain⟨hA,hB,hC,hD,_⟩:=a_ aa;have IQ:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
  have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
  have dB:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith
  have aI:A0.Ã (q::w) x=A0.Á q (A0.Ã w x):=rfl;rw[aI,A0.Á,ih aa];have se:((q:ℝ)+((qA w:ℝ)*x+(qB w:ℝ))/((qC w:ℝ)*x+(qD w:ℝ)))=(((q:ℝ)*(qC w:ℝ)+(qA w:ℝ))*x+((q:ℝ)*(qD w:ℝ)+(qB w:ℝ)))/((qC w:ℝ)*x+(qD w:ℝ)):=by field_simp;ring
  rw[se,one_div_div,t3,nJ,nI,kT];push_cast;ring
lemma bb{w:Ŀ ℕ}(Ī:∀q∈w,0<q){x y:ℝ}(hx:0≤x)(hy:0≤y):|A0.Ã w x-A0.Ã w y|=|x-y|/(((qC w:ℝ)*x+(qD w:ℝ))*((qC w:ℝ)*y+(qD w:ℝ))):=by
 obtain⟨hA,hB,hC,hD,_⟩:=a_ Ī;have IQ:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have Kt:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith
 have W5:(0:ℝ)<(qC w:ℝ)*y+(qD w:ℝ):=by nlinarith
 rw[cO Ī hx,cO Ī hy];have rB:((qA w:ℝ)*x+(qB w:ℝ))/((qC w:ℝ)*x+(qD w:ℝ))-((qA w:ℝ)*y+(qB w:ℝ))/((qC w:ℝ)*y+(qD w:ℝ))=((qA w:ℝ)*(qD w:ℝ)-(qB w:ℝ)*(qC w:ℝ))*(x-y)/(((qC w:ℝ)*x+(qD w:ℝ))*((qC w:ℝ)*y+(qD w:ℝ))):=by field_simp;ring
 have NJ:|((qA w:ℝ)*(qD w:ℝ)-(qB w:ℝ)*(qC w:ℝ))|=1:=by
  have h:=BZ w;have ba:((qA w:ℝ)*(qD w:ℝ)-(qB w:ℝ)*(qC w:ℝ))=((((-1:ℤ))^w.length:ℤ):ℝ):=by rw[←h];push_cast;ring
  rw[ba];push_cast;simp[Pe]
 rw[rB,q0,Ϗ,bA (a0 Kt W5),NJ,bY]
lemma fP{w:Ŀ ℕ}(Ī:∀q∈w,0<q):Ae (A0.Ã w) (Ï (0:ℝ) 1):=by induction w with|nil=>exact continuousOn_id (s:=Ï (0:ℝ) 1)|cons q w ih=>have hq:0<q:=Ī q (by simp);have aa:∀p∈w,0<p:=fun p hp=>Ī p (by simp[hp]);have EY:MapsTo (A0.Ã w) (Ï (0:ℝ) 1) (Ï (0:ℝ) 1):=fun x hx=>A0.cN aa hx;exact(A0.lv q hq).comp (ih aa) EY
lemma i9{w:Ŀ ℕ}(Ī:∀q∈w,0<q):A0.Ã w '' Â (0:ℝ) 1⊆A0.Ä w:=by induction w with|nil=>rintro z⟨y,hy,rfl⟩;exact⟨hy.1.le,hy.2⟩|cons q w ih=>have hq:0<q:=Ī q (by simp);have aa:∀p∈w,0<p:=fun p hp=>Ī p (by simp[hp]);rintro z⟨y,hy,rfl⟩;have Wr:A0.Ã w y∈Â (0:ℝ) 1:=A0.p1 aa hy;have R2:A0.Ã w y∈kL (0:ℝ) 1:=⟨Wr.1.le,Wr.2⟩;refine⟨A0.Ţ R2 q hq,?_⟩;show A0.Þ (A0.Á q (A0.Ã w y))∈A0.Ä w;rw[A0.hV R2 q hq];exact ih aa ⟨y,hy,rfl⟩
lemma fH{v:Ŀ ℕ}(Ī:∀q∈v,0<q):À |A0.Ã v (1/4)-A0.Ã v (3/4)|≤volume (A0.Ä v):=by
 have Ic:Wk (A0.Ã v '' Â (0:ℝ) 1):=isPreconnected_Ioo.image _ ((fP Ī).mono Ś);have h14:A0.Ã v (1/4)∈A0.Ã v '' Â (0:ℝ) 1:=⟨1/4,by norm_num,rfl⟩;have h34:A0.Ã v (3/4)∈A0.Ã v '' Â (0:ℝ) 1:=⟨3/4,by norm_num,rfl⟩;have ds:jt (A0.Ã v (1/4)) (A0.Ã v (3/4))⊆A0.Ã v '' Â (0:ℝ) 1:=Ic.ordConnected.uIcc_subset h14 h34;calc À |A0.Ã v (1/4)-A0.Ã v (3/4)|=volume (jt (A0.Ã v (1/4)) (A0.Ã v (3/4))):=by rw[Real.volume_interval,nk]
 _≤volume (A0.Ã v '' Â (0:ℝ) 1):=Ğ ds
 _≤volume (A0.Ä v):=Ğ (i9 Ī)
lemma lj{w:Ŀ ℕ}(Ī:∀q∈w,0<q):volume (A0.ã w)≤À (2/((qD w:ℝ)*(qD w:ℝ))):=by
 obtain⟨hA,hB,hC,hD,VZ⟩:=a_ Ī;have IQ:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have ds:A0.ã w⊆Ï (A0.Ã w 0-1/((qD w:ℝ)*(qD w:ℝ))) (A0.Ã w 0+1/((qD w:ℝ)*(qD w:ℝ))):=by
  rintro z⟨x,hx,rfl⟩;have hd:=bb Ī hx.1 (jv (0:ℝ));rw[c8,Ć hx.1]at hd;have Rd:((qC w:ℝ)*x+(qD w:ℝ))*((qC w:ℝ)*0+(qD w:ℝ))=((qC w:ℝ)*x+(qD w:ℝ))*(qD w:ℝ):=by ring
  rw[Rd]at hd;have vf:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith[ï IQ hx.1]
  have Qk:(0:ℝ)<((qC w:ℝ)*x+(qD w:ℝ))*(qD w:ℝ):=a0 vf zw;have lq:x/(((qC w:ℝ)*x+(qD w:ℝ))*(qD w:ℝ))≤1/((qD w:ℝ)*(qD w:ℝ)):=by rw[bD Qk (by positivity)];nlinarith[ï (ï IQ hx.1) zw.le,ï (ï zw.le zw.le) (vs.mpr hx.2)]
  have xZ:|A0.Ã w x-A0.Ã w 0|≤1/((qD w:ℝ)*(qD w:ℝ)):=by rw[hd];exact lq
  obtain⟨u1,u2⟩:=az.mp xZ;exact⟨by linarith,by linarith⟩
 calc volume (A0.ã w)≤volume (Ï (A0.Ã w 0-1/((qD w:ℝ)*(qD w:ℝ))) (A0.Ã w 0+1/((qD w:ℝ)*(qD w:ℝ)))):=Ğ ds
 _=À (2/((qD w:ℝ)*(qD w:ℝ))):=by rw[tX];congr 1;ring
lemma eB{w:Ŀ ℕ}(Ī:∀q∈w,0<q):volume (A0.ã w)≤16*volume (A0.Ä w.reverse):=by
 have Cn:∀q∈w.reverse,0<q:=fun q hq=>Ī q (mQ.mp hq);obtain⟨hA,hB,hC,hD,VZ⟩:=a_ Ī;obtain⟨r1,r2,r3,r4⟩:=AG w;have Xm:(0:ℝ)≤(qB w:ℝ):=by exact_mod_cast hB
 have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have hBDR:(qB w:ℝ)≤(qD w:ℝ):=by exact_mod_cast VZ
 have Nx:|A0.Ã w.reverse (1/4)-A0.Ã w.reverse (3/4)|=(1/2)/(((qB w:ℝ)*(1/4)+(qD w:ℝ))*((qB w:ℝ)*(3/4)+(qD w:ℝ))):=by rw[bb Cn (by norm_num) (by norm_num),r3,r4];norm_num
 have RB:(0:ℝ)<((qB w:ℝ)*(1/4)+(qD w:ℝ))*((qB w:ℝ)*(3/4)+(qD w:ℝ)):=by nlinarith
 have rB:2/((qD w:ℝ)*(qD w:ℝ))≤16*|A0.Ã w.reverse (1/4)-A0.Ã w.reverse (3/4)|:=by rw[Nx,show(16:ℝ)*((1/2)/(((qB w:ℝ)*(1/4)+(qD w:ℝ))*((qB w:ℝ)*(3/4)+(qD w:ℝ))))=8/(((qB w:ℝ)*(1/4)+(qD w:ℝ))*((qB w:ℝ)*(3/4)+(qD w:ℝ)))from by ring,bD (by positivity) RB];nlinarith[ϋ ((qD w:ℝ)-(qB w:ℝ))]
 calc volume (A0.ã w)≤À (2/((qD w:ℝ)*(qD w:ℝ))):=lj Ī
 _≤À (16*|A0.Ã w.reverse (1/4)-A0.Ã w.reverse (3/4)|):=ģ rB
 _=16*À |A0.Ã w.reverse (1/4)-A0.Ã w.reverse (3/4)|:=by rw[ĕ (by norm_num)];norm_num
 _≤16*volume (A0.Ä w.reverse):=Bt (fH Cn) 16
lemma kG:∃C c:ℝ,0<C∧0<c∧∀(t:ℝ)(k:ℕ)(δ:ℝ),0<δ→(volume {α:ℝ|α∈Â (0:ℝ) 1∧|(ô α k:ℝ)-t*(ô α (k+1):ℝ)|<δ*(ô α (k+1):ℝ)}).toReal≤C*(δ+Real.exp (-c*((k:ℝ)+1))):=by
 refine⟨64,Ë 2,by norm_num,Ϩ (by norm_num),?_⟩;intro t k δ ts;have Xn:(cy t δ (k+1)).Countable:=nm _;have N9:volume {x:ℝ|¬Ð x}=0:=by
  have fY:{x:ℝ|¬Ð x}=bt ((↑):ℚ→ℝ):=by ext x;simp[Ð]
  rw[fY];exact(Ι _).measure_zero _
 have y2:{α:ℝ|α∈Â (0:ℝ) 1∧|(ô α k:ℝ)-t*(ô α (k+1):ℝ)|<δ*(ô α (k+1):ℝ)}⊆(⋃w∈cy t δ (k+1),A0.ã w)∪{x:ℝ|¬Ð x}:=by
  rintro α⟨š,QQ⟩;by_cases ö:Ð α
  ·left;have hQ:(0:ℝ)<(ô α (k+1):ℝ):=by exact_mod_cast rL š ö (k+1)
   have hY:|CP α (k+1)-t|<δ:=by
    have ZU:CP α (k+1)=(ô α k:ℝ)/(ô α (k+1):ℝ):=rfl;have se:(ô α k:ℝ)/(ô α (k+1):ℝ)-t=((ô α k:ℝ)-t*(ô α (k+1):ℝ))/(ô α (k+1):ℝ):=by field_simp
    rw[ZU,se,q0,bA hQ,ϖ hQ];exact QQ
   refine L1 (show(fl α (k+1)).reverse∈cy t δ (k+1)from ?_) (my š ö (k+1));refine⟨by rw[oT,yD],?_,?_⟩;·intro q hq;exact BY š ö (k+1) q (mQ.mp hq)
   ·rw[List.reverse_reverse,←p9 š ö];exact hY
  ·right;exact ö
 have MK:volume {α:ℝ|α∈Â (0:ℝ) 1∧|(ô α k:ℝ)-t*(ô α (k+1):ℝ)|<δ*(ô α (k+1):ℝ)}≤∑' w:cy t δ (k+1),volume (A0.ã (w:Ŀ ℕ)):=by
  calc volume {α:ℝ|α∈Â (0:ℝ) 1∧|(ô α k:ℝ)-t*(ô α (k+1):ℝ)|<δ*(ô α (k+1):ℝ)}≤volume ((⋃w∈cy t δ (k+1),A0.ã w)∪{x:ℝ|¬Ð x}):=Ğ y2
  _≤volume (⋃w∈cy t δ (k+1),A0.ã w)+volume {x:ℝ|¬Ð x}:=e6 _ _
  _=volume (⋃w∈cy t δ (k+1),A0.ã w):=by rw[N9,dI]
  _≤∑' w:cy t δ (k+1),volume (A0.ã (w:Ŀ ℕ)):=by exact measure_biUnion_le _ Xn _
 have MJ:∑' w:cy t δ (k+1),volume (A0.ã (w:Ŀ ℕ))≤∑' w:cy t δ (k+1),16*volume (A0.Ä (w:Ŀ ℕ).reverse):=C' (fun w=>eB w.2.2.1);have pv:(cy t δ (k+1)).PairwiseDisjoint (fun w:Ŀ ℕ=>A0.Ä w.reverse):=by
  intro w1 h1 w2 h2 yt;refine A0.ş ?_ ?_ ?_ ?_;·rw[oT,oT,h1.1,h2.1]
  ·intro q hq;exact h1.2.1 q (mQ.mp hq)
  ·intro q hq;exact h2.2.1 q (mQ.mp hq)
  ·intro h;exact yt (by simpa using a8 Do h)
 have MI:∑' w:cy t δ (k+1),16*volume (A0.Ä (w:Ŀ ℕ).reverse)=16*volume (⋃w∈cy t δ (k+1),A0.Ä (Do w)):=by rw[BU];congr 1;exact(measure_biUnion Xn pv (fun w _=>A0.ķ _)).symm
 have JL:(⋃w∈cy t δ (k+1),A0.Ä (Do w))⊆Ï (t-δ-(1/4:ℝ)^((k+1)/2)) (t+δ+(1/4:ℝ)^((k+1)/2)):=by refine Gi ?_;intro w hw;exact rD hw
 have Og:volume (Ï (t-δ-(1/4:ℝ)^((k+1)/2)) (t+δ+(1/4:ℝ)^((k+1)/2)))=À (2*δ+2*(1/4:ℝ)^((k+1)/2)):=by rw[tX];congr 1;ring
 have y3:volume {α:ℝ|α∈Â (0:ℝ) 1∧|(ô α k:ℝ)-t*(ô α (k+1):ℝ)|<δ*(ô α (k+1):ℝ)}≤16*À (2*δ+2*(1/4:ℝ)^((k+1)/2)):=by refine MK.trans (MJ.trans ?_);rw[MI,←Og];exact Bt (Ğ JL) 16
 have ys:(volume {α:ℝ|α∈Â (0:ℝ) 1∧|(ô α k:ℝ)-t*(ô α (k+1):ℝ)|<δ*(ô α (k+1):ℝ)}).toReal≤16*(2*δ+2*(1/4:ℝ)^((k+1)/2)):=by
  have yt:(16:ℝ≥0∞)*À (2*δ+2*(1/4:ℝ)^((k+1)/2))≠⊤:=by simp[ENNReal.mul_eq_top]
  have:=Ϡ yt y3;rwa[ENNReal.toReal_mul,Ņ (by positivity),mN]at this
 have A_:Real.exp (-Ë 2*((k:ℝ)+1))=(1/2:ℝ)^(k+1):=by rw[←q2 (1/2:ℝ) (k+1),Real.rpow_def_of_pos (by norm_num)];congr 1;rw[kH,Real.log_inv];push_cast;ring
 have YW:k≤2*((k+1)/2):=by omega
 have Hm:(1/4:ℝ)^((k+1)/2)=(1/2:ℝ)^(2*((k+1)/2)):=by rw[pow_mul];norm_num
 have v5:(1/2:ℝ)^(2*((k+1)/2))≤(1/2:ℝ)^k:=by exact pc (by norm_num) (by norm_num) YW
 have xx:(1/2:ℝ)^(k+1)=(1/2:ℝ)^k*(1/2):=by rw[xe]
 rw[A_,xx];rw[Hm]at ys;linarith[ys,v5,ts]
lemma mU:∃C c:ℝ,0<c∧∀r s:ℤ,(r,s)≠(0,0)→∀j:ℕ,1≤j→∀η:ℝ,0<η→η<1/2→(MeasureTheory.volume {α:ℝ|α∈Â (0:ℝ) 1∧|(s:ℝ)*ô α j-(r:ℝ)*ô α (j-1)|<η*ô α j}).toReal≤C*(η+Real.exp (-c*j)):=by
 obtain⟨C,c,hC,hc,v6⟩:=kG;refine⟨C,c,hc,?_⟩;intro r s Gu j hj η Ai vY;obtain⟨k,rfl⟩:∃k,j=k+1:=⟨j-1,by omega⟩;simp only[Nat.add_sub_cancel];have ba:((k+1:ℕ):ℝ)=(k:ℝ)+1:=by push_cast;ring
 by_cases hr:r=0
 ·subst hr;have hs:s≠0:=by intro h;exact Gu (by simp[h])
  have vg:{α:ℝ|α∈Â (0:ℝ) 1∧|(s:ℝ)*ô α (k+1)-((0:ℤ):ℝ)*ô α k|<η*ô α (k+1)}=∅:=by
   rw[zm];rintro α⟨-,h⟩;rw[r5,zero_mul,c8,Ϗ,Ć (by positivity:(0:ℝ)≤(ô α (k+1):ℝ))]at h;have OX:(1:ℝ)≤|(s:ℝ)|:=by
    have:(1:ℤ)≤|s|:=l5 (by omega);calc(1:ℝ)=((1:ℤ):ℝ):=by norm_num
    _≤((|s|:ℤ):ℝ):=by exact_mod_cast this
    _=|(s:ℝ)|:=by push_cast;ring
   have hQ:(0:ℝ)≤(ô α (k+1):ℝ):=by positivity
   nlinarith
  rw[vg];simp only[yw,Dr];positivity
 ·have Yu:((r:ℝ))≠0:=sP.mpr hr;have Z8:(1:ℝ)≤|(r:ℝ)|:=by
   have:(1:ℤ)≤|r|:=l5 (by omega);calc(1:ℝ)=((1:ℤ):ℝ):=by norm_num
   _≤((|r|:ℤ):ℝ):=by exact_mod_cast this
   _=|(r:ℝ)|:=by push_cast;ring
  have ds:{α:ℝ|α∈Â (0:ℝ) 1∧|(s:ℝ)*ô α (k+1)-(r:ℝ)*ô α k|<η*ô α (k+1)}⊆{α:ℝ|α∈Â (0:ℝ) 1∧|(ô α k:ℝ)-((s:ℝ)/(r:ℝ))*(ô α (k+1):ℝ)|<η*(ô α (k+1):ℝ)}:=by
   rintro α⟨š,h⟩;refine⟨š,?_⟩;set Q:ℝ:=(ô α (k+1):ℝ)with Ix;set P:ℝ:=(ô α k:ℝ)with Fg;have hQ:(0:ℝ)≤Q:=by rw[Ix];positivity
   have jE:(s:ℝ)*Q-(r:ℝ)*P=-((r:ℝ)*(P-((s:ℝ)/(r:ℝ))*Q)):=by field_simp;ring
   rw[jE,sZ,Ϗ]at h;have hX:(0:ℝ)≤|P-((s:ℝ)/(r:ℝ))*Q|:=ĥ _;nlinarith
  calc(volume {α:ℝ|α∈Â (0:ℝ) 1∧|(s:ℝ)*ô α (k+1)-(r:ℝ)*ô α k|<η*ô α (k+1)}).toReal≤(volume {α:ℝ|α∈Â (0:ℝ) 1∧|(ô α k:ℝ)-((s:ℝ)/(r:ℝ))*(ô α (k+1):ℝ)|<η*(ô α (k+1):ℝ)}).toReal:=Ϡ (pF _) (Ğ ds)
  _≤C*(η+Real.exp (-c*((k:ℝ)+1))):=v6 _ _ _ Ai
  _=C*(η+Real.exp (-c*((k+1:ℕ):ℝ))):=by rw[ba]
def Ď(n:ℕ):ℝ:=Ë (n:ℝ)
def ĉ(n:ℕ):ℝ:=(Ď n)^(3/4:ℝ)
def è(t:ℝ):ℂ:=Complex.exp (2*(Ż:ℂ)*bN*(t:ℂ))
def ì:ℝ:=Ż^2/(12*Ë 2)
def ϭ(n:ℕ):ℕ:=⌊Ď n/ì⌋₊
def ω(n:ℕ):aK ℕ:=(õ (ϭ n+1)).filter (fun j=>200*ĉ n≤(j:ℝ)∧(j:ℝ)≤(ϭ n:ℝ)-200*ĉ n)
def ê(R:ℕ)(α:ℝ)(j:ℕ):Ľ (2*R)→ℕ:=fun t=>Ú α (j+(t:ℕ)-R)
def li(α:ℝ)(j:ℕ)(r s:ℤ):ℤ:=s*(ô α j:ℤ)-r*(ô α (j-1):ℤ)
structure Ñ(R K:ℕ)where
 coeff:(Ľ (2*R)→ℕ)→ℤ→ℤ→ℂ
 aA:aK (Ľ (2*R)→ℕ)
 coeff_support:∀w r s,w∉aA→coeff w r s=0
 d4:∀w r s,K<r.natAbs+s.natAbs→coeff w r s=0
def Ñ.at{R K:ℕ}(U:Ñ R K)(α:ℝ)(n j:ℕ):ℂ:=∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),U.coeff (ê R α j) r s*è ((r:ℝ)*ù α n j+(s:ℝ)*į α n j)
def Ô:æ ((ℝ×ℝ)×ℝ×ℝ):=(volume.restrict ((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1))).withDensity (fun z=>À (1/(Ë 2*(1+z.1.1*z.1.2)^2)))
def Ø(R:ℕ)(p:ℝ×ℝ):Ľ (2*R)→ℕ:=fun t=>if(t:ℕ)<R then Ú p.2 (R-1-(t:ℕ))else Ú p.1 ((t:ℕ)-R)
def Ñ.eval{R K:ℕ}(U:Ñ R K)(z:(ℝ×ℝ)×ℝ×ℝ):ℂ:=∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),U.coeff (Ø R z.1) r s*è ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2)
def Ñ.aF{R K:ℕ}(U:Ñ R K):ℂ:=∫z,U.eval z∂Ô
lemma lN{c u v:ℤ}(hc:1≤c)(h:0≤u*v):|v|+|u|≤|c*v+u|:=by
 rcases uK 0 v with hv|hv
 ·rcases uK 0 u with hu|hu;·have U1:0≤c*v:=ï (by linarith) hv;rw[Ć hv,Ć hu,Ć (by linarith)];nlinarith[ï (by linarith:(0:ℤ)≤c-1) hv]
  ·have Je:v=0:=by
    rcases hv.lt_or_eq with h'|h';·exfalso;nlinarith
    ·exact h'.symm
   rw[Je];simp
 ·rcases uK 0 u with hu|hu
  ·have G2:u=0:=by
    rcases hu.lt_or_eq with h'|h';·exfalso;nlinarith
    ·exact h'.symm
   rw[G2,dI,We,dI,Ϗ,Ć (by linarith:(0:ℤ)≤c)];nlinarith[ĥ v]
  ·have U_:(0:ℤ)≤c-1:=by linarith
   have PP:(0:ℤ)≤-v:=by linarith
   have U1:c*v≤v:=by nlinarith[ï U_ PP]
   rw[Gg hv.le,Gg hu.le,Gg (by linarith)];linarith
lemma mA:∃C:ℝ,0<C∧∀(m:ℕ)(a:ℕ→ℕ)(z:ℕ→ℤ)(K:ℝ),(∀i,1≤a i)→(∃i≤ m+1,z i≠0)→(∀i< m,z (i+2)=(a (i+1):ℤ)*z (i+1)+z i)→|(z 0:ℝ)|≤K→|(z 1:ℝ)|≤K→|(z m:ℝ)|≤K→|(z (m+1):ℝ)|≤K→(m:ℝ)≤C*Ë (2*K):=by
 classical
  have S0:(0:ℝ)<Ë 2:=Ϩ (by norm_num);refine⟨7/Ë 2,qZ (by norm_num) S0,?_⟩;intro m a z K ha Up xX h0 h1 hm xw;have KH:∀i,(0:ℤ)≤(a i:ℤ):=fun i=>Int.natCast_nonneg _;have Fe:∀i,(1:ℤ)≤(a i:ℤ):=fun i=>by exact_mod_cast ha i
  have v2:∀i,i≤ m→¬(z i=0∧z (i+1)=0):=by
   have kj:¬(z 0=0∧z 1=0):=by
    rintro⟨e0,e1⟩;have fL:∀i,i≤ m→z i=0∧z (i+1)=0:=by intro i;induction i with|zero=>intro _;exact⟨e0,e1⟩|succ i ih=>intro hi;obtain⟨u,v⟩:=ih (by omega);refine⟨v,?_⟩;have h2:=xX i (by omega);rw[show i+1+1=i+2 by omega,h2,u,v];ring
    obtain⟨i,hi,Mr⟩:=Up;rcases Nat.lt_or_ge i (m+1)with h|h;·exact Mr (fL i (by omega)).1
    ·have UI:i=m+1:=by omega
     subst UI;exact Mr (fL m gU).2
   intro i;induction i with
   |zero=>intro _;exact kj
   |succ i ih=>
    intro hi nY;obtain⟨e1,e2⟩:=nY;rw[show i+1+1=i+2 by omega]at e2;have h2:=xX i (by omega);rw[e2,e1]at h2;have Mr:z i=0:=by linarith
    exact ih (by omega) ⟨Mr,e1⟩
  have RK:∀i,i≤ m→(1:ℤ)≤|z i|+|z (i+1)|:=by
   intro i hi;rcases z6 (z i) 0 with h|h;·have h':z (i+1)≠0:=fun hc=>v2 i hi ⟨h,hc⟩;have hb:=l5 h';have Vd:=ĥ (z i);linarith
   ·have hb:=l5 h;have Vd:=ĥ (z (i+1));linarith
  have HU:∀i,i< m→0≤z i*z (i+1)→|z (i+1)|+|z i|≤|z (i+2)|:=by intro i hi hg;have h:=lN (c:=(a (i+1):ℤ)) (u:=z i) (v:=z (i+1)) (Fe _) hg;rwa[←xX i hi]at h
  have EX:∀i,i< m→0≤z i*z (i+1)→0≤z (i+1)*z (i+2):=by intro i hi hg;rw[xX i hi];nlinarith[ï (KH (i+1)) (mul_self_nonneg (z (i+1))),hg]
  have EU:∀i,i< m→z (i+1)*z (i+2)<0→|z (i+1)|+|z (i+2)|≤|z i|:=by
   intro i hi hb;have h:=lN (c:=(a (i+1):ℤ)) (u:=z (i+2)) (v:=-z (i+1)) (Fe _) (by nlinarith);have he:(a (i+1):ℤ)*(-z (i+1))+z (i+2)=z i:=by rw[xX i hi];ring
   rw[he,sZ]at h;linarith
  have Rg:∀i,i+2≤ m→0≤z i*z (i+1)→2*(|z i|+|z (i+1)|)≤|z (i+2)|+|z (i+3)|:=by
   intro i hi hg;have g1:|z (i+1)|+|z i|≤|z (i+2)|:=HU i (by omega) hg;have Jj:0≤z (i+1)*z (i+1+1):=by rw[show i+1+1=i+2 by omega];exact EX i (by omega) hg
   have g2:=HU (i+1) (by omega) Jj;rw[show i+1+1=i+2 by omega,show i+1+2=i+3 by omega]at g2;linarith[ĥ (z (i+1))]
  have Rh:∀i,i+2≤ m→z (i+1)*z (i+2)<0→z (i+2)*z (i+3)<0→2*(|z (i+2)|+|z (i+3)|)≤|z i|+|z (i+1)|:=by
   intro i hi wa Jl;have s1:|z (i+1)|+|z (i+2)|≤|z i|:=EU i (by omega) wa;have Vc:z (i+1+1)*z (i+1+2)<0:=by rw[show i+1+1=i+2 by omega,show i+1+2=i+3 by omega];exact Jl
   have s2:=EU (i+1) (by omega) Vc;rw[show i+1+1=i+2 by omega,show i+1+2=i+3 by omega]at s2;linarith[ĥ (z (i+2)),ĥ (z (i+3))]
  have VH:∀k i,i+2*k≤ m→0≤z i*z (i+1)→2^k*(|z i|+|z (i+1)|)≤|z (i+2*k)|+|z (i+2*k+1)|:=by
   intro k;induction k with
   |zero=>intro i _ _;simp
   |succ k ih=>
    intro i lq hg;have hd:2*(|z i|+|z (i+1)|)≤|z (i+2)|+|z (i+3)|:=Rg i (by omega) hg;have Jj:0≤z (i+1)*z (i+1+1):=by rw[show i+1+1=i+2 by omega];exact EX i (by omega) hg
    have QZ:=EX (i+1) (by omega) Jj;have UO:0≤z (i+2)*z (i+2+1):=by rw[show i+2+1=i+3 by omega];rw[show i+1+1=i+2 by omega,show i+1+2=i+3 by omega]at QZ;exact QZ
    have IG:=ih (i+2) (by omega) UO;rw[show i+2+2*k=i+2*(k+1)by omega,show i+2+1=i+3 by omega]at IG;have Xp:(0:ℤ)≤2^k:=by positivity
    calc 2^(k+1)*(|z i|+|z (i+1)|)=2^k*(2*(|z i|+|z (i+1)|)):=by ring
    _≤2^k*(|z (i+2)|+|z (i+3)|):=Î hd Xp
    _≤|z (i+2*(k+1))|+|z (i+2*(k+1)+1)|:=IG
  have LN:∀k i,i+2*k≤ m→(∀j,i≤j→j≤ i+2*k→z j*z (j+1)<0)→2^k*(|z (i+2*k)|+|z (i+2*k+1)|)≤|z i|+|z (i+1)|:=by
   intro k;induction k with
   |zero=>intro i _ _;simp
   |succ k ih=>
    intro i lq qJ;have wa:z (i+1)*z (i+2)<0:=by have h:=qJ (i+1) (by omega) (by omega);rwa[show i+1+1=i+2 by omega]at h
    have Jl:z (i+2)*z (i+3)<0:=by have h:=qJ (i+2) (by omega) (by omega);rwa[show i+2+1=i+3 by omega]at h
    have hd:2*(|z (i+2)|+|z (i+3)|)≤|z i|+|z (i+1)|:=Rh i (by omega) wa Jl;have IG:=ih (i+2) (by omega) (fun j E0 hj2=>qJ j (by omega) (by omega));rw[show i+2+2*k=i+2*(k+1)by omega,show i+2+1=i+3 by omega]at IG;have Xp:(0:ℤ)≤2^k:=by positivity
    calc 2^(k+1)*(|z (i+2*(k+1))|+|z (i+2*(k+1)+1)|)=2*(2^k*(|z (i+2*(k+1))|+|z (i+2*(k+1)+1)|)):=by ring
    _≤2*(|z (i+2)|+|z (i+3)|):=by linarith
    _≤|z i|+|z (i+1)|:=hd
  obtain⟨kb,kf,YP,hb,hf⟩:∃kb kf:ℕ,m≤2*kb+2*kf+3∧(2:ℤ)^kb≤|z 0|+|z 1|∧(2:ℤ)^kf≤|z m|+|z (m+1)|:=by
   by_cases O2:∃i,i≤ m∧0≤z i*z (i+1)
   ·have DY:Nat.find O2≤ m:=(Pn O2).1;obtain⟨t,T6,OW,NW⟩:∃t,t≤ m∧0≤z t*z (t+1)∧∀j,j<t→z j*z (j+1)<0:=by refine⟨Nat.find O2,DY,(Pn O2).2,?_⟩;intro j hj;have h:=Nat.find_min O2 hj;push_neg at h;exact h (by omega)
    have Km:∀d,t+d≤ m→0≤z (t+d)*z (t+d+1):=by intro d;induction d with|zero=>intro _;simpa using OW|succ d XU=>intro hd;have h:=EX (t+d) (by omega) (XU (by omega));rw[show t+d+1=t+(d+1)by omega,show t+d+2=t+(d+1)+1 by omega]at h;exact h
    obtain⟨kf,UE,YY⟩:∃k:ℕ,t+2*k≤ m∧m≤t+2*k+1:=⟨(m-t)/2,by omega,by omega⟩;have Hw:(2:ℤ)^kf≤|z (t+2*kf)|+|z (t+2*kf+1)|:=by have hgf:=VH kf t UE OW;have Z2:=RK t T6;have h2:=Î Z2 (show(0:ℤ)≤2^kf by positivity);rw[ώ]at h2;linarith
    have pW:(2:ℤ)^kf≤|z m|+|z (m+1)|:=by
     rcases(show m=t+2*kf∨m=t+2*kf+1 by omega)with he|he;·rw[he];exact Hw
     ·have S2:0≤z (t+2*kf)*z (t+2*kf+1):=Km (2*kf) (by omega);have Zb:=HU (t+2*kf) (by omega) S2;rw[show t+2*kf+2=t+2*kf+1+1 by omega]at Zb;rw[he];have hn:=ĥ (z (t+2*kf));have Us:=ĥ (z (t+2*kf+1));linarith
    obtain⟨kb,YZ,UF⟩:∃kb:ℕ,t≤2*kb+2∧(2:ℤ)^kb≤|z 0|+|z 1|:=by
     rcases eK t with Gt|Gt;·refine⟨0,by omega,?_⟩;simpa using RK 0 (Tm m)
     ·refine⟨(t-1)/2,by omega,?_⟩;have lq:0+2*((t-1)/2)≤ m:=by omega
      have hB:=LN ((t-1)/2) 0 lq (fun j _ hj=>NW j (by omega));have yX:=RK (0+2*((t-1)/2)) (by omega);simp only[EA]at hB yX;have h2:=Î yX (show(0:ℤ)≤2^((t-1)/2)by positivity);rw[ώ]at h2;linarith
    exact⟨kb,kf,by omega,UF,pW⟩
   ·have Vg:∀j,j≤ m→z j*z (j+1)<0:=by intro j hj;by_contra hc;exact O2 ⟨j,hj,not_lt.mp hc⟩
    refine⟨m/2,0,by omega,?_,by simpa using RK m gU⟩;have lq:0+2*(m/2)≤ m:=by omega
    have hB:=LN (m/2) 0 lq (fun j _ hj=>Vg j (by omega));have yX:=RK (0+2*(m/2)) (by omega);simp only[EA]at hB yX;have h2:=Î yX (show(0:ℤ)≤2^(m/2)by positivity);rw[ώ]at h2;linarith
  have S_:(1:ℝ)≤K:=by
   have h1z:(1:ℤ)≤|z 0|∨(1:ℤ)≤|z 1|:=by
    rcases z6 (z 0) 0 with e|e;·exact Or.inr (l5 (fun hc=>v2 0 (Tm m) ⟨e,hc⟩))
    ·exact Or.inl (l5 e)
   rcases h1z with h|h
   ·have hc:(1:ℝ)≤|(z 0:ℝ)|:=by exact_mod_cast h
    linarith
   ·have hc:(1:ℝ)≤|(z 1:ℝ)|:=by exact_mod_cast h
    linarith
  have Vd:(2:ℝ)^kb≤2*K:=by
   have ba:((2:ℤ)^kb:ℝ)≤((|z 0|+|z 1|:ℤ):ℝ):=by exact_mod_cast hb
   push_cast at ba;linarith
  have Zl:(2:ℝ)^kf≤2*K:=by
   have ba:((2:ℤ)^kf:ℝ)≤((|z m|+|z (m+1)|:ℤ):ℝ):=by exact_mod_cast hf
   push_cast at ba;linarith
  have mE:∀k:ℕ,(2:ℝ)^k≤2*K→(k:ℝ)*Ë 2≤Ë (2*K):=by
   intro k hk;have h2:(0:ℝ)<(2:ℝ)^k:=by positivity
   have h:=zz h2 hk;rwa[Real.log_pow]at h
  have ZI:=mE kb Vd;have DZ:=mE kf Zl;have RX:Ë 2≤Ë (2*K):=zz (by norm_num) (by linarith);have YO:(m:ℝ)≤2*(kb:ℝ)+2*(kf:ℝ)+3:=by exact_mod_cast YP
  rw[OD,gd S0];have aI:(m:ℝ)*Ë 2≤(2*(kb:ℝ)+2*(kf:ℝ)+3)*Ë 2:=ę YO S0.le;nlinarith[ZI,DZ,RX,aI]
abbrev à:Type:=(ℝ×ℝ)×ℝ×ℝ
def Ò(p:ℝ×ℝ):ℝ×ℝ:=(Þ p.1,((Ú p.1 0:ℝ)+p.2)⁻¹)
def ak(p:ℝ×ℝ):ℝ×ℝ:=(((Ú p.2 0:ℝ)+p.1)⁻¹,Þ p.2)
def ϛ(z:à):à:=(Ò z.1,z.2.2,ç (z.2.1-(Ú z.1.1 0:ℝ)*z.2.2))
def bO(z:à):à:=(ak z.1,ç (z.2.2+(Ú z.1.2 0:ℝ)*z.2.1),z.2.1)
def bK(a:ℕ):Matrix (Ľ 2) (Ľ 2) ℤ:=!![0,1;1,-(a:ℤ)]
def ca(a:ℕ→ℕ):ℕ→Matrix (Ľ 2) (Ľ 2) ℤ|0=>1|m+1=>bK (a (m+1))*ca a m
abbrev Ì(R:ℕ):Type:=(Ľ (2*R+1)→ℕ)×(Ľ (2*R+1)→ℝ)×(Ľ (2*R+2)→ℝ)
def wA{R:ℕ}(w:Ì R)(t:ℤ):ℕ:=if h:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1 then w.1 ⟨(t+(R:ℤ)).toNat,by omega⟩else 0
def wX{R:ℕ}(w:Ì R)(t:ℤ):ℝ:=if h:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1 then w.2.1 ⟨(t+(R:ℤ)).toNat,by omega⟩else 0
def eM{R:ℕ}(w:Ì R)(t:ℤ):ℝ:=if h:0≤t+(R:ℤ)+1∧t+(R:ℤ)+1<2*(R:ℤ)+2 then w.2.2 ⟨(t+(R:ℤ)+1).toNat,by omega⟩else 0
def ä(R:ℕ)(α:ℝ)(n j:ℕ):Ì R:=(fun i=>Ú α (j+(i:ℕ)-R),fun i=>È α (j+(i:ℕ)-R),fun i=>į α n (j+(i:ℕ)-R-1))
def Ý(t:ℤ)(z:à):à:=if 0≤t then ϛ^[t.toNat] z else bO^[(-t).toNat] z
def Ó(R:ℕ)(z:à):Ì R:=(fun i=>Ú (Ý ((i:ℤ)-(R:ℤ)) z).1.1 0,fun i=>(Ý ((i:ℤ)-(R:ℤ)) z).1.1,fun i=>(Ý ((i:ℤ)-(R:ℤ)-1) z).2.2)
def ò(R:ℕ):æ (Ì R):=Ô.map (Ó R)
def ų(R n j:ℕ):æ (Ì R):=(volume.restrict (Â (0:ℝ) 1)).map (fun α=>ä R α n j)
def ď{R' R:ℕ}(h:R≤R')(w:Ì R'):Ì R:=(fun i=>w.1 ⟨(i:ℕ)+(R'-R),by have:=i.isLt;omega⟩,fun i=>w.2.1 ⟨(i:ℕ)+(R'-R),by have:=i.isLt;omega⟩,fun i=>w.2.2 ⟨(i:ℕ)+(R'-R),by have:=i.isLt;omega⟩)
structure BF(R:ℕ)where
 Az:(Ľ (2*R+1)→ℕ)→ℂ
 aA:aK (Ľ (2*R+1)→ℕ)
 LU:∀w∉aA,Az w=0
 c:Ľ (2*R+2)→ℤ
def e4(x r s:ℝ)(d:ℤ):ℤ:=⌈x*((d:ℝ)+r)-s⌉
def j9(x r s:ℝ)(d:ℤ):ℝ:=ç (s-x*((d:ℝ)+r))
def ϊ(α:ℝ)(n j:ℕ):ℤ:=⌊ĩ α n j⌋
lemma cp(α:ℝ)(n j:ℕ):ĩ α n j=(ϊ α n j:ℝ)+ù α n j:=by
 cases j with
 |zero=>have h0:ĩ α n 0=0:=eW α n;show ĩ α n 0=((⌊ĩ α n 0⌋:ℤ):ℝ)+(0:ℝ);rw[h0];norm_num
 |succ m=>
  have Kp:ç (ĩ α n (m+1))=ù α n (m+1):=by rw[eX,show((ż α n (m+1):ℕ):ℝ)=((ż α n (m+1):ℤ):ℝ)from by rfl,Int.fract_sub_intCast];rfl
  show ĩ α n (m+1)=((⌊ĩ α n (m+1)⌋:ℤ):ℝ)+ù α n (m+1);rw[←Kp];exact(GG _).symm
lemma x9(α:ℝ)(n j:ℕ)(š:α∈Â (0:ℝ) 1)(ö:Ð α):bL α n j=j9 (È α j) (ù α n j) (į α n j) (ϊ α n j):=by
 show bL α n j=ç (į α n j-È α j*((ϊ α n j:ℝ)+ù α n j));rw[←cp α n j,yB α š ö n j];have jE:ç (bL α n j+È α j*ĩ α n j)-È α j*ĩ α n j=bL α n j+((-⌊bL α n j+È α j*ĩ α n j⌋:ℤ):ℝ):=by rw[ç];push_cast;ring
 rw[jE,mR];show ç ((ż α n j:ℝ)*È α j)=ç (ç ((ż α n j:ℝ)*È α j));exact(ua _).symm
lemma qU(α:ℝ)(n j:ℕ)(š:α∈Â (0:ℝ) 1)(ö:Ð α):ϊ α n (j+1)=e4 (È α j) (ù α n j) (į α n j) (ϊ α n j):=by
 show⌊ĩ α n (j+1)⌋=⌈È α j*((ϊ α n j:ℝ)+ù α n j)-į α n j⌉;rw[←cp α n j,lU α š ö n j,yB α š ö n j];have jE:È α j*ĩ α n j-ç (bL α n j+È α j*ĩ α n j)=-(bL α n j)+((⌊bL α n j+È α j*ĩ α n j⌋:ℤ):ℝ):=by rw[ç];push_cast;ring
 rw[jE,Int.ceil_add_intCast,Int.ceil_neg,Int.floor_eq_zero_iff.mpr ⟨wm α n j,wn α n j⟩,show È α j*ĩ α n j+bL α n j=bL α n j+È α j*ĩ α n j from by ring];simp
lemma mK:xG≤9/2:=by
 have hE:xG=∑' dY:ℕ,((ő (dY+1):ℝ))⁻¹:=rfl;have tw:nl (fun dY:ℕ=>(3/2:ℝ)*((2:ℝ)/3)^dY):=(CU (by norm_num) (by norm_num)).mul_left _;have h1:∑' dY:ℕ,((ő (dY+1):ℝ))⁻¹≤∑' dY:ℕ,(3/2:ℝ)*((2:ℝ)/3)^dY:=Bw (fun dY=>lS dY) pl tw;have h2:∑' dY:ℕ,(3/2:ℝ)*((2:ℝ)/3)^dY=(3/2:ℝ)*(1-2/3)⁻¹:=by rw[Xt,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
 rw[hE];rw[h2]at h1;norm_num at h1;linarith
def b4(D:ℕ):ū à:={z|z.1.1<1/(4*((D:ℝ)+1))∧1/2<z.2.2∧z.2.2<3/4}
lemma eZ(D:ℕ)(z:à)(hz:z∈b4 D)(hx:0≤z.1.1)(MR:0≤z.2.1)(MQ:z.2.1<1)(d:ℤ)(sg:0≤d)(Zw:d≤(D:ℤ)):e4 z.1.1 z.2.1 z.2.2 d=0:=by
 obtain⟨Yd,OX,Yq⟩:=hz;have hD:(0:ℝ)<(D:ℝ)+1:=by positivity
 have NM:(0:ℝ)≤(d:ℝ):=by exact_mod_cast sg
 have Zv:(d:ℝ)≤(D:ℝ):=by exact_mod_cast Zw
 have h1:0≤z.1.1*((d:ℝ)+z.2.1):=ï hx (by linarith);have h2:z.1.1*((d:ℝ)+z.2.1)<1/4:=by
  have aI:z.1.1*((d:ℝ)+z.2.1)≤z.1.1*((D:ℝ)+1):=by
   have:(d:ℝ)+z.2.1≤(D:ℝ)+1:=by linarith
   exact Î this hx
  have wx:z.1.1*((D:ℝ)+1)<(1/(4*((D:ℝ)+1)))*((D:ℝ)+1):=Gy Yd hD;have xz:(1/(4*((D:ℝ)+1)))*((D:ℝ)+1)=1/4:=by field_simp
  linarith
 simp only[e4,Int.ceil_eq_zero_iff,q7];constructor<;>linarith
lemma ta(D:ℕ):0<Ô.real (b4 D):=by
 have HD:(0:ℝ)<Ë 2:=Ϩ (by norm_num);have Rc:Ç (fun z:à=>À (1/(Ë 2*(1+z.1.1*z.1.2)^2))):=by refine XL ?_;fun_prop
 set c:ℝ:=1/(4*((D:ℝ)+1))with hc;have LM:(0:ℝ)<(D:ℝ)+1:=by positivity
 have W7:0<c:=by rw[hc];positivity
 have Rl:c≤1:=by rw[hc,rT (by positivity)];have hD:(0:ℝ)≤(D:ℝ):=ϫ _;linarith
 set K0:ū à:=(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)with Os;set S:ū à:=(Â (0:ℝ) c×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (1/2:ℝ) (3/4))with hS;have Sj:Í K0:=(Õ.prod Õ).prod (Õ.prod Õ);have Iw:Í S:=(Õ.prod Õ).prod (Õ.prod Õ);have JM:volume K0=1:=by simp only[Os,Į,Ϭ,Ŷ];norm_num
 have PO:volume S≠0:=by
  simp only[hS,Į,Ϭ,Ŷ];have h1:À (c-0)≠0:=by simp only[ne_eq,ϻ,qa];linarith
  have h2:À ((1:ℝ)-0)≠0:=by simp only[ne_eq,ϻ,qa];norm_num
  have h3:À ((3/4:ℝ)-1/2)≠0:=by simp only[ne_eq,ϻ,qa];norm_num
  exact bC (bC h1 h2) (bC h2 h3)
 have It:S⊆K0:=by intro z hz;rw[hS]at hz;rw[Os];simp only[l0,n_]at hz⊢;obtain⟨⟨⟨qe,tt⟩,hy⟩,JX,P0,PZ⟩:=hz;exact⟨⟨⟨qe,Ł tt Rl⟩,hy⟩,JX,by linarith,by linarith⟩
 have Ei:S⊆b4 D:=by intro z hz;rw[hS]at hz;simp only[l0,n_]at hz;obtain⟨⟨⟨_,tt⟩,_⟩,_,P0,PZ⟩:=hz;refine⟨?_,P0,PZ⟩;rw[←hc];exact tt
 have G1:Ô Ň≤À (1/Ë 2):=by
  rw[show Ô=(volume.restrict K0).withDensity (fun z=>À (1/(Ë 2*(1+z.1.1*z.1.2)^2)))from rfl,Ė _ ŭ,gW];have lq:∀z∈K0,À (1/(Ë 2*(1+z.1.1*z.1.2)^2))≤À (1/Ë 2):=by
   intro z hz;rw[Os]at hz;simp only[l0,n_]at hz;obtain⟨⟨⟨qe,_⟩,EO,_⟩,_⟩:=hz;refine ģ ?_;have wv:0<z.1.1*z.1.2:=a0 qe EO;have h1:(1:ℝ)≤(1+z.1.1*z.1.2)^2:=by nlinarith
   have h2:Ë 2≤Ë 2*(1+z.1.1*z.1.2)^2:=by nlinarith
   exact bS HD h2
  calc∫⁻z in K0,À (1/(Ë 2*(1+z.1.1*z.1.2)^2))≤∫⁻_ in K0,À (1/Ë 2):=Po Ù lq
  _=À (1/Ë 2)*volume K0:=rX _ _
  _=À (1/Ë 2):=by rw[JM,ώ]
 have nX:Ô (b4 D)≠⊤:=by have h1:Ô (b4 D)≤À (1/Ë 2):=û (Ğ (subset_univ _)) G1;exact ϕ Ŝ h1
 have RI:0<Ô S:=by
  rw[show Ô=(volume.restrict K0).withDensity (fun z=>À (1/(Ë 2*(1+z.1.1*z.1.2)^2)))from rfl,Ė _ Iw,aZ Iw,l2 It];have W0:∀z∈S,À (1/(4*Ë 2))≤À (1/(Ë 2*(1+z.1.1*z.1.2)^2)):=by
   intro z hz;rw[hS]at hz;simp only[l0,n_]at hz;obtain⟨⟨⟨qe,tt⟩,EO,Lb⟩,_⟩:=hz;refine ģ ?_;have Mw:z.1.1<1:=Ł tt Rl;have X7:0<z.1.1*z.1.2:=a0 qe EO;have X6:z.1.1*z.1.2<1:=by nlinarith
   have dB:0<Ë 2*(1+z.1.1*z.1.2)^2:=by positivity
   have G9:(1+z.1.1*z.1.2)^2≤4:=by nlinarith
   have h2:Ë 2*(1+z.1.1*z.1.2)^2≤4*Ë 2:=by have zR:=Î G9 HD.le;linarith
   exact bS dB h2
  have v7:À (1/(4*Ë 2))*volume S≤∫⁻z in S,À (1/(Ë 2*(1+z.1.1*z.1.2)^2)):=by
   calc À (1/(4*Ë 2))*volume S=∫⁻_ in S,À (1/(4*Ë 2)):=(rX _ _).symm
   _≤∫⁻z in S,À (1/(Ë 2*(1+z.1.1*z.1.2)^2)):=Po Rc W0
  refine Ł ?_ v7;refine ENNReal.mul_pos ?_ PO;simp only[ne_eq,ϻ,qa];positivity
 have Ī:0<Ô (b4 D):=Ł RI (Ğ Ei);exact EH (Ϸ Ī) nX
def ŋ(α:ℝ)(n i:ℕ):ℕ→ℤ|0=>0|k+1=>e4 (È α (i+k)) (ù α n (i+k)) (į α n (i+k)) (ŋ α n i k)
def Ō(α:ℝ)(n R j:ℕ):ℤ:=ŋ α n (j-R) R
def bv(D R:ℕ):ū à:={z|∀t<R,ϛ^[t] z∉b4 D}
def fI(D R:ℕ):ℝ:=Ô.real (bv D R)
def ń(α:ℝ)(n j:ℕ):ℝ:=CR (È α j) (bL α n j)-(Ú α j:ℝ)*W (į α n j)
def Ĉ(α:ℝ)(n R j:ℕ):ℝ:=CR (È α j) (j9 (È α j) (ù α n j) (į α n j) (Ō α n R j))-(Ú α j:ℝ)*W (į α n j)
def ſ(R:ℕ)(w:Ì R):ℕ→ℤ|0=>0|k+1=>e4 (wX w (-(R:ℤ)+k)) (eM w (-(R:ℤ)+k-1)) (eM w (-(R:ℤ)+k)) (ſ R w k)
def pD(R:ℕ)(w:Ì R):ℝ:=CR (wX w 0) (j9 (wX w 0) (eM w (-1)) (eM w 0) (ſ R w R))-(wA w 0:ℝ)*W (eM w 0)
def ŕ(R:ℕ)(w:Ì R):ℝ:=max (-(45/8:ℝ)) (min (45/8:ℝ) (pD R w))
lemma eN(R:ℕ)(α:ℝ)(n j:ℕ)(hj:R≤j){t:ℤ}(h1:-(R:ℤ)≤t)(h2:t≤(R:ℤ)):wA (ä R α n j) t=Ú α ((j:ℤ)+t).toNat:=by have hc:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1:=⟨by omega,by omega⟩;simp only[wA,ä,bZ hc];congr 1;omega
lemma df(R:ℕ)(α:ℝ)(n j:ℕ)(hj:R≤j){t:ℤ}(h1:-(R:ℤ)≤t)(h2:t≤(R:ℤ)):wX (ä R α n j) t=È α ((j:ℤ)+t).toNat:=by have hc:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1:=⟨by omega,by omega⟩;simp only[wX,ä,bZ hc];congr 1;omega
lemma Ο(R:ℕ)(α:ℝ)(n j:ℕ)(hj:R+1≤j){t:ℤ}(h1:-(R:ℤ)-1≤t)(h2:t≤(R:ℤ)):eM (ä R α n j) t=į α n ((j:ℤ)+t).toNat:=by have hc:0≤t+(R:ℤ)+1∧t+(R:ℤ)+1<2*(R:ℤ)+2:=⟨by omega,by omega⟩;simp only[eM,ä,bZ hc];congr 1;omega
lemma pE(R:ℕ)(α:ℝ)(n j:ℕ)(hj:R+1≤j):∀k,k≤R→ſ R (ä R α n j) k=ŋ α n (j-R) k:=by
 intro k;induction k with
 |zero=>intro _;rfl
 |succ k ih=>
  intro hk;have Nm:k≤R:=by omega
  show e4 (wX (ä R α n j) (-(R:ℤ)+k)) (eM (ä R α n j) (-(R:ℤ)+k-1)) (eM (ä R α n j) (-(R:ℤ)+k)) (ſ R (ä R α n j) k)=e4 (È α (j-R+k)) (ù α n (j-R+k)) (į α n (j-R+k)) (ŋ α n (j-R) k);have ty:ù α n (j-R+k)=į α n (j-R+k-1):=by obtain⟨m,hm⟩:∃m,j-R+k=m+1:=⟨j-R+k-1,by omega⟩;rw[hm];rfl
  rw[df R α n j (by omega) (t:=-(R:ℤ)+k) (by omega) (by omega),Ο R α n j hj (t:=-(R:ℤ)+k-1) (by omega) (by omega),Ο R α n j hj (t:=-(R:ℤ)+k) (by omega) (by omega),ih Nm,ty,show((j:ℤ)+(-(R:ℤ)+k)).toNat=j-R+k from by omega,show((j:ℤ)+(-(R:ℤ)+k-1)).toNat=j-R+k-1 from by omega]
lemma tV(R:ℕ)(α:ℝ)(n j:ℕ)(hj:R+1≤j):pD R (ä R α n j)=Ĉ α n R j:=by
 have ZW:wX (ä R α n j) 0=È α j:=by rw[df R α n j (by omega) (by omega) (by omega)];congr 1
 have N4:eM (ä R α n j) 0=į α n j:=by rw[Ο R α n j hj (by omega) (by omega)];congr 1
 have CD:eM (ä R α n j) (-1)=ù α n j:=by
  rw[Ο R α n j hj (by omega) (by omega)];have ty:ù α n j=į α n (j-1):=by obtain⟨m,hm⟩:∃m,j=m+1:=⟨j-1,by omega⟩;rw[hm];rfl
  rw[ty];congr 1;omega
 have F5:wA (ä R α n j) 0=Ú α j:=by rw[eN R α n j (by omega) (by omega) (by omega)];congr 1
 have ZZ:ſ R (ä R α n j) R=Ō α n R j:=pE R α n j hj R gU;show CR (wX (ä R α n j) 0) (j9 (wX (ä R α n j) 0) (eM (ä R α n j) (-1)) (eM (ä R α n j) 0) (ſ R (ä R α n j) R))-(wA (ä R α n j) 0:ℝ)*W (eM (ä R α n j) 0)=Ĉ α n R j;rw[ZW,CD,N4,F5,ZZ];rfl
def ϐ(R':ℕ)(w:Ì R'):Ľ (2*R')→ℕ:=fun i=>wA w ((i:ℤ)-(R':ℤ))
def Ñ.Ą{R' K:ℕ}(U:Ñ R' K)(w:Ì R'):ℂ:=∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),U.coeff (ϐ R' w) r s*è ((r:ℝ)*eM w (-1)+(s:ℝ)*eM w 0)
lemma Ñ.ft{R' K:ℕ}(U:Ñ R' K)(α:ℝ)(n j:ℕ)(hj:R'+1≤j):U.Ą (ä R' α n j)=U.at α n j:=by
 have lK:ϐ R' (ä R' α n j)=ê R' α j:=by
  funext i;change wA (ä R' α n j) ((i:ℤ)-(R':ℤ))=Ú α (j+(i:ℕ)-R');rw[eN (R:=R') (α:=α) (n:=n) (j:=j) (t:=(i:ℤ)-(R':ℤ)) (by omega) (by omega) (by omega)];have Kb:((j:ℤ)+((i:ℤ)-(R':ℤ))).toNat=j+(i:ℕ)-R':=by omega
  simpa[Kb]
 have N4:eM (ä R' α n j) 0=į α n j:=by
  rw[Ο R' α n j hj (by omega) (by omega)];have Kb:((j:ℤ)+0).toNat=j:=by omega
  simpa[Kb]
 have CD:eM (ä R' α n j) (-1)=ù α n j:=by
  rw[Ο R' α n j hj (by omega) (by omega)];have ty:ù α n j=į α n (j-1):=by obtain⟨m,hm⟩:∃m,j=m+1:=⟨j-1,by omega⟩;rw[hm];rfl
  rw[show((j:ℤ)+(-1)).toNat=j-1 by omega,←ty]
 unfold Ñ.Ą Ñ.at;simp[lK,CD,N4]
lemma g0(t:ℝ)(m:ℤ):è (t+(m:ℝ))=è t:=by
 unfold è;have h:((t+(m:ℝ):ℝ):ℂ)=(t:ℂ)+(m:ℂ):=by push_cast;ring
 rw[h,mul_add,yo];have h2:Complex.exp (2*(Ż:ℂ)*bN*(m:ℂ))=1:=by rw[show(2*(Ż:ℂ)*bN*(m:ℂ))=(m:ℂ)*(2*(Ż:ℂ)*bN)by ring];exact wt m
 rw[h2,ώ]
lemma io:è 0=1:=by simp[è]
lemma sk{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α):Ń α 1=1-(Ú α 0:ℝ)*Ń α 0:=by
 have h:=dW š ö 0;have hx:È α 0≠0:=Ϸ (Ċ š ö 0).1;have h2:È α 1=(È α 0)⁻¹-(Ú α 0:ℝ):=by rw[h];ring
 rw[md α 0,mc,h2,Dg,sS hx];ring
lemma qT{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(k:ℕ):Ń α (k+2)=Ń α k-(Ú α (k+1):ℝ)*Ń α (k+1):=by
 have h:=dW š ö (k+1);have hx:È α (k+1)≠0:=Ϸ (Ċ š ö (k+1)).1;have h2:È α (k+2)=(È α (k+1))⁻¹-(Ú α (k+1):ℝ):=by rw[h];ring
 have hb:Ń α (k+2)=Ń α (k+1)*È α (k+2):=md α (k+1);rw[hb,h2,md α k,Dg,gT,sS hx];ring
lemma xE(A:ℤ)(u v w:ℝ)(h:u=v-(A:ℝ)*w):∃m:ℤ,ç u=ç v-(A:ℝ)*ç w+(m:ℝ):=by refine⟨⌊v⌋-A*⌊w⌋-⌊u⌋,?_⟩;have hu:ç u=u-(⌊u⌋:ℝ):=rfl;have hv:ç v=v-(⌊v⌋:ℝ):=rfl;have hw:ç w=w-(⌊w⌋:ℝ):=rfl;rw[hu,hv,hw,h];push_cast;ring
lemma of{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n k:ℕ):∃m:ℤ,į α n (k+1)=ù α n k-(Ú α k:ℝ)*į α n k+(m:ℝ):=by
 cases k with
 |zero=>
  have Db:(n:ℝ)*Ń α 1=(n:ℝ)-((Ú α 0:ℤ):ℝ)*((n:ℝ)*Ń α 0):=by rw[sk š ö];push_cast;ring
  obtain⟨m,hm⟩:=xE (Ú α 0:ℤ) ((n:ℝ)*Ń α 1) (n:ℝ) ((n:ℝ)*Ń α 0) Db;refine⟨m,?_⟩;have h0:ç ((n:ℝ))=0:=by simp
  have hp:ù α n 0=0:=rfl;have TF:į α n 0=ç ((n:ℝ)*Ń α 0):=rfl;have TE:į α n 1=ç ((n:ℝ)*Ń α 1):=rfl;rw[show(0:ℕ)+1=1 from rfl,TE,hm,h0,hp,TF];push_cast;ring
 |succ k=>
  have Db:(n:ℝ)*Ń α (k+2)=(n:ℝ)*Ń α k-((Ú α (k+1):ℤ):ℝ)*((n:ℝ)*Ń α (k+1)):=by rw[qT š ö k];push_cast;ring
  obtain⟨m,hm⟩:=xE (Ú α (k+1):ℤ) ((n:ℝ)*Ń α (k+2)) ((n:ℝ)*Ń α k) ((n:ℝ)*Ń α (k+1)) Db;refine⟨m,?_⟩;have hp:ù α n (k+1)=į α n k:=rfl;have TD:į α n k=ç ((n:ℝ)*Ń α k):=rfl;have TC:į α n (k+1)=ç ((n:ℝ)*Ń α (k+1)):=rfl;have TB:į α n (k+2)=ç ((n:ℝ)*Ń α (k+2)):=rfl;rw[show k+1+1=k+2 from rfl,TB,hm,hp,TD,TC];push_cast;ring
def tg(α:ℝ):ℕ→ℕ|0=>0|1=>1|j+2=>Ú α (j+1)*tg α (j+1)+tg α j
lemma rN{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(k:ℕ):Ń α k=(-1:ℝ)^k*((ô α k:ℝ)*α-(tg α k:ℝ)):=by
 have se:∀k:ℕ,(Ń α k=(-1:ℝ)^k*((ô α k:ℝ)*α-(tg α k:ℝ)))∧(Ń α (k+1)=(-1:ℝ)^(k+1)*((ô α (k+1):ℝ)*α-(tg α (k+1):ℝ))):=by
  intro k;induction k with
  |zero=>
   have sg:ô α 0=1:=rfl;have O0:tg α 0=0:=rfl;have E':ô α 1=Ú α 0:=rfl;have Kc:tg α 1=1:=rfl;refine⟨?_,?_⟩
   ·have:Ń α 0=α:=by rw[mc];rfl
    rw[this,sg,O0];push_cast;ring
   ·have hb:Ń α 0=α:=by rw[mc];rfl
    rw[sk š ö,hb,E',Kc];push_cast;ring
  |succ k ih=>refine⟨ih.2,?_⟩;have hd:ô α (k+2)=Ú α (k+1)*ô α (k+1)+ô α k:=rfl;have hn:tg α (k+2)=Ú α (k+1)*tg α (k+1)+tg α k:=rfl;rw[show k+1+1=k+2 from rfl,qT š ö k,ih.1,ih.2,hd,hn];push_cast;ring
 exact(se k).1
lemma vK{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n k:ℕ):∃m:ℤ,į α n k=(-1:ℝ)^k*(ô α k:ℝ)*(n:ℝ)*α+(m:ℝ):=by obtain⟨F,hF⟩:∃F:ℤ,į α n k=(n:ℝ)*Ń α k-(F:ℝ):=⟨⌊(n:ℝ)*Ń α k⌋,rfl⟩;refine⟨-((-1)^k*(tg α k:ℤ)*(n:ℤ))-F,?_⟩;rw[hF,rN š ö k];push_cast;ring
lemma fF{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j:ℕ)(hj:1≤j)(r s:ℤ):è ((r:ℝ)*ù α n j+(s:ℝ)*į α n j)=è ((-1:ℝ)^j*(li α j r s:ℝ)*(n:ℝ)*α):=by
 obtain⟨j,rfl⟩:∃j',j=j'+1:=⟨j-1,by omega⟩;obtain⟨m1,h1⟩:=vK š ö n j;obtain⟨m2,h2⟩:=vK š ö n (j+1);have hp:ù α n (j+1)=į α n j:=rfl;have hQ:li α (j+1) r s=s*(ô α (j+1):ℤ)-r*(ô α j:ℤ):=by simp[li]
 have jE:(r:ℝ)*ù α n (j+1)+(s:ℝ)*į α n (j+1)=(-1:ℝ)^(j+1)*(li α (j+1) r s:ℝ)*(n:ℝ)*α+((r*m1+s*m2:ℤ):ℝ):=by rw[hp,h1,h2,hQ];push_cast;ring
 rw[jE,g0]
def ad(R:ℕ)(w:Ľ (2*R)→ℕ)(t:ℕ):ℕ:=if h:t<2*R then w ⟨t,h⟩else 0
def ue(R:ℕ)(v:ℕ→ℕ):ℕ→ℤ×ℤ|0=>(1,0)|1=>(-(v R:ℤ),1)|t+2=>((ue R v t).1-(v (R+t+1):ℤ)*(ue R v (t+1)).1,(ue R v t).2-(v (R+t+1):ℤ)*(ue R v (t+1)).2)
def dt(R:ℕ)(v:ℕ→ℕ):ℕ→ℤ×ℤ|0=>(1,0)|1=>(0,1)|d+2=>((dt R v d).1+(v (R-d-1):ℤ)*(dt R v (d+1)).1,(dt R v d).2+(v (R-d-1):ℤ)*(dt R v (d+1)).2)
lemma vH(R:ℕ)(α:ℝ)(j t:ℕ)(ht:t<2*R):ad R (ê R α j) t=Ú α (j+t-R):=by simp[ad,ê,ht]
lemma rg(α:ℝ)(n j:ℕ)(hj:1≤j):ù α n j=į α n (j-1):=by obtain⟨j',rfl⟩:∃j',j=j'+1:=⟨j-1,by omega⟩;rfl
lemma GI{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j R:ℕ)(v:ℕ→ℕ)(hv:∀t,t<2*R→v t=Ú α (j+t-R)):∀t,t≤R→∃m:ℤ,į α n (j+t)=((ue R v t).1:ℝ)*į α n j+((ue R v t).2:ℝ)*ù α n j+(m:ℝ):=by
 have se:∀t:ℕ,(t≤R→∃m:ℤ,į α n (j+t)=((ue R v t).1:ℝ)*į α n j+((ue R v t).2:ℝ)*ù α n j+(m:ℝ))∧(t+1≤R→∃m:ℤ,į α n (j+(t+1))=((ue R v (t+1)).1:ℝ)*į α n j+((ue R v (t+1)).2:ℝ)*ù α n j+(m:ℝ)):=by
  intro t;induction t with
  |zero=>
   constructor;·intro _;refine⟨0,?_⟩;have hc:ue R v 0=((1:ℤ),(0:ℤ)):=rfl;rw[show j+0=j from rfl,hc];push_cast;ring
   ·intro hR;obtain⟨m,hm⟩:=of š ö n j;refine⟨m,?_⟩;have T2:v R=Ú α j:=by rw[hv R (by omega)];congr 1;omega
    have hc:ue R v (0+1)=(-(v R:ℤ),(1:ℤ)):=rfl;rw[show j+(0+1)=j+1 from rfl,hc,T2,hm];push_cast;ring
  |succ t ih=>
   refine⟨ih.2,?_⟩;intro hR;obtain⟨m1,xw⟩:=ih.1 (by omega);obtain⟨m2,zS⟩:=ih.2 (by omega);obtain⟨m0,Cr⟩:=of š ö n (j+t+1);have GZ:v (R+t+1)=Ú α (j+t+1):=by rw[hv (R+t+1) (by omega)];congr 1;omega
   have ty:ù α n (j+t+1)=į α n (j+t):=rfl;have hc:ue R v (t+1+1)=((ue R v t).1-(v (R+t+1):ℤ)*(ue R v (t+1)).1,(ue R v t).2-(v (R+t+1):ℤ)*(ue R v (t+1)).2):=rfl;refine⟨m1-(v (R+t+1):ℤ)*m2+m0,?_⟩;have aI:į α n (j+(t+1+1))=į α n (j+t)-(v (R+t+1):ℝ)*į α n (j+(t+1))+(m0:ℝ):=by rw[show j+(t+1+1)=j+t+1+1 from by omega,show j+(t+1)=j+t+1 from by omega,Cr,ty,GZ]
   rw[aI,xw,zS,hc];push_cast;ring
 exact fun t ht=>(se t).1 ht
def Dw:ū (ℝ×ℝ):=Â (0:ℝ) 1×ˢÂ (0:ℝ) 1
lemma zE:volume Dw=1:=by simp[Dw,Į,Ϭ,Ŷ]
def é:æ (ℝ×ℝ):=(volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)).withDensity (fun p=>À (1/(Ë 2*(1+p.1*p.2)^2)))
def ú:æ ℝ:=(volume.restrict (Â (0:ℝ) 1)).withDensity (fun x=>À (1/(Ë 2*(1+x))))
namespace A9
lemma bG:Ç (fun p:ℝ×ℝ=>À (1/(Ë 2*(1+p.1*p.2)^2))):=by refine ENNReal.measurable_ofReal.comp ?_;fun_prop
lemma fJ:(0:ℝ)<Ë 2:=Ϩ (by norm_num)
lemma g9(x:ℝ)(hx:0≤x):∫y in(0:ℝ)..1,1/(1+x*y)^2=1/(1+x):=by
 have Ī:∀y∈jt (0:ℝ) 1,(0:ℝ)<1+x*y:=by intro y hy;rw[lZ (by norm_num)]at hy;nlinarith[hy.1,hy.2]
 have ov:∀y∈jt (0:ℝ) 1,cF (fun t:ℝ=>t/(1+x*t)) (1/(1+x*y)^2) y:=by
  intro y hy;have yt:(1+x*y)≠0:=(Ī y hy).ne';have h1:cF (fun t:ℝ=>t) 1 y:=ge y;have h2:cF (fun t:ℝ=>1+x*t) x y:=by simpa using((ge y).const_mul x).const_add (1:ℝ)
  have hq:=h1.div h2 yt;convert! hq using 1;ring
 have hint:r0 (fun y:ℝ=>1/(1+x*y)^2) volume 0 1:=by
  apply kr;apply h7 iI;·fun_prop
  ·intro y hy;exact sR _ (Ī y hy).ne'
 rw[dZ ov hint];simp
lemma tp:∫x in(0:ℝ)..1,1/(1+x)=Ë 2:=by
 have Ī:∀y∈jt (0:ℝ) 1,(0:ℝ)<1+y:=by intro y hy;rw[lZ (by norm_num)]at hy;linarith[hy.1]
 have ov:∀y∈jt (0:ℝ) 1,cF (fun t:ℝ=>Ë (1+t)) (1/(1+y)) y:=by
  intro y hy;have h2:cF (fun t:ℝ=>1+t) 1 y:=by simpa using(ge y).const_add (1:ℝ)
  exact h2.log (Ī y hy).ne'
 have hint:r0 (fun y:ℝ=>1/(1+y)) volume 0 1:=by
  apply kr;apply h7 iI;·fun_prop
  ·intro y hy;exact(Ī y hy).ne'
 rw[dZ ov hint];norm_num
lemma kh{f:ℝ→ℝ}(hf:Ae f (Ï (0:ℝ) 1))(rC:∀y∈Ï (0:ℝ) 1,0≤f y):∫⁻y in Â (0:ℝ) 1,À (f y)=À (∫y in(0:ℝ)..1,f y):=by
 have Og:fD f (Ï (0:ℝ) 1) volume:=hf.integrableOn_Icc;have uD:fD f (Â (0:ℝ) 1) volume:=Og.mono_set Ś;have M4:(0:ℝ→ℝ)≤ᶠ[ae (volume.restrict (Â (0:ℝ) 1))]f:=by filter_upwards[đ (Õ:Í (Â (0:ℝ) 1))]with y hy;exact rC y (Ś hy)
 rw[←lC uD M4];congr 1;rw[ύ (by norm_num:(0:ℝ)≤1),ϩ]
lemma gn{x:ℝ}(hx:0≤x):(∫⁻y in Â (0:ℝ) 1,À (1/(Ë 2*(1+x*y)^2)))=À (1/(Ë 2*(1+x))):=by
 have hl:=fJ;have Ī:∀y∈Ï (0:ℝ) 1,(0:ℝ)<1+x*y:=by intro y hy;nlinarith[hy.1,hy.2]
 rw[kh (f:=fun y=>1/(Ë 2*(1+x*y)^2))]
 ·congr 1;have ap:(fun y:ℝ=>1/(Ë 2*(1+x*y)^2))=fun y:ℝ=>(Ë 2)⁻¹*(1/(1+x*y)^2):=by funext y;field_simp
  rw[ap,c2,g9 x hx];field_simp
 ·apply h7 iI;·fun_prop
  ·intro y hy;exact bC hl.ne' (sR _ (Ī y hy).ne')
 ·intro y hy;positivity
lemma Ũ:(volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)=((volume:æ ℝ).restrict (Â (0:ℝ) 1)).prod ((volume:æ ℝ).restrict (Â (0:ℝ) 1)):=by rw[ev,←Į]
lemma s_:(volume:æ ((ℝ×ℝ)×ℝ×ℝ)).restrict ((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1))=((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)).prod ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):=by rw[ev,←Į]
lemma f1:é.map fj=ú:=by refine Measure.ext fun A hA=>?_;rw[Ħ ß hA,é,ú,Ė _ (ß hA),Ė _ hA,Ũ,←Set.prod_univ,←ev,gW,xi _ bG.aemeasurable,aZ hA];refine zr ?_;filter_upwards[đ (hA.inter Õ)]with x hx;exact gn hx.2.1.le
lemma vW(c:ℝ):dS (fun r:ℝ=>ç (r+c)) (volume.restrict (kL (0:ℝ) 1))=volume.restrict (kL (0:ℝ) 1):=by
 set β:=ç c with Mq;have TJ:(0:ℝ)≤β:=ŵ c;have TI:β<1:=Ŧ c;have mD:Ç (fun r:ℝ=>ç (r+c)):=(gb.add_const c).fract;have NC:∀r:ℝ,ç (r+c)=ç (r+β):=by
  intro r;have h:r+c=(r+β)+((⌊c⌋:ℤ):ℝ):=by rw[Mq,ç];ring
  rw[h,mR]
 ext S hS;rw[Ħ mD hS,Ϻ (mD hS),Ϻ hS];set P:ū ℝ:=(fun r:ℝ=>ç (r+c))⁻¹' S with hP;have ap:kL (0:ℝ) 1=kL (0:ℝ) (1-β)∪kL (1-β) 1:=(CV (by linarith) (by linarith)).symm;have hA:P∩kL (0:ℝ) (1-β)=(fun r:ℝ=>r+β)⁻¹'(S∩kL β 1):=by
  ext r;simp only[hP,Ő,ř,Gh];constructor
  ·rintro⟨hs,MR,MQ⟩;have zO:ç (r+c)=r+β:=by rw[NC];exact ck.mpr ⟨by linarith,by linarith⟩
   rw[zO]at hs;exact⟨hs,by linarith,by linarith⟩
  ·rintro⟨hs,MR,MQ⟩;have J5:(0:ℝ)≤r:=by linarith
   have J4:r<1-β:=by linarith
   have zO:ç (r+c)=r+β:=by rw[NC];exact ck.mpr ⟨by linarith,by linarith⟩
   exact⟨by rw[zO];exact hs,J5,J4⟩
 have hB:P∩kL (1-β) 1=(fun r:ℝ=>r+(β-1))⁻¹'(S∩kL 0 β):=by
  ext r;simp only[hP,Ő,ř,Gh];have zO:∀r:ℝ,1-β≤r→ r<1→ç (r+c)=r+(β-1):=by
   intro r h1 h2;rw[NC];have he:r+β=(r+(β-1))+1:=by ring
   rw[he,Int.fract_add_one];exact ck.mpr ⟨by linarith,by linarith⟩
  constructor;·rintro⟨hs,MR,MQ⟩;rw[zO r MR MQ]at hs;exact⟨hs,by linarith,by linarith⟩
  ·rintro⟨hs,MR,MQ⟩;have J5:1-β≤r:=by linarith
   have J4:r<1:=by linarith
   exact⟨by rw[zO r J5 J4];exact hs,J5,J4⟩
 have pv:gZ (P∩kL (0:ℝ) (1-β)) (P∩kL (1-β) 1):=Disjoint.mono Ϙ Ϙ BL;have Lk:Í (P∩kL (1-β) 1):=(mD hS).inter cB;have MB:P∩kL (0:ℝ) 1=(P∩kL (0:ℝ) (1-β))∪(P∩kL (1-β) 1):=by rw[ap,oR]
 rw[MB,XC pv Lk,hA,hB,EB,EB];have N7:gZ (S∩kL β 1) (S∩kL (0:ℝ) β):=Disjoint.mono Ϙ Ϙ BL.symm;have KN:S∩kL (0:ℝ) 1=(S∩kL β 1)∪(S∩kL (0:ℝ) β):=by rw[←oR,Set.union_comm,CV TJ TI.le]
 rw[KN,XC N7 (hS.inter cB)]
lemma ui:(volume:æ ℝ).restrict (Â (0:ℝ) 1)=(volume:æ ℝ).restrict (kL (0:ℝ) 1):=iK Ioo_ae_eq_Ico
lemma po(c:ℝ):dS (fun r:ℝ=>ç (r-c)) (volume.restrict (Â (0:ℝ) 1))=volume.restrict (Â (0:ℝ) 1):=by
 have DW:(fun r:ℝ=>ç (r-c))=fun r:ℝ=>ç (r+(-c)):=by funext r;rw[sub_eq_add_neg]
 rw[DW,ui];exact vW (-c)
end A9
open A9 in lemma Ee:é Ň=1:=by
 have hl:=fJ;rw[é,Ė _ ŭ,gW,Ũ,xi _ bG.aemeasurable];rw[iJ Õ (fun x hx=>gn hx.1.le),kh (f:=fun x=>1/(Ë 2*(1+x)))]
 ·have ap:(fun x:ℝ=>1/(Ë 2*(1+x)))=fun x:ℝ=>(Ë 2)⁻¹*(1/(1+x)):=by funext x;field_simp
  rw[ap,c2,tp,sW hl.ne'];simp
 ·apply h7 iI;·fun_prop
  ·intro y hy;have Lb:(0:ℝ)<1+y:=by linarith[hy.1]
   exact bC hl.ne' Lb.ne'
 ·intro y hy;have Lb:(0:ℝ)<1+y:=by linarith[hy.1]
  positivity
instance yK:İ é:=⟨Ee⟩
instance ut:İ ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):=by constructor;rw[ay];simpa[Dw]using zE
lemma bi:Ô=é.prod ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):=by rw[Ô,A9.s_,é,SB A9.bG]
instance yp:İ Ô:=by rw[bi];infer_instance
lemma Ξ(j:ℕ):Ç fun α:ℝ=>È α j:=by
 induction j with
 |zero=>exact(gb:Ç fun α:ℝ=>α)
 |succ j ih=>
  have h:(fun α:ℝ=>È α (j+1))=fun α:ℝ=>ç (È α j)⁻¹:=by funext α;rw[bk];rfl
  rw[h];exact ih.inv.fract
lemma ϯ(j:ℕ):Ç fun α:ℝ=>(Ú α j:ℝ):=by
 have h:(fun α:ℝ=>(Ú α j:ℝ))=(fun z:ℤ=>(z.toNat:ℝ))∘fun α:ℝ=>⌊(È α j)⁻¹⌋:=by funext α;rfl
 rw[h];exact Υ.comp ((Ξ j).inv.floor)
lemma uq(j:ℕ):Ç fun α:ℝ=>Ń α j:=by unfold Ń;exact Finset.measurable_prod _ fun i _=>Ξ i
lemma aU(n j:ℕ):Ç fun α:ℝ=>į α n j:=by unfold į;exact(Ù.mul (uq j)).fract
lemma rt:Ç W:=by unfold W;exact(Ss.mul (Ù.sub Ss)).div Ù
lemma tm(n j:ℕ):Ç fun α:ℝ=>ż α n j:=by
 induction j with
 |zero=>
  have h:(fun α:ℝ=>ż α n 0)=fun _:ℝ=>n:=by funext α;rfl
  rw[h];exact Ù
 |succ j ih=>
  have ba:Ç fun α:ℝ=>((ż α n j:ℕ):ℝ):=(Υ (f:=fun m:ℕ=>(m:ℝ))).comp ih;have h:(fun α:ℝ=>ż α n (j+1))=fun α:ℝ=>(⌊((ż α n j:ℕ):ℝ)*È α j⌋).toNat:=by funext α;rfl
  rw[h];exact(Υ (f:=K7)).comp ((ba.mul (Ξ j)).floor)
lemma Š:∀ᵐα∂(volume.restrict (Â (0:ℝ) 1)),Ð α:=by
 refine Pp ?_;have hc:(bt ((↑):ℚ→ℝ)).Countable:=Ι _;have h0:volume (bt ((↑):ℚ→ℝ))=0:=hc.measure_zero volume;have fY:{x:ℝ|¬Ð x}=bt ((↑):ℚ→ℝ):=by ext x;simp[Ð]
 rw[BB,fY];exact h0
namespace A1
lemma kX:0<ì:=by have h2:0<Ë 2:=Ϩ (by norm_num);have hp:(0:ℝ)<Ż^2:=xI uZ 2;exact qZ hp (by linarith)
lemma rG:94<80*ì∧80*ì<95:=by
 have YF:3.141592<Ż:=OJ;have YE:Ż<3.141593:=Real.pi_lt_d6;have hl1:0.6931471803<Ë 2:=kM;have S0:Ë 2<0.6931471808:=wC;have hd:(0:ℝ)<12*Ë 2:=by linarith
 have G8:(9.8696:ℝ)<Ż^2:=by nlinarith[uZ]
 have JZ:Ż^2<(9.869607:ℝ):=by nlinarith[uZ]
 have se:80*ì=80*Ż^2/(12*Ë 2):=by unfold ì;ring
 rw[se];constructor;·rw[Xv hd];nlinarith
 ·rw[ϖ hd];nlinarith
def aT(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ)(α:ℝ)(n j:ℕ):ℂ:=(if ê R α j=w then(1:ℂ)else 0)*è ((r:ℝ)*ù α n j+(s:ℝ)*į α n j)
def gk(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ)(z:(ℝ×ℝ)×ℝ×ℝ):ℂ:=(if Ø R z.1=w then(1:ℂ)else 0)*è ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2)
def aG(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ):ℂ:=∫z,gk R w r s z∂Ô
def EM(K:ℕ):aK (ℤ×ℤ):=î (-(K:ℤ)) (K:ℤ)×ˢî (-(K:ℤ)) (K:ℤ)
def ri{R K:ℕ}(U:Ñ R K):aK ((Ľ (2*R)→ℕ)×ℤ×ℤ):=U.aA×ˢEM K
lemma s8{R K:ℕ}(U:Ñ R K)(W:Ľ (2*R)→ℕ)(τ:ℤ→ℤ→ℂ):∑t∈ri U,U.coeff t.1 t.2.1 t.2.2*((if W=t.1 then(1:ℂ)else 0)*τ t.2.1 t.2.2)=∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),U.coeff W r s*τ r s:=by
 classical
  have Pt:∀r s:ℤ,∑w∈U.aA,U.coeff w r s*((if W=w then(1:ℂ)else 0)*τ r s)=U.coeff W r s*τ r s:=by
   intro r s;have D_:∀w∈U.aA,U.coeff w r s*((if W=w then(1:ℂ)else 0)*τ r s)=if W=w then U.coeff w r s*τ r s else 0:=by intro w _;by_cases h:W=w<;>simp[h]
   rw[ė rfl D_,Finset.sum_ite_eq];by_cases h:W∈U.aA;·simp[h]
   ·simp[h,U.coeff_support W r s h]
  rw[ri,Fx];simp only[EM,Fx];rw[e7];refine ė rfl fun r _=>?_;rw[e7];exact ė rfl fun s _=>Pt r s
lemma F'{R K:ℕ}(U:Ñ R K)(α:ℝ)(n j:ℕ):U.at α n j=∑t∈ri U,U.coeff t.1 t.2.1 t.2.2*aT R t.1 t.2.1 t.2.2 α n j:=by exact(s8 U (ê R α j) (fun r s=>è ((r:ℝ)*ù α n j+(s:ℝ)*į α n j))).symm
lemma CM{R K:ℕ}(U:Ñ R K)(z:(ℝ×ℝ)×ℝ×ℝ):U.eval z=∑t∈ri U,U.coeff t.1 t.2.1 t.2.2*gk R t.1 t.2.1 t.2.2 z:=by exact(s8 U (Ø R z.1) (fun r s=>è ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2))).symm
lemma Ť:ž è:=by unfold è;exact Complex.continuous_exp.comp (Ϲ.mul eL)
lemma cS(t:ℝ):‖è t‖=1:=by
 have h:(2*(Ż:ℂ)*bN*(t:ℂ))=((2*Ż*t:ℝ):ℂ)*bN:=by push_cast;ring
 rw[è,h,Complex.norm_exp_ofReal_mul_I]
lemma Ų(j:ℕ):Ç fun α:ℝ=>Ú α j:=by
 have h:(fun α:ℝ=>Ú α j)=K7∘fun α:ℝ=>⌊(È α j)⁻¹⌋:=by funext α;rfl
 rw[h];exact(Υ (f:=K7)).comp ((Ξ j).inv.floor)
lemma cT(n j:ℕ):Ç fun α:ℝ=>ù α n j:=by cases j with|zero=>simp only[ù];exact Ù|succ j=>simpa[ù]using aU n j
lemma nR(R:ℕ)(w:Ľ (2*R)→ℕ)(j:ℕ):Í {α:ℝ|ê R α j=w}:=by
 have h:{α:ℝ|ê R α j=w}=⋂t:Ľ (2*R),{α:ℝ|Ú α (j+(t:ℕ)-R)=w t}:=by ext α;simp only[č,ju,ê,Ex]
 rw[h];exact ň fun t=>Ų (j+(t:ℕ)-R) (measurableSet_singleton (w t))
lemma g8(R:ℕ)(w:Ľ (2*R)→ℕ):Í {z:(ℝ×ℝ)×ℝ×ℝ|Ø R z.1=w}:=by
 have h:{z:(ℝ×ℝ)×ℝ×ℝ|Ø R z.1=w}=⋂t:Ľ (2*R),{z:(ℝ×ℝ)×ℝ×ℝ|(if(t:ℕ)<R then Ú z.1.2 (R-1-(t:ℕ))else Ú z.1.1 ((t:ℕ)-R))=w t}:=by ext z;simp only[č,ju,Ø,Ex]
 rw[h];refine ň fun t=>?_;by_cases ht:(t:ℕ)<R;·simp only[ht,z3];exact((Ų (R-1-(t:ℕ))).comp ß.snd) (measurableSet_singleton (w t))
 ·simp only[ht,if_false];exact((Ų ((t:ℕ)-R)).comp ß.fst) (measurableSet_singleton (w t))
lemma kV(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ)(n j:ℕ):Ç fun α:ℝ=>aT R w r s α n j:=by
 unfold aT;refine aE ?_ ?_;·exact Ft (nR R w j) Ù Ù
 ·exact Ť.measurable.comp (((cT n j).const_mul _).add ((aU n j).const_mul _))
lemma un(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ):Ç fun z:(ℝ×ℝ)×ℝ×ℝ=>gk R w r s z:=by
 unfold gk;refine aE ?_ ?_;·exact Ft (g8 R w) Ù Ù
 ·exact Ť.measurable.comp ((Ö.fst.const_mul _).add (Ö.snd.const_mul _))
lemma oj(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ)(α:ℝ)(n j:ℕ):‖aT R w r s α n j‖≤1:=by unfold aT;rw[br,cS,ώ];by_cases h:ê R α j=w<;>simp[h]
lemma wK(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ)(z:(ℝ×ℝ)×ℝ×ℝ):‖gk R w r s z‖≤1:=by unfold gk;rw[br,cS,ώ];by_cases h:Ø R z.1=w<;>simp[h]
lemma it:Í (((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū ((ℝ×ℝ)×ℝ×ℝ)):=(Õ.prod Õ).prod (Õ.prod Õ)
lemma zF:volume (((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū ((ℝ×ℝ)×ℝ×ℝ))=1:=by simp[Į,Ϭ,Ŷ]
instance AH:ϴ Ô:=by
 constructor;rw[Ô,Ė _ ŭ,gW];have gM:∀ᵐz∂(volume.restrict (((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū ((ℝ×ℝ)×ℝ×ℝ))),À (1/(Ë 2*(1+z.1.1*z.1.2)^2))≤À (1/Ë 2):=by
  filter_upwards[đ it]with z hz;have hx:z.1.1∈Â (0:ℝ) 1:=hz.1.1;have hy:z.1.2∈Â (0:ℝ) 1:=hz.1.2;have hp:(0:ℝ)<z.1.1*z.1.2:=a0 hx.1 hy.1;have hl:(0:ℝ)<Ë 2:=Ϩ (by norm_num);have h1:(1:ℝ)≤(1+z.1.1*z.1.2)^2:=by nlinarith
  refine ģ ?_;rw[bD (by nlinarith) hl];nlinarith
 calc∫⁻z,À (1/(Ë 2*(1+z.1.1*z.1.2)^2))∂(volume.restrict (((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū ((ℝ×ℝ)×ℝ×ℝ)))≤∫⁻_,À (1/Ë 2)∂(volume.restrict (((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū ((ℝ×ℝ)×ℝ×ℝ))):=jx gM
 _=À (1/Ë 2)*1:=by rw[lintegral_const,ay,zF]
 _<⊤:=by simp[cr]
lemma uv(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ):Ĕ (fun z=>gk R w r s z) Ô:=Gl.mp (lE (un R w r s).aestronglyMeasurable 1 (Ê fun z=>wK R w r s z))
instance isFiniteMeasure_restrict_Ioo:ϴ (volume.restrict (Â (0:ℝ) 1)):=by constructor;rw[ay,Ŷ];simp
lemma o1{R K:ℕ}(U:Ñ R K):U.aF=∑t∈ri U,U.coeff t.1 t.2.1 t.2.2*aG R t.1 t.2.1 t.2.2:=by unfold Ñ.aF aG;simp only[CM U];rw[yl _ fun t _=>(uv R t.1 t.2.1 t.2.2).const_mul _];exact ė rfl fun t _=>Ĝ _ _
lemma zW{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(j:ℕ):ô α j≤ô α (j+1):=by cases j with|zero=>exact Ŭ š ö 0|succ i=>have xX:ô α (i+2)=Ú α (i+1)*ô α (i+1)+ô α i:=rfl;have h1:1≤Ú α (i+1):=Ŭ š ö (i+1);have h2:ô α (i+1)≤Ú α (i+1)*ô α (i+1):=Nat.le_mul_of_pos_left _ (by omega);rw[xX];exact û h2 (á _ _)
lemma Eo{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α):Wh (ô α):=monotone_nat_of_le_succ (zW š ö)
lemma mV{L H lam del cc A t k qt qk Q nn:ℝ}(Hf:0≤qt)(Qe:qt≤Real.exp (lam*t+del*H))(Hh:Real.exp (lam*k-del*H)≤qk)(hQ:(1/2)*Real.exp (-cc*H)*qk≤Q)(rC:Real.exp L≤nn)(ht:2*(lam*t)=L+lam*k-80*lam*H+A):qt^2≤2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*(nn*Q):=by
 have FK:0≤qk:=û (Β _).le Hh;have RM:0≤Q:=û (by positivity) hQ;have FP:0≤nn:=û (Β _).le rC;have h1:qt^2≤Real.exp (L+lam*k-80*lam*H+A+2*(del*H)):=by
  calc qt^2≤(Real.exp (lam*t+del*H))^2:=by nlinarith[Hf,Qe,(Β (lam*t+del*H)).le]
  _=Real.exp ((lam*t+del*H)+(lam*t+del*H)):=by rw[pow_two,←oX]
  _=Real.exp (L+lam*k-80*lam*H+A+2*(del*H)):=by congr 1;linarith
 have h2:(1/2)*Real.exp (L+lam*k-cc*H-del*H)≤nn*Q:=by
  have vf:(1/2)*Real.exp (-cc*H)*Real.exp (lam*k-del*H)≤Q:=û (Î Hh (by positivity)) hQ;have ap:Real.exp (L+lam*k-cc*H-del*H)=Real.exp L*Real.exp (-cc*H)*Real.exp (lam*k-del*H):=by rw[←oX,←oX];congr 1;ring
  calc(1/2)*Real.exp (L+lam*k-cc*H-del*H)=Real.exp L*((1/2)*Real.exp (-cc*H)*Real.exp (lam*k-del*H)):=by rw[ap];ring
  _≤nn*Q:=ό rC vf (by positivity) FP
 have hM:(0:ℝ)<2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H):=by positivity
 have h4:2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*((1/2)*Real.exp (L+lam*k-cc*H-del*H))=Real.exp (L+lam*k-80*lam*H+A+2*(del*H)):=by rw[show(2:ℝ)*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*((1/2)*Real.exp (L+lam*k-cc*H-del*H))=Real.exp A*(Real.exp (-(80*lam-3*del-cc)*H)*Real.exp (L+lam*k-cc*H-del*H))by ring,←oX,←oX];congr 1;ring
 calc qt^2≤Real.exp (L+lam*k-80*lam*H+A+2*(del*H)):=h1
 _=2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*((1/2)*Real.exp (L+lam*k-cc*H-del*H)):=h4.symm
 _≤2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*(nn*Q):=Î h2 hM.le
end A1
lemma ir:Ç Þ:=by unfold Þ;exact gb.inv.fract
lemma ϒ:Ç Ò:=by unfold Ò;refine Ĥ (ir.comp ß) ?_;exact(((ϯ 0).comp ß).add Ö).inv
lemma tl:Ç ak:=by unfold ak;refine Ĥ ?_ (ir.comp Ö);exact(((ϯ 0).comp Ö).add ß).inv
lemma sd:Ç ϛ:=by unfold ϛ;refine Ĥ (ϒ.comp ß) ?_;refine Ĥ (Ö.comp Ö) ?_;exact((ß.comp Ö).sub (((ϯ 0).comp (ß.comp ß)).mul (Ö.comp Ö))).fract
lemma va:Ç bO:=by unfold bO;refine Ĥ (tl.comp ß) ?_;refine Ĥ ?_ (ß.comp Ö);exact((Ö.comp Ö).add (((ϯ 0).comp (Ö.comp ß)).mul (ß.comp Ö))).fract
lemma υ{R' R:ℕ}(h:R≤R'):Ç (ď (R':=R') (R:=R) h):=by
 unfold ď;apply Ĥ;·exact Đ _ fun i=>(ĵ _).comp ß
 ·apply Ĥ;·exact Đ _ fun i=>(ĵ _).comp (ß.comp Ö)
  ·exact Đ _ fun i=>(ĵ _).comp (Ö.comp Ö)
lemma fn{R' R:ℕ}(h:R≤R')(α:ℝ)(n j:ℕ)(hj:R'+1≤j):ď h (ä R' α n j)=ä R α n j:=by
 have hd:∀i:ℕ,i<2*R+1→j+(i+(R'-R))-R'=j+i-R:=by intro i hi;omega
 have ht:∀i:ℕ,i<2*R+2→j+(i+(R'-R))-R'-1=j+i-R-1:=by intro i hi;omega
 simp only[ď,ä,Jq,Ja];refine⟨funext fun i=>?_,funext fun i=>?_,funext fun i=>?_⟩;·rw[hd i i.isLt]
 ·rw[hd i i.isLt]
 ·rw[ht i i.isLt]
lemma nD{R' R:ℕ}(h:R≤R')(z:à):ď h (Ó R' z)=Ó R z:=by
 have hd:∀i:ℕ,((i+(R'-R):ℕ):ℤ)-(R':ℤ)=(i:ℤ)-(R:ℤ):=by intro i;omega
 have ht:∀i:ℕ,((i+(R'-R):ℕ):ℤ)-(R':ℤ)-1=(i:ℤ)-(R:ℤ)-1:=by intro i;omega
 simp only[ď,Ó,Jq,Ja];refine⟨funext fun i=>?_,funext fun i=>?_,funext fun i=>?_⟩;·rw[hd i]
 ·rw[hd i]
 ·rw[ht i]
lemma b_(t:ℤ):Ç (Ý t):=by
 by_cases h:(0:ℤ)≤t
 ·have he:Ý t=ϛ^[t.toNat]:=by funext z;simp[Ý,h]
  rw[he];exact sd.iterate _
 ·have he:Ý t=bO^[(-t).toNat]:=by funext z;simp[Ý,h]
  rw[he];exact va.iterate _
lemma ĳ(R:ℕ):Ç (Ó R):=by
 unfold Ó;apply Ĥ;·exact Đ _ fun i=>(A1.Ų 0).comp (ß.comp (ß.comp (b_ _)))
 ·apply Ĥ;·exact Đ _ fun i=>ß.comp (ß.comp (b_ _))
  ·exact Đ _ fun i=>Ö.comp (Ö.comp (b_ _))
instance wQ(R:ℕ):İ (ò R):=by show İ (Ô.map (Ó R));exact wr (ĳ R).aemeasurable
lemma cI{R' R:ℕ}(h:R≤R'):(ò R').map (ď h)=ò R:=by rw[ò,ò,dp (υ h) (ĳ R')];congr 1;exact funext fun z=>nD h z
lemma aO(R:ℕ)(t:ℤ):Ç fun w:Ì R=>wA w t:=by
 by_cases h:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1;·simp only[wA,bZ h];exact(ĵ _).comp ß
 ·simp only[wA,Pd h];exact Ù
lemma cK(R:ℕ)(t:ℤ):Ç fun w:Ì R=>wX w t:=by
 by_cases h:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1;·simp only[wX,bZ h];exact(ĵ _).comp (ß.comp Ö)
 ·simp only[wX,Pd h];exact Ù
lemma Γ(R:ℕ)(t:ℤ):Ç fun w:Ì R=>eM w t:=by
 by_cases h:0≤t+(R:ℤ)+1∧t+(R:ℤ)+1<2*(R:ℤ)+2;·simp only[eM,bZ h];exact(ĵ _).comp (Ö.comp Ö)
 ·simp only[eM,Pd h];exact Ù
lemma Ě(R n j:ℕ):Ç fun α:ℝ=>ä R α n j:=by
 unfold ä;apply Ĥ;·exact Đ _ fun i=>A1.Ų _
 ·apply Ĥ;·exact Đ _ fun i=>Ξ _
  ·exact Đ _ fun i=>aU n _
lemma rr(R:ℕ)(k:ℕ):Ç fun w:Ì R=>ſ R w k:=by induction k with|zero=>simp only[ſ];exact Ù|succ k ih=>have ba:Ç fun w:Ì R=>((ſ R w k:ℤ):ℝ):=(Υ (f:=fun m:ℤ=>(m:ℝ))).comp ih;have:Ç fun w:Ì R=>wX w (-(R:ℤ)+k)*(((ſ R w k:ℤ):ℝ)+eM w (-(R:ℤ)+k-1))-eM w (-(R:ℤ)+k):=((cK R _).mul (ba.add (Γ R _))).sub (Γ R _);simpa[ſ,e4]using this.ceil
namespace B3
lemma da{u v:ℝ}(hu:0<u)(h:u<v):v⁻¹<u⁻¹:=by by_contra hc;push_neg at hc;have h2:=BI (xJ.mpr hu) hc;rw[gD,gD]at h2;linarith
def ai(a:ℕ):ū ℝ:=Â (((a:ℝ)+1)⁻¹) (((a:ℝ))⁻¹)
lemma eV(a:ℕ):Í (ai a):=Õ
lemma pm{a:ℕ}(ha:1≤a):(1:ℝ)≤(a:ℝ):=by exact_mod_cast ha
lemma oI{a:ℕ}{x:ℝ}(hx:x∈ai a):0<x:=V8 (by positivity) hx.1
lemma uX{a:ℕ}{x:ℝ}(hx:x∈ai a):(a:ℝ)<x⁻¹:=by have h:=da (oI hx) hx.2;rwa[gD]at h
lemma uY{a:ℕ}{x:ℝ}(hx:x∈ai a):x⁻¹<(a:ℝ)+1:=by
 have Ī:(0:ℝ)<((a:ℝ)+1)⁻¹:=by positivity
 have h:=da Ī hx.1;rwa[gD]at h
lemma z1{a:ℕ}(ha:1≤a):ai a⊆Â (0:ℝ) 1:=by intro x hx;refine⟨oI hx,Ł hx.2 (mf (pm ha))⟩
lemma iz{a:ℕ}{x:ℝ}(hx:x∈ai a):⌊x⁻¹⌋=(a:ℤ):=by
 rw[jT];refine⟨ka ?_,?_⟩;·exact_mod_cast uX hx
 ·push_cast;exact uY hx
lemma f7{a:ℕ}{x:ℝ}(hx:x∈ai a):Ú x 0=a:=by have h:⌊x⁻¹⌋=(a:ℤ):=iz hx;simp only[Ú,oA,h];exact ym a
lemma o'{a:ℕ}{x:ℝ}(hx:x∈ai a):Þ x=x⁻¹-(a:ℝ):=by simp[Þ,ç,iz hx]
lemma sj{a b:ℕ}(tH:a≠b):gZ (ai a) (ai b):=by rw[ϳ];intro x Mv TW;exact tH (by rw[←f7 Mv,←f7 TW])
def B'(a:ℕ)(x:ℝ):ℝ:=x⁻¹-(a:ℝ)
def De(a:ℕ)(y:ℝ):ℝ:=((a:ℝ)+y)⁻¹
lemma on{a:ℕ}{x:ℝ}(hx:x∈ai a)(y:ℝ):Ò (x,y)=(B' a x,De a y):=by simp only[Ò,B',De];rw[o' hx,f7 hx]
lemma tO{a:ℕ}(ha:1≤a){y:ℝ}(hy:y∈Â (0:ℝ) 1):De a y∈ai a:=by
 have hA:(1:ℝ)≤(a:ℝ):=pm ha;have h0:(0:ℝ)<(a:ℝ):=by linarith
 have h1:(0:ℝ)<(a:ℝ)+y:=by linarith[hy.1]
 exact⟨da h1 (by linarith[hy.2]),da h0 (by linarith[hy.1])⟩
lemma xt{a:ℕ}{x:ℝ}(hx:x∈ai a):B' a x∈Â (0:ℝ) 1:=by have h1:=uX hx;have h2:=uY hx;exact⟨by simp only[B'];linarith,by simp only[B'];linarith⟩
lemma FD{a:ℕ}(ha:1≤a):B' a '' ai a=Â (0:ℝ) 1:=by
 ext u;constructor;·rintro⟨x,hx,rfl⟩;exact xt hx
 ·intro hu;refine⟨De a u,tO ha hu,?_⟩;simp only[B',De,gD];ring
lemma F_{a:ℕ}(ha:1≤a):De a '' Â (0:ℝ) 1=ai a:=by
 ext v;constructor;·rintro⟨y,hy,rfl⟩;exact tO ha hy
 ·intro hv;refine⟨B' a v,xt hv,?_⟩;simp only[B',De];rw[show(a:ℝ)+(v⁻¹-(a:ℝ))=v⁻¹by ring,gD]
lemma yF(a:ℕ):OP (B' a) (ai a):=by intro x hx y _ wv;simp only[B'];have:=BI (oI hx) wv;linarith
lemma zf(a:ℕ):OP (De a) (Â (0:ℝ) 1):=by intro x hx y _ wv;simp only[De];exact BI (by linarith[hx.1,ϫ (α:=ℝ) a]) (by linarith)
lemma yE{a:ℕ}{x:ℝ}(hx:x≠0):cF (B' a) (-((x^2)⁻¹)) x:=by have h:cF (fun t:ℝ=>t⁻¹-(a:ℝ)) (-((x^2)⁻¹)) x:=(hasDerivAt_inv hx).sub_const ((a:ℝ));exact h
lemma ze{a:ℕ}{y:ℝ}(hy:(a:ℝ)+y≠0):cF (De a) (-((((a:ℝ)+y)^2)⁻¹)) y:=by
 have h1:cF (fun t:ℝ=>(a:ℝ)+t) 1 y:=by simpa using(ge y).const_add ((a:ℝ))
 have h2:cF (fun t:ℝ=>((a:ℝ)+t)⁻¹) (-1/((a:ℝ)+y)^2) y:=h1.inv hy;have h3:cF (fun t:ℝ=>((a:ℝ)+t)⁻¹) (-((((a:ℝ)+y)^2)⁻¹)) y:=by rw[show-((((a:ℝ)+y)^2)⁻¹)=-1/((a:ℝ)+y)^2 by rw[neg_div,kH]];exact h2
 exact h3
lemma u8{a x y:ℝ}(hx:x≠0)(S7:a+y≠0):1+(x⁻¹-a)*(a+y)⁻¹=(1+x*y)/(x*(a+y)):=by field_simp;ring
def dens(p:ℝ×ℝ):ℝ≥0∞:=À (1/(Ë 2*(1+p.1*p.2)^2))
lemma jV:Ç dens:=A9.bG
lemma Bl{a:ℕ}(ha:1≤a){x y:ℝ}(hx:x∈ai a)(hy:y∈Â (0:ℝ) 1):À ((x^2)⁻¹)*À ((((a:ℝ)+y)^2)⁻¹)*dens (B' a x,De a y)=dens (x,y):=by
 have hA:(1:ℝ)≤(a:ℝ):=pm ha;have qe:0<x:=oI hx;have GV:x≠0:=qe.ne';have S7:(0:ℝ)<(a:ℝ)+y:=by linarith[hy.1]
 have LB:(a:ℝ)+y≠0:=S7.ne';have mE:(0:ℝ)<Ë 2:=A9.fJ;have UB:Ë 2≠0:=mE.ne';have wv:(0:ℝ)<1+x*y:=by nlinarith[hy.1,hy.2,qe]
 have Wy:(1:ℝ)+x*y≠0:=wv.ne';simp only[dens,B',De];rw[←ĕ (by positivity),←ĕ (by positivity)];congr 1;rw[u8 GV LB];have sf:x*((a:ℝ)+y)≠0:=bC GV LB;field_simp
lemma qm(A B:ū ℝ):(volume:æ (ℝ×ℝ)).restrict (A×ˢB)=((volume:æ ℝ).restrict A).prod ((volume:æ ℝ).restrict B):=by rw[ev,←Į]
lemma xc{a:ℕ}(ha:1≤a){F:ℝ×ℝ→ℝ≥0∞}(hF:Ç F):∫⁻p in ai a×ˢÂ (0:ℝ) 1,dens p*F (Ò p)=∫⁻q in Â (0:ℝ) 1×ˢai a,dens q*F q:=by
 have hA:(1:ℝ)≤(a:ℝ):=pm ha;have hL:∫⁻p in ai a×ˢÂ (0:ℝ) 1,dens p*F (Ò p)=∫⁻x in ai a,∫⁻y in Â (0:ℝ) 1,dens (x,y)*F (Ò (x,y)):=by rw[qm];exact xi _ ((jV.mul (hF.comp ϒ)).aemeasurable)
 have hR:∫⁻q in Â (0:ℝ) 1×ˢai a,dens q*F q=∫⁻u in Â (0:ℝ) 1,∫⁻v in ai a,dens (u,v)*F (u,v):=by rw[qm];exact xi _ ((jV.mul hF).aemeasurable)
 have MY:∀H:ℝ→ℝ≥0∞,(∫⁻u in Â (0:ℝ) 1,H u)=∫⁻x in ai a,À ((x^2)⁻¹)*H (B' a x):=by intro H;have se:=aR (s:=ai a) (f:=B' a) (f':=fun x=>-((x^2)⁻¹)) (eV a) (fun x hx=>(yE (a:=a) (oI hx).ne').hasDerivWithinAt) (yF a) H;rw[FD ha]at se;rw[se];simp only[Df]
 have vf:∀u:ℝ,(∫⁻v in ai a,dens (u,v)*F (u,v))=∫⁻y in Â (0:ℝ) 1,À ((((a:ℝ)+y)^2)⁻¹)*(dens (u,De a y)*F (u,De a y)):=by
  intro u;have hd:∀y∈Â (0:ℝ) 1,HasDerivWithinAt (De a) ((fun t:ℝ=>-((((a:ℝ)+t)^2)⁻¹)) y) (Â (0:ℝ) 1) y:=by
   intro y hy;exact(ze (a:=a) (by
    have:(0:ℝ)<(a:ℝ)+y:=by linarith[hy.1]
    exact this.ne')).hasDerivWithinAt
  have se:=aR (s:=Â (0:ℝ) 1) (f:=De a) (f':=fun t:ℝ=>-((((a:ℝ)+t)^2)⁻¹)) Õ hd (zf a) (fun v=>dens (u,v)*F (u,v));rw[F_ ha]at se;rw[se];simp only[Df]
 rw[hL,hR,MY (fun u=>∫⁻v in ai a,dens (u,v)*F (u,v))];refine iJ (eV a) (fun x hx=>?_);rw[vf (B' a x),←lintegral_const_mul' _ _ Ŝ];refine iJ Õ (fun y hy=>?_);rw[on hx y,←gT,←gT,Bl ha hx hy]
lemma nt:(⋃n:ℕ,ai (n+1))=ᵐ[volume]Â (0:ℝ) 1:=by
 have ds:(⋃n:ℕ,ai (n+1))⊆Â (0:ℝ) 1:=Set.iUnion_subset (fun n=>z1 (by omega));have A':Â (0:ℝ) 1\(⋃n:ℕ,ai (n+1))⊆bt (fun m:ℕ=>((m:ℝ))⁻¹):=by
  rintro x⟨hx,TP⟩;have qe:(0:ℝ)<x:=hx.1;have Ce:(1:ℝ)<x⁻¹:=by have:=da qe hx.2;rwa[I4]at this
  have NA:(1:ℤ)≤⌊x⁻¹⌋:=jR.mpr (by exact_mod_cast Ce.le);set m:ℕ:=⌊x⁻¹⌋.toNat with hm;have Hy:((m:ℕ):ℝ)=((⌊x⁻¹⌋:ℤ):ℝ):=by rw[hm];exact_mod_cast Ϫ (by omega)
  have xw:1≤ m:=by omega
  have v7:((m:ℕ):ℝ)≤x⁻¹:=by rw[Hy];exact l6 _
  have QS:x⁻¹<((m:ℕ):ℝ)+1:=by rw[Hy];exact Gp _
  have Cr:(0:ℝ)<(m:ℝ):=by
   have:(1:ℝ)≤(m:ℝ):=by exact_mod_cast xw
   linarith
  have TR:x≤((m:ℝ))⁻¹:=by have:=BI Cr v7;rwa[gD]at this
  have TT:(((m:ℝ))+1)⁻¹<x:=by have:=da (xJ.mpr qe) QS;rwa[gD]at this
  rcases V9 TR with wx|xz
  ·exfalso;refine TP (bB.mpr ⟨m-1,?_⟩);have kz:m-1+1=m:=by omega
   rw[kz];exact⟨TT,wx⟩
  ·exact⟨m,xz.symm⟩
 refine jc.mpr ⟨?_,?_⟩;·rw[Jo.mpr ds,yw]
 ·exact œ A' ((Ι _).measure_zero _)
lemma xR{A B C:ū ℝ}(h:A=ᵐ[volume]B):(A×ˢC)=ᵐ[volume](B×ˢC):=by
 rw[jc]at h⊢;constructor
 ·refine œ (?_:(A×ˢC)\(B×ˢC)⊆(A\B)×ˢC) ?_;·rintro⟨x,y⟩⟨⟨hx,hy⟩,v3⟩;exact⟨⟨hx,fun hb=>v3 ⟨hb,hy⟩⟩,hy⟩
  ·rw[Į,Ϭ,h.1,zero_mul]
 ·refine œ (?_:(B×ˢC)\(A×ˢC)⊆(B\A)×ˢC) ?_;·rintro⟨x,y⟩⟨⟨hx,hy⟩,v3⟩;exact⟨⟨hx,fun hb=>v3 ⟨hb,hy⟩⟩,hy⟩
  ·rw[Į,Ϭ,h.2,zero_mul]
lemma wH{A B C:ū ℝ}(h:A=ᵐ[volume]B):(C×ˢA)=ᵐ[volume](C×ˢB):=by
 rw[jc]at h⊢;constructor
 ·refine œ (?_:(C×ˢA)\(C×ˢB)⊆C×ˢ(A\B)) ?_;·rintro⟨x,y⟩⟨⟨hx,hy⟩,v3⟩;exact⟨hx,⟨hy,fun hb=>v3 ⟨hx,hb⟩⟩⟩
  ·rw[Į,Ϭ,h.1,mul_zero]
 ·refine œ (?_:(C×ˢB)\(C×ˢA)⊆C×ˢ(B\A)) ?_;·rintro⟨x,y⟩⟨⟨hx,hy⟩,v3⟩;exact⟨hx,⟨hy,fun hb=>v3 ⟨hx,hb⟩⟩⟩
  ·rw[Į,Ϭ,h.2,mul_zero]
lemma py{A:ū (ℝ×ℝ)}(hA:Í A):é A=∫⁻p in A∩(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1),dens p:=by simp only[é];rw[Ė _ hA,aZ hA];rfl
lemma lF{T A:ū (ℝ×ℝ)}(hA:Í A)(g:ℝ×ℝ→ℝ≥0∞):∫⁻p in T∩A,g p=∫⁻p in T,g p*A.indicator (fun _=>1) p:=by
 have AR:∀p,g p*A.indicator (fun _=>(1:ℝ≥0∞)) p=A.indicator g p:=by
  intro p;by_cases h:p∈A;·simp[Ă h]
  ·simp[ă h]
 simp_rw[AR];rw[yk hA,aZ hA,eJ]
lemma Ζ:ś Ò é é:=by
 refine⟨ϒ,?_⟩;refine Measure.ext (fun S hS=>?_);rw[Ħ ϒ hS];have rz:Í (Ò⁻¹' S):=ϒ hS;rw[py rz,py hS];have YS:∀n:ℕ,Í ((ai (n+1)×ˢÂ (0:ℝ) 1)∩Ò⁻¹' S):=fun n=>((eV _).prod Õ).inter rz;have YR:∀n:ℕ,Í ((Â (0:ℝ) 1×ˢai (n+1))∩S):=fun n=>(Õ.prod (eV _)).inter hS;have Zu:z_ (s4 gZ (fun n:ℕ=>(ai (n+1)×ˢÂ (0:ℝ) 1)∩Ò⁻¹' S)):=by intro m n Hv;rw[s4,ϳ];rintro⟨x,y⟩⟨⟨hx,_⟩,_⟩⟨⟨ww,_⟩,_⟩;exact(ϳ.mp (sj (by omega:m+1≠n+1))) hx ww
 have Zt:z_ (s4 gZ (fun n:ℕ=>(Â (0:ℝ) 1×ˢai (n+1))∩S)):=by intro m n Hv;rw[s4,ϳ];rintro⟨x,y⟩⟨⟨_,hy⟩,_⟩⟨⟨_,AM⟩,_⟩;exact(ϳ.mp (sj (by omega:m+1≠n+1))) hy AM
 have Zn:(((Ò⁻¹' S)∩(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū (ℝ×ℝ))=ᵐ[volume]((⋃n:ℕ,(ai (n+1)×ˢÂ (0:ℝ) 1)∩Ò⁻¹' S):ū (ℝ×ℝ)):=by have h1:(((Ò⁻¹' S)∩(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū (ℝ×ℝ))=ᵐ[volume](((Ò⁻¹' S)∩((⋃n:ℕ,ai (n+1))×ˢÂ (0:ℝ) 1)):ū (ℝ×ℝ)):=To (Filter.EventuallyEq.refl _ (Ò⁻¹' S)) (xR nt).symm;refine h1.trans (uc ?_);rw[Set.iUnion_prod_const,zl];exact K4 (fun n=>eJ _ _)
 have Zm:((S∩(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū (ℝ×ℝ))=ᵐ[volume]((⋃n:ℕ,(Â (0:ℝ) 1×ˢai (n+1))∩S):ū (ℝ×ℝ)):=by have h1:((S∩(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū (ℝ×ℝ))=ᵐ[volume]((S∩(Â (0:ℝ) 1×ˢ(⋃n:ℕ,ai (n+1)))):ū (ℝ×ℝ)):=To (Filter.EventuallyEq.refl _ S) (wH nt).symm;refine h1.trans (uc ?_);rw[Set.prod_iUnion,zl];exact K4 (fun n=>eJ _ _)
 rw[zq Zn,zq Zm,By YS Zu,By YR Zt];refine zj (fun n=>?_);rw[lF rz,lF hS];have zT:∀p:ℝ×ℝ,(Ò⁻¹' S).indicator (fun _=>(1:ℝ≥0∞)) p=S.indicator (fun _=>(1:ℝ≥0∞)) (Ò p):=by
  intro p;by_cases h:Ò p∈S;·simp[Ă,h,ř]
  ·simp[ă,h,ř]
 simp_rw[zT];exact xc (by omega) (Ù.indicator hS)
lemma F8(p:ℝ×ℝ):dens (Prod.swap p)=dens p:=by simp only[dens,Prod.fst_swap,Prod.snd_swap];rw[ng p.2 p.1]
lemma tf:(Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹'(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)=Â (0:ℝ) 1×ˢÂ (0:ℝ) 1:=by ext⟨x,y⟩;simp only[ř,Prod.swap_prod_mk,l0];exact and_comm
lemma rl{T:ū (ℝ×ℝ)}(hT:Í T):∫⁻p in(Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹' T,dens p=∫⁻q in T,dens q:=by
 have Jf:ś (Prod.swap:ℝ×ℝ→ℝ×ℝ) volume volume:=by rw[Į];exact dX
 have AR:∀p:ℝ×ℝ,(T.indicator dens) (Prod.swap p)=((Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹' T).indicator dens p:=by
  intro p;by_cases h:Prod.swap p∈T;·have h':p∈(Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹' T:=h;rw[Ă h,Ă h',F8]
  ·have h':p∉(Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹' T:=h;rw[ă h,ă h']
 calc∫⁻p in(Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹' T,dens p=∫⁻p,((Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹' T).indicator dens p:=(yk (vB hT) _).symm
 _=∫⁻p,(T.indicator dens) (Prod.swap p):=by simp_rw[AR]
 _=∫⁻q,T.indicator dens q:=Jf.lintegral_comp (jV.indicator hT)
 _=∫⁻q in T,dens q:=yk hT _
lemma gl:ś (Prod.swap:ℝ×ℝ→ℝ×ℝ) é é:=by refine⟨vB,Measure.ext (fun S hS=>?_)⟩;rw[Ħ vB hS,py (vB hS),py hS];rw[show((Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹' S)∩(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)=(Prod.swap:ℝ×ℝ→ℝ×ℝ)⁻¹'(S∩(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1))by rw[Set.preimage_inter,tf]];exact rl (hS.inter (Õ.prod Õ))
lemma vS:ak=(Prod.swap:ℝ×ℝ→ℝ×ℝ)∘Ò∘(Prod.swap:ℝ×ℝ→ℝ×ℝ):=by funext p;simp[ak,Ò,Function.comp]
lemma dz:ś ak é é:=by rw[vS];exact gl.comp (Ζ.comp gl)
end B3
namespace A0
def Č(x:ℝ):ℕ:=(eP x).toNat
lemma fi{x:ℝ}(hx:x∈jP (0:ℝ) 1):0<eP x:=by
 have Ce:(1:ℝ)≤x⁻¹:=by rw[rS (by positivity) hx.1];simpa only[I4]using hx.2
 have Nz:(1:ℤ)≤⌊x⁻¹⌋:=jR.mpr (by simpa using Ce);simpa only[eP]using Ł (by norm_num:(0:ℤ)<1) Nz
lemma dc{x:ℝ}(hx:x∈jP (0:ℝ) 1):(Č x:ℤ)=eP x:=by unfold Č;exact Ϫ (fi hx).le
lemma k7{x:ℝ}(hx:x∈jP (0:ℝ) 1):0<Č x:=by rw[←Int.ofNat_lt];simpa only[Int.ofNat_zero,dc hx]using fi hx
end A0
section
open scoped symmDiff
namespace A0
def ī(n:ℕ)(x:ℝ):ℝ:=(Þ^[n]) x
def dE(n:ℕ)(x:ℝ):ℕ:=Č (ī n x)
lemma jW(x:ℝ):ī 0 x=x:=by simp[ī]
lemma x0(n:ℕ)(x:ℝ):ī (n+1) x=Þ (ī n x):=by simp[ī,ü]
lemma en(n:ℕ):Ç (ī n):=by exact a4.iterate n
end A0
end
namespace A0
def Æ(q:ℕ)(y:ℝ):ℝ:=(1+y)/(((q:ℝ)+y)*((q:ℝ)+y+1))
lemma nQ(q:ℕ):Ç (Æ q):=by unfold Æ;fun_prop
lemma ζ(q:ℕ):Ç fun y=>À (Æ q y):=(nQ q).ennreal_ofReal
lemma ţ{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ï (0:ℝ) 1):0<Æ q y:=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have rB:0<1+y:=by linarith[hy.1]
 have Kw:0<(q:ℝ)+y:=by linarith[hy.1]
 have Kv:0<(q:ℝ)+y+1:=by linarith
 unfold Æ;exact qZ rB (a0 Kw Kv)
lemma eU{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ï (0:ℝ) 1):1/(((q:ℝ)+1)*((q:ℝ)+2))≤Æ q y:=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have uS:(1:ℝ)≤q:=by exact_mod_cast hq
 have DM:0<(q:ℝ)+1:=by positivity
 have OZ:0<(q:ℝ)+2:=by positivity
 have Gv:0<(q:ℝ)+y:=by linarith[hy.1]
 have zQ:0<(q:ℝ)+y+1:=by linarith
 have Uh:0≤(q:ℝ)^2*y:=ï (ϋ _) hy.1;have J6:0≤(q:ℝ)*y:=ï nW.le hy.1;have Wv:0≤y*(1-y):=ï hy.1 (by linarith[hy.2]);unfold Æ;rw[bD (a0 DM OZ) (a0 Gv zQ)];nlinarith
lemma f6{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ï (0:ℝ) 1):Æ q y≤2/((q:ℝ)*((q:ℝ)+1)):=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have DM:0<(q:ℝ)+1:=by positivity
 have Gv:0<(q:ℝ)+y:=by linarith[hy.1]
 have zQ:0<(q:ℝ)+y+1:=by linarith
 have OY:0≤(q:ℝ)^2*(1-y):=ï (ϋ _) (by linarith[hy.2]);have J6:0≤(q:ℝ)*y:=ï nW.le hy.1;have Ww:0≤y^2:=ϋ y;unfold Æ;rw[bD (a0 Gv zQ) (a0 nW DM)];nlinarith
lemma eR{q:ℕ}(hq:0<q):2/((q:ℝ)*((q:ℝ)+1))≤6*(1/(((q:ℝ)+1)*((q:ℝ)+2))):=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have uS:(1:ℝ)≤q:=by exact_mod_cast hq
 have DM:0<(q:ℝ)+1:=by positivity
 have OZ:0<(q:ℝ)+2:=by positivity
 have h:2/((q:ℝ)*((q:ℝ)+1))≤6/(((q:ℝ)+1)*((q:ℝ)+2)):=by rw[bD (a0 nW DM) (a0 DM OZ)];nlinarith[ï (by linarith:0≤(q:ℝ)+1) (by linarith:0≤2*(q:ℝ)-2)]
 simpa only[ni,bY]using h
lemma n0{q:ℕ}(hq:0<q){y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):Æ q y≤6*Æ q z:=by
 calc Æ q y≤2/((q:ℝ)*((q:ℝ)+1)):=f6 hq hy
 _≤6*(1/(((q:ℝ)+1)*((q:ℝ)+2))):=eR hq
 _≤6*Æ q z:=by gcongr;exact eU hq hz
lemma jl(n:ℕ){y:ℝ}(hy:0≤y):Æ (n+1) y=(1+y)*(1/((n:ℝ)+1+y)-1/((n:ℝ)+2+y)):=by
 have dr:(n:ℝ)+1+y≠0:=by positivity
 have fk:(n:ℝ)+2+y≠0:=by positivity
 unfold Æ;norm_num only[c9,eg];field_simp;ring
lemma aD(y:ℝ)(hy:y∈Ï (0:ℝ) 1):HasSum (fun n:ℕ=>Æ (n+1) y) 1:=by
 have kj:HasSum (fun n:ℕ=>1/((n:ℝ)+1+y)-1/((n:ℝ)+2+y)) (1/(1+y)):=by
  rw[z5]
  ·have aa:ë (fun n:ℕ=>1/((n:ℝ)+1+y)) ĸ (nhds 0):=by
    have dB:ë (fun n:ℕ=>(n:ℝ)+1+y) ĸ ĸ:=by simpa only[GB]using(BT _ (1+y) eH)
    simpa only[kH,ph]using tendsto_inv_atTop_zero.comp dB
   have T8:(fun N:ℕ=>∑n∈õ N,(1/((n:ℝ)+1+y)-1/((n:ℝ)+2+y)))=fun N:ℕ=>1/(1+y)-1/((N:ℝ)+1+y):=by
    funext N;calc(∑n∈õ N,(1/((n:ℝ)+1+y)-1/((n:ℝ)+2+y)))=∑n∈õ N,(1/((n:ℝ)+1+y)-1/(((n+1:ℕ):ℝ)+1+y)):=by apply ė rfl;intro n _hn;congr 2;norm_num[c9];ring
    _=1/(((0:ℕ):ℝ)+1+y)-1/((N:ℝ)+1+y):=s5 (fun n:ℕ=>1/((n:ℝ)+1+y)) N
    _=1/(1+y)-1/((N:ℝ)+1+y):=by norm_num
   rw[T8];simpa only[c8]using(fc.sub aa:ë (fun N:ℕ=>1/(1+y)-1/((N:ℝ)+1+y)) ĸ (nhds (1/(1+y)-0)))
  ·intro n;have O0:(0:ℝ)≤n:=ϫ n;have dr:0<(n:ℝ)+1+y:=by linarith[hy.1]
   have lq:(n:ℝ)+1+y≤(n:ℝ)+2+y:=by linarith
   exact vs.mpr (bS dr lq)
 have J2:=kj.mul_left (1+y);convert! J2 using 1;·funext n;exact jl n hy.1
 ·have Lb:1+y≠0:=by linarith[hy.1]
  field_simp
def Ģ(f:ℝ→ℝ)(y:ℝ):ℝ:=∑' n:ℕ,Æ (n+1) y*f (Á (n+1) y)
def Θ(q:ℕ)(y:ℝ):ℝ:=1/(Ë 2*((q:ℝ)+y)*((q:ℝ)+y+1))
lemma aw{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ï (0:ℝ) 1):Θ q y=Æ q y*Ē y:=by
 have mE:Ë 2≠0:=Ϸ (Ϩ (by norm_num));have Gv:(q:ℝ)+y≠0:=by
  have nW:(0:ℝ)<q:=by exact_mod_cast hq
  linarith[hy.1]
 have zQ:(q:ℝ)+y+1≠0:=by linarith[hy.1]
 have Lb:1+y≠0:=by linarith[hy.1]
 unfold Θ Æ Ē;field_simp
lemma fM{q:ℕ}{y:ℝ}(dB:(q:ℝ)+y≠0):cF (Á q) (-1/(((q:ℝ)+y)^2)) y:=by unfold Á;convert!(oQ y (1:ℝ)).div ((oQ y (q:ℝ)).add (ge y)) dB using 1;simp only[eu,id_eq];field_simp[dB];ring
lemma ϣ{q:ℕ}(hq:0<q){s:ū ℝ}(hs:s⊆Ï (0:ℝ) 1):OP (Á q) s:=(ff q hq).antitoneOn.mono hs
lemma b5{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ï (0:ℝ) 1):1/(((q:ℝ)+y)^2)*Ē (Á q y)=Θ q y:=by
 have mE:Ë 2≠0:=Ϸ (Ϩ (by norm_num));have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have Gv:(q:ℝ)+y≠0:=by linarith[hy.1]
 have zQ:(q:ℝ)+y+1≠0:=by linarith[hy.1]
 unfold Ē Á Θ;field_simp
lemma a6{q:ℕ}(hq:0<q){s:ū ℝ}(hs:s⊆Ï (0:ℝ) 1):Á q '' s⊆jP (0:ℝ) 1:=by
 rintro _⟨y,hy,rfl⟩;have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have uS:(1:ℝ)≤q:=by exact_mod_cast hq
 have dB:0<(q:ℝ)+y:=by linarith[(hs hy).1]
 unfold Á;constructor;·exact BG.mpr dB
 ·exact(rT dB).2 (by linarith[(hs hy).1])
lemma aH{q:ℕ}(hq:0<q){s:ū ℝ}(zv:Í s)(hs:s⊆Ï (0:ℝ) 1):Í (Á q '' s):=zv.image_of_antitoneOn (ϣ hq hs)
lemma iW{q:ℕ}(hq:0<q){s:ū ℝ}(zv:Í s)(hs:s⊆Ï (0:ℝ) 1):Å (Á q '' s)=∫⁻y in s,À (Θ q y)∂volume:=by
 have t5:=aH hq zv hs;have HO:=a6 hq hs;rw[ξ,Ė _ t5];calc(∫⁻x in Á q '' s,χ x∂volume)=∫⁻x in Á q '' s,À (Ē x)∂volume:=by apply iJ t5;intro x hx;exact aW (HO hx)
 _=∫⁻y in s,À (1/(((q:ℝ)+y)^2))*À (Ē (Á q y))∂volume:=by
  have Ba:=aR (f:=Á q) (f':=fun y:ℝ=>-1/(((q:ℝ)+y)^2)) zv (fun y hy=>by
   have nW:(0:ℝ)<q:=by exact_mod_cast hq
   exact(fM (q:=q) (y:=y) (by linarith[(hs hy).1])).hasDerivWithinAt) (ϣ hq hs) (fun x=>À (Ē x));simpa only[neg_div,Df]using Ba
 _=∫⁻y in s,À (Θ q y)∂volume:=by apply iJ zv;intro y hy;have k1:y∈Ï (0:ℝ) 1:=hs hy;change À (1/(((q:ℝ)+y)^2))*À (Ē (Á q y))=À (Θ q y);rw[←ĕ (by positivity:0≤1/(((q:ℝ)+y)^2))];congr 1;exact b5 hq k1
lemma lL:Å (kL (0:ℝ) 1)=1:=by
 have h0:∀ᵐx∂Å,x∉({0}:ū ℝ):=Ž.mp (f3 0);have h1:∀ᵐx∂Å,x∉({1}:ū ℝ):=Ž.mp (f3 1);calc
 Å (kL (0:ℝ) 1)=Å (jP (0:ℝ) 1):=by
  apply lD;filter_upwards[h0,h1]with x qe tt;simp only[jw]at qe tt;apply O';constructor;·intro hx;exact⟨cC hx.1 (Ne.symm qe),hx.2.le⟩
  ·intro hx;exact⟨hx.1.le,cC hx.2 tt⟩
 _=1:=k5
lemma d_{q:ℕ}(hq:0<q):Á q '' kL (0:ℝ) 1=ó q:=by simpa using(Ş Ň q hq).symm
lemma ϰ{q:ℕ}(hq:0<q){s:ū ℝ}(zv:Í s)(hs:s⊆Ï (0:ℝ) 1):Å (Á q '' s)=∫⁻y in s,À (Æ q y)∂Å:=by
 rw[iW hq zv hs,ξ,gV volume c' (ζ q) zv];have fL:volume.restrict s ({0}:ū ℝ)=0:=by rw[Ϻ (measurableSet_singleton 0)];exact œ ϧ (measure_singleton 0)
 have Im:∀ᵐy∂volume.restrict s,y∉({0}:ū ℝ):=Ž.mp fL;apply zr;filter_upwards[đ zv,Im]with y hy EO;have k1:y∈Ï (0:ℝ) 1:=hs hy;have Mt:y≠0:=by simpa only[jw]using EO
 have vd:y∈jP (0:ℝ) 1:=⟨cC k1.1 (Ne.symm Mt),k1.2⟩;change À (Θ q y)=χ y*À (Æ q y);rw[aW vd];change À (Θ q y)=À (Ē y)*À (Æ q y);rw[←ĕ (ci vd)];congr 1;rw[aw hq k1];ring
lemma d9{q:ℕ}(hq:0<q):Å (ó q)=∫⁻y in kL (0:ℝ) 1,À (Æ q y)∂Å:=by rw[←d_ hq];exact ϰ hq cB (fun y hy=>⟨hy.1,hy.2.le⟩)
lemma dy{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ï (0:ℝ) 1):À (Æ q y)≤6*Å (ó q):=by
 calc À (Æ q y)=∫⁻_z in kL (0:ℝ) 1,À (Æ q y)∂Å:=by simp[lL]
 _≤∫⁻z in kL (0:ℝ) 1,6*À (Æ q z)∂Å:=by apply jx;filter_upwards[đ cB]with z hz;have GT:z∈Ï (0:ℝ) 1:=⟨hz.1,hz.2.le⟩;rw[show(6:ℝ≥0∞)=À (6:ℝ)by norm_num,←ĕ (by norm_num:(0:ℝ)≤6)];exact ģ (n0 hq hy GT)
 _=6*(∫⁻z in kL (0:ℝ) 1,À (Æ q z)∂Å):=by rw[L4];exact ζ q
 _=6*Å (ó q):=by rw[d9 hq]
lemma gP{q:ℕ}(hq:0<q){s:ū ℝ}(zv:Í s)(hs:s⊆Ï (0:ℝ) 1):Å (Á q '' s)≤6*Å (ó q)*Å s:=by
 rw[ϰ hq zv hs];calc(∫⁻y in s,À (Æ q y)∂Å)≤∫⁻_y in s,6*Å (ó q)∂Å:=by apply jx;filter_upwards[đ zv]with y hy;exact dy hq (hs hy)
 _=6*Å (ó q)*Å s:=by simp
lemma ex{q:ℕ}(hq:0<q){B:ū ℝ}(KW:Í B):Å (ó q∩Þ⁻¹' B)≤6*Å (ó q)*Å B:=by
 rw[eJ,Ş B q hq];calc
 Å (Á q ''(B∩kL (0:ℝ) 1))≤6*Å (ó q)*Å (B∩kL (0:ℝ) 1):=by
  apply gP hq;·exact KW.inter cB
  ·exact fun _ hy=>⟨hy.2.1,hy.2.2.le⟩
 _≤6*Å (ó q)*Å B:=by gcongr;exact ϧ
def ċ(aq:ū ℕ)(n:ℕ):ū ℝ:=by classical exact if n+1∈aq then ó (n+1)else∅
lemma co(aq:ū ℕ)(n:ℕ):Í (ċ aq n):=by
 unfold ċ;split_ifs;·exact aQ
 ·exact MeasurableSet.empty
lemma bE(aq:ū ℕ):z_ fun m n:ℕ=>gZ (ċ aq m) (ċ aq n):=by
 intro m n Hv;unfold ċ;split_ifs;·exact a3 Hv
 all_goals simp
lemma eA(aq:ū ℕ):(⋃n:ℕ,ċ aq n)=jP (0:ℝ) 1∩Č⁻¹' aq:=by
 ext x;constructor
 ·intro hx;obtain⟨n,hn⟩:=bB.mp hx;have k2:n+1∈aq:=by by_contra v3;simp[ċ,v3]at hn
  have Ak:x∈ó (n+1):=by simpa[ċ,k2]using hn
  have pT:=Ρ (n+1) (by omega) Ak;have FW:=(ÿ pT (n+1) (by omega)).2 Ak;have FV:Č x=n+1:=by have ba:=dc pT;exact_mod_cast ba.trans FW
  exact⟨pT,by simpa[FV]using k2⟩
 ·rintro⟨pT,JK⟩;have hq:0<Č x:=k7 pT;let n:=Č x-1;have WQ:n+1=Č x:=by dsimp[n];omega
  apply bB.mpr;refine⟨n,?_⟩;have k2:n+1∈aq:=by simpa[WQ]using JK
  simp only[ċ,dH k2];apply(ÿ pT (n+1) (by omega)).1;rw[WQ,dc pT]
lemma j5(aq:ū ℕ):Å (jP (0:ℝ) 1∩Č⁻¹' aq)=∑' n:ℕ,Å (ċ aq n):=by rw[←eA aq,EC (bE aq) (co aq)]
lemma dC(aq:ū ℕ)(n:ℕ){B:ū ℝ}(KW:Í B):Å (ċ aq n∩Þ⁻¹' B)≤6*Å (ċ aq n)*Å B:=by
 classical
  unfold ċ;split_ifs with k2;·exact ex (by omega) KW
  ·simp
lemma fs(aq:ū ℕ){B:ū ℝ}(KW:Í B):Å ((jP (0:ℝ) 1∩Č⁻¹' aq)∩Þ⁻¹' B)≤6*Å (jP (0:ℝ) 1∩Č⁻¹' aq)*Å B:=by
 have fY:(jP (0:ℝ) 1∩Č⁻¹' aq)∩Þ⁻¹' B=⋃n:ℕ,ċ aq n∩Þ⁻¹' B:=by rw[←eA aq,iUnion_inter]
 rw[fY,EC]
 ·calc(∑' n:ℕ,Å (ċ aq n∩Þ⁻¹' B))≤∑' n:ℕ,6*Å (ċ aq n)*Å B:=C' fun n=>dC aq n KW
  _=6*(∑' n:ℕ,Å (ċ aq n))*Å B:=by simp_rw[gT];rw[BU,ENNReal.tsum_mul_right]
  _=6*Å (jP (0:ℝ) 1∩Č⁻¹' aq)*Å B:=by rw[j5 aq]
 ·intro m n Hv;exact(bE aq Hv).mono ϧ ϧ
 ·intro n;exact(co aq n).inter (KW.preimage a4)
lemma Ϛ{q:ℕ}{y:ℝ}(Gv:(q:ℝ)+y≠0)(zQ:(q:ℝ)+y+1≠0):cF (Æ q) (((q:ℝ)^2-(q:ℝ)-(y+1)^2)/(((q:ℝ)+y)^2*((q:ℝ)+y+1)^2)) y:=by unfold Æ;have h:=((oQ y (1:ℝ)).add (ge y)).div (((oQ y (q:ℝ)).add (ge y)).mul (((oQ y (q:ℝ)).add (ge y)).add_const 1)) (bC Gv zQ);convert! h using 1;simp only[eu,Fq,id_eq];field_simp[Gv,zQ];ring
lemma lz{y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):|Æ 1 y-Æ 1 z|≤(1/4:ℝ)*|y-z|:=by
 have ov:∀x∈Ï (0:ℝ) 1,BE ℝ (Æ 1) x:=by intro x hx;exact(Ϛ (by norm_num;linarith[hx.1]) (by norm_num;linarith[hx.1])).differentiableAt
 have gM:∀x∈Ï (0:ℝ) 1,‖deriv (Æ 1) x‖₊≤(1/4:ℝ≥0):=by
  intro x hx;rw[(Ϛ (q:=1) (y:=x) (by norm_num;linarith[hx.1]) (by norm_num;linarith[hx.1])).deriv];apply wD.mp;simp only[OF,í,t',t_,q_];norm_num only[eg,I2];have GW:2≤2+x:=by linarith[hx.1]
  have TY:0<2+x:=by linarith[hx.1]
  have V1:0<1+x:=by linarith[hx.1]
  have px:0<(1+x)^2*(1+x+1)^2:=by positivity
  rw[q0,nk,c8,Ć (ϋ _),bA px,bT px];have G9:(4:ℝ)≤(2+x)^2:=by nlinarith only[ï hx.1 (by linarith[hx.1]:0≤x+4),hx,GW]
  have zR:=Î G9 (ϋ (1+x));nlinarith
 have DQ:=gG ov gM (OE (0:ℝ) 1);simpa only[í,t',t_,q_]using DQ.norm_sub_le hy hz
lemma ly{y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):|Æ 2 y-Æ 2 z|≤(1/18:ℝ)*|y-z|:=by
 have ov:∀x∈Ï (0:ℝ) 1,BE ℝ (Æ 2) x:=by intro x hx;exact(Ϛ (by norm_num;linarith[hx.1]) (by norm_num;linarith[hx.1])).differentiableAt
 have gM:∀x∈Ï (0:ℝ) 1,‖deriv (Æ 2) x‖₊≤(1/18:ℝ≥0):=by
  intro x hx;rw[(Ϛ (q:=2) (y:=x) (by norm_num;linarith[hx.1]) (by norm_num;linarith[hx.1])).deriv];apply wD.mp;simp only[OF,í,t',t_,q_];norm_num only[OK];have JY:(x+1)^2≤4:=by nlinarith[ï (by linarith[hx.2]:0≤1-x) (by linarith[hx.1]:0≤3+x)]
  have rB:|(2:ℝ)-(x+1)^2|≤2:=by rw[az];constructor<;>nlinarith[ϋ (x+1)]
  have Lu:2≤2+x:=by linarith[hx.1]
  have H_:3≤2+x+1:=by linarith[hx.1]
  have px:0<(2+x)^2*(2+x+1)^2:=by positivity
  rw[q0,bA px,bT px];calc|(2:ℝ)-(x+1)^2|≤2:=rB
  _≤(1/18:ℝ)*((2+x)^2*(2+x+1)^2):=by
   have G8:(4:ℝ)≤(2+x)^2:=by nlinarith
   have JZ:(9:ℝ)≤(2+x+1)^2:=by nlinarith
   nlinarith[ό G8 JZ (by norm_num:(0:ℝ)≤9) (ϋ (2+x))]
 have DQ:=gG ov gM (OE (0:ℝ) 1);simpa only[í,t',t_,q_]using DQ.norm_sub_le hy hz
lemma ig{q:ℕ}(hq:3≤q){y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):|Æ q y-Æ q z|≤(((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2))*|y-z|:=by
 let C:ℝ:=((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2);have nW:(3:ℝ)≤q:=by exact_mod_cast hq
 have hC:0≤C:=by
  dsimp[C];have J7:(0:ℝ)<q:=by positivity
  have DM:(0:ℝ)<(q:ℝ)+1:=by positivity
  exact cD (by linarith) (ï J7.le (ϋ _))
 have ov:∀x∈Ï (0:ℝ) 1,BE ℝ (Æ q) x:=by intro x hx;exact(Ϛ (by linarith[hx.1]) (by linarith[hx.1])).differentiableAt
 have gM:∀x∈Ï (0:ℝ) 1,‖deriv (Æ q) x‖₊≤C.toNNReal:=by
  intro x hx;rw[(Ϛ (q:=q) (y:=x) (by linarith[hx.1]) (by linarith[hx.1])).deriv];apply wD.mp;rw[OF,í,xL C hC];have qe:0≤x:=hx.1;have tt:x≤1:=hx.2;have JY:(x+1)^2≤4:=by nlinarith[ï (by linarith:0≤1-x) (by linarith:0≤3+x)]
  have Qo:0≤(q:ℝ)^2-q-(x+1)^2:=by nlinarith[ï (by linarith:0≤(q:ℝ)-3) (by linarith:0≤(q:ℝ)+2)]
  have rB:(q:ℝ)^2-q-(x+1)^2≤(q:ℝ)^2-q:=by nlinarith only[ϋ (x+1)]
  have Lu:(q:ℝ)≤q+x:=by linarith[hx.1]
  have H_:(q:ℝ)+1≤q+x+1:=by linarith[hx.1]
  have Uj:0<(q:ℝ)+x:=by linarith
  have Ui:0<(q:ℝ)+x+1:=by linarith
  have px:0<(q+x)^2*(q+x+1)^2:=a0 (Xu Uj) (Xu Ui);rw[q0,Ć Qo,bA px,bT px];have G8:(q:ℝ)^2≤(q+x)^2:=by nlinarith
  have JZ:((q:ℝ)+1)^2≤(q+x+1)^2:=by nlinarith only[qe,G8]
  have sf:(q:ℝ)^2*((q:ℝ)+1)^2≤(q+x)^2*(q+x+1)^2:=ό G8 JZ (ϋ _) (ϋ _);dsimp[C];have kj:0<(q:ℝ)*((q:ℝ)+1)^2:=by positivity
  rw[OD,gd kj];calc((q:ℝ)^2-q-(x+1)^2)*((q:ℝ)*((q:ℝ)+1)^2)≤((q:ℝ)^2-q)*((q:ℝ)*((q:ℝ)+1)^2):=by gcongr
  _=((q:ℝ)-1)*((q:ℝ)^2*((q:ℝ)+1)^2):=by ring
  _≤((q:ℝ)-1)*((q+x)^2*(q+x+1)^2):=by exact Î sf (by linarith)
 have DQ:=gG ov gM (OE (0:ℝ) 1);simpa only[í,xL C hC,C]using DQ.norm_sub_le hy hz
def þ(n:ℕ):ℝ:=if n=0 then 3/4 else if n=1 then 7/90 else(1/((n+1:ℕ):ℝ)^3-1/((n+2:ℕ):ℝ)^3)+(1/((n+1:ℕ):ℝ)^2-1/((n+2:ℕ):ℝ)^2)
lemma dP:þ 0=3/4:=by simp[þ]
lemma d8:þ 1=7/90:=by simp[þ]
lemma cV(n:ℕ):þ (n+2)=(1/((n+3:ℕ):ℝ)^3-1/((n+4:ℕ):ℝ)^3)+(1/((n+3:ℕ):ℝ)^2-1/((n+4:ℕ):ℝ)^2):=by simp only[þ,a7 (by omega:n+2≠0),a7 (by omega:n+2≠1)]
lemma eC(R:ℕ):(∑n∈õ (R+2),þ n)=3/4+7/90+(1/(3:ℝ)^3-1/((R+3:ℕ):ℝ)^3)+(1/(3:ℝ)^2-1/((R+3:ℕ):ℝ)^2):=by rw[show R+2=2+R by omega];rw[Finset.sum_range_add];simp only[CZ,Finset.sum_range_zero,uJ,dP,d8];simp_rw[show∀n:ℕ,þ (2+n)=(1/((n+3:ℕ):ℝ)^3-1/((n+4:ℕ):ℝ)^3)+(1/((n+3:ℕ):ℝ)^2-1/((n+4:ℕ):ℝ)^2)by intro n;rw[z7];exact cV n];rw[dT];have h3:=s5 (fun n:ℕ=>1/((n+3:ℕ):ℝ)^3) R;have h2:=s5 (fun n:ℕ=>1/((n+3:ℕ):ℝ)^2) R;simp only[EA]at h3 h2;rw[h3,h2];norm_num[c9];ring
lemma fz(R:ℕ):(∑n∈õ R,þ n)≤(527/540:ℝ):=by
 cases R with
 |zero=>norm_num
 |succ R=>
  cases R with
  |zero=>norm_num[þ]
  |succ R=>
   rw[show R+1+1=R+2 by omega,eC];have Qi:0≤1/(((R:ℝ)+3)^3):=by positivity
   have Qj:0≤1/(((R:ℝ)+3)^2):=by positivity
   norm_num[c9];have hc:(149/180:ℝ)+1/27+1/9=527/540:=by norm_num
   rw[←hc];simp only[kH]at Qi Qj;linarith
lemma na{y:ℝ}(hy:y∈Ï (0:ℝ) 1):Æ 1 y≤(1/2:ℝ):=by
 have h1:0<1+y:=by linarith[hy.1]
 have h2:0<1+y+1:=by linarith[hy.1]
 unfold Æ;norm_num only[eg];have xz:(1+y)/((1+y)*(1+y+1))=1/(2+y):=by field_simp[Ϸ h1,show 2+y≠0 by linarith[hy.1]];ring
 rw[xz];exact bS (by norm_num) (by linarith[hy.1])
lemma kD{y:ℝ}(hy:y∈Ï (0:ℝ) 1):Æ 2 y≤(1/5:ℝ):=by
 have h2:0<2+y:=by linarith[hy.1]
 have h3:0<2+y+1:=by linarith[hy.1]
 unfold Æ;norm_num only[OK];rw[bT (a0 h2 h3)];nlinarith only[ϋ y]
lemma gQ{q:ℕ}(hq:3≤q){y:ℝ}(hy:y∈Ï (0:ℝ) 1):Æ q y≤2/(((q:ℝ)+1)*((q:ℝ)+2)):=by
 have nW:(3:ℝ)≤q:=by exact_mod_cast hq
 have Gv:0<(q:ℝ)+y:=by linarith[hy.1]
 have zQ:0<(q:ℝ)+y+1:=by linarith[hy.1]
 have DM:0<(q:ℝ)+1:=by linarith
 have OZ:0<(q:ℝ)+2:=by linarith
 unfold Æ;rw[bD (a0 Gv zQ) (a0 DM OZ)];have AL:0≤1-y:=vs.mpr hy.2;have EW:0≤(q:ℝ)-3:=by linarith
 nlinarith only[ï hy.1 AL,ï EW AL,AL,EW]
lemma jK{y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):Æ 1 y/(((1:ℝ)+y)*((1:ℝ)+z))≤1/2:=by
 have dB:1≤((1:ℝ)+y)*((1:ℝ)+z):=by nlinarith[hy.1,hz.1,ï hy.1 hz.1]
 exact(BJ (ţ (by omega) hy).le dB).trans (na hy)
lemma jJ{y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):Æ 2 y/(((2:ℝ)+y)*((2:ℝ)+z))≤1/20:=by
 have dB:4≤((2:ℝ)+y)*((2:ℝ)+z):=by nlinarith[hy.1,hz.1,ï hy.1 hz.1]
 calc Æ 2 y/(((2:ℝ)+y)*((2:ℝ)+z))≤Æ 2 y/4:=by exact Κ (ţ (by omega) hy).le (by norm_num) dB
 _≤(1/5:ℝ)/4:=by gcongr;exact kD hy
 _=1/20:=by norm_num
lemma gR{q:ℕ}(hq:3≤q){y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):Æ q y/(((q:ℝ)+y)*((q:ℝ)+z))≤1/(q:ℝ)^3-1/((q:ℝ)+1)^3:=by
 have nW:(3:ℝ)≤q:=by exact_mod_cast hq
 have X3:0≤y+z:=Ey hy.1 hz.1;have dB:(q:ℝ)^2≤((q:ℝ)+y)*((q:ℝ)+z):=by nlinarith[hy.1,hz.1,ï hy.1 hz.1,ï (by linarith:0≤(q:ℝ)) X3]
 have DJ:=gQ hq hy;have HF:Æ q y/(((q:ℝ)+y)*((q:ℝ)+z))≤(2/(((q:ℝ)+1)*((q:ℝ)+2)))/(q:ℝ)^2:=by
  calc Æ q y/(((q:ℝ)+y)*((q:ℝ)+z))≤Æ q y/(q:ℝ)^2:=by exact Κ (ţ (by omega) hy).le (by positivity) dB
  _≤(2/(((q:ℝ)+1)*((q:ℝ)+2)))/(q:ℝ)^2:=by gcongr
 refine HF.trans ?_;have J7:0<(q:ℝ):=by positivity
 have DM:0<(q:ℝ)+1:=by positivity
 have OZ:0<(q:ℝ)+2:=by positivity
 field_simp;nlinarith only[ϋ ((q:ℝ)-1),nW]
lemma f5{q:ℕ}(hq:3≤q){z:ℝ}(hz:z∈Ï (0:ℝ) 1):(((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2))/((q:ℝ)+z)≤1/(q:ℝ)^2-1/((q:ℝ)+1)^2:=by
 have nW:(3:ℝ)≤q:=by exact_mod_cast hq
 have Ug:(q:ℝ)≤q+z:=by linarith[hz.1]
 have ps:0≤((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2):=by exact cD (by linarith) (ï (by linarith) (ϋ _))
 calc(((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2))/((q:ℝ)+z)≤(((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2))/(q:ℝ):=by exact Κ ps (by positivity) Ug
 _≤1/(q:ℝ)^2-1/((q:ℝ)+1)^2:=by field_simp;nlinarith only[nW]
def ğ(K:ℝ)(f:ℝ→ℝ):Prop:=∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→|f x-f y|≤K*|x-y|
lemma bl{q:ℕ}(hq:0<q){K A D:ℝ}{f:ℝ→ℝ}(hK:0≤K)(VS:0≤D)(nu:f 0=0)(hf:ğ K f){y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1)(hA:Æ q y/(((q:ℝ)+y)*((q:ℝ)+z))≤A)(hD:|Æ q y-Æ q z|≤D*|y-z|):|Æ q y*f (Á q y)-Æ q z*f (Á q z)|≤K*|y-z| *(A+D/((q:ℝ)+z)):=by
 have nW:(0:ℝ)<q:=by exact_mod_cast hq
 have Ug:0<(q:ℝ)+z:=by linarith[hz.1]
 have dB:0<((q:ℝ)+y)*((q:ℝ)+z):=by exact a0 (by linarith[hy.1]) Ug
 have TN:=Œ q hq hy;have Mr:=Œ q hq hz;have HZ:=hf TN Mr;rw[iG q hq hy.1 hz.1]at HZ;have Ny:=hf Mr (show(0:ℝ)∈Ï (0:ℝ) 1 by norm_num);have Kh:0<Á q z:=by unfold Á;positivity
 have Ki:|Á q z-0|=1/((q:ℝ)+z):=by rw[c8,bA Kh];rfl
 rw[nu,Ki]at Ny;simp only[c8]at Ny;have QE:0≤Æ q y:=(ţ hq hy).le;have D6:|Æ q y*(f (Á q y)-f (Á q z))|≤K*|y-z| *A:=by
  calc|Æ q y*(f (Á q y)-f (Á q z))|=Æ q y*|f (Á q y)-f (Á q z)|:=by rw[Ϗ,Ć QE]
  _≤Æ q y*(K*(|y-z|/(((q:ℝ)+y)*((q:ℝ)+z)))):=by exact Î HZ QE
  _=K*|y-z| *(Æ q y/(((q:ℝ)+y)*((q:ℝ)+z))):=by ring
  _≤K*|y-z| *A:=by exact Î hA (ï hK (ĥ _))
 have Sa:0≤D*|y-z|:=ï VS (ĥ _);have Vz:0≤K*(1/((q:ℝ)+z)):=by positivity
 have t4:|(Æ q y-Æ q z)*f (Á q z)|≤K*|y-z| *(D/((q:ℝ)+z)):=by
  calc|(Æ q y-Æ q z)*f (Á q z)|=|Æ q y-Æ q z| *|f (Á q z)|:=Ϗ _ _
  _≤(D*|y-z|)*(K*(1/((q:ℝ)+z))):=by exact ό hD Ny (ĥ _) Sa
  _=K*|y-z| *(D/((q:ℝ)+z)):=by ring
 calc|Æ q y*f (Á q y)-Æ q z*f (Á q z)|=|Æ q y*(f (Á q y)-f (Á q z))+(Æ q y-Æ q z)*f (Á q z)|:=by congr 1;ring
 _≤|Æ q y*(f (Á q y)-f (Á q z))|+|(Æ q y-Æ q z)*f (Á q z)|:=OH _ _
 _≤K*|y-z| *A+K*|y-z| *(D/((q:ℝ)+z)):=ο D6 t4
 _=K*|y-z| *(A+D/((q:ℝ)+z)):=by ring
lemma fx(n:ℕ){K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(nu:f 0=0)(hf:ğ K f){y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):|Æ (n+1) y*f (Á (n+1) y)-Æ (n+1) z*f (Á (n+1) z)|≤K*|y-z| *þ n:=by
 rcases n with(_|_|n)
 ·have kj:=bl (q:=1) (K:=K) (A:=1/2) (D:=1/4) (by omega) hK (by norm_num) nu hf hy hz (by norm_num only[eg];exact jK hy hz) (lz hy hz);have dB:(1:ℝ)≤1+z:=by linarith[hz.1]
  have D9:(1/4:ℝ)/(1+z)≤1/4:=BJ (by norm_num) dB;calc|Æ (0+1) y*f (Á (0+1) y)-Æ (0+1) z*f (Á (0+1) z)|≤K*|y-z| *(1/2+(1/4)/(1+z)):=by norm_num only[uJ]at kj⊢;exact kj
  _≤K*|y-z| *(3/4):=by apply Î _ (ï hK (ĥ _));linarith
  _=K*|y-z| *þ 0:=by rw[dP]
 ·have kj:=bl (q:=2) (K:=K) (A:=1/20) (D:=1/18) (by omega) hK (by norm_num) nu hf hy hz (jJ hy hz) (ly hy hz);have dB:(2:ℝ)≤2+z:=by linarith[hz.1]
  have D9:(1/18:ℝ)/(2+z)≤1/36:=by
   calc(1/18:ℝ)/(2+z)≤(1/18:ℝ)/2:=by exact Κ (by norm_num) (by norm_num) dB
   _=1/36:=by norm_num
  calc|Æ (1+1) y*f (Á (1+1) y)-Æ (1+1) z*f (Á (1+1) z)|≤K*|y-z| *(1/20+(1/18)/(2+z)):=by norm_num at kj⊢;exact kj
  _≤K*|y-z| *(7/90):=by apply Î _ (ï hK (ĥ _));norm_num at D9⊢;linarith only[D9]
  _=K*|y-z| *þ 1:=by rw[d8]
 ·let q:ℕ:=n+3;have hq:3≤q:=by dsimp[q];omega
  let A:ℝ:=1/(q:ℝ)^3-1/((q:ℝ)+1)^3;let D:ℝ:=((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2);have VS:0≤D:=by
   dsimp[D];exact cD (by
    have:(3:ℝ)≤q:=by exact_mod_cast hq
    linarith) (by
    have J7:(0:ℝ)<q:=by positivity
    exact ï J7.le (ϋ _))
  have kj:=bl (q:=q) (K:=K) (A:=A) (D:=D) (by dsimp[q];omega) hK VS nu hf hy hz (by dsimp[A];exact gR hq hy hz) (by dsimp[D];exact ig hq hy hz);have SQ:D/((q:ℝ)+z)≤1/(q:ℝ)^2-1/((q:ℝ)+1)^2:=by dsimp[D];exact f5 hq hz
  calc|Æ (n+2+1) y*f (Á (n+2+1) y)-Æ (n+2+1) z*f (Á (n+2+1) z)|≤K*|y-z| *(A+D/((q:ℝ)+z)):=by simpa[q]using kj
  _≤K*|y-z| *(A+(1/(q:ℝ)^2-1/((q:ℝ)+1)^2)):=by apply Î _ (ï hK (ĥ _));linarith
  _=K*|y-z| *þ (n+2):=by
   rw[cV];dsimp[A,q];have NS:(((n+3:ℕ):ℝ)+1)=((n+4:ℕ):ℝ):=by norm_num[c9];ring
   rw[NS]
def aJ(R:ℕ)(f:ℝ→ℝ)(y:ℝ):ℝ:=∑n∈õ R,Æ (n+1) y*f (Á (n+1) y)
lemma lx(R:ℕ){K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(nu:f 0=0)(hf:ğ K f){y z:ℝ}(hy:y∈Ï (0:ℝ) 1)(hz:z∈Ï (0:ℝ) 1):|aJ R f y-aJ R f z|≤(527/540:ℝ)*K*|y-z|:=by
 unfold aJ;rw[←aX];calc|∑n∈õ R,(Æ (n+1) y*f (Á (n+1) y)-Æ (n+1) z*f (Á (n+1) z))|≤∑n∈õ R,|Æ (n+1) y*f (Á (n+1) y)-Æ (n+1) z*f (Á (n+1) z)|:=Finset.abs_sum_le_sum_abs _ _
 _≤∑n∈õ R,K*|y-z| *þ n:=by apply Ķ;intro n hn;exact fx n hK nu hf hy hz
 _=K*|y-z| *(∑n∈õ R,þ n):=by rw[iN]
 _≤K*|y-z| *(527/540:ℝ):=by exact Î (fz R) (ï hK (ĥ _))
 _=(527/540:ℝ)*K*|y-z|:=by ring
lemma dV{K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(nu:f 0=0)(hf:ğ K f){y:ℝ}(hy:y∈Ï (0:ℝ) 1):nl fun n:ℕ=>Æ (n+1) y*f (Á (n+1) y):=by
 have tu:nl fun n:ℕ=>Æ (n+1) y:=(aD y hy).summable;have y0:nl fun n:ℕ=>K*Æ (n+1) y:=tu.mul_left K;apply zy y0;intro n;have hn:0<n+1:=by omega
 have hi:=Œ (n+1) hn hy;have E9:=hf hi (show(0:ℝ)∈Ï (0:ℝ) 1 by norm_num);simp only[nu,c8]at E9;have DT:0≤Á (n+1) y:=hi.1;have Np:|Á (n+1) y|≤1:=by rw[Ć DT];exact hi.2
 have Q0:|f (Á (n+1) y)|≤K:=by
  calc|f (Á (n+1) y)|≤K*|Á (n+1) y|:=E9
  _≤K*1:=by apply Î _ hK;simpa only[c8]using Np
  _=K:=ώ _
 rw[í,Ϗ,Ć (ţ hn hy).le];simpa only[ng]using(Î Q0 (ţ hn hy).le)
lemma gi{K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(nu:f 0=0)(hf:ğ K f){y:ℝ}(hy:y∈Ï (0:ℝ) 1):ë (fun R:ℕ=>aJ R f y) ĸ (𝓝 (Ģ f y)):=by have hs:=dV hK nu hf hy;unfold aJ Ģ;exact hs.hasSum.tendsto_sum_nat
lemma f2{K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(nu:f 0=0)(hf:ğ K f):ğ ((527/540:ℝ)*K) (Ģ f):=by intro y hy z hz;have X5:=gi hK nu hf hy;have X1:=gi hK nu hf hz;have Nh:ë (fun R:ℕ=>|aJ R f y-aJ R f z|) ĸ (𝓝 |Ģ f y-Ģ f z|):=(X5.sub X1).abs;exact le_of_tendsto' Nh fun R=>lx R hK nu hf hy hz
lemma m'{q:ℕ}(hq:0<q){s:ū ℝ}(zv:Í s)(hs:s⊆Ï (0:ℝ) 1)(u:ℝ→ℝ≥0∞)(hu:Ç u):(∫⁻x in Á q '' s,u x∂Å)=∫⁻y in s,À (Æ q y)*u (Á q y)∂Å:=by
 have t5:=aH hq zv hs;have HO:=a6 hq hs;have tD:Ç fun y=>À (Æ q y)*u (Á q y):=(ζ q).mul (hu.comp (cU q));rw[ξ,gV volume c' hu t5];calc
 (∫⁻x in Á q '' s,(χ*u) x∂volume)=∫⁻y in s,À (1/(((q:ℝ)+y)^2))*((χ*u) (Á q y))∂volume:=by
  have Ba:=aR (f:=Á q) (f':=fun y:ℝ=>-1/(((q:ℝ)+y)^2)) zv (fun y hy=>by
   have nW:(0:ℝ)<q:=by exact_mod_cast hq
   exact(fM (q:=q) (y:=y) (by linarith[(hs hy).1])).hasDerivWithinAt) (ϣ hq hs) (χ*u);simpa only[neg_div,Df]using Ba
 _=∫⁻y in s,χ y*(À (Æ q y)*u (Á q y))∂volume:=by
  have fL:volume.restrict s ({0}:ū ℝ)=0:=by rw[Ϻ (measurableSet_singleton 0)];exact œ ϧ (measure_singleton 0)
  have Im:∀ᵐy∂volume.restrict s,y∉({0}:ū ℝ):=Ž.mp fL;apply zr;filter_upwards[đ zv,Im]with y hy EO;have k1:y∈Ï (0:ℝ) 1:=hs hy;have Mt:y≠0:=by simpa only[jw]using EO
  have vd:y∈jP (0:ℝ) 1:=⟨cC k1.1 (Ne.symm Mt),k1.2⟩;have PF:=a6 hq hs ⟨y,hy,rfl⟩;simp only[Fq];rw[aW vd,aW PF];have v_:À (1/(((q:ℝ)+y)^2))*À (Ē (Á q y))=À (Ē y)*À (Æ q y):=by rw[←ĕ (by positivity:0≤1/(((q:ℝ)+y)^2)),b5 hq k1,aw hq k1,ĕ (ţ hq k1).le];rw[ng]
  calc À (1/(((q:ℝ)+y)^2))*(À (Ē (Á q y))*u (Á q y))=(À (1/(((q:ℝ)+y)^2))*À (Ē (Á q y)))*u (Á q y):=by rw[gT]
  _=(À (Ē y)*À (Æ q y))*u (Á q y):=by rw[v_]
  _=À (Ē y)*(À (Æ q y)*u (Á q y)):=by rw[gT]
 _=∫⁻y in s,À (Æ q y)*u (Á q y)∂volume.withDensity χ:=by have PM:=gV volume c' tD zv;exact PM.symm
def ů(f:ℝ→ℝ≥0∞)(y:ℝ):ℝ≥0∞:=∑' n:ℕ,À (Æ (n+1) y)*f (Á (n+1) y)
lemma nO{f:ℝ→ℝ≥0∞}(hf:Ç f):Ç (ů f):=by unfold ů;apply XK;intro n;exact(ζ (n+1)).mul (hf.comp (cU (n+1)))
lemma uE:∀ᵐy∂Å,y∈kL (0:ℝ) 1:=(I7 cB).2 lL
lemma fA(s:ū ℝ):z_ fun m n:ℕ=>gZ (Á (m+1)''(s∩kL (0:ℝ) 1)) (Á (n+1)''(s∩kL (0:ℝ) 1)):=by
 intro m n Hv;apply(a3 Hv).mono;·rw[←Ş s (m+1) (by omega)];exact Ϙ
 ·rw[←Ş s (n+1) (by omega)];exact Ϙ
lemma mo{f:ℝ→ℝ≥0∞}(hf:Ç f){s:ū ℝ}(zv:Í s):(∫⁻y in s,ů f y∂Å)=∫⁻x in Þ⁻¹' s,f x∂Å:=by
 let AE:ū ℝ:=s∩kL (0:ℝ) 1;have G4:Í AE:=zv.inter cB;have aa:AE⊆Ï (0:ℝ) 1:=by intro y hy;exact⟨hy.2.1,hy.2.2.le⟩
 have Ub:s=ᵐ[Å]AE:=by
  filter_upwards[uE]with y hy;apply O';constructor;·intro TM;exact⟨TM,hy⟩
  ·intro Ms;exact Ms.1
 have MV:(Þ⁻¹' s:ū ℝ)=ᵐ[Å]((Þ⁻¹' s)∩jP (0:ℝ) 1:ū ℝ):=by
  filter_upwards[ĺ]with x hx;apply O';constructor;·intro DA;exact⟨DA,hx⟩
  ·intro JJ;exact JJ.1
 have t5:∀n:ℕ,Í (Á (n+1)'' AE):=by intro n;exact aH (by omega) G4 aa
 calc(∫⁻y in s,ů f y∂Å)=∫⁻y in AE,ů f y∂Å:=by rw[iK Ub]
 _=∫⁻y in AE,∑' n:ℕ,À (Æ (n+1) y)*f (Á (n+1) y)∂Å:=rfl
 _=∑' n:ℕ,∫⁻y in AE,À (Æ (n+1) y)*f (Á (n+1) y)∂Å:=by rw[lintegral_tsum];intro n;exact((ζ (n+1)).mul (hf.comp (cU (n+1)))).aemeasurable
 _=∑' n:ℕ,∫⁻x in Á (n+1)'' AE,f x∂Å:=by apply zj;intro n;exact(m' (q:=n+1) (by omega) G4 aa f hf).symm
 _=∫⁻x in⋃n:ℕ,Á (n+1)'' AE,f x∂Å:=by exact(By t5 (fA s) f).symm
 _=∫⁻x in Þ⁻¹' s∩jP (0:ℝ) 1,f x∂Å:=by rw[gq]
 _=∫⁻x in Þ⁻¹' s,f x∂Å:=by rw[iK MV]
lemma bg{f:ℝ→ℝ≥0∞}(hf:Ç f)(m:ℕ):Ç ((ů^[m]) f):=by induction m with|zero=>simpa using hf|succ m ih=>rw[ü];exact nO ih
lemma iP{f:ℝ→ℝ≥0∞}(hf:Ç f)(m:ℕ){s:ū ℝ}(zv:Í s):(∫⁻y in s,(ů^[m]) f y∂Å)=∫⁻x in(ī m)⁻¹' s,f x∂Å:=by
 induction m generalizing s with
 |zero=>
  have MZ:ī 0=id:=by funext x;exact jW x
  rw[MZ,Set.preimage_id];rfl
 |succ m ih=>
  rw[ü];rw[mo (bg hf m) zv];rw[ih (zv.preimage a4)];have fY:(ī m)⁻¹'(Þ⁻¹' s)=(ī (m+1))⁻¹' s:=by ext x;change(Þ (ī m x)∈s)↔(ī (m+1) x∈s);rw[x0]
  rw[fY]
def Ļ(f:ℝ→ℝ):Prop:=∀⦃x⦄,x∈Ï (0:ℝ) 1→0≤f x
def ō(A:ℝ)(f:ℝ→ℝ):Prop:=∀⦃x⦄,x∈Ï (0:ℝ) 1→f x≤A
lemma Ϣ{A:ℝ}{f:ℝ→ℝ}(nu:Ļ f)(v9:ō A f){y:ℝ}(hy:y∈Ï (0:ℝ) 1):nl fun n:ℕ=>Æ (n+1) y*f (Á (n+1) y):=by
 have tu:nl fun n:ℕ=>Æ (n+1) y:=(aD y hy).summable;have y0:nl fun n:ℕ=>Æ (n+1) y*A:=tu.mul_right A;apply zy y0;intro n;have hn:0<n+1:=by omega
 have hi:=Œ (n+1) hn hy;have DJ:0≤Æ (n+1) y:=(ţ hn hy).le;have yS:0≤Æ (n+1) y*f (Á (n+1) y):=ï DJ (nu hi);rw[í,Ć yS];exact Î (v9 hi) DJ
lemma gN{f:ℝ→ℝ}(nu:Ļ f):Ļ (Ģ f):=by intro y hy;unfold Ģ;exact tsum_nonneg fun n=>ï (ţ (by omega) hy).le (nu (Œ (n+1) (by omega) hy))
lemma ib{A:ℝ}{f:ℝ→ℝ}(nu:Ļ f)(v9:ō A f):ō A (Ģ f):=by
 intro y hy;have hs:=Ϣ nu v9 hy;have tu:nl fun n:ℕ=>Æ (n+1) y:=(aD y hy).summable;unfold Ģ;calc(∑' n:ℕ,Æ (n+1) y*f (Á (n+1) y))≤∑' n:ℕ,Æ (n+1) y*A:=by exact Bw (fun n=>Î (v9 (Œ (n+1) (by omega) hy)) (ţ (by omega) hy).le) hs (tu.mul_right A)
 _=A*∑' n:ℕ,Æ (n+1) y:=by simp_rw[ng (Æ _ _) A];rw[Xt]
 _=A:=by rw[(aD y hy).tsum_eq,ώ]
lemma gJ{A:ℝ}{f:ℝ→ℝ}(nu:Ļ f)(v9:ō A f){y:ℝ}(hy:y∈Ï (0:ℝ) 1):À (Ģ f y)=ů (fun x=>À (f x)) y:=by
 have hs:=Ϣ nu v9 hy;unfold Ģ ů;rw[ENNReal.ofReal_tsum_of_nonneg]
 ·apply zj;intro n;have hn:0<n+1:=by omega
  have hi:=Œ (n+1) hn hy;rw[ĕ (ţ hn hy).le]
 ·intro n;exact ï (ţ (by omega) hy).le (nu (Œ (n+1) (by omega) hy))
 ·exact hs
lemma ŷ{A:ℝ}{f:ℝ→ℝ}(nu:Ļ f)(v9:ō A f)(m:ℕ):Ļ ((Ģ^[m]) f)∧ō A ((Ģ^[m]) f):=by induction m with|zero=>exact⟨nu,v9⟩|succ m ih=>rw[ü];exact⟨gN ih.1,ib ih.1 ih.2⟩
lemma Ŏ{A:ℝ}{f:ℝ→ℝ}(nu:Ļ f)(v9:ō A f)(m:ℕ){y:ℝ}(hy:y∈Ï (0:ℝ) 1):À ((Ģ^[m]) f y)=(ů^[m]) (fun x=>À (f x)) y:=by induction m generalizing y with|zero=>rfl|succ m ih=>rw[ü,ü];have hb:=ŷ nu v9 m;rw[gJ hb.1 hb.2 hy];unfold ů;apply zj;intro n;congr 1;exact ih (Œ (n+1) (by omega) hy)
lemma fN{A:ℝ}{f:ℝ→ℝ}(nu:Ļ f)(v9:ō A f){y:ℝ}(hy:y∈Ï (0:ℝ) 1):Ģ f y=Ģ (fun x=>f x-f 0) y+f 0:=by
 let g:ℝ→ℝ:=fun x=>f x-f 0;let c:ℕ→ℝ:=fun n=>Æ (n+1) y*f 0;have Yo:=Ϣ nu v9 hy;have WJ:nl c:=((aD y hy).summable.mul_right (f 0));have Yn:nl fun n:ℕ=>Æ (n+1) y*g (Á (n+1) y):=by have ds:=Yo.sub WJ;apply ds.congr;intro n;dsimp only[g,c];ring
 unfold Ģ;calc(∑' n:ℕ,Æ (n+1) y*f (Á (n+1) y))=∑' n:ℕ,(Æ (n+1) y*g (Á (n+1) y)+c n):=by apply zj;intro n;dsimp only[g,c];ring
 _=(∑' n:ℕ,Æ (n+1) y*g (Á (n+1) y))+∑' n:ℕ,c n:=by exact Yn.tsum_add WJ
 _=(∑' n:ℕ,Æ (n+1) y*g (Á (n+1) y))+f 0:=by rw[show(∑' n:ℕ,c n)=f 0 by dsimp only[c];rw[tsum_mul_right,(aD y hy).tsum_eq,bY]]
lemma d7{A K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(nu:Ļ f)(v9:ō A f)(hf:ğ K f):ğ ((527/540:ℝ)*K) (Ģ f):=by
 let g:ℝ→ℝ:=fun x=>f x-f 0;have Zg:g 0=0:=by simp[g]
 have hg:ğ K g:=by intro y hy z hz;simpa only[g,sub_sub_sub_cancel_right]using hf hy hz
 have FX:=f2 hK Zg hg;intro y hy z hz;rw[fN nu v9 hy,fN nu v9 hz];simpa only[g,add_sub_add_right_eq_sub]using FX hy hz
lemma lr{A K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(nu:Ļ f)(v9:ō A f)(hf:ğ K f)(m:ℕ):ğ ((527/540:ℝ)^m*K) ((Ģ^[m]) f):=by induction m with|zero=>simpa using hf|succ m ih=>rw[ü];have hb:=ŷ nu v9 m;have aI:=d7 (ï (by positivity) hK) hb.1 hb.2 ih;convert aI using 1;ring
lemma dg{f:ℝ→ℝ≥0∞}(hf:Ç f)(m:ℕ):dS (ī m) (Å.withDensity f)=Å.withDensity ((ů^[m]) f):=by apply Measure.ext;intro s hs;rw[Ħ (en m) hs,Ė f (hs.preimage (en m)),Ė ((ů^[m]) f) hs];exact(iP hf m hs).symm
lemma Δ{A:ℝ}{f g:ℝ→ℝ}(NE:Ç f)(Zd:Ç g)(nu:Ļ f)(v9:ō A f)(m:ℕ):(∫x,f x*g (ī m x)∂Å)=∫y,((Ģ^[m]) f y)*g y∂Å:=by
 let fE:ℝ→ℝ≥0∞:=fun x=>À (f x);let ν:æ ℝ:=Å.withDensity fE;let hE:ℝ→ℝ≥0∞:=(ů^[m]) fE;have Kq:Ç fE:=NE.ennreal_ofReal;have Nr:Ç hE:=bg Kq m;have NF:∀ᵐx∂Å,fE x<∞:=Ê fun _=>cr;have Nq:∀ᵐy∂Å,hE y<∞:=by filter_upwards[ĺ]with y hy;have k1:y∈Ï (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;dsimp only[hE,fE];rw[←Ŏ nu v9 m k1];exact cr
 calc(∫x,f x*g (ī m x)∂Å)=∫x,g (ī m x)∂ν:=by unfold ν;rw[ϸ Kq NF];apply Ĩ;filter_upwards[ĺ]with x hx;have TV:x∈Ï (0:ℝ) 1:=⟨hx.1.le,hx.2⟩;dsimp only[fE];rw[Ņ (nu TV)];simp only[fC]
 _=∫y,g y∂dS (ī m) ν:=by exact(cE (en m).aemeasurable Zd.aestronglyMeasurable).symm
 _=∫y,g y∂Å.withDensity hE:=by rw[show dS (ī m) ν=Å.withDensity hE by unfold ν hE fE;exact dg NE.ennreal_ofReal m]
 _=∫y,(hE y).toReal*g y∂Å:=by rw[ϸ Nr Nq];simp only[fC]
 _=∫y,((Ģ^[m]) f y)*g y∂Å:=by apply Ĩ;filter_upwards[ĺ]with y hy;have k1:y∈Ï (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;dsimp only[hE,fE];rw[←Ŏ nu v9 m k1,Ņ ((ŷ nu v9 m).1 k1)]
lemma ϓ{A:ℝ}{f:ℝ→ℝ}(NE:Ç f)(nu:Ļ f)(v9:ō A f)(m:ℕ):Ĕ ((Ģ^[m]) f) Å:=by
 let fE:ℝ→ℝ≥0∞:=fun x=>À (f x);let hE:ℝ→ℝ≥0∞:=(ů^[m]) fE;have Kq:Ç fE:=NE.ennreal_ofReal;have Nr:Ç hE:=bg Kq m;have yu:=ŷ nu v9 m;have FY:(fun y=>(hE y).toReal)=ᵐ[Å]((Ģ^[m]) f):=by filter_upwards[ĺ]with y hy;have k1:y∈Ï (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;dsimp only[hE,fE];rw[←Ŏ nu v9 m k1,Ņ (yu.1 k1)]
 have R8:Ĕ (fun y=>(hE y).toReal) Å:=by apply b2 Nr.ennreal_toReal.aestronglyMeasurable |A|;filter_upwards[ĺ]with y hy;have k1:y∈Ï (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;dsimp only[hE,fE];rw[←Ŏ nu v9 m k1,Ņ (yu.1 k1),í,Ć (yu.1 k1)];exact(yu.2 k1).trans (le_abs_self A)
 exact R8.congr FY
lemma ed{iX:ℝ}{h:ℝ→ℝ}(H6:0≤ iX)(hint:Ĕ h Å)(DQ:ğ iX h){y:ℝ}(hy:y∈Ï (0:ℝ) 1):|h y-∫z,h z∂Å|≤ iX:=by
 have yW:∀ᵐz∂Å,h y-iX≤h z∧h z≤h y+iX:=by
  filter_upwards[ĺ]with z hz;have GT:z∈Ï (0:ℝ) 1:=⟨hz.1.le,hz.2⟩;have tB:|y-z|≤1:=by rw[az];constructor<;>linarith[hy.1,hy.2,GT.1,GT.2]
  have Uo:=DQ hy GT;have zR:iX*|y-z|≤ iX:=by simpa only[ώ]using Î tB H6
  rw[az]at Uo;constructor<;>linarith
 have UA:h y-iX≤∫z,h z∂Å:=by
  calc h y-iX=∫_z,h y-iX∂Å:=by simp
  _≤∫z,h z∂Å:=by exact Bz (ź _) hint (yW.mono fun _ hz=>hz.1)
 have G1:(∫z,h z∂Å)≤h y+iX:=by
  calc(∫z,h z∂Å)≤∫_z,h y+iX∂Å:=by exact Bz hint (ź _) (yW.mono fun _ hz=>hz.2)
  _=h y+iX:=by simp
 rw[az];constructor<;>linarith
lemma ch{A K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(NE:Ç f)(nu:Ļ f)(v9:ō A f)(Q4:ğ K f)(m:ℕ){y:ℝ}(hy:y∈Ï (0:ℝ) 1):|(Ģ^[m]) f y-∫x,f x∂Å|≤(527/540:ℝ)^m*K:=by
 have Oe:=ϓ NE nu v9 m;have Vv:=lr hK nu v9 Q4 m;have Qt:(∫y,(Ģ^[m]) f y∂Å)=∫x,f x∂Å:=by have Ia:=Δ NE Ù nu v9 m (g:=fun _=>(1:ℝ));simpa only[ώ]using Ia.symm
 rw[←Qt];exact ed (ï (by positivity) hK) Oe Vv hy
end A0
section
open Metric
namespace B6
lemma σ(m:ℕ)(p:ℝ×ℝ):(Ò^[m] p).1=È p.1 m:=by induction m generalizing p with|zero=>simp|succ m ih=>rw[Ġ,ih,Ò];simp[È,Ġ]
lemma db(α:ℝ)(j:ℕ):È α j=A0.ī j α:=rfl
def V4:ū (ℝ×ℝ):={p:ℝ×ℝ|p.1∈Â (0:ℝ) 1∧p.2∈Â (0:ℝ) 1∧Ð p.1}
lemma Ik:é≪(volume:æ (ℝ×ℝ)):=(ϝ _ _).trans jQ.absolutelyContinuous
lemma pY:∀ᵐp∂é,p∈V4:=by
 have h1:∀ᵐp∂é,p∈Â (0:ℝ) 1×ˢÂ (0:ℝ) 1:=by rw[é];exact(đ (Õ.prod Õ)).filter_mono (ϝ _ _).ae_le
 have h2:∀ᵐp∂é,Ð p.1:=by
  refine Ik ?_;have NN:{p:ℝ×ℝ|¬Ð p.1}⊆fj⁻¹'(bt ((↑):ℚ→ℝ)):=by intro p hp;simpa[Ð]using hp
  refine œ NN ?_;have rz:(fj⁻¹'(bt ((↑):ℚ→ℝ)):ū (ℝ×ℝ))=(bt ((↑):ℚ→ℝ))×ˢ(Ň:ū ℝ):=by ext p;simp
  rw[rz,Į,Ϭ,(Ι _).measure_zero,zero_mul]
 filter_upwards[h1,h2]with p Un WO;exact⟨Un.1,Un.2,WO⟩
lemma mI:∀ᵐx∂ú,x∈Â (0:ℝ) 1:=by rw[ú];exact(đ Õ).filter_mono (ϝ _ _).ae_le
lemma qN:ú≪(volume:æ ℝ):=(ϝ _ _).trans jQ.absolutelyContinuous
lemma nZ:∀ᵐx∂ú,Ð x:=by
 refine qN ?_;have NN:{x:ℝ|¬Ð x}⊆bt ((↑):ℚ→ℝ):=by intro x hx;simpa[Ð]using hx
 exact œ NN ((Ι _).measure_zero _)
lemma dh{a u:ℝ}(ha:1≤a)(hu:u∈Ï (0:ℝ) 1):(a+u)⁻¹∈Ï (0:ℝ) 1:=by
 have h1:(1:ℝ)≤a+u:=by linarith[hu.1]
 have h0:(0:ℝ)<a+u:=by linarith
 exact⟨(xJ.mpr h0).le,mf h1⟩
lemma xW{a u v:ℝ}(ha:1≤a)(hu:u∈Ï (0:ℝ) 1)(hv:v∈Ï (0:ℝ) 1):|(a+u)⁻¹-(a+v)⁻¹|≤|u-v|:=by
 have G2:(0:ℝ)<a+u:=by linarith[hu.1]
 have Je:(0:ℝ)<a+v:=by linarith[hv.1]
 have jE:(a+u)⁻¹-(a+v)⁻¹=(v-u)/((a+u)*(a+v)):=by field_simp;ring
 rw[jE,q0,bA (by positivity:(0:ℝ)<(a+u)*(a+v))];have h1:(1:ℝ)≤(a+u)*(a+v):=by nlinarith[hu.1,hv.1]
 calc|v-u|/((a+u)*(a+v))≤|v-u|/1:=Κ (ĥ _) ab h1|>.trans_eq (by ring_nf)
 _=|u-v|:=by rw[div_one,nk]
lemma uu{fb oK u v:ℝ}(xC:1≤fb)(As:1≤oK)(hu:u∈Ï (0:ℝ) 1)(hv:v∈Ï (0:ℝ) 1):|(oK+(fb+u)⁻¹)⁻¹-(oK+(fb+v)⁻¹)⁻¹|≤|u-v|/4:=by
 have G2:(0:ℝ)<fb+u:=by linarith[hu.1]
 have Je:(0:ℝ)<fb+v:=by linarith[hv.1]
 have Zz:=dh xC hu;have U1:=dh xC hv;have hu2:(0:ℝ)<oK+(fb+u)⁻¹:=by linarith[Zz.1]
 have WG:(0:ℝ)<oK+(fb+v)⁻¹:=by linarith[U1.1]
 have jE:(oK+(fb+u)⁻¹)⁻¹-(oK+(fb+v)⁻¹)⁻¹=((fb+v)⁻¹-(fb+u)⁻¹)/((oK+(fb+u)⁻¹)*(oK+(fb+v)⁻¹)):=by field_simp;ring
 have QF:(fb+v)⁻¹-(fb+u)⁻¹=(u-v)/((fb+u)*(fb+v)):=by field_simp;ring
 have E':(2:ℝ)≤(oK+(fb+u)⁻¹)*(fb+u):=by
  have:(oK+(fb+u)⁻¹)*(fb+u)=oK*(fb+u)+1:=by field_simp
  rw[this];nlinarith only[hu.1,xC,hu,As,G2]
 have Lw:(2:ℝ)≤(oK+(fb+v)⁻¹)*(fb+v):=by
  have:(oK+(fb+v)⁻¹)*(fb+v)=oK*(fb+v)+1:=by field_simp
  rw[this];nlinarith only[hv.1,xC,hv,As,Je]
 have sf:(4:ℝ)≤((oK+(fb+u)⁻¹)*(fb+u))*((oK+(fb+v)⁻¹)*(fb+v)):=by nlinarith only[E',Lw]
 rw[jE,QF,div_div,q0];rw[bA (by positivity:(0:ℝ)<(fb+u)*(fb+v)*((oK+(fb+u)⁻¹)*(oK+(fb+v)⁻¹)))];have Qd:(fb+u)*(fb+v)*((oK+(fb+u)⁻¹)*(oK+(fb+v)⁻¹))=((oK+(fb+u)⁻¹)*(fb+u))*((oK+(fb+v)⁻¹)*(fb+v)):=by ring
 rw[Qd];exact Κ (ĥ _) (by norm_num) sf
lemma m7{x:ℝ}(hx:x∈Â (0:ℝ) 1)(ö:Ð x){u:ℝ}(hu:u∈Ï (0:ℝ) 1)(m:ℕ):(Ò^[m] (x,u)).2∈Ï (0:ℝ) 1:=by induction m generalizing x u with|zero=>simpa using hu|succ m ih=>rw[Ġ,Ò];exact ih (cz ö) (a5 ö) (dh (by exact_mod_cast Ŭ hx ö 0) hu)
lemma us(m:ℕ){x:ℝ}(hx:x∈Â (0:ℝ) 1)(ö:Ð x){u v:ℝ}(hu:u∈Ï (0:ℝ) 1)(hv:v∈Ï (0:ℝ) 1):|(Ò^[m] (x,u)).2-(Ò^[m] (x,v)).2|≤2*(1/2:ℝ)^m*|u-v|:=by
 induction m using Dl generalizing x u v with
 |_ m ih=>
  match m with
  |0=>simpa using by linarith[ĥ (u-v)]
  |1=>
   simp only[BR,Ò];have h:=xW (by exact_mod_cast Ŭ hx ö 0:(1:ℝ)≤(Ú x 0:ℝ)) hu hv;calc|((Ú x 0:ℝ)+u)⁻¹-((Ú x 0:ℝ)+v)⁻¹|≤|u-v|:=h
   _≤2*(1/2:ℝ)^1*|u-v|:=by rw[pow_one];nlinarith[ĥ (u-v)]
  |m+2=>
   have xC:(1:ℝ)≤(Ú x 0:ℝ):=by exact_mod_cast Ŭ hx ö 0
   have tt:Þ x∈Â (0:ℝ) 1:=cz ö;have HK:Ð (Þ x):=a5 ö;have As:(1:ℝ)≤(Ú (Þ x) 0:ℝ):=by exact_mod_cast Ŭ tt HK 0
   have GW:Þ (Þ x)∈Â (0:ℝ) 1:=cz HK;have QM:Ð (Þ (Þ x)):=a5 HK;have aI:∀w:ℝ,Ò^[m+2] (x,w)=Ò^[m] (Þ (Þ x),((Ú (Þ x) 0:ℝ)+((Ú x 0:ℝ)+w)⁻¹)⁻¹):=by intro w;rw[show m+2=m+(1+1)by ring,ik];congr 1
   rw[aI u,aI v];have Na:((Ú (Þ x) 0:ℝ)+((Ú x 0:ℝ)+u)⁻¹)⁻¹∈Ï (0:ℝ) 1:=dh As (dh xC hu);have M':((Ú (Þ x) 0:ℝ)+((Ú x 0:ℝ)+v)⁻¹)⁻¹∈Ï (0:ℝ) 1:=dh As (dh xC hv);have IG:=ih m (by omega) GW QM Na M';have h2:=uu xC As hu hv;calc|(Ò^[m] (Þ (Þ x),((Ú (Þ x) 0:ℝ)+((Ú x 0:ℝ)+u)⁻¹)⁻¹)).2-(Ò^[m] (Þ (Þ x),((Ú (Þ x) 0:ℝ)+((Ú x 0:ℝ)+v)⁻¹)⁻¹)).2|≤2*(1/2:ℝ)^m*|((Ú (Þ x) 0:ℝ)+((Ú x 0:ℝ)+u)⁻¹)⁻¹-((Ú (Þ x) 0:ℝ)+((Ú x 0:ℝ)+v)⁻¹)⁻¹|:=IG
   _≤2*(1/2:ℝ)^m*(|u-v|/4):=by refine Î h2 (by positivity)
   _=2*(1/2:ℝ)^(m+2)*|u-v|:=by ring
instance:İ ((volume:æ ℝ).restrict (Â (0:ℝ) 1)):=by constructor;rw[ay];simp[Ŷ]
instance:İ ú:=by rw[←A9.f1];exact wr ß.aemeasurable
def gw(p:ℝ×ℝ):ℝ:=1/(Ë 2*(1+p.1*p.2)^2)
def ŉ(x:ℝ):ℝ:=1/(Ë 2*(1+x))
def c7(x y:ℝ):ℝ:=(1+x)/(1+x*y)^2
lemma uo:Ç gw:=by unfold gw;fun_prop
lemma xV:Ç (fun p:ℝ×ℝ=>c7 p.1 p.2):=by unfold c7;fun_prop
lemma fJ:(0:ℝ)<Ë 2:=Ϩ (by norm_num)
lemma xY:(1/2:ℝ)≤Ë 2:=by have h:=kM;linarith
lemma ek{x y:ℝ}(hx:0≤x)(hy:0≤y):(1:ℝ)≤(1+x*y)^2:=by nlinarith[ï hx hy]
lemma sa{x y:ℝ}(hx:0≤x)(hy:0≤y):(0:ℝ)<1+x*y:=by nlinarith[ï hx hy]
lemma CN{x y:ℝ}(hx:(0:ℝ)≤x):gw (x,y)=ŉ x*c7 x y:=by
 have h1:(0:ℝ)<1+x:=by linarith
 simp only[gw,ŉ,c7];field_simp
lemma kq{x y:ℝ}(hx:x∈Ï (0:ℝ) 1)(hy:y∈Ï (0:ℝ) 1):0≤c7 x y:=by
 have h1:(0:ℝ)<1+x:=by linarith[hx.1]
 have h2:(0:ℝ)<1+x*y:=sa hx.1 hy.1;unfold c7;positivity
lemma tT{x y:ℝ}(hx:x∈Ï (0:ℝ) 1)(hy:y∈Ï (0:ℝ) 1):c7 x y≤2:=by
 have h1:(0:ℝ)<1+x:=by linarith[hx.1]
 have h2:(1:ℝ)≤(1+x*y)^2:=ek hx.1 hy.1;unfold c7;calc(1+x)/(1+x*y)^2≤(1+x)/1:=Κ h1.le ab h2
 _=1+x:=div_one _
 _≤2:=by linarith[hx.2]
lemma yc{x x' y:ℝ}(hx:x∈Ï (0:ℝ) 1)(ww:x'∈Ï (0:ℝ) 1)(hy:y∈Ï (0:ℝ) 1):|c7 x y-c7 x' y|≤4*|x-x'|:=by
 have Xl:(1:ℝ)≤(1+x*y)^2:=ek hx.1 hy.1;have Sc:(1:ℝ)≤(1+x'*y)^2:=ek ww.1 hy.1;have VP:(0:ℝ)<(1+x*y)^2:=Ł ab Xl;have Sb:(0:ℝ)<(1+x'*y)^2:=Ł ab Sc;have jE:c7 x y-c7 x' y=((1+x)*(1+x'*y)^2-(1+x*y)^2*(1+x'))/((1+x*y)^2*(1+x'*y)^2):=by unfold c7;exact div_sub_div _ _ (Ϸ VP) (Ϸ Sb)
 have rB:(1+x)*(1+x'*y)^2-(1+x*y)^2*(1+x')=(x-x')*(1-2*y-(x+x')*y^2-x*x'*y^2):=by ring
 have Wx:y^2≤1:=by nlinarith only[hy.1,hy.2,hy]
 have PG:(0:ℝ)≤y^2:=ϋ y;have OX:(x+x')*y^2≤2:=by nlinarith only[ï (Ey hx.1 ww.1) (by linarith:(0:ℝ)≤1-y^2),hx.2,ww.2,hx,ww,Wx]
 have Yr:(0:ℝ)≤(x+x')*y^2:=ï (Ey hx.1 ww.1) PG;have Yq:x*x'*y^2≤1:=by nlinarith only[ï (ï hx.1 ww.1) (by linarith:(0:ℝ)≤1-y^2),ï hx.1 (by linarith[ww.2]:(0:ℝ)≤1-x'),hx.2,hx,ww,Wx]
 have Yp:(0:ℝ)≤x*x'*y^2:=ï (ï hx.1 ww.1) PG;have ZH:|1-2*y-(x+x')*y^2-x*x'*y^2|≤4:=by
  rw[az];constructor;·linarith[hy.2]
  ·linarith[hy.1]
 have dB:(1:ℝ)≤(1+x*y)^2*(1+x'*y)^2:=by nlinarith only[Xl,Sc]
 rw[jE,rB,q0,Ϗ];calc|x-x'| *|1-2*y-(x+x')*y^2-x*x'*y^2|/|(1+x*y)^2*(1+x'*y)^2|≤|x-x'| *|1-2*y-(x+x')*y^2-x*x'*y^2|:=by refine BJ (by positivity) ?_;rw[bA (by positivity)];exact dB
 _≤|x-x'| *4:=Î ZH (ĥ _)
 _=4*|x-x'|:=by ring
lemma zM{x:ℝ}(hx:x∈Ï (0:ℝ) 1):∫y in Â (0:ℝ) 1,c7 x y=1:=by
 have h1:(0:ℝ)<1+x:=by linarith[hx.1]
 have uD:∫y in Â (0:ℝ) 1,c7 x y=∫y in(0:ℝ)..1,c7 x y:=by rw[ύ (by norm_num:(0:ℝ)≤1),ϩ]
 rw[uD];have ap:(fun y:ℝ=>c7 x y)=fun y:ℝ=>(1+x)*(1/(1+x*y)^2):=by funext y;unfold c7;ring
 rw[ap,c2,A9.g9 x hx.1];field_simp
def dq(f:ℝ×ℝ→ℝ)(x:ℝ):ℝ:=∫y in Â (0:ℝ) 1,f (x,y)*c7 x y
lemma iv{h:ℝ→ℝ}(C:ℝ)(hm:Ç h)(hb:∀y∈Â (0:ℝ) 1,|h y|≤C):fD h (Â (0:ℝ) 1) volume:=by refine b2 hm.aestronglyMeasurable C ?_;filter_upwards[đ Õ]with y hy;rw[í];exact hb y hy
lemma wN{f:ℝ×ℝ→ℝ}(hf:Ç f)(x:ℝ):Ç (fun y=>f (x,y)):=hf.comp (Ù.prodMk gb)
lemma d1{f:ℝ×ℝ→ℝ}(hf:Ç f)(j4:∀p,f p∈Ï (0:ℝ) 1){x:ℝ}(hx:x∈Ï (0:ℝ) 1):fD (fun y=>f (x,y)*c7 x y) (Â (0:ℝ) 1) volume:=by
 refine iv 2 ((wN hf x).mul (by unfold c7;fun_prop)) ?_;intro y hy;have AM:y∈Ï (0:ℝ) 1:=Ś hy;rw[Ϗ,Ć (j4 (x,y)).1,Ć (kq hx AM)];calc f (x,y)*c7 x y≤1*2:=ό (j4 (x,y)).2 (tT hx AM) (kq hx AM) ab.le
 _=2:=bY 2
lemma vI{f:ℝ×ℝ→ℝ}(j4:∀p,f p∈Ï (0:ℝ) 1){x:ℝ}(hx:x∈Ï (0:ℝ) 1):0≤dq f x:=by refine setIntegral_nonneg Õ (fun y hy=>?_);exact ï (j4 (x,y)).1 (kq hx (Ś hy))
lemma vJ{f:ℝ×ℝ→ℝ}(hf:Ç f)(j4:∀p,f p∈Ï (0:ℝ) 1){x:ℝ}(hx:x∈Ï (0:ℝ) 1):dq f x≤1:=by
 have hint:=d1 hf j4 hx;have QO:fD (fun y=>c7 x y) (Â (0:ℝ) 1) volume:=by refine iv 2 (by unfold c7;fun_prop) (fun y hy=>?_);have AM:y∈Ï (0:ℝ) 1:=Ś hy;rw[Ć (kq hx AM)];exact tT hx AM
 calc
 dq f x≤∫y in Â (0:ℝ) 1,c7 x y:=by
  refine setIntegral_mono_on hint QO Õ (fun y hy=>?_);have AM:y∈Ï (0:ℝ) 1:=Ś hy;calc f (x,y)*c7 x y≤1*c7 x y:=ę (j4 (x,y)).2 (kq hx AM)
  _=c7 x y:=bY _
 _=1:=zM hx
lemma lR{f:ℝ×ℝ→ℝ}(hf:Ç f):Ç (dq f):=by have h:StronglyMeasurable (fun p:ℝ×ℝ=>f p*c7 p.1 p.2):=(hf.mul xV).stronglyMeasurable;exact h.integral_prod_right'.measurable
lemma xQ{f:ℝ×ℝ→ℝ}(hf:Ç f)(j4:∀p,f p∈Ï (0:ℝ) 1){L:ℝ}(hL:0≤L)(H2:∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃x'⦄,x'∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→|f (x,y)-f (x',y)|≤L*|x-x'|):A0.ğ (2*L+4) (dq f):=by
 intro x hx x' ww;have hint:=d1 hf j4 hx;have QP:=d1 hf j4 ww;have ds:dq f x-dq f x'=∫y in Â (0:ℝ) 1,(f (x,y)*c7 x y-f (x',y)*c7 x' y):=(ar hint QP).symm;rw[ds];have Gw:∀ᵐy∂(volume.restrict (Â (0:ℝ) 1)),‖f (x,y)*c7 x y-f (x',y)*c7 x' y‖≤(2*L+4)*|x-x'|:=by
  filter_upwards[đ Õ]with y hy;have AM:y∈Ï (0:ℝ) 1:=Ś hy;have ap:f (x,y)*c7 x y-f (x',y)*c7 x' y=(f (x,y)-f (x',y))*c7 x y+f (x',y)*(c7 x y-c7 x' y):=by ring
  rw[í,ap];calc|(f (x,y)-f (x',y))*c7 x y+f (x',y)*(c7 x y-c7 x' y)|≤|(f (x,y)-f (x',y))*c7 x y|+|f (x',y)*(c7 x y-c7 x' y)|:=OH _ _
  _=|f (x,y)-f (x',y)| *|c7 x y|+|f (x',y)| *|c7 x y-c7 x' y|:=by rw[Ϗ,Ϗ]
  _≤(L*|x-x'|)*2+1*(4*|x-x'|):=by
   refine ο (ό (H2 hx ww AM) ?_ (ĥ _) (by positivity)) (ό ?_ (yc hx ww AM) (ĥ _) ab.le);·rw[Ć (kq hx AM)];exact tT hx AM
   ·rw[Ć (j4 (x',y)).1];exact(j4 (x',y)).2
  _=(2*L+4)*|x-x'|:=by ring
 calc|∫y in Â (0:ℝ) 1,(f (x,y)*c7 x y-f (x',y)*c7 x' y)|≤(2*L+4)*|x-x'| *((volume.restrict (Â (0:ℝ) 1)) Ň).toReal:=by rw[←í];exact ϗ Gw
 _=(2*L+4)*|x-x'|:=by rw[measure_univ];simp
lemma k0{F:ℝ→ℝ}(R7:Ç F){CF:ℝ}(Xj:∀x,|F x|≤CF){f:ℝ×ℝ→ℝ}(hf:Ç f)(j4:∀p,f p∈Ï (0:ℝ) 1):∫p,F p.1*f p∂é=∫x,F x*dq f x∂ú:=by
 have hCF:0≤CF:=û (ĥ _) (Xj 0);have Ud:é=(volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)).withDensity B3.dens:=rfl;have QX:ú=(volume.restrict (Â (0:ℝ) 1)).withDensity (fun x=>À (ŉ x)):=rfl;rw[Ud,ϸ B3.jV (Ê (fun _=>cr)) _,QX,ϸ (by unfold ŉ;fun_prop:Ç fun x=>À (ŉ x)) (Ê (fun _=>cr)) _];have KQ:∫p,(B3.dens p).toReal•(F p.1*f p)∂(volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1))=∫p in Â (0:ℝ) 1×ˢÂ (0:ℝ) 1,gw p*(F p.1*f p):=by
  refine kc (Õ.prod Õ) (Ê (fun p hp=>?_));have Ī:0≤gw p:=by have h2:(0:ℝ)<1+p.1*p.2:=sa hp.1.1.le hp.2.1.le;unfold gw;positivity
  simp only[B3.dens,fC];rw[show(1/(Ë 2*(1+p.1*p.2)^2))=gw p from rfl,Ņ Ī]
 have KO:∫x,(À (ŉ x)).toReal•(F x*dq f x)∂(volume.restrict (Â (0:ℝ) 1))=∫x in Â (0:ℝ) 1,ŉ x*(F x*dq f x):=by
  refine kc Õ (Ê (fun x hx=>?_));have Ī:0≤ŉ x:=by
   have h1:(0:ℝ)<1+x:=by linarith[hx.1]
   unfold ŉ;positivity
  rw[fC,Ņ Ī]
 rw[KQ,KO];have NK:∀p:ℝ×ℝ,p∈Â (0:ℝ) 1×ˢÂ (0:ℝ) 1→|gw p|≤2:=by
  intro p hp;have G9:(1:ℝ)≤(1+p.1*p.2)^2:=ek hp.1.1.le hp.2.1.le;have dB:(1/2:ℝ)≤Ë 2*(1+p.1*p.2)^2:=by nlinarith[xY,fJ,ï fJ.le (by linarith:(0:ℝ)≤(1+p.1*p.2)^2-1)]
  unfold gw;rw[Ć (by positivity)];calc 1/(Ë 2*(1+p.1*p.2)^2)≤1/(1/2:ℝ):=Κ ab.le (by norm_num) dB
  _=2:=by norm_num
 have IF:Ĕ (fun p:ℝ×ℝ=>gw p*(F p.1*f p)) (((volume:æ ℝ).restrict (Â (0:ℝ) 1)).prod ((volume:æ ℝ).restrict (Â (0:ℝ) 1))):=by
  have FY:∀ᵐp∂(((volume:æ ℝ).restrict (Â (0:ℝ) 1)).prod ((volume:æ ℝ).restrict (Â (0:ℝ) 1))),p∈Â (0:ℝ) 1×ˢÂ (0:ℝ) 1:=by rw[←A9.Ũ];exact đ (Õ.prod Õ)
  refine b2 ((uo.mul ((R7.comp ß).mul hf)).aestronglyMeasurable) (2*(CF*1)) ?_;filter_upwards[FY]with p hp;rw[í,Ϗ,Ϗ];refine ό (NK p hp) (ό (Xj p.1) ?_ (ĥ _) hCF) (by positivity) (by norm_num);rw[Ć (j4 p).1];exact(j4 p).2
 rw[A9.Ũ,vE _ IF];refine kc Õ (Ê (fun x hx=>?_));have ww:x∈Ï (0:ℝ) 1:=Ś hx;calc∫y in Â (0:ℝ) 1,gw (x,y)*(F x*f (x,y))=∫y in Â (0:ℝ) 1,ŉ x*(F x*(f (x,y)*c7 x y)):=by refine kc Õ (Ê (fun y _=>?_));rw[CN ww.1];ring
 _=ŉ x*∫y in Â (0:ℝ) 1,F x*(f (x,y)*c7 x y):=Ĝ _ _
 _=ŉ x*(F x*∫y in Â (0:ℝ) 1,f (x,y)*c7 x y):=by rw[Ĝ]
 _=ŉ x*(F x*dq f x):=rfl
lemma kg{a:ℝ}(ha:a∈Ï (0:ℝ) 1):∫⁻x in jP (0:ℝ) a,À (ŉ x)=À (Ë (1+a)/Ë 2):=by
 have tC:Ae ŉ (Ï (0:ℝ) a):=by
  unfold ŉ;refine h7 iI (by fun_prop) ?_;intro x hx;have h1:(0:ℝ)<1+x:=by linarith[hx.1]
  exact bC fJ.ne' h1.ne'
 have Oe:fD ŉ (jP (0:ℝ) a) volume:=tC.integrableOn_Icc.mono_set Ioc_subset_Icc_self;have rC:0≤ᵐ[volume.restrict (jP (0:ℝ) a)]ŉ:=by
  filter_upwards[đ aQ]with x hx;have h1:(0:ℝ)<1+x:=by linarith[hx.1]
  unfold ŉ;positivity
 rw[←lC Oe rC];congr 1;rw[←ύ ha.1];have ov:∀y∈jt (0:ℝ) a,cF (fun t:ℝ=>Ë (1+t)/Ë 2) (ŉ y) y:=by
  intro y hy;rw[lZ ha.1]at hy;have h1:(0:ℝ)<1+y:=by linarith[hy.1]
  have h2:cF (fun t:ℝ=>1+t) 1 y:=by simpa using(ge y).const_add (1:ℝ)
  have h3:cF (fun t:ℝ=>Ë (1+t)) (1/(1+y)) y:=h2.log h1.ne';have h4:=h3.div_const (Ë 2);convert! h4 using 1;unfold ŉ;field_simp
 have hint:r0 ŉ volume 0 a:=by refine kr ?_;rwa[lZ ha.1]
 rw[dZ ov hint];simp
lemma fO:ú=A0.Å:=by
 refine vw ú A0.Å (fun a=>?_);have hR:A0.Å (bn a)=À (A0.Ű a):=by have h:=(A0.bj).measure_Iic A0.dx a;rw[show A0.Å=A0.bj.measure from rfl,h];norm_num;rfl
 have hL:ú (bn a)=∫⁻x in bn a∩Â (0:ℝ) 1,À (ŉ x):=by rw[show ú=(volume.restrict (Â (0:ℝ) 1)).withDensity (fun x=>À (ŉ x))from rfl,Ė _ nh,aZ nh]
 rw[hL,hR];rcases uK a 0 with O3|O3
 ·have he:bn a∩Â (0:ℝ) 1=∅:=by ext x;simp only[Ő,s0,n_,dv,xK,not_and];intro Mv qe;linarith[qe]
  rw[he,A0.b6 O3];simp
 ·rcases Ev a 1 with Fe|Fe
  ·have he:bn a∩Â (0:ℝ) 1=jP 0 a:=by
    ext x;simp only[Ő,s0,n_,q7];constructor;·rintro⟨Mv,qe,_⟩;exact⟨qe,Mv⟩
    ·rintro⟨qe,Mv⟩;exact⟨Mv,qe,ł Mv Fe⟩
   rw[he,kg ⟨O3.le,Fe.le⟩];congr 1;rw[A0.Ű,A0.aB ⟨O3.le,Fe.le⟩]
  ·have he:bn a∩Â (0:ℝ) 1=Â 0 1:=by ext x;simp only[Ő,s0,n_,and_iff_right_iff_imp];rintro⟨_,tt⟩;linarith
   rw[he,zq XG,kg (⟨Ϯ,jv (1:ℝ)⟩:(1:ℝ)∈Ï (0:ℝ) 1),A0.ep Fe];congr 1;rw[show(1:ℝ)+1=2 by norm_num];exact div_self fJ.ne'
lemma lo{φ:ℝ→ℝ}(Px:Ç φ):∫x,φ x∂ú=∫p,φ p.1∂é:=by rw[←A9.f1];exact cE ß.aemeasurable Px.aestronglyMeasurable
lemma tI{A K:ℝ}{F:ℝ→ℝ}(hK:0≤K)(R7:Ç F)(O4:A0.Ļ F)(Oo:A0.ō A F)(hFL:A0.ğ K F){G:ℝ→ℝ}(VE:Ç G){M:ℝ}(S':∀x,|G x|≤M)(q:ℕ):|(∫x,F x*G (A0.ī q x)∂A0.Å)-(∫x,F x∂A0.Å)*∫x,G x∂A0.Å|≤(527/540:ℝ)^q*K*M:=by
 have hM:0≤M:=û (ĥ _) (S' 0);have F5:(0:ℝ)≤A:=û (O4 (⟨jv 0,Ϯ⟩:(0:ℝ)∈Ï (0:ℝ) 1)) (Oo (⟨jv 0,Ϯ⟩:(0:ℝ)∈Ï (0:ℝ) 1));have NX:=A0.Δ R7 VE O4 Oo q;have hb:=A0.ŷ O4 Oo q;have R1:Ĕ ((A0.Ģ^[q]) F) A0.Å:=A0.ϓ R7 O4 Oo q;have IK:Ĕ G A0.Å:=b2 VE.aestronglyMeasurable M (Ê (fun x=>by rw[í];exact S' x));have Hk:Ĕ (fun y=>(A0.Ģ^[q]) F y*G y) A0.Å:=by refine b2 (R1.aestronglyMeasurable.mul VE.aestronglyMeasurable) (A*M) ?_;filter_upwards[A0.ĺ]with y hy;have k1:y∈Ï (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;rw[í,Ϗ];refine ό ?_ (S' y) (ĥ _) F5;rw[Ć (hb.1 k1)];exact hb.2 k1
 have jE:∀y∈Ï (0:ℝ) 1,|(A0.Ģ^[q]) F y-∫x,F x∂A0.Å|≤(527/540:ℝ)^q*K:=fun y hy=>A0.ch hK R7 O4 Oo hFL q hy;rw[NX];have pw:(∫y,(A0.Ģ^[q]) F y*G y∂A0.Å)-(∫x,F x∂A0.Å)*∫x,G x∂A0.Å=∫y,((A0.Ģ^[q]) F y-∫x,F x∂A0.Å)*G y∂A0.Å:=by rw[←Ĝ,←ar Hk (IK.const_mul _)];exact Ĩ (Ê (fun y=>by ring))
 rw[pw,←í];have U2:∀ᵐy∂A0.Å,‖((A0.Ģ^[q]) F y-∫x,F x∂A0.Å)*G y‖≤(527/540:ℝ)^q*K*M:=by filter_upwards[A0.ĺ]with y hy;have k1:y∈Ï (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;rw[í,Ϗ];exact ό (jE y k1) (S' y) (ĥ _) (by positivity)
 calc‖∫y,((A0.Ģ^[q]) F y-∫x,F x∂A0.Å)*G y∂A0.Å‖≤(527/540:ℝ)^q*K*M*(A0.Å Ň).toReal:=ϗ U2
 _=(527/540:ℝ)^q*K*M:=by rw[measure_univ];simp
lemma ħ{α:Type*}[ļ α]{μ:æ α}[ϴ μ]{h:α→ℝ}(hm:Ç h){C:ℝ}(hb:∀ᵐx∂μ,|h x|≤C):Ĕ h μ:=b2 hm.aestronglyMeasurable C (hb.mono (fun x hx=>by rwa[í]))
lemma iF{α:Type*}[ļ α]{μ:æ α}[İ μ]{dr fk:α→ℝ}(HP:Ĕ dr μ)(Jh:Ĕ fk μ){C:ℝ}(hb:∀ᵐx∂μ,|dr x-fk x|≤C):|(∫x,dr x∂μ)-∫x,fk x∂μ|≤C:=by
 rw[←ar HP Jh,←í];calc‖∫x,(dr x-fk x)∂μ‖≤C*(μ Ň).toReal:=ϗ (hb.mono (fun x hx=>by rwa[í]))
 _=C:=by rw[measure_univ];simp
lemma jm{g:ℝ×ℝ→ℝ}{Lg:ℝ}(Gx:0≤Lg)(DV:∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→∀⦃y'⦄,y'∈Ï (0:ℝ) 1→|g (x,y)-g (x,y')|≤Lg*|y-y'|)(j:ℕ){x:ℝ}(hx:x∈Â (0:ℝ) 1)(ö:Ð x){u v:ℝ}(hu:u∈Ï (0:ℝ) 1)(hv:v∈Ï (0:ℝ) 1):|g (Ò^[j] (x,u))-g (Ò^[j] (x,v))|≤Lg*(2*(1/2:ℝ)^j*|u-v|):=by
 have HX:(Ò^[j] (x,v)).1=(Ò^[j] (x,u)).1:=by rw[σ,σ]
 have X':(Ò^[j] (x,u)).1∈Ï (0:ℝ) 1:=by rw[σ];exact Ś (Ċ hx ö j)
 have h1:(Ò^[j] (x,u)).2∈Ï (0:ℝ) 1:=m7 hx ö hu j;have h2:(Ò^[j] (x,v)).2∈Ï (0:ℝ) 1:=m7 hx ö hv j;have Ua:=us j hx ö hu hv;have JO:Ò^[j] (x,v)=((Ò^[j] (x,u)).1,(Ò^[j] (x,v)).2):=Prod.ext HX rfl;have JQ:Ò^[j] (x,u)=((Ò^[j] (x,u)).1,(Ò^[j] (x,u)).2):=rfl;calc|g (Ò^[j] (x,u))-g (Ò^[j] (x,v))|=|g ((Ò^[j] (x,u)).1,(Ò^[j] (x,u)).2)-g ((Ò^[j] (x,u)).1,(Ò^[j] (x,v)).2)|:=by rw[←JQ,←JO]
 _≤Lg*|(Ò^[j] (x,u)).2-(Ò^[j] (x,v)).2|:=DV X' h1 h2
 _≤Lg*(2*(1/2:ℝ)^j*|u-v|):=Î Ua Gx
lemma tR(a b c d e:ℝ):|a-e|≤|a-b|+|b-c|+|c-d|+|d-e|:=by
 calc|a-e|≤|a-d|+|d-e|:=OG a d e
 _≤(|a-c|+|c-d|)+|d-e|:=by linarith[OG a c d]
 _≤((|a-b|+|b-c|)+|c-d|)+|d-e|:=by linarith[OG a b c]
 _=|a-b|+|b-c|+|c-d|+|d-e|:=by ring
lemma ur{f g:ℝ×ℝ→ℝ}(hf:Ç f)(hg:Ç g)(j4:∀p,f p∈Ï (0:ℝ) 1)(Ko:∀p,g p∈Ï (0:ℝ) 1){Lf:ℝ}(Vw:0≤Lf)(H2:∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃x'⦄,x'∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→|f (x,y)-f (x',y)|≤Lf*|x-x'|){Lg:ℝ}(Gx:0≤Lg)(DV:∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→∀⦃y'⦄,y'∈Ï (0:ℝ) 1→|g (x,y)-g (x,y')|≤Lg*|y-y'|)(m:ℕ):|(∫p,f p*g (Ò^[m] p)∂é)-(∫p,f p∂é)*∫p,g p∂é|≤(2*Lf+4+6*Lg)*(527/540:ℝ)^(m/2):=by
 have Dc:∀p,|f p|≤1:=fun p=>az.mpr ⟨by linarith[(j4 p).1],(j4 p).2⟩;have Jj:∀p,|g p|≤1:=fun p=>az.mpr ⟨by linarith[(Ko p).1],(Ko p).2⟩;have xx:(1/2:ℝ)∈Ï (0:ℝ) 1:=by norm_num
 set K:=m/2 with Xf;set q:=m-m/2 with WL;have hKq:K+q=m:=by omega
 have RY:K≤q:=by omega
 have RZ:K≤ m:=by omega
 have FF:Ç (Ò^[m]):=ϒ.iterate m;have Py:Ç (Ò^[K]):=ϒ.iterate K;set Gm:ℝ→ℝ:=fun x=>g (Ò^[m] (x,1/2))with IJ;set w0:ℝ→ℝ:=fun x'=>g (Ò^[K] (x',1/2))with E3;have Ok:Ç Gm:=hg.comp (FF.comp (gb.prodMk Ù));have E4:Ç w0:=hg.comp (Py.comp (gb.prodMk Ù));have Ol:∀x,|Gm x|≤1:=fun x=>Jj _;have HS:∀x,|w0 x|≤1:=fun x=>Jj _;have Kk:Ĕ (fun p=>f p*g (Ò^[m] p)) é:=by refine ħ (hf.mul (hg.comp FF)) (C:=1) (Ê (fun p=>?_));rw[Ϗ];exact lA (Dc p) (ĥ _) (Jj _)
 have HN:Ĕ (fun p=>Gm p.1*f p) é:=by refine ħ ((Ok.comp ß).mul hf) (C:=1) (Ê (fun p=>?_));rw[Ϗ];exact lA (Ol _) (ĥ _) (Dc p)
 have GX:∀ᵐx∂ú,0≤dq f x∧dq f x≤1:=by filter_upwards[mI]with x hx;exact⟨vI j4 (Ś hx),vJ hf j4 (Ś hx)⟩
 have HM:Ĕ (fun x=>Gm x*dq f x) ú:=by refine ħ (Ok.mul (lR hf)) (C:=1) ?_;filter_upwards[GX]with x hx;rw[Ϗ];exact lA (Ol x) (ĥ _) (az.mpr ⟨by linarith only[hx.1,hx],hx.2⟩)
 have Kj:Ĕ (fun x=>dq f x*w0 (A0.ī q x)) ú:=by refine ħ ((lR hf).mul (E4.comp (A0.en q))) (C:=1) ?_;filter_upwards[GX]with x hx;rw[Ϗ];exact lA (az.mpr ⟨by linarith only[hx.1,hx],hx.2⟩) (ĥ _) (HS _)
 have hE1:|(∫p,f p*g (Ò^[m] p)∂é)-∫p,Gm p.1*f p∂é|≤2*Lg*(1/2:ℝ)^m:=by
  refine iF Kk HN ?_;filter_upwards[pY]with p hp;obtain⟨hx,hy,ö⟩:=hp;have AM:p.2∈Ï (0:ℝ) 1:=Ś hy;have QY:=jm Gx DV m hx ö AM xx;have Lw:|p.2-1/2|≤1:=by rw[az];constructor<;>[linarith only[hy.1,hy];linarith only[hy.2,hy]]
  have AZ:f p*g (Ò^[m] p)-Gm p.1*f p=f p*(g (Ò^[m] (p.1,p.2))-g (Ò^[m] (p.1,1/2))):=by rw[IJ];ring_nf
  rw[AZ,Ϗ];calc|f p| *|g (Ò^[m] (p.1,p.2))-g (Ò^[m] (p.1,1/2))|≤1*(Lg*(2*(1/2:ℝ)^m*|p.2-1/2|)):=ό (Dc p) QY (ĥ _) ab.le
  _≤2*Lg*(1/2:ℝ)^m:=by rw[bY];nlinarith only[xI (by norm_num:(0:ℝ)<1/2) m,Lw,ï Gx (xI (by norm_num:(0:ℝ)<1/2) m).le,Gx]
 have hE2:∫p,Gm p.1*f p∂é=∫x,Gm x*dq f x∂ú:=k0 Ok Ol hf j4;have hE3:|(∫x,Gm x*dq f x∂ú)-∫x,dq f x*w0 (A0.ī q x)∂ú|≤2*Lg*(1/2:ℝ)^K:=by
  refine iF HM Kj ?_;filter_upwards[mI,nZ,GX]with x hx ö WC;have ap:Ò^[m] (x,(1:ℝ)/2)=Ò^[K] (Ò^[q] (x,(1:ℝ)/2)):=by rw[←hKq,ik]
  have ZV:È x q∈Â (0:ℝ) 1:=Ċ hx ö q;have RC:Ð (È x q):=iy ö q;have RA:(Ò^[q] (x,(1:ℝ)/2)).2∈Ï (0:ℝ) 1:=m7 hx ö xx q;have v2:Ò^[q] (x,(1:ℝ)/2)=(È x q,(Ò^[q] (x,(1:ℝ)/2)).2):=Prod.ext (σ q (x,1/2)) rfl;have QY:|Gm x-w0 (A0.ī q x)|≤Lg*(2*(1/2:ℝ)^K*1):=by
   have Ho:A0.ī q x=È x q:=(db x q).symm;have h1:Gm x=g (Ò^[K] (È x q,(Ò^[q] (x,(1:ℝ)/2)).2)):=by rw[IJ];simp only;rw[ap,v2]
   have h2:w0 (A0.ī q x)=g (Ò^[K] (È x q,(1:ℝ)/2)):=by rw[E3,Ho]
   rw[h1,h2];have:=jm Gx DV K ZV RC RA xx;refine this.trans ?_;have Lw:|(Ò^[q] (x,(1:ℝ)/2)).2-1/2|≤1:=by rw[az];constructor<;>[linarith only[RA.1,RA];linarith only[RA.2,RA]]
   have rC:(0:ℝ)≤2*(1/2:ℝ)^K:=by positivity
   refine Î ?_ Gx;nlinarith only[xI (by norm_num:(0:ℝ)<1/2) K,Lw,rC]
  have AZ:Gm x*dq f x-dq f x*w0 (A0.ī q x)=dq f x*(Gm x-w0 (A0.ī q x)):=by ring
  rw[AZ,Ϗ];calc|dq f x| *|Gm x-w0 (A0.ī q x)|≤1*(Lg*(2*(1/2:ℝ)^K*1)):=ό (az.mpr ⟨by linarith[WC.1],WC.2⟩) QY (ĥ _) ab.le
  _=2*Lg*(1/2:ℝ)^K:=by ring
 have hE4:|(∫x,dq f x*w0 (A0.ī q x)∂ú)-(∫x,dq f x∂ú)*∫x,w0 x∂ú|≤(527/540:ℝ)^q*(2*Lf+4)*1:=by have h:=tI (A:=1) (K:=2*Lf+4) (by positivity) (lR hf) (fun x hx=>vI j4 hx) (fun x hx=>vJ hf j4 hx) (xQ hf j4 Vw H2) E4 (M:=1) HS q;rwa[←fO]at h
 have VM:∫x,dq f x∂ú=∫p,f p∂é:=by have h:=k0 (F:=fun _=>(1:ℝ)) Ù (CF:=1) (fun x=>by norm_num) hf j4;simpa using h.symm
 have VL:|(∫x,w0 x∂ú)-∫p,g p∂é|≤2*Lg*(1/2:ℝ)^K:=by
  have MF:∫x,w0 x∂ú=∫p,w0 p.1∂é:=lo E4;have Jf:ś (Ò^[K]) é é:=B3.Ζ.iterate K;have wV:∫p,g (Ò^[K] p)∂é=∫p,g p∂é:=by
   calc∫p,g (Ò^[K] p)∂é=∫y,g y∂(é.map (Ò^[K])):=(cE Jf.measurable.aemeasurable hg.aestronglyMeasurable).symm
   _=∫p,g p∂é:=by rw[Jf.map_eq]
  rw[MF,←wV];have Cw:Ĕ (fun p:ℝ×ℝ=>w0 p.1) é:=ħ (E4.comp ß) (Ê (fun p=>HS _));have Cv:Ĕ (fun p=>g (Ò^[K] p)) é:=ħ (hg.comp Py) (Ê (fun p=>Jj _));refine iF Cw Cv ?_;filter_upwards[pY]with p hp;obtain⟨hx,hy,ö⟩:=hp;have AM:p.2∈Ï (0:ℝ) 1:=Ś hy;have QY:=jm Gx DV K hx ö xx AM;have Lw:|1/2-p.2|≤1:=by rw[az];constructor<;>[linarith[hy.2];linarith[hy.1]]
  calc|w0 p.1-g (Ò^[K] p)|=|g (Ò^[K] (p.1,1/2))-g (Ò^[K] (p.1,p.2))|:=by rw[E3]
  _≤Lg*(2*(1/2:ℝ)^K*|1/2-p.2|):=QY
  _≤2*Lg*(1/2:ℝ)^K:=by nlinarith only[xI (by norm_num:(0:ℝ)<1/2) K,Lw,ï Gx (xI (by norm_num:(0:ℝ)<1/2) K).le,Gx]
 have Jk:|∫p,f p∂é|≤1:=by
  rw[Ć (CW (fun p=>(j4 p).1))];calc∫p,f p∂é≤∫_p,(1:ℝ)∂é:=by refine oY (ħ hf (Ê Dc)) (ź 1) (fun p=>(j4 p).2)
  _=1:=by simp
 have y3:|(∫p,f p*g (Ò^[m] p)∂é)-(∫p,f p∂é)*∫p,g p∂é|≤2*Lg*(1/2:ℝ)^m+2*Lg*(1/2:ℝ)^K+(527/540:ℝ)^q*(2*Lf+4)+2*Lg*(1/2:ℝ)^K:=by
  have HG:|(∫x,dq f x∂ú)*(∫x,w0 x∂ú)-(∫p,f p∂é)*∫p,g p∂é|≤2*Lg*(1/2:ℝ)^K:=by
   rw[VM];have:(∫p,f p∂é)*(∫x,w0 x∂ú)-(∫p,f p∂é)*∫p,g p∂é=(∫p,f p∂é)*((∫x,w0 x∂ú)-∫p,g p∂é):=by ring
   rw[this,Ϗ];calc|∫p,f p∂é| *|(∫x,w0 x∂ú)-∫p,g p∂é|≤1*(2*Lg*(1/2:ℝ)^K):=ό Jk VL (ĥ _) ab.le
   _=2*Lg*(1/2:ℝ)^K:=bY _
  calc|(∫p,f p*g (Ò^[m] p)∂é)-(∫p,f p∂é)*∫p,g p∂é|≤|(∫p,f p*g (Ò^[m] p)∂é)-∫p,Gm p.1*f p∂é|+|(∫p,Gm p.1*f p∂é)-∫x,dq f x*w0 (A0.ī q x)∂ú|+|(∫x,dq f x*w0 (A0.ī q x)∂ú)-(∫x,dq f x∂ú)*∫x,w0 x∂ú|+|(∫x,dq f x∂ú)*(∫x,w0 x∂ú)-(∫p,f p∂é)*∫p,g p∂é|:=by exact tR _ _ _ _ _
  _≤2*Lg*(1/2:ℝ)^m+2*Lg*(1/2:ℝ)^K+(527/540:ℝ)^q*(2*Lf+4)+2*Lg*(1/2:ℝ)^K:=by
   have Hw:|(∫p,Gm p.1*f p∂é)-∫x,dq f x*w0 (A0.ī q x)∂ú|≤2*Lg*(1/2:ℝ)^K:=by rw[hE2];exact hE3
   have VN:|(∫x,dq f x*w0 (A0.ī q x)∂ú)-(∫x,dq f x∂ú)*∫x,w0 x∂ú|≤(527/540:ℝ)^q*(2*Lf+4):=by
    calc _≤(527/540:ℝ)^q*(2*Lf+4)*1:=hE4
    _=(527/540:ℝ)^q*(2*Lf+4):=ώ _
   exact ο (ο (ο hE1 Hw) VN) HG
 refine y3.trans ?_;have Uf:(0:ℝ)≤527/540:=by norm_num
 have MQ:(527/540:ℝ)≤1:=by norm_num
 have HR:(1/2:ℝ)≤527/540:=by norm_num
 have YD:(1/2:ℝ)^m≤(527/540:ℝ)^K:=(pc (by norm_num) (by norm_num) RZ).trans (zk (by norm_num) HR K);have WN:(1/2:ℝ)^K≤(527/540:ℝ)^K:=zk (by norm_num) HR K;have YC:(527/540:ℝ)^q≤(527/540:ℝ)^K:=pc Uf MQ RY;have Z5:(0:ℝ)≤(527/540:ℝ)^K:=by positivity
 calc
 2*Lg*(1/2:ℝ)^m+2*Lg*(1/2:ℝ)^K+(527/540:ℝ)^q*(2*Lf+4)+2*Lg*(1/2:ℝ)^K≤2*Lg*(527/540:ℝ)^K+2*Lg*(527/540:ℝ)^K+(527/540:ℝ)^K*(2*Lf+4)+2*Lg*(527/540:ℝ)^K:=by
  refine ο (ο (ο ?_ ?_) ?_) ?_;·exact Î YD (by positivity)
  ·exact Î WN (by positivity)
  ·exact ę YC (by positivity)
  ·exact Î WN (by positivity)
 _=(2*Lf+4+6*Lg)*(527/540:ℝ)^K:=by ring
lemma wP{f g:ℝ×ℝ→ℝ}(hf:Ç f)(hg:Ç g)(j4:∀p,f p∈Ï (0:ℝ) 1)(Ko:∀p,g p∈Ï (0:ℝ) 1){Lf:ℝ}(Vw:0≤Lf)(H2:∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃x'⦄,x'∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→|f (x,y)-f (x',y)|≤Lf*|x-x'|){Lg:ℝ}(Gx:0≤Lg)(DV:∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→∀⦃y'⦄,y'∈Ï (0:ℝ) 1→|g (x,y)-g (x,y')|≤Lg*|y-y'|):ë (fun m=>∫p,f p*g (Ò^[m] p)∂é) ĸ (𝓝 ((∫p,f p∂é)*∫p,g p∂é)):=by
 rw[←tendsto_sub_nhds_zero_iff];have hb:∀m:ℕ,‖(∫p,f p*g (Ò^[m] p)∂é)-(∫p,f p∂é)*∫p,g p∂é‖≤(2*Lf+4+6*Lg)*(527/540:ℝ)^(m/2):=fun m=>by rw[í];exact ur hf hg j4 Ko Vw H2 Gx DV m
 have h1:ë (fun n:ℕ=>(527/540:ℝ)^n) ĸ (𝓝 0):=xH (by norm_num) (by norm_num);have h2:ë (fun m:ℕ=>m/2) ĸ ĸ:=by refine Filter.tendsto_atTop_atTop.mpr (fun b=>⟨2*b,fun a ha=>?_⟩);omega
 have h4:=(h1.comp h2).const_mul (2*Lf+4+6*Lg);rw[mul_zero]at h4;exact squeeze_zero_norm hb h4
lemma ag{S:ū (ℝ×ℝ)}(hS:Í S):∫p,S.indicator (fun _=>(1:ℝ)) p∂é=é.real S:=by rw[show(S.indicator (fun _=>(1:ℝ)))=S.indicator 1 from rfl];exact integral_indicator_one hS
lemma kk{A:ū (ℝ×ℝ)}(hA:Í A){ε:ℝ}(d5:0<ε):∃φ:ℝ×ℝ→ℝ,∃L:ℝ,0≤L∧Ç φ∧(∀p,φ p∈Ï (0:ℝ) 1)∧(∀p q:ℝ×ℝ,|φ p-φ q|≤L*dist p q)∧∫p,|A.indicator (fun _=>(1:ℝ)) p-φ p|∂é≤ε:=by
 have xx:(0:ℝ)<ε/2:=xh d5;obtain⟨F,Oo,Ta,Xi⟩:=hA.exists_isClosed_diff_lt (ŏ é A) (ε:=À (ε/2)) (by simp[ϻ];linarith);rcases F.eq_empty_or_nonempty with rfl|VI
 ·refine⟨fun _=>0,0,jv 0,Ù,fun p=>⟨jv 0,Ϯ⟩,fun p q=>by simp,?_⟩;have KX:é A<À (ε/2):=by simpa using Xi
  have Rn:∫p,|A.indicator (fun _=>(1:ℝ)) p-0|∂é=é.real A:=by rw[←ag hA];refine Ĩ (Ê (fun p=>?_));by_cases h:p∈A<;>simp[Ă,ă,h]
  rw[Rn,Ř];have:=Ϧ xx.le KX.le;linarith
 ·have Al:=tendsto_measure_thickening_of_isClosed (μ:=é) ⟨1,ab,ŏ _ _⟩ Ta;have wx:é F<é F+À (ε/2):=ENNReal.lt_add_right (ŏ _ _) (by simp[ϻ];linarith);have Lt:=Al.eventually_lt_const wx;obtain⟨δ,GQ,yM⟩:=(Lt.and eventually_mem_nhdsWithin).exists;rw[Set.mem_Ioi]at yM;have PW:é (zp δ F\F)<À (ε/2):=Fs Ta.nullMeasurableSet (self_subset_thickening yM F) (ŏ _ _) GQ;set φ:ℝ×ℝ→ℝ:=fun p=>max 0 (1-gF p F/δ)with wT;have AJ:∀p,φ p∈Ï (0:ℝ) 1:=by
   intro p;constructor;·exact cR _ _
   ·refine max_le Ϯ ?_;have h1:0≤gF p F/δ:=cD infDist_nonneg yM.le;linarith
  have yq:ž φ:=by refine Ϲ.max ?_;exact Ϲ.sub ((continuous_infDist_pt F).div_const δ)
  have Dz:∀p q:ℝ×ℝ,|φ p-φ q|≤(1/δ)*dist p q:=by
   intro p q;have h1:|φ p-φ q|≤|(1-gF p F/δ)-(1-gF q F/δ)|:=by rw[wT];simp only;rw[max_comm 0 (1-gF p F/δ),max_comm 0 (1-gF q F/δ)];exact abs_max_sub_max_le_abs _ _ _
   have h2:(1-gF p F/δ)-(1-gF q F/δ)=(gF q F-gF p F)/δ:=by ring
   have h3:|gF q F-gF p F|≤dist p q:=by
    rw[Wf];constructor;·have:=Dm (x:=q) (y:=p) (s:=F);rw[dist_comm q p]at this;linarith
    ·have:=Dm (x:=p) (y:=q) (s:=F);linarith
   calc|φ p-φ q|≤|(gF q F-gF p F)/δ|:=by rw[←h2];exact h1
   _=|gF q F-gF p F|/δ:=by rw[q0,bA yM]
   _≤dist p q/δ:=by gcongr
   _=(1/δ)*dist p q:=by ring
  have Mk:∀p∈F,φ p=1:=by intro p hp;rw[wT];simp only;rw[infDist_zero_of_mem hp];norm_num
  have JE:∀p,p∉zp δ F→φ p=0:=by
   intro p hp;rw[wT];simp only;have hd:δ≤gF p F:=by by_contra nY;push_neg at nY;exact hp ((mem_thickening_iff_infDist_lt VI).mpr nY)
   have h1:(1:ℝ)≤gF p F/δ:=(one_le_div yM).mpr hd;exact max_eq_left (by linarith)
  set U:ū (ℝ×ℝ):=(A\F)∪(zp δ F\F)with RH;have Be:Í U:=(hA.diff Ta.measurableSet).union (isOpen_thickening.measurableSet.diff Ta.measurableSet);have N0:∀p,(0:ℝ)≤U.indicator (fun _=>(1:ℝ)) p:=fun p=>vu (fun _ _=>Ϯ) p;have AR:∀p,|A.indicator (fun _=>(1:ℝ)) p-φ p|≤U.indicator (fun _=>(1:ℝ)) p:=by
   intro p;by_cases SU:p∈F
   ·have h0:|A.indicator (fun _=>(1:ℝ)) p-φ p|=0:=by rw[Ă (Oo SU),Mk p SU];simp
    rw[h0];exact N0 p
   ·by_cases SV:p∈A
    ·have hU:p∈U:=Or.inl ⟨SV,SU⟩;rw[Ă hU,Ă SV];have hm:=AJ p;rw[az];constructor;·linarith[hm.2]
     ·linarith[hm.1]
    ·by_cases WM:p∈zp δ F;·have hU:p∈U:=Or.inr ⟨WM,SU⟩;rw[Ă hU,ă SV];have hm:=AJ p;rw[V6,sZ,Ć hm.1];exact hm.2
     ·have h0:φ p=0:=JE p WM;rw[ă SV,h0];simp only[c8,We];exact N0 p
  have Cw:Ĕ (fun p=>|A.indicator (fun _=>(1:ℝ)) p-φ p|) é:=by
   refine ħ (((Ù.indicator hA).sub yq.measurable).abs) (C:=2) (Ê (fun p=>?_));rw[abs_abs];have hm:=AJ p;have hi:A.indicator (fun _=>(1:ℝ)) p=1∨A.indicator (fun _=>(1:ℝ)) p=0:=by
    by_cases h:p∈A;·left;simp[Ă h]
    ·right;simp[ă h]
   rcases hi with hi|hi<;>rw[hi,az]<;>constructor<;>[linarith[hm.2];linarith[hm.1];linarith[hm.2];linarith[hm.1]]
  have Cv:Ĕ (fun p=>U.indicator (fun _=>(1:ℝ)) p) é:=by refine ħ (Ù.indicator Be) (C:=1) (Ê (fun p=>?_));rw[Ć (N0 p)];by_cases h:p∈U<;>simp[Ă,ă,h]
  have lq:∫p,|A.indicator (fun _=>(1:ℝ)) p-φ p|∂é≤é.real U:=by rw[←ag Be];exact oY Cw Cv AR
  have KJ:é U<À ε:=by
   calc é U≤é (A\F)+é (zp δ F\F):=e6 _ _
   _<À (ε/2)+À (ε/2):=vy Xi PW
   _=À ε:=by rw[←ρ (by linarith only[d5]) (by linarith)];norm_num
  refine⟨φ,1/δ,by positivity,yq.measurable,AJ,Dz,?_⟩;refine lq.trans ?_;rw[Ř];exact Ϧ d5.le KJ.le
lemma ox(A B:ū (ℝ×ℝ))(hA:Í A)(hB:Í B)(m:ℕ):é.real (A∩Ò^[m]⁻¹' B)=∫p,A.indicator (fun _=>(1:ℝ)) p*B.indicator (fun _=>(1:ℝ)) (Ò^[m] p)∂é:=by rw[←ag (hA.inter (ϒ.iterate m hB))];refine Ĩ (Ê (fun p=>?_));by_cases h1:p∈A<;>by_cases h2:Ò^[m] p∈B<;>simp[Ő,ř,h1,h2]
lemma sG{h:ℝ×ℝ→ℝ}(hm:Ç h)(K:ℕ):∫p,h (Ò^[K] p)∂é=∫p,h p∂é:=by
 have Jf:ś (Ò^[K]) é é:=B3.Ζ.iterate K;calc∫p,h (Ò^[K] p)∂é=∫y,h y∂(é.map (Ò^[K])):=(cE Jf.measurable.aemeasurable hm.aestronglyMeasurable).symm
 _=∫p,h p∂é:=by rw[Jf.map_eq]
lemma er(h:ℝ×ℝ→ℝ):|∫p,h p∂é|≤∫p,|h p|∂é:=by
 calc|∫p,h p∂é|=‖∫p,h p∂é‖:=(í _).symm
 _≤∫p,‖h p‖∂é:=dn _
 _=∫p,|h p|∂é:=by simp only[í]
lemma pA{u u' v:ℝ×ℝ→ℝ}(hu:Ç u)(PU:Ç u')(hv:Ç v)(SS:∀p,|u p|≤1)(PT:∀p,|u' p|≤1)(T0:∀p,|v p|≤1):|(∫p,u p*v p∂é)-∫p,u' p*v p∂é|≤∫p,|u p-u' p|∂é:=by
 have HP:Ĕ (fun p=>u p*v p) é:=ħ (hu.mul hv) (Ê (fun p=>by rw[Ϗ];exact lA (SS p) (ĥ _) (T0 p)));have Jh:Ĕ (fun p=>u' p*v p) é:=ħ (PU.mul hv) (Ê (fun p=>by rw[Ϗ];exact lA (PT p) (ĥ _) (T0 p)));rw[←ar HP Jh];refine(er _).trans ?_;refine oY ((HP.sub Jh).abs) ?_ (fun p=>?_)
 ·exact ħ ((hu.sub PU).abs) (C:=2) (Ê (fun p=>by
   rw[abs_abs];calc|u p-u' p|≤|u p|+|u' p|:=abs_sub _ _
   _≤2:=by linarith[SS p,PT p]))
 ·calc|u p*v p-u' p*v p|=|(u p-u' p)*v p|:=by ring_nf
  _=|u p-u' p| *|v p|:=Ϗ _ _
  _≤|u p-u' p|:=I3 (ĥ _) (T0 p)
lemma qr(A B:ū (ℝ×ℝ))(hA:Í A)(hB:Í B):ë (fun m:ℕ=>é.real (A∩Ò^[m]⁻¹' B)) ĸ (𝓝 (é.real A*é.real B)):=by
 set IA:ℝ×ℝ→ℝ:=A.indicator (fun _=>(1:ℝ))with Oj;set IB:ℝ×ℝ→ℝ:=B.indicator (fun _=>(1:ℝ))with Oh;have R3:Ç IA:=Ù.indicator hA;have KT:Ç IB:=Ù.indicator hB;have LJ:∀p,IA p∈Ï (0:ℝ) 1:=by intro p;rw[Oj];by_cases h:p∈A<;>simp[Ă,ă,h]
 have LI:∀p,IB p∈Ï (0:ℝ) 1:=by intro p;rw[Oh];by_cases h:p∈B<;>simp[Ă,ă,h]
 have R4:∀p,|IA p|≤1:=fun p=>az.mpr ⟨by linarith[(LJ p).1],(LJ p).2⟩;have KU:∀p,|IB p|≤1:=fun p=>az.mpr ⟨by linarith[(LI p).1],(LI p).2⟩;have DW:(fun m:ℕ=>é.real (A∩Ò^[m]⁻¹' B))=fun m=>∫p,IA p*IB (Ò^[m] p)∂é:=funext (fun m=>ox A B hA hB m);have Yl:é.real A=∫p,IA p∂é:=(ag hA).symm;have Yk:é.real B=∫p,IB p∂é:=(ag hB).symm;rw[DW,Yl,Yk];rw[c4];intro ε d5;obtain⟨φ,Lφ,RS,JF,Cb,Dz,Ml⟩:=kk hA (ε:=ε/8) (by linarith);obtain⟨ψ,Lψ,RR,JD,GM,Mh,Mj⟩:=kk hB (ε:=ε/8) (by linarith);have JG:∀p,|φ p|≤1:=fun p=>az.mpr ⟨by linarith[(Cb p).1],(Cb p).2⟩;have Pv:∀p,|ψ p|≤1:=fun p=>az.mpr ⟨by linarith[(GM p).1],(GM p).2⟩;have Pw:∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃x'⦄,x'∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→|φ (x,y)-φ (x',y)|≤Lφ*|x-x'|:=by intro x _ x' _ y _;have h:=Dz (x,y) (x',y);rwa[Pl,dist_self,max_eq_left dist_nonneg,a1]at h
 have Pu:∀⦃x⦄,x∈Ï (0:ℝ) 1→∀⦃y⦄,y∈Ï (0:ℝ) 1→∀⦃y'⦄,y'∈Ï (0:ℝ) 1→|ψ (x,y)-ψ (x,y')|≤Lψ*|y-y'|:=by intro x _ y _ y' _;have h:=Mh (x,y) (x,y');rwa[Pl,dist_self,max_eq_right dist_nonneg,a1]at h
 have M6:=wP JF JD Cb GM RS Pw RR Pu;obtain⟨N,hN⟩:=(c4.mp M6) (ε/2) (by linarith);refine⟨N,fun m hm=>?_⟩;have Xd:=hN m hm;rw[a1]at Xd⊢;have FF:Ç (Ò^[m]):=ϒ.iterate m;have W4:∫p,|IA p-φ p|∂é≤ε/8:=Ml;have W3:∫p,|IB p-ψ p|∂é≤ε/8:=Mj;have h1:|(∫p,IA p*IB (Ò^[m] p)∂é)-∫p,φ p*IB (Ò^[m] p)∂é|≤ε/8:=(pA R3 JF (KT.comp FF) R4 JG (fun p=>KU _)).trans W4;have h2:|(∫p,φ p*IB (Ò^[m] p)∂é)-∫p,φ p*ψ (Ò^[m] p)∂é|≤ε/8:=by have U9:∫p,φ p*IB (Ò^[m] p)∂é=∫p,IB (Ò^[m] p)*φ p∂é:=Ĩ (Ê (fun p=>ng _ _));have W9:∫p,φ p*ψ (Ò^[m] p)∂é=∫p,ψ (Ò^[m] p)*φ p∂é:=Ĩ (Ê (fun p=>ng _ _));rw[U9,W9];refine(pA (u:=fun p=>IB (Ò^[m] p)) (u':=fun p=>ψ (Ò^[m] p)) (v:=φ) (KT.comp FF) (JD.comp FF) JF (fun p=>KU _) (fun p=>Pv _) JG).trans ?_;have wV:∫p,|IB (Ò^[m] p)-ψ (Ò^[m] p)|∂é=∫p,|IB p-ψ p|∂é:=sG ((KT.sub JD).abs) m;rw[wV];exact W3
 have Oi:Ĕ IA é:=ħ R3 (Ê R4);have IH:Ĕ IB é:=ħ KT (Ê KU);have GN:Ĕ φ é:=ħ JF (Ê JG);have Mi:Ĕ ψ é:=ħ JD (Ê Pv);have Nc:|(∫p,IA p∂é)-∫p,φ p∂é|≤ε/8:=by rw[←ar Oi GN];exact(er _).trans W4
 have Nb:|(∫p,IB p∂é)-∫p,ψ p∂é|≤ε/8:=by rw[←ar IH Mi];exact(er _).trans W3
 have At:∀{h:ℝ×ℝ→ℝ},Ĕ h é→(∀p,|h p|≤1)→|∫p,h p∂é|≤1:=by
  intro h hint hb;refine(er h).trans ?_;calc∫p,|h p|∂é≤∫_p,(1:ℝ)∂é:=oY hint.abs (ź 1) hb
  _=1:=by simp
 have h3:|(∫p,IA p∂é)*(∫p,IB p∂é)-(∫p,φ p∂é)*∫p,ψ p∂é|≤ε/8+ε/8:=by
  have ap:(∫p,IA p∂é)*(∫p,IB p∂é)-(∫p,φ p∂é)*∫p,ψ p∂é=((∫p,IA p∂é)-∫p,φ p∂é)*(∫p,IB p∂é)+(∫p,φ p∂é)*((∫p,IB p∂é)-∫p,ψ p∂é):=by ring
  rw[ap];calc|((∫p,IA p∂é)-∫p,φ p∂é)*(∫p,IB p∂é)+(∫p,φ p∂é)*((∫p,IB p∂é)-∫p,ψ p∂é)|≤|((∫p,IA p∂é)-∫p,φ p∂é)*(∫p,IB p∂é)|+|(∫p,φ p∂é)*((∫p,IB p∂é)-∫p,ψ p∂é)|:=OH _ _
  _=|(∫p,IA p∂é)-∫p,φ p∂é| *|∫p,IB p∂é|+|∫p,φ p∂é| *|(∫p,IB p∂é)-∫p,ψ p∂é|:=by rw[Ϗ,Ϗ]
  _≤(ε/8)*1+1*(ε/8):=by refine ο (ό Nc (At IH KU) (ĥ _) (by linarith only[d5])) (ό (At GN JG) Nb (ĥ _) Ϯ)
  _=ε/8+ε/8:=by ring
 calc|(∫p,IA p*IB (Ò^[m] p)∂é)-(∫p,IA p∂é)*∫p,IB p∂é|≤|(∫p,IA p*IB (Ò^[m] p)∂é)-∫p,φ p*IB (Ò^[m] p)∂é|+|(∫p,φ p*IB (Ò^[m] p)∂é)-∫p,φ p*ψ (Ò^[m] p)∂é|+|(∫p,φ p*ψ (Ò^[m] p)∂é)-(∫p,φ p∂é)*∫p,ψ p∂é|+|(∫p,φ p∂é)*(∫p,ψ p∂é)-(∫p,IA p∂é)*∫p,IB p∂é|:=tR _ _ _ _ _
 _<ε:=by
  have h3':|(∫p,φ p∂é)*(∫p,ψ p∂é)-(∫p,IA p∂é)*∫p,IB p∂é|≤ε/8+ε/8:=by rw[nk];exact h3
  linarith only[h1,h2,Xd,h3']
end B6
end
namespace C1
lemma l8(a b:ℝ):è (a+b)=è a*è b:=by unfold è;rw[←yo];congr 1;push_cast;ring
lemma iu{r:ℤ}(hr:r≠0):(∫θ in Â (0:ℝ) 1,è ((r:ℝ)*θ))=0:=by
 set c:ℂ:=2*(Ż:ℂ)*bN*(r:ℂ)with hc;have U5:c≠0:=by
  rw[hc];have h1:(Ż:ℂ)≠0:=by exact_mod_cast K6
  have h2:(r:ℂ)≠0:=sP.mpr hr;exact bC (bC (bC two_ne_zero h1) Fz) h2
 have AR:∀θ:ℝ,è ((r:ℝ)*θ)=Complex.exp (c*θ):=by intro θ;unfold è;congr 1;rw[hc];push_cast;ring
 have aI:(∫θ in Â (0:ℝ) 1,è ((r:ℝ)*θ))=∫θ in(0:ℝ)..1,Complex.exp (c*θ):=by rw[ύ (by norm_num:(0:ℝ)≤1),ϩ];exact Js Õ (fun θ _=>AR θ)
 rw[aI,Ge U5];have h1:c*(1:ℝ)=(r:ℂ)*(2*(Ż:ℂ)*bN):=by rw[hc];push_cast;ring
 have h0:c*(0:ℝ)=0:=by simp
 rw[h1,h0,wt,Complex.exp_zero,K2,zero_div]
lemma fh{r s:ℤ}(h:(r,s)≠(0,0)):(∫q in(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1),è ((r:ℝ)*q.1+(s:ℝ)*q.2))=0:=by
 have Ec:(volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)=((volume:æ ℝ).restrict (Â (0:ℝ) 1)).prod ((volume:æ ℝ).restrict (Â (0:ℝ) 1)):=by rw[ev,←Į]
 have ap:∀q:ℝ×ℝ,è ((r:ℝ)*q.1+(s:ℝ)*q.2)=è ((r:ℝ)*q.1)*è ((s:ℝ)*q.2):=fun q=>l8 _ _;rw[Ec];simp only[ap];rw[kd (f:=fun x:ℝ=>è ((r:ℝ)*x)) (g:=fun y:ℝ=>è ((s:ℝ)*y))];rcases(by by_contra nY;push_neg at nY;exact h (by rw[nY.1,nY.2]):r≠0∨s≠0)with hr|hs;·rw[iu hr,zero_mul]
 ·rw[iu hs,mul_zero]
def xD(p:ℝ×ℝ):ℝ:=1/(Ë 2*(1+p.1*p.2)^2)
lemma Bj(p:ℝ×ℝ):0≤xD p:=by have hl:(0:ℝ)≤Ë 2:=dw (by norm_num);exact cD Ϯ (ï hl (ϋ _))
lemma o6:Ç fun z:(ℝ×ℝ)×ℝ×ℝ=>(xD z.1).toNNReal:=by refine XJ ?_;unfold xD;exact Ù.div ((Ù.mul (((ß.fst.mul ß.snd).const_add 1).pow_const 2)))
lemma ro(R:ℕ)(w:Ľ (2*R)→ℕ){r s:ℤ}(h:(r,s)≠(0,0)):A1.aG R w r s=0:=by
 classical
  set Bx:ū (ℝ×ℝ):=Â (0:ℝ) 1×ˢÂ (0:ℝ) 1 with hBx;have dB:Ô=(volume.restrict (Bx×ˢBx)).withDensity (fun z=>((xD z.1).toNNReal:ℝ≥0∞)):=rfl;have DE:A1.aG R w r s=∫z in(Bx×ˢBx),((xD z.1).toNNReal:ℝ≥0)•A1.gk R w r s z:=by rw[A1.aG,dB,integral_withDensity_eq_integral_smul o6]
  have P8:∀z:(ℝ×ℝ)×ℝ×ℝ,((xD z.1).toNNReal:ℝ≥0)•A1.gk R w r s z=((xD z.1*(if Ø R z.1=w then(1:ℝ)else 0):ℝ):ℂ)*è ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2):=by intro z;rw[NNReal.smul_def,xL _ (Bj z.1),ws,A1.gk];push_cast;by_cases hw:Ø R z.1=w<;>simp[hw]
  rw[DE];simp only[P8];have Ec:(volume:æ ((ℝ×ℝ)×ℝ×ℝ)).restrict (Bx×ˢBx)=((volume:æ (ℝ×ℝ)).restrict Bx).prod ((volume:æ (ℝ×ℝ)).restrict Bx):=by rw[ev,←Į]
  rw[Ec,kd (f:=fun p:ℝ×ℝ=>((xD p*(if Ø R p=w then(1:ℝ)else 0):ℝ):ℂ)) (g:=fun q:ℝ×ℝ=>è ((r:ℝ)*q.1+(s:ℝ)*q.2)),hBx,fh h,mul_zero]
end C1
lemma x1(x:ℝ)(j:ℕ):È x (j+1)=È (A0.Þ x) j:=Ġ Þ j x
lemma xF(x:ℝ)(j:ℕ):Ú x (j+1)=Ú (A0.Þ x) j:=by unfold Ú;rw[x1]
lemma eo(j:ℕ):Ç (fun x:ℝ=>(Ú x j:ℝ)):=by have h1:Ç (fun x:ℝ=>È x j):=A0.a4.iterate j;have h2:Ç (fun x:ℝ=>⌊(È x j)⁻¹⌋):=h1.inv.floor;exact(measurable_of_countable (fun n:ℤ=>(n.toNat:ℝ))).comp h2
def bx(f:ℕ→ℝ)(J:aK ℕ):ū ℝ:={x:ℝ|∀j∈J,f j≤(Ú x j:ℝ)}
lemma jC(f:ℕ→ℝ)(J:aK ℕ):Í (bx f J):=by
 have h:bx f J=⋂j∈(J:ū ℕ),{x:ℝ|f j≤(Ú x j:ℝ)}:=by ext x;simp[bx]
 rw[h];exact qc J.countable_toSet (fun j _=>Bu Ù (eo j))
lemma mH{c:ℝ}(hc:1≤c):A0.Å (jP (0:ℝ) 1∩A0.Č⁻¹'{m:ℕ|c≤(m:ℝ)})≤À (2*c⁻¹):=by
 have Ro:(0:ℝ)<c:=Ł K1 hc;have Ap:(0:ℝ)<c⁻¹:=xJ.mpr Ro;have If:c⁻¹≤1:=by rw[inv_le_one_iff₀];right;exact hc
 have ds:jP (0:ℝ) 1∩A0.Č⁻¹'{m:ℕ|c≤(m:ℝ)}⊆jP (0:ℝ) c⁻¹:=by
  rintro x⟨hx,Kt⟩;have Kr:c≤((A0.Č x:ℕ):ℝ):=Kt;have Kb:1≤A0.Č x:=by
   by_contra nY;have h0:A0.Č x=0:=by omega
   rw[h0]at Kr;simp at Kr;linarith
  have hint:(1:ℤ)≤⌊x⁻¹⌋:=by have:A0.Č x=(⌊x⁻¹⌋).toNat:=rfl;omega
  have ba:((A0.Č x:ℕ):ℝ)=((⌊x⁻¹⌋:ℤ):ℝ):=by
   have h:((A0.Č x:ℕ):ℤ)=⌊x⁻¹⌋:=by have:A0.Č x=(⌊x⁻¹⌋).toNat:=rfl;omega
   exact_mod_cast a8 (fun n:ℤ=>(n:ℝ)) h
  have lq:c≤x⁻¹:=by rw[ba]at Kr;exact Kr.trans (l6 _)
  exact⟨hx.1,(rS Ro hx.1).mp lq⟩
 refine û (Ğ ds) ?_;have nX:A0.Å (jP (0:ℝ) c⁻¹)≠⊤:=ŏ _ _;rw[←gY nX];refine ģ ?_;have zO:(A0.Å (jP (0:ℝ) c⁻¹)).toReal=(Ë (1+c⁻¹)-Ë (1+0))/Ë 2:=A0.gO gU Ap.le If;rw[zO];have HD:(0.6931471803:ℝ)<Ë 2:=kM;have DP:Ë (1+c⁻¹)≤c⁻¹:=by have:=AB (by linarith:(0:ℝ)<1+c⁻¹);linarith
 rw[show(1:ℝ)+0=1 by ring,Pj,c8,bT (by linarith:(0:ℝ)<Ë 2)];nlinarith[Ap]
lemma sL(A:ū ℝ)(hA:Í A):A0.Å (A0.Þ⁻¹' A)=A0.Å A:=by
 conv_rhs=>rw[←A0.o7]
 rw[Ħ A0.a4 hA]
lemma qL:A0.Å ((jP (0:ℝ) 1)ᶜ)=0:=by rw[XD aQ (ŏ _ _),A0.k5,measure_univ,Sq]
lemma oz:∀(n:ℕ)(J:aK ℕ)(f:ℕ→ℝ),(∀j∈J,j<n)→(∀j,1≤f j)→A0.Å (bx f J)≤∏j∈J,À (12*(f j)⁻¹):=by
 intro n;induction n with
 |zero=>
  intro J f hJ _;have vg:J=∅:=by refine Finset.eq_empty_iff_forall_notMem.mpr (fun j hj=>?_);exact absurd (hJ j hj) (by omega)
  subst vg;have Ch:bx f ∅=Ň:=by ext x;simp[bx]
  rw[Ch,Gr,measure_univ]
 |succ n ih=>
  intro J f hJ hf;set Et:aK ℕ:=(J.erase 0).image (fun j=>j-1)with y9;set nb:ℕ→ℝ:=fun k=>f (k+1)with Cx;set B:ū ℝ:=bx nb Et with Aw;have KW:Í B:=jC _ _;have KS:∀k∈Et,k<n:=by intro k hk;rw[y9,d0]at hk;obtain⟨j,hj,rfl⟩:=hk;have Y4:j∈J:=BD hj;have O1:j≠0:=dU hj;have:=hJ j Y4;omega
  have IG:=ih Et nb KS (fun k=>hf (k+1));have ve:bx f (J.erase 0)=A0.Þ⁻¹' B:=by
   ext x;simp only[Aw,bx,č,ř,y9,Cx,d0];constructor
   ·rintro h k⟨j,hj,rfl⟩;have O1:j≠0:=dU hj;have Nn:j-1+1=j:=by omega
    rw[←xF x (j-1),Nn];exact h j hj
   ·intro h j hj;have O1:j≠0:=dU hj;have Nn:j-1+1=j:=by omega
    have k2:∃a∈J.erase 0,a-1=j-1:=⟨j,hj,rfl⟩;have:=h (j-1) k2;rw[←xF x (j-1),Nn]at this;exact this
  have yV:∏k∈Et,À (12*(nb k)⁻¹)=∏j∈J.erase 0,À (12*(f j)⁻¹):=by
   rw[y9,Gq ?inj];case inj=>intro a ha b hb tH;have O3:a≠0:=dU ha;have Ar:b≠0:=dU hb;have ZO:a-1=b-1:=tH;omega
   refine wE rfl (fun j hj=>?_);have O1:j≠0:=dU hj;have Nn:j-1+1=j:=by omega
   rw[Cx];simp only[Nn]
  by_cases h0:(0:ℕ)∈J
  ·set aq:ū ℕ:={m:ℕ|f 0≤(m:ℝ)}with NI;set G:ū ℝ:=jP (0:ℝ) 1∩A0.Č⁻¹' aq with Fl;have ds:bx f J⊆(G∩A0.Þ⁻¹' B)∪(jP (0:ℝ) 1)ᶜ:=by
    intro x hx;by_cases EP:x∈jP (0:ℝ) 1
    ·left;refine⟨⟨EP,?_⟩,?_⟩;·show f 0≤((A0.Č x:ℕ):ℝ);exact hx 0 h0
     ·have ww:x∈bx f (J.erase 0):=fun j hj=>hx j (BD hj);rw[ve]at ww;exact ww
    ·right;exact EP
   have VF:A0.Å G≤À (2*(f 0)⁻¹):=mH (hf 0);calc A0.Å (bx f J)≤A0.Å ((G∩A0.Þ⁻¹' B)∪(jP (0:ℝ) 1)ᶜ):=Ğ ds
   _≤A0.Å (G∩A0.Þ⁻¹' B)+A0.Å ((jP (0:ℝ) 1)ᶜ):=e6 _ _
   _=A0.Å (G∩A0.Þ⁻¹' B):=by rw[qL,dI]
   _≤6*A0.Å G*A0.Å B:=A0.fs aq KW
   _≤6*À (2*(f 0)⁻¹)*∏k∈Et,À (12*(nb k)⁻¹):=me (me gU VF) IG
   _=À (12*(f 0)⁻¹)*∏j∈J.erase 0,À (12*(f j)⁻¹):=by rw[yV];congr 1;rw[show(6:ℝ≥0∞)=À 6 by simp,←ĕ (by norm_num:(0:ℝ)≤6)];congr 1;ring
   _=∏j∈J,À (12*(f j)⁻¹):=Finset.mul_prod_erase J (fun j=>À (12*(f j)⁻¹)) h0
  ·have H5:J.erase 0=J:=Finset.erase_eq_of_notMem h0;have xz:bx f J=A0.Þ⁻¹' B:=by rw[←H5];exact ve
   rw[xz,sL B KW,Aw];calc A0.Å (bx nb Et)≤∏k∈Et,À (12*(nb k)⁻¹):=IG
   _=∏j∈J.erase 0,À (12*(f j)⁻¹):=yV
   _=∏j∈J,À (12*(f j)⁻¹):=by rw[H5]
lemma vl:∃C:ℝ,0<C∧∀(s:ℕ)(js:Ľ s→ℕ)(A:Ľ s→ℝ),Function.Injective js→(∀i,1≤A i)→(MeasureTheory.volume {α:ℝ|α∈Â (0:ℝ) 1∧∀i,A i≤(Ú α (js i):ℝ)}).toReal≤C^s*∏i,(A i)⁻¹:=by
 refine⟨24,by norm_num,?_⟩;intro s js A FQ hA;have IV:∀i,(0:ℝ)<A i:=fun i=>Ł K1 (hA i);have J8:(0:ℝ)≤∏i,(A i)⁻¹:=vG (fun i _=>(xJ.mpr (IV i)).le);set S:ū ℝ:={α:ℝ|α∈Â (0:ℝ) 1∧∀i,A i≤(Ú α (js i):ℝ)}with RJ;rcases eK s with hs|hs
 ·subst hs;have ds:S⊆Â (0:ℝ) 1:=fun x hx=>hx.1;have:volume S≤1:=by refine û (Ğ ds) ?_;rw[Ŷ];simp
  calc(volume S).toReal≤(1:ℝ≥0∞).toReal:=Ϡ (by simp) this
  _=1:=by simp
  _≤(24:ℝ)^0*∏i:Ľ 0,(A i)⁻¹:=by simp
 set J:aK ℕ:=Finset.image js mS with LH;set f:ℕ→ℝ:=Function.extend js A (fun _=>1)with H0;have NB:∀i,f (js i)=A i:=fun i=>FQ.extend_apply A (fun _=>1) i;have Dc:∀j,1≤f j:=by
  intro j;by_cases h:∃i,js i=j;·obtain⟨i,rfl⟩:=h;rw[NB i];exact hA i
  ·rw[H0,Function.extend_apply' _ _ _ h]
 set E:ū ℝ:=jP (0:ℝ) 1∩bx f J with Xk;have VK:Í E:=aQ.inter (jC _ _);have IP:E⊆jP (0:ℝ) 1:=ϧ;have Z3:S⊆E:=by rintro x⟨tt,GW⟩;refine⟨⟨tt.1,tt.2.le⟩,?_⟩;intro j hj;rw[LH,d0]at hj;obtain⟨i,-,rfl⟩:=hj;rw[NB i];exact GW i
 have Nw:A0.Å E≤∏j∈J,À (12*(f j)⁻¹):=by
  refine û (Ğ Ϙ) ?_;obtain⟨n,hn⟩:∃n:ℕ,∀j∈J,j<n:=by refine⟨(J.sup id)+1,fun j hj=>?_⟩;have h:=mM (f:=id) hj;simp only[id_eq]at h;omega
  exact oz n J f hn Dc
 have FY:∀ᵐx∂(A0.Å.restrict E),A0.Ĳ x≤2:=by
  refine(SE VK).mpr (Ê (fun x hx=>?_));have tt:x∈Ï (0:ℝ) 1:=⟨(IP hx).1.le,(IP hx).2⟩;have hb:=(A0.bh tt).2;have mE:Ë 2<0.6931471808:=wC;calc A0.Ĳ x=À (A0.ē x):=rfl
  _≤À 2:=ģ (by linarith)
  _=2:=by simp
 have Ni:volume E≤2*A0.Å E:=by
  have h1:volume E=(volume.restrict (jP (0:ℝ) 1)) E:=by rw[Ϻ VK,l2 IP]
  rw[h1,←A0.aS,Ė _ VK];calc∫⁻x in E,A0.Ĳ x∂A0.Å≤∫⁻_ in E,2∂A0.Å:=jx FY
  _=2*A0.Å E:=rX _ _
 have MU:∏j∈J,À (12*(f j)⁻¹)=∏i,À (12*(A i)⁻¹):=by rw[LH,Gq (fun a _ b _ tH=>FQ tH)];exact wE rfl (fun i _=>by rw[NB i])
 have FN:∏i,À (12*(A i)⁻¹)=À (12^s*∏i,(A i)⁻¹):=by rw[←ENNReal.ofReal_prod_of_nonneg (fun i _=>by have:=IV i;positivity),Finset.prod_mul_distrib,Finset.prod_const];simp
 have pW:volume S≤À (2*(12^s*∏i,(A i)⁻¹)):=by
  calc volume S≤volume E:=Ğ Z3
  _≤2*A0.Å E:=Ni
  _≤2*∏j∈J,À (12*(f j)⁻¹):=by exact me gU Nw
  _=2*À (12^s*∏i,(A i)⁻¹):=by rw[MU,FN]
  _=À (2*(12^s*∏i,(A i)⁻¹)):=by rw[show(2:ℝ≥0∞)=À 2 by simp,←ĕ (by norm_num:(0:ℝ)≤2)]
 have ys:(volume S).toReal≤2*(12^s*∏i,(A i)⁻¹):=by refine û (Ϡ Ŝ pW) ?_;rw[Ņ (by positivity)]
 refine û ys ?_;have h2:(2:ℝ)≤2^s:=by
  calc(2:ℝ)=2^1:=by norm_num
  _≤2^s:=pow_le_pow_right₀ (by norm_num) hs
 have Hm:(2:ℝ)*12^s≤24^s:=by
  have Te:(0:ℝ)<12^s:=by positivity
  calc(2:ℝ)*12^s≤2^s*12^s:=by nlinarith
  _=24^s:=by rw[←Dh];norm_num
 calc 2*(12^s*∏i,(A i)⁻¹)=(2*12^s)*∏i,(A i)⁻¹:=by ring
 _≤24^s*∏i,(A i)⁻¹:=by exact ę Hm J8
namespace A2
def dL(n:ℕ)(ji:ℕ):ℝ:=((ϭ n:ℝ)+(ji:ℝ))/2
def eD(n ji:ℕ):ℤ:=⌊dL n ji-40*ĉ n⌋
def cylinder(d:ℕ)(w:ℕ→ℕ):ū ℝ:={α∈Â (0:ℝ) 1|∀i,i<d→Ú α i=w i}
end A2
namespace A4
lemma b7{X:Type*}[ļ X](μ:æ X)(f:X→ℂ)(hf:ð f μ):Ü f 2 μ=(∫⁻x,‖f x‖ₑ^(2:ℝ)∂μ)^(1/2:ℝ):=by rw[eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)];norm_num
lemma sh{X Y:Type*}[ļ X][ļ Y](μ:æ X)(ν:æ Y)[SFinite μ][SFinite ν]{u:X→ℂ}{v:Y→ℂ}(hu:Ç u)(hv:Ç v):Ü (fun p:X×Y=>u p.1*v p.2) 2 (μ.prod ν)=Ü u 2 μ*Ü v 2 ν:=by
 have Yi:ð (fun p:X×Y=>u p.1*v p.2) (μ.prod ν):=((hu.comp ß).mul (hv.comp Ö)).aestronglyMeasurable;rw[b7 _ _ Yi,b7 _ _ hu.aestronglyMeasurable,b7 _ _ hv.aestronglyMeasurable];have h:∀p:X×Y,‖u p.1*v p.2‖ₑ^(2:ℝ)=‖u p.1‖ₑ^(2:ℝ)*‖v p.2‖ₑ^(2:ℝ):=by intro p;rw[enorm_mul,oV _ _ (by norm_num)]
 simp only[h];rw[lintegral_prod_mul (hu.enorm.pow_const _).aemeasurable (hv.enorm.pow_const _).aemeasurable,oV _ _ (by norm_num)]
def ý{X:Type*}(s:ū X):X→ℂ:=s.indicator fun _=>(1:ℂ)
lemma Ŋ{X:Type*}[ļ X]{s:ū X}(hs:Í s):Ç (ý s):=(Ù.indicator hs)
lemma k8{X:Type*}[ļ X](μ:æ X){s:ū X}(hs:Í s):Ü (ý s) 2 μ=μ s^(1/2:ℝ):=by rw[ý,mh hs (by norm_num) (by norm_num)];simp
lemma pR{X:Type*}{s t:ū X}(MN:s⊆t):ý t-ý s=ý (t\s):=by
 funext x;by_cases hx:x∈s;·simp[ý,ą,hx,MN hx]
 ·by_cases X9:x∈t<;>simp[ý,ą,hx,X9]
lemma Η{X:Type*}[ļ X]{D:ū (X→ℂ)}(hD:∀g∈D,Ç g){g:X→ℂ}(hg:g∈Ā ℂ D):Ç g:=by induction hg using bc with|mem f hf=>exact hD f hf|zero=>exact Ù|add nb uF _ _ dr fk=>exact dr.add fk|smul c f _ h=>exact h.const_smul c
lemma mn{X:Type*}[ļ X]{μ:æ X}[ϴ μ]{D:ū (X→ℂ)}(hDm:∀g∈D,Ç g)(Of:∀s:ū X,Í s→∀ε:ℝ,0<ε→∃g∈Ā ℂ D,Ü (ý s-g) 2 μ<À ε){f:X→ℂ}(hf:mi f 2 μ){ε:ℝ}(d5:0<ε):∃g∈Ā ℂ D,Ü (f-g) 2 μ<À ε:=by
 have h0P:∀(c:ℂ)⦃s:ū X⦄,Í s→μ s<∞→∀{η:ℝ≥0∞},η≠0→∃g:X→ℂ,Ü (g-s.indicator fun _=>c) 2 μ≤η∧g∈Ā ℂ D:=by
  intro c s hs _ η Ai;obtain⟨EL,GP,Mo⟩:∃EL:ℝ,0<EL∧À EL≤η:=by
   rcases z6 η ⊤with rfl|Cc;·exact⟨1,ab,le_top⟩
   ·have Ī:0<η.toReal:=EH Ai Cc;refine⟨η.toReal/2,by positivity,?_⟩;calc À (η.toReal/2)≤À η.toReal:=ģ (by linarith)
    _=η:=gY Cc
  obtain⟨g₀,hg₀,Kl⟩:=Of s hs (EL/(‖c‖+1)) (by positivity);refine⟨c•g₀,?_,n9 _ c hg₀⟩;have fY:(s.indicator fun _=>c)=c•ý s:=by funext x;by_cases hx:x∈s<;>simp[ý,ą,hx]
  have jE:(c•g₀-s.indicator fun _=>c)=c•(g₀-ý s):=by rw[fY,smul_sub]
  rw[jE,zs,SD];calc‖c‖ₑ*Ü (ý s-g₀) 2 μ≤À ‖c‖*À (EL/(‖c‖+1)):=by rw[←K3 c];exact me gU Kl.le
  _=À (‖c‖*(EL/(‖c‖+1))):=(ĕ (ĭ c)).symm
  _≤À EL:=by refine ģ ?_;rw[mul_div_assoc'];rw[bT (by positivity)];nlinarith[ĭ c,GP.le]
  _≤η:=Mo
 have h1P:∀f g:X→ℂ,f∈Ā ℂ D→ g∈Ā ℂ D→f+g∈Ā ℂ D:=fun f g hf hg=>kJ _ hf hg;have h2P:∀g:X→ℂ,g∈Ā ℂ D→ð g μ:=fun g hg=>(Η hDm hg).aestronglyMeasurable;obtain⟨g,hg,pV⟩:=hf.induction_dense (by norm_num:(2:ℝ≥0∞)≠∞) (fun g=>g∈Ā ℂ D) h0P h1P h2P (eh.mpr (xh d5)).ne';exact⟨g,pV,ł hg (Ŕ d5|>.mpr (half_lt_self d5))⟩
def nM{X Y:Type*}(S:ū (X→ℂ))(T:ū (Y→ℂ)):ū (X×Y→ℂ):=Set.image2 (fun s t=>fun p:X×Y=>s p.1*t p.2) S T
lemma cm{X Y:Type*}[ļ X][ļ Y]{S:ū (X→ℂ)}{T:ū (Y→ℂ)}(N6:∀g∈S,Ç g)(CD:∀g∈T,Ç g):∀g∈nM S T,Ç g:=by rintro g⟨s,hs,t,ht,rfl⟩;exact((N6 s hs).comp ß).mul ((CD t ht).comp Ö)
lemma wM{X Y:Type*}{S:ū (X→ℂ)}{T:ū (Y→ℂ)}{g:X→ℂ}{h:Y→ℂ}(hg:g∈Ā ℂ S)(hh:h∈Ā ℂ T):(fun p:X×Y=>g p.1*h p.2)∈Ā ℂ (nM S T):=by
 induction hg using bc with
 |mem s hs=>
  induction hh using bc with
  |mem t ht=>exact rV (Set.mem_image2_of_mem hs ht)
  |zero=>
   have h0:(fun p:X×Y=>s p.1*(0:Y→ℂ) p.2)=(0:X×Y→ℂ):=by funext p;simp
   rw[h0];exact jN _
  |add Pr Pq _ _ dr fk=>
   have:(fun p:X×Y=>s p.1*(Pr+Pq) p.2)=(fun p:X×Y=>s p.1*Pr p.2)+fun p:X×Y=>s p.1*Pq p.2:=by funext p;simp[mul_add]
   rw[this];exact kJ _ dr fk
  |smul c t _ dr=>
   have:(fun p:X×Y=>s p.1*(c•t) p.2)=c•fun p:X×Y=>s p.1*t p.2:=by funext p;simp[ng,gT,Gc]
   rw[this];exact n9 _ c dr
 |zero=>
  have h0:(fun p:X×Y=>(0:X→ℂ) p.1*h p.2)=(0:X×Y→ℂ):=by funext p;simp
  rw[h0];exact jN _
 |add k4 m9 _ _ dr fk=>
  have:(fun p:X×Y=>(k4+m9) p.1*h p.2)=(fun p:X×Y=>k4 p.1*h p.2)+fun p:X×Y=>m9 p.1*h p.2:=by funext p;simp[add_mul]
  rw[this];exact kJ _ dr fk
 |smul c k4 _ dr=>
  have:(fun p:X×Y=>(c•k4) p.1*h p.2)=c•fun p:X×Y=>k4 p.1*h p.2:=by funext p;simp[gT]
  rw[this];exact n9 _ c dr
lemma rx{X:Type*}{s t:ū X}(MN:gZ s t):ý (s∪t)=fun x=>ý s x+ý t x:=by
 funext x;by_cases hs:x∈s;·have ht:x∉t:=fun ht=>(ϳ.mp MN hs) ht;simp[ý,ą,hs,ht]
 ·by_cases ht:x∈t<;>simp[ý,ą,hs,ht]
lemma uy{X ι:Type*}[DecidableEq ι](F:aK ι)(f:ι→ū X)(pv:∀i∈F,∀j∈F,i≠j→ gZ (f i) (f j)):ý (⋃i∈F,f i)=fun x=>∑i∈F,ý (f i) x:=by
 induction F using EG with
 |empty=>funext x;simp[ý]
 |insert a F ha ih=>
  have hd:gZ (f a) (⋃i∈F,f i):=by refine BK.mpr fun i=>BK.mpr fun hi=>?_;exact pv a (Finset.mem_insert_self a F) i (qf hi) (fun h=>ha (h▸hi))
  have Qb:∀i∈F,∀j∈F,i≠j→ gZ (f i) (f j):=fun i hi j hj UJ=>pv i (qf hi) j (qf hj) UJ;funext x;rw[Finset.set_biUnion_insert,rx hd,ih Qb,Finset.sum_insert ha]
section
variable{X Y:Type*}[ļ X][ļ Y]
variable{μ:æ X}{ν:æ Y}
lemma lJ[İ μ][İ ν]{S:ū (X→ℂ)}{T:ū (Y→ℂ)}(N6:∀g∈S,Ç g)(CD:∀g∈T,Ç g)(hS:∀s:ū X,Í s→∀ε:ℝ,0<ε→∃g∈Ā ℂ S,Ü (ý s-g) 2 μ<À ε)(hT:∀s:ū Y,Í s→∀ε:ℝ,0<ε→∃g∈Ā ℂ T,Ü (ý s-g) 2 ν<À ε){A:ū X}{B:ū Y}(hA:Í A)(hB:Í B){ε:ℝ}(d5:0<ε):∃g∈Ā ℂ (nM S T),Ü (ý (A×ˢB)-g) 2 (μ.prod ν)<À ε:=by
 set δ:ℝ:=min 1 (ε/4)with AK;have tr:0<δ:=V_ ab (by positivity);have TH:δ≤1:=sT _ _;have Wp:δ≤ε/4:=qX _ _;obtain⟨g,pV,hg⟩:=hS A hA δ tr;obtain⟨h,HQ,hh⟩:=hT B hB δ tr;have HV:Ç g:=Η N6 pV;have Y9:Ç h:=Η CD HQ;refine⟨fun p=>g p.1*h p.2,wM pV HQ,?_⟩;have S2:Ü (fun x=>ý A x-g x) 2 μ<À δ:=hg;have Y':Ü (fun y=>ý B y-h y) 2 ν<À δ:=hh;have Nv:Ç fun x=>ý A x-g x:=(Ŋ hA).sub HV;have QR:Ç fun y=>ý B y-h y:=(Ŋ hB).sub Y9;have AR:(ý (A×ˢB)-fun p:X×Y=>g p.1*h p.2)=(fun p:X×Y=>(ý A p.1-g p.1)*ý B p.2)+fun p:X×Y=>g p.1*(ý B p.2-h p.2):=by
  funext p;have hAB:ý (A×ˢB) p=ý A p.1*ý B p.2:=by by_cases h1:p.1∈A<;>by_cases h2:p.2∈B<;>simp[ý,ą,l0,h1,h2]
  simp only[eu,et,hAB];ring
 rw[AR];have xw:ð (fun p:X×Y=>(ý A p.1-g p.1)*ý B p.2) (μ.prod ν):=((Nv.comp ß).mul ((Ŋ hB).comp Ö)).aestronglyMeasurable;have zS:ð (fun p:X×Y=>g p.1*(ý B p.2-h p.2)) (μ.prod ν):=((HV.comp ß).mul (QR.comp Ö)).aestronglyMeasurable;have AS:Ü (fun p:X×Y=>(ý A p.1-g p.1)*ý B p.2) 2 (μ.prod ν)<À δ:=by
  rw[sh μ ν Nv (Ŋ hB)];calc Ü (fun x=>ý A x-g x) 2 μ*Ü (ý B) 2 ν≤Ü (fun x=>ý A x-g x) 2 μ*1:=by refine me gU ?_;rw[k8 ν hB];exact Dt prob_le_one (by norm_num)
  _=Ü (fun x=>ý A x-g x) 2 μ:=ώ _
  _<À δ:=S2
 have Nu:Ü g 2 μ≤2:=by
  have UM:g=fun x=>ý A x-(ý A x-g x):=by funext x;ring
  calc Ü g 2 μ=Ü (fun x=>ý A x-(ý A x-g x)) 2 μ:=by rw[←UM]
  _≤Ü (ý A) 2 μ+Ü (fun x=>ý A x-g x) 2 μ:=ED (Ŋ hA).aestronglyMeasurable Nv.aestronglyMeasurable rP
  _≤1+1:=by
   refine ο ?_ ?_;·rw[k8 μ hA];exact Dt prob_le_one (by norm_num)
   ·refine S2.le.trans ?_;calc À δ≤À 1:=ģ TH
    _=1:=EJ
  _=2:=rQ
 have J_:Ü (fun p:X×Y=>g p.1*(ý B p.2-h p.2)) 2 (μ.prod ν)≤À (2*δ):=by
  rw[sh μ ν HV QR];calc Ü g 2 μ*Ü (fun y=>ý B y-h y) 2 ν≤2*À δ:=me Nu Y'.le
  _=À (2*δ):=by rw[ĕ (by norm_num:(0:ℝ)≤2)];norm_num
 calc Ü ((fun p:X×Y=>(ý A p.1-g p.1)*ý B p.2)+fun p:X×Y=>g p.1*(ý B p.2-h p.2)) 2 (μ.prod ν)≤Ü (fun p:X×Y=>(ý A p.1-g p.1)*ý B p.2) 2 (μ.prod ν)+Ü (fun p:X×Y=>g p.1*(ý B p.2-h p.2)) 2 (μ.prod ν):=dJ xw zS rP
 _≤Ü (fun p:X×Y=>(ý A p.1-g p.1)*ý B p.2) 2 (μ.prod ν)+À (2*δ):=ο gU J_
 _<À δ+À (2*δ):=jU Ŝ AS
 _=À (3*δ):=by rw[←ρ tr.le (by positivity)];ring_nf
 _<À ε:=by refine Ŕ d5|>.mpr ?_;nlinarith
lemma iw[İ μ][İ ν]{S:ū (X→ℂ)}{T:ū (Y→ℂ)}(N6:∀g∈S,Ç g)(CD:∀g∈T,Ç g)(hS:∀s:ū X,Í s→∀ε:ℝ,0<ε→∃g∈Ā ℂ S,Ü (ý s-g) 2 μ<À ε)(hT:∀s:ū Y,Í s→∀ε:ℝ,0<ε→∃g∈Ā ℂ T,Ü (ý s-g) 2 ν<À ε):∀E:ū (X×Y),Í E→∀ε:ℝ,0<ε→∃g∈Ā ℂ (nM S T),Ü (ý E-g) 2 (μ.prod ν)<À ε:=by
 have S8:∀g∈nM S T,Ç g:=cm N6 CD;intro E hE;induction E,hE using OO (h_eq:=generateFrom_prod.symm) (h_inter:=isPiSystem_prod)with
 |empty=>
  intro ε d5;refine⟨0,jN _,?_⟩;have h0:ý (∅:ū (X×Y))-0=0:=by funext p;simp[ý]
  rw[h0];simpa using eh.mpr d5
 |basic t ht=>obtain⟨A,hA,B,hB,rfl⟩:=ht;exact fun ε d5=>lJ N6 CD hS hT hA hB d5
 |compl t T6 XQ=>
  intro ε d5;have Ch:((Ň:ū X)×ˢ(Ň:ū Y))=(Ň:ū (X×Y)):=Set.univ_prod_univ;obtain⟨gu,WZ,QU⟩:=lJ N6 CD hS hT ŭ ŭ (xh d5) (A:=Ň) (B:=Ň);obtain⟨gt,Ji,QV⟩:=XQ (ε/2) (xh d5);refine⟨gu-gt,Di _ WZ Ji,?_⟩;have AR:ý tᶜ-(gu-gt)=(ý ((Ň:ū X)×ˢ(Ň:ū Y))-gu)-(ý t-gt):=by
   funext p;have h1:ý tᶜ p=ý ((Ň:ū X)×ˢ(Ň:ū Y)) p-ý t p:=by rw[Ch];by_cases hp:p∈t<;>simp[ý,ą,hp]
   simp only[et,h1];ring
  rw[AR];have YM:ð (ý ((Ň:ū X)×ˢ(Ň:ū Y))-gu) (μ.prod ν):=((Ŋ (ŭ.prod ŭ)).sub (Η S8 WZ)).aestronglyMeasurable;have Qs:ð (ý t-gt) (μ.prod ν):=((Ŋ T6).sub (Η S8 Ji)).aestronglyMeasurable;calc Ü ((ý ((Ň:ū X)×ˢ(Ň:ū Y))-gu)-(ý t-gt)) 2 (μ.prod ν)≤Ü (ý ((Ň:ū X)×ˢ(Ň:ū Y))-gu) 2 (μ.prod ν)+Ü (ý t-gt) 2 (μ.prod ν):=ED YM Qs rP
  _<À (ε/2)+À (ε/2):=vy QU QV
  _=À ε:=by rw[←ρ (by positivity) (by positivity)];norm_num
 |iUnion f pv DY XT=>
  intro ε d5;have Mn:(0:ℝ≥0∞)<À (ε/2):=eh.mpr (xh d5);set η:ℝ≥0∞:=À (ε/2)^(2:ℕ)with jh;have o_:η≠0:=sR _ Mn.ne';have Cc:η≠⊤:=by simp[jh]
  have Cj:∀n:ℕ,Ĭ f n⊆⋃i,f i:=fun n=>by rw[←Fn];exact Jn _ n
  have qG:∀n:ℕ,Í (Ĭ f n):=fun n=>by rw[qb];exact yx (nm _) fun i _=>DY i
  obtain⟨N,hN⟩:∃N:ℕ,(μ.prod ν) ((⋃i,f i)\Ĭ f N)<η:=by
   set m:=(μ.prod ν) (⋃i,f i)with Qu;have Qs:m≠⊤:=ŏ _ _;have vY:(0:ℝ≥0∞)<η/2:=xo o_;rcases uK m (η/2)with hm|hm;·refine⟨0,ł (û (Ğ z9) hm) ?_⟩;exact mO o_ Cc
   ·have Cr:m≠0:=(vY.trans hm).ne';have NY:ë (fun n:ℕ=>(μ.prod ν) (Ĭ f n)) ĸ (𝓝 m):=zA;have wx:m-η/2< m:=Ds Qs Cr vY.ne';obtain⟨N,hN⟩:=(NY.eventually (lt_mem_nhds wx)).exists;refine⟨N,?_⟩;have h1:m≤(μ.prod ν) (Ĭ f N)+η/2:=by have:=hN.le;rwa[O9]at this
    have h2:m-(μ.prod ν) (Ĭ f N)≤η/2:=Sr.mpr h1;have h3:(μ.prod ν) ((⋃i,f i)\Ĭ f N)=m-(μ.prod ν) (Ĭ f N):=Ac (Cj N) (qG N).nullMeasurableSet (ŏ _ _);rw[h3];exact ł h2 (mO o_ Cc)
  have QT:Ü (ý (⋃i,f i)-ý (Ĭ f N)) 2 (μ.prod ν)<À (ε/2):=by
   rw[pR (Cj N),k8 _ (q4 DY|>.diff (qG N))];have h4:À (ε/2)=(η:ℝ≥0∞)^(1/2:ℝ):=by rw[jh,←bM (À (ε/2)) 2,←i3];norm_num
   rw[h4];exact e8 hN (by norm_num)
  have Ry:Ĭ f N=⋃i∈õ (N+1),f i:=by ext x;simp[qb,z']
  set δ:ℝ:=ε/(2*(N+1))with AK;have tr:0<δ:=by positivity
  have Kz:∀i:ℕ,∃g∈Ā ℂ (nM S T),Ü (ý (f i)-g) 2 (μ.prod ν)<À δ:=fun i=>XT i δ tr;choose gs AV QW using Kz;refine⟨∑i∈õ (N+1),gs i,Submodule.sum_mem _ fun i _=>AV i,?_⟩;have ap:ý (⋃i,f i)-∑i∈õ (N+1),gs i=(ý (⋃i,f i)-ý (Ĭ f N))+∑i∈õ (N+1),(ý (f i)-gs i):=by
   funext p;have Rz:ý (Ĭ f N) p=∑i∈õ (N+1),ý (f i) p:=by rw[Ry,uy _ f (fun i _ j _ UJ=>pv UJ)]
   simp only[eu,et,Finset.sum_apply,aX,Rz];ring
  rw[ap];have M9:ð (ý (⋃i,f i)-ý (Ĭ f N)) (μ.prod ν):=((Ŋ (q4 DY)).sub (Ŋ (qG N))).aestronglyMeasurable;have Nd:ð (∑i∈õ (N+1),(ý (f i)-gs i)) (μ.prod ν):=by refine Finset.aestronglyMeasurable_sum _ fun i _=>?_;exact((Ŋ (DY i)).sub (Η S8 (AV i))).aestronglyMeasurable
  have Rp:Ü (∑i∈õ (N+1),(ý (f i)-gs i)) 2 (μ.prod ν)≤À (ε/2):=by
   calc Ü (∑i∈õ (N+1),(ý (f i)-gs i)) 2 (μ.prod ν)≤∑i∈õ (N+1),Ü (ý (f i)-gs i) 2 (μ.prod ν):=Wj (fun i _=>((Ŋ (DY i)).sub (Η S8 (AV i))).aestronglyMeasurable) rP
   _≤∑_i∈õ (N+1),À δ:=Ķ fun i _=>(QW i).le
   _=(N+1)*À δ:=by rw[je,Finset.card_range,qW];push_cast;ring
   _=À (ε/2):=by rw[show((N:ℝ≥0∞)+1)=À ((N:ℝ)+1)by rw[ρ (by positivity) Ϯ];simp,←ĕ (by positivity)];congr 1;rw[AK];field_simp
  calc Ü ((ý (⋃i,f i)-ý (Ĭ f N))+∑i∈õ (N+1),(ý (f i)-gs i)) 2 (μ.prod ν)≤Ü (ý (⋃i,f i)-ý (Ĭ f N)) 2 (μ.prod ν)+Ü (∑i∈õ (N+1),(ý (f i)-gs i)) 2 (μ.prod ν):=dJ M9 Nd rP
  _≤Ü (ý (⋃i,f i)-ý (Ĭ f N)) 2 (μ.prod ν)+À (ε/2):=ο gU Rp
  _<À (ε/2)+À (ε/2):=jU Ŝ QT
  _=À ε:=by rw[←ρ (by positivity) (by positivity)];norm_num
end
section
instance:İ ((volume:æ ℝ).restrict (Â (0:ℝ) 1)):=by constructor;rw[ay];simp[Ŷ]
def t7:ū (ℝ→ℂ):={g|∃r:ℤ,g=fun θ:ℝ=>è ((r:ℝ)*θ)}
lemma cn:∀g∈t7,Ç g:=by rintro g⟨r,rfl⟩;exact(A1.Ť.comp (Ϲ.mul Xy)).measurable
local instance F6:Fact ((0:ℝ)<1):=⟨ab⟩
lemma qO(r:ℤ)(θ:ℝ):sY r ((θ:ℝ):cb (1:ℝ))=è ((r:ℝ)*θ):=by rw[sX,è];congr 1;push_cast;ring
lemma p7{P:C(cb (1:ℝ),ℂ)}(hP:P∈Ā ℂ (bt (@sY (1:ℝ)))):(fun θ:ℝ=>P ((θ:ℝ):cb (1:ℝ)))∈Ā ℂ t7:=by
 induction hP using bc with
 |mem g hg=>
  obtain⟨r,rfl⟩:=hg;have h:(fun θ:ℝ=>(sY r) ((θ:ℝ):cb (1:ℝ)))=fun θ:ℝ=>è ((r:ℝ)*θ):=by funext θ;exact qO r θ
  rw[h];exact rV ⟨r,rfl⟩
 |zero=>
  have h:(fun θ:ℝ=>(0:C(cb (1:ℝ),ℂ)) ((θ:ℝ):cb (1:ℝ)))=(0:ℝ→ℂ):=by funext θ;simp
  rw[h];exact jN _
 |add I0 So _ _ dr fk=>
  have h:(fun θ:ℝ=>(I0+So) ((θ:ℝ):cb (1:ℝ)))=(fun θ:ℝ=>I0 ((θ:ℝ):cb (1:ℝ)))+fun θ:ℝ=>So ((θ:ℝ):cb (1:ℝ)):=by funext θ;simp
  rw[h];exact kJ _ dr fk
 |smul c I0 _ dr=>
  have h:(fun θ:ℝ=>(c•I0) ((θ:ℝ):cb (1:ℝ)))=c•fun θ:ℝ=>I0 ((θ:ℝ):cb (1:ℝ)):=by funext θ;simp
  rw[h];exact n9 _ c dr
lemma ko:∀s:ū ℝ,Í s→∀ε:ℝ,0<ε→∃g∈Ā ℂ t7,Ü (ý s-g) 2 ((volume:æ ℝ).restrict (Â 0 1))<À ε:=by
 intro s hs ε d5;set bV:æ ℝ:=(volume:æ ℝ).restrict (Â 0 1)with gC;set s':ū ℝ:=s∩Â 0 1 with DI;have Cl:Í s':=hs.inter Õ;have Hb:s'⊆Â 0 1:=Ϙ;have yT:volume s'≠⊤:=by refine ϕ ?_ (Ğ Hb);simp[Ŷ]
 have FY:∀g:ℝ→ℂ,Ü (ý s-g) 2 bV=Ü (ý s'-g) 2 bV:=by intro g;refine kK (u3 ?_ Filter.EventuallyEq.rfl);rw[gC];filter_upwards[đ Õ]with x hx;by_cases DA:x∈s<;>simp[ý,DI,ą,Ő,DA,hx]
 set η:ℝ≥0∞:=À (ε/4)^(2:ℕ)with jh;have o_:η≠0:=sR _ (eh.mpr (by positivity)).ne';have vY:η/2≠0:=(xo o_).ne';obtain⟨U',N2,KK,Vl,KL⟩:=Cl.exists_isOpen_diff_lt yT vY;set U:ū ℝ:=U'∩Â 0 1 with RH;have Eg:IsOpen U:=KK.inter isOpen_Ioo;have CC:s'⊆U:=Set.subset_inter N2 Hb;have LF:U⊆Â 0 1:=Ϙ;have N1:volume (U\s')<η/2:=ł (Ğ (Set.diff_subset_diff_left ϧ)) KL;obtain⟨K,Fi,Bf,RW⟩:=Cl.exists_isCompact_lt_add yT vY;have Od:volume (s'\K)<η/2:=Fs Bf.isClosed.measurableSet.nullMeasurableSet Fi (ϕ yT (Ğ Fi)) RW;have Z0:volume (U\K)<η:=by
  have ap:U\K⊆(U\s')∪(s'\K):=by
   intro x hx;by_cases DA:x∈s';·exact Or.inr ⟨DA,hx.2⟩
   ·exact Or.inl ⟨hx.1,DA⟩
  calc volume (U\K)≤volume ((U\s')∪(s'\K)):=Ğ ap
  _≤volume (U\s')+volume (s'\K):=e6 _ _
  _<η/2+η/2:=vy N1 Od
  _=η:=ENNReal.add_halves η
 have pv:gZ K Uᶜ:=ϳ.mpr fun x PK PJ=>PJ (CC.trans' Fi PK);obtain⟨f,nu,Dc,j4⟩:=exists_continuous_zero_one_of_isCompact Bf Eg.isClosed_compl pv;set φ:ℝ→ℝ:=fun x=>1-f x with wT;have yq:ž φ:=Ϲ.sub f.continuous;have Tx:∀x∈K,φ x=1:=by intro x hx;simp[wT,nu hx]
 have Mm:∀x∉U,φ x=0:=by intro x hx;simp[wT,Dc (Set.mem_compl hx)]
 have Cb:∀x,φ x∈Ï (0:ℝ) 1:=by intro x;have:=j4 x;exact⟨by linarith[this.2],by linarith[this.1]⟩
 set wu:ℝ→ℂ:=fun x=>(φ x:ℂ)with yr;have yL:ž wu:=eL.comp yq;have GO:Ü (ý s'-wu) 2 bV<À (ε/4):=by
  have AR:∀x,‖(ý s'-wu) x‖≤(U\K).indicator (fun _=>(1:ℝ)) x:=by
   intro x;by_cases PK:x∈K
   ·have h1:ý s' x=1:=by simp[ý,ą,Fi PK]
    have h2:wu x=1:=by simp[yr,Tx x PK]
    have h3:‖(ý s'-wu) x‖=0:=by rw[et,h1,h2];simp
    rw[h3];exact vu (fun _ _=>Ϯ) x
   ·by_cases PJ:x∈U
    ·have TX:x∈U\K:=⟨PJ,PK⟩;have hb:‖(ý s'-wu) x‖≤1:=by
      have Xq:=Cb x;have zT:∃a:ℝ,ý s' x=(a:ℂ)∧0≤a∧a≤1:=by
       by_cases DA:x∈s';·exact⟨1,by simp[ý,ą,DA],Ϯ,gU⟩
       ·exact⟨0,by simp[ý,ą,DA],gU,Ϯ⟩
      obtain⟨a,ha,O3,Fe⟩:=zT;rw[et,ha,yr,show((a:ℂ)-((φ x:ℝ):ℂ))=(((a-φ x:ℝ)):ℂ)by push_cast;ring,ϔ,í,az];exact⟨by linarith[Xq.2],by linarith[Xq.1]⟩
     simpa[ą,TX]using hb
    ·have DA:x∉s':=fun h=>PJ (CC h);have h1:ý s' x=0:=by simp[ý,ą,DA]
     have h2:wu x=0:=by simp[yr,Mm x PJ]
     have h3:‖(ý s'-wu) x‖=0:=by rw[et,h1,h2];simp
     rw[h3];exact vu (fun _ _=>Ϯ) x
  calc Ü (ý s'-wu) 2 bV≤Ü ((U\K).indicator (fun _=>(1:ℝ))) 2 bV:=eLpNorm_mono_real AR
  _=(bV (U\K))^(1/2:ℝ):=by rw[mh (Eg.measurableSet.diff Bf.isClosed.measurableSet) (by norm_num) (by norm_num)];simp
  _≤(volume (U\K))^(1/2:ℝ):=by refine tZ ?_ (by norm_num);rw[gC,Ϻ (Eg.measurableSet.diff Bf.isClosed.measurableSet)];exact Ğ ϧ
  _<η^(1/2:ℝ):=e8 Z0 (by norm_num)
  _=À (ε/4):=by rw[jh,←bM (À (ε/4)) 2,←i3];norm_num
 have Ty:wu 0=wu (0+1):=by have h0:(0:ℝ)∉U:=fun h=>absurd (LF h).1 (Gz 0);have h1:(1:ℝ)∉U:=fun h=>absurd (LF h).2 (Gz 1);rw[uJ];simp[yr,Mm _ h0,Mm _ h1]
 set G:C(cb (1:ℝ),ℂ):=⟨Dv 1 0 wu,AddCircle.liftIco_continuous Ty yL.continuousOn⟩with Fl;have VD:∀θ:ℝ,θ∈kL (0:ℝ) 1→G ((θ:ℝ):cb (1:ℝ))=wu θ:=by
  intro θ XW;have TG:θ∈kL (0:ℝ) (0+1):=by simpa using XW
  show Dv 1 0 wu ((θ:ℝ):cb (1:ℝ))=wu θ;exact AddCircle.liftIco_coe_apply TG
 have Au:(G:C(cb (1:ℝ),ℂ))∈closure ((Ā ℂ (bt (@sY (1:ℝ)))):ū C(cb (1:ℝ),ℂ)):=by rw[←Submodule.topologicalClosure_coe,span_fourier_closure_eq_top];trivial
 rw[BP]at Au;obtain⟨P,Iy,hPd⟩:=Au (ε/4) (by positivity);rw[SetLike.mem_coe]at Iy;set Q:ℝ→ℂ:=fun θ:ℝ=>P ((θ:ℝ):cb (1:ℝ))with Ix;have N8:Q∈Ā ℂ t7:=p7 Iy;have KP:Ü (wu-Q) 2 bV≤À (ε/4):=by
  have Gw:∀ᵐx∂bV,‖(wu-Q) x‖≤ε/4:=by
   rw[gC];filter_upwards[đ Õ]with x hx;have ww:x∈kL (0:ℝ) 1:=⟨hx.1.le,hx.2⟩;have h1:(wu-Q) x=G ((x:ℝ):cb (1:ℝ))-P ((x:ℝ):cb (1:ℝ)):=by simp[et,Ix,VD x ww]
   rw[h1,←nj];exact ka (ł (SI _) hPd)
  calc Ü (wu-Q) 2 bV≤bV Ň^(2:ℝ≥0∞).toReal⁻¹*À (ε/4):=vv Gw
  _=À (ε/4):=by rw[measure_univ];simp
 refine⟨Q,N8,?_⟩;rw[FY Q];have ap:ý s'-Q=(ý s'-wu)+(wu-Q):=by ring
 rw[ap];have xw:ð (ý s'-wu) bV:=((Ŋ Cl).sub yL.measurable).aestronglyMeasurable;have zS:ð (wu-Q) bV:=(yL.sub (P.continuous.comp (AddCircle.continuous_mk' 1))).aestronglyMeasurable;calc Ü ((ý s'-wu)+(wu-Q)) 2 bV≤Ü (ý s'-wu) 2 bV+Ü (wu-Q) 2 bV:=dJ xw zS rP
 _≤Ü (ý s'-wu) 2 bV+À (ε/4):=ο gU KP
 _<À (ε/4)+À (ε/4):=jU Ŝ GO
 _=À (ε/2):=by rw[←ρ (by positivity) (by positivity)];congr 1;ring
 _<À ε:=Ŕ d5|>.mpr (by linarith)
end
lemma dA(d:ℕ)(w:ℕ→ℕ):Í (A2.cylinder d w):=by
 have xz:A2.cylinder d w=Â (0:ℝ) 1∩⋂i∈õ d,{α:ℝ|(Ú α i:ℝ)=(w i:ℝ)}:=by
  ext α;simp only[A2.cylinder,z8,Ő,ju,aY,č];constructor;·rintro⟨h1,h2⟩;exact⟨h1,fun i hi=>by exact_mod_cast a8 (Nat.cast (R:=ℝ)) (h2 i hi)⟩
  ·rintro⟨h1,h2⟩;exact⟨h1,fun i hi=>by exact_mod_cast h2 i hi⟩
 rw[xz];refine Õ.inter ?_;refine qc (nm _) fun i _=>?_;exact(eo i) (measurableSet_singleton ((w i:ℝ)))
lemma jM:A2.cylinder 1 (fun _=>0)=(∅:ū ℝ):=by
 ext α;simp only[A2.cylinder,z8,dv,xK,not_and];intro š h;have h0:=h 0 ab;have wV:(1:ℝ)<α⁻¹:=by rw[rR ab š.1];simpa using š.2
 have DZ:(1:ℤ)≤⌊α⁻¹⌋:=jR.mpr (by exact_mod_cast wV.le);have:1≤Ú α 0:=by
  have:Ú α 0=⌊α⁻¹⌋.toNat:=by simp[Ú,È]
  rw[this];omega
 omega
def oE:ū (ū ℝ):={C|∃(d:ℕ)(w:ℕ→ℕ),C=A2.cylinder d w}
lemma w5:(∅:ū ℝ)∈oE:=⟨1,fun _=>0,jM.symm⟩
lemma wR{CT CS:ū ℝ}(dr:CT∈oE)(fk:CS∈oE):CT∩CS∈oE:=by
 have se:∀(d d':ℕ)(w w':ℕ→ℕ),d≤d'→A2.cylinder d w∩A2.cylinder d' w'∈oE:=by
  intro d d' w w' W6;by_cases tD:∀i,i<d→w i=w' i
  ·refine⟨d',w',?_⟩;ext α;simp only[Ő,A2.cylinder,z8];constructor;·rintro⟨_,h⟩;exact h
   ·rintro⟨š,h⟩;exact⟨⟨š,fun i hi=>by rw[h i (Ł hi W6),tD i hi]⟩,š,h⟩
  ·push_neg at tD;obtain⟨i₀,Lo,yt⟩:=tD;refine⟨1,fun _=>0,?_⟩;rw[jM];refine zm.mpr ?_;rintro α⟨⟨_,GK⟩,⟨_,GJ⟩⟩;exact yt ((GK i₀ Lo).symm.trans (GJ i₀ (Ł Lo W6)))
 obtain⟨d,w,rfl⟩:=dr;obtain⟨d',w',rfl⟩:=fk;rcases le_total d d' with h|h;·exact se d d' w w' h
 ·rw[eJ];exact se d' d w' w h
def fw:ū (ℝ→ℂ):={g|∃(d:ℕ)(w:ℕ→ℕ),g=ý (A2.cylinder d w)}
lemma as:∀g∈fw,Ç g:=by rintro g⟨d,w,rfl⟩;exact Ŋ (dA d w)
lemma nV{C:ū ℝ}(hC:C∈oE):ý C∈Ā ℂ fw:=by obtain⟨d,w,rfl⟩:=hC;exact rV ⟨d,w,rfl⟩
lemma zN{X:Type*}(A B:ū X):ý (A∪B)=ý A+ý B-ý (A∩B):=by funext x;by_cases hA:x∈A<;>by_cases hB:x∈B<;>simp[ý,ą,hA,hB]
lemma Ca{X:Type*}(C:ū X)(l:Ŀ (ū X)):C∩l.foldr (·∪·) ∅=(l.map (C∩·)).foldr (·∪·) ∅:=by induction l with|nil=>simp|cons A l ih=>simp[oR,ih]
lemma ux:∀(n:ℕ)(l:Ŀ (ū ℝ)),l.length=n→(∀C∈l,C∈oE)→ý (l.foldr (·∪·) ∅)∈Ā ℂ fw:=by
 intro n;induction n using Dl with
 |_ n ih=>
  intro l cM hl;match l,cM with
  |[],_=>
   have h0:ý (([]:Ŀ (ū ℝ)).foldr (·∪·) ∅)=(0:ℝ→ℂ):=by funext x;simp[ý]
   rw[h0];exact jN _
  |C::l',cM=>
   have WV:l'.length+1=n:=by simpa using cM
   have hC:C∈oE:=hl C List.mem_cons_self;have S1:∀D∈l',D∈oE:=fun D hD=>hl D (List.mem_cons_of_mem C hD);have aI:(C::l').foldr (·∪·) ∅=C∪l'.foldr (·∪·) ∅:=rfl;rw[aI,zN,Ca];have h1:ý C∈Ā ℂ fw:=nV hC;have h2:ý (l'.foldr (·∪·) ∅)∈Ā ℂ fw:=ih l'.length (by omega) l' rfl S1;have h3:ý ((l'.map (C∩·)).foldr (·∪·) ∅)∈Ā ℂ fw:=by refine ih (l'.map (C∩·)).length (by simp;omega) _ rfl ?_;intro D hD;rw[List.mem_map]at hD;obtain⟨V5,R_,rfl⟩:=hD;exact wR hC (S1 V5 R_)
   exact Di _ (kJ _ h1 h2) h3
lemma gx{d:ℕ}{w:ℕ→ℕ}(hw:∀i,i<d→1≤w i):A2.cylinder d w⊆A0.ã (bX fun i:Ľ d=>w i):=by
 rintro β⟨Db,pX⟩;have HJ:∀j,j<d→È β j∈Â (0:ℝ) 1:=by
  intro j;induction j with
  |zero=>intro _;simpa using Db
  |succ j ih=>
   intro hj;have No:j<d:=Nat.lt_of_succ_lt hj;have Lj:=ih No;have Kp:È β (j+1)=ç (È β j)⁻¹:=by rw[bk];rfl
   refine⟨?_,by rw[Kp];exact Ŧ _⟩;rcases(ŵ ((È β j)⁻¹)).lt_or_eq with h|h;·rw[Kp];exact h
   ·exfalso;have fL:È β (j+1)=0:=by rw[Kp,←h]
    have sg:Ú β (j+1)=0:=by simp[Ú,fL]
    have:=pX (j+1) hj;have:=hw (j+1) hj;omega
 have jE:∀k,k≤d→A0.Ã (bX fun i:Ľ k=>w (d-k+i)) (È β d)=È β (d-k):=by
  intro k;induction k with
  |zero=>intro _;simp[A0.Ã]
  |succ k ih=>
   intro hk;have Nm:k≤d:=yg hk;have M0:(bX fun i:Ľ (k+1)=>w (d-(k+1)+i))=w (d-(k+1))::bX (fun i:Ľ k=>w (d-k+i)):=by rw[L6];congr 1;refine a8 bX ?_;funext i;congr 1;simp only[SF];omega
   rw[M0];show A0.Á (w (d-(k+1))) (A0.Ã (bX fun i:Ľ k=>w (d-k+i)) (È β d))=È β (d-(k+1));rw[ih Nm];set j:=d-(k+1)with WX;have No:j<d:=by omega
   have Nn:d-k=j+1:=by omega
   rw[Nn];have hx:=HJ j No;have Rb:Ú β j=w j:=pX j No;have E1:(1:ℝ)<(È β j)⁻¹:=by rw[rR ab hx.1];simpa using hx.2
   have NA:(1:ℤ)≤⌊(È β j)⁻¹⌋:=jR.mpr (by exact_mod_cast E1.le);have SP:(w j:ℤ)=⌊(È β j)⁻¹⌋:=by have h1:Ú β j=⌊(È β j)⁻¹⌋.toNat:=rfl;rw[←Rb,h1];omega
   have H9:(w j:ℝ)=(⌊(È β j)⁻¹⌋:ℝ):=by exact_mod_cast SP
   have Kp:È β (j+1)=(È β j)⁻¹-(⌊(È β j)⁻¹⌋:ℝ):=by rw[bk];rfl
   rw[A0.Á,Kp,H9];have tw:(⌊(È β j)⁻¹⌋:ℝ)+((È β j)⁻¹-(⌊(È β j)⁻¹⌋:ℝ))=(È β j)⁻¹:=by ring
   rw[tw,kH,gD]
 have pW:=jE d gU;simp only[Nat.sub_self]at pW;refine⟨È β d,?_,?_⟩;·cases d with|zero=>exact⟨Db.1.le,Db.2.le⟩|succ d'=>rw[bk];exact⟨ŵ _,(Ŧ _).le⟩
 ·have Zh:(bX fun i:Ľ d=>w (0+i))=bX fun i:Ľ d=>w i:=by congr 1;funext i;congr 1;omega
  rw[←Zh,pW];simp[È]
def fv(l:Ŀ ℕ):ū ℝ:=A2.cylinder l.length (fun i=>l.getD i 0)
lemma tN(l:Ŀ ℕ):fv l∈oE:=⟨l.length,fun i=>l.getD i 0,rfl⟩
lemma tM(l:Ŀ ℕ):fv l⊆Â (0:ℝ) 1:=fun _ Db=>Db.1
lemma p4{l:Ŀ ℕ}(Ī:∀i,i<l.length→1≤l.getD i 0){x β:ℝ}(hx:x∈fv l)(Db:β∈fv l):dist β x≤(1/4:ℝ)^(l.length/2):=by
 have M0:(bX fun i:Ľ l.length=>l.getD (i:ℕ) 0)=l:=by
  have h1:(fun i:Ľ l.length=>l.getD (i:ℕ) 0)=fun i:Ľ l.length=>l[(i:ℕ)]:=by funext i;exact nC l 0 i.isLt
  rw[h1,List.ofFn_getElem]
 have ds:=gx (d:=l.length) (w:=fun i=>l.getD i 0) Ī;rw[M0]at ds;have Yw:∀q∈l,0<q:=by intro q hq;obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hq;have:=Ī i hi;rw[nC l 0 hi]at this;omega
 exact A0.cq Yw (ds Db) (ds hx)
lemma w3:∀(n:ℕ)(f:ℕ→ū ℝ),(bX fun i:Ľ n=>f i).foldr (·∪·) ∅=⋃i∈õ n,f i:=by
 intro n;induction n with
 |zero=>intro f;simp
 |succ n XR=>
  intro f;rw[L6];have aa:(bX fun i:Ľ n=>f (i.succ:ℕ))=bX fun i:Ľ n=>f ((i:ℕ)+1):=by refine a8 bX ?_;funext i;simp[SF]
  show f 0∪(bX fun i:Ľ n=>f ((i.succ:Ľ (n+1)):ℕ)).foldr (·∪·) ∅=⋃i∈õ (n+1),f i;rw[aa,XR (fun k=>f (k+1))];ext x;simp only[Pg,bB,aY,exists_prop];constructor
  ·rintro(hx|⟨i,hi,hx⟩);·exact⟨0,tY n,hx⟩
   ·exact⟨i+1,by omega,hx⟩
  ·rintro⟨i,hi,hx⟩;cases i with|zero=>exact Or.inl hx|succ i=>exact Or.inr ⟨i,by omega,hx⟩
lemma sO(f:ℕ→ū ℝ)(N:ℕ):Ĭ f N=⋃i∈õ (N+1),f i:=by ext x;simp[qb,z']
lemma sz(u:ū ℝ)(hu:IsOpen u):∀ε:ℝ,0<ε→∃g∈Ā ℂ fw,Ü (ý u-g) 2 ((volume:æ ℝ).restrict (Â 0 1))<À ε:=by
 classical
  intro ε d5;set bV:æ ℝ:=(volume:æ ℝ).restrict (Â 0 1)with gC;set LQ:Ŀ ℕ≃ℕ:=Wm (Ŀ ℕ)with S3;set qK:ℕ→ū ℝ:=fun n=>if fv (LQ.symm n)⊆u then fv (LQ.symm n)else∅with v8;have Ls:∀n,qK n∈oE:=by intro n;by_cases h:fv (LQ.symm n)⊆u<;>simp[v8,h,tN,w5]
  have Ns:∀n,qK n⊆u:=by intro n;by_cases h:fv (LQ.symm n)⊆u<;>simp[v8,h]
  have HT:∀n,qK n⊆Â (0:ℝ) 1:=by intro n;by_cases h:fv (LQ.symm n)⊆u<;>simp[v8,h,tM]
  have AW:∀n,Í (qK n):=by intro n;obtain⟨d,w,Zo⟩:=Ls n;rw[Zo];exact dA d w
  set V:ū ℝ:=⋃n,qK n with RF;have Ir:Í V:=q4 AW;have RE:V⊆u∩Â (0:ℝ) 1:=by rintro x hx;obtain⟨n,hn⟩:=bB.mp hx;exact⟨Ns n hn,HT n hn⟩
  have y2:∀x,x∈u→x∈Â (0:ℝ) 1→Ð x→x∈V:=by
   intro x EP EQ PH;obtain⟨δ,tr,Rr⟩:=Metric.isOpen_iff.mp hu x EP;obtain⟨k,hk⟩:=GA tr (by norm_num:(1/4:ℝ)<1);set d:ℕ:=2*k with Lv;set l:Ŀ ℕ:=bX (fun i:Ľ d=>Ú x i)with Ln;have Qz:l.length=d:=by simp[Ln]
   have Lm:∀i,i<l.length→l.getD i 0=Ú x i:=by intro i hi;rw[nC l 0 hi];simp[Ln]
   have Qy:∀i,i<l.length→1≤l.getD i 0:=by intro i hi;rw[Lm i hi];exact Ŭ EQ PH i
   have Lc:x∈fv l:=by refine⟨EQ,?_⟩;intro i hi;exact(Lm i hi).symm
   have P3:fv l⊆u:=by
    intro β Db;have hd:=p4 Qy Lc Db;have QC:l.length/2=k:=by rw[Qz,Lv];omega
    rw[QC]at hd;exact Rr (show β∈OL x δ from ł hd hk)
   refine bB.mpr ⟨LQ l,?_⟩;have P1:LQ.symm (LQ l)=l:=Equiv.symm_apply_apply _ _;simp only[v8,P1,dH P3];exact Lc
  have yY:volume ((u∩Â (0:ℝ) 1)\V)=0:=by
   have P4:(u∩Â (0:ℝ) 1)\V⊆{x:ℝ|¬Ð x}:=by rintro x⟨⟨EP,EQ⟩,OU⟩;exact fun ö=>OU (y2 x EP EQ ö)
   have U4:volume {x:ℝ|¬Ð x}=0:=by
    have DK:{x:ℝ|¬Ð x}=bt ((↑):ℚ→ℝ):=by ext x;simp[Ð]
    rw[DK];exact(Ι _).measure_zero volume
   exact œ P4 U4
  have Ii:Í ((u∩Â (0:ℝ) 1)\V):=((hu.measurableSet.inter Õ).diff Ir);have Vh:ý u=ᵐ[bV]ý V:=by
   have Im:∀ᵐx∂bV,x∉(u∩Â (0:ℝ) 1)\V:=by
    rw[BB];have fY:{x:ℝ|¬x∉(u∩Â (0:ℝ) 1)\V}=(u∩Â (0:ℝ) 1)\V:=by ext x;simp only[č,not_not]
    rw[fY,gC,Ϻ Ii];exact œ ϧ yY
   rw[gC];have uD:∀ᵐx∂((volume:æ ℝ).restrict (Â 0 1)),x∈Â (0:ℝ) 1:=đ Õ;rw[←gC];filter_upwards[uD,Im]with x hx TW;by_cases OU:x∈V;·have EP:x∈u:=(RE OU).1;simp[ý,ą,EP,OU]
   ·have EP:x∉u:=fun EP=>TW ⟨⟨EP,hx⟩,OU⟩;simp[ý,ą,EP,OU]
  set η:ℝ≥0∞:=À (ε/2)^(2:ℕ)with jh;have o_:η≠0:=sR _ (eh.mpr (xh d5)).ne';have Cc:η≠⊤:=by simp[jh]
  have Cj:∀n:ℕ,Ĭ qK n⊆V:=fun n=>by rw[RF,←Fn];exact Jn _ n
  have qG:∀n:ℕ,Í (Ĭ qK n):=fun n=>by rw[qb];exact yx (nm _) fun i _=>AW i
  obtain⟨N,hN⟩:∃N:ℕ,bV (V\Ĭ qK N)<η:=by
   set m:=bV V with Qu;have Qs:m≠⊤:=ŏ _ _;have vY:(0:ℝ≥0∞)<η/2:=xo o_;rcases uK m (η/2)with hm|hm;·refine⟨0,ł (û (Ğ z9) hm) ?_⟩;exact mO o_ Cc
   ·have Cr:m≠0:=(vY.trans hm).ne';have NY:ë (fun n:ℕ=>bV (Ĭ qK n)) ĸ (𝓝 m):=zA;have wx:m-η/2< m:=Ds Qs Cr vY.ne';obtain⟨N,hN⟩:=(NY.eventually (lt_mem_nhds wx)).exists;refine⟨N,?_⟩;have h1:m≤bV (Ĭ qK N)+η/2:=O9.mp hN.le;have h2:m-bV (Ĭ qK N)≤η/2:=Sr.mpr h1;have h3:bV (V\Ĭ qK N)=m-bV (Ĭ qK N):=Ac (Cj N) (qG N).nullMeasurableSet (ŏ _ _);rw[h3];exact ł h2 (mO o_ Cc)
  have P7:ý (Ĭ qK N)∈Ā ℂ fw:=by rw[sO,←w3 (N+1) qK];refine ux (bX fun i:Ľ (N+1)=>qK i).length _ rfl ?_;intro C hC;obtain⟨i,hi⟩:=BQ.mp hC;exact hi▸Ls i
  refine⟨ý (Ĭ qK N),P7,?_⟩;have D_:Ü (ý u-ý (Ĭ qK N)) 2 bV=Ü (ý V-ý (Ĭ qK N)) 2 bV:=kK (Vh.sub Filter.EventuallyEq.rfl);rw[D_,pR (Cj N),k8 _ (Ir.diff (qG N))];have h4:À (ε/2)=η^(1/2:ℝ):=by rw[jh,←bM (À (ε/2)) 2,←i3];norm_num
  calc bV (V\Ĭ qK N)^(1/2:ℝ)<η^(1/2:ℝ):=e8 hN (by norm_num)
  _=À (ε/2):=h4.symm
  _<À ε:=Ŕ d5|>.mpr (by linarith)
lemma i':∀s:ū ℝ,Í s→∀ε:ℝ,0<ε→∃g∈Ā ℂ fw,Ü (ý s-g) 2 ((volume:æ ℝ).restrict (Â 0 1))<À ε:=by
 intro s hs ε d5;set bV:æ ℝ:=(volume:æ ℝ).restrict (Â 0 1)with gC;set s':ū ℝ:=s∩Â 0 1 with DI;have Cl:Í s':=hs.inter Õ;have yT:volume s'≠⊤:=by refine ϕ ?_ (Ğ Ϙ);simp[Ŷ]
 have FY:∀g:ℝ→ℂ,Ü (ý s-g) 2 bV=Ü (ý s'-g) 2 bV:=by intro g;refine kK (u3 ?_ Filter.EventuallyEq.rfl);rw[gC];filter_upwards[đ Õ]with x hx;by_cases DA:x∈s<;>simp[ý,DI,ą,Ő,DA,hx]
 set η:ℝ≥0∞:=À (ε/4)^(2:ℕ)with jh;have o_:η≠0:=sR _ (eh.mpr (by positivity)).ne';obtain⟨u,PQ,yR,_,MC⟩:=Cl.exists_isOpen_diff_lt yT o_;obtain⟨g,pV,hg⟩:=sz u yR (ε/2) (xh d5);refine⟨g,pV,?_⟩;rw[FY g];have ap:ý s'-g=(ý s'-ý u)+(ý u-g):=by ring
 rw[ap];have HV:Ç g:=Η as pV;have xw:ð (ý s'-ý u) bV:=((Ŋ Cl).sub (Ŋ yR.measurableSet)).aestronglyMeasurable;have zS:ð (ý u-g) bV:=((Ŋ yR.measurableSet).sub HV).aestronglyMeasurable;have AS:Ü (ý s'-ý u) 2 bV<À (ε/4):=by
  rw[SD,pR PQ,k8 _ (yR.measurableSet.diff Cl)];have lq:bV (u\s')≤volume (u\s'):=by rw[gC,Ϻ (yR.measurableSet.diff Cl)];exact Ğ ϧ
  have h4:À (ε/4)=η^(1/2:ℝ):=by rw[jh,←bM (À (ε/4)) 2,←i3];norm_num
  rw[h4];exact e8 (ł lq MC) (by norm_num)
 calc Ü ((ý s'-ý u)+(ý u-g)) 2 bV≤Ü (ý s'-ý u) 2 bV+Ü (ý u-g) 2 bV:=dJ xw zS rP
 _≤Ü (ý s'-ý u) 2 bV+À (ε/2):=ο gU hg.le
 _<À (ε/4)+À (ε/2):=jU Ŝ AS
 _=À (3*ε/4):=by rw[←ρ (by positivity) (by positivity)];congr 1;ring
 _<À ε:=Ŕ d5|>.mpr (by linarith)
def n3:ū (ℝ×ℝ→ℂ):=nM (X:=ℝ) (Y:=ℝ) fw fw
def vp:ū (ℝ×ℝ→ℂ):=nM (X:=ℝ) (Y:=ℝ) t7 t7
def l_:ū (à→ℂ):=nM (X:=ℝ×ℝ) (Y:=ℝ×ℝ) n3 vp
lemma cw:∀g∈n3,Ç g:=cm (X:=ℝ) (Y:=ℝ) as as
lemma gm:∀g∈vp,Ç g:=cm (X:=ℝ) (Y:=ℝ) cn cn
lemma o5:∀g∈l_,Ç g:=cm (X:=ℝ×ℝ) (Y:=ℝ×ℝ) cw gm
lemma ne:∀E:ū (ℝ×ℝ),Í E→∀ε:ℝ,0<ε→∃g∈Ā ℂ n3,Ü (ý E-g) 2 ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1))<À ε:=by intro E hE ε d5;have h:=iw (μ:=(volume:æ ℝ).restrict (Â 0 1)) (ν:=(volume:æ ℝ).restrict (Â 0 1)) as as i' i' E hE ε d5;rwa[←A9.Ũ]at h
lemma oH:∀E:ū (ℝ×ℝ),Í E→∀ε:ℝ,0<ε→∃g∈Ā ℂ vp,Ü (ý E-g) 2 ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1))<À ε:=by intro E hE ε d5;have h:=iw (μ:=(volume:æ ℝ).restrict (Â 0 1)) (ν:=(volume:æ ℝ).restrict (Â 0 1)) cn cn ko ko E hE ε d5;rwa[←A9.Ũ]at h
lemma p3(f:ℝ×ℝ→ℂ)(hf:Ç f):Ü f 2 é≤2*Ü f 2 ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):=by
 set JB:æ (ℝ×ℝ):=(volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)with Hu;rw[b7 _ _ hf.aestronglyMeasurable,b7 _ _ hf.aestronglyMeasurable];have hint:∫⁻p,‖f p‖ₑ^(2:ℝ)∂é≤2*∫⁻p,‖f p‖ₑ^(2:ℝ)∂JB:=by
  rw[é,lintegral_withDensity_eq_lintegral_mul _ A9.bG (hf.enorm.pow_const _)];rw[←L4 _ (hf.enorm.pow_const _)];refine jx ?_;rw[←Hu];filter_upwards[đ (Õ.prod Õ)]with p hp;have gM:À (1/(Ë 2*(1+p.1*p.2)^2))≤2:=by
   have hx:=hp.1;have hy:=hp.2;have mE:(0.6931471803:ℝ)<Ë 2:=kM;have wv:0<p.1*p.2:=a0 hx.1 hy.1;have h1:(1:ℝ)≤(1+p.1*p.2)^2:=by nlinarith
   have h2:1/(Ë 2*(1+p.1*p.2)^2)≤2:=by rw[bT (by nlinarith)];nlinarith
   calc À (1/(Ë 2*(1+p.1*p.2)^2))≤À 2:=ģ h2
   _=2:=by norm_num
  exact me gM gU
 calc(∫⁻p,‖f p‖ₑ^(2:ℝ)∂é)^(1/2:ℝ)≤(2*∫⁻p,‖f p‖ₑ^(2:ℝ)∂JB)^(1/2:ℝ):=tZ hint (by norm_num)
 _=(2:ℝ≥0∞)^(1/2:ℝ)*(∫⁻p,‖f p‖ₑ^(2:ℝ)∂JB)^(1/2:ℝ):=oV _ _ (by norm_num)
 _≤2*(∫⁻p,‖f p‖ₑ^(2:ℝ)∂JB)^(1/2:ℝ):=by
  refine me ?_ gU;calc(2:ℝ≥0∞)^(1/2:ℝ)≤(2:ℝ≥0∞)^(1:ℝ):=ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  _=2:=ENNReal.rpow_one 2
lemma sJ:∀E:ū (ℝ×ℝ),Í E→∀ε:ℝ,0<ε→∃g∈Ā ℂ n3,Ü (ý E-g) 2 é<À ε:=by
 intro E hE ε d5;obtain⟨g,pV,hg⟩:=ne E hE (ε/4) (by positivity);refine⟨g,pV,?_⟩;have HV:Ç g:=Η cw pV;calc Ü (ý E-g) 2 é≤2*Ü (ý E-g) 2 ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):=p3 _ ((Ŋ hE).sub HV)
 _<2*À (ε/4):=qd (by norm_num) (by norm_num) hg
 _=À (ε/2):=by rw[show(2:ℝ≥0∞)=À 2 by norm_num,←ĕ (by norm_num)];congr 1;ring
 _<À ε:=Ŕ d5|>.mpr (by linarith)
lemma oq{f:à→ℂ}(hf:mi f 2 Ô){ε:ℝ}(d5:0<ε):∃g∈Ā ℂ l_,Ü (f-g) 2 Ô<À ε:=by
 have Of:∀E:ū à,Í E→∀δ:ℝ,0<δ→∃g∈Ā ℂ l_,Ü (ý E-g) 2 Ô<À δ:=by intro E hE δ ts;have h:=iw (μ:=é) (ν:=(volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)) cw gm sJ oH E hE δ ts;rwa[←bi]at h
 exact mn o5 Of hf d5
def yC{R K:ℕ}(U V:Ñ R K):Ñ R K where
 coeff w r s:=U.coeff w r s+V.coeff w r s;aA:=U.aA∪V.aA;coeff_support:=by intro w r s hw;rw[U.coeff_support w r s (fun h=>hw (C_ _ h)),V.coeff_support w r s (fun h=>hw (BS _ h)),dI]
 d4:=by intro w r s h;rw[U.d4 w r s h,V.d4 w r s h,dI]
def vL{R K:ℕ}(c:ℂ)(U:Ñ R K):Ñ R K where
 coeff w r s:=c*U.coeff w r s;aA:=U.aA;coeff_support:=by intro w r s hw;rw[U.coeff_support w r s hw,mul_zero]
 d4:=by intro w r s h;rw[U.d4 w r s h,mul_zero]
@[simp]lemma vM{R K:ℕ}(U V:Ñ R K)(w:Ľ (2*R)→ℕ)(r s:ℤ):(yC U V).coeff w r s=U.coeff w r s+V.coeff w r s:=rfl
@[simp]lemma uP{R K:ℕ}(c:ℂ)(U:Ñ R K)(w:Ľ (2*R)→ℕ)(r s:ℤ):(vL c U).coeff w r s=c*U.coeff w r s:=rfl
end A4
namespace B4
lemma sM(a:ℕ):(bK a).transpose=bK a:=by ext i j;fin_cases i<;>fin_cases j<;>simp[bK]
def bw(a:ℕ→ℕ):ℕ→Matrix (Ľ 2) (Ľ 2) ℤ|0=>1|m+1=>bw a m*bK (a (m+1))
lemma nz(a:ℕ→ℕ)(m:ℕ):(ca a m).transpose=bw a m:=by induction m with|zero=>simp[ca,bw]|succ m ih=>simp only[ca,bw,Matrix.transpose_mul,ih,sM]
lemma oC(a:ℕ)(v:Ľ 2→ℤ):bo (bK a) v=![v 1,v 0-(a:ℤ)*v 1]:=by
 funext i;have hi:bo (bK a) v i=∑j,bK a i j*v j:=by simp[bo,dotProduct]
 rw[hi,Fin.sum_univ_two];fin_cases i;·simp[bK]
 ·simp[bK];ring
lemma σ(m:ℕ)(p:ℝ×ℝ):(Ò^[m] p).1=È p.1 m:=by induction m generalizing p with|zero=>simp|succ m ih=>rw[Ġ,ih,Ò];simp[È,Ġ]
lemma iV(m:ℕ)(z:à):(ϛ^[m] z).1=Ò^[m] z.1:=by induction m generalizing z with|zero=>simp|succ m ih=>rw[Ġ,ih,ϛ,Ġ]
lemma nw(m:ℕ)(z:à):(bO^[m] z).1=ak^[m] z.1:=by induction m generalizing z with|zero=>simp|succ m ih=>rw[Ġ,ih,bO,Ġ]
lemma vm(m:ℕ)(z:à):Ú (ϛ^[m] z).1.1 0=Ú z.1.1 m:=by rw[iV,σ];simp[Ú,È]
lemma ug(z:à)(k:Ľ 2→ℤ):è ((k 0:ℝ)*(ϛ z).2.1+(k 1:ℝ)*(ϛ z).2.2)=è (((bo (bK (Ú z.1.1 0)) k) 0:ℝ)*z.2.1+((bo (bK (Ú z.1.1 0)) k) 1:ℝ)*z.2.2):=by
 rw[oC];simp only[ϛ,mP,oa];have Kp:∀t:ℝ,ç t=t-(⌊t⌋:ℝ):=fun _=>rfl;have se:(k 0:ℝ)*z.2.2+(k 1:ℝ)*ç (z.2.1-((Ú z.1.1 0:ℕ):ℝ)*z.2.2)=((k 1:ℤ):ℝ)*z.2.1+((k 0-(Ú z.1.1 0:ℤ)*k 1:ℤ):ℝ)*z.2.2+((-(k 1*⌊z.2.1-((Ú z.1.1 0:ℕ):ℝ)*z.2.2⌋):ℤ):ℝ):=by rw[Kp];push_cast;ring
 rw[se,g0]
lemma qi(m:ℕ)(z:à)(k:Ľ 2→ℤ):è ((k 0:ℝ)*(ϛ^[m] z).2.1+(k 1:ℝ)*(ϛ^[m] z).2.2)=è (((bo (bw (fun i=>Ú z.1.1 (i-1)) m) k) 0:ℝ)*z.2.1+((bo (bw (fun i=>Ú z.1.1 (i-1)) m) k) 1:ℝ)*z.2.2):=by
 induction m generalizing k with
 |zero=>simp[bw]
 |succ m ih=>
  rw[ü,ug,vm,ih];have aI:bw (fun i=>Ú z.1.1 (i-1)) (m+1)=bw (fun i=>Ú z.1.1 (i-1)) m*bK (Ú z.1.1 m):=by simp[bw]
  rw[aI,←Dn]
lemma rf(m:ℕ)(z:à)(k:Ľ 2→ℤ):è ((k 0:ℝ)*(ϛ^[m] z).2.1+(k 1:ℝ)*(ϛ^[m] z).2.2)=è (((bo (ca (fun i=>Ú z.1.1 (i-1)) m).transpose k) 0:ℝ)*z.2.1+((bo (ca (fun i=>Ú z.1.1 (i-1)) m).transpose k) 1:ℝ)*z.2.2):=by rw[nz];exact qi m z k
def kN(a:ℕ→ℕ)(m:ℕ)(l:Ľ 2→ℤ):ℕ→ℤ|0=>l 0|1=>l 1|i+2=>kN a m l i-(a (m-i):ℤ)*kN a m l (i+1)
lemma u4(a:ℕ→ℕ)(m:ℕ)(l:Ľ 2→ℤ):kN a m l 0=l 0:=by simp[kN]
lemma wF(a:ℕ→ℕ)(m:ℕ)(l:Ľ 2→ℤ):kN a m l 1=l 1:=by simp[kN]
lemma uO(a:ℕ→ℕ)(m:ℕ)(l:Ľ 2→ℤ)(i:ℕ):kN a m l (i+2)=kN a m l i-(a (m-i):ℤ)*kN a m l (i+1):=by simp[kN]
lemma rF(a:ℕ→ℕ)(m:ℕ)(l:Ľ 2→ℤ):∀j,j≤ m→bo (bw a m) l=bo (bw a (m-j)) ![kN a m l j,kN a m l (j+1)]:=by
 intro j;induction j with
 |zero=>intro _;simp only[Nat.sub_zero];congr 1;funext i;fin_cases i<;>simp[u4,wF]
 |succ j ih=>
  intro hj;rw[ih (yg hj)];have YN:m-j=(m-(j+1))+1:=by omega
  have kz:m-(j+1)+1=m-j:=by omega
  rw[YN];simp only[bw];rw[←Dn,kz];congr 1;rw[oC];funext i;fin_cases i<;>simp[uO]
lemma wd(a:ℕ→ℕ)(m:ℕ)(l:Ľ 2→ℤ):bo (bw a m) l=![kN a m l m,kN a m l (m+1)]:=by have h:=rF a m l m gU;simpa[bw]using h
lemma vN(k l:Ľ 2→ℤ)(YX:k≠0∨l≠0):∃M:ℕ,∀(m:ℕ),M≤ m→∀a:ℕ→ℕ,(∀i,1≤a i)→k+(ca a m).transpose.mulVec l≠0:=by
 rcases z6 l 0 with rfl|hl;·refine⟨0,fun m _ a _=>?_⟩;rw[Fu,dI];exact YX.resolve_right fun h=>h rfl
 obtain⟨C,_hC,xX⟩:=mA;set K:ℝ:=max (max |(k 0:ℝ)| |(k 1:ℝ)|) (max |(l 0:ℝ)| |(l 1:ℝ)|)with hK;refine⟨⌈C*Ë (2*K)⌉₊+1,?_⟩;intro m hm a ha Cm;have h1:bo (ca a m).transpose l=-k:=by funext i;have h:=rU Cm i;simp only[eu,so]at h;simp only[Pi.neg_apply];omega
 have h2:![kN a m l m,kN a m l (m+1)]=-k:=by rw[←wd a m l,←nz];exact h1
 have SO:kN a m l m=-k 0:=by have:=rU h2 0;simpa using this
 have TQ:kN a m l (m+1)=-k 1:=by have:=rU h2 1;simpa using this
 obtain⟨z,vZ⟩:∃z:ℕ→ℤ,∀i,z i=(-1:ℤ)^i*kN a m l i:=⟨_,fun _=>rfl⟩;obtain⟨a',Iq⟩:∃a':ℕ→ℕ,∀i,a' i=a (m+1-i):=⟨_,fun _=>rfl⟩;have hA:∀i,1≤a' i:=by intro i;rw[Iq];exact ha _
 have xZ:∀(i:ℕ)(t:ℤ),|(((-1:ℤ)^i*t:ℤ):ℝ)|=|((t:ℤ):ℝ)|:=by intro i t;push_cast;rw[Ϗ,Pe,sZ,abs_one,I2,bY]
 have MO:∀i< m,z (i+2)=(a' (i+1):ℤ)*z (i+1)+z i:=by
  intro i _;rw[vZ,vZ,vZ,Iq,uO];have kz:m+1-(i+1)=m-i:=by omega
  rw[kz];ring
 have S1:l 0≠0∨l 1≠0:=by by_contra nY;push_neg at nY;refine hl (funext fun i=>?_);fin_cases i<;>simp[nY.1,nY.2]
 have Up:∃i≤ m+1,z i≠0:=by
  rcases S1 with h|h;·exact⟨0,by omega,by rw[vZ,u4];simpa using h⟩
  ·exact⟨1,by omega,by rw[vZ,wF];simpa using h⟩
 have b0:|((z 0:ℤ):ℝ)|≤K:=by rw[vZ,u4,xZ,hK];exact OC (cR _ _)
 have b1:|((z 1:ℤ):ℝ)|≤K:=by rw[vZ,wF,xZ,hK];exact OC (du _ _)
 have bm:|((z m:ℤ):ℝ)|≤K:=by rw[vZ,SO,xZ,hK];push_cast;rw[sZ];exact Pc (cR _ _)
 have bm1:|((z (m+1):ℤ):ℝ)|≤K:=by rw[vZ,TQ,xZ,hK];push_cast;rw[sZ];exact Pc (du _ _)
 have nX:(m:ℝ)≤C*Ë (2*K):=xX m a' z K hA Up MO b0 b1 bm bm1;have Rm:(m:ℝ)≤(⌈C*Ë (2*K)⌉₊:ℝ):=nX.trans (Nat.le_ceil _);have:m≤⌈C*Ë (2*K)⌉₊:=by exact_mod_cast Rm
 omega
lemma Ζ:ś Ò é é:=B3.Ζ
lemma mT(a:ℕ):ś (fun q:ℝ×ℝ=>(q.2,ç (q.1-(a:ℝ)*q.2))) (volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)) (volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):=by
 rw[A9.Ũ];set μ:=(volume:æ ℝ).restrict (Â (0:ℝ) 1)with Jd;have G5:ś (Prod.swap:ℝ×ℝ→ℝ×ℝ) (μ.prod μ) (μ.prod μ):=dX;have G_:ś (fun p:ℝ×ℝ=>(id p.1,ç (p.2-(a:ℝ)*p.1))) (μ.prod μ) (μ.prod μ):=by
  refine(xj μ).skew_product (g:=fun s r:ℝ=>ç (r-(a:ℝ)*s)) ?_ ?_;·exact(Ö.sub (ß.const_mul _)).fract
  ·filter_upwards with s;exact A9.po ((a:ℝ)*s)
 exact G_.comp G5
lemma dz:ś ak é é:=B3.dz
lemma aV:ś ϛ Ô Ô:=by
 rw[bi];have HV:Ç (Fv (fun(p:ℝ×ℝ)(q:ℝ×ℝ)=>(q.2,ç (q.1-(Ú p.1 0:ℝ)*q.2)))):=by refine Ĥ (Ö.comp Ö) ?_;exact((ß.comp Ö).sub (((ϯ 0).comp (ß.comp ß)).mul (Ö.comp Ö))).fract
 have hg:∀ᵐp∂é,dS (fun q:ℝ×ℝ=>(q.2,ç (q.1-(Ú p.1 0:ℝ)*q.2))) ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1))=(volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1):=Ê (fun p=>(mT (Ú p.1 0)).map_eq);exact Ζ.skew_product HV hg
section
open A4
def cl(D:ū (ℝ×ℝ))(r s:ℤ):à→ℂ:=fun z=>ý D z.1*è ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2)
lemma iS{X:Type*}(D:ū X)(x:X):‖ý D x‖≤1:=by by_cases h:x∈D<;>simp[ý,ą,h]
lemma tq{X:Type*}(D:ū X)(x:X):ý D x=((D.indicator (fun _=>(1:ℝ)) x:ℝ):ℂ):=by by_cases h:x∈D<;>simp[ý,ą,h]
lemma ma{X:Type*}[ļ X](μ:æ X){D:ū X}(hD:Í D):∫x,ý D x∂μ=((μ.real D:ℝ):ℂ):=by rw[ý,ű (1:ℂ) hD,ws,ώ]
lemma mZ(D:ū (ℝ×ℝ))(r s:ℤ)(z:à):‖cl D r s z‖≤1:=by simp only[cl,br,A1.cS,ώ];exact iS D z.1
lemma j2{D:ū (ℝ×ℝ)}(hD:Í D)(r s:ℤ):Ç (cl D r s):=by refine((Ŋ hD).comp ß).mul ?_;exact A1.Ť.measurable.comp (((ß.comp Ö).const_mul _).add ((Ö.comp Ö).const_mul _))
lemma rp{g:à→ℂ}(hg:g∈l_):∃(D:ū (ℝ×ℝ))(r s:ℤ),Í D∧g=cl D r s:=by
 obtain⟨k4,Ao,m9,An,rfl⟩:=hg;obtain⟨i₁,QL,i₂,QJ,rfl⟩:=Ao;obtain⟨c₁,Rj,c₂,Ri,rfl⟩:=An;obtain⟨dF,w₁,rfl⟩:=QL;obtain⟨eF,w₂,rfl⟩:=QJ;obtain⟨r,rfl⟩:=Rj;obtain⟨s,rfl⟩:=Ri;refine⟨A2.cylinder dF w₁×ˢA2.cylinder eF w₂,r,s,(dA dF w₁).prod (dA eF w₂),?_⟩;funext z;simp only[cl];rw[C1.l8];have zT:ý (A2.cylinder dF w₁) z.1.1*ý (A2.cylinder eF w₂) z.1.2=ý (A2.cylinder dF w₁×ˢA2.cylinder eF w₂) z.1:=by by_cases h1:z.1.1∈A2.cylinder dF w₁<;>by_cases h2:z.1.2∈A2.cylinder eF w₂<;>simp[ý,ą,h1,h2,l0]
 rw[←zT]
lemma an{r s:ℤ}:(![r,s]:Ľ 2→ℤ)=0↔r=0∧s=0:=by
 constructor;·intro h;exact⟨by simpa using rU h 0,by simpa using rU h 1⟩
 ·rintro⟨rfl,rfl⟩;funext i;fin_cases i<;>rfl
lemma u7{u:Ľ 2→ℤ}(hu:u≠0):(u 0,u 1)≠(0,0):=by
 intro h;apply hu;funext i;fin_cases i;·simpa using a8 fj h
 ·simpa using a8 Fp h
lemma kY(u:Ľ 2→ℤ):(∫q in Â (0:ℝ) 1×ˢÂ (0:ℝ) 1,è ((u 0:ℝ)*q.1+(u 1:ℝ)*q.2))=if u=0 then 1 else 0:=by
 by_cases hu:u=0;·subst hu;simp only[so,r5,zero_mul,dI,io,dH];simp
 ·rw[a7 hu];exact C1.fh (u7 hu)
lemma wL(n8 n7:ū (ℝ×ℝ))(be s₁ a2 s₂:ℤ)(m:ℕ)(z:à):cl n8 be s₁ z*cl n7 a2 s₂ (ϛ^[m] z)=(ý n8 z.1*ý n7 (Ò^[m] z.1))*è ((((![be,s₁]+(ca (fun i=>Ú z.1.1 (i-1)) m).transpose.mulVec ![a2,s₂]) 0:ℤ):ℝ)*z.2.1+(((![be,s₁]+(ca (fun i=>Ú z.1.1 (i-1)) m).transpose.mulVec ![a2,s₂]) 1:ℤ):ℝ)*z.2.2):=by
 have Wn:=rf m z ![a2,s₂];simp only[mP,oa,GF]at Wn;have M_:è ((be:ℝ)*z.2.1+(s₁:ℝ)*z.2.2)*è ((((ca (fun i=>Ú z.1.1 (i-1)) m).transpose.mulVec ![a2,s₂]) 0:ℝ)*z.2.1+(((ca (fun i=>Ú z.1.1 (i-1)) m).transpose.mulVec ![a2,s₂]) 1:ℝ)*z.2.2)=è ((((![be,s₁]+(ca (fun i=>Ú z.1.1 (i-1)) m).transpose.mulVec ![a2,s₂]) 0:ℤ):ℝ)*z.2.1+(((![be,s₁]+(ca (fun i=>Ú z.1.1 (i-1)) m).transpose.mulVec ![a2,s₂]) 1:ℤ):ℝ)*z.2.2):=by rw[←C1.l8];congr 1;simp only[eu,mP,oa];push_cast;ring
 simp only[cl,iV,Wn];rw[mul_mul_mul_comm,M_]
lemma sc{n8 n7:ū (ℝ×ℝ)}(uV:Í n8)(uU:Í n7)(be s₁ a2 s₂:ℤ)(m:ℕ):∫z,cl n8 be s₁ z*cl n7 a2 s₂ (ϛ^[m] z)∂Ô=∫p,(ý n8 p*ý n7 (Ò^[m] p))*(if ![be,s₁]+(ca (fun i=>Ú p.1 (i-1)) m).transpose.mulVec ![a2,s₂]=0 then 1 else 0)∂é:=by
 have hint:Ĕ (fun z:à=>cl n8 be s₁ z*cl n7 a2 s₂ (ϛ^[m] z)) Ô:=by refine(ź (1:ℝ)).mono' ((j2 uV be s₁).mul ((j2 uU a2 s₂).comp (aV.measurable.iterate m))).aestronglyMeasurable (Ê fun z=>?_);rw[br];exact lA (mZ _ _ _ _) (ĭ _) (mZ _ _ _ _)
 rw[funext (wL n8 n7 be s₁ a2 s₂ m)]at hint⊢;rw[bi]at hint⊢;rw[vE _ hint];refine Ĩ (Ê fun p=>?_);dsimp only;rw[Ĝ];congr 1;exact kY _
lemma iT{D:ū (ℝ×ℝ)}(hD:Í D)(r s:ℤ):∫z,cl D r s z∂Ô=((é.real D:ℝ):ℂ)*(if r=0∧s=0 then 1 else 0):=by have ap:=kd (μ:=é) (ν:=(volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)) (f:=ý D) (g:=fun q:ℝ×ℝ=>è ((r:ℝ)*q.1+(s:ℝ)*q.2));rw[bi];rw[show(fun z:à=>cl D r s z)=fun z:(ℝ×ℝ)×ℝ×ℝ=>ý D z.1*(fun q:ℝ×ℝ=>è ((r:ℝ)*q.1+(s:ℝ)*q.2)) z.2 from rfl];rw[ap,ma é hD];congr 1;have hv:=kY ![r,s];simp only[mP,oa,GF]at hv;rw[hv];simp[an]
def ee(f g:à→ℂ):Prop:=ë (fun m:ℕ=>∫z,f z*g (ϛ^[m] z)∂Ô) ĸ (𝓝 ((∫z,f z∂Ô)*∫z,g z∂Ô))
lemma yI{n8 n7:ū (ℝ×ℝ)}(uV:Í n8)(uU:Í n7)(be s₁ a2 s₂:ℤ):ee (cl n8 be s₁) (cl n7 a2 s₂):=by
 by_cases fL:be=0∧s₁=0∧a2=0∧s₂=0
 ·obtain⟨h1,h2,h3,h4⟩:=fL;subst h1;subst h2;subst h3;subst h4;have hv:(![(0:ℤ),0]:Ľ 2→ℤ)=0:=an.mpr ⟨rfl,rfl⟩;have AQ:∀m:ℕ,∫z,cl n8 0 0 z*cl n7 0 0 (ϛ^[m] z)∂Ô=((é.real (n8∩Ò^[m]⁻¹' n7):ℝ):ℂ):=by intro m;rw[sc uV uU 0 0 0 0 m];rw[show(fun p:ℝ×ℝ=>(ý n8 p*ý n7 (Ò^[m] p))*(if ![(0:ℤ),0]+(ca (fun i=>Ú p.1 (i-1)) m).transpose.mulVec ![(0:ℤ),0]=0 then(1:ℂ)else 0))=fun p:ℝ×ℝ=>(((n8.indicator (fun _=>(1:ℝ)) p*n7.indicator (fun _=>(1:ℝ)) (Ò^[m] p):ℝ)):ℂ)by funext p;rw[dH (by rw[hv,Fu,dI]),ώ,tq,tq,EK]];rw[mg,←B6.ox n8 n7 uV uU m]
  have Nh:ë (fun m=>((é.real (n8∩Ò^[m]⁻¹' n7):ℝ):ℂ)) ĸ (𝓝 ((é.real n8*é.real n7:ℝ):ℂ)):=(eL.tendsto _).comp (B6.qr n8 n7 uV uU);unfold ee;rw[iT uV 0 0,iT uU 0 0,dH ⟨rfl,rfl⟩,ώ,ώ,show((é.real n8:ℝ):ℂ)*((é.real n7:ℝ):ℂ)=((é.real n8*é.real n7:ℝ):ℂ)by push_cast;ring];exact Tendsto.congr (fun m=>(AQ m).symm) Nh
 ·have WP:(![be,s₁]:Ľ 2→ℤ)≠0∨(![a2,s₂]:Ľ 2→ℤ)≠0:=by by_contra nY;push_neg at nY;exact fL ⟨(an.mp nY.1).1,(an.mp nY.1).2,(an.mp nY.2).1,(an.mp nY.2).2⟩
  obtain⟨p',CH⟩:=vN ![be,s₁] ![a2,s₂] WP;have Lt:(fun m:ℕ=>∫z,cl n8 be s₁ z*cl n7 a2 s₂ (ϛ^[m] z)∂Ô)=ᶠ[ĸ]fun _=>(0:ℂ):=by filter_upwards[qg p']with m hm;rw[sc uV uU be s₁ a2 s₂ m];refine integral_eq_zero_of_ae ?_;filter_upwards[B6.pY]with p hp;rw[a7 (CH m hm (fun i=>Ú p.1 (i-1)) (fun i=>Ŭ hp.1 hp.2.2 (i-1))),mul_zero];rfl
  have FG:(∫z,cl n8 be s₁ z∂Ô)*∫z,cl n7 a2 s₂ z∂Ô=0:=by
   rcases WP with hk|hl;·rw[iT uV be s₁,a7 (fun hc=>hk (an.mpr hc)),mul_zero,zero_mul]
   ·rw[iT uU a2 s₂,a7 (fun hc=>hl (an.mpr hc)),mul_zero,mul_zero]
  unfold ee;rw[FG];exact Tendsto.congr' Lt.symm fc
structure n5(f:à→ℂ):Prop where
 vc:Ç f
 KY:∃C:ℝ,∀z,‖f z‖≤C
lemma nq{f:à→ℂ}(hf:f∈l_):n5 f:=by obtain⟨D,r,s,hD,rfl⟩:=rp hf;exact⟨j2 hD r s,1,mZ D r s⟩
lemma cu{f:à→ℂ}(hf:f∈Ā ℂ l_):n5 f:=by induction hf using bc with|mem g hg=>exact nq hg|zero=>exact⟨Ù,0,fun z=>by simp⟩|add nb uF _ _ dr fk=>obtain⟨CT,Av⟩:=dr.KY;obtain⟨CS,CI⟩:=fk.KY;exact⟨dr.vc.add fk.vc,CT+CS,fun z=>(pd _ _).trans (ο (Av z) (CI z))⟩|smul c nb _ h=>obtain⟨C,hC⟩:=h.KY;refine⟨h.vc.const_smul c,‖c‖*C,fun z=>?_⟩;rw[sp,norm_smul];exact Î (hC z) (ĭ c)
lemma n5.integrable{f:à→ℂ}(hf:n5 f):Ĕ f Ô:=by obtain⟨C,hC⟩:=hf.KY;exact(ź C).mono' hf.vc.aestronglyMeasurable (Ê hC)
lemma ϡ{f g:à→ℂ}(hf:n5 f)(hg:n5 g)(m:ℕ):Ĕ (fun z=>f z*g (ϛ^[m] z)) Ô:=by obtain⟨CT,Av⟩:=hf.KY;obtain⟨CS,CI⟩:=hg.KY;refine(ź (CT*CS)).mono' (hf.vc.mul (hg.vc.comp (aV.measurable.iterate m))).aestronglyMeasurable (Ê fun z=>?_);rw[br];exact ό (Av z) (CI _) (ĭ _) ((ĭ _).trans (Av z))
lemma wj(f:à→ℂ):ee f 0:=by unfold ee;simp only[so,mul_zero,XE];exact fc
lemma w_(g:à→ℂ):ee 0 g:=by unfold ee;simp only[so,zero_mul,XE];exact fc
lemma xb{f k4 m9:à→ℂ}(hf:n5 f)(Ao:n5 k4)(An:n5 m9)(dr:ee f k4)(fk:ee f m9):ee f (k4+m9):=by
 unfold ee at dr fk⊢;have AQ:∀m:ℕ,∫z,f z*(k4+m9) (ϛ^[m] z)∂Ô=(∫z,f z*k4 (ϛ^[m] z)∂Ô)+∫z,f z*m9 (ϛ^[m] z)∂Ô:=by intro m;rw[←q3 (ϡ hf Ao m) (ϡ hf An m)];refine Ĩ (Ê fun z=>?_);simp only[eu];ring
 have ry:(∫z,f z∂Ô)*∫z,(k4+m9) z∂Ô=(∫z,f z∂Ô)*∫z,k4 z∂Ô+(∫z,f z∂Ô)*∫z,m9 z∂Ô:=by simp only[eu];rw[q3 Ao.integrable An.integrable];ring
 rw[ry];exact Tendsto.congr (fun m=>(AQ m).symm) (dr.add fk)
lemma x7{nb uF g:à→ℂ}(E7:n5 nb)(E6:n5 uF)(hg:n5 g)(dr:ee nb g)(fk:ee uF g):ee (nb+uF) g:=by
 unfold ee at dr fk⊢;have AQ:∀m:ℕ,∫z,(nb+uF) z*g (ϛ^[m] z)∂Ô=(∫z,nb z*g (ϛ^[m] z)∂Ô)+∫z,uF z*g (ϛ^[m] z)∂Ô:=by intro m;rw[←q3 (ϡ E7 hg m) (ϡ E6 hg m)];refine Ĩ (Ê fun z=>?_);simp only[eu];ring
 have ry:(∫z,(nb+uF) z∂Ô)*∫z,g z∂Ô=(∫z,nb z∂Ô)*∫z,g z∂Ô+(∫z,uF z∂Ô)*∫z,g z∂Ô:=by simp only[eu];rw[q3 E7.integrable E6.integrable];ring
 rw[ry];exact Tendsto.congr (fun m=>(AQ m).symm) (dr.add fk)
lemma wk{f g:à→ℂ}(c:ℂ)(h:ee f g):ee f (c•g):=by
 unfold ee at h⊢;have AQ:∀m:ℕ,∫z,f z*(c•g) (ϛ^[m] z)∂Ô=c*∫z,f z*g (ϛ^[m] z)∂Ô:=by intro m;rw[←Ĝ];refine Ĩ (Ê fun z=>?_);simp only[sp,fC];ring
 have ry:(∫z,f z∂Ô)*∫z,(c•g) z∂Ô=c*((∫z,f z∂Ô)*∫z,g z∂Ô):=by simp only[sp];rw[XF,fC];ring
 rw[ry];exact Tendsto.congr (fun m=>(AQ m).symm) (h.const_mul c)
lemma xa{f g:à→ℂ}(c:ℂ)(h:ee f g):ee (c•f) g:=by
 unfold ee at h⊢;have AQ:∀m:ℕ,∫z,(c•f) z*g (ϛ^[m] z)∂Ô=c*∫z,f z*g (ϛ^[m] z)∂Ô:=by intro m;rw[←Ĝ];refine Ĩ (Ê fun z=>?_);simp only[sp,fC];ring
 have ry:(∫z,(c•f) z∂Ô)*∫z,g z∂Ô=c*((∫z,f z∂Ô)*∫z,g z∂Ô):=by simp only[sp];rw[XF,fC];ring
 rw[ry];exact Tendsto.congr (fun m=>(AQ m).symm) (h.const_mul c)
lemma zX{f g:à→ℂ}(hf:f∈l_)(hg:g∈l_):ee f g:=by obtain⟨n8,be,s₁,uV,rfl⟩:=rp hf;obtain⟨n7,a2,s₂,uU,rfl⟩:=rp hg;exact yI uV uU be s₁ a2 s₂
lemma BX{f g:à→ℂ}(hf:f∈Ā ℂ l_)(hg:g∈Ā ℂ l_):ee f g:=by
 induction hf using bc with
 |mem f₀ hf₀=>
  induction hg using bc with
  |mem g₀ hg₀=>exact zX hf₀ hg₀
  |zero=>exact wj _
  |add k4 m9 Ao An dr fk=>exact xb (nq hf₀) (cu Ao) (cu An) dr fk
  |smul c k4 _ h=>exact wk c h
 |zero=>exact w_ _
 |add nb uF E7 E6 dr fk=>exact x7 (cu E7) (cu E6) (cu hg) dr fk
 |smul c nb _ h=>exact xa c h
lemma ou(h:à→ℝ)(hm:Ç h)(m:ℕ):∫z,h (ϛ^[m] z)∂Ô=∫z,h z∂Ô:=by
 have Jf:ś (ϛ^[m]) Ô Ô:=aV.iterate m;calc∫z,h (ϛ^[m] z)∂Ô=∫y,h y∂(Ô.map (ϛ^[m])):=(cE Jf.measurable.aemeasurable hm.aestronglyMeasurable).symm
 _=∫z,h z∂Ô:=by rw[Jf.map_eq]
lemma kZ{u:à→ℂ}(hu:Ç u){ε:ℝ}(d5:0<ε)(h2:Ü u 2 Ô<À ε):∫z,‖u z‖∂Ô≤ε:=by
 have h1:Ü u 1 Ô≤Ü u 2 Ô:=zC (by norm_num) hu.aestronglyMeasurable;have v4:∫z,‖u z‖∂Ô=(Ü u 1 Ô).toReal:=by rw[BA];exact integral_norm_eq_lintegral_enorm hu.aestronglyMeasurable
 rw[v4];exact Ϧ d5.le (h1.trans h2.le)
lemma wh{nb uF g:à→ℂ}(dr:n5 nb)(fk:n5 uF)(hg:n5 g)(Zc:∀z,‖g z‖≤1)(m:ℕ):‖(∫z,nb z*g (ϛ^[m] z)∂Ô)-∫z,uF z*g (ϛ^[m] z)∂Ô‖≤∫z,‖(nb-uF) z‖∂Ô:=by rw[←ar (ϡ dr hg m) (ϡ fk hg m)];refine(dn _).trans ?_;refine oY ((ϡ dr hg m).sub (ϡ fk hg m)).norm (dr.integrable.sub fk.integrable).norm fun z=>?_;rw[show nb z*g (ϛ^[m] z)-uF z*g (ϛ^[m] z)=(nb z-uF z)*g (ϛ^[m] z)by ring,br,et];exact I3 (ĭ _) (Zc _)
lemma vo{f k4 m9:à→ℂ}(hf:n5 f){Cf:ℝ}(UR:∀z,‖f z‖≤Cf)(dr:n5 k4)(fk:n5 m9)(m:ℕ):‖(∫z,f z*k4 (ϛ^[m] z)∂Ô)-∫z,f z*m9 (ϛ^[m] z)∂Ô‖≤Cf*∫z,‖(k4-m9) z‖∂Ô:=by
 have Ra:Ĕ (fun z=>‖(k4-m9) (ϛ^[m] z)‖) Ô:=by obtain⟨CT,Av⟩:=dr.KY;obtain⟨CS,CI⟩:=fk.KY;refine(ź (CT+CS)).mono' (((dr.vc.sub fk.vc).norm).comp (aV.measurable.iterate m)).aestronglyMeasurable (Ê fun z=>?_);rw[í,Ć (ĭ _),et];exact(BH _ _).trans (ο (Av _) (CI _))
 rw[←ar (ϡ hf dr m) (ϡ hf fk m)];refine(dn _).trans ?_;have tD:∫z,‖(k4-m9) (ϛ^[m] z)‖∂Ô=∫z,‖(k4-m9) z‖∂Ô:=ou _ ((dr.vc.sub fk.vc).norm) m;calc∫z,‖f z*k4 (ϛ^[m] z)-f z*m9 (ϛ^[m] z)‖∂Ô≤∫z,Cf*‖(k4-m9) (ϛ^[m] z)‖∂Ô:=by refine oY ((ϡ hf dr m).sub (ϡ hf fk m)).norm (Ra.const_mul Cf) fun z=>?_;rw[show f z*k4 (ϛ^[m] z)-f z*m9 (ϛ^[m] z)=f z*((k4-m9) (ϛ^[m] z))by rw[et];ring,br];exact ę (UR z) (ĭ _)
 _=Cf*∫z,‖(k4-m9) (ϛ^[m] z)‖∂Ô:=Ĝ _ _
 _=Cf*∫z,‖(k4-m9) z‖∂Ô:=by rw[tD]
lemma mv{f g:à→ℂ}(hf:n5 f)(hg:n5 g):‖(∫z,f z∂Ô)-∫z,g z∂Ô‖≤∫z,‖(f-g) z‖∂Ô:=by rw[←ar hf.integrable hg.integrable];exact dn _
lemma mw{h:à→ℂ}(hb:∀z,‖h z‖≤1):‖∫z,h z∂Ô‖≤1:=by have:=ϗ (μ:=Ô) (C:=1) (Ê hb);simpa using this
lemma wi{A B:ū à}(hA:Í A)(hB:Í B)(m:ℕ):((Ô.real (A∩ϛ^[m]⁻¹' B):ℝ):ℂ)=∫z,ý A z*ý B (ϛ^[m] z)∂Ô:=by have mD:Í (A∩ϛ^[m]⁻¹' B):=hA.inter ((aV.measurable.iterate m) hB);rw[←ma Ô mD];refine Ĩ (Ê fun z=>?_);by_cases h1:z∈A<;>by_cases h2:ϛ^[m] z∈B<;>simp[ý,ą,h1,h2,Ő,ř]
end
lemma m6(A B:ū à)(hA:Í A)(hB:Í B):ë (fun m:ℕ=>Ô.real (A∩ϛ^[m]⁻¹' B)) ĸ (𝓝 (Ô.real A*Ô.real B)):=by
 classical
  rw[c4];intro ε d5;set η:ℝ:=min ε 1/8 with jh;have o_:0<η:=qZ (V_ d5 ab) (by norm_num);have XY:η≤1/8:=by rw[jh];have:=qX ε 1;linarith
  have XX:8*η≤ε:=by rw[jh];have:=sT ε 1;linarith
  have MH:n5 (A4.ý A):=⟨A4.Ŋ hA,1,iS A⟩;have JW:n5 (A4.ý B):=⟨A4.Ŋ hB,1,iS B⟩;have RQ:mi (A4.ý A) 2 Ô:=Jt 2 hA (1:ℂ) (Or.inr (ŏ _ _));have RP:mi (A4.ý B) 2 Ô:=Jt 2 hB (1:ℂ) (Or.inr (ŏ _ _));obtain⟨f',E_,H3⟩:=A4.oq RQ o_;have PX:n5 f':=cu E_;obtain⟨C₀,Sd⟩:=PX.KY;set Cf:ℝ:=max C₀ 1 with VU;have Se:(1:ℝ)≤Cf:=du _ _;have Sg:(0:ℝ)<Cf:=Ł ab Se;have VV:∀z,‖f' z‖≤Cf:=fun z=>(Sd z).trans (cR _ _);have K_:0<η/Cf:=qZ o_ Sg;obtain⟨g',E5,HW⟩:=A4.oq RP K_;have OW:n5 g':=cu E5;have RU:∫z,‖(A4.ý A-f') z‖∂Ô≤η:=kZ (MH.vc.sub PX.vc) o_ H3;have RT:∫z,‖(A4.ý B-g') z‖∂Ô≤η/Cf:=kZ (JW.vc.sub OW.vc) K_ HW;obtain⟨N,hN⟩:=c4.mp (BX E_ E5) η o_;refine⟨N,fun m hm=>?_⟩;have hT3:‖(∫z,f' z*g' (ϛ^[m] z)∂Ô)-(∫z,f' z∂Ô)*∫z,g' z∂Ô‖<η:=by have:=hN m hm;rwa[nj]at this
  have hT1:‖(∫z,A4.ý A z*A4.ý B (ϛ^[m] z)∂Ô)-∫z,f' z*A4.ý B (ϛ^[m] z)∂Ô‖≤η:=(wh MH PX JW (iS B) m).trans RU;have hT2:‖(∫z,f' z*A4.ý B (ϛ^[m] z)∂Ô)-∫z,f' z*g' (ϛ^[m] z)∂Ô‖≤η:=by
   refine(vo PX VV JW OW m).trans ?_;calc Cf*∫z,‖(A4.ý B-g') z‖∂Ô≤Cf*(η/Cf):=Î RT Sg.le
   _=η:=by field_simp
  have YT:‖(∫z,A4.ý A z∂Ô)-∫z,f' z∂Ô‖≤η:=(mv MH PX).trans RU;have Lk:‖(∫z,A4.ý B z∂Ô)-∫z,g' z∂Ô‖≤η:=by
   refine(mv JW OW).trans (RT.trans ?_);calc η/Cf≤η/1:=by apply Κ o_.le ab Se
   _=η:=div_one η
  have ZM:‖∫z,A4.ý A z∂Ô‖≤1:=mw (iS A);have ZL:‖∫z,A4.ý B z∂Ô‖≤1:=mw (iS B);have ZJ:‖∫z,g' z∂Ô‖≤1+η:=by
   calc‖∫z,g' z∂Ô‖=‖(∫z,A4.ý B z∂Ô)-((∫z,A4.ý B z∂Ô)-∫z,g' z∂Ô)‖:=by congr 1;ring
   _≤‖∫z,A4.ý B z∂Ô‖+‖(∫z,A4.ý B z∂Ô)-∫z,g' z∂Ô‖:=BH _ _
   _≤1+η:=ο ZL Lk
  have Z1:‖((∫z,f' z∂Ô)*∫z,g' z∂Ô)-(∫z,A4.ý A z∂Ô)*∫z,A4.ý B z∂Ô‖≤η*(1+η)+η:=by
   rw[show((∫z,f' z∂Ô)*∫z,g' z∂Ô)-(∫z,A4.ý A z∂Ô)*∫z,A4.ý B z∂Ô=((∫z,f' z∂Ô)-∫z,A4.ý A z∂Ô)*(∫z,g' z∂Ô)+(∫z,A4.ý A z∂Ô)*((∫z,g' z∂Ô)-∫z,A4.ý B z∂Ô)by ring];refine(pd _ _).trans ?_;rw[br,br];have Um:‖(∫z,f' z∂Ô)-∫z,A4.ý A z∂Ô‖*‖∫z,g' z∂Ô‖≤η*(1+η):=by refine ό ?_ ZJ (ĭ _) o_.le;rw[kI];exact YT
   have Ul:‖∫z,A4.ý A z∂Ô‖*‖(∫z,g' z∂Ô)-∫z,A4.ý B z∂Ô‖≤η:=by
    calc‖∫z,A4.ý A z∂Ô‖*‖(∫z,g' z∂Ô)-∫z,A4.ý B z∂Ô‖≤1*η:=by refine ό ZM ?_ (ĭ _) Ϯ;rw[kI];exact Lk
    _=η:=bY η
   linarith
  have y3:∀a b c d e:ℂ,‖a-e‖≤‖a-b‖+‖b-c‖+‖c-d‖+‖d-e‖:=by
   intro a b c d e;have h1:a-e=(a-b)+(b-c)+(c-d)+(d-e):=by ring
   calc‖a-e‖=‖(a-b)+(b-c)+(c-d)+(d-e)‖:=by rw[←h1]
   _≤‖(a-b)+(b-c)+(c-d)‖+‖d-e‖:=pd _ _
   _≤‖a-b‖+‖b-c‖+‖c-d‖+‖d-e‖:=by have h2:=pd ((a-b)+(b-c)) (c-d);have h3:=pd (a-b) (b-c);linarith
  have jE:‖((Ô.real (A∩ϛ^[m]⁻¹' B):ℝ):ℂ)-((Ô.real A*Ô.real B:ℝ):ℂ)‖<ε:=by
   have hIA:((Ô.real A:ℝ):ℂ)=∫z,A4.ý A z∂Ô:=(ma Ô hA).symm;have hIB:((Ô.real B:ℝ):ℂ)=∫z,A4.ý B z∂Ô:=(ma Ô hB).symm;rw[wi hA hB m,EK,hIA,hIB];have Wo:η*η≤η:=by nlinarith
   calc‖(∫z,A4.ý A z*A4.ý B (ϛ^[m] z)∂Ô)-(∫z,A4.ý A z∂Ô)*∫z,A4.ý B z∂Ô‖≤‖(∫z,A4.ý A z*A4.ý B (ϛ^[m] z)∂Ô)-∫z,f' z*A4.ý B (ϛ^[m] z)∂Ô‖+‖(∫z,f' z*A4.ý B (ϛ^[m] z)∂Ô)-∫z,f' z*g' (ϛ^[m] z)∂Ô‖+‖(∫z,f' z*g' (ϛ^[m] z)∂Ô)-(∫z,f' z∂Ô)*∫z,g' z∂Ô‖+‖((∫z,f' z∂Ô)*∫z,g' z∂Ô)-(∫z,A4.ý A z∂Ô)*∫z,A4.ý B z∂Ô‖:=y3 _ _ _ _ _
   _<ε:=by
    have h4:‖((∫z,f' z∂Ô)*∫z,g' z∂Ô)-(∫z,A4.ý A z∂Ô)*∫z,A4.ý B z∂Ô‖≤2*η+η*η:=by refine Z1.trans (Ew ?_);ring
    linarith
  rw[a1,←í,show Ô.real (A∩ϛ^[m]⁻¹' B)-Ô.real A*Ô.real B=Ô.real (A∩ϛ^[m]⁻¹' B)-(Ô.real A*Ô.real B)from rfl];calc‖Ô.real (A∩ϛ^[m]⁻¹' B)-Ô.real A*Ô.real B‖=‖((Ô.real (A∩ϛ^[m]⁻¹' B):ℝ):ℂ)-((Ô.real A*Ô.real B:ℝ):ℂ)‖:=by rw[←oW,ϔ]
  _<ε:=jE
end B4
def ao:ū (ℝ×ℝ):={p|p.1∈Â (0:ℝ) 1∧p.2∈Â (0:ℝ) 1∧Ð p.1∧Ð p.2}
lemma i6{x:ℝ}(hx:x∈Â (0:ℝ) 1):x⁻¹=(Ú x 0:ℝ)+Þ x:=by
 have h1:(1:ℝ)<x⁻¹:=by rw[rR ab hx.1];simpa using hx.2
 have DZ:(0:ℤ)≤⌊x⁻¹⌋:=jS.mpr (by linarith);have ba:((⌊x⁻¹⌋.toNat:ℕ):ℝ)=((⌊x⁻¹⌋:ℤ):ℝ):=by exact_mod_cast Ϫ DZ
 have hd:Ú x 0=⌊x⁻¹⌋.toNat:=by simp[Ú,È]
 rw[hd,ba];unfold Þ ç;ring
lemma ki{a:ℕ}{u:ℝ}(ha:1≤a)(hu:0<u):((a:ℝ)+u)⁻¹∈Â (0:ℝ) 1:=by
 have W':(1:ℝ)≤(a:ℝ):=by exact_mod_cast ha
 have tw:(1:ℝ)<(a:ℝ)+u:=by linarith
 exact⟨xJ.mpr (by linarith),by rw[inv_lt_one_iff₀];right;exact tw⟩
lemma ol{p:ℝ×ℝ}(hp:p∈ao):Ò p∈ao:=by obtain⟨h1,h2,HP,Jh⟩:=hp;refine⟨cz HP,?_,a5 HP,(Jh.natCast_add _).inv⟩;exact ki (Ŭ h1 HP 0) h2.1
lemma oo{p:ℝ×ℝ}(hp:p∈ao):ak p∈ao:=by obtain⟨h1,h2,HP,Jh⟩:=hp;refine⟨?_,cz Jh,(HP.natCast_add _).inv,a5 Jh⟩;exact ki (Ŭ h2 Jh 0) h1.1
lemma om{p:ℝ×ℝ}(hp:p∈ao)(m:ℕ):Ò^[m] p∈ao:=by induction m with|zero=>simpa using hp|succ m ih=>rw[ü];exact ol ih
lemma d3{p:ℝ×ℝ}(hp:p∈ao)(m:ℕ):ak^[m] p∈ao:=by induction m with|zero=>simpa using hp|succ m ih=>rw[ü];exact oo ih
lemma f0{t:ℤ}(ht:0≤t)(z:à):(Ý t z).1=Ò^[t.toNat] z.1:=by rw[Ý,dH ht];exact B4.iV _ _
lemma fZ{t:ℤ}(ht:t≤0)(z:à):(Ý t z).1=ak^[(-t).toNat] z.1:=by
 rcases Wc ht with h|h;·subst h;simp[Ý]
 ·rw[Ý,a7 (by omega)];exact B4.nw _ _
lemma sH{z:à}(hz:z.1∈ao)(t:ℤ):(Ý t z).1∈ao:=by
 rcases uK 0 t with h|h;·rw[f0 h];exact om hz _
 ·rw[fZ h.le];exact d3 hz _
lemma rE{q:ℝ×ℝ}(hq:q.1∈kL (0:ℝ) 1):Þ (ak q).1=q.1:=by simp only[ak,Þ,gD];rw[uM];exact ck.mpr ⟨hq.1,hq.2⟩
lemma nc{a:ℕ}{x:ℝ}(hx:x∈kL (0:ℝ) 1):⌊(a:ℝ)+x⌋=(a:ℤ):=by
 rw[jT];constructor;·push_cast;linarith[hx.1]
 ·push_cast;linarith[hx.2]
lemma gS{a:ℕ}{x:ℝ}(hx:x∈kL (0:ℝ) 1):Ú (((a:ℝ)+x)⁻¹) 0=a:=by simp only[Ú,oA,gD];rw[nc hx];exact ym a
lemma p0{a:ℕ}{x:ℝ}(hx:x∈kL (0:ℝ) 1):Þ (((a:ℝ)+x)⁻¹)=x:=by simp only[Þ,gD];rw[uM];exact ck.mpr ⟨hx.1,hx.2⟩
lemma ul{p:ℝ×ℝ}(h1:p.1∈kL (0:ℝ) 1)(h2:p.2∈Â (0:ℝ) 1):Ò (ak p)=p:=by obtain⟨x,y⟩:=p;simp only[Ò,ak]at*;rw[p0 h1,gS h1,←i6 h2,gD]
lemma nL{p:ℝ×ℝ}(hp:p∈ao):Ò (ak p)=p:=ul (gE hp.1) hp.2.1
lemma sI{z:à}(hz:z.1∈ao)(t:ℤ):(Ý (t+1) z).1.1=Þ ((Ý t z).1.1):=by
 rcases uK 0 t with h|h
 ·rw[f0 (by omega:(0:ℤ)≤t+1),f0 h];have hn:(t+1).toNat=t.toNat+1:=by omega
  rw[hn,ü];rfl
 ·have JX:t+1≤0:=by omega
  rw[fZ JX,fZ h.le];have hn:(-t).toNat=(-(t+1)).toNat+1:=by omega
  rw[hn,ü];have hq:=d3 hz (-(t+1)).toNat;exact(rE (gE hq.1)).symm
lemma Ϟ(R:ℕ)(z:à){t:ℤ}(h1:-(R:ℤ)≤t)(h2:t≤(R:ℤ)):wX (Ó R z) t=(Ý t z).1.1:=by
 have hc:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1:=⟨by omega,by omega⟩;simp only[wX,bZ hc,Ó];have kz:(((t+(R:ℤ)).toNat:ℕ):ℤ)-(R:ℤ)=t:=by omega
 rw[kz]
lemma ϟ(R:ℕ)(z:à){t:ℤ}(h1:-(R:ℤ)≤t)(h2:t≤(R:ℤ)):wA (Ó R z) t=Ú ((Ý t z).1.1) 0:=by
 have hc:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1:=⟨by omega,by omega⟩;simp only[wA,bZ hc,Ó];have kz:(((t+(R:ℤ)).toNat:ℕ):ℤ)-(R:ℤ)=t:=by omega
 rw[kz]
lemma Ĵ(R:ℕ)(z:à){t:ℤ}(h1:-(R:ℤ)-1≤t)(h2:t≤(R:ℤ)):eM (Ó R z) t=(Ý t z).2.2:=by
 have hc:0≤t+(R:ℤ)+1∧t+(R:ℤ)+1<2*(R:ℤ)+2:=⟨by omega,by omega⟩;simp only[eM,bZ hc,Ó];have kz:(((t+(R:ℤ)+1).toNat:ℕ):ℤ)-(R:ℤ)-1=t:=by omega
 rw[kz]
def bq(R:ℕ)(w:Ì R):Prop:=(∀t:ℤ,-(R:ℤ)≤t→t≤(R:ℤ)→wX w t∈Â (0:ℝ) 1∧Ð (wX w t)∧wA w t=Ú (wX w t) 0)∧(∀t:ℤ,-(R:ℤ)≤t→t+1≤(R:ℤ)→wX w (t+1)=Þ (wX w t))
lemma kP(R:ℕ){z:à}(hz:z.1∈ao):bq R (Ó R z):=by
 constructor;·intro t h1 h2;rw[Ϟ R z h1 h2,ϟ R z h1 h2];obtain⟨hI,-,hi,-⟩:=sH hz t;exact⟨hI,hi,rfl⟩
 ·intro t h1 h2;rw[Ϟ R z (by omega) h2,Ϟ R z h1 (by omega)];exact sI hz t
lemma pO:Í {x:ℝ|Ð x}:=(Ι ((↑):ℚ→ℝ)).measurableSet.compl
lemma mz(R:ℕ):Í {w:Ì R|bq R w}:=by
 have fY:{w:Ì R|bq R w}=(⋂t:ℤ,{w:Ì R|-(R:ℤ)≤t→t≤(R:ℤ)→wX w t∈Â (0:ℝ) 1∧Ð (wX w t)∧wA w t=Ú (wX w t) 0})∩(⋂t:ℤ,{w:Ì R|-(R:ℤ)≤t→t+1≤(R:ℤ)→wX w (t+1)=Þ (wX w t)}):=by ext w;simp only[bq,Ő,ju,č]
 rw[fY];refine ii (ň fun t=>?_) (ň fun t=>?_)
 ·by_cases hc:-(R:ℤ)≤t∧t≤(R:ℤ)
  ·have zP:{w:Ì R|-(R:ℤ)≤t→t≤(R:ℤ)→wX w t∈Â (0:ℝ) 1∧Ð (wX w t)∧wA w t=Ú (wX w t) 0}={w:Ì R|wX w t∈Â (0:ℝ) 1}∩({w:Ì R|Ð (wX w t)}∩{w:Ì R|wA w t=Ú (wX w t) 0}):=by ext w;simp[hc.1,hc.2,and_assoc]
   rw[zP];refine ii ((cK R t) Õ) (ii ((cK R t) pO) ?_);exact am (aO R t) ((A1.Ų 0).comp (cK R t))
  ·have zP:{w:Ì R|-(R:ℤ)≤t→t≤(R:ℤ)→wX w t∈Â (0:ℝ) 1∧Ð (wX w t)∧wA w t=Ú (wX w t) 0}=Ň:=by ext w;simp only[č,jO,Wa];intro ha hb;exact absurd ⟨ha,hb⟩ hc
   rw[zP];exact ŭ
 ·by_cases hc:-(R:ℤ)≤t∧t+1≤(R:ℤ)
  ·have zP:{w:Ì R|-(R:ℤ)≤t→t+1≤(R:ℤ)→wX w (t+1)=Þ (wX w t)}={w:Ì R|wX w (t+1)=Þ (wX w t)}:=by ext w;simp[hc.1,hc.2]
   rw[zP];exact am (cK R (t+1)) (ir.comp (cK R t))
  ·have zP:{w:Ì R|-(R:ℤ)≤t→t+1≤(R:ℤ)→wX w (t+1)=Þ (wX w t)}=Ň:=by ext w;simp only[č,jO,Wa];intro ha hb;exact absurd ⟨ha,hb⟩ hc
   rw[zP];exact ŭ
lemma mG:∀ᵐz∂Ô,z.1∈ao:=by
 have hQ:volume (bt ((↑):ℚ→ℝ))=0:=(Ι _).measure_zero volume;have h1:∀ᵐz:(ℝ×ℝ)×ℝ×ℝ∂volume,Ð z.1.1:=by
  have ds:{z:(ℝ×ℝ)×ℝ×ℝ|¬Ð z.1.1}=((bt ((↑):ℚ→ℝ)×ˢ(Ň:ū ℝ))×ˢ(Ň:ū (ℝ×ℝ))):=by ext z;simp[Ð]
  rw[BB,ds];simp[Į,Ϭ,hQ]
 have h2:∀ᵐz:(ℝ×ℝ)×ℝ×ℝ∂volume,Ð z.1.2:=by
  have ds:{z:(ℝ×ℝ)×ℝ×ℝ|¬Ð z.1.2}=(((Ň:ū ℝ)×ˢbt ((↑):ℚ→ℝ))×ˢ(Ň:ū (ℝ×ℝ))):=by ext z;simp[Ð]
  rw[BB,ds];simp[Į,Ϭ,hQ]
 have KH:Ô≪volume.restrict (((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū ((ℝ×ℝ)×ℝ×ℝ)):=by rw[Ô];exact ϝ _ _
 have se:∀ᵐz∂(volume.restrict (((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū ((ℝ×ℝ)×ℝ×ℝ))),z.1∈ao:=by rw[SE A1.it];filter_upwards[h1,h2]with z OS SL Wt;exact⟨Wt.1.1,Wt.1.2,OS,SL⟩
 exact KH.ae_le se
lemma ec(R:ℕ):∀ᵐw∂(ò R),bq R w:=by rw[ò,l4 (ĳ R).aemeasurable (mz R)];filter_upwards[mG]with z hz;exact kP R hz
lemma lk(a:ℕ):ś (fun q:ℝ×ℝ=>(ç (q.2+(a:ℝ)*q.1),q.1)) (volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)) (volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):=by
 rw[A9.Ũ];set μ:=(volume:æ ℝ).restrict (Â (0:ℝ) 1)with Jd;have G5:ś (Prod.swap:ℝ×ℝ→ℝ×ℝ) (μ.prod μ) (μ.prod μ):=dX;have G_:ś (fun p:ℝ×ℝ=>(id p.1,ç (p.2+(a:ℝ)*p.1))) (μ.prod μ) (μ.prod μ):=by
  refine(xj μ).skew_product (g:=fun s r:ℝ=>ç (r+(a:ℝ)*s)) ?_ ?_;·exact(Ö.add (ß.const_mul _)).fract
  ·filter_upwards with s;simpa only[sub_neg_eq_add]using A9.po (-((a:ℝ)*s))
 exact G5.comp G_
lemma i_:ś bO Ô Ô:=by
 rw[bi];have HV:Ç (Fv (fun(p:ℝ×ℝ)(q:ℝ×ℝ)=>(ç (q.2+(Ú p.2 0:ℝ)*q.1),q.1))):=by refine Ĥ ?_ (ß.comp Ö);exact((Ö.comp Ö).add (((ϯ 0).comp (Ö.comp ß)).mul (ß.comp Ö))).fract
 have hg:∀ᵐp∂é,dS (fun q:ℝ×ℝ=>(ç (q.2+(Ú p.2 0:ℝ)*q.1),q.1)) ((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1))=(volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1):=Ê (fun p=>(lk (Ú p.2 0)).map_eq);exact B4.dz.skew_product HV hg
lemma d6(t:ℤ):ś (Ý t) Ô Ô:=by
 by_cases h:(0:ℤ)≤t
 ·have he:Ý t=ϛ^[t.toNat]:=by funext z;simp[Ý,h]
  rw[he];exact B4.aV.iterate _
 ·have he:Ý t=bO^[(-t).toNat]:=by funext z;simp[Ý,h]
  rw[he];exact i_.iterate _
lemma ix(t:ℤ):Ô.map (fun z:à=>(Ý t z).1.1)=ú:=by have tD:(fun z:à=>(Ý t z).1.1)=((fj:ℝ×ℝ→ℝ)∘(fj:à→ℝ×ℝ))∘Ý t:=rfl;rw[tD,←dp (ß.comp ß) (b_ t),(d6 t).map_eq,←dp ß ß,bi,CY,measure_univ,V7,A9.f1]
lemma pZ{A:ℝ}(hA:1≤A):ú {x:ℝ|A≤(Ú x 0:ℝ)}≤À (2/A):=by
 have F5:(0:ℝ)<A:=Ł ab hA;have hS:Í {x:ℝ|A≤(Ú x 0:ℝ)}:=Bu Ù (eo 0);set T:ū ℝ:={x:ℝ|A≤(Ú x 0:ℝ)}∩Â 0 1 with Ff;have CD:Í T:=hS.inter Õ;have ds:T⊆jP (0:ℝ) A⁻¹:=by
  rintro x⟨Yb,qe,tt⟩;have E1:(1:ℝ)<x⁻¹:=by rw[rR ab qe];simpa using tt
  have DZ:(0:ℤ)≤⌊x⁻¹⌋:=jS.mpr (by linarith);have hd:Ú x 0=⌊x⁻¹⌋.toNat:=by simp[Ú,È]
  have ba:((Ú x 0:ℕ):ℝ)=((⌊x⁻¹⌋:ℤ):ℝ):=by rw[hd];exact_mod_cast Ϫ DZ
  have hAx:A≤x⁻¹:=by have PI:A≤((Ú x 0:ℕ):ℝ):=Yb;rw[ba]at PI;exact PI.trans (l6 _)
  exact⟨qe,(rS F5 qe).mp hAx⟩
 have lq:∫⁻x in T,À (1/(Ë 2*(1+x)))∂volume≤∫⁻_ in T,À 2∂volume:=by refine jx ?_;filter_upwards[đ CD]with x hx;have qe:(0:ℝ)<x:=hx.2.1;have mE:(0.6931471803:ℝ)<Ë 2:=kM;refine ģ ?_;rw[bT (by nlinarith)];nlinarith
 calc ú {x:ℝ|A≤(Ú x 0:ℝ)}=∫⁻x in T,À (1/(Ë 2*(1+x)))∂volume:=by rw[ú,Ė _ hS,aZ hS]
 _≤∫⁻_ in T,À 2∂volume:=lq
 _=À 2*volume T:=rX T _
 _≤À 2*À A⁻¹:=by gcongr;refine û (Ğ ds) ?_;rw[K5,c8]
 _=À (2/A):=by rw[←ĕ (by norm_num:(0:ℝ)≤2),ni]
lemma s7(R:ℕ)(t:ℤ){A:ℝ}(hA:1≤A):ò R {w:Ì R|A≤(wA w t:ℝ)}≤À (2/A):=by
 have F5:(0:ℝ)<A:=Ł ab hA;have Z4:Í {x:ℝ|A≤(Ú x 0:ℝ)}:=Bu Ù (eo 0);by_cases DK:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1
 ·have h1:-(R:ℤ)≤t:=by omega
  have h2:t≤(R:ℤ):=by omega
  have hS:Í {w:Ì R|A≤(wA w t:ℝ)}:=by have zP:{w:Ì R|A≤(wA w t:ℝ)}=(fun w:Ì R=>wA w t)⁻¹'{n:ℕ|A≤(n:ℝ)}:=rfl;rw[zP];exact aO R t no
  have mD:Ç (fun z:à=>(Ý t z).1.1):=(ß.comp ß).comp (b_ t);rw[ò,Ħ (ĳ R) hS];have rz:Ó R⁻¹'{w:Ì R|A≤(wA w t:ℝ)}=(fun z:à=>(Ý t z).1.1)⁻¹'{x:ℝ|A≤(Ú x 0:ℝ)}:=by ext z;simp only[ř,č];rw[ϟ R z h1 h2]
  rw[rz,←Ħ mD Z4,ix t];exact pZ hA
 ·have vg:{w:Ì R|A≤(wA w t:ℝ)}=∅:=by ext w;simp only[č,dv,xK,qa,wA,Pd DK,rW];exact F5
  rw[vg];simp
lemma i5(R:ℕ)(i:Ľ (2*R+1))(K:ℕ):ò R {w:Ì R|K+1≤w.1 i}≤À (2/((K:ℝ)+1)):=by
 have fY:{w:Ì R|K+1≤w.1 i}={w:Ì R|((K+1:ℕ):ℝ)≤(wA w ((i:ℤ)-(R:ℤ)):ℝ)}:=by
  ext w;have hc:0≤((i:ℤ)-(R:ℤ))+(R:ℤ)∧((i:ℤ)-(R:ℤ))+(R:ℤ)<2*(R:ℤ)+1:=by have:=i.isLt;constructor<;>omega
  simp only[č,wA,bZ hc];have nX:(⟨(((i:ℤ)-(R:ℤ))+(R:ℤ)).toNat,by omega⟩:Ľ (2*R+1))=i:=by apply Fin.ext;simp only;omega
  rw[nX];exact Nat.cast_le.symm
 have h1:(1:ℝ)≤((K+1:ℕ):ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr K.succ_ne_zero
 have:=s7 R ((i:ℤ)-(R:ℤ)) h1;rw[fY];refine û this (Ew ?_);congr 1;push_cast;ring
namespace A5
lemma kW(D:ℕ):Í (b4 D):=by rw[b4,Pf,Pf];exact(oP ß.fst Ù).inter ((oP Ù Ö.snd).inter (oP Ö.snd Ù))
lemma ti(D R:ℕ):bv D R=⋂(t:ℕ),⋂(_:t<R),ϛ^[t]⁻¹'(b4 D)ᶜ:=by ext z;simp[bv,ju]
lemma fa(D R:ℕ):Í (bv D R):=by rw[ti];exact ň fun t=>ň fun _=>(sd.iterate t) (kW D).compl
lemma uk(D:ℕ):Antitone (fun R=>bv D R):=by intro R R' h z hz t ht;exact hz t (Ł ht h)
def ŝ(D:ℕ):ū à:={z|∀t:ℕ,ϛ^[t] z∉b4 D}
lemma pq(D:ℕ):⋂R,bv D R=ŝ D:=by
 ext z;simp only[ju,č,ŝ,bv];constructor;·intro h t;exact h (t+1) t (Nat.lt_succ_self t)
 ·intro h R t _;exact h t
lemma nU(D:ℕ):Í (ŝ D):=by rw[←pq];exact ň fun R=>fa D R
lemma mx(D:ℕ)(m:ℕ):ŝ D⊆ϛ^[m]⁻¹' ŝ D:=by intro z hz t;rw[←ik];exact hz (t+m)
lemma u_(D:ℕ):Ô (ŝ D)=0:=by
 have mD:=nU D;have Ia:∀m:ℕ,Ô.real (ŝ D∩ϛ^[m]⁻¹' ŝ D)=Ô.real (ŝ D):=fun m=>by rw[l2 (mx D m)]
 have M6:=B4.m6 _ _ mD mD;have xz:Ô.real (ŝ D)=Ô.real (ŝ D)*Ô.real (ŝ D):=tendsto_nhds_unique (Tendsto.congr Ia M6) fc|>.symm;have wx:Ô.real (ŝ D)<1:=by
  by_contra nY;push_neg at nY;have Nj:Ô.real (ŝ D)≤1:=by
   rw[Ř];calc(Ô (ŝ D)).toReal≤(Ô Ň).toReal:=Ϡ (ŏ _ _) (Ğ (subset_univ _))
   _=1:=by rw[measure_univ];rfl
  have Ou:Ô.real (ŝ D)=1:=xg Nj nY;have TA:Ô (ŝ D)=1:=by rw[Ř]at Ou;exact(zD _).mp Ou
  have D':Ô (ŝ D)ᶜ=0:=by rw[XD mD (ŏ _ _),TA,measure_univ,Sq]
  have ds:b4 D⊆(ŝ D)ᶜ:=by intro z hz Rk;exact(Rk 0) (by simpa using hz)
  have fL:Ô (b4 D)=0:=œ ds D';have Ī:=ta D;rw[Ř,fL]at Ī;simp at Ī
 have rC:0≤Ô.real (ŝ D):=rY;have fL:Ô.real (ŝ D)=0:=by nlinarith
 rw[Ř]at fL;rcases(ENNReal.toReal_eq_zero_iff _).mp fL with h|h;·exact h
 ·exact absurd h (ŏ _ _)
lemma pL(D:ℕ):ë (fun R=>fI D R) ĸ (𝓝 0):=by
 have Al:ë (fun R=>Ô (bv D R)) ĸ (𝓝 (Ô (⋂R,bv D R))):=by have h:=SA (μ:=Ô) (s:=fun R=>bv D R) (fun R=>(fa D R).nullMeasurableSet) (uk D) ⟨0,ŏ _ _⟩;exact h
 rw[pq,u_]at Al;have h0:ë (fun R=>(Ô (bv D R)).toReal) ĸ (𝓝 ((0:ℝ≥0∞).toReal)):=(r6 (by simp)).comp Al;simpa[fI,Ř]using h0
def h6:ū à:={z|z.1∈ao∧z.2.1∈kL (0:ℝ) 1∧z.2.2∈kL (0:ℝ) 1}
lemma y5{z:à}(hz:z∈h6):ϛ z∈h6:=by obtain⟨hb,h1,h2⟩:=hz;exact⟨ol hb,h2,ŵ _,Ŧ _⟩
lemma wb{z:à}(hz:z∈h6):bO z∈h6:=by obtain⟨hb,h1,h2⟩:=hz;exact⟨oo hb,⟨ŵ _,Ŧ _⟩,h1⟩
lemma k3{z:à}(hz:z∈h6)(k:ℕ):ϛ^[k] z∈h6:=by induction k with|zero=>simpa using hz|succ k ih=>rw[ü];exact y5 ih
lemma eE{z:à}(hz:z∈h6)(k:ℕ):bO^[k] z∈h6:=by induction k with|zero=>simpa using hz|succ k ih=>rw[ü];exact wb ih
lemma x4(x y:ℝ):ç (ç x-y)=ç (x-y):=by
 have h:ç x-y=x-y+((-⌊x⌋:ℤ):ℝ):=by rw[ç];push_cast;ring
 rw[h,mR]
lemma wc{z:à}(hz:z∈h6):ϛ (bO z)=z:=by
 obtain⟨hb,h1,h2⟩:=hz;have pX:Ú ((bO z).1.1) 0=Ú z.1.2 0:=by show Ú (((Ú z.1.2 0:ℕ):ℝ)+z.1.1)⁻¹ 0=Ú z.1.2 0;exact gS (gE hb.1)
 have kj:Ò (bO z).1=z.1:=nL hb;have MG:ç (ç (z.2.2+((Ú z.1.2 0:ℕ):ℝ)*z.2.1)-((Ú z.1.2 0:ℕ):ℝ)*z.2.1)=z.2.2:=by rw[x4,show z.2.2+((Ú z.1.2 0:ℕ):ℝ)*z.2.1-((Ú z.1.2 0:ℕ):ℝ)*z.2.1=z.2.2 from by ring];exact ck.mpr ⟨h2.1,h2.2⟩
 show((Ò (bO z).1),(bO z).2.2,ç ((bO z).2.1-((Ú ((bO z).1.1) 0:ℕ):ℝ)*(bO z).2.2))=z;rw[pX];show(Ò (bO z).1,z.2.1,ç (ç (z.2.2+((Ú z.1.2 0:ℕ):ℝ)*z.2.1)-((Ú z.1.2 0:ℕ):ℝ)*z.2.1))=z;rw[kj,MG]
lemma go{z:à}(hz:z∈h6):∀j t:ℕ,j≤t→ϛ^[j] (bO^[t] z)=bO^[t-j] z:=by
 intro j;induction j with
 |zero=>intro t _;simp
 |succ j ih=>
  intro t QH;have hj:j≤t:=yg QH;rw[ü,ih t hj];have ap:t-j=(t-(j+1))+1:=by omega
  rw[ap,ü,wc (eE hz _)]
lemma bp:∀ᵐz∂Ô,z∈h6:=by
 have h1:=mG;have KH:Ô≪volume.restrict (((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):ū ((ℝ×ℝ)×ℝ×ℝ)):=by rw[Ô];exact ϝ _ _
 have h2:∀ᵐz:à∂Ô,z∈((Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)×ˢ(Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)):=KH.ae_le (đ A1.it);filter_upwards[h1,h2]with z XZ Ws;exact⟨XZ,gE Ws.2.1,gE Ws.2.2⟩
lemma tj{x:ℝ}(hx:x∈Â (0:ℝ) 1):x*Þ x≤1/2:=by
 have qe:0<x:=hx.1;have E1:1<x⁻¹:=(one_lt_inv_iff₀).mpr ⟨qe,hx.2⟩;have NA:1≤⌊x⁻¹⌋:=by rw[jR];exact_mod_cast E1.le
 rcases Wc NA with h1|h2
 ·have wx:x⁻¹<2:=by have h:=Gp x⁻¹;rw[←h1]at h;norm_num at h;linarith
  have hg:Þ x=x⁻¹-1:=by rw[Þ,ç,←h1];norm_num
  have TS:1/2<x:=by
   have h2x:2*x>x⁻¹*x:=by exact Gy wx qe
   rw[sW (Ϸ qe)]at h2x;linarith
  rw[hg,Dg,sS (Ϸ qe),ώ];linarith
 ·have UC:(2:ℝ)≤x⁻¹:=by
   have Sm:(2:ℤ)≤⌊x⁻¹⌋:=h2;calc(2:ℝ)=((2:ℤ):ℝ):=by norm_num
   _≤(⌊x⁻¹⌋:ℝ):=by exact_mod_cast Sm
   _≤x⁻¹:=l6 _
  have GW:x≤1/2:=by have h:=ę UC qe.le;rw[sW (Ϸ qe)]at h;linarith
  calc x*Þ x≤x*1:=Î (Ŧ _).le qe.le
  _=x:=ώ x
  _≤1/2:=GW
lemma x_{x r s:ℝ}(hx:0≤x)(hr:0≤r)(hs:s<1){d:ℤ}(hd:0≤d):0≤e4 x r s d:=by
 have Il:(-1:ℝ)<x*((d:ℝ)+r)-s:=by
  have UZ:(0:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  nlinarith
 have h:=Tp (x*((d:ℝ)+r)-s);rw[e4];by_contra nY;push_neg at nY;have lq:(⌈x*((d:ℝ)+r)-s⌉:ℝ)≤-1:=by
  have:⌈x*((d:ℝ)+r)-s⌉≤-1:=by omega
  exact_mod_cast this
 linarith
lemma CO{x r s:ℝ}(hx:0<x)(hr:r<1)(hs:0≤ s)(d:ℤ):(e4 x r s d:ℝ)<x*((d:ℝ)+1)+1:=by
 have h:=GH (x*((d:ℝ)+r)-s);rw[e4];have Il:x*((d:ℝ)+r)-s≤x*((d:ℝ)+1):=by nlinarith
 linarith
end A5
def oc(α:ℝ):ℕ→ℕ|0=>0|k+1=>ô α k
lemma vq(α:ℝ)(k:ℕ):ô α (k+1)=Ú α k*ô α k+oc α k:=by cases k with|zero=>simp[ô,oc]|succ j=>rfl
@[simp]lemma IY(α:ℝ)(k:ℕ):oc α (k+1)=ô α k:=rfl
lemma F9{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(k:ℕ):0<ô α k:=by
 induction k with
 |zero=>simp[ô]
 |succ k ih=>
  rw[vq];have h1:1≤Ú α k:=Ŭ š ö k;calc 0<1*1:=by norm_num
  _≤Ú α k*ô α k:=Nat.mul_le_mul h1 ih
  _≤Ú α k*ô α k+oc α k:=á _ _
namespace B8
lemma sb:1<ì:=by have hpi:3.141592<Ż:=OJ;have mE:Ë 2<0.6931471808:=wC;have Ll:(0:ℝ)<Ë 2:=Ϩ (by norm_num);rw[ì,Xv (by positivity)];nlinarith
lemma uQ:0<ì:=V8 ab sb
lemma tQ:∀ᵐx:ℝ∂volume,Ð x:=by
 rw[BB];have h:{x:ℝ|¬Ð x}=bt ((↑):ℚ→ℝ):=by ext x;simp[Ð]
 rw[h];exact(Ι ((↑):ℚ→ℝ)).measure_zero volume
end B8
namespace D5
open A0
def t8:Ŀ ℕ→ℝ→ℝ|[],_=>1|q::v,y=>Æ q (Ã v y)*t8 v y
@[simp]lemma Jm(y:ℝ):t8 [] y=1:=rfl
@[simp]lemma IZ(q:ℕ)(v:Ŀ ℕ)(y:ℝ):t8 (q::v) y=Æ q (Ã v y)*t8 v y:=rfl
structure Mob where
 P:ℝ
 P':ℝ
 Q:ℝ
 Q':ℝ
def Ah:Ŀ ℕ→Mob|[]=>⟨0,1,1,0⟩|q::v=>⟨(Ah v).Q,(Ah v).Q',(q:ℝ)*(Ah v).Q+(Ah v).P,(q:ℝ)*(Ah v).Q'+(Ah v).P'⟩
@[simp]lemma OR:(Ah []).P=0:=rfl
@[simp]lemma Me:(Ah []).P'=1:=rfl
@[simp]lemma OQ:(Ah []).Q=1:=rfl
@[simp]lemma Md:(Ah []).Q'=0:=rfl
@[simp]lemma Mg(q:ℕ)(v:Ŀ ℕ):(Ah (q::v)).P=(Ah v).Q:=rfl
@[simp]lemma K9(q:ℕ)(v:Ŀ ℕ):(Ah (q::v)).P'=(Ah v).Q':=rfl
@[simp]lemma Mf(q:ℕ)(v:Ŀ ℕ):(Ah (q::v)).Q=(q:ℝ)*(Ah v).Q+(Ah v).P:=rfl
@[simp]lemma K8(q:ℕ)(v:Ŀ ℕ):(Ah (q::v)).Q'=(q:ℝ)*(Ah v).Q'+(Ah v).P':=rfl
end D5
namespace B9
open A2
lemma db(α:ℝ)(j:ℕ):È α j=A0.ī j α:=rfl
def Em(bs:Ŀ (ℕ×(ℝ→ℝ))):ℕ:=(bs.map fj).sum
@[simp]lemma Oy:Em []=0:=rfl
@[simp]lemma LP(p:ℕ×(ℝ→ℝ))(bs:Ŀ (ℕ×(ℝ→ℝ))):Em (p::bs)=p.1+Em bs:=rfl
structure Sp(A:ℝ)(g:ℝ→ℝ):Prop where
 vc:Ç g
 Tw:∀x,0≤g x
 le:∀x,g x≤A
 var:eVariationOn g (Â (0:ℝ) 1)≤À A
def Bp:(ℕ→ℕ)→(ℕ→ℝ→ℝ)→ℕ→ℕ→Ŀ (ℕ×(ℝ→ℝ))|_,_,_,0=>[]|t,G,FE,(n+1)=>(t 0-FE,G 0)::Bp (fun i=>t (i+1)) (fun i=>G (i+1)) (t 0) n
@[simp]lemma LR(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(FE:ℕ):Bp t G FE 0=[]:=rfl
@[simp]lemma LS(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(FE n:ℕ):Bp t G FE (n+1)=(t 0-FE,G 0)::Bp (fun i=>t (i+1)) (fun i=>G (i+1)) (t 0) n:=rfl
def Ax(d:ℕ)(w:ℕ→ℕ):Ŀ ℕ:=(List.range d).map w
@[simp]lemma F7(d:ℕ)(w:ℕ→ℕ):(Ax d w).length=d:=by simp[Ax]
lemma qP:A0.ó 0=(∅:ū ℝ):=by rw[A0.ó];rw[Set.Ioc_eq_empty];push_neg;norm_num
lemma lM(α:ℝ)(i:ℕ):Ú α i=A0.dE i α:=rfl
lemma qv:∀(v:Ŀ ℕ)(α:ℝ),(∀k:ℕ,A0.ī k α∈Â (0:ℝ) 1)→(α∈A0.Ä v↔∀i,∀h:i<v.length,A0.dE i α=v[i]'h):=by
 intro v;induction v with
 |nil=>
  intro α š;constructor;·intro _ i hi;simp at hi
  ·intro _;show α∈kL (0:ℝ) 1;have h0:=š 0;rw[A0.jW]at h0;exact⟨h0.1.le,h0.2⟩
 |cons q qs ih=>
  intro α š;have h0:=š 0;rw[A0.jW]at h0;have ES:α∈jP (0:ℝ) 1:=⟨h0.1,h0.2.le⟩;have ve:∀k:ℕ,A0.ī k (A0.Þ α)=A0.ī (k+1) α:=by intro k;simp[A0.ī,Ġ]
  have Db:∀k:ℕ,A0.ī k (A0.Þ α)∈Â (0:ℝ) 1:=by intro k;rw[ve k];exact š (k+1)
  have pX:∀i:ℕ,A0.dE i (A0.Þ α)=A0.dE (i+1) α:=by intro i;rw[A0.dE,A0.dE,ve i]
  have sg:A0.dE 0 α=A0.Č α:=by rw[A0.dE,A0.jW]
  have ba:=A0.dc ES;have W2:α∈A0.ó q↔A0.dE 0 α=q:=by
   constructor
   ·intro hm;rcases eK q with rfl|hq;·rw[qP]at hm;exact absurd hm (Set.notMem_empty _)
    ·have Zj:=(A0.ÿ ES q hq).2 hm;rw[sg];exact_mod_cast ba.trans Zj
   ·intro hm;rw[sg]at hm;have hq:0<q:=by rw[←hm];exact A0.k7 ES
    refine(A0.ÿ ES q hq).1 ?_;rw[←ba,hm]
  have JP:A0.Ä (q::qs)=A0.ó q∩A0.Þ⁻¹' A0.Ä qs:=rfl;rw[JP];constructor
  ·rintro⟨h1,h2⟩i hi;cases i with
   |zero=>simpa using W2.1 h1
   |succ j=>
    have hj:j<qs.length:=by simpa using hi
    have xX:=(ih (A0.Þ α) Db).1 h2 j hj;rw[pX j]at xX;simpa using xX
  ·intro h;refine⟨W2.2 (h 0 (by simp)),?_⟩;refine(ih (A0.Þ α) Db).2 (fun j hj=>?_);rw[pX j];have E0:=h (j+1) (by simpa using hj);simpa using E0
end B9
namespace A6
lemma io:è 0=1:=by simp[è]
def Dd(R:ℕ)(w:Ľ (2*R)→ℕ)(j:ℕ):ū ℝ:={α:ℝ|ê R α j=w}
def Bm(R:ℕ)(w:Ľ (2*R)→ℕ):ℝ:=Ô.real {z:(ℝ×ℝ)×ℝ×ℝ|Ø R z.1=w}
lemma qu(R:ℕ)(w:Ľ (2*R)→ℕ):A1.aG R w 0 0=((Bm R w:ℝ):ℂ):=by
 have AR:∀z:(ℝ×ℝ)×ℝ×ℝ,A1.gk R w 0 0 z=({z:(ℝ×ℝ)×ℝ×ℝ|Ø R z.1=w}).indicator (fun _=>(1:ℂ)) z:=by intro z;unfold A1.gk;rw[ą];simp[io]
 rw[A1.aG];simp only[AR];rw[ű _ (A1.g8 R w)];simp[Bm,ws]
lemma d2:ë (fun n:ℕ=>ĉ n) ĸ ĸ:=by have Al:ë (fun n:ℕ=>Ď n) ĸ ĸ:=s3.comp eH;exact(_root_.tendsto_rpow_atTop (by norm_num:(0:ℝ)<3/4)).comp Al
def xd(C δ c:ℝ):Prop:=∀ᶠn:ℕ in ĸ,∀j:ℕ,j≤2*ϭ n→volume.real {α∈Â (0:ℝ) 1|¬(Real.exp (ì*(j:ℝ)-δ*ĉ n)≤(ô α j:ℝ)∧(ô α j:ℝ)≤Real.exp (ì*(j:ℝ)+δ*ĉ n))}≤C*Real.exp (-c*ĝ (Ď n))
lemma mq{L H del cc A t k qt qk Q nn:ℝ}(hH:0≤H)(Kg:2*cc+3*del<80*ì)(Hf:0≤qt)(Qe:qt≤Real.exp (ì*t+del*H))(Hh:Real.exp (ì*k-del*H)≤qk)(hQ:(1/2)*Real.exp (-cc*H)*qk≤Q)(rC:Real.exp L≤nn)(ht:2*(ì*t)=L+ì*k-80*ì*H+A):qt^2≤2*Real.exp A*Real.exp (-cc*H)*(nn*Q):=by
 have kj:=A1.mV Hf Qe Hh hQ rC ht;have FK:0≤qk:=û (Β _).le Hh;have RM:0≤Q:=û (by positivity) hQ;have FP:0≤nn:=û (Β _).le rC;have WK:cc≤80*ì-3*del-cc:=by linarith
 have A_:Real.exp (-(80*ì-3*del-cc)*H)≤Real.exp (-cc*H):=fe.2 (by nlinarith);have ND:(0:ℝ)≤2*Real.exp A:=by positivity
 refine û kj ?_;refine ę ?_ (ï FP RM);exact Î A_ ND
end A6
namespace B8
lemma qq{α:ℝ}(š:α∈Â (0:ℝ) 1)(j:ℕ):1≤ô α j:=by
 have sg:1≤Ú α 0:=by
  have h1:(1:ℝ)<α⁻¹:=by rw[rR ab š.1];simpa using š.2
  have DZ:(1:ℤ)≤⌊α⁻¹⌋:=jR.mpr (by exact_mod_cast h1.le);have hd:Ú α 0=⌊α⁻¹⌋.toNat:=rfl;rw[hd];omega
 have se:∀j:ℕ,1≤ô α j∧1≤ô α (j+1):=by intro j;induction j with|zero=>exact⟨jv _,by rw[show ô α 1=Ú α 0 from rfl];exact sg⟩|succ j ih=>refine⟨ih.2,?_⟩;have h:ô α (j+2)=Ú α (j+1)*ô α (j+1)+ô α j:=rfl;rw[h];exact û ih.1 (oS _ _)
 exact(se j).1
lemma sD{y:ℝ}(hy:1≤y):Ë y≤16*y^((1:ℝ)/16):=by have EO:0<y:=Ł ab hy;have MR:0<y^((1:ℝ)/16):=nB EO _;have h1:Ë (y^((1:ℝ)/16))≤y^((1:ℝ)/16)-1:=AB MR;have h2:Ë (y^((1:ℝ)/16))=(1/16)*Ë y:=Real.log_rpow EO _;nlinarith only[h1,h2]
lemma rH(hLD:∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {α:ℝ|α∈Â (0:ℝ) 1∧v< |Ë (ô α r:ℝ)-ì*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Ë (r+1))^2)))(δ:ℝ)(ts:0<δ):∃C c:ℝ,0<C∧0<c∧A6.xd C δ c:=by
 obtain⟨C,c,hC,hc,gM⟩:=hLD;refine⟨C,c*min (δ^2/2) 1,hC,by positivity,?_⟩;unfold A6.xd;have Ob:ë (fun n:ℕ=>Ď n) ĸ ĸ:=s3.comp eH;have Lt:∀ᶠn:ℕ in ĸ,max 1 ((2500/δ)^(8:ℕ))≤Ď n:=Ob.eventually_ge_atTop _;filter_upwards[Lt]with n S9;have RV:1≤Ď n:=û (cR _ _) S9;have IE:0<Ď n:=Ł ab RV;have Vu:(2500/δ)^(8:ℕ)≤Ď n:=û (du _ _) S9;have II:ĉ n=Ď n^((3:ℝ)/4):=rfl;have Xh:0<ĉ n:=by rw[II];exact nB IE _
 have xu:ĝ (Ď n)=Ď n^((1:ℝ)/2):=q1 (Ď n);have DG:0<ĝ (Ď n):=OI.mpr IE;intro j hj;have hm:(ϭ n:ℝ)≤Ď n:=by
  have h1:(ϭ n:ℝ)≤Ď n/ì:=by rw[show ϭ n=⌊Ď n/ì⌋₊from rfl];exact yi (cD IE.le uQ.le)
  have h2:Ď n/ì≤Ď n:=by rw[bT uQ];nlinarith only[sb,RV]
  exact û h1 h2
 have Y3:(j:ℝ)≤2*Ď n:=by
  have h1:(j:ℝ)≤2*(ϭ n:ℝ):=by exact_mod_cast hj
  linarith only[hm,h1]
 rcases eK j with rfl|E0
 ·have PA:0≤δ*ĉ n:=by positivity
  have h0:∀α:ℝ,α∈Â (0:ℝ) 1→(Real.exp (ì*((0:ℕ):ℝ)-δ*ĉ n)≤(ô α 0:ℝ)∧(ô α 0:ℝ)≤Real.exp (ì*((0:ℕ):ℝ)+δ*ĉ n)):=by
   intro α _;have hd:(ô α 0:ℝ)=1:=by rw[show ô α 0=1 from rfl];norm_num
   rw[hd];constructor;·rw[Real.exp_le_one_iff];simp only[rW,mul_zero,V6];linarith only[PA]
   ·rw[show(1:ℝ)=Real.exp 0 from(Real.exp_zero).symm];apply fe.mpr;simp only[rW,mul_zero,uJ];linarith only[PA]
  refine û (Ew ?_) (by positivity);rw[Ř,œ (fun α š=>(š.2 (h0 α š.1)).elim) yw];simp
 ·have Je:0<δ*ĉ n:=a0 ts Xh;have O1:(0:ℝ)<(j:ℝ):=by exact_mod_cast E0
  have ds:{α∈Â (0:ℝ) 1|¬(Real.exp (ì*(j:ℝ)-δ*ĉ n)≤(ô α j:ℝ)∧(ô α j:ℝ)≤Real.exp (ì*(j:ℝ)+δ*ĉ n))}⊆{α:ℝ|α∈Â (0:ℝ) 1∧δ*ĉ n< |Ë (ô α j:ℝ)-ì*j|}:=by
   intro α š;obtain⟨PC,v3⟩:=š;refine⟨PC,?_⟩;have DM:(1:ℝ)≤(ô α j:ℝ):=by exact_mod_cast qq PC j
   have J7:(0:ℝ)<(ô α j:ℝ):=Ł ab DM;rw[not_and_or]at v3;rw[lt_abs];rcases v3 with h|h
   ·push_neg at h;have mE:Ë (ô α j:ℝ)<ì*(j:ℝ)-δ*ĉ n:=by have h2:=(Gj J7 (Β _)).mpr h;rwa[Pk]at h2
    right;linarith only[mE]
   ·push_neg at h;have mE:ì*(j:ℝ)+δ*ĉ n<Ë (ô α j:ℝ):=by have h2:=(Gj (Β _) J7).mpr h;rwa[Pk]at h2
    left;linarith
  have Vx:Ď n^((3:ℝ)/2)=Ď n*ĝ (Ď n):=by rw[xu,show(3:ℝ)/2=1+1/2 by norm_num,BO IE,BM]
  have WG:(δ*ĉ n)^2=δ^2*(Ď n*ĝ (Ď n)):=by rw[Dh,II,←q2 (Ď n^((3:ℝ)/4)) 2,←BN IE.le,←Vx];norm_num
  have Ih:(δ^2/2)*ĝ (Ď n)≤(δ*ĉ n)^2/(j:ℝ):=by
   rw[gd O1,WG];calc δ^2/2*ĝ (Ď n)*(j:ℝ)≤δ^2/2*ĝ (Ď n)*(2*Ď n):=Î Y3 (by positivity)
   _=δ^2*(Ď n*ĝ (Ď n)):=by ring
  have Ig:ĝ (Ď n)≤(δ*ĉ n)/(1+Ë ((j:ℝ)+1))^2:=by
   have Ll:0≤Ë ((j:ℝ)+1):=dw (by linarith only[O1]);have Re:0<(1+Ë ((j:ℝ)+1))^2:=by positivity
   rw[gd Re];have V0:(1:ℝ)≤3*Ď n:=by linarith
   have DP:Ë ((j:ℝ)+1)≤Ë (3*Ď n):=zz (by linarith) (by linarith);have HC:Ë (3*Ď n)≤16*(3*Ď n)^((1:ℝ)/16):=sD V0;have Fh:0<Ď n^((1:ℝ)/16):=nB IE _;have Sk:(3*Ď n)^((1:ℝ)/16)≤3*Ď n^((1:ℝ)/16):=by
    rw[Real.mul_rpow (by norm_num) IE.le];have h3:(3:ℝ)^((1:ℝ)/16)≤3:=by
     calc(3:ℝ)^((1:ℝ)/16)≤(3:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
     _=3:=BM 3
    nlinarith only[Fh,h3]
   have KR:(1:ℝ)≤Ď n^((1:ℝ)/16):=by have h:=I6 (by norm_num:(0:ℝ)≤1) RV (by norm_num:(0:ℝ)≤1/16);rwa[Real.one_rpow]at h
   have G9:(1+Ë ((j:ℝ)+1))^2≤2500*Ď n^((1:ℝ)/8):=by
    have PR:1+Ë ((j:ℝ)+1)≤50*Ď n^((1:ℝ)/16):=by
     calc 1+Ë ((j:ℝ)+1)≤1+Ë (3*Ď n):=by linarith only[DP]
     _≤1+16*(3*Ď n)^((1:ℝ)/16):=by linarith only[HC]
     _≤1+48*Ď n^((1:ℝ)/16):=by linarith only[Sk]
     _≤50*Ď n^((1:ℝ)/16):=by linarith
    have hL8:(Ď n^((1:ℝ)/16))^2=Ď n^((1:ℝ)/8):=by rw[←q2 (Ď n^((1:ℝ)/16)) 2,←BN IE.le];norm_num
    calc(1+Ë ((j:ℝ)+1))^2≤(50*Ď n^((1:ℝ)/16))^2:=by nlinarith only[DP,HC,Sk,KR,Ll,Fh]
    _=2500*Ď n^((1:ℝ)/8):=by rw[Dh,hL8];norm_num
   have OV:2500≤δ*Ď n^((1:ℝ)/8):=by
    have h8:2500/δ≤Ď n^((1:ℝ)/8):=by
     have Ī:(0:ℝ)≤2500/δ:=by positivity
     have h:=I6 (by positivity) Vu (by norm_num:(0:ℝ)≤1/8);rwa[←q2 ((2500/δ)) 8,←BN Ī,show((8:ℕ):ℝ)*(1/8)=1 by norm_num,BM]at h
    rw[bT ts]at h8;linarith only[h8]
   have e1:ĝ (Ď n)*(2500*Ď n^((1:ℝ)/8))=2500*Ď n^((5:ℝ)/8):=by rw[xu,show(5:ℝ)/8=1/2+1/8 by norm_num,BO IE];ring
   have e2:δ*ĉ n=(δ*Ď n^((1:ℝ)/8))*Ď n^((5:ℝ)/8):=by rw[II,show(3:ℝ)/4=1/8+5/8 by norm_num,BO IE];ring
   calc ĝ (Ď n)*(1+Ë ((j:ℝ)+1))^2≤ĝ (Ď n)*(2500*Ď n^((1:ℝ)/8)):=Î G9 DG.le
   _=2500*Ď n^((5:ℝ)/8):=e1
   _≤(δ*Ď n^((1:ℝ)/8))*Ď n^((5:ℝ)/8):=ę OV (nB IE _).le
   _=δ*ĉ n:=e2.symm
  have M8:(c*min (δ^2/2) 1)*ĝ (Ď n)≤c*min ((δ*ĉ n)^2/(j:ℝ)) ((δ*ĉ n)/(1+Ë ((j:ℝ)+1))^2):=by
   rw[gT];apply Î _ hc.le;apply le_min
   ·calc min (δ^2/2) 1*ĝ (Ď n)≤(δ^2/2)*ĝ (Ď n):=ę (sT _ _) DG.le
    _≤(δ*ĉ n)^2/(j:ℝ):=Ih
   ·calc min (δ^2/2) 1*ĝ (Ď n)≤1*ĝ (Ď n):=ę (qX _ _) DG.le
    _=ĝ (Ď n):=bY _
    _≤(δ*ĉ n)/(1+Ë ((j:ℝ)+1))^2:=Ig
  have nX:=gM j E0 (δ*ĉ n) Je;calc
  volume.real {α∈Â (0:ℝ) 1|¬(Real.exp (ì*(j:ℝ)-δ*ĉ n)≤(ô α j:ℝ)∧(ô α j:ℝ)≤Real.exp (ì*(j:ℝ)+δ*ĉ n))}≤(volume {α:ℝ|α∈Â (0:ℝ) 1∧δ*ĉ n< |Ë (ô α j:ℝ)-ì*j|}).toReal:=by
   rw[Ř];apply Ϡ;·refine ne_of_lt (ł (Ğ (fun α š=>š.1)) ?_);rw[Ŷ];norm_num
   ·exact Ğ ds
  _≤C*Real.exp (-c*min ((δ*ĉ n)^2/(j:ℝ)) ((δ*ĉ n)/(1+Ë ((j:ℝ)+1))^2)):=nX
  _≤C*Real.exp (-(c*min (δ^2/2) 1)*ĝ (Ď n)):=by apply Î _ hC.le;apply fe.mpr;nlinarith only[M8]
end B8
namespace C2
open A2
def FA(x:ℝ):ℝ:=A0.ē x
lemma or:Ç FA:=A0.cH
lemma od:A0.Ļ FA:=by intro x hx;have h:=(A0.bh hx).1;have mE:(0:ℝ)<Ë 2:=Ϩ (by norm_num);show(0:ℝ)≤A0.ē x;linarith
lemma AD:A0.ō (2*Ë 2) FA:=fun _ hx=>(A0.bh hx).2
lemma JA:A0.ğ (Ë 2) FA:=by
 intro x _ y _;have zP:FA x-FA y=Ë 2*(x-y):=by show A0.ē x-A0.ē y=_;unfold A0.ē;ring
 rw[zP,Ϗ,Ć (dw (by norm_num))]
lemma i8(G:ℝ→ℝ):(∫α in jP (0:ℝ) 1,G α)=∫α,FA α*G α∂A0.Å:=by
 have mD:Ç A0.Ĳ:=A0.dO;have wx:∀ᵐx∂A0.Å,A0.Ĳ x<∞:=Ê (fun _=>cr);calc(∫α in jP (0:ℝ) 1,G α)=∫α,G α∂(A0.Å.withDensity A0.Ĳ):=by rw[A0.aS]
 _=∫α,(A0.Ĳ α).toReal•G α∂A0.Å:=ϸ mD wx G
 _=∫α,FA α*G α∂A0.Å:=by refine Ĩ ?_;filter_upwards[A0.ĺ]with α š;have NR:α∈Ï (0:ℝ) 1:=⟨š.1.le,š.2⟩;have h0:(0:ℝ)≤FA α:=od NR;show(À (FA α)).toReal•G α=FA α*G α;rw[fC,Ņ h0]
lemma AI:(∫α,FA α∂A0.Å)=1:=by have h:=i8 (fun _=>(1:ℝ));simp only[ώ]at h;rw[←h,setIntegral_const];simp
lemma sE(g:ℝ→ℝ)(hg:Ç g)(B:ℝ)(O6:0≤B)(hB:∀y∈Ï (0:ℝ) 1,|g y|≤B)(m:ℕ):|(∫α in Â (0:ℝ) 1,g (È α m))-∫y,g y∂A0.Å|≤(527/540:ℝ)^m*Ë 2*B:=by
 set P:ℝ→ℝ:=(A0.Ģ^[m]) FA with Fg;have U3:(0:ℝ)≤(527/540:ℝ)^m:=by positivity
 have UN:∀ᵐy∂A0.Å,‖g y‖≤B:=by filter_upwards[A0.ĺ]with y hy;rw[í];exact hB y ⟨hy.1.le,hy.2⟩
 have Lr:Ĕ g A0.Å:=b2 hg.aestronglyMeasurable B UN;have RN:Ĕ P A0.Å:=A0.ϓ or od AD m;have Vs:∀ᵐy∂A0.Å,‖P y‖≤2*Ë 2:=by filter_upwards[A0.ĺ]with y hy;have NR:y∈Ï (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;have hb:=A0.ŷ od AD m;rw[í,Ć (hb.1 NR)];exact hb.2 NR
 have sf:Ĕ (fun y=>P y*g y) A0.Å:=Lr.bdd_mul RN.aestronglyMeasurable Vs;have uD:(∫α in Â (0:ℝ) 1,g (È α m))=∫α in jP (0:ℝ) 1,g (È α m):=by rw[iK XG]
 have NX:(∫α in jP (0:ℝ) 1,g (È α m))=∫y,P y*g y∂A0.Å:=by rw[i8];exact A0.Δ or hg od AD m
 have NP:∀y∈Ï (0:ℝ) 1,|P y-1|≤(527/540:ℝ)^m*Ë 2:=by intro y hy;have h:=A0.ch (K:=Ë 2) (dw (by norm_num)) or od AD JA m hy;rwa[AI]at h
 have AR:∀ᵐy∂A0.Å,‖P y*g y-g y‖≤(527/540:ℝ)^m*Ë 2*B:=by
  filter_upwards[A0.ĺ]with y hy;have NR:y∈Ï (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;have ND:P y*g y-g y=(P y-1)*g y:=by ring
  rw[í,ND,Ϗ];exact ό (NP y NR) (hB y NR) (ĥ _) (by positivity)
 rw[uD,NX,←ar sf Lr];have nX:‖∫y,(P y*g y-g y)∂A0.Å‖≤(527/540:ℝ)^m*Ë 2*B:=by simpa using ϗ AR
 rwa[í]at nX
lemma oy:A0.Å {(1:ℝ)}=0:=by
 rw[A0.ξ,Ė _ (measurableSet_singleton (1:ℝ))];have hz:(volume.restrict ({(1:ℝ)}:ū ℝ))=0:=by rw[Ad];exact Real.volume_singleton
 rw[hz];simp
lemma nx:∀ᵐx∂A0.Å,x∈Â (0:ℝ) 1:=by
 have yt:∀ᵐx∂A0.Å,x≠1:=by rw[BB];simpa using oy
 filter_upwards[A0.ĺ,yt]with x hx tt;exact⟨hx.1,cC hx.2 tt⟩
lemma zU(α:ℝ)(a b:ℕ):È (È α a) b=È α (a+b):=by show Þ^[b] (Þ^[a] α)=Þ^[a+b] α;rw[Nat.add_comm,ik]
end C2
section
open scoped ComplexConjugate
namespace A0
def Ů(K x:ℝ):ℂ:=Complex.exp (((2*Ż*K*x:ℝ):ℂ)*bN)
lemma kx(a b K:ℝ)(hK:K≠0):(∫x:ℝ in a..b,Ů K x)=(Complex.exp (((2*Ż*K*b:ℝ):ℂ)*bN)-Complex.exp (((2*Ż*K*a:ℝ):ℂ)*bN))/(((2*Ż*K:ℝ):ℂ)*bN):=by
 let c:ℂ:=(((2*Ż*K:ℝ):ℂ)*bN);have hc:c≠0:=by dsimp[c];exact bC (by norm_cast;exact bC (bC (by norm_num) K6) hK) Fz
 rw[show(fun x:ℝ↦Ů K x)=fun x:ℝ↦Complex.exp (c*x)by funext x;unfold Ů c;congr 1;push_cast;ring];rw[Ge hc];dsimp[c];congr 2<;>push_cast<;>ring_nf
lemma kU(y:ℝ):‖Complex.exp ((y:ℂ)*bN)‖=1:=by rw[Complex.norm_exp];simp
lemma mY(K:ℝ):‖(((2*Ż*K:ℝ):ℂ)*bN)‖=2*Ż*|K|:=by rw[br,ϔ,Complex.norm_I];rw[ώ,í,Ϗ,Ϗ,Ć (by norm_num:(0:ℝ)≤2),bA uZ]
lemma gj(a b K:ℝ)(hK:K≠0):‖∫x:ℝ in a..b,Ů K x‖≤1/(Ż*|K|):=by
 rw[kx a b K hK,norm_div,mY];have rB:‖Complex.exp (((2*Ż*K*b:ℝ):ℂ)*bN)-Complex.exp (((2*Ż*K*a:ℝ):ℂ)*bN)‖≤2:=by
  calc _≤‖Complex.exp (((2*Ż*K*b:ℝ):ℂ)*bN)‖+‖Complex.exp (((2*Ż*K*a:ℝ):ℂ)*bN)‖:=BH _ _
  _=2:=by rw[kU,kU];norm_num
 have dB:0<2*Ż*|K|:=by positivity
 calc _≤2/(2*Ż*|K|):=div_le_div_of_nonneg_right rB dB.le
 _=1/(Ż*|K|):=by field_simp
end A0
end
namespace A0
def Τ(w:Ŀ ℕ):Prop:=∀q∈w,0<q
def Ź:Ŀ ℕ→ℕ×ℕ|[]=>(0,1)|a::w=>let z:=Ź w;(z.2,a*z.2+z.1)
def ć(w:Ŀ ℕ):ℕ:=(Ź w).1
def É(w:Ŀ ℕ):ℕ:=(Ź w).2
@[simp]lemma Ay:ć []=0:=rfl
@[simp]lemma zx:É []=1:=rfl
@[simp]lemma cP(a:ℕ)(w:Ŀ ℕ):ć (a::w)=É w:=by simp[ć,É,Ź]
@[simp]lemma b8(a:ℕ)(w:Ŀ ℕ):É (a::w)=a*É w+ć w:=by simp[ć,É,Ź]
lemma Α{w:Ŀ ℕ}(Ī:Τ w):0<É w:=by
 induction w with
 |nil=>simp
 |cons a w ih=>
  have ha:0<a:=Ī a (by simp);have aa:Τ w:=by intro q hq;exact Ī q (by simp[hq])
  simp only[b8];exact Nat.add_pos_left (Nat.mul_pos ha (ih aa)) _
lemma bz{w:Ŀ ℕ}(Ī:Τ w):ć w≤É w:=by
 cases w with
 |nil=>simp
 |cons a w=>
  have ha:1≤a:=Ī a (by simp);have hd:É w≤a*É w:=by simpa only[bY]using n' (É w) ha
  simp only[cP,b8];exact hd.trans (á _ _)
lemma cj{w:Ŀ ℕ}(Ī:Τ w):ć w=0↔w=[]:=by
 cases w with
 |nil=>simp
 |cons a w=>
  have aa:Τ w:=by intro q hq;exact Ī q (by simp[hq])
  simp only[cP];exact⟨fun h↦(Nat.ne_of_gt (Α aa)) h|>.elim,by simp⟩
lemma cY{w:Ŀ ℕ}(Ī:Τ w):ć w=É w↔w=[1]:=by
 cases w with
 |nil=>simp
 |cons a w=>
  have ha:1≤a:=Ī a (by simp);have aa:Τ w:=by intro q hq;exact Ī q (by simp[hq])
  have H7:0<É w:=Α aa;constructor
  ·intro h;simp only[cP,b8]at h;have Zs:É w≤a*É w:=by simpa only[bY]using n' (É w) ha
   have zR:a*É w=É w:=by omega
   have rB:ć w=0:=by omega
   have Rt:a=1:=by apply Nat.mul_right_cancel H7;simpa only[bY]using zR
   have hw:w=[]:=(cj aa).1 rB;simp[Rt,hw]
  ·intro h;rcases List.cons.inj h with⟨rfl,rfl⟩;simp
lemma fu{w v:Ŀ ℕ}(hw:Τ w)(hv:Τ v)(v2:Ź w=Ź v)(AT:w.length%2=v.length%2):w=v:=by
 induction w generalizing v with
 |nil=>
  cases v with
  |nil=>rfl
  |cons b v=>
   have aa:Τ v:=by intro q hq;exact hv q (by simp[hq])
   have H7:=Α aa;have D6:0=É v:=by have:=a8 fj v2;simpa[Ź,ć,É]using this
   omega
 |cons a w ih=>
  cases v with
  |nil=>
   have aa:Τ w:=by intro q hq;exact hw q (by simp[hq])
   have H7:=Α aa;have D6:É w=0:=by have:=a8 fj v2;simpa[Ź,ć,É]using this
   omega
  |cons b v=>
   have ha:0<a:=hw a (by simp);have hb:0<b:=hv b (by simp);have yP:Τ w:=by intro q hq;exact hw q (by simp[hq])
   have yQ:Τ v:=by intro q hq;exact hv q (by simp[hq])
   have UV:=Α yP;have UW:=Α yQ;have dB:É w=É v:=by have:=a8 fj v2;simpa[Ź,ć,É]using this
   have t4:a*É w+ć w=b*É v+ć v:=by have:=a8 Fp v2;simpa[Ź,ć,É]using this
   rcases Gd a b with tH|tH|tH
   ·have zR:a*É w+É w≤b*É v:=by rw[dB];simpa[Tn]using n' (É v) (Jr tH)
    have SW:=bz yP;have Hp:ć w=É w:=by omega
    have Hq:ć v=0:=by omega
    have Wz:=(cY yP).1 Hp;have WF:=(cj yQ).1 Hq;subst w;subst v;simp at AT
   ·subst b;have rB:ć w=ć v:=by rw[dB]at t4;exact Nat.add_left_cancel t4
    have FI:Ź w=Ź v:=by
     apply Prod.ext;·simpa[ć]using rB
     ·simpa[É]using dB
    have Ci:w.length%2=v.length%2:=by simp only[ss]at AT;omega
    have:=ih yP yQ FI Ci;simp[this]
   ·have zR:b*É v+É v≤a*É w:=by rw[←dB];simpa[Tn]using n' (É w) (Jr tH)
    have SX:=bz yQ;have Hq:ć v=É v:=by omega
    have Hp:ć w=0:=by omega
    have WE:=(cY yQ).1 Hq;have WA:=(cj yP).1 Hp;subst w;subst v;simp at AT
end A0
lemma xs(w v:Ŀ ℕ):qA (w++v)=qA w*qA v+qB w*qC v∧qB (w++v)=qA w*qB v+qB w*qD v∧qC (w++v)=qC w*qA v+qD w*qC v∧qD (w++v)=qC w*qB v+qD w*qD v:=by induction w with|nil=>simp|cons a u ih=>obtain⟨h1,h2,h3,h4⟩:=ih;refine⟨?_,?_,?_,?_⟩<;>·simp only[Jw,t3,nJ,nI,kT,h1,h2,h3,h4];try ring
lemma zI{w:Ŀ ℕ}(Ī:∀a∈w,0<a)(yt:w≠[]):qA w≤qB w∧qC w≤qD w:=by
 induction w with
 |nil=>exact absurd rfl yt
 |cons a u ih=>
  have ha:0<a:=Ī a (by simp);have Fe:(1:ℤ)≤(a:ℤ):=by exact_mod_cast ha
  have aa:∀b∈u,0<b:=fun b hb=>Ī b (by simp[hb]);rcases z6 u []with rfl|hu;·refine⟨by simp,?_⟩;simp only[nI,kT,Mc,Mb,Ma,L'];linarith
  ·obtain⟨h1,h2⟩:=ih aa hu;refine⟨by simpa using h2,?_⟩;simp only[nI,kT];have aI:=Î h2 (by linarith:(0:ℤ)≤(a:ℤ));linarith
lemma B_{w:Ŀ ℕ}(Ī:∀a∈w,0<a):qC w≤qD w:=by
 rcases z6 w []with rfl|yt;·simp
 ·exact(zI Ī yt).2
lemma ea(w:Ŀ ℕ):(A0.ć w:ℤ)=qB w∧(A0.É w:ℤ)=qD w:=by
 induction w with
 |nil=>simp
 |cons a u ih=>
  obtain⟨h1,h2⟩:=ih;refine⟨?_,?_⟩;·rw[A0.cP,nJ,h2]
  ·rw[A0.b8,kT];push_cast;rw[h1,h2]
lemma qj{w v:Ŀ ℕ}(hw:∀a∈w,0<a)(hv:∀a∈v,0<a):A0.É w*A0.É v≤A0.É (w++v):=by
 have se:(A0.É w:ℤ)*(A0.É v:ℤ)≤(A0.É (w++v):ℤ):=by rw[(ea w).2,(ea v).2,(ea (w++v)).2,(xs w v).2.2.2];obtain⟨-,-,hCw,-,-⟩:=a_ hw;obtain⟨-,hBv,-,-,-⟩:=a_ hv;have:=ï hCw hBv;linarith
 exact_mod_cast se
lemma p8{w:Ŀ ℕ}(hw:∀a∈w,0<a){m:ℕ}(hm:0< m){Rw:ℝ}{T:aK (Ŀ ℕ)}(hT:∀v∈T,v.length=m∧(∀a∈v,0<a)∧((A0.É (w++v):ℝ)≤Rw)):(T.card:ℝ)*(A0.É w:ℝ)^2≤4*Rw^2:=by
 have LM:0<A0.É w:=A0.Α hw;have zw:(0:ℝ)<(A0.É w:ℝ):=by exact_mod_cast LM
 rcases T.eq_empty_or_nonempty with rfl|yt;·simp;positivity
 obtain⟨v0,Je⟩:=yt;have jE:∀v∈T,(A0.É w:ℝ)*(A0.É v:ℝ)≤Rw:=by
  intro v hv;obtain⟨-,PN,lq⟩:=hT v hv;have h1:=qj hw PN;have h2:((A0.É w*A0.É v:ℕ):ℝ)≤(A0.É (w++v):ℝ):=by exact_mod_cast h1
  push_cast at h2;linarith
 have Mz:∀v∈T,1≤A0.É v:=by intro v hv;exact A0.Α (hT v hv).2.1
 obtain⟨N,IC⟩:∃N:ℕ,N=⌊Rw/(A0.É w:ℝ)⌋₊:=⟨_,rfl⟩;have gM:∀v∈T,A0.É v≤N:=by
  intro v hv;have h:=jE v hv;have h':(A0.É v:ℝ)≤Rw/(A0.É w:ℝ):=by rw[gd zw];linarith
  rw[IC];exact Sw (by exact_mod_cast h')
 have Vt:1≤N:=û (Mz v0 Je) (gM v0 Je);have Aq:T.card≤(N+1)*(N+1):=by have FQ:=Finset.card_le_card_of_injOn (f:=fun v=>(A0.ć v,A0.É v)) (s:=T) (t:=(õ (N+1))×ˢ(õ (N+1))) (by intro v hv;have h1:A0.ć v<N+1:=l3 ((A0.bz (hT v hv).2.1).trans (gM v hv));have h2:A0.É v<N+1:=l3 (gM v hv);exact Finset.mem_product.mpr ⟨aY.mpr h1,aY.mpr h2⟩) (by intro v hv v' PP xz;simp only[ew]at hv PP;have e1:(A0.Ź v).1=(A0.Ź v').1:=a8 fj xz;have e2:(A0.Ź v).2=(A0.Ź v').2:=a8 Fp xz;exact A0.fu (hT v hv).2.1 (hT v' PP).2.1 (Prod.ext e1 e2) (by rw[(hT v hv).1,(hT v' PP).1]));simpa[Finset.card_product]using FQ
 have hRD:(1:ℝ)≤Rw/(A0.É w:ℝ):=by rw[IC]at Vt;exact Nat.one_le_floor_iff _|>.mp Vt
 have hNR:(N:ℝ)≤Rw/(A0.É w:ℝ):=by rw[IC];exact yi (by linarith)
 have NT:(T.card:ℝ)≤((N:ℝ)+1)^2:=by
  have h:(T.card:ℝ)≤(((N+1)*(N+1):ℕ):ℝ):=by exact_mod_cast Aq
  push_cast at h;nlinarith[h]
 have h1N:(1:ℝ)≤(N:ℝ):=by exact_mod_cast Vt
 have aI:((N:ℝ)+1)^2≤4*(Rw/(A0.É w:ℝ))^2:=by
  have h2:((N:ℝ)+1)≤2*(Rw/(A0.É w:ℝ)):=by linarith
  have h3:(0:ℝ)≤(N:ℝ)+1:=by positivity
  nlinarith[mul_self_le_mul_self h3 h2]
 have nX:(T.card:ℝ)≤4*(Rw/(A0.É w:ℝ))^2:=û NT aI;have hDne:(A0.É w:ℝ)≠0:=Ϸ zw;calc(T.card:ℝ)*(A0.É w:ℝ)^2≤(4*(Rw/(A0.É w:ℝ))^2)*(A0.É w:ℝ)^2:=by exact ę nX (by positivity)
 _=4*Rw^2:=by field_simp
lemma j7{w:Ŀ ℕ}(hw:∀a∈w,0<a):|A0.Ã w 1-A0.Ã w 0|=1/(((qC w:ℝ)+(qD w:ℝ))*(qD w:ℝ)):=by rw[bb hw (by norm_num:(0:ℝ)≤1) (jv (0:ℝ))];norm_num
lemma kw{w:Ŀ ℕ}(hw:∀a∈w,0<a):1/(qD w:ℝ)^2≤2*|A0.Ã w 1-A0.Ã w 0|:=by
 obtain⟨-,-,hC,hD,-⟩:=a_ hw;have IQ:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have VW:(qC w:ℝ)≤(qD w:ℝ):=by exact_mod_cast B_ hw
 rw[j7 hw,mul_one_div,bD (xI zw 2) (a0 (by linarith) zw)];nlinarith
lemma rj{d:ℕ}(W:aK (Ŀ ℕ))(hW:∀w∈W,w.length=d∧∀a∈w,0<a):∑w∈W,|A0.Ã w 1-A0.Ã w 0|≤35/8:=by
 have aI:∀w∈W,|A0.Ã w 1-A0.Ã w 0|≤(35/8)*|A0.Ã w (1/4)-A0.Ã w (3/4)|:=by
  intro w hw;have ER:=(hW w hw).2;obtain⟨-,-,hC,hD,-⟩:=a_ ER;have IQ:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
  have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
  have VW:(qC w:ℝ)≤(qD w:ℝ):=by exact_mod_cast B_ ER
  have e2:|A0.Ã w (1/4)-A0.Ã w (3/4)|=(1/2)/(((qC w:ℝ)*(1/4)+(qD w:ℝ))*((qC w:ℝ)*(3/4)+(qD w:ℝ))):=by rw[bb ER (by norm_num) (by norm_num)];norm_num
  rw[j7 ER,e2];set X:ℝ:=((qC w:ℝ)+(qD w:ℝ))*(qD w:ℝ)with LD;set Y:ℝ:=((qC w:ℝ)*(1/4)+(qD w:ℝ))*((qC w:ℝ)*(3/4)+(qD w:ℝ))with LC;have hX:(0:ℝ)<X:=by rw[LD];nlinarith
  have hY:(0:ℝ)<Y:=by rw[LC];nlinarith
  have rB:Y≤(35/16)*X:=by rw[LD,LC];nlinarith
  rw[bT hX];have zP:(35:ℝ)/8*((1/2)/Y)*X=(35*X)/(16*Y):=by field_simp;ring
  rw[zP,gd (by linarith)];linarith
 have pv:(W:ū (Ŀ ℕ)).PairwiseDisjoint (fun w=>A0.Ä w):=by intro x hx y hy wv;exact A0.ş (by rw[(hW x hx).1,(hW y hy).1]) (hW x hx).2 (hW y hy).2 wv
 have mD:∀w∈W,Í (A0.Ä w):=fun w _=>A0.ķ w;have ds:(⋃w∈W,A0.Ä w)⊆Ï (0:ℝ) 1:=by intro x hx;simp only[bB,exists_prop]at hx;obtain⟨w,hw,X8⟩:=hx;exact A0.iZ (hW w hw).2 (A0.Ψ (hW w hw).2 X8)
 have Nj:∑w∈W,volume (A0.Ä w)≤1:=by
  rw[←I8 pv mD];calc volume (⋃w∈W,A0.Ä w)≤volume (Ï (0:ℝ) 1):=Ğ ds
  _=1:=by simp
 have Kn:∑w∈W,|A0.Ã w (1/4)-A0.Ã w (3/4)|≤1:=by
  have h1:À (∑w∈W,|A0.Ã w (1/4)-A0.Ã w (3/4)|)≤1:=by rw[ENNReal.ofReal_sum_of_nonneg (fun w _=>ĥ _)];refine û (Ķ ?_) Nj;intro w hw;exact fH (hW w hw).2
  have h2:À (∑w∈W,|A0.Ã w (1/4)-A0.Ã w (3/4)|)≤À 1:=by simpa using h1
  exact(yn (by norm_num)).mp h2
 calc∑w∈W,|A0.Ã w 1-A0.Ã w 0|≤∑w∈W,(35/8)*|A0.Ã w (1/4)-A0.Ã w (3/4)|:=Ķ aI
 _=(35/8)*∑w∈W,|A0.Ã w (1/4)-A0.Ã w (3/4)|:=by rw[iN]
 _≤(35/8)*1:=by exact Î Kn (by norm_num)
 _=35/8:=by norm_num
lemma th{ι:Type*}(T:aK ι)(c:ι→ℂ)(I:ι→ℂ)(B:ℝ)(hc:∀i,‖c i‖≤1)(hI:∀i∈T,‖I i‖≤B):‖∑i∈T,c i*I i‖≤(T.card:ℝ)*B:=by
 refine û (cQ _ _) ?_;have hb:∀i∈T,‖c i*I i‖≤B:=by
  intro i hi;rw[br];calc‖c i‖*‖I i‖≤1*B:=ό (hc i) (hI i hi) (ĭ _) Ϯ
  _=B:=bY B
 calc∑i∈T,‖c i*I i‖≤∑_i∈T,B:=Ķ hb
 _=(T.card:ℝ)*B:=by rw[je,qW]
lemma tL{w:Ŀ ℕ}(hw:∀a∈w,0<a){m:ℕ}(hm:0< m){ε Rw:ℝ}(d5:0<ε){n:ℕ}(hn:0<n){Q:ℤ}(hQ:Q≠0)(hR:Rw^2≤ε*(n:ℝ)*|(Q:ℝ)|){T:aK (Ŀ ℕ)}(c:Ŀ ℕ→ℂ)(hc:∀v,‖c v‖≤1)(hT:∀v∈T,v.length=m∧(∀a∈v,0<a)∧((A0.É (w++v):ℝ)≤Rw)):‖∑v∈T,c v*∫α in(A0.Ã (w++v) 0)..(A0.Ã (w++v) 1),A0.Ů ((n:ℝ)*(Q:ℝ)) α‖≤3*ε*|A0.Ã w 1-A0.Ã w 0|:=by
 have hQR:(0:ℝ)< |(Q:ℝ)|:=abs_pos.mpr (sP.mpr hQ);have Ur:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
 have hK:((n:ℝ)*(Q:ℝ))≠0:=bC (Ϸ Ur) (sP.mpr hQ);have R0:|(n:ℝ)*(Q:ℝ)|=(n:ℝ)*|(Q:ℝ)|:=by rw[Ϗ,bA Ur]
 have YL:(0:ℝ)<(n:ℝ)*|(Q:ℝ)|:=a0 Ur hQR;have Qn:(0:ℝ)<Ż:=uZ;have Ps:=th T c (fun v=>∫α in(A0.Ã (w++v) 0)..(A0.Ã (w++v) 1),A0.Ů ((n:ℝ)*(Q:ℝ)) α) (1/(Ż*((n:ℝ)*|(Q:ℝ)|))) hc (by intro v _;rw[←R0];exact A0.gj _ _ _ hK);refine û Ps ?_;have hDq:(A0.É w:ℝ)=(qD w:ℝ):=by exact_mod_cast a8 (fun z:ℤ=>(z:ℝ)) (ea w).2
 have A':=p8 hw hm hT;rw[hDq]at A';obtain⟨-,-,-,hD,-⟩:=a_ hw;have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have VR:(0:ℝ)<(qD w:ℝ)^2:=xI zw 2;have NU:(T.card:ℝ)≤4*(ε*(n:ℝ)*|(Q:ℝ)|)/(qD w:ℝ)^2:=by rw[gd VR];nlinarith[A',hR]
 have wV:=kw hw;have QD:(0:ℝ)≤|A0.Ã w 1-A0.Ã w 0|:=ĥ _;have YK:((n:ℝ)*|(Q:ℝ)|)≠0:=Ϸ YL;have YJ:(Ż:ℝ)≠0:=Ϸ Qn;have YI:((qD w:ℝ))≠0:=Ϸ zw;calc(T.card:ℝ)*(1/(Ż*((n:ℝ)*|(Q:ℝ)|)))≤(4*(ε*(n:ℝ)*|(Q:ℝ)|)/(qD w:ℝ)^2)*(1/(Ż*((n:ℝ)*|(Q:ℝ)|))):=by exact ę NU (by positivity)
 _=(4*ε/Ż)*(1/(qD w:ℝ)^2):=by field_simp
 _≤(4*ε/Ż)*(2*|A0.Ã w 1-A0.Ã w 0|):=by exact Î wV (by positivity)
 _≤3*ε*|A0.Ã w 1-A0.Ã w 0|:=by
  have h8:(8:ℝ)≤3*Ż:=by linarith[Real.pi_gt_three]
  have zP:(4*ε/Ż)*(2*|A0.Ã w 1-A0.Ã w 0|)=(8*ε*|A0.Ã w 1-A0.Ã w 0|)/Ż:=by field_simp;ring
  rw[zP,bT Qn];nlinarith[ï d5.le QD,h8]
lemma ϲ{w:Ŀ ℕ}(Ī:∀q∈w,0<q){x y:ℝ}(hx:0≤x)(hy:0≤y):A0.Ã w x-A0.Ã w y=((-1:ℝ)^w.length*(x-y))/(((qC w:ℝ)*x+(qD w:ℝ))*((qC w:ℝ)*y+(qD w:ℝ))):=by
 obtain⟨-,-,hC,hD,-⟩:=a_ Ī;have IQ:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have Kt:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith
 have W5:(0:ℝ)<(qC w:ℝ)*y+(qD w:ℝ):=by nlinarith
 have NJ:((qA w:ℝ)*(qD w:ℝ)-(qB w:ℝ)*(qC w:ℝ))=(-1:ℝ)^w.length:=by
  have h:=BZ w;have h':(((qA w*qD w-qB w*qC w:ℤ)):ℝ)=(((-1:ℤ)^w.length:ℤ):ℝ):=by rw[h]
  push_cast at h';linarith
 rw[cO Ī hx,cO Ī hy,←NJ];field_simp;ring
lemma f9{w:Ŀ ℕ}(Ī:∀a∈w,0<a):A0.ã w=jt (A0.Ã w 0) (A0.Ã w 1):=by
 obtain⟨-,-,hC,hD,-⟩:=a_ Ī;have IQ:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 refine Xz ?_ ?_
 ·rintro z⟨x,hx,rfl⟩;have Kt:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith[hx.1]
  have sg:(0:ℝ)<(qC w:ℝ)*0+(qD w:ℝ):=by nlinarith
  have E':(0:ℝ)<(qC w:ℝ)*1+(qD w:ℝ):=by nlinarith
  rcases L3 w.length with he|ho
  ·have hs:((-1:ℝ))^w.length=1:=he.neg_one_pow;refine Sv.mpr (Or.inl ⟨?_,?_⟩)
   ·have h:=ϲ Ī hx.1 (jv (0:ℝ));rw[hs]at h;have:(0:ℝ)≤A0.Ã w x-A0.Ã w 0:=by rw[h];exact cD (by linarith[hx.1]) (ka (a0 Kt sg))
    linarith
   ·have h:=ϲ Ī (Ϯ) hx.1;rw[hs]at h;have:(0:ℝ)≤A0.Ã w 1-A0.Ã w x:=by rw[h];exact cD (by linarith[hx.2]) (ka (a0 E' Kt))
    linarith
  ·have hs:((-1:ℝ))^w.length=-1:=ho.neg_one_pow;refine Sv.mpr (Or.inr ⟨?_,?_⟩)
   ·have h:=ϲ Ī hx.1 (Ϯ);rw[hs]at h;have:(0:ℝ)≤A0.Ã w x-A0.Ã w 1:=by rw[h];exact cD (by linarith[hx.2]) (ka (a0 Kt E'))
    linarith
   ·have h:=ϲ Ī (jv (0:ℝ)) hx.1;rw[hs]at h;have:(0:ℝ)≤A0.Ã w 0-A0.Ã w x:=by rw[h];exact cD (by linarith[hx.1]) (ka (a0 sg Kt))
    linarith
 ·have Ic:Wk (A0.Ã w '' Ï (0:ℝ) 1):=isPreconnected_Icc.image _ (fP Ī);exact Ic.ordConnected.uIcc_subset ⟨0,by norm_num,rfl⟩ ⟨1,by norm_num,rfl⟩
lemma bP{w:Ŀ ℕ}(Ī:∀a∈w,0<a):volume (A0.ã w)=volume (A0.Ä w):=by
 refine xg ?_ (Ğ (A0.Ψ Ī));have yY:volume ({A0.Ã w 0,A0.Ã w 1}:ū ℝ)=0:=(Set.toFinite _).measure_zero volume;have ds:A0.ã w\{A0.Ã w 0,A0.Ã w 1}⊆A0.Ã w '' Â (0:ℝ) 1:=by
  rintro z⟨OS,SL⟩;obtain⟨x,hx,rfl⟩:=OS;have qe:x≠0:=by rintro rfl;exact SL (by simp)
  have tt:x≠1:=by rintro rfl;exact SL (by simp)
  exact⟨x,⟨cC hx.1 (Ne.symm qe),cC hx.2 tt⟩,rfl⟩
 calc volume (A0.ã w)=volume (A0.ã w\{A0.Ã w 0,A0.Ã w 1}):=(measure_diff_null yY).symm
 _≤volume (A0.Ã w '' Â (0:ℝ) 1):=Ğ ds
 _≤volume (A0.Ä w):=Ğ (i9 Ī)
lemma kE{ε:ℝ}(d5:0<ε){n d k:ℕ}(hn:0<n)(UY:d<k)(W:aK (Ŀ ℕ))(Q:Ŀ ℕ→ℤ)(R:Ŀ ℕ→ℝ)(S:Ŀ ℕ→aK (Ŀ ℕ))(c:Ŀ ℕ→Ŀ ℕ→ℂ)(hW:∀w∈W,w.length=d∧∀a∈w,0<a)(hQ:∀w∈W,Q w≠0)(hR:∀w∈W,(R w)^2≤ε*(n:ℝ)*|(Q w:ℝ)|)(hS:∀w∈W,∀v∈S w,v.length=k-d∧(∀a∈v,0<a)∧((A0.É (w++v):ℝ)≤R w))(hc:∀w v,‖c w v‖≤1):∑w∈W,‖∑v∈S w,c w v*∫α in(A0.Ã (w++v) 0)..(A0.Ã (w++v) 1),A0.Ů ((n:ℝ)*(Q w:ℝ)) α‖≤14*ε:=by
 have hm:0<k-d:=by omega
 have tw:=rj (d:=d) W hW;calc∑w∈W,‖∑v∈S w,c w v*∫α in(A0.Ã (w++v) 0)..(A0.Ã (w++v) 1),A0.Ů ((n:ℝ)*(Q w:ℝ)) α‖≤∑w∈W,3*ε*|A0.Ã w 1-A0.Ã w 0|:=Ķ (fun w hw=>tL (hW w hw).2 hm d5 hn (hQ w hw) (hR w hw) (c w) (hc w) (hS w hw))
 _=3*ε*∑w∈W,|A0.Ã w 1-A0.Ã w 0|:=by rw[iN]
 _≤3*ε*(35/8):=by exact Î tw (by positivity)
 _≤14*ε:=by linarith
lemma jk{u:Ŀ ℕ}(hu:∀a∈u,0<a)(he:Even u.length):A0.Ã u 0≤A0.Ã u 1:=by
 obtain⟨-,-,hC,hD,-⟩:=a_ hu;have IQ:(0:ℝ)≤(qC u:ℝ):=by exact_mod_cast hC
 have zw:(0:ℝ)<(qD u:ℝ):=by exact_mod_cast hD
 have E':(0:ℝ)<(qC u:ℝ)*1+(qD u:ℝ):=by nlinarith
 have sg:(0:ℝ)<(qC u:ℝ)*0+(qD u:ℝ):=by nlinarith
 have h:=ϲ hu (Ϯ) (jv (0:ℝ));rw[he.neg_one_pow]at h;have rC:(0:ℝ)≤A0.Ã u 1-A0.Ã u 0:=by rw[h];exact cD (by norm_num) (ka (a0 E' sg))
 linarith
lemma jI{u:Ŀ ℕ}(hu:∀a∈u,0<a)(ho:Odd u.length):A0.Ã u 1≤A0.Ã u 0:=by
 obtain⟨-,-,hC,hD,-⟩:=a_ hu;have IQ:(0:ℝ)≤(qC u:ℝ):=by exact_mod_cast hC
 have zw:(0:ℝ)<(qD u:ℝ):=by exact_mod_cast hD
 have E':(0:ℝ)<(qC u:ℝ)*1+(qD u:ℝ):=by nlinarith
 have sg:(0:ℝ)<(qC u:ℝ)*0+(qD u:ℝ):=by nlinarith
 have h:=ϲ hu (jv (0:ℝ)) (Ϯ);rw[ho.neg_one_pow]at h;have rC:(0:ℝ)≤A0.Ã u 0-A0.Ã u 1:=by rw[h];exact cD (by norm_num) (ka (a0 sg E'))
 linarith
namespace B5
open A2
lemma hO{w:Ŀ ℕ}(hw:w≠[])(Ī:∀a∈w,0<a):A0.Ä w⊆jP (0:ℝ) 1:=by
 cases w with
 |nil=>exact absurd rfl hw
 |cons q qs=>
  intro x hx;have hq:0<q:=Ī q (by simp);have h1:x∈A0.ó q:=hx.1;rw[A0.ó]at h1;have DM:(0:ℝ)<1/((q+1:ℕ):ℝ):=by positivity
  have nW:(1:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  refine⟨V8 DM h1.1,û h1.2 ?_⟩;rw[rT (by linarith)];exact nW
lemma bF{w:Ŀ ℕ}{α:ℝ}(hw:w≠[])(Ī:∀a∈w,0<a)(š:α∈A0.Ä w)(ö:Ð α):α∈Â (0:ℝ) 1:=by have h:=hO hw Ī š;refine⟨h.1,cC h.2 ?_⟩;intro h1;exact ö ⟨1,by rw[h1];norm_num⟩
lemma jL{w:Ŀ ℕ}{α:ℝ}(pS:α∈Â (0:ℝ) 1)(ö:Ð α)(š:α∈A0.Ä w):∀i(h:i<w.length),Ú α i=w[i]'h:=by
 have Ho:∀k:ℕ,A0.ī k α∈Â (0:ℝ) 1:=by intro k;rw[←B9.db];exact Ċ pS ö k
 intro i h;rw[B9.lM];exact(B9.qv w α Ho).1 š i h
end B5
namespace C5
open A2 B5
def t6(p:ℕ×ℕ)(a:ℕ):ℕ×ℕ:=(a*p.1+p.2,p.1)
def aL(w:Ŀ ℕ):ℕ×ℕ:=w.foldl t6 (1,0)
def ϙ(w:Ŀ ℕ):ℕ:=(aL w).1
def Ÿ(α:ℝ)(d:ℕ):Ŀ ℕ:=bX (fun i:Ľ d=>Ú α i)
@[simp]lemma vn(α:ℝ)(d:ℕ):(Ÿ α d).length=d:=by simp[Ÿ]
lemma fm(α:ℝ)(d:ℕ)(i:ℕ)(h:i<(Ÿ α d).length):(Ÿ α d)[i]=Ú α i:=by simp[Ÿ]
lemma i4(α:ℝ):∀d:ℕ,aL (Ÿ α d)=(ô α d,oc α d)
|0=>rfl
|(d+1)=>by
 have ap:Ÿ α (d+1)=Ÿ α d++[Ú α d]:=by rw[Ÿ,List.ofFn_succ',List.concat_eq_append];simp[Ÿ]
 rw[aL,ap,I_];have IG:(Ÿ α d).foldl t6 (1,0)=(ô α d,oc α d):=i4 α d;rw[IG];simp only[List.foldl_cons,List.foldl_nil,t6];rw[vq α d];rfl
lemma ei(α:ℝ)(d:ℕ):ϙ (Ÿ α d)=ô α d:=by rw[ϙ,i4]
lemma p2{α:ℝ}{w:Ŀ ℕ}{d:ℕ}(cM:w.length=d)(pX:∀i(h:i<w.length),Ú α i=w[i]'h):w=Ÿ α d:=by
 apply yy;·rw[cM,vn]
 ·intro i h1 h2;rw[fm];exact(pX i h1).symm
lemma zc{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α){i d:ℕ}(h:i<d):Ú α i≤ô α d:=by
 have h1:Ú α i≤Ú α i*ô α i:=Nat.le_mul_of_pos_right _ (F9 š ö i);have h2:Ú α i*ô α i≤ô α (i+1):=by rw[vq];exact á _ _
 exact û (û h1 h2) (A1.Eo š ö h)
lemma pN{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(d:ℕ):α∈A0.Ä (Ÿ α d):=by
 have Ho:∀k:ℕ,A0.ī k α∈Â (0:ℝ) 1:=by intro k;rw[←B9.db];exact Ċ š ö k
 refine(B9.qv (Ÿ α d) α Ho).2 ?_;intro i h;rw[fm,←B9.lM]
end C5
namespace A7
lemma zb{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n j R:ℕ)(CE:R+1≤j)(v:ℕ→ℕ)(hv:∀t,t<2*R→v t=Ú α (j+t-R)):∀d,d≤R+1→∃m:ℤ,į α n (j-d)=((dt R v d).1:ℝ)*į α n j+((dt R v d).2:ℝ)*ù α n j+(m:ℝ):=by
 have se:∀d:ℕ,(d≤R+1→∃m:ℤ,į α n (j-d)=((dt R v d).1:ℝ)*į α n j+((dt R v d).2:ℝ)*ù α n j+(m:ℝ))∧(d+1≤R+1→∃m:ℤ,į α n (j-(d+1))=((dt R v (d+1)).1:ℝ)*į α n j+((dt R v (d+1)).2:ℝ)*ù α n j+(m:ℝ)):=by
  intro d;induction d with
  |zero=>
   constructor;·intro _;refine⟨0,?_⟩;have hc:dt R v 0=((1:ℤ),(0:ℤ)):=rfl;rw[show j-0=j from rfl,hc];push_cast;ring
   ·intro _;refine⟨0,?_⟩;have hc:dt R v (0+1)=((0:ℤ),(1:ℤ)):=rfl;rw[hc,rg α n j (by omega),show j-(0+1)=j-1 from rfl];push_cast;ring
  |succ d ih=>
   refine⟨ih.2,?_⟩;intro hR;obtain⟨m1,xw⟩:=ih.1 (by omega);obtain⟨m2,zS⟩:=ih.2 (by omega);obtain⟨k,hk⟩:∃k,j-d-2=k:=⟨_,rfl⟩;have ek0:j-(d+1+1)=k:=by omega
   have ek1:j-(d+1)=k+1:=by omega
   have ek2:j-d=k+2:=by omega
   obtain⟨m0,Cr⟩:=of š ö n (k+1);have GZ:v (R-d-1)=Ú α (k+1):=by rw[hv (R-d-1) (by omega)];congr 1;omega
   have ty:ù α n (k+1)=į α n k:=rfl;have Uz:į α n (k+2)=į α n k-(v (R-d-1):ℝ)*į α n (k+1)+(m0:ℝ):=by rw[GZ,show k+2=k+1+1 from rfl,Cr,ty]
   rw[ek2]at xw;rw[ek1]at zS;have hc:dt R v (d+1+1)=((dt R v d).1+(v (R-d-1):ℤ)*(dt R v (d+1)).1,(dt R v d).2+(v (R-d-1):ℤ)*(dt R v (d+1)).2):=rfl;refine⟨m1+(v (R-d-1):ℤ)*m2-m0,?_⟩;have aI:į α n k=į α n (k+2)+(v (R-d-1):ℝ)*į α n (k+1)-(m0:ℝ):=by rw[Uz];ring
   rw[ek0,aI,xw,zS,hc];push_cast;ring
 exact fun d hd=>(se d).1 hd
def pk(R:ℕ)(v:ℕ→ℕ)(i:ℕ):ℤ×ℤ:=if R+1≤ i then ue R v (i-(R+1))else dt R v (R+1-i)
def r_(R:ℕ)(c:Ľ (2*R+2)→ℤ)(w:Ľ (2*R)→ℕ):ℤ:=∑i:Ľ (2*R+2),c i*(pk R (ad R w) (i:ℕ)).1
def r9(R:ℕ)(c:Ľ (2*R+2)→ℤ)(w:Ľ (2*R)→ℕ):ℤ:=∑i:Ľ (2*R+2),c i*(pk R (ad R w) (i:ℕ)).2
end A7
namespace B2
open A2 B5 C5
lemma qS(α:ℝ){m d:ℕ}(h:m≤d):(Ÿ α d).take m=Ÿ α m:=by
 apply yy;·simp[h]
 ·intro i h1 h2;rw[List.getElem_take,fm,fm]
lemma dd{w:Ŀ ℕ}{d:ℕ}(cM:w.length=d)(Ī:∀a∈w,0<a){α:ℝ}(š:α∈A0.Ä w)(ö:Ð α)(sg:0<d){m:ℕ}(hm:m≤d):(ô α m:ℝ)=(ϙ (w.take m):ℝ):=by
 have Mx:w≠[]:=by intro yZ;rw[yZ]at cM;simp at cM;omega
 have pS:α∈Â (0:ℝ) 1:=bF Mx Ī š ö;have pX:=jL pS ö š;have lK:w=Ÿ α d:=p2 cM pX;rw[lK,qS α hm,ei]
lemma sv(w:Ŀ ℕ):((aL w).1:ℤ)=qD w∧((aL w).2:ℤ)=qC w:=by
 induction w using List.reverseRecOn with
 |nil=>exact⟨rfl,rfl⟩
 |append_singleton w a ih=>
  obtain⟨h1,h2⟩:=ih;have aI:aL (w++[a])=t6 (aL w) a:=by unfold aL;rw[I_];rfl
  obtain⟨hqA,hqB,YA,Yz⟩:=xs w [a];have Fe:qB ([a]:Ŀ ℕ)=1:=by simp
  have W_:qD ([a]:Ŀ ℕ)=(a:ℤ):=by simp
  have ZS:qA ([a]:Ŀ ℕ)=0:=by simp
  have ZR:qC ([a]:Ŀ ℕ)=1:=by simp
  constructor;·rw[aI];show(((a*(aL w).1+(aL w).2:ℕ)):ℤ)=qD (w++[a]);rw[Yz,Fe,W_];push_cast;rw[h1,h2];ring
  ·rw[aI];show(((aL w).1:ℤ))=qC (w++[a]);rw[YA,ZS,ZR,h1];ring
lemma jY(w:Ŀ ℕ):ϙ w=A0.É w:=by
 have h1:((aL w).1:ℤ)=qD w:=(sv w).1;have h2:((A0.É w:ℕ):ℤ)=qD w:=(ea w).2;have:((ϙ w:ℕ):ℤ)=((A0.É w:ℕ):ℤ):=by rw[ϙ,h1,h2]
 exact_mod_cast this
open scoped Classical in def bf(n dF eF dj:ℕ)(δ:ℝ):aK (Ŀ ℕ):=((q5 (fun _:Ľ dj=>î 1 ⌊Real.exp (ì*(dj:ℝ)+δ*ĉ n)⌋₊)).image (fun f=>bX f)).filter (fun w=>(Real.exp (ì*(dF:ℝ)-δ*ĉ n)≤(ϙ (w.take dF):ℝ)∧(ϙ (w.take dF):ℝ)≤Real.exp (ì*(dF:ℝ)+δ*ĉ n))∧(ϙ (w.take eF):ℝ)≤Real.exp (ì*(eF:ℝ)+δ*ĉ n)∧(Real.exp (ì*(dj:ℝ)-δ*ĉ n)≤(ϙ w:ℝ)∧(ϙ w:ℝ)≤Real.exp (ì*(dj:ℝ)+δ*ĉ n)))
lemma xU{d M:ℕ}{w:Ŀ ℕ}:w∈(q5 (fun _:Ľ d=>î 1 M)).image (fun f=>bX f)↔w.length=d∧∀a∈w,1≤a∧a≤M:=by
 constructor;·intro hw;obtain⟨f,hf,rfl⟩:=d0.mp hw;rw[iL]at hf;refine⟨by simp,?_⟩;intro a ha;rw[BQ]at ha;obtain⟨i,rfl⟩:=ha;have:=c6.mp (hf i);omega
 ·rintro⟨cM,Ec⟩;rw[d0];refine⟨fun i:Ľ d=>w[(i:ℕ)]'(by omega),?_,?_⟩;·rw[iL];intro i;rw[c6];exact Ec _ (List.getElem_mem _)
  ·apply yy;·simp[cM]
   ·intro i h1 h2;simp
open scoped Classical in lemma el{n dF eF dj:ℕ}{δ:ℝ}{w:Ŀ ℕ}:w∈bf n dF eF dj δ↔(w.length=dj∧∀a∈w,1≤a∧a≤⌊Real.exp (ì*(dj:ℝ)+δ*ĉ n)⌋₊)∧((Real.exp (ì*(dF:ℝ)-δ*ĉ n)≤(ϙ (w.take dF):ℝ)∧(ϙ (w.take dF):ℝ)≤Real.exp (ì*(dF:ℝ)+δ*ĉ n))∧(ϙ (w.take eF):ℝ)≤Real.exp (ì*(eF:ℝ)+δ*ĉ n)∧(Real.exp (ì*(dj:ℝ)-δ*ĉ n)≤(ϙ w:ℝ)∧(ϙ w:ℝ)≤Real.exp (ì*(dj:ℝ)+δ*ĉ n))):=by unfold bf;rw[Ŗ,xU]
lemma uh{n dF eF dj:ℕ}{δ:ℝ}:∀w∈bf n dF eF dj δ,w.length=dj∧∀a∈w,0<a:=by intro w hw;obtain⟨⟨cM,Ec⟩,-⟩:=el.mp hw;exact⟨cM,fun a ha=>(Ec a ha).1⟩
lemma nN{n dF eF dj:ℕ}{δ:ℝ}(Te:dF≤eF)(Td:eF≤dj){α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(Yg:Real.exp (ì*(dF:ℝ)-δ*ĉ n)≤(ô α dF:ℝ)∧(ô α dF:ℝ)≤Real.exp (ì*(dF:ℝ)+δ*ĉ n))(Yf:(ô α eF:ℝ)≤Real.exp (ì*(eF:ℝ)+δ*ĉ n))(WD:Real.exp (ì*(dj:ℝ)-δ*ĉ n)≤(ô α dj:ℝ)∧(ô α dj:ℝ)≤Real.exp (ì*(dj:ℝ)+δ*ĉ n)):Ÿ α dj∈bf n dF eF dj δ∧α∈A0.Ä (Ÿ α dj):=by
 refine⟨?_,pN š ö dj⟩;rw[el];have Lh:∀m,m≤dj→(Ÿ α dj).take m=Ÿ α m:=fun m hm=>qS α hm;refine⟨⟨by simp,?_⟩,?_,?_,?_⟩;·intro a ha;rw[Ÿ,BQ]at ha;obtain⟨i,rfl⟩:=ha;refine⟨Ŭ š ö i,?_⟩;have h1:Ú α i≤ô α dj:=zc š ö i.isLt;have h2:ô α dj≤⌊Real.exp (ì*(dj:ℝ)+δ*ĉ n)⌋₊:=Sw WD.2;omega
 ·rw[Lh dF (û Te Td),ei];exact Yg
 ·rw[Lh eF Td,ei];exact Yf
 ·rw[ei];exact WD
lemma ks(n:ℕ){C₀ δ c₀:ℝ}(IX:∀j:ℕ,j≤2*ϭ n→volume.real {α∈Â (0:ℝ) 1|¬(Real.exp (ì*(j:ℝ)-δ*ĉ n)≤(ô α j:ℝ)∧(ô α j:ℝ)≤Real.exp (ì*(j:ℝ)+δ*ĉ n))}≤C₀*Real.exp (-c₀*ĝ (Ď n))){dF eF dj:ℕ}(Te:dF≤eF)(Td:eF≤dj)(h3:dj≤2*ϭ n):(volume (Â (0:ℝ) 1\⋃w∈bf n dF eF dj δ,A0.Ä w)).toReal≤3*(C₀*Real.exp (-c₀*ĝ (Ď n))):=by
 classical
  set wz:ℕ→ū ℝ:=fun j=>{α∈Â (0:ℝ) 1|¬(Real.exp (ì*(j:ℝ)-δ*ĉ n)≤(ô α j:ℝ)∧(ô α j:ℝ)≤Real.exp (ì*(j:ℝ)+δ*ĉ n))}with Tc;have yY:volume {α:ℝ|¬Ð α}=0:=by
   have fY:{α:ℝ|¬Ð α}=bt ((↑):ℚ→ℝ):=by ext x;simp[Ð]
   rw[fY];exact(Ι _).measure_zero volume
  have ds:Â (0:ℝ) 1\(⋃w∈bf n dF eF dj δ,A0.Ä w)⊆(wz dF∪wz eF∪wz dj)∪{α:ℝ|¬Ð α}:=by
   rintro α⟨š,YG⟩;by_cases ö:Ð α
   ·left;by_contra xy;simp only[Pg,not_or]at xy;obtain⟨⟨Jj,UO⟩,Zf⟩:=xy;have wa:Real.exp (ì*(dF:ℝ)-δ*ĉ n)≤(ô α dF:ℝ)∧(ô α dF:ℝ)≤Real.exp (ì*(dF:ℝ)+δ*ĉ n):=by by_contra hc;exact Jj ⟨š,hc⟩
    have Jl:Real.exp (ì*(eF:ℝ)-δ*ĉ n)≤(ô α eF:ℝ)∧(ô α eF:ℝ)≤Real.exp (ì*(eF:ℝ)+δ*ĉ n):=by by_contra hc;exact UO ⟨š,hc⟩
    have S6:Real.exp (ì*(dj:ℝ)-δ*ĉ n)≤(ô α dj:ℝ)∧(ô α dj:ℝ)≤Real.exp (ì*(dj:ℝ)+δ*ĉ n):=by by_contra hc;exact Zf ⟨š,hc⟩
    obtain⟨k2,U0⟩:=nN (n:=n) Te Td š ö wa Jl.2 S6;exact YG (L1 k2 U0)
   ·right;exact ö
  have lq:volume (Â (0:ℝ) 1\⋃w∈bf n dF eF dj δ,A0.Ä w)≤volume (wz dF)+volume (wz eF)+volume (wz dj):=by
   calc volume (Â (0:ℝ) 1\⋃w∈bf n dF eF dj δ,A0.Ä w)≤volume ((wz dF∪wz eF∪wz dj)∪{α:ℝ|¬Ð α}):=Ğ ds
   _≤volume (wz dF∪wz eF∪wz dj)+volume {α:ℝ|¬Ð α}:=e6 _ _
   _=volume (wz dF∪wz eF∪wz dj):=by rw[yY,dI]
   _≤volume (wz dF∪wz eF)+volume (wz dj):=e6 _ _
   _≤volume (wz dF)+volume (wz eF)+volume (wz dj):=ο (e6 _ _) gU
  have mb:∀j:ℕ,volume (wz j)≠⊤:=by intro j;refine ϕ ?_ (Ğ (fun x hx=>hx.1));rw[Ŷ];simp
  have nX:volume (wz dF)+volume (wz eF)+volume (wz dj)≠⊤:=vx.mpr ⟨vx.mpr ⟨mb dF,mb eF⟩,mb dj⟩;refine û (Ϡ nX lq) ?_;rw[EI (vx.mpr ⟨mb dF,mb eF⟩) (mb dj),EI (mb dF) (mb eF)];have wa:=IX dF (by omega);have Jl:=IX eF (by omega);have S6:=IX dj h3;simp only[Measure.real]at wa Jl S6;have e1:(volume (wz dF)).toReal≤C₀*Real.exp (-c₀*ĝ (Ď n)):=wa;have e2:(volume (wz eF)).toReal≤C₀*Real.exp (-c₀*ĝ (Ď n)):=Jl;have e3:(volume (wz dj)).toReal≤C₀*Real.exp (-c₀*ĝ (Ď n)):=S6;linarith
lemma ud{w:Ŀ ℕ}(Ī:∀a∈w,0<a):0<(volume (A0.Ä w)).toReal:=by
 have JN:volume (A0.Ä w)=volume (A0.ã w):=(bP Ī).symm;obtain⟨-,-,hC,hD,-⟩:=a_ Ī;have IQ:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have zw:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have cM:|A0.Ã w 1-A0.Ã w 0|=1/(((qC w:ℝ)+(qD w:ℝ))*(qD w:ℝ)):=j7 Ī;have EZ:0< |A0.Ã w 1-A0.Ã w 0|:=by rw[cM];positivity
 have WT:(A0.Ã w 0⊔A0.Ã w 1)-(A0.Ã w 0⊓A0.Ã w 1)=|A0.Ã w 1-A0.Ã w 0|:=by have h1:A0.Ã w 0⊔A0.Ã w 1=max (A0.Ã w 0) (A0.Ã w 1):=rfl;have h2:A0.Ã w 0⊓A0.Ã w 1=min (A0.Ã w 0) (A0.Ã w 1):=rfl;rw[h1,h2,max_sub_min_eq_abs,nk]
 rw[JN,f9 Ī,jt,tX,Ņ (by rw[WT];exact EZ.le)];rw[WT];exact EZ
lemma lV{w:Ŀ ℕ}(Ī:∀a∈w,0<a):∃β∈A0.Ä w,Ð β:=by
 by_contra WR;push_neg at WR;have ds:A0.Ä w⊆bt ((↑):ℚ→ℝ):=by intro x hx;have:=WR x hx;simpa[Ð]using this
 have h0:volume (A0.Ä w)=0:=œ ds ((Ι _).measure_zero volume);have:=ud Ī;rw[h0]at this;simp at this
end B2
namespace A8
lemma En(y:ℝ)(i:ℕ):Ú y (i+1)=Ú (Þ y) i:=by
 show⌊(È y (i+1))⁻¹⌋.toNat=⌊(È (Þ y) i)⁻¹⌋.toNat;have h:È y (i+1)=È (Þ y) i:=by show Þ^[i+1] y=Þ^[i] (Þ y);rw[Ġ]
 rw[h]
def ad(R:ℕ)(w:Ľ (2*R)→ℕ):ℕ→ℕ:=fun i=>if h:i<2*R then w ⟨i,h⟩else 0
def fQ(R:ℕ)(w:Ľ (2*R)→ℕ):ū ℝ:={y:ℝ|∀i,i<2*R→Ú y i=ad R w i}
def oF(R:ℕ)(w:Ľ (2*R)→ℕ):ℝ→ℝ:=(fQ R w).indicator (fun _=>(1:ℝ))
lemma pj(R:ℕ)(w:Ľ (2*R)→ℕ):∀y∈Â (0:ℝ) 1,(y∈fQ R w↔y∈A2.cylinder (2*R) (ad R w)):=by
 intro y hy;constructor;·intro h;exact⟨hy,h⟩
 ·intro h;exact h.2
lemma gL(R:ℕ)(w:Ľ (2*R)→ℕ):Í (fQ R w):=by
 have h:fQ R w=⋂i∈(Set.Iio (2*R)),{y:ℝ|Ú y i=ad R w i}:=by ext y;simp[fQ]
 rw[h];exact qc (nm _) (fun i _=>A1.Ų i (measurableSet_singleton _))
lemma vV(R:ℕ)(w:Ľ (2*R)→ℕ):Ç (oF R w):=(Ù.indicator (gL R w))
lemma Bn(R:ℕ)(w:Ľ (2*R)→ℕ)(y:ℝ):|oF R w y|≤2:=by
 unfold oF;by_cases h:y∈fQ R w;·rw[Ă h];norm_num
 ·rw[ă h];norm_num
lemma jX(α:ℝ)(m i:ℕ):Ú (È α m) i=Ú α (m+i):=by show⌊(È (È α m) i)⁻¹⌋.toNat=⌊(È α (m+i))⁻¹⌋.toNat;rw[C2.zU]
lemma wg(R j:ℕ)(hj:R≤j)(w:Ľ (2*R)→ℕ)(α:ℝ):oF R w (È α (j-R))=(A6.Dd R w j).indicator (fun _=>(1:ℝ)) α:=by
 have k2:È α (j-R)∈fQ R w↔α∈A6.Dd R w j:=by
  constructor
  ·intro h;show ê R α j=w;funext t;have ht:=h (t:ℕ) t.isLt;rw[jX]at ht;show Ú α (j+(t:ℕ)-R)=w t;have kz:j+(t:ℕ)-R=(j-R)+(t:ℕ):=by omega
   rw[kz,ht];simp[ad,t.isLt]
  ·intro h;have hw:ê R α j=w:=h;intro i hi;rw[jX];have kz:(j-R)+i=j+i-R:=by omega
   rw[kz];have:=rU hw ⟨i,hi⟩;rw[show Ú α (j+i-R)=ê R α j ⟨i,hi⟩from rfl,this];simp[ad,hi]
 unfold oF;by_cases h:α∈A6.Dd R w j;·rw[Ă (k2.2 h),Ă h]
 ·rw[ă (fun hc=>h (k2.1 hc)),ă h]
lemma sF(R:ℕ)(w:Ľ (2*R)→ℕ):(∫x,oF R w x∂A0.Å)=(A0.Å (A2.cylinder (2*R) (ad R w))).toReal:=by
 have fY:A0.Å (fQ R w)=A0.Å (A2.cylinder (2*R) (ad R w)):=by refine lD ?_;rw[q'];filter_upwards[C2.nx]with y hy;exact pj R w y hy
 rw[oF,ű _ (gL R w),fC,ώ];show(A0.Å (fQ R w)).toReal=_;rw[fY]
lemma ya{d:ℕ}(hd:1≤d){Y:ℝ}(hY:Y∈Â (0:ℝ) 1):((d:ℝ)+Y)⁻¹∈Â (0:ℝ) 1:=by
 have E':(1:ℝ)≤(d:ℝ):=by exact_mod_cast hd
 have Ī:(0:ℝ)<(d:ℝ)+Y:=by linarith[hY.1]
 have h1:(1:ℝ)<(d:ℝ)+Y:=by linarith[hY.1]
 exact⟨xJ.2 Ī,(inv_lt_one₀ Ī).2 h1⟩
lemma rI(d:ℕ){Y:ℝ}(hY:Y∈Â (0:ℝ) 1):Ú ((d:ℝ)+Y)⁻¹ 0=d:=by
 have DZ:⌊(d:ℝ)+Y⌋=(d:ℤ):=by
  rw[jT];constructor;·push_cast;linarith[hY.1]
  ·push_cast;linarith[hY.2]
 show⌊(È ((d:ℝ)+Y)⁻¹ 0)⁻¹⌋.toNat=d;rw[oA,gD,DZ,ym]
lemma tJ(d:ℕ){Y:ℝ}(hY:Y∈Â (0:ℝ) 1):Þ ((d:ℝ)+Y)⁻¹=Y:=by show ç (((d:ℝ)+Y)⁻¹)⁻¹=Y;rw[gD,z7,Int.fract_add_natCast];exact ck.2 ⟨hY.1.le,hY.2⟩
lemma rJ(d:ℕ){Y:ℝ}(hY:Y∈Â (0:ℝ) 1)(k:ℕ):Ú ((d:ℝ)+Y)⁻¹ (k+1)=Ú Y k:=by rw[En,tJ d hY]
lemma yH{x:ℝ}(hx:x∈Â (0:ℝ) 1)(ö:Ð x){y:ℝ}(hy:y∈Â (0:ℝ) 1):∀m:ℕ,(Ò^[m] (x,y)).2∈Â (0:ℝ) 1∧∀k,k< m→Ú (Ò^[m] (x,y)).2 k=Ú x (m-1-k):=by
 intro m;induction m with
 |zero=>exact⟨hy,fun k hk=>absurd hk (Nat.not_lt_zero k)⟩
 |succ m ih=>
  obtain⟨k2,pX⟩:=ih;have aI:(Ò^[m+1] (x,y)).2=((Ú x m:ℝ)+(Ò^[m] (x,y)).2)⁻¹:=by rw[ü];show((Ú (Ò^[m] (x,y)).1 0:ℝ)+(Ò^[m] (x,y)).2)⁻¹=_;rw[B6.σ m (x,y)];norm_num[jX]
  have E':1≤Ú x m:=Ŭ hx ö m;refine⟨?_,?_⟩;·rw[aI];exact ya E' k2
  ·intro k hk;rw[aI];cases k with|zero=>rw[rI (Ú x m) k2];rfl|succ k=>rw[rJ (Ú x m) k2,pX k (by omega)];congr 1;omega
lemma ok{x y:ℝ}(hx:x∈Â (0:ℝ) 1)(ö:Ð x)(hy:y∈Â (0:ℝ) 1)(R:ℕ)(t:Ľ (2*R)):Ø R (Ò^[R] (x,y)) t=Ú x (t:ℕ):=by
 obtain⟨_,pX⟩:=yH hx ö hy R;show(if(t:ℕ)<R then Ú (Ò^[R] (x,y)).2 (R-1-(t:ℕ))else Ú (Ò^[R] (x,y)).1 ((t:ℕ)-R))=Ú x (t:ℕ);by_cases ht:(t:ℕ)<R;·rw[dH ht,pX (R-1-(t:ℕ)) (by omega)];congr 1;omega
 ·rw[a7 ht,B6.σ R (x,y),jX];congr 1;omega
lemma lQ{x y:ℝ}(hx:x∈Â (0:ℝ) 1)(ö:Ð x)(hy:y∈Â (0:ℝ) 1)(R:ℕ)(w:Ľ (2*R)→ℕ):Ø R (Ò^[R] (x,y))=w↔x∈fQ R w:=by
 constructor;·intro h i hi;have Jk:=rU h ⟨i,hi⟩;rw[ok hx ö hy R ⟨i,hi⟩]at Jk;rw[Jk];simp[ad,hi]
 ·intro h;funext t;rw[ok hx ö hy R t];have:=h (t:ℕ) t.isLt;rw[this];simp[ad,t.isLt]
lemma m4(R:ℕ)(w:Ľ (2*R)→ℕ):Í {p:ℝ×ℝ|Ø R p=w}:=by
 have h:{p:ℝ×ℝ|Ø R p=w}=⋂t:Ľ (2*R),{p:ℝ×ℝ|(if(t:ℕ)<R then Ú p.2 (R-1-(t:ℕ))else Ú p.1 ((t:ℕ)-R))=w t}:=by ext p;simp only[č,ju,Ø,Ex]
 rw[h];refine ň fun t=>?_;by_cases ht:(t:ℕ)<R;·simp only[ht,z3];exact((A1.Ų (R-1-(t:ℕ))).comp Ö) (measurableSet_singleton (w t))
 ·simp only[ht,if_false];exact((A1.Ų ((t:ℕ)-R)).comp ß) (measurableSet_singleton (w t))
lemma wp:∀ᵐp:ℝ×ℝ∂((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)),Ð p.1:=by
 refine Pp ?_;have h0:(volume:æ (ℝ×ℝ)) (bt ((↑):ℚ→ℝ)×ˢ(Ň:ū ℝ))=0:=by rw[Į,Ϭ,(Ι _).measure_zero (volume:æ ℝ),zero_mul]
 rw[BB];refine œ (fun p hp=>?_) h0;simp only[č,Ð]at hp;exact⟨not_not.mp hp,jO _⟩
lemma xT(R:ℕ)(w:Ľ (2*R)→ℕ):A6.Bm R w=(A0.Å (A2.cylinder (2*R) (ad R w))).toReal:=by
 classical
  set S:ū (ℝ×ℝ):={p|Ø R p=w}with RJ;have Iu:Í S:=m4 R w;have h1:Ô {z:(ℝ×ℝ)×ℝ×ℝ|Ø R z.1=w}=é S:=by have rz:{z:(ℝ×ℝ)×ℝ×ℝ|Ø R z.1=w}=fj⁻¹' S:=rfl;rw[rz,←Ħ ß Iu,bi,CY,measure_univ,V7]
  have h2:é S=é (Ò^[R]⁻¹' S):=((B3.Ζ.iterate R).measure_preimage Iu.nullMeasurableSet).symm;have h3:é (Ò^[R]⁻¹' S)=é (fj⁻¹' fQ R w):=by
   refine lD ?_;have xZ:é≪(volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1):=by have:é=((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)).withDensity (fun p=>À (1/(Ë 2*(1+p.1*p.2)^2))):=rfl;rw[this];exact ϝ _ _
   have Lt:∀ᵐp:ℝ×ℝ∂((volume:æ (ℝ×ℝ)).restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)),p∈Â (0:ℝ) 1×ˢÂ (0:ℝ) 1∧Ð p.1:=by filter_upwards[đ (Õ.prod Õ),wp]with p h1' Sm;exact⟨h1',Sm⟩
   have US:∀ᵐp:ℝ×ℝ∂é,p∈Â (0:ℝ) 1×ˢÂ (0:ℝ) 1∧Ð p.1:=by rw[BB]at Lt⊢;exact xZ Lt
   rw[q'];filter_upwards[US]with p hp;obtain⟨⟨hx,hy⟩,ö⟩:=hp;show Ò^[R] p∈S↔p.1∈fQ R w;exact lQ hx ö hy R w
  have h4:é (fj⁻¹' fQ R w)=A0.Å (fQ R w):=by rw[←Ħ ß (gL R w),A9.f1,B6.fO]
  have h5:A0.Å (fQ R w)=A0.Å (A2.cylinder (2*R) (ad R w)):=by refine lD ?_;rw[q'];filter_upwards[C2.nx]with y hy;exact pj R w y hy
  show(Ô {z:(ℝ×ℝ)×ℝ×ℝ|Ø R z.1=w}).toReal=_;rw[h1,h2,h3,h4,h5]
lemma pU(n:ℕ):0≤ĉ n:=by
 have hL:(0:ℝ)≤Ď n:=by
  show(0:ℝ)≤Ë n;rcases eK n with h|h;·simp[h]
  ·exact dw (by exact_mod_cast h)
 exact Real.rpow_nonneg hL _
lemma zL(n j:ℕ):((A2.eD n j:ℤ):ℝ)≤A2.dL n j-40*ĉ n:=l6 _
lemma pp{n j:ℕ}(hj:j∈ω n):(j:ℝ)+60*ĉ n-1<((A2.eD n j:ℤ):ℝ):=by
 have PR:(j:ℝ)≤(ϭ n:ℝ)-200*ĉ n:=((Ŗ.1 hj).2).2;have DZ:A2.dL n j-40*ĉ n-1<((A2.eD n j:ℤ):ℝ):=Go _;have Cm:(j:ℝ)+100*ĉ n≤A2.dL n j:=by show(j:ℝ)+100*ĉ n≤((ϭ n:ℝ)+(j:ℝ))/2;linarith
 linarith
lemma pH{n j R:ℕ}(hj:j∈ω n)(hR:(R:ℝ)+1≤60*ĉ n):((j+R:ℕ):ℝ)<((A2.eD n j:ℤ):ℝ):=by have:=pp hj;push_cast;linarith
lemma lP{n j R:ℕ}(hj:j∈ω n)(hR:(R:ℝ)+1≤60*ĉ n):j+R<(A2.eD n j).toNat:=by rw[Int.lt_toNat];exact_mod_cast pH hj hR
lemma j3{n j:ℕ}(hj:j∈ω n):(A2.eD n j).toNat≤2*ϭ n:=by
 have Y1:j≤ϭ n:=z'.1 (aY.1 (Ŗ.1 hj).1);have hH:=pU n;have lq:=zL n j;have Cm:A2.dL n j≤(ϭ n:ℝ):=by
  show((ϭ n:ℝ)+(j:ℝ))/2≤(ϭ n:ℝ);have:(j:ℝ)≤(ϭ n:ℝ):=by exact_mod_cast Y1
  linarith
 have h2:((A2.eD n j:ℤ):ℝ)≤((2*ϭ n:ℕ):ℝ):=by push_cast;linarith only[hH,lq,Cm]
 have h3:A2.eD n j≤((2*ϭ n:ℕ):ℤ):=by exact_mod_cast h2
 exact_mod_cast Int.toNat_le.2 h3
def sl(α:ℝ)(j k:ℕ)(be s₁ a2 s₂:ℤ):ℤ:=(-1)^j*li α j be s₁+(-1)^k*li α k a2 s₂
lemma rq{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(R:ℕ)(w w':Ľ (2*R)→ℕ)(be s₁ a2 s₂:ℤ)(n:ℕ){j k:ℕ}(hj:1≤j)(hk:1≤k):A1.aT R w be s₁ α n j*A1.aT R w' a2 s₂ α n k=(A6.Dd R w j∩A6.Dd R w' k).indicator (fun _=>(1:ℂ)) α*è (((sl α j k be s₁ a2 s₂:ℤ):ℝ)*(n:ℝ)*α):=by
 classical
  have MX:è ((-1:ℝ)^j*((li α j be s₁:ℤ):ℝ)*(n:ℝ)*α)*è ((-1:ℝ)^k*((li α k a2 s₂:ℤ):ℝ)*(n:ℝ)*α)=è (((sl α j k be s₁ a2 s₂:ℤ):ℝ)*(n:ℝ)*α):=by rw[←C1.l8];congr 1;unfold sl;push_cast;ring
  simp only[A1.aT];rw[fF š ö n j hj be s₁,fF š ö n k hk a2 s₂];simp only[ą,Ő];by_cases h1:ê R α j=w<;>by_cases h2:ê R α k=w';·have xw:α∈A6.Dd R w j:=h1;have zS:α∈A6.Dd R w' k:=h2;rw[dH h1,dH h2,dH ⟨xw,zS⟩,bY,bY,bY,MX]
  ·rw[dH h1,a7 h2,a7 (fun hc:α∈A6.Dd R w j∧α∈A6.Dd R w' k=>h2 hc.2)];ring
  ·rw[a7 h1,dH h2,a7 (fun hc:α∈A6.Dd R w j∧α∈A6.Dd R w' k=>h1 hc.1)];ring
  ·rw[a7 h1,a7 h2,a7 (fun hc:α∈A6.Dd R w j∧α∈A6.Dd R w' k=>h1 hc.1)];ring
lemma ru(n:ℕ):Ď n-ì<ì*(ϭ n:ℝ)∧ì*(ϭ n:ℝ)≤Ď n:=by
 have Am:=A1.kX;have hL:(0:ℝ)≤Ď n:=by
  show(0:ℝ)≤Ë n;rcases eK n with h|h;·simp[h]
  ·exact dw (by exact_mod_cast h)
 have D9:(0:ℝ)≤Ď n/ì:=cD hL Am.le;constructor
 ·have h2:Ď n/ì<(ϭ n:ℝ)+1:=by have:=Nat.lt_floor_add_one (Ď n/ì);exact_mod_cast this
  have h3:Ď n<((ϭ n:ℝ)+1)*ì:=(ϖ Am).1 h2;nlinarith only[h3]
 ·have h2:(ϭ n:ℝ)≤Ď n/ì:=by have:=yi D9;exact_mod_cast this
  have h3:(ϭ n:ℝ)*ì≤Ď n:=(gd Am).1 h2;nlinarith only[h3]
lemma pP{n k:ℕ}(hk:k∈ω n):∃A:ℝ,2*(ì*(((A2.eD n k).toNat:ℕ):ℝ))=Ď n+ì*(k:ℝ)-80*ì*ĉ n+A∧-3*ì<A∧A≤0:=by
 have Am:=A1.kX;have hH:=pU n;obtain⟨Uw,Uv⟩:=ru n;have Jg:200*ĉ n≤(k:ℝ):=(Ŗ.1 hk).2.1;have Ī:(0:ℤ)≤A2.eD n k:=by
  have h:=pp hk;have hk0:(0:ℝ)≤(k:ℝ):=ϫ k;have Ji:(-1:ℝ)<((A2.eD n k:ℤ):ℝ):=by linarith
  have Za:(-1:ℤ)<A2.eD n k:=by exact_mod_cast Ji
  omega
 have Yj:(((A2.eD n k).toNat:ℕ):ℝ)=((A2.eD n k:ℤ):ℝ):=by exact_mod_cast a8 (fun z:ℤ=>(z:ℝ)) (Ϫ Ī)
 set t:ℝ:=((A2.eD n k:ℤ):ℝ)with PY;have SS:t≤A2.dL n k-40*ĉ n:=l6 _;have SZ:A2.dL n k-40*ĉ n-1<t:=Go _;have Cm:A2.dL n k=((ϭ n:ℝ)+(k:ℝ))/2:=rfl;rw[Cm]at SS SZ;refine⟨2*(ì*t)-(Ď n+ì*(k:ℝ)-80*ì*ĉ n),?_,?_,?_⟩;·rw[Yj];ring
 ·have h1:(ϭ n:ℝ)+(k:ℝ)-80*ĉ n-2<2*t:=by linarith only[SZ]
  have h2:ì*((ϭ n:ℝ)+(k:ℝ)-80*ĉ n-2)<ì*(2*t):=by exact iH h1 Am
  nlinarith only[Uw,h2]
 ·have h1:2*t≤(ϭ n:ℝ)+(k:ℝ)-80*ĉ n:=by linarith
  have h2:ì*(2*t)≤ì*((ϭ n:ℝ)+(k:ℝ)-80*ĉ n):=Î h1 Am.le;nlinarith only[Uv,h2]
lemma kR{n k:ℕ}(hk:k∈ω n){del cc qt qk Q nn:ℝ}(Kg:2*cc+3*del<80*ì)(Hf:0≤qt)(Qe:qt≤Real.exp (ì*(((A2.eD n k).toNat:ℕ):ℝ)+del*ĉ n))(Hh:Real.exp (ì*(k:ℝ)-del*ĉ n)≤qk)(hQ:(1/2)*Real.exp (-cc*ĉ n)*qk≤Q)(rC:Real.exp (Ď n)≤nn):qt^2≤2*Real.exp (-cc*ĉ n)*(nn*Q):=by
 obtain⟨A,hA,_,F5⟩:=pP hk;have kj:=A6.mq (pU n) Kg Hf Qe Hh hQ rC hA;have A_:Real.exp A≤1:=by have:=fe.2 F5;simpa using this
 have FK:(0:ℝ)≤qk:=(Β _).le.trans Hh;have RM:(0:ℝ)≤Q:=û (ï (ï (by norm_num) (Β _).le) FK) hQ;have FP:(0:ℝ)≤nn:=(Β _).le.trans rC;nlinarith only[kj,A_,ï (Β (-cc*ĉ n)).le (ï FP RM),FP,RM]
end A8
namespace C0
lemma ml{w:Ŀ ℕ}(Ī:∀a∈w,0<a):volume (A0.ã w)≠⊤:=by rw[f9 Ī,jt,tX];exact Ŝ
lemma fq{w:Ŀ ℕ}(Ī:∀a∈w,0<a)(f:ℝ→ℂ):(∫α in A0.ã w,f α)=∫α in A0.Ä w,f α:=by
 have ds:A0.Ä w⊆A0.ã w:=A0.Ψ Ī;have JN:volume (A0.ã w)=volume (A0.Ä w):=bP Ī;have FS:Í (A0.Ä w):=A0.ķ w;have pw:volume (A0.ã w\A0.Ä w)=0:=by
  have nX:volume (A0.Ä w)≠⊤:=by rw[←JN];exact ml Ī
  rw[Ac ds FS.nullMeasurableSet nX,←JN,Sq]
 have FY:A0.ã w=ᵐ[volume]A0.Ä w:=by rw[jc];exact⟨pw,by rw[Jo.2 ds,yw]⟩
 exact setIntegral_congr_set FY
lemma m8{w:Ŀ ℕ}(Ī:∀a∈w,0<a)(f:ℝ→ℂ):(∫α in(A0.Ã w 0)..(A0.Ã w 1),f α)=(-1:ℂ)^w.length*∫α in A0.Ä w,f α:=by
 set a:=A0.Ã w 0 with ha;set b:=A0.Ã w 1 with hb;have Fa:A0.ã w=jt a b:=f9 Ī;rcases L3 w.length with he|ho;·have tH:a≤b:=jk Ī he;have hu:jt a b=Ï a b:=lZ tH;have G':(-1:ℂ)^w.length=1:=he.neg_one_pow;rw[G',bY,ύ tH,ϩ,←pg,←hu,←Fa];exact fq Ī f
 ·have S5:b≤a:=jI Ī ho;have hu:jt a b=Ï b a:=Set.uIcc_comm a b▸lZ S5;have G':(-1:ℂ)^w.length=-1:=ho.neg_one_pow;rw[G',LX,ύ S5,ϩ,←pg,←hu,←Fa,fq Ī f];ring
lemma fX{s:ū ℝ}(hs:volume s≠⊤){f:ℝ→ℂ}(DY:Ç f){B:ℝ}(hf:∀α,‖f α‖≤B):fD f s volume:=by haveI:ϴ (volume.restrict s):=⟨by rw[ay];exact sU.2 hs⟩;exact b2 DY.aestronglyMeasurable B (Ê (fun α=>hf α))
lemma fS{w:Ŀ ℕ}(Ī:∀a∈w,0<a):volume (A0.Ä w)≠⊤:=by rw[←bP Ī];exact ml Ī
lemma pK{d:ℕ}(hd:0<d)(W:aK (Ŀ ℕ))(hW:∀w∈W,w.length=d∧∀a∈w,0<a){f:ℝ→ℂ}(DY:Ç f)(Dc:∀α,‖f α‖≤1):‖(∫α in Â (0:ℝ) 1,f α)-∑w∈W,∫α in A0.Ä w,f α‖≤(volume (Â (0:ℝ) 1\⋃w∈W,A0.Ä w)).toReal:=by
 classical
  set U:ū ℝ:=⋃w∈W,A0.Ä w with hU;have Mx:∀w∈W,w≠[]:=by intro w hw yZ;have hl:=(hW w hw).1;rw[yZ]at hl;simp at hl;omega
  have Be:Í U:=by rw[hU];exact Finset.measurableSet_biUnion _ (fun w _=>A0.ķ w)
  have CC:U⊆jP (0:ℝ) 1:=by rw[hU];refine Gi (fun w hw=>?_);exact B5.hO (Mx w hw) (hW w hw).2
  have RG:volume U≠⊤:=by refine ϕ ?_ (Ğ CC);rw[K5];simp
  have Fk:volume (Â (0:ℝ) 1)≠⊤:=by rw[Ŷ];simp
  have pv:(W:ū (Ŀ ℕ)).PairwiseDisjoint (fun w=>A0.Ä w):=by intro x hx y hy wv;exact A0.ş (by rw[(hW x (ew.1 hx)).1,(hW y (ew.1 hy)).1]) (hW x (ew.1 hx)).2 (hW y (ew.1 hy)).2 wv
  have tw:(∫α in U,f α)=∑w∈W,∫α in A0.Ä w,f α:=by rw[hU];exact integral_biUnion_finset W (fun w _=>A0.ķ w) pv (fun w hw=>fX (fS (hW w hw).2) DY Dc)
  have yY:volume (U\Â (0:ℝ) 1)=0:=by
   refine œ (fun x hx=>?_) (measure_singleton (1:ℝ));have h1:=CC hx.1;have h2:¬(0<x∧x<1):=fun hc=>hx.2 ⟨hc.1,hc.2⟩;rcases V9 h1.2 with h|h;·exact absurd ⟨h1.1,h⟩ h2
   ·simpa using h
  have fL:(∫α in U\Â (0:ℝ) 1,f α)=0:=by rw[Ad.2 yY,integral_zero_measure]
  have J0:(∫α in Â (0:ℝ) 1∩U,f α)+∫α in Â (0:ℝ) 1\U,f α=∫α in Â (0:ℝ) 1,f α:=GD Be (fX Fk DY Dc);have ET:(∫α in U∩Â (0:ℝ) 1,f α)+∫α in U\Â (0:ℝ) 1,f α=∫α in U,f α:=GD Õ (fX RG DY Dc);rw[fL,dI,eJ]at ET;have jE:(∫α in Â (0:ℝ) 1,f α)-∑w∈W,∫α in A0.Ä w,f α=∫α in Â (0:ℝ) 1\U,f α:=by rw[←tw,←J0,←ET];ring
  rw[jE];have wx:volume (Â (0:ℝ) 1\U)<⊤:=sU.2 (ϕ Fk (Ğ z9));have Gw:‖∫α in Â (0:ℝ) 1\U,f α‖≤1*(volume (Â (0:ℝ) 1\U)).toReal:=yj wx (fun x _=>Dc x);rw[bY]at Gw;exact Gw
def ϑ(R:ℕ)(u:Ŀ ℕ)(j:ℕ):Ľ (2*R)→ℕ:=fun t=>u.getD (j+(t:ℕ)-R) 0
lemma il{R j:ℕ}{u:Ŀ ℕ}(Ī:∀a∈u,0<a)(hR:R≤j)(cM:j+R≤u.length){α:ℝ}(š:α∈A0.Ä u)(ö:Ð α):ê R α j=ϑ R u j:=by
 funext t;have ht:(t:ℕ)<2*R:=t.isLt;have Z8:1≤R:=by omega
 have DB:u≠[]:=by intro yZ;rw[yZ]at cM;simp at cM;omega
 have pS:α∈Â (0:ℝ) 1:=B5.bF DB Ī š ö;have kz:j+(t:ℕ)-R<u.length:=by omega
 have pX:=B5.jL pS ö š (j+(t:ℕ)-R) kz;show Ú α (j+(t:ℕ)-R)=u.getD (j+(t:ℕ)-R) 0;rw[pX,nC u 0 kz]
end C0
namespace C6
open C5 B2 C0
def lh(u:Ŀ ℕ)(k:ℕ)(r s:ℤ):ℤ:=s*(ϙ (u.take k):ℤ)-r*(ϙ (u.take (k-1)):ℤ)
def de(u:Ŀ ℕ)(j k:ℕ)(be s₁ a2 s₂:ℤ):ℤ:=(-1)^j*lh u j be s₁+(-1)^k*lh u k a2 s₂
lemma n6{u:Ŀ ℕ}{d i:ℕ}(h:i≤d)(r s:ℤ):lh (u.take d) i r s=lh u i r s:=by unfold lh;rw[u0,u0,xf h,xf (û (Wg i 1) h)]
lemma tU{u:Ŀ ℕ}{d j k:ℕ}(hj:j≤d)(hk:k≤d)(be s₁ a2 s₂:ℤ):de (u.take d) j k be s₁ a2 s₂=de u j k be s₁ a2 s₂:=by unfold de;rw[n6 hj,n6 hk]
lemma i1{u:Ŀ ℕ}{d:ℕ}(cM:u.length=d)(Ī:∀a∈u,0<a){α:ℝ}(š:α∈A0.Ä u)(ö:Ð α)(sg:0<d){i:ℕ}(hi:i≤d)(r s:ℤ):li α i r s=lh u i r s:=by
 have h1:=dd cM Ī š ö sg hi;have h2:=dd cM Ī š ö sg (û (Wg i 1) hi);have e1:ô α i=ϙ (u.take i):=by exact_mod_cast h1
 have e2:ô α (i-1)=ϙ (u.take (i-1)):=by exact_mod_cast h2
 unfold li lh;rw[e1,e2]
lemma oN{u:Ŀ ℕ}{d:ℕ}(cM:u.length=d)(Ī:∀a∈u,0<a){α:ℝ}(š:α∈A0.Ä u)(ö:Ð α)(sg:0<d){j k:ℕ}(hj:j≤d)(hk:k≤d)(be s₁ a2 s₂:ℤ):A8.sl α j k be s₁ a2 s₂=de u j k be s₁ a2 s₂:=by unfold A8.sl de;rw[i1 cM Ī š ö sg hj,i1 cM Ī š ö sg hk]
lemma mm(K x:ℝ):è (K*x)=A0.Ů K x:=by unfold è A0.Ů;congr 1;push_cast;ring
lemma pQ{R j k:ℕ}(CE:R≤j)(RL:R≤k)(E0:1≤j)(QG:1≤k){u:Ŀ ℕ}{t:ℕ}(cM:u.length=t)(Ī:∀a∈u,0<a)(QH:j+R≤t)(UD:k+R≤t)(w w':Ľ (2*R)→ℕ)(be s₁ a2 s₂:ℤ)(n:ℕ){α:ℝ}(š:α∈A0.Ä u)(ö:Ð α):A1.aT R w be s₁ α n j*A1.aT R w' a2 s₂ α n k=(if ϑ R u j=w∧ϑ R u k=w' then(1:ℂ)else 0)*A0.Ů ((n:ℝ)*((de u j k be s₁ a2 s₂:ℤ):ℝ)) α:=by
 classical
  have Gt:0<t:=by omega
  have DB:u≠[]:=by intro yZ;rw[yZ]at cM;simp at cM;omega
  have pS:α∈Â (0:ℝ) 1:=B5.bF DB Ī š ö;rw[A8.rq pS ö R w w' be s₁ a2 s₂ n E0 QG];have SP:ê R α j=ϑ R u j:=il Ī CE (by rw[cM];exact QH) š ö;have WB:ê R α k=ϑ R u k:=il Ī RL (by rw[cM];exact UD) š ö;have hQ:A8.sl α j k be s₁ a2 s₂=de u j k be s₁ a2 s₂:=oN cM Ī š ö Gt (by omega) (by omega) be s₁ a2 s₂;have zT:(A6.Dd R w j∩A6.Dd R w' k).indicator (fun _=>(1:ℂ)) α=(if ϑ R u j=w∧ϑ R u k=w' then(1:ℂ)else 0):=by
   rw[ą];by_cases hc:ϑ R u j=w∧ϑ R u k=w';·rw[dH hc,dH ⟨show ê R α j=w by rw[SP];exact hc.1,show ê R α k=w' by rw[WB];exact hc.2⟩]
   ·rw[a7 hc,a7 ?_];rintro⟨h1,h2⟩;exact hc ⟨by rw[←SP];exact h1,by rw[←WB];exact h2⟩
  rw[zT,hQ];congr 1;rw[show((de u j k be s₁ a2 s₂:ℤ):ℝ)*(n:ℝ)*α=((n:ℝ)*((de u j k be s₁ a2 s₂:ℤ):ℝ))*α by ring];exact mm _ _
lemma ll{u:Ŀ ℕ}(Ī:∀a∈u,0<a)(g:ℝ→ℂ):(∫α in A0.Ä u,g α)=(-1:ℂ)^u.length*∫α in(A0.Ã u 0)..(A0.Ã u 1),g α:=by rw[C0.m8 Ī g,←gT,←Dh];norm_num
set_option maxHeartbeats 1600000 in lemma pJ{n:ℕ}(Kc:1≤n){R:ℕ}{j k a:ℕ}(tH:a∈ω n)(E0:1≤j)(CE:R≤j)(Y2:j≤k)(Ru:a≤k+R)(w w':Ľ (2*R)→ℕ){be s₁ a2 s₂ rA sA:ℤ}(Q9:k+R<(A2.eD n a).toNat)(D8:∀u:Ŀ ℕ,u.length=(A2.eD n a).toNat→(∀x∈u,0<x)→∀α∈A0.Ä u,Ð α→Real.exp (-ĉ n)*(ô α a:ℝ)≤|((li α a rA sA:ℤ):ℝ)|→(1/2)*Real.exp (-ĉ n)*(ô α a:ℝ)≤|((A8.sl α j k be s₁ a2 s₂:ℤ):ℝ)|){C₀ c₀:ℝ}(Sl:∀i:ℕ,i≤2*ϭ n→volume.real {α∈Â (0:ℝ) 1|¬(Real.exp (ì*(i:ℝ)-1*ĉ n)≤(ô α i:ℝ)∧(ô α i:ℝ)≤Real.exp (ì*(i:ℝ)+1*ĉ n))}≤C₀*Real.exp (-c₀*ĝ (Ď n))){Cac:ℝ}(KH:(volume {α:ℝ|α∈Â (0:ℝ) 1∧|(sA:ℝ)*(ô α a:ℝ)-(rA:ℝ)*(ô α (a-1):ℝ)|<Real.exp (-ĉ n)*(ô α a:ℝ)}).toReal≤Cac):‖∫α in Â (0:ℝ) 1,A1.aT R w be s₁ α n j*A1.aT R w' a2 s₂ α n k‖≤3*(C₀*Real.exp (-c₀*ĝ (Ď n)))+Cac+28*Real.exp (-ĉ n):=by
 classical
  set H:ℝ:=ĉ n with R5;set η:ℝ:=Real.exp (-H)with jh;have o_:(0:ℝ)<η:=Β _;set d:ℕ:=k+R with Lv;set t:ℕ:=(A2.eD n a).toNat with PY;have RL:R≤k:=û CE Y2;have QG:1≤k:=by omega
  have sg:0<d:=by omega
  have Q8:d<t:=Q9;have Gt:0<t:=by omega
  have WW:k≤d:=by omega
  have No:j≤d:=by omega
  have Q7:d≤t:=Q8.le;have QH:j+R≤t:=by omega
  have UD:k+R≤t:=by omega
  have T9:t≤2*ϭ n:=A8.j3 tH;set T:aK (Ŀ ℕ):=B2.bf n a d t 1 with Ff;have eY:∀u∈T,u.length=t∧∀a∈u,0<a:=fun u hu=>B2.uh u hu;set Z:aK (Ŀ ℕ):=T.image (fun u=>u.take d)with Xa;set zh:Ŀ ℕ→Prop:=fun z=>η*(ϙ (z.take a):ℝ)≤|((lh z a rA sA:ℤ):ℝ)|with Fg;set G:aK (Ŀ ℕ):=Z.filter zh with Fl;set B:aK (Ŀ ℕ):=Z.filter (fun z=>¬zh z)with Aw;set f:ℝ→ℂ:=fun α=>A1.aT R w be s₁ α n j*A1.aT R w' a2 s₂ α n k with H0;have DY:Ç f:=(A1.kV R w be s₁ n j).mul (A1.kV R w' a2 s₂ n k);have Dc:∀α,‖f α‖≤1:=by intro α;rw[H0,br];have h1:=A1.oj R w be s₁ α n j;have h2:=A1.oj R w' a2 s₂ α n k;nlinarith only[ĭ (A1.aT R w be s₁ α n j),ĭ (A1.aT R w' a2 s₂ α n k),h2,h1]
  have KI:∀z∈Z,z.length=d∧∀a∈z,0<a:=by intro z hz;obtain⟨u,hu,rfl⟩:=d0.mp hz;exact⟨by rw[List.length_take,(eY u hu).1,xf Q7],fun a ha=>(eY u hu).2 a (List.mem_of_mem_take ha)⟩
  have NZ:∀z∈Z,∃u∈T,z=u.take d:=by intro z hz;obtain⟨u,hu,rfl⟩:=d0.mp hz;exact⟨u,hu,rfl⟩
  have DE:‖(∫α in Â (0:ℝ) 1,f α)-∑u∈T,∫α in A0.Ä u,f α‖≤3*(C₀*Real.exp (-c₀*ĝ (Ď n))):=by refine û (C0.pK Gt T eY DY Dc) ?_;rw[Ff];exact B2.ks n Sl Ru Q7 T9
  have EY:∀u∈T,u.take d∈Z:=fun u hu=>Finset.mem_image_of_mem _ hu;have UQ:∑z∈Z,∑u∈T.filter (fun u=>u.take d=z),(∫α in A0.Ä u,f α)=∑u∈T,∫α in A0.Ä u,f α:=xn EY _;have ap:∑z∈Z,∑u∈T.filter (fun u=>u.take d=z),(∫α in A0.Ä u,f α)=(∑z∈G,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.Ä u,f α)+∑z∈B,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.Ä u,f α:=by rw[Fl,Aw];exact(Finset.sum_filter_add_sum_filter_not Z zh _).symm
  set T':aK (Ŀ ℕ):=T.filter (fun u=>¬zh (u.take d))with Eh;have KM:∀u∈T',u.take d∈B:=by intro u hu;rw[Eh,Ŗ]at hu;rw[Aw,Ŗ];exact⟨EY u hu.1,hu.2⟩
  have UP:∀z∈B,T'.filter (fun u=>u.take d=z)=T.filter (fun u=>u.take d=z):=by
   intro z hz;rw[Aw,Ŗ]at hz;ext u;simp only[Eh,Ŗ];constructor;·rintro⟨⟨hu,-⟩,he⟩;exact⟨hu,he⟩
   ·rintro⟨hu,he⟩;exact⟨⟨hu,by rw[he];exact hz.2⟩,he⟩
  have KD:∑z∈B,∑u∈T.filter (fun u=>u.take d=z),‖∫α in A0.Ä u,f α‖=∑u∈T',‖∫α in A0.Ä u,f α‖:=by rw[←xn KM (fun u=>‖∫α in A0.Ä u,f α‖)];exact ė rfl (fun z hz=>by rw[UP z hz])
  set AA:ū ℝ:={α:ℝ|α∈Â (0:ℝ) 1∧|(sA:ℝ)*(ô α a:ℝ)-(rA:ℝ)*(ô α (a-1):ℝ)|<η*(ô α a:ℝ)}with O5;have Is:∀u∈T',u∈T∧¬zh (u.take d):=by intro u hu;rw[Eh,Ŗ]at hu;exact hu
  have y7:∀u∈T',u∈T:=fun u hu=>(Is u hu).1;have y2:(⋃u∈T',A0.Ä u)⊆AA∪{α:ℝ|¬Ð α}:=by
   intro α š;obtain⟨u,hu,yN⟩:=Set.mem_iUnion₂.mp š;by_cases ö:Ð α
   ·left;have FH:u∈T:=y7 u hu;have cM:=(eY u FH).1;have Ī:=(eY u FH).2;have DB:u≠[]:=by intro yZ;rw[yZ]at cM;simp at cM;omega
    have pS:α∈Â (0:ℝ) 1:=B5.bF DB Ī yN ö;have Hh:(ô α a:ℝ)=(ϙ (u.take a):ℝ):=B2.dd cM Ī yN ö Gt (by omega);have Vq:li α a rA sA=lh u a rA sA:=i1 cM Ī yN ö Gt (by omega) rA sA;have Co:¬zh (u.take d):=(Is u hu).2;rw[Fg]at Co;simp only[qa]at Co;rw[u0,xf Ru,n6 Ru]at Co;refine⟨pS,?_⟩;have ba:|((lh u a rA sA:ℤ):ℝ)|=|(sA:ℝ)*(ô α a:ℝ)-(rA:ℝ)*(ô α (a-1):ℝ)|:=by rw[←Vq];unfold li;push_cast;ring_nf
    rw[ba,Hh]at Co;rw[Hh];exact Co
   ·right;exact ö
  have M1:volume {α:ℝ|¬Ð α}=0:=by
   have fY:{α:ℝ|¬Ð α}=bt ((↑):ℚ→ℝ):=by ext x;simp[Ð]
   rw[fY];exact(Ι _).measure_zero volume
  have Ku:(T':ū (Ŀ ℕ)).PairwiseDisjoint (fun u=>A0.Ä u):=by intro x hx y hy wv;have tt:=y7 x (ew.1 hx);have Lb:=y7 y (ew.1 hy);exact A0.ş (by rw[(eY x tt).1,(eY y Lb).1]) (eY x tt).2 (eY y Lb).2 wv
  have KC:∑u∈T',‖∫α in A0.Ä u,f α‖≤Cac:=by
   have yS:∀u∈T',‖∫α in A0.Ä u,f α‖≤(volume (A0.Ä u)).toReal:=by intro u hu;have Ī:=(eY u (y7 u hu)).2;have wx:volume (A0.Ä u)<⊤:=sU.2 (C0.fS Ī);have hb:=yj (μ:=volume) (s:=A0.Ä u) (f:=f) (C:=1) wx (fun x _=>Dc x);simpa[Ř]using hb
   refine û (Ķ yS) ?_;have nX:∀u∈T',volume (A0.Ä u)≠⊤:=fun u hu=>C0.fS (eY u (y7 u hu)).2;have tw:∑u∈T',volume (A0.Ä u)=volume (⋃u∈T',A0.Ä u):=(I8 Ku (fun u _=>A0.ķ u)).symm;have mb:volume AA≠⊤:=by refine ϕ ?_ (Ğ (fun x hx=>hx.1));rw[Ŷ];simp
   calc∑u∈T',(volume (A0.Ä u)).toReal=(∑u∈T',volume (A0.Ä u)).toReal:=(ENNReal.toReal_sum nX).symm
   _=(volume (⋃u∈T',A0.Ä u)).toReal:=by rw[tw]
   _≤(volume AA).toReal:=by
    refine Ϡ mb ?_;calc volume (⋃u∈T',A0.Ä u)≤volume (AA∪{α:ℝ|¬Ð α}):=Ğ y2
    _≤volume AA+volume {α:ℝ|¬Ð α}:=e6 _ _
    _=volume AA:=by rw[M1,dI]
   _≤Cac:=KH
  have qJ:‖∑z∈B,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.Ä u,f α‖≤Cac:=by refine û (cQ _ _) ?_;refine û (Ķ (fun z _=>cQ _ _)) ?_;rw[KD];exact KC
  have LK:∀z∈G,z∈Z∧zh z:=by intro z hz;rw[Fl,Ŗ]at hz;exact hz
  set Sf:Ŀ ℕ→aK (Ŀ ℕ):=fun z=>(T.filter (fun u=>u.take d=z)).image (fun u=>u.drop d)with Iv;set Qf:Ŀ ℕ→ℤ:=fun z=>de z j k be s₁ a2 s₂ with Vp;set Rf:Ŀ ℕ→ℝ:=fun _=>Real.exp (ì*(t:ℝ)+1*H)with Vm;set cf:Ŀ ℕ→Ŀ ℕ→ℂ:=fun z v=>if ϑ R (z++v) j=w∧ϑ R (z++v) k=w' then(1:ℂ)else 0 with NQ;have jE:∀z∈G,∃qk:ℝ,Real.exp (ì*(a:ℝ)-1*H)≤qk∧(1/2)*η*qk≤|((Qf z:ℤ):ℝ)|∧0<qk:=by
   intro z hz;obtain⟨X0,X2⟩:=LK z hz;obtain⟨u,FH,PD⟩:=NZ z X0;have cM:=(eY u FH).1;have Ī:=(eY u FH).2;have DB:u≠[]:=by intro yZ;rw[yZ]at cM;simp at cM;omega
   have Hx:u∈B2.bf n a d t 1:=by rw[←Ff];exact FH
   have JL:=(B2.el.mp Hx).2.1;refine⟨(ϙ (u.take a):ℝ),JL.1,?_,Ł (Β _) JL.1⟩;obtain⟨α,yN,ö⟩:=B2.lV Ī;have pS:α∈Â (0:ℝ) 1:=B5.bF DB Ī yN ö;have UY:(ô α a:ℝ)=(ϙ (u.take a):ℝ):=B2.dd cM Ī yN ö Gt (by omega);have Z':li α a rA sA=lh u a rA sA:=i1 cM Ī yN ö Gt (by omega) rA sA;have v7:η*(ô α a:ℝ)≤|((li α a rA sA:ℤ):ℝ)|:=by rw[UY,Z'];have hp:=X2;rw[Fg]at hp;rw[PD,u0,xf Ru,n6 Ru]at hp;exact hp
   have Q_:=D8 u cM Ī α yN ö v7;have Z_:A8.sl α j k be s₁ a2 s₂=Qf z:=by show A8.sl α j k be s₁ a2 s₂=de z j k be s₁ a2 s₂;rw[PD,tU No WW];exact oN cM Ī yN ö Gt (by omega) (by omega) be s₁ a2 s₂
   rw[←Z_,←UY];exact Q_
  have KV:∀z∈G,z.length=d∧∀a∈z,0<a:=fun z hz=>KI z (LK z hz).1;have Vo:∀z∈G,Qf z≠0:=by intro z hz h0;obtain⟨qk,Qg,CG,FK⟩:=jE z hz;rw[h0]at CG;simp only[r5,We]at CG;nlinarith only[CG,o_,FK]
  have rC:Real.exp (Ď n)≤(n:ℝ):=by
   have O0:(0:ℝ)<(n:ℝ):=by exact_mod_cast Kc
   rw[Ď,Real.exp_log O0]
  have Kg:2*(1:ℝ)+3*1<80*ì:=by have h:=A1.rG.1;linarith only[h]
  have Vn:∀z∈G,(Rf z)^2≤(2*η)*(n:ℝ)*|((Qf z:ℤ):ℝ)|:=by
   intro z hz;obtain⟨qk,Qg,CG,FK⟩:=jE z hz;have N_:(1/2)*Real.exp (-1*H)*qk≤|((Qf z:ℤ):ℝ)|:=by rw[neg_one_mul,←jh];exact CG
   have Cm:=A8.kR (n:=n) (k:=a) tH (del:=1) (cc:=1) Kg (ka (Β _)) (jv (Rf z)) Qg N_ rC;calc(Rf z)^2≤2*Real.exp (-1*H)*((n:ℝ)*|((Qf z:ℤ):ℝ)|):=Cm
   _=(2*η)*(n:ℝ)*|((Qf z:ℤ):ℝ)|:=by rw[neg_one_mul,←jh];ring
  have N5:∀z∈G,∀v∈Sf z,v.length=t-d∧(∀a∈v,0<a)∧((A0.É (z++v):ℕ):ℝ)≤Rf z:=by
   intro z hz v hv;rw[Iv]at hv;obtain⟨u,hu,rfl⟩:=d0.mp hv;rw[Ŗ]at hu;obtain⟨FH,AN⟩:=hu;have cM:=(eY u FH).1;have Ī:=(eY u FH).2;have KA:z++u.drop d=u:=by rw[←AN,mL]
   have Hx:u∈B2.bf n a d t 1:=by rw[←Ff];exact FH
   refine⟨by rw[List.length_drop,cM],fun x hx=>Ī x (List.mem_of_mem_drop hx),?_⟩;rw[KA,←B2.jY];exact(B2.el.mp Hx).2.2.2.2
  have U7:∀z v,‖cf z v‖≤1:=by
   intro z v;rw[NQ];by_cases hc:ϑ R (z++v) j=w∧ϑ R (z++v) k=w';·simp[hc]
   ·simp[hc]
  have v_:=kE (ε:=2*η) (by positivity) (n:=n) (d:=d) (k:=t) (by omega) Q8 G Qf Rf Sf cf KV Vo Vn N5 U7;have TK:∀z∈G,∑u∈T.filter (fun u=>u.take d=z),(∫α in A0.Ä u,f α)=(-1:ℂ)^t*∑v∈Sf z,cf z v*∫α in(A0.Ã (z++v) 0)..(A0.Ã (z++v) 1),A0.Ů ((n:ℝ)*((Qf z:ℤ):ℝ)) α:=by
   intro z hz;have FQ:∀x∈T.filter (fun u=>u.take d=z),∀y∈T.filter (fun u=>u.take d=z),x.drop d=y.drop d→x=y:=by
    intro x hx y hy wv;rw[Ŗ]at hx hy;calc x=x.take d++x.drop d:=(mL d x).symm
    _=y.take d++y.drop d:=by rw[hx.2,hy.2,wv]
    _=y:=mL d y
   rw[Iv,iN,Finset.sum_image FQ];refine ė rfl (fun u hu=>?_);have PU:=hu;rw[Ŗ]at PU;obtain⟨FH,AN⟩:=PU;have cM:=(eY u FH).1;have Ī:=(eY u FH).2;have KA:z++u.drop d=u:=by rw[←AN,mL]
   have Z9:Qf z=de u j k be s₁ a2 s₂:=by show de z j k be s₁ a2 s₂=de u j k be s₁ a2 s₂;rw[←AN,tU No WW]
   have AR:(∫α in A0.Ä u,f α)=cf z (u.drop d)*∫α in A0.Ä u,A0.Ů ((n:ℝ)*((Qf z:ℤ):ℝ)) α:=by
    rw[←Ĝ];refine kc (A0.ķ u) ?_;filter_upwards[B8.tQ]with α ö yN;have zO:cf z (u.drop d)=(if ϑ R u j=w∧ϑ R u k=w' then(1:ℂ)else 0):=by show(if ϑ R (z++u.drop d) j=w∧ϑ R (z++u.drop d) k=w' then(1:ℂ)else 0)=_;rw[KA]
    show A1.aT R w be s₁ α n j*A1.aT R w' a2 s₂ α n k=cf z (u.drop d)*A0.Ů ((n:ℝ)*((Qf z:ℤ):ℝ)) α;rw[zO,Z9];exact pQ CE RL E0 QG cM Ī QH UD w w' be s₁ a2 s₂ n yN ö
   rw[AR,ll Ī,cM,KA];ring
  have xy:‖∑z∈G,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.Ä u,f α‖≤28*η:=by
   refine û (cQ _ _) ?_;have yS:∀z∈G,‖∑u∈T.filter (fun u=>u.take d=z),(∫α in A0.Ä u,f α)‖=‖∑v∈Sf z,cf z v*∫α in(A0.Ã (z++v) 0)..(A0.Ã (z++v) 1),A0.Ů ((n:ℝ)*((Qf z:ℤ):ℝ)) α‖:=by intro z hz;rw[TK z hz,br,norm_pow,norm_neg,norm_one,I2,bY]
   rw[ė rfl yS];linarith only[v_]
  have P2:∑u∈T,(∫α in A0.Ä u,f α)=(∑z∈G,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.Ä u,f α)+∑z∈B,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.Ä u,f α:=by rw[←UQ,ap]
  have N3:‖∑u∈T,(∫α in A0.Ä u,f α)‖≤28*η+Cac:=by rw[P2];exact û (pd _ _) (ο xy qJ)
  calc‖∫α in Â (0:ℝ) 1,f α‖=‖((∫α in Â (0:ℝ) 1,f α)-∑u∈T,∫α in A0.Ä u,f α)+∑u∈T,∫α in A0.Ä u,f α‖:=by congr 1;ring
  _≤‖(∫α in Â (0:ℝ) 1,f α)-∑u∈T,∫α in A0.Ä u,f α‖+‖∑u∈T,∫α in A0.Ä u,f α‖:=pd _ _
  _≤3*(C₀*Real.exp (-c₀*ĝ (Ď n)))+(28*η+Cac):=ο DE N3
  _=3*(C₀*Real.exp (-c₀*ĝ (Ď n)))+Cac+28*Real.exp (-ĉ n):=by rw[jh,R5];ring
end C6
namespace C7
open C5 B2 C0 C6
lemma pM(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ)(α:ℝ)(n j:ℕ):A1.aT R w r s α n j*A1.aT R w 0 0 α n j=A1.aT R w r s α n j:=by
 have hz:A1.aT R w 0 0 α n j=(if ê R α j=w then(1:ℂ)else 0):=by unfold A1.aT;norm_num[A6.io]
 rw[hz];unfold A1.aT;by_cases h:ê R α j=w;·rw[dH h];ring
 ·rw[a7 h];ring
lemma pI{n:ℕ}(Kc:1≤n){R j:ℕ}(QI:j∈ω n)(E0:1≤j)(CE:R≤j)(w:Ľ (2*R)→ℕ){r s:ℤ}(Q9:j+R<(A2.eD n j).toNat){C₀ c₀:ℝ}(Sl:∀i:ℕ,i≤2*ϭ n→volume.real {α∈Â (0:ℝ) 1|¬(Real.exp (ì*(i:ℝ)-1*ĉ n)≤(ô α i:ℝ)∧(ô α i:ℝ)≤Real.exp (ì*(i:ℝ)+1*ĉ n))}≤C₀*Real.exp (-c₀*ĝ (Ď n))){Cac:ℝ}(KH:(volume {α:ℝ|α∈Â (0:ℝ) 1∧|(s:ℝ)*(ô α j:ℝ)-(r:ℝ)*(ô α (j-1):ℝ)|<Real.exp (-ĉ n)*(ô α j:ℝ)}).toReal≤Cac):‖∫α in Â (0:ℝ) 1,A1.aT R w r s α n j‖≤3*(C₀*Real.exp (-c₀*ĝ (Ď n)))+Cac+28*Real.exp (-ĉ n):=by
 have D8:∀u:Ŀ ℕ,u.length=(A2.eD n j).toNat→(∀x∈u,0<x)→∀α∈A0.Ä u,Ð α→Real.exp (-ĉ n)*(ô α j:ℝ)≤|((li α j r s:ℤ):ℝ)|→(1/2)*Real.exp (-ĉ n)*(ô α j:ℝ)≤|((A8.sl α j j r s 0 0:ℤ):ℝ)|:=by
  intro u _ _ α _ _ v7;have hz:li α j (0:ℤ) (0:ℤ)=0:=by unfold li;ring
  have hQ:A8.sl α j j r s 0 0=(-1)^j*li α j r s:=by unfold A8.sl;rw[hz];ring
  rw[hQ];push_cast;rw[Ϗ,Pe,sZ,abs_one,I2,bY];have J7:(0:ℝ)≤(ô α j:ℝ):=ϫ _;have A_:(0:ℝ)<Real.exp (-ĉ n):=Β _;nlinarith only[v7,ï A_.le J7]
 have h:=C6.pJ Kc QI E0 CE (jv j) (á j R) w w Q9 D8 (C₀:=C₀) (c₀:=c₀) Sl (Cac:=Cac) KH;simpa only[pM]using h
lemma o4{R k:ℕ}(RL:R≤k)(w':Ľ (2*R)→ℕ)(α:ℝ)(n:ℕ):A1.aT R w' 0 0 α n k=((A8.oF R w' (È α (k-R)):ℝ):ℂ):=by
 classical
  rw[A8.wg R k RL w' α];unfold A1.aT;rw[ą];by_cases h:α∈A6.Dd R w' k;·have h':ê R α k=w':=h;rw[dH h',dH h];norm_num[A6.io]
  ·have h':¬ê R α k=w':=h;rw[a7 h',a7 h];norm_num
end C7
namespace B7
def b9(L:ℝ)(s:aK ℕ)(Z:ℕ→ℝ→ℝ)(α:ℝ):ℝ:=(1/L)*∑j∈s,(-1:ℝ)^j*(Z j α-∫β in Â (0:ℝ) 1,Z j β)
lemma oe{R K:ℕ}(P:Ñ R K)(n j:ℕ):Ç fun α:ℝ=>P.at α n j:=by
 unfold Ñ.at;refine ņ _ fun r _=>ņ _ fun s _=>aE ?_ ?_;·exact(aP (f:=fun v:Ľ (2*R)→ℕ=>P.coeff v r s)).comp (Đ _ fun _=>A1.Ų _)
 ·exact A1.Ť.measurable.comp (((A1.cT n j).const_mul _).add ((aU n j).const_mul _))
lemma rc{R K:ℕ}(P:Ñ R K)(α:ℝ)(n j:ℕ):‖P.at α n j‖≤∑w∈P.aA,∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖:=by
 classical
  have aI:‖P.at α n j‖≤∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff (ê R α j) r s‖:=by refine(cQ _ _).trans (Ķ fun r _=>?_);refine(cQ _ _).trans (Ķ fun s _=>?_);rw[br,A1.cS,ώ]
  refine aI.trans ?_;by_cases hw:ê R α j∈P.aA;·exact e_ (f:=fun w=>∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖) (fun w _=>Ę fun _ _=>Ę fun _ _=>ĭ _) hw
  ·have fL:∀r s:ℤ,P.coeff (ê R α j) r s=0:=fun r s=>P.coeff_support _ r s hw;simp only[fL,q6,s6];exact Ę fun _ _=>Ę fun _ _=>Ę fun _ _=>ĭ _
lemma ej{R K:ℕ}(P:Ñ R K)(n j:ℕ):mi (fun α=>(P.at α n j).re) 2 (volume.restrict (Â (0:ℝ) 1)):=by classical refine lE ((BV.comp (oe P n j)).aestronglyMeasurable) (∑w∈P.aA,∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖) (Ê fun α=>?_);refine û ?_ (rc P α n j);rw[í];exact r7 _
abbrev wI:æ ℝ:=volume.restrict (Â (0:ℝ) 1)
def rm{R' K:ℕ}(P:Ñ R' K)(n:ℕ)(α:ℝ):ℝ:=(1/Ď n)*∑j∈ω n,(-1:ℝ)^j*(P.at α n j).re
lemma vX{R' K:ℕ}(P:Ñ R' K)(n:ℕ):Ĕ (rm P n) wI:=by refine XI (integrable_finset_sum _ fun j _=>?_) _;exact(ej P n j).integrable (by norm_num)|>.const_mul _
lemma vT{R' K:ℕ}(P:Ñ R' K)(n:ℕ):mi (rm P n) 2 wI:=by refine(SC (s:=ω n) fun j _=>(ej P n j).const_mul ((-1:ℝ)^j)).const_mul (1/Ď n)
lemma dK{R M K:ℕ}(P:Ñ (R+M) K)(n:ℕ):b9 (Ď n) (ω n) (fun j α=>(P.at α n j).re)=fun α=>rm P n α-∫β,rm P n β∂wI:=by funext α;unfold b9 rm;rw[Ĝ,yl _ fun j _=>(ej P n j).integrable (by norm_num)|>.const_mul _];simp only[Ĝ];rw[←Dg,←aX];congr 2;funext j;ring
lemma qy{X:Type*}[ļ X]{mu:æ X}[İ mu]{f:X→ℝ}(hf:Ĕ f mu)(b:ℝ)(G9:Ĕ (fun x=>(f x-b)^2) mu):∫x,(f x-∫y,f y∂mu)^2∂mu≤∫x,(f x-b)^2∂mu:=by
 set m:=∫x,f x∂mu with hm;have Ib:∀r:ℝ,∫_x:X,r∂mu=r:=by intro r;rw[Wi];simp
 have UR:=hf.sub (ź b);have QA:Ĕ (fun x=>2*(m-b)*(f x-b)) mu:=UR.const_mul _;have Cv:Ĕ (fun x=>(f x-b)^2-2*(m-b)*(f x-b)) mu:=G9.sub QA;have Cw:∫x,(f x-b)∂mu=m-b:=by rw[ar hf (ź b),Ib,hm]
 have se:∫x,(f x-m)^2∂mu=(∫x,(f x-b)^2∂mu)-2*(m-b)*(m-b)+(m-b)^2:=by
  have e1:∫x,(f x-m)^2∂mu=∫x,((f x-b)^2-2*(m-b)*(f x-b)+(m-b)^2)∂mu:=by congr 1;funext x;ring
  rw[e1,q3 Cv (ź _),Ib,ar G9 QA,Ĝ,Cw]
 rw[se];nlinarith[ϋ (m-b)]
lemma yJ{R M K:ℕ}(P:Ñ (R+M) K)(n:ℕ):mi (b9 (Ď n) (ω n) (fun j α=>(P.at α n j).re)) 2 wI:=by rw[dK P n];exact(SC (s:=ω n) fun j _=>((ej P n j).const_mul ((-1:ℝ)^j))).const_mul (1/Ď n)|>.sub (memLp_const _)
lemma b7{f:ℝ→ℝ}(hf:mi f 2 wI):Ü f 2 wI=À (ĝ (∫x,(f x)^2∂wI)):=by rw[hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)];congr 2;simp only[mN,í];rw[show(2:ℝ)⁻¹=(1/2:ℝ)by norm_num,←q1];congr 1;apply Ĩ;filter_upwards[]with x;simp[sq]
lemma nG{R M K:ℕ}(P:Ñ (R+M) K)(MP:ë (fun n:ℕ=>∫α,(rm P n α)^2∂wI) ĸ (𝓝 0)):ë (fun n:ℕ=>Ü (b9 (Ď n) (ω n) (fun j α=>(P.at α n j).re)) 2 wI) ĸ (𝓝 0):=by
 have t4:ë (fun n:ℕ=>∫α,(b9 (Ď n) (ω n) (fun j α=>(P.at α n j).re) α)^2∂wI) ĸ (𝓝 0):=by
  refine squeeze_zero' ?_ ?_ MP;·filter_upwards[]with n;exact CW fun α=>ϋ _
  ·filter_upwards[]with n;rw[dK P n];simpa only[c8]using qy (vX P n) 0 (by simpa[sq,Pi.mul_def]using(vT P n).integrable_mul (vT P n))
 have xu:=Real.continuous_sqrt.continuousAt.tendsto.comp t4;have J':=ENNReal.continuous_ofReal.continuousAt.tendsto.comp xu;simpa[b7 (yJ P _),ph]using J'
end B7
namespace B0
lemma uT{z:à}(hz:z∈A5.h6)(t:ℤ):Ý (t+1) z=ϛ (Ý t z):=by
 cases t with
 |ofNat n=>
  change Ý ((n:ℤ)+1) z=ϛ (Ý (n:ℤ) z);have O0:(0:ℤ)≤(n:ℤ):=Int.ofNat_zero_le n;have Kc:(0:ℤ)≤(n:ℤ)+1:=by linarith
  rw[Ý,dH Kc,Ý,dH O0];norm_num;rw[←Ġ,ü]
 |negSucc n=>
  cases n with
  |zero=>simpa[Ý]using(A5.wc hz).symm
  |succ k=>
   have Fb:=A5.go hz 1 (k+2) (by omega:1≤k+2);simp only[BR]at Fb;have M2:Int.negSucc (k+1)=-((k:ℤ)+2):=by rw[Int.negSucc_eq];push_cast;ring
   rw[M2];have h1:¬(0:ℤ)≤-((k:ℤ)+2)+1:=by omega
   have h2:¬(0:ℤ)≤-((k:ℤ)+2):=by omega
   have t1:(-(-((k:ℤ)+2)+1)).toNat=k+1:=by omega
   have t2:(-(-((k:ℤ)+2))).toNat=k+2:=by omega
   rw[Ý,a7 h1,Ý,a7 h2,t1,t2];exact Fb.symm
lemma cx{z:à}(hz:z∈A5.h6)(t:ℤ):(Ý t z).2.1=(Ý (t-1) z).2.2:=by have h:=a8 (fun q:à=>q.2.1) (uT hz (t-1));rw[sub_add_cancel]at h;exact h
lemma gH{z:à}(hz:z∈A5.h6)(t:ℤ):∃m:ℤ,(Ý (t+1) z).2.2=(Ý (t-1) z).2.2-(Ú (Ý t z).1.1 0:ℝ)*(Ý t z).2.2+(m:ℝ):=by have hs:=uT hz t;have hp:=cx hz t;refine⟨-⌊(Ý t z).2.1-(Ú (Ý t z).1.1 0:ℝ)*(Ý t z).2.2⌋,?_⟩;rw[hs];change ç ((Ý t z).2.1-(Ú (Ý t z).1.1 0:ℝ)*(Ý t z).2.2)=_;rw[ç,hp];push_cast;ring
lemma sB(m:ℕ)(p:ℝ×ℝ):(ak^[m] p).2=È p.2 m:=by induction m generalizing p with|zero=>simp|succ m ih=>rw[Ġ,ih,ak];simp[È,Ġ]
lemma n2{p:ℝ×ℝ}(hp:p∈ao)(d:ℕ):Ú ((ak^[d+1] p).1) 0=Ú p.2 d:=by rw[show d+1=Nat.succ d by omega,ü];have xy:=d3 hp d;change Ú (((Ú (ak^[d] p).2 0:ℕ):ℝ)+(ak^[d] p).1)⁻¹ 0=_;rw[gS (gE xy.1),sB];simp[Ú]
lemma Φ{z:à}(hz:z∈A5.h6)(R t:ℕ)(ht:t<2*R):ad R (Ø R z.1) t=Ú (Ý ((t:ℤ)-(R:ℤ)) z).1.1 0:=by
 have hb:z.1∈ao:=hz.1;by_cases WH:t<R
 ·have hd:1≤R-t:=by omega
  rw[ad,bZ ht,Ø,dH (by simpa using WH)];have tz:(t:ℤ)-(R:ℤ)=-((R-t:ℕ):ℤ):=by omega
  rw[tz,Ý,a7 (by omega)];have T5:(-(-((R-t:ℕ):ℤ))).toNat=R-t:=by omega
  rw[T5,B4.nw,show R-t=(R-1-t)+1 by omega,n2 hb]
 ·have ps:(0:ℤ)≤(t:ℤ)-(R:ℤ):=by omega
  rw[ad,bZ ht,Ø,a7 (by simpa using WH),Ý,dH ps];have T5:((t:ℤ)-(R:ℤ)).toNat=t-R:=by omega
  rw[T5,B4.iV,B4.σ];simp[Ú]
lemma zG{z:à}(hz:z∈A5.h6)(R:ℕ)(v:ℕ→ℕ)(hv:∀t,t<2*R→v t=Ú (Ý ((t:ℤ)-(R:ℤ)) z).1.1 0):∀t,t≤R→∃m:ℤ,(Ý (t:ℤ) z).2.2=((ue R v t).1:ℝ)*z.2.2+((ue R v t).2:ℝ)*(Ý (-1) z).2.2+(m:ℝ):=by
 have se:∀t:ℕ,(t≤R→∃m:ℤ,(Ý (t:ℤ) z).2.2=((ue R v t).1:ℝ)*z.2.2+((ue R v t).2:ℝ)*(Ý (-1) z).2.2+(m:ℝ))∧(t+1≤R→∃m:ℤ,(Ý ((t+1:ℕ):ℤ) z).2.2=((ue R v (t+1)).1:ℝ)*z.2.2+((ue R v (t+1)).2:ℝ)*(Ý (-1) z).2.2+(m:ℝ)):=by
  intro t;induction t with
  |zero=>
   constructor;·intro _;refine⟨0,?_⟩;simp[Ý,ue]
   ·intro ht;obtain⟨m,hm⟩:=gH hz 0;have T2:v R=Ú z.1.1 0:=by rw[hv R (by omega)];simp[Ý]
    have WU:=hm;have fL:Ý 0 z=z:=by simp[Ý]
    rw[fL,←T2]at WU;refine⟨m,?_⟩;rw[show((0+1:ℕ):ℤ)=(1:ℤ)by norm_num,show(1:ℤ)=0+1 by norm_num,WU];simp[Ý,ue];ring
  |succ t ih=>
   refine⟨ih.2,?_⟩;intro hR;obtain⟨m1,xw⟩:=ih.1 (by omega);obtain⟨m2,zS⟩:=ih.2 (by omega);obtain⟨m0,Cr⟩:=gH hz ((t:ℤ)+1);have G0:v (R+t+1)=Ú (Ý ((t:ℤ)+1) z).1.1 0:=by
    rw[hv (R+t+1) (by omega)];have tz:(((R+t+1:ℕ):ℤ)-(R:ℤ))=(t:ℤ)+1:=by omega
    rw[tz]
   have hc:ue R v (t+1+1)=((ue R v t).1-(v (R+t+1):ℤ)*(ue R v (t+1)).1,(ue R v t).2-(v (R+t+1):ℤ)*(ue R v (t+1)).2):=rfl;refine⟨m1-(v (R+t+1):ℤ)*m2+m0,?_⟩;rw[←G0]at Cr;have JS:(t:ℤ)+1-1=(t:ℤ):=by omega
   rw[JS]at Cr;have Ng:(Ý ((t:ℤ)+1) z).2.2=((ue R v (t+1)).1:ℝ)*z.2.2+((ue R v (t+1)).2:ℝ)*(Ý (-1) z).2.2+(m2:ℝ):=by simpa using zS
   rw[show((t+1+1:ℕ):ℤ)=(t:ℤ)+1+1 by omega,Cr,xw,Ng,hc];push_cast;ring
 exact fun t ht=>(se t).1 ht
lemma x6{z:à}(hz:z∈A5.h6)(R:ℕ)(v:ℕ→ℕ)(hv:∀t,t<2*R→v t=Ú (Ý ((t:ℤ)-(R:ℤ)) z).1.1 0):∀d,d≤R+1→∃m:ℤ,(Ý (-(d:ℤ)) z).2.2=((dt R v d).1:ℝ)*z.2.2+((dt R v d).2:ℝ)*(Ý (-1) z).2.2+(m:ℝ):=by
 have se:∀d:ℕ,(d≤R+1→∃m:ℤ,(Ý (-(d:ℤ)) z).2.2=((dt R v d).1:ℝ)*z.2.2+((dt R v d).2:ℝ)*(Ý (-1) z).2.2+(m:ℝ))∧(d+1≤R+1→∃m:ℤ,(Ý (-((d+1:ℕ):ℤ)) z).2.2=((dt R v (d+1)).1:ℝ)*z.2.2+((dt R v (d+1)).2:ℝ)*(Ý (-1) z).2.2+(m:ℝ)):=by
  intro d;induction d with
  |zero=>
   constructor;·intro _;refine⟨0,?_⟩;simp[Ý,dt]
   ·intro _;refine⟨0,?_⟩;simp[dt]
  |succ d ih=>
   refine⟨ih.2,?_⟩;intro hR;obtain⟨m1,xw⟩:=ih.1 (by omega);obtain⟨m2,zS⟩:=ih.2 (by omega);obtain⟨m0,Cr⟩:=gH hz (-((d:ℤ)+1));have G0:v (R-d-1)=Ú (Ý (-((d:ℤ)+1)) z).1.1 0:=by
    rw[hv (R-d-1) (by omega)];have tz:(((R-d-1:ℕ):ℤ)-(R:ℤ))=-((d:ℤ)+1):=by omega
    rw[tz]
   have hc:dt R v (d+1+1)=((dt R v d).1+(v (R-d-1):ℤ)*(dt R v (d+1)).1,(dt R v d).2+(v (R-d-1):ℤ)*(dt R v (d+1)).2):=rfl;refine⟨m1+(v (R-d-1):ℤ)*m2-m0,?_⟩;rw[←G0]at Cr;have Qm:-((d:ℤ)+1)+1=-(d:ℤ):=by omega
   have M7:-((d:ℤ)+1)-1=-((d:ℤ)+2):=by omega
   rw[Qm,M7]at Cr;have Ng:(Ý (-((d:ℤ)+1)) z).2.2=((dt R v (d+1)).1:ℝ)*z.2.2+((dt R v (d+1)).2:ℝ)*(Ý (-1) z).2.2+(m2:ℝ):=by simpa using zS
   have aI:(Ý (-((d:ℤ)+2)) z).2.2=(Ý (-(d:ℤ)) z).2.2+(v (R-d-1):ℝ)*(Ý (-((d:ℤ)+1)) z).2.2-(m0:ℝ):=by rw[Cr];ring
   rw[show-((d+1+1:ℕ):ℤ)=-((d:ℤ)+2)by omega,aI,xw,Ng,hc];push_cast;ring
 exact fun d hd=>(se d).1 hd
lemma jZ(R:ℕ)(c:Ľ (2*R+2)→ℤ){z:à}(hz:z∈A5.h6):∃m:ℤ,(∑i:Ľ (2*R+2),(c i:ℝ)*(Ý ((i:ℤ)-(R:ℤ)-1) z).2.2)=(A7.r_ R c (Ø R z.1):ℝ)*z.2.2+(A7.r9 R c (Ø R z.1):ℝ)*(Ý (-1) z).2.2+(m:ℝ):=by
 let v:=ad R (Ø R z.1);have hv:∀t,t<2*R→v t=Ú (Ý ((t:ℤ)-(R:ℤ)) z).1.1 0:=fun t ht=>Φ hz R t ht;have yS:∀i:Ľ (2*R+2),∃m:ℤ,(Ý ((i:ℤ)-(R:ℤ)-1) z).2.2=((A7.pk R v (i:ℕ)).1:ℝ)*z.2.2+((A7.pk R v (i:ℕ)).2:ℝ)*(Ý (-1) z).2.2+(m:ℝ):=by
  intro i;have hi:=i.isLt;by_cases h:R+1≤(i:ℕ);·obtain⟨m,hm⟩:=zG hz R v hv ((i:ℕ)-(R+1)) (by omega);refine⟨m,?_⟩;rw[show(i:ℤ)-(R:ℤ)-1=(((i:ℕ)-(R+1):ℕ):ℤ)by omega,hm,A7.pk,dH h]
  ·obtain⟨m,hm⟩:=x6 hz R v hv (R+1-(i:ℕ)) (by omega);refine⟨m,?_⟩;rw[show(i:ℤ)-(R:ℤ)-1=-((R+1-(i:ℕ):ℕ):ℤ)by omega,hm,A7.pk,a7 h]
 choose m hm using yS;refine⟨∑i:Ľ (2*R+2),c i*m i,?_⟩;calc(∑i:Ľ (2*R+2),(c i:ℝ)*(Ý ((i:ℤ)-(R:ℤ)-1) z).2.2)=∑i:Ľ (2*R+2),((c i:ℝ)*((A7.pk R v (i:ℕ)).1:ℝ)*z.2.2+(c i:ℝ)*((A7.pk R v (i:ℕ)).2:ℝ)*(Ý (-1) z).2.2+(c i:ℝ)*(m i:ℝ)):=by refine ė rfl fun i _=>?_;rw[hm i];ring
 _=(A7.r_ R c (Ø R z.1):ℝ)*z.2.2+(A7.r9 R c (Ø R z.1):ℝ)*(Ý (-1) z).2.2+((∑i:Ľ (2*R+2),c i*m i:ℤ):ℝ):=by rw[dT,dT,←c5,←c5];simp only[A7.r_,A7.r9,v];push_cast;ring
lemma fp(R:ℕ)(c:Ľ (2*R+2)→ℤ){z:à}(hz:z∈A5.h6):è (∑i:Ľ (2*R+2),(c i:ℝ)*(Ý ((i:ℤ)-(R:ℤ)-1) z).2.2)=è ((A7.r9 R c (Ø R z.1):ℝ)*(Ý (-1) z).2.2+(A7.r_ R c (Ø R z.1):ℝ)*z.2.2):=by
 obtain⟨m,hm⟩:=jZ R c hz;rw[hm];have yU:(A7.r_ R c (Ø R z.1):ℝ)*z.2.2+(A7.r9 R c (Ø R z.1):ℝ)*(Ý (-1) z).2.2+(m:ℝ)=(A7.r9 R c (Ø R z.1):ℝ)*(Ý (-1) z).2.2+(A7.r_ R c (Ø R z.1):ℝ)*z.2.2+(m:ℝ):=by ring
 rw[yU,g0]
end B0
open scoped ComplexConjugate BoundedContinuousFunction
namespace A3
instance vz:İ (volume.restrict (Â (0:ℝ) 1)):=by constructor;rw[ay,Ŷ];simp
lemma m5{μ:æ ℝ}[ϴ μ]{f:ℝ→ℝ}(hf:ð f μ){ε t:ℝ}(d5:0<ε)(ht:0≤t)(h:Ü f 2 μ≤À t):μ.real {α:ℝ|ε≤|f α|}≤(t/ε)^2:=by
 have fY:{α:ℝ|ε≤|f α|}={α:ℝ|À ε≤‖f α‖ₑ}:=by ext α;simp only[č,q8];exact(yn (ĥ _)).symm
 have M5:À ε≠0:=by simp[ϻ,qa,d5]
 have Lx:=meas_ge_le_mul_pow_eLpNorm_enorm μ (p:=2) (f:=f) (by norm_num) (by norm_num) hf M5 (fun h=>absurd h Ŝ);have h2:((2:ℝ≥0∞).toReal)=2:=by norm_num
 rw[h2]at Lx;have aI:μ {α:ℝ|ε≤|f α|}≤À ((t/ε)^2):=by
  rw[fY];refine Lx.trans ?_;have v5:Ü f 2 μ^(2:ℝ)≤(À t)^(2:ℝ):=tZ h (by norm_num);refine(Bt v5 _).trans ?_;have wV:(À ε)⁻¹=À ε⁻¹:=(ENNReal.ofReal_inv_of_pos d5).symm;rw[wV];have e1:(À ε⁻¹)^(2:ℝ)=À ((ε⁻¹)^2):=by rw[oU (by positivity)];rw[show(2:ℝ)=((2:ℕ):ℝ)by norm_num,bM]
  have e2:(À t)^(2:ℝ)=À (t^2):=by rw[oU ht];rw[show(2:ℝ)=((2:ℕ):ℝ)by norm_num,bM]
  rw[e1,e2,←ĕ (by positivity)];apply Ew;congr 1;field_simp
 have lq:=Ϡ (by simp) aI;rwa[Ņ (by positivity)]at lq
lemma nF{μ:æ ℝ}[ϴ μ]{f:ℕ→ℝ→ℝ}(hf:∀n,ð (f n) μ)(h:∀η:ℝ,0<η→∀ᶠn:ℕ in ĸ,Ü (f n) 2 μ≤À η){ε:ℝ}(d5:0<ε):ë (fun n:ℕ=>μ.real {α:ℝ|ε≤|f n α|}) ĸ (𝓝 0):=by
 rw[Pm];intro η Ai;have WI:0<ĝ (η/2):=OI.mpr (by linarith);have ht:0<ε*ĝ (η/2):=by positivity
 filter_upwards[h (ε*ĝ (η/2)) ht]with n hn;have hb:=m5 (hf n) d5 ht.le hn;have D9:(ε*ĝ (η/2))/ε=ĝ (η/2):=by field_simp
 rw[D9,Ph (by linarith)]at hb;have rC:0≤μ.real {α:ℝ|ε≤|f n α|}:=rY;rw[í,Ć rC];linarith
lemma wf{μ:æ ℝ}[İ μ]{Z:ℝ→ℝ}(hZ:mi Z 2 μ):Ü (fun α=>Z α-∫β,Z β∂μ) 2 μ≤2*Ü Z 2 μ:=by
 have h1:Ü (fun α=>Z α-∫β,Z β∂μ) 2 μ≤Ü Z 2 μ+Ü (fun _:ℝ=>∫β,Z β∂μ) 2 μ:=ED hZ.aestronglyMeasurable rZ (by norm_num);have h2:Ü (fun _:ℝ=>∫β,Z β∂μ) 2 μ=‖∫β,Z β∂μ‖ₑ:=by rw[eLpNorm_const' _ (by norm_num) (by norm_num)];simp
 have h3:‖∫β,Z β∂μ‖ₑ≤Ü Z 2 μ:=by
  calc‖∫β,Z β∂μ‖ₑ≤∫⁻β,‖Z β‖ₑ∂μ:=enorm_integral_le_lintegral_enorm _
  _=Ü Z 1 μ:=BA.symm
  _≤Ü Z 2 μ:=zC (by norm_num) hZ.aestronglyMeasurable
 rw[h2]at h1;calc Ü (fun α=>Z α-∫β,Z β∂μ) 2 μ≤Ü Z 2 μ+Ü Z 2 μ:=by exact h1.trans (by gcongr)
 _=2*Ü Z 2 μ:=(two_mul _).symm
def ı(L:ℝ)(s:aK ℕ)(Z:ℕ→ℝ→ℝ)(α:ℝ):ℝ:=(1/L)*∑j∈s,(-1:ℝ)^j*(Z j α-∫β in Â (0:ℝ) 1,Z j β)
lemma ax{L:ℝ}{s:aK ℕ}{Z:ℕ→ℝ→ℝ}(hZ:∀j∈s,ð (Z j) (volume.restrict (Â (0:ℝ) 1))):ð (ı L s Z) (volume.restrict (Â (0:ℝ) 1)):=by refine GE ?_ _;refine Finset.aestronglyMeasurable_fun_sum _ ?_;intro j hj;exact((hZ j hj).sub rZ).const_mul _
lemma si{L:ℝ}{s:aK ℕ}{Z Y:ℕ→ℝ→ℝ}(hZ:∀j∈s,Ĕ (Z j) (volume.restrict (Â (0:ℝ) 1)))(hY:∀j∈s,Ĕ (Y j) (volume.restrict (Â (0:ℝ) 1)))(α:ℝ):ı L s Z α-ı L s Y α=ı L s (fun j α=>Z j α-Y j α) α:=by simp only[ı,←Dg,←aX];congr 1;refine ė rfl fun j hj=>?_;rw[ar (hZ j hj) (hY j hj)];ring
lemma k9{L b:ℝ}{s:aK ℕ}{Z:ℕ→ℝ→ℝ}(hL:0<L)(hb:0≤b)(hZ:∀j∈s,mi (Z j) 2 (volume.restrict (Â (0:ℝ) 1)))(Gw:∀j∈s,Ü (Z j) 2 (volume.restrict (Â (0:ℝ) 1))≤À b):Ü (ı L s Z) 2 (volume.restrict (Â (0:ℝ) 1))≤À ((2/L)*s.card*b):=by
 classical
  set μ:æ ℝ:=volume.restrict (Â (0:ℝ) 1)with Jd;set g:ℕ→ℝ→ℝ:=fun j α=>(-1:ℝ)^j*(Z j α-∫β,Z j β∂μ)with hg;have AW:∀j∈s,ð (g j) μ:=by intro j hj;exact(((hZ j hj).aestronglyMeasurable).sub rZ).const_mul _
  have jE:∀j∈s,Ü (g j) 2 μ≤2*À b:=by
   intro j hj;have Ym:g j=((-1:ℝ)^j)•(fun α=>Z j α-∫β,Z j β∂μ):=rfl;have yX:‖((-1:ℝ)^j)‖ₑ=1:=by rw[q8,Pe,sZ,abs_one,I2,EJ]
   have h1:Ü (g j) 2 μ=Ü (fun α=>Z j α-∫β,Z j β∂μ) 2 μ:=by rw[Ym,zs,yX,bY]
   rw[h1];calc Ü (fun α=>Z j α-∫β,Z j β∂μ) 2 μ≤2*Ü (Z j) 2 μ:=wf (hZ j hj)
   _≤2*À b:=by gcongr;exact Gw j hj
  have ZC:ı L s Z=(1/L)•(fun α=>∑j∈s,g j α):=rfl;have S9:‖(1/L)‖ₑ=À (1/L):=Fo (by positivity);have tw:Ü (fun α=>∑j∈s,g j α) 2 μ≤∑j∈s,Ü (g j) 2 μ:=by
   have DW:(fun α=>∑j∈s,g j α)=∑j∈s,g j:=by funext α;simp
   rw[DW];exact Wj (μ:=μ) (p:=2) (f:=g) (s:=s) AW (by norm_num)
  rw[ZC,zs,S9];calc À (1/L)*Ü (fun α=>∑j∈s,g j α) 2 μ≤À (1/L)*∑j∈s,Ü (g j) 2 μ:=by gcongr
  _≤À (1/L)*∑_j∈s,(2*À b):=by gcongr with j hj;exact jE j hj
  _=À (1/L)*((s.card:ℝ≥0∞)*(2*À b)):=by rw[je,qW]
  _=À ((2/L)*s.card*b):=by rw[show((s.card:ℝ≥0∞))=À (s.card:ℝ)from(gf _).symm,show((2:ℝ≥0∞))=À 2 from by rw[show(2:ℝ)=((2:ℕ):ℝ)by norm_num,gf];norm_num,←ĕ (by norm_num:(0:ℝ)≤2),←ĕ (ϫ _),←ĕ (by positivity:(0:ℝ)≤1/L)];congr 1;field_simp<;>ring
lemma kX:0<ì:=by
 unfold ì;have h2:0<Ë 2:=Ϩ (by norm_num);have hp:0<Ż^2:=by positivity
 exact qZ hp (by linarith)
lemma Bq(n:ℕ):0≤Ď n:=by
 rcases eK n with h|h;·simp[Ď,h]
 ·exact dw (by exact_mod_cast h)
lemma vR{n:ℕ}(hn:3≤n):1≤Ď n:=by
 have h3:(3:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 have he:Real.exp 1≤(n:ℝ):=û (ka (Ł Real.exp_one_lt_d9 (by norm_num))) h3;have Ī:(0:ℝ)<(n:ℝ):=by linarith
 rw[Ď,Real.le_log_iff_exp_le Ī];exact he
lemma zZ(n:ℕ):((ω n).card:ℝ)≤Ď n/ì+1:=by
 have ds:ω n⊆õ (ϭ n+1):=Finset.filter_subset _ _;have Aq:(ω n).card≤ϭ n+1:=by simpa using Finset.card_le_card ds
 have rC:0≤Ď n/ì:=cD (Bq n) kX.le;have DZ:((ϭ n:ℕ):ℝ)≤Ď n/ì:=by rw[ϭ];exact yi rC
 calc((ω n).card:ℝ)≤((ϭ n+1:ℕ):ℝ):=by exact_mod_cast Aq
 _=(ϭ n:ℝ)+1:=by push_cast;ring
 _≤Ď n/ì+1:=by linarith
lemma wO(n j:ℕ):Ç fun α:ℝ=>bL α n j:=by have ba:Ç fun α:ℝ=>((ż α n j:ℕ):ℝ):=(Υ (f:=fun m:ℕ=>(m:ℝ))).comp (tm n j);simpa[bL]using(ba.mul (Ξ j)).fract
lemma sC(n j:ℕ):Ç fun α:ℝ=>ń α n j:=by
 have hc:=wO n j;have hx:=Ξ j;have Ek:Ç fun α:ℝ=>CR (È α j) (bL α n j):=by unfold CR;exact((hc.mul (Ù.sub hc)).div (Ù.mul hx)).sub (hc.div Ù)
 have Cq:Ç fun α:ℝ=>(Ú α j:ℝ)*W (į α n j):=(ϯ j).mul (rt.comp (aU n j));exact Ek.sub Cq
lemma qw(n j:ℕ):mi (fun α=>ń α n j) 2 (volume.restrict (Â (0:ℝ) 1)):=by refine lE (sC n j).aestronglyMeasurable zi ?_;filter_upwards[đ Õ,Š]with α š ö;rw[í];simpa[ń]using te α š ö n j
lemma c_(α:ℝ)(n j:ℕ):ù α n j∈kL (0:ℝ) 1:=by cases j with|zero=>show(0:ℝ)∈kL (0:ℝ) 1;constructor<;>norm_num|succ m=>exact⟨ŵ _,Ŧ _⟩
lemma pG(α:ℝ)(n j:ℕ):į α n j∈kL (0:ℝ) 1:=⟨ŵ _,Ŧ _⟩
lemma i0{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n i:ℕ):∀k,0≤ŋ α n i k∧ŋ α n i k≤9:=by
 have hx:∀m:ℕ,È α m∈Â (0:ℝ) 1:=Ċ š ö;have hr:∀m:ℕ,ù α n m∈kL (0:ℝ) 1:=c_ α n;have hs:∀m:ℕ,į α n m∈kL (0:ℝ) 1:=pG α n;have v7:∀k,0≤ŋ α n i k→0≤ŋ α n i (k+1):=fun k hk=>A5.x_ (hx (i+k)).1.le (hr (i+k)).1 (hs (i+k)).2 hk;have PR:∀k,(ŋ α n i (k+1):ℝ)<È α (i+k)*((ŋ α n i k:ℝ)+1)+1:=fun k=>A5.CO (hx (i+k)).1 (hr (i+k)).2 (hs (i+k)).1 _;have sf:∀k:ℕ,È α (i+(k+1))*È α (i+k)≤1/2:=by
  intro k;have aI:È α (i+(k+1))=Þ (È α (i+k)):=by rw[show i+(k+1)=(i+k)+1 from rfl,bk]
  rw[aI,ng];exact A5.tj (hx (i+k))
 have hQ:∀k,(0≤ŋ α n i k∧ŋ α n i k≤9)∧(0≤ŋ α n i (k+1)∧ŋ α n i (k+1)≤9):=by
  intro k;induction k with
  |zero=>
   have Xc:0≤ŋ α n i 0∧ŋ α n i 0≤9:=by show(0:ℤ)≤0∧(0:ℤ)≤9;norm_num
   refine⟨Xc,v7 0 Xc.1,?_⟩;have h1:=PR 0;have tt:=hx (i+0);have h00:ŋ α n i 0=0:=rfl;rw[h00]at h1;have wx:(ŋ α n i (0+1):ℝ)<2:=by push_cast at h1;nlinarith[tt.2,tt.1]
   have lq:ŋ α n i (0+1)<2:=by exact_mod_cast wx
   omega
  |succ k ih=>
   obtain⟨Xb,Oa⟩:=ih;refine⟨Oa,v7 (k+1) Oa.1,?_⟩;have h2:=PR (k+1);have YB:=sf k;have tt:=hx (i+k);have GW:=hx (i+(k+1));have Ro:(0:ℝ)≤(ŋ α n i k:ℝ):=by exact_mod_cast Xb.1
   have ZE:(ŋ α n i k:ℝ)≤9:=by exact_mod_cast Xb.2
   have ZF:(0:ℝ)≤(ŋ α n i (k+1):ℝ):=by exact_mod_cast Oa.1
   have Qr:È α (i+(k+1))*(ŋ α n i (k+1):ℝ)≤È α (i+(k+1))*(È α (i+k)*((ŋ α n i k:ℝ)+1)+1):=Î (PR k).le GW.1.le;have Qq:(È α (i+(k+1))*È α (i+k))*((ŋ α n i k:ℝ)+1)≤(1/2)*((ŋ α n i k:ℝ)+1):=ę YB (by linarith);have nX:(ŋ α n i (k+1+1):ℝ)<8:=by nlinarith[h2,Qr,Qq,GW.2,GW.1.le,ZE]
   have YV:ŋ α n i (k+1+1)<8:=by exact_mod_cast nX
   omega
 exact fun k=>(hQ k).1
lemma KZ(t:ℝ):W (ç t)=W t:=by unfold W;rw[ua]
lemma ga{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(n R j:ℕ):|Ĉ α n R j|≤45/8:=by
 have hx:=Ċ š ö j;have ww:=Ċ š ö (j+1);have sg:0≤Ō α n R j:=(i0 š ö n (j-R) R).1;have Zy:Ō α n R j≤9:=(i0 š ö n (j-R) R).2;have hr:=c_ α n j;have NM:(0:ℝ)≤(Ō α n R j:ℝ):=by exact_mod_cast sg
 have Zx:(Ō α n R j:ℝ)≤9:=by exact_mod_cast Zy
 have Tb:0≤(Ō α n R j:ℝ)+ù α n j:=by linarith[hr.1]
 have VO:(Ō α n R j:ℝ)+ù α n j≤10:=by linarith[hr.2]
 have T3:j9 (È α j) (ù α n j) (į α n j) (Ō α n R j)=ç (į α n j-È α j*((Ō α n R j:ℝ)+ù α n j)):=rfl;have G2:0≤j9 (È α j) (ù α n j) (į α n j) (Ō α n R j):=by rw[T3];exact ŵ _
 have Le:j9 (È α j) (ù α n j) (į α n j) (Ō α n R j)<1:=by rw[T3];exact Ŧ _
 have UZ:|W (j9 (È α j) (ù α n j) (į α n j) (Ō α n R j))-W (į α n j)|≤È α j*((Ō α n R j:ℝ)+ù α n j)/2:=by rw[T3,KZ,show į α n j-È α j*((Ō α n R j:ℝ)+ù α n j)=į α n j+-(È α j*((Ō α n R j:ℝ)+ù α n j))from by ring];have h:=CQ (į α n j) (-(È α j*((Ō α n R j:ℝ)+ù α n j)));rwa[sZ,Ć (ï hx.1.le Tb)]at h
 have v6:=r' (È α j) (È α (j+1)) (j9 (È α j) (ù α n j) (į α n j) (Ō α n R j)) (į α n j) (Ú α j:ℝ) ((Ō α n R j:ℝ)+ù α n j) 10 hx.1 ww.1 ww.2 G2 Le (ϫ _) (dW š ö j) Tb VO (kp G2 Le) UZ;calc|Ĉ α n R j|≤10/2+5/8:=v6
 _=45/8:=by norm_num
lemma tn(n i:ℕ):∀k,Ç fun α:ℝ=>ŋ α n i k:=by intro k;induction k with|zero=>simp only[ŋ];exact Ù|succ k ih=>have ba:Ç fun α:ℝ=>((ŋ α n i k:ℤ):ℝ):=(Υ (f:=fun m:ℤ=>(m:ℝ))).comp ih;have H4:Ç fun α:ℝ=>È α (i+k)*(((ŋ α n i k:ℤ):ℝ)+ù α n (i+k))-į α n (i+k):=((Ξ (i+k)).mul (ba.add (A1.cT n (i+k)))).sub (aU n (i+k));simpa[ŋ,e4]using H4.ceil
lemma os(R n j:ℕ):Ç fun α:ℝ=>Ĉ α n R j:=by
 have ZA:Ç fun α:ℝ=>((Ō α n R j:ℤ):ℝ):=(Υ (f:=fun m:ℤ=>(m:ℝ))).comp (tn n (j-R) R);have hu:Ç fun α:ℝ=>j9 (È α j) (ù α n j) (į α n j) (Ō α n R j):=by have H4:Ç fun α:ℝ=>ç (į α n j-È α j*(((Ō α n R j:ℤ):ℝ)+ù α n j)):=((aU n j).sub ((Ξ j).mul (ZA.add (A1.cT n j)))).fract;simpa[j9]using H4
 have Ek:Ç fun α:ℝ=>CR (È α j) (j9 (È α j) (ù α n j) (į α n j) (Ō α n R j)):=by unfold CR;exact((hu.mul (Ù.sub hu)).div (Ù.mul (Ξ j))).sub (hu.div Ù)
 have Cq:Ç fun α:ℝ=>(Ú α j:ℝ)*W (į α n j):=(ϯ j).mul (rt.comp (aU n j));exact Ek.sub Cq
lemma lH(R n j:ℕ):mi (fun α=>Ĉ α n R j) 2 (volume.restrict (Â (0:ℝ) 1)):=by refine lE (os R n j).aestronglyMeasurable (45/8) ?_;filter_upwards[đ Õ,Š]with α š ö;rw[í];exact ga š ö n R j
lemma um{R K:ℕ}(P:Ñ R K)(n j:ℕ):Ç fun α:ℝ=>P.at α n j:=by
 unfold Ñ.at;refine ņ _ fun r _=>ņ _ fun s _=>aE ?_ ?_;·exact(aP (f:=fun v:Ľ (2*R)→ℕ=>P.coeff v r s)).comp (Đ _ fun _=>A1.Ų _)
 ·exact A1.Ť.measurable.comp (((A1.cT n j).const_mul _).add ((aU n j).const_mul _))
lemma wJ{R K:ℕ}(P:Ñ R K)(α:ℝ)(n j:ℕ):‖P.at α n j‖≤∑w∈P.aA,∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖:=by
 classical
  have aI:‖P.at α n j‖≤∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff (ê R α j) r s‖:=by refine(cQ _ _).trans (Ķ fun r _=>?_);refine(cQ _ _).trans (Ķ fun s _=>?_);rw[br,A1.cS,ώ]
  refine aI.trans ?_;by_cases hw:ê R α j∈P.aA;·exact e_ (f:=fun w=>∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖) (fun w _=>Ę fun _ _=>Ę fun _ _=>ĭ _) hw
  ·have fL:∀r s:ℤ,P.coeff (ê R α j) r s=0:=fun r s=>P.coeff_support _ r s hw;simp only[fL,q6,s6];exact Ę fun _ _=>Ę fun _ _=>Ę fun _ _=>ĭ _
lemma tk{R K:ℕ}(P:Ñ R K)(n j:ℕ):mi (fun α=>(P.at α n j).re) 2 (volume.restrict (Â (0:ℝ) 1)):=by classical refine lE ((BV.comp (um P n j)).aestronglyMeasurable) (∑w∈P.aA,∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖) (Ê fun α=>?_);refine û ?_ (wJ P α n j);rw[í];exact r7 _
lemma xr{K:ℕ}(f:ℤ→ℂ):∑r∈î (-(K:ℤ)) (K:ℤ),f (-r)=∑r∈î (-(K:ℤ)) (K:ℤ),f r:=by
 refine Finset.sum_nbij' (fun r=>-r) (fun r=>-r) ?_ ?_ ?_ ?_ ?_;·intro a ha;simp only[c6]at ha⊢;omega
 ·intro a ha;simp only[c6]at ha⊢;omega
 ·intro a _;exact Df a
 ·intro a _;exact Df a
 ·intro a _;rfl
lemma yA(t:ℝ):(ij ℂ) (è t)=è (-t):=by simp only[è,←Complex.exp_conj];congr 1;simp only[Pb,Complex.conj_I,Complex.conj_ofReal,map_ofNat];push_cast;ring
def AF{R K:ℕ}(U:Ñ R K):Ñ R K where
 coeff w r s:=(ij ℂ) (U.coeff w (-r) (-s));aA:=U.aA;coeff_support:=by intro w r s hw;rw[U.coeff_support w (-r) (-s) hw,map_zero]
 d4:=by intro w r s h;rw[U.d4 w (-r) (-s) (by simpa using h),map_zero]
def yC{R K:ℕ}(U V:Ñ R K):Ñ R K where
 coeff w r s:=U.coeff w r s+V.coeff w r s;aA:=U.aA∪V.aA;coeff_support:=by intro w r s hw;rw[U.coeff_support w r s (fun h=>hw (C_ _ h)),V.coeff_support w r s (fun h=>hw (BS _ h)),dI]
 d4:=by intro w r s h;rw[U.d4 w r s h,V.d4 w r s h,dI]
def vL{R K:ℕ}(c:ℂ)(U:Ñ R K):Ñ R K where
 coeff w r s:=c*U.coeff w r s;aA:=U.aA;coeff_support:=by intro w r s hw;rw[U.coeff_support w r s hw,mul_zero]
 d4:=by intro w r s h;rw[U.d4 w r s h,mul_zero]
@[simp]lemma zH{R K:ℕ}(U:Ñ R K)(w:Ľ (2*R)→ℕ)(r s:ℤ):(AF U).coeff w r s=(ij ℂ) (U.coeff w (-r) (-s)):=rfl
@[simp]lemma vM{R K:ℕ}(U V:Ñ R K)(w:Ľ (2*R)→ℕ)(r s:ℤ):(yC U V).coeff w r s=U.coeff w r s+V.coeff w r s:=rfl
@[simp]lemma uP{R K:ℕ}(c:ℂ)(U:Ñ R K)(w:Ľ (2*R)→ℕ)(r s:ℤ):(vL c U).coeff w r s=c*U.coeff w r s:=rfl
lemma we{R K:ℕ}(U V:Ñ R K)(w:Ì R):(yC U V).Ą w=U.Ą w+V.Ą w:=by simp only[Ñ.Ą,vM,add_mul,dT]
lemma vj{R K:ℕ}(c:ℂ)(U:Ñ R K)(w:Ì R):(vL c U).Ą w=c*U.Ą w:=by simp only[Ñ.Ą,uP,gT,iN]
lemma vk{R K:ℕ}(U:Ñ R K)(w:Ì R):(AF U).Ą w=(ij ℂ) (U.Ą w):=by
 have se:∀G:ℤ→ℤ→ℂ,∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),G r s=∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),G (-r) (-s):=by intro G;rw[←xr (fun r=>∑s∈î (-(K:ℤ)) (K:ℤ),G r s)];exact ė rfl fun r _=>(xr (fun s=>G (-r) s)).symm
 have P6:(ij ℂ) (U.Ą w)=∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),(ij ℂ) (U.coeff (ϐ R w) r s)*è (-((r:ℝ)*eM w (-1)+(s:ℝ)*eM w 0)):=by simp only[Ñ.Ą,map_sum,Pb,yA]
 rw[P6,se (fun r s=>(ij ℂ) (U.coeff (ϐ R w) r s)*è (-((r:ℝ)*eM w (-1)+(s:ℝ)*eM w 0)))];refine ė rfl fun r _=>ė rfl fun s _=>?_;simp only[zH];congr 2;push_cast;ring
def Ag{R K:ℕ}(U:Ñ R K):Ñ R K:=vL (1/2) (yC U (AF U))
lemma qQ{R K:ℕ}(U:Ñ R K)(w:Ì R):(Ag U).Ą w=((U.Ą w).re:ℂ):=by rw[Ag,vj,we,vk,Complex.add_conj];push_cast;ring
lemma uG{R K:ℕ}(U:Ñ R K)(w:Ì R):((Ag U).Ą w).im=0:=by rw[qQ];simp
lemma yG(b:ℝ)(z:ℂ):‖(b:ℂ)-((z.re:ℝ):ℂ)‖≤‖(b:ℂ)-z‖:=by
 have h1:((b:ℂ)-((z.re:ℝ):ℂ))=((b-z.re:ℝ):ℂ):=by push_cast;ring
 have h2:b-z.re=((b:ℂ)-z).re:=by simp
 rw[h1,h2,ϔ,í];exact r7 _
def ŀ(a:ℕ→ℕ):ℕ→ℝ|0=>0|M+1=>((a 0:ℝ)+ŀ (fun k=>a (k+1)) M)⁻¹
lemma cg:∀(M:ℕ)(a:ℕ→ℕ),0≤ŀ a M|0,_=>by simp[ŀ]|M+1,a=>by have h:=cg M (fun k=>a (k+1));simp only[ŀ];exact inv_nonneg.mpr (Ey (ϫ _) h)
lemma gy:∀(M:ℕ)(a:ℕ→ℕ),(∀k,k<M→1≤a k)→ŀ a M≤1
|0,_,_=>by simp[ŀ]
|M+1,a,ha=>by
 have h0:(1:ℝ)≤(a 0:ℝ):=by exact_mod_cast ha 0 (tY M)
 have rC:=cg M (fun k=>a (k+1));simp only[ŀ];exact mf (by linarith)
lemma eb:∀(M:ℕ)(a b:ℕ→ℕ),(∀k,k<M→a k=b k)→ŀ a M=ŀ b M|0,_,_,_=>rfl|M+1,a,b,h=>by simp only[ŀ];rw[h 0 (tY M),eb M (fun k=>a (k+1)) (fun k=>b (k+1)) (fun k hk=>h (k+1) (by omega))]
lemma zV(x:ℝ)(k:ℕ):Ú x (k+1)=Ú (Þ x) k:=by unfold Ú;rw[x2]
lemma lX(M:ℕ):∀{x:ℝ},x∈Â (0:ℝ) 1→Ð x→|x-ŀ (fun k=>Ú x k) M|≤ť x 0 M:=by
 induction M with
 |zero=>intro x hx _;show|x-0|≤ť x 0 0;rw[c8,bA hx.1,pB];exact hx.2.le
 |succ M ih=>
  intro x hx ö;have TU:Þ x∈Â (0:ℝ) 1:=cz ö;have Lq:Ð (Þ x):=a5 ö;have XS:=ih TU Lq;have Fe:(1:ℝ)≤(Ú x 0:ℝ):=by exact_mod_cast Ŭ hx ö 0
  have Je:0≤ŀ (fun k=>Ú (Þ x) k) M:=cg M _;have EP:x=((Ú x 0:ℝ)+Þ x)⁻¹:=by rw[←i6 hx,gD]
  have ve:ŀ (fun k=>Ú x (k+1)) M=ŀ (fun k=>Ú (Þ x) k) M:=eb M _ _ (fun k _=>zV x k);have Jk:ŀ (fun k=>Ú x k) (M+1)=((Ú x 0:ℝ)+ŀ (fun k=>Ú (Þ x) k) M)⁻¹:=by simp only[ŀ];rw[ve]
  have Lu:(0:ℝ)<(Ú x 0:ℝ)+Þ x:=by linarith[TU.1]
  have H_:(0:ℝ)<(Ú x 0:ℝ)+ŀ (fun k=>Ú (Þ x) k) M:=by linarith
  have xZ:((Ú x 0:ℝ)+Þ x)⁻¹-((Ú x 0:ℝ)+ŀ (fun k=>Ú (Þ x) k) M)⁻¹=(ŀ (fun k=>Ú (Þ x) k) M-Þ x)*(((Ú x 0:ℝ)+Þ x)⁻¹*((Ú x 0:ℝ)+ŀ (fun k=>Ú (Þ x) k) M)⁻¹):=by field_simp;ring
  rw[←EP]at xZ;have sf:ť x 0 (M+1)=ť (Þ x) 0 M*x:=by unfold ť;rw[Finset.prod_range_succ'];congr 1
  have h1:|ŀ (fun k=>Ú (Þ x) k) M-Þ x|≤ť (Þ x) 0 M:=by rw[nk];exact XS
  have h2:|x*((Ú x 0:ℝ)+ŀ (fun k=>Ú (Þ x) k) M)⁻¹|≤x:=by
   rw[Ć (ï hx.1.le (xJ.mpr H_).le)];calc x*((Ú x 0:ℝ)+ŀ (fun k=>Ú (Þ x) k) M)⁻¹≤x*1:=Î (mf (by linarith)) hx.1.le
   _=x:=ώ x
  calc|x-ŀ (fun k=>Ú x k) (M+1)|=|ŀ (fun k=>Ú (Þ x) k) M-Þ x| *|x*((Ú x 0:ℝ)+ŀ (fun k=>Ú (Þ x) k) M)⁻¹|:=by rw[Jk,xZ,Ϗ]
  _≤ť (Þ x) 0 M*x:=ό h1 h2 (ĥ _) (jo (Þ x) TU Lq 0 M)
  _=ť x 0 (M+1):=sf.symm
lemma jb(M:ℕ){x:ℝ}(hx:x∈Â (0:ℝ) 1)(ö:Ð x):|x-ŀ (fun k=>Ú x k) M|≤((ő (M+1):ℝ))⁻¹:=û (lX M hx ö) (kn x hx ö 0 M)
lemma pz{δ:ℝ}(ts:0<δ):∃M:ℕ,((ő (M+1):ℝ))⁻¹<δ:=by
 obtain⟨N,hN⟩:=GA (show(0:ℝ)<2*δ/3 by linarith) (show(2:ℝ)/3<1 by norm_num);refine⟨N,ł (lS N) ?_⟩;have h:=iH hN (show(0:ℝ)<3/2 by norm_num);calc(3/2:ℝ)*((2:ℝ)/3)^N<(3/2)*(2*δ/3):=h
 _=δ:=by ring
def Û(R M:ℕ)(w:Ì (R+M)):Ì R:=(fun i=>wA w ((i:ℤ)-(R:ℤ)),fun i=>ŀ (fun k=>wA w ((i:ℤ)-(R:ℤ)+(k:ℤ))) M,fun i=>eM w ((i:ℤ)-(R:ℤ)-1))
structure ñ(R:ℕ)where
 len:ℕ
 D:Ľ len→(Ľ (2*R+1)→ℕ)→ℂ
 c1:Ľ len→aK (Ľ (2*R+1)→ℕ)
 cA:∀l w,w∉c1 l→D l w=0
 g:Ľ len→(Ľ (2*R+1)→ℝ)→ℂ
 Ŵ:∀l,ž (g l)
 c:Ľ len→Ľ (2*R+2)→ℤ
def ñ.eval{R:ℕ}(G:ñ R)(w:Ì R):ℂ:=∑l:Ľ G.len,G.D l w.1*G.g l w.2.1*è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*w.2.2 t)
def ě(R' K:ℕ):ū (Ì R'):={w|∀i:Ľ (2*R'),w.1 (⟨i,by omega⟩:Ľ (2*R'+1))≤K}
lemma av(R' K:ℕ):Í (ě R' K):=by
 have zP:ě R' K=⋂i:Ľ (2*R'),{w:Ì R'|w.1 (⟨i,by omega⟩:Ľ (2*R'+1))≤K}:=by ext w;simp[ě]
 rw[zP];refine ň fun i=>?_;have hm:Ç (fun w:Ì R'=>w.1 (⟨i,by omega⟩:Ľ (2*R'+1))):=(ĵ (⟨i,by omega⟩:Ľ (2*R'+1))).comp ß;have rz:{w:Ì R'|w.1 (⟨i,by omega⟩:Ľ (2*R'+1))≤K}=(fun w:Ì R'=>w.1 (⟨i,by omega⟩:Ľ (2*R'+1)))⁻¹'{n:ℕ|n≤K}:=rfl;rw[rz];exact hm no
lemma vb(R:ℕ):Ç (pD R):=by
 have hW:Ç fun w:Ì R=>W (eM w 0):=rt.comp (Γ R 0);have hA:Ç fun w:Ì R=>((ſ R w R:ℤ):ℝ):=(Υ (f:=fun m:ℤ=>(m:ℝ))).comp (rr R R);have Bb:Ç fun w:Ì R=>j9 (wX w 0) (eM w (-1)) (eM w 0) (ſ R w R):=by have Il:Ç fun w:Ì R=>eM w 0-wX w 0*(((ſ R w R:ℤ):ℝ)+eM w (-1)):=(Γ R 0).sub ((cK R 0).mul (hA.add (Γ R (-1))));exact Il.fract
 have Ek:Ç fun w:Ì R=>CR (wX w 0) (j9 (wX w 0) (eM w (-1)) (eM w 0) (ſ R w R)):=by unfold CR;exact((Bb.mul (Ù.sub Bb)).div (Ù.mul (cK R 0))).sub (Bb.div Ù)
 have Ox:Ç fun w:Ì R=>((wA w 0:ℕ):ℝ):=(Υ (f:=fun m:ℕ=>(m:ℝ))).comp (aO R 0);have Cq:Ç fun w:Ì R=>((wA w 0:ℝ)*W (eM w 0)):=Ox.mul hW;exact Ek.sub Cq
lemma gK(R:ℕ):Ç (ŕ R):=by unfold ŕ;exact Ù.max (Ù.min (vb R))
lemma pC(R:ℕ)(w:Ì R):|ŕ R w|≤45/8:=by
 have v7:-(45/8:ℝ)≤ŕ R w:=by simpa[ŕ]using cR (-(45/8:ℝ)) (min (45/8:ℝ) (pD R w))
 have MA:ŕ R w≤45/8:=by have M8:min (45/8:ℝ) (pD R w)≤(45/8:ℝ):=sT _ _;have Ux:max (-(45/8:ℝ)) (min (45/8:ℝ) (pD R w))≤45/8:=max_le (by norm_num) M8;simpa[ŕ]using Ux
 exact az.mpr ⟨v7,MA⟩
lemma qV(R:ℕ)(α:ℝ)(n j:ℕ)(hj:R+1≤j)(š:α∈Â (0:ℝ) 1)(ö:Ð α):ŕ R (ä R α n j)=Ĉ α n R j:=by
 rw[ŕ,tV R α n j hj];have gM:=ga š ö n R j;have v7:-(45/8:ℝ)≤Ĉ α n R j:=(az.mp gM).1;have MA:Ĉ α n R j≤45/8:=(az.mp gM).2;calc max (-(45/8:ℝ)) (min (45/8:ℝ) (Ĉ α n R j))=max (-(45/8:ℝ)) (Ĉ α n R j):=by simp[min_eq_right MA]
 _=Ĉ α n R j:=by exact max_eq_right v7
variable{R:ℕ}
abbrev ø(R:ℕ):=(Ľ (2*R+1)→ℕ)×(Ľ (2*R+1)→ℝ)×UnitAddTorus (Ľ (2*R+2))
def ñ.ũ(G:ñ R)(w:ø R):ℂ:=∑l:Ľ G.len,G.D l w.1*G.g l w.2.1*γ (G.c l) w.2.2
def ñ.zero(R:ℕ):ñ R where
 len:=0;D:=sQ;c1:=sQ;cA:=by intro l;exact sQ l
 g:=sQ;Ŵ:=by intro l;exact sQ l
 c:=sQ
def ñ.add(G H:ñ R):ñ R where
 len:=G.len+H.len;D:=l7 G.D H.D;c1:=l7 G.c1 H.c1;cA:=by intro l;induction l using l7 with|left l=>simpa using G.cA l|right l=>simpa using H.cA l
 g:=l7 G.g H.g;Ŵ:=by intro l;induction l using l7 with|left l=>simpa using G.Ŵ l|right l=>simpa using H.Ŵ l
 c:=l7 G.c H.c
def ñ.mul(G H:ñ R):ñ R where
 len:=G.len*H.len;D l w:=G.D (Ϝ.symm l).1 w*H.D (Ϝ.symm l).2 w;c1 l:=G.c1 (Ϝ.symm l).1∩H.c1 (Ϝ.symm l).2;cA:=by
  intro l w hw;simp only[Finset.mem_inter,not_and_or]at hw;rcases hw with hw|hw;·rw[G.cA _ _ hw,zero_mul]
  ·rw[H.cA _ _ hw,mul_zero]
 g l x:=G.g (Ϝ.symm l).1 x*H.g (Ϝ.symm l).2 x;Ŵ l:=(G.Ŵ (Ϝ.symm l).1).mul (H.Ŵ (Ϝ.symm l).2);c l t:=G.c (Ϝ.symm l).1 t+H.c (Ϝ.symm l).2 t
def ñ.star(G:ñ R):ñ R where
 len:=G.len;D l w:=(ij ℂ) (G.D l w);c1:=G.c1;cA:=by intro l w hw;simp[G.cA l w hw]
 g l x:=(ij ℂ) (G.g l x);Ŵ l:=continuous_star.comp (G.Ŵ l);c l t:=-G.c l t
lemma Dx(w:ø R):(ñ.zero R).ũ w=0:=by unfold ñ.ũ;change(∑l:Ľ 0,_)=(0:ℂ);exact Fin.sum_univ_zero _
lemma FC(G H:ñ R)(w:ø R):(G.add H).ũ w=G.ũ w+H.ũ w:=by unfold ñ.ũ;change(∑l:Ľ (G.len+H.len),_)=_;rw[Fin.sum_univ_add];simp[ñ.add]
lemma FB(G H:ñ R)(w:ø R):(G.mul H).ũ w=G.ũ w*H.ũ w:=by
 simp only[ñ.ũ,ñ.mul];change(∑l:Ľ (G.len*H.len),_)=_;have YQ(l:Ľ (G.len*H.len)):γ (fun t=>G.c (Ϝ.symm l).1 t+H.c (Ϝ.symm l).2 t) w.2.2=γ (G.c (Ϝ.symm l).1) w.2.2*γ (H.c (Ϝ.symm l).2) w.2.2:=by exact Ti
 simp_rw[YQ];rw[(Ϝ.symm.sum_comp (fun p:Ľ G.len×Ľ H.len=>G.D p.1 w.1*H.D p.2 w.1*(G.g p.1 w.2.1*H.g p.2 w.2.1)*(γ (G.c p.1) w.2.2*γ (H.c p.2) w.2.2)))];rw[Fintype.sum_prod_type,Fintype.sum_mul_sum];simp[gT,Gc,ng]
lemma Dy(G:ñ R)(w:ø R):G.star.ũ w=(ij ℂ) (G.ũ w):=by simp only[ñ.ũ,ñ.star];rw[map_sum];apply ė rfl;intro l _;rw[Pb,Pb];rw[show(fun t=>-G.c l t)=-G.c l by rfl,Th]
lemma iY(G:ñ R):ž G.ũ:=by unfold ñ.ũ;refine jr _ fun l _=>((dl.comp fd).mul ((G.Ŵ l).comp (fd.comp bU))).mul ?_;exact(γ (G.c l)).continuous.comp (bU.comp bU)
def f8(K:ū (ø R))(hK:fy K):aK (Ľ (2*R+1)→ℕ):=((hK.image fd).finite_of_discrete).toFinset
lemma j6{K:ū (ø R)}(hK:fy K){w:ø R}(hw:w∈K):w.1∈f8 K hK:=by rw[f8,zn];exact mem_image_of_mem fj hw
def ñ.cd(K:ū (ø R))(hK:fy K)(g:(Ľ (2*R+1)→ℝ)→ℂ)(hg:ž g):ñ R where
 len:=1;D _ w:=if w∈f8 K hK then 1 else 0;c1 _:=f8 K hK;cA:=by simp
 g _:=g;Ŵ _:=hg;c _ _:=0
lemma gI(K:ū (ø R))(hK:fy K)(g:(Ľ (2*R+1)→ℝ)→ℂ)(hg:ž g){w:ø R}(hw:w∈K):(ñ.cd K hK g hg).ũ w=g w.2.1:=by unfold ñ.ũ;change(∑l:Ľ 1,_)=_;rw[zt];simp only[ñ.cd,j6 hK hw,dH,bY];rw[show(fun _:Ľ (2*R+2)=>(0:ℤ))=0 by rfl,wB,xO,ώ]
def ñ.pn(K:ū (ø R))(hK:fy K)(g:(Ľ (2*R+1)→ℝ)→ℂ)(hg:ž g)(c:Ľ (2*R+2)→ℤ):ñ R where
 len:=1;D _ w:=if w∈f8 K hK then 1 else 0;c1 _:=f8 K hK;cA:=by simp
 g _:=g;Ŵ _:=hg;c _:=c
lemma vO(K:ū (ø R))(hK:fy K)(g:(Ľ (2*R+1)→ℝ)→ℂ)(hg:ž g)(c:Ľ (2*R+2)→ℤ){w:ø R}(hw:w∈K):(ñ.pn K hK g hg c).ũ w=g w.2.1*γ c w.2.2:=by unfold ñ.ũ;change(∑l:Ľ 1,_)=_;rw[zt];simp[ñ.pn,j6 hK hw]
def ñ.k'(a:Ľ (2*R+1)→ℕ):ñ R where
 len:=1;D _ w:=if w=a then 1 else 0;c1 _:={a};cA:=by simp_all
 g _ _:=1;Ŵ _:=Ϲ;c _ _:=0
lemma tb(a:Ľ (2*R+1)→ℕ)(w:ø R):(ñ.k' a).ũ w=if w.1=a then 1 else 0:=by unfold ñ.ũ;change(∑l:Ľ 1,_)=_;rw[zt];simp only[ñ.k',ώ];rw[show(fun _:Ľ (2*R+2)=>(0:ℤ))=0 by rfl,wB,xO,ώ]
def aM{K:ū (ø R)}(G:ñ R):C(K,ℂ):=⟨fun w=>G.ũ w.1,(iY G).comp vt⟩
def es(K:ū (ø R))(hK:fy K)(G:ñ R):Prop:=∀l w,w∉f8 K hK→G.D l w=0
def la(K:ū (ø R))(hK:fy K):StarSubalgebra ℂ C(K,ℂ)where
 carrier:={f|∃G:ñ R,aM G=f∧es K hK G};zero_mem':=⟨ñ.zero R,by ext w;exact Dx w.1,by intro l;exact sQ l⟩;one_mem':=by
  refine⟨ñ.cd K hK (fun _=>1) Ϲ,?_,?_⟩;·ext w;exact gI K hK _ Ϲ w.2
  ·intro l w hw;simp[ñ.cd,hw]
 add_mem':=by
  rintro f g⟨G,rfl,hG⟩⟨H,rfl,hH⟩;refine⟨G.add H,?_,?_⟩;·ext w;exact FC G H w.1
  ·intro l;induction l using l7 with|left l=>simpa[ñ.add]using hG l|right l=>simpa[ñ.add]using hH l
 mul_mem':=by
  rintro f g⟨G,rfl,hG⟩⟨H,rfl,hH⟩;refine⟨G.mul H,?_,?_⟩;·ext w;exact FB G H w.1
  ·intro l w hw;simp[ñ.mul,hG _ _ hw]
 algebraMap_mem':=by
  intro z;refine⟨ñ.cd K hK (fun _=>z) Ϲ,?_,?_⟩;·ext w;have hq:=gI K hK (fun _=>z) Ϲ w.2;simpa[aM]using hq
  ·intro l w hw;simp[ñ.cd,hw]
 star_mem':=by
  rintro f⟨G,rfl,hG⟩;refine⟨G.star,?_,?_⟩;·ext w;exact Dy G w.1
  ·intro l w hw;simp[ñ.star,hG l w hw]
lemma iA(K:ū (ø R))(hK:fy K):(la K hK).SeparatesPoints:=by
 classical
  intro x y wv;by_cases hd:x.1.1=y.1.1
  ·by_cases hr:x.1.2.1=y.1.2.1
   ·have ht:x.1.2.2≠y.1.2.2:=by intro he;apply wv;exact Subtype.ext<|Prod.ext hd (Prod.ext hr he)
    rw[Ne,Ex,zu]at ht;obtain⟨i,hi⟩:=ht;let G:=ñ.pn K hK (fun _=>1) Ϲ (Pi.single i 1);refine⟨_,⟨aM G,⟨G,rfl,?_⟩,rfl⟩,?_⟩;·intro l w hw;simp[G,ñ.pn,hw]
    have hc:sY 1 (x.1.2.2 i)≠sY 1 (y.1.2.2 i):=by rw[fourier_one,fourier_one,Ne,Circle.coe_inj];contrapose! hi;exact AddCircle.injective_toCircle one_ne_zero hi
    simpa[aM,G,vO K hK,Tg]using hc
   ·obtain⟨i,hi⟩:=Function.ne_iff.mp hr;let G:=ñ.cd K hK (fun z=>(z i:ℂ)) (by fun_prop);refine⟨_,⟨aM G,⟨G,rfl,?_⟩,rfl⟩,?_⟩;·intro l w hw;simp[G,ñ.cd,hw]
    simpa[aM,G,gI K hK]using hi
  ·let G:=ñ.k' x.1.1;refine⟨_,⟨aM G,⟨G,rfl,?_⟩,rfl⟩,?_⟩
   ·intro l w hw;have yt:w≠x.1.1:=by intro he;apply hw;simpa[he]using j6 hK x.2
    simp[G,ñ.k',yt]
   simp[aM,G,tb,Ne.symm hd]
lemma cW(K:ū (ø R))(hK:fy K)(f:C(K,ℂ)){ε:ℝ}(d5:0<ε):∃G:ñ R,es K hK G∧∀w:K,‖aM G w-f w‖<ε:=by
 let A:=la K hK;letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK;have Ie:A.topologicalClosure=⊤:=SH A (iA K hK);have hf:f∈closure (A:ū C(K,ℂ)):=by change f∈A.topologicalClosure;rw[Ie];trivial
 obtain⟨g,Ze,tB⟩:=(BP.mp hf) ε d5;obtain⟨G,rfl,hG⟩:=Ze;have v4:‖f-aM G‖<ε:=by simpa[nj]using tB
 refine⟨G,hG,fun w=>?_⟩;have lq:=(f-aM G).norm_coe_le_norm w;rw[SG,kI]at lq;exact lq.trans_lt v4
def ā(R:ℕ)(w:Ì R):ø R:=(w.1,w.2.1,fun i↦(w.2.2 i:ϥ))
def bH(R:ℕ)(q:ø R):Ì R:=(q.1,q.2.1,fun i↦((xq 1 0) (q.2.2 i)).1)
lemma å(R:ℕ):Ç (ā R):=by unfold ā;refine Ĥ ß (Ĥ (ß.comp Ö) ?_);exact Đ _ fun i↦AddCircle.measurable_mk'.comp ((ĵ i).comp (Ö.comp Ö))
lemma fV(R:ℕ):Ç (bH R):=by unfold bH;refine Ĥ ß (Ĥ (ß.comp Ö) ?_);exact Đ _ fun i↦(measurable_subtype_coe.comp (xq 1 0).measurable).comp ((ĵ i).comp (Ö.comp Ö))
lemma cX(G:ñ R)(w:Ì R):G.ũ (ā R w)=G.eval w:=by
 unfold ñ.ũ ñ.eval ā;refine ė rfl fun l _↦?_;congr 1;rw[γ];simp only[SJ];have tw(t:Ľ (2*R+2)→ℝ):è (∑i,t i)=∏i,è (t i):=by unfold è;rw[←Complex.exp_sum];congr 1;push_cast;rw[iN]
 rw[tw];refine wE rfl fun i _↦?_;rw[sX,è];congr 1;push_cast;ring
def b3(R:ℕ):ū (Ì R):={w|(∀i,w.2.1 i∈Â (0:ℝ) 1)∧(∀i,w.2.2 i∈kL (0:ℝ) 1)}
lemma ow{z:à}(hz:z∈A5.h6)(t:ℤ):Ý t z∈A5.h6:=by
 by_cases ht:(0:ℤ)≤t;·rw[Ý,dH ht];exact A5.k3 hz _
 ·rw[Ý,a7 ht];exact A5.eE hz _
lemma j0(R:ℕ){z:à}(hz:z∈A5.h6):Ó R z∈b3 R:=by
 constructor;·intro i;let t:ℤ:=(i:ℤ)-(R:ℤ);change(Ý t z).1.1∈Â (0:ℝ) 1;exact(ow hz t).1.1
 ·intro i;let t:ℤ:=(i:ℤ)-(R:ℤ)-1;change(Ý t z).2.2∈kL (0:ℝ) 1;exact(ow hz t).2.2
lemma g7(R:ℕ):Í (b3 R):=by
 have fY:b3 R=(⋂i,{w:Ì R|w.2.1 i∈Â (0:ℝ) 1})∩(⋂i,{w:Ì R|w.2.2 i∈kL (0:ℝ) 1}):=by ext w;simp[b3]
 rw[fY];refine ii (ň fun i↦?_) (ň fun i↦?_);·exact((ĵ i).comp (ß.comp Ö)) Õ
 ·exact((ĵ i).comp (Ö.comp Ö)) cB
lemma cs(R:ℕ):∀ᵐw∂(ò R),w∈b3 R:=by rw[ò];apply(l4 (ĳ R).aemeasurable (g7 R)).2;filter_upwards[A5.bp]with z hz;exact j0 R hz
lemma ce{w:Ì R}(hw:w∈b3 R):bH R (ā R w)=w:=by ext i<;>simp only[bH,ā];change((ϱ 1 0) (w.2.2 i:ϥ)).1=w.2.2 i;rw[AddCircle.equivIco_coe_eq (by simpa using hw.2 i)]
lemma cZ(R:ℕ):∀ᵐw∂(ò R),bH R (ā R w)=w:=by filter_upwards[cs R]with w hw;exact ce hw
def â(R:ℕ):æ (ø R):=(ò R).map (ā R)
def Μ(R:ℕ)(q:ø R):ℂ:=(ŕ R (bH R q):ℂ)
lemma fU(R:ℕ):Ç (Μ R):=jf.comp ((gK R).comp (fV R))
lemma mJ(R:ℕ):(fun w:Ì R↦(ŕ R w:ℂ))=ᵐ[ò R]fun w↦Μ R (ā R w):=by filter_upwards[cZ R]with w hw;simp[Μ,hw]
local instance lm(R:ℕ):İ (â R):=by constructor;rw[â,aj (å R).aemeasurable ŭ];simp
lemma vU(R:ℕ):mi (Μ R) 2 (â R):=by
 have hm:ð (Μ R) (â R):=(fU R).aestronglyMeasurable;have hb:∀ᵐq∂(â R),‖Μ R q‖≤(45/8:ℝ):=by filter_upwards[]with q;simpa[Μ,ϔ]using pC R (bH R q)
 exact(memLp_top_of_bound hm (45/8) hb).mono_exponent (by norm_num)
def Ū(R K:ℕ):ū (ø R):={q|∀i,q.1 i≤K}
lemma au(R K:ℕ):Í (Ū R K):=by
 have fY:Ū R K=⋂i,{q:ø R|q.1 i≤K}:=by ext q;simp[Ū]
 rw[fY];refine ň fun i↦?_;change Í ((fun q:ø R↦q.1 i)⁻¹'{n:ℕ|n≤K});exact((ĵ i).comp ß) no
lemma ey(R K:ℕ):â R (Ū R K)ᶜ≤À (((2*R+1:ℕ):ℝ)*(2/((K:ℝ)+1))):=by
 have rz:ā R⁻¹'(Ū R K)ᶜ=⋃i:Ľ (2*R+1),{w:Ì R|K+1≤w.1 i}:=by ext w;simp only[ř,l1,Ū,č,zu,qa,bB,ā];exact I5 fun i↦Fr
 rw[â,Ħ (å R) (au R K).compl,rz];refine û (Aa _) ?_;rw[I1];refine û (Ķ (fun i _↦i5 R i K)) ?_;rw[je,xN,xm,qW,←gf,←ĕ (by positivity)]
def ŗ(R K:ℕ):ū (ø R):={a:Ľ (2*R+1)→ℕ|∀i,a i≤K}×ˢ((Ň.pi fun _:Ľ (2*R+1)↦Ï (0:ℝ) 1)×ˢ(Ň:ū (UnitAddTorus (Ľ (2*R+2)))))
lemma al(R K:ℕ):fy (ŗ R K):=by
 refine Gn ?_ (Gn ?_ isCompact_univ)
 ·refine XB ?_;have zP:{a:Ľ (2*R+1)→ℕ|∀i,a i≤K}=Ň.pi fun _:Ľ (2*R+1)↦bn K:=by ext a;simp[Pi.le_def]
  rw[zP];exact XA fun _↦Set.finite_Iic K
 ·exact sV fun _↦isCompact_Icc
def iR(R:ℕ):ū (ø R):={q|∀i,q.2.1 i∈Ï (0:ℝ) 1}
lemma ot(R:ℕ):Í (iR R):=by
 have fY:iR R=⋂i,{q:ø R|q.2.1 i∈Ï (0:ℝ) 1}:=by ext q;simp[iR]
 rw[fY];exact ň fun i↦((ĵ i).comp (ß.comp Ö)) Pa
lemma cv(R:ℕ):∀ᵐq∂(â R),q∈iR R:=by rw[â];apply(l4 (å R).aemeasurable (ot R)).2;filter_upwards[cs R]with w hw;exact fun i↦Ś (hw.1 i)
lemma k_(K:ℕ){a:Ľ (2*R+1)→ℕ}(ha:a∈f8 (ŗ R K) (al R K)):∀i,a i≤K:=by rw[f8,zn]at ha;obtain⟨q,Uk,Yy⟩:=ha;simpa[ŗ,Yy]using Uk.1
lemma dM(K:ℕ){G:ñ R}(hG:es (ŗ R K) (al R K) G){q:ø R}(hq:q∉Ū R K):G.ũ q=0:=by
 unfold ñ.ũ;refine gg fun l _↦?_;rw[hG l q.1];·simp
 ·intro lK;apply hq;exact k_ K lK
lemma vP(R:ℕ)(f:ø R→ℂ)(hf:mi f 2 (â R))(e:ℝ)(he:0<e):∃G:ñ R,Ü (f-G.ũ) 2 (â R)<À e:=by
 letI:Measure.Regular (â R):=ON (â R);obtain⟨h,W1,-⟩:=hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) (show À (e/4)≠0 by positivity);let C:ℝ:=‖h‖+1;have hC:0<C:=by dsimp[C];positivity
 let η:ℝ:=e/4/C;have Ai:0<η:=by dsimp[η];positivity
 have vY:0<η^2:=by positivity
 obtain⟨K,Oc⟩:=tW (((2*R+1:ℕ):ℝ)*2/η^2);have S_:(0:ℝ)<(K:ℝ)+1:=by positivity
 have Bg:((2*R+1:ℕ):ℝ)*(2/((K:ℝ)+1))<η^2:=by rw[ϖ vY]at Oc;rw[←yv,ϖ S_];nlinarith
 let QK:ū (ø R):=ŗ R K;have hQK:fy QK:=al R K;let LG:C(QK,ℂ):=⟨fun q↦h q.1,h.continuous.comp vt⟩;obtain⟨G,ob,wZ⟩:=cW QK hQK LG (show 0<e/4 by positivity);refine⟨G,?_⟩;let E:ū (ø R):=Ū R K;have VJ:Í E:=au R K;have E2:Ü (E.indicator (fun q↦(h q:ℂ)-G.ũ q)) 2 (â R)≤À (e/4):=by
  have Gw:∀ᵐq∂(â R),‖E.indicator (fun q↦(h q:ℂ)-G.ũ q) q‖≤e/4:=by
   filter_upwards[cv R]with q DL;by_cases Hj:q∈E;·rw[Ă Hj];have Uk:q∈QK:=⟨Hj,⟨fun i _↦DL i,jO q.2.2⟩⟩;have hu:=wZ ⟨q,Uk⟩;simpa[aM,LG,kI]using hu.le
   ·rw[ă Hj,q6];exact(cD he.le (by norm_num))
  have hb:=vv (p:=(2:ℝ≥0∞)) Gw;calc Ü (E.indicator (fun q↦(h q:ℂ)-G.ũ q)) 2 (â R)≤â R Ň^(2:ℝ≥0∞).toReal⁻¹*À (e/4):=hb
  _=À (e/4):=by rw[measure_univ,Gs,bY]
 have tA:â R Eᶜ<À (η^2):=ł (ey R K) ((Ŕ vY).mpr Bg);have aa:Ü (Eᶜ.indicator fun q↦(h q:ℂ)) 2 (â R)<À (e/4):=by
  have D8:∀ᵐq∂(â R),‖Eᶜ.indicator (fun q↦(h q:ℂ)) q‖≤‖Eᶜ.indicator (fun _↦(C:ℂ)) q‖:=by
   filter_upwards[]with q;by_cases Hj:q∈Eᶜ
   ·rw[Ă Hj,Ă Hj];have M3:‖(C:ℂ)‖=C:=by rw[ϔ,vC hC.le]
    rw[M3];exact(h.norm_coe_le_norm q).trans (by dsimp[C];linarith)
   ·simp[ă Hj]
  refine ł (CX D8) ?_;rw[mh VJ.compl (by norm_num) (by norm_num)];have MD:(1:ℝ)/(2:ℝ≥0∞).toReal=(1/2:ℝ):=by norm_num
  rw[MD,←K3,ϔ,vC hC.le];have Hc:(À (η^2))^((1:ℝ)/2)=À η:=by rw[oU Ai.le,←bM (À η) 2,←i3];norm_num
  have Uq:À C≠0:=by simp[ϻ,qa,hC]
  calc À C*â R Eᶜ^((1:ℝ)/2)<À C*À η:=by refine qd Uq Ŝ ?_;rw[←Hc];exact e8 tA (by norm_num)
  _=À (e/4):=by rw[←ĕ hC.le];congr 1;dsimp[η];field_simp
 have ap:(fun q↦(h q:ℂ)-G.ũ q)=ᵐ[â R]E.indicator (fun q↦(h q:ℂ)-G.ũ q)+Eᶜ.indicator (fun q↦(h q:ℂ)):=by
  filter_upwards[]with q;by_cases Hj:q∈E;·simp[Hj]
  ·have VG:G.ũ q=0:=dM K (by simpa[QK]using ob) Hj;simp[Hj,VG]
 have xw:ð (E.indicator (fun q↦(h q:ℂ)-G.ũ q)) (â R):=((h.continuous.measurable.sub (iY G).measurable).indicator VJ).aestronglyMeasurable;have zS:ð (Eᶜ.indicator fun q↦(h q:ℂ)) (â R):=(h.continuous.measurable.indicator VJ.compl).aestronglyMeasurable;have Y_:Ü ((fun q↦(h q:ℂ))-G.ũ) 2 (â R)<À (e/2):=by
  change Ü (fun q↦(h q:ℂ)-G.ũ q) 2 (â R)<À (e/2);rw[kK ap];calc Ü (E.indicator (fun q↦(h q:ℂ)-G.ũ q)+Eᶜ.indicator (fun q↦(h q:ℂ))) 2 (â R)≤Ü (E.indicator (fun q↦(h q:ℂ)-G.ũ q)) 2 (â R)+Ü (Eᶜ.indicator fun q↦(h q:ℂ)) 2 (â R):=dJ xw zS (by norm_num)
  _<À (e/4)+À (e/4):=by exact xp (ϕ Ŝ E2) E2 aa
  _=À (e/2):=by rw[←ρ (by positivity) (by positivity)];congr 1;ring
 have Kx:f-G.ũ=(f-(h:ø R→ℂ))+((h:ø R→ℂ)-G.ũ):=by funext q;simp only[eu,et];ring
 rw[Kx];have Uu:ð (f-(h:ø R→ℂ)) (â R):=hf.aestronglyMeasurable.sub h.continuous.measurable.aestronglyMeasurable;have Ut:ð ((h:ø R→ℂ)-G.ũ) (â R):=h.continuous.measurable.aestronglyMeasurable.sub (iY G).measurable.aestronglyMeasurable;calc Ü ((f-(h:ø R→ℂ))+((h:ø R→ℂ)-G.ũ)) 2 (â R)≤Ü (f-(h:ø R→ℂ)) 2 (â R)+Ü ((h:ø R→ℂ)-G.ũ) 2 (â R):=dJ Uu Ut (by norm_num)
 _<À (e/4)+À (e/2):=by exact xp (ϕ Ŝ W1) W1 Y_
 _<À e:=by rw[←ρ (by positivity) (by positivity)];exact(Ŕ he).mpr (by linarith)
lemma zd(R:ℕ)(ε:ℝ)(d5:0<ε):∃G:ñ R,Ü (fun w:Ì R=>((ŕ R w:ℂ))-G.eval w) 2 (ò R)<À ε:=by obtain⟨G,hG⟩:=vP R (Μ R) (vU R) ε d5;refine⟨G,?_⟩;have hm:ð (fun q↦Μ R q-G.ũ q) (â R):=(fU R).aestronglyMeasurable.sub (iY G).measurable.aestronglyMeasurable;change Ü (fun q↦Μ R q-G.ũ q) 2 (â R)<À ε at hG;rw[â,L5 hm (å R).aemeasurable]at hG;refine(kK ?_).trans_lt hG;filter_upwards[mJ R]with w hw;rw[hw];change Μ R (ā R w)-G.eval w=Μ R (ā R w)-G.ũ (ā R w);rw[cX]
lemma km(R M:ℕ)(w:Ì (R+M)):(Û R M w).1=(ď (á R M) w).1:=by
 funext i;have hi:=i.isLt;have hc:0≤(i:ℤ)-(R:ℤ)+((R+M:ℕ):ℤ)∧(i:ℤ)-(R:ℤ)+((R+M:ℕ):ℤ)<2*((R+M:ℕ):ℤ)+1:=⟨by omega,by omega⟩;simp only[Û,ď,wA,bZ hc];have kz:((i:ℤ)-(R:ℤ)+((R+M:ℕ):ℤ)).toNat=(i:ℕ)+(R+M-R):=by omega
 simp only[kz]
lemma kl(R M:ℕ)(w:Ì (R+M)):(Û R M w).2.2=(ď (á R M) w).2.2:=by
 funext i;have hi:=i.isLt;have hc:0≤(i:ℤ)-(R:ℤ)-1+((R+M:ℕ):ℤ)+1∧(i:ℤ)-(R:ℤ)-1+((R+M:ℕ):ℤ)+1<2*((R+M:ℕ):ℤ)+2:=⟨by omega,by omega⟩;simp only[Û,ď,eM,bZ hc];have kz:((i:ℤ)-(R:ℤ)-1+((R+M:ℕ):ℤ)+1).toNat=(i:ℕ)+(R+M-R):=by omega
 simp only[kz]
lemma bd(R M:ℕ)(w:Ì (R+M))(i:Ľ (2*R+1)):(ď (á R M) w).2.1 i=wX w ((i:ℤ)-(R:ℤ)):=by
 have hi:=i.isLt;have hc:0≤(i:ℤ)-(R:ℤ)+((R+M:ℕ):ℤ)∧(i:ℤ)-(R:ℤ)+((R+M:ℕ):ℤ)<2*((R+M:ℕ):ℤ)+1:=⟨by omega,by omega⟩;simp only[ď,wX,bZ hc];have kz:((i:ℤ)-(R:ℤ)+((R+M:ℕ):ℤ)).toNat=(i:ℕ)+(R+M-R):=by omega
 simp only[kz]
lemma mX{R':ℕ}{w:Ì R'}(h:bq R' w){t:ℤ}(h1:-(R':ℤ)≤t)(k:ℕ)(hk:t+(k:ℤ)≤(R':ℤ)):È (wX w t) k=wX w (t+(k:ℤ)):=by
 induction k with
 |zero=>simp
 |succ k ih=>
  have Nm:t+(k:ℤ)≤(R':ℤ):=by push_cast at hk;omega
  rw[bk,ih Nm];have aI:=h.2 (t+(k:ℤ)) (by omega) (by push_cast at hk;omega);rw[←aI];congr 1;push_cast;ring
lemma g5{R':ℕ}{w:Ì R'}(h:bq R' w){t:ℤ}(h1:-(R':ℤ)≤t)(k:ℕ)(hk:t+(k:ℤ)+1≤(R':ℤ)):wA w (t+(k:ℤ))=Ú (wX w t) k:=by have HJ:=mX h h1 k (by omega);have hA:=(h.1 (t+(k:ℤ)) (by omega) (by omega)).2.2;rw[hA,←HJ];rfl
lemma qx(R:ℕ):Ç (ϐ R):=Đ _ fun _=>aO R _
lemma nr{X:Type*}[ļ X]:∀(M:ℕ)(a:X→ℕ→ℕ),(∀k,Ç fun x=>a x k)→Ç fun x=>ŀ (a x) M|0,_,_=>by simpa only[ŀ]using(Ù:Ç fun _:X=>(0:ℝ))|M+1,a,ha=>by have h0:Ç fun x:X=>((a x 0:ℕ):ℝ):=(Υ (f:=fun m:ℕ=>(m:ℝ))).comp (ha 0);have h1:Ç fun x:X=>ŀ (fun k=>a x (k+1)) M:=nr M (fun x k=>a x (k+1)) fun k=>ha (k+1);exact(h0.add h1).inv
lemma b'{R:ℕ}(G:ñ R):Ç G.eval:=by
 unfold ñ.eval;refine ņ _ fun l _=>aE (aE ?_ ?_) ?_;·exact(aP (f:=G.D l)).comp ß
 ·exact((G.Ŵ l).measurable).comp (ß.comp Ö)
 ·refine A1.Ť.measurable.comp ?_;exact ņ _ fun t _=>((ĵ t).comp (Ö.comp Ö)).const_mul _
lemma g6(R M:ℕ):Ç (Û R M):=by
 unfold Û;refine Ĥ ?_ (Ĥ ?_ ?_);·exact Đ _ fun _=>aO _ _
 ·exact Đ _ fun _=>nr M _ fun _=>aO _ _
 ·exact Đ _ fun _=>Γ _ _
lemma lI{R K:ℕ}(P:Ñ R K):Ç P.Ą:=by
 unfold Ñ.Ą;refine ņ _ fun r _=>ņ _ fun s _=>aE ?_ ?_;·exact(aP (f:=fun v:Ľ (2*R)→ℕ=>P.coeff v r s)).comp (qx R)
 ·exact A1.Ť.measurable.comp (((Γ R (-1)).const_mul _).add ((Γ R 0).const_mul _))
lemma w7(R:ℕ)(G:ñ R)(ε:ℝ)(d5:0<ε):∃M:ℕ,1≤M∧Ü (fun w:Ì (R+M)=>G.eval (ď (á R M) w)-G.eval (Û R M w)) 2 (ò (R+M))<À ε:=by
 classical
  have F5:(0:ℝ)≤∑l:Ľ G.len,∑v∈G.c1 l,‖G.D l v‖:=Ę fun l _=>Ę fun v _=>ĭ _;set A:ℝ:=∑l:Ľ G.len,∑v∈G.c1 l,‖G.D l v‖with IW;have Xo:(0:ℝ)<A+1:=by linarith
  set L7:ℝ:=ε/(2*(A+1))with JI;have Pz:0<L7:=qZ d5 (by linarith);set K:ū (Ľ (2*R+1)→ℝ):=Ň.pi fun _=>Ï (0:ℝ) 1 with hK;obtain⟨δ,tr,ts⟩:∃δ:ℝ,0<δ∧∀l:Ľ G.len,∀x∈K,∀y∈K,dist x y<δ→dist (G.g l x) (G.g l y)<L7:=by
   have PS:∀l:Ľ G.len,∃δ:ℝ,0<δ∧∀x∈K,∀y∈K,dist x y<δ→dist (G.g l x) (G.g l y)<L7:=by intro l;have tD:fy K:=sV fun _=>isCompact_Icc;have T4:L0 (G.g l) K:=tD.uniformContinuousOn_of_continuous (G.Ŵ l).continuousOn;rcases xM.mp T4 L7 Pz with⟨δ,tr,ts⟩;exact⟨δ,tr,fun x hx y hy wv=>ts x hx y hy wv⟩
   choose Ts GR Mp using PS;rcases LW (Ľ G.len)with hE|hNE;·exact⟨1,ab,fun l=>(hE.false l).elim⟩
   ·refine⟨mS.inf' Dp Ts,?_,?_⟩;·rw[Fy];exact fun l _=>GR l
    ·intro l x hx y hy wv;exact Mp l x hx y hy (Ł wv (Jx _ (I' l)))
  obtain⟨p',CH⟩:=pz tr;let M:=p'+1;have y8:1≤M:=by simp[M]
  have AY:(0:ℝ)<ő (p'+1):=by exact_mod_cast(q9.mpr (by omega:0<p'+1))
  have AX:(0:ℝ)<ő (p'+2):=by exact_mod_cast(q9.mpr (by omega:0<p'+2))
  have D7:((ő (p'+1):ℕ):ℝ)≤(ő (p'+2):ℝ):=by exact_mod_cast(GC (n:=p'+1))
  have hM:((ő (M+1):ℝ))⁻¹<δ:=by rw[show M+1=p'+2 by simp[M]];exact ł ((Xw AX AY).2 D7) CH
  refine⟨M,y8,?_⟩;have FY:∀ᵐw∂(ò (R+M)),‖G.eval (ď (á R M) w)-G.eval (Û R M w)‖≤ε/2:=by
   filter_upwards[ec (R+M)]with w hw;have HX:=km R M w;have ME:=kl R M w;have pw:G.eval (ď (á R M) w)-G.eval (Û R M w)=∑l:Ľ G.len,G.D l ((ď (á R M) w).1)*(G.g l ((ď (á R M) w).2.1)-G.g l ((Û R M w).2.1))*è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(ď (á R M) w).2.2 t):=by unfold ñ.eval;rw[←aX];refine ė rfl fun l _=>?_;rw[HX,ME];ring
   have FL:(ď (á R M) w).2.1∈K:=by intro i _;rw[bd];have hi:=i.isLt;have uD:=(hw.1 ((i:ℤ)-(R:ℤ)) (by push_cast;omega) (by push_cast;omega)).1;exact⟨uD.1.le,uD.2.le⟩
   have DC:(Û R M w).2.1∈K:=by
    intro i _;change ŀ (fun k=>wA w ((i:ℤ)-(R:ℤ)+(k:ℤ))) M∈Ï (0:ℝ) 1;refine⟨cg M _,gy M _ fun k hk=>?_⟩;have hi:=i.isLt;have h1:-(((R+M):ℕ):ℤ)≤(i:ℤ)-(R:ℤ)+(k:ℤ):=by push_cast;omega
    have h2:(i:ℤ)-(R:ℤ)+(k:ℤ)≤(((R+M):ℕ):ℤ):=by push_cast;omega
    obtain⟨uD,ö,pX⟩:=hw.1 _ h1 h2;rw[pX];exact Ŭ uD ö 0
   have tB:dist ((ď (á R M) w).2.1) ((Û R M w).2.1)<δ:=by
    rw[Wd tr];intro i;have hi:=i.isLt;have h1:-(((R+M):ℕ):ℤ)≤(i:ℤ)-(R:ℤ):=by push_cast;omega
    have Sm:(i:ℤ)-(R:ℤ)≤(((R+M):ℕ):ℤ):=by push_cast;omega
    obtain⟨uD,ö,-⟩:=hw.1 ((i:ℤ)-(R:ℤ)) h1 Sm;have Jk:ŀ (fun k=>wA w ((i:ℤ)-(R:ℤ)+(k:ℤ))) M=ŀ (fun k=>Ú (wX w ((i:ℤ)-(R:ℤ))) k) M:=eb M _ _ (fun k hk=>g5 hw h1 k (by push_cast;omega));rw[a1,bd];show|wX w ((i:ℤ)-(R:ℤ))-ŀ (fun k=>wA w ((i:ℤ)-(R:ℤ)+(k:ℤ))) M|<δ;rw[Jk];exact ł (jb M uD ö) hM
   rw[pw];refine û (cQ _ _) (û (Ķ (g:=fun l=>(∑v∈G.c1 l,‖G.D l v‖)*L7) ?_) ?_)
   ·intro l _;rw[br,br,A1.cS,ώ];have VQ:‖G.D l ((ď (á R M) w).1)‖≤∑v∈G.c1 l,‖G.D l v‖:=by
     by_cases hu:(ď (á R M) w).1∈G.c1 l;·exact e_ (fun v _=>ĭ _) hu
     ·rw[G.cA l _ hu,q6];exact Ę fun v _=>ĭ _
    have UL:‖G.g l ((ď (á R M) w).2.1)-G.g l ((Û R M w).2.1)‖≤L7:=by have h:=ts l _ FL _ DC tB;rw[nj]at h;exact h.le
    exact ό VQ UL (ĭ _) (Ę fun v _=>ĭ _)
   ·rw[←c5,←IW];have h2:A*L7≤ε/2:=by rw[JI,←yv,bD (by linarith:(0:ℝ)<2*(A+1)) (by norm_num:(0:ℝ)<2)];nlinarith
    exact h2
  calc Ü (fun w:Ì (R+M)=>G.eval (ď (á R M) w)-G.eval (Û R M w)) 2 (ò (R+M))≤(ò (R+M)) Ň^(2:ℝ≥0∞).toReal⁻¹*À (ε/2):=vv FY
  _=À (ε/2):=by rw[measure_univ,Gs,bY]
  _<À ε:=by rw[Ŕ d5];linarith
lemma tK{R:ℕ}(G:ñ R):∃B:ℝ,0≤B∧∀v:Ì R,(∀i,v.2.1 i∈Ï (0:ℝ) 1)→‖G.eval v‖≤B:=by
 have hD:∀(l:Ľ G.len)(u:Ľ (2*R+1)→ℕ),‖G.D l u‖≤∑v∈G.c1 l,‖G.D l v‖:=by
  intro l u;by_cases hu:u∈G.c1 l;·exact e_ (fun v _=>ĭ _) hu
  ·rw[G.cA l u hu,q6];exact Ę fun v _=>ĭ _
 have hg:∀l:Ľ G.len,∃C:ℝ,0≤C∧∀x∈Ň.pi fun _:Ľ (2*R+1)=>Ï (0:ℝ) 1,‖G.g l x‖≤C:=by intro l;obtain⟨C,hC⟩:=(sV fun _:Ľ (2*R+1)=>isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn (G.Ŵ l).continuousOn;exact⟨max C 0,du _ _,fun x hx=>û (hC x hx) (cR _ _)⟩
 choose Cg VT hCg using hg;refine⟨∑l:Ľ G.len,(∑v∈G.c1 l,‖G.D l v‖)*Cg l,?_,?_⟩;·exact Ę fun l _=>ï (Ę fun v _=>ĭ _) (VT l)
 ·intro v hv;refine û (cQ _ _) (Ķ fun l _=>?_);rw[br,br,A1.cS,ώ];have Yh:v.2.1∈Ň.pi fun _:Ľ (2*R+1)=>Ï (0:ℝ) 1:=fun i _=>hv i;exact ό (hD l v.1) (hCg l _ Yh) (ĭ _) (Ę fun u _=>ĭ _)
lemma sN(R M:ℕ)(G:ñ R):∃B:ℝ,0≤B∧∀ᵐw∂(ò (R+M)),‖G.eval (Û R M w)‖≤B:=by
 obtain⟨B,O6,hB⟩:=tK G;refine⟨B,O6,?_⟩;filter_upwards[ec (R+M)]with w hw;refine hB _ fun i=>?_;refine⟨cg M _,gy M _ fun k hk=>?_⟩;have hi:=i.isLt;have h1:-(((R+M):ℕ):ℤ)≤(i:ℤ)-(R:ℤ)+(k:ℤ):=by push_cast;omega
 have h2:(i:ℤ)-(R:ℤ)+(k:ℤ)≤(((R+M):ℕ):ℤ):=by push_cast;omega
 obtain⟨uD,ö,pX⟩:=hw.1 _ h1 h2;rw[pX];exact Ŭ uD ö 0
lemma eQ(R' K:ℕ):ò R' ((ě R' K)ᶜ)≤À ((2*(R':ℝ))*(2/((K:ℝ)+1))):=by
 have D':(ě R' K)ᶜ=⋃i:Ľ (2*R'),{w:Ì R'|K+1≤w.1 (⟨i,by omega⟩:Ľ (2*R'+1))}:=by ext w;simp only[ě,l1,č,zu,qa,bB];exact I5 fun i=>Fr
 rw[D'];refine û (Aa _) ?_;rw[I1];refine û (Ķ (fun i _=>i5 R' (⟨i,by omega⟩:Ľ (2*R'+1)) K)) ?_;rw[je,xN,xm,qW,←gf,←ĕ (by positivity)];refine ģ (Ew ?_);push_cast;ring
lemma w4(R M:ℕ)(G:ñ R)(ε:ℝ)(d5:0<ε):∃K:ℕ,Ü (fun w:Ì (R+M)=>G.eval (Û R M w)-(ě (R+M) K).indicator (fun v=>G.eval (Û R M v)) w) 2 (ò (R+M))<À ε:=by
 obtain⟨B,O6,VY⟩:=sN R M G;have Ou:(0:ℝ)<B+1:=by linarith
 set δ:ℝ:=ε/(B+1)with AK;have ts:0<δ:=qZ d5 Ou;have PB:(0:ℝ)<δ^2:=by positivity
 obtain⟨K,Oc⟩:=tW ((2*((R+M:ℕ):ℝ))*2/δ^2);have S_:(0:ℝ)<(K:ℝ)+1:=by positivity
 have Bg:(2*((R+M:ℕ):ℝ))*(2/((K:ℝ)+1))<δ^2:=by rw[ϖ PB]at Oc;rw[←yv,ϖ S_];nlinarith
 refine⟨K,?_⟩;have D8:∀ᵐw∂(ò (R+M)),‖G.eval (Û R M w)-(ě (R+M) K).indicator (fun v=>G.eval (Û R M v)) w‖≤‖((ě (R+M) K)ᶜ).indicator (fun _=>B+1) w‖:=by
  filter_upwards[VY]with w hw;by_cases SR:w∈ě (R+M) K;·rw[Ă SR,K2,q6,ă (by simpa using SR)];simp
  ·rw[ă SR,c8,Ă (by simpa using SR),vC (by linarith)];linarith
 refine ł (CX D8) ?_;rw[mh (av (R+M) K).compl (by norm_num) (by norm_num)];have MD:(1:ℝ)/(2:ℝ≥0∞).toReal=(1/2:ℝ):=by norm_num
 rw[MD,Fo (by linarith:(0:ℝ)≤B+1)];have Kd:ò (R+M) ((ě (R+M) K)ᶜ)<À (δ^2):=ł (eQ (R+M) K) ((Ŕ PB).mpr Bg);have Hc:(À (δ^2))^((1:ℝ)/2)=À δ:=by rw[oU ts.le,←bM (À δ) 2,←i3];norm_num
 have M5:À (B+1)≠0:=by simp[ϻ,qa,Ou]
 calc À (B+1)*ò (R+M) ((ě (R+M) K)ᶜ)^((1:ℝ)/2)<À (B+1)*À δ:=by refine qd M5 Ŝ ?_;rw[←Hc];exact e8 Kd (by norm_num)
 _=À ε:=by rw[←ĕ (by linarith)];congr 1;rw[AK];field_simp
lemma o8(R M K:ℕ)(G:ñ R)(y8:1≤M):∃K':ℕ,∃P:Ñ (R+M) K',∀ᵐw∂(ò (R+M)),(ě (R+M) K).indicator (fun v=>G.eval (Û R M v)) w=P.Ą w:=by
 let R':=R+M;let aA:aK (Ľ (2*R')→ℕ):=q5 (fun _:Ľ (2*R')=>õ (K+1));let iB(w:Ľ (2*R')→ℕ):Ľ (2*R)→ℕ:=fun i=>w ⟨M+(i:ℕ),by have:=i.isLt;dsimp[R'];omega⟩;let dQ(w:Ľ (2*R')→ℕ):Ľ (2*R+1)→ℕ:=fun i=>w ⟨M+(i:ℕ),by have:=i.isLt;dsimp[R'];omega⟩;let e'(w:Ľ (2*R')→ℕ):Ľ (2*R+1)→ℝ:=fun i=>ŀ (fun k=>if hk:k<M then w ⟨M+(i:ℕ)+k,by have:=i.isLt;dsimp[R'];omega⟩else 0) M;let A(l:Ľ G.len)(w:Ľ (2*R')→ℕ):ℤ:=A7.r_ R (G.c l) (iB w);let B(l:Ľ G.len)(w:Ľ (2*R')→ℕ):ℤ:=A7.r9 R (G.c l) (iB w);let Az(l:Ľ G.len)(w:Ľ (2*R')→ℕ):ℂ:=G.D l (dQ w)*G.g l (e' w);let qp:aK (Ľ G.len×(Ľ (2*R')→ℕ)):=mS×ˢaA;let K':ℕ:=qp.sup (fun p=>(B p.1 p.2).natAbs+(A p.1 p.2).natAbs);let P:Ñ R' K':={
  coeff:=fun w r s=>if w∈aA then∑l:Ľ G.len,if r=B l w∧s=A l w then Az l w else 0 else 0,aA:=aA,coeff_support:=by intro w r s hw;simp[hw]
  d4:=by
   intro w r s Gu;by_cases hw:w∈aA
   ·simp only[hw,z3];refine gg fun l _=>?_;by_cases hm:r=B l w∧s=A l w
    ·have hp:(l,w)∈qp:=by simp[qp,hw]
     have lq:(B l w).natAbs+(A l w).natAbs≤K':=mM (f:=fun p=>(B p.1 p.2).natAbs+(A p.1 p.2).natAbs) hp;rw[dH hm];exfalso;rw[hm.1,hm.2]at Gu;omega
    ·rw[a7 hm]
   ·simp[hw]};refine⟨K',P,?_⟩;have y_:Ç G.eval:=by
  unfold ñ.eval;refine ņ _ fun l _=>aE (aE ?_ ?_) ?_;·exact(aP (f:=G.D l)).comp ß
  ·exact((G.Ŵ l).measurable).comp (ß.comp Ö)
  ·refine A1.Ť.measurable.comp ?_;exact ņ _ fun t _=>((ĵ t).comp (Ö.comp Ö)).const_mul _
 have Bi:∀(m:ℕ)(a:Ì R'→ℕ→ℕ),(∀k,Ç fun w=>a w k)→Ç fun w=>ŀ (a w) m:=by intro m;induction m with|zero=>intro a _;simpa only[ŀ]using(Ù:Ç fun _:Ì R'=>(0:ℝ))|succ m ih=>intro a ha;have h0:Ç fun w:Ì R'=>((a w 0:ℕ):ℝ):=(Υ (f:=fun q:ℕ=>(q:ℝ))).comp (ha 0);have h1:Ç fun w:Ì R'=>ŀ (fun k=>a w (k+1)) m:=ih (fun w k=>a w (k+1)) fun k=>ha (k+1);exact(h0.add h1).inv
 have vh:Ç (Û R M):=by unfold Û;refine Ĥ (Đ _ fun _=>aO _ _) (Ĥ ?_ (Đ _ fun _=>Γ _ _));exact Đ _ fun _=>Bi M _ fun _=>aO _ _
 have El:Ç fun w:Ì R'=>(ě R' K).indicator (fun v=>G.eval (Û R M v)) w:=sr (y_.comp vh) (av R' K);have wY:Ç (ϐ R'):=Đ _ fun _=>aO R' _;have Ej:Ç P.Ą:=by
  unfold Ñ.Ą;refine ņ _ fun r _=>ņ _ fun s _=>aE ?_ ?_;·exact(aP (f:=fun v:Ľ (2*R')→ℕ=>P.coeff v r s)).comp wY
  ·exact A1.Ť.measurable.comp (((Γ R' (-1)).const_mul _).add ((Γ R' 0).const_mul _))
 have Bh:Í {w:Ì R'|(ě R' K).indicator (fun v=>G.eval (Û R M v)) w=P.Ą w}:=am El Ej;rw[ò,l4 (ĳ R').aemeasurable Bh];filter_upwards[A5.bp]with z hz;have lK:ϐ R' (Ó R' z)=Ø R' z.1:=by funext i;rw[ϐ,ϟ R' z (by omega) (by omega)];exact(B0.Φ hz R' (i:ℕ) i.isLt).symm.trans (by simp[ad])
 have pr:∀i:Ľ (2*R'),(Ó R' z).1 ⟨(i:ℕ),by have:=i.isLt;omega⟩=Ø R' z.1 i:=by
  intro i;have hi:=rU lK i;have hc:0≤(i:ℤ)-(R':ℤ)+(R':ℤ)∧(i:ℤ)-(R':ℤ)+(R':ℤ)<2*(R':ℤ)+1:=by omega
  have kz:(⟨((i:ℤ)-(R':ℤ)+(R':ℤ)).toNat,by omega⟩:Ľ (2*R'+1))=⟨(i:ℕ),by have:=i.isLt;omega⟩:=by apply Fin.ext;simp only[Ja];omega
  simpa only[ϐ,wA,bZ hc,kz]using hi
 have k2:Ó R' z∈ě R' K↔Ø R' z.1∈aA:=by
  rw[iL];simp only[ě,č,aY];constructor;·intro h i;have hi:=h i;rw[pr i]at hi;exact l3 hi
  ·intro h i;have hi:=h i;rw[pr i];exact yh hi
 by_cases hw:Ø R' z.1∈aA
 ·rw[Ă (k2.mpr hw)];have v_:iB (Ø R' z.1)=Ø R z.1:=by
   funext i;have y4:=B0.Φ hz R' (M+(i:ℕ)) (by have:=i.isLt;dsimp[R'];omega);have DH:=B0.Φ hz R (i:ℕ) i.isLt;have tE:M+(i:ℕ)<2*R':=by have:=i.isLt;dsimp[R'];omega
   have tF:Ø R' z.1 ⟨M+(i:ℕ),tE⟩=Ú (Ý (((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by simpa[ad,tE]using y4
   have AP:Ø R z.1 i=Ú (Ý ((i:ℤ)-(R:ℤ)) z).1.1 0:=by simpa[ad,i.isLt]using DH
   simp only[iB];calc Ø R' z.1 ⟨M+(i:ℕ),_⟩=Ú (Ý (((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)) z).1.1 0:=tF
   _=Ú (Ý ((i:ℤ)-(R:ℤ)) z).1.1 0:=by
    have tz:(((M+(i:ℕ):ℕ):ℤ)-(R':ℤ))=(i:ℤ)-(R:ℤ):=by dsimp[R'];omega
    rw[tz]
   _=Ø R z.1 i:=AP.symm
  have y1:(Û R M (Ó R' z)).1=dQ (Ø R' z.1):=by
   funext i;simp only[Û,dQ];rw[ϟ R' z (by dsimp[R'];omega) (by dsimp[R'];omega)];have y4:=B0.Φ hz R' (M+(i:ℕ)) (by have:=i.isLt;dsimp[R'];omega);have tE:M+(i:ℕ)<2*R':=by have:=i.isLt;dsimp[R'];omega
   have tF:Ø R' z.1 ⟨M+(i:ℕ),tE⟩=Ú (Ý (((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by simpa[ad,tE]using y4
   calc
   Ú (Ý ((i:ℤ)-(R:ℤ)) z).1.1 0=Ú (Ý (((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by
    have tz:((i:ℤ)-(R:ℤ))=(((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)):=by dsimp[R'];omega
    rw[tz]
   _=Ø R' z.1 ⟨M+(i:ℕ),_⟩:=tF.symm
  have tv:(Û R M (Ó R' z)).2.1=e' (Ø R' z.1):=by
   funext i;simp only[Û,e'];apply eb;intro k hk;rw[bZ hk,ϟ R' z (by dsimp[R'];omega) (by have:=i.isLt;dsimp[R'];omega)];have y4:=B0.Φ hz R' (M+(i:ℕ)+k) (by have:=i.isLt;dsimp[R'];omega);have tE:M+(i:ℕ)+k<2*R':=by have:=i.isLt;dsimp[R'];omega
   have tF:Ø R' z.1 ⟨M+(i:ℕ)+k,tE⟩=Ú (Ý (((M+(i:ℕ)+k:ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by simpa[ad,tE]using y4
   calc
   Ú (Ý ((i:ℤ)-(R:ℤ)+(k:ℤ)) z).1.1 0=Ú (Ý (((M+(i:ℕ)+k:ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by
    have tz:((i:ℤ)-(R:ℤ)+(k:ℤ))=(((M+(i:ℕ)+k:ℕ):ℤ)-(R':ℤ)):=by dsimp[R'];omega
    rw[tz]
   _=Ø R' z.1 ⟨M+(i:ℕ)+k,_⟩:=tF.symm
  have Cz:∀l:Ľ G.len,è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(Û R M (Ó R' z)).2.2 t)=è ((B l (Ø R' z.1):ℝ)*eM (Ó R' z) (-1)+(A l (Ø R' z.1):ℝ)*eM (Ó R' z) 0):=by
   intro l;have hc:=B0.fp R (G.c l) hz;simp only[A,B,v_];rw[Ĵ R' z (by dsimp[R'];omega) (by omega),Ĵ R' z (by dsimp[R'];omega) (by omega)];calc è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(Û R M (Ó R' z)).2.2 t)=è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(Ý ((t:ℤ)-(R:ℤ)-1) z).2.2):=by congr 2;funext t;simp only[Û];rw[Ĵ R' z (by have:=t.isLt;dsimp[R'];omega) (by have:=t.isLt;dsimp[R'];omega)]
   _=_:=hc
   _=_:=by simp[Ý]
  have xv:∀l:Ľ G.len,B l (Ø R' z.1)∈î (-(K':ℤ)) (K':ℤ)∧A l (Ø R' z.1)∈î (-(K':ℤ)) (K':ℤ):=by
   intro l;have hp:(l,Ø R' z.1)∈qp:=by simp[qp,hw]
   have lq:(B l (Ø R' z.1)).natAbs+(A l (Ø R' z.1)).natAbs≤K':=mM (f:=fun p=>(B p.1 p.2).natAbs+(A p.1 p.2).natAbs) hp;have CJ:|B l (Ø R' z.1)|≤(K':ℤ):=by rw[iM];exact_mod_cast(û (á _ _) lq)
   have CK:|A l (Ø R' z.1)|≤(K':ℤ):=by rw[iM];exact_mod_cast(û (oS _ _) lq)
   exact⟨c6.mpr (az.mp CJ),c6.mpr (az.mp CK)⟩
  unfold ñ.eval Ñ.Ą;simp only[P,hw,z3,lK];rw[y1,tv];simp only[Az];simp_rw[Cz];symm;simp_rw[c5];calc
  (∑r∈î (-(K':ℤ)) (K':ℤ),∑s∈î (-(K':ℤ)) (K':ℤ),∑l:Ľ G.len,(if r=B l (Ø R' z.1)∧s=A l (Ø R' z.1)then Az l (Ø R' z.1)else 0)*è ((r:ℝ)*eM (Ó R' z) (-1)+(s:ℝ)*eM (Ó R' z) 0))=∑l:Ľ G.len,∑r∈î (-(K':ℤ)) (K':ℤ),∑s∈î (-(K':ℤ)) (K':ℤ),(if r=B l (Ø R' z.1)∧s=A l (Ø R' z.1)then Az l (Ø R' z.1)else 0)*è ((r:ℝ)*eM (Ó R' z) (-1)+(s:ℝ)*eM (Ó R' z) 0):=by
   calc _=∑r∈î (-(K':ℤ)) (K':ℤ),∑l:Ľ G.len,∑s∈î (-(K':ℤ)) (K':ℤ),(if r=B l (Ø R' z.1)∧s=A l (Ø R' z.1)then Az l (Ø R' z.1)else 0)*è ((r:ℝ)*eM (Ó R' z) (-1)+(s:ℝ)*eM (Ó R' z) 0):=by refine ė rfl fun r _=>?_;rw[e7]
   _=_:=by rw[e7]
  _=∑l:Ľ G.len,Az l (Ø R' z.1)*è ((B l (Ø R' z.1):ℝ)*eM (Ó R' z) (-1)+(A l (Ø R' z.1):ℝ)*eM (Ó R' z) 0):=by
   refine ė rfl fun l _=>?_;rw[e9 (B l (Ø R' z.1))]
   ·rw[e9 (A l (Ø R' z.1))];·simp
    ·intro s _ hs;rw[a7 (by rintro⟨_,P9⟩;exact hs P9)];simp
    ·intro h;exact(h (xv l).2).elim
   ·intro r _ hr;refine gg fun s _=>?_;rw[a7 (by rintro⟨Qa,_⟩;exact hr Qa)];simp
   ·intro h;exact(h (xv l).1).elim
  _=_:=rfl
 ·rw[ă (fun h=>hw (k2.mp h))];unfold Ñ.Ą;simp[P,lK,hw]
lemma qR{R M:ℕ}(f:Ì R→ℂ)(hf:Ç f):Ü (fun w:Ì (R+M)=>f (ď (á R M) w)) 2 (ò (R+M))=Ü f 2 (ò R):=by rw[←cI (á R M)];exact(L5 hf.aestronglyMeasurable (υ (á R M)).aemeasurable).symm
lemma bR(R:ℕ):∀ε>0,∃M K:ℕ,∃P:Ñ (R+M) K,(∀w:Ì (R+M),(P.Ą w).im=0)∧Ü (fun w:Ì (R+M)=>((ŕ R (ď (á R M) w):ℂ)-P.Ą w)) 2 (ò (R+M))<À ε:=by
 intro ε d5;have IR:Ç (ŕ R):=gK R;obtain⟨G,hG⟩:=zd R (ε/4) (by linarith);obtain⟨M,y8,hM⟩:=w7 R G (ε/4) (by linarith);obtain⟨K,hK⟩:=w4 R M G (ε/4) (by linarith);obtain⟨K',P,hP⟩:=o8 R M K G y8;refine⟨M,K',(Ag P),fun w=>uG P w,?_⟩;set ν:æ (Ì (R+M)):=ò (R+M)with XV;set π:=ď (á R M)with hπ;set F0:Ì (R+M)→ℂ:=fun w=>((ŕ R (π w):ℂ))with O4;set F1:Ì (R+M)→ℂ:=fun w=>G.eval (π w)with hF1;set F2:Ì (R+M)→ℂ:=fun w=>G.eval (Û R M w)with hF2;set F3:Ì (R+M)→ℂ:=(ě (R+M) K).indicator (fun v=>G.eval (Û R M v))with hF3;have Qx:Ç F0:=jf.comp (IR.comp (υ _));have Kf:Ç F1:=(b' G).comp (υ _);have Ke:Ç F2:=(b' G).comp (g6 R M);have Uy:Ç F3:=sr Ke (av (R+M) K);have Qd:Ü (fun w=>F0 w-(Ag P).Ą w) 2 ν≤Ü (fun w=>F0 w-P.Ą w) 2 ν:=by refine eLpNorm_mono fun w=>?_;rw[qQ];exact yG _ _
 have Vr:∀ᵐw∂ν,F3 w=P.Ą w:=by simpa only[XV,hF3]using hP
 have ap:(fun w=>F0 w-P.Ą w)=ᵐ[ν]fun w=>((F0 w-F1 w)+(F1 w-F2 w))+(F2 w-F3 w):=by filter_upwards[Vr]with w hw;rw[←hw];ring
 have G3:Ü (fun w=>((F0 w-F1 w)+(F1 w-F2 w))+(F2 w-F3 w)) 2 ν≤Ü (fun w=>(F0 w-F1 w)+(F1 w-F2 w)) 2 ν+Ü (fun w=>F2 w-F3 w) 2 ν:=dJ (((Qx.sub Kf).add (Kf.sub Ke)).aestronglyMeasurable) ((Ke.sub Uy).aestronglyMeasurable) (by norm_num);have PV:Ü (fun w=>(F0 w-F1 w)+(F1 w-F2 w)) 2 ν≤Ü (fun w=>F0 w-F1 w) 2 ν+Ü (fun w=>F1 w-F2 w) 2 ν:=dJ ((Qx.sub Kf).aestronglyMeasurable) ((Kf.sub Ke).aestronglyMeasurable) (by norm_num);have Cs:Ü (fun w=>F0 w-F1 w) 2 ν=Ü (fun w:Ì R=>((ŕ R w:ℂ))-G.eval w) 2 (ò R):=qR (M:=M) (fun w=>((ŕ R w:ℂ))-G.eval w) (jf.comp IR|>.sub (b' G));have h1:Ü (fun w=>F0 w-F1 w) 2 ν<À (ε/4):=by rw[Cs];exact hG
 calc Ü (fun w=>F0 w-(Ag P).Ą w) 2 ν≤Ü (fun w=>F0 w-P.Ą w) 2 ν:=Qd
 _=Ü (fun w=>((F0 w-F1 w)+(F1 w-F2 w))+(F2 w-F3 w)) 2 ν:=kK ap
 _≤(Ü (fun w=>F0 w-F1 w) 2 ν+Ü (fun w=>F1 w-F2 w) 2 ν)+Ü (fun w=>F2 w-F3 w) 2 ν:=û G3 (by gcongr)
 _≤(À (ε/4)+À (ε/4))+À (ε/4):=by gcongr<;>first|exact h1.le|exact hM.le|exact hK.le
 _=À (3*ε/4):=by rw[←ρ (by linarith) (by linarith),←ρ (by linarith) (by linarith)];congr 1;ring
 _<À ε:=(Ŕ d5).mpr (by linarith)
end A3
lemma bR(R:ℕ):∀ε>0,∃M K:ℕ,∃P:Ñ (R+M) K,(∀w:Ì (R+M),(P.Ą w).im=0)∧Ü (fun w:Ì (R+M)=>((ŕ R (ď (á R M) w):ℂ)-P.Ą w)) 2 (ò (R+M))<À ε:=A3.bR R
lemma sx{C c:ℝ}(hc:0<c):ë (fun n:ℕ=>C*(Real.exp (-c*ĝ (Ď n))+Real.exp (-c*ĉ n))) ĸ (𝓝 0):=by have hL:ë (fun n:ℕ=>Ď n) ĸ ĸ:=s3.comp eH;have xu:ë (fun n:ℕ=>ĝ (Ď n)) ĸ ĸ:=Real.tendsto_sqrt_atTop.comp hL;have h1:ë (fun n:ℕ=>Real.exp (-c*ĝ (Ď n))) ĸ (𝓝 0):=Dj.comp (xu.const_mul_atTop_of_neg (by linarith));have h2:ë (fun n:ℕ=>Real.exp (-c*ĉ n)) ĸ (𝓝 0):=Dj.comp (A6.d2.const_mul_atTop_of_neg (by linarith));simpa using(h1.add h2).const_mul C
lemma xP{n R j:ℕ}(CE:R≤j)(w:Ľ (2*R)→ℕ):‖(∫α in Â (0:ℝ) 1,A1.aT R w 0 0 α n j)-A1.aG R w 0 0‖≤(527/540:ℝ)^(j-R)*Ë 2*2:=by
 have Io:(∫α in Â (0:ℝ) 1,A1.aT R w 0 0 α n j)=((∫α in Â (0:ℝ) 1,A8.oF R w (È α (j-R)):ℝ):ℂ):=by rw[←mg];refine Js Õ ?_;intro α _;exact C7.o4 CE w α n
 have P5:A1.aG R w 0 0=((∫y,A8.oF R w y∂A0.Å:ℝ):ℂ):=by rw[A6.qu,A8.xT,←A8.sF]
 have Ni:=C2.sE (A8.oF R w) (A8.vV R w) 2 (by norm_num) (fun y _=>A8.Bn R w y) (j-R);rw[Io,P5,←oW,ϔ,í];exact Ni
lemma uw(R:ℕ)(w:Ľ (2*R)→ℕ)(r s:ℤ)(n j:ℕ):fD (fun α=>A1.aT R w r s α n j) (Â (0:ℝ) 1) volume:=by refine Gl.mp (lE (A1.kV R w r s n j).aestronglyMeasurable 1 (Ê fun α=>A1.oj R w r s α n j))
namespace A3
def Ĺ(R n j:ℕ):æ (ø R):=(ų R n j).map (ā R)
lemma oZ:∃C:ℝ,0<C∧∀(m K:ℕ),volume {α:ℝ|α∈Â (0:ℝ) 1∧K<Ú α m}≤À (C/((K:ℝ)+1)):=by
 obtain⟨C,hC,aa⟩:=vl;refine⟨C,hC,fun m K↦?_⟩;have v1:(volume {α:ℝ|α∈Â (0:ℝ) 1∧K<Ú α m}).toReal≤C/((K:ℝ)+1):=by
  have h:=aa 1 (fun _:Ľ 1↦m) (fun _:Ľ 1↦(K:ℝ)+1) (fun a b _↦Subsingleton.elim a b) (fun _↦by show(1:ℝ)≤(K:ℝ)+1;have hK:(0:ℝ)≤(K:ℝ):=ϫ K;linarith);have fY:{α:ℝ|α∈Â (0:ℝ) 1∧∀i:Ľ 1,(fun _:Ľ 1↦(K:ℝ)+1) i≤(Ú α ((fun _:Ľ 1↦m) i):ℝ)}={α:ℝ|α∈Â (0:ℝ) 1∧K<Ú α m}:=by
   ext α;simp only[č,and_congr_right_iff];intro _;constructor;·intro h;have hm:=h 0;beta_reduce at hm;exact_mod_cast hm
   ·intro h i;have hr:(K:ℝ)+1≤(Ú α m:ℝ):=by exact_mod_cast h
    simpa using hr
  rw[fY]at h;simpa[pow_one,Fin.prod_univ_one,ni]using h
 have nX:volume {α:ℝ|α∈Â (0:ℝ) 1∧K<Ú α m}≠⊤:=by refine ϕ ?_ (Ğ (fun _ h↦h.1));rw[Ŷ];exact Ŝ
 rw[←gY nX];exact ģ v1
lemma cG(R:ℕ):∃C:ℝ,0<C∧∀(K n j:ℕ),R≤j→Ĺ R n j (Ū R K)ᶜ≤À (((2*R+1:ℕ):ℝ)*C/((K:ℝ)+1)):=by
 obtain⟨C,hC,aa⟩:=oZ;refine⟨C,hC,fun K n j hj↦?_⟩;have DR(i:Ľ (2*R+1)):j+(i:ℕ)-R=(j-R)+(i:ℕ):=by omega
 have rz:(fun α:ℝ↦ā R (ä R α n j))⁻¹'(Ū R K)ᶜ=⋃i:Ľ (2*R+1),{α:ℝ|K<Ú α ((j-R)+(i:ℕ))}:=by ext α;simp only[ř,l1,Ū,č,zu,qa,bB,ā,ä];exact I5 fun i↦by rw[DR i]
 rw[Ĺ,ų,dp (å R) (Ě R n j),Ħ ((å R).comp (Ě R n j)) (au R K).compl];change(volume.restrict (Â (0:ℝ) 1)) ((fun α:ℝ↦ā R (ä R α n j))⁻¹'(Ū R K)ᶜ)≤_;rw[rz];refine û (Aa _) ?_;rw[I1];have yX(i:Ľ (2*R+1)):(volume.restrict (Â (0:ℝ) 1)) {α:ℝ|K<Ú α ((j-R)+(i:ℕ))}≤À (C/((K:ℝ)+1)):=by
  have hm:Í {α:ℝ|K<Ú α ((j-R)+(i:ℕ))}:=oP Ù (A1.Ų ((j-R)+(i:ℕ)));rw[Ϻ hm];have fY:{α:ℝ|K<Ú α ((j-R)+(i:ℕ))}∩Â (0:ℝ) 1={α:ℝ|α∈Â (0:ℝ) 1∧K<Ú α ((j-R)+(i:ℕ))}:=by ext α;simp[and_comm]
  rw[fY];exact aa _ _
 calc∑i:Ľ (2*R+1),(volume.restrict (Â (0:ℝ) 1)) {α:ℝ|K<Ú α ((j-R)+(i:ℕ))}≤∑_i:Ľ (2*R+1),À (C/((K:ℝ)+1)):=Ķ (fun i _↦yX i)
 _=À (((2*R+1:ℕ):ℝ)*C/((K:ℝ)+1)):=by rw[je,xN,xm,qW,←gf,←ĕ (by positivity)];congr 1;field_simp
lemma ϵ(R':ℕ):∀ᶠn:ℕ in ĸ,∀j∈ω n,R'+1≤j:=by
 filter_upwards[A6.d2.eventually_ge_atTop ((R'+1:ℝ)/200)]with n hn;intro j hj;have Jg:200*ĉ n≤(j:ℝ):=((Ŗ.1 hj).2).1;have ba:(R'+1:ℝ)≤200*ĉ n:=by nlinarith
 exact_mod_cast ba.trans Jg
end A3
namespace D0
section
variable{Ω J:Type*}[ļ Ω][Bv Ω][pf Ω]
lemma ProbabilityMeasure.eT(μ:ProbabilityMeasure Ω)(r8:ℕ→J→ProbabilityMeasure Ω)(z0:ℕ→ū J)(qI:∀f:Λ Ω ℝ,∀ε>0,∀ᶠn in ĸ,∀j∈z0 n,|(∫x,f x∂(r8 n j:æ Ω))-∫x,f x∂(μ:æ Ω)|<ε){ns:ℕ→ℕ}(M2:ë ns ĸ ĸ){js:ℕ→J}(Y0:∀ᶠk in ĸ,js k∈z0 (ns k)):ë (fun k↦r8 (ns k) (js k)) ĸ (𝓝 μ):=by refine Jv.mpr fun f↦?_;refine c4.mpr fun ε d5↦?_;apply gX.mp;filter_upwards[M2.eventually (qI f ε d5),Y0]with k hk k2;simpa[a1]using hk (js k) k2
end
section
variable{Ω:Type*}[ļ Ω][Bv Ω][pf Ω][xl Ω]
lemma ProbabilityMeasure.gh{ι:Type*}{L:Filter ι}{μ:ProbabilityMeasure Ω}{r8:ι→ProbabilityMeasure Ω}(Jd:ë r8 L (𝓝 μ)){E:ū Ω}(hE:(μ:æ Ω) (lB E)=0):ë (fun i↦(r8 i:æ Ω) E) L (𝓝 ((μ:æ Ω) E)):=Ju Jd hE
lemma ProbabilityMeasure.jA{μ:ProbabilityMeasure Ω}{r8:ℕ→ProbabilityMeasure Ω}(Jd:ë r8 ĸ (𝓝 μ)){f:Ω→ℝ}{M:ℝ}(hf:ð f (μ:æ Ω))(Zi:∀i,ð f (r8 i:æ Ω))(rC:0≤f)(CA:f≤fun _↦M)(FT:∀ᵐt∂volume.restrict (jP 0 M),(μ:æ Ω) (lB {x|t≤f x})=0):ë (fun i↦∫x,f x∂(r8 i:æ Ω)) ĸ (𝓝 (∫x,f x∂(μ:æ Ω))):=by
 have hint:Ĕ f (μ:æ Ω):=by refine⟨hf,vF (ź M).2 ?_⟩;exact Ê fun x↦by simpa[Ć (rC x)]using CA x
 have QN:∀i,Ĕ f (r8 i:æ Ω):=fun i↦by refine⟨Zi i,vF (ź M).2 ?_⟩;exact Ê fun x↦by simpa[Ć (rC x)]using CA x
 rw[hint.integral_eq_integral_Ioc_meas_le (Ê rC) (Ê CA)];simp_rw[(QN _).integral_eq_integral_Ioc_meas_le (Ê rC) (Ê CA)];apply tendsto_integral_of_dominated_convergence (fun _:ℝ↦1);·intro i;have hm:Ç (fun t:ℝ↦(r8 i:æ Ω).real {x:Ω|t≤f x}):=Antitone.measurable fun(s t:ℝ)MN↦measureReal_mono (μ:=(r8 i:æ Ω)) (fun _ hx↦MN.trans hx) (ŏ _ _);exact hm.aestronglyMeasurable.restrict
 ·haveI:ϴ (volume.restrict (jP 0 M)):=by constructor;simp
  exact ź 1
 ·intro i;filter_upwards[]with t;rw[í,Ć rY];simpa only[Pi.one_apply]using measureReal_le_one (μ:=(r8 i:æ Ω))
 ·filter_upwards[FT]with t ht;exact(r6 (ŏ (μ:æ Ω) {x|t≤f x})).comp (ProbabilityMeasure.gh Jd ht)
omit[pf Ω][xl Ω]in lemma fB(μ:ProbabilityMeasure Ω){f:Ω→ℝ}(hf:Ç f)(tC:∀ᵐx∂(μ:æ Ω),ŧ f x):∀ᵐt∂volume,(μ:æ Ω) (lB {x|t≤f x})=0:=by
 have qJ:(μ:æ Ω) {x|¬ŧ f x}=0:=by rw[Ž];simpa only[č,not_not]using tC
 filter_upwards[meas_le_ae_eq_meas_lt (μ:æ Ω) volume f]with t ht;have DR:(μ:æ Ω) {x|f x=t}=0:=by
  have pw:{x:Ω|f x=t}={x|t≤f x}\{x|t<f x}:=by
   ext x;simp only[č,mem_diff];constructor;·intro xz;exact⟨by rw[xz],by rw[xz];exact Gz _⟩
   ·intro hx;exact xg (qY hx.2) hx.1
  rw[pw,Ac (μ:=(μ:æ Ω)) (s₁:={x:Ω|t≤f x}) (s₂:={x:Ω|t<f x}) (fun x hx↦show t≤f x from ka hx) ((hf measurableSet_Ioi).nullMeasurableSet) (ŏ _ _),ht];simp
 apply œ (t:={x|f x=t}∪{x|¬ŧ f x}) _ (OM DR qJ);intro x hx;by_cases hc:ŧ f x
 ·left;apply xg
  ·apply qY;intro Ji;have Ht:{y:Ω|t<f y}∈𝓝 x:=hc.eventually (isOpen_Ioi.mem_nhds Ji);have wW:x∈interior {y:Ω|t≤f y}:=by rw[Fm];filter_upwards[Ht]with y hy;exact ka hy
   exact hx.2 wW
  ·apply qY;intro wx;have Ht:{y:Ω|f y<t}∈𝓝 x:=hc.eventually (isOpen_Iio.mem_nhds wx);have wW:x∈interior ({y:Ω|t≤f y}ᶜ):=by rw[Fm];simpa only[compl_setOf,qa]using Ht
   have Zk:x∈lB ({y:Ω|t≤f y}ᶜ):=by simpa only[Wb]using hx
   exact ϳ.1 (disjoint_interior_frontier (s:={y:Ω|t≤f y}ᶜ)) wW Zk
 ·exact Or.inr hc
lemma ProbabilityMeasure.kt{μ:ProbabilityMeasure Ω}{r8:ℕ→ProbabilityMeasure Ω}(Jd:ë r8 ĸ (𝓝 μ)){f:Ω→ℝ}{M:ℝ}(hf:Ç f)(tC:∀ᵐx∂(μ:æ Ω),ŧ f x)(rC:0≤f)(CA:f≤fun _↦M):ë (fun i↦∫x,f x∂(r8 i:æ Ω)) ĸ (𝓝 (∫x,f x∂(μ:æ Ω))):=by apply ProbabilityMeasure.jA Jd hf.aestronglyMeasurable (fun _↦hf.aestronglyMeasurable) rC CA;exact(fB μ hf tC).filter_mono (ae_mono jQ)
end
section
variable{Ω J:Type*}[ļ Ω][Bv Ω][pf Ω][xl Ω]
lemma ProbabilityMeasure.iD(μ:ProbabilityMeasure Ω)(r8:ℕ→J→ProbabilityMeasure Ω)(z0:ℕ→ū J)(qI:∀g:Λ Ω ℝ,∀ε>0,∀ᶠn in ĸ,∀j∈z0 n,|(∫x,g x∂(r8 n j:æ Ω))-∫x,g x∂(μ:æ Ω)|<ε){f:Ω→ℝ}{M:ℝ}(hf:Ç f)(tC:∀ᵐx∂(μ:æ Ω),ŧ f x)(rC:0≤f)(CA:f≤fun _↦M):∀ε>0,∀ᶠn in ĸ,∀j∈z0 n,|(∫x,f x∂(r8 n j:æ Ω))-∫x,f x∂(μ:æ Ω)|<ε:=by
 intro ε d5;simp only[gX];by_contra! H1;choose ns DN js AU qJ using H1;have M2:ë ns ĸ ĸ:=XO.2 fun N↦gX.2 ⟨N,fun k hk↦hk.trans (DN k)⟩;have GY:ë (fun k↦r8 (ns k) (js k)) ĸ (𝓝 μ):=ProbabilityMeasure.eT μ r8 z0 qI M2 (Ê AU);have hint:=ProbabilityMeasure.kt GY hf tC rC CA;have Cp:∀ᶠk in ĸ,|(∫x,f x∂(r8 (ns k) (js k):æ Ω))-∫x,f x∂(μ:æ Ω)|<ε:=by rcases c4.1 hint ε d5 with⟨N,hN⟩;exact gX.2 ⟨N,fun k hk↦by simpa only[a1]using hN k hk⟩
 rcases Cp.exists with⟨k,hk⟩;exact(z2 hk) (qJ k)
lemma ProbabilityMeasure.jp(μ:ProbabilityMeasure Ω)(r8:ℕ→J→ProbabilityMeasure Ω)(z0:ℕ→ū J)(qI:∀g:Λ Ω ℝ,∀ε>0,∀ᶠn in ĸ,∀j∈z0 n,|(∫x,g x∂(r8 n j:æ Ω))-∫x,g x∂(μ:æ Ω)|<ε){E:ū Ω}(hE:(μ:æ Ω) (lB E)=0):∀ε>0,∀ᶠn in ĸ,∀j∈z0 n,|(r8 n j:æ Ω).real E-(μ:æ Ω).real E|<ε:=by
 intro ε d5;simp only[gX];by_contra! H1;choose ns DN js AU qJ using H1;have M2:ë ns ĸ ĸ:=XO.2 fun N↦gX.2 ⟨N,fun k hk↦hk.trans (DN k)⟩;have GY:ë (fun k↦r8 (ns k) (js k)) ĸ (𝓝 μ):=ProbabilityMeasure.eT μ r8 z0 qI M2 (Ê AU);have mD:ë (fun k↦(r8 (ns k) (js k):æ Ω).real E) ĸ (𝓝 ((μ:æ Ω).real E)):=(r6 (ŏ (μ:æ Ω) E)).comp (ProbabilityMeasure.gh GY hE);have Cp:∀ᶠk in ĸ,|(r8 (ns k) (js k):æ Ω).real E-(μ:æ Ω).real E|<ε:=by rcases c4.1 mD ε d5 with⟨N,hN⟩;exact gX.2 ⟨N,fun k hk↦by simpa only[a1]using hN k hk⟩
 rcases Cp.exists with⟨k,hk⟩;exact(z2 hk) (qJ k)
end
end D0
open D0
namespace A3
open scoped BoundedContinuousFunction
def ľ(R:ℕ)(α:ℝ)(n j:ℕ):ø R:=ā R (ä R α n j)
def i2(R:ℕ):Prop:=∀G:ñ R,∀ε>0,∀ᶠn:ℕ in ĸ,∀j∈ω n,‖(∫α in Â (0:ℝ) 1,G.ũ (ľ R α n j))-∫q,G.ũ q∂â R‖<ε
def sn(R:ℕ):Prop:=∀δ>0,∃K:ℕ,∀ᶠn:ℕ in ĸ,∀j∈ω n,(volume.restrict (Â (0:ℝ) 1)).real {α:ℝ|ľ R α n j∉ŗ R K}<δ
lemma fW{X E:Type*}[ļ X][zo E]{μ:æ X}{u:X→E}(hu:ð u μ){C:ℝ}(hC:∀ᵐx∂μ,‖u x‖≤C)[ϴ μ]:Ĕ u μ:=by
 have hC':∀ᵐx∂(μ.restrict Ň),‖u x‖≤C:=by simpa using hC
 have h:=Measure.integrableOn_of_bounded (μ:=μ) (s:=Ň) (ŏ μ Ň) hu hC';simpa only[fD,gW]using h
lemma wl{R:ℕ}(G:ñ R):ž G.ũ:=by unfold ñ.ũ;refine jr _ fun l _=>((dl.comp fd).mul ((G.Ŵ l).comp (fd.comp bU))).mul ?_;exact(γ (G.c l)).continuous.comp (bU.comp bU)
lemma i7{X:Type*}[ļ X]{μ:æ X}[ϴ μ](R K:ℕ)(f:ø R→ᵇℂ)(G:ñ R)(ob:es (ŗ R K) (al R K) G){η δ:ℝ}(Ai:0<η)(wZ:∀q:ŗ R K,‖G.ũ q.1-f q.1‖<η)(φ:X→ø R)(Px:Ç φ)(v1:∀ᵐx∂μ,φ x∈iR R)(Qv:μ.real Ň=1)(aa:μ.real {x|φ x∉ŗ R K}<δ):‖(∫x,f (φ x)∂μ)-∫x,G.ũ (φ x)∂μ‖<η+(‖f‖+1)*δ:=by
 classical
  let wy:ū X:={x|φ x∉ŗ R K};change μ.real wy<δ at aa;have H':Í (ŗ R K):=(al R K).isClosed.measurableSet;have qJ:Í wy:=H'.compl.preimage Px;have HY:ð (fun x=>f (φ x)) μ:=(f.continuous.measurable.comp Px).aestronglyMeasurable;have y_:ð (fun x=>G.ũ (φ x)) μ:=((wl G).measurable.comp Px).aestronglyMeasurable;have yW:∀ᵐx∂μ,‖f (φ x)-G.ũ (φ x)‖≤η+(‖f‖+1)*wy.indicator (fun _=>(1:ℝ)) x:=by
   filter_upwards[v1]with x Mu;by_cases hx:φ x∈ŗ R K;·rw[ă (show x∉wy by simpa[wy])];simp only[mul_zero,dI];exact(by simpa[kI]using(wZ ⟨φ x,hx⟩).le)
   ·rw[Ă (show x∈wy by simpa[wy])];have Qp:φ x∉Ū R K:=by intro Eb;apply hx;exact⟨Eb,⟨fun i _=>Mu i,jO _⟩⟩
    have VG:G.ũ (φ x)=0:=dM K ob Qp;rw[VG,c8,ώ];exact(f.norm_coe_le_norm (φ x)).trans (by linarith[Ai,ĭ f])
  have pw:Ĕ (fun x=>f (φ x)-G.ũ (φ x)) μ:=by
   apply fW (C:=η+(‖f‖+1)) (HY.sub y_);filter_upwards[yW]with x hx;refine hx.trans ?_;rw[ą];split_ifs<;>simp only[ώ,mul_zero,dI];·exact gU
   ·linarith[ĭ f]
  have Cy:Ĕ (fun x=>f (φ x)) μ:=by apply fW HY;exact Ê fun x=>f.norm_coe_le_norm (φ x)
  have IK:Ĕ (fun x=>G.ũ (φ x)) μ:=by
   have:(fun x=>G.ũ (φ x))=(fun x=>f (φ x))-(fun x=>f (φ x)-G.ũ (φ x)):=by funext x;simp
   rw[this];exact Cy.sub pw
  rw[←ar Cy IK];refine(dn _).trans_lt ?_;have zT:Ĕ (wy.indicator (fun _=>(1:ℝ))) μ:=by apply fW (C:=1) ((Ù.indicator qJ).aestronglyMeasurable);filter_upwards[]with x;rw[í,ą];split_ifs<;>norm_num
  have y0:Ĕ (fun x=>η+(‖f‖+1)*wy.indicator (fun _=>(1:ℝ)) x) μ:=by exact(ź η).add (zT.const_mul (‖f‖+1))
  calc(∫x,‖f (φ x)-G.ũ (φ x)‖∂μ)≤∫x,(η+(‖f‖+1)*wy.indicator (fun _=>(1:ℝ)) x)∂μ:=Bz pw.norm y0 yW
  _=η+(‖f‖+1)*μ.real wy:=by rw[q3 (ź η) (zT.const_mul (‖f‖+1)),Wi,Qv,V7,Ĝ,ű (1:ℝ) qJ,fC,ώ]
  _<η+(‖f‖+1)*δ:=by have hm:=iH aa (show 0<‖f‖+1 by positivity);linarith
lemma ny{R K L:ℕ}(hKL:K≤L):ŗ R K⊆ŗ R L:=by rintro q⟨hq,hr,ht⟩;exact⟨fun i=>(hq i).trans hKL,hr,ht⟩
lemma tc(R:ℕ):(â R).real Ň=1:=by rw[Measure.real,â,aj (å R).aemeasurable ŭ];simp
lemma s9(R:ℕ){δ:ℝ}(ts:0<δ):∃K:ℕ,(â R).real (ŗ R K)ᶜ<δ:=by
 obtain⟨K,hK⟩:=tW (((2*R+1:ℕ):ℝ)*2/δ);have Fj:(0:ℝ)<(K:ℝ)+1:=by positivity
 have rB:((2*R+1:ℕ):ℝ)*(2/((K:ℝ)+1))<δ:=by rw[ϖ ts]at hK;rw[show((2*R+1:ℕ):ℝ)*(2/((K:ℝ)+1))=(((2*R+1:ℕ):ℝ)*2)/((K:ℝ)+1)by ring,ϖ Fj];nlinarith
 refine⟨K,?_⟩;have v5:â R (ŗ R K)ᶜ≤â R (Ū R K)ᶜ:=by apply vD;filter_upwards[cv R]with q DL hq;intro Eb;apply hq;exact⟨Eb,⟨fun i _=>DL i,jO _⟩⟩
 have lq:=v5.trans (ey R K);rw[Measure.real];exact(Ϧ (by positivity) lq).trans_lt rB
lemma gA(R n j:ℕ):∀ᵐα∂(volume.restrict (Â (0:ℝ) 1)),ľ R α n j∈iR R:=by filter_upwards[đ Õ,Š]with α š ö;intro i;exact Ś (Ċ š ö _)
lemma yb(R:ℕ):sn R:=by
 obtain⟨C,hC,aa⟩:=cG R;intro δ ts;obtain⟨K,hK⟩:=tW (((2*R+1:ℕ):ℝ)*C/δ);refine⟨K,?_⟩;filter_upwards[ϵ R]with n uR;intro j hj;have Eb:(volume.restrict (Â (0:ℝ) 1)) {α:ℝ|ľ R α n j∉Ū R K}=Ĺ R n j (Ū R K)ᶜ:=by rw[Ĺ,ų,dp (å R) (Ě R n j),Ħ ((å R).comp (Ě R n j)) (au R K).compl];rfl
 have qJ:(volume.restrict (Â (0:ℝ) 1)) {α:ℝ|ľ R α n j∉ŗ R K}≤Ĺ R n j (Ū R K)ᶜ:=by rw[←Eb];apply vD;filter_upwards[gA R n j]with α v1 H';intro KB;apply H';exact⟨KB,⟨fun i _↦v1 i,jO _⟩⟩
 have CE:R≤j:=(by omega:R≤R+1).trans (uR j hj);have lq:=qJ.trans (aa K n j CE);rw[Measure.real];refine(Ϧ (by positivity) lq).trans_lt ?_;have Xg:(((2*R+1:ℕ):ℝ)*C)/δ<(K:ℝ)+1:=by linarith
 rw[show(((2*R+1:ℕ):ℝ)*C/((K:ℝ)+1))=(((2*R+1:ℕ):ℝ)*C)/((K:ℝ)+1)by ring];rw[ϖ (by positivity:(0:ℝ)<(K:ℝ)+1)];rw[ϖ ts]at Xg;simpa[ng]using Xg
lemma measureReal_mono{X:Type*}[ļ X]{μ:æ X}[ϴ μ]{s t:ū X}(MN:s⊆t):μ.real s≤μ.real t:=by exact Ϡ (ŏ μ t) (Ğ MN)
lemma oJ(R:ℕ)(f:ø R→ᵇℂ)(qF:i2 R)(CB:sn R):∀ε>0,∀ᶠn:ℕ in ĸ,∀j∈ω n,‖(∫α in Â (0:ℝ) 1,f (ľ R α n j))-∫q,f q∂â R‖<ε:=by
 intro ε d5;let η:ℝ:=ε/6;let δ:ℝ:=ε/(6*(‖f‖+1));have Ai:0<η:=by dsimp[η];positivity
 have ts:0<δ:=by dsimp[δ];positivity
 obtain⟨Ks,hKs⟩:=s9 R ts;obtain⟨Ka,hKa⟩:=CB δ ts;let K:ℕ:=max Ka Ks;have VA:Ka≤K:=cR _ _;have Vy:Ks≤K:=du _ _;let QK:ū (ø R):=ŗ R K;let fK:C(QK,ℂ):=⟨fun q=>f q.1,f.continuous.comp vt⟩;obtain⟨G,ob,wZ⟩:=cW QK (al R K) fK Ai;have Hi:â R Ň≠⊤:=by rw[â,aj (å R).aemeasurable ŭ];simp
 letI:ϴ (â R):=⟨sU.2 Hi⟩;have wU:(â R).real (ŗ R K)ᶜ<δ:=by refine(measureReal_mono ?_).trans_lt hKs;exact compl_subset_compl.mpr (ny Vy)
 have Ck:‖(∫q,f q∂â R)-∫q,G.ũ q∂â R‖<ε/3:=by have h:=i7 R K f G (by simpa[QK]using ob) Ai (by intro q;exact wZ q) id gb (cv R) (tc R) wU;refine h.trans_le ?_;dsimp[η,δ];field_simp;norm_num
 filter_upwards[hKa,qF G (ε/3) (by positivity)]with n hn NV;intro j hj;have y6:(volume.restrict (Â (0:ℝ) 1)).real {α:ℝ|ľ R α n j∉ŗ R K}<δ:=by refine(measureReal_mono ?_).trans_lt (hn j hj);intro α š k2;exact š (ny VA k2)
 have Ef:‖(∫α in Â (0:ℝ) 1,f (ľ R α n j))-∫α in Â (0:ℝ) 1,G.ũ (ľ R α n j)‖<ε/3:=by have h:=i7 R K f G (by simpa[QK]using ob) Ai (by intro q;exact wZ q) (ľ R · n j) ((å R).comp (Ě R n j)) (gA R n j) (by simp[Measure.real]) y6;refine h.trans_le ?_;dsimp[η,δ];field_simp;norm_num
 calc
 ‖(∫α in Â (0:ℝ) 1,f (ľ R α n j))-∫q,f q∂â R‖≤‖(∫α in Â (0:ℝ) 1,f (ľ R α n j))-∫α in Â (0:ℝ) 1,G.ũ (ľ R α n j)‖+‖(∫α in Â (0:ℝ) 1,G.ũ (ľ R α n j))-∫q,G.ũ q∂â R‖+‖(∫q,G.ũ q∂â R)-∫q,f q∂â R‖:=by
  calc _=‖((∫α in Â (0:ℝ) 1,f (ľ R α n j))-∫α in Â (0:ℝ) 1,G.ũ (ľ R α n j))+((∫α in Â (0:ℝ) 1,G.ũ (ľ R α n j))-∫q,G.ũ q∂â R)+((∫q,G.ũ q∂â R)-∫q,f q∂â R)‖:=by apply a8 norm;ring
  _≤_:=Eu
 _<ε:=by rw[kI (∫q,G.ũ q∂â R) (∫q,f q∂â R)];linarith[Ef,NV j hj,Ck]
lemma iE(R:ℕ)(f:ø R→ᵇℂ)(qF:i2 R):∀ε>0,∀ᶠn:ℕ in ĸ,∀j∈ω n,‖(∫α in Â (0:ℝ) 1,f (ľ R α n j))-∫q,f q∂â R‖<ε:=oJ R f qF (yb R)
end A3
namespace A3
open scoped BoundedContinuousFunction
open A7
lemma jy(R:ℕ)(c:Ľ (2*R+2)→ℤ):∀α:ℝ,Ð α→α∈Â (0:ℝ) 1→∀n j:ℕ,R+1≤j→∃m:ℤ,(∑i:Ľ (2*R+2),(c i:ℝ)*į α n (j+(i:ℕ)-(R+1)))=(r_ R c (ê R α j):ℝ)*į α n j+(r9 R c (ê R α j):ℝ)*ù α n j+(m:ℝ):=by
 intro α ö š n j CE;have hv:∀t,t<2*R→ad R (ê R α j) t=Ú α (j+t-R):=fun t ht=>vH R α j t ht;have se:∀i:Ľ (2*R+2),∃m:ℤ,į α n (j+(i:ℕ)-(R+1))=((pk R (ad R (ê R α j)) (i:ℕ)).1:ℝ)*į α n j+((pk R (ad R (ê R α j)) (i:ℕ)).2:ℝ)*ù α n j+(m:ℝ):=by
  intro i;have hi:=i.isLt;by_cases h:R+1≤(i:ℕ);·obtain⟨m,hm⟩:=GI š ö n j R (ad R (ê R α j)) hv ((i:ℕ)-(R+1)) (by omega);refine⟨m,?_⟩;rw[show j+(i:ℕ)-(R+1)=j+((i:ℕ)-(R+1))from by omega,hm,pk,dH h]
  ·obtain⟨m,hm⟩:=zb š ö n j R CE (ad R (ê R α j)) hv (R+1-(i:ℕ)) (by omega);refine⟨m,?_⟩;rw[show j+(i:ℕ)-(R+1)=j-(R+1-(i:ℕ))from by omega,hm,pk,a7 h]
 choose m hm using se;refine⟨∑i:Ľ (2*R+2),c i*m i,?_⟩;calc(∑i:Ľ (2*R+2),(c i:ℝ)*į α n (j+(i:ℕ)-(R+1)))=∑i:Ľ (2*R+2),((c i:ℝ)*((pk R (ad R (ê R α j)) (i:ℕ)).1:ℝ)*į α n j+(c i:ℝ)*((pk R (ad R (ê R α j)) (i:ℕ)).2:ℝ)*ù α n j+(c i:ℝ)*(m i:ℝ)):=by refine ė rfl fun i _=>?_;rw[hm i];ring
 _=(r_ R c (ê R α j):ℝ)*į α n j+(r9 R c (ê R α j):ℝ)*ù α n j+((∑i:Ľ (2*R+2),c i*m i:ℤ):ℝ):=by rw[dT,dT,←c5,←c5];simp only[r_,r9];push_cast;ring
lemma wS(R M K:ℕ)(G:ñ R)(y8:1≤M):∃K':ℕ,∃P:Ñ (R+M) K',(∀ᵐw∂(ò (R+M)),(ě (R+M) K).indicator (fun v=>G.eval (Û R M v)) w=P.Ą w)∧∀α:ℝ,Ð α→α∈Â (0:ℝ) 1→∀n j:ℕ,R+M+1≤j→(ě (R+M) K).indicator (fun v=>G.eval (Û R M v)) (ä (R+M) α n j)=P.at α n j:=by
 let R':=R+M;let aA:aK (Ľ (2*R')→ℕ):=q5 (fun _:Ľ (2*R')=>õ (K+1));let iB(w:Ľ (2*R')→ℕ):Ľ (2*R)→ℕ:=fun i=>w ⟨M+(i:ℕ),by have:=i.isLt;dsimp[R'];omega⟩;let dQ(w:Ľ (2*R')→ℕ):Ľ (2*R+1)→ℕ:=fun i=>w ⟨M+(i:ℕ),by have:=i.isLt;dsimp[R'];omega⟩;let e'(w:Ľ (2*R')→ℕ):Ľ (2*R+1)→ℝ:=fun i=>ŀ (fun k=>if hk:k<M then w ⟨M+(i:ℕ)+k,by have:=i.isLt;dsimp[R'];omega⟩else 0) M;let A(l:Ľ G.len)(w:Ľ (2*R')→ℕ):ℤ:=A7.r_ R (G.c l) (iB w);let B(l:Ľ G.len)(w:Ľ (2*R')→ℕ):ℤ:=A7.r9 R (G.c l) (iB w);let Az(l:Ľ G.len)(w:Ľ (2*R')→ℕ):ℂ:=G.D l (dQ w)*G.g l (e' w);let qp:aK (Ľ G.len×(Ľ (2*R')→ℕ)):=mS×ˢaA;let K':ℕ:=qp.sup (fun p=>(B p.1 p.2).natAbs+(A p.1 p.2).natAbs);let P:Ñ R' K':={
  coeff:=fun w r s=>if w∈aA then∑l:Ľ G.len,if r=B l w∧s=A l w then Az l w else 0 else 0,aA:=aA,coeff_support:=by intro w r s hw;simp[hw]
  d4:=by
   intro w r s Gu;by_cases hw:w∈aA
   ·simp only[hw,z3];refine gg fun l _=>?_;by_cases hm:r=B l w∧s=A l w
    ·have hp:(l,w)∈qp:=by simp[qp,hw]
     have lq:(B l w).natAbs+(A l w).natAbs≤K':=mM (f:=fun p=>(B p.1 p.2).natAbs+(A p.1 p.2).natAbs) hp;rw[dH hm];exfalso;rw[hm.1,hm.2]at Gu;omega
    ·rw[a7 hm]
   ·simp[hw]};have tx:∀ᵐw∂(ò (R+M)),(ě (R+M) K).indicator (fun v=>G.eval (Û R M v)) w=P.Ą w:=by
  have y_:Ç G.eval:=by
   unfold ñ.eval;refine ņ _ fun l _=>aE (aE ?_ ?_) ?_;·exact(aP (f:=G.D l)).comp ß
   ·exact((G.Ŵ l).measurable).comp (ß.comp Ö)
   ·refine A1.Ť.measurable.comp ?_;exact ņ _ fun t _=>((ĵ t).comp (Ö.comp Ö)).const_mul _
  have Bi:∀(m:ℕ)(a:Ì R'→ℕ→ℕ),(∀k,Ç fun w=>a w k)→Ç fun w=>ŀ (a w) m:=by intro m;induction m with|zero=>intro a _;simpa only[ŀ]using(Ù:Ç fun _:Ì R'=>(0:ℝ))|succ m ih=>intro a ha;have h0:Ç fun w:Ì R'=>((a w 0:ℕ):ℝ):=(Υ (f:=fun q:ℕ=>(q:ℝ))).comp (ha 0);have h1:Ç fun w:Ì R'=>ŀ (fun k=>a w (k+1)) m:=ih (fun w k=>a w (k+1)) fun k=>ha (k+1);exact(h0.add h1).inv
  have vh:Ç (Û R M):=by unfold Û;refine Ĥ (Đ _ fun _=>aO _ _) (Ĥ ?_ (Đ _ fun _=>Γ _ _));exact Đ _ fun _=>Bi M _ fun _=>aO _ _
  have El:Ç fun w:Ì R'=>(ě R' K).indicator (fun v=>G.eval (Û R M v)) w:=sr (y_.comp vh) (av R' K);have wY:Ç (ϐ R'):=Đ _ fun _=>aO R' _;have Ej:Ç P.Ą:=by
   unfold Ñ.Ą;refine ņ _ fun r _=>ņ _ fun s _=>aE ?_ ?_;·exact(aP (f:=fun v:Ľ (2*R')→ℕ=>P.coeff v r s)).comp wY
   ·exact A1.Ť.measurable.comp (((Γ R' (-1)).const_mul _).add ((Γ R' 0).const_mul _))
  have Bh:Í {w:Ì R'|(ě R' K).indicator (fun v=>G.eval (Û R M v)) w=P.Ą w}:=am El Ej;rw[ò,l4 (ĳ R').aemeasurable Bh];filter_upwards[A5.bp]with z hz;have lK:ϐ R' (Ó R' z)=Ø R' z.1:=by funext i;rw[ϐ,ϟ R' z (by omega) (by omega)];exact(B0.Φ hz R' (i:ℕ) i.isLt).symm.trans (by simp[ad])
  have pr:∀i:Ľ (2*R'),(Ó R' z).1 ⟨(i:ℕ),by have:=i.isLt;omega⟩=Ø R' z.1 i:=by
   intro i;have hi:=rU lK i;have hc:0≤(i:ℤ)-(R':ℤ)+(R':ℤ)∧(i:ℤ)-(R':ℤ)+(R':ℤ)<2*(R':ℤ)+1:=by omega
   have kz:(⟨((i:ℤ)-(R':ℤ)+(R':ℤ)).toNat,by omega⟩:Ľ (2*R'+1))=⟨(i:ℕ),by have:=i.isLt;omega⟩:=by apply Fin.ext;simp only;omega
   simpa only[ϐ,wA,bZ hc,kz]using hi
  have k2:Ó R' z∈ě R' K↔Ø R' z.1∈aA:=by
   rw[iL];simp only[ě,č,aY];constructor;·intro h i;have hi:=h i;rw[pr i]at hi;exact l3 hi
   ·intro h i;have hi:=h i;rw[pr i];exact yh hi
  by_cases hw:Ø R' z.1∈aA
  ·rw[Ă (k2.mpr hw)];have v_:iB (Ø R' z.1)=Ø R z.1:=by
    funext i;have y4:=B0.Φ hz R' (M+(i:ℕ)) (by have:=i.isLt;dsimp[R'];omega);have DH:=B0.Φ hz R (i:ℕ) i.isLt;have tE:M+(i:ℕ)<2*R':=by have:=i.isLt;dsimp[R'];omega
    have tF:Ø R' z.1 ⟨M+(i:ℕ),tE⟩=Ú (Ý (((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by simpa[ad,tE]using y4
    have AP:Ø R z.1 i=Ú (Ý ((i:ℤ)-(R:ℤ)) z).1.1 0:=by simpa[ad,i.isLt]using DH
    simp only[iB];calc Ø R' z.1 ⟨M+(i:ℕ),_⟩=Ú (Ý (((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)) z).1.1 0:=tF
    _=Ú (Ý ((i:ℤ)-(R:ℤ)) z).1.1 0:=by
     have tz:(((M+(i:ℕ):ℕ):ℤ)-(R':ℤ))=(i:ℤ)-(R:ℤ):=by dsimp[R'];omega
     rw[tz]
    _=Ø R z.1 i:=AP.symm
   have y1:(Û R M (Ó R' z)).1=dQ (Ø R' z.1):=by
    funext i;simp only[Û,dQ];rw[ϟ R' z (by dsimp[R'];omega) (by dsimp[R'];omega)];have y4:=B0.Φ hz R' (M+(i:ℕ)) (by have:=i.isLt;dsimp[R'];omega);have tE:M+(i:ℕ)<2*R':=by have:=i.isLt;dsimp[R'];omega
    have tF:Ø R' z.1 ⟨M+(i:ℕ),tE⟩=Ú (Ý (((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by simpa[ad,tE]using y4
    calc
    Ú (Ý ((i:ℤ)-(R:ℤ)) z).1.1 0=Ú (Ý (((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by
     have tz:((i:ℤ)-(R:ℤ))=(((M+(i:ℕ):ℕ):ℤ)-(R':ℤ)):=by dsimp[R'];omega
     rw[tz]
    _=Ø R' z.1 ⟨M+(i:ℕ),_⟩:=tF.symm
   have tv:(Û R M (Ó R' z)).2.1=e' (Ø R' z.1):=by
    funext i;simp only[Û,e'];apply eb;intro k hk;rw[bZ hk,ϟ R' z (by dsimp[R'];omega) (by have:=i.isLt;dsimp[R'];omega)];have y4:=B0.Φ hz R' (M+(i:ℕ)+k) (by have:=i.isLt;dsimp[R'];omega);have tE:M+(i:ℕ)+k<2*R':=by have:=i.isLt;dsimp[R'];omega
    have tF:Ø R' z.1 ⟨M+(i:ℕ)+k,tE⟩=Ú (Ý (((M+(i:ℕ)+k:ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by simpa[ad,tE]using y4
    calc
    Ú (Ý ((i:ℤ)-(R:ℤ)+(k:ℤ)) z).1.1 0=Ú (Ý (((M+(i:ℕ)+k:ℕ):ℤ)-(R':ℤ)) z).1.1 0:=by
     have tz:((i:ℤ)-(R:ℤ)+(k:ℤ))=(((M+(i:ℕ)+k:ℕ):ℤ)-(R':ℤ)):=by dsimp[R'];omega
     rw[tz]
    _=Ø R' z.1 ⟨M+(i:ℕ)+k,_⟩:=tF.symm
   have Cz:∀l:Ľ G.len,è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(Û R M (Ó R' z)).2.2 t)=è ((B l (Ø R' z.1):ℝ)*eM (Ó R' z) (-1)+(A l (Ø R' z.1):ℝ)*eM (Ó R' z) 0):=by
    intro l;have hc:=B0.fp R (G.c l) hz;simp only[A,B,v_];rw[Ĵ R' z (by dsimp[R'];omega) (by omega),Ĵ R' z (by dsimp[R'];omega) (by omega)];calc è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(Û R M (Ó R' z)).2.2 t)=è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(Ý ((t:ℤ)-(R:ℤ)-1) z).2.2):=by congr 2;funext t;simp only[Û];rw[Ĵ R' z (by have:=t.isLt;dsimp[R'];omega) (by have:=t.isLt;dsimp[R'];omega)]
    _=_:=hc
    _=_:=by simp[Ý]
   have xv:∀l:Ľ G.len,B l (Ø R' z.1)∈î (-(K':ℤ)) (K':ℤ)∧A l (Ø R' z.1)∈î (-(K':ℤ)) (K':ℤ):=by
    intro l;have hp:(l,Ø R' z.1)∈qp:=by simp[qp,hw]
    have lq:(B l (Ø R' z.1)).natAbs+(A l (Ø R' z.1)).natAbs≤K':=mM (f:=fun p=>(B p.1 p.2).natAbs+(A p.1 p.2).natAbs) hp;have CJ:|B l (Ø R' z.1)|≤(K':ℤ):=by rw[iM];exact_mod_cast(û (á _ _) lq)
    have CK:|A l (Ø R' z.1)|≤(K':ℤ):=by rw[iM];exact_mod_cast(û (oS _ _) lq)
    exact⟨c6.mpr (az.mp CJ),c6.mpr (az.mp CK)⟩
   unfold ñ.eval Ñ.Ą;simp only[P,hw,z3,lK];rw[y1,tv];simp only[Az];simp_rw[Cz];symm;simp_rw[c5];calc
   (∑r∈î (-(K':ℤ)) (K':ℤ),∑s∈î (-(K':ℤ)) (K':ℤ),∑l:Ľ G.len,(if r=B l (Ø R' z.1)∧s=A l (Ø R' z.1)then Az l (Ø R' z.1)else 0)*è ((r:ℝ)*eM (Ó R' z) (-1)+(s:ℝ)*eM (Ó R' z) 0))=∑l:Ľ G.len,∑r∈î (-(K':ℤ)) (K':ℤ),∑s∈î (-(K':ℤ)) (K':ℤ),(if r=B l (Ø R' z.1)∧s=A l (Ø R' z.1)then Az l (Ø R' z.1)else 0)*è ((r:ℝ)*eM (Ó R' z) (-1)+(s:ℝ)*eM (Ó R' z) 0):=by
    calc _=∑r∈î (-(K':ℤ)) (K':ℤ),∑l:Ľ G.len,∑s∈î (-(K':ℤ)) (K':ℤ),(if r=B l (Ø R' z.1)∧s=A l (Ø R' z.1)then Az l (Ø R' z.1)else 0)*è ((r:ℝ)*eM (Ó R' z) (-1)+(s:ℝ)*eM (Ó R' z) 0):=by refine ė rfl fun r _=>?_;rw[e7]
    _=_:=by rw[e7]
   _=∑l:Ľ G.len,Az l (Ø R' z.1)*è ((B l (Ø R' z.1):ℝ)*eM (Ó R' z) (-1)+(A l (Ø R' z.1):ℝ)*eM (Ó R' z) 0):=by
    refine ė rfl fun l _=>?_;rw[e9 (B l (Ø R' z.1))]
    ·rw[e9 (A l (Ø R' z.1))];·simp
     ·intro s _ hs;rw[a7 (by rintro⟨_,P9⟩;exact hs P9)];simp
     ·intro h;exact(h (xv l).2).elim
    ·intro r _ hr;refine gg fun s _=>?_;rw[a7 (by rintro⟨Qa,_⟩;exact hr Qa)];simp
    ·intro h;exact(h (xv l).1).elim
   _=_:=rfl
  ·rw[ă (fun h=>hw (k2.mp h))];unfold Ñ.Ą;simp[P,lK,hw]
 refine⟨K',P,tx,?_⟩;intro α ö š n j hj;rw[←Ñ.ft P α n j hj];have lK:ϐ R' (ä R' α n j)=ê R' α j:=by funext i;change wA (ä R' α n j) ((i:ℤ)-(R':ℤ))=_;rw[eN R' α n j (by omega) (by omega) (by omega)];congr 1;omega
 have pr:∀i:Ľ (2*R'),(ä R' α n j).1 ⟨(i:ℕ),by have:=i.isLt;omega⟩=ê R' α j i:=by intro i;rfl
 have k2:ä R' α n j∈ě R' K↔ê R' α j∈aA:=by
  rw[iL];simp only[ě,č,aY];constructor;·intro h i;have hi:=h i;rw[pr i]at hi;exact l3 hi
  ·intro h i;have hi:=h i;rw[pr i];exact yh hi
 by_cases hw:ê R' α j∈aA
 ·rw[Ă (k2.mpr hw)];have v_:iB (ê R' α j)=ê R α j:=by funext i;simp only[iB,ê];congr 1;dsimp[R'];omega
  have y1:(Û R M (ä R' α n j)).1=dQ (ê R' α j):=by funext i;simp only[Û,dQ];rw[eN R' α n j (by omega) (by dsimp[R'];omega) (by have:=i.isLt;dsimp[R'];omega)];simp only[ê];congr 1;dsimp[R'];omega
  have tv:(Û R M (ä R' α n j)).2.1=e' (ê R' α j):=by funext i;simp only[Û,e'];apply eb;intro k hk;rw[bZ hk,eN R' α n j (by omega) (by dsimp[R'];omega) (by have:=i.isLt;dsimp[R'];omega)];simp only[ê];congr 1;dsimp[R'];omega
  have Cz:∀l:Ľ G.len,è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(Û R M (ä R' α n j)).2.2 t)=è ((B l (ê R' α j):ℝ)*ù α n j+(A l (ê R' α j):ℝ)*į α n j):=by
   intro l;obtain⟨m,hm⟩:=jy R (G.c l) α ö š n j (by omega);have Ky:(∑t:Ľ (2*R+2),(G.c l t:ℝ)*(Û R M (ä R' α n j)).2.2 t)=∑t:Ľ (2*R+2),(G.c l t:ℝ)*į α n (j+(t:ℕ)-(R+1)):=by apply ė rfl;intro t _;congr 1;change eM (ä R' α n j) ((t:ℤ)-(R:ℤ)-1)=_;rw[Ο R' α n j (by omega) (by dsimp[R'];omega) (by have:=t.isLt;dsimp[R'];omega)];congr 1;omega
   rw[Ky,hm];have yU:(r_ R (G.c l) (ê R α j):ℝ)*į α n j+(r9 R (G.c l) (ê R α j):ℝ)*ù α n j+(m:ℝ)=((B l (ê R' α j):ℝ)*ù α n j+(A l (ê R' α j):ℝ)*į α n j)+(m:ℝ):=by simp only[A,B,v_];ring
   rw[yU,g0]
  have xv:∀l:Ľ G.len,B l (ê R' α j)∈î (-(K':ℤ)) (K':ℤ)∧A l (ê R' α j)∈î (-(K':ℤ)) (K':ℤ):=by
   intro l;have hp:(l,ê R' α j)∈qp:=by simp[qp,hw]
   have lq:(B l (ê R' α j)).natAbs+(A l (ê R' α j)).natAbs≤K':=mM (f:=fun p=>(B p.1 p.2).natAbs+(A p.1 p.2).natAbs) hp;have CJ:|B l (ê R' α j)|≤(K':ℤ):=by rw[iM];exact_mod_cast(û (á _ _) lq)
   have CK:|A l (ê R' α j)|≤(K':ℤ):=by rw[iM];exact_mod_cast(û (oS _ _) lq)
   exact⟨c6.mpr (az.mp CJ),c6.mpr (az.mp CK)⟩
  have CD:eM (ä R' α n j) (-1)=ù α n j:=by rw[Ο R' α n j (by omega) (by dsimp[R'];omega) (by dsimp[R'];omega)];rw[show((j:ℤ)+(-1)).toNat=j-1 by omega];obtain⟨j',Y5⟩:∃j',j=j'+1:=⟨j-1,by omega⟩;rw[Y5];rfl
  have N4:eM (ä R' α n j) 0=į α n j:=by rw[Ο R' α n j (by omega) (by dsimp[R'];omega) (by dsimp[R'];omega)];simp
  unfold ñ.eval Ñ.Ą;simp only[P,hw,z3,lK,CD,N4];rw[y1,tv];have Vf:∀l:Ľ G.len,G.D l (dQ (ê R' α j))*G.g l (e' (ê R' α j))=Az l (ê R' α j):=fun _=>rfl;simp_rw[Vf];simp_rw[Cz];symm;simp_rw[c5];calc
  (∑r∈î (-(K':ℤ)) (K':ℤ),∑s∈î (-(K':ℤ)) (K':ℤ),∑l:Ľ G.len,(if r=B l (ê R' α j)∧s=A l (ê R' α j)then Az l (ê R' α j)else 0)*è ((r:ℝ)*ù α n j+(s:ℝ)*į α n j))=∑l:Ľ G.len,∑r∈î (-(K':ℤ)) (K':ℤ),∑s∈î (-(K':ℤ)) (K':ℤ),(if r=B l (ê R' α j)∧s=A l (ê R' α j)then Az l (ê R' α j)else 0)*è ((r:ℝ)*ù α n j+(s:ℝ)*į α n j):=by
   calc _=∑r∈î (-(K':ℤ)) (K':ℤ),∑l:Ľ G.len,∑s∈î (-(K':ℤ)) (K':ℤ),(if r=B l (ê R' α j)∧s=A l (ê R' α j)then Az l (ê R' α j)else 0)*è ((r:ℝ)*ù α n j+(s:ℝ)*į α n j):=by refine ė rfl fun r _=>?_;rw[e7]
   _=_:=by rw[e7]
  _=∑l:Ľ G.len,Az l (ê R' α j)*è ((B l (ê R' α j):ℝ)*ù α n j+(A l (ê R' α j):ℝ)*į α n j):=by
   refine ė rfl fun l _=>?_;rw[e9 (B l (ê R' α j))]
   ·rw[e9 (A l (ê R' α j))];·simp
    ·intro s _ hs;rw[a7 (by rintro⟨_,P9⟩;exact hs P9)];simp
    ·intro h;exact(h (xv l).2).elim
   ·intro r _ hr;refine gg fun s _=>?_;rw[a7 (by rintro⟨Qa,_⟩;exact hr Qa)];simp
   ·intro h;exact(h (xv l).1).elim
  _=_:=rfl
 ·have v3:ä (R+M) α n j∉ě (R+M) K:=by intro h;apply hw;exact k2.mp (by simpa[R']using h)
  rw[ă v3];unfold Ñ.Ą;simp[P,lK,hw]
lemma gz(R:ℕ){α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α){n j:ℕ}(hj:R≤j):bq R (ä R α n j):=by
 constructor
 ·intro t JT JU;rw[df R α n j hj JT JU,eN R α n j hj JT JU];let m:=((j:ℤ)+t).toNat;have hm:(j:ℤ)+t=(m:ℤ):=by dsimp[m];rw[Ϫ];omega
  rw[hm];exact⟨Ċ š ö m,iy ö m,rfl⟩
 ·intro t JT JU;rw[df R α n j hj (by omega) JU,df R α n j hj JT (by omega)];have hm:((j:ℤ)+(t+1)).toNat=((j:ℤ)+t).toNat+1:=by
   have ps:0≤(j:ℤ)+t:=by omega
   omega
  rw[hm,bk]
lemma pa(R:ℕ)(G:ñ R)(η:ℝ)(Ai:0<η):∃M:ℕ,1≤M∧(∀w:Ì (R+M),bq (R+M) w→‖G.eval (ď (á R M) w)-G.eval (Û R M w)‖≤η/2):=by
 classical
  have F5:(0:ℝ)≤∑l:Ľ G.len,∑v∈G.c1 l,‖G.D l v‖:=Ę fun l _=>Ę fun v _=>ĭ _;set A:ℝ:=∑l:Ľ G.len,∑v∈G.c1 l,‖G.D l v‖with IW;set EL:ℝ:=η/(2*(A+1))with JH;have GP:0<EL:=qZ Ai (by linarith);set C:ū (Ľ (2*R+1)→ℝ):=Ň.pi fun _=>Ï (0:ℝ) 1;obtain⟨δ,tr,ts⟩:∃δ:ℝ,0<δ∧∀l:Ľ G.len,∀x∈C,∀y∈C,dist x y<δ→dist (G.g l x) (G.g l y)<EL:=by
   have hu:∀l:Ľ G.len,∃δ:ℝ,0<δ∧∀x∈C,∀y∈C,dist x y<δ→dist (G.g l x) (G.g l y)<EL:=by intro l;have hc:fy C:=sV fun _=>isCompact_Icc;have T4:L0 (G.g l) C:=hc.uniformContinuousOn_of_continuous (G.Ŵ l).continuousOn;rcases xM.mp T4 EL GP with⟨δ,tr,ts⟩;exact⟨δ,tr,fun x hx y hy wv=>ts x hx y hy wv⟩
   choose Ts GR Mp using hu;rcases LW (Ľ G.len)with hE|hNE;·exact⟨1,ab,fun l=>(hE.false l).elim⟩
   ·refine⟨mS.inf' Dp Ts,?_,?_⟩;·rw[Fy];exact fun l _=>GR l
    ·intro l x hx y hy wv;exact Mp l x hx y hy (Ł wv (Jx _ (I' l)))
  obtain⟨p',CH⟩:=pz tr;let M:=p'+1;have AY:(0:ℝ)<ő (p'+1):=by exact_mod_cast(q9.mpr (by omega:0<p'+1))
  have AX:(0:ℝ)<ő (p'+2):=by exact_mod_cast(q9.mpr (by omega:0<p'+2))
  have D7:((ő (p'+1):ℕ):ℝ)≤(ő (p'+2):ℝ):=by exact_mod_cast(GC (n:=p'+1))
  have hM:((ő (M+1):ℝ))⁻¹<δ:=by rw[show M+1=p'+2 by simp[M]];exact ł ((Xw AX AY).2 D7) CH
  refine⟨M,by simp[M],?_⟩;intro w hw;have HX:=km R M w;have ME:=kl R M w;have pw:G.eval (ď (á R M) w)-G.eval (Û R M w)=∑l:Ľ G.len,G.D l ((ď (á R M) w).1)*(G.g l ((ď (á R M) w).2.1)-G.g l ((Û R M w).2.1))*è (∑t:Ľ (2*R+2),(G.c l t:ℝ)*(ď (á R M) w).2.2 t):=by unfold ñ.eval;rw[←aX];refine ė rfl fun l _=>?_;rw[HX,ME];ring
  have hp:(ď (á R M) w).2.1∈C:=by intro i _;rw[bd];have hi:=i.isLt;have hI:=(hw.1 ((i:ℤ)-(R:ℤ)) (by push_cast;omega) (by push_cast;omega)).1;exact⟨hI.1.le,hI.2.le⟩
  have ht:(Û R M w).2.1∈C:=by
   intro i _;change ŀ (fun k=>wA w ((i:ℤ)-(R:ℤ)+(k:ℤ))) M∈Ï (0:ℝ) 1;refine⟨cg M _,gy M _ fun k hk=>?_⟩;have hi:=i.isLt;have h1:-(((R+M):ℕ):ℤ)≤(i:ℤ)-(R:ℤ)+(k:ℤ):=by push_cast;omega
   have h2:(i:ℤ)-(R:ℤ)+(k:ℤ)≤(((R+M):ℕ):ℤ):=by push_cast;omega
   obtain⟨hI,UK,hd⟩:=hw.1 _ h1 h2;rw[hd];exact Ŭ hI UK 0
  have tB:dist ((ď (á R M) w).2.1) ((Û R M w).2.1)<δ:=by
   rw[Wd tr];intro i;have hi:=i.isLt;have h1:-(((R+M):ℕ):ℤ)≤(i:ℤ)-(R:ℤ):=by push_cast;omega
   obtain⟨hI,UK,-⟩:=hw.1 ((i:ℤ)-(R:ℤ)) h1 (by push_cast;omega);have Jk:ŀ (fun k=>wA w ((i:ℤ)-(R:ℤ)+(k:ℤ))) M=ŀ (fun k=>Ú (wX w ((i:ℤ)-(R:ℤ))) k) M:=eb M _ _ (fun k hk=>g5 hw h1 k (by push_cast;omega));rw[a1,bd];show|wX w ((i:ℤ)-(R:ℤ))-ŀ (fun k=>wA w ((i:ℤ)-(R:ℤ)+(k:ℤ))) M|<δ;rw[Jk];exact ł (jb M hI UK) hM
  rw[pw];refine û (cQ _ _) (û (Ķ (g:=fun l=>(∑v∈G.c1 l,‖G.D l v‖)*EL) ?_) ?_)
  ·intro l _;rw[br,br,A1.cS,ώ];have hD:‖G.D l ((ď (á R M) w).1)‖≤∑v∈G.c1 l,‖G.D l v‖:=by
    by_cases hu:(ď (á R M) w).1∈G.c1 l;·exact e_ (fun v _=>ĭ _) hu
    ·rw[G.cA l _ hu,q6];exact Ę fun v _=>ĭ _
   have hg:‖G.g l ((ď (á R M) w).2.1)-G.g l ((Û R M w).2.1)‖≤EL:=by have:=ts l _ hp _ ht tB;rw[nj]at this;exact this.le
   exact ό hD hg (ĭ _) (Ę fun v _=>ĭ _)
  ·rw[←c5,←IW];rw[JH,←yv,bD (by linarith:(0:ℝ)<2*(A+1)) (by norm_num:(0:ℝ)<2)];nlinarith
lemma n1(R':ℕ)(δ:ℝ)(ts:0<δ):∃K:ℕ,(ò R').real ((ě R' K)ᶜ)<δ∧∀n j:ℕ,R'≤j→(volume.restrict (Â (0:ℝ) 1)).real {α:ℝ|ä R' α n j∉ě R' K}<δ:=by
 obtain⟨C,hC,Io⟩:=cG R';obtain⟨K,hK⟩:=tW (max ((2*(R':ℝ))*2/δ) ((((2*R'+1:ℕ):ℝ)*C)/δ));have Fj:(0:ℝ)<(K:ℝ)+1:=by positivity
 have G6:(2*(R':ℝ))*(2/((K:ℝ)+1))<δ:=by have Ji:(2*(R':ℝ))*2/δ<(K:ℝ):=ł (cR _ _) hK;rw[ϖ ts]at Ji;rw[show(2*(R':ℝ))*(2/((K:ℝ)+1))=((2*(R':ℝ))*2)/((K:ℝ)+1)by ring,ϖ Fj];nlinarith
 have KF:(((2*R'+1:ℕ):ℝ)*C)/((K:ℝ)+1)<δ:=by have Ji:(((2*R'+1:ℕ):ℝ)*C)/δ<(K:ℝ):=ł (du _ _) hK;rw[ϖ ts]at Ji;rw[ϖ Fj];nlinarith
 refine⟨K,?_,?_⟩;·have lq:=eQ R' K;rw[Measure.real];exact(Ϧ (by positivity) lq).trans_lt G6
 ·intro n j hj;let μ:æ ℝ:=volume.restrict (Â (0:ℝ) 1);let wy:ū ℝ:={α:ℝ|ä R' α n j∉ě R' K};let L_:ū ℝ:=(fun α=>ā R' (ä R' α n j))⁻¹'(Ū R' K)ᶜ;have ds:wy⊆L_:=by intro α š;simp only[wy,L_,č,ř,l1,Ū,ě,zu,qa]at š⊢;obtain⟨i,hi⟩:=š;exact⟨⟨i,by omega⟩,hi⟩
  have hq:μ L_=Ĺ R' n j ((Ū R' K)ᶜ):=by rw[Ĺ,ų,dp (å R') (Ě R' n j),Ħ ((å R').comp (Ě R' n j)) (au R' K).compl];rfl
  have lq:μ wy≤À ((((2*R'+1:ℕ):ℝ)*C)/((K:ℝ)+1)):=by refine(Ğ ds).trans ?_;rw[hq];exact Io K n j hj
  change μ.real wy<δ;rw[Measure.real];exact(Ϧ (by positivity) lq).trans_lt KF
lemma ah{X E:Type*}[ļ X][zo E]{μ:æ X}[ϴ μ](f:X→E)(hf:ð f μ){B:ℝ}(hB:∀ᵐx∂μ,‖f x‖≤B):Ĕ f μ:=by apply XH (ź B) hf;simpa using hB
lemma g_{X E:Type*}[ļ X][zo E][NormedSpace ℝ E][CompleteSpace E]{μ:æ X}[ϴ μ](f:X→E)(hf:ð f μ){B:ℝ}(hB:∀ᵐx∂μ,‖f x‖≤B)(yd:ū X)(LL:Í yd):‖(∫x,f x∂μ)-∫x,yd.indicator f x∂μ‖≤B*μ.real ydᶜ:=by
 have Cy:=ah f hf hB;rw[←ar Cy (Cy.indicator LL)];have xz:(fun x=>f x-yd.indicator f x)=ydᶜ.indicator f:=by funext x;by_cases hx:x∈yd<;>simp[hx]
 rw[xz,integral_indicator LL.compl];exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) (by filter_upwards[hB.filter_mono (ae_mono jQ)]with x hx;exact hx)
lemma rM{R:ℕ}(G:ñ R):ž G.ũ:=by unfold ñ.ũ;refine jr _ fun l _=>((dl.comp fd).mul ((G.Ŵ l).comp (fd.comp bU))).mul ?_;exact(γ (G.c l)).continuous.comp (bU.comp bU)
lemma rv(R:ℕ)(G:ñ R):(∫q,G.ũ q∂â R)=∫w,G.eval w∂ò R:=by rw[â,cE (å R).aemeasurable (rM G).aestronglyMeasurable];apply Ĩ;exact Ê fun w=>cX G w
lemma mC{R K:ℕ}(U:Ñ R K):(∫w,U.Ą w∂ò R)=U.aF:=by
 rw[ò,cE (ĳ R).aemeasurable (lI U).aestronglyMeasurable];unfold Ñ.aF;apply Ĩ;filter_upwards[A5.bp]with z hz;have lK:ϐ R (Ó R z)=Ø R z.1:=by funext i;rw[ϐ,ϟ R z (by omega) (by omega)];exact(B0.Φ hz R (i:ℕ) i.isLt).symm.trans (by simp[ad])
 have N4:eM (Ó R z) 0=z.2.2:=by rw[Ĵ R z (by omega) (by omega)];simp[Ý]
 have CD:eM (Ó R z) (-1)=z.2.1:=by rw[Ĵ R z (by omega) (by omega)];have h:=(B0.cx hz 0).symm;simpa[Ý]using h
 unfold Ñ.Ą Ñ.eval;rw[lK,CD,N4]
lemma rK(R:ℕ)(FR:∀(R M K:ℕ)(G:ñ R),1≤M→∃K':ℕ,∃P:Ñ (R+M) K',(∀ᵐw∂(ò (R+M)),(ě (R+M) K).indicator (fun v=>G.eval (Û R M v)) w=P.Ą w)∧∀α:ℝ,Ð α→α∈Â (0:ℝ) 1→∀n j:ℕ,R+M+1≤j→(ě (R+M) K).indicator (fun v=>G.eval (Û R M v)) (ä (R+M) α n j)=P.at α n j)(qF:∀{R K:ℕ}(U:Ñ R K)(ε:ℝ),0<ε→∀ᶠn:ℕ in ĸ,∀j∈ω n,‖(∫α in Â (0:ℝ) 1,U.at α n j)-U.aF‖<ε):i2 R:=by
 intro G ε d5;let τ:ℝ:=ε/6;have Tz:0<τ:=by dsimp[τ];positivity
 obtain⟨M,y8,tv⟩:=pa R G (ε/3) (by positivity);obtain⟨B,O6,hB⟩:=tK G;let δ:ℝ:=τ/(B+1);have ts:0<δ:=by dsimp[δ];positivity
 obtain⟨K,wU,y6⟩:=n1 (R+M) δ ts;obtain⟨K',P,N',RO⟩:=FR R M K G y8;let μ:æ ℝ:=volume.restrict (Â (0:ℝ) 1);let ν:æ (Ì (R+M)):=ò (R+M);let π:=ď (á R M);let vr:Ì (R+M)→ℂ:=fun w=>G.eval (π w);let oO:Ì (R+M)→ℂ:=fun w=>G.eval (Û R M w);let yd:ū (Ì (R+M)):=ě (R+M) K;let uI:Ì (R+M)→ℂ:=yd.indicator oO;have Hz:Ç vr:=(b' G).comp (υ _);have DO:Ç oO:=(b' G).comp (g6 R M);have HA:Í yd:=av _ _;have Om:∀ᵐw∂ν,‖vr w‖≤B:=by filter_upwards[ec (R+M)]with w hw;change‖G.eval (ď (á R M) w)‖≤B;apply hB;intro i;rw[bd];have hI:=(hw.1 ((i:ℤ)-(R:ℤ)) (by push_cast;omega) (by push_cast;omega)).1;exact⟨hI.1.le,hI.2.le⟩
 have IM:∀ᵐw∂ν,‖oO w‖≤B:=by
  filter_upwards[ec (R+M)]with w hw;apply hB;intro i;refine⟨cg M _,gy M _ fun k hk=>?_⟩;have h1:-(((R+M):ℕ):ℤ)≤(i:ℤ)-(R:ℤ)+(k:ℤ):=by push_cast;omega
  obtain⟨hI,hi,hd⟩:=hw.1 _ h1 (by push_cast;omega);rw[hd];exact Ŭ hI hi 0
 have IN:Ĕ vr ν:=ah vr Hz.aestronglyMeasurable Om;have IL:Ĕ oO ν:=ah oO DO.aestronglyMeasurable IM;have DF:‖(∫w,vr w∂ν)-∫w,oO w∂ν‖≤τ:=by rw[←ar IN IL];have lq:=ϗ (C:=τ) (by filter_upwards[ec (R+M)]with w hw;have My:=tv w hw;change‖vr w-oO w‖≤τ;change‖G.eval (ď (á R M) w)-G.eval (Û R M w)‖≤τ;refine My.trans_eq ?_;dsimp[τ];ring);simpa[ν]using lq
 have G7:‖(∫w,oO w∂ν)-∫w,uI w∂ν‖<τ:=by
  refine(g_ oO DO.aestronglyMeasurable IM yd HA).trans_lt ?_;have hm:B*δ<τ:=by dsimp[δ];rw[mul_div];exact(ϖ (by positivity:0<B+1)).2 (by nlinarith)
  by_cases Si:B=0;·simpa[Si]using Tz
  ·exact(iH wU (cC O6 (Ne.symm Si))).trans hm
 have ML:(∫w,uI w∂ν)=P.aF:=by
  calc _=∫w,P.Ą w∂ò (R+M):=by apply Ĩ;exact N'
  _=P.aF:=mC P
 have FM:(∫w,vr w∂ν)=∫w,G.eval w∂ò R:=by rw[←cI (á R M),cE (υ _).aemeasurable (b' G).aestronglyMeasurable]
 filter_upwards[ϵ (R+M),qF P τ Tz]with n uR hn;intro j hj;let Br:ℝ→ℂ:=fun α=>vr (ä (R+M) α n j);let yf:ℝ→ℂ:=fun α=>oO (ä (R+M) α n j);let ye:ℝ→ℂ:=fun α=>uI (ä (R+M) α n j);have Nf:Ç Br:=Hz.comp (Ě _ n j);have HB:Ç yf:=DO.comp (Ě _ n j);have Ov:∀ᵐα∂μ,‖Br α‖≤B:=by filter_upwards[đ Õ,Š]with α š ö;change‖G.eval (ď (á R M) (ä (R+M) α n j))‖≤B;rw[fn _ α n j (uR j hj)];apply hB;intro i;exact⟨(Ċ š ö _).1.le,(Ċ š ö _).2.le⟩
 have IT:∀ᵐα∂μ,‖yf α‖≤B:=by
  filter_upwards[đ Õ,Š]with α š ö;have HI:R+M≤j:=(Gk (R+M)).trans (uR j hj);have hw:=gz (R+M) š ö (n:=n) (j:=j) HI;apply hB;intro i;refine⟨cg M _,gy M _ fun k hk=>?_⟩;have h1:-(((R+M):ℕ):ℤ)≤(i:ℤ)-(R:ℤ)+(k:ℤ):=by push_cast;omega
  obtain⟨hI,hi,hd⟩:=hw.1 _ h1 (by push_cast;omega);rw[hd];exact Ŭ hI hi 0
 have IU:=ah Br Nf.aestronglyMeasurable Ov;have IS:=ah yf HB.aestronglyMeasurable IT;have FZ:‖(∫α,Br α∂μ)-∫α,yf α∂μ‖≤τ:=by
  rw[←ar IU IS];refine(ϗ (C:=τ) ?_).trans ?_;·filter_upwards[đ Õ,Š]with α š ö;have HI:R+M≤j:=(Gk (R+M)).trans (uR j hj);have hw:=gz (R+M) š ö (n:=n) (j:=j) HI;have My:=tv (ä (R+M) α n j) hw;change‖G.eval (ď (á R M) (ä (R+M) α n j))-G.eval (Û R M (ä (R+M) α n j))‖≤τ;refine My.trans_eq ?_;dsimp[τ];ring
  ·simp[μ,Measure.real]
 have KG:‖(∫α,yf α∂μ)-∫α,ye α∂μ‖<τ:=by
  have R9:Í ((fun α=>ä (R+M) α n j)⁻¹' yd):=HA.preimage (Ě _ n j);have Eb:=g_ yf HB.aestronglyMeasurable IT _ R9;have hm:B*δ<τ:=by dsimp[δ];rw[mul_div];exact(ϖ (by positivity:0<B+1)).2 (by nlinarith)
  have HI:R+M≤j:=(Gk (R+M)).trans (uR j hj);refine Eb.trans_lt ?_;by_cases Si:B=0;·simpa[Si]using Tz
  ·exact(iH (y6 n j HI) (cC O6 (Ne.symm Si))).trans hm
 have Rv:(∫α,ye α∂μ)=∫α in Â (0:ℝ) 1,P.at α n j:=by apply Ĩ;filter_upwards[đ Õ,Š]with α š ö;simpa[μ,ye,uI,yd,oO]using RO α ö š n j (uR j hj)
 have F4:(∫α,Br α∂μ)=∫α in Â (0:ℝ) 1,G.ũ (ľ R α n j):=by apply Ĩ;filter_upwards[đ Õ]with α š;change G.eval (ď (á R M) (ä (R+M) α n j))=G.ũ (ľ R α n j);rw[fn _ α n j (uR j hj),ľ,cX]
 rw[←F4,rv,←FM];have Hw:‖(∫α,ye α∂μ)-∫w,uI w∂ν‖<τ:=by rw[Rv,ML];exact hn j hj
 calc
 ‖(∫α,Br α∂μ)-∫w,vr w∂ν‖≤‖(∫α,Br α∂μ)-∫α,yf α∂μ‖+‖(∫α,yf α∂μ)-∫α,ye α∂μ‖+‖(∫α,ye α∂μ)-∫w,uI w∂ν‖+‖(∫w,uI w∂ν)-∫w,oO w∂ν‖+‖(∫w,oO w∂ν)-∫w,vr w∂ν‖:=by
  calc _=‖((∫α,Br α∂μ)-∫α,yf α∂μ)+((∫α,yf α∂μ)-∫α,ye α∂μ)+(((∫α,ye α∂μ)-∫w,uI w∂ν)+((∫w,uI w∂ν)-∫w,oO w∂ν)+((∫w,oO w∂ν)-∫w,vr w∂ν))‖:=by apply a8 norm;ring
  _≤‖(∫α,Br α∂μ)-∫α,yf α∂μ‖+‖(∫α,yf α∂μ)-∫α,ye α∂μ‖+‖(((∫α,ye α∂μ)-∫w,uI w∂ν)+((∫w,uI w∂ν)-∫w,oO w∂ν)+((∫w,oO w∂ν)-∫w,vr w∂ν))‖:=Eu
  _≤_:=by have aa:‖((∫α,ye α∂μ)-∫w,uI w∂ν)+((∫w,uI w∂ν)-∫w,oO w∂ν)+((∫w,oO w∂ν)-∫w,vr w∂ν)‖≤‖(∫α,ye α∂μ)-∫w,uI w∂ν‖+‖(∫w,uI w∂ν)-∫w,oO w∂ν‖+‖(∫w,oO w∂ν)-∫w,vr w∂ν‖:=Eu;linarith
 _<ε:=by
  rw[kI (∫w,uI w∂ν) (∫w,oO w∂ν),kI (∫w,oO w∂ν) (∫w,vr w∂ν)];have:τ+τ+τ+τ+τ<ε:=by dsimp[τ];linarith
  exact ł (ο (ο (ο (ο FZ KG.le) Hw.le) G7.le) DF) this
end A3
namespace B1
local instance Ep(P:Prop):Decidable P:=Classical.propDecidable P
def oL(α:ℝ)(n k:ℕ):Prop:=((È α k,0),(į α n (k-1),į α n k))∈b4 9
def c0(R:ℕ)(α:ℝ)(n j:ℕ):Prop:=∀t<R,¬oL α n (j-R+t)
def af{R:ℕ}(w:Ì R)(t:ℕ):Prop:=(((wX w (-(R:ℤ)+(t:ℤ)),0),(eM w (-(R:ℤ)+(t:ℤ)-1),eM w (-(R:ℤ)+(t:ℤ)))):à)∈b4 9
def ġ(R:ℕ):ū (Ì R):={w|∀t<R,¬af w t}
def Χ(R:ℕ)(w:Ì R):ℂ:=(ġ R).indicator (fun _↦(1:ℂ)) w
lemma nf(R n j:ℕ)(hj:R+1≤j)(α:ℝ):ä R α n j∈ġ R↔c0 R α n j:=by
 constructor
 ·intro h t ht di;apply h t ht;unfold af;rw[df R α n j (by omega) (t:=-(R:ℤ)+(t:ℤ)) (by omega) (by omega),Ο R α n j hj (t:=-(R:ℤ)+(t:ℤ)-1) (by omega) (by omega),Ο R α n j hj (t:=-(R:ℤ)+(t:ℤ)) (by omega) (by omega)];have hk:((j:ℤ)+(-(R:ℤ)+(t:ℤ))).toNat=j-R+t:=by omega
  have DS:((j:ℤ)+(-(R:ℤ)+(t:ℤ)-1)).toNat=j-R+t-1:=by omega
  rw[hk,DS];exact di
 ·intro h t ht di;apply h t ht;unfold oL at*;unfold af at di;rw[df R α n j (by omega) (t:=-(R:ℤ)+(t:ℤ)) (by omega) (by omega),Ο R α n j hj (t:=-(R:ℤ)+(t:ℤ)-1) (by omega) (by omega),Ο R α n j hj (t:=-(R:ℤ)+(t:ℤ)) (by omega) (by omega)]at di;have hk:((j:ℤ)+(-(R:ℤ)+(t:ℤ))).toNat=j-R+t:=by omega
  have DS:((j:ℤ)+(-(R:ℤ)+(t:ℤ)-1)).toNat=j-R+t-1:=by omega
  rw[hk,DS]at di;exact di
lemma Ε(R:ℕ):Í (ġ R):=by rw[show ġ R=⋂t:ℕ,⋂(_:t<R),(fun w:Ì R=>(((wX w (-(R:ℤ)+(t:ℤ)),0),(eM w (-(R:ℤ)+(t:ℤ)-1),eM w (-(R:ℤ)+(t:ℤ)))):à))⁻¹'(b4 9)ᶜby ext w;simp[ġ,af]];exact ň fun t=>ň fun _=>(Ĥ ((cK R (-(R:ℤ)+(t:ℤ))).prodMk Ù) ((Γ R (-(R:ℤ)+(t:ℤ)-1)).prodMk (Γ R (-(R:ℤ)+(t:ℤ))))) (A5.kW 9).compl
lemma m3(R:ℕ):Ç (Χ R):=Ù.indicator (Ε R)
lemma ez(R n j:ℕ):∫w,Χ R w∂(ų R n j)=(((volume.restrict (Â (0:ℝ) 1)).real ((fun α=>ä R α n j)⁻¹' ġ R):ℝ):ℂ):=by
 rw[ų,cE (Ě R n j).aemeasurable (m3 R).aestronglyMeasurable];have DW:(fun α=>Χ R (ä R α n j))=((fun α=>ä R α n j)⁻¹' ġ R).indicator (fun _=>(1:ℂ)):=by funext α;simp only[Χ,ą,ř]
 rw[DW,ű (1:ℂ) ((Ě R n j) (Ε R))];simp
lemma kO{R:ℕ}{z:à}(hz:z∈A5.h6):Ó R z∈ġ R↔bO^[R] z∈bv 9 R:=by
 have AO:∀t<R,ϛ^[t] (bO^[R] z)=Ý (-(R:ℤ)+(t:ℤ)) z:=by intro t ht;rw[A5.go hz t R (by omega),Ý,a7 (by omega)];congr 2;omega
 constructor;·intro h t ht di;apply h t ht;unfold af;rw[Ϟ R z (t:=-(R:ℤ)+(t:ℤ)) (by omega) (by omega),Ĵ R z (t:=-(R:ℤ)+(t:ℤ)-1) (by omega) (by omega),Ĵ R z (t:=-(R:ℤ)+(t:ℤ)) (by omega) (by omega),←B0.cx hz (-(R:ℤ)+(t:ℤ)),←AO t ht];exact di
 ·intro h t ht di;apply h t ht;rw[AO t ht];unfold af at di;rw[Ϟ R z (t:=-(R:ℤ)+(t:ℤ)) (by omega) (by omega),Ĵ R z (t:=-(R:ℤ)+(t:ℤ)-1) (by omega) (by omega),Ĵ R z (t:=-(R:ℤ)+(t:ℤ)) (by omega) (by omega),←B0.cx hz (-(R:ℤ)+(t:ℤ))]at di;exact di
lemma nE(R:ℕ):ò R (ġ R)=Ô (bv 9 R):=by
 rw[ò,Ħ (ĳ R) (Ε R)];calc Ô (Ó R⁻¹' ġ R)=Ô ((bO^[R])⁻¹' bv 9 R):=by apply lD;filter_upwards[A5.bp]with z hz;exact O' (kO hz)
 _=Ô (bv 9 R):=(i_.iterate R).measure_preimage (A5.fa 9 R).nullMeasurableSet
lemma iU(R:ℕ):∫w,Χ R w∂(ò R)=(fI 9 R:ℂ):=by have hi:=ű (μ:=ò R) (1:ℂ) (Ε R);rw[show(∫w,Χ R w∂(ò R))=(((ò R).real (ġ R):ℝ):ℂ)by simpa[Χ]using hi];change(((ò R (ġ R)).toReal:ℝ):ℂ)=_;rw[nE];rfl
def eG(R:ℕ):Prop:=∀ε>0,∀ᶠn:ℕ in ĸ,∀j∈ω n,‖(∫w,Χ R w∂(ų R n j))-∫w,Χ R w∂(ò R)‖<ε
lemma j_(R n j:ℕ)(hj:R+1≤j):(((volume.restrict (Â (0:ℝ) 1)).real {α|c0 R α n j}:ℝ):ℂ)=∫w,Χ R w∂(ų R n j):=by rw[ez];congr 2;ext α;exact(nf R n j hj α).symm
lemma ϵ(R:ℕ):∀ᶠn:ℕ in ĸ,∀j∈ω n,R+1≤j:=by
 filter_upwards[A6.d2.eventually_ge_atTop ((R+1:ℝ)/200)]with n hn;intro j hj;rw[ω,Ŗ]at hj;have Jg:=hj.2.1;have ba:(R+1:ℝ)≤200*ĉ n:=by nlinarith
 exact_mod_cast(ba.trans Jg)
lemma ln{R n j:ℕ}{α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(hj:R+1≤j)(yt:ϊ α n j≠Ō α n R j):c0 R α n j:=by
 intro t ht di;set i:=j-R with hi;have Y6:i+R=j:=by simp only[i];omega
 have HP:1≤ i:=by simp only[i];omega
 have tG:∀k,0≤ϊ α n k∧ϊ α n k≤9:=by
  intro k;have hE:=nv α š ö n k;constructor;·exact jS.mpr hE.1
  ·have h9:ĩ α n k≤9:=û hE.2 (û mK (by norm_num));have hf:((⌊ĩ α n k⌋:ℤ):ℝ)≤9:=û (l6 _) h9;exact_mod_cast hf
 have EV:((È α (i+t),0),(ù α n (i+t),į α n (i+t)))∈b4 9:=by
  unfold oL at di;have ty:ù α n (i+t)=į α n (i+t-1):=by cases tw:i+t with|zero=>omega|succ k=>rfl
  rw[ty];simpa[hi]using di
 have In:ϊ α n (i+(t+1))=0:=by rw[show i+(t+1)=(i+t)+1 by omega,qU α n (i+t) š ö];exact eZ 9 ((È α (i+t),0),(ù α n (i+t),į α n (i+t))) EV (Ċ š ö (i+t)).1.le (A3.c_ α n (i+t)).1 (A3.c_ α n (i+t)).2 (ϊ α n (i+t)) (tG (i+t)).1 (tG (i+t)).2
 have JR:ŋ α n i (t+1)=0:=by rw[ŋ];exact eZ 9 ((È α (i+t),0),(ù α n (i+t),į α n (i+t))) EV (Ċ š ö (i+t)).1.le (A3.c_ α n (i+t)).1 (A3.c_ α n (i+t)).2 (ŋ α n i t) (A3.i0 š ö n i t).1 (A3.i0 š ö n i t).2
 have xz:∀k,t+1≤k→k≤R→ϊ α n (i+k)=ŋ α n i k:=by
  intro k htk hkR;induction k with
  |zero=>omega
  |succ k ih=>
   by_cases kj:k=t;·subst k;rw[In,JR]
   ·have T7:t+1≤k:=by omega
    have UG:k≤R:=by omega
    rw[show i+(k+1)=(i+k)+1 by omega,qU α n (i+k) š ö,ŋ,ih T7 UG]
 apply yt;rw[Ō,←Y6,show i+R-R=i by omega];exact xz R (by omega) gU
lemma n4(R:ℕ)(qz:eG R):∀ε>0,∀ᶠn:ℕ in ĸ,∀j∈ω n,(volume.restrict (Â (0:ℝ) 1)).real {α|ϊ α n j≠Ō α n R j}≤fI 9 R+ε:=by
 intro ε d5;filter_upwards[qz ε d5,ϵ R]with n hn Hr;intro j hj;have ds:(volume.restrict (Â (0:ℝ) 1)).real {α|ϊ α n j≠Ō α n R j}≤(volume.restrict (Â (0:ℝ) 1)).real {α|c0 R α n j}:=by
  have v5:volume.restrict (Â (0:ℝ) 1) {α|ϊ α n j≠Ō α n R j}≤volume.restrict (Â (0:ℝ) 1) {α|c0 R α n j}:=by apply vD;filter_upwards[đ Õ,Š]with α š ö yt;exact ln š ö (Hr j hj) yt
  exact Ϡ (ŏ _ _) v5
 apply ds.trans;have v4:=hn j hj;rw[←j_ R n j (Hr j hj),iU]at v4;have ba:(((volume.restrict (Â (0:ℝ) 1)).real {α|c0 R α n j}:ℝ):ℂ)-((fI 9 R:ℝ):ℂ)=((((volume.restrict (Â (0:ℝ) 1)).real {α|c0 R α n j}-fI 9 R:ℝ):ℂ)):=by push_cast;ring
 rw[ba,ϔ,í]at v4;linarith[le_abs_self ((volume.restrict (Â (0:ℝ) 1)).real {α|c0 R α n j}-fI 9 R)]
lemma gB{α:ℝ}{n R j:ℕ}(š:α∈Â (0:ℝ) 1)(ö:Ð α)(Ea:ϊ α n j=Ō α n R j):ń α n j=Ĉ α n R j:=by rw[ń,Ĉ,x9 α n j š ö,Ea]
lemma f_{α:ℝ}{n R j:ℕ}(š:α∈Â (0:ℝ) 1)(ö:Ð α):|ń α n j-Ĉ α n R j|≤9:=by
 have hB:|ń α n j|≤zi:=by simpa[ń]using te α š ö n j
 have Xm:=A3.ga š ö n R j;have hC:zi≤23/8:=by rw[zi];nlinarith[mK]
 calc|ń α n j-Ĉ α n R j|≤|ń α n j|+|Ĉ α n R j|:=abs_sub _ _
 _≤zi+45/8:=ο hB Xm
 _≤9:=by linarith
lemma gv{ε:ℝ}(d5:0<ε){R n j:ℕ}(tA:(volume.restrict (Â (0:ℝ) 1)).real {α|ϊ α n j≠Ō α n R j}≤(ε/9)^2):Ü (fun α=>ń α n j-Ĉ α n R j) 2 (volume.restrict (Â (0:ℝ) 1))≤À ε:=by
 let μ:æ ℝ:=volume.restrict (Â (0:ℝ) 1);let wy:ū ℝ:={α|ϊ α n j≠Ō α n R j};have v5:Ü (fun α=>ń α n j-Ĉ α n R j) 2 μ≤Ü (wy.indicator (fun _:ℝ=>(9:ℝ))) 2 μ:=by
  refine CX ?_;filter_upwards[đ Õ,Š]with α š ö;by_cases qJ:α∈wy;·rw[Ă qJ];simpa only[í,Ć (by norm_num:(0:ℝ)≤9)]using(f_ š ö)
  ·have xz:ϊ α n j=Ō α n R j:=by simpa[wy]using qJ
   rw[ă qJ,gB š ö xz,K2]
 have DU:Ü (wy.indicator (fun _:ℝ=>(9:ℝ))) 2 μ≤À 9*μ wy^(1/(2:ℝ≥0∞).toReal):=by have h:=eLpNorm_indicator_const_le (μ:=μ) (s:=wy) (c:=(9:ℝ)) (p:=(2:ℝ≥0∞));simpa only[q8,Ć (by norm_num:(0:ℝ)≤9)]using h
 have Jd:μ wy≤À ((ε/9)^2):=by rw[←gY (ŏ μ wy)];exact ģ (by simpa[μ,wy,Ř]using tA)
 calc Ü (fun α=>ń α n j-Ĉ α n R j) 2 μ≤Ü (wy.indicator (fun _:ℝ=>(9:ℝ))) 2 μ:=v5
 _≤À 9*μ wy^(1/(2:ℝ≥0∞).toReal):=DU
 _≤À 9*(À ((ε/9)^2))^(1/(2:ℝ≥0∞).toReal):=by gcongr
 _=À ε:=by rw[show(2:ℝ≥0∞).toReal=2 by norm_num];rw[ENNReal.ofReal_rpow_of_nonneg (ϋ (ε/9)) (by norm_num)];rw[show(1/(2:ℝ))=((2:ℕ):ℝ)⁻¹by norm_num,Real.pow_rpow_inv_natCast (x:=ε/9) (n:=2) (by positivity) (by norm_num)];rw[←ĕ (by norm_num:(0:ℝ)≤9)];congr 1;ring
lemma dk(qz:∀R,eG R):∀ε>0,∃R:ℕ,∀ᶠn:ℕ in ĸ,∀j∈ω n,Ü (fun α=>ń α n j-Ĉ α n R j) 2 (volume.restrict (Â (0:ℝ) 1))≤À ε:=by
 intro ε d5;let q:ℝ:=(ε/9)^2;have hq:0<q:=by simp only[q];positivity
 have hp:∀ᶠR:ℕ in ĸ,fI 9 R<q/2:=(tendsto_order.1 (A5.pL 9)).2 _ (by linarith);obtain⟨R,hR⟩:=hp.exists;refine⟨R,?_⟩;filter_upwards[n4 R (qz R) (q/2) (by linarith)]with n hn;intro j hj;apply gv d5;have hm:=hn j hj;change(volume.restrict (Â (0:ℝ) 1)).real {α|ϊ α n j≠Ō α n R j}≤q;linarith
end B1
namespace C8
def p_(R M K:ℕ)(P:Ñ (R+M) K)(ra:ℝ):Prop:=∀η>0,∀ᶠn:ℕ in ĸ,∀j∈ω n,|(∫α in Â (0:ℝ) 1,‖((Ĉ α n R j:ℂ))-P.at α n j‖^2)-ra^2|<η
def e5:Prop:=∀(R M K:ℕ)(P:Ñ (R+M) K)(ra:ℝ),0≤ra→Ü (fun w:Ì (R+M)=>((ŕ R (ď (á R M) w):ℂ)-P.Ą w)) 2 (ò (R+M))=À ra→p_ R M K P ra
lemma ϵ(R':ℕ):∀ᶠn:ℕ in ĸ,∀j∈ω n,R'+1≤j:=by
 filter_upwards[A6.d2.eventually_ge_atTop ((R'+1:ℝ)/200)]with n hn;intro j hj;rw[ω,Ŗ]at hj;have Jg:=hj.2.1;have ba:(R'+1:ℝ)≤200*ĉ n:=by nlinarith
 exact_mod_cast(ba.trans Jg)
lemma b7{μ:æ ℝ}{f:ℝ→ℝ}(hf:mi f 2 μ):Ü f 2 μ=À (ĝ (∫x,(f x)^2∂μ)):=by rw[hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)];congr 2;simp only[mN,í];rw[show(2:ℝ)⁻¹=(1/2:ℝ)by norm_num,←q1];congr 1;apply Ĩ;filter_upwards[]with x;simp[sq]
lemma nd{μ:æ ℝ}{f:ℝ→ℝ}(hf:mi f 2 μ){ε:ℝ}(d5:0<ε)(hint:(∫x,(f x)^2∂μ)<ε^2):Ü f 2 μ≤À ε:=by
 rw[b7 hf];apply ģ;rw[Real.sqrt_le_iff];constructor;·exact d5.le
 ·exact hint.le
lemma eS(qz:e5)(R:ℕ):∀ε>0,∃M K:ℕ,∃P:Ñ (R+M) K,(∀w:Ì (R+M),(P.Ą w).im=0)∧∀ᶠn:ℕ in ĸ,∀j∈ω n,Ü (fun α=>Ĉ α n R j-(P.at α n j).re) 2 (volume.restrict (Â (0:ℝ) 1))≤À ε:=by
 intro ε d5;obtain⟨M,K,P,Iz,hP⟩:=A3.bR R (ε/2) (by linarith);let F:Ì (R+M)→ℂ:=fun w=>((ŕ R (ď (á R M) w):ℂ)-P.Ą w);let ra:ℝ:=(Ü F 2 (ò (R+M))).toReal;have E8:Ü F 2 (ò (R+M))≠∞:=by exact ne_top_of_lt (hP.trans_le (jv _))
 have ts:Ü F 2 (ò (R+M))=À ra:=by dsimp only[ra];exact(gY E8).symm
 have Aj:0≤ra:=ENNReal.toReal_nonneg;have Wq:ra<ε/2:=by have:=(ENNReal.toReal_lt_toReal E8 (by simp)).2 hP;simpa[ra,Ņ (by linarith:0≤ε/2)]using this
 have Nx:0<ε^2-ra^2:=by nlinarith[ϋ (ε/2-ra),Aj]
 have qI:=qz R M K P ra Aj ts (ε^2-ra^2) Nx;refine⟨M,K,P,Iz,?_⟩;filter_upwards[qI,ϵ (R+M)]with n hn J3;intro j hj;have HH:R+M+1≤j:=J3 j hj;have G9:∀α:ℝ,(Ĉ α n R j-(P.at α n j).re)^2=‖((Ĉ α n R j:ℂ))-P.at α n j‖^2:=by
  intro α;have UI:(P.at α n j).im=0:=by rw[←Ñ.ft P α n j HH];exact Iz _
  rw[Complex.sq_norm,Complex.normSq_apply];simp only[Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,V6,UI,neg_zero,mul_zero,dI];ring
 have Ct:(∫α in Â (0:ℝ) 1,‖((Ĉ α n R j:ℂ))-P.at α n j‖^2)<ε^2:=by have xZ:=(Ez.mp (hn j hj)).2;linarith
 have HL:(∫α in Â (0:ℝ) 1,(Ĉ α n R j-(P.at α n j).re)^2)<ε^2:=by simpa only[G9]using Ct
 exact nd ((A3.lH R n j).sub (A3.tk P n j)) d5 HL
end C8
def dR(x:ℝ):Prop:=∀n:ℤ,x≠(n:ℝ)
lemma lc{x:ℝ}(hx:dR x):ŧ (fun y:ℝ=>(⌈y⌉:ℝ)) x:=by
 have wx:x<(⌈x⌉:ℝ):=cC (Tp x) (hx ⌈x⌉);have Jg:(⌈x⌉:ℝ)-1<x:=by rw[sub_lt_iff_lt_add];exact GH x
 exact(continuousOn_ceil ⌈x⌉).continuousAt (Ioc_mem_nhds Jg wx)
lemma kF{x:ℝ}(hx:dR x):ŧ ç x:=continuousAt_fract (hx ⌊x⌋)
lemma Bo:ž W:=by
 unfold W;let f:ℝ→ℝ:=fun u=>u*(1-u)/2;have hf:ž f:=by fun_prop
 simpa[ph,f]using hf.continuousOn.comp_fract'' (by simp[f]:f 0=f 1)
lemma zY{R:ℕ}(t:ℤ):ž (fun w:Ì R=>wA w t):=by unfold wA;split<;>fun_prop
lemma p6{R:ℕ}(t:ℤ):ž (fun w:Ì R=>wX w t):=by unfold wX;split<;>fun_prop
lemma iC{R:ℕ}(t:ℤ):ž (fun w:Ì R=>eM w t):=by unfold eM;split<;>fun_prop
def rO(R:ℕ)(w:Ì R):Prop:=wX w 0≠0∧(∀k<R,∀d:ℤ,dR (wX w (-(R:ℤ)+k)*((d:ℝ)+eM w (-(R:ℤ)+k-1))-eM w (-(R:ℤ)+k)))∧(∀d:ℤ,dR (eM w 0-wX w 0*((d:ℝ)+eM w (-1))))
lemma ie{R:ℕ}{w:Ì R}(hw:rO R w):∀k,k≤R→ŧ (fun v=>((ſ R v k:ℤ):ℝ)) w:=by intro k;induction k with|zero=>intro _;simp only[ſ];exact dm|succ k ih=>intro hk;have Lj:=ih (by omega);have vf:ŧ (fun v:Ì R=>wX v (-(R:ℤ)+k)*(((ſ R v k:ℤ):ℝ)+eM v (-(R:ℤ)+k-1))-eM v (-(R:ℤ)+k)) w:=(((p6 _).continuousAt.mul (Lj.add (iC _).continuousAt)).sub (iC _).continuousAt);simpa only[ſ,e4,ph]using(lc (hw.2.1 k (by omega) (ſ R w k))).comp_of_eq vf rfl
lemma j8{R:ℕ}{w:Ì R}(hw:rO R w):ŧ (ŕ R) w:=by
 have Ea:=ie hw R gU;have Il:ŧ (fun v:Ì R=>eM v 0-wX v 0*(((ſ R v R:ℤ):ℝ)+eM v (-1))) w:=(iC 0).continuousAt.sub ((p6 0).continuousAt.mul (Ea.add (iC (-1)).continuousAt));have DX:=(kF (hw.2.2 (ſ R w R))).comp_of_eq Il rfl;have dB:ŧ (fun v:Ì R=>2*wX v 0) w:=dm.mul (p6 0).continuousAt;have MP:ŧ (pD R) w:=by unfold pD j9 CR;exact(((DX.mul ((dm:ŧ (fun _:Ì R=>(1:ℝ)) w).sub DX)).div₀ dB (bC (by norm_num) hw.1)).sub (DX.div_const 2)).sub ((((dl:ž fun n:ℕ=>(n:ℝ)).comp (zY 0)).continuousAt.mul (Bo.continuousAt.comp (iC 0).continuousAt)))
 unfold ŕ;exact dm.max (dm.min MP)
def lg(R:ℕ):Prop:=∀ᵐz∂Ô,rO R (Ó R z)
lemma ef(R:ℕ)(He:lg R):ò R {w|¬ŧ (ŕ R) w}=0:=by rw[ò];change(dS (Ó R) Ô) ({w|ŧ (ŕ R) w}ᶜ)=0;rw[Ħ (ĳ R) (pe (ŕ R)).compl,Ž];filter_upwards[He]with z hz;simpa only[ř,l1,č,not_not]using j8 hz
def jz(x:ℝ)(d n:ℤ):ū (ℝ×ℝ):={q|x*((d:ℝ)+q.1)-q.2=(n:ℝ)}
lemma nS(x:ℝ)(d n:ℤ):Í (jz x d n):=by exact am ((Ù.mul (Ù.add ß)).sub Ö) Ù
lemma u5(x:ℝ)(d n:ℤ):(volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)) (jz x d n)=0:=by
 rw[A9.Ũ];rw[jd (nS x d n)];filter_upwards with r;have rz:Prod.mk r⁻¹' jz x d n={x*((d:ℝ)+r)-(n:ℝ)}:=by ext s;simp only[ř,jz,č,jw];constructor<;>intro h<;>linarith
 rw[rz];exact measure_singleton _
def l9(d n:ℤ):ū à:={z|z.1.1*((d:ℝ)+z.2.1)-z.2.2=(n:ℝ)}
lemma nT(d n:ℤ):Í (l9 d n):=by exact am (((ß.comp ß).mul (Ù.add (ß.comp Ö))).sub (Ö.comp Ö)) Ù
lemma u6(d n:ℤ):Ô (l9 d n)=0:=by rw[bi];rw[jd (nT d n)];filter_upwards with p;simpa only[l9,jz,preimage_setOf_eq,so]using u5 p.1 d n
lemma tP:∀ᵐz∂Ô,∀d:ℤ,dR (z.1.1*((d:ℝ)+z.2.1)-z.2.2):=by simp only[dR];rw[EE];intro d;rw[EE];intro n;filter_upwards[Ž.1 (u6 d n)]with z hz;simpa only[l9,č]using hz
lemma ja(t:ℤ):∀ᵐz∂Ô,∀d:ℤ,dR ((Ý t z).1.1*((d:ℝ)+(Ý t z).2.1)-(Ý t z).2.2):=by exact(d6 t).quasiMeasurePreserving.ae tP
lemma rk(R:ℕ):lg R:=by
 have hx:∀ᵐz∂Ô,(Ý 0 z).1.1≠0:=by filter_upwards[A5.bp]with z hz;simpa[Ý]using Ϸ hz.1.1.1
 have DD:∀k:ℕ,k<R→∀ᵐz∂Ô,∀d:ℤ,dR (wX (Ó R z) (-(R:ℤ)+k)*((d:ℝ)+eM (Ó R z) (-(R:ℤ)+k-1))-eM (Ó R z) (-(R:ℤ)+k)):=by intro k hk;have He:=ja (-(R:ℤ)+k);filter_upwards[A5.bp,He]with z hz GS;intro d;rw[Ϟ R z (by omega) (by omega),Ĵ R z (by omega) (by omega),Ĵ R z (by omega) (by omega),←B0.cx hz (-(R:ℤ)+k)];exact GS d
 have pW:∀ᵐz∂Ô,∀d:ℤ,dR (eM (Ó R z) 0-wX (Ó R z) 0*((d:ℝ)+eM (Ó R z) (-1))):=by
  have He:=ja 0;filter_upwards[A5.bp,He]with z hz GS;intro d n;have MG:(Ý (-1) z).2.2=(Ý 0 z).2.1:=by simpa using(B0.cx hz 0).symm
  rw[Ϟ R z (by omega) (by omega),Ĵ R z (by omega) (by omega),Ĵ R z (by omega) (by omega),MG];intro xz;exact GS d (-n) (by push_cast;linarith)
 have FJ:∀ᵐz∂Ô,∀k:ℕ,k<R→∀d:ℤ,dR (wX (Ó R z) (-(R:ℤ)+k)*((d:ℝ)+eM (Ó R z) (-(R:ℤ)+k-1))-eM (Ó R z) (-(R:ℤ)+k)):=by
  rw[EE];intro k;by_cases hk:k<R;·exact(DD k hk).mono fun _ hz _=>hz
  ·exact Ê fun _ Nm=>(hk Nm).elim
 filter_upwards[hx,pW,FJ]with z hx pW DD;refine⟨?_,?_,pW⟩;·simpa[Ϟ,Ý]using hx
 ·intro k hk d;exact DD k hk d
lemma lY(R:ℕ):ò R {w|¬ŧ (ŕ R) w}=0:=ef R (rk R)
section
open Metric
open scoped BoundedContinuousFunction
namespace C4
open A3
def rb(R:ℕ)(t:Ľ R):Ľ (2*R+1):=⟨t,by omega⟩
def ct(R:ℕ)(t:Ľ R):Ľ (2*R+2):=⟨t+1,by omega⟩
lemma BW(R:ℕ)(w:Ì R)(t:Ľ R):wX w (-(R:ℤ)+(t:ℤ))=w.2.1 (rb R t):=by unfold wX;rw[bZ (by constructor<;>omega)];apply a8;apply Fin.ext;simp[rb]
lemma Af(R:ℕ)(w:Ì R)(t:Ľ R):eM w (-(R:ℤ)+(t:ℤ))=w.2.2 (ct R t):=by unfold eM;rw[bZ (by constructor<;>omega)];apply a8;apply Fin.ext;simp[ct]
def ke:ū ϥ:=OL ((5/8:ℝ):ϥ) (1/8:ℝ)
def eO(R:ℕ)(q:ø R)(t:Ľ R):Prop:=q.2.1 (rb R t)<1/40∧q.2.2 (ct R t)∈ke
def ς(R:ℕ):ū (ø R):={q|∀t:Ľ R,¬eO R q t}
def af(R:ℕ)(w:Ì R)(t:Ľ R):Prop:=wX w (-(R:ℤ)+(t:ℤ))<1/40∧1/2<eM w (-(R:ℤ)+(t:ℤ))∧eM w (-(R:ℤ)+(t:ℤ))<3/4
def ġ(R:ℕ):ū (Ì R):={w|∀t:Ľ R,¬af R w t}
lemma lG{s:ℝ}(hs:s∈kL (0:ℝ) 1):(s:ϥ)∈ke↔1/2<s∧s<3/4:=by
 rw[ke,mem_ball,nj,←wq,Du];norm_num only[I4,bY];by_cases Jg:s<1/8
 ·have hr:round (s-5/8)=-1:=by rw[round_eq,jT];constructor<;>norm_num<;>linarith[hs.1]
  rw[hr];norm_num;constructor;·intro h;rw[Ez]at h;linarith[hs.1]
  ·rintro⟨h,_⟩;linarith
 ·have hr:round (s-5/8)=0:=by rw[O_];constructor<;>linarith[hs.2]
  rw[hr,r5,zero_mul,c8];constructor;·intro h;rw[Ez]at h;constructor<;>linarith
  ·rintro⟨h1,h2⟩;rw[Ez];constructor<;>linarith
lemma a9(R:ℕ):ā R⁻¹' ς R∩b3 R=ġ R∩b3 R:=by
 ext w;simp only[Ő,ř,ς,č,ġ];constructor
 ·rintro⟨hq,hw⟩;refine⟨?_,hw⟩;intro t di;apply hq t;rcases di with⟨hx,OV⟩;constructor;·simpa[eO,ā,BW]using hx
  ·rw[Af]at OV;exact(lG (hw.2 (ct R t))).2 OV
 ·rintro⟨TZ,hw⟩;refine⟨?_,hw⟩;intro t di;apply TZ t;rcases di with⟨hx,OV⟩;constructor;·simpa[eO,ā,BW]using hx
  ·rw[Af];exact(lG (hw.2 (ct R t))).1 OV
lemma is(R:ℕ):Í (ς R):=by rw[show ς R=⋂t:Ľ R,({q:ø R|q.2.1 (rb R t)<1/40}∩(fun q:ø R↦q.2.2 (ct R t))⁻¹' ke)ᶜby ext q;simp[ς,eO]];exact ň fun t=>(ii (oP (((ĵ (rb R t)).comp ß).comp Ö) Ù) ((((ĵ (ct R t)).comp Ö).comp Ö) measurableSet_ball)).compl
lemma ms(R n j:ℕ):A3.Ĺ R n j (ς R)=ų R n j (ā R⁻¹' ς R):=by rw[A3.Ĺ,Ħ (å R) (is R)]
lemma qo(R:ℕ):â R (ς R)=ò R (ā R⁻¹' ς R):=by rw[â,Ħ (å R) (is R)]
lemma ku(R:ℕ):â R (ς R)=ò R (ġ R):=by rw[qo];apply lD;filter_upwards[cs R]with w hw;have Ha:=Tk.mp (a9 R) w;simpa[hw]using! Ha
lemma jq(R n j:ℕ):∀ᵐw∂(ų R n j),w∈b3 R:=by
 rw[ų];apply(l4 (Ě R n j).aemeasurable (g7 R)).2;filter_upwards[đ Õ,Š]with α š ö;constructor;·intro i;change È α (j+(i:ℕ)-R)∈Â (0:ℝ) 1;exact Ċ š ö _
 ·intro i;change į α n (j+(i:ℕ)-R-1)∈kL (0:ℝ) 1;exact pG α n _
lemma h_(R n j:ℕ):A3.Ĺ R n j (ς R)=ų R n j (ġ R):=by rw[ms];apply lD;filter_upwards[jq R n j]with w hw;have Ha:=Tk.mp (a9 R) w;simpa[hw]using! Ha
lemma qM(c:ℝ):ú ({c}:ū ℝ)=0:=by exact B6.qN (by simp)
lemma rn(R:ℕ)(i:Ľ (2*R+1))(c:ℝ):â R {q|q.2.1 i=c}=0:=by
 rw[â];change(dS (ā R) (ò R)) ((fun q:ø R↦q.2.1 i)⁻¹'{c})=0;have fY:Í ((fun q:ø R↦q.2.1 i)⁻¹'{c}):=(((ĵ i).comp ß).comp Ö) (measurableSet_singleton c);rw[Ħ (å R) fY];rw[ò,Ħ (ĳ R) ((å R) fY)];let t:ℤ:=(i:ℤ)-(R:ℤ);have JX:-(R:ℤ)≤t:=by dsimp[t];omega
 have T_:t≤(R:ℤ):=by dsimp[t];omega
 have rz:Ó R⁻¹'(ā R⁻¹'((fun q:ø R↦q.2.1 i)⁻¹'{c}))=(fun z:à↦(Ý t z).1.1)⁻¹'{c}:=by
  ext z;simp only[ř,č,jw,ā];change(Ó R z).2.1 i=c↔_;have hi:i=⟨(t+(R:ℤ)).toNat,by omega⟩:=by apply Fin.ext;dsimp[t];omega
  rw[hi,←Ϟ R z JX T_];have hc:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1:=by constructor<;>omega
  simp only[wX,bZ hc]
 rw[rz,←Ħ (b_ t).fst.fst (measurableSet_singleton c),ix,qM]
lemma jF(c:ℝ):Ô {z:à|z.2.2=c}=0:=by rw[bi];apply(jd (am (Ö.comp Ö) Ù)).2;filter_upwards with p;change(volume.restrict (Â (0:ℝ) 1×ˢÂ (0:ℝ) 1)) {q:ℝ×ℝ|q.2=c}=0;rw[A9.Ũ,jd (am Ö Ù)];filter_upwards with r;exact measure_singleton c
lemma bu(R:ℕ)(i:Ľ (2*R+2))(c:ϥ):â R {q|q.2.2 i=c}=0:=by
 rw[â];change(dS (ā R) (ò R)) ((fun q:ø R↦q.2.2 i)⁻¹'{c})=0;have fY:Í ((fun q:ø R↦q.2.2 i)⁻¹'{c}):=(((ĵ i).comp Ö).comp Ö) (measurableSet_singleton c);rw[Ħ (å R) fY];rw[ò,Ħ (ĳ R) ((å R) fY)];let t:ℤ:=(i:ℤ)-(R:ℤ)-1;have JX:-(R:ℤ)-1≤t:=by dsimp[t];omega
 have T_:t≤(R:ℤ):=by dsimp[t];omega
 let r:ℝ:=((ϱ 1 0) c).1;have AO:Ô {z:à|(Ý t z).2.2=r}=0:=by have hm:=(d6 t).measure_preimage (am (Ö.comp Ö) (Ù:Ç fun _:à=>r)).nullMeasurableSet;change Ô ((Ý t)⁻¹'{z:à|z.2.2=r})=0;simpa only[ub]using hm.trans (jF r)
 apply bot_unique;calc
 Ô (Ó R⁻¹'(ā R⁻¹'{q|q.2.2 i=c}))≤Ô {z:à|(Ý t z).2.2=r}:=by
  apply vD;filter_upwards[A5.bp]with z hz TL;change((Ó R z).2.2 i:ϥ)=c at TL;have hi:i=⟨(t+(R:ℤ)+1).toNat,by omega⟩:=by apply Fin.ext;dsimp[t];omega
  have Qc:(Ó R z).2.2 i=(Ý t z).2.2:=by
   rw[hi,←Ĵ R z JX T_];have hc:0≤t+(R:ℤ)+1∧t+(R:ℤ)+1<2*(R:ℤ)+2:=by constructor<;>omega
   simp only[eM,bZ hc]
  rw[Qc]at TL;have xy:Ý t z∈A5.h6:=by
   by_cases ht:(0:ℤ)≤t;·rw[Ý,dH ht];exact A5.k3 hz _
   ·rw[Ý,a7 ht];exact A5.eE hz _
  have Nt:(Ý t z).2.2∈kL (0:ℝ) (0+1):=by simpa only[uJ]using xy.2.2
  have U_:((ϱ 1 0) c).1∈kL (0:ℝ) (0+1):=(ϱ 1 0 c).2;have NH:c=(((ϱ 1 0) c).1:ϥ):=((ϱ 1 0).symm_apply_apply c).symm;exact(AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=(0:ℝ)) Nt U_).mp (TL.trans NH)
 _=0:=AO
lemma qn:sphere ((5/8:ℝ):ϥ) (1/8:ℝ)⊆({((1/2:ℝ):ϥ),((3/4:ℝ):ϥ)}:ū ϥ):=by
 intro y hy;let s:ℝ:=((ϱ 1 0) y).1;have hs:s∈kL (0:ℝ) 1:=by simpa[s]using(ϱ 1 0 y).2
 have NO:(s:ϥ)=y:=(ϱ 1 0).symm_apply_apply y;rw[mem_sphere,←NO,nj,←wq,Du]at hy;norm_num only[I4,bY]at hy;by_cases Jg:s<1/8
 ·have hr:round (s-5/8)=-1:=by rw[round_eq,jT];constructor<;>norm_num<;>linarith[hs.1]
  rw[hr]at hy;norm_num at hy;rw[abs_eq (by positivity)]at hy;rcases hy with hy|hy<;>linarith[hs.1]
 ·have hr:round (s-5/8)=0:=by rw[O_];constructor<;>linarith[hs.2]
  rw[hr,r5,zero_mul,c8,abs_eq (by positivity)]at hy;simp only[mem_insert_iff,jw];rcases hy with hy|hy;·right;rw[←NO];congr 1;linarith
  ·left;rw[←NO];congr 1;linarith
lemma mr(R:ℕ)(t:Ľ R):â R (lB {q:ø R|q.2.1 (rb R t)<1/40})=0:=by apply œ (frontier_lt_subset_eq ((((St (rb R t)).comp fd).comp bU)) Ϲ);exact rn R (rb R t) (1/40)
lemma kv(R:ℕ)(t:Ľ R):â R (lB ((fun q:ø R↦q.2.2 (ct R t))⁻¹' ke))=0:=by
 let f:ø R→ϥ:=fun q↦q.2.2 (ct R t);have hf:ž f:=(((St (ct R t)).comp bU).comp bU);have ds:lB (f⁻¹' ke)⊆{q:ø R|f q=((1/2:ℝ):ϥ)}∪{q:ø R|f q=((3/4:ℝ):ϥ)}:=(hf.frontier_preimage_subset ke).trans (by
  intro q hq;have J1:=frontier_ball_subset_sphere hq;rcases qn J1 with h|h;·left;exact h
  ·right;exact h);apply œ ds;rw[OM];·exact bu R (ct R t) _
 ·exact bu R (ct R t) _
lemma j1(R:ℕ)(t:Ľ R):â R (lB {q:ø R|eO R q t})=0:=by change â R (lB ({q:ø R|q.2.1 (rb R t)<1/40}∩(fun q:ø R↦q.2.2 (ct R t))⁻¹' ke))=0;exact LV (mr R t) (kv R t)
lemma nK{R:ℕ}(s:aK (Ľ R)):â R (lB (⋂t∈s,{q:ø R|¬eO R q t}))=0:=by
 classical
  induction s using EG with
  |empty=>simp
  |@insert a s ha ih=>
   rw[show(⋂t∈insert a s,{q:ø R|¬eO R q t})={q:ø R|¬eO R q a}∩⋂t∈s,{q:ø R|¬eO R q t}by ext q;simp[ha]];apply LV;·rw[show{q:ø R|¬eO R q a}={q:ø R|eO R q a}ᶜby ext;simp,Wb];exact j1 R a
   ·exact ih
lemma iQ(R:ℕ):â R (lB (ς R))=0:=by rw[show ς R=⋂t∈(mS:aK (Ľ R)),{q:ø R|¬eO R q t}by ext q;simp[ς]];exact nK mS
lemma fo(R:ℕ):ġ R=B1.ġ R:=by
 ext w;simp only[ġ,B1.ġ,č];constructor;·intro h t ht di;apply h ⟨t,ht⟩;norm_num[af,B1.af,b4,ni]at di⊢;exact di
 ·intro h t di;apply h t t.isLt;norm_num[af,B1.af,b4,ni]at di⊢;exact di
def fG{R' R:ℕ}(h:R≤R')(q:ø R'):ø R:=(fun i=>q.1 ⟨(i:ℕ)+(R'-R),by have:=i.isLt;omega⟩,fun i=>q.2.1 ⟨(i:ℕ)+(R'-R),by have:=i.isLt;omega⟩,fun i=>q.2.2 ⟨(i:ℕ)+(R'-R),by have:=i.isLt;omega⟩)
lemma dG{R' R:ℕ}(h:R≤R'):ž (fG h):=by unfold fG;fun_prop
lemma ip{R' R:ℕ}(h:R≤R')(w:Ì R'):fG h (ā R' w)=ā R (ď h w):=by rfl
def dN{R K:ℕ}(P:Ñ R K)(q:ø R):ℂ:=∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),P.coeff (fun i=>q.1 ⟨i,by have:=i.isLt;omega⟩) r s*(sY r (q.2.2 ⟨R,by omega⟩)*sY s (q.2.2 ⟨R+1,by omega⟩))
lemma lb{R K:ℕ}(P:Ñ R K):ž (dN P):=by
 unfold dN;refine jr _ fun r _=>jr _ fun s _=>?_;have sg:ž (fun a:Ľ (2*R+1)→ℕ=>P.coeff (fun i=>a ⟨i,by have:=i.isLt;omega⟩) r s):=dl;have hd:ž (fun q:ø R=>P.coeff (fun i=>q.1 ⟨i,by have:=i.isLt;omega⟩) r s):=sg.comp fd;have Gt:ž (fun q:ø R=>q.2.2 ⟨R,by omega⟩):=by fun_prop
 have JX:ž (fun q:ø R=>q.2.2 ⟨R+1,by omega⟩):=by fun_prop
 exact hd.mul (((sY r).continuous.comp Gt).mul ((sY s).continuous.comp JX))
lemma iq{R K:ℕ}(P:Ñ R K)(w:Ì R):dN P (ā R w)=P.Ą w:=by
 unfold dN Ñ.Ą ā;apply ė rfl;intro r hr;apply ė rfl;intro s hs;congr 1
 ·apply a8 (fun v=>P.coeff v r s);funext i;have hi:0≤(i:ℤ)-(R:ℤ)+(R:ℤ)∧(i:ℤ)-(R:ℤ)+(R:ℤ)<2*(R:ℤ)+1:=by omega
  simp only[ϐ,wA,bZ hi];apply a8 w.1;apply Fin.ext;simp
 ·rw[sX,sX];have xw:0≤(-1:ℤ)+(R:ℤ)+1∧(-1:ℤ)+(R:ℤ)+1<2*(R:ℤ)+2:=by omega
  have h0:0≤(0:ℤ)+(R:ℤ)+1∧(0:ℤ)+(R:ℤ)+1<2*(R:ℤ)+2:=by omega
  simp only[eM,bZ xw,bZ h0];simp only[è,←yo];congr 1;norm_num;push_cast;ring
def aN(R M K:ℕ)(P:Ñ (R+M) K)(q:ø (R+M)):ℝ:=‖Μ R (fG (á R M) q)-dN P q‖^2
lemma td(R M K:ℕ)(P:Ñ (R+M) K)(q):0≤aN R M K P q:=ϋ _
lemma cL(R M K:ℕ)(P:Ñ (R+M) K):Ç (aN R M K P):=by unfold aN;exact((((fU R).comp (dG (á R M)).measurable).sub (lb P).measurable).norm.pow_const 2)
lemma uj{R K:ℕ}(P:Ñ R K)(q:ø R):‖dN P q‖≤∑w∈P.aA,∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖:=by
 classical
  have aI:‖dN P q‖≤∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff (fun i=>q.1 ⟨i,by have:=i.isLt;omega⟩) r s‖:=by unfold dN;refine(cQ _ _).trans (Ķ fun r _=>?_);refine(cQ _ _).trans (Ķ fun s _=>?_);rw[br,br,Xx,Xx,Jc,Jc,ώ,ώ]
  refine aI.trans ?_;let Jz:Ľ (2*R)→ℕ:=fun i=>q.1 ⟨i,by have:=i.isLt;omega⟩;by_cases hw:Jz∈P.aA;·exact e_ (f:=fun w=>∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖) (fun w _=>Ę fun _ _=>Ę fun _ _=>ĭ _) hw
  ·have hz:∀r s,P.coeff Jz r s=0:=fun r s=>P.coeff_support Jz r s hw;have fL:(∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff (fun i=>q.1 ⟨i,by have:=i.isLt;omega⟩) r s‖)=0:=by simpa only[Jz,hz,q6,s6]
   rw[fL];exact Ę fun _ _=>Ę fun _ _=>Ę fun _ _=>ĭ _
lemma wG(R M K:ℕ)(P:Ñ (R+M) K)(q):aN R M K P q≤(45/8+∑w∈P.aA,∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖)^2:=by
 let C:=∑w∈P.aA,∑r∈î (-(K:ℤ)) (K:ℤ),∑s∈î (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖;have hB:‖Μ R (fG (á R M) q)‖≤45/8:=by simpa[Μ,ϔ]using pC R (bH R (fG (á R M) q))
 have hP:‖dN P q‖≤C:=uj P q;have hn:‖Μ R (fG (á R M) q)-dN P q‖≤45/8+C:=(BH _ _).trans (ο hB hP);exact zk (ĭ _) hn 2
def fR(R M K:ℕ)(P:Ñ (R+M) K)(w:Ì (R+M)):ℝ:=‖(ŕ R (ď (á R M) w):ℂ)-P.Ą w‖^2
lemma jg(R M K:ℕ)(P:Ñ (R+M) K):(fun w=>aN R M K P (ā (R+M) w))=ᵐ[ò (R+M)]fR R M K P:=by let h:=á R M;have HE:=cZ R;rw[←cI h]at HE;have Cs:=(l4 (υ h).aemeasurable (am ((fV R).comp (å R)) gb)).mp HE;filter_upwards[Cs]with w hw;change bH R (ā R (ď h w))=ď h w at hw;simp only[aN,ip,Μ,hw,iq,fR]
lemma ky(R M K:ℕ)(P:Ñ (R+M) K):∫q,aN R M K P q∂â (R+M)=∫w,fR R M K P w∂ò (R+M):=by rw[â,cE (å (R+M)).aemeasurable (cL R M K P).aestronglyMeasurable];exact Ĩ (jg R M K P)
lemma lW(R n j:ℕ){α:ℝ}(š:α∈Â (0:ℝ) 1)(ö:Ð α):ä R α n j∈b3 R:=by
 constructor;·intro i;exact Ċ š ö _
 ·intro i;exact pG α n _
lemma ia(R M K n j:ℕ)(P:Ñ (R+M) K)(hj:R+M+1≤j):∫q,aN R M K P q∂Ĺ (R+M) n j=∫α in Â (0:ℝ) 1,‖(Ĉ α n R j:ℂ)-P.at α n j‖^2:=by rw[Ĺ,cE (å (R+M)).aemeasurable (cL R M K P).aestronglyMeasurable,ų];change(∫w,(aN R M K P∘ā (R+M)) w∂dS (fun α=>ä (R+M) α n j) (volume.restrict (Â (0:ℝ) 1)))=_;rw[cE (Ě (R+M) n j).aemeasurable (((cL R M K P).comp (å (R+M))).aestronglyMeasurable)];apply Ĩ;filter_upwards[đ Õ,Š]with α š ö;simp only[ub];have hs:=lW R n j š ö;have Cs:bH R (ā R (ä R α n j))=ä R α n j:=ce hs;rw[aN,ip,fn (á R M) α n j hj,Μ,Cs,iq,qV R α n j (by omega) š ö,Ñ.ft P α n j hj]
lemma oi(R:ℕ)(i:Ľ (2*R+2))(c:ϥ):â R {q|q.2.2 i=c}=0:=bu R i c
lemma oh(R:ℕ)(i:Ľ (2*R+2)):â R {q|q.2.2 i=0}=0:=oi R i 0
lemma mW(R:ℕ):∀ᵐq∂â R,∀i,q.2.2 i≠0:=by rw[EE];intro i;exact Ž.mp (oh R i)
lemma jn{R:ℕ}{q:ø R}(hq:∀i,q.2.2 i≠0):ŧ (bH R) q:=by
 unfold bH;refine Su.prodMk ((Su.comp continuousAt_snd).prodMk ?_);rw[continuousAt_pi];intro i;have hc:ŧ (fun y:ø R=>y.2.2 i) q:=by fun_prop
 have he:ŧ (fun y:ø R=>ϱ 1 0 (y.2.2 i)) q:=AC (f:=fun y:ø R=>y.2.2 i) (AddCircle.continuousAt_equivIco 1 0 (hq i)) hc;exact AC (f:=fun y:ø R=>ϱ 1 0 (y.2.2 i)) continuousAt_subtype_val he
lemma o2(R:ℕ):∀ᵐq∂â R,ŧ (Μ R) q:=by
 have hB:∀ᵐw∂ò R,ŧ (ŕ R) w:=by simpa only[č,not_not]using Ž.mp (lY R)
 have Ot:∀ᵐq∂â R,ŧ (ŕ R) (bH R q):=by rw[â];apply(l4 (å R).aemeasurable ((pe (ŕ R)).preimage (fV R))).mpr;filter_upwards[cZ R,hB]with w hw tC;simpa only[hw]using tC
 filter_upwards[mW R,Ot]with q P_ tC;unfold Μ;exact eL.continuousAt.comp (tC.comp (jn P_))
lemma og{R' R:ℕ}(h:R≤R'):(â R').map (fG h)=â R:=by rw[â,â,dp (dG h).measurable (å R'),←cI h,dp (å R) (υ h)];congr 1
lemma nH(R M K:ℕ)(P:Ñ (R+M) K):∀ᵐq∂â (R+M),ŧ (aN R M K P) q:=by let h:=á R M;have hB:=o2 R;rw[←og h]at hB;rw[l4 (dG h).aemeasurable (pe (Μ R))]at hB;filter_upwards[hB]with q hq;unfold aN;exact(((hq.comp (dG h).continuousAt).sub (lb P).continuousAt).norm.pow 2)
instance lm(R:ℕ):İ (â R):=by constructor;rw[â,aj (å R).aemeasurable ŭ];simp
instance t0(R n j:ℕ):İ (Ĺ R n j):=by constructor;rw[Ĺ,aj (å R).aemeasurable ŭ];simp only[preimage_univ];rw[ų,aj (Ě R n j).aemeasurable ŭ];simp[Ŷ]
def fT(R:ℕ):ProbabilityMeasure (ø R):=⟨â R,inferInstance⟩
def cJ(R n j:ℕ):ProbabilityMeasure (ø R):=⟨Ĺ R n j,inferInstance⟩
lemma ls{Ω:Type*}[ļ Ω]{μ:æ Ω}{f:Ω→ℂ}(hf:mi f 2 μ):Ü f 2 μ=À (ĝ (∫x,‖f x‖^2∂μ)):=by rw[hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)];congr 2;simp only[mN];rw[show(2:ℝ)⁻¹=(1/2:ℝ)by norm_num,←q1];congr 1;apply Ĩ;filter_upwards[]with x;norm_num
end C4
end
namespace C9
def sm:Prop:=∀ε>0,ë (fun n:ℕ=>(volume.restrict (Â (0:ℝ) 1)).real {α:ℝ|ε≤|(1/Ď n)*∑j∈ω n,(-1:ℝ)^j*(ń α n j-∫β in Â (0:ℝ) 1,ń β n j)|}) ĸ (𝓝 0)
end C9
lemma L9(x:ℝ)(j:ℕ):(Nat.rec (motive:=fun _↦ℕ×ℕ) (1,Ú x 0) (fun i p↦(p.2,Ú x (i+1)*p.2+p.1)) j:ℕ×ℕ)=(ô x j,ô x (j+1)):=by induction j with|zero=>rfl|succ i ih=>simp only[ih];rfl
lemma L8(x:ℝ)(n j:ℕ):ç ((n:ℝ)*∏i∈õ j,È x i)=ù x n j:=by cases j with|zero=>simp[ù]|succ i=>rfl
lemma Jy(x:ℝ)(n j:ℕ):(Nat.rec (motive:=fun _↦ℕ) n (fun i k↦⌊(k:ℝ)*È x i⌋.toNat) j:ℕ)=ż x n j:=by induction j with|zero=>rfl|succ i ih=>simp only[ih];rfl
def Tf:Prop:=∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {α:ℝ|α∈Â (0:ℝ) 1∧v< |Ë (ô α r:ℝ)-ì*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Ë (r+1))^2))
def Xs:Prop:=∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {x:ℝ|x∈Â 0 1∧v< |Ë ((Nat.rec (motive:=fun _↦ℕ×ℕ) (1,Ú x 0) (fun i p↦(p.2,Ú x (i+1)*p.2+p.1)) r:ℕ×ℕ).1:ℝ)-Ż^2/(12*Ë 2)*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Ë (r+1))^2))
lemma zLD:Xs↔Tf:=by unfold Xs Tf ì;simp only[L9]
def OB:Prop:=∀(R M K:ℕ)(P:Ñ (R+M) K),ë (fun n:ℕ=>∫α,(B7.rm P n α)^2∂B7.wI) ĸ (𝓝 0)
def V3:Prop:=∀(R K:ℕ)(c:(Ľ (2*R)→ℕ)→ℤ→ℤ→ℂ),{w|c w≠0}.Finite→(∀w r s,K<r.natAbs+s.natAbs→c w r s=0)→ë (fun n:ℕ↦(∫x in Â (0:ℝ) 1,(∑j∈ω n,(-1)^j*(∑r∈î (-K:ℤ) K,∑s∈î (-K:ℤ) K,c (fun i↦Ú x (j+i-R)) r s*è (r*ç (n*∏i∈õ j,È x i)+s*ç (n*∏i∈õ (j+1),È x i))).re)^2)/Ë n^2) ĸ (𝓝 0)
lemma Tt{R K:ℕ}(P:Ñ R K)(n:ℕ):∫α,(B7.rm P n α)^2∂B7.wI=(∫x in Â (0:ℝ) 1,(∑j∈ω n,(-1)^j*(∑r∈î (-K:ℤ) K,∑s∈î (-K:ℤ) K,P.coeff (fun i↦Ú x (j+i-R)) r s*è (r*ç (n*∏i∈õ j,È x i)+s*ç (n*∏i∈õ (j+1),È x i))).re)^2)/Ë n^2:=by rw[←integral_div];refine Ĩ (Ê fun x=>?_);simp only[L8];change(1/Ď n*_)^2=_/Ď n^2;rw[Dh,kH,inv_pow,V'];rfl
lemma SK(h:V3):OB:=by intro R M K P;simp only[Tt];refine h (R+M) K P.coeff (P.aA.finite_toSet.subset fun w hw=>?_) P.d4;by_contra h1;exact hw (funext fun r=>funext fun s=>P.coeff_support w r s h1)
lemma zB(x:ℝ)(n j:ℕ):ń x n j=ç ((Nat.rec (motive:=fun _↦ℕ) n (fun i k↦⌊(k:ℝ)*È x i⌋.toNat) j:ℕ)*È x j)*(1-ç ((Nat.rec (motive:=fun _↦ℕ) n (fun i k↦⌊(k:ℝ)*È x i⌋.toNat) j:ℕ)*È x j))/(2*È x j)-ç ((Nat.rec (motive:=fun _↦ℕ) n (fun i k↦⌊(k:ℝ)*È x i⌋.toNat) j:ℕ)*È x j)/2-Ú x j*(ç (n*∏i∈õ (j+1),È x i)*(1-ç (n*∏i∈õ (j+1),È x i))/2):=by simp only[Jy];unfold ń CR bL W į Ń;simp only[ua]
def OA:Prop:=∀ε>0,ë (fun n:ℕ↦(volume {x:ℝ|x∈Â 0 1∧ε≤|(∑j∈ω n,(-1)^j*(ń x n j-∫y in Â (0:ℝ) 1,ń y n j))/Ë n|}).toReal) ĸ (𝓝 0)
lemma Tu:OA↔C9.sm:=by
 unfold OA C9.sm;refine forall₂_congr fun ε _=>?_;have h:∀n:ℕ,(volume.restrict (Â (0:ℝ) 1)).real {α:ℝ|ε≤|(1/Ď n)*∑j∈ω n,(-1:ℝ)^j*(ń α n j-∫β in Â (0:ℝ) 1,ń β n j)|}=(volume {x:ℝ|x∈Â 0 1∧ε≤|(∑j∈ω n,(-1)^j*(ń x n j-∫y in Â (0:ℝ) 1,ń y n j))/Ë n|}).toReal:=fun n=>by rw[Ř,Measure.restrict_apply' Õ,eJ];simp only[kH,V'];rfl
 simp only[h]
variable[Fact Tf][Fact OB]
namespace B8
lemma oG:Tf:=XP
lemma w6(δ:ℝ)(ts:0<δ):∃C c:ℝ,0<C∧0<c∧A6.xd C δ c:=rH oG δ ts
end B8
namespace B7
lemma lO{R M K:ℕ}(P:Ñ (R+M) K):ë (fun n:ℕ=>∫α,(rm P n α)^2∂wI) ĸ (𝓝 0):=(XP:OB) R M K P
lemma bQ(R M K:ℕ)(P:Ñ (R+M) K):ë (fun n:ℕ=>Ü (b9 (Ď n) (ω n) (fun j α=>(P.at α n j).re)) 2 (volume.restrict (Â (0:ℝ) 1))) ĸ (𝓝 0):=by exact nG P (lO P)
end B7
section
open scoped ComplexConjugate BoundedContinuousFunction
namespace A3
lemma bQ(R M K:ℕ)(P:Ñ (R+M) K):ë (fun n:ℕ=>Ü (ı (Ď n) (ω n) (fun j α=>(P.at α n j).re)) 2 (volume.restrict (Â (0:ℝ) 1))) ĸ (𝓝 0):=by exact B7.bQ R M K P
variable{R:ℕ}
end A3
end
set_option maxHeartbeats 1600000 in lemma u9(R:ℕ):∃C c:ℝ,0<C∧0<c∧∀ᶠn:ℕ in ĸ,∀j∈ω n,∀w:Ľ (2*R)→ℕ,∀r s:ℤ,(r,s)≠(0,0)→‖∫α in Â (0:ℝ) 1,A1.aT R w r s α n j‖≤C*(Real.exp (-c*ĝ (Ď n))+Real.exp (-c*ĉ n)):=by
 classical
  obtain⟨O8,Oz,hC20,U8,Sl⟩:=B8.w6 1 ab;obtain⟨C3,c3,hc3,hAC⟩:=mU;set O7:ℝ:=max C3 0;have Sh:(0:ℝ)≤O7:=du _ _;have Op:C3≤O7:=cR _ _;set c:ℝ:=min 1 (min Oz (200*c3));have Ro:0<c:=V_ ab (V_ U8 (by linarith));have U9:c≤1:=sT _ _;have W8:c≤Oz:=û (qX _ _) (sT _ _);have ZD:c≤200*c3:=û (qX _ _) (qX _ _);set C:ℝ:=max 1 (max (3*O8) (2*O7+28));have hC1:(1:ℝ)≤C:=cR _ _;have hC0:0<C:=by linarith
  have hCA:3*O8≤C:=û (cR _ _) (du _ _);have hCB:2*O7+28≤C:=û (du _ _) (du _ _);refine⟨C,c,hC0,Ro,?_⟩;filter_upwards[Sl,(A6.d2.const_mul_atTop (by norm_num:(0:ℝ)<60)).eventually_ge_atTop ((R:ℝ)+1),A6.d2.eventually_ge_atTop (max 1 ((R:ℝ)/200)),qg 1]with n IX VC VB Kc;intro j QI w r s Gu;set H:ℝ:=ĉ n;have hH1:(1:ℝ)≤H:=û (cR _ _) VB;have Xh:(0:ℝ)≤H:=by linarith
  have hHR:(R:ℝ)/200≤H:=û (du _ _) VB;have UH:200*H≤(j:ℝ):=((Ŗ.1 QI).2).1;have CE:R≤j:=by
   have:(R:ℝ)≤(j:ℝ):=by linarith
   exact_mod_cast this
  have E0:1≤j:=by
   have:(1:ℝ)≤(j:ℝ):=by linarith
   exact_mod_cast this
  have o_:(0:ℝ)<Real.exp (-H):=Β _;have vY:Real.exp (-H)<1/2:=by
   have h1:Real.exp (-H)≤Real.exp (-1:ℝ):=fe.2 (by linarith);have he:(2:ℝ)<Real.exp 1:=by linarith[Real.exp_one_gt_d9]
   have hp':(0:ℝ)<Real.exp (-1:ℝ):=Β _;have hid:Real.exp (-1:ℝ)*Real.exp 1=1:=by rw[←oX];norm_num
   nlinarith
  have Vi:=hAC r s Gu j E0 (Real.exp (-H)) o_ vY;have Q9:j+R<(A2.eD n j).toNat:=A8.lP QI VC;have v6:=C7.pI Kc QI E0 CE w Q9 (C₀:=O8) (c₀:=Oz) IX (Cac:=C3*(Real.exp (-H)+Real.exp (-c3*(j:ℝ)))) Vi;refine û v6 ?_;have hLsq:(0:ℝ)≤ĝ (Ď n):=Jp _;have e1:Real.exp (-Oz*ĝ (Ď n))≤Real.exp (-c*ĝ (Ď n)):=fe.2 (by nlinarith);have e2:Real.exp (-H)≤Real.exp (-c*H):=fe.2 (by nlinarith);have e3:Real.exp (-c3*(j:ℝ))≤Real.exp (-c*H):=by refine fe.2 ?_;nlinarith
  have Un:(0:ℝ)<Real.exp (-H):=Β _;have WO:(0:ℝ)<Real.exp (-c3*(j:ℝ)):=Β _;have hp3:(0:ℝ)<Real.exp (-c*H):=Β _;have hp4:(0:ℝ)<Real.exp (-Oz*ĝ (Ď n)):=Β _;have hp5:(0:ℝ)<Real.exp (-c*ĝ (Ď n)):=Β _;have VX:C3*(Real.exp (-H)+Real.exp (-c3*(j:ℝ)))≤2*O7*Real.exp (-c*H):=by have ha:=ę Op (by linarith:0≤Real.exp (-H)+Real.exp (-c3*(j:ℝ)));have hb:=Î (by linarith[e2,e3]:Real.exp (-H)+Real.exp (-c3*(j:ℝ))≤2*Real.exp (-c*H)) Sh;linarith
  have Ow:3*(O8*Real.exp (-Oz*ĝ (Ď n)))≤C*Real.exp (-c*ĝ (Ď n)):=by
   have h1:3*(O8*Real.exp (-Oz*ĝ (Ď n)))≤3*(O8*Real.exp (-c*ĝ (Ď n))):=by nlinarith
   nlinarith
  have Oq:2*O7*Real.exp (-c*H)+28*Real.exp (-H)≤C*Real.exp (-c*H):=by nlinarith
  nlinarith[Ow,Oq,VX]
lemma zK(R:ℕ)(ε:ℝ)(d5:0<ε):∀ᶠn:ℕ in ĸ,∀j∈ω n,∀w:Ľ (2*R)→ℕ,∀r s:ℤ,‖(∫α in Â (0:ℝ) 1,A1.aT R w r s α n j)-A1.aG R w r s‖<ε:=by
 obtain⟨C,c,hC,hc,Hs⟩:=u9 R;have UT:=sx (C:=C) hc;have FU:∀ᶠn:ℕ in ĸ,C*(Real.exp (-c*ĝ (Ď n))+Real.exp (-c*ĉ n))<ε:=su d5 UT;have Hm:ë (fun M:ℕ=>(527/540:ℝ)^M*Ë 2*2) ĸ (𝓝 0):=by simpa[gT,Gc,ng]using((xH (by norm_num:(0:ℝ)≤527/540) (by norm_num:(527/540:ℝ)<1)).const_mul (Ë 2*2))
 have FO:∀ᶠM:ℕ in ĸ,(527/540:ℝ)^M*Ë 2*2<ε:=su d5 Hm;obtain⟨M,hM⟩:=FO.exists;filter_upwards[Hs,FU,A6.d2.eventually_ge_atTop (((R+M:ℕ):ℝ)/200)]with n hn Q5 VB;intro j hj w r s;have UH:200*ĉ n≤(j:ℝ):=((Ŗ.1 hj).2).1;have CE:R≤j:=by
  have:((R:ℕ):ℝ)≤(j:ℝ):=by
   have Z7:(((R+M:ℕ):ℝ))≤(j:ℝ):=by nlinarith
   exact û (by exact_mod_cast á R M) Z7
  exact_mod_cast this
 by_cases Gu:(r,s)=(0,0)
 ·have hr:r=0:=by simpa using a8 fj Gu
  have hs:s=0:=by simpa using a8 Fp Gu
  subst r;subst s;have Z6:R+M≤j:=by
   have:(((R+M:ℕ):ℝ))≤(j:ℝ):=by nlinarith
   exact_mod_cast this
  refine ł (xP CE w) ?_;have MW:(527/540:ℝ)^(j-R)≤(527/540:ℝ)^M:=pc (by norm_num) (by norm_num) (by omega);have mE:0≤Ë 2:=dw (by norm_num);have J9:=ę MW mE;exact ł (ę J9 (by norm_num)) hM
 ·rw[C1.ro R w Gu,c8];exact ł (hn j hj w r s Gu) Q5
lemma sw{R K:ℕ}(U:Ñ R K)(ε:ℝ)(d5:0<ε):∀ᶠn:ℕ in ĸ,∀j∈ω n,‖(∫α in Â (0:ℝ) 1,U.at α n j)-U.aF‖<ε:=by
 classical
  let A:ℝ:=∑t∈A1.ri U,‖U.coeff t.1 t.2.1 t.2.2‖;have F5:0≤A:=Ę fun _ _=>ĭ _;have Ai:0<ε/(A+1):=qZ d5 (by linarith);filter_upwards[zK R (ε/(A+1)) Ai]with n hn;intro j hj;have ZN:(fun α=>U.at α n j)=fun α=>∑t∈A1.ri U,U.coeff t.1 t.2.1 t.2.2*A1.aT R t.1 t.2.1 t.2.2 α n j:=by funext α;exact A1.F' U α n j
  rw[ZN,A1.o1];rw[yl _ fun t _=>(uw R t.1 t.2.1 t.2.2 n j).const_mul _];simp_rw[Ĝ];rw[←aX];calc‖∑t∈A1.ri U,(U.coeff t.1 t.2.1 t.2.2*(∫α in Â (0:ℝ) 1,A1.aT R t.1 t.2.1 t.2.2 α n j)-U.coeff t.1 t.2.1 t.2.2*A1.aG R t.1 t.2.1 t.2.2)‖≤∑t∈A1.ri U,‖U.coeff t.1 t.2.1 t.2.2‖*(ε/(A+1)):=by refine û (cQ _ _) ?_;refine Ķ fun t ht=>?_;rw[←Dg,br];exact Î (ka (hn j hj t.1 t.2.1 t.2.2)) (ĭ _)
  _=A*(ε/(A+1)):=by dsimp[A];rw[c5]
  _<ε:=by
   have dB:0<A+1:=by linarith
   rw[mul_div];exact(ϖ dB).2 (by nlinarith[F5,d5])
namespace A3
open scoped BoundedContinuousFunction
open A7
lemma w8(R:ℕ):i2 R:=rK R wS (fun U ε d5↦sw U ε d5)
lemma lf(R:ℕ)(f:ø R→ᵇℂ):∀ε>0,∀ᶠn:ℕ in ĸ,∀j∈ω n,‖(∫α in Â (0:ℝ) 1,f (ľ R α n j))-∫q,f q∂â R‖<ε:=iE R f (w8 R)
end A3
section
open Metric
open scoped BoundedContinuousFunction
namespace C4
open A3
lemma fg(R:ℕ)(g:ø R→ᵇℝ):∀ε>0,∀ᶠn:ℕ in ĸ,∀j∈ω n,|(∫q,g q∂Ĺ R n j)-∫q,g q∂â R|<ε:=by
 intro ε d5;let gc:ø R→ᵇℂ:=Da (fun q↦(g q:ℂ)) (eL.comp g.continuous) ‖g‖ (fun q↦by simpa[ϔ]using g.norm_coe_le_norm q);have qI:=A3.lf R gc ε d5;filter_upwards[qI]with n hn;intro j hj;have Io:(∫q,g q∂Ĺ R n j)=∫α in Â (0:ℝ) 1,g (ľ R α n j):=by rw[Ĺ,ų,dp (å R) (Ě R n j),cE ((å R).comp (Ě R n j)).aemeasurable g.continuous.measurable.aestronglyMeasurable];rfl
 have hc:=hn j hj;have Rx:(∫α in Â (0:ℝ) 1,gc (ľ R α n j))=Jb (∫α in Â (0:ℝ) 1,g (ľ R α n j)):=by change(∫α in Â (0:ℝ) 1,((g (ľ R α n j):ℝ):ℂ))=_;exact mg
 have MM:(∫q,gc q∂â R)=Jb (∫q,g q∂â R):=by change(∫q,((g q:ℝ):ℂ)∂â R)=_;exact mg
 rw[Rx,MM,←oW,ϔ,í]at hc;simpa only[Io]using hc
lemma kQ:C8.e5:=by
 intro R M K P ra ts v4;let R':=R+M;let μ:ProbabilityMeasure (ø R'):=fT R';let r8:ℕ→ℕ→ProbabilityMeasure (ø R'):=fun n j↦cJ R' n j;have qI:∀g:ø R'→ᵇℝ,∀ε>0,∀ᶠn in ĸ,∀j∈(ω n:ū ℕ),|(∫q,g q∂(r8 n j:æ (ø R')))-∫q,g q∂(μ:æ (ø R'))|<ε:=by intro g ε d5;simpa only[r8,μ,cJ,fT,uL,ew]using fg R' g ε d5
 have Ql:=ProbabilityMeasure.iD μ r8 (fun n↦(ω n:ū ℕ)) qI (cL R M K P) (nH R M K P) (fun q↦td R M K P q) (fun q↦wG R M K P q);let F:Ì R'→ℂ:=fun w↦((ŕ R (ď (á R M) w):ℂ)-P.Ą w);have On:Ç F:=(jf.comp ((gK R).comp (υ (á R M)))).sub (lI P);have R6:mi F 2 (ò R'):=by refine⟨On.aestronglyMeasurable,?_⟩;rw[v4];exact cr
 have xu:ĝ (∫w,‖F w‖^2∂ò R')=ra:=by have xz:=(ls R6).symm.trans v4;have Qd:=a8 ENNReal.toReal xz;simpa[Ņ (Jp _),Ņ ts]using Qd
 have Cu:0≤∫w,‖F w‖^2∂ò R':=CW fun _↦ϋ _;have hint:∫w,‖F w‖^2∂ò R'=ra^2:=by
  calc(∫w,‖F w‖^2∂ò R')=(ĝ (∫w,‖F w‖^2∂ò R'))^2:=(Ph Cu).symm
  _=ra^2:=by rw[xu]
 intro η Ai;have hp:=Ql η Ai;filter_upwards[hp,A3.ϵ R']with n hn uR;intro j hj;have Us:=hn j hj;rw[show(r8 n j:æ (ø R'))=Ĺ R' n j by rfl,show(μ:æ (ø R'))=â R' by rfl,ia R M K n j P (uR j hj),ky R M K P]at Us;simpa only[fR,F,R',hint]using Us
lemma o3(R:ℕ):B1.eG R:=by
 let μ:ProbabilityMeasure (ø R):=fT R;let r8:ℕ→ℕ→ProbabilityMeasure (ø R):=fun n j↦cJ R n j;have qI:∀g:ø R→ᵇℝ,∀ε>0,∀ᶠn in ĸ,∀j∈(ω n:ū ℕ),|(∫q,g q∂(r8 n j:æ (ø R)))-∫q,g q∂(μ:æ (ø R))|<ε:=by intro g ε d5;simpa only[r8,μ,cJ,fT,uL,ew]using fg R g ε d5
 have tA:=ProbabilityMeasure.jp μ r8 (fun n↦(ω n:ū ℕ)) qI (iQ R);intro ε d5;have NG:=tA ε d5;filter_upwards[NG]with n hn;intro j hj;have hm:=hn j hj;have KE:(Ĺ R n j).real (ς R)=(volume.restrict (Â (0:ℝ) 1)).real ((fun α↦ä R α n j)⁻¹' B1.ġ R):=by rw[Measure.real,h_,fo,ų,Ħ (Ě R n j) (B1.Ε R)];rfl
 have tx:(â R).real (ς R)=(ò R).real (B1.ġ R):=by rw[Measure.real,ku,fo];rfl
 change|(Ĺ R n j).real (ς R)-(â R).real (ς R)|<ε at hm;rw[KE,tx]at hm;rw[B1.ez,show(∫w,B1.Χ R w∂ò R)=(((ò R).real (B1.ġ R):ℝ):ℂ)by have hi:=ű (μ:=ò R) (1:ℂ) (B1.Ε R);simpa[B1.Χ]using hi,←oW,ϔ,í];exact hm
end C4
end
namespace A3
lemma pb:∀ε>0,∃R:ℕ,∀ᶠn:ℕ in ĸ,∀j∈ω n,Ü (fun α=>ń α n j-Ĉ α n R j) 2 (volume.restrict (Â (0:ℝ) 1))≤À ε:=B1.dk C4.o3
lemma uf(R:ℕ):∀ε>0,∃M K:ℕ,∃P:Ñ (R+M) K,(∀w:Ì (R+M),(P.Ą w).im=0)∧∀ᶠn:ℕ in ĸ,∀j∈ω n,Ü (fun α=>Ĉ α n R j-(P.at α n j).re) 2 (volume.restrict (Â (0:ℝ) 1))≤À ε:=C8.eS C4.kQ R
end A3
namespace D3
open A3
lemma lw:∀ε>0,∃R:ℕ,∀ᶠn:ℕ in ĸ,∀j∈ω n,Ü (fun α=>ń α n j-Ĉ α n R j) 2 (volume.restrict (Â (0:ℝ) 1))≤À ε:=A3.pb
lemma o0(R:ℕ):∀ε>0,∃M K:ℕ,∃P:Ñ (R+M) K,(∀w:Ì (R+M),(P.Ą w).im=0)∧∀ᶠn:ℕ in ĸ,∀j∈ω n,Ü (fun α=>Ĉ α n R j-(P.at α n j).re) 2 (volume.restrict (Â (0:ℝ) 1))≤À ε:=A3.uf R
lemma kS:∀η:ℝ,0<η→∀ᶠn:ℕ in ĸ,Ü (ı (Ď n) (ω n) (fun j α=>ń α n j)) 2 (volume.restrict (Â (0:ℝ) 1))≤À η:=by
 intro η Ai;have hlp:0<1/ì:=BG.mpr kX;obtain⟨A,IV,hA⟩:∃A:ℝ,0<A∧(1:ℝ)/ì+1=A:=⟨1/ì+1,by linarith,rfl⟩;set b:ℝ:=η/(3*(2*A))with Lz;have xB:0<b:=by rw[Lz];apply qZ Ai;linarith
 obtain⟨R,hR⟩:=lw b xB;obtain⟨M,K,P,Xr,hP⟩:=o0 R b xB;have T1:∀ᶠn:ℕ in ĸ,Ü (ı (Ď n) (ω n) (fun j α=>(P.at α n j).re)) 2 (volume.restrict (Â (0:ℝ) 1))≤À (η/3):=ENNReal.tendsto_nhds_zero.mp (A3.bQ R M K P) (À (η/3)) (by simp[eh];linarith);filter_upwards[hR,hP,T1,qg 3]with n h1 h2 h3 WS;set μ:æ ℝ:=volume.restrict (Â (0:ℝ) 1)with Jd;set L:ℝ:=Ď n with hL;have ID:0<L:=Ł K1 (A3.vR WS);have RV:1≤L:=A3.vR WS;set s:aK ℕ:=ω n with hs;set ZB:ℕ→ℝ→ℝ:=fun j α=>ń α n j with hZB;set ZT:ℕ→ℝ→ℝ:=fun j α=>Ĉ α n R j with hZT;set ZP:ℕ→ℝ→ℝ:=fun j α=>(P.at α n j).re with hZP;set D1:ℕ→ℝ→ℝ:=fun j α=>ZB j α-ZT j α with hD1;set D2:ℕ→ℝ→ℝ:=fun j α=>ZT j α-ZP j α with VR;have Aq:(2/L)*s.card*b≤η/3:=by
  have hc:=A3.zZ n;rw[←hs,←hL]at hc;have Xe:1/L≤1:=by rw[rT ID];exact RV
  have aI:(1/L)*(s.card:ℝ)≤A:=by
   have zR:(1/L)*(s.card:ℝ)≤(1/L)*(L/ì+1):=by apply Î hc;positivity
   have A_:(1/L)*(L/ì+1)=1/ì+1/L:=by field_simp
   rw[A_]at zR;rw[←hA];linarith
  have xz:(2/L)*(s.card:ℝ)*b=2*((1/L)*(s.card:ℝ))*b:=by ring
  rw[xz];have hbb:2*((1/L)*(s.card:ℝ))*b≤2*A*b:=by apply ę _ xB.le;linarith
  have nX:2*A*b=η/3:=by rw[Lz];field_simp
  linarith
 have Lk:∀j∈s,mi (ZB j) 2 μ:=fun j _=>A3.qw n j;have Qw:∀j∈s,mi (ZT j) 2 μ:=fun j _=>A3.lH R n j;have SY:∀j∈s,mi (ZP j) 2 μ:=fun j _=>A3.tk P n j;have Y8:∀j∈s,Ĕ (ZB j) μ:=fun j hj=>(Lk j hj).integrable (by norm_num);have WY:∀j∈s,Ĕ (ZT j) μ:=fun j hj=>(Qw j hj).integrable (by norm_num);have Y7:∀j∈s,Ĕ (ZP j) μ:=fun j hj=>(SY j hj).integrable (by norm_num);have wa:Ü (ı L s D1) 2 μ≤À (η/3):=by refine û (A3.k9 ID xB.le (fun j hj=>(Lk j hj).sub (Qw j hj)) (fun j hj=>h1 j hj)) ?_;exact ģ Aq
 have Jl:Ü (ı L s D2) 2 μ≤À (η/3):=by refine û (A3.k9 ID xB.le (fun j hj=>(Qw j hj).sub (SY j hj)) (fun j hj=>h2 j hj)) ?_;exact ģ Aq
 have NL:ı L s ZB=fun α=>(ı L s D1 α+ı L s D2 α)+ı L s ZP α:=by funext α;have e1:=A3.si (L:=L) (s:=s) Y8 WY α;have e2:=A3.si (L:=L) (s:=s) WY Y7 α;rw[←hD1]at e1;rw[←VR]at e2;linarith
 have xw:ð (ı L s D1) μ:=A3.ax (fun j hj=>((Lk j hj).sub (Qw j hj)).aestronglyMeasurable);have zS:ð (ı L s D2) μ:=A3.ax (fun j hj=>((Qw j hj).sub (SY j hj)).aestronglyMeasurable);have YU:ð (ı L s ZP) μ:=A3.ax (fun j hj=>(SY j hj).aestronglyMeasurable);rw[NL];have G3:Ü (fun α=>(ı L s D1 α+ı L s D2 α)+ı L s ZP α) 2 μ≤Ü (fun α=>ı L s D1 α+ı L s D2 α) 2 μ+Ü (ı L s ZP) 2 μ:=dJ (xw.add zS) YU (by norm_num);have PV:Ü (fun α=>ı L s D1 α+ı L s D2 α) 2 μ≤Ü (ı L s D1) 2 μ+Ü (ı L s D2) 2 μ:=dJ xw zS (by norm_num);calc Ü (fun α=>(ı L s D1 α+ı L s D2 α)+ı L s ZP α) 2 μ≤(Ü (ı L s D1) 2 μ+Ü (ı L s D2) 2 μ)+Ü (ı L s ZP) 2 μ:=û G3 (by gcongr)
 _≤(À (η/3)+À (η/3))+À (η/3):=by gcongr
 _=À η:=by rw[←ρ (by linarith) (by linarith),←ρ (by linarith) (by linarith)];congr 1;ring
lemma Ν:∀ε>0,ë (fun n:ℕ=>(volume.restrict (Â (0:ℝ) 1)).real {α:ℝ|ε≤|(1/Ď n)*∑j∈ω n,(-1:ℝ)^j*(ń α n j-∫β in Â (0:ℝ) 1,ń β n j)|}) ĸ (𝓝 0):=by intro ε d5;exact A3.nF (f:=fun n=>ı (Ď n) (ω n) (fun j α=>ń α n j)) (fun n=>A3.ax (fun j _=>(A3.qw n j).aestronglyMeasurable)) kS d5
end D3
namespace A3
lemma Ν:∀ε>0,ë (fun n:ℕ=>(volume.restrict (Â (0:ℝ) 1)).real {α:ℝ|ε≤|(1/Ď n)*∑j∈ω n,(-1:ℝ)^j*(ń α n j-∫β in Â (0:ℝ) 1,ń β n j)|}) ĸ (𝓝 0):=D3.Ν
end A3
lemma Ν:∀ε>0,ë (fun n:ℕ=>(volume.restrict (Â (0:ℝ) 1)).real {α:ℝ|ε≤|(1/Ď n)*∑j∈ω n,(-1:ℝ)^j*(ń α n j-∫β in Â (0:ℝ) 1,ń β n j)|}) ĸ (𝓝 0):=A3.Ν
lemma z4:OA:=Tu.2 A3.Ν
end D4
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R3.H4 := by
  intro h i
  haveI : Fact D4.Tf := ⟨D4.zLD.1 h⟩
  haveI : Fact D4.OB := ⟨D4.SK i⟩
  have e := D4.z4
  unfold D4.OA at e
  simp only [D4.zB] at e
  exact e
