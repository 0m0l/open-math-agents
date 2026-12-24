import OMAReductions.R_Erdos1002_erdos_1002_R3
import Mathlib
-- Problem: Erdős Problem 1002, step R3.H3
-- Credit: @gearashi
-- Source: https://github.com/ronut01/erdos1002-lean/tree/60c60f2af44d6d57f8ec80889ae834064e0c7b72
-- Source: https://github.com/ShouqiaoW/erdos/tree/d28713ac8245ca86a686b8c67370a8d19d81b242
/-!
# The main term converges to the Cauchy law

A port of a part of the public Lean development erdos1002-lean, which formalizes Sangyoon Kwon's proof (first source, Apache
License 2.0). It includes files by Shouqiao Wang (second source, MIT License, notice below).
Outline. Terms above a level ε: the factorization, applied to approximations of the marks by functions with finitely many
frequencies, shows that large terms at different indices are nearly independent and that their sizes have the intensity
1/(2π²x²). So the factorial expansion of the characteristic function of their sum converges to that of a compound Poisson
law, and this law tends to the Cauchy law as ε → 0. Terms below ε: after centering their sum has a variance of order ε, by
the same factorization and a transfer of the tails. The large deviation bound handles the ends of the range.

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
open BoundedContinuousFunction renaming innerProbChar→y'
open Classical renaming em→Vo,propDecidable→Vn
open Complex renaming I→ð,continuous_exp→yx,continuous_ofReal→bN,exp_add→qR,exp_eq_exp_ℂ→yw,exp_int_mul_two_pi_mul_I→uG,exp_mul_I→uF,measurable_ofReal→dp,norm_exp_ofReal_mul_I→cg,norm_exp→BL,norm_real→ξ,ofReal_cos→tF,ofReal_div→z7,ofReal_exp→z6,ofReal_one→z5,ofReal_sin→tE,ofReal_sub→tD,real_smul→bx
open Continuous renaming intervalIntegrable→uE
open ContinuousAt renaming continuousWithinAt→Ob
open ContinuousOn renaming div→jG,intervalIntegrable_of_Icc→Oa,intervalIntegrable→jl
open DFunLike renaming coe_injective→Wi
open ENNReal renaming inv_mul_cancel→yv,measurable_ofReal→xn,ofReal_add→tC,ofReal_le_ofReal→ų,ofReal_lt_top→kG,ofReal_mul→ab,ofReal_ne_top→ļ,ofReal_pos→z4,ofReal_toReal→ rp,ofReal_zero→sP,ofReal→É,toReal_add→iU,toReal_mono→Ĥ,toReal_nonneg→ ro,toReal_ofReal→Ž,toReal_zero→ g4
open Fact renaming out→AH
open Filter renaming Tendsto→Ç,atTop→ì,eventually_atTop→ay,eventually_ge_atTop→ϵ,eventually_gt_atTop→Ho,tendsto_atTop_add_const_left→iB,tendsto_congr'→Q2,tendsto_id→JN
open Filter.Eventually renaming of_forall→Ê
open Filter.Tendsto renaming const_div_atTop→Kp,const_mul_atTop→ŕ,const_mul→Ko,div_atTop→mz,eventually_const_lt→Kn,eventually_le_const→Km,eventually_lt_const→Kl
open Fin renaming forall_fin_one→vk
open Finset renaming Icc→Ī,Ico→e9,abs_prod→v',abs_sum_le_sum_abs→dw,card_biUnion_le→yF,card_erase_of_mem→a0,card_image_le→lE,card_le_card_of_injOn→ah,card_le_card→ύ,card_le_mul_card_image_of_maps_to→ rA,card_powersetCard→pa,card_product→mY,card_range→Ĉ,card_singleton→ rz,card_union_le→bk,card_univ→Ő,coe_filter→BK,coe_image→BR,coe_univ→Et,erase_insert→ g8,filter_subset→bj,insert_erase→z2,inter_eq_right→ ry,le_sup→x3,measurable_prod→e8,measurable_sum→kZ,mem_Icc→bD,mem_Ico→xm,mem_biUnion→jk,mem_coe→sj,mem_filter→ê,mem_image→ζ,mem_insert_of_mem→iA,mem_insert_self→yE,mem_of_mem_erase→eo,mem_of_mem_filter→d2,mem_powersetCard→Ē,mem_product→a8,mem_range→à,mem_sdiff→ϑ,mem_sigma→p6,mem_union_left→f0,mem_union_right→e7,mem_union→bi,mem_univ→Ŏ,mul_prod_erase→di,mul_sum→ĸ,ne_of_mem_erase→ϔ,not_subset→BJ,powersetCard→í,prod_add→Es,prod_congr→ϓ,prod_const→Į,prod_empty→uL,prod_eq_one→AG,prod_eq_zero→en,prod_image→kd,prod_insert→ji,prod_le_prod→aR,prod_mul_distrib→ct,prod_nonneg→χ,prod_range_one→ rx,prod_range_succ→bC,prod_univ_sum→lD,range→À,sdiff_subset→ g7,single_le_sum→zl,subset_univ→nP,sum_add_distrib→Ŕ,sum_coe_sort→mX,sum_comm→iT,sum_congr→Û,sum_const→ą,sum_div→EM,sum_eq_zero→e0,sum_filter→ o',sum_image→BQ,sum_ite_eq'→AF,sum_ite_mem→tL,sum_le_card_nsmul→d1,sum_le_sum_of_subset_of_nonneg→ş,sum_le_sum→æ,sum_mul_sum→jh,sum_mul→ gs,sum_nonneg→ŭ,sum_product→AE,sum_range_sub→zk,sum_range_succ→ rv,sum_sdiff→p5,sum_sigma'→BI,sum_sub_distrib→ad,sum_subset→aS,univ→Ď
open Fintype renaming card_fin→ŋ,card_fun→BH,card_piFinset→kF,card→as,mem_piFinset→cf,piFinset_univ→ rn,piFinset→cS,sum_equiv→AD
open Function renaming Injective→bS,Periodic→fJ,comp_apply→bw,comp_def→tK,comp→Wh,extend_apply'→Wf,extend→Wg,iterate_succ_apply'→Wd,iterate_succ_apply→We,leftLim→AC,update_of_ne→fu,update→iw
open Homeomorph renaming neg→SE
open Int renaming card_Icc→Nt,cast_natCast→mb,floor_le→z1,floor_nonneg→ rm,fract_eq_self→kY,fract_fract→Hn,fract_lt_one→ce,fract_nonneg→cc,fract→ar,le_floor→n',toNat_of_nonneg→eC,toNat→SD
open Irrational renaming inv→SC,sub_intCast→SB
open IsConnected renaming Ioo_csInf_csSup_subset→Q1
open Isometry renaming of_dist_eq→Wc
open Measurable renaming indicator→qQ,ite→my
open MeasurableSet renaming biInter→jg,iInter→kb,singleton→vx,univ→xK
open MeasureTheory renaming IntegrableOn→é,Integrable→ö,IsFiniteMeasure→ o9,IsProbabilityMeasure→ĥ,IsTightMeasureSet→xJ,LevyProkhorov→BG,Measure→õ,ProbabilityMeasure→ï,abs_integral_le_integral_abs→ o8,ae_iff→Q0,ae_of_all→k7,ae_restrict_iff'→No,ae_restrict_mem→Ź,charFun_apply_real→ gr,charFun→Ŵ,integrable_const→Ł,integrable_finset_sum→ϰ,integral_Ioc_eq_integral_Ioo→bh,integral_add→ϡ,integral_congr_ae→Ĺ,integral_const_mul→Î,integral_const→QZ,integral_div→Ρ,integral_eq_zero_of_ae→Er,integral_finset_sum→ī,integral_indicator_const→ku,integral_indicator→bg,integral_inter_add_diff→p4,integral_mono→aQ,integral_mul_const→xb,integral_nonneg→ o7,integral_smul_measure→EH,integral_sub→ø,integral_zero→BF,isTightMeasureSet_iff_exists_isCompact_measure_compl_le→ oz,isTightMeasureSet_singleton→zj,lintegral_congr_ae→JM,lintegral_indicator→vZ,lintegral_mono_ae→ ru,lintegral_prod→QY,lintegral_zero_measure→Ep,measureReal_def→Ϸ,measureReal_mono→nG,measureReal_nonneg→ĭ,measureReal_union_le→n9,measure_empty→SA,measure_eq_zero_iff_ae_notMem→n8,measure_iUnion→z0,measure_mono_null→cV,measure_mono→ć,measure_ne_top→iR,measure_union_le→fI,measure_union→Sz,memLp_one_iff_integrable→sf,norm_integral_le_integral_norm→cr,norm_integral_le_of_norm_le_const→bK,norm_integral_le_of_norm_le→dn,norm_setIntegral_le_of_norm_le_const→dh,ofReal_integral_eq_lintegral_ofReal→af,setIntegral_congr_fun→Ζ,setIntegral_const→č,setIntegral_indicator→Ľ,setIntegral_mono_on→ϒ,setIntegral_nonneg→xa,setLIntegral_congr_fun→ma,setLIntegral_const→w_,withDensity_apply→Ĩ,withDensity_indicator_one→Nm,withDensity_indicator→Nn,withDensity_mul→Nl
open MeasureTheory.Integrable renaming const_mul→ax,mono'→Ū
open MeasureTheory.IntegrableOn renaming mono_set→N_
open MeasureTheory.LevyProkhorov renaming continuous_ofMeasure_probabilityMeasure→Ns,continuous_toMeasure_probabilityMeasure→Nr,dist_probabilityMeasure_def→Nq,ofMeasure→nI,toMeasure→Np
open MeasureTheory.Measure renaming dirac→xI,ext_of_Iic→nH,integrableOn_of_bounded→ę,integral_comp_mul_left→vj,isProbabilityMeasure_map→aq,map_apply→cl,measure_inter_eq_of_ae→vi,prod_restrict→yD,restrict_apply'→Ś,restrict_apply_univ→ϝ,restrict_apply→Ŋ,restrict_empty→yu,restrict_restrict→n_,restrict_univ→yC,smul_apply→iS
open MeasureTheory.MemLp renaming of_bound→sO
open MeasureTheory.ProbabilityMeasure renaming tendsto_iff_forall_integral_rclike_tendsto→EL,tendsto_measure_of_null_frontier_of_tendsto'→EK,toMeasure_injective→EJ
open MeasureTheory.StronglyMeasurable renaming of_discrete→EI
open Metric renaming cthickening→Δ,infEDist→v_,isClosed_cthickening→f5,mem_cthickening_iff→xl,mem_cthickening_of_dist_le→uD,self_subset_cthickening→vw,tendsto_atTop→dM,tendsto_nhds→s1,thickening→ o6
open Nat renaming add_le_add→JL,add_sub_cancel→ka,card_Icc→zY,card_Ico→Nk,cast_add→fH,cast_le→au,cast_ne_zero→Gg,cast_nonneg→Ĕ,cast_ofNat→JK,cast_one→iv,cast_sub→n7,cast_zero→qE,ceil_lt_add_one→Ϭ,choose_le_pow_div→sN,eq_zero_or_pos→aK,factorial_pos→kX,factorial→Ń,fib_add_two→Hm,fib_pos→N9,fib→Υ,floor_le→aN,floor_natCast→EG,le_add_left→si,le_ceil→bR,le_floor→vY,le_succ→N8,lt_floor_add_one→Ϛ,lt_succ_of_le→EF,lt_succ_self→w8,not_even_iff_odd→BE,not_le→Eo,not_lt→En,sInf_le→xk,sInf_mem→zX,succ_pos→zW,succ_pred_eq_of_pos→ rl
open NormedAddGroup renaming tendsto_nhds_zero→Kk
open NormedSpace renaming expSeries_div_hasSum_exp→QW,expSeries_div_summable→QV,exp_eq_tsum_div→QU
open PMF renaming integral_eq_tsum→BD,toMeasure_apply_singleton→xj
open Pi renaming add_apply→N7,sub_apply→N6
open ProbabilityTheory renaming poissonMeasure→zV,poissonPMFReal_nonneg→EE,poissonPMFReal→b2,poissonPMF→qD
open Prod renaming fst→mx,snd→Hl
open Real renaming abs_cos_le_one→nF,abs_sin_le_one→nE,arctan_tan→xi,arctan→bQ,continuous_exp→BC,cos_le_one→xh,cos_neg→vv,cos→Ę,dist_eq→ci,exp_add→Kj,exp_le_exp→jE,exp_log→vu,exp_lt_exp→xg,exp_one_lt_d9→uK,exp_pos→cU,fourier_real_eq_integral_exp_smul→ gM,log_div→zi,log_exp→Ki,log_inv→Kh,log_le_log→Gf,log_le_sub_one_of_pos→aE,log_lt_log_iff→BB,log_nonneg→fZ,log_one→Kg,log_pos→Β,log_pow→Kf,log_two_gt_d9→aD,log_two_lt_d9→uJ,log→Å,lt_log_iff_exp_lt→zh,measurable_cos→BA,measurable_sin→Bz,mul_le_sin→Ge,mul_rpow→JI,neg_one_le_cos→By,norm_eq_abs→ß,one_rpow→l',one_sub_sq_div_two_le_cos→v9,pi_ne_zero→ϫ,pi_pos→j',pi→Ú,probChar→JH,rpow_add→uC,rpow_le_rpow_of_exponent_le→vt,rpow_le_rpow→bI,rpow_mul→l_,rpow_natCast→Α,rpow_neg→jf,rpow_nonneg→ g6,rpow_one→p0,rpow_pos_of_pos→d0,rpow_sub→JG,sin_neg→nO,sin→Ĵ,sq_sqrt→Ke,sqrt→Ģ,tan→fY,tendsto_log_atTop→cT,tendsto_pow_mul_exp_neg_atTop_nhds_zero→qP,tendsto_sqrt_atTop→y_,volume_Icc→se,volume_Ioo→û
open Set renaming Icc→mZ,Ico→x2,Iic→uB,InjOn→Sx,Ioc_insert_left→N5,Ioc→Ą,Ioi→x1,Ioo_subset_Icc_self→Hk,Ioo→Á,countable_range→eB,disjoint_left→pZ,eq_empty_iff_forall_notMem→w7,iInter_subset→pY,iInter₂_congr→BP,image_univ→JF,indicator_apply→Ϫ,indicator_nonneg→ź,indicator_of_mem→Ñ,indicator_of_notMem→Ì,indicator→Æ,inter_comm→cq,inter_eq_self_of_subset_right→kt,inter_subset_left→b6,mem_Icc→mW,mem_Ico→xf,mem_Iic→nN,mem_Iio→xe,mem_Ioc→d6,mem_Ioi→pX,mem_Ioo→tB,mem_compl_iff→d5,mem_empty_iff_false→cB,mem_iInter₂→d4,mem_iInter→ł,mem_iUnion→eZ,mem_inter_iff→į,mem_preimage→υ,mem_setOf_eq→Č,mem_singleton_iff→dv,mem_union→jD,ordConnected_Icc→Nj,ordConnected_Ioc→Ni,range→iu,subset_empty_iff→Bx,uIcc_of_le→ g3,uIcc→vX,univ→ o5
open Set.Finite renaming countable→Sy
open Summable renaming of_nonneg_of_le→Wa,of_norm→V',sum_le_tsum→V_
open VectorFourier renaming fourierIntegral_continuous→Nh,fourierIntegral→s0
open _root_ renaming AddCommMonoid→SF,AntitoneOn→tG,ContinuousOn→Vm,Continuous→al,DecidableEq→yG,Disjoint→vl,Even→JO,Finset→â,Fintype→Vl,Fin→Ķ,HasDerivAt→ϛ,IntervalIntegrable→qF,Irrational→ý,MeasurableSet→Í,MeasurableSpace→ o_,Measurable→á,MonotoneOn→w9,Monotone→QX,NNReal→zZ,NormedAddCommGroup→JJ,NormedSpace→Wb,Pairwise→QT,Set→Ļ,Summable→zU,abs_abs→Vk,abs_add_le→iQ,abs_div→tA,abs_le→cL,abs_lt→JE,abs_mul→ſ,abs_neg→jC,abs_nonneg→ċ,abs_of_nonneg→è,abs_of_nonpos→v8,abs_of_pos→nD,abs_one→xH,abs_pos→Vj,abs_pow→nM,abs_sub_comm→b1,abs_sub_le→ gq,abs_sub→xG,abs_zero→fG,addRightEmbedding→Kc,add_assoc→Ng,add_comm→zT,add_le_add→tz,add_left_comm→Bw,add_pos_of_pos_of_nonneg→ks,add_zero→kr,congrArg→kq,continuousAt_const→w6,continuousOn_const→kW,continuous_abs→l9,continuous_const→fF,continuous_finset_sum→ED,continuous_id→v7,dif_neg→Vi,dif_pos→zg,dist_eq_norm→Em,dist_triangle→Sw,div_div→nL,div_eq_mul_inv→Ų,div_le_div_iff_of_pos_right→bH,div_le_div_iff₀→ŝ,div_le_div_of_nonneg_left→jF,div_le_iff₀→ď,div_le_one→kV,div_lt_div_iff₀→Kb,div_lt_iff₀→kp,div_lt_one→JD,div_mul_div_comm→sM,div_mul_eq_mul_div→ gp,div_nonneg→cp,div_pow→zf,div_zero→zS,eq_or_lt_of_le→QS,eq_or_ne→sL,exists_exists_and_eq_and→Bt,exists_prop→Gd,geom_sum_eq→V9,gt_mem_nhds→V8,hasDerivAt_const→Nf,hasDerivAt_id→du,if_neg→ϙ,if_pos→ϋ,iff_false→yt,integrableOn_exp_neg_Ioi→Br,integrable_inv_one_add_sq→ch,integral_complex_ofReal→ĳ,integral_id→V7,integral_withDensity_eq_integral_toReal_smul→sK,inv_mul_cancel₀→ rt,inv_nonneg→ty,inv_one→Vh,inv_pos→Vg,le_abs_self→vh,le_add_of_nonneg_right→tx,le_antisymm→vg,le_div_iff₀→Ů,le_inv_comm₀→qC,le_max_left→Ş,le_max_right→Ũ,le_of_eq→ń,le_of_lt→bE,le_of_not_gt→El,le_or_gt→ gF,le_refl→vs,le_rfl→nC,le_trans→È,lt_div_iff₀→ gL,lt_min→QR,lt_of_le_of_lt→ϻ,lt_of_le_of_ne→zR,lt_of_lt_of_le→Ā,lt_of_not_ge→Vf,lt_or_ge→Gc,lt_trans→eu,lt_trichotomy→v6,max_eq_left→yB,max_eq_right→Ek,measurableSet_Icc→xF,measurableSet_Ico→l8,measurableSet_Iic→aC,measurableSet_Iio→Ka,measurableSet_Ioc→Ε,measurableSet_Ioi→et,measurableSet_Ioo→ó,measurableSet_le→fE,measurableSet_lt→Ϟ,measurable_const→Ö,measurable_fract→ys,measurable_from_top→vW,measurable_fst→vf,measurable_id→aP,measurable_of_countable→sJ,measurable_of_tendsto_metrizable→xE,measure_Ioo_lt_top→dV,min_eq_left→V6,min_eq_right→Ve,min_le_left→n6,min_le_right→l7,mul_add→J',mul_assoc→BO,mul_comm→sI,mul_div_assoc'→l6,mul_div_assoc→v5,mul_div_cancel₀→J_,mul_inv_cancel₀→ g5,mul_le_mul'→Gb,mul_le_mul_left→N4,mul_le_mul_of_nonneg_left→Ä,mul_le_mul_of_nonneg_right→Ð,mul_le_mul_of_nonpos_left→ rk,mul_le_mul→Ϙ,mul_lt_mul_of_pos_left→Ej,mul_lt_mul_of_pos_right→k6,mul_ne_zero→dt,mul_neg→Ei,mul_nonneg→ō,mul_one_div→Ga,mul_one→ž,mul_pos→nK,mul_pow→b0,mul_sub→vr,ne_of_gt→Τ,ne_of_lt→xD,ne_top_of_le_ne_top→Ŝ,neg_mul→J9,neg_neg→Vd,neg_one_mul→F',nhds→y9,norm_add₃_le→QQ,norm_mul→cK,norm_neg→F_,norm_nonneg→Ϡ,norm_pow→QP,norm_prod→yr,norm_sub_le→yA,norm_sum_le→k5,norm_zero→fD,not_and_or→zQ,not_le_of_gt→Vc,not_le→tw,not_lt_of_ge→Vb,not_lt→ g2,nsmul_eq_mul→Ħ,one_add_one_eq_two→w5,one_div_le_one_div_of_le→cA,one_div_lt_one_div_of_lt→Bq,one_div→jB,one_le_pow₀→Bp,one_mul→aZ,one_pos→ft,one_pow→pW,pow_add→ze,pow_le_pow_left₀→Ĭ,pow_le_pow_right₀→dg,pow_ne_zero→F9,pow_one→Va,pow_succ→fC,smul_eq_mul→Κ,sq_abs→yq,sq_nonneg→dL,squeeze_zero'→Sv,squeeze_zero_norm'→qB,starRingEnd→ve,sub_add_cancel→zP,sub_eq_add_neg→QO,sub_nonneg→w4,sub_self→ko,sub_zero→bZ,tendsto_atTop_of_eventually_const→xd,tendsto_const_nhds→ķ,tendsto_natCast_atTop_atTop→aB,tendsto_nhds_unique→Hd,tendsto_of_tendsto_of_tendsto_of_le_of_le'→ go,tendsto_pi_nhds→N0,tendsto_rpow_neg_atTop→Eh,tsum_eq_sum→F8,two_ne_zero→ rs,zero_add→qA,zero_div→F7,zero_le_one→b7,zero_lt_one→V5,zero_sub→F6
open intervalIntegral renaming integral_add_adjacent_intervals→Hj,integral_comp_add_left→Hi,integral_comp_sub_left→Hh,integral_congr→c9,integral_const_mul→ϟ,integral_eq_sub_of_hasDerivAt→ώ,integral_of_le→ϐ,integral_sub→Hg,norm_integral_le_of_norm_le_const→Hf,tendsto_integral_filter_of_dominated_convergence→He
noncomputable section
namespace F0
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
def Kv(x:ℝ):ℝ:=(1:ℝ)/2-ar x
def b'(c:ℝ):ℝ:=(1:ℝ)/2+(1/Ú)*bQ (2*Ú*c)
def Ņ(x:ℝ):ℝ:=ar x⁻¹
def ù(α:ℝ)(j:ℕ):ℝ:=Ņ^[j] α
def ç(α:ℝ)(j:ℕ):ℕ:=⌊(ù α j)⁻¹⌋.toNat
@[simp]lemma D'(α:ℝ):ù α 0=α:=rfl
lemma j4(α:ℝ)(j:ℕ):ù α (j+1)=Ņ (ù α j):=by simp[ù,Wd]
lemma sC{x:ℝ}(Ŀ:ý x):ý (Ņ x):=by have h:Ņ x=x⁻¹-(⌊x⁻¹⌋:ℝ):=rfl;rw[h];exact SB (SC Ŀ) ⌊x⁻¹⌋
lemma r7{α:ℝ}(Ŀ:ý α)(j:ℕ):ý (ù α j):=by induction j with|zero=>simpa using Ŀ|succ j ih=>rw[j4];exact sC ih
lemma u5{x:ℝ}(Ŀ:ý x):Ņ x∈Á (0:ℝ) 1:=by refine⟨(cc _).lt_of_ne' ?_,ce _⟩;intro h0;have hd:x⁻¹-(⌊x⁻¹⌋:ℝ)=0:=h0;exact(Ŀ.inv.ne_int ⌊x⁻¹⌋) (by linarith)
lemma Ŗ{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(j:ℕ):ù α j∈Á (0:ℝ) 1:=by cases j with|zero=>simpa using Ŭ|succ j=>rw[j4];exact u5 (r7 Ŀ j)
lemma jK{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(j:ℕ):1≤ç α j:=by
 have hj:=Ŗ Ŭ Ŀ j;have h1:(1:ℝ)≤(ù α j)⁻¹:=by rw[qC ft hj.1];simpa using hj.2.le
 have Ao:(1:ℤ)≤⌊(ù α j)⁻¹⌋:=by exact_mod_cast n'.mpr (by exact_mod_cast h1)
 simpa[ç]using Int.toNat_le_toNat Ao
lemma gx{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(j:ℕ):(ù α j)⁻¹=(ç α j:ℝ)+ù α (j+1):=by
 have hj:=Ŗ Ŭ Ŀ j;have Ao:(0:ℤ)≤⌊(ù α j)⁻¹⌋:=rm.mpr (ty.mpr hj.1.le);have ai:((⌊(ù α j)⁻¹⌋.toNat:ℕ):ℝ)=((⌊(ù α j)⁻¹⌋:ℤ):ℝ):=by exact_mod_cast eC Ao
 rw[j4];unfold Ņ ç;rw[ai];unfold ar;ring
def ā(α:ℝ)(n:ℕ):ℕ→ℕ|0=>n|j+1=>⌊(ā α n j:ℝ)*ù α j⌋.toNat
def pP(α:ℝ)(n:ℕ)(j:ℕ):ℝ:=ar ((ā α n j:ℝ)*ù α j)
def þ(α:ℝ)(n:ℕ):ℕ:=sInf {j|ā α n j=0}
def V4(x u:ℝ):ℝ:=u*(1-u)/(2*x)-u/2
def ň(α:ℝ)(j:ℕ):ℝ:=∏i∈À (j+1),ù α i
def Ė(α:ℝ)(n:ℕ)(j:ℕ):ℝ:=ar ((n:ℝ)*ň α j)
def bb(α:ℝ)(n:ℕ):ℕ→ℝ|0=>0|j+1=>(n:ℝ)*ň α j-(ā α n (j+1):ℝ)
def dK:ℝ:=∑' Ô:ℕ,((Υ (Ô+1):ℝ))⁻¹
def W(t:ℝ):ℝ:=ar t*(1-ar t)/2
lemma j0(α:ℝ)(n:ℕ):ā α n 0=n:=rfl
lemma fS(α:ℝ)(n j:ℕ):ā α n (j+1)=⌊(ā α n j:ℝ)*ù α j⌋.toNat:=rfl
lemma gK(α:ℝ)(n j:ℕ)(h:ā α n j=0):ā α n (j+1)=0:=by rw[fS,h];simp
lemma ub(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ)(h:ā α n j≠0):ā α n (j+1)<ā α n j:=by have hx:=Ŗ Ŭ Ŀ j;have xW:(0:ℝ)<(ā α n j:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero h);have kB:(ā α n j:ℝ)*ù α j<(ā α n j:ℝ):=mul_lt_of_lt_one_right xW hx.2;have Ao:⌊(ā α n j:ℝ)*ù α j⌋<(ā α n j:ℤ):=Int.floor_lt.mpr (by exact_mod_cast kB);have rr:(0:ℤ)≤⌊(ā α n j:ℝ)*ù α j⌋:=rm.mpr (ō (Ĕ _) hx.1.le);rw[fS];omega
lemma pE(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ):ā α n j=0∨ā α n j+j≤n:=by
 induction j with
 |zero=>right;simp[j0]
 |succ j ih=>
  by_cases h:ā α n j=0;·exact Or.inl (gK α n j h)
  ·rcases ih with h0|h2;·exact absurd h0 h
   ·have h1:=ub α Ŭ Ŀ n j h;right;omega
lemma j1(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ):ā α n n=0:=by
 rcases pE α Ŭ Ŀ n n with h|h;·exact h
 ·omega
lemma gh(α:ℝ)(n:ℕ):bb α n 0=0:=rfl
lemma gi(α:ℝ)(n j:ℕ):bb α n (j+1)=(n:ℝ)*ň α j-(ā α n (j+1):ℝ):=rfl
lemma ux(α:ℝ):ň α 0=ù α 0:=by unfold ň;rw[rx]
lemma wV(α:ℝ)(j:ℕ):ň α (j+1)=ň α j*ù α (j+1):=by unfold ň;rw[bC]
lemma lu(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ):((ā α n (j+1):ℕ):ℝ)=(ā α n j:ℝ)*ù α j-pP α n j:=by
 have hx:=Ŗ Ŭ Ŀ j;have rr:(0:ℤ)≤⌊(ā α n j:ℝ)*ù α j⌋:=rm.mpr (ō (Ĕ _) hx.1.le);rw[fS];have hc:((⌊(ā α n j:ℝ)*ù α j⌋.toNat:ℕ):ℝ)=((⌊(ā α n j:ℝ)*ù α j⌋:ℤ):ℝ):=by exact_mod_cast eC rr
 rw[hc];unfold pP ar;ring
lemma pF(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ):bb α n (j+1)=ù α j*bb α n j+pP α n j:=by cases j with|zero=>rw[gi α n 0,gh,lu α Ŭ Ŀ n 0,j0,ux];ring|succ k=>rw[gi α n (k+1),gi α n k,lu α Ŭ Ŀ n (k+1),wV α k];ring
lemma sA(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ):0≤bb α n j:=by
 induction j with
 |zero=>simp[gh]
 |succ j ih=>
  rw[pF α Ŭ Ŀ n j];have hx:=Ŗ Ŭ Ŀ j;have hu:0≤pP α n j:=by unfold pP;exact cc _
  have:=ō hx.1.le ih;linarith
def ϴ(α:ℝ)(r Ô:ℕ):ℝ:=∏k∈À Ô,ù α (r+k)
lemma us(α:ℝ)(r:ℕ):ϴ α r 0=1:=by unfold ϴ;rw[Finset.range_zero,uL]
lemma j7(α:ℝ)(r Ô:ℕ):ϴ α r (Ô+1)=ϴ α r Ô*ù α (r+Ô):=by unfold ϴ;rw[bC]
lemma mv(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(r Ô:ℕ):0≤ϴ α r Ô:=by unfold ϴ;exact χ fun k _=>(Ŗ Ŭ Ŀ _).1.le
lemma wQ(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(k:ℕ):ù α k*(1+ù α (k+1))≤1:=by
 have hx:=Ŗ Ŭ Ŀ k;have hd:(1:ℝ)≤(ç α k:ℝ):=by exact_mod_cast jK Ŭ Ŀ k
 have lr:=gx Ŭ Ŀ k;have h1:(1:ℝ)+ù α (k+1)≤(ù α k)⁻¹:=by rw[lr];linarith
 calc ù α k*(1+ù α (k+1))≤ù α k*(ù α k)⁻¹:=Ä h1 hx.1.le
 _=1:=g5 hx.1.ne'
lemma vO(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(r Ô:ℕ):(Υ (Ô+1):ℝ)*ϴ α r Ô+(Υ Ô:ℝ)*ϴ α r (Ô+1)≤1:=by
 induction Ô with
 |zero=>rw[us];norm_num
 |succ Ô ih=>
  have hA:0≤ϴ α r Ô:=mv α Ŭ Ŀ r Ô;have LJ:(0:ℝ)≤(Υ (Ô+1):ℝ):=Ĕ _;have iL:ù α (r+Ô)*(1+ù α (r+Ô+1))≤1:=wQ α Ŭ Ŀ (r+Ô);have h1:(Υ (Ô+1):ℝ)*(ϴ α r Ô*(ù α (r+Ô)*(1+ù α (r+Ô+1))))≤(Υ (Ô+1):ℝ)*(ϴ α r Ô*1):=Ä (Ä iL hA) LJ;have ai:((Υ (Ô+1+1):ℕ):ℝ)=(Υ Ô:ℝ)+(Υ (Ô+1):ℝ):=by have h2:Υ (Ô+1+1)=Υ Ô+Υ (Ô+1):=Hm;rw[h2];push_cast;ring
  rw[j7 α r Ô]at ih;rw[j7 α r (Ô+1),j7 α r Ô,←Nat.add_assoc r Ô 1,ai];linarith
lemma pN(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(r Ô:ℕ):ϴ α r Ô≤((Υ (Ô+1):ℝ))⁻¹:=by
 have h:=vO α Ŭ Ŀ r Ô;have h2:0≤(Υ Ô:ℝ)*ϴ α r (Ô+1):=ō (Ĕ _) (mv α Ŭ Ŀ r (Ô+1));have iK:(0:ℝ)<(Υ (Ô+1):ℝ):=by have:0<Υ (Ô+1):=N9.mpr (zW Ô);exact_mod_cast this
 rw[←jB,Ů iK];linarith
lemma y1(Ô:ℕ):((3:ℝ)/2)^Ô≤(Υ (Ô+2):ℝ)∧((3:ℝ)/2)^(Ô+1)≤(Υ (Ô+3):ℝ):=by
 induction Ô with
 |zero=>have h3:Υ 3=2:=rfl;refine⟨by norm_num,by norm_num[h3]⟩
 |succ k ih=>
  obtain⟨h1,h2⟩:=ih;refine⟨h2,?_⟩;have ai:((Υ (k+1+3):ℕ):ℝ)=((Υ (k+2):ℕ):ℝ)+((Υ (k+3):ℕ):ℝ):=by have hf:Υ (k+1+3)=Υ (k+2)+Υ (k+3):=Hm;rw[hf];push_cast;ring
  have hp:(0:ℝ)<((3:ℝ)/2)^k:=by positivity
  have e1:((3:ℝ)/2)^(k+1)=((3:ℝ)/2)^k*(3/2):=by rw[fC]
  have e2:((3:ℝ)/2)^(k+1+1)=((3:ℝ)/2)^k*(3/2)*(3/2):=by rw[fC,fC]
  rw[e1]at h2;rw[ai,e2];linarith
lemma yi(Ô:ℕ):(2/3:ℝ)*((3:ℝ)/2)^Ô≤(Υ (Ô+1):ℝ):=by
 cases Ô with
 |zero=>norm_num
 |succ k=>
  have h:=(y1 k).1;have e:((Υ (k+1+1):ℕ):ℝ)=((Υ (k+2):ℕ):ℝ):=rfl;have e2:(2/3:ℝ)*((3:ℝ)/2)^(k+1)=((3:ℝ)/2)^k:=by rw[fC];ring
  rw[e,e2];exact h
lemma u0(Ô:ℕ):((Υ (Ô+1):ℝ))⁻¹≤(3/2:ℝ)*((2:ℝ)/3)^Ô:=by
 have iK:(0:ℝ)<(Υ (Ô+1):ℝ):=by have:0<Υ (Ô+1):=N9.mpr (zW Ô);exact_mod_cast this
 have hg:(0:ℝ)<(3/2:ℝ)*((2:ℝ)/3)^Ô:=by positivity
 have Rs:=yi Ô;have th:=Ð Rs hg.le;have mO:((2:ℝ)/3*((3:ℝ)/2)^Ô)*((3/2:ℝ)*((2:ℝ)/3)^Ô)=1:=by rw[show((2:ℝ)/3*((3:ℝ)/2)^Ô)*((3/2:ℝ)*((2:ℝ)/3)^Ô)=((2:ℝ)/3*(3/2:ℝ))*(((3:ℝ)/2)^Ô*((2:ℝ)/3)^Ô)from by ring,←b0];norm_num
 rw[←jB,ď iK];nlinarith[th,mO]
lemma tP:zU (fun Ô:ℕ=>((Υ (Ô+1):ℝ))⁻¹):=by
 refine Wa (f:=fun Ô:ℕ=>(3/2:ℝ)*((2:ℝ)/3)^Ô) (fun b=>?_) (fun b=>u0 b) ?_;·positivity
 ·exact(summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
lemma oc(m:ℕ):∑Ô∈À m,((Υ (Ô+1):ℝ))⁻¹≤dK:=by unfold dK;exact V_ (À m) (fun i _=>by positivity) tP
lemma sB(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n m:ℕ):bb α n m=∑i∈À m,(∏k∈e9 (i+1) m,ù α k)*pP α n i:=by
 induction m with
 |zero=>simp[gh]
 |succ m ih=>
  rw[pF α Ŭ Ŀ n m,ih,rv,ĸ];have Lq:(∏k∈e9 (m+1) (m+1),ù α k)*pP α n m=pP α n m:=by simp
  rw[Lq];congr 1;refine Û rfl fun i hi=>?_;rw[à]at hi;rw[Finset.prod_Ico_succ_top (show i+1≤ m by omega)];ring
lemma pG(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n m:ℕ):bb α n m≤∑Ô∈À m,((Υ (Ô+1):ℝ))⁻¹:=by
 rw[sB α Ŭ Ŀ n m];have Od:∀i∈À m,(∏k∈e9 (i+1) m,ù α k)*pP α n i≤((Υ (m-i):ℝ))⁻¹:=by
  intro i hi;rw[à]at hi;have Cw:(∏k∈e9 (i+1) m,ù α k)=ϴ α (i+1) (m-(i+1)):=by rw[Finset.prod_Ico_eq_prod_range];rfl
  have hb:ϴ α (i+1) (m-(i+1))≤((Υ (m-(i+1)+1):ℝ))⁻¹:=pN α Ŭ Ŀ (i+1) (m-(i+1));have Pd:m-(i+1)+1=m-i:=by omega
  rw[Pd]at hb;have rr:0≤(∏k∈e9 (i+1) m,ù α k):=χ fun k _=>(Ŗ Ŭ Ŀ k).1.le;have HL:pP α n i≤1:=by unfold pP;exact(ce _).le
  calc(∏k∈e9 (i+1) m,ù α k)*pP α n i≤(∏k∈e9 (i+1) m,ù α k)*1:=Ä HL rr
  _=ϴ α (i+1) (m-(i+1)):=by rw[ž,Cw]
  _≤((Υ (m-i):ℝ))⁻¹:=hb
 calc∑i∈À m,(∏k∈e9 (i+1) m,ù α k)*pP α n i≤∑i∈À m,((Υ (m-i):ℝ))⁻¹:=æ Od
 _=∑i∈À m,((Υ (m-1-i+1):ℝ))⁻¹:=by
  refine Û rfl fun i hi=>?_;rw[à]at hi;have h:m-i=m-1-i+1:=by omega
  rw[h]
 _=∑Ô∈À m,((Υ (Ô+1):ℝ))⁻¹:=Finset.sum_range_reflect (fun Ô=>((Υ (Ô+1):ℝ))⁻¹) m
lemma mo(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ):bb α n j∈mZ (0:ℝ) dK:=mW.mpr ⟨sA α Ŭ Ŀ n j,È (pG α Ŭ Ŀ n j) (oc j)⟩
lemma sd(t:ℝ):0≤W t:=by have h1:=cc t;have h2:=ce t;have h3:0≤ar t*(1-ar t):=ō h1 (by linarith);unfold W;linarith
lemma lC(t:ℝ):W t≤1/8:=by have h1:=cc t;have h2:=ce t;unfold W;nlinarith[dL (ar t-1/2)]
lemma oy{s:ℝ}(h0:0≤ s)(h1:s<1):W s=s*(1-s)/2:=by unfold W;rw[kY.mpr ⟨h0,h1⟩]
lemma o2(α:ℝ):ň α 0=ù α 0:=by unfold ň;simp
lemma k3(α:ℝ)(j:ℕ):ň α (j+1)=ň α j*ù α (j+1):=by unfold ň;rw[bC]
lemma ml(α:ℝ)(n j:ℕ):bb α n (j+1)=(n:ℝ)*ň α j-(ā α n (j+1):ℝ):=rfl
namespace A0
def aw(x:ℝ):ℝ:=max 0 (min x 1)
lemma gt(x:ℝ):0≤aw x:=by exact Ş _ _
lemma wb:QX aw:=by intro x y tH;unfold aw;exact max_le_max_left 0 (min_le_min_right 1 tH)
lemma av{x:ℝ}(hx:x∈mZ (0:ℝ) 1):aw x=x:=by simp[aw,hx.1,hx.2]
lemma pb{x:ℝ}(hx:x≤0):aw x=0:=by simp[aw,hx]
lemma p7{x:ℝ}(hx:1≤x):aw x=1:=by simp[aw,hx]
def ů(x:ℝ):ℝ:=Å (1+aw x)/Å 2
lemma ms:al ů:=by
 unfold ů;have hc:al (fun x:ℝ↦1+aw x):=by unfold aw;fun_prop
 exact(hc.log (fun x↦Τ (by linarith[gt x]))).div_const _
lemma sX:QX ů:=by
 intro x y tH;have Pv:aw x≤aw y:=wb tH;have Cc:0<1+aw x:=by linarith[gt x]
 have KC:0<1+aw y:=by linarith[gt y]
 have jw:Å (1+aw x)≤Å (1+aw y):=by exact(Real.strictMonoOn_log.le_iff_le (a:=1+aw x) (b:=1+aw y) Cc KC).mpr (by linarith)
 exact(bH (Β (by norm_num:(1:ℝ)<2))).mpr jw
def aW:StieltjesFunction ℝ where toFun:=ů;mono':=sX;right_continuous':=fun _↦ms.continuousWithinAt
lemma bs{x:ℝ}(hx:x≤0):ů x=0:=by rw[ů,pb hx];simp
lemma dd{x:ℝ}(hx:1≤x):ů x=1:=by rw[ů,p7 hx];norm_num
lemma cE:Ç ů atBot (y9 0):=by
 have h:ů=ᶠ[atBot]fun _↦0:=by filter_upwards[eventually_le_atBot (0:ℝ)]with x hx;exact bs hx
 rw[Q2 h];exact ķ
lemma p8:Ç ů ì (y9 1):=by
 have h:ů=ᶠ[ì]fun _↦1:=by filter_upwards[ϵ (1:ℝ)]with x hx;exact dd hx
 rw[Q2 h];exact ķ
def Ï:õ ℝ:=aW.measure
instance tJ:ĥ Ï where measure_univ:=by rw[Ï,aW.measure_univ cE p8];norm_num
lemma dc{a b:ℝ}(ha:0≤a)(ra:a≤b)(hb:b≤1):Ï.real (Ą a b)=(Å (1+b)-Å (1+a))/Å 2:=by have T_:a∈mZ (0:ℝ) 1:=⟨ha,ra.trans hb⟩;have T6:b∈mZ (0:ℝ) 1:=⟨ha.trans ra,hb⟩;have uc:0≤ů b-ů a:=w4.mpr (sX ra);rw[Ϸ,Ï,aW.measure_Ioc,show((aW:ℝ→ℝ) b-(aW:ℝ→ℝ) a)=ů b-ů a by rfl,Ž uc];rw[ů,ů,av T_,av T6];ring
def ĕ(q:ℕ):Ļ ℝ:=Ą (1/((q+1:ℕ):ℝ)) (1/(q:ℝ))
def Ņ(x:ℝ):ℝ:=ar x⁻¹
def dq(x:ℝ):ℤ:=⌊x⁻¹⌋
def Õ(q:ℕ)(y:ℝ):ℝ:=1/((q:ℝ)+y)
lemma d7:á Ņ:=by exact measurable_inv.fract
lemma ľ{x:ℝ}(hx:x∈Ą (0:ℝ) 1)(q:ℕ)(hq:0<q):dq x=(q:ℤ)↔x∈ĕ q:=by
 have mj:0<x:=hx.1;have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have KZ:(0:ℝ)<(q+1:ℕ):=by positivity
 rw[dq,Int.floor_eq_iff];constructor
 ·rintro⟨hl,hu⟩;rw[ĕ];constructor;·apply(one_div_lt KZ mj).2;simpa only[jB,fH,iv,mb]using hu
  ·apply(le_one_div mj uH).2;simpa only[jB,mb]using hl
 ·rintro⟨hl,hu⟩;constructor;·have h:=(le_one_div mj uH).1 hu;simpa only[jB,mb]using h
  ·have h:=(one_div_lt KZ mj).1 hl;simpa only[jB,fH,iv,mb]using h
lemma aI(q:ℕ)(hq:0<q):ĕ q⊆Ą (0:ℝ) 1:=by
 intro x hx;have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have H_:(1:ℝ)≤q:=by exact_mod_cast hq
 constructor;·exact Ā (by positivity:(0:ℝ)<1/((q+1:ℕ):ℝ)) hx.1.le
 ·exact hx.2.trans ((kV uH).2 H_)
lemma Ψ{y:ℝ}(hy:y∈x2 (0:ℝ) 1)(q:ℕ)(hq:0<q):Õ q y∈ĕ q:=by
 have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have nZ:0<(q:ℝ)+y:=ks uH hy.1;rw[Õ,ĕ];constructor;·apply Bq nZ;norm_num only[fH,iv];linarith[hy.2]
 ·exact cA uH (tx hy.1)
lemma mQ{y:ℝ}(hy:y∈x2 (0:ℝ) 1)(q:ℕ)(hq:0<q):Ņ (Õ q y)=y:=by
 have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have nZ:(q:ℝ)+y≠0:=Τ (ks uH hy.1);rw[Ņ,Õ];simp only[jB,inv_inv];rw[Int.fract_natCast_add];exact kY.mpr hy
lemma fU{x:ℝ}{q:ℕ}(hq:0<q)(hx:x∈ĕ q):Õ q (Ņ x)=x:=by have oT:=aI q hq hx;have Di:=(ľ oT q hq).2 hx;have SS:x≠0:=Τ oT.1;change⌊x⁻¹⌋=(q:ℤ)at Di;unfold Õ Ņ;rw[ar,Di];norm_num only[mb];field_simp;ring
lemma Ϻ(s:Ļ ℝ)(q:ℕ)(hq:0<q):Ņ⁻¹' s∩ĕ q=Õ q ''(s∩x2 (0:ℝ) 1):=by
 ext x;constructor;·rintro⟨SQ,xO⟩;refine⟨Ņ x,⟨SQ,cc _,ce _⟩,?_⟩;exact fU hq xO
 ·rintro⟨y,⟨SO,wu⟩,rfl⟩;exact⟨by simpa[mQ wu q hq]using SO,Ψ wu q hq⟩
lemma dW(q:ℕ)(hq:0<q):StrictAntiOn (Õ q) (mZ (0:ℝ) 1):=by
 intro a ha b hb ra;have uH:(0:ℝ)<q:=by exact_mod_cast hq
 unfold Õ;apply Bq;·exact ks uH ha.1
 ·linarith
lemma l0{a b:ℝ}(ha:0≤a)(ra:a≤b)(hb:b<1)(q:ℕ)(hq:0<q):Õ q '' Ą a b=x2 (Õ q b) (Õ q a):=by
 have xV:=dW q hq;have DA:mZ a b⊆mZ (0:ℝ) 1:=by intro y hy;exact⟨ha.trans hy.1,hy.2.trans hb.le⟩
 apply vg;·exact(xV.mono DA).image_Ioc_subset
 ·intro x hx;have As:a∈mZ (0:ℝ) 1:=⟨ha,ra.trans hb.le⟩;have yb:b∈x2 (0:ℝ) 1:=⟨ha.trans ra,hb⟩;have Dy:=Ψ yb q hq;have Mb:Õ q a≤Õ q 0:=xV.antitoneOn (by simp) As ha;have PC:Õ q a≤1/(q:ℝ):=by simpa[Õ]using Mb
  have xO:x∈ĕ q:=by
   rw[ĕ]at Dy⊢;constructor;·exact Dy.1.trans_le hx.1
   ·exact hx.2.le.trans PC
  let y:=Ņ x;have Ac:y∈x2 (0:ℝ) 1:=⟨cc _,ce _⟩;have wv:y∈mZ (0:ℝ) 1:=⟨Ac.1,Ac.2.le⟩;have zF:b∈mZ (0:ℝ) 1:=⟨yb.1,yb.2.le⟩;have ya:Õ q y=x:=fU hq xO;refine⟨y,?_,ya⟩;constructor;·by_contra T8;have SP:y≤a:=El T8;have kc:Õ q a≤Õ q y:=xV.antitoneOn wv As SP;rw[ya]at kc;exact(Vc hx.2) kc
  ·by_contra JR;have TX:b<y:=Vf JR;have kB:Õ q y<Õ q b:=xV zF wv TX;rw[ya]at kB;exact(Vb hx.1) kB
lemma jy{b:ℝ}(v2:0≤b)(vL:b<1)(q:ℕ)(hq:0<q):Õ q '' mZ (0:ℝ) b=mZ (Õ q b) (Õ q 0):=by
 have kc:Õ q b≤Õ q 0:=by
  have uH:(0:ℝ)<q:=by exact_mod_cast hq
  simpa[Õ]using(cA uH (tx v2))
 rw[←N5 v2,Set.image_insert_eq,l0 (a:=0) (b:=b) (by positivity) v2 vL q hq,Ico_insert_right kc]
lemma cv:QT fun m n:ℕ=>vl (ĕ (m+1)) (ĕ (n+1)):=by intro m n Gx;apply pZ.2;intro x Q9 SU;have yL:=aI (m+1) (by omega) Q9;have TR:=(ľ yL (m+1) (by omega)).2 Q9;have TQ:=(ľ yL (n+1) (by omega)).2 SU;apply Gx;exact Nat.add_right_cancel (by exact_mod_cast TR.symm.trans TQ)
lemma nV:(⋃n:ℕ,ĕ (n+1))=Ą (0:ℝ) 1:=by
 ext x;constructor;·rintro hx;rcases eZ.1 hx with⟨n,hn⟩;exact aI (n+1) (by omega) hn
 ·intro hx;have Ce:(1:ℝ)≤x⁻¹:=by rw[qC (by positivity) hx.1];simpa only[Vh]using hx.2
  have Q5:(1:ℤ)≤⌊x⁻¹⌋:=by apply n'.mpr;simpa only[Int.cast_one]using Ce
  have Q6:(0:ℤ)≤⌊x⁻¹⌋:=b7.trans Q5;let k:ℕ:=⌊x⁻¹⌋.toNat;have Rv:1≤k:=by rw[←Int.ofNat_le];simpa only[k,eC Q6,iv]using Q5
  have Ir:(k:ℤ)=⌊x⁻¹⌋:=eC Q6;apply eZ.2;refine⟨k-1,?_⟩;have Iq:k-1+1=k:=Nat.sub_add_cancel Rv;rw[Iq];apply(ľ hx k (by omega)).1;exact Ir.symm
lemma lZ(s:Ļ ℝ):Ņ⁻¹' s∩Ą (0:ℝ) 1=⋃n:ℕ,Õ (n+1)''(s∩x2 (0:ℝ) 1):=by rw[←nV,inter_iUnion];congr 1;funext n;exact Ϻ s (n+1) (by omega)
lemma j3{b:ℝ}(v2:0≤b)(vL:b<1):Ņ⁻¹' uB b∩Ą (0:ℝ) 1=⋃n:ℕ,mZ (Õ (n+1) b) (Õ (n+1) 0):=by
 rw[lZ];have iM:uB b∩x2 (0:ℝ) 1=mZ 0 b:=by
  ext y;simp only[į,nN,xf,mW];constructor;·rintro⟨JR,Cb,-⟩;exact⟨Cb,JR⟩
  ·rintro⟨Cb,JR⟩;exact⟨JR,Cb,JR.trans_lt vL⟩
 rw[iM];congr 1;funext n;exact jy v2 vL (n+1) (by omega)
lemma tp(b:ℝ)(n:ℕ):(∑k∈À n,((Å ((k:ℝ)+2)-Å ((k:ℝ)+1))-(Å ((k:ℝ)+b+2)-Å ((k:ℝ)+b+1))))=(Å ((n:ℝ)+1)-Å 1)-(Å ((n:ℝ)+b+1)-Å (b+1)):=by
 rw[ad];have Ht:=zk (fun k:ℕ=>Å ((k:ℝ)+1)) n;have Hs:=zk (fun k:ℕ=>Å ((k:ℝ)+b+1)) n;have KA:(∑k∈À n,(Å ((k:ℝ)+2)-Å ((k:ℝ)+1)))=Å ((n:ℝ)+1)-Å 1:=by simpa only[fH,iv,qE,Ng,zT,Bw,w5,qA]using Ht
 have Kz:(∑k∈À n,(Å ((k:ℝ)+b+2)-Å ((k:ℝ)+b+1)))=Å ((n:ℝ)+b+1)-Å (b+1):=by simpa only[fH,iv,qE,Ng,zT,Bw,w5,qA]using Hs
 rw[KA,Kz]
lemma eO(x:ℝ):Ï {x}=0:=by rw[Ï,aW.measure_singleton];have Ln:AC ů x=ů x:=ms.continuousAt.continuousWithinAt.leftLim_eq;change É (ů x-AC ů x)=0;rw[Ln,ko,sP]
lemma rb{a b:ℝ}(ha:0≤a)(ra:a≤b)(hb:b≤1):Ï.real (mZ a b)=(Å (1+b)-Å (1+a))/Å 2:=by rw[←N5 ra,insert_eq,measureReal_union (disjoint_singleton_left.2 fun h=>(lt_irrefl a h.1)) Ε];rw[Ϸ,eO,g4,qA];exact dc ha ra hb
lemma il{b:ℝ}(v2:0≤b)(q:ℕ)(hq:0<q):Ï.real (mZ (Õ q b) (Õ q 0))=((Å ((q:ℝ)+1)-Å (q:ℝ))-(Å ((q:ℝ)+b+1)-Å ((q:ℝ)+b)))/Å 2:=by
 have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have S':0<(q:ℝ)+b:=ks uH v2;have PI:Õ q b≤Õ q 0:=by simpa[Õ]using(cA uH (tx v2))
 rw[rb (by simp[Õ,S'.le]) PI (by simp only[Õ,kr];exact(kV uH).2 (by exact_mod_cast hq))];have Ht:1+Õ q 0=((q:ℝ)+1)/(q:ℝ):=by simp only[Õ,kr];field_simp
 have Hs:1+Õ q b=((q:ℝ)+b+1)/((q:ℝ)+b):=by unfold Õ;field_simp
 rw[Ht,Hs,zi (by positivity) (by positivity),zi (by positivity) (by positivity)]
lemma bl{b:ℝ}(v2:0≤b)(vL:b<1)(q:ℕ)(hq:0<q):mZ (Õ q b) (Õ q 0)⊆ĕ q:=by
 intro x hx;have L9:b∈x2 (0:ℝ) 1:=⟨v2,vL⟩;have M8:(0:ℝ)∈x2 (0:ℝ) 1:=by simp
 have GQ:=Ψ L9 q hq;have Ha:=Ψ M8 q hq;rw[ĕ]at GQ Ha⊢;exact⟨GQ.1.trans_le hx.1,hx.2.trans Ha.2⟩
lemma g'{b:ℝ}(v2:0≤b)(vL:b<1):QT fun m n:ℕ=>vl (mZ (Õ (m+1) b) (Õ (m+1) 0)) (mZ (Õ (n+1) b) (Õ (n+1) 0)):=by intro m n Gx;exact(cv Gx).mono (bl v2 vL (m+1) (by omega)) (bl v2 vL (n+1) (by omega))
lemma fm{b:ℝ}(v2:0≤b)(vL:b<1):Ï.real (Ņ⁻¹' uB b∩Ą (0:ℝ) 1)=∑' n:ℕ,Ï.real (mZ (Õ (n+1) b) (Õ (n+1) 0)):=by rw[j3 v2 vL,Ϸ,z0 (g' v2 vL) (fun _=>xF),ENNReal.tsum_toReal_eq (fun _=>by finiteness)];rfl
lemma bc{b:ℝ}(v2:0≤b)(vL:b<1):Ï.real (Ņ⁻¹' uB b∩Ą (0:ℝ) 1)=Å (1+b)/Å 2:=by
 rw[fm v2 vL];have ln:HasSum (fun n:ℕ=>Ï.real (mZ (Õ (n+1) b) (Õ (n+1) 0))) (Å (1+b)/Å 2):=by
  rw[hasSum_iff_tendsto_nat_of_nonneg (fun _=>ĭ)];have Cx(n:ℕ):(∑k∈À n,Ï.real (mZ (Õ (k+1) b) (Õ (k+1) 0)))=((Å ((n:ℝ)+1)-Å 1)-(Å ((n:ℝ)+b+1)-Å (b+1)))/Å 2:=by
   calc _=∑k∈À n,(((Å (((k+1:ℕ):ℝ)+1)-Å ((k+1:ℕ):ℝ))-(Å (((k+1:ℕ):ℝ)+b+1)-Å (((k+1:ℕ):ℝ)+b)))/Å 2):=by apply Û rfl;intro k hk;exact il v2 (k+1) (by omega)
   _=_:=by rw[←EM];congr 1;simpa only[fH,iv,Ng,zT,Bw,w5]using tp b n
  simp_rw[Cx];have hn:Ç (fun n:ℕ=>(n:ℝ)+1) ì ì:=tendsto_atTop_add_const_right _ _ aB;have jw:=(Real.tendsto_log_comp_add_sub_log b).comp hn;have lo:Ç (fun n:ℕ=>((Å ((n:ℝ)+1)-Å 1)-(Å ((n:ℝ)+b+1)-Å (b+1)))) ì (𝓝 (Å (1+b))):=by
   convert jw.neg.add_const (Å (b+1))using 1;·funext n;simp only[bw,Kg,bZ];ring_nf
   ·simp[zT]
  exact lo.div_const (Å 2)
 exact ln.tsum_eq
lemma j2:Ï (Ą (0:ℝ) 1)=1:=by have qK:=dc (a:=0) (b:=1) (by positivity) (by norm_num) (by norm_num);rw[Ϸ]at qK;norm_num at qK;exact(ENNReal.toReal_eq_one_iff _).mp qK
lemma lw:∀ᵐx∂Ï,x∈Ą (0:ℝ) 1:=(mem_ae_iff_prob_eq_one Ε).2 j2
lemma vN(x:ℝ):0≤ů x:=by unfold ů;exact cp (fZ (by linarith[gt x])) (Β (by norm_num:(1:ℝ)<2)).le
lemma jx(x:ℝ):Ï.real (uB x)=ů x:=by rw[Ϸ,Ï,aW.measure_Iic cE];change(É (ů x-0)).toReal=ů x;rw[bZ,Ž (vN x)]
lemma eP(b:ℝ):Ï.real (Ņ⁻¹' uB b)=ů b:=by
 rcases v6 b 0 with GP|PA|uf
 ·have wD:Ņ⁻¹' uB b=∅:=by ext x;simp only[υ,nN,cB,yt,Ņ];exact Vc (GP.trans_le (cc x⁻¹))
  rw[wD,measureReal_empty,bs GP.le]
 ·subst b;have kO:=bc (b:=0) (by positivity) (by norm_num);have iM:Ï (Ņ⁻¹' uB 0∩Ą (0:ℝ) 1)=Ï (Ņ⁻¹' uB 0):=by simpa[cq]using(vi (s:=Ņ⁻¹' uB 0) lw)
  rw[Ϸ,iM]at kO;rw[Ϸ,ů,av (by norm_num:(0:ℝ)∈mZ 0 1)];simpa using kO
 ·by_cases vL:b<1
  ·have kO:=bc uf.le vL;have iM:Ï (Ņ⁻¹' uB b∩Ą (0:ℝ) 1)=Ï (Ņ⁻¹' uB b):=by simpa[cq]using(vi (s:=Ņ⁻¹' uB b) lw)
   rw[Ϸ,iM]at kO;rw[Ϸ,ů,av ⟨uf.le,vL.le⟩];exact kO
  ·have Mc:1≤b:=El vL;have Ci:Ņ⁻¹' uB b=o5:=by ext x;simp only[υ,nN,mem_univ,iff_true];exact(ce x⁻¹).le.trans Mc
   rw[Ci,dd Mc];exact probReal_univ
lemma nS:Measure.map Ņ Ï=Ï:=by apply nH;intro b;rw[cl d7 aC];apply(ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;change Ï.real (Ņ⁻¹' uB b)=Ï.real (uB b);rw[eP,jx]
end A0
def Â(n:ℕ):ℝ:=Å (n:ℝ)
def ä(n:ℕ):ℝ:=(Â n)^(3/4:ℝ)
def eI(α:ℝ)(n j:ℕ):ℝ:=(ç α j:ℝ)*W (Ė α n j)
def ú(α:ℝ)(n j:ℕ):ℝ:=(-1:ℝ)^j*eI α n j/Â n
def ÿ(c:ℝ)(α:ℝ)(n:ℕ):â ℕ:=(À (þ α n)).filter (fun j=>c*ä n≤(j:ℝ))
def dI(c:ℝ)(α:ℝ)(n:ℕ):ℝ:=∑j∈ÿ c α n,ú α n j
def Ò(ε:ℝ)(α:ℝ)(n j:ℕ):ℝ:=if eI α n j≤ε*Â n then eI α n j else 0
def ĵ(α:ℝ):ℕ→ℕ|0=>1|1=>ç α 0|j+2=>ç α (j+1)*ĵ α (j+1)+ĵ α j
lemma ap(n:ℕ):0≤Â n:=by
 unfold Â;rcases aK n with rfl|hn;·simp
 ·exact fZ (by exact_mod_cast hn)
lemma oi(α:ℝ)(n j:ℕ):0≤eI α n j:=ō (Ĕ _) (sd _)
lemma pp(α:ℝ)(n j:ℕ):eI α n j≤(ç α j:ℝ)/8:=by have hW:=lC (Ė α n j);have hd:(0:ℝ)≤(ç α j:ℝ):=Ĕ _;unfold eI;nlinarith
lemma ŵ(ε α:ℝ)(n j:ℕ):0≤Ò ε α n j:=by
 unfold Ò;split_ifs with h;·exact oi α n j
 ·exact nC
lemma bT(ε:ℝ)(ś:0≤ε)(α:ℝ)(n j:ℕ):Ò ε α n j≤ε*Â n:=by
 unfold Ò;split_ifs with h;·exact h
 ·exact ō ś (ap n)
lemma Ţ(ε α:ℝ)(n j:ℕ):0≤Ò ε α n j/Â n:=cp (ŵ ε α n j) (ap n)
lemma aA(ε:ℝ)(ś:0≤ε)(α:ℝ)(n j:ℕ):Ò ε α n j/Â n≤ε:=by
 rcases(ap n).lt_or_eq with h|h;·rw[ď h];exact bT ε ś α n j
 ·rw[←h,zS];exact ś
lemma dB(j:ℕ):á fun α:ℝ=>ù α j:=by
 induction j with
 |zero=>exact(aP:á fun α:ℝ=>α)
 |succ j ih=>
  have h:(fun α:ℝ=>ù α (j+1))=fun α:ℝ=>ar (ù α j)⁻¹:=by funext α;rw[j4];rfl
  rw[h];exact ih.inv.fract
lemma f7(j:ℕ):á fun α:ℝ=>(ç α j:ℝ):=by
 have h:(fun α:ℝ=>(ç α j:ℝ))=(fun z:ℤ=>(z.toNat:ℝ))∘fun α:ℝ=>⌊(ù α j)⁻¹⌋:=by funext α;rfl
 rw[h];exact vW.comp ((dB j).inv.floor)
lemma sn(j:ℕ):á fun α:ℝ=>ň α j:=by unfold ň;exact e8 _ fun i _=>dB i
lemma po(n j:ℕ):á fun α:ℝ=>Ė α n j:=by unfold Ė;exact(Ö.mul (sn j)).fract
lemma eH:á W:=by unfold W;exact(ys.mul (Ö.sub ys)).div Ö
lemma lL(n j:ℕ):á fun α:ℝ=>eI α n j:=by unfold eI;exact(f7 j).mul (eH.comp (po n j))
lemma Ć(ε:ℝ)(n j:ℕ):á fun α:ℝ=>Ò ε α n j:=by unfold Ò;exact my (fE (lL n j) Ö) (lL n j) Ö
lemma rN(n j:ℕ):á fun α:ℝ=>ā α n j:=by
 induction j with
 |zero=>
  have h:(fun α:ℝ=>ā α n 0)=fun _:ℝ=>n:=by funext α;rfl
  rw[h];exact Ö
 |succ j ih=>
  have ai:á fun α:ℝ=>((ā α n j:ℕ):ℝ):=(vW (f:=fun m:ℕ=>(m:ℝ))).comp ih;have h:(fun α:ℝ=>ā α n (j+1))=fun α:ℝ=>(⌊((ā α n j:ℕ):ℝ)*ù α j⌋).toNat:=by funext α;rfl
  rw[h];exact(vW (f:=SD)).comp ((ai.mul (dB j)).floor)
lemma vD{s:Ļ ℕ}{m:ℕ}(hm:0< m):sInf s=m↔(m∈s∧∀k,k< m→k∉s):=by
 constructor;·intro h;have oo:s.Nonempty:=Nat.nonempty_of_pos_sInf (by rw[h];exact hm);refine⟨h▸zX oo,fun k hk=>Nat.notMem_of_lt_sInf (by rw[h];exact hk)⟩
 ·rintro⟨h1,h2⟩;refine vg (xk h1) ?_;by_contra kB;push_neg at kB;exact h2 _ kB (zX ⟨m,h1⟩)
lemma i2(n:ℕ):á fun α:ℝ=>þ α n:=by
 have hz:∀k:ℕ,Í {α:ℝ|ā α n k=0}:=by intro k;have h:{α:ℝ|ā α n k=0}=(fun α:ℝ=>ā α n k)⁻¹'{0}:=rfl;rw[h];exact rN n k trivial
 refine measurable_to_countable' fun m=>?_;rcases aK m with rfl|hm
 ·have gg:(fun α:ℝ=>þ α n)⁻¹'{0}={α:ℝ|ā α n 0=0}∪⋂k:ℕ,{α:ℝ|ā α n k=0}ᶜ:=by ext α;simp only[υ,dv,jD,ł,d5,Č,þ];rw[Nat.sInf_eq_zero,w7];simp only[Č]
  rw[gg];exact(hz 0).union (kb fun k=>(hz k).compl)
 ·have gg:(fun α:ℝ=>þ α n)⁻¹'{m}={α:ℝ|ā α n m=0}∩⋂k:ℕ,⋂_:k< m,{α:ℝ|ā α n k=0}ᶜ:=by ext α;simp only[υ,dv,į,ł,d5,Č,þ];rw[vD hm];simp only[Č]
  rw[gg];exact(hz m).inter (kb fun k=>kb fun _=>(hz k).compl)
lemma ϱ(c:ℝ)(n j:ℕ):Í {α:ℝ|j∈ÿ c α n}:=by
 by_cases hc:c*ä n≤(j:ℝ)
 ·have h:{α:ℝ|j∈ÿ c α n}=(fun α:ℝ=>þ α n)⁻¹'{m:ℕ|j< m}:=by ext α;simp only[Č,υ,ÿ,ê,à];simp[hc]
  rw[h];exact i2 n trivial
 ·have h:{α:ℝ|j∈ÿ c α n}=(∅:Ļ ℝ):=by ext α;simp only[Č,cB,ÿ,ê,à];simp[hc]
  rw[h];exact MeasurableSet.empty
lemma rG(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ):þ α n≤n:=xk (j1 α Ŭ Ŀ n)
lemma dU(c α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ):ÿ c α n⊆À (n+1):=by intro j hj;have h1:j∈À (þ α n):=d2 j hj;have h2:=à.mp h1;have h3:=rG α Ŭ Ŀ n;exact à.mpr (by omega)
lemma î:ĥ (volume.restrict (Á (0:ℝ) 1)):=by constructor;rw[ϝ,û];simp
lemma bt:∀ᵐα∂(volume.restrict (Á (0:ℝ) 1)),ý α:=by
 refine ae_restrict_of_ae ?_;have hc:(iu ((↑):ℚ→ℝ)).Countable:=eB _;have h0:volume (iu ((↑):ℚ→ℝ))=0:=hc.measure_zero volume;have gg:{x:ℝ|¬ý x}=iu ((↑):ℚ→ℝ):=by ext x;simp[ý]
 rw[Q0,gg];exact h0
def ò(c ε:ℝ)(α:ℝ)(n j:ℕ):ℝ:=if j∈ÿ c α n then Ò ε α n j/Â n else 0
def Ë(c ε:ℝ)(α:ℝ)(n j:ℕ):ℝ:=ò c ε α n j-∫β in Á (0:ℝ) 1,ò c ε β n j
lemma ť(c ε:ℝ)(n j:ℕ):á fun α:ℝ=>ò c ε α n j:=by unfold ò;exact my (ϱ c n j) ((Ć ε n j).div Ö) Ö
lemma ŧ(c ε:ℝ)(ś:0≤ε)(α:ℝ)(n j:ℕ):|ò c ε α n j|≤ε:=by
 unfold ò;split_ifs with h;·rw[è (Ţ ε α n j)];exact aA ε ś α n j
 ·simpa using ś
lemma Ğ{f:ℝ→ℝ}(hf:á f){M:ℝ}(hM:∀α,|f α|≤M):ö f (volume.restrict (Á (0:ℝ) 1)):=by haveI:=î;refine sf.mp (sO hf.aestronglyMeasurable M ?_);exact Ê fun α=>by rw[ß];exact hM α
lemma it(c ε:ℝ)(ś:0≤ε)(n j:ℕ):|∫α in Á (0:ℝ) 1,ò c ε α n j|≤ε:=by haveI:=î;have h:=bK (μ:=volume.restrict (Á (0:ℝ) 1)) (C:=ε) (f:=fun α:ℝ=>ò c ε α n j) (Ê fun α=>by rw[ß];exact ŧ c ε ś α n j);simpa[ß]using h
lemma Η(c ε:ℝ)(n j:ℕ):á fun α:ℝ=>Ë c ε α n j:=by unfold Ë;exact(ť c ε n j).sub Ö
lemma ϊ(c ε:ℝ)(ś:0≤ε)(α:ℝ)(n j:ℕ):|Ë c ε α n j|≤2*ε:=by have h1:=cL.mp (ŧ c ε ś α n j);have h2:=cL.mp (it c ε ś n j);unfold Ë;rw[cL];constructor<;>linarith[h1.1,h1.2,h2.1,h2.2]
lemma dX(c ε:ℝ)(ś:0≤ε)(n j k:ℕ):ö (fun α:ℝ=>Ë c ε α n j*Ë c ε α n k) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ ((Η c ε n j).mul (Η c ε n k)) (M:=(2*ε)*(2*ε)) ?_;intro α;rw[ſ];exact Ϙ (ϊ c ε ś α n j) (ϊ c ε ś α n k) (ċ _) (by positivity)
lemma pu{Ω:Type*}[o_ Ω]{μ:õ Ω}[ĥ μ]{f:Ω→ℝ}(hf:ö f μ)(b:ℝ)(Ae:ö (fun ω=>(f ω-b)^2) μ):∫ω,(f ω-∫ω,f ω∂μ)^2∂μ≤∫ω,(f ω-b)^2∂μ:=by
 set m:=∫ω,f ω∂μ with hm;have r4:∀r:ℝ,∫NY:Ω,r∂μ=r:=by intro r;rw[QZ];simp
 have xx:ö (fun ω=>f ω-b) μ:=hf.sub (Ł b);have Lm:ö (fun ω=>2*(m-b)*(f ω-b)) μ:=xx.const_mul _;have CV:ö (fun ω=>(f ω-b)^2-2*(m-b)*(f ω-b)) μ:=Ae.sub Lm;have CW:∫ω,(f ω-b)∂μ=m-b:=by rw[ø hf (Ł b),r4,hm]
 have rq:∫ω,(f ω-m)^2∂μ=(∫ω,(f ω-b)^2∂μ)-2*(m-b)*(m-b)+(m-b)^2:=by
  have e1:∫ω,(f ω-m)^2∂μ=∫ω,((f ω-b)^2-2*(m-b)*(f ω-b)+(m-b)^2)∂μ:=by congr 1;funext ω;ring
  rw[e1,ϡ CV (Ł _),r4,ø Ae Lm,Î,CW]
 rw[rq];nlinarith[dL (m-b)]
section
open Function Topology
namespace A0
lemma nx(μ:õ ℝ)[o9 μ]:al (Ŵ μ):=by
 have mO:ö (fun _:ℝ↦(1:ℂ)) μ:=by fun_prop
 have C_:al (s0 JH μ (innerₗ ℝ) 1):=Nh Real.continuous_probChar (by fun_prop) mO;have pD:Ŵ μ=(s0 JH μ (innerₗ ℝ) 1)∘(fun t:ℝ↦-t):=by funext t;simpa only[bw]using charFun_eq_fourierIntegral (E:=ℝ) (μ:=μ) t
 rw[pD];exact C_.comp continuous_neg
lemma gB(t:ℝ):al (fun ρ:ï ℝ↦Ŵ (ρ:õ ℝ) t):=by rw[continuous_iff_continuousAt];intro ρ;have h:=(EL ℂ).mp (JN:Ç id (y9 ρ) (y9 ρ)) (y' t);simp only[charFun_eq_integral_innerProbChar];exact h
lemma fv(cu:ℕ→ï ℝ)(μ:ï ℝ)(qL:∀t:ℝ,Ç (fun n↦Ŵ (cu n:õ ℝ) t) ì (y9 (Ŵ (μ:õ ℝ) t)))(a b:ℝ):Ç (fun n↦∫t in a..b,1-Ŵ (cu n:õ ℝ) t) ì (y9 (∫t in a..b,1-Ŵ (μ:õ ℝ) t)):=by
 refine He (fun _:ℝ↦2) ?_ ?_ intervalIntegrable_const ?_;·exact Ê fun _↦by fun_prop
 ·exact Ê fun n↦k7 _ fun _ _↦norm_one_sub_charFun_le_two
 ·exact k7 _ fun t _↦ķ.sub (qL t)
lemma kk
    (cu : ℕ → ï ℝ) (μ : ï ℝ)
    (qL : ∀ t : ℝ,
      Ç (fun n ↦ Ŵ (cu n : õ ℝ) t) ì
        (y9 (Ŵ (μ : õ ℝ) t)))
    {ε : ℝ} (ś : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n in ì,
        (cu n : õ ℝ).real {x : ℝ | R < |x|} ≤ ε := by
  have r3 : ContinuousAt (Ŵ (μ : õ ℝ)) 0 :=
    (nx (μ : õ ℝ)).continuousAt
  rcases (Metric.continuousAt_iff.mp r3) (ε / 4) (by positivity) with
    ⟨δ, bF, wB⟩
  let d : ℝ := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have wy : ∀ t ∈ Set.uIoc (-d) d,
      ‖1 - Ŵ (μ : õ ℝ) t‖ ≤ ε / 4 := by
    intro t ht
    have xP : -d < t ∧ t ≤ d := by
      simpa [Set.uIoc_of_le (by linarith : -d ≤ d)] using ht
    have HW : |t| ≤ d := (cL).mpr ⟨xP.1.le, xP.2⟩
    have Fb : dist t 0 < δ := by
      rw [ci, bZ]
      exact HW.trans_lt (by dsimp [d]; linarith)
    have h := wB Fb
    rw [Em] at h
    have h' : ‖Ŵ (μ : õ ℝ) t - 1‖ < ε / 4 := by
      simpa only [charFun_zero,
        isProbabilityMeasure_iff_real.mp inferInstance, z5] using h
    rw [show (1 : ℂ) - Ŵ (μ : õ ℝ) t =
      -(Ŵ (μ : õ ℝ) t - 1) by ring, F_]
    exact h'.le
  have x_ :
      ‖∫ t in -d..d, 1 - Ŵ (μ : õ ℝ) t‖ ≤ ε * d / 2 := by
    calc
      ‖∫ t in -d..d, 1 - Ŵ (μ : õ ℝ) t‖
          ≤ (ε / 4) * |d - (-d)| :=
        Hf wy
      _ = ε * d / 2 := by rw [nD (by linarith : 0 < d - -d)]; ring
  have Be := fv cu μ qL (-d) d
  have AU :
      ‖∫ t in -d..d, 1 - Ŵ (μ : õ ℝ) t‖ < ε * d :=
    x_.trans_lt (by nlinarith)
  have yS :
      ∀ᶠ n in ì,
        ‖∫ t in -d..d, 1 - Ŵ (cu n : õ ℝ) t‖ < ε * d :=
    Be.norm.eventually_lt_const AU
  let R : ℝ := 2 / d
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  filter_upwards [yS] with n hn
  have fj := measureReal_abs_gt_le_integral_charFun
    (μ := (cu n : õ ℝ)) hR
  have H6 : 2 * R⁻¹ = d := by
    dsimp [R]
    field_simp
  have AR : -2 * R⁻¹ = -d := by linarith
  rw [H6, AR] at fj
  exact fj.trans (bE <| calc
    2⁻¹ * R * ‖∫ t in -d..d, 1 - Ŵ (cu n : õ ℝ) t‖
        < 2⁻¹ * R * (ε * d) := Ej hn (by positivity)
    _ = ε := by dsimp [R]; field_simp)
lemma gT(cu:ℕ→ï ℝ)(N:ℕ):xJ {m:õ ℝ|∃n<N,(cu n:õ ℝ)=m}:=by
 induction N with
 |zero=>apply(zj (μ:=(cu 0:õ ℝ))).subset;simp
 |succ N hN=>
  have gg:{m:õ ℝ|∃n<N+1,(cu n:õ ℝ)=m}={m:õ ℝ|∃n<N,(cu n:õ ℝ)=m}∪{(cu N:õ ℝ)}:=by
   ext m;simp only[Č,jD,dv];constructor
   ·rintro⟨n,hn,rfl⟩;rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn|rfl;·exact Or.inl ⟨n,hn,rfl⟩
    ·exact Or.inr rfl
   ·rintro(⟨n,hn,rfl⟩|rfl);·exact⟨n,hn.trans_le (N8 N),rfl⟩
    ·exact⟨N,w8 N,rfl⟩
  rw[gg];exact hN.union (zj (μ:=(cu N:õ ℝ)))
lemma eL(cu:ℕ→ï ℝ)(μ:ï ℝ)(qL:∀t:ℝ,Ç (fun n↦Ŵ (cu n:õ ℝ) t) ì (y9 (Ŵ (μ:õ ℝ) t))):xJ {m:õ ℝ|∃n:ℕ,(cu n:õ ℝ)=m}:=by
 rw[oz];intro ε ś;by_cases zr:ε=∞;·refine⟨∅,isCompact_empty,?_⟩;intro ρ M_;simp[zr]
 have EU:0<ε.toReal:=ENNReal.toReal_pos ś.ne' zr;obtain⟨R,hR,fj⟩:=kk cu μ qL EU;rw[ay]at fj;obtain⟨N,hN⟩:=fj;have Ag:=gT cu N;rw[oz]at Ag;obtain⟨v4,DL,xw⟩:=Ag ε ś;let w3:Ļ ℝ:=Metric.closedBall 0 R;have I':IsCompact w3:=isCompact_closedBall 0 R;have yf:w3ᶜ={x:ℝ|R< |x|}:=by ext x;simp only[w3,d5,Metric.mem_closedBall,Č];rw[ci,bZ];exact tw
 refine⟨v4∪w3,DL.union I',?_⟩;intro ρ JQ;rcases JQ with⟨n,rfl⟩;rcases Gc n N with hn|hn
 ·calc(cu n:õ ℝ) (v4∪w3)ᶜ≤(cu n:õ ℝ) v4ᶜ:=by apply ć;simp
  _≤ε:=xw _ ⟨n,hn,rfl⟩
 ·calc(cu n:õ ℝ) (v4∪w3)ᶜ≤(cu n:õ ℝ) w3ᶜ:=by apply ć;simp
  _=(cu n:õ ℝ) {x:ℝ|R< |x|}:=by rw[yf]
  _≤ε:=by apply(ENNReal.toReal_le_toReal (iR _ _) zr).mp;simpa only[Measure.real]using hN n hn
lemma lf(cu:ℕ→ï ℝ)(μ:ï ℝ)(qL:∀t:ℝ,Ç (fun n↦Ŵ (cu n:õ ℝ) t) ì (y9 (Ŵ (μ:õ ℝ) t))):Ç cu ì (y9 μ):=by
 let S:Ļ (ï ℝ):=iu cu;have HP:xJ {m:õ ℝ|∃ρ∈S,(ρ:õ ℝ)=m}:=by simpa only[S,mem_range,exists_exists_eq_and]using eL cu μ qL
 have Dl:IsCompact (closure S):=isCompact_closure_of_isTightMeasureSet HP;apply Dl.tendsto_nhds_of_unique_mapClusterPt;·exact Ê fun n↦subset_closure (mem_range_self n)
 ·intro ν U9 Dm;obtain⟨ψ,ES,Hu⟩:=Dm.tendsto_subseq;have Do:Ŵ (ν:õ ℝ)=Ŵ (μ:õ ℝ):=by
   funext t;have KO:Ç (fun k↦Ŵ (cu (ψ k):õ ℝ) t) ì (y9 (Ŵ (ν:õ ℝ) t)):=by have hc:Ç (fun ρ:ï ℝ↦Ŵ (ρ:õ ℝ) t) (y9 ν) (y9 (Ŵ (ν:õ ℝ) t)):=(gB t).continuousAt;have h:=hc.comp Hu;exact h
   have KP:Ç (fun k↦Ŵ (cu (ψ k):õ ℝ) t) ì (y9 (Ŵ (μ:õ ℝ) t)):=(qL t).comp ES.tendsto_atTop;exact Hd KO KP
  apply EJ;exact Measure.ext_of_charFun Do
end A0
end
section
open scoped Nat
open Real
namespace A0
open ProbabilityTheory
lemma an(r:ℝ≥0):zV r=(qD r).toMeasure:=by refine Measure.ext_of_singleton fun n=>?_;rw[poissonMeasure_singleton,xj _ _ (vx _)];rfl
end A0
end
section
open scoped Nat
open Real Topology
namespace A0
open ProbabilityTheory
lemma jI(r:ℝ≥0)(n:ℕ):(qD r n).toReal=b2 r n:=by change(É (b2 r n)).toReal=b2 r n;exact Ž EE
lemma ke(r:ℝ≥0)(z:ℂ):zU (fun n:ℕ↦(b2 r n:ℂ)*z^n):=by have Qm:zU (fun n:ℕ↦(((r:ℝ)*‖z‖):ℝ)^n/n !):=QV (((r:ℝ)*‖z‖):ℝ);apply V';apply(Qm.mul_left (Real.exp (-(r:ℝ)))).congr;intro n;rw[b2,cK,ξ,QP,ß];rw[è (by positivity)];rw[b0];ring
lemma ey(r:ℝ≥0)(z:ℂ):ö (fun n:ℕ↦z^n) (zV r):=by
 refine⟨EI.aestronglyMeasurable,?_⟩;rw[hasFiniteIntegral_iff_norm,lintegral_countable'];simp_rw[an,xj _ _ (vx _),QP];have hs:zU (fun n:ℕ↦b2 r n*‖z‖^n):=by simpa only[ξ,QP,cK,ß,è EE]using(ke r z).norm
 calc(∑' n:ℕ,É (‖z‖^n)*qD r n)=∑' n:ℕ,É (b2 r n*‖z‖^n):=by apply tsum_congr;intro n;rw[show qD r n=É (b2 r n)by rfl];rw[←ab (by positivity)];congr 1;ring
 _<∞:=hs.tsum_ofReal_lt_top
lemma mL(r:ℝ≥0)(z:ℂ):∫n:ℕ,z^n∂(zV r)=Complex.exp ((r:ℂ)*(z-1)):=by rw[an,BD _ _ (by rw[←an];exact ey r z)];simp_rw[jI,b2,bx,z7,Complex.ofReal_mul,Complex.ofReal_pow,z6,Complex.ofReal_neg,Complex.ofReal_natCast];rw[show(fun n:ℕ↦Complex.exp (-(r:ℂ))*(r:ℂ)^n/n !*z^n)=(fun n:ℕ↦Complex.exp (-(r:ℂ))*(((r:ℂ)^n/n !)*z^n))by funext n;ring];rw[tsum_mul_left];rw[show(fun n:ℕ↦((r:ℂ)^n/n !)*z^n)=(fun n:ℕ↦(((r:ℂ)*z)^n/n !))by funext n;rw[b0];ring];rw[(QW ((r:ℂ)*z)).tsum_eq];rw[←yw];rw[←qR];congr 1;ring
end A0
end
section
open scoped MeasureTheory
namespace A0
open ProbabilityTheory
def Ϗ(μ:ï ℝ):ℕ→ï ℝ|0=>⟨xI 0,inferInstance⟩|n+1=>⟨(μ:õ ℝ)∗(Ϗ μ n:õ ℝ),inferInstance⟩
@[simp]lemma uR(μ:ï ℝ):(Ϗ μ 0:õ ℝ)=xI 0:=rfl
@[simp]lemma kI(μ:ï ℝ)(n:ℕ):(Ϗ μ (n+1):õ ℝ)=(μ:õ ℝ)∗(Ϗ μ n:õ ℝ):=rfl
lemma jA(μ:ï ℝ)(n:ℕ)(t:ℝ):Ŵ (Ϗ μ n:õ ℝ) t=Ŵ (μ:õ ℝ) t^n:=by induction n with|zero=>simp[gr]|succ n ih=>rw[kI,charFun_conv,ih,fC];exact sI _ _
def ŀ(r:zZ)(μ:ï ℝ):õ ℝ:=Measure.sum fun n:ℕ↦(qD r n)•(Ϗ μ n:õ ℝ)
instance oZ(r:zZ)(μ:ï ℝ):ĥ (ŀ r μ):=by refine⟨?_⟩;rw[ŀ,Measure.sum_apply _ xK];simpa only[iS,measure_univ,Κ,ž]using(qD r).tsum_coe
def ĺ(r:zZ)(μ:ï ℝ):ï ℝ:=⟨ŀ r μ,inferInstance⟩
@[simp]lemma Ű(r:zZ)(μ:ï ℝ):(ĺ r μ:õ ℝ)=ŀ r μ:=rfl
lemma iC(r:zZ)(z:ℂ):(∑' n:ℕ,(b2 r n:ℂ)*z^n)=Complex.exp ((r:ℂ)*(z-1)):=by have h:=mL r z;rw[an,BD _ _ (by rw[←an];exact ey r z)]at h;simpa only[jI,bx]using h
lemma ek(r:zZ)(μ:ï ℝ)(t:ℝ):Ŵ (ĺ r μ:õ ℝ) t=Complex.exp ((r:ℂ)*(Ŵ (μ:õ ℝ) t-1)):=by
 rw[Ű,gr];have Jc:ö (fun x:ℝ↦Complex.exp (t*x*ð)) (ŀ r μ):=by refine(Ł (1:ℝ)).mono (by fun_prop) ?_;filter_upwards with x;rw[BL];simp
 rw[ŀ,integral_sum_measure Jc];calc(∑' n:ℕ,∫x:ℝ,Complex.exp (t*x*ð)∂(qD r n)•(Ϗ μ n:õ ℝ))=∑' n:ℕ,(b2 r n:ℂ)*Ŵ (μ:õ ℝ) t^n:=by apply tsum_congr;intro n;rw[EH,jI,←gr,jA];rfl
 _=Complex.exp ((r:ℂ)*(Ŵ (μ:õ ℝ) t-1)):=iC r (Ŵ (μ:õ ℝ) t)
end A0
end
section
open scoped Real
def kU:õ ℝ:=(É Ú)⁻¹•volume.restrict (Á (-(Ú/2)) (Ú/2))
lemma zo:volume (Á (-(Ú/2)) (Ú/2))=É Ú:=by rw[û];congr 1;ring
lemma t0:É Ú≠0:=(z4.mpr j').ne'
instance kU.isProbabilityMeasure:ĥ kU:=by constructor;rw[kU,iS,ϝ,zo,Κ];exact yv t0 ļ
lemma wk:á fY:=by
 have h:fY=fun x=>Ĵ x/Ę x:=by funext x;rw[Real.tan_eq_sin_div_cos]
 rw[h];exact Bz.div BA
lemma bB(γ:ℝ):á (fun θ:ℝ=>γ*fY θ):=wk.const_mul γ
def Ο(γ:ℝ):õ ℝ:=kU.map (fun θ=>γ*fY θ)
instance Ο.isProbabilityMeasure(γ:ℝ):ĥ (Ο γ):=by unfold Ο;exact aq (bB γ).aemeasurable
lemma sE{γ:ℝ}(z':0<γ)(x:ℝ):((fun θ:ℝ=>γ*fY θ)⁻¹'(uB x))∩Á (-(Ú/2)) (Ú/2)=Ą (-(Ú/2)) (bQ (x/γ)):=by
 have qp:γ*(x/γ)=x:=by field_simp
 ext θ;simp only[į,υ,nN,tB,d6];constructor
 ·rintro⟨kc,h1,h2⟩;refine⟨h1,?_⟩;have HV:fY θ≤x/γ:=by rw[Ů z',sI];exact kc
  calc θ=bQ (fY θ):=(xi h1 h2).symm
  _≤bQ (x/γ):=Real.arctan_mono HV
 ·rintro⟨h1,h2⟩;have kB:bQ (x/γ)<Ú/2:=Real.arctan_lt_pi_div_two _;have NX:θ<Ú/2:=ϻ h2 kB;have HV:fY θ≤x/γ:=by rw[←Real.arctan_le_arctan_iff,xi h1 NX];exact h2
  refine⟨?_,h1,NX⟩;calc γ*fY θ≤γ*(x/γ):=by exact Ä HV z'.le
  _=x:=qp
lemma ou{γ:ℝ}(z':0<γ)(x:ℝ):Ο γ (uB x)=(É Ú)⁻¹*É (bQ (x/γ)+Ú/2):=by have Ic:Í ((fun θ:ℝ=>γ*fY θ)⁻¹'(uB x)):=(bB γ) aC;rw[Ο,cl (bB γ) aC,kU,iS,Ŋ Ic,sE z',Real.volume_Ioc,Κ];congr 2;ring
lemma o0{γ:ℝ}(z':0<γ)(x:ℝ):(Ο γ (uB x)).toReal=1/2+(1/Ú)*bQ (x/γ):=by
 have rr:0≤bQ (x/γ)+Ú/2:=by have:=Real.neg_pi_div_two_lt_arctan (x/γ);linarith
 rw[ou z',ENNReal.toReal_mul,ENNReal.toReal_inv,Ž j'.le,Ž rr];have yO:Ú≠0:=ϫ;field_simp;ring
lemma eX(x:ℝ):(Ο (1/(2*Ú)) (uB x)).toReal=b' x:=by
 have iK:(0:ℝ)<1/(2*Ú):=by positivity
 rw[o0 iK];unfold b';have yO:Ú≠0:=ϫ;congr 2;field_simp
lemma pO{γ:ℝ}(z':0<γ)(x:ℝ):Ο γ {x}=0:=by
 have Ic:Í ((fun θ:ℝ=>γ*fY θ)⁻¹'({x}:Ļ ℝ)):=(bB γ) (measurableSet_singleton x);have Ż:((fun θ:ℝ=>γ*fY θ)⁻¹'({x}:Ļ ℝ))∩Á (-(Ú/2)) (Ú/2)⊆{bQ (x/γ)}:=by
  rintro θ⟨sw,h1,h2⟩;simp only[υ,dv]at sw⊢;have:fY θ=x/γ:=by field_simp;linarith[sw]
  calc θ=bQ (fY θ):=(xi h1 h2).symm
  _=bQ (x/γ):=by rw[this]
 rw[Ο,cl (bB γ) (measurableSet_singleton x),kU,iS,Ŋ Ic,Κ];rw[cV Ż (measure_singleton _),mul_zero]
def bX:ï ℝ:=⟨Ο (1/(2*Ú)),inferInstance⟩
def sg:ℝ:=1/(2*Ú^2)
lemma wU:Ú*sg=1/(2*Ú):=by have yO:Ú≠0:=ϫ;unfold sg;field_simp
def unifIoo:õ ℝ:=volume.restrict (Á (0:ℝ) 1)
instance unifIoo.isProbabilityMeasure:ĥ unifIoo:=by constructor;rw[unifIoo,ϝ,û];simp
def yn(c:ℝ)(b:ℕ→ℝ)(n:ℕ):õ ℝ:=unifIoo.map (fun α=>dI c α n-b n)
lemma gv(j:ℕ):á (fun α:ℝ=>ç α j):=by unfold ç;exact(sJ SD).comp ((dB j).inv.floor)
lemma aT(n j:ℕ):á (fun α:ℝ=>ú α n j):=by unfold ú;exact(Ö.mul (lL n j)).div_const _
lemma qc(c:ℝ)(n M:ℕ):á (fun α:ℝ=>∑j∈À M,if j∈ÿ c α n then ú α n j else 0):=kZ _ fun j _=>my (ϱ c n j) (aT n j) Ö
lemma eG(c:ℝ)(n:ℕ):á (fun α:ℝ=>dI c α n):=by
 refine xE (f:=fun M α=>∑j∈À M,if j∈ÿ c α n then ú α n j else 0) (fun M=>qc c n M) ?_;rw[N0];intro α;refine xd (i₀:=þ α n) ?_;intro M hM;have Ż:ÿ c α n⊆À M:=by intro i hi;have h1:i∈À (þ α n):=bj _ _ hi;simp only[à]at h1⊢;omega
 rw[tL,ry.mpr Ż];rfl
lemma y6(c:ℝ)(b:ℕ→ℝ)(n:ℕ)(x:ℝ):yn c b n (uB x)=volume {α:ℝ|α∈Á (0:ℝ) 1∧dI c α n-b n≤x}:=by have hm:á (fun α:ℝ=>dI c α n-b n):=(eG c n).sub_const _;rw[yn,cl hm aC,unifIoo,Ŋ (hm aC)];congr 1;ext α;simp only[į,υ,nN,Č];tauto
lemma km(c:ℝ)(b:ℕ→ℝ)(AI:ℕ→ï ℝ)(O8:∀n,(AI n:õ ℝ)=yn c b n)(Cg:Ç AI ì (𝓝 bX))(x:ℝ):Ç (fun n:ℕ=>(volume {α:ℝ|α∈Á (0:ℝ) 1∧dI c α n-b n≤x}).toReal) ì (𝓝 (b' x)):=by
 have IC:(bX:õ ℝ) (frontier (uB x))=0:=by rw[frontier_Iic];exact pO (by positivity) x
 have rq:=EK (μs_lim:=Cg) (E:=uB x) IC;have Oe:=(ENNReal.tendsto_toReal (iR (bX:õ ℝ) (uB x))).comp rq;have ti:(fun n:ℕ=>((AI n:õ ℝ) (uB x)).toReal)=fun n:ℕ=>(volume {α:ℝ|α∈Á (0:ℝ) 1∧dI c α n-b n≤x}).toReal:=by funext n;rw[O8 n,y6 c b n x]
 have pC:((bX:õ ℝ) (uB x)).toReal=b' x:=eX x;rw[←ti,←pC];simpa only[tK]using Oe
def Ã(x:ℝ):ℝ:=1/(2*Ú^2*x^2)
def Ø:õ ℝ:=volume.withDensity (fun x=>É (Ã x))
end
namespace C0
section
variable{Ω:Type*}[o_ Ω]
lemma lM{P:õ Ω}[ĥ P]{f:Ω→ℝ}(hint:ö (fun ω=>f ω^2) P){M:ℝ}(hM:(∫ω,f ω^2∂P)≤M){ε:ℝ}(ś:0<ε):P {ω|ε≤|f ω|}≤É (M/ε^2):=by
 have gg:{ω|ε≤|f ω|}={ω|ε^2≤f ω^2}:=by
  ext ω;simp only[Č];constructor;·intro h;nlinarith[yq (f ω),ċ (f ω)]
  ·intro h;by_contra ki;push_neg at ki;nlinarith[yq (f ω),ċ (f ω)]
 have OZ:=mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun ω=>f ω^2) (Ê fun ω=>dL (f ω)) hint (ε^2);have qK:P.real {ω|ε^2≤f ω^2}≤M/ε^2:=by rw[Ů (by positivity)];nlinarith[OZ,hM]
 have h1:P {ω|ε^2≤f ω^2}=É (P.real {ω|ε^2≤f ω^2}):=by rw[Ϸ,rp (iR P _)]
 rw[gg,h1];exact ų qK
lemma oJ{P:õ Ω}[ĥ P]{X Y:Ω→ℝ}(hX:á X)(hY:á Y)(hint:ö (fun ω=>(X ω-Y ω)^2) P){δ:ℝ}(bF:0≤δ)(EA:(∫ω,(X ω-Y ω)^2∂P)≤δ^3):levyProkhorovDist (P.map X) (P.map Y)≤δ:=by
 haveI:ĥ (P.map X):=aq hX.aemeasurable;haveI:ĥ (P.map Y):=aq hY.aemeasurable;refine levyProkhorovDist_le_of_forall_le _ _ bF ?_;intro ε B Gh hB;have sx:0<ε:=ϻ bF Gh;have yV:δ^3/ε^2≤ε:=by rw[ď (by positivity)];nlinarith[ō (w4.mpr Gh.le) (by positivity:(0:ℝ)≤ε^2+ε*δ+δ^2)]
 have fj:P {ω|ε≤|X ω-Y ω|}≤É ε:=(lM hint EA sx).trans (ų yV);rw[cl hX hB];have Ż:X⁻¹' B⊆Y⁻¹'(o6 ε B)∪{ω|ε≤|X ω-Y ω|}:=by
  intro ω SH;by_cases hd:ε≤|X ω-Y ω|;·exact Or.inr hd
  ·refine Or.inl ?_;simp only[υ];rw[Metric.mem_thickening_iff];refine⟨X ω,SH,?_⟩;rw[ci,b1];exact tw.mp hd
 calc P (X⁻¹' B)≤P (Y⁻¹'(o6 ε B)∪{ω|ε≤|X ω-Y ω|}):=ć Ż
 _≤P (Y⁻¹'(o6 ε B))+P {ω|ε≤|X ω-Y ω|}:=fI _ _
 _≤(P.map Y) (o6 ε B)+É ε:=by rw[cl hY Metric.isOpen_thickening.measurableSet];exact tz nC fj
end
lemma pK{X:Type*}[PseudoMetricSpace X](P:ℕ→ℕ→X)(z:X)(η:ℕ→ℝ)(xN:Ç η ì (𝓝 0))(hP:∀k,∀ᶠn in ì,dist (P k n) z≤η k):∃κ:ℕ→ℕ,Ç (fun n=>P (κ n) n) ì (𝓝 z):=by
 classical
  have rq:∀m:ℕ,∃kN:ℕ×ℕ,∀n:ℕ,kN.2≤n→dist (P kN.1 n) z≤1/((m:ℝ)+1):=by
   intro m;have hm:(0:ℝ)<1/((m:ℝ)+1):=by positivity
   obtain⟨k,hk⟩:=(s1.mp xN _ hm).exists;rw[ci,bZ]at hk;obtain⟨N,hN⟩:=ay.mp (hP k);exact⟨(k,N),fun n hn=>(hN n hn).trans ((vh _).trans hk.le)⟩
  choose kN Ty using rq;set M:ℕ→ℕ:=fun m=>(kN m).2+m with hM;have J0:∀n:ℕ,∃m:ℕ,n<M m:=by intro n;refine⟨n+1,?_⟩;simp only[hM];omega
  refine⟨fun n=>(kN (Nat.find (J0 n)-1)).1,?_⟩;rw[s1];intro δ bF;obtain⟨m,hm⟩:=exists_nat_one_div_lt bF;refine ay.mpr ⟨(À (m+1)).sup M,fun n hn=>?_⟩;have Lf:m<Nat.find (J0 n):=by rw[Nat.lt_find_iff];intro i hi;have VS:M i≤n:=È (x3 (f:=M) (à.mpr (EF hi))) hn;omega
  set j:=Nat.find (J0 n)with hj;have ū:M (j-1)≤n:=En.mp (Nat.find_min (J0 n) (show j-1<j by omega));have Ut:M (j-1)=(kN (j-1)).2+(j-1):=rfl;have PZ:(kN (j-1)).2≤n:=by omega
  have hd:=Ty (j-1) n PZ;have Tm:m≤j-1:=by omega
  have jZ:1/(((j-1:ℕ):ℝ)+1)≤1/((m:ℝ)+1):=by refine cA (by positivity) ?_;have:(m:ℝ)≤((j-1:ℕ):ℝ):=au.mpr Tm;linarith
  calc dist (P (kN (j-1)).1 n) z≤1/(((j-1:ℕ):ℝ)+1):=hd
  _≤1/((m:ℝ)+1):=jZ
  _<δ:=hm
def ũ(c ε:ℝ)(α:ℝ)(n:ℕ):ℝ:=∑j∈ÿ c α n,(-1:ℝ)^j*Ò ε α n j/Â n
def Ϧ(c ε:ℝ)(α:ℝ)(n:ℕ):ℝ:=∑j∈ÿ c α n,(-1:ℝ)^j*(eI α n j-Ò ε α n j)/Â n
lemma gn(c ε α:ℝ)(n:ℕ):dI c α n=Ϧ c ε α n+ũ c ε α n:=by simp only[dI,Ϧ,ũ,←Ŕ];refine Û rfl fun j _=>?_;simp only[ú];ring
lemma gI(c ε:ℝ)(n:ℕ):á (fun α:ℝ=>ũ c ε α n):=by
 refine xE (f:=fun M α=>∑j∈À M,if j∈ÿ c α n then(-1:ℝ)^j*Ò ε α n j/Â n else 0) (fun M=>kZ _ fun j _=>my (ϱ c n j) (((Ć ε n j).const_mul ((-1:ℝ)^j)).div_const _) Ö) ?_;rw[N0];intro α;refine xd (i₀:=þ α n) ?_;intro M hM;have Ż:ÿ c α n⊆À M:=by intro i hi;have h1:i∈À (þ α n):=bj _ _ hi;simp only[à]at h1⊢;omega
 rw[tL,ry.mpr Ż];rfl
lemma gR(c ε:ℝ)(n:ℕ):á (fun α:ℝ=>Ϧ c ε α n):=by
 have h:(fun α:ℝ=>Ϧ c ε α n)=fun α:ℝ=>dI c α n-ũ c ε α n:=by funext α;rw[gn c ε α n];ring
 rw[h];exact(eG c n).sub (gI c ε n)
lemma o3(c ε:ℝ)(ś:0≤ε)(n:ℕ):∀ᵐα∂unifIoo,|ũ c ε α n|≤((n:ℝ)+1)*ε:=by
 simp only[unifIoo];filter_upwards[Ź ó,bt]with α Ŭ Ŀ;have Ż:=dU c α Ŭ Ŀ n;have dE:∀j:ℕ,|(-1:ℝ)^j*Ò ε α n j/Â n|≤ε:=by
  intro j;have d3:|(-1:ℝ)^j*Ò ε α n j/Â n|=Ò ε α n j/Â n:=by rw[tA,ſ,nM,jC,xH,pW,aZ,è (ŵ ε α n j),è (ap n)]
  rw[d3];exact aA ε ś α n j
 calc|ũ c ε α n|≤∑j∈ÿ c α n,|(-1:ℝ)^j*Ò ε α n j/Â n|:=dw _ _
 _≤∑_j∈ÿ c α n,ε:=æ fun j _=>dE j
 _≤∑_j∈À (n+1),ε:=ş Ż fun _ _ _=>ś
 _=((n:ℝ)+1)*ε:=by simp[ą,Ĉ]
lemma rL(c ε:ℝ)(ś:0≤ε)(n:ℕ):MemLp (fun α:ℝ=>ũ c ε α n) 2 unifIoo:=sO (gI c ε n).aestronglyMeasurable (((n:ℝ)+1)*ε) (by filter_upwards[o3 c ε ś n]with α h;rwa[ß])
lemma jX(c ε:ℝ)(ś:0≤ε)(n:ℕ)(b:ℝ):ö (fun α:ℝ=>(ũ c ε α n-b)^2) unifIoo:=by have h:=((rL c ε ś n).sub (memLp_const b)).integrable_sq;simpa using h
def Ϣ(c ε:ℝ)(n:ℕ):ℝ:=∫α,ũ c ε α n∂unifIoo
def gD(c ε:ℝ)(n:ℕ):ï ℝ:=⟨unifIoo.map (fun α=>dI c α n-Ϣ c ε n),aq ((eG c n).sub_const _).aemeasurable⟩
def cQ(c ε:ℝ)(n:ℕ):ï ℝ:=⟨unifIoo.map (fun α=>Ϧ c ε α n),aq (gR c ε n).aemeasurable⟩
lemma kR(c ε:ℝ)(ś:0≤ε)(n:ℕ){δ:ℝ}(bF:0≤δ)(HH:(∫α,(ũ c ε α n-Ϣ c ε n)^2∂unifIoo)≤δ^3):dist (nI (gD c ε n)) (nI (cQ c ε n))≤δ:=by
 have J3:∀α:ℝ,((fun α:ℝ=>dI c α n-Ϣ c ε n) α-(fun α:ℝ=>Ϧ c ε α n) α)^2=(ũ c ε α n-Ϣ c ε n)^2:=by intro α;simp only;rw[gn c ε α n];ring_nf
 have hint:ö (fun α:ℝ=>((dI c α n-Ϣ c ε n)-Ϧ c ε α n)^2) unifIoo:=by refine(jX c ε ś n (Ϣ c ε n)).congr ?_;filter_upwards with α;exact(J3 α).symm
 have EA:(∫α,((dI c α n-Ϣ c ε n)-Ϧ c ε α n)^2∂unifIoo)≤δ^3:=by rw[Ĺ (Ê J3)];exact HH
 rw[Nq];exact oJ ((eG c n).sub_const _) (gR c ε n) hint bF EA
end C0
section
open scoped Real FourierTransform
namespace D5
lemma qm{E:Type*}[JJ E][Wb ℝ E](f:ℝ→E):(∫x:ℝ,f (-x))=∫x:ℝ,f x:=(Measure.measurePreserving_neg (volume:õ ℝ)).integral_comp (SE ℝ).measurableEmbedding f
lemma ed{f:ℝ→ℝ}(hf:∀x,f (-x)=-f x):(∫x:ℝ,f x)=0:=by have h:=qm f;simp_rw[hf]at h;rw[integral_neg]at h;linarith
def dm(x:ℝ):ℝ:=max (1-|x|) 0
lemma oa(x:ℝ):0≤dm x:=Ũ _ _
lemma AK:dm 0=1:=by simp[dm]
lemma BT(x:ℝ):dm (-x)=dm x:=by simp[dm]
lemma jH{x:ℝ}(hx:1≤|x|):dm x=0:=Ek (by linarith)
lemma bG:al dm:=by unfold dm;fun_prop
lemma qq:HasCompactSupport dm:=by apply HasCompactSupport.intro (isCompact_Icc (a:=(-1:ℝ)) (b:=1));intro x hx;have h:¬(|x|≤1):=fun h=>hx (mW.mpr (cL.mp h));exact jH (bE (tw.mp h))
lemma lS:ö dm:=bG.integrable_of_hasCompactSupport qq
lemma py(b:ℝ):ö (fun v:ℝ=>Ę (b*v)*dm v):=by
 refine Ū lS (by(have:=bG;fun_prop)) (k7 _ fun v=>?_);rw[ß,ſ,è (oa v)];calc|Ę (b*v)| *dm v≤1*dm v:=Ð (nF _) (oa v)
 _=dm v:=aZ _
lemma pw(b:ℝ):ö (fun v:ℝ=>Ĵ (b*v)*dm v):=by
 refine Ū lS (by(have:=bG;fun_prop)) (k7 _ fun v=>?_);rw[ß,ſ,è (oa v)];calc|Ĵ (b*v)| *dm v≤1*dm v:=Ð (nE _) (oa v)
 _=dm v:=aZ _
lemma q9(b:ℝ):(∫v:ℝ,Ĵ (b*v)*dm v)=0:=by refine ed fun x=>?_;rw[BT,Ei,nO,J9]
lemma q_(b:ℝ)(hb:b≠0):(∫v:ℝ,Ę (b*v)*dm v)=2*(1-Ę b)/b^2:=by
 have IW:(b:ℝ)^2≠0:=F9 2 hb;have hF:∀x:ℝ,ϛ (fun y:ℝ=>(1+y)*Ĵ (b*y)/b+Ę (b*y)/b^2) (Ę (b*x)*(1+x)) x:=by
  intro x;have h1:ϛ (fun y:ℝ=>b*y) b x:=by simpa using(du x).const_mul b
  have h2:ϛ (fun y:ℝ=>Ĵ (b*y)) (Ę (b*x)*b) x:=h1.sin;have h3:ϛ (fun y:ℝ=>Ę (b*y)) (-Ĵ (b*x)*b) x:=h1.cos;have h4:ϛ (fun y:ℝ=>1+y) 1 x:=by simpa using(du x).const_add 1
  have h5:=((h4.mul h2).div_const b).add (h3.div_const (b^2));convert! h5 using 1;field_simp;ring
 have hG:∀x:ℝ,ϛ (fun y:ℝ=>(1-y)*Ĵ (b*y)/b-Ę (b*y)/b^2) (Ę (b*x)*(1-x)) x:=by
  intro x;have h1:ϛ (fun y:ℝ=>b*y) b x:=by simpa using(du x).const_mul b
  have h2:ϛ (fun y:ℝ=>Ĵ (b*y)) (Ę (b*x)*b) x:=h1.sin;have h3:ϛ (fun y:ℝ=>Ę (b*y)) (-Ĵ (b*x)*b) x:=h1.cos;have h4:ϛ (fun y:ℝ=>1-y) (-1) x:=by simpa using(du x).const_sub 1
  have h5:=((h4.mul h2).div_const b).sub (h3.div_const (b^2));convert! h5 using 1;field_simp;ring
 have jY:∀v:ℝ,v∉Ą (-1:ℝ) 1→Ę (b*v)*dm v=0:=by
  intro v hv;have EY:1≤|v|:=by
   rcases gF v (-1)with h|h;·rw[v8 (by linarith)];linarith
   ·have h1:1<v:=by by_contra hc;exact hv (d6.mpr ⟨h,g2.mp hc⟩)
    rw[è (by linarith)];linarith
  rw[jH EY,mul_zero]
 rw[←setIntegral_eq_integral_of_forall_compl_eq_zero jY,←ϐ (by norm_num:(-1:ℝ)≤1),←Hj (a:=(-1:ℝ)) (b:=(0:ℝ)) (c:=(1:ℝ)) ((by(have:=bG;fun_prop):al fun v:ℝ=>Ę (b*v)*dm v).intervalIntegrable _ _) ((by(have:=bG;fun_prop):al fun v:ℝ=>Ę (b*v)*dm v).intervalIntegrable _ _)];have e1:(∫v in(-1:ℝ)..0,Ę (b*v)*dm v)=∫v in(-1:ℝ)..0,Ę (b*v)*(1+v):=by
  refine c9 fun v hv=>?_;rw[g3 (by norm_num:(-1:ℝ)≤0)]at hv;have gf:dm v=1+v:=by rw[dm,v8 hv.2,yB (by linarith[hv.1])];ring
  rw[gf]
 have e2:(∫v in(0:ℝ)..1,Ę (b*v)*dm v)=∫v in(0:ℝ)..1,Ę (b*v)*(1-v):=by
  refine c9 fun v hv=>?_;rw[g3 (by norm_num:(0:ℝ)≤1)]at hv;have gf:dm v=1-v:=by rw[dm,è hv.1,yB (by linarith[hv.2])]
  rw[gf]
 rw[e1,e2,ώ (fun x _=>hF x) ((by(have:=bG;fun_prop):al fun x:ℝ=>Ę (b*x)*(1+x)).intervalIntegrable _ _),ώ (fun x _=>hG x) ((by(have:=bG;fun_prop):al fun x:ℝ=>Ę (b*x)*(1-x)).intervalIntegrable _ _)];simp only[Real.sin_zero,Real.cos_zero,mul_zero,ž,kr,bZ,qA,ko,zero_mul,F7,vv,nO,Ei];field_simp;ring
def a'(u:ℝ):ℝ:=(1-Ę u)/u^2
lemma uQ(u:ℝ):0≤a' u:=by unfold a';exact cp (by linarith[xh u]) (dL u)
lemma x4(u:ℝ):a' u≤4*(1+u^2)⁻¹:=by
 rcases sL u 0 with rfl|hu;·simp[a']
 have JT:(0:ℝ)<u^2:=by positivity
 have nZ:(0:ℝ)<1+u^2:=by positivity
 have RL:Ę u≤1:=xh u;have RK:(-1:ℝ)≤Ę u:=By u;have Rg:1-u^2/2≤Ę u:=v9;have rq:(1-Ę u)*(1+u^2)≤4*u^2:=by
  rcases gF (u^2) 2 with h|h;·nlinarith
  ·nlinarith
 have r1:4*(1+u^2)⁻¹=4/(1+u^2):=by rw[Ų]
 rw[a',r1,ŝ JT nZ];linarith[rq]
lemma rM:á a':=by unfold a';fun_prop
lemma rX:ö a':=by refine Ū (ch.const_mul 4) rM.aestronglyMeasurable (k7 _ fun u=>?_);rw[ß,è (uQ u)];exact x4 u
lemma un(w:ℝ)(hw:w≠0):𝓕 (fun x:ℝ=>(dm x:ℂ)) w=((2*a' (2*Ú*w):ℝ):ℂ):=by
 have hb:(2*Ú*w)≠0:=dt (dt rs ϫ) hw;set b:ℝ:=2*Ú*w with wH;rw[gM];have wy:∀v:ℝ,(Complex.exp ((↑(-2*Ú*v*w):ℂ)*ð)•((dm v:ℝ):ℂ))=((Ę (b*v)*dm v:ℝ):ℂ)-((Ĵ (b*v)*dm v:ℝ):ℂ)*ð:=by
  intro v;have r1:(-2*Ú*v*w:ℝ)=-(b*v):=by rw[wH];ring
  rw[r1,Κ,uF,←tF,←tE,vv,nO];push_cast;ring
 have h1:ö (fun v:ℝ=>((Ę (b*v)*dm v:ℝ):ℂ)):=(py b).ofReal;have h2:ö (fun v:ℝ=>((Ĵ (b*v)*dm v:ℝ):ℂ)*ð):=((pw b).ofReal).mul_const ð;have Pz:(∫v:ℝ,((Ę (b*v)*dm v:ℝ):ℂ))=((∫v:ℝ,Ę (b*v)*dm v:ℝ):ℂ):=ĳ;have Py:(∫v:ℝ,((Ĵ (b*v)*dm v:ℝ):ℂ))=((∫v:ℝ,Ĵ (b*v)*dm v:ℝ):ℂ):=ĳ;simp_rw[wy];rw[ø h1 h2,xb,Pz,Py,q_ b hb,q9 b];simp only[Complex.ofReal_zero,zero_mul,bZ];norm_cast;rw[a'];ring
lemma wZ:∀ᵐw:ℝ,w≠0:=by rw[Q0];simp
lemma px:ö (𝓕 fun x:ℝ=>(dm x:ℂ)):=by
 have FK:∀ᵐw:ℝ,(((2*a' (2*Ú*w):ℝ):ℂ))=𝓕 (fun x:ℝ=>(dm x:ℂ)) w:=by filter_upwards[wZ]with w hw using(un w hw).symm
 refine Integrable.congr ?_ FK;exact((rX.comp_mul_left' (dt rs ϫ)).const_mul 2).ofReal
lemma tb:(∫u:ℝ,a' u)=Ú:=by
 have lr:𝓕⁻ (𝓕 fun x:ℝ=>(dm x:ℂ)) 0=((dm 0:ℝ):ℂ):=(lS.ofReal).fourierInv_fourier_eq px (bN.comp bG).continuousAt;rw[Real.fourierInv_eq]at lr;simp only[inner_zero_right,AddChar.map_zero_eq_one,one_smul,AK,z5]at lr;have FK:∀ᵐw:ℝ,𝓕 (fun x:ℝ=>(dm x:ℂ)) w=(((2*a' (2*Ú*w):ℝ):ℂ)):=by filter_upwards[wZ]with w hw using un w hw
 have ai:(∫w:ℝ,((2*a' (2*Ú*w):ℝ):ℂ))=((∫w:ℝ,2*a' (2*Ú*w):ℝ):ℂ):=ĳ;rw[Ĺ FK,ai]at lr;have qK:(∫w:ℝ,2*a' (2*Ú*w))=1:=by exact_mod_cast lr
 rw[Î,vj a' (2*Ú)]at qK;have yO:(0:ℝ)<2*Ú:=by positivity
 rw[nD (Vg.mpr yO),Κ]at qK;field_simp at qK;linarith
lemma mM:(∫u:ℝ,(1-Ę u)/u^2)=Ú:=tb
lemma gd:ö (fun x:ℝ=>Real.exp (-|x|)):=by
 rw[←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ))];refine integrableOn_union.mpr ⟨?_,?_⟩;·refine(integrableOn_exp_Iic (0:ℝ)).congr_fun (fun x hx=>?_) aC;show Real.exp x=Real.exp (-|x|);rw[v8 hx,Vd]
 ·refine(Br (0:ℝ)).congr_fun (fun x hx=>?_) et;show Real.exp (-x)=Real.exp (-|x|);rw[è (bE hx)]
lemma lQ(b:ℝ):(∫x in x1 (0:ℝ),Ę (b*x)*Real.exp (-x))=1/(1+b^2):=by
 have hd:(0:ℝ)<1+b^2:=by positivity
 have tk:∀x∈Ici (0:ℝ),ϛ (fun y:ℝ=>Real.exp (-y)*(b*Ĵ (b*y)-Ę (b*y))/(1+b^2)) (Ę (b*x)*Real.exp (-x)) x:=by
  intro x _;have h1:ϛ (fun y:ℝ=>Real.exp (-y)) (-Real.exp (-x)) x:=by simpa using(hasDerivAt_neg' x).exp
  have h2:ϛ (fun y:ℝ=>b*y) b x:=by simpa using(du x).const_mul b
  have h3:ϛ (fun y:ℝ=>Ĵ (b*y)) (Ę (b*x)*b) x:=h2.sin;have h4:ϛ (fun y:ℝ=>Ę (b*y)) (-Ĵ (b*x)*b) x:=h2.cos;have h5:=((h1.mul ((h3.const_mul b).sub h4)).div_const (1+b^2));convert! h5 using 1;simp only[N6];field_simp;ring
 have hint:é (fun x:ℝ=>Ę (b*x)*Real.exp (-x)) (x1 0):=by
  refine Ū (Br (0:ℝ)) (by fun_prop) (k7 _ fun x=>?_);rw[ß,ſ,è (cU _).le];calc|Ę (b*x)| *Real.exp (-x)≤1*Real.exp (-x):=Ð (nF _) (cU _).le
  _=Real.exp (-x):=aZ _
 have Cj:Ç (fun y:ℝ=>Real.exp (-y)*(b*Ĵ (b*y)-Ę (b*y))/(1+b^2)) ì (𝓝 0):=by
  refine squeeze_zero_norm (fun y=>?_) (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((|b|+1)/(1+b^2)));have h1:|b*Ĵ (b*y)|≤|b|:=by
   rw[ſ];calc|b| *|Ĵ (b*y)|≤|b| *1:=Ä (nE _) (ċ b)
   _=|b|:=ž _
  have h2:|Ę (b*y)|≤1:=nF _;have h3:=iQ (b*Ĵ (b*y)) (-Ę (b*y));rw[←QO,jC]at h3;have u2:|b*Ĵ (b*y)-Ę (b*y)|≤|b|+1:=by linarith
  rw[ß,tA,ſ,è (cU _).le,nD hd,v5];gcongr
 have lo:=integral_Ioi_of_hasDerivAt_of_tendsto' tk hint Cj;rw[lo];norm_num;rw[neg_div,Vd,jB]
lemma nn(b:ℝ):(∫x:ℝ,Ę (b*x)*Real.exp (-|x|))=2/(1+b^2):=by
 have tl:(∫x:ℝ,Ę (b*x)*Real.exp (-|x|))=∫x:ℝ,Ę (b*|x|)*Real.exp (-|x|):=by
  refine Ĺ (Ê fun x=>?_);show Ę (b*x)*Real.exp (-|x|)=Ę (b*|x|)*Real.exp (-|x|);rcases abs_cases x with⟨h,_⟩|⟨h,_⟩;·rw[h]
  ·rw[h,Ei,vv]
 have d3:(∫x:ℝ,Ę (b*|x|)*Real.exp (-|x|))=2*∫x in x1 (0:ℝ),Ę (b*x)*Real.exp (-x):=integral_comp_abs (f:=fun y:ℝ=>Ę (b*y)*Real.exp (-y));rw[tl,d3,lQ b];ring
lemma lV(b:ℝ):ö (fun v:ℝ=>Ę (b*v)*Real.exp (-|v|)):=by
 refine Ū gd (by fun_prop) (k7 _ fun v=>?_);rw[ß,ſ,è (cU _).le];calc|Ę (b*v)| *Real.exp (-|v|)≤1*Real.exp (-|v|):=Ð (nF _) (cU _).le
 _=Real.exp (-|v|):=aZ _
lemma lT(b:ℝ):ö (fun v:ℝ=>Ĵ (b*v)*Real.exp (-|v|)):=by
 refine Ū gd (by fun_prop) (k7 _ fun v=>?_);rw[ß,ſ,è (cU _).le];calc|Ĵ (b*v)| *Real.exp (-|v|)≤1*Real.exp (-|v|):=Ð (nE _) (cU _).le
 _=Real.exp (-|v|):=aZ _
lemma nm(b:ℝ):(∫v:ℝ,Ĵ (b*v)*Real.exp (-|v|))=0:=by refine ed fun x=>?_;rw[jC,Ei,nO,J9]
lemma or(w:ℝ):𝓕 (fun x:ℝ=>((Real.exp (-|x|):ℝ):ℂ)) w=((2/(1+(2*Ú*w)^2):ℝ):ℂ):=by
 set b:ℝ:=2*Ú*w with wH;rw[gM];have wy:∀v:ℝ,(Complex.exp ((↑(-2*Ú*v*w):ℂ)*ð)•((Real.exp (-|v|):ℝ):ℂ))=((Ę (b*v)*Real.exp (-|v|):ℝ):ℂ)-((Ĵ (b*v)*Real.exp (-|v|):ℝ):ℂ)*ð:=by
  intro v;have r1:(-2*Ú*v*w:ℝ)=-(b*v):=by rw[wH];ring
  rw[r1,Κ,uF,←tF,←tE,vv,nO];push_cast;ring
 have h1:ö (fun v:ℝ=>((Ę (b*v)*Real.exp (-|v|):ℝ):ℂ)):=(lV b).ofReal;have h2:ö (fun v:ℝ=>((Ĵ (b*v)*Real.exp (-|v|):ℝ):ℂ)*ð):=((lT b).ofReal).mul_const ð;have Pz:(∫v:ℝ,((Ę (b*v)*Real.exp (-|v|):ℝ):ℂ))=((∫v:ℝ,Ę (b*v)*Real.exp (-|v|):ℝ):ℂ):=ĳ;have Py:(∫v:ℝ,((Ĵ (b*v)*Real.exp (-|v|):ℝ):ℂ))=((∫v:ℝ,Ĵ (b*v)*Real.exp (-|v|):ℝ):ℂ):=ĳ;simp_rw[wy];rw[ø h1 h2,xb,Pz,Py,nn b,nm b];simp
lemma oQ:ö (fun w:ℝ=>(2/(1+(2*Ú*w)^2):ℝ)):=by have M3:(2*Ú)≠0:=dt rs ϫ;refine(((ch.comp_mul_left' M3)).const_mul 2).congr (Ê fun w=>?_);show(2:ℝ)*(1+(2*Ú*w)^2)⁻¹=2/(1+(2*Ú*w)^2);rw[←Ų]
lemma lU:ö (𝓕 fun x:ℝ=>((Real.exp (-|x|):ℝ):ℂ)):=by have pD:(𝓕 fun x:ℝ=>((Real.exp (-|x|):ℝ):ℂ))=fun w:ℝ=>((2/(1+(2*Ú*w)^2):ℝ):ℂ):=funext or;rw[pD];exact oQ.ofReal
lemma sr(v:ℝ):(∫w:ℝ,Complex.exp ((↑(2*Ú*w*v):ℂ)*ð)*((2/(1+(2*Ú*w)^2):ℝ):ℂ))=((Real.exp (-|v|):ℝ):ℂ):=by
 have lr:𝓕⁻ (𝓕 fun x:ℝ=>((Real.exp (-|x|):ℝ):ℂ)) v=((Real.exp (-|v|):ℝ):ℂ):=(gd.ofReal).fourierInv_fourier_eq lU ((bN.comp (BC.comp l9.neg)).continuousAt);rw[Real.fourierInv_eq_fourier_neg,gM]at lr;rw[←lr];have r1:∀u:ℝ,(-2*Ú*u*-v:ℝ)=2*Ú*u*v:=fun u=>by ring
 simp_rw[r1,or,Κ]
lemma jV(v:ℝ):(∫x:ℝ,Complex.exp ((↑v:ℂ)*(↑x:ℂ)*ð)*(((1+x^2)⁻¹:ℝ):ℂ))=((Ú*Real.exp (-|v|):ℝ):ℂ):=by
 have M3:(2*Ú)≠0:=dt rs ϫ;have sh:=Measure.integral_comp_inv_mul_left (fun w:ℝ=>Complex.exp ((↑(2*Ú*w*v):ℂ)*ð)*((2/(1+(2*Ú*w)^2):ℝ):ℂ)) (2*Ú);rw[sr v]at sh;have gV:∀x:ℝ,Complex.exp ((↑(2*Ú*((2*Ú)⁻¹*x)*v):ℂ)*ð)*((2/(1+(2*Ú*((2*Ú)⁻¹*x))^2):ℝ):ℂ)=2*(Complex.exp ((↑v:ℂ)*(↑x:ℂ)*ð)*(((1+x^2)⁻¹:ℝ):ℂ)):=by
  intro x;have h1:(2*Ú*((2*Ú)⁻¹*x):ℝ)=x:=by field_simp
  have h2:((↑(x*v):ℂ))=(↑v:ℂ)*(↑x:ℂ):=by push_cast;ring
  rw[h1,h2];push_cast;ring
 simp_rw[gV]at sh;rw[Î,nD (by positivity:(0:ℝ)<2*Ú),bx]at sh;rw[←mul_right_inj' (rs:(2:ℂ)≠0),sh];push_cast;ring
def aY(x:ℝ):ℝ:=Ú⁻¹*(1+x^2)⁻¹
lemma lB(x:ℝ):0≤aY x:=by unfold aY;positivity
lemma oH:á aY:=by unfold aY;fun_prop
lemma oR:ö aY:=ch.const_mul _
lemma j8:Ο 1=volume.withDensity (fun x=>É (aY x)):=by
 refine nH _ _ fun a=>?_;rw[ou (by norm_num:(0:ℝ)<1) a,Ĩ _ aC,←af oR.integrableOn (k7 _ lB)];have hI:(∫x in uB a,aY x)=Ú⁻¹*(bQ a+Ú/2):=by unfold aY;rw[Î,integral_Iic_inv_one_add_sq]
 rw[hI,div_one,ab (by positivity),ENNReal.ofReal_inv_of_pos j']
lemma n5(t:ℝ):Ŵ (Ο 1) t=((Real.exp (-|t|):ℝ):ℂ):=by
 have Ri:((Ú:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr ϫ;have bm:á (fun x:ℝ=>É (aY x)):=xn.comp oH;rw[gr,j8,sK bm (k7 _ fun x=>kG)];have gV:∀x:ℝ,(É (aY x)).toReal•Complex.exp ((↑t:ℂ)*(↑x:ℂ)*ð)=((Ú⁻¹:ℝ):ℂ)*(Complex.exp ((↑t:ℂ)*(↑x:ℂ)*ð)*(((1+x^2)⁻¹:ℝ):ℂ)):=by intro x;rw[Ž (lB x),bx,aY];push_cast;ring
 simp_rw[gV];rw[Î,jV t];push_cast;field_simp
lemma sb(γ:ℝ):Ο γ=(Ο 1).map (fun x:ℝ=>γ*x):=by have hm:á (fun x:ℝ=>γ*x):=aP.const_mul γ;unfold Ο;rw[Measure.map_map hm (bB 1)];congr 1;funext θ;simp[Wh]
lemma rh(γ t:ℝ):Ŵ (Ο γ) t=((Real.exp (-|γ*t|):ℝ):ℂ):=by rw[sb γ,charFun_map_mul,n5]
lemma tt(t:ℝ):Ŵ (bX:õ ℝ) t=(Real.exp (-(|t|/(2*Ú))):ℂ):=by
 have h:(bX:õ ℝ)=Ο (1/(2*Ú)):=rfl;rw[h,rh];have gf:(-|1/(2*Ú)*t|:ℝ)=-(|t|/(2*Ú)):=by rw[ſ,è (by positivity:(0:ℝ)≤1/(2*Ú))];ring
 rw[gf]
end D5
end
section
open Finset
namespace A0
def Ċ{Ω I:Type*}{s:â I}{r:ℕ}(E:I→Ļ Ω)(f:Ķ r↪s):Ļ Ω:=⋂j,E (f j)
end A0
end
section
open scoped Real
namespace B0
def cR(u:ℝ):ℝ:=(1-Ę u)/u^2
lemma rO:á cR:=(Ö.sub BA).div (aP.pow_const 2)
lemma u8(u:ℝ):0≤cR u:=cp (by linarith[xh u]) (dL u)
lemma yj(u:ℝ):cR u≤3*(1+u^2)⁻¹:=by
 have vL:1-Ę u≤u^2/2:=by have:=v9 (x:=u);linarith
 have IW:1-Ę u≤2:=by linarith[By u]
 have iK:(0:ℝ)<1+u^2:=by positivity
 rcases sL u 0 with rfl|hu;·norm_num[cR]
 ·have JT:(0:ℝ)<u^2:=by positivity
  have h3:(1-Ę u)*u^2≤2*u^2:=Ð IW (dL u);have r1:(3:ℝ)*(1+u^2)⁻¹*u^2=3*u^2/(1+u^2):=by field_simp
  rw[cR,ď JT,r1,Ů iK];nlinarith[vL,h3,JT]
lemma rY:ö cR:=by refine Ū (g:=fun u:ℝ=>3*(1+u^2)⁻¹) (ch.const_mul 3) rO.aestronglyMeasurable ?_;filter_upwards with u;rw[ß,è (u8 u)];exact yj u
lemma pq(t x:ℝ):(Ę (t*x)-1)*Ã x=-(1/(2*Ú^2))*(t^2*cR (t*x)):=by
 rcases sL t 0 with rfl|ht;·simp[cR]
 rcases sL x 0 with rfl|hx;·simp[Ã,cR]
 ·have yO:Ú≠0:=ϫ;have Vt:t*x≠0:=dt ht hx;unfold Ã cR;field_simp;ring
lemma ik(t:ℝ):ö (fun x:ℝ=>(Ę (t*x)-1)*Ã x):=by
 rcases sL t 0 with rfl|ht
 ·have h:(fun x:ℝ=>(Ę (0*x)-1)*Ã x)=fun _:ℝ=>(0:ℝ):=by funext x;simp
  rw[h];exact integrable_zero ℝ ℝ volume
 ·simp_rw[pq t];exact(((integrable_comp_mul_left_iff cR ht).2 rY).const_mul (t^2)).const_mul _
lemma qk(t:ℝ):(∫x:ℝ,(Ę (t*x)-1)*Ã x)=-(Ú*sg*|t|):=by
 have hD:(∫u:ℝ,cR u)=Ú:=D5.mM;have d3:t^2*|t⁻¹|=|t|:=by
  rcases sL t 0 with rfl|ht;·simp
  ·have h:|t|≠0:=abs_ne_zero.mpr ht;rw[abs_inv,←yq t,pow_two,BO,g5 h,ž]
 simp_rw[pq t];rw[Î,Î,vj cR t,hD,Κ,sg,show t^2*(|t⁻¹| *Ú)=t^2*|t⁻¹| *Ú from by ring,d3];ring
def Ý(c:ℝ)(n:ℕ)(B:Ļ ℝ)(j:ℕ):Ļ ℝ:={α:ℝ|j∈ÿ c α n∧ú α n j∈B}
lemma Θ(c:ℝ)(n:ℕ){B:Ļ ℝ}(hB:Í B)(j:ℕ):Í (Ý c n B j):=by have h:Ý c n B j={α:ℝ|j∈ÿ c α n}∩((fun α:ℝ=>ú α n j)⁻¹' B):=rfl;rw[h];exact(ϱ c n j).inter ((aT n j) hB)
lemma xB:∀ᵐα:ℝ,ý α:=by
 rw[Q0];have h:{a:ℝ|¬ý a}=iu ((↑):ℚ→ℝ):=by ext a;simp[ý]
 rw[h];exact(eB _).measure_zero volume
end B0
end
section
open scoped Real
namespace C1
open C0
lemma Ŧ(ε:ℝ):Í {x:ℝ|ε< |x|}:=Ϟ Ö l9.measurable
lemma Œ:á Ã:=by unfold Ã;exact Ö.div (Ö.mul (aP.pow_const 2))
lemma ă(x:ℝ):0≤Ã x:=by unfold Ã;positivity
lemma oK(x:ℝ):Ã (-x)=Ã x:=by unfold Ã;rw[neg_pow_two]
lemma jn{ε x:ℝ}(ś:0<ε)(hx:ε< |x|):Ã x≤((1/ε^2+1)/(2*Ú^2))*(1+x^2)⁻¹:=by
 have te:(0:ℝ)<ε^2:=by positivity
 have zs:ε^2<x^2:=by have h:=hx;have d3:|x|^2=x^2:=yq x;nlinarith[ċ x]
 have HG:(0:ℝ)<x^2:=eu te zs;have mO:(1:ℝ)≤x^2/ε^2:=by rw[Ů te];nlinarith
 have yO:(0:ℝ)<2*Ú^2:=by positivity
 have nZ:(0:ℝ)<2*Ú^2*x^2:=by positivity
 have ln:(0:ℝ)<1+x^2:=by positivity
 unfold Ã;rw[←jB,sM,ž,ŝ nZ (by positivity)];have rq:(1:ℝ)+x^2≤(1/ε^2+1)*x^2:=by
  have:x^2/ε^2=(1/ε^2)*x^2:=by ring
  nlinarith[mO]
 nlinarith[rq,yO]
lemma Ĳ{ε:ℝ}(ś:0<ε):é Ã {x:ℝ|ε< |x|} volume:=by have hg:ö (fun x:ℝ=>((1/ε^2+1)/(2*Ú^2))*(1+x^2)⁻¹) volume:=ch.const_mul _;refine Ū (hg.integrableOn (s:={x:ℝ|ε< |x|})) Œ.aestronglyMeasurable.restrict ?_;filter_upwards[Ź (Ŧ ε)]with x hx;rw[ß,è (ă x)];exact jn ś hx
lemma dD{ε:ℝ}(ś:0<ε)(t:ℝ):é (fun x:ℝ=>Ĵ (t*x)*Ã x) {x:ℝ|ε< |x|} volume:=by refine Ū (Ĳ ś) ((Bz.comp (Ö.mul aP)).mul Œ).aestronglyMeasurable.restrict ?_;filter_upwards with x;rw[ß,ſ,è (ă x)];have h1:|Ĵ (t*x)|≤1:=nE _;nlinarith[ă x,ċ (Ĵ (t*x))]
lemma es(ε t:ℝ):(∫x in{x:ℝ|ε< |x|},Ĵ (t*x)*Ã x)=0:=by
 rw[←bg (Ŧ ε)];refine D5.ed ?_;intro x;simp only[Ϫ,Č,jC];by_cases hx:ε< |x|;·rw[ϋ hx,ϋ hx];rw[oK,Ei,nO,J9]
 ·rw[ϙ hx,ϙ hx,neg_zero]
lemma lP{ε:ℝ}(ś:0<ε)(t:ℝ):(∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ))=(((∫x in{x:ℝ|ε< |x|},(Ę (t*x)-1)*Ã x):ℝ):ℂ):=by
 have Ps:é (fun x:ℝ=>(Ę (t*x)-1)*Ã x) {x:ℝ|ε< |x|} volume:=(B0.ik t).integrableOn;have H4:=dD ś t;have ti:∀x:ℝ,(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)=(((Ę (t*x)-1)*Ã x:ℝ):ℂ)+(((Ĵ (t*x)*Ã x:ℝ):ℂ))*ð:=by
  intro x;have th:((t:ℂ)*(x:ℂ))=((t*x:ℝ):ℂ):=by push_cast;ring
  rw[th,uF,←tF,←tE];push_cast;ring
 have L3:ö (fun x:ℝ=>((((Ę (t*x)-1)*Ã x):ℝ):ℂ)) (volume.restrict {x:ℝ|ε< |x|}):=Ps.ofReal;have KT:ö (fun x:ℝ=>(((Ĵ (t*x)*Ã x):ℝ):ℂ)) (volume.restrict {x:ℝ|ε< |x|}):=H4.ofReal;rw[Ζ (Ŧ ε) (fun x _=>ti x)];rw[ϡ L3 (KT.mul_const ð),xb,ĳ,ĳ,es ε t];simp
lemma m4(t:ℝ)(e:ℕ→ℝ)(Jx:∀k,0<e k)(he:Ç e ì (𝓝 0)):Ç (fun k:ℕ=>∫x in{x:ℝ|e k< |x|},(Ę (t*x)-1)*Ã x) ì (𝓝 (-(|t|/(2*Ú)))):=by
 set f:ℝ→ℝ:=fun x=>(Ę (t*x)-1)*Ã x with hf;have hint:ö f volume:=B0.ik t;have Iw:∀k:ℕ,(∫x in{x:ℝ|e k< |x|},f x)=∫x:ℝ,Æ {x:ℝ|e k< |x|} f x:=fun k=>(bg (Ŧ (e k))).symm;have gf:(∫x:ℝ,f x)=-(|t|/(2*Ú)):=by have h:=B0.qk t;rw[hf,h,wU];ring
 simp only[Iw];rw[←gf];refine tendsto_integral_of_dominated_convergence (fun x=>‖f x‖) (fun k=>(hint.aestronglyMeasurable.indicator (Ŧ (e k)))) hint.norm ?_ ?_;·intro k;filter_upwards with x;exact norm_indicator_le_norm_self f x
 ·have FK:∀ᵐx:ℝ,x≠0:=by rw[Q0];simp
  filter_upwards[FK]with x hx;have mj:(0:ℝ)< |x|:=Vj.mpr hx;have tI:(fun k:ℕ=>Æ {x:ℝ|e k< |x|} f x)=ᶠ[ì](fun _:ℕ=>f x):=by filter_upwards[he.eventually_lt_const mj]with k hk;exact Ñ (by exact hk) f
  exact Tendsto.congr' tI.symm ķ
lemma fq{ε:ℝ}(ś:0<ε)(t:ℝ)(ρ:ï ℝ)(r:ℝ≥0)(ν:ï ℝ)(vo:(r:ℝ≥0∞)•(ν:õ ℝ)=Ø.restrict {x:ℝ|ε< |x|})(L2:(ρ:õ ℝ)=A0.ŀ r ν):Ŵ (ρ:õ ℝ) t=Complex.exp (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)):=by
 have I1:Í {x:ℝ|ε< |x|}:=Ŧ ε;have wG:á (fun x:ℝ=>É (Ã x)):=Œ.ennreal_ofReal;have AP:∀φ:ℝ→ℂ,(∫x in{x:ℝ|ε< |x|},φ x∂Ø)=∫x in{x:ℝ|ε< |x|},(Ã x:ℂ)*φ x:=by intro φ;rw[Ø,setIntegral_withDensity_eq_setIntegral_toReal_smul wG (by filter_upwards with x;exact kG) φ I1];refine Ζ I1 (fun x _=>?_);rw[Ž (ă x),bx]
 have rq:∀φ:ℝ→ℂ,((r:ℝ):ℂ)*(∫x,φ x∂(ν:õ ℝ))=∫x in{x:ℝ|ε< |x|},(Ã x:ℂ)*φ x:=by intro φ;have h:=EH (μ:=(ν:õ ℝ)) φ (r:ℝ≥0∞);rw[vo,AP φ]at h;rw[h,ENNReal.coe_toReal,bx]
 have hg:=rq fun x=>Complex.exp ((t:ℂ)*(x:ℂ)*ð);have h1:=rq fun _=>(1:ℂ);have Oi:(∫_x:ℝ,(1:ℂ)∂(ν:õ ℝ))=1:=by simp
 rw[Oi,ž]at h1;have J7:é (fun x:ℝ=>((Ã x:ℝ):ℂ)*1) {x:ℝ|ε< |x|} volume:=by simpa using!(Ĳ ś).ofReal (𝕜:=ℂ)
 have Jg:é (fun x:ℝ=>((Ã x:ℝ):ℂ)*Complex.exp ((t:ℂ)*(x:ℂ)*ð)) {x:ℝ|ε< |x|} volume:=by refine Ū (Ĳ ś) (((dp.comp Œ).mul (by fun_prop)).aestronglyMeasurable) ?_;filter_upwards with x;rw[cK,BL];simp[è (ă x)]
 rw[L2,←A0.Ű,A0.ek,gr];congr 1;rw[vr,ž,hg,h1,←ø Jg J7];refine Ζ I1 (fun x _=>?_);ring
end C1
end
section
open scoped Real
namespace E1
open C0
lemma cz(c ε:ℝ)(ś:0≤ε)(n j:ℕ):ö (fun α:ℝ=>ò c ε α n j) (volume.restrict (Á (0:ℝ) 1)):=Ğ (ť c ε n j) fun α=>ŧ c ε ś α n j
lemma iX(c ε α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ):ũ c ε α n=∑j∈À (n+1),(-1:ℝ)^j*ò c ε α n j:=by
 have h:∀j:ℕ,(-1:ℝ)^j*ò c ε α n j=if j∈ÿ c α n then(-1:ℝ)^j*Ò ε α n j/Â n else 0:=by intro j;simp only[ò,mul_ite,mul_zero,v5]
 rw[Û rfl fun j _=>h j,tL,ry.mpr (dU c α Ŭ Ŀ n)];rfl
lemma wh(c ε:ℝ)(ś:0≤ε)(n:ℕ):Ϣ c ε n=∑j∈À (n+1),(-1:ℝ)^j*∫β in Á (0:ℝ) 1,ò c ε β n j:=by
 have h1:Ϣ c ε n=∫α in Á (0:ℝ) 1,∑j∈À (n+1),(-1:ℝ)^j*ò c ε α n j:=by simp only[Ϣ,unifIoo];refine Ĺ ?_;filter_upwards[Ź ó,bt]with α Ŭ Ŀ;exact iX c ε α Ŭ Ŀ n
 rw[h1,ī _ fun j _=>(cz c ε ś n j).const_mul _];exact Û rfl fun j _=>Î _ _
lemma lJ(c ε:ℝ)(ś:0≤ε){α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ):ũ c ε α n-Ϣ c ε n=∑j∈À (n+1),(-1:ℝ)^j*Ë c ε α n j:=by rw[iX c ε α Ŭ Ŀ n,wh c ε ś n,←ad];refine Û rfl fun j _=>?_;simp only[Ë];ring
lemma ie(c ε:ℝ)(ś:0≤ε)(n:ℕ):(∫α in Á (0:ℝ) 1,(ũ c ε α n-Ϣ c ε n)^2)=∑j∈À (n+1),∑k∈À (n+1),((-1:ℝ)^j*(-1:ℝ)^k)*∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k:=by
 have gV:∀ᵐα∂(volume.restrict (Á (0:ℝ) 1)),(ũ c ε α n-Ϣ c ε n)^2=∑j∈À (n+1),∑k∈À (n+1),((-1:ℝ)^j*(-1:ℝ)^k)*(Ë c ε α n j*Ë c ε α n k):=by filter_upwards[Ź ó,bt]with α Ŭ Ŀ;rw[lJ c ε ś Ŭ Ŀ n,sq,jh];exact Û rfl fun j _=>Û rfl fun k _=>by ring
 rw[Ĺ gV,ī _ fun j _=>ϰ _ fun k _=>(dX c ε ś n j k).const_mul _];refine Û rfl fun j _=>?_;rw[ī _ fun k _=>(dX c ε ś n j k).const_mul _];exact Û rfl fun k _=>Î _ _
lemma fp(e:ℕ→ℝ)(GJ:∀k,0<e k)(he:Ç e ì (𝓝 0))(ρ:ℕ→ï ℝ)(Ez:∀k:ℕ,∃(r:ℝ≥0)(ν:ï ℝ),(r:ℝ≥0∞)•(ν:õ ℝ)=Ø.restrict {x:ℝ|e k< |x|}∧(ρ k:õ ℝ)=A0.ŀ r ν):Ç ρ ì (𝓝 bX):=by
 refine A0.lf ρ bX fun t=>?_;have qL:∀k:ℕ,Ŵ (ρ k:õ ℝ) t=((Real.exp (∫x in{x:ℝ|e k< |x|},(Ę (t*x)-1)*Ã x):ℝ):ℂ):=by intro k;obtain⟨r,ν,vo,L2⟩:=Ez k;rw[C1.fq (GJ k) t (ρ k) r ν vo L2,C1.lP (GJ k) t,←z6]
 have pC:=C1.m4 t e GJ he;have hR:Ç (fun k:ℕ=>Real.exp (∫x in{x:ℝ|e k< |x|},(Ę (t*x)-1)*Ã x)) ì (𝓝 (Real.exp (-(|t|/(2*Ú))))):=(BC.tendsto _).comp pC;have hC:Ç (fun k:ℕ=>((Real.exp (∫x in{x:ℝ|e k< |x|},(Ę (t*x)-1)*Ã x):ℝ):ℂ)) ì (𝓝 ((Real.exp (-(|t|/(2*Ú))):ℝ):ℂ)):=(bN.tendsto _).comp hR;simp only[qL];rw[D5.tt t];exact hC
end E1
end
def đ(t:ℝ):ℂ:=Complex.exp (2*(Ú:ℂ)*ð*(t:ℂ))
def Ù:ℝ:=Ú^2/(12*Å 2)
def Đ(n:ℕ):ℕ:=⌊Â n/Ù⌋₊
def ģ(n:ℕ):â ℕ:=(À (Đ n+1)).filter (fun j=>200*ä n≤(j:ℝ)∧(j:ℝ)≤(Đ n:ℝ)-200*ä n)
def je(n:ℕ):â (ℕ×ℕ):=(ģ n×ˢģ n).filter (fun p=>p.1<p.2)
def qz(D L:ℝ)(F:ℕ→ℝ→ℂ):Prop:=∃c:ℕ→ℤ→ℂ,(∀a:ℕ,∀v:ℤ,L^D<(a:ℝ)→c a v=0)∧(∀a:ℕ,∀v:ℤ,L^D< |(v:ℝ)|→c a v=0)∧(∑' p:ℕ×ℤ,‖c p.1 p.2‖)≤L^D∧(∀a:ℕ,∀θ:ℝ,F a θ=∑' v:ℤ,c a v*đ ((v:ℝ)*θ))
def uz(n r:ℕ)(j:ℕ→ℕ):Prop:=(∀Ô,r≤Ô→j Ô=0)∧(∀Ô a1,Ô<a1→a1<r→j Ô<j a1)∧(∀Ô,Ô<r→j Ô∈ģ n)
def bY(n r:ℕ)(j:ℕ→ℕ):Prop:=uz n r j∧(∀Ô,Ô+1<r→200*ä n≤(j (Ô+1):ℝ)-(j Ô:ℝ))∧(∀i Ô,i<Ô→Ô<r→200*ä n≤|(j Ô:ℝ)-((Đ n:ℝ)+(j i:ℝ))/2|)
def cY(F:ℕ→ℝ→ℂ):ℂ:=∫x,(∫θ in Á (0:ℝ) 1,F (ç x 0) θ)∂A0.Ï
structure cJ(R K:ℕ)where
 coeff:(Ķ (2*R)→ℕ)→ℤ→ℤ→ℂ
 vm:â (Ķ (2*R)→ℕ)
 coeff_support:∀w r s,w∉vm→coeff w r s=0
 nf:∀w r s,K<r.natAbs+s.natAbs→coeff w r s=0
lemma tO(t:ℝ)(m:ℤ):đ (t+(m:ℝ))=đ t:=by
 unfold đ;have h:((t+(m:ℝ):ℝ):ℂ)=(t:ℂ)+(m:ℂ):=by push_cast;ring
 rw[h,J',qR];have h2:Complex.exp (2*(Ú:ℂ)*ð*(m:ℂ))=1:=by rw[show(2*(Ú:ℂ)*ð*(m:ℂ))=(m:ℂ)*(2*(Ú:ℂ)*ð)by ring];exact uG m
 rw[h2,ž]
lemma vS{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α):ň α 1=1-(ç α 0:ℝ)*ň α 0:=by
 have h:=gx Ŭ Ŀ 0;have hx:ù α 0≠0:=Τ (Ŗ Ŭ Ŀ 0).1;have h2:ù α 1=(ù α 0)⁻¹-(ç α 0:ℝ):=by rw[h];ring
 rw[k3 α 0,o2,h2,vr,g5 hx];ring
lemma vd{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(k:ℕ):ň α (k+2)=ň α k-(ç α (k+1):ℝ)*ň α (k+1):=by
 have h:=gx Ŭ Ŀ (k+1);have hx:ù α (k+1)≠0:=Τ (Ŗ Ŭ Ŀ (k+1)).1;have h2:ù α (k+2)=(ù α (k+1))⁻¹-(ç α (k+1):ℝ):=by rw[h];ring
 have hb:ň α (k+2)=ň α (k+1)*ù α (k+2):=k3 α (k+1);rw[hb,h2,k3 α k,vr,BO,g5 hx];ring
def f6(α:ℝ):ℕ→ℕ|0=>0|1=>1|j+2=>ç α (j+1)*f6 α (j+1)+f6 α j
lemma j_{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(k:ℕ):ň α k=(-1:ℝ)^k*((ĵ α k:ℝ)*α-(f6 α k:ℝ)):=by
 have rq:∀k:ℕ,(ň α k=(-1:ℝ)^k*((ĵ α k:ℝ)*α-(f6 α k:ℝ)))∧(ň α (k+1)=(-1:ℝ)^(k+1)*((ĵ α (k+1):ℝ)*α-(f6 α (k+1):ℝ))):=by
  intro k;induction k with
  |zero=>
   have zD:ĵ α 0=1:=rfl;have Ld:f6 α 0=0:=rfl;have J1:ĵ α 1=ç α 0:=rfl;have nJ:f6 α 1=1:=rfl;refine⟨?_,?_⟩
   ·have:ň α 0=α:=by rw[o2];rfl
    rw[this,zD,Ld];push_cast;ring
   ·have hb:ň α 0=α:=by rw[o2];rfl
    rw[vS Ŭ Ŀ,hb,J1,nJ];push_cast;ring
  |succ k ih=>refine⟨ih.2,?_⟩;have hd:ĵ α (k+2)=ç α (k+1)*ĵ α (k+1)+ĵ α k:=rfl;have hn:f6 α (k+2)=ç α (k+1)*f6 α (k+1)+f6 α k:=rfl;rw[show k+1+1=k+2 from rfl,vd Ŭ Ŀ k,ih.1,ih.2,hd,hn];push_cast;ring
 exact(rq k).1
namespace C5
lemma sY{r:ℕ}(J:â ℕ)(cW:Ķ r)(K:ℕ)(b:(Ķ r→ℕ)→ℕ)(hb:∀f:Ķ r→ℕ,b (iw f cW 0)=b f)(T:â (Ķ r→ℕ))(hT:∀f∈T,(∀i,i≠cW→f i∈J)∧b f≤f cW∧f cW<b f+K):T.card≤J.card^(r-1)*K:=by
 classical
  have I8:(cS (fun i:Ķ r=>if i=cW then({0}:â ℕ)else J)).card=J.card^(r-1):=by
   rw[kF,←di Ď _ (Ŏ cW)];have h2:∀i∈Ď.erase cW,(if i=cW then({0}:â ℕ)else J).card=J.card:=by intro i hi;rw[ϙ (ϔ hi)]
   rw[ϓ rfl h2,ϋ rfl,Į,a0 (Ŏ cW),Ő,ŋ,rz,aZ]
  have rq:T.card≤((cS (fun i:Ķ r=>if i=cW then({0}:â ℕ)else J))×ˢÀ K).card:=by
   apply ah (fun f:Ķ r→ℕ=>(iw f cW 0,f cW-b f))
   ·intro f hf;obtain⟨h1,h2,h3⟩:=hT f (by simpa using hf);show(iw f cW 0,f cW-b f)∈((cS (fun i:Ķ r=>if i=cW then({0}:â ℕ)else J))×ˢÀ K:â _);refine a8.2 ⟨cf.2 ?_,?_⟩
    ·intro i;by_cases h:i=cW;·subst h;simp
     ·rw[ϙ h];show iw f cW 0 i∈J;rw[fu h];exact h1 i h
    ·exact à.2 (by omega)
   ·intro f hf g hg RD;obtain⟨-,RG,-⟩:=hT f (by simpa using hf);obtain⟨-,VI,-⟩:=hT g (by simpa using hg);simp only[Prod.mk.injEq]at RD;obtain⟨he,hv⟩:=RD;have T4:b f=b g:=by rw[←hb f,←hb g,he]
    have Tw:f cW=g cW:=by omega
    funext i;by_cases h:i=cW;·subst h;exact Tw
    ·have hi:=congrFun he i;rwa[fu h,fu h]at hi
  rwa[mY,I8,Ĉ]at rq
noncomputable def Eg(n r:ℕ):â (Ķ r→ℕ):=cS (fun _:Ķ r=>ģ n)
noncomputable def w2(n r W:ℕ)(p q:Ķ r):â (Ķ r→ℕ):=(Eg n r).filter (fun f=>f p≤f q∧f q<f p+W)
noncomputable def xZ(n r K W:ℕ)(p q:Ķ r):â (Ķ r→ℕ):=(Eg n r).filter (fun f=>(Đ n+f p)/2-K≤f q∧f q<((Đ n+f p)/2-K)+W)
noncomputable def JC(n r K W:ℕ):â (Ķ r→ℕ):=(Ď.filter (fun c:Ķ r×Ķ r=>c.1≠c.2)).biUnion (fun c=>w2 n r W c.1 c.2∪xZ n r K W c.1 c.2)
lemma ym(n r K W:ℕ):(JC n r K W).card≤r*r*(2*((ģ n).card^(r-1)*W)):=by
 classical
  refine È (Finset.card_biUnion_le_card_mul _ _ (2*((ģ n).card^(r-1)*W)) ?_) ?_
  ·intro c hc;have oo:c.1≠c.2:=(ê.1 hc).2;have h1:(w2 n r W c.1 c.2).card≤(ģ n).card^(r-1)*W:=by refine sY (ģ n) c.2 W (fun f=>f c.1) (fun f=>by show iw f c.2 0 c.1=f c.1;rw[fu oo]) _ ?_;intro f hf;simp only[w2,Eg,ê,cf]at hf;exact⟨fun i _=>hf.1 i,hf.2.1,hf.2.2⟩
   have h2:(xZ n r K W c.1 c.2).card≤(ģ n).card^(r-1)*W:=by refine sY (ģ n) c.2 W (fun f=>(Đ n+f c.1)/2-K) (fun f=>by show(Đ n+iw f c.2 0 c.1)/2-K=(Đ n+f c.1)/2-K;rw[fu oo]) _ ?_;intro f hf;simp only[xZ,Eg,ê,cf]at hf;exact⟨fun i _=>hf.1 i,hf.2.1,hf.2.2⟩
   calc(w2 n r W c.1 c.2∪xZ n r K W c.1 c.2).card≤(w2 n r W c.1 c.2).card+(xZ n r K W c.1 c.2).card:=bk _ _
   _≤(ģ n).card^(r-1)*W+(ģ n).card^(r-1)*W:=JL h1 h2
   _=2*((ģ n).card^(r-1)*W):=by ring
  ·have h:(Ď.filter (fun c:Ķ r×Ķ r=>c.1≠c.2)).card≤r*r:=by refine È (Finset.card_filter_le _ _) ?_;rw[Ő,Fintype.card_prod,ŋ]
   exact Nat.mul_le_mul_right _ h
end C5
namespace A0
def ġ(x:ℝ):ℕ:=(dq x).toNat
lemma dZ{x:ℝ}(hx:x∈Ą (0:ℝ) 1):0<dq x:=by
 have Ce:(1:ℝ)≤x⁻¹:=by rw[qC (by positivity) hx.1];simpa only[Vh]using hx.2
 have ID:(1:ℤ)≤⌊x⁻¹⌋:=n'.mpr (by simpa using Ce);simpa only[dq]using Ā (by norm_num:(0:ℤ)<1) ID
lemma eh{x:ℝ}(hx:x∈Ą (0:ℝ) 1):(ġ x:ℤ)=dq x:=by unfold ġ;exact eC (dZ hx).le
lemma qr{x:ℝ}(hx:x∈Ą (0:ℝ) 1):0<ġ x:=by rw[←Int.ofNat_lt];simpa only[Int.ofNat_zero,eh hx]using dZ hx
end A0
section
open scoped Interval
namespace A0
def İ(x:ℝ):ℝ:=1/(Å 2*(1+x))
def bd(x:ℝ):ℝ≥0∞:=É (İ x)
def aH(x:ℝ):ℝ≥0∞:=(Ą (0:ℝ) 1).indicator bd x
def Ň(x:ℝ):ℝ:=Å 2*(1+x)
def ţ(x:ℝ):ℝ≥0∞:=É (Ň x)
lemma mJ:á İ:=by unfold İ;fun_prop
lemma i4:á aH:=by unfold aH bd;exact mJ.ennreal_ofReal.indicator Ε
lemma f3:al Ň:=by unfold Ň;fun_prop
lemma f1:á Ň:=f3.measurable
lemma hV:á ţ:=by exact f1.ennreal_ofReal
lemma ib{x:ℝ}(hx:x∈mZ (0:ℝ) 1):Å 2≤Ň x∧Ň x≤2*Å 2:=by have jw:0<Å 2:=Β (by norm_num);unfold Ň;constructor<;>nlinarith[hx.1,hx.2]
lemma bJ{x:ℝ}(hx:x∈Ą (0:ℝ) 1):0≤İ x:=by unfold İ;have jw:0<Å 2:=Β (by norm_num);have nZ:0<Å 2*(1+x):=nK jw (by linarith[hx.1]);exact(one_div_nonneg.mpr nZ.le)
lemma ll{a b:ℝ}(ha:0≤a)(ra:a≤b):∫x in a..b,İ x=(Å (1+b)-Å (1+a))/Å 2:=by
 unfold İ;have jw:Å 2≠0:=Τ (Β (by norm_num));calc∫x in a..b,1/(Å 2*(1+x))=(Å 2)⁻¹*∫x in a..b,(1+x)⁻¹:=by rw[←ϟ];apply c9;intro x _;field_simp
 _=(Å 2)⁻¹*(Å (1+b)-Å (1+a)):=by
  rw[Hi,integral_inv_of_pos];·rw[zi (Τ (by linarith)) (Τ (by linarith))]
  ·linarith
  ·linarith
 _=(Å (1+b)-Å (1+a))/Å 2:=by field_simp
lemma ic{a b:ℝ}(ha:0≤a)(ra:a≤b):qF İ volume a b:=by
 apply Oa ra;intro x hx;apply Ob;unfold İ;have Cc:0<1+x:=by linarith[ha,hx.1]
 have jw:0<Å 2:=Β (by norm_num);have nZ:Å 2*(1+x)≠0:=Τ (nK jw Cc);exact w6.div (w6.mul (w6.add continuousAt_id)) nZ
lemma ea{a b:ℝ}(ha:0≤a)(ra:a≤b)(hb:b≤1):∫⁻x in Ą a b,bd x∂volume=É ((Å (1+b)-Å (1+a))/Å 2):=by
 have hint:é İ (Ą a b) volume:=(intervalIntegrable_iff_integrableOn_Ioc_of_le ra).mp (ic ha ra);have Fp:0≤ᵐ[volume.restrict (Ą a b)]İ:=by filter_upwards[Ź Ε]with x hx;apply bJ;exact⟨ha.trans_lt hx.1,hx.2.trans hb⟩
 unfold bd;rw[←af hint Fp,←ϐ ra,ll ha ra]
lemma im(x:ℝ):Ï (uB x)=É (ů x):=by rw[Ï,aW.measure_Iic cE];change É (ů x-0)=É (ů x);simp
lemma a5:Ï=volume.withDensity aH:=by
 rw[show volume.withDensity aH=(volume.restrict (Ą (0:ℝ) 1)).withDensity bd by exact Nn Ε bd];apply nH;intro x;rw[im,Ĩ _ aC,n_ aC];rcases v6 x 0 with hx|rfl|hx
 ·have iM:uB x∩Ą (0:ℝ) 1=∅:=by ext y;simp only[į,nN,d6,cB,yt];intro hy;linarith
  rw[iM,yu,Ep,bs hx.le,sP]
 ·have iM:uB (0:ℝ)∩Ą (0:ℝ) 1=∅:=by ext y;simp only[į,nN,d6,cB,yt];intro hy;exact(Vb hy.1) hy.2.1
  rw[iM,yu,Ep,bs (vs 0),sP]
 ·by_cases v1:x<1
  ·have iM:uB x∩Ą (0:ℝ) 1=Ą 0 x:=by
    ext y;simp only[į,nN,d6];constructor;·intro hy;exact⟨hy.2.1,hy.1⟩
    ·intro hy;exact⟨hy.2,hy.1,(hy.2.trans_lt v1).le⟩
   rw[iM,ea (a:=0) (b:=x) (by norm_num) hx.le v1.le];unfold ů;rw[av ⟨hx.le,v1.le⟩];simp
  ·have KH:1≤x:=El v1;have iM:uB x∩Ą (0:ℝ) 1=Ą 0 1:=by
    ext y;simp only[į,nN,d6];constructor;·exact fun hy↦hy.2
    ·intro hy;exact⟨hy.2.trans KH,hy⟩
   rw[iM,ea (a:=0) (b:=1) (by norm_num) (by norm_num) (by norm_num),dd KH];norm_num
lemma ei{x:ℝ}(hx:x∈Ą (0:ℝ) 1):aH x=É (1/(Å 2*(1+x))):=by simp[aH,bd,İ,hx]
lemma fn:aH*ţ=(Ą (0:ℝ) 1).indicator 1:=by
 funext x;by_cases hx:x∈Ą (0:ℝ) 1
 ·simp only[Pi.mul_apply,aH,Ñ hx,bd,ţ];rw[←ab (bJ hx)];have fk:İ x*Ň x=1:=by unfold İ Ň;have SR:1+x≠0:=Τ (by linarith[hx.1]);field_simp[SR]
  rw[fk];simp
 ·simp[aH,hx]
lemma de:Ï.withDensity ţ=volume.restrict (Ą (0:ℝ) 1):=by
 calc Ï.withDensity ţ=(volume.withDensity aH).withDensity ţ:=by rw[a5]
 _=volume.withDensity (aH*ţ):=by exact(Nl volume i4 hV).symm
 _=volume.withDensity ((Ą (0:ℝ) 1).indicator 1):=by rw[fn]
 _=volume.restrict (Ą (0:ℝ) 1):=by exact Nm Ε
end A0
end
namespace A0
def ı(q:ℕ)(y:ℝ):ℝ:=(1+y)/(((q:ℝ)+y)*((q:ℝ)+y+1))
lemma mK(q:ℕ):á (ı q):=by unfold ı;fun_prop
lemma c1(q:ℕ):á fun y=>É (ı q y):=(mK q).ennreal_ofReal
lemma dA{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈mZ (0:ℝ) 1):1/(((q:ℝ)+1)*((q:ℝ)+2))≤ı q y:=by
 have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have Gu:(1:ℝ)≤q:=by exact_mod_cast hq
 have zb:0<(q:ℝ)+1:=by positivity
 have OM:0<(q:ℝ)+2:=by positivity
 have KY:0<(q:ℝ)+y:=by linarith[hy.1]
 have Cr:0<(q:ℝ)+y+1:=by linarith
 have OK:0≤(q:ℝ)^2*y:=ō (dL _) hy.1;have Fj:0≤(q:ℝ)*y:=ō uH.le hy.1;have Q7:0≤y*(1-y):=ō hy.1 (by linarith[hy.2]);unfold ı;rw[ŝ (nK zb OM) (nK KY Cr)];nlinarith
lemma eQ{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈mZ (0:ℝ) 1):ı q y≤2/((q:ℝ)*((q:ℝ)+1)):=by
 have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have zb:0<(q:ℝ)+1:=by positivity
 have KY:0<(q:ℝ)+y:=by linarith[hy.1]
 have Cr:0<(q:ℝ)+y+1:=by linarith
 have JU:0≤(q:ℝ)^2*(1-y):=ō (dL _) (by linarith[hy.2]);have Fj:0≤(q:ℝ)*y:=ō uH.le hy.1;have Q8:0≤y^2:=dL y;unfold ı;rw[ŝ (nK KY Cr) (nK uH zb)];nlinarith
lemma dx{q:ℕ}(hq:0<q):2/((q:ℝ)*((q:ℝ)+1))≤6*(1/(((q:ℝ)+1)*((q:ℝ)+2))):=by
 have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have Gu:(1:ℝ)≤q:=by exact_mod_cast hq
 have zb:0<(q:ℝ)+1:=by positivity
 have OM:0<(q:ℝ)+2:=by positivity
 have h:2/((q:ℝ)*((q:ℝ)+1))≤6/(((q:ℝ)+1)*((q:ℝ)+2)):=by rw[ŝ (nK uH zb) (nK zb OM)];nlinarith[ō (by linarith:0≤(q:ℝ)+1) (by linarith:0≤2*(q:ℝ)-2)]
 simpa only[Ų,aZ]using h
lemma mR{q:ℕ}(hq:0<q){y z:ℝ}(hy:y∈mZ (0:ℝ) 1)(hz:z∈mZ (0:ℝ) 1):ı q y≤6*ı q z:=by
 calc ı q y≤2/((q:ℝ)*((q:ℝ)+1)):=eQ hq hy
 _≤6*(1/(((q:ℝ)+1)*((q:ℝ)+2))):=dx hq
 _≤6*ı q z:=by gcongr;exact dA hq hz
def Ι(q:ℕ)(y:ℝ):ℝ:=1/(Å 2*((q:ℝ)+y)*((q:ℝ)+y+1))
lemma cI{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈mZ (0:ℝ) 1):Ι q y=ı q y*İ y:=by
 have jw:Å 2≠0:=Τ (Β (by norm_num));have KY:(q:ℝ)+y≠0:=by
  have uH:(0:ℝ)<q:=by exact_mod_cast hq
  linarith[hy.1]
 have Cr:(q:ℝ)+y+1≠0:=by linarith[hy.1]
 have Gk:1+y≠0:=by linarith[hy.1]
 unfold Ι ı İ;field_simp
lemma lv{q:ℕ}{y:ℝ}(nZ:(q:ℝ)+y≠0):ϛ (Õ q) (-1/(((q:ℝ)+y)^2)) y:=by unfold Õ;convert!(Nf y (1:ℝ)).div ((Nf y (q:ℝ)).add (du y)) nZ using 1;simp only[N7,id_eq];field_simp[nZ];ring
lemma bf{q:ℕ}(hq:0<q){s:Ļ ℝ}(hs:s⊆mZ (0:ℝ) 1):tG (Õ q) s:=(dW q hq).antitoneOn.mono hs
lemma eM{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈mZ (0:ℝ) 1):1/(((q:ℝ)+y)^2)*İ (Õ q y)=Ι q y:=by
 have jw:Å 2≠0:=Τ (Β (by norm_num));have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have KY:(q:ℝ)+y≠0:=by linarith[hy.1]
 have Cr:(q:ℝ)+y+1≠0:=by linarith[hy.1]
 unfold İ Õ Ι;field_simp
lemma gX{q:ℕ}(hq:0<q){s:Ļ ℝ}(hs:s⊆mZ (0:ℝ) 1):Õ q '' s⊆Ą (0:ℝ) 1:=by
 rintro _⟨y,hy,rfl⟩;have uH:(0:ℝ)<q:=by exact_mod_cast hq
 have Gu:(1:ℝ)≤q:=by exact_mod_cast hq
 have nZ:0<(q:ℝ)+y:=by linarith[(hs hy).1]
 unfold Õ;constructor;·exact one_div_pos.mpr nZ
 ·exact(kV nZ).2 (by linarith[(hs hy).1])
lemma f8{q:ℕ}(hq:0<q){s:Ļ ℝ}(BM:Í s)(hs:s⊆mZ (0:ℝ) 1):Í (Õ q '' s):=BM.image_of_antitoneOn (bf hq hs)
lemma gA{q:ℕ}(hq:0<q){s:Ļ ℝ}(BM:Í s)(hs:s⊆mZ (0:ℝ) 1):Ï (Õ q '' s)=∫⁻y in s,É (Ι q y)∂volume:=by
 have Am:=f8 hq BM hs;have Ix:=gX hq hs;rw[a5,Ĩ _ Am];calc(∫⁻x in Õ q '' s,aH x∂volume)=∫⁻x in Õ q '' s,É (İ x)∂volume:=by apply ma Am;intro x hx;exact ei (Ix hx)
 _=∫⁻y in s,É (1/(((q:ℝ)+y)^2))*É (İ (Õ q y))∂volume:=by
  have sh:=lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn (f:=Õ q) (f':=fun y:ℝ=>-1/(((q:ℝ)+y)^2)) BM (fun y hy=>by
   have uH:(0:ℝ)<q:=by exact_mod_cast hq
   exact(lv (q:=q) (y:=y) (by linarith[(hs hy).1])).hasDerivWithinAt) (bf hq hs) (fun x=>É (İ x));simpa only[neg_div,Vd]using sh
 _=∫⁻y in s,É (Ι q y)∂volume:=by apply ma BM;intro y hy;have Ca:y∈mZ (0:ℝ) 1:=hs hy;change É (1/(((q:ℝ)+y)^2))*É (İ (Õ q y))=É (Ι q y);rw[←ab (by positivity:0≤1/(((q:ℝ)+y)^2))];congr 1;exact eM hq Ca
lemma rd:Ï (x2 (0:ℝ) 1)=1:=by
 have h0:∀ᵐx∂Ï,x∉({0}:Ļ ℝ):=n8.mp (eO 0);have h1:∀ᵐx∂Ï,x∉({1}:Ļ ℝ):=n8.mp (eO 1);calc
 Ï (x2 (0:ℝ) 1)=Ï (Ą (0:ℝ) 1):=by
  apply measure_congr;filter_upwards[h0,h1]with x mj v1;simp only[dv]at mj v1;apply propext;constructor;·intro hx;exact⟨zR hx.1 (Ne.symm mj),hx.2.le⟩
  ·intro hx;exact⟨hx.1.le,zR hx.2 v1⟩
 _=1:=j2
lemma c5{q:ℕ}(hq:0<q):Õ q '' x2 (0:ℝ) 1=ĕ q:=by simpa using(Ϻ o5 q hq).symm
lemma ϲ{q:ℕ}(hq:0<q){s:Ļ ℝ}(BM:Í s)(hs:s⊆mZ (0:ℝ) 1):Ï (Õ q '' s)=∫⁻y in s,É (ı q y)∂Ï:=by
 rw[gA hq BM hs,a5,setLIntegral_withDensity_eq_setLIntegral_mul volume i4 (c1 q) BM];have jY:volume.restrict s ({0}:Ļ ℝ)=0:=by rw[Ŋ (measurableSet_singleton 0)];exact cV b6 (measure_singleton 0)
 have PG:∀ᵐy∂volume.restrict s,y∉({0}:Ļ ℝ):=n8.mp jY;apply JM;filter_upwards[Ź BM,PG]with y hy Cb;have Ca:y∈mZ (0:ℝ) 1:=hs hy;have Oo:y≠0:=by simpa only[dv]using Cb
 have wu:y∈Ą (0:ℝ) 1:=⟨zR Ca.1 (Ne.symm Oo),Ca.2⟩;change É (Ι q y)=aH y*É (ı q y);rw[ei wu];change É (Ι q y)=É (İ y)*É (ı q y);rw[←ab (bJ wu)];congr 1;rw[cI hq Ca];ring
lemma c4{q:ℕ}(hq:0<q):Ï (ĕ q)=∫⁻y in x2 (0:ℝ) 1,É (ı q y)∂Ï:=by rw[←c5 hq];exact ϲ hq l8 (fun y hy=>⟨hy.1,hy.2.le⟩)
lemma cF{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈mZ (0:ℝ) 1):É (ı q y)≤6*Ï (ĕ q):=by
 calc É (ı q y)=∫⁻_z in x2 (0:ℝ) 1,É (ı q y)∂Ï:=by simp[rd]
 _≤∫⁻z in x2 (0:ℝ) 1,6*É (ı q z)∂Ï:=by apply ru;filter_upwards[Ź l8]with z hz;have On:z∈mZ (0:ℝ) 1:=⟨hz.1,hz.2.le⟩;rw[show(6:ℝ≥0∞)=É (6:ℝ)by norm_num,←ab (by norm_num:(0:ℝ)≤6)];exact ų (mR hq hy On)
 _=6*(∫⁻z in x2 (0:ℝ) 1,É (ı q z)∂Ï):=by rw[lintegral_const_mul];exact c1 q
 _=6*Ï (ĕ q):=by rw[c4 hq]
lemma fB{q:ℕ}(hq:0<q){s:Ļ ℝ}(BM:Í s)(hs:s⊆mZ (0:ℝ) 1):Ï (Õ q '' s)≤6*Ï (ĕ q)*Ï s:=by
 rw[ϲ hq BM hs];calc(∫⁻y in s,É (ı q y)∂Ï)≤∫⁻_y in s,6*Ï (ĕ q)∂Ï:=by apply ru;filter_upwards[Ź BM]with y hy;exact cF hq (hs hy)
 _=6*Ï (ĕ q)*Ï s:=by simp
lemma df{q:ℕ}(hq:0<q){B:Ļ ℝ}(F3:Í B):Ï (ĕ q∩Ņ⁻¹' B)≤6*Ï (ĕ q)*Ï B:=by
 rw[cq,Ϻ B q hq];calc
 Ï (Õ q ''(B∩x2 (0:ℝ) 1))≤6*Ï (ĕ q)*Ï (B∩x2 (0:ℝ) 1):=by
  apply fB hq;·exact F3.inter l8
  ·exact fun _ hy=>⟨hy.2.1,hy.2.2.le⟩
 _≤6*Ï (ĕ q)*Ï B:=by gcongr;exact b6
def Ě(ak:Ļ ℕ)(n:ℕ):Ļ ℝ:=by classical exact if n+1∈ak then ĕ (n+1)else∅
lemma bO(ak:Ļ ℕ)(n:ℕ):Í (Ě ak n):=by
 unfold Ě;split_ifs;·exact Ε
 ·exact MeasurableSet.empty
lemma ba(ak:Ļ ℕ):QT fun m n:ℕ=>vl (Ě ak m) (Ě ak n):=by
 intro m n Gx;unfold Ě;split_ifs;·exact cv Gx
 all_goals simp
lemma dl(ak:Ļ ℕ):(⋃n:ℕ,Ě ak n)=Ą (0:ℝ) 1∩ġ⁻¹' ak:=by
 ext x;constructor
 ·intro hx;obtain⟨n,hn⟩:=eZ.mp hx;have aM:n+1∈ak:=by by_contra nY;simp[Ě,nY]at hn
  have xO:x∈ĕ (n+1):=by simpa[Ě,aM]using hn
  have oT:=aI (n+1) (by omega) xO;have A':=(ľ oT (n+1) (by omega)).2 xO;have A_:ġ x=n+1:=by have ai:=eh oT;exact_mod_cast ai.trans A'
  exact⟨oT,by simpa[A_]using aM⟩
 ·rintro⟨oT,EV⟩;have hq:0<ġ x:=qr oT;let n:=ġ x-1;have Rk:n+1=ġ x:=by dsimp[n];omega
  apply eZ.mpr;refine⟨n,?_⟩;have aM:n+1∈ak:=by simpa[Rk]using EV
  simp only[Ě,ϋ aM];apply(ľ oT (n+1) (by omega)).1;rw[Rk,eh oT]
lemma iN(ak:Ļ ℕ):Ï (Ą (0:ℝ) 1∩ġ⁻¹' ak)=∑' n:ℕ,Ï (Ě ak n):=by rw[←dl ak,z0 (ba ak) (bO ak)]
lemma cH(ak:Ļ ℕ)(n:ℕ){B:Ļ ℝ}(F3:Í B):Ï (Ě ak n∩Ņ⁻¹' B)≤6*Ï (Ě ak n)*Ï B:=by
 classical
  unfold Ě;split_ifs with aM;·exact df (by omega) F3
  ·simp
lemma eg(ak:Ļ ℕ){B:Ļ ℝ}(F3:Í B):Ï ((Ą (0:ℝ) 1∩ġ⁻¹' ak)∩Ņ⁻¹' B)≤6*Ï (Ą (0:ℝ) 1∩ġ⁻¹' ak)*Ï B:=by
 have gg:(Ą (0:ℝ) 1∩ġ⁻¹' ak)∩Ņ⁻¹' B=⋃n:ℕ,Ě ak n∩Ņ⁻¹' B:=by rw[←dl ak,iUnion_inter]
 rw[gg,z0]
 ·calc(∑' n:ℕ,Ï (Ě ak n∩Ņ⁻¹' B))≤∑' n:ℕ,6*Ï (Ě ak n)*Ï B:=ENNReal.tsum_le_tsum fun n=>cH ak n F3
  _=6*(∑' n:ℕ,Ï (Ě ak n))*Ï B:=by simp_rw[BO];rw[ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  _=6*Ï (Ą (0:ℝ) 1∩ġ⁻¹' ak)*Ï B:=by rw[iN ak]
 ·intro m n Gx;exact(ba ak Gx).mono b6 b6
 ·intro n;exact(bO ak n).inter (F3.preimage d7)
end A0
lemma vM(x:ℝ)(j:ℕ):ù x (j+1)=ù (A0.Ņ x) j:=We Ņ j x
lemma vq(x:ℝ)(j:ℕ):ç x (j+1)=ç (A0.Ņ x) j:=by unfold ç;rw[vM]
lemma q3(j:ℕ):á (fun x:ℝ=>(ç x j:ℝ)):=by have h1:á (fun x:ℝ=>ù x j):=A0.d7.iterate j;have h2:á (fun x:ℝ=>⌊(ù x j)⁻¹⌋):=h1.inv.floor;exact(sJ (fun n:ℤ=>(n.toNat:ℝ))).comp h2
def a7(f:ℕ→ℝ)(J:â ℕ):Ļ ℝ:={x:ℝ|∀j∈J,f j≤(ç x j:ℝ)}
lemma h7(f:ℕ→ℝ)(J:â ℕ):Í (a7 f J):=by
 have h:a7 f J=⋂j∈(J:Ļ ℕ),{x:ℝ|f j≤(ç x j:ℝ)}:=by ext x;simp[a7]
 rw[h];exact jg J.countable_toSet (fun j _=>fE Ö (q3 j))
lemma lx{c:ℝ}(hc:1≤c):A0.Ï (Ą (0:ℝ) 1∩A0.ġ⁻¹'{m:ℕ|c≤(m:ℝ)})≤É (2*c⁻¹):=by
 have NI:(0:ℝ)<c:=Ā V5 hc;have xU:(0:ℝ)<c⁻¹:=Vg.mpr NI;have Dn:c⁻¹≤1:=by rw[inv_le_one_iff₀];right;exact hc
 have Ż:Ą (0:ℝ) 1∩A0.ġ⁻¹'{m:ℕ|c≤(m:ℝ)}⊆Ą (0:ℝ) c⁻¹:=by
  rintro x⟨hx,TP⟩;have FC:c≤((A0.ġ x:ℕ):ℝ):=TP;have Lb:1≤A0.ġ x:=by
   by_contra ki;have h0:A0.ġ x=0:=by omega
   rw[h0]at FC;simp at FC;linarith
  have hint:(1:ℤ)≤⌊x⁻¹⌋:=by have:A0.ġ x=(⌊x⁻¹⌋).toNat:=rfl;omega
  have ai:((A0.ġ x:ℕ):ℝ)=((⌊x⁻¹⌋:ℤ):ℝ):=by
   have h:((A0.ġ x:ℕ):ℤ)=⌊x⁻¹⌋:=by have:A0.ġ x=(⌊x⁻¹⌋).toNat:=rfl;omega
   exact_mod_cast kq (fun n:ℤ=>(n:ℝ)) h
  have kc:c≤x⁻¹:=by rw[ai]at FC;exact FC.trans (z1 _)
  exact⟨hx.1,(qC NI hx.1).mp kc⟩
 refine È (ć Ż) ?_;have ef:A0.Ï (Ą (0:ℝ) c⁻¹)≠⊤:=iR _ _;rw[←rp ef];refine ų ?_;have gf:(A0.Ï (Ą (0:ℝ) c⁻¹)).toReal=(Å (1+c⁻¹)-Å (1+0))/Å 2:=A0.dc nC xU.le Dn;rw[gf];have ua:(0.6931471803:ℝ)<Å 2:=aD;have zz:Å (1+c⁻¹)≤c⁻¹:=by have:=aE (by linarith:(0:ℝ)<1+c⁻¹);linarith
 rw[show(1:ℝ)+0=1 by ring,Kg,bZ,ď (by linarith:(0:ℝ)<Å 2)];nlinarith[xU]
lemma rc(A:Ļ ℝ)(hA:Í A):A0.Ï (A0.Ņ⁻¹' A)=A0.Ï A:=by
 conv_rhs=>rw[←A0.nS]
 rw[cl A0.d7 hA]
lemma jb:A0.Ï ((Ą (0:ℝ) 1)ᶜ)=0:=by rw[measure_compl Ε (iR _ _),A0.j2,measure_univ,tsub_self]
lemma ns:∀(n:ℕ)(J:â ℕ)(f:ℕ→ℝ),(∀j∈J,j<n)→(∀j,1≤f j)→A0.Ï (a7 f J)≤∏j∈J,É (12*(f j)⁻¹):=by
 intro n;induction n with
 |zero=>
  intro J f hJ _;have wD:J=∅:=by refine Finset.eq_empty_iff_forall_notMem.mpr (fun j hj=>?_);exact absurd (hJ j hj) (by omega)
  subst wD;have Ci:a7 f ∅=o5:=by ext x;simp[a7]
  rw[Ci,uL,measure_univ]
 |succ n ih=>
  intro J f hJ hf;set zO:â ℕ:=(J.erase 0).image (fun j=>j-1)with wK;set Bm:ℕ→ℝ:=fun k=>f (k+1)with yQ;set B:Ļ ℝ:=a7 Bm zO with G7;have F3:Í B:=h7 _ _;have FR:∀k∈zO,k<n:=by intro k hk;rw[wK,ζ]at hk;obtain⟨j,hj,rfl⟩:=hk;have NF:j∈J:=eo hj;have JY:j≠0:=ϔ hj;have:=hJ j NF;omega
  have R_:=ih zO Bm FR (fun k=>hf (k+1));have x8:a7 f (J.erase 0)=A0.Ņ⁻¹' B:=by
   ext x;simp only[G7,a7,Č,υ,wK,yQ,ζ];constructor
   ·rintro h k⟨j,hj,rfl⟩;have JY:j≠0:=ϔ hj;have Lu:j-1+1=j:=by omega
    rw[←vq x (j-1),Lu];exact h j hj
   ·intro h j hj;have JY:j≠0:=ϔ hj;have Lu:j-1+1=j:=by omega
    have aM:∃a∈J.erase 0,a-1=j-1:=⟨j,hj,rfl⟩;have:=h (j-1) aM;rw[←vq x (j-1),Lu]at this;exact this
  have wx:∏k∈zO,É (12*(Bm k)⁻¹)=∏j∈J.erase 0,É (12*(f j)⁻¹):=by
   rw[wK,kd ?inj];case inj=>intro a ha b hb ra;have GS:a≠0:=ϔ ha;have v2:b≠0:=ϔ hb;have T9:a-1=b-1:=ra;omega
   refine ϓ rfl (fun j hj=>?_);have JY:j≠0:=ϔ hj;have Lu:j-1+1=j:=by omega
   rw[yQ];simp only[Lu]
  by_cases h0:(0:ℕ)∈J
  ·set ak:Ļ ℕ:={m:ℕ|f 0≤(m:ℝ)}with IL;set G:Ļ ℝ:=Ą (0:ℝ) 1∩A0.ġ⁻¹' ak with Sa;have Ż:a7 f J⊆(G∩A0.Ņ⁻¹' B)∪(Ą (0:ℝ) 1)ᶜ:=by
    intro x hx;by_cases Ny:x∈Ą (0:ℝ) 1
    ·left;refine⟨⟨Ny,?_⟩,?_⟩;·show f 0≤((A0.ġ x:ℕ):ℝ);exact hx 0 h0
     ·have Nz:x∈a7 f (J.erase 0):=fun j hj=>hx j (eo hj);rw[x8]at Nz;exact Nz
    ·right;exact Ny
   have Qj:A0.Ï G≤É (2*(f 0)⁻¹):=lx (hf 0);calc A0.Ï (a7 f J)≤A0.Ï ((G∩A0.Ņ⁻¹' B)∪(Ą (0:ℝ) 1)ᶜ):=ć Ż
   _≤A0.Ï (G∩A0.Ņ⁻¹' B)+A0.Ï ((Ą (0:ℝ) 1)ᶜ):=fI _ _
   _=A0.Ï (G∩A0.Ņ⁻¹' B):=by rw[jb,kr]
   _≤6*A0.Ï G*A0.Ï B:=A0.eg ak F3
   _≤6*É (2*(f 0)⁻¹)*∏k∈zO,É (12*(Bm k)⁻¹):=Gb (Gb nC Qj) R_
   _=É (12*(f 0)⁻¹)*∏j∈J.erase 0,É (12*(f j)⁻¹):=by rw[wx];congr 1;rw[show(6:ℝ≥0∞)=É 6 by simp,←ab (by norm_num:(0:ℝ)≤6)];congr 1;ring
   _=∏j∈J,É (12*(f j)⁻¹):=di J (fun j=>É (12*(f j)⁻¹)) h0
  ·have Dc:J.erase 0=J:=Finset.erase_eq_of_notMem h0;have pD:a7 f J=A0.Ņ⁻¹' B:=by rw[←Dc];exact x8
   rw[pD,rc B F3,G7];calc A0.Ï (a7 Bm zO)≤∏k∈zO,É (12*(Bm k)⁻¹):=R_
   _=∏j∈J.erase 0,É (12*(f j)⁻¹):=wx
   _=∏j∈J,É (12*(f j)⁻¹):=by rw[Dc]
lemma ς:∃C:ℝ,0<C∧∀(s:ℕ)(js:Ķ s→ℕ)(A:Ķ s→ℝ),bS js→(∀i,1≤A i)→(MeasureTheory.volume {α:ℝ|α∈Á (0:ℝ) 1∧∀i,A i≤(ç α (js i):ℝ)}).toReal≤C^s*∏i,(A i)⁻¹:=by
 refine⟨24,by norm_num,?_⟩;intro s js A sy hA;have G8:∀i,(0:ℝ)<A i:=fun i=>Ā V5 (hA i);have on:(0:ℝ)≤∏i,(A i)⁻¹:=χ (fun i _=>(Vg.mpr (G8 i)).le);set S:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i,A i≤(ç α (js i):ℝ)}with RT;rcases aK s with hs|hs
 ·subst hs;have Ż:S⊆Á (0:ℝ) 1:=fun x hx=>hx.1;have:volume S≤1:=by refine È (ć Ż) ?_;rw[û];simp
  calc(volume S).toReal≤(1:ℝ≥0∞).toReal:=Ĥ (by simp) this
  _=1:=by simp
  _≤(24:ℝ)^0*∏i:Ķ 0,(A i)⁻¹:=by simp
 set J:â ℕ:=Finset.image js Ď with GY;set f:ℕ→ℝ:=Wg js A (fun _=>1)with LK;have IE:∀i,f (js i)=A i:=fun i=>sy.extend_apply A (fun _=>1) i;have TN:∀j,1≤f j:=by
  intro j;by_cases h:∃i,js i=j;·obtain⟨i,rfl⟩:=h;rw[IE i];exact hA i
  ·rw[LK,Wf _ _ _ h]
 set E:Ļ ℝ:=Ą (0:ℝ) 1∩a7 f J with Sc;have Qp:Í E:=Ε.inter (h7 _ _);have np:E⊆Ą (0:ℝ) 1:=b6;have Ul:S⊆E:=by rintro x⟨v1,zs⟩;refine⟨⟨v1.1,v1.2.le⟩,?_⟩;intro j hj;rw[GY,ζ]at hj;obtain⟨i,-,rfl⟩:=hj;rw[IE i];exact zs i
 have IB:A0.Ï E≤∏j∈J,É (12*(f j)⁻¹):=by
  refine È (ć inter_subset_right) ?_;obtain⟨n,hn⟩:∃n:ℕ,∀j∈J,j<n:=by refine⟨(J.sup id)+1,fun j hj=>?_⟩;have h:=x3 (f:=id) hj;simp only[id_eq]at h;omega
  exact ns n J f hn TN
 have FK:∀ᵐx∂(A0.Ï.restrict E),A0.ţ x≤2:=by
  refine(No Qp).mpr (Ê (fun x hx=>?_));have v1:x∈mZ (0:ℝ) 1:=⟨(np hx).1.le,(np hx).2⟩;have hb:=(A0.ib v1).2;have jw:Å 2<0.6931471808:=uJ;calc A0.ţ x=É (A0.Ň x):=rfl
  _≤É 2:=ų (by linarith)
  _=2:=by simp
 have O6:volume E≤2*A0.Ï E:=by
  have h1:volume E=(volume.restrict (Ą (0:ℝ) 1)) E:=by rw[Ŋ Qp,inter_eq_self_of_subset_left np]
  rw[h1,←A0.de,Ĩ _ Qp];calc∫⁻x in E,A0.ţ x∂A0.Ï≤∫⁻_ in E,2∂A0.Ï:=ru FK
  _=2*A0.Ï E:=w_ _ _
 have Ia:∏j∈J,É (12*(f j)⁻¹)=∏i,É (12*(A i)⁻¹):=by rw[GY,kd (fun a _ b _ ra=>sy ra)];exact ϓ rfl (fun i _=>by rw[IE i])
 have AS:∏i,É (12*(A i)⁻¹)=É (12^s*∏i,(A i)⁻¹):=by rw[←ENNReal.ofReal_prod_of_nonneg (fun i _=>by have:=G8 i;positivity),ct,Į];simp
 have jZ:volume S≤É (2*(12^s*∏i,(A i)⁻¹)):=by
  calc volume S≤volume E:=ć Ul
  _≤2*A0.Ï E:=O6
  _≤2*∏j∈J,É (12*(f j)⁻¹):=by exact Gb nC IB
  _=2*É (12^s*∏i,(A i)⁻¹):=by rw[Ia,AS]
  _=É (2*(12^s*∏i,(A i)⁻¹)):=by rw[show(2:ℝ≥0∞)=É 2 by simp,←ab (by norm_num:(0:ℝ)≤2)]
 have Fa:(volume S).toReal≤2*(12^s*∏i,(A i)⁻¹):=by refine È (Ĥ ļ jZ) ?_;rw[Ž (by positivity)]
 refine È Fa ?_;have h2:(2:ℝ)≤2^s:=by
  calc(2:ℝ)=2^1:=by norm_num
  _≤2^s:=dg (by norm_num) hs
 have oV:(2:ℝ)*12^s≤24^s:=by
  have Sn:(0:ℝ)<12^s:=by positivity
  calc(2:ℝ)*12^s≤2^s*12^s:=by nlinarith
  _=24^s:=by rw[←b0];norm_num
 calc 2*(12^s*∏i,(A i)⁻¹)=(2*12^s)*∏i,(A i)⁻¹:=by ring
 _≤24^s*∏i,(A i)⁻¹:=by exact Ð oV on
open B0
namespace A6
section
variable{k:ℕ}{s:â ℕ}
def ë(f:Ķ k↪(s:â ℕ)):Ķ k→ℕ:=fun Ô=>(f Ô:ℕ)
def Nc(g:Ķ k→ℕ):Prop:=∀a b:Ķ k,g a=g b→a=b
lemma rZ(g:Ķ k→ℕ):Nc g↔bS g:=⟨fun h a b ra=>h a b ra,fun h a b ra=>h ra⟩
lemma fs(f:Ķ k↪(s:â ℕ)):Nc (ë f):=by intro a b h;exact f.injective (Subtype.ext h)
lemma eU:bS (fun f:Ķ k↪(s:â ℕ)=>ë f):=by intro f g h;apply Function.Embedding.ext;intro Ô;exact Subtype.ext (congrFun h Ô)
end
lemma Ü:Ç (fun n:ℕ=>Â n) ì ì:=cT.comp aB
lemma ϳ(c:ℝ)(B:Ļ ℝ){δ:ℝ}(wN:∀x∈B,δ≤|x|){n:ℕ}(hn:0<Â n){j:ℕ}{α:ℝ}(Ŭ:α∈Ý c n B j):8*δ*Â n≤(ç α j:ℝ):=by
 have CE:ú α n j∈B:=Ŭ.2;have B_:δ≤|ú α n j|:=wN _ CE;have IY:0≤W (Ė α n j):=sd _;have on:(0:ℝ)≤(ç α j:ℝ)*W (Ė α n j):=ō (Ĕ _) IY;have d3:|ú α n j|=(ç α j:ℝ)*W (Ė α n j)/Â n:=by rw[ú,eI,tA,ſ,nM,jC,xH,pW,aZ,è hn.le,è on]
 rw[d3,Ů hn]at B_;have PL:W (Ė α n j)≤1/8:=lC _;have n0:(ç α j:ℝ)*W (Ė α n j)≤(ç α j:ℝ)*(1/8):=Ä PL (Ĕ _);linarith
lemma uN(c:ℝ)(B:Ļ ℝ){δ:ℝ}(bF:0<δ)(wN:∀x∈B,δ≤|x|)(k:ℕ):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀f:Ķ k↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ (Ý c n B) f)≤(C/Â n)^k:=by
 obtain⟨ϯ,fT,hC⟩:=ς;refine⟨ϯ/(8*δ),by positivity,?_⟩;have h1:∀ᶠn:ℕ in ì,(1:ℝ)≤8*δ*Â n:=by have:Ç (fun n:ℕ=>8*δ*Â n) ì ì:=ŕ (by positivity) Ü;exact this.eventually_ge_atTop 1
 have h2:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=Ü.eventually_gt_atTop 0;filter_upwards[h1,h2]with n nJ t' f;set qw:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ k,(fun _:Ķ k=>8*δ*Â n) i≤(ç α (ë f i):ℝ)}with ug;have aG:(volume qw).toReal≤ϯ^k*∏_i:Ķ k,(8*δ*Â n)⁻¹:=hC k (ë f) (fun _=>8*δ*Â n) ((rZ _).mp (fs f)) (fun _=>nJ);have Ż:A0.Ċ (Ý c n B) f∩Á (0:ℝ) 1⊆qw:=by rintro α⟨Ŭ,jt⟩;refine⟨jt,fun i=>?_⟩;exact ϳ c B wN t' (ł.mp Ŭ i)
 have ef:volume qw≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
 have bm:unifIoo.real (A0.Ċ (Ý c n B) f)≤(volume qw).toReal:=by rw[Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć Ż)
 refine È bm (È aG (ń ?_));rw[Į,Ő,ŋ,←b0,nL,←Ų]
end A6
namespace B7
lemma qj{Ω:Type*}[o_ Ω](ν:õ Ω)[o9 ν]{f:Ω→ℝ}(bm:á f)(rr:∀ω,0≤f ω){M K:ℝ}(hM:0≤M)(Fy:∀ω,f ω≤M)(hK:0≤K)(fj:∀t:ℝ,0<t→(ν {ω|t<f ω}).toReal≤K/(1+t)):∫ω,(f ω)^2∂ν≤2*K*M:=by
 have UE:(0:ℝ)≤2*K*M:=ō (by linarith) hM;have hg:∀x:ℝ,(∫t in(0:ℝ)..x,2*t)=x^2:=by intro x;rw[ϟ,V7];ring
 have rq:=lintegral_comp_eq_lintegral_meas_lt_mul (f:=f) (g:=fun t:ℝ=>2*t) ν (Ê rr) bm.aemeasurable (fun t _=>(fF.mul v7).intervalIntegrable 0 t) (by filter_upwards[Ź et]with t ht;have Vv:(0:ℝ)<t:=ht;linarith);have aG:(∫⁻t in x1 (0:ℝ),ν {a|t<f a}*É (2*t))≤É (2*K*M):=by
  have ū:(∫⁻t in x1 (0:ℝ),ν {a|t<f a}*É (2*t))≤∫⁻t in x1 (0:ℝ),(Á (0:ℝ) M).indicator (fun _=>É (2*K)) t:=by
   refine ru ?_;filter_upwards[Ź et]with t ht;have Rc:(0:ℝ)<t:=ht;by_cases Ra:t<M
   ·rw[Ñ (tB.mpr ⟨Rc,Ra⟩)];have h1:ν {a|t<f a}≤É (K/(1+t)):=by rw[←rp (iR ν {a|t<f a})];exact ų (fj t Rc)
    have h2:É (K/(1+t))*É (2*t)≤É (2*K):=by rw[←ab (by positivity)];refine ų ?_;rw[gp,ď (by linarith)];nlinarith
    exact È (N4 h1 _) h2
   ·have wD:{a|t<f a}=(∅:Ļ Ω):=by ext a;simp only[Č,cB,yt,g2];exact È (Fy a) (g2.mp Ra)
    rw[wD];simp
  refine È ū ?_;have gg:(volume.restrict (x1 (0:ℝ))) (Á (0:ℝ) M)=É M:=by rw[Ŋ ó,Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,û,bZ]
  rw[vZ ó,w_,gg,←ab (by linarith)]
 have ef:(∫⁻ω,É ((f ω)^2)∂ν)≤É (2*K*M):=by
  have pD:(∫⁻ω,É ((f ω)^2)∂ν)=∫⁻t in x1 (0:ℝ),ν {a|t<f a}*É (2*t):=by rw[←rq];simp only[hg]
  rw[pD];exact aG
 rw[integral_eq_lintegral_of_nonneg_ae (Ê fun ω=>dL (f ω)) ((bm.pow_const 2).aestronglyMeasurable)];calc(∫⁻ω,É ((f ω)^2)∂ν).toReal≤(É (2*K*M)).toReal:=Ĥ ļ ef
 _=2*K*M:=Ž UE
lemma ta(t:ℝ)(ht:0<t):(max (8*t) 1)⁻¹≤2/(1+t):=by
 rcases gF (8*t) 1 with h|h;·rw[Ek h,Vh,Ů (by linarith:(0:ℝ)<1+t)];linarith
 ·rw[yB h.le,inv_eq_one_div,ŝ (by linarith:(0:ℝ)<8*t) (by linarith:(0:ℝ)<1+t)];linarith
lemma c_(ε α:ℝ)(n j:ℕ):Ò ε α n j≤eI α n j:=by
 unfold Ò;split_ifs with h;·exact nC
 ·exact oi α n j
lemma am{S:Ļ ℝ}(hS:S⊆Á (0:ℝ) 1):volume S≠⊤:=by refine Ŝ ?_ (ć hS);rw[û];simp
lemma d9{α:ℝ}{n j:ℕ}{t:ℝ}(ht:0<t)(h:t<eI α n j):max (8*t) 1≤((ç α j:ℕ):ℝ):=by
 have h8:(8:ℝ)*t<(ç α j:ℝ):=by have:=pp α n j;linarith
 have GK:(0:ℝ)<(ç α j:ℝ):=eu (by linarith:(0:ℝ)<8*t) h8;have J1:(1:ℝ)≤((ç α j:ℕ):ℝ):=by
  have oo:ç α j≠0:=by intro hz;rw[hz]at GK;simp at GK
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr oo
 exact max_le h8.le J1
lemma lN:∃C:ℝ,0<C∧∀(n j:ℕ)(t:ℝ),0<t→(volume {α:ℝ|α∈Á (0:ℝ) 1∧t<eI α n j}).toReal≤C/(1+t):=by
 obtain⟨ϯ,fT,fk⟩:=ς;refine⟨2*ϯ,by linarith,?_⟩;intro n j t ht;have sy:bS (fun _:Ķ 1=>j):=fun a b _=>Subsingleton.elim a b;have hA:∀_i:Ķ 1,(1:ℝ)≤ max (8*t) 1:=fun _=>Ũ _ _;have Cn:=fk 1 (fun _:Ķ 1=>j) (fun _:Ķ 1=>max (8*t) 1) sy hA;have fl:(volume {α:ℝ|α∈Á (0:ℝ) 1∧t<eI α n j}).toReal≤(volume {α:ℝ|α∈Á (0:ℝ) 1∧∀_i:Ķ 1,max (8*t) 1≤((ç α j:ℕ):ℝ)}).toReal:=by refine Ĥ (am (fun α Ŭ=>Ŭ.1)) (ć ?_);rintro α⟨Ŭ,OZ⟩;exact⟨Ŭ,fun _=>d9 ht OZ⟩
 refine È fl (È Cn ?_);simp only[Į,Ő,ŋ,Va];calc ϯ*(max (8*t) 1)⁻¹≤ϯ*(2/(1+t)):=Ä (ta t ht) fT.le
 _=2*ϯ/(1+t):=by ring
lemma q4:∃C:ℝ,0<C∧∀(n j k:ℕ),j≠k→∀(s t:ℝ),0<s→0<t→(volume {α:ℝ|α∈Á (0:ℝ) 1∧s<eI α n j∧t<eI α n k}).toReal≤C/((1+s)*(1+t)):=by
 obtain⟨ϯ,fT,fk⟩:=ς;refine⟨4*ϯ^2,by positivity,?_⟩;intro n j k JX s t hs ht;have Rf:(0:ℝ)<1+s:=by linarith
 have Vu:(0:ℝ)<1+t:=by linarith
 have sy:bS (![j,k]:Ķ 2→ℕ):=by intro a b ra;fin_cases a<;>fin_cases b<;>simp_all
 have hA:∀i:Ķ 2,(1:ℝ)≤(![max (8*s) 1,max (8*t) 1]:Ķ 2→ℝ) i:=by intro i;fin_cases i<;>simp
 have Cn:=fk 2 ![j,k] ![max (8*s) 1,max (8*t) 1] sy hA;have fl:(volume {α:ℝ|α∈Á (0:ℝ) 1∧s<eI α n j∧t<eI α n k}).toReal≤(volume {α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ 2,(![max (8*s) 1,max (8*t) 1]:Ķ 2→ℝ) i≤((ç α ((![j,k]:Ķ 2→ℕ) i):ℕ):ℝ)}).toReal:=by
  refine Ĥ (am (fun α Ŭ=>Ŭ.1)) (ć ?_);rintro α⟨Ŭ,hj,hk⟩;refine⟨Ŭ,fun i=>?_⟩;fin_cases i;·simpa using d9 hs hj
  ·simpa using d9 ht hk
 refine È fl (È Cn ?_);rw[Fin.prod_univ_two];simp only[Matrix.cons_val_zero,Matrix.cons_val_one];have TZ:=ta s hs;have TY:=ta t ht;have th:(max (8*s) 1)⁻¹*(max (8*t) 1)⁻¹≤(2/(1+s))*(2/(1+t)):=Ϙ TZ TY (by positivity) (by positivity);calc ϯ^2*((max (8*s) 1)⁻¹*(max (8*t) 1)⁻¹)≤ϯ^2*((2/(1+s))*(2/(1+t))):=Ä th (by positivity)
 _=4*ϯ^2/((1+s)*(1+t)):=by field_simp;ring
lemma mC:∃C:ℝ,0<C∧∀(ε:ℝ),0≤ε→∀(n j:ℕ),(∫α in Á (0:ℝ) 1,(Ò ε α n j)^2)≤C*ε*Â n:=by
 obtain⟨K,hK,fj⟩:=lN;refine⟨2*K,by linarith,?_⟩;intro ε ś n j;haveI:=î;have P0:(0:ℝ)≤ε*Â n:=ō ś (ap n);have lo:=qj (volume.restrict (Á (0:ℝ) 1)) (Ć ε n j) (fun α=>ŵ ε α n j) (M:=ε*Â n) (K:=K) P0 (fun α=>bT ε ś α n j) hK.le ?_
 ·calc(∫α in Á (0:ℝ) 1,(Ò ε α n j)^2)≤2*K*(ε*Â n):=lo
  _=2*K*ε*Â n:=by ring
 ·intro t ht;have Le:Í {α:ℝ|t<Ò ε α n j}:=Ϟ Ö (Ć ε n j);rw[Ŋ Le];have Ż:{α:ℝ|t<Ò ε α n j}∩Á (0:ℝ) 1⊆{α:ℝ|α∈Á (0:ℝ) 1∧t<eI α n j}:=by rintro α⟨h1,h2⟩;exact⟨h2,Ā h1 (c_ ε α n j)⟩
  exact È (Ĥ (am (fun α Ŭ=>Ŭ.1)) (ć Ż)) (fj n j t ht)
lemma nt{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(j:ℕ):ù α j*ù α (j+1)≤1/2:=by
 have hj:=Ŗ Ŭ Ŀ j;have GD:=Ŗ Ŭ Ŀ (j+1);have ŷ:=gx Ŭ Ŀ j;have J1:1≤ç α j:=jK Ŭ Ŀ j;rcases gF 2 (ç α j)with h2|h2
 ·have RI:(2:ℝ)≤(ç α j:ℝ):=by exact_mod_cast h2
  have lr:(2:ℝ)<(ù α j)⁻¹:=by rw[ŷ];linarith[GD.1]
  have Vr:2*ù α j<1:=by have h:=k6 lr hj.1;rwa[rt (Τ hj.1)]at h
  nlinarith[hj.1,GD.1,GD.2]
 ·have Pq:ç α j=1:=by omega
  have lr:(ù α j)⁻¹=1+ù α (j+1):=by rw[ŷ,Pq];norm_num
  have iL:ù α j*(1+ù α (j+1))=1:=by rw[←lr,g5 (Τ hj.1)]
  nlinarith[iL,hj.1,GD.2,Ej GD.2 hj.1]
lemma kC(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ):((ā α n (j+1):ℕ):ℝ)≤((ā α n j:ℕ):ℝ)*ù α j:=by
 have hx:=(Ŗ Ŭ Ŀ j).1;have rr:(0:ℝ)≤((ā α n j:ℕ):ℝ)*ù α j:=ō (Ĕ _) hx.le;have Ao:(0:ℤ)≤⌊((ā α n j:ℕ):ℝ)*ù α j⌋:=rm.mpr rr;have ai:((⌊((ā α n j:ℕ):ℝ)*ù α j⌋.toNat:ℕ):ℝ)=((⌊((ā α n j:ℕ):ℝ)*ù α j⌋:ℤ):ℝ):=by exact_mod_cast kq (fun m:ℤ=>(m:ℝ)) (eC Ao)
 rw[fS,ai];exact z1 _
lemma tj(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ):((ā α n (j+2):ℕ):ℝ)≤((ā α n j:ℕ):ℝ)/2:=by have h1:=kC α Ŭ Ŀ n (j+1);have h2:=kC α Ŭ Ŀ n j;have v1:=(Ŗ Ŭ Ŀ (j+1)).1;have IP:=nt Ŭ Ŀ j;have PY:(0:ℝ)≤((ā α n j:ℕ):ℝ):=Ĕ _;nlinarith[h1,h2,v1,IP,PY]
lemma sz(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n m:ℕ):((ā α n (2*m):ℕ):ℝ)≤(n:ℝ)/2^m:=by
 induction m with
 |zero=>simp[j0]
 |succ m ih=>
  have ū:=tj α Ŭ Ŀ n (2*m);have pD:2*(m+1)=2*m+2:=by ring
  rw[pD];have oV:(0:ℝ)<2^m:=by positivity
  calc((ā α n (2*m+2):ℕ):ℝ)≤((ā α n (2*m):ℕ):ℝ)/2:=ū
  _≤((n:ℝ)/2^m)/2:=by linarith
  _=(n:ℝ)/2^(m+1):=by rw[fC];ring
lemma pg(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n m:ℕ)(h:(n:ℝ)<2^m):þ α n≤2*m:=by
 have oV:(0:ℝ)<2^m:=by positivity
 have hb:=sz α Ŭ Ŀ n m;have kB:((ā α n (2*m):ℕ):ℝ)<1:=by have:(n:ℝ)/2^m<1:=(JD oV).mpr h;linarith
 have hz:ā α n (2*m)=0:=by
  have:ā α n (2*m)<1:=by exact_mod_cast kB
  omega
 exact xk hz
lemma gO(α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ)(hn:1≤n):((þ α n:ℕ):ℝ)≤2*Â n/Å 2+2:=by
 have ua:(0:ℝ)<Å 2:=Β (by norm_num);have nJ:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 have CB:(0:ℝ)<(n:ℝ):=by linarith
 have Uw:(0:ℝ)≤Å (n:ℝ):=fZ nJ;have hq:(0:ℝ)≤Å (n:ℝ)/Å 2:=by positivity
 set m:ℕ:=⌊Å (n:ℝ)/Å 2⌋₊+1 with hm;have Lf:Å (n:ℝ)/Å 2<(m:ℝ):=by have h:=Ϛ (Å (n:ℝ)/Å 2);rw[hm];push_cast;exact h
 have OY:(m:ℝ)≤Å (n:ℝ)/Å 2+1:=by have h:=aN hq;rw[hm];push_cast;linarith
 have oV:(n:ℝ)<2^m:=by
  have h1:Å (n:ℝ)<(m:ℝ)*Å 2:=by rw[kp ua]at Lf;linarith
  have h2:Å ((2:ℝ)^m)=(m:ℝ)*Å 2:=by rw[Kf]
  have h3:Real.exp (Å (n:ℝ))<Real.exp ((m:ℝ)*Å 2):=xg.mpr h1;rwa[vu CB,←h2,vu (by positivity)]at h3
 have S8:=pg α Ŭ Ŀ n m oV;have S7:((þ α n:ℕ):ℝ)≤2*(m:ℝ):=by exact_mod_cast S8
 unfold Â;have:2*(Å (n:ℝ)/Å 2)=2*Å (n:ℝ)/Å 2:=by ring
 linarith
lemma pf:∃κ:ℝ,0<κ∧∃N:ℕ,∀n:ℕ,N≤n→∑j∈À (n+1),(if κ*Â n≤(j:ℝ)then(volume {α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}).toReal else 0)≤1:=by
 have ua:(0:ℝ)<Å 2:=Β (by norm_num);refine⟨2/Å 2+2,by positivity,3,fun n hn=>?_⟩;have nJ:1≤n:=by omega
 have xc:(1:ℝ)≤Â n:=by
  unfold Â;have h3:(3:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have no:Real.exp 1<(n:ℝ):=by have h:=uK;linarith
  exact bE ((zh (by linarith:(0:ℝ)<(n:ℝ))).mpr no)
 refine le_of_eq_of_le (e0 fun j _=>?_) b7;split_ifs with hj
 ·have wz:volume {α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}=0:=by
   refine cV (fun α Ŭ=>?_) ((eB ((↑):ℚ→ℝ)).measure_zero volume);by_contra ki;have Ŀ:ý α:=by simpa[ý]using ki
   have kc:=gO α Ŭ.1 Ŀ n nJ;have VG:((j:ℕ):ℝ)<((þ α n:ℕ):ℝ):=by exact_mod_cast Ŭ.2
   have iL:2*Â n/Å 2+2≤(j:ℝ):=by
    have no:(2/Å 2+2)*Â n=2*Â n/Å 2+2*Â n:=by field_simp
    rw[no]at hj;linarith
   linarith
  rw[wz];simp
 ·rfl
lemma sF(c ε:ℝ)(ś:0<ε)(n j:ℕ):(∫α in Á (0:ℝ) 1,(ò c ε α n j)^2)≤ε^2*(volume {α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}).toReal:=by
 haveI:=î;have FM:Í {α:ℝ|j<þ α n}:=i2 n trivial;have te:(0:ℝ)≤ε^2:=by positivity
 have H3:ö (fun α:ℝ=>(ò c ε α n j)^2) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ ((ť c ε n j).pow_const 2) (M:=ε^2) ?_;intro α;have h:=ŧ c ε ś.le α n j;rw[nM];exact Ĭ (ċ _) h 2
 have AV:ö (fun α:ℝ=>{β:ℝ|j<þ β n}.indicator (fun _=>ε^2) α) (volume.restrict (Á (0:ℝ) 1)):=by
  refine Ğ (Ö.indicator FM) (M:=ε^2) ?_;intro α;by_cases h:α∈{β:ℝ|j<þ β n};·rw[Ñ h,è te]
  ·rw[Ì h,fG];exact te
 have gV:∀α:ℝ,(ò c ε α n j)^2≤{β:ℝ|j<þ β n}.indicator (fun _=>ε^2) α:=by
  intro α;by_cases h:j∈ÿ c α n;·have aM:α∈{β:ℝ|j<þ β n}:=à.mp (d2 j h);rw[Ñ aM];have hb:=Ĭ (ċ (ò c ε α n j)) (ŧ c ε ś.le α n j) 2;rwa[yq]at hb
  ·simp only[ò,ϙ h];have rr:(0:ℝ)≤{β:ℝ|j<þ β n}.indicator (fun _=>ε^2) α:=ź (fun _ _=>te) α;simpa using rr
 calc(∫α in Á (0:ℝ) 1,(ò c ε α n j)^2)≤∫α in Á (0:ℝ) 1,{β:ℝ|j<þ β n}.indicator (fun _=>ε^2) α:=aQ H3 AV gV
 _=ε^2*(volume {α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}).toReal:=by
  rw[bg FM,č,Κ,Ϸ,Ŋ FM];have gg:{β:ℝ|j<þ β n}∩Á (0:ℝ) 1={α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}:=by ext α;simp[and_comm]
  rw[gg];ring
lemma uu(c:ℝ):∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→∃S:â ℕ,S⊆À (n+1)∧(S.card:ℝ)≤κ*Â n∧∑j∈À (n+1)\S,(∫α in Á (0:ℝ) 1,(ò c ε α n j)^2)≤ε:=by
 classical
  obtain⟨κ,yy,M',MA⟩:=pf;refine⟨κ+2,by linarith,?_⟩;intro ε ś f2;refine⟨max M' 3,fun n hn=>?_⟩;have Ld:M'≤n:=È (Ş _ _) hn;have Ai:3≤n:=È (Ũ _ _) hn;have xc:(1:ℝ)≤Â n:=by
   unfold Â;have h3:(3:ℝ)≤(n:ℝ):=by exact_mod_cast Ai
   have no:Real.exp 1<(n:ℝ):=by have h:=uK;linarith
   exact bE ((zh (by linarith:(0:ℝ)<(n:ℝ))).mpr no)
  have MK:(0:ℝ)≤κ*Â n:=ō yy.le (by linarith);set p:ℕ→Prop:=fun j=>κ*Â n≤(j:ℝ)with hp;refine⟨(À (n+1)).filter (fun j=>¬p j),bj _ _,?_,?_⟩
  ·have Ż:(À (n+1)).filter (fun j=>¬p j)⊆À ⌈κ*Â n⌉₊:=by intro j hj;have TA:¬p j:=(ê.mp hj).2;have kB:(j:ℝ)<κ*Â n:=Vf TA;exact à.mpr (Nat.lt_ceil.mpr kB)
   have ĩ:(((À (n+1)).filter (fun j=>¬p j)).card:ℝ)≤(⌈κ*Â n⌉₊:ℝ):=by have h:=ύ Ż;rw[Ĉ]at h;exact_mod_cast h
   have Dp:(⌈κ*Â n⌉₊:ℝ)<κ*Â n+1:=Ϭ MK;linarith
  ·have H5:À (n+1)\(À (n+1)).filter (fun j=>¬p j)=(À (n+1)).filter p:=by rw[Finset.filter_not,Finset.sdiff_sdiff_eq_self (bj _ _)]
   rw[H5];have ū:∑j∈(À (n+1)).filter p,(∫α in Á (0:ℝ) 1,(ò c ε α n j)^2)≤∑j∈(À (n+1)).filter p,ε^2*(volume {α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}).toReal:=æ fun j _=>sF c ε ś n j;have ln:∑j∈(À (n+1)).filter p,(volume {α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}).toReal≤1:=by rw[o'];exact MA n Ld
   have te:(0:ℝ)≤ε^2:=by positivity
   calc∑j∈(À (n+1)).filter p,(∫α in Á (0:ℝ) 1,(ò c ε α n j)^2)≤∑j∈(À (n+1)).filter p,ε^2*(volume {α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}).toReal:=ū
   _=ε^2*∑j∈(À (n+1)).filter p,(volume {α:ℝ|α∈Á (0:ℝ) 1∧j<þ α n}).toReal:=by rw[ĸ]
   _≤ε^2*1:=Ä ln te
   _≤ε:=by nlinarith
lemma we(m:ℕ)(I:ℕ→ℕ→ℝ):(∑j∈À m,∑k∈À m,I j k)=(∑j∈À m,I j j)+∑j∈À m,∑k∈À m,(if j=k then 0 else I j k):=by
 rw[←Ŕ];refine Û rfl fun j hj=>?_;have gV:∀k∈À m,I j k=(if j=k then I j k else 0)+(if j=k then 0 else I j k):=by intro k _;split_ifs<;>ring
 rw[Û rfl gV,Ŕ,Finset.sum_ite_eq];simp[hj]
lemma n2(c ε:ℝ)(ś:0<ε)(n j:ℕ):(∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j)≤∫α in Á (0:ℝ) 1,(ò c ε α n j)^2:=by
 haveI:=î;have NE:á fun α:ℝ=>ò c ε α n j:=ť c ε n j;have DS:ö (fun α:ℝ=>ò c ε α n j) (volume.restrict (Á (0:ℝ) 1)):=Ğ NE (fun α=>ŧ c ε ś.le α n j);have Qc:ö (fun α:ℝ=>(ò c ε α n j-0)^2) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ ((NE.sub Ö).pow_const 2) (M:=ε^2) ?_;intro α;have h:=ŧ c ε ś.le α n j;rw[bZ,nM];exact Ĭ (ċ _) h 2
 have h1:=pu DS 0 Qc;have r1:(∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j)=∫α in Á (0:ℝ) 1,(ò c ε α n j-∫β in Á (0:ℝ) 1,ò c ε β n j)^2:=by refine Ĺ (Ê fun α=>?_);simp only[Ë];ring
 have OJ:(∫α in Á (0:ℝ) 1,(ò c ε α n j-0)^2)=∫α in Á (0:ℝ) 1,(ò c ε α n j)^2:=by refine Ĺ (Ê fun α=>?_);simp only[bZ]
 rw[r1,←OJ];exact h1
lemma pQ(c ε:ℝ)(ś:0<ε)(n j:ℕ)(hL:0<Â n)(ό:ℝ)(oq:(∫α in Á (0:ℝ) 1,(Ò ε α n j)^2)≤ό*ε*Â n):(∫α in Á (0:ℝ) 1,(ò c ε α n j)^2)≤ό*ε/Â n:=by
 haveI:=î;have NE:á fun α:ℝ=>ò c ε α n j:=ť c ε n j;have H3:ö (fun α:ℝ=>(ò c ε α n j)^2) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ (NE.pow_const 2) (M:=ε^2) ?_;intro α;have h:=ŧ c ε ś.le α n j;rw[nM];exact Ĭ (ċ _) h 2
 have wE:ö (fun α:ℝ=>(Ò ε α n j/Â n)^2) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ (((Ć ε n j).div Ö).pow_const 2) (M:=ε^2) ?_;intro α;have h0:=Ţ ε α n j;have So:=aA ε ś.le α n j;rw[nM,è h0];exact Ĭ h0 So 2
 have kc:(∫α in Á (0:ℝ) 1,(ò c ε α n j)^2)≤∫α in Á (0:ℝ) 1,(Ò ε α n j/Â n)^2:=by
  refine aQ H3 wE (fun α=>?_);simp only[ò];split_ifs with h;·exact nC
  ·simpa using dL (Ò ε α n j/Â n)
 refine È kc ?_;have yU:(∫α in Á (0:ℝ) 1,(Ò ε α n j/Â n)^2)=(∫α in Á (0:ℝ) 1,(Ò ε α n j)^2)/(Â n)^2:=by rw[←Ρ];refine Ĺ (Ê fun α=>?_);simp only[zf]
 rw[yU,ŝ (by positivity:(0:ℝ)<(Â n)^2) hL];nlinarith[Ð oq hL.le]
end B7
namespace E2
lemma oL(m:ℕ):∀x:ℝ,0≤x→x≤2^(m+1)→x≤1+∑i∈À (m+1),2^i*(if(2:ℝ)^i<x then(1:ℝ)else 0):=by
 induction m with
 |zero=>
  intro x mj KG;have h2:x≤2:=by simpa using KG
  rw[Finset.sum_range_one,pow_zero,aZ];by_cases h:(1:ℝ)<x;·rw[ϋ h];linarith
  ·rw[ϙ h];push_neg at h;linarith
 |succ m ih=>
  intro x mj KG;by_cases h:x≤2^(m+1)
  ·have Rh:=ih x mj h;rw[rv];have rr:(0:ℝ)≤2^(m+1)*(if(2:ℝ)^(m+1)<x then(1:ℝ)else 0):=by positivity
   linarith
  ·push_neg at h;have PF:∀i∈À (m+1+1),(2:ℝ)^i*(if(2:ℝ)^i<x then(1:ℝ)else 0)=2^i:=by
    intro i hi;have Pc:i≤ m+1:=Nat.lt_succ_iff.mp (à.mp hi);have fl:(2:ℝ)^i≤2^(m+1):=by exact dg (by norm_num) Pc
    have kB:(2:ℝ)^i<x:=ϻ fl h;rw[ϋ kB,ž]
   rw[Û rfl PF];have CY:∑i∈À (m+1+1),(2:ℝ)^i=2^(m+1+1)-1:=by rw[V9 (by norm_num:(2:ℝ)≠1)];norm_num
   rw[CY];linarith[KG]
variable{Ω:Type*}[o_ Ω]
lemma lm{ν:õ Ω}[ĥ ν]{f:Ω→ℝ}(hf:á f){M:ℝ}(hM:∀ω,|f ω|≤M):ö f ν:=by refine sf.mp (sO hf.aestronglyMeasurable M ?_);exact Ê fun ω=>by rw[ß];exact hM ω
lemma ŉ{ν:õ Ω}[ĥ ν]{s:Ļ Ω}(hs:Í s)(c:ℝ):ö (fun ω=>c*s.indicator (fun _=>(1:ℝ)) ω) ν:=((Ł (1:ℝ)).indicator hs).const_mul c
lemma a3{ν:õ Ω}[ĥ ν]{s:Ļ Ω}(hs:Í s)(c:ℝ):∫ω,c*s.indicator (fun _=>(1:ℝ)) ω∂ν=c*(ν s).toReal:=by rw[Î,ku (1:ℝ) hs];simp[Ϸ]
lemma su{ν:õ Ω}[ĥ ν]{X:Ω→ℝ}(hX:á X)(Mn:∀ω,0≤X ω)(m:ℕ)(Mm:∀ω,X ω≤2^(m+1)){K:ℝ}(hK:0≤K)(PJ:∀s:ℝ,0<s→(ν {ω|s<X ω}).toReal≤K/(1+s)):∫ω,X ω∂ν≤1+K*((m:ℝ)+1):=by
 classical
  set S:ℕ→Ļ Ω:=fun i=>{ω|(2:ℝ)^i<X ω}with hS;have I1:∀i,Í (S i):=fun i=>Ϟ Ö hX;set G:Ω→ℝ:=fun ω=>1+∑i∈À (m+1),2^i*(S i).indicator (fun _=>(1:ℝ)) ω with hG;have gV:∀ω,X ω≤G ω:=by
   intro ω;have h:=oL m (X ω) (Mn ω) (Mm ω);have pD:∑i∈À (m+1),(2:ℝ)^i*(if(2:ℝ)^i<X ω then(1:ℝ)else 0)=∑i∈À (m+1),2^i*(S i).indicator (fun _=>(1:ℝ)) ω:=by refine Û rfl fun i _=>?_;congr 1
   rw[pD]at h;simpa[hG]using h
  have Ml:ö X ν:=lm hX (M:=2^(m+1)) fun ω=>by rw[è (Mn ω)];exact Mm ω
  have G1:ö (fun ω=>∑i∈À (m+1),2^i*(S i).indicator (fun _=>(1:ℝ)) ω) ν:=ϰ _ fun i _=>ŉ (I1 i) _;have DV:ö G ν:=(Ł (1:ℝ)).add G1;have MP:∫ω,G ω∂ν=1+∑i∈À (m+1),2^i*(ν (S i)).toReal:=by
   have h1:∫ω,G ω∂ν=(∫NY:Ω,(1:ℝ)∂ν)+∫ω,(∑i∈À (m+1),2^i*(S i).indicator (fun _=>(1:ℝ)) ω)∂ν:=by rw[hG];exact ϡ (Ł (1:ℝ)) G1
   have h2:(∫NY:Ω,(1:ℝ)∂ν)=1:=by simp
   have h3:∫ω,(∑i∈À (m+1),2^i*(S i).indicator (fun _=>(1:ℝ)) ω)∂ν=∑i∈À (m+1),2^i*(ν (S i)).toReal:=by rw[ī _ fun i _=>ŉ (I1 i) _];exact Û rfl fun i _=>a3 (I1 i) _
   rw[h1,h2,h3]
  have dE:∀i∈À (m+1),(2:ℝ)^i*(ν (S i)).toReal≤K:=by
   intro i _;have iK:(0:ℝ)<2^i:=by positivity
   have h1:(ν (S i)).toReal≤K/(1+2^i):=PJ _ iK;have h2:(2:ℝ)^i*(ν (S i)).toReal≤2^i*(K/(1+2^i)):=Ä h1 iK.le;refine È h2 ?_;rw[l6];rw[ď (by positivity:(0:ℝ)<1+2^i)];nlinarith
  calc∫ω,X ω∂ν≤∫ω,G ω∂ν:=aQ Ml DV gV
  _=1+∑i∈À (m+1),2^i*(ν (S i)).toReal:=MP
  _≤1+∑_i∈À (m+1),K:=by have:=æ dE;linarith
  _=1+K*((m:ℝ)+1):=by rw[ą,Ĉ,Ħ];push_cast;ring
lemma oP{ν:õ Ω}[ĥ ν]{X Y:Ω→ℝ}(hX:á X)(hY:á Y)(Mn:∀ω,0≤X ω)(NJ:∀ω,0≤Y ω)(m:ℕ)(Mm:∀ω,X ω≤2^(m+1))(RQ:∀ω,Y ω≤2^(m+1)){K C:ℝ}(hK:0≤K)(hC:0≤C)(PJ:∀s:ℝ,0<s→(ν {ω|s<X ω}).toReal≤K/(1+s))(Ua:∀t:ℝ,0<t→(ν {ω|t<Y ω}).toReal≤K/(1+t))(It:∀s t:ℝ,0<s→0<t→(ν {ω|s<X ω∧t<Y ω}).toReal≤C/((1+s)*(1+t))):∫ω,X ω*Y ω∂ν≤1+2*K*((m:ℝ)+1)+C*((m:ℝ)+1)^2:=by
 classical
  set SX:ℕ→Ļ Ω:=fun i=>{ω|(2:ℝ)^i<X ω}with Ui;set SY:ℕ→Ļ Ω:=fun l=>{ω|(2:ℝ)^l<Y ω}with Uh;have zI:∀i,Í (SX i):=fun i=>Ϟ Ö hX;have zH:∀l,Í (SY l):=fun l=>Ϟ Ö hY;set A:Ω→ℝ:=fun ω=>∑i∈À (m+1),2^i*(SX i).indicator (fun _=>(1:ℝ)) ω with hA;set B:Ω→ℝ:=fun ω=>∑l∈À (m+1),2^l*(SY l).indicator (fun _=>(1:ℝ)) ω with hB;set D:Ω→ℝ:=fun ω=>∑i∈À (m+1),∑l∈À (m+1),2^(i+l)*(SX i∩SY l).indicator (fun _=>(1:ℝ)) ω with hD;have QB:∀ω,0≤A ω:=by intro ω;refine ŭ fun i _=>?_;have:(0:ℝ)≤(SX i).indicator (fun _=>(1:ℝ)) ω:=ź (fun _ _=>b7) ω;positivity
  have UU:∀ω,0≤B ω:=by intro ω;refine ŭ fun l _=>?_;have:(0:ℝ)≤(SY l).indicator (fun _=>(1:ℝ)) ω:=ź (fun _ _=>b7) ω;positivity
  have Uc:∀ω,X ω≤1+A ω:=by
   intro ω;have h:=oL m (X ω) (Mn ω) (Mm ω);have pD:∑i∈À (m+1),(2:ℝ)^i*(if(2:ℝ)^i<X ω then(1:ℝ)else 0)=A ω:=by rw[hA];refine Û rfl fun i _=>?_;congr 1
   rw[pD]at h;exact h
  have Ub:∀ω,Y ω≤1+B ω:=by
   intro ω;have h:=oL m (Y ω) (NJ ω) (RQ ω);have pD:∑l∈À (m+1),(2:ℝ)^l*(if(2:ℝ)^l<Y ω then(1:ℝ)else 0)=B ω:=by rw[hB];refine Û rfl fun l _=>?_;congr 1
   rw[pD]at h;exact h
  have U1:∀ω,A ω*B ω=D ω:=by
   intro ω;rw[hA,hB,hD,jh];refine Û rfl fun i _=>Û rfl fun l _=>?_;have ŷ:((2:ℝ)^i*(SX i).indicator (fun _=>(1:ℝ)) ω)*((2:ℝ)^l*(SY l).indicator (fun _=>(1:ℝ)) ω)=2^(i+l)*((SX i).indicator (fun _=>(1:ℝ)) ω*(SY l).indicator (fun _=>(1:ℝ)) ω):=by rw[ze];ring
   rw[ŷ];congr 1;simp only[Ϫ,į];by_cases h1:ω∈SX i<;>by_cases h2:ω∈SY l<;>simp[h1,h2]
  have gV:∀ω,X ω*Y ω≤1+A ω+B ω+D ω:=by
   intro ω;have h:=Ϙ (Uc ω) (Ub ω) (NJ ω) (by linarith[QB ω]);have no:(1+A ω)*(1+B ω)=1+A ω+B ω+A ω*B ω:=by ring
   rw[no,U1 ω]at h;exact h
  have Ay:ö A ν:=ϰ _ fun i _=>ŉ (zI i) _;have DZ:ö B ν:=ϰ _ fun l _=>ŉ (zH l) _;have wL:ö D ν:=ϰ _ fun i _=>ϰ _ fun l _=>ŉ ((zI i).inter (zH l)) _;have J3:ö (fun ω=>X ω*Y ω) ν:=by refine lm (hX.mul hY) (M:=2^(m+1)*2^(m+1)) fun ω=>?_;rw[è (ō (Mn ω) (NJ ω))];exact Ϙ (Mm ω) (RQ ω) (NJ ω) (by positivity)
  have Fr:ö (fun ω=>1+A ω+B ω+D ω) ν:=(((Ł (1:ℝ)).add Ay).add DZ).add wL;have M0:∫ω,A ω∂ν=∑i∈À (m+1),2^i*(ν (SX i)).toReal:=by rw[hA,ī _ fun i _=>ŉ (zI i) _];exact Û rfl fun i _=>a3 (zI i) _
  have MX:∫ω,B ω∂ν=∑l∈À (m+1),2^l*(ν (SY l)).toReal:=by rw[hB,ī _ fun l _=>ŉ (zH l) _];exact Û rfl fun l _=>a3 (zH l) _
  have MV:∫ω,D ω∂ν=∑i∈À (m+1),∑l∈À (m+1),2^(i+l)*(ν (SX i∩SY l)).toReal:=by rw[hD,ī _ fun i _=>ϰ _ fun l _=>ŉ ((zI i).inter (zH l)) _];refine Û rfl fun i _=>?_;rw[ī _ fun l _=>ŉ ((zI i).inter (zH l)) _];exact Û rfl fun l _=>a3 ((zI i).inter (zH l)) _
  have Fq:∫ω,(1+A ω+B ω+D ω)∂ν=1+(∫ω,A ω∂ν)+(∫ω,B ω∂ν)+∫ω,D ω∂ν:=by
   have e1:∫ω,((1+A ω+B ω)+D ω)∂ν=(∫ω,((1:ℝ)+A ω+B ω)∂ν)+∫ω,D ω∂ν:=ϡ (((Ł (1:ℝ)).add Ay).add DZ) wL;have e2:∫ω,((1+A ω)+B ω)∂ν=(∫ω,((1:ℝ)+A ω)∂ν)+∫ω,B ω∂ν:=ϡ ((Ł (1:ℝ)).add Ay) DZ;have e3:∫ω,((1:ℝ)+A ω)∂ν=(∫NY:Ω,(1:ℝ)∂ν)+∫ω,A ω∂ν:=ϡ (Ł (1:ℝ)) Ay;have e4:(∫NY:Ω,(1:ℝ)∂ν)=1:=by simp
   rw[e1,e2,e3,e4]
  have HS:∀i∈À (m+1),(2:ℝ)^i*(ν (SX i)).toReal≤K:=by
   intro i _;have iK:(0:ℝ)<2^i:=by positivity
   have h1:(ν (SX i)).toReal≤K/(1+2^i):=PJ _ iK;have h2:=Ä h1 iK.le;refine È h2 ?_;rw[l6,ď (by positivity:(0:ℝ)<1+2^i)];nlinarith
  have HR:∀l∈À (m+1),(2:ℝ)^l*(ν (SY l)).toReal≤K:=by
   intro l _;have iK:(0:ℝ)<2^l:=by positivity
   have h1:(ν (SY l)).toReal≤K/(1+2^l):=Ua _ iK;have h2:=Ä h1 iK.le;refine È h2 ?_;rw[l6,ď (by positivity:(0:ℝ)<1+2^l)];nlinarith
  have HT:∀i∈À (m+1),∀l∈À (m+1),(2:ℝ)^(i+l)*(ν (SX i∩SY l)).toReal≤C:=by
   intro i _ l _;have Gw:(0:ℝ)<2^i:=by positivity
   have Gv:(0:ℝ)<2^l:=by positivity
   have gg:SX i∩SY l={ω|(2:ℝ)^i<X ω∧(2:ℝ)^l<Y ω}:=by ext ω;simp[Ui,Uh,į]
   rw[gg];have h1:=It ((2:ℝ)^i) ((2:ℝ)^l) Gw Gv;have Ie:(0:ℝ)<2^(i+l):=by positivity
   have h2:=Ä h1 Ie.le;refine È h2 ?_;rw[l6,ď (by positivity:(0:ℝ)<(1+2^i)*(1+2^l))];have yR:(2:ℝ)^(i+l)=2^i*2^l:=by rw[ze]
   rw[yR];nlinarith[Gw,Gv,hC]
  have nr:(∫ω,A ω∂ν)≤K*((m:ℝ)+1):=by
   rw[M0];calc∑i∈À (m+1),(2:ℝ)^i*(ν (SX i)).toReal≤∑_i∈À (m+1),K:=æ HS
   _=K*((m:ℝ)+1):=by rw[ą,Ĉ,Ħ];push_cast;ring
  have UW:(∫ω,B ω∂ν)≤K*((m:ℝ)+1):=by
   rw[MX];calc∑l∈À (m+1),(2:ℝ)^l*(ν (SY l)).toReal≤∑_l∈À (m+1),K:=æ HR
   _=K*((m:ℝ)+1):=by rw[ą,Ĉ,Ħ];push_cast;ring
  have US:(∫ω,D ω∂ν)≤C*((m:ℝ)+1)^2:=by
   rw[MV];calc∑i∈À (m+1),∑l∈À (m+1),(2:ℝ)^(i+l)*(ν (SX i∩SY l)).toReal≤∑_i∈À (m+1),∑_l∈À (m+1),C:=æ fun i hi=>æ fun l hl=>HT i hi l hl
   _=C*((m:ℝ)+1)^2:=by simp only[ą,Ĉ,Ħ];push_cast;ring
  calc∫ω,X ω*Y ω∂ν≤∫ω,(1+A ω+B ω+D ω)∂ν:=aQ J3 Fr gV
  _=1+(∫ω,A ω∂ν)+(∫ω,B ω∂ν)+∫ω,D ω∂ν:=Fq
  _≤1+2*K*((m:ℝ)+1)+C*((m:ℝ)+1)^2:=by linarith
def j5(n:ℕ):ℕ:=⌈2*Å (2+Â n)⌉₊
lemma qI:(1:ℝ)/2≤Å 2:=by
 have h:=aE (show(0:ℝ)<1/2 by norm_num);have lr:Å (1/2)=-Å 2:=by rw[jB,Kh]
 rw[lr]at h;linarith
lemma tN(n:ℕ):(2:ℝ)≤2+Â n:=by have:=ap n;linarith
lemma k2(n:ℕ):(1:ℝ)/2≤Å (2+Â n):=by refine È qI ?_;exact Gf (by norm_num) (tN n)
lemma pk(n:ℕ):(1:ℝ)≤1+Å (2+Â n):=by have:=k2 n;linarith
lemma uO(n:ℕ):2+Â n≤2^(j5 n+1):=by
 set T:ℝ:=2+Â n with hT;have VO:(2:ℝ)≤T:=tN n;have Mr:(0:ℝ)<T:=by linarith
 have Ll:(1:ℝ)/2≤Å T:=k2 n;have Dp:2*Å T≤(j5 n:ℝ):=by have:=bR (2*Å T);simpa[j5,hT]using this
 have ua:(1:ℝ)/2≤Å 2:=qI;have Fn:(0:ℝ)<(2:ℝ)^(j5 n+1):=by positivity
 have iL:Å T≤Å ((2:ℝ)^(j5 n+1)):=by rw[Kf];push_cast;nlinarith[Ll,Dp,ua]
 exact(Real.log_le_log_iff Mr Fn).mp iL
lemma qN(n:ℕ):((j5 n:ℝ)+1)≤2*(1+Å (2+Â n)):=by
 have rr:(0:ℝ)≤2*Å (2+Â n):=by have:=k2 n;linarith
 have h:=Ϭ rr;have:((j5 n:ℝ))<2*Å (2+Â n)+1:=by simpa[j5]using h
 linarith
lemma cC{K:ℝ}(fj:∀(n j:ℕ)(t:ℝ),0<t→(volume {α:ℝ|α∈Á (0:ℝ) 1∧t<eI α n j}).toReal≤K/(1+t))(ε:ℝ)(n j:ℕ):∀s:ℝ,0<s→((volume.restrict (Á (0:ℝ) 1)) {α|s<Ò ε α n j}).toReal≤K/(1+s):=by
 intro s hs;have Le:Í {α:ℝ|s<Ò ε α n j}:=Ϟ Ö (Ć ε n j);rw[Ŋ Le];have Ż:{α:ℝ|s<Ò ε α n j}∩Á (0:ℝ) 1⊆{α:ℝ|α∈Á (0:ℝ) 1∧s<eI α n j}:=by rintro α⟨h1,h2⟩;exact⟨h2,Ā h1 (B7.c_ ε α n j)⟩
 exact È (Ĥ (B7.am (fun α Ŭ=>Ŭ.1)) (ć Ż)) (fj n j s hs)
lemma jm{C:ℝ}(Lr:∀(n j k:ℕ),j≠k→∀(s t:ℝ),0<s→0<t→(volume {α:ℝ|α∈Á (0:ℝ) 1∧s<eI α n j∧t<eI α n k}).toReal≤C/((1+s)*(1+t)))(ε:ℝ)(n j k:ℕ)(JX:j≠k):∀s t:ℝ,0<s→0<t→((volume.restrict (Á (0:ℝ) 1)) {α|s<Ò ε α n j∧t<Ò ε α n k}).toReal≤C/((1+s)*(1+t)):=by
 intro s t hs ht;have Le:Í {α:ℝ|s<Ò ε α n j∧t<Ò ε α n k}:=(Ϟ Ö (Ć ε n j)).inter (Ϟ Ö (Ć ε n k));rw[Ŋ Le];have Ż:{α:ℝ|s<Ò ε α n j∧t<Ò ε α n k}∩Á (0:ℝ) 1⊆{α:ℝ|α∈Á (0:ℝ) 1∧s<eI α n j∧t<eI α n k}:=by rintro α⟨⟨h1,h2⟩,h3⟩;exact⟨h3,Ā h1 (B7.c_ ε α n j),Ā h2 (B7.c_ ε α n k)⟩
 exact È (Ĥ (B7.am (fun α Ŭ=>Ŭ.1)) (ć Ż)) (Lr n j k JX s t hs ht)
lemma dN(ε:ℝ)(ś:0<ε)(f2:ε<1)(α:ℝ)(n j:ℕ):Ò ε α n j≤2^(j5 n+1):=by
 have h1:Ò ε α n j≤ε*Â n:=bT ε ś.le α n j;have h2:ε*Â n≤Â n:=by have:=ap n;nlinarith
 have h3:=uO n;linarith
lemma m0:∃C:ℝ,0<C∧∀(ε:ℝ),0<ε→ε<1→∀(n j k:ℕ),j≠k→(∫α in Á (0:ℝ) 1,Ò ε α n j*Ò ε α n k)≤C*(1+Å (2+Â n))^2:=by
 haveI:=î;obtain⟨K,hK,fj⟩:=B7.lN;obtain⟨ϯ,fT,Lr⟩:=B7.q4;refine⟨1+4*K+4*ϯ,by positivity,?_⟩;intro ε ś f2 n j k JX;set m:=j5 n with hm;have lo:=oP (ν:=volume.restrict (Á (0:ℝ) 1)) (X:=fun α=>Ò ε α n j) (Y:=fun α=>Ò ε α n k) (Ć ε n j) (Ć ε n k) (fun α=>ŵ ε α n j) (fun α=>ŵ ε α n k) m (fun α=>dN ε ś f2 α n j) (fun α=>dN ε ś f2 α n k) hK.le fT.le (cC fj ε n j) (cC fj ε n k) (jm Lr ε n j k JX);refine È lo ?_;set u:ℝ:=1+Å (2+Â n)with hu;have HL:(1:ℝ)≤u:=pk n;have JW:((m:ℝ)+1)≤2*u:=qN n;have Ij:(0:ℝ)≤(m:ℝ)+1:=by positivity
 have JT:u≤u^2:=by nlinarith
 have mO:(1:ℝ)≤u^2:=by nlinarith
 have G9:=Ä JW (by positivity:(0:ℝ)≤2*K);have VZ:=Ä JT (by positivity:(0:ℝ)≤4*K);have QD:2*K*(2*u)=4*K*u:=by ring
 have Qz:((m:ℝ)+1)^2≤(2*u)^2:=Ĭ Ij JW 2;have UZ:=Ä Qz fT.le;have UY:ϯ*(2*u)^2=4*ϯ*u^2:=by ring
 have ef:(1+4*K+4*ϯ)*u^2=u^2+4*K*u^2+4*ϯ*u^2:=by ring
 rw[QD]at G9;rw[UY]at UZ;rw[ef];linarith
lemma m1:∃C:ℝ,0<C∧∀(ε:ℝ),0<ε→ε<1→∀(n j:ℕ),(∫α in Á (0:ℝ) 1,Ò ε α n j)≤C*(1+Å (2+Â n)):=by
 haveI:=î;obtain⟨K,hK,fj⟩:=B7.lN;refine⟨1+2*K,by positivity,?_⟩;intro ε ś f2 n j;set m:=j5 n with hm;have lo:=su (ν:=volume.restrict (Á (0:ℝ) 1)) (X:=fun α=>Ò ε α n j) (Ć ε n j) (fun α=>ŵ ε α n j) m (fun α=>dN ε ś f2 α n j) hK.le (cC fj ε n j);refine È lo ?_;set u:ℝ:=1+Å (2+Â n)with hu;have HL:(1:ℝ)≤u:=pk n;have JW:((m:ℝ)+1)≤2*u:=qN n;have G9:=Ä JW hK.le;have QD:K*(2*u)=2*K*u:=by ring
 have ef:(1+2*K)*u=u+2*K*u:=by ring
 rw[QD]at G9;rw[ef];linarith
lemma iz(c ε:ℝ)(α:ℝ)(n j:ℕ):0≤ò c ε α n j:=by
 unfold ò;split_ifs with h;·exact Ţ ε α n j
 ·exact nC
lemma l4(c ε:ℝ)(α:ℝ)(n j:ℕ):ò c ε α n j≤Ò ε α n j/Â n:=by
 unfold ò;split_ifs with h;·exact nC
 ·exact Ţ ε α n j
lemma cz(c ε:ℝ)(ś:0<ε)(n j:ℕ):ö (fun α:ℝ=>ò c ε α n j) (volume.restrict (Á (0:ℝ) 1)):=Ğ (ť c ε n j) (fun α=>ŧ c ε ś.le α n j)
lemma i9(c ε:ℝ)(ś:0<ε)(n j k:ℕ):ö (fun α:ℝ=>ò c ε α n j*ò c ε α n k) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ ((ť c ε n j).mul (ť c ε n k)) (M:=ε*ε) ?_;intro α;rw[ſ];exact Ϙ (ŧ c ε ś.le α n j) (ŧ c ε ś.le α n k) (ċ _) (È (ċ _) (ŧ c ε ś.le α n j))
lemma lR(ε:ℝ)(ś:0<ε)(n j:ℕ):ö (fun α:ℝ=>Ò ε α n j/Â n) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ ((Ć ε n j).div Ö) (M:=ε) ?_;intro α;rw[è (Ţ ε α n j)];exact aA ε ś.le α n j
lemma jW(ε:ℝ)(ś:0<ε)(n j k:ℕ):ö (fun α:ℝ=>Ò ε α n j*Ò ε α n k/(Â n)^2) (volume.restrict (Á (0:ℝ) 1)):=by
 refine Ğ (((Ć ε n j).mul (Ć ε n k)).div Ö) (M:=ε*ε) ?_;intro α;have pD:Ò ε α n j*Ò ε α n k/(Â n)^2=(Ò ε α n j/Â n)*(Ò ε α n k/Â n):=by rw[sM,sq]
 rw[pD,ſ,è (Ţ ε α n j),è (Ţ ε α n k)];exact Ϙ (aA ε ś.le α n j) (aA ε ś.le α n k) (Ţ ε α n k) ś.le
lemma qv(c ε:ℝ)(ś:0<ε)(n j k:ℕ):(∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k)=(∫α in Á (0:ℝ) 1,ò c ε α n j*ò c ε α n k)-(∫α in Á (0:ℝ) 1,ò c ε α n j)*(∫α in Á (0:ℝ) 1,ò c ε α n k):=by
 haveI:=î;have Qe:=cz c ε ś n j;have R9:=cz c ε ś n k;have Jd:=i9 c ε ś n j k;set a:ℝ:=∫α in Á (0:ℝ) 1,ò c ε α n j with ha;set b:ℝ:=∫α in Á (0:ℝ) 1,ò c ε α n k with hb;have L1:∀α:ℝ,Ë c ε α n j=ò c ε α n j-a:=fun α=>rfl;have L0:∀α:ℝ,Ë c ε α n k=ò c ε α n k-b:=fun α=>rfl;have e1:(∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k)=∫α in Á (0:ℝ) 1,((ò c ε α n j*ò c ε α n k-b*ò c ε α n j-a*ò c ε α n k)+a*b):=by refine Ĺ (Ê fun α=>?_);dsimp only;rw[L1 α,L0 α];ring
 have Pr:(∫F5 in Á (0:ℝ) 1,a*b)=a*b:=by simp
 have e2:(∫α in Á (0:ℝ) 1,((ò c ε α n j*ò c ε α n k-b*ò c ε α n j-a*ò c ε α n k)+a*b))=(∫α in Á (0:ℝ) 1,(ò c ε α n j*ò c ε α n k-b*ò c ε α n j-a*ò c ε α n k))+∫F5 in Á (0:ℝ) 1,a*b:=ϡ ((Jd.sub (Qe.const_mul b)).sub (R9.const_mul a)) (Ł _);have e3:(∫α in Á (0:ℝ) 1,(ò c ε α n j*ò c ε α n k-b*ò c ε α n j-a*ò c ε α n k))=(∫α in Á (0:ℝ) 1,(ò c ε α n j*ò c ε α n k-b*ò c ε α n j))-∫α in Á (0:ℝ) 1,a*ò c ε α n k:=ø (Jd.sub (Qe.const_mul b)) (R9.const_mul a);have e4:(∫α in Á (0:ℝ) 1,(ò c ε α n j*ò c ε α n k-b*ò c ε α n j))=(∫α in Á (0:ℝ) 1,ò c ε α n j*ò c ε α n k)-∫α in Á (0:ℝ) 1,b*ò c ε α n j:=ø Jd (Qe.const_mul b);have e5:(∫α in Á (0:ℝ) 1,b*ò c ε α n j)=b*a:=by rw[Î,←ha]
 have e6:(∫α in Á (0:ℝ) 1,a*ò c ε α n k)=a*b:=by rw[Î,←hb]
 rw[e1,e2,e3,e4,e5,e6,Pr];ring
lemma kT(c:ℝ):∃Cp:ℝ,0<Cp∧∀(ε:ℝ),0<ε→ε<1→∀(n j k:ℕ),j≠k→0<Â n→|∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k|≤Cp*(1+Å (2+Â n))^2/(Â n)^2:=by
 haveI:=î;obtain⟨ϩ,nq,Lt⟩:=m0;obtain⟨ό,oq,JZ⟩:=m1;refine⟨ϩ+ό^2,by positivity,?_⟩;intro ε ś f2 n j k JX hL;set U:ℝ:=1+Å (2+Â n)with hU;set Q:ℝ:=U^2/(Â n)^2 with hQ;have NM:(0:ℝ)≤Q:=by
  have:(0:ℝ)≤U:=by rw[hU];linarith[k2 n]
  rw[hQ];positivity
 have NO:(0:ℝ)≤∫α in Á (0:ℝ) 1,ò c ε α n j*ò c ε α n k:=o7 fun α=>ō (iz c ε α n j) (iz c ε α n k);have I7:(∫α in Á (0:ℝ) 1,ò c ε α n j*ò c ε α n k)≤(∫α in Á (0:ℝ) 1,Ò ε α n j*Ò ε α n k)/(Â n)^2:=by
  rw[←Ρ];refine aQ (i9 c ε ś n j k) (jW ε ś n j k) fun α=>?_;have pD:Ò ε α n j*Ò ε α n k/(Â n)^2=(Ò ε α n j/Â n)*(Ò ε α n k/Â n):=by rw[sM,sq]
  rw[pD];exact Ϙ (l4 c ε α n j) (l4 c ε α n k) (iz c ε α n k) (Ţ ε α n j)
 have DH:(∫α in Á (0:ℝ) 1,ò c ε α n j*ò c ε α n k)≤ϩ*Q:=by
  refine È I7 ?_;have h1:=Lt ε ś f2 n j k JX;have MG:(0:ℝ)<(Â n)^2:=by positivity
  rw[hQ,ď MG];have pD:ϩ*(U^2/(Â n)^2)*(Â n)^2=ϩ*U^2:=by field_simp
  rw[pD];exact h1
 have Gy:∀i:ℕ,(0:ℝ)≤(∫α in Á (0:ℝ) 1,ò c ε α n i)∧(∫α in Á (0:ℝ) 1,ò c ε α n i)≤ό*U/Â n:=by
  intro i;refine⟨o7 fun α=>iz c ε α n i,?_⟩;have ū:(∫α in Á (0:ℝ) 1,ò c ε α n i)≤(∫α in Á (0:ℝ) 1,Ò ε α n i)/Â n:=by rw[←Ρ];exact aQ (cz c ε ś n i) (lR ε ś n i) fun α=>l4 c ε α n i
  refine È ū ?_;rw[ŝ hL hL];nlinarith[JZ ε ś f2 n i,hL]
 obtain⟨GS,Md⟩:=Gy j;obtain⟨v2,IU⟩:=Gy k;have Ey:(0:ℝ)≤ό*U/Â n:=È GS Md;have ra:(∫α in Á (0:ℝ) 1,ò c ε α n j)*(∫α in Á (0:ℝ) 1,ò c ε α n k)≤ό^2*Q:=by
  have h1:(∫α in Á (0:ℝ) 1,ò c ε α n j)*(∫α in Á (0:ℝ) 1,ò c ε α n k)≤(ό*U/Â n)*(ό*U/Â n):=Ϙ Md IU v2 Ey;have h2:(ό*U/Â n)*(ό*U/Â n)=ό^2*Q:=by rw[hQ];field_simp
  linarith[h1,h2.le,h2.ge]
 have d3:(0:ℝ)≤(∫α in Á (0:ℝ) 1,ò c ε α n j)*(∫α in Á (0:ℝ) 1,ò c ε α n k):=ō GS v2;rw[qv c ε ś n j k];have CX:(ϩ+ό^2)*U^2/(Â n)^2=(ϩ+ό^2)*Q:=by rw[hQ];ring
 rw[CX];refine cL.mpr ⟨?_,?_⟩<;>nlinarith[nq.le,oq.le,NM,NO,DH,ra,d3]
end E2
section
open scoped Real
namespace A3
open C0
local instance xM(P:Prop):Decidable P:=Vn P
def ü(ε:ℝ):Ļ ℝ:={x:ℝ|ε< |x|}
lemma Ϲ(ε:ℝ):Í (ü ε):=Ϟ Ö l9.measurable
def fr(c α:ℝ)(n:ℕ):õ ℝ:=∑j∈ÿ c α n,xI (ú α n j)
lemma oD(c α:ℝ)(n:ℕ){S:Ļ ℝ}(hS:Í S):(∫x in S,x∂(fr c α n))=∑j∈ÿ c α n,(if ú α n j∈S then ú α n j else 0):=by classical rw[←bg hS,fr,integral_finset_sum_measure (fun j _=>integrable_dirac (by rw[Real.enorm_eq_ofReal_abs];exact kG))];refine Û rfl fun j _=>?_;rw[integral_dirac];by_cases h:ú α n j∈S<;>simp[h]
lemma f9(c ε:ℝ)(ś:0≤ε)(α:ℝ)(n:ℕ):Ϧ c ε α n=∫x in ü ε,x∂(fr c α n):=by
 classical
  rw[oD c α n (Ϲ ε),Ϧ];refine Û rfl fun j _=>?_;have hL:=ap n;have hm:=oi α n j;have d3:|ú α n j|=eI α n j/Â n:=by rw[ú,tA,ſ,nM,jC,xH,pW,aZ,è hm,è hL]
  rcases QS hL with gj|ja
  ·have h0:Â n=0:=gj.symm;have nY:ú α n j∉ü ε:=by simp only[ü,Č,d3,h0,zS,g2];exact ś
   rw[ϙ nY,h0,zS]
  ·by_cases Ar:eI α n j≤ε*Â n
   ·have ht:Ò ε α n j=eI α n j:=by unfold Ò;exact ϋ Ar
    have nY:ú α n j∉ü ε:=by simp only[ü,Č,d3,g2,ď ja];exact Ar
    rw[ϙ nY,ht,ko,mul_zero,F7]
   ·have ht:Ò ε α n j=0:=by unfold Ò;exact ϙ Ar
    have aM:ú α n j∈ü ε:=by simp only[ü,Č,d3,gL ja];exact tw.mp Ar
    rw[ϋ aM,ht,ú];ring
lemma Œ:á Ã:=by unfold Ã;exact Ö.div (Ö.mul (aP.pow_const 2))
lemma ă(x:ℝ):0≤Ã x:=by unfold Ã;positivity
lemma kM{ε x:ℝ}(ś:0<ε)(hx:x∈ü ε):Ã x≤((1+1/ε^2)/(2*Ú^2))*(1+x^2)⁻¹:=by
 have JS:ε< |x|:=hx;have te:(0:ℝ)<ε^2:=by positivity
 have zs:ε^2<x^2:=by have h:=yq x;nlinarith[ċ x]
 have HG:(0:ℝ)<x^2:=eu te zs;have yO:(0:ℝ)<2*Ú^2:=by positivity
 have ln:(0:ℝ)<1+x^2:=by positivity
 have iL:(1:ℝ)+x^2≤(1+1/ε^2)*x^2:=by
  have h1:(1:ℝ)≤x^2/ε^2:=by rw[Ů te];nlinarith
  have h2:x^2/ε^2=(1/ε^2)*x^2:=by ring
  nlinarith
 unfold Ã;rw[←jB,sM,ž,ŝ (by positivity) (by positivity)];nlinarith[iL,yO]
lemma eN{ε:ℝ}(ś:0<ε):é Ã (ü ε) volume:=by have hg:ö (fun x:ℝ=>((1+1/ε^2)/(2*Ú^2))*(1+x^2)⁻¹) volume:=ch.const_mul _;refine Ū hg.restrict Œ.aestronglyMeasurable.restrict ?_;filter_upwards[Ź (Ϲ ε)]with x hx;rw[ß,è (ă x)];exact kM ś hx
lemma mh{S:Ļ ℝ}(hS:Í S):Ø S=∫⁻x in S,É (Ã x):=Ĩ _ hS
lemma lg{ε:ℝ}(ś:0<ε):Ø (ü ε)≠⊤:=by have ef:=(eN ś).2;rw[mh (Ϲ ε)];refine xD (ϻ (ń ?_) ef);refine ma (Ϲ ε) fun x _=>?_;exact(Real.enorm_eq_ofReal (ă x)).symm
lemma kL{ε:ℝ}(ś:0<ε):Ø (ü ε)≠0:=by
 have Ż:Á ε (ε+1)⊆ü ε:=by intro x hx;have h1:ε<x:=hx.1;have h2:(0:ℝ)<x:=eu ś h1;simpa[ü,nD h2]using h1
 have fl:Ø (Á ε (ε+1))≤Ø (ü ε):=ć Ż;have jv:É (1/(2*Ú^2*(ε+1)^2))≤Ø (Á ε (ε+1)):=by
  rw[mh ó];have aG:∀x∈Á ε (ε+1),É (1/(2*Ú^2*(ε+1)^2))≤É (Ã x):=by
   intro x hx;have h2:(0:ℝ)<x:=eu ś hx.1;have kc:x^2≤(ε+1)^2:=by nlinarith[hx.2,h2]
   refine ų ?_;unfold Ã;have nZ:(0:ℝ)<2*Ú^2*x^2:=by positivity
   have LY:(0:ℝ)<2*Ú^2*(ε+1)^2:=by positivity
   rw[ŝ LY nZ];nlinarith[j',kc]
  calc É (1/(2*Ú^2*(ε+1)^2))=É (1/(2*Ú^2*(ε+1)^2))*volume (Á ε (ε+1)):=by rw[û];simp
  _=∫⁻_ in Á ε (ε+1),É (1/(2*Ú^2*(ε+1)^2)):=by rw[w_]
  _≤∫⁻x in Á ε (ε+1),É (Ã x):=setLIntegral_mono' ó aG
 have iK:(0:ℝ≥0∞)<É (1/(2*Ú^2*(ε+1)^2)):=by
  rw[z4];have:(0:ℝ)<2*Ú^2*(ε+1)^2:=by positivity
  positivity
 exact Τ (Ā iK (È jv fl))
lemma mS{ε:ℝ}(ś:0<ε):∃(r:ℝ≥0)(ν:ï ℝ),(r:ℝ≥0∞)=Ø (ü ε)∧(r:ℝ≥0∞)•(ν:õ ℝ)=Ø.restrict (ü ε):=by
 set S:=ü ε with hS;have OF:Ø S≠⊤:=lg ś;have jY:Ø S≠0:=kL ś;refine⟨(Ø S).toNNReal,?_⟩;have vn:((Ø S).toNNReal:ℝ≥0∞)=Ø S:=ENNReal.coe_toNNReal OF;have Ey:((Ø S).toNNReal:ℝ≥0∞)≠0:=by rw[vn];exact jY
 have Gq:((Ø S).toNNReal:ℝ≥0∞)≠⊤:=ENNReal.coe_ne_top;have K5:ĥ ((((Ø S).toNNReal:ℝ≥0∞))⁻¹•Ø.restrict S):=by constructor;rw[iS,ϝ,Κ,←vn];exact yv Ey Gq
 refine⟨⟨(((Ø S).toNNReal:ℝ≥0∞))⁻¹•Ø.restrict S,K5⟩,vn,?_⟩;show((Ø S).toNNReal:ℝ≥0∞)•((((Ø S).toNNReal:ℝ≥0∞))⁻¹•Ø.restrict S)=Ø.restrict S;rw[smul_smul,ENNReal.mul_inv_cancel Ey Gq,one_smul]
lemma sp(c ε:ℝ)(ś:0≤ε)(n:ℕ):(cQ c ε n:õ ℝ)=unifIoo.map (fun α=>∫x in ü ε,x∂(fr c α n)):=by show unifIoo.map (fun α=>Ϧ c ε α n)=unifIoo.map (fun α=>∫x in ü ε,x∂(fr c α n));have ti:(fun α=>Ϧ c ε α n)=fun α=>∫x in ü ε,x∂(fr c α n):=funext fun α=>f9 c ε ś α n;rw[ti]
end A3
end
namespace B6
lemma ix:1<Ù:=by have yO:3.141592<Ú:=Real.pi_gt_d6;have jw:Å 2<0.6931471808:=uJ;have CI:(0:ℝ)<Å 2:=Β (by norm_num);rw[Ù,gL (by positivity)];nlinarith
lemma vI:Ù<2:=by have yO:Ú<3.15:=Real.pi_lt_d2;have Tb:(0:ℝ)<Ú:=j';have jw:(0.6931471803:ℝ)<Å 2:=aD;rw[Ù,kp (by positivity)];nlinarith
lemma dQ:0<Ù:=eu ft ix
lemma vF(α:ℝ)(k:ℕ):(f6 α (k+1):ℤ)*(ĵ α k:ℤ)-(f6 α k:ℤ)*(ĵ α (k+1):ℤ)=(-1)^k:=by induction k with|zero=>show(f6 α 1:ℤ)*(ĵ α 0:ℤ)-(f6 α 0:ℤ)*(ĵ α 1:ℤ)=(-1)^0;have h1:f6 α 1=1:=rfl;have h0:f6 α 0=0:=rfl;have zD:ĵ α 0=1:=rfl;rw[h1,h0,zD];norm_num|succ k ih=>show(f6 α (k+2):ℤ)*(ĵ α (k+1):ℤ)-(f6 α (k+1):ℤ)*(ĵ α (k+2):ℤ)=(-1)^(k+1);have hn:f6 α (k+2)=ç α (k+1)*f6 α (k+1)+f6 α k:=rfl;have hd:ĵ α (k+2)=ç α (k+1)*ĵ α (k+1)+ĵ α k:=rfl;rw[hn,hd];push_cast;linear_combination(-1:ℤ)*ih
lemma mG{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(j:ℕ):1≤ĵ α j:=by
 have rq:∀j:ℕ,1≤ĵ α j∧1≤ĵ α (j+1):=by intro j;induction j with|zero=>refine⟨(rfl:ĵ α 0=1).ge,?_⟩;have h1:ĵ α 1=ç α 0:=rfl;rw[h1];exact jK Ŭ Ŀ 0|succ j ih=>refine⟨ih.2,?_⟩;show 1≤ĵ α (j+2);have h:ĵ α (j+2)=ç α (j+1)*ĵ α (j+1)+ĵ α j:=rfl;rw[h];exact È ih.1 (si _ _)
 exact(rq j).1
lemma sD{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(j:ℕ):ĵ α j≤ĵ α (j+1):=by cases j with|zero=>show ĵ α 0≤ĵ α 1;have h0:ĵ α 0=1:=rfl;have h1:ĵ α 1=ç α 0:=rfl;rw[h0,h1];exact jK Ŭ Ŀ 0|succ j=>show ĵ α (j+1)≤ĵ α (j+2);have h:ĵ α (j+2)=ç α (j+1)*ĵ α (j+1)+ĵ α j:=rfl;rw[h];have ha:=jK Ŭ Ŀ (j+1);exact È (le_mul_of_one_le_left (Nat.zero_le _) ha) (Nat.le_add_right _ _)
lemma uy{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(k:ℕ):0<ň α k:=by have h:ň α k=∏i∈À (k+1),ù α i:=rfl;rw[h];exact Finset.prod_pos fun i _=>(Ŗ Ŭ Ŀ i).1
lemma fX{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(k:ℕ):(ĵ α (k+1):ℝ)*ň α k+(ĵ α k:ℝ)*ň α (k+1)=1:=by
 have vL:=j_ Ŭ Ŀ k;have IW:=j_ Ŭ Ŀ (k+1);have LX:(f6 α (k+1):ℝ)*(ĵ α k:ℝ)-(f6 α k:ℝ)*(ĵ α (k+1):ℝ)=(-1)^k:=by exact_mod_cast vF α k
 have oV:((-1:ℝ))^k*(-1:ℝ)^k=1:=by rw[←b0];norm_num
 rw[vL,IW];linear_combination((-1:ℝ))^k*LX+oV
lemma ri{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(k:ℕ):ň α k≤1/(ĵ α (k+1):ℝ):=by
 have Ez:=fX Ŭ Ŀ k;have zb:(1:ℝ)≤(ĵ α (k+1):ℝ):=by exact_mod_cast mG Ŭ Ŀ (k+1)
 have yN:(0:ℝ)<(ĵ α (k+1):ℝ):=Ā ft zb;have rr:0≤(ĵ α k:ℝ)*ň α (k+1):=ō (Ĕ _) (uy Ŭ Ŀ (k+1)).le;rw[Ů yN];nlinarith[Ez,rr]
lemma q7{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(k:ℕ):1/(2*(ĵ α (k+1):ℝ))≤ň α k:=by
 have Ez:=fX Ŭ Ŀ k;have zb:(1:ℝ)≤(ĵ α (k+1):ℝ):=by exact_mod_cast mG Ŭ Ŀ (k+1)
 have yN:(0:ℝ)<(ĵ α (k+1):ℝ):=Ā ft zb;have OL:(ĵ α k:ℝ)≤(ĵ α (k+1):ℝ):=by exact_mod_cast sD Ŭ Ŀ k
 have uf:=uy Ŭ Ŀ k;have hx:=Ŗ Ŭ Ŀ (k+1);have IU:ň α (k+1)≤ň α k:=by rw[k3 α k];nlinarith[hx.2,uf]
 have h2:1≤2*(ĵ α (k+1):ℝ)*ň α k:=by nlinarith[Ez,ō (w4.mpr OL) uf.le,ō (by positivity:(0:ℝ)≤(ĵ α k:ℝ)) (w4.mpr IU)]
 rw[ď (by positivity)];nlinarith[h2]
end B6
def yX:õ (ℝ×ℝ):=(volume.restrict (Á (0:ℝ) 1×ˢÁ (0:ℝ) 1)).withDensity (fun p=>É (1/(Å 2*(1+p.1*p.2)^2)))
def cO:õ ℝ:=(volume.restrict (Á (0:ℝ) 1)).withDensity (fun x=>É (1/(Å 2*(1+x))))
namespace E3
lemma i3:á (fun p:ℝ×ℝ=>É (1/(Å 2*(1+p.1*p.2)^2))):=by refine xn.comp ?_;fun_prop
lemma ld:(0:ℝ)<Å 2:=Β (by norm_num)
lemma mN(x:ℝ)(hx:0≤x):∫y in(0:ℝ)..1,1/(1+x*y)^2=1/(1+x):=by
 have iK:∀y∈vX (0:ℝ) 1,(0:ℝ)<1+x*y:=by intro y hy;rw[g3 (by norm_num)]at hy;nlinarith[hy.1,hy.2]
 have tk:∀y∈vX (0:ℝ) 1,ϛ (fun t:ℝ=>t/(1+x*t)) (1/(1+x*y)^2) y:=by
  intro y hy;have oo:(1+x*y)≠0:=(iK y hy).ne';have h1:ϛ (fun t:ℝ=>t) 1 y:=du y;have h2:ϛ (fun t:ℝ=>1+x*t) x y:=by simpa using((du y).const_mul x).const_add (1:ℝ)
  have hq:=h1.div h2 oo;convert! hq using 1;ring
 have hint:qF (fun y:ℝ=>1/(1+x*y)^2) volume 0 1:=by
  apply jl;apply jG kW;·fun_prop
  ·intro y hy;exact F9 _ (iK y hy).ne'
 rw[ώ tk hint];simp
lemma rR:∫x in(0:ℝ)..1,1/(1+x)=Å 2:=by
 have iK:∀y∈vX (0:ℝ) 1,(0:ℝ)<1+y:=by intro y hy;rw[g3 (by norm_num)]at hy;linarith[hy.1]
 have tk:∀y∈vX (0:ℝ) 1,ϛ (fun t:ℝ=>Å (1+t)) (1/(1+y)) y:=by
  intro y hy;have h2:ϛ (fun t:ℝ=>1+t) 1 y:=by simpa using(du y).const_add (1:ℝ)
  exact h2.log (iK y hy).ne'
 have hint:qF (fun y:ℝ=>1/(1+y)) volume 0 1:=by
  apply jl;apply jG kW;·fun_prop
  ·intro y hy;exact(iK y hy).ne'
 rw[ώ tk hint];norm_num
lemma i6{f:ℝ→ℝ}(hf:Vm f (mZ (0:ℝ) 1))(rr:∀y∈mZ (0:ℝ) 1,0≤f y):∫⁻y in Á (0:ℝ) 1,É (f y)=É (∫y in(0:ℝ)..1,f y):=by
 have Qf:é f (mZ (0:ℝ) 1) volume:=hf.integrableOn_Icc;have FS:é f (Á (0:ℝ) 1) volume:=Qf.mono_set Hk;have OU:(0:ℝ→ℝ)≤ᶠ[ae (volume.restrict (Á (0:ℝ) 1))]f:=by filter_upwards[Ź (ó:Í (Á (0:ℝ) 1))]with y hy;exact rr y (Hk hy)
 rw[←af FS OU];congr 1;rw[ϐ (by norm_num:(0:ℝ)≤1),bh]
lemma ff{x:ℝ}(hx:0≤x):(∫⁻y in Á (0:ℝ) 1,É (1/(Å 2*(1+x*y)^2)))=É (1/(Å 2*(1+x))):=by
 have hl:=ld;have iK:∀y∈mZ (0:ℝ) 1,(0:ℝ)<1+x*y:=by intro y hy;nlinarith[hy.1,hy.2]
 rw[i6 (f:=fun y=>1/(Å 2*(1+x*y)^2))]
 ·congr 1;have ŷ:(fun y:ℝ=>1/(Å 2*(1+x*y)^2))=fun y:ℝ=>(Å 2)⁻¹*(1/(1+x*y)^2):=by funext y;field_simp
  rw[ŷ,ϟ,mN x hx];field_simp
 ·apply jG kW;·fun_prop
  ·intro y hy;exact dt hl.ne' (F9 _ (iK y hy).ne')
 ·intro y hy;positivity
lemma iY:(volume:õ (ℝ×ℝ)).restrict (Á (0:ℝ) 1×ˢÁ (0:ℝ) 1)=((volume:õ ℝ).restrict (Á (0:ℝ) 1)).prod ((volume:õ ℝ).restrict (Á (0:ℝ) 1)):=by rw[yD,←Measure.volume_eq_prod]
lemma tm:yX.map mx=cO:=by refine Measure.ext fun A hA=>?_;rw[cl vf hA,yX,cO,Ĩ _ (vf hA),Ĩ _ hA,iY,←Set.prod_univ,←yD,yC,QY _ i3.aemeasurable,n_ hA];refine JM ?_;filter_upwards[Ź (hA.inter ó)]with x hx;exact ff hx.2.1.le
end E3
open E3 in lemma zG:yX o5=1:=by
 have hl:=ld;rw[yX,Ĩ _ xK,yC,iY,QY _ i3.aemeasurable];rw[ma ó (fun x hx=>ff hx.1.le),i6 (f:=fun x=>1/(Å 2*(1+x)))]
 ·have ŷ:(fun x:ℝ=>1/(Å 2*(1+x)))=fun x:ℝ=>(Å 2)⁻¹*(1/(1+x)):=by funext x;field_simp
  rw[ŷ,ϟ,rR,rt hl.ne'];simp
 ·apply jG kW;·fun_prop
  ·intro y hy;have Gk:(0:ℝ)<1+y:=by linarith[hy.1]
   exact dt hl.ne' Gk.ne'
 ·intro y hy;have Gk:(0:ℝ)<1+y:=by linarith[hy.1]
  positivity
instance wq:ĥ yX:=⟨zG⟩
namespace C2
lemma cG:0<Ù:=by have h2:0<Å 2:=Β (by norm_num);have hp:(0:ℝ)<Ú^2:=pow_pos j' 2;exact div_pos hp (by linarith)
lemma dF:al đ:=by unfold đ;exact yx.comp (fF.mul bN)
lemma nb(t:ℝ):‖đ t‖=1:=by
 have h:(2*(Ú:ℂ)*ð*(t:ℂ))=((2*Ú*t:ℝ):ℂ)*ð:=by push_cast;ring
 rw[đ,h,cg]
instance isFiniteMeasure_restrict_Ioo:o9 (volume.restrict (Á (0:ℝ) 1)):=by constructor;rw[ϝ,û];simp
end C2
section
open Metric
namespace E7
instance:ĥ cO:=by rw[←E3.tm];exact aq vf.aemeasurable
def M9(p:ℝ×ℝ):ℝ:=1/(Å 2*(1+p.1*p.2)^2)
def aX(x:ℝ):ℝ:=1/(Å 2*(1+x))
lemma ld:(0:ℝ)<Å 2:=Β (by norm_num)
lemma i5{a:ℝ}(ha:a∈mZ (0:ℝ) 1):∫⁻x in Ą (0:ℝ) a,É (aX x)=É (Å (1+a)/Å 2):=by
 have r3:Vm aX (mZ (0:ℝ) a):=by
  unfold aX;refine jG kW (by fun_prop) ?_;intro x hx;have h1:(0:ℝ)<1+x:=by linarith[hx.1]
  exact dt ld.ne' h1.ne'
 have Jc:é aX (Ą (0:ℝ) a) volume:=r3.integrableOn_Icc.mono_set Ioc_subset_Icc_self;have rr:0≤ᵐ[volume.restrict (Ą (0:ℝ) a)]aX:=by
  filter_upwards[Ź Ε]with x hx;have h1:(0:ℝ)<1+x:=by linarith[hx.1]
  unfold aX;positivity
 rw[←af Jc rr];congr 1;rw[←ϐ ha.1];have tk:∀y∈vX (0:ℝ) a,ϛ (fun t:ℝ=>Å (1+t)/Å 2) (aX y) y:=by
  intro y hy;rw[g3 ha.1]at hy;have h1:(0:ℝ)<1+y:=by linarith[hy.1]
  have h2:ϛ (fun t:ℝ=>1+t) 1 y:=by simpa using(du y).const_add (1:ℝ)
  have h3:ϛ (fun t:ℝ=>Å (1+t)) (1/(1+y)) y:=h2.log h1.ne';have h4:=h3.div_const (Å 2);convert! h4 using 1;unfold aX;field_simp
 have hint:qF aX volume 0 a:=by refine jl ?_;rwa[g3 ha.1]
 rw[ώ tk hint];simp
lemma ly:cO=A0.Ï:=by
 refine nH cO A0.Ï (fun a=>?_);have hR:A0.Ï (uB a)=É (A0.ů a):=by have h:=(A0.aW).measure_Iic A0.cE a;rw[show A0.Ï=A0.aW.measure from rfl,h];norm_num;rfl
 have hL:cO (uB a)=∫⁻x in uB a∩Á (0:ℝ) 1,É (aX x):=by rw[show cO=(volume.restrict (Á (0:ℝ) 1)).withDensity (fun x=>É (aX x))from rfl,Ĩ _ aC,n_ aC]
 rw[hL,hR];rcases gF a 0 with GS|GS
 ·have he:uB a∩Á (0:ℝ) 1=∅:=by ext x;simp only[į,nN,tB,cB,yt,not_and];intro JS mj;linarith[mj]
  rw[he,A0.bs GS];simp
 ·rcases Gc a 1 with Mk|Mk
  ·have he:uB a∩Á (0:ℝ) 1=Ą 0 a:=by
    ext x;simp only[į,nN,tB,d6];constructor;·rintro⟨JS,mj,_⟩;exact⟨mj,JS⟩
    ·rintro⟨mj,JS⟩;exact⟨JS,mj,ϻ JS Mk⟩
   rw[he,i5 ⟨GS.le,Mk.le⟩];congr 1;rw[A0.ů,A0.av ⟨GS.le,Mk.le⟩]
  ·have he:uB a∩Á (0:ℝ) 1=Á 0 1:=by ext x;simp only[į,nN,tB,and_iff_right_iff_imp];rintro⟨_,v1⟩;linarith
   rw[he,setLIntegral_congr Ioo_ae_eq_Ioc,i5 (⟨b7,vs (1:ℝ)⟩:(1:ℝ)∈mZ (0:ℝ) 1),A0.dd Mk];congr 1;rw[show(1:ℝ)+1=2 by norm_num];exact div_self ld.ne'
end E7
end
namespace B5
lemma torusChar_add(a b:ℝ):đ (a+b)=đ a*đ b:=by unfold đ;rw[←qR];congr 1;push_cast;ring
lemma nl{r:ℤ}(hr:r≠0):(∫θ in Á (0:ℝ) 1,đ ((r:ℝ)*θ))=0:=by
 set c:ℂ:=2*(Ú:ℂ)*ð*(r:ℂ)with hc;have Pu:c≠0:=by
  rw[hc];have h1:(Ú:ℂ)≠0:=by exact_mod_cast ϫ
  have h2:(r:ℂ)≠0:=Int.cast_ne_zero.mpr hr;exact dt (dt (dt rs h1) Complex.I_ne_zero) h2
 have gV:∀θ:ℝ,đ ((r:ℝ)*θ)=Complex.exp (c*θ):=by intro θ;unfold đ;congr 1;rw[hc];push_cast;ring
 have ū:(∫θ in Á (0:ℝ) 1,đ ((r:ℝ)*θ))=∫θ in(0:ℝ)..1,Complex.exp (c*θ):=by rw[ϐ (by norm_num:(0:ℝ)≤1),bh];exact Ζ ó (fun θ _=>gV θ)
 rw[ū,integral_exp_mul_complex Pu];have h1:c*(1:ℝ)=(r:ℂ)*(2*(Ú:ℂ)*ð):=by rw[hc];push_cast;ring
 have h0:c*(0:ℝ)=0:=by simp
 rw[h1,h0,uG,Complex.exp_zero,ko,F7]
def Sp(p:ℝ×ℝ):ℝ:=1/(Å 2*(1+p.1*p.2)^2)
def fe(n:ℕ)(T:ℝ):â (ℕ×ℕ):=(je n).filter (fun p=>(p.2:ℝ)-(p.1:ℝ)≤T)
def iy(n:ℕ)(T:ℝ):â (ℕ×ℕ):=(je n).filter (fun p=>|(p.2:ℝ)-((Đ n:ℝ)+(p.1:ℝ))/2|≤T)
lemma xy(n:ℕ)(xc:1≤Â n):((ģ n).card:ℝ)≤(1/Ù+1)*Â n:=by
 have lq:(0:ℝ)<Ù:=C2.cG;have Ad:ģ n⊆À (Đ n+1):=bj _ _;have h1:((ģ n).card:ℝ)≤(Đ n:ℝ)+1:=by
  have h:=ύ Ad;rw[Ĉ]at h;have h':((ģ n).card:ℝ)≤((Đ n+1:ℕ):ℝ):=by exact_mod_cast h
  push_cast at h';linarith
 have h2:(Đ n:ℝ)≤Â n/Ù:=aN (cp (by linarith) lq.le);have h3:Â n/Ù=(1/Ù)*Â n:=by ring
 rw[h3]at h2;nlinarith
lemma og{n:ℕ}{p:ℕ×ℕ}(hp:p∈je n):p.1∈ģ n:=by rw[je,ê,a8]at hp;exact hp.1.1
lemma uV{n:ℕ}{p:ℕ×ℕ}(hp:p∈je n):p.1<p.2:=by rw[je,ê]at hp;exact hp.2
lemma va(n:ℕ)(T:ℝ):(fe n T).card≤(⌊T⌋₊+1)*(ģ n).card:=by
 classical
  refine rA (f:=mx) ?_ _ ?_;·intro p hp;rw[fe,ê]at hp;exact og hp.1
  ·intro a _;have yP:∀p∈(fe n T).filter (fun p=>mx p=a),p.2∈Ī (a+1) (a+⌊T⌋₊+1):=by
    intro p hp;rw[ê]at hp;obtain⟨AT,OS⟩:=hp;rw[fe,ê]at AT;obtain⟨T1,hT⟩:=AT;have kB:p.1<p.2:=uV T1;have If:p.1=a:=OS;refine bD.mpr ⟨by omega,?_⟩;have Uf:T≤(⌊T⌋₊:ℝ)+1:=(Ϛ T).le;have ha:((p.1:ℕ):ℝ)=((a:ℕ):ℝ):=by exact_mod_cast If
    have ai:((p.2:ℕ):ℝ)≤((a+⌊T⌋₊+1:ℕ):ℝ):=by push_cast;linarith
    exact_mod_cast ai
   have sy:Sx Hl (((fe n T).filter (fun p=>mx p=a):â (ℕ×ℕ)):Ļ (ℕ×ℕ)):=by
    intro p hp q hq yz;rw[BK,Č]at hp hq;have h1:p.1=q.1:=by rw[hp.2,hq.2]
    exact Prod.ext h1 yz
   calc((fe n T).filter (fun p=>mx p=a)).card≤(Ī (a+1) (a+⌊T⌋₊+1)).card:=ah Hl yP sy
   _=⌊T⌋₊+1:=by rw[zY];omega
lemma vR(n:ℕ)(T:ℝ):(iy n T).card≤(2*⌊T⌋₊+4)*(ģ n).card:=by
 classical
  refine rA (f:=mx) ?_ _ ?_;·intro p hp;rw[iy,ê]at hp;exact og hp.1
  ·intro a _;set c:ℝ:=((Đ n:ℝ)+(a:ℝ))/2 with GO;have NI:(0:ℝ)≤c:=by rw[GO];positivity
   have yP:∀p∈(iy n T).filter (fun p=>mx p=a),p.2+⌊T⌋₊+1∈Ī ⌊c⌋₊ (⌊c⌋₊+2*⌊T⌋₊+3):=by
    intro p hp;rw[ê]at hp;obtain⟨AT,OS⟩:=hp;rw[iy,ê]at AT;obtain⟨-,hT⟩:=AT;have If:p.1=a:=OS;have ha:((p.1:ℕ):ℝ)=((a:ℕ):ℝ):=by exact_mod_cast If
    have PN:|(p.2:ℝ)-c|≤T:=by rw[GO,←ha];exact hT
    have d3:=cL.mp PN;have VJ:((⌊c⌋₊:ℕ):ℝ)≤c:=aN NI;have TL:c<((⌊c⌋₊:ℕ):ℝ)+1:=Ϛ c;have Uf:T≤(⌊T⌋₊:ℝ)+1:=(Ϛ T).le;refine bD.mpr ⟨?_,?_⟩
    ·have ai:((⌊c⌋₊:ℕ):ℝ)≤((p.2+⌊T⌋₊+1:ℕ):ℝ):=by push_cast;linarith
     exact_mod_cast ai
    ·have ai:((p.2+⌊T⌋₊+1:ℕ):ℝ)≤((⌊c⌋₊+2*⌊T⌋₊+3:ℕ):ℝ):=by push_cast;linarith
     exact_mod_cast ai
   have sy:Sx (fun p:ℕ×ℕ=>p.2+⌊T⌋₊+1) (((iy n T).filter (fun p=>mx p=a):â (ℕ×ℕ)):Ļ (ℕ×ℕ)):=by
    intro p hp q hq yz;rw[BK,Č]at hp hq;simp only at yz;have h1:p.1=q.1:=by rw[hp.2,hq.2]
    have h2:p.2=q.2:=by omega
    exact Prod.ext h1 h2
   calc((iy n T).filter (fun p=>mx p=a)).card≤(Ī ⌊c⌋₊ (⌊c⌋₊+2*⌊T⌋₊+3)).card:=ah _ yP sy
   _=2*⌊T⌋₊+4:=by rw[zY];omega
end B5
namespace D6
lemma wc:Ç (fun n:ℕ=>ä n) ì ì:=by have Cj:Ç (fun n:ℕ=>Â n) ì ì:=cT.comp aB;exact(_root_.tendsto_rpow_atTop (by norm_num:(0:ℝ)<3/4)).comp Cj
def x0(C δ c:ℝ):Prop:=∀ᶠn:ℕ in ì,∀j:ℕ,j≤2*Đ n→volume.real {α∈Á (0:ℝ) 1|¬(Real.exp (Ù*(j:ℝ)-δ*ä n)≤(ĵ α j:ℝ)∧(ĵ α j:ℝ)≤Real.exp (Ù*(j:ℝ)+δ*ä n))}≤C*Real.exp (-c*Ģ (Â n))
end D6
namespace B6
lemma pl{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(j:ℕ):1≤ĵ α j:=by
 have zD:1≤ç α 0:=by
  have h1:(1:ℝ)<α⁻¹:=by rw[lt_inv_comm₀ ft Ŭ.1];simpa using Ŭ.2
  have Ao:(1:ℤ)≤⌊α⁻¹⌋:=n'.mpr (by exact_mod_cast h1.le);have hd:ç α 0=⌊α⁻¹⌋.toNat:=rfl;rw[hd];omega
 have rq:∀j:ℕ,1≤ĵ α j∧1≤ĵ α (j+1):=by intro j;induction j with|zero=>exact⟨vs _,by rw[show ĵ α 1=ç α 0 from rfl];exact zD⟩|succ j ih=>refine⟨ih.2,?_⟩;have h:ĵ α (j+2)=ç α (j+1)*ĵ α (j+1)+ĵ α j:=rfl;rw[h];exact È ih.1 (si _ _)
 exact(rq j).1
lemma q5{y:ℝ}(hy:1≤y):Å y≤16*y^((1:ℝ)/16):=by have Cb:0<y:=Ā ft hy;have Ey:0<y^((1:ℝ)/16):=d0 Cb _;have h1:Å (y^((1:ℝ)/16))≤y^((1:ℝ)/16)-1:=aE Ey;have h2:Å (y^((1:ℝ)/16))=(1/16)*Å y:=Real.log_rpow Cb _;nlinarith only[h1,h2]
lemma qu(Uy:∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {α:ℝ|α∈Á (0:ℝ) 1∧v< |Å (ĵ α r:ℝ)-Ù*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Å (r+1))^2)))(δ:ℝ)(bF:0<δ):∃C c:ℝ,0<C∧0<c∧D6.x0 C δ c:=by
 obtain⟨C,c,hC,hc,aG⟩:=Uy;refine⟨C,c*min (δ^2/2) 1,hC,by positivity,?_⟩;unfold D6.x0;have yc:Ç (fun n:ℕ=>Â n) ì ì:=cT.comp aB;have tI:∀ᶠn:ℕ in ì,max 1 ((2500/δ)^(8:ℕ))≤Â n:=yc.eventually_ge_atTop _;filter_upwards[tI]with n MD;have xc:1≤Â n:=È (Ş _ _) MD;have gj:0<Â n:=Ā ft xc;have P2:(2500/δ)^(8:ℕ)≤Â n:=È (Ũ _ _) MD;have DT:ä n=Â n^((3:ℝ)/4):=rfl;have zL:0<ä n:=by rw[DT];exact d0 gj _
 have Go:Ģ (Â n)=Â n^((1:ℝ)/2):=Real.sqrt_eq_rpow (Â n);have zv:0<Ģ (Â n):=Real.sqrt_pos.mpr gj;intro j hj;have hm:(Đ n:ℝ)≤Â n:=by
  have h1:(Đ n:ℝ)≤Â n/Ù:=by rw[show Đ n=⌊Â n/Ù⌋₊from rfl];exact aN (cp gj.le dQ.le)
  have h2:Â n/Ù≤Â n:=by rw[ď dQ];nlinarith only[ix,xc]
  exact È h1 h2
 have TB:(j:ℝ)≤2*Â n:=by
  have h1:(j:ℝ)≤2*(Đ n:ℝ):=by exact_mod_cast hj
  linarith only[hm,h1]
 rcases aK j with rfl|GD
 ·have KB:0≤δ*ä n:=by positivity
  have h0:∀α:ℝ,α∈Á (0:ℝ) 1→(Real.exp (Ù*((0:ℕ):ℝ)-δ*ä n)≤(ĵ α 0:ℝ)∧(ĵ α 0:ℝ)≤Real.exp (Ù*((0:ℕ):ℝ)+δ*ä n)):=by
   intro α _;have hd:(ĵ α 0:ℝ)=1:=by rw[show ĵ α 0=1 from rfl];norm_num
   rw[hd];constructor;·rw[Real.exp_le_one_iff];simp only[qE,mul_zero,F6];linarith only[KB]
   ·rw[show(1:ℝ)=Real.exp 0 from(Real.exp_zero).symm];apply jE.mpr;simp only[qE,mul_zero,qA];linarith only[KB]
  refine È (ń ?_) (by positivity);rw[Ϸ,cV (fun α Ŭ=>(Ŭ.2 (h0 α Ŭ.1)).elim) SA];simp
 ·have EZ:0<δ*ä n:=nK bF zL;have JY:(0:ℝ)<(j:ℝ):=by exact_mod_cast GD
  have Ż:{α∈Á (0:ℝ) 1|¬(Real.exp (Ù*(j:ℝ)-δ*ä n)≤(ĵ α j:ℝ)∧(ĵ α j:ℝ)≤Real.exp (Ù*(j:ℝ)+δ*ä n))}⊆{α:ℝ|α∈Á (0:ℝ) 1∧δ*ä n< |Å (ĵ α j:ℝ)-Ù*j|}:=by
   intro α Ŭ;obtain⟨jt,nY⟩:=Ŭ;refine⟨jt,?_⟩;have zb:(1:ℝ)≤(ĵ α j:ℝ):=by exact_mod_cast pl jt j
   have NC:(0:ℝ)<(ĵ α j:ℝ):=Ā ft zb;rw[zQ]at nY;rw[lt_abs];rcases nY with h|h
   ·push_neg at h;have jw:Å (ĵ α j:ℝ)<Ù*(j:ℝ)-δ*ä n:=by have h2:=(BB NC (cU _)).mpr h;rwa[Ki]at h2
    right;linarith only[jw]
   ·push_neg at h;have jw:Ù*(j:ℝ)+δ*ä n<Å (ĵ α j:ℝ):=by have h2:=(BB (cU _) NC).mpr h;rwa[Ki]at h2
    left;linarith
  have P5:Â n^((3:ℝ)/2)=Â n*Ģ (Â n):=by rw[Go,show(3:ℝ)/2=1+1/2 by norm_num,uC gj,p0]
  have S4:(δ*ä n)^2=δ^2*(Â n*Ģ (Â n)):=by rw[b0,DT,←Α (Â n^((3:ℝ)/4)) 2,←l_ gj.le,←P5];norm_num
  have Dt:(δ^2/2)*Ģ (Â n)≤(δ*ä n)^2/(j:ℝ):=by
   rw[Ů JY,S4];calc δ^2/2*Ģ (Â n)*(j:ℝ)≤δ^2/2*Ģ (Â n)*(2*Â n):=Ä TB (by positivity)
   _=δ^2*(Â n*Ģ (Â n)):=by ring
  have Ds:Ģ (Â n)≤(δ*ä n)/(1+Å ((j:ℝ)+1))^2:=by
   have CI:0≤Å ((j:ℝ)+1):=fZ (by linarith only[JY]);have LZ:0<(1+Å ((j:ℝ)+1))^2:=by positivity
   rw[Ů LZ];have QG:(1:ℝ)≤3*Â n:=by linarith
   have zz:Å ((j:ℝ)+1)≤Å (3*Â n):=Gf (by linarith) (by linarith);have CH:Å (3*Â n)≤16*(3*Â n)^((1:ℝ)/16):=q5 QG;have Aw:0<Â n^((1:ℝ)/16):=d0 gj _;have M2:(3*Â n)^((1:ℝ)/16)≤3*Â n^((1:ℝ)/16):=by
    rw[JI (by norm_num) gj.le];have h3:(3:ℝ)^((1:ℝ)/16)≤3:=by
     calc(3:ℝ)^((1:ℝ)/16)≤(3:ℝ)^(1:ℝ):=vt (by norm_num) (by norm_num)
     _=3:=p0 3
    nlinarith only[Aw,h3]
   have FQ:(1:ℝ)≤Â n^((1:ℝ)/16):=by have h:=bI (by norm_num:(0:ℝ)≤1) xc (by norm_num:(0:ℝ)≤1/16);rwa[l']at h
   have Ae:(1+Å ((j:ℝ)+1))^2≤2500*Â n^((1:ℝ)/8):=by
    have za:1+Å ((j:ℝ)+1)≤50*Â n^((1:ℝ)/16):=by
     calc 1+Å ((j:ℝ)+1)≤1+Å (3*Â n):=by linarith only[zz]
     _≤1+16*(3*Â n)^((1:ℝ)/16):=by linarith only[CH]
     _≤1+48*Â n^((1:ℝ)/16):=by linarith only[M2]
     _≤50*Â n^((1:ℝ)/16):=by linarith
    have Uz:(Â n^((1:ℝ)/16))^2=Â n^((1:ℝ)/8):=by rw[←Α (Â n^((1:ℝ)/16)) 2,←l_ gj.le];norm_num
    calc(1+Å ((j:ℝ)+1))^2≤(50*Â n^((1:ℝ)/16))^2:=by nlinarith only[zz,CH,M2,FQ,CI,Aw]
    _=2500*Â n^((1:ℝ)/8):=by rw[b0,Uz];norm_num
   have S5:2500≤δ*Â n^((1:ℝ)/8):=by
    have h8:2500/δ≤Â n^((1:ℝ)/8):=by
     have iK:(0:ℝ)≤2500/δ:=by positivity
     have h:=bI (by positivity) P2 (by norm_num:(0:ℝ)≤1/8);rwa[←Α ((2500/δ)) 8,←l_ iK,show((8:ℕ):ℝ)*(1/8)=1 by norm_num,p0]at h
    rw[ď bF]at h8;linarith only[h8]
   have e1:Ģ (Â n)*(2500*Â n^((1:ℝ)/8))=2500*Â n^((5:ℝ)/8):=by rw[Go,show(5:ℝ)/8=1/2+1/8 by norm_num,uC gj];ring
   have e2:δ*ä n=(δ*Â n^((1:ℝ)/8))*Â n^((5:ℝ)/8):=by rw[DT,show(3:ℝ)/4=1/8+5/8 by norm_num,uC gj];ring
   calc Ģ (Â n)*(1+Å ((j:ℝ)+1))^2≤Ģ (Â n)*(2500*Â n^((1:ℝ)/8)):=Ä Ae zv.le
   _=2500*Â n^((5:ℝ)/8):=e1
   _≤(δ*Â n^((1:ℝ)/8))*Â n^((5:ℝ)/8):=Ð S5 (d0 gj _).le
   _=δ*ä n:=e2.symm
  have Ik:(c*min (δ^2/2) 1)*Ģ (Â n)≤c*min ((δ*ä n)^2/(j:ℝ)) ((δ*ä n)/(1+Å ((j:ℝ)+1))^2):=by
   rw[BO];apply Ä _ hc.le;apply le_min
   ·calc min (δ^2/2) 1*Ģ (Â n)≤(δ^2/2)*Ģ (Â n):=Ð (n6 _ _) zv.le
    _≤(δ*ä n)^2/(j:ℝ):=Dt
   ·calc min (δ^2/2) 1*Ģ (Â n)≤1*Ģ (Â n):=Ð (l7 _ _) zv.le
    _=Ģ (Â n):=aZ _
    _≤(δ*ä n)/(1+Å ((j:ℝ)+1))^2:=Ds
  have ef:=aG j GD (δ*ä n) EZ;calc
  volume.real {α∈Á (0:ℝ) 1|¬(Real.exp (Ù*(j:ℝ)-δ*ä n)≤(ĵ α j:ℝ)∧(ĵ α j:ℝ)≤Real.exp (Ù*(j:ℝ)+δ*ä n))}≤(volume {α:ℝ|α∈Á (0:ℝ) 1∧δ*ä n< |Å (ĵ α j:ℝ)-Ù*j|}).toReal:=by
   rw[Ϸ];apply Ĥ;·refine xD (ϻ (ć (fun α Ŭ=>Ŭ.1)) ?_);rw[û];norm_num
   ·exact ć Ż
  _≤C*Real.exp (-c*min ((δ*ä n)^2/(j:ℝ)) ((δ*ä n)/(1+Å ((j:ℝ)+1))^2)):=ef
  _≤C*Real.exp (-(c*min (δ^2/2) 1)*Ģ (Â n)):=by apply Ä _ hC.le;apply jE.mpr;nlinarith only[Ik]
end B6
namespace A2
lemma gW{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ)(h:þ α n≤j):ā α n j=0:=by
 have oo:{j|ā α n j=0}.Nonempty:=⟨n,j1 α Ŭ Ŀ n⟩;have aM:ā α n (þ α n)=0:=zX oo;have rq:∀k:ℕ,ā α n (þ α n+k)=0:=by
  intro k;induction k with
  |zero=>simpa using aM
  |succ k ih=>
   have:þ α n+(k+1)=(þ α n+k)+1:=by omega
   rw[this];exact gK α n _ ih
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le h;exact rq k
lemma tY:(1:ℝ)≤dK:=by have h:=oc 1;simpa using h
lemma Bo:(0:ℝ)<dK:=Ā ft tY
lemma lt{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ)(hj:1≤j)(h:(n:ℝ)<(ĵ α j:ℝ)):ā α n j=0:=by
 obtain⟨k,rfl⟩:∃k,j=k+1:=⟨j-1,by omega⟩;have zb:(1:ℝ)≤(ĵ α (k+1):ℝ):=by exact_mod_cast B6.mG Ŭ Ŀ (k+1)
 have yN:(0:ℝ)<(ĵ α (k+1):ℝ):=Ā ft zb;have hE:0≤bb α n (k+1):=(mW.mp (mo α Ŭ Ŀ n (k+1))).1;have KW:bb α n (k+1)=(n:ℝ)*ň α k-(ā α n (k+1):ℝ):=ml α n k;have Du:ň α k≤1/(ĵ α (k+1):ℝ):=B6.ri Ŭ Ŀ k;have Ih:(0:ℝ)≤(n:ℝ):=Ĕ _;have kB:(ā α n (k+1):ℝ)<1:=by
  have h1:(ā α n (k+1):ℝ)≤(n:ℝ)*ň α k:=by linarith
  have h2:(n:ℝ)*ň α k≤(n:ℝ)*(1/(ĵ α (k+1):ℝ)):=Ä Du Ih;have h3:(n:ℝ)*(1/(ĵ α (k+1):ℝ))<1:=by rw[Ga,JD yN];exact h
  linarith
 have:ā α n (k+1)<1:=by exact_mod_cast kB
 omega
lemma lh{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ)(hj:1≤j)(h:ā α n j=0):(n:ℝ)≤2*dK*(ĵ α j:ℝ):=by
 obtain⟨k,rfl⟩:∃k,j=k+1:=⟨j-1,by omega⟩;have zb:(1:ℝ)≤(ĵ α (k+1):ℝ):=by exact_mod_cast B6.mG Ŭ Ŀ (k+1)
 have yN:(0:ℝ)<(ĵ α (k+1):ℝ):=Ā ft zb;have hE:bb α n (k+1)≤dK:=(mW.mp (mo α Ŭ Ŀ n (k+1))).2;have KW:bb α n (k+1)=(n:ℝ)*ň α k-(ā α n (k+1):ℝ):=ml α n k;have jY:(ā α n (k+1):ℝ)=0:=by rw[h];norm_num
 have La:(n:ℝ)*ň α k≤dK:=by rw[KW,jY]at hE;linarith
 have Du:1/(2*(ĵ α (k+1):ℝ))≤ň α k:=B6.q7 Ŭ Ŀ k;have Ih:(0:ℝ)≤(n:ℝ):=Ĕ _;have h2:(n:ℝ)*(1/(2*(ĵ α (k+1):ℝ)))≤dK:=È (Ä Du Ih) La;rw[Ga,ď (by positivity)]at h2;linarith
def œ(n:ℕ):ℕ:=⌈(ä n+Å (2*dK)+2*Ù)/Ù⌉₊
lemma jS:0<Å (2*dK):=by have h:=tY;exact Β (by linarith)
def bU:ℝ:=Å (2*dK)+2*Ù+1
lemma sQ:0<bU:=by have:=jS;have:=B6.dQ;rw[bU];linarith
lemma ps(n:ℕ):ä n+Å (2*dK)+2*Ù≤Ù*(œ n:ℝ):=by have lq:=B6.dQ;have h:=bR ((ä n+Å (2*dK)+2*Ù)/Ù);rw[←œ]at h;rw[sI Ù ((œ n:ℕ):ℝ)];exact(ď lq).mp h
lemma s4(n:ℕ)(hH:0≤ä n):(œ n:ℝ)≤ä n+bU:=by
 have Ru:=B6.ix;have lq:=B6.dQ;have Jj:=jS;have u2:0≤ä n+Å (2*dK)+2*Ù:=by linarith
 have yU:(ä n+Å (2*dK)+2*Ù)/Ù≤ä n+Å (2*dK)+2*Ù:=by rw[ď lq];nlinarith
 have Dp:(œ n:ℝ)<(ä n+Å (2*dK)+2*Ù)/Ù+1:=Ϭ (by positivity);rw[bU];linarith
lemma qT{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α){n:ℕ}(hn:1≤n)(hA:œ n≤Đ n)(mO:1≤Đ n-œ n)(za:Real.exp (Ù*((Đ n+œ n:ℕ):ℝ)-1*ä n)≤(ĵ α (Đ n+œ n):ℝ))(yT:(ĵ α (Đ n-œ n):ℝ)≤Real.exp (Ù*((Đ n-œ n:ℕ):ℝ)+1*ä n)):Đ n-œ n<þ α n∧þ α n≤Đ n+œ n:=by
 have lq:=B6.dQ;have Tg:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 have Ld:(0:ℝ)<(n:ℝ):=by linarith
 have GH:Real.exp (Â n)=(n:ℝ):=vu Ld;have gj:0≤Â n:=fZ Tg;have VV:=ps n;have UR:=jS;have OY:Ù*(Đ n:ℝ)≤Â n:=by have h:(Đ n:ℝ)≤Â n/Ù:=aN (cp gj lq.le);rw[←le_div_iff₀' lq];exact h
 have Tn:Â n-Ù<Ù*(Đ n:ℝ):=by have h:Â n/Ù<(Đ n:ℝ)+1:=Ϛ _;rw[kp lq]at h;nlinarith
 constructor
 ·by_contra ki;push_neg at ki;have hz:ā α n (Đ n-œ n)=0:=gW Ŭ Ŀ n _ ki;have iL:=lh Ŭ Ŀ n _ mO hz;have ai:((Đ n-œ n:ℕ):ℝ)=(Đ n:ℝ)-(œ n:ℝ):=n7 hA;have zE:Ù*((Đ n-œ n:ℕ):ℝ)+1*ä n≤Â n-Å (2*dK)-2*Ù:=by rw[ai,vr];nlinarith
  have hq:(ĵ α (Đ n-œ n):ℝ)≤Real.exp (Â n-Å (2*dK)-2*Ù):=È yT (jE.mpr zE);have G2:(0:ℝ)<2*dK:=by linarith[Bo]
  have LN:Real.exp (Å (2*dK))=2*dK:=vu G2;have jZ:2*dK*(ĵ α (Đ n-œ n):ℝ)≤Real.exp (Â n-2*Ù):=by
   calc 2*dK*(ĵ α (Đ n-œ n):ℝ)≤2*dK*Real.exp (Â n-Å (2*dK)-2*Ù):=Ä hq G2.le
   _=Real.exp (Å (2*dK))*Real.exp (Â n-Å (2*dK)-2*Ù):=by rw[LN]
   _=Real.exp (Â n-2*Ù):=by rw[←Kj];ring_nf
  have kB:Real.exp (Â n-2*Ù)<(n:ℝ):=by rw[←GH];exact xg.mpr (by linarith)
  linarith
 ·have ai:((Đ n+œ n:ℕ):ℝ)=(Đ n:ℝ)+(œ n:ℝ):=by push_cast;ring
  have zE:Â n<Ù*((Đ n+œ n:ℕ):ℝ)-1*ä n:=by rw[ai,J'];nlinarith
  have ug:(n:ℝ)<(ĵ α (Đ n+œ n):ℝ):=by refine Ā ?_ za;rw[←GH];exact xg.mpr zE
  have h1:1≤Đ n+œ n:=by omega
  exact xk (lt Ŭ Ŀ n _ h1 ug)
def b5(c:ℝ)(n:ℕ):ℕ:=max ⌈c*ä n⌉₊ ⌈200*ä n⌉₊
def τ(c:ℝ)(n:ℕ):â ℕ:=À (b5 c n)∪e9 (Đ n-(œ n+b5 c n)) (Đ n+œ n+1)
lemma iP(c:ℝ)(n:ℕ):(τ c n).card≤2*b5 c n+2*œ n+1:=by refine È (bk _ _) ?_;rw[Ĉ,Nk];omega
lemma q0{M D j:ℕ}(h:(M:ℝ)-(D:ℝ)<(j:ℝ)):M-D≤j:=by
 have h1:(M:ℝ)<(j:ℝ)+(D:ℝ):=by linarith
 have h2:M<j+D:=by exact_mod_cast h1
 omega
lemma ph{α:ℝ}(c:ℝ)(n:ℕ)(hH:0≤ä n)(jv:Đ n-œ n<þ α n)(LA:þ α n≤Đ n+œ n):ÿ c α n\ģ n⊆τ c n∧ģ n\ÿ c α n⊆τ c n:=by
 classical
  have L8:⌈200*ä n⌉₊≤b5 c n:=Ũ _ _;have Pw:⌈c*ä n⌉₊≤b5 c n:=Ş _ _;have M6:200*ä n≤(b5 c n:ℝ):=È (bR _) (by exact_mod_cast L8);constructor
  ·intro j hj;rw[ϑ,ÿ,ê,à]at hj;obtain⟨⟨Lr,Ft⟩,Iu⟩:=hj;rw[τ,bi];by_cases kB:(j:ℝ)<200*ä n;·left;rw[à];have:(j:ℝ)<(b5 c n:ℝ):=Ā kB M6;exact_mod_cast this
   ·right;push_neg at kB;rw[ģ,ê,à]at Iu;push_neg at Iu;have RB:(Đ n:ℝ)-200*ä n<(j:ℝ):=by
     by_cases Lt:j<Đ n+1;·exact Iu Lt kB
     ·have:(Đ n:ℝ)+1≤(j:ℝ):=by exact_mod_cast En.mp Lt
      linarith
    have VH:Đ n-b5 c n≤j:=q0 (by linarith);rw[xm];have kc:j≤Đ n+œ n:=by omega
    omega
  ·intro j hj;rw[ϑ,ģ,ê,à]at hj;obtain⟨⟨Lt,St,Tz⟩,Iv⟩:=hj;rw[τ,bi];by_cases kB:(j:ℝ)<c*ä n;·left;rw[à];have TW:c*ä n≤(b5 c n:ℝ):=È (bR _) (by exact_mod_cast Pw);have:(j:ℝ)<(b5 c n:ℝ):=Ā kB TW;exact_mod_cast this
   ·right;push_neg at kB;rw[ÿ,ê,à]at Iv;push_neg at Iv;have Lr:þ α n≤j:=En.mp (fun h=>absurd (Iv h) (g2.mpr kB));rw[xm];omega
lemma ut(x:ℝ):(⌈x⌉₊:ℝ)≤|x|+1:=by
 by_cases hx:0≤x;·have h:=Ϭ hx;have:|x|=x:=è hx;linarith
 ·push_neg at hx;have:⌈x⌉₊=0:=by rw[Nat.ceil_eq_zero];exact hx.le
  rw[this];have:=ċ x;simp only[qE];linarith
lemma wW(c:ℝ)(n:ℕ)(hH:0≤ä n):(b5 c n:ℝ)≤(|c|+200)*ä n+1:=by
 have h1:(⌈c*ä n⌉₊:ℝ)≤|c| *ä n+1:=by refine È (ut _) ?_;rw[ſ,è hH]
 have h2:(⌈200*ä n⌉₊:ℝ)≤200*ä n+1:=by refine È (ut _) ?_;rw[ſ,è hH];norm_num
 have d3:(0:ℝ)≤|c|:=ċ c;rw[b5,Nat.cast_max];refine max_le ?_ ?_<;>nlinarith
lemma ob:Ç (fun n:ℕ=>1/Â n) ì (𝓝 0):=by simpa[Pi.inv_def]using A6.Ü.inv_tendsto_atTop
lemma g_:Ç (fun n:ℕ=>ä n/Â n) ì (𝓝 0):=by have t8:Ç (fun x:ℝ=>x^(-((1:ℝ)/4))) ì (𝓝 0):=Eh (by norm_num);refine(t8.comp A6.Ü).congr' ?_;filter_upwards[A6.Ü.eventually_gt_atTop (0:ℝ)]with n hL;simp only[bw];have h1:Â n^((3:ℝ)/4)/Â n^((1:ℝ))=Â n^((3:ℝ)/4-1):=(JG hL _ _).symm;rw[p0]at h1;rw[ä,h1];norm_num
lemma gm:∀ᶠn:ℕ in ì,1≤n∧0<Â n∧0≤ä n∧œ n≤Đ n∧1≤Đ n-œ n∧Đ n+œ n≤2*Đ n:=by
 have jY:Ç (fun n:ℕ=>ä n/Â n+(bU+2)*(1/Â n)) ì (𝓝 0):=by simpa using g_.add (ob.const_mul (bU+2))
 filter_upwards[ϵ 1,A6.Ü.eventually_gt_atTop (0:ℝ),jY.eventually (V8 (by norm_num:(0:ℝ)<1/2))]with n hn gj qo;have lq:=B6.dQ;have Rt:=B6.vI;have zL:(0:ℝ)≤ä n:=by rw[ä];exact g6 gj.le _
 have hA:=s4 n zL;have xQ:ä n+(bU+2)<Â n/2:=by
  have h1:(ä n/Â n+(bU+2)*(1/Â n))*Â n=ä n+(bU+2):=by field_simp
  nlinarith[k6 qo gj]
 have hm:Â n/Ù-1<(Đ n:ℝ):=by have h:Â n/Ù<(Đ n:ℝ)+1:=Ϛ _;linarith
 have RA:Â n/2≤Â n/Ù:=jF gj.le lq (by linarith);have iL:(œ n:ℝ)+1≤(Đ n:ℝ):=by linarith
 have ai:œ n+1≤Đ n:=by exact_mod_cast iL
 exact⟨hn,gj,zL,by omega,by omega,by omega⟩
def Ť(n:ℕ):Ļ ℝ:={α∈Á (0:ℝ) 1|¬(ý α∧(Đ n-œ n<þ α n∧þ α n≤Đ n+œ n))}
lemma bz(c:ℝ)(n:ℕ)(hH:0≤ä n){α:ℝ}(sV:α∉Ť n)(Ŭ:α∈Á (0:ℝ) 1){j:ℕ}(hj:j∉τ c n):j∈ÿ c α n↔j∈ģ n:=by
 classical
  have Gp:ý α∧(Đ n-œ n<þ α n∧þ α n≤Đ n+œ n):=by by_contra ki;exact sV ⟨Ŭ,ki⟩
  obtain⟨PX,Un⟩:=ph (α:=α) c n hH Gp.2.1 Gp.2.2;constructor;·intro Iv;by_contra Iu;exact hj (PX (ϑ.mpr ⟨Iv,Iu⟩))
  ·intro Iu;by_contra Iv;exact hj (Un (ϑ.mpr ⟨Iu,Iv⟩))
def g0(n:ℕ):ℕ:=⌈2*Â n/Å 2+2⌉₊
lemma k_{α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α){n:ℕ}(hn:1≤n):þ α n≤g0 n:=by have h:=B7.gO α Ŭ Ŀ n hn;have h2:((þ α n:ℕ):ℝ)≤(g0 n:ℝ):=È h (bR _);exact_mod_cast h2
lemma v3(n:ℕ)(hL:0≤Â n):(g0 n:ℝ)≤3*Â n+3:=by
 have jw:(0.6931471803:ℝ)<Å 2:=aD;have h:(g0 n:ℝ)<2*Â n/Å 2+2+1:=Ϭ (by positivity);have h2:2*Â n/Å 2≤3*Â n:=by rw[ď (by linarith)];nlinarith
 linarith
lemma wm(n:ℕ)(hL:0<Â n):Đ n<g0 n:=by
 have jw:(0.6931471803:ℝ)<Å 2:=aD;have lq:=B6.ix;have h1:(Đ n:ℝ)≤Â n/Ù:=aN (cp hL.le (by linarith));have h2:Â n/Ù≤Â n:=by rw[ď (by linarith)];nlinarith
 have h3:2*Â n/Å 2+2≤(g0 n:ℝ):=bR _;have Rp:Å 2≤1:=by have:=aE (by norm_num:(0:ℝ)<2);linarith
 have h4:2*Â n≤2*Â n/Å 2:=by rw[Ů (by linarith)];nlinarith[hL.le]
 have:(Đ n:ℝ)<(g0 n:ℝ):=by linarith
 exact_mod_cast this
lemma ev(c:ℝ)(B:Ļ ℝ){n j:ℕ}(hn:1≤n)(hj:g0 n≤j):unifIoo.real (B0.Ý c n B j)=0:=by
 have wz:volume {x:ℝ|¬ý x}=0:=by
  have gg:{x:ℝ|¬ý x}=iu ((↑):ℚ→ℝ):=by ext x;simp[ý]
  rw[gg];exact(eB _).measure_zero _
 have Ż:B0.Ý c n B j∩Á (0:ℝ) 1⊆{x:ℝ|¬ý x}:=by
  rintro α⟨aM,Ŭ⟩;show¬ý α;intro Ŀ;have kB:j<þ α n:=by have:=aM.1;rw[ÿ,ê,à]at this;exact this.1
  have:=k_ Ŭ Ŀ hn;omega
 have jY:unifIoo (B0.Ý c n B j)=0:=by rw[unifIoo,Ś ó];exact cV Ż wz
 rw[Measure.real,jY,g4]
lemma hO{n j:ℕ}(hL:0<Â n)(hj:g0 n≤j):j∉ģ n:=by intro aM;have h1:j∈À (Đ n+1):=d2 j aM;rw[à]at h1;have:=wm n hL;omega
lemma g9:unifIoo.real {x:ℝ|x∉Á (0:ℝ) 1}=0:=by
 have jY:unifIoo {x:ℝ|x∉Á (0:ℝ) 1}=0:=by rw[unifIoo,Ś ó];convert SA (μ:=(volume:õ ℝ));ext x;simp
 rw[Measure.real,jY,g4]
lemma e_(c:ℝ):Ç (fun n:ℕ=>(2*(b5 c n:ℝ)+2*(œ n:ℝ)+1)/Â n) ì (𝓝 0):=by
 have u3:Ç (fun n:ℕ=>(2*|c|+402)*(ä n/Â n)+(3+2*bU)*(1/Â n)) ì (𝓝 0):=by simpa using(g_.const_mul (2*|c|+402)).add (ob.const_mul (3+2*bU))
 refine Sv ?_ ?_ u3;·filter_upwards[A6.Ü.eventually_gt_atTop (0:ℝ)]with n hL;positivity
 ·filter_upwards[A6.Ü.eventually_gt_atTop (0:ℝ)]with n hL;have zL:(0:ℝ)≤ä n:=by rw[ä];exact g6 hL.le _
  have hD:=wW c n zL;have hA:=s4 n zL;have RN:=ċ c;have iL:2*(b5 c n:ℝ)+2*(œ n:ℝ)+1≤(2*|c|+402)*ä n+(3+2*bU):=by nlinarith
  have no:((2*|c|+402)*ä n+(3+2*bU))/Â n=(2*|c|+402)*(ä n/Â n)+(3+2*bU)*(1/Â n):=by field_simp
  rw[←no];gcongr
lemma kH{cs:ℝ}(GM:0<cs):Ç (fun n:ℕ=>Â n*Real.exp (-cs*Ģ (Â n))) ì (𝓝 0):=by have qM:Ç (fun x:ℝ=>x^2*Real.exp (-x)) ì (𝓝 0):=qP 2;have hu:Ç (fun n:ℕ=>cs*Ģ (Â n)) ì ì:=(y_.comp A6.Ü).const_mul_atTop GM;have h:=(qM.comp hu).const_mul (1/cs^2);rw[mul_zero]at h;refine h.congr' ?_;filter_upwards[A6.Ü.eventually_ge_atTop (0:ℝ)]with n hL;have Ae:Ģ (Â n)^2=Â n:=Ke hL;simp only[bw];rw[b0,Ae];field_simp
end A2
section
open scoped Real
open B0 A6 E2 A3 C0
def ğ(n:ℕ)(B:Ļ ℝ)(j:ℕ):Ļ ℝ:={α:ℝ|ú α n j∈B}
lemma qZ(κ Cp δ:ℝ)(yy:0<κ)(Sh:0<Cp)(bF:0<δ):∃N:ℕ,∀n:ℕ,N≤n→(κ*(Â n)^2/(1+Å (2+Â n))^3)*(Cp*(1+Å (2+Â n))^2/(Â n)^2)≤δ:=by
 have yZ:Ç (fun n:ℕ=>Â n) ì ì:=cT.comp aB;have U7:Ç (fun n:ℕ=>2+Â n) ì ì:=iB _ 2 yZ;have hU:Ç (fun n:ℕ=>1+Å (2+Â n)) ì ì:=iB _ 1 (cT.comp U7);have tI:∀ᶠn:ℕ in ì,(max 1 (κ*Cp/δ)≤1+Å (2+Â n))∧0<Â n:=(hU.eventually_ge_atTop (max 1 (κ*Cp/δ))).and (yZ.eventually_gt_atTop 0);obtain⟨N,hN⟩:=ay.mp tI;refine⟨N,fun n hn=>?_⟩;obtain⟨Mp,ja⟩:=hN n hn;have NL:(1:ℝ)≤1+Å (2+Â n):=È (Ş _ _) Mp;have At:(0:ℝ)<1+Å (2+Â n):=Ā ft NL;have DJ:(Â n)≠0:=Τ ja;have Ud:(1+Å (2+Â n))≠0:=Τ At;have iL:(κ*(Â n)^2/(1+Å (2+Â n))^3)*(Cp*(1+Å (2+Â n))^2/(Â n)^2)=κ*Cp/(1+Å (2+Â n)):=by field_simp
 rw[iL,ď At];have Gt:κ*Cp/δ≤1+Å (2+Â n):=È (Ũ _ _) Mp;rw[ď bF]at Gt;nlinarith[Gt,bF,At]
end
section
open scoped Real
namespace C7
open C0
lemma sa(c ε:ℝ)(ś:0≤ε)(n:ℕ)(t:ℝ)(μ:ï ℝ)(SI:(μ:õ ℝ)=unifIoo.map (fun α=>∫x in A3.ü ε,x∂(A3.fr c α n))):Ŵ (μ:õ ℝ) t=∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð):=by
 have ti:(fun α:ℝ=>∫x in A3.ü ε,x∂(A3.fr c α n))=fun α:ℝ=>Ϧ c ε α n:=funext fun α=>(A3.f9 c ε ś α n).symm;have r3:al fun x:ℝ=>Complex.exp ((t:ℂ)*(x:ℂ)*ð):=by fun_prop
 rw[SI,ti,gr,integral_map (gR c ε n).aemeasurable r3.aestronglyMeasurable];simp only[unifIoo]
def ϥ(c ε:ℝ)(n:ℕ)(p:ℕ×ℕ):ℝ:=if p.1=p.2 then 0 else|∫α in Á (0:ℝ) 1,Ë c ε α n p.1*Ë c ε α n p.2|
lemma tQ(c ε:ℝ)(n:ℕ):∑j∈À (n+1),∑k∈À (n+1),(if j=k then 0 else|∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k|)=∑p∈À (n+1)×ˢÀ (n+1),ϥ c ε n p:=by rw[AE];simp only[ϥ]
lemma kl(c:ℝ):∃D:ℝ,0<D∧∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→(∑j∈À (n+1),∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j)≤D*ε:=by
 haveI:=î;obtain⟨ό,oq,OI⟩:=B7.mC;obtain⟨κ,yy,Cf⟩:=B7.uu c;refine⟨κ*ό+1,by positivity,?_⟩;intro ε ś f2;obtain⟨N₁,uh⟩:=Cf ε ś f2;refine⟨max N₁ 2,fun n hn=>?_⟩;have nJ:N₁≤n:=È (Ş _ _) hn;have Ai:2≤n:=È (Ũ _ _) hn;have hL:0<Â n:=by
  unfold Â;refine Β ?_;have h2:(2:ℝ)≤(n:ℝ):=by exact_mod_cast Ai
  linarith
 obtain⟨S,DC,I4,IZ⟩:=uh n nJ;have xT:∀j:ℕ,(∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j)≤∫α in Á (0:ℝ) 1,(ò c ε α n j)^2:=fun j=>B7.n2 c ε ś n j;have FN:(∑j∈S,∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j)≤κ*ό*ε:=by
  calc(∑j∈S,∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j)≤∑_j∈S,(ό*ε/Â n):=by refine æ fun j _=>È (xT j) ?_;exact B7.pQ c ε ś n j hL ό (OI ε ś.le n j)
  _=(S.card:ℝ)*(ό*ε/Â n):=by rw[ą,Ħ]
  _≤(κ*Â n)*(ό*ε/Â n):=by
   refine Ð I4 ?_;have:(0:ℝ)≤ό*ε:=by positivity
   positivity
  _=κ*ό*ε:=by field_simp
 have zJ:(∑j∈À (n+1)\S,∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j)≤ε:=È (æ fun j _=>xT j) IZ;rw[←p5 DC];have jZ:κ*ό*ε+ε≤(κ*ό+1)*ε:=ń (by ring);linarith[FN,zJ,jZ]
end C7
end
namespace D1
lemma m2:đ 0=1:=by simp[đ]
lemma i8(v:ℤ):(∫θ in Á (0:ℝ) 1,đ ((v:ℝ)*θ))=if v=0 then 1 else 0:=by
 by_cases hv:v=0
 ·subst hv;have gV:∀θ:ℝ,đ (((0:ℤ):ℝ)*θ)=1:=by intro θ;rw[Int.cast_zero,zero_mul,m2]
  simp only[gV];rw[č];simp
 ·rw[ϙ hv];exact B5.nl hv
end D1
namespace A8
def å(m:ℕ)(B:Ļ ℝ):Prop:=∃s:â (Ļ ℝ),s.card≤ m∧(∀I∈s,I.OrdConnected)∧B=⋃I∈s,I
def ű(B:Ļ ℝ):Prop:=∃m:ℕ,å m B
lemma å.finite{m:ℕ}{B:Ļ ℝ}(h:å m B):ű B:=⟨m,h⟩
lemma å.mono{m m':ℕ}{B:Ļ ℝ}(h:å m B)(hm:m≤ m'):å m' B:=by obtain⟨s,ĩ,Ah,hB⟩:=h;exact⟨s,ĩ.trans hm,Ah,hB⟩
lemma eK{B:Ļ ℝ}(hB:B.OrdConnected):å 1 B:=by
 classical
  refine⟨{B},by simp,?_,?_⟩;·intro I hI;rw[Finset.mem_singleton]at hI;exact hI▸hB
  ·simp
lemma oM(m:ℕ):å m (∅:Ļ ℝ):=⟨∅,by simp,by simp,by simp⟩
lemma å.union{m m':ℕ}{B B':Ļ ℝ}(h:å m B)(h':å m' B'):å (m+m') (B∪B'):=by
 classical
  obtain⟨s,ĩ,Ah,hB⟩:=h;obtain⟨t,x',OT,U0⟩:=h';refine⟨s∪t,?_,?_,?_⟩;·exact(bk s t).trans (JL ĩ x')
  ·intro I hI;rcases bi.mp hI with hI|hI;·exact Ah I hI
   ·exact OT I hI
  ·rw[Finset.set_biUnion_union,←hB,←U0]
lemma fb{f:ℝ→ℝ}{S J:Ļ ℝ}(hS:S.OrdConnected)(hf:w9 f S)(hJ:J.OrdConnected):(S∩f⁻¹' J).OrdConnected:=by refine⟨fun x hx y hy z hz=>?_⟩;have HD:z∈S:=hS.out hx.1 hy.1 hz;exact⟨HD,hJ.out hx.2 hy.2 ⟨hf hx.1 HD hz.1,hf HD hy.1 hz.2⟩⟩
lemma fc{f:ℝ→ℝ}{S J:Ļ ℝ}(hS:S.OrdConnected)(hf:tG f S)(hJ:J.OrdConnected):(S∩f⁻¹' J).OrdConnected:=by refine⟨fun x hx y hy z hz=>?_⟩;have HD:z∈S:=hS.out hx.1 hy.1 hz;exact⟨HD,hJ.out hy.2 hx.2 ⟨hf HD hy.1 hz.2,hf hx.1 HD hz.1⟩⟩
lemma å.jU{m:ℕ}{B:Ļ ℝ}(hB:å m B){f:ℝ→ℝ}{S:Ļ ℝ}(hS:S.OrdConnected)(hf:w9 f S∨tG f S):å m (S∩f⁻¹' B):=by
 classical
  obtain⟨s,ĩ,Ah,hB⟩:=hB;refine⟨s.image (fun J=>S∩f⁻¹' J),(lE).trans ĩ,?_,?_⟩
  ·intro I hI;obtain⟨J,J6,rfl⟩:=ζ.mp hI;rcases hf with hf|hf;·exact fb hS hf (Ah J J6)
   ·exact fc hS hf (Ah J J6)
  ·rw[hB];ext x;simp only[į,υ,eZ,ζ,Gd,Bt];constructor;·rintro⟨Oq,J,J6,Os⟩;exact⟨J,J6,Oq,Os⟩
   ·rintro⟨J,J6,Oq,Os⟩;exact⟨Oq,J,J6,Os⟩
lemma å.inter{m:ℕ}{B J:Ļ ℝ}(hB:å m B)(hJ:J.OrdConnected):å m (J∩B):=hB.jU hJ (Or.inl (monotoneOn_id))
lemma nU(ε:ℝ):å 2 {x:ℝ|ε< |x|}:=by
 have ŷ:{x:ℝ|ε< |x|}=x1 ε∪Iio (-ε):=by ext x;simp only[Č,jD,pX,xe,lt_abs,lt_neg]
 rw[ŷ];exact(eK ordConnected_Ioi).union (eK ordConnected_Iio)
lemma lj(ε R:ℝ):å 2 {x:ℝ|ε< |x|∧|x|≤R}:=by
 have r1:{x:ℝ|ε< |x|∧|x|≤R}=mZ (-R) R∩{x:ℝ|ε< |x|}:=by ext x;simp only[Č,į,mW,cL];tauto
 rw[r1];exact(nU ε).inter Nj
lemma oe:w9 W (mZ (0:ℝ) (1/2)):=by intro x hx y hy tH;obtain⟨mj,v1⟩:=hx;obtain⟨Cb,Gk⟩:=hy;rw[oy mj (by linarith),oy Cb (by linarith)];nlinarith
lemma nz:tG W (x2 (1/2:ℝ) 1):=by intro x hx y hy tH;obtain⟨mj,v1⟩:=hx;obtain⟨Cb,Gk⟩:=hy;rw[oy (by linarith) v1,oy (by linarith) Gk];nlinarith
lemma d'{m:ℕ}{B:Ļ ℝ}(hB:å m B)(κ:ℝ):å (2*m) {θ:ℝ|θ∈x2 (0:ℝ) 1∧κ*W θ∈B}:=by
 have fl:w9 (fun θ=>κ*W θ) (mZ (0:ℝ) (1/2))∨tG (fun θ=>κ*W θ) (mZ (0:ℝ) (1/2)):=by
  rcases gF 0 κ with yy|yy;·exact Or.inl fun x hx y hy tH=>Ä (oe hx hy tH) yy
  ·exact Or.inr fun x hx y hy tH=>rk (oe hx hy tH) yy.le
 have xV:w9 (fun θ=>κ*W θ) (x2 (1/2:ℝ) 1)∨tG (fun θ=>κ*W θ) (x2 (1/2:ℝ) 1):=by
  rcases gF 0 κ with yy|yy;·exact Or.inr fun x hx y hy tH=>Ä (nz hx hy tH) yy
  ·exact Or.inl fun x hx y hy tH=>rk (nz hx hy tH) yy.le
 have ŷ:{θ:ℝ|θ∈x2 (0:ℝ) 1∧κ*W θ∈B}=(mZ (0:ℝ) (1/2)∩(fun θ=>κ*W θ)⁻¹' B)∪(x2 (1/2:ℝ) 1∩(fun θ=>κ*W θ)⁻¹' B):=by
  ext θ;simp only[Č,jD,į,υ,xf,mW];constructor
  ·rintro⟨⟨h0,h1⟩,Bh⟩;rcases gF θ (1/2)with h|h;·exact Or.inl ⟨⟨h0,h⟩,Bh⟩
   ·exact Or.inr ⟨⟨h.le,h1⟩,Bh⟩
  ·rintro(⟨⟨h0,h1⟩,Bh⟩|⟨⟨h0,h1⟩,Bh⟩);·exact⟨⟨h0,by linarith⟩,Bh⟩
   ·exact⟨⟨by linarith,h1⟩,Bh⟩
 rw[ŷ,two_mul];exact(hB.jU Nj fl).union (hB.jU ordConnected_Ico xV)
lemma ck{m:ℕ}{B:Ļ ℝ}(hB:å m B)(σ:ℝ)(a:ℕ)(L:ℝ):å (2*m) {θ:ℝ|θ∈x2 (0:ℝ) 1∧σ*(a:ℝ)*W θ/L∈B}:=by
 have gf:∀θ:ℝ,σ*(a:ℝ)*W θ/L=(σ*(a:ℝ)/L)*W θ:=fun θ=>by ring
 simp only[gf];exact d' hB _
lemma vV{θ:ℝ}(sw:θ∈x2 (0:ℝ) 1):W θ=θ*(1-θ)/2:=by rw[W,kY.mpr ⟨sw.1,sw.2⟩]
end A8
section
open scoped Classical
namespace B2
open B0 A6
def ã(n:ℕ)(B:Ļ ℝ)(j:ℕ):Ļ ℝ:={α:ℝ|j∈ģ n∧ú α n j∈B}
lemma mq{n j:ℕ}(h:j∈ģ n)(B:Ļ ℝ):ã n B j=ğ n B j:=by ext α;simp[ã,ğ,h]
lemma be{n j:ℕ}(h:j∉ģ n)(B:Ļ ℝ):ã n B j=∅:=by ext α;simp[ã,h]
lemma c6(B:Ļ ℝ){δ:ℝ}(wN:∀x∈B,δ≤|x|){n:ℕ}(hn:0<Â n){j:ℕ}{α:ℝ}(Ŭ:ú α n j∈B):8*δ*Â n≤(ç α j:ℝ):=by
 have B_:δ≤|ú α n j|:=wN _ Ŭ;have IY:0≤W (Ė α n j):=sd _;have on:(0:ℝ)≤(ç α j:ℝ)*W (Ė α n j):=ō (Ĕ _) IY;have d3:|ú α n j|=(ç α j:ℝ)*W (Ė α n j)/Â n:=by rw[ú,eI,tA,ſ,nM,jC,xH,pW,aZ,è hn.le,è on]
 rw[d3,Ů hn]at B_;have PL:W (Ė α n j)≤1/8:=lC _;have n0:(ç α j:ℝ)*W (Ė α n j)≤(ç α j:ℝ)*(1/8):=Ä PL (Ĕ _);linarith
lemma r_(B:Ļ ℝ){δ:ℝ}(bF:0<δ)(wN:∀x∈B,δ≤|x|)(k:ℕ):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀f:Ķ k↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ (ã n B) f)≤(C/Â n)^k:=by
 obtain⟨ϯ,fT,hC⟩:=ς;refine⟨ϯ/(8*δ),by positivity,?_⟩;have h1:∀ᶠn:ℕ in ì,(1:ℝ)≤8*δ*Â n:=by have:Ç (fun n:ℕ=>8*δ*Â n) ì ì:=ŕ (by positivity) Ü;exact this.eventually_ge_atTop 1
 have h2:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=Ü.eventually_gt_atTop 0;filter_upwards[h1,h2]with n nJ t' f;set qw:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ k,(fun _:Ķ k=>8*δ*Â n) i≤(ç α (ë f i):ℝ)}with ug;have aG:(volume qw).toReal≤ϯ^k*∏_i:Ķ k,(8*δ*Â n)⁻¹:=hC k (ë f) (fun _=>8*δ*Â n) ((rZ _).mp (fs f)) (fun _=>nJ);have Ż:A0.Ċ (ã n B) f∩Á (0:ℝ) 1⊆qw:=by rintro α⟨Ŭ,jt⟩;refine⟨jt,fun i=>?_⟩;exact c6 B wN t' (ł.mp Ŭ i).2
 have ef:volume qw≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
 have bm:unifIoo.real (A0.Ċ (ã n B) f)≤(volume qw).toReal:=by rw[Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć Ż)
 refine È bm (È aG (ń ?_));rw[Į,Ő,ŋ,←b0,nL,←Ų]
lemma lO:1<Ù:=by
 have h2:Å 2<0.6931471808:=uJ;have yO:3<Ú:=Real.pi_gt_three;have CI:0<Å 2:=Β (by norm_num);have Sn:(0:ℝ)<12*Å 2:=by linarith
 show 1<Ú^2/(12*Å 2);rw[gL Sn];nlinarith
lemma xC(n:ℕ):Â n≤(n:ℝ):=by
 rcases aK n with rfl|hn;·simp[Â]
 ·have h:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
  have:=aE h;have:Å (n:ℝ)≤(n:ℝ)-1:=this;show Å (n:ℝ)≤(n:ℝ);linarith
lemma AM(n:ℕ):Đ n≤n:=by
 have lq:=lO;have gj:(0:ℝ)≤Â n:=ap n;have h1:Â n/Ù≤(n:ℝ):=by
  have yU:Â n/Ù≤Â n:=by rw[ď (by linarith)];nlinarith
  linarith[xC n]
 calc Đ n=⌊Â n/Ù⌋₊:=rfl
 _≤⌊(n:ℝ)⌋₊:=Nat.floor_mono h1
 _=n:=EG n
lemma tu(n:ℕ):ģ n⊆À (n+1):=by intro j hj;have h1:j∈À (Đ n+1):=d2 j hj;rw[à]at h1⊢;have:=AM n;omega
lemma sZ{n:ℕ}(xc:(1:ℝ)≤Â n):((ģ n).card:ℝ)≤2*Â n:=by
 have lq:=lO;have gj:(0:ℝ)≤Â n:=by linarith
 have Ż:ģ n⊆À (Đ n+1):=bj _ _;have h:=ύ Ż;rw[Ĉ]at h;have h1:((ģ n).card:ℝ)≤(Đ n:ℝ)+1:=by exact_mod_cast h
 have h2:(Đ n:ℝ)≤Â n/Ù:=aN (cp gj (by linarith));have h3:Â n/Ù≤Â n:=by rw[ď (by linarith)];nlinarith
 linarith
lemma rF(n:ℕ)(B:Ļ ℝ):(∑j∈À (n+1),unifIoo.real (ã n B j))=∑j∈ģ n,unifIoo.real (ğ n B j):=by have h1:(∑j∈ģ n,unifIoo.real (ã n B j))=∑j∈À (n+1),unifIoo.real (ã n B j):=aS (tu n) (fun j _ hj=>by rw[be hj];simp);rw[←h1];exact Û rfl fun j hj=>by rw[mq hj]
lemma lH:Ç (fun n:ℕ=>ä n/Â n) ì (𝓝 0):=by
 have yZ:Ç (fun n:ℕ=>Â n) ì ì:=Ü;have h0:Ç (fun n:ℕ=>(Â n)^(-(1/4):ℝ)) ì (𝓝 0):=(Eh (by norm_num:(0:ℝ)<1/4)).comp yZ;refine h0.congr' ?_;filter_upwards[yZ.eventually_gt_atTop 0]with n hn;have h:ä n/Â n=(Â n)^((3/4:ℝ)-1):=by rw[JG hn,p0,ä]
 rw[h];norm_num
lemma dy:Ç (fun n:ℕ=>1/Â n) ì (𝓝 0):=mz ķ Ü
def qy{k:ℕ}(n:ℕ)(g:Ķ k→ℕ):Prop:=(∀p q:Ķ k,p≠q→200*ä n≤|(g q:ℝ)-(g p:ℝ)|)∧(∀p q:Ķ k,p≠q→200*ä n≤|(g q:ℝ)-((Đ n:ℝ)+(g p:ℝ))/2|)
def tv(n:ℕ)(S:â ℕ):Prop:=S⊆ģ n∧(∀x∈S,∀y∈S,x≠y→200*ä n≤|(y:ℝ)-(x:ℝ)|)∧(∀x∈S,∀y∈S,x≠y→200*ä n≤|(y:ℝ)-((Đ n:ℝ)+(x:ℝ))/2|)
lemma vC{k:ℕ}(n K W:ℕ)(hK:200*ä n≤(K:ℝ))(hW:2*K+1≤W)(g:Ķ k→ℕ)(BN:∀i,g i∈ģ n)(pH:¬qy n g):g∈C5.JC n k K W:=by
 classical
  have Dz:g∈C5.Eg n k:=cf.2 BN;have VT:(K:ℝ)≤(W:ℝ):=by exact_mod_cast(by omega:K≤W)
  rcases zQ.mp pH with h|h
  ·push_neg at h;obtain⟨p,q,yz,kB⟩:=h;have O5:|(g q:ℝ)-(g p:ℝ)|<(K:ℝ):=Ā kB hK;have d3:=JE.1 O5;by_cases kc:g p≤g q
   ·refine jk.2 ⟨(p,q),ê.2 ⟨Ŏ _,yz⟩,?_⟩;refine bi.2 (Or.inl ?_);have NA:g q<g p+W:=by
     have:((g q:ℕ):ℝ)<((g p+W:ℕ):ℝ):=by push_cast;linarith
     exact_mod_cast this
    simp only[C5.w2,ê];exact⟨Dz,kc,NA⟩
   ·push_neg at kc;refine jk.2 ⟨(q,p),ê.2 ⟨Ŏ _,yz.symm⟩,?_⟩;refine bi.2 (Or.inl ?_);have NA:g p<g q+W:=by
     have:((g p:ℕ):ℝ)<((g q+W:ℕ):ℝ):=by push_cast;linarith
     exact_mod_cast this
    simp only[C5.w2,ê];exact⟨Dz,kc.le,NA⟩
  ·push_neg at h;obtain⟨p,q,yz,zw⟩:=h;have KV:|(g q:ℝ)-((Đ n:ℝ)+(g p:ℝ))/2|<(K:ℝ):=Ā zw hK;have d3:=JE.1 KV;refine jk.2 ⟨(p,q),ê.2 ⟨Ŏ _,yz⟩,?_⟩;refine bi.2 (Or.inr ?_);set M:ℕ:=(Đ n+g p)/2 with hM;have R2:2*M≤Đ n+g p∧Đ n+g p<2*M+2:=by omega
   have Bc:(M:ℝ)≤((Đ n:ℝ)+(g p:ℝ))/2:=by
    have:(2*M:ℝ)≤((Đ n:ℝ)+(g p:ℝ)):=by exact_mod_cast R2.1
    linarith
   have Us:((Đ n:ℝ)+(g p:ℝ))/2<(M:ℝ)+1:=by
    have:((Đ n:ℝ)+(g p:ℝ))<(2*M:ℝ)+2:=by exact_mod_cast R2.2
    linarith
   have NA:g q<M+1+K:=by
    have:((g q:ℕ):ℝ)<((M+1+K:ℕ):ℝ):=by push_cast;linarith
    exact_mod_cast this
   have Rs:M≤g q+K:=by
    have:((M:ℕ):ℝ)≤((g q+K:ℕ):ℝ):=by push_cast;linarith
    exact_mod_cast this
   simp only[C5.xZ,ê];exact⟨Dz,by simpa[hM]using(by omega:M-K≤g q),by simpa[hM]using(by omega:g q<(M-K)+W)⟩
def l5(n k:ℕ):â (Ķ k↪(À (n+1):â ℕ)):=Ď.filter (fun f=>(∀i,((f i:ℕ))∈ģ n)∧¬qy n (ë f))
def gz(n k:ℕ):â (Ķ k↪(À (n+1):â ℕ)):=Ď.filter (fun f=>(∀i,((f i:ℕ))∈ģ n)∧qy n (ë f))
lemma s_{n k:ℕ}(f:Ķ k↪(À (n+1):â ℕ)):f∈l5 n k↔((∀i,((f i:ℕ))∈ģ n)∧¬qy n (ë f)):=⟨fun h=>(ê.mp h).2,fun h=>ê.mpr ⟨Ŏ _,h⟩⟩
lemma of{n k:ℕ}(f:Ķ k↪(À (n+1):â ℕ)):f∈gz n k↔((∀i,((f i:ℕ))∈ģ n)∧qy n (ë f)):=⟨fun h=>(ê.mp h).2,fun h=>ê.mpr ⟨Ŏ _,h⟩⟩
lemma wX(n k K W:ℕ)(hK:200*ä n≤(K:ℝ))(hW:2*K+1≤W):(l5 n k).card≤(C5.JC n k K W).card:=by
 classical
  refine ah (fun f=>ë f) ?_ ?_;·intro f hf;obtain⟨h1,h2⟩:=(s_ f).mp hf;exact vC n K W hK hW (ë f) h1 h2
  ·intro f _ g _ h;exact eU h
lemma vT(k:ℕ):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,((l5 n k).card:ℝ)≤C*(Â n)^(k-1)*ä n:=by
 refine⟨806*((k:ℝ)^2+1)*2^(k-1),by positivity,?_⟩;filter_upwards[Ü.eventually_ge_atTop 1]with n xc;have gj:(0:ℝ)≤Â n:=by linarith
 have DU:(1:ℝ)≤ä n:=by
  show(1:ℝ)≤(Â n)^(3/4:ℝ);calc(1:ℝ)=(1:ℝ)^(3/4:ℝ):=(l' _).symm
  _≤(Â n)^(3/4:ℝ):=bI (by norm_num) xc (by norm_num)
 obtain⟨K,P6,UC⟩:∃K:ℕ,200*ä n≤(K:ℝ)∧(K:ℝ)<200*ä n+1:=⟨⌈200*ä n⌉₊,bR _,Ϭ (by linarith)⟩;have IR:(l5 n k).card≤k*k*(2*((ģ n).card^(k-1)*(2*K+1))):=È (wX n k K (2*K+1) P6 nC) (C5.ym n k K (2*K+1));have hJ:((ģ n).card:ℝ)≤2*Â n:=sZ xc;have UG:(0:ℝ)≤((ģ n).card:ℝ):=Ĕ _;have hY:2*(K:ℝ)+1≤403*ä n:=by linarith
 have ai:((k*k*(2*((ģ n).card^(k-1)*(2*K+1))):ℕ):ℝ)=((k:ℝ)*(k:ℝ)*2)*(((ģ n).card:ℝ)^(k-1)*(2*(K:ℝ)+1)):=by push_cast;ring
 have J3:((ģ n).card:ℝ)^(k-1)*(2*(K:ℝ)+1)≤((2:ℝ)^(k-1)*(Â n)^(k-1))*(403*ä n):=by
  refine Ϙ ?_ hY (by linarith) (by positivity);calc((ģ n).card:ℝ)^(k-1)≤(2*Â n)^(k-1):=Ĭ UG hJ _
  _=(2:ℝ)^(k-1)*(Â n)^(k-1):=b0 _ _ _
 have Fh:(0:ℝ)≤(k:ℝ)*(k:ℝ)*2:=by positivity
 have rq:=Ä J3 Fh;set P:ℝ:=2^(k-1)*(Â n)^(k-1)*ä n with r5;have NO:(0:ℝ)≤P:=by rw[r5];positivity
 have jZ:((k*k*(2*((ģ n).card^(k-1)*(2*K+1))):ℕ):ℝ)≤(806*((k:ℝ)^2+1)*2^(k-1))*(Â n)^(k-1)*ä n:=by
  rw[ai];refine È rq ?_;calc((k:ℝ)*(k:ℝ)*2)*((2:ℝ)^(k-1)*(Â n)^(k-1)*(403*ä n))=806*(k:ℝ)^2*P:=by rw[r5];ring
  _≤806*((k:ℝ)^2+1)*P:=by nlinarith[NO]
  _=(806*((k:ℝ)^2+1)*2^(k-1))*(Â n)^(k-1)*ä n:=by rw[r5];ring
 refine È ?_ jZ;exact_mod_cast IR
lemma s7{k n:ℕ}(w:ℕ→ℝ)(f:Ķ k↪(À (n+1):â ℕ)):(∏Ô,w (ë f Ô))=∏x∈Ď.image (ë f),w x:=(kd (fun a _ b _ h=>(fs f) a b h)).symm
lemma mw{k n:ℕ}(f:Ķ k↪(À (n+1):â ℕ)):(Ď.image (ë f)).card=k:=by rw[Finset.card_image_of_injective _ ((rZ _).mp (fs f)),Ő,ŋ]
lemma qU{k n:ℕ}(f:Ķ k↪(À (n+1):â ℕ))(BN:∀i,((f i:ℕ))∈ģ n)(Fg:qy n (ë f)):tv n (Ď.image (ë f)):=by
 have aM:∀x∈Ď.image (ë f),∃i,ë f i=x:=by intro x hx;obtain⟨i,_,hi⟩:=ζ.mp hx;exact⟨i,hi⟩
 refine⟨?_,?_,?_⟩;·intro x hx;obtain⟨i,rfl⟩:=aM x hx;exact BN i
 ·intro x hx y hy tH;obtain⟨p,rfl⟩:=aM x hx;obtain⟨q,rfl⟩:=aM y hy;exact Fg.1 p q (fun yz=>tH (by rw[yz]))
 ·intro x hx y hy tH;obtain⟨p,rfl⟩:=aM x hx;obtain⟨q,rfl⟩:=aM y hy;exact Fg.2 p q (fun yz=>tH (by rw[yz]))
lemma cX{cs:ℝ}(GM:0<cs)(k:ℕ):Ç (fun n:ℕ=>(Â n)^k*Real.exp (-cs*Ģ (Â n))) ì (𝓝 0):=by
 have qM:Ç (fun x:ℝ=>x^(2*k)*Real.exp (-x)) ì (𝓝 0):=qP (2*k);have hu:Ç (fun n:ℕ=>cs*Ģ (Â n)) ì ì:=(y_.comp Ü).const_mul_atTop GM;have h:=(qM.comp hu).const_mul (1/cs^(2*k));rw[mul_zero]at h;refine h.congr' ?_;filter_upwards[Ü.eventually_ge_atTop (0:ℝ)]with n hL;have Ae:Ģ (Â n)^2=Â n:=Ke hL;have TT:cs≠0:=Τ GM;have Ta:Ģ (Â n)^(2*k)=(Â n)^k:=by rw[pow_mul,Ae]
 simp only[bw];rw[b0,Ta,J9];field_simp
def aj(n k T:ℕ):â (Ķ k↪(À (n+1):â ℕ)):=Ď.filter (fun f=>∀i,ë f i<T)
def ř(Dw:â ℕ)(n k T:ℕ):â (Ķ k↪(À (n+1):â ℕ)):=Ď.filter (fun f=>(∀i,ë f i<T)∧∃i,ë f i∈Dw)
lemma kK{n k T:ℕ}(f:Ķ k↪(À (n+1):â ℕ)):f∈aj n k T↔∀i,ë f i<T:=⟨fun h=>(ê.mp h).2,fun h=>ê.mpr ⟨Ŏ _,h⟩⟩
lemma k1{Dw:â ℕ}{n k T:ℕ}(f:Ķ k↪(À (n+1):â ℕ)):f∈ř Dw n k T↔((∀i,ë f i<T)∧∃i,ë f i∈Dw):=⟨fun h=>(ê.mp h).2,fun h=>ê.mpr ⟨Ŏ _,h⟩⟩
lemma iV(Dw:â ℕ)(n k T:ℕ):ř Dw n k T⊆aj n k T:=fun f hf=>(kK f).mpr ((k1 f).mp hf).1
lemma sc(n k T:ℕ):(aj n k T).card≤T^k:=by
 classical
  have h:(aj n k T).card≤(cS (fun _:Ķ k=>À T)).card:=by
   refine ah ë ?_ ?_;·intro f hf;exact cf.mpr (fun i=>à.mpr ((kK f).mp hf i))
   ·intro f _ g _ h;exact eU h
  simpa[kF]using h
lemma ov(Dw:â ℕ)(n k T:ℕ):(ř Dw n k T).card≤k*(Dw.card*T^(k-1)):=by
 classical
  set y5:Ķ k→â (Ķ k↪(À (n+1):â ℕ)):=fun i₀=>Ď.filter (fun f=>(∀i,ë f i<T)∧ë f i₀∈Dw)with Pt;have Ż:ř Dw n k T⊆Ď.biUnion y5:=by intro f hf;obtain⟨jv,i₀,CQ⟩:=(k1 f).mp hf;exact jk.mpr ⟨i₀,Ŏ _,ê.mpr ⟨Ŏ _,jv,CQ⟩⟩
  have TU:∀i₀:Ķ k,(y5 i₀).card≤Dw.card*T^(k-1):=by
   intro i₀;have h:(y5 i₀).card≤(cS (fun i:Ķ k=>if i=i₀ then Dw else À T)).card:=by
    refine ah ë ?_ ?_
    ·intro f hf;obtain⟨jv,BN⟩:(∀i,ë f i<T)∧ë f i₀∈Dw:=(ê.mp hf).2;refine cf.mpr (fun i=>?_);by_cases hi:i=i₀;·subst hi;simpa using BN
     ·simp only[ϙ hi];exact à.mpr (jv i)
    ·intro f _ g _ h;exact eU h
   refine È h (ń ?_);rw[kF,←di Ď _ (Ŏ i₀)];have Co:∀i∈Ď.erase i₀,((if i=i₀ then Dw else À T)).card=T:=by intro i hi;rw[ϙ (ϔ hi),Ĉ]
   rw[ϓ rfl Co,Į,a0 (Ŏ i₀),Ő,ŋ,ϋ rfl]
  calc(ř Dw n k T).card≤(Ď.biUnion y5).card:=ύ Ż
  _≤∑i₀:Ķ k,(y5 i₀).card:=yF
  _≤∑Sr:Ķ k,Dw.card*T^(k-1):=æ (fun i _=>TU i)
  _=k*(Dw.card*T^(k-1)):=by rw[ą,Ő,ŋ,Κ]
def vp(s:â ℕ):(Ķ 1↪(s:â ℕ))≃(s:â ℕ)where
 toFun f:=f 0;invFun a:=⟨fun _=>a,fun x y _=>Subsingleton.elim x y⟩;left_inv f:=by apply Function.Embedding.ext;intro i;have hi:i=0:=Subsingleton.elim i 0;subst hi;rfl
 right_inv a:=rfl
lemma rE(n:ℕ)(E:ℕ→Ļ ℝ):(∑f:Ķ 1↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ E f))=∑j∈À (n+1),unifIoo.real (E j):=by
 have h1:∀f:Ķ 1↪(À (n+1):â ℕ),A0.Ċ E f=E ((f 0:ℕ)):=by intro f;ext α;simp[A0.Ċ,ł,vk]
 simp only[h1];rw[←mX (À (n+1)) (fun j=>unifIoo.real (E j))];exact AD (vp (À (n+1))) _ _ (fun f=>rfl)
end B2
end
namespace C9
open B0 A6
lemma vJ:(∫t in(0:ℝ)..1,W t)=1/12:=by
 have tl:∀t∈vX (0:ℝ) 1,W t=1/2*t-1/2*t^2:=by
  intro t ht;rw[g3 (by norm_num:(0:ℝ)≤1)]at ht;rcases lt_or_eq_of_le ht.2 with h1|h1;·rw[W,kY.mpr ⟨ht.1,h1⟩];ring
  ·subst h1;have h1:ar (1:ℝ)=0:=by simp
   rw[W,h1];ring
 rw[c9 tl];rw[Hg (by apply uE;fun_prop) (by apply uE;fun_prop),ϟ,ϟ,V7,integral_pow];norm_num
lemma so(B:Ļ ℝ)(hB:Í B)(wN:∃δ>0,∀x∈B,δ≤|x|):Ø B=Ø (B∩x1 0)+Ø (B∩Iio 0):=by
 obtain⟨δ,bF,Bi⟩:=wN;have IN:B=(B∩x1 0)∪(B∩Iio 0):=by
  ext x;simp only[jD,į,pX,xe];constructor
  ·intro hx;have oo:x≠0:=by intro h;have:=Bi x hx;rw[h]at this;simp at this;linarith
   rcases lt_or_gt_of_ne oo with h|h;·exact Or.inr ⟨hx,h⟩
   ·exact Or.inl ⟨hx,h⟩
  ·rintro(⟨hx,_⟩|⟨hx,_⟩)<;>exact hx
 have wF:vl (B∩x1 0) (B∩Iio 0):=by rw[pZ];rintro x⟨-,v1⟩⟨-,zs⟩;rw[pX]at v1;rw[xe]at zs;linarith
 conv_lhs=>rw[IN]
 exact Sz wF (hB.inter Ka)
lemma o4{n:ℕ}(hL:(1:ℝ)≤Â n):(1:ℝ)≤ä n:=by
 show(1:ℝ)≤(Â n)^(3/4:ℝ);calc(1:ℝ)=(1:ℝ)^(3/4:ℝ):=(l' _).symm
 _≤(Â n)^(3/4:ℝ):=bI (by norm_num) hL (by norm_num)
lemma cG:(0:ℝ)<Ù:=eu ft B2.lO
lemma m3:Ç (fun n:ℕ=>(Đ n:ℝ)/Â n) ì (𝓝 (1/Ù)):=by
 have lq:=cG;have jv:Ç (fun n:ℕ=>1/Ù-1/Â n) ì (𝓝 (1/Ù)):=by simpa using ķ.sub B2.dy
 refine go jv ķ ?_ ?_
 ·filter_upwards[Ü.eventually_gt_atTop 0]with n hL;rw[Ů hL];have he:(1/Ù-1/Â n)*Â n=Â n/Ù-1:=by field_simp
  rw[he];have:=Ϛ (Â n/Ù);have hm:(Đ n:ℝ)=(⌊Â n/Ù⌋₊:ℝ):=rfl;rw[hm];linarith
 ·filter_upwards[Ü.eventually_gt_atTop 0]with n hL;rw[ď hL];have rr:(0:ℝ)≤Â n/Ù:=cp hL.le lq.le;have:=aN rr;have hm:(Đ n:ℝ)=(⌊Â n/Ù⌋₊:ℝ):=rfl;rw[hm];calc(⌊Â n/Ù⌋₊:ℝ)≤Â n/Ù:=this
  _=1/Ù*Â n:=by field_simp
lemma l2:∀ᶠn:ℕ in ì,(1:ℝ)≤Â n∧400*ä n+2≤(Đ n:ℝ):=by
 have lq:=cG;have JQ:(0:ℝ)<1/(2*Ù):=by positivity
 have Oh:1/(2*Ù)<1/Ù:=by rw[Kb (by linarith) lq];linarith
 have hf:Ç (fun n:ℕ=>(400*ä n+2)/Â n) ì (𝓝 0):=by
  have h0:Ç (fun n:ℕ=>400*(ä n/Â n)+2*(1/Â n)) ì (𝓝 0):=by simpa using(B2.lH.const_mul 400).add (B2.dy.const_mul 2)
  refine h0.congr' ?_;filter_upwards[Ü.eventually_gt_atTop 0]with n hL;field_simp
 have h1:∀ᶠn:ℕ in ì,(400*ä n+2)/Â n<1/(2*Ù):=Kl JQ hf;have h2:∀ᶠn:ℕ in ì,1/(2*Ù)<(Đ n:ℝ)/Â n:=Kn Oh m3;filter_upwards[h1,h2,Ü.eventually_ge_atTop 1,Ü.eventually_gt_atTop 0]with n nJ t' Ai Tj;refine⟨Ai,?_⟩;have h3:(400*ä n+2)/Â n<(Đ n:ℝ)/Â n:=eu nJ t';have e1:((400*ä n+2)/Â n)*Â n=400*ä n+2:=by field_simp
 have e2:((Đ n:ℝ)/Â n)*Â n=(Đ n:ℝ):=by field_simp
 have:=k6 h3 Tj;rw[e1,e2]at this;linarith
def yp(n:ℕ):ℕ:=⌈200*ä n⌉₊
def wY(n:ℕ):ℕ:=⌊(Đ n:ℝ)-200*ä n⌋₊
lemma z9(n:ℕ):200*ä n≤(yp n:ℝ):=bR _
lemma AA{n:ℕ}(hL:(1:ℝ)≤Â n):(yp n:ℝ)<200*ä n+1:=by have hH:=o4 hL;exact Ϭ (by linarith)
lemma Az{n:ℕ}(h:(0:ℝ)≤(Đ n:ℝ)-200*ä n):(wY n:ℝ)≤(Đ n:ℝ)-200*ä n:=aN h
lemma z8(n:ℕ):(Đ n:ℝ)-200*ä n-1<(wY n:ℝ):=by have h:=Ϛ ((Đ n:ℝ)-200*ä n);have hb:(wY n:ℝ)=(⌊(Đ n:ℝ)-200*ä n⌋₊:ℝ):=rfl;rw[hb];linarith
lemma yo{n:ℕ}(hL:(1:ℝ)≤Â n)(hw:400*ä n+2≤(Đ n:ℝ)):yp n≤wY n:=by
 have h1:=AA hL;have h2:=z8 n;have h3:(yp n:ℝ)<(wY n:ℝ):=by linarith
 exact_mod_cast h3.le
lemma uv{n:ℕ}(hL:(1:ℝ)≤Â n)(hw:400*ä n+2≤(Đ n:ℝ)):ģ n=e9 (yp n) (wY n+1):=by
 have hH:=o4 hL;have rr:(0:ℝ)≤(Đ n:ℝ)-200*ä n:=by linarith
 ext j;simp only[ģ,ê,à,xm,yp,wY];constructor;·rintro⟨-,h1,h2⟩;exact⟨Nat.ceil_le.mpr h1,EF (vY h2)⟩
 ·rintro⟨ha,T7⟩;have hb:j≤wY n:=Nat.le_of_lt_succ T7;have RN:((yp n:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast ha
  have T5:((j:ℕ):ℝ)≤(wY n:ℝ):=by exact_mod_cast hb
  have h1:200*ä n≤(j:ℝ):=È (z9 n) RN;have h2:(j:ℝ)≤(Đ n:ℝ)-200*ä n:=È T5 (Az rr);refine⟨?_,h1,h2⟩;have h4:(j:ℝ)≤(Đ n:ℝ):=by linarith
  have h5:j≤Đ n:=by exact_mod_cast h4
  omega
lemma xz{n:ℕ}(hL:(1:ℝ)≤Â n)(hw:400*ä n+2≤(Đ n:ℝ)):((ģ n).card:ℝ)=(wY n:ℝ)+1-(yp n:ℝ):=by have ra:=yo hL hw;rw[uv hL hw,Nk,n7 (by omega:yp n≤wY n+1)];push_cast;ring
lemma ow{n:ℕ}(hL:(1:ℝ)≤Â n)(hw:400*ä n+2≤(Đ n:ℝ)):(Đ n:ℝ)-400*ä n-1≤((ģ n).card:ℝ)∧((ģ n).card:ℝ)≤(Đ n:ℝ)-400*ä n+1:=by
 have hH:=o4 hL;have rr:(0:ℝ)≤(Đ n:ℝ)-200*ä n:=by linarith
 have h1:=z9 n;have h2:=AA hL;have h3:=Az rr;have h4:=z8 n;rw[xz hL hw];constructor<;>linarith
lemma pe:Ç (fun n:ℕ=>((ģ n).card:ℝ)/Â n) ì (𝓝 (1/Ù)):=by
 have qM:∀s:ℝ,Ç (fun n:ℕ=>((Đ n:ℝ)-400*ä n+s)/Â n) ì (𝓝 (1/Ù)):=by
  intro s;have h0:Ç (fun n:ℕ=>(Đ n:ℝ)/Â n-400*(ä n/Â n)+s*(1/Â n)) ì (𝓝 (1/Ù)):=by simpa using(m3.sub (B2.lH.const_mul 400)).add (B2.dy.const_mul s)
  refine h0.congr' ?_;filter_upwards[Ü.eventually_gt_atTop 0]with n hL;field_simp
 refine go (qM (-1)) (qM 1) ?_ ?_;·filter_upwards[l2,Ü.eventually_gt_atTop 0]with n hn hL;have hb:=(ow hn.1 hn.2).1;have:=Ð hb (ty.mpr hL.le);simpa[Ų,QO]using this
 ·filter_upwards[l2,Ü.eventually_gt_atTop 0]with n hn hL;have hb:=(ow hn.1 hn.2).2;have:=Ð hb (ty.mpr hL.le);simpa[Ų]using this
lemma vU(a b:ℕ):|∑j∈e9 a b,(-1:ℝ)^j|≤1:=by rw[Finset.sum_Ico_eq_sum_range];have h:∀i:ℕ,((-1:ℝ))^(a+i)=(-1:ℝ)^a*(-1:ℝ)^i:=fun i=>ze _ _ _;simp_rw[h];rw[←ĸ,neg_one_geom_sum,ſ,nM,jC,xH,pW,aZ];split_ifs<;>simp
lemma vA:Ç (fun n:ℕ=>(∑j∈ģ n,(-1:ℝ)^j)/Â n) ì (𝓝 0):=by
 refine qB ?_ B2.dy;filter_upwards[l2,Ü.eventually_gt_atTop 0]with n hn hL;have hb:|∑j∈ģ n,(-1:ℝ)^j|≤1:=by rw[uv hn.1 hn.2];exact vU _ _
 have:=Ð hb (ty.mpr hL.le);rw[ß,tA,nD hL];simpa[Ų]using this
end C9
section
open scoped ComplexConjugate BoundedContinuousFunction
namespace F1
instance î:ĥ (volume.restrict (Á (0:ℝ) 1)):=by constructor;rw[ϝ,û];simp
def EP{R K:ℕ}(U:cJ R K):cJ R K where
 coeff w r s:=(ve ℂ) (U.coeff w (-r) (-s));vm:=U.vm;coeff_support:=by intro w r s hw;rw[U.coeff_support w (-r) (-s) hw,map_zero]
 nf:=by intro w r s h;rw[U.nf w (-r) (-s) (by simpa using h),map_zero]
def Hq{R K:ℕ}(U V:cJ R K):cJ R K where
 coeff w r s:=U.coeff w r s+V.coeff w r s;vm:=U.vm∪V.vm;coeff_support:=by intro w r s hw;rw[U.coeff_support w r s (fun h=>hw (f0 _ h)),V.coeff_support w r s (fun h=>hw (e7 _ h)),kr]
 nf:=by intro w r s h;rw[U.nf w r s h,V.nf w r s h,kr]
def EO{R K:ℕ}(c:ℂ)(U:cJ R K):cJ R K where
 coeff w r s:=c*U.coeff w r s;vm:=U.vm;coeff_support:=by intro w r s hw;rw[U.coeff_support w r s hw,mul_zero]
 nf:=by intro w r s h;rw[U.nf w r s h,mul_zero]
@[simp]lemma Ev{R K:ℕ}(U:cJ R K)(w:Ķ (2*R)→ℕ)(r s:ℤ):(EP U).coeff w r s=(ve ℂ) (U.coeff w (-r) (-s)):=rfl
@[simp]lemma EQ{R K:ℕ}(U V:cJ R K)(w:Ķ (2*R)→ℕ)(r s:ℤ):(Hq U V).coeff w r s=U.coeff w r s+V.coeff w r s:=rfl
@[simp]lemma Eu{R K:ℕ}(c:ℂ)(U:cJ R K)(w:Ķ (2*R)→ℕ)(r s:ℤ):(EO c U).coeff w r s=c*U.coeff w r s:=rfl
structure Nd(R:ℕ)where
 Nw:ℕ
 D:Ķ Nw→(Ķ (2*R+1)→ℕ)→ℂ
 JB:Ķ Nw→â (Ķ (2*R+1)→ℕ)
 J8:∀l w,w∉JB l→D l w=0
 g:Ķ Nw→(Ķ (2*R+1)→ℝ)→ℂ
 F4:∀l,al (g l)
 c:Ķ Nw→Ķ (2*R+2)→ℤ
variable{R:ℕ}
end F1
end
namespace E4
def nA(c:ℝ):Prop:=∃b:ℕ→ℝ,∀x:ℝ,Ç (fun n:ℕ=>(volume {α:ℝ|α∈Á (0:ℝ) 1∧dI c α n-b n≤x}).toReal) ì (𝓝 (b' x))
end E4
namespace E5
lemma pI(A:Ļ ℝ):A0.Ï (A∩Ą (0:ℝ) 1)=A0.Ï A:=by have wz:A0.Ï (A\Ą (0:ℝ) 1)=0:=cV (fun x hx=>hx.2) jb;have h:=measure_inter_add_diff (μ:=A0.Ï) A (Ε:Í (Ą (0:ℝ) 1));rw[wz,kr]at h;exact h
lemma q8{K:ℕ}(hK:1≤K):Ą (0:ℝ) 1∩{x:ℝ|K≤ç x 0}=Ą (0:ℝ) (1/(K:ℝ)):=by
 have DP:(0:ℝ)<(K:ℝ):=by exact_mod_cast hK
 ext x;simp only[į,d6,Č];constructor
 ·rintro⟨⟨mj,v1⟩,hd⟩;have th:x⁻¹*x=1:=rt (Τ mj);have lr:(1:ℝ)≤x⁻¹:=by rw[qC ft mj];simpa using v1
  have Ao:(1:ℤ)≤⌊x⁻¹⌋:=n'.mpr (by exact_mod_cast lr);have Pp:K≤(⌊x⁻¹⌋).toNat:=hd;have LD:(K:ℤ)≤⌊x⁻¹⌋:=by omega
  have jv:(K:ℝ)≤x⁻¹:=by
   have h:=z1 x⁻¹;have h2:((K:ℤ):ℝ)≤((⌊x⁻¹⌋:ℤ):ℝ):=by exact_mod_cast LD
   push_cast at h2;linarith
  refine⟨mj,?_⟩;rw[Ů DP];have h1:(K:ℝ)*x≤x⁻¹*x:=Ð jv mj.le;rw[th]at h1;linarith
 ·rintro⟨mj,Rz⟩;have th:x⁻¹*x=1:=rt (Τ mj);have v1:x≤1:=by refine Rz.trans ?_;rw[kV DP];exact_mod_cast hK
  rw[Ů DP]at Rz;have jv:(K:ℝ)≤x⁻¹:=by refine le_of_mul_le_mul_right ?_ mj;rw[th];linarith
  have LD:(K:ℤ)≤⌊x⁻¹⌋:=n'.mpr (by exact_mod_cast jv);exact⟨⟨mj,v1⟩,by show K≤(⌊x⁻¹⌋).toNat;omega⟩
lemma dY{K:ℕ}(hK:1≤K):(A0.Ï {x:ℝ|K≤ç x 0}).toReal=Å (1+1/(K:ℝ))/Å 2:=by
 have DP:(0:ℝ)<(K:ℝ):=by exact_mod_cast hK
 have Ck:A0.Ï {x:ℝ|K≤ç x 0}=A0.Ï (Ą (0:ℝ) (1/(K:ℝ))):=by rw[←pI {x:ℝ|K≤ç x 0},cq,q8 hK]
 have gf:(A0.Ï (Ą (0:ℝ) (1/(K:ℝ)))).toReal=(Å (1+1/(K:ℝ))-Å (1+0))/Å 2:=A0.dc nC (by positivity) (by rw[kV DP];exact_mod_cast hK);rw[Ck,gf];simp
end E5
namespace C6
lemma cG:0<Ù:=by have jw:(0.6931471803:ℝ)<Å 2:=aD;exact div_pos (pow_pos j' 2) (by nlinarith)
lemma sH{n:ℕ}(gj:0<Â n):Â n=ä n*(Â n)^(1/4:ℝ):=by rw[ä,←uC gj];norm_num
def rJ(j:ℕ):ℕ→ℕ:=fun Ô=>if Ô=0 then j else 0
@[simp]lemma Ex(j:ℕ):rJ j 0=j:=by simp[rJ]
lemma tn{n j:ℕ}(hj:j∈ģ n):bY n 1 (rJ j):=by
 refine⟨⟨?_,?_,?_⟩,?_,?_⟩
 ·intro Ô bP;have oo:Ô≠0:=by omega
  simp[rJ,oo]
 ·intro Ô a1 kB t7;exact absurd t7 (by omega)
 ·intro Ô bP;have h0:Ô=0:=by omega
  subst h0;simpa using hj
 ·intro Ô bP;exact absurd bP (by omega)
 ·intro i Ô hi bP;exact absurd bP (by omega)
end C6
namespace A4
open B5(torusChar_add)
lemma xo(t:ℝ):đ (-t)=(ve ℂ) (đ t):=by unfold đ;rw[show(2*(Ú:ℂ)*ð*((-t:ℝ):ℂ))=-(((2*Ú*t:ℝ):ℂ)*ð)by push_cast;ring,show(2*(Ú:ℂ)*ð*(t:ℂ))=((2*Ú*t:ℝ):ℂ)*ð by push_cast;ring];rw[←Complex.exp_conj];congr 1;simp[Complex.ext_iff]
lemma vQ(N:ℕ){v:ℤ}(hv:v∈Ī (-(N:ℤ)) (N:ℤ)):((Ī (0:ℤ) (N:ℤ)).filter (fun k=>-k≤v∧v≤(N:ℤ)-k)).card=N+1-v.natAbs:=by
 simp only[bD]at hv;have gg:((Ī (0:ℤ) (N:ℤ)).filter (fun k=>-k≤v∧v≤(N:ℤ)-k))=Ī (max 0 (-v)) (min (N:ℤ) ((N:ℤ)-v)):=by
  ext k;simp only[ê,bD,max_le_iff,le_min_iff];constructor;·rintro⟨⟨h1,h2⟩,h3,h4⟩;exact⟨⟨h1,by linarith⟩,h2,by linarith⟩
  ·rintro⟨⟨h1,h2⟩,h3,h4⟩;exact⟨⟨h1,h3⟩,by linarith,by linarith⟩
 rw[gg,Nt];rcases gF 0 v with h|h
 ·rw[yB (by omega),Ve (by omega)];have:v.natAbs=v.toNat:=by omega
  omega
 ·rw[Ek (by omega),V6 (by omega)];omega
lemma yH{M:Type*}[SF M](N:ℕ)(g:ℤ→M):∑j∈Ī (0:ℤ) (N:ℤ),∑k∈Ī (0:ℤ) (N:ℤ),g (j-k)=∑v∈Ī (-(N:ℤ)) (N:ℤ),(N+1-v.natAbs)•g v:=by
 classical
  rw[iT];have ū:∀k∈Ī (0:ℤ) (N:ℤ),∑j∈Ī (0:ℤ) (N:ℤ),g (j-k)=∑v∈Ī (-(N:ℤ)) (N:ℤ),if-k≤v∧v≤(N:ℤ)-k then g v else 0:=by
   intro k hk;simp only[bD]at hk;have O2:(Ī (-k) ((N:ℤ)-k)).map (Kc k)=Ī (0:ℤ) (N:ℤ):=by rw[Finset.map_add_right_Icc];congr 1<;>ring
   have h1:∑j∈Ī (0:ℤ) (N:ℤ),g (j-k)=∑v∈Ī (-k) ((N:ℤ)-k),g v:=by rw[←O2,Finset.sum_map];exact Û rfl fun v _=>by simp[Kc]
   have Ph:(Ī (-(N:ℤ)) (N:ℤ)).filter (fun v=>-k≤v∧v≤(N:ℤ)-k)=Ī (-k) ((N:ℤ)-k):=by ext v;simp only[ê,bD];omega
   rw[h1,←Ph,o']
  rw[Û rfl ū,iT];refine Û rfl fun v hv=>?_;rw[←o',ą,vQ N hv]
def gC(N:ℕ)(θ:ℝ):ℂ:=∑k∈Ī (0:ℤ) (N:ℤ),đ ((k:ℝ)*θ)
def Ă(N:ℕ)(θ:ℝ):ℝ:=‖gC N θ‖^2/((N:ℝ)+1)
def Ÿ(N:ℕ)(v:ℤ):ℝ:=1-(v.natAbs:ℝ)/((N:ℝ)+1)
lemma ϗ(N:ℕ)(θ:ℝ):0≤Ă N θ:=by unfold Ă;positivity
lemma tq{N:ℕ}{v:ℤ}(hv:v.natAbs≤N):0≤Ÿ N v:=by unfold Ÿ;rw[w4,kV (by positivity)];exact_mod_cast au.mpr hv|>.trans (by linarith)
lemma tr(N:ℕ)(v:ℤ):Ÿ N v≤1:=by
 unfold Ÿ;have:(0:ℝ)≤(v.natAbs:ℝ)/((N:ℝ)+1):=by positivity
 linarith
lemma rf{N:ℕ}{v:ℤ}(hv:v.natAbs≤N):Ÿ N v=((N+1-v.natAbs:ℕ):ℝ)/((N:ℝ)+1):=by
 unfold Ÿ;have hN:((N:ℝ)+1)≠0:=by positivity
 rw[eq_div_iff hN];have ai:((N+1-v.natAbs:ℕ):ℝ)=((N:ℝ)+1)-(v.natAbs:ℝ):=by have:v.natAbs≤N+1:=hv.trans (N8 N);push_cast[n7 this];ring
 rw[ai];field_simp
lemma nu(N:ℕ)(θ:ℝ):((Ă N θ:ℝ):ℂ)=∑v∈Ī (-(N:ℤ)) (N:ℤ),((Ÿ N v:ℝ):ℂ)*đ ((v:ℝ)*θ):=by
 have hN:((N:ℂ)+1)≠0:=by
  have:((N:ℝ)+1)≠0:=by positivity
  exact_mod_cast fun h=>this (by exact_mod_cast h)
 have Ae:((‖gC N θ‖^2:ℝ):ℂ)=gC N θ*(ve ℂ) (gC N θ):=by rw[Complex.mul_conj'];push_cast;ring
 have no:gC N θ*(ve ℂ) (gC N θ)=∑j∈Ī (0:ℤ) (N:ℤ),∑k∈Ī (0:ℤ) (N:ℤ),đ (((j-k:ℤ):ℝ)*θ):=by unfold gC;rw[map_sum,jh];refine Û rfl fun j _=>Û rfl fun k _=>?_;rw[←xo,←B5.torusChar_add];congr 1;push_cast;ring
 have IA:=yH (M:=ℂ) N (fun v=>đ ((v:ℝ)*θ));unfold Ă;rw[z7,Ae,no,IA];push_cast;rw[EM];refine Û rfl fun v hv=>?_;simp only[bD]at hv;have HJ:v.natAbs≤N:=by omega
 rw[Ħ,rf HJ];push_cast;field_simp
lemma sR(t:ℝ)(k:ℕ):đ ((k:ℝ)*t)=đ t^k:=by induction k with|zero=>simp[D1.m2]|succ k ih=>rw[fC,←ih,←B5.torusChar_add];congr 1;push_cast;ring
lemma u_(N:ℕ)(θ:ℝ):gC N θ=∑k∈À (N+1),đ ((k:ℝ)*θ):=by
 classical
  unfold gC;have gg:Ī (0:ℤ) (N:ℤ)=(À (N+1)).image (fun k:ℕ=>(k:ℤ)):=by
   ext v;simp only[bD,ζ,à];constructor;·rintro⟨h0,h1⟩;exact⟨v.toNat,by omega,by omega⟩
   ·rintro⟨k,hk,rfl⟩;omega
  rw[gg,BQ (by intro a _ b _ h;simpa using h)];exact Û rfl fun k _=>by norm_num
lemma eF(t:ℝ):‖đ t-1‖=2*|Ĵ (Ú*t)|:=by
 have h:đ t=Complex.exp (ð*((2*Ú*t:ℝ):ℂ)):=by unfold đ;congr 1;push_cast;ring
 rw[h,Complex.norm_exp_I_mul_ofReal_sub_one,show(2*Ú*t)/2=Ú*t by ring,ß,ſ];norm_num
lemma pd{θ:ℝ}(h:Ĵ (Ú*θ)≠0):đ θ≠1:=by intro hc;have:=eF θ;rw[hc,ko,fD]at this;exact h (by simpa using(abs_eq_zero.mp (by linarith)))
lemma pJ(N:ℕ){θ:ℝ}(h:Ĵ (Ú*θ)≠0):Ă N θ=Ĵ (Ú*(((N:ℝ)+1)*θ))^2/(((N:ℝ)+1)*Ĵ (Ú*θ)^2):=by
 have oo:=pd h;have CY:gC N θ=(đ θ^(N+1)-1)/(đ θ-1):=by rw[u_];simp_rw[sR];exact V9 oo (N+1)
 have oV:đ θ^(N+1)=đ ((((N:ℝ)+1))*θ):=by rw[show((N:ℝ)+1)=((N+1:ℕ):ℝ)by push_cast;ring,sR]
 have nZ:‖đ θ-1‖=2*|Ĵ (Ú*θ)|:=eF θ;have u2:‖đ ((((N:ℝ)+1))*θ)-1‖=2*|Ĵ (Ú*(((N:ℝ)+1)*θ))|:=eF _;have zD:(0:ℝ)<2*|Ĵ (Ú*θ)|:=by have:0< |Ĵ (Ú*θ)|:=Vj.mpr h;linarith
 have K':‖gC N θ‖=|Ĵ (Ú*(((N:ℝ)+1)*θ))|/|Ĵ (Ú*θ)|:=by rw[CY,norm_div,oV,u2,nZ];rw[div_eq_div_iff (by linarith) (Τ (Vj.mpr h))];ring
 unfold Ă;rw[K',zf,yq,yq];field_simp
lemma qJ(v:ℤ)(w:ℂ):é (fun θ:ℝ=>w*đ ((v:ℝ)*θ)) (Á (0:ℝ) 1):=by have r3:al fun θ:ℝ=>w*đ ((v:ℝ)*θ):=fF.mul (C2.dF.comp (fF.mul v7));refine ę (M:=‖w‖) (by simp[û]) r3.measurable.aestronglyMeasurable ?_;filter_upwards with θ;rw[cK,C2.nb,ž]
lemma gc(N:ℕ):(∫θ in Á (0:ℝ) 1,Ă N θ)=1:=by
 classical
  have hC:((∫θ in Á (0:ℝ) 1,Ă N θ:ℝ):ℂ)=1:=by
   rw[←ĳ];have gV:∀θ:ℝ,((Ă N θ:ℝ):ℂ)=∑v∈Ī (-(N:ℤ)) (N:ℤ),((Ÿ N v:ℝ):ℂ)*đ ((v:ℝ)*θ):=fun θ=>nu N θ;simp only[gV];rw[ī _ (fun v _=>qJ v _)];have dE:∀v∈Ī (-(N:ℤ)) (N:ℤ),(∫θ in Á (0:ℝ) 1,((Ÿ N v:ℝ):ℂ)*đ ((v:ℝ)*θ))=if v=0 then((Ÿ N v:ℝ):ℂ)else 0:=by intro v _;rw[Î,D1.i8];by_cases hv:v=0<;>simp[hv]
   rw[Û rfl dE,AF (Ī (-(N:ℤ)) (N:ℤ)) (0:ℤ)];have h0:(0:ℤ)∈Ī (-(N:ℤ)) (N:ℤ):=by simp
   rw[ϋ h0];simp[Ÿ]
  exact_mod_cast hC
lemma s3{θ:ℝ}(h0:0<θ)(h1:θ<1):2*min θ (1-θ)≤Ĵ (Ú*θ):=by
 have yO:=j';rcases gF θ (1/2)with h|h
 ·rw[V6 (by linarith)];have hx:Ú*θ≤Ú/2:=by nlinarith
  have:=Ge (x:=Ú*θ) (by positivity) hx;calc 2*θ=2/Ú*(Ú*θ):=by field_simp
  _≤_:=this
 ·rw[Ve (by linarith)];have OG:Ĵ (Ú*θ)=Ĵ (Ú*(1-θ)):=by rw[show Ú*(1-θ)=Ú-Ú*θ by ring,Real.sin_pi_sub]
  rw[OG];have hx:Ú*(1-θ)≤Ú/2:=by nlinarith
  have:=Ge (x:=Ú*(1-θ)) (by nlinarith) hx;calc 2*(1-θ)=2/Ú*(Ú*(1-θ)):=by field_simp
  _≤_:=this
lemma rg(N:ℕ){θ:ℝ}(h0:0<θ)(h1:θ<1):Ă N θ≤1/(4*((N:ℝ)+1)*(min θ (1-θ))^2):=by
 have zD:0< min θ (1-θ):=QR h0 (by linarith);have H4:=s3 h0 h1;have KS:0<Ĵ (Ú*θ):=Ā (by linarith) H4;rw[pJ N (Τ KS)];have Ae:(2*min θ (1-θ))^2≤Ĵ (Ú*θ)^2:=by
  have h2:0≤2*min θ (1-θ):=by linarith
  nlinarith
 have u2:Ĵ (Ú*(((N:ℝ)+1)*θ))^2≤1:=by have:=Real.sin_sq_le_one (Ú*(((N:ℝ)+1)*θ));linarith
 have xW:(0:ℝ)<(N:ℝ)+1:=by positivity
 rw[ŝ (by nlinarith) (by positivity)];have h4:4*(min θ (1-θ))^2≤Ĵ (Ú*θ)^2:=by nlinarith[Ae]
 calc Ĵ (Ú*(((N:ℝ)+1)*θ))^2*(4*((N:ℝ)+1)*(min θ (1-θ))^2)≤1*(4*((N:ℝ)+1)*(min θ (1-θ))^2):=Ð u2 (by positivity)
 _=((N:ℝ)+1)*(4*(min θ (1-θ))^2):=by ring
 _≤((N:ℝ)+1)*Ĵ (Ú*θ)^2:=Ä h4 (bE xW)
 _=1*(((N:ℝ)+1)*Ĵ (Ú*θ)^2):=by ring
structure nB(f:ℝ→ℂ)(M:ℝ):Prop where
 t4:á f
 Ew:fJ f 1
 zN:∀x,‖f x‖≤M
lemma pv{E:Type*}[JJ E][Wb ℝ E]{g:ℝ→E}(hg:fJ g 1)(θ:ℝ):(∫t in Á (0:ℝ) 1,g (θ-t))=∫t in Á (0:ℝ) 1,g t:=by
 have FS:∀h:ℝ→E,(∫t in Á (0:ℝ) 1,h t)=∫t in(0:ℝ)..1,h t:=by intro h;rw[ϐ b7,bh]
 rw[FS,FS,Hh g θ,bZ];have:=hg.intervalIntegral_add_eq (θ-1) 0;rw[zP,qA]at this;exact this
lemma lW{f:ℝ→ℂ}{M:ℝ}(hf:nB f M)(θ c:ℝ):é (fun t:ℝ=>f (θ-t)*đ (c*t)) (Á (0:ℝ) 1):=by have r3:á fun t:ℝ=>f (θ-t)*đ (c*t):=(hf.t4.comp (Ö.sub aP)).mul (C2.dF.measurable.comp (Ö.mul aP));refine ę (M:=M) (by simp[û]) r3.aestronglyMeasurable ?_;filter_upwards with t;rw[cK,C2.nb,ž];exact hf.zN _
def ϭ(f:ℝ→ℂ)(v:ℤ):ℂ:=∫t in Á (0:ℝ) 1,f t*đ (-((v:ℝ)*t))
def aU(N:ℕ)(f:ℝ→ℂ)(θ:ℝ):ℂ:=∑v∈Ī (-(N:ℤ)) (N:ℤ),((Ÿ N v:ℝ):ℂ)*ϭ f v*đ ((v:ℝ)*θ)
lemma qX{f:ℝ→ℂ}{M:ℝ}(hf:nB f M)(v:ℤ):‖ϭ f v‖≤M:=by
 unfold ϭ;have hb:∀t:ℝ,‖f t*đ (-((v:ℝ)*t))‖≤M:=by intro t;rw[cK,C2.nb,ž];exact hf.zN _
 have EX:(volume:õ ℝ).real (Á (0:ℝ) 1)=1:=by simp[Measure.real,û]
 have h:=dh (C:=M) (s:=Á (0:ℝ) 1) (dV (μ:=(volume:õ ℝ)) (a:=0) (b:=1)) (fun t _=>hb t);rwa[EX,ž]at h
lemma os{f:ℝ→ℂ}{M:ℝ}(hf:nB f M)(N:ℕ)(θ:ℝ):aU N f θ=∫t in Á (0:ℝ) 1,f (θ-t)*((Ă N t:ℝ):ℂ):=by
 have gV:∀t:ℝ,f (θ-t)*((Ă N t:ℝ):ℂ)=∑v∈Ī (-(N:ℤ)) (N:ℤ),((Ÿ N v:ℝ):ℂ)*đ ((v:ℝ)*θ)*(f (θ-t)*đ (-((v:ℝ)*(θ-t)))):=by
  intro t;rw[nu,ĸ];refine Û rfl fun v _=>?_;have qL:đ ((v:ℝ)*t)=đ ((v:ℝ)*θ)*đ (-((v:ℝ)*(θ-t))):=by rw[←B5.torusChar_add];congr 1;ring
  rw[qL];ring
 simp only[gV];rw[ī]
 ·refine Û rfl fun v _=>?_;rw[Î];have OO:fJ (fun s:ℝ=>f s*đ (-((v:ℝ)*s))) 1:=by intro s;show f (s+1)*đ (-((v:ℝ)*(s+1)))=f s*đ (-((v:ℝ)*s));rw[hf.Ew s];congr 1;rw[show-((v:ℝ)*(s+1))=-((v:ℝ)*s)+((-v:ℤ):ℝ)by push_cast;ring];exact tO _ _
  rw[pv OO θ];unfold ϭ;ring
 ·intro v _;have x8:(fun t:ℝ=>((Ÿ N v:ℝ):ℂ)*đ ((v:ℝ)*θ)*(f (θ-t)*đ (-((v:ℝ)*(θ-t)))))=fun t:ℝ=>(((Ÿ N v:ℝ):ℂ)*đ ((v:ℝ)*θ)*đ (-((v:ℝ)*θ)))*(f (θ-t)*đ ((v:ℝ)*t)):=by funext t;rw[show-((v:ℝ)*(θ-t))=-((v:ℝ)*θ)+(v:ℝ)*t by ring,B5.torusChar_add];ring
  rw[x8];exact(lW hf θ (v:ℝ)).const_mul _
lemma ts(N:ℕ):al (gC N):=by unfold gC;exact ED _ fun k _=>C2.dF.comp (fF.mul v7)
lemma eW(N:ℕ):al (Ă N):=by unfold Ă;exact((ts N).norm.pow 2).div_const _
lemma Ξ(N:ℕ):é (Ă N) (Á (0:ℝ) 1):=((eW N).integrableOn_Ioc (a:=(0:ℝ)) (b:=1)).mono_set Ioo_subset_Ioc_self
lemma t1{f:ℝ→ℂ}{M:ℝ}(hf:nB f M)(N:ℕ)(θ:ℝ):‖aU N f θ‖≤M:=by
 rw[os hf N θ];set g:ℝ→ℂ:=fun t=>f (θ-t)*((Ă N t:ℝ):ℂ)with hg;have Il:á g:=(hf.t4.comp (Ö.sub aP)).mul (bN.comp (eW N)).measurable;have Bb:∀t:ℝ,‖g t‖≤M*Ă N t:=by intro t;rw[hg];simp only;rw[cK,ξ,ß,è (ϗ N t)];exact Ð (hf.zN _) (ϗ N t)
 have GE:é (fun t:ℝ=>M*Ă N t) (Á (0:ℝ) 1):=(Ξ N).const_mul M;have CS:é g (Á (0:ℝ) 1):=Ū GE Il.aestronglyMeasurable (Ê Bb);calc‖∫t in Á (0:ℝ) 1,g t‖≤∫t in Á (0:ℝ) 1,‖g t‖:=cr _
 _≤∫t in Á (0:ℝ) 1,M*Ă N t:=aQ CS.norm GE (fun t=>Bb t)
 _=M*∫t in Á (0:ℝ) 1,Ă N t:=Î _ _
 _=M:=by rw[gc];ring
lemma u6{f:ℝ→ℂ}{M:ℝ}(hf:nB f M)(N:ℕ):∑v∈Ī (-(N:ℤ)) (N:ℤ),‖((Ÿ N v:ℝ):ℂ)*ϭ f v‖≤(2*(N:ℝ)+1)*M:=by
 have ĩ:(Ī (-(N:ℤ)) (N:ℤ)).card=2*N+1:=by rw[Nt];omega
 have dE:∀v∈Ī (-(N:ℤ)) (N:ℤ),‖((Ÿ N v:ℝ):ℂ)*ϭ f v‖≤M:=by
  intro v hv;simp only[bD]at hv;have HJ:v.natAbs≤N:=by omega
  rw[cK,ξ,ß,è (tq HJ)];calc Ÿ N v*‖ϭ f v‖≤1*‖ϭ f v‖:=Ð (tr N v) (Ϡ _)
  _≤M:=by rw[aZ];exact qX hf v
 calc∑v∈Ī (-(N:ℤ)) (N:ℤ),‖((Ÿ N v:ℝ):ℂ)*ϭ f v‖≤∑_v∈Ī (-(N:ℤ)) (N:ℤ),M:=æ dE
 _=((2*N+1:ℕ):ℝ)*M:=by rw[ą,ĩ,Ħ]
 _=(2*(N:ℝ)+1)*M:=by push_cast;ring
lemma co{S:Ļ ℝ}(hS:volume S≠⊤)(c:ℝ):é (fun _:ℝ=>c) S:=ę (M:=‖c‖) hS aestronglyMeasurable_const (Ê fun _=>nC)
lemma r'(N:ℕ)(f:ℝ→ℂ):al (aU N f):=by unfold aU;exact ED _ fun v _=>fF.mul (C2.dF.comp (fF.mul v7))
def gk(N:ℕ)(f:ℝ→ℂ)(v:ℤ):ℂ:=if v.natAbs≤N then((Ÿ N v:ℝ):ℂ)*ϭ f v else 0
lemma iO{N:ℕ}{f:ℝ→ℂ}{v:ℤ}(h:N<v.natAbs):gk N f v=0:=by simp[gk,Eo.mpr h]
lemma c'{N:ℕ}{v:ℤ}:v∈Ī (-(N:ℤ)) (N:ℤ)↔v.natAbs≤N:=by simp only[bD];omega
lemma vy(N:ℕ)(f:ℝ→ℂ)(θ:ℝ):∑' v:ℤ,gk N f v*đ ((v:ℝ)*θ)=aU N f θ:=by
 rw[F8 (s:=Ī (-(N:ℤ)) (N:ℤ)) ?_];·unfold aU;refine Û rfl fun v hv=>?_;rw[gk,ϋ (c'.mp hv)]
 ·intro v hv;rw[iO (Eo.mp fun h=>hv (c'.mpr h)),zero_mul]
lemma pt(D L:ℝ)(A N:ℕ)(M:ℝ)(g:ℕ→ℝ→ℂ)(hg:∀a,nB (g a) M)(nr:(A:ℝ)≤L^D)(oW:(N:ℝ)≤L^D)(mP:((A:ℝ)+1)*((2*(N:ℝ)+1)*M)≤L^D):qz D L (fun a θ=>if a≤A then aU N (g a) θ else 0):=by
 classical
  refine⟨fun a v=>if a≤A then gk N (g a) v else 0,?_,?_,?_,?_⟩
  ·intro a v ha;have:¬a≤A:=by intro h;exact absurd (È (by exact_mod_cast au.mpr h) nr) (tw.mpr ha)
   simp[this]
  ·intro a v hv;have HJ:N<v.natAbs:=by
    by_contra hc;push_neg at hc;have h1:-(N:ℤ)≤v:=by omega
    have h2:v≤(N:ℤ):=by omega
    have hb:|(v:ℝ)|≤(N:ℝ):=by rw[cL];exact⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    linarith
   by_cases ha:a≤A;·simp[ha,iO HJ]
   ·simp[ha]
  ·have Cl:∀p:ℕ×ℤ,p∉(À (A+1))×ˢ(Ī (-(N:ℤ)) (N:ℤ))→‖if p.1≤A then gk N (g p.1) p.2 else 0‖=0:=by
    rintro⟨a,v⟩hp;simp only[a8,à,zQ]at hp;rcases hp with h|h
    ·have:¬a≤A:=by omega
     simp[this]
    ·have HJ:N<v.natAbs:=Eo.mp fun hc=>h (c'.mpr hc);by_cases ha:a≤A<;>simp[ha,iO HJ]
   rw[F8 Cl,AE];have H8:∀a∈À (A+1),∑v∈Ī (-(N:ℤ)) (N:ℤ),‖if a≤A then gk N (g a) v else 0‖≤(2*(N:ℝ)+1)*M:=by
    intro a ha;simp only[à]at ha;have T':a≤A:=by omega
    simp only[T',ϋ];refine È (ń ?_) (u6 (hg a) N);refine Û rfl fun v hv=>?_;rw[gk,ϋ (c'.mp hv)]
   refine È (æ H8) (È (ń ?_) mP);rw[ą,Ĉ,Ħ];push_cast;ring
  ·intro a θ;by_cases ha:a≤A;·simp only[ha,ϋ];rw[←vy N (g a) θ]
   ·simp[ha]
end A4
namespace A8
def u9(s:ℝ)(I:Ļ ℝ):Ļ ℝ:=mZ (sInf I-s) (sInf I+s)∪mZ (sSup I-s) (sSup I+s)
lemma rQ(s:ℝ)(I:Ļ ℝ):Í (u9 s I):=(xF).union xF
lemma uM(s:ℝ)(hs:0≤ s)(I:Ļ ℝ):volume (u9 s I)≤É (4*s):=by refine È (fI _ _) ?_;rw[se,se,show sInf I+s-(sInf I-s)=2*s by ring,show sSup I+s-(sSup I-s)=2*s by ring,←tC (by linarith) (by linarith)];exact ų (by linarith)
lemma qb{I:Ļ ℝ}(hI:I.OrdConnected){s θ u:ℝ}(hs:0≤ s)(hu:|u-θ|≤ s)(oo:¬(u∈I↔θ∈I)):θ∈u9 s I:=by
 have iL:∀p q:ℝ,p∈I→q∉I→|p-q|≤ s→(θ=p∨θ=q)→θ∈u9 s I:=by
  intro p q hp hq yz sw;have Vz:p-q≤ s:=(vh _).trans yz;have Vw:q-p≤ s:=by have:=neg_le_abs (p-q);linarith
  have ŷ:(∀x∈I,q≤x)∨(∀x∈I,x≤q):=by by_contra hc;push_neg at hc;obtain⟨⟨x₁,KE,Io⟩,⟨SG,KD,In⟩⟩:=hc;exact hq (hI.out KE KD ⟨Io.le,In.le⟩)
  rcases ŷ with jv|KK
  ·have Bb:BddBelow I:=⟨q,jv⟩;have DR:I.Nonempty:=⟨p,hp⟩;have Vx:q≤ sInf I:=le_csInf DR jv;have VM:sInf I≤p:=csInf_le Bb hp;refine Or.inl ?_;rcases sw with rfl|rfl;·exact⟨by linarith,by linarith⟩
   ·exact⟨by linarith,by linarith⟩
  ·have Bb:BddAbove I:=⟨q,KK⟩;have DR:I.Nonempty:=⟨p,hp⟩;have VL:sSup I≤q:=csSup_le DR KK;have Td:p≤ sSup I:=le_csSup Bb hp;refine Or.inr ?_;rcases sw with rfl|rfl;·exact⟨by linarith,by linarith⟩
   ·exact⟨by linarith,by linarith⟩
 by_cases ET:θ∈I;·have OE:u∉I:=fun h=>oo (iff_of_true h ET);refine iL θ u ET OE ?_ (Or.inl rfl);rw[b1];exact hu
 ·have OE:u∈I:=by by_contra h;exact oo (iff_of_false h ET)
  exact iL u θ OE ET hu (Or.inr rfl)
lemma wR{m:ℕ}{B:Ļ ℝ}(hB:å m B){s:ℝ}(hs:0≤ s):∃G:Ļ ℝ,Í G∧G⊆Á (0:ℝ) 1∧(∀θ∈G,∀u:ℝ,|u-θ|≤ s→u∈Á (0:ℝ) 1∧(u∈B↔θ∈B))∧volume (Á (0:ℝ) 1\G)≤É ((4*m+2)*s):=by
 classical
  obtain⟨t,ĩ,Ah,QA⟩:=hB;set Hc:Ļ ℝ:=⋃I∈t,u9 s I with NV;refine⟨Á s (1-s)\Hc,?_,?_,?_,?_⟩;·exact ó.diff (t.measurableSet_biUnion fun I _=>rQ s I)
  ·rintro θ⟨sw,-⟩;exact⟨by linarith[sw.1],by linarith[sw.2]⟩
  ·rintro θ⟨sw,Hw⟩u hu;have d3:=cL.mp hu;refine⟨⟨by linarith[sw.1,d3.1],by linarith[sw.2,d3.2]⟩,?_⟩;by_contra oo;have aM:∀I∈t,(u∈I↔θ∈I):=by intro I hI;by_contra DR;exact Hw (Set.mem_biUnion hI (qb (Ah I hI) hs hu DR))
   apply oo;rw[QA];simp only[eZ,Gd];constructor;·rintro⟨I,hI,Ot⟩;exact⟨I,hI,(aM I hI).mp Ot⟩
   ·rintro⟨I,hI,Ot⟩;exact⟨I,hI,(aM I hI).mpr Ot⟩
  ·have ŷ:Á (0:ℝ) 1\(Á s (1-s)\Hc)⊆(Á (0:ℝ) 1\Á s (1-s))∪Hc:=by
    rintro x⟨hx,zs⟩;by_cases hb:x∈Hc;·exact Or.inr hb
    ·exact Or.inl ⟨hx,fun hc=>zs ⟨hc,hb⟩⟩
   have LU:volume (Á (0:ℝ) 1\Á s (1-s))≤É (2*s):=by
    have Ż:Á (0:ℝ) 1\Á s (1-s)⊆mZ 0 s∪mZ (1-s) 1:=by
     rintro x⟨hx,zs⟩;by_cases h:x≤ s;·exact Or.inl ⟨hx.1.le,h⟩
     ·push_neg at h;refine Or.inr ⟨?_,hx.2.le⟩;by_contra hc;push_neg at hc;exact zs ⟨h,hc⟩
    refine È (ć Ż) (È (fI _ _) ?_);rw[se,se,show(1:ℝ)-(1-s)=s by ring,show s-(0:ℝ)=s by ring,←tC hs hs];exact ų (by linarith)
   have pH:volume Hc≤É (4*m*s):=by
    refine È (measure_biUnion_finset_le _ _) ?_;calc∑I∈t,volume (u9 s I)≤∑_I∈t,É (4*s):=æ fun I _=>uM s hs I
    _=(t.card:ℝ≥0∞)*É (4*s):=by rw[ą,Ħ]
    _≤(m:ℝ≥0∞)*É (4*s):=by exact N4 (by exact_mod_cast ĩ) _
    _=É (4*m*s):=by rw[←ENNReal.ofReal_natCast m,←ab (Ĕ _)];congr 1;ring
   refine È (ć ŷ) (È (fI _ _) ?_);refine È (tz LU pH) ?_;rw[←tC (by linarith) (ō (by positivity) hs)];exact ń (by rw[show(2:ℝ)*s+4*(m:ℝ)*s=(4*(m:ℝ)+2)*s by ring])
end A8
namespace E8
def Ϥ{k:ℕ}(S:â ℕ)(ĩ:S.card=k):ℕ→ℕ:=fun Ô=>if h:Ô<k then((S.orderIsoOfFin ĩ ⟨Ô,h⟩:ℕ))else 0
lemma dO{k:ℕ}{S:â ℕ}(ĩ:S.card=k){Ô:ℕ}(h:Ô<k):Ϥ S ĩ Ô∈S:=by simp only[Ϥ,zg h];exact(S.orderIsoOfFin ĩ ⟨Ô,h⟩).2
lemma a9{k:ℕ}{S:â ℕ}(ĩ:S.card=k){Ô a1:ℕ}(kB:Ô<a1)(h':a1<k):Ϥ S ĩ Ô<Ϥ S ĩ a1:=by have h:Ô<k:=eu kB h';simp only[Ϥ,zg h,zg h'];have:(⟨Ô,h⟩:Ķ k)<⟨a1,h'⟩:=kB;exact(S.orderIsoOfFin ĩ).strictMono this
lemma qG{k:ℕ}{S:â ℕ}(ĩ:S.card=k):∀x∈À k,∀y∈À k,Ϥ S ĩ x=Ϥ S ĩ y→x=y:=by
 intro x hx y hy tH;simp only[à]at hx hy;rcases v6 x y with h|h|h;·exact absurd tH (xD (a9 ĩ h hy))
 ·exact h
 ·exact absurd tH.symm (xD (a9 ĩ h hx))
lemma qH{k:ℕ}{S:â ℕ}(ĩ:S.card=k):(À k).image (Ϥ S ĩ)=S:=by
 classical
  refine Finset.eq_of_subset_of_card_le ?_ ?_;·intro x hx;obtain⟨Ô,bP,rfl⟩:=ζ.mp hx;exact dO ĩ (à.mp bP)
  ·rw[Finset.card_image_of_injOn (fun x hx y hy h=>qG ĩ x hx y hy h),Ĉ,ĩ]
lemma wg{k:ℕ}{S:â ℕ}(ĩ:S.card=k){x:ℕ}(hx:x∈S):∃Ô,Ô<k∧Ϥ S ĩ Ô=x:=by rw[←qH ĩ]at hx;obtain⟨Ô,bP,kc⟩:=ζ.mp hx;exact⟨Ô,à.mp bP,kc⟩
lemma tX{k:ℕ}{S:â ℕ}(ĩ:S.card=k)(f:ℕ→ℝ):∏x∈S,f x=∏Ô∈À k,f (Ϥ S ĩ Ô):=by classical have h:∏x∈(À k).image (Ϥ S ĩ),f x=∏Ô∈À k,f (Ϥ S ĩ Ô):=kd (fun x hx y hy tH=>qG ĩ x hx y hy tH);rw[qH ĩ]at h;exact h
lemma sv{k:ℕ}{S:â ℕ}(ĩ:S.card=k)(E:ℕ→Ļ ℝ):(⋂x∈(S:Ļ ℕ),E x)=⋂Ô∈(À k:Ļ ℕ),E (Ϥ S ĩ Ô):=by
 ext α;simp only[ł,sj,à];constructor;·intro h Ô bP;exact h _ (dO ĩ bP)
 ·intro h x hx;obtain⟨Ô,bP,rfl⟩:=wg ĩ hx;exact h Ô bP
lemma kP{n k:ℕ}{S:â ℕ}(ĩ:S.card=k)(hS:B2.tv n S):∃j:ℕ→ℕ,bY n k j∧(∀f:ℕ→ℝ,∏x∈S,f x=∏Ô∈À k,f (j Ô))∧(∀E:ℕ→Ļ ℝ,(⋂x∈(S:Ļ ℕ),E x)=⋂Ô∈(À k:Ļ ℕ),E (j Ô)):=by
 classical
  obtain⟨Ż,Fg,zw⟩:=hS;refine⟨Ϥ S ĩ,⟨⟨?_,?_,?_⟩,?_,?_⟩,tX ĩ,sv ĩ⟩;·intro Ô bP;simp only[Ϥ,Vi (g2.mpr bP)]
  ·intro Ô a1 kB t7;exact a9 ĩ kB t7
  ·intro Ô bP;exact Ż (dO ĩ bP)
  ·intro Ô bP;have Kx:Ô<k:=by omega
   have oo:Ϥ S ĩ Ô≠Ϥ S ĩ (Ô+1):=xD (a9 ĩ (w8 Ô) bP);have h:=Fg _ (dO ĩ Kx) _ (dO ĩ bP) oo;have kB:=a9 ĩ (w8 Ô) bP;have ai:(0:ℝ)≤(Ϥ S ĩ (Ô+1):ℝ)-(Ϥ S ĩ Ô:ℝ):=by
    have:(Ϥ S ĩ Ô:ℝ)≤(Ϥ S ĩ (Ô+1):ℝ):=by exact_mod_cast kB.le
    linarith
   rwa[è ai]at h
  ·intro i Ô CO bP;have TD:i<k:=eu CO bP;have oo:Ϥ S ĩ i≠Ϥ S ĩ Ô:=xD (a9 ĩ CO bP);exact zw _ (dO ĩ TD) _ (dO ĩ bP) oo
end E8
namespace A1
def bL(δ:ℝ):Ļ ℝ:=Á (0:ℝ) 1∩{t:ℝ|min t (1-t)≤δ}
def eR(δ:ℝ):Ļ ℝ:=Á (0:ℝ) 1\{t:ℝ|min t (1-t)≤δ}
def ě(N:ℕ)(δ:ℝ):ℝ:=1/(4*((N:ℝ)+1)*δ^2)
lemma ϧ(N:ℕ)(δ:ℝ):0≤ě N δ:=by unfold ě;positivity
lemma db(δ:ℝ):Í {t:ℝ|min t (1-t)≤δ}:=fE (aP.min (Ö.sub aP)) Ö
lemma fA(δ:ℝ):Í (bL δ):=ó.inter (db δ)
lemma dC(δ:ℝ):Í (eR δ):=ó.diff (db δ)
lemma jM(δ:ℝ):bL δ⊆Á (0:ℝ) 1:=fun _ h=>h.1
lemma io(δ:ℝ):eR δ⊆Á (0:ℝ) 1:=fun _ h=>h.1
lemma ec(N:ℕ){δ:ℝ}(bF:0<δ):(∫t in eR δ,A4.Ă N t)≤ě N δ:=by
 have hint:é (A4.Ă N) (eR δ):=(A4.Ξ N).mono_set (io δ);have kc:∀t∈eR δ,A4.Ă N t≤ě N δ:=by
  rintro t⟨ht,S6⟩;simp only[Č,tw]at S6;have h:=A4.rg N ht.1 ht.2;refine h.trans ?_;unfold ě;have xW:(0:ℝ)<(N:ℝ)+1:=by positivity
  have hd:0< min t (1-t):=QR ht.1 (by linarith[ht.2]);apply jF (by norm_num) (by positivity);have:δ^2≤(min t (1-t))^2:=by nlinarith
  nlinarith
 have EX:(volume (eR δ)).toReal≤1:=by
  have:=ć (io δ) (μ:=(volume:õ ℝ));have h1:volume (eR δ)≤1:=by simpa[û]using this
  calc(volume (eR δ)).toReal≤(1:ℝ≥0∞).toReal:=Ĥ (by norm_num) h1
  _=1:=by simp
 calc(∫t in eR δ,A4.Ă N t)≤∫_t in eR δ,ě N δ:=by refine ϒ hint ?_ (dC δ) kc;exact A4.co ((ϻ (ć (io δ)) dV).ne) _
 _=(volume (eR δ)).toReal*ě N δ:=by rw[č,Κ];rfl
 _≤1*ě N δ:=Ð EX (ϧ N δ)
 _=ě N δ:=aZ _
lemma gb(N:ℕ)(δ:ℝ):(∫t in bL δ,A4.Ă N t)+(∫t in eR δ,A4.Ă N t)=1:=by have h:=p4 (μ:=(volume:õ ℝ)) (s:=Á (0:ℝ) 1) (t:={t:ℝ|min t (1-t)≤δ}) (f:=A4.Ă N) (db δ) (A4.Ξ N);rw[←A4.gc N];exact h
lemma ig(N:ℕ)(δ:ℝ):0≤∫t in bL δ,A4.Ă N t:=by refine xa (fA δ) fun t _=>A4.ϗ N t
lemma iG(N:ℕ)(δ:ℝ):0≤∫t in eR δ,A4.Ă N t:=by refine xa (dC δ) fun t _=>A4.ϗ N t
lemma kg(N:ℕ){δ:ℝ}(bF:0<δ):1-ě N δ≤∫t in bL δ,A4.Ă N t:=by have hs:=gb N δ;have hf:=ec N bF;linarith
lemma ii(N:ℕ)(δ:ℝ):(∫t in bL δ,A4.Ă N t)≤1:=by have hs:=gb N δ;have hf:=iG N δ;linarith
structure Ϩ(u:ℝ→ℝ)(M:ℝ):Prop where
 t4:á u
 Ew:fJ u 1
 zN:∀x,|u x|≤M
lemma Ϩ.Nv{u:ℝ→ℝ}{M:ℝ}(hu:Ϩ u M):A4.nB (fun x=>((u x:ℝ):ℂ)) M where
 t4:=dp.comp hu.t4;Ew:=by intro x;simp only[hu.Ew x]
 zN:=by intro x;rw[ξ,ß];exact hu.zN x
def Μ(N:ℕ)(u:ℝ→ℝ)(θ:ℝ):ℝ:=∫t in Á (0:ℝ) 1,u (θ-t)*A4.Ă N t
lemma aL{u:ℝ→ℝ}{M:ℝ}(hu:Ϩ u M)(N:ℕ)(θ:ℝ){S:Ļ ℝ}(hS:S⊆Á (0:ℝ) 1):é (fun t=>u (θ-t)*A4.Ă N t) S:=by refine N_ ?_ hS;have bm:á fun t:ℝ=>u (θ-t)*A4.Ă N t:=(hu.t4.comp (Ö.sub aP)).mul (A4.eW N).measurable;refine Ū ((A4.Ξ N).const_mul M) bm.aestronglyMeasurable (Ê fun t=>?_);rw[ß,ſ,è (A4.ϗ N t)];exact Ð (hu.zN _) (A4.ϗ N t)
lemma rH{u:ℝ→ℝ}{M:ℝ}(hu:Ϩ u M)(N:ℕ)(δ θ:ℝ):(∫t in bL δ,u (θ-t)*A4.Ă N t)+(∫t in eR δ,u (θ-t)*A4.Ă N t)=Μ N u θ:=p4 (db δ) (aL hu N θ (vs _))
lemma pr(N:ℕ){δ:ℝ}(bF:0<δ){u v:ℝ→ℝ}{M:ℝ}(hv:Ϩ v M)(EZ:∀x,0≤v x)(HM:0≤u)(HL:∀x,u x≤1)(θ:ℝ)(wE:∀t∈bL δ,u θ≤v (θ-t)):u θ≤Μ N v θ+ě N δ:=by
 have wA:é (fun t=>v (θ-t)*A4.Ă N t) (bL δ):=aL hv N θ (jM δ);have tg:é (fun t=>u θ*A4.Ă N t) (bL δ):=((A4.Ξ N).mono_set (jM δ)).const_mul _;have wB:u θ*(∫t in bL δ,A4.Ă N t)≤∫t in bL δ,v (θ-t)*A4.Ă N t:=by rw[←Î];refine ϒ tg wA (fA δ) fun t ht=>?_;exact Ð (wE t ht) (A4.ϗ N t)
 have ls:0≤∫t in eR δ,v (θ-t)*A4.Ă N t:=by refine xa (dC δ) fun t _=>?_;exact ō (EZ _) (A4.ϗ N t)
 have ŷ:=rH hv N δ θ;have r2:=kg N (δ:=δ) bF;have KN:0≤u θ:=HM θ;have xN:=ϧ N δ;nlinarith[HL θ]
lemma pj(N:ℕ){δ:ℝ}(bF:0<δ){u v:ℝ→ℝ}{M:ℝ}(hv:Ϩ v M)(EY:∀x,v x≤1)(HM:0≤u)(θ:ℝ)(wE:∀t∈bL δ,v (θ-t)≤u θ):Μ N v θ-ě N δ≤u θ:=by
 have wA:é (fun t=>v (θ-t)*A4.Ă N t) (bL δ):=aL hv N θ (jM δ);have tg:é (fun t=>u θ*A4.Ă N t) (bL δ):=((A4.Ξ N).mono_set (jM δ)).const_mul _;have wB:(∫t in bL δ,v (θ-t)*A4.Ă N t)≤u θ*(∫t in bL δ,A4.Ă N t):=by rw[←Î];refine ϒ wA tg (fA δ) fun t ht=>?_;exact Ð (wE t ht) (A4.ϗ N t)
 have Fx:é (fun t=>v (θ-t)*A4.Ă N t) (eR δ):=aL hv N θ (io δ);have AZ:é (fun t=>A4.Ă N t) (eR δ):=(A4.Ξ N).mono_set (io δ);have ls:(∫t in eR δ,v (θ-t)*A4.Ă N t)≤∫t in eR δ,A4.Ă N t:=by
  refine ϒ Fx AZ (dC δ) fun t ht=>?_;calc v (θ-t)*A4.Ă N t≤1*A4.Ă N t:=Ð (EY _) (A4.ϗ N t)
  _=A4.Ă N t:=aZ _
 have ŷ:=rH hv N δ θ;have r2:=ii N δ;have O1:=ig N δ;have Pl:=ec N (δ:=δ) bF;have KN:0≤u θ:=HM θ;nlinarith
lemma m8{u:ℝ→ℝ}{M:ℝ}(hu:Ϩ u M)(N:ℕ)(c θ:ℝ):Μ N (fun x=>u x+c) θ=Μ N u θ+c:=by
 have gV:∀t:ℝ,(u (θ-t)+c)*A4.Ă N t=u (θ-t)*A4.Ă N t+c*A4.Ă N t:=by intro t;ring
 unfold Μ;simp only[gV];rw[ϡ (aL hu N θ (vs _)) ((A4.Ξ N).const_mul c),Î,A4.gc,ž]
lemma ej{u:ℝ→ℝ}{M:ℝ}(hu:Ϩ u M)(N:ℕ)(θ:ℝ):A4.aU N (fun x=>((u x:ℝ):ℂ)) θ=((Μ N u θ:ℝ):ℂ):=by rw[A4.os hu.Nv N θ];unfold Μ;rw[←ĳ];refine Ζ ó fun t _=>?_;push_cast;ring
lemma mr{u:ℝ→ℝ}{M:ℝ}(hu:Ϩ u M)(N:ℕ):al (Μ N u):=by
 have h:Μ N u=fun θ=>(A4.aU N (fun x=>((u x:ℝ):ℂ)) θ).re:=by funext θ;rw[ej hu N θ,Complex.ofReal_re]
 rw[h];exact Complex.continuous_re.comp (A4.r' N _)
lemma qO{u:ℝ→ℝ}{M:ℝ}(hu:Ϩ u M)(N:ℕ)(θ:ℝ):|Μ N u θ|≤M:=by have h:=A4.t1 hu.Nv N θ;rw[ej hu N θ,ξ,ß]at h;exact h
lemma tc(N:ℕ)(f:ℝ→ℂ):(∫θ in Á (0:ℝ) 1,A4.aU N f θ)=A4.ϭ f 0:=by
 unfold A4.aU;rw[ī _ (fun v _=>A4.qJ v _)];have dE:∀v∈Ī (-(N:ℤ)) (N:ℤ),(∫θ in Á (0:ℝ) 1,((A4.Ÿ N v:ℝ):ℂ)*A4.ϭ f v*đ ((v:ℝ)*θ))=if v=0 then((A4.Ÿ N v:ℝ):ℂ)*A4.ϭ f v else 0:=by intro v _;rw[Î,D1.i8];by_cases hv:v=0<;>simp[hv]
 rw[Û rfl dE,AF (Ī (-(N:ℤ)) (N:ℤ)) (0:ℤ)];have h0:(0:ℤ)∈Ī (-(N:ℤ)) (N:ℤ):=by simp
 rw[ϋ h0];simp[A4.Ÿ]
lemma ol{u:ℝ→ℝ}{M:ℝ}(hu:Ϩ u M)(N:ℕ):(∫θ in Á (0:ℝ) 1,Μ N u θ)=∫θ in Á (0:ℝ) 1,u θ:=by
 have hC:((∫θ in Á (0:ℝ) 1,Μ N u θ:ℝ):ℂ)=((∫θ in Á (0:ℝ) 1,u θ:ℝ):ℂ):=by
  rw[←ĳ,←ĳ];have h1:(∫θ in Á (0:ℝ) 1,((Μ N u θ:ℝ):ℂ))=∫θ in Á (0:ℝ) 1,A4.aU N (fun x=>((u x:ℝ):ℂ)) θ:=by refine Ζ ó fun θ _=>?_;rw[ej hu N θ]
  rw[h1,tc];unfold A4.ϭ;refine Ζ ó fun t _=>?_;rw[show-(((0:ℤ):ℝ)*t)=0 by push_cast;ring,D1.m2,ž]
 exact_mod_cast hC
def bW(N:ℕ)(δ:ℝ)(v:ℝ→ℝ):ℝ→ℝ:=fun θ=>v θ+ě N δ
def bV(N:ℕ)(δ:ℝ)(v:ℝ→ℝ):ℝ→ℝ:=fun θ=>v θ+-ě N δ
lemma cx{v:ℝ→ℝ}{M:ℝ}(hv:Ϩ v M)(N:ℕ)(δ:ℝ):Ϩ (bW N δ v) (M+ě N δ)where
 t4:=hv.t4.add_const _;Ew:=by intro x;simp only[bW,hv.Ew x]
 zN:=by intro x;have h:=cL.mp (hv.zN x);have xN:=ϧ N δ;rw[cL];simp only[bW];constructor<;>linarith[h.1,h.2]
lemma cw{v:ℝ→ℝ}{M:ℝ}(hv:Ϩ v M)(N:ℕ)(δ:ℝ):Ϩ (bV N δ v) (M+ě N δ)where
 t4:=hv.t4.add_const _;Ew:=by intro x;simp only[bV,hv.Ew x]
 zN:=by intro x;have h:=cL.mp (hv.zN x);have xN:=ϧ N δ;rw[cL];simp only[bV];constructor<;>linarith[h.1,h.2]
lemma kA(N:ℕ){δ:ℝ}(bF:0<δ){u v:ℝ→ℝ}{M:ℝ}(hv:Ϩ v M)(EZ:∀x,0≤v x)(HM:0≤u)(HL:∀x,u x≤1)(θ:ℝ)(wE:∀t∈bL δ,u θ≤v (θ-t)):u θ≤Μ N (bW N δ v) θ:=by have h:Μ N (bW N δ v) θ=Μ N v θ+ě N δ:=m8 hv N (ě N δ) θ;rw[h];exact pr N bF hv EZ HM HL θ wE
lemma kv(N:ℕ){δ:ℝ}(bF:0<δ){u v:ℝ→ℝ}{M:ℝ}(hv:Ϩ v M)(EY:∀x,v x≤1)(HM:0≤u)(θ:ℝ)(wE:∀t∈bL δ,v (θ-t)≤u θ):Μ N (bV N δ v) θ≤u θ:=by have h:Μ N (bV N δ v) θ=Μ N v θ+-ě N δ:=m8 hv N (-ě N δ) θ;rw[h];have:=pj N bF hv EY HM θ wE;linarith
lemma rU{up um:ℝ→ℝ}{M:ℝ}(za:Ϩ up M)(OD:Ϩ um M)(N:ℕ)(δ:ℝ):(∫θ in Á (0:ℝ) 1,Μ N (bW N δ up) θ)-∫θ in Á (0:ℝ) 1,Μ N (bV N δ um) θ=((∫θ in Á (0:ℝ) 1,up θ)-∫θ in Á (0:ℝ) 1,um θ)+2*ě N δ:=by
 have hI:(volume:õ ℝ).real (Á (0:ℝ) 1)=1:=by simp[Measure.real,û]
 have E_:é up (Á (0:ℝ) 1):=by refine ę (M:=M) (by simp[û]) za.t4.aestronglyMeasurable (Ê fun x=>?_);rw[ß];exact za.zN x
 have OC:é um (Á (0:ℝ) 1):=by refine ę (M:=M) (by simp[û]) OD.t4.aestronglyMeasurable (Ê fun x=>?_);rw[ß];exact OD.zN x
 have r4:é (fun _:ℝ=>ě N δ) (Á (0:ℝ) 1):=A4.co dV.ne _;have FH:é (fun _:ℝ=>-ě N δ) (Á (0:ℝ) 1):=A4.co dV.ne _;rw[ol (cx za N δ) N,ol (cw OD N δ) N];unfold bW bV;rw[ϡ E_ r4,ϡ OC FH,č,č,hI,Κ,Κ,aZ,aZ];ring
lemma uZ(D L:ℝ)(A N:ℕ)(δ M:ℝ)(v:ℕ→ℝ→ℝ)(hv:∀a,Ϩ (v a) M)(nr:(A:ℝ)≤L^D)(oW:(N:ℝ)≤L^D)(mP:((A:ℝ)+1)*((2*(N:ℝ)+1)*(M+ě N δ))≤L^D):qz D L (fun a θ=>if a≤A then A4.aU N (fun x=>((bW N δ (v a) x:ℝ):ℂ)) θ else 0):=A4.pt D L A N (M+ě N δ) _ (fun a=>(cx (hv a) N δ).Nv) nr oW mP
lemma uY(D L:ℝ)(A N:ℕ)(δ M:ℝ)(v:ℕ→ℝ→ℝ)(hv:∀a,Ϩ (v a) M)(nr:(A:ℝ)≤L^D)(oW:(N:ℝ)≤L^D)(mP:((A:ℝ)+1)*((2*(N:ℝ)+1)*(M+ě N δ))≤L^D):qz D L (fun a θ=>if a≤A then A4.aU N (fun x=>((bV N δ (v a) x:ℝ):ℂ)) θ else 0):=A4.pt D L A N (M+ě N δ) _ (fun a=>(cw (hv a) N δ).Nv) nr oW mP
def ϸ(B:Ļ ℝ):Ļ ℝ:=ar⁻¹' B
def gP(B:Ļ ℝ):ℝ→ℝ:=(ϸ B).indicator (fun _=>1)
def BS(δ:ℝ)(B:Ļ ℝ):Ļ ℝ:=Δ δ (ϸ B)
def ur(δ:ℝ)(B:Ļ ℝ):Ļ ℝ:=(Δ δ (ϸ B)ᶜ)ᶜ
def gG(δ:ℝ)(B:Ļ ℝ):ℝ→ℝ:=(BS δ B).indicator (fun _=>1)
def bM(δ:ℝ)(B:Ļ ℝ):ℝ→ℝ:=(ur δ B).indicator (fun _=>1)
lemma b_(S:Ļ ℝ)(θ:ℝ):0≤S.indicator (fun _=>(1:ℝ)) θ:=ź (fun _ _=>b7) θ
lemma fR(S:Ļ ℝ)(θ:ℝ):S.indicator (fun _=>(1:ℝ)) θ≤1:=by by_cases h:θ∈S<;>simp[Ñ,Ì,h]
lemma cM(B:Ļ ℝ):0≤gP B:=fun θ=>b_ _ θ
lemma k0(B:Ļ ℝ)(θ:ℝ):gP B θ≤1:=fR _ θ
lemma mA(δ:ℝ)(B:Ļ ℝ)(θ:ℝ):0≤gG δ B θ:=b_ _ θ
lemma j6(δ:ℝ)(B:Ļ ℝ)(θ:ℝ):bM δ B θ≤1:=fR _ θ
lemma r9(δ:ℝ)(B:Ļ ℝ)(θ:ℝ):0≤bM δ B θ:=b_ _ θ
lemma tM(δ:ℝ)(B:Ļ ℝ)(θ:ℝ):gG δ B θ≤1:=fR _ θ
lemma rP{B:Ļ ℝ}(hB:Í B):Í (ϸ B):=hB.preimage ys
lemma oh{B:Ļ ℝ}(hB:Í B):á (gP B):=Ö.indicator (rP hB)
lemma jO{B:Ļ ℝ}{x:ℝ}(hx:x∈Á (0:ℝ) 1):x∈ϸ B↔x∈B:=by have:ar x=x:=kY.2 ⟨hx.1.le,hx.2⟩;simp[ϸ,this]
lemma jJ{B:Ļ ℝ}{x:ℝ}:x+1∈ϸ B↔x∈ϸ B:=by simp[ϸ,Int.fract_add_one]
lemma wp:Isometry (fun x:ℝ=>x+1):=by refine Wc fun x y=>?_;simp only[ci];congr 1;ring
lemma iJ(B:Ļ ℝ):(fun x:ℝ=>x+1)'' ϸ B=ϸ B:=by
 ext y;constructor;·rintro⟨x,hx,rfl⟩;exact jJ.2 hx
 ·intro hy;refine⟨y-1,?_,by ring⟩;refine jJ.1 ?_;rwa[zP]
lemma om(B:Ļ ℝ):(fun x:ℝ=>x+1)''(ϸ B)ᶜ=(ϸ B)ᶜ:=by
 ext y;constructor;·rintro⟨x,hx,rfl⟩;exact fun h=>hx (jJ.1 h)
 ·intro hy;refine⟨y-1,?_,by ring⟩;intro h;have aM:y∈ϸ B:=by have h2:=jJ.2 h;rwa[zP]at h2
  exact hy aM
lemma wt{S:Ļ ℝ}(hS:(fun x:ℝ=>x+1)'' S=S)(x:ℝ):v_ (x+1) S=v_ x S:=by
 conv_lhs=>rw[←hS]
 exact Metric.infEDist_image wp
lemma fz{S:Ļ ℝ}(hS:(fun x:ℝ=>x+1)'' S=S)(δ x:ℝ):(x+1∈Δ δ S)↔(x∈Δ δ S):=by simp only[xl,wt hS x]
lemma wa(δ:ℝ)(B:Ļ ℝ):fJ (gG δ B) 1:=by
 intro x;unfold gG BS;by_cases h:x∈Δ δ (ϸ B);·rw[Ñ ((fz (iJ B) δ x).2 h),Ñ h]
 ·rw[Ì (fun hc=>h ((fz (iJ B) δ x).1 hc)),Ì h]
lemma u7(δ:ℝ)(B:Ļ ℝ):fJ (bM δ B) 1:=by
 intro x;have q':=fz (om B) δ x;unfold bM ur;by_cases h:x∈Δ δ (ϸ B)ᶜ
 ·have h1:x+1∉(Δ δ (ϸ B)ᶜ)ᶜ:=by simp only[d5,not_not];exact q'.2 h
  have h2:x∉(Δ δ (ϸ B)ᶜ)ᶜ:=by simp only[d5,not_not];exact h
  rw[Ì h1,Ì h2]
 ·have h1:x+1∈(Δ δ (ϸ B)ᶜ)ᶜ:=fun hc=>h (q'.1 hc);have h2:x∈(Δ δ (ϸ B)ᶜ)ᶜ:=h;rw[Ñ h1,Ñ h2]
lemma cm(δ:ℝ)(B:Ļ ℝ):Ϩ (gG δ B) 1 where t4:=(Ö.indicator f5.measurableSet);Ew:=wa δ B;zN:=fun x=>by rw[è (mA δ B x)];exact tM δ B x
lemma bq(δ:ℝ)(B:Ļ ℝ):Ϩ (bM δ B) 1 where t4:=(Ö.indicator f5.measurableSet.compl);Ew:=u7 δ B;zN:=fun x=>by rw[è (r9 δ B x)];exact j6 δ B x
lemma rK{δ:ℝ}{t:ℝ}(ht:t∈bL δ){S:Ļ ℝ}(hS:(fun x:ℝ=>x+1)'' S=S){θ:ℝ}(sw:θ∈S):θ-t∈Δ δ S:=by
 obtain⟨Rb,NB⟩:=ht;simp only[Č]at NB;rcases gF t δ with h|h;·refine uD (θ-t) θ δ S sw ?_;rw[ci,show θ-t-θ=-t by ring,jC,è Rb.1.le];exact h
 ·have h1:1-t≤δ:=by
   rcases min_cases t (1-t)with⟨he,-⟩|⟨he,-⟩;·rw[he]at NB;linarith
   ·rw[he]at NB;exact NB
  have aM:θ-1∈S:=by
   rw[←hS]at sw;obtain⟨y,hy,Op⟩:=sw;have Gk:y=θ-1:=by simp only at Op;linarith
   rwa[←Gk]
  refine uD (θ-t) (θ-1) δ S aM ?_;rw[ci,show θ-t-(θ-1)=1-t by ring,è (by linarith[Rb.2])];exact h1
lemma kw{δ:ℝ}(B:Ļ ℝ)(θ:ℝ){t:ℝ}(ht:t∈bL δ):gP B θ≤gG δ B (θ-t):=by
 by_cases h:θ∈ϸ B;·have:θ-t∈BS δ B:=rK ht (iJ B) h;rw[gP,Ñ h,gG,Ñ this]
 ·rw[gP,Ì h];exact mA δ B _
lemma jc{δ:ℝ}(B:Ļ ℝ)(θ:ℝ){t:ℝ}(ht:t∈bL δ):bM δ B (θ-t)≤gP B θ:=by
 by_cases h:θ∈ϸ B;·rw[gP,Ñ h];exact j6 δ B _
 ·have aM:θ-t∈Δ δ (ϸ B)ᶜ:=rK ht (om B) h;have:θ-t∉ur δ B:=by simp only[ur,d5,not_not];exact aM
  rw[bM,Ì this];exact cM B θ
lemma gH{S:Ļ ℝ}{θ δ:ℝ}(bF:0<δ)(h:∀y∈S,2*δ< |θ-y|):θ∉Δ δ S:=by
 intro hc;rw[xl]at hc;have kc:É (2*δ)≤v_ θ S:=by rw[Metric.le_infEDist];intro y hy;rw[edist_dist,ci];exact ų (h y hy).le
 have ki:É (2*δ)≤É δ:=kc.trans hc;rw[ENNReal.ofReal_le_ofReal_iff bF.le]at ki;linarith
lemma oB{B:Ļ ℝ}{δ:ℝ}(bF:0<δ){θ:ℝ}(sw:θ∈Á (0:ℝ) 1)(sV:∀y:ℝ,|y-θ|≤2*δ→y∈Á (0:ℝ) 1∧(y∈B↔θ∈B)):gG δ B θ=bM δ B θ:=by
 by_cases hB:θ∈B
 ·have hp:θ∈ϸ B:=(jO sw).2 hB;have za:gG δ B θ=1:=Ñ (vw (ϸ B) hp) _;have yT:bM δ B θ=1:=by refine Ñ ?_ _;show θ∈(Δ δ (ϸ B)ᶜ)ᶜ;refine gH bF ?_;intro y hy;by_contra ki;push_neg at ki;have hg:=sV y (by rw[b1];exact ki);exact hy ((jO hg.1).2 (hg.2.2 hB))
  rw[za,yT]
 ·have hp:θ∉ϸ B:=fun h=>hB ((jO sw).1 h);have yT:bM δ B θ=0:=by refine Ì ?_ _;simp only[ur,d5,not_not];exact vw ((ϸ B)ᶜ) hp
  have za:gG δ B θ=0:=by refine Ì ?_ _;refine gH bF ?_;intro y hy;by_contra ki;push_neg at ki;have hg:=sV y (by rw[b1];exact ki);exact hB (hg.2.1 ((jO hg.1).1 hy))
  rw[za,yT]
lemma iH{S:Ļ ℝ}(hS:Í S):é (S.indicator (fun _=>(1:ℝ))) (Á (0:ℝ) 1):=by refine ę (M:=1) (by simp[û]) (Ö.indicator hS).aestronglyMeasurable (Ê fun x=>?_);rw[ß,è (b_ S x)];exact fR S x
lemma lk{m:ℕ}{B:Ļ ℝ}(hB:A8.å m B){δ:ℝ}(bF:0<δ):(∫θ in Á (0:ℝ) 1,gG δ B θ)-(∫θ in Á (0:ℝ) 1,bM δ B θ)≤(4*(m:ℝ)+2)*(2*δ):=by
 obtain⟨G,yg,R',Jh,MO⟩:=A8.wR hB (s:=2*δ) (by linarith);have E_:é (gG δ B) (Á (0:ℝ) 1):=iH f5.measurableSet;have De:é (bM δ B) (Á (0:ℝ) 1):=iH f5.measurableSet.compl;have Ma:é ((Á (0:ℝ) 1\G).indicator (fun _=>(1:ℝ))) (Á (0:ℝ) 1):=iH (ó.diff yg);have zx:∀θ∈Á (0:ℝ) 1,gG δ B θ-bM δ B θ≤(Á (0:ℝ) 1\G).indicator (fun _=>(1:ℝ)) θ:=by
  intro θ sw;by_cases hG:θ∈G;·have:=oB (B:=B) bF sw (fun y hy=>Jh θ hG y hy);rw[this,ko];exact b_ _ θ
  ·have aM:θ∈Á (0:ℝ) 1\G:=⟨sw,hG⟩;rw[Ñ aM];have h1:=tM δ B θ;have h2:=r9 δ B θ;linarith
 have ū:(∫θ in Á (0:ℝ) 1,gG δ B θ)-(∫θ in Á (0:ℝ) 1,bM δ B θ)≤∫θ in Á (0:ℝ) 1,(Á (0:ℝ) 1\G).indicator (fun _=>(1:ℝ)) θ:=by rw[←ø E_ De];exact ϒ (E_.sub De) Ma ó zx
 refine ū.trans ?_;have gf:(∫θ in Á (0:ℝ) 1,(Á (0:ℝ) 1\G).indicator (fun _=>(1:ℝ)) θ)=(volume (Á (0:ℝ) 1\G)).toReal:=by rw[Ľ (ó.diff yg),Set.inter_eq_right.2 (fun x hx=>hx.1),č,Κ,ž];rfl
 rw[gf];refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_;exact MO
lemma uw{m:ℕ}{B:Ļ ℝ}(hB:A8.å m B){δ:ℝ}(bF:0<δ)(N:ℕ):(∀θ:ℝ,Μ N (bV N δ (bM δ B)) θ≤gP B θ)∧(∀θ:ℝ,gP B θ≤Μ N (bW N δ (gG δ B)) θ)∧((∫θ in Á (0:ℝ) 1,Μ N (bW N δ (gG δ B)) θ)-∫θ in Á (0:ℝ) 1,Μ N (bV N δ (bM δ B)) θ)≤(4*(m:ℝ)+2)*(2*δ)+2*ě N δ:=by
 refine⟨fun θ=>?_,fun θ=>?_,?_⟩;·exact kv N bF (bq δ B) (j6 δ B) (cM B) θ (fun t ht=>jc B θ ht)
 ·exact kA N bF (cm δ B) (mA δ B) (cM B) (k0 B) θ (fun t ht=>kw B θ ht)
 ·rw[rU (cm δ B) (bq δ B) N δ];have:=lk hB bF;linarith
lemma qd(δ:ℝ)(B:Ļ ℝ)(N:ℕ)(θ:ℝ):A4.aU N (fun x=>((bW N δ (gG δ B) x:ℝ):ℂ)) θ=((Μ N (bW N δ (gG δ B)) θ:ℝ):ℂ):=ej (cx (cm δ B) N δ) N θ
lemma qa(δ:ℝ)(B:Ļ ℝ)(N:ℕ)(θ:ℝ):A4.aU N (fun x=>((bV N δ (bM δ B) x:ℝ):ℂ)) θ=((Μ N (bV N δ (bM δ B)) θ:ℝ):ℂ):=ej (cw (bq δ B) N δ) N θ
end A1
namespace C3
def iq(M w:ℝ):ℕ:=⌊M/w⌋₊+1
lemma vE(M w:ℝ):1≤ iq M w:=si 1 _
lemma yK{M w:ℝ}(hM:0≤M)(hw:0<w)(a:ℕ):M<(a:ℝ)*w↔iq M w≤a:=by rw[iq,Nat.add_one_le_iff,Nat.floor_lt (by positivity),kp hw]
lemma y3(M w:ℝ):M/w<(iq M w:ℝ):=by have:=Ϛ (M/w);simpa[iq]using this
lemma y2{M w:ℝ}(hM:0≤M)(hw:0<w):((iq M w:ℕ):ℝ)≤M/w+1:=by have _:=hM;have _:=hw;have:=aN (show(0:ℝ)≤M/w by positivity);simp only[iq,fH,iv];linarith
def slice(M θ:ℝ):Ļ ℝ:={x:ℝ|M<(ç x 0:ℝ)*W θ}
lemma BU{M θ:ℝ}(hM:0≤M)(hw:0<W θ):slice M θ={x:ℝ|iq M (W θ)≤ç x 0}:=by ext x;simp only[slice,Č];exact yK hM hw _
lemma u4{M θ:ℝ}(hM:0≤M)(hw:0<W θ):(A0.Ï (slice M θ)).toReal=Å (1+1/(iq M (W θ):ℝ))/Å 2:=by rw[BU hM hw];exact E5.dY (vE _ _)
lemma nj{x:ℝ}(hx:0<x):Å (1+x)≤x:=by have:=aE (show(0:ℝ)<1+x by linarith);linarith
lemma wn{x:ℝ}(hx:0<x):x/(1+x)≤Å (1+x):=by
 have h1:(0:ℝ)<1+x:=by linarith
 have:=aE (show(0:ℝ)<(1+x)⁻¹by positivity);rw[Kh]at this;have h2:(1+x)⁻¹-1=-(x/(1+x)):=by field_simp;ring
 rw[h2]at this;linarith
lemma tU{M θ:ℝ}(hM:0<M)(OA:0<W θ):(W θ-1/(32*M))/Å 2≤M*(A0.Ï (slice M θ)).toReal∧M*(A0.Ï (slice M θ)).toReal≤W θ/Å 2:=by
 have Vs:W θ≤1/8:=lC θ;have jw:0<Å 2:=Β (by norm_num);set w:ℝ:=W θ with KI;set K:ℝ:=((iq M w:ℕ):ℝ)with hK;have MI:M/w<K:=y3 M w;have UD:K≤M/w+1:=y2 hM.le OA;have Ax:0<K:=ϻ (by positivity) MI;have gf:=u4 (M:=M) (θ:=θ) hM.le OA;rw[←KI,←hK]at gf;rw[gf];have lr:0<1/K:=by positivity
 constructor
 ·have jv:(1/K)/(1+1/K)≤Å (1+1/K):=wn lr;have Ez:(1/K)/(1+1/K)=1/(K+1):=by field_simp
  rw[Ez]at jv;have J5:K+1≤M/w+2:=by linarith
  have Ur:(0:ℝ)<M+2*w:=by linarith
  have ŷ:M/w+2=(M+2*w)/w:=by field_simp
  rw[ŷ]at J5;have ū:M*w/(M+2*w)≤M/(K+1):=by
   have h:=jF hM.le (by linarith:(0:ℝ)<K+1) J5;have he:M/((M+2*w)/w)=M*w/(M+2*w):=by rw[div_div_eq_mul_div]
   rwa[he]at h
  have iL:w-1/(32*M)≤M*w/(M+2*w):=by
   rw[Ů Ur];have e:(w-1/(32*M))*(M+2*w)=w*M+2*w^2-(1/32+w/(16*M)):=by field_simp;ring
   rw[e];have h1:2*w^2≤1/32:=by nlinarith
   have h2:(0:ℝ)≤w/(16*M):=by positivity
   linarith
  rw[l6,bH jw];calc w-1/(32*M)≤M*w/(M+2*w):=iL
  _≤M/(K+1):=ū
  _=M*(1/(K+1)):=by ring
  _≤M*Å (1+1/K):=Ä jv hM.le
 ·have za:Å (1+1/K)≤1/K:=nj lr;have MH:1/K≤w/M:=by rw[ŝ Ax hM];have:=(kp OA).mp MI;linarith
  rw[l6,bH jw];calc M*Å (1+1/K)≤M*(1/K):=Ä za hM.le
  _≤M*(w/M):=Ä MH hM.le
  _=w:=by field_simp
def a2(M:ℝ):ℝ:=∫x,(∫θ in Á (0:ℝ) 1,(if M<(ç x 0:ℝ)*W θ then(1:ℝ)else 0))∂A0.Ï
lemma mf(M θ:ℝ):Í (slice M θ):=by have h:á fun x:ℝ=>(ç x 0:ℝ)*W θ:=(f7 0).mul_const _;exact Ϟ Ö h
lemma sm(M:ℝ):á fun p:ℝ×ℝ=>(if M<(ç p.1 0:ℝ)*W p.2 then(1:ℝ)else 0):=by have h:á fun p:ℝ×ℝ=>(ç p.1 0:ℝ)*W p.2:=((f7 0).comp vf).mul (eH.comp measurable_snd);exact(Ö.ite (Ϟ Ö h) Ö)
lemma mi(M:ℝ):ö (fun p:ℝ×ℝ=>(if M<(ç p.1 0:ℝ)*W p.2 then(1:ℝ)else 0)) (A0.Ï.prod (volume.restrict (Á (0:ℝ) 1))):=by
 haveI:o9 (volume.restrict (Á (0:ℝ) 1)):=by constructor;rw[ϝ,û];exact kG
 refine Ū (Ł (1:ℝ)) (sm M).aestronglyMeasurable (Ê fun p=>?_);rw[ß];split_ifs<;>norm_num
lemma r0(M θ:ℝ):(fun x:ℝ=>(if M<(ç x 0:ℝ)*W θ then(1:ℝ)else 0))=Æ (slice M θ) (fun _=>(1:ℝ)):=by
 funext x;by_cases hx:M<(ç x 0:ℝ)*W θ;·rw[ϋ hx,Ñ (show x∈slice M θ from hx)]
 ·rw[ϙ hx,Ì (show x∉slice M θ from hx)]
lemma vH(M:ℝ):a2 M=∫θ in Á (0:ℝ) 1,(A0.Ï (slice M θ)).toReal:=by rw[a2,integral_integral_swap (mi M)];refine Ζ ó fun θ _=>?_;rw[r0 M θ,ku (1:ℝ) (mf M θ)];simp[Measure.real]
lemma rW(M:ℝ):é (fun θ:ℝ=>(A0.Ï (slice M θ)).toReal) (Á (0:ℝ) 1):=by have h:=(mi M).integral_prod_right;refine h.congr (Ê fun θ=>?_);show(∫x,(if M<(ç x 0:ℝ)*W θ then(1:ℝ)else 0)∂A0.Ï)=_;rw[r0 M θ,ku (1:ℝ) (mf M θ)];simp[Measure.real]
lemma rV:(∫θ in Á (0:ℝ) 1,W θ)=1/12:=by have h:=C9.vJ;rw[ϐ (by norm_num:(0:ℝ)≤1)]at h;rwa[bh]at h
lemma pV{θ:ℝ}(sw:θ∈Á (0:ℝ) 1):0<W θ:=by rw[A8.vV ⟨sw.1.le,sw.2⟩];have:=sw.1;have:=sw.2;nlinarith
lemma wr:é W (Á (0:ℝ) 1):=by refine ę (M:=1/8) (by simp[û]) eH.aestronglyMeasurable (Ê fun θ=>?_);rw[ß,è (sd θ)];exact lC θ
lemma mg{M:ℝ}(hM:0<M):(1/12-1/(32*M))/Å 2≤M*a2 M∧M*a2 M≤(1/12)/Å 2:=by
 have jw:0<Å 2:=Β (by norm_num);have EX:(∫V1 in Á (0:ℝ) 1,(1:ℝ))=1:=by rw[č];simp
 have Je:∀c:ℝ,é (fun _:ℝ=>c) (Á (0:ℝ) 1):=fun c=>by refine ę (M:=|c|) (by simp[û]) Ö.aestronglyMeasurable (Ê fun _=>?_);rw[ß]
 have R7:=rW M;have Qg:=wr;have Qb:é (fun θ:ℝ=>W θ/Å 2) (Á (0:ℝ) 1):=Qg.div_const _;have ML:é (fun θ:ℝ=>(W θ-1/(32*M))/Å 2) (Á (0:ℝ) 1):=(Qg.sub (Je (1/(32*M)))).div_const _;have MT:M*a2 M=∫θ in Á (0:ℝ) 1,M*(A0.Ï (slice M θ)).toReal:=by rw[vH,Î]
 have HK:(∫θ in Á (0:ℝ) 1,W θ/Å 2)=(1/12)/Å 2:=by rw[Ρ,rV]
 have Fs:(∫θ in Á (0:ℝ) 1,(W θ-1/(32*M))/Å 2)=(1/12-1/(32*M))/Å 2:=by rw[Ρ,ø Qg (Je (1/(32*M))),rV,č];simp
 constructor;·rw[MT,←Fs];refine ϒ ML (R7.const_mul M) ó fun θ sw=>?_;exact(tU hM (pV sw)).1
 ·rw[MT,←HK];refine ϒ (R7.const_mul M) Qb ó fun θ sw=>?_;exact(tU hM (pV sw)).2
lemma rB:Ç (fun M:ℝ=>M*a2 M) ì (𝓝 (1/(12*Å 2))):=by
 have gf:(1/12:ℝ)/Å 2=1/(12*Å 2):=by rw[nL]
 rw[←gf];have h1:Ç (fun M:ℝ=>(1:ℝ)/(32*M)) ì (𝓝 0):=Kp (ŕ (by norm_num:(0:ℝ)<32) JN) 1;have jv:Ç (fun M:ℝ=>(1/12-1/(32*M))/Å 2) ì (𝓝 ((1/12:ℝ)/Å 2)):=by have h2:=((ķ (x:=(1/12:ℝ)) (f:=ì (α:=ℝ))).sub h1).div_const (Å 2);simpa using h2
 refine go jv ķ ?_ ?_;·filter_upwards[Ho (0:ℝ)]with M hM;exact(mg hM).1
 ·filter_upwards[Ho (0:ℝ)]with M hM;exact(mg hM).2
lemma x5{x:ℝ}(hx:0<x):x^(-2:ℝ)=(x^2)⁻¹:=by rw[show(-2:ℝ)=-((2:ℕ):ℝ)by norm_num,jf hx.le,Α]
lemma i7{x:ℝ}(hx:0<x):Ã x=(1/(2*Ú^2))*x^(-2:ℝ):=by rw[Ã,x5 hx];field_simp
lemma jr{u:ℝ}(hu:0<u):é Ã (x1 u):=by have h:é (fun x:ℝ=>(1/(2*Ú^2))*x^(-2:ℝ)) (x1 u):=(integrableOn_Ioi_rpow_of_lt (by norm_num) hu).const_mul _;refine h.congr_fun (fun x hx=>?_) et;exact(i7 (eu hu hx)).symm
lemma jo{u:ℝ}(hu:0<u):(∫x in x1 u,Ã x)=1/(2*Ú^2*u):=by
 have tl:(∫x in x1 u,Ã x)=∫x in x1 u,(1/(2*Ú^2))*x^(-2:ℝ):=by refine Ζ et fun x hx=>?_;exact i7 (eu hu hx)
 rw[tl,Î,integral_Ioi_rpow_of_lt (by norm_num) hu];have yO:Ú≠0:=ϫ;have Q':u≠0:=Τ hu;rw[show(-2:ℝ)+1=-1 by norm_num,show u^(-1:ℝ)=u⁻¹by rw[show(-1:ℝ)=-((1:ℕ):ℝ)by norm_num,jf hu.le,Α];norm_num];field_simp
lemma oj{u:ℝ}(hu:0<u):Ø (x1 u)=É (1/(2*Ú^2*u)):=by rw[Ø,Ĩ _ et,←af (jr hu) (Ê fun x=>by rw[Ã];positivity),jo hu]
lemma dR{u:ℝ}(hu:0<u):(Ø (x1 u)).toReal=1/(2*Ú^2*u):=by rw[oj hu,Ž (by positivity)]
lemma qS{u:ℝ}(hu:0<u):2*Ù*(Ø (x1 u)).toReal=1/(12*u*Å 2):=by rw[dR hu,Ù];have yO:Ú≠0:=ϫ;have jw:Å 2≠0:=Τ (Β (by norm_num));have Q':u≠0:=Τ hu;field_simp
lemma fK{u:ℝ}(hu:0<u):Ç (fun L:ℝ=>L*a2 (u*L)) ì (𝓝 (2*Ù*(Ø (x1 u)).toReal)):=by
 have Q':u≠0:=Τ hu;have MB:Ç (fun L:ℝ=>u*L) ì ì:=ŕ hu JN;have h:=(rB.comp MB).div_const u;have pC:(1/(12*Å 2))/u=1/(12*u*Å 2):=by rw[nL];ring_nf
 rw[qS hu,←pC];refine Tendsto.congr (fun L=>?_) h;simp only[bw];field_simp
lemma dS{u:ℝ}(hu:0<u):Ø (x1 u)≠⊤:=by rw[oj hu];exact ļ
lemma ia{u v:ℝ}(hu:0<u)(AO:u≤v):(Ø (Ą u v)).toReal=(Ø (x1 u)).toReal-(Ø (x1 v)).toReal:=by
 have hv:0<v:=Ā hu AO;have u1:x1 u=Ą u v∪x1 v:=by
  ext x;simp only[pX,jD,d6];constructor
  ·intro hx;rcases gF x v with h|h;·exact Or.inl ⟨hx,h⟩
   ·exact Or.inr h
  ·rintro(⟨hx,-⟩|hx);·exact hx
   ·exact ϻ AO hx
 have wF:vl (Ą u v) (x1 v):=by rw[pZ];rintro x⟨-,zs⟩Ov;exact absurd Ov (g2.mpr zs)
 have ŷ:Ø (x1 u)=Ø (Ą u v)+Ø (x1 v):=by
  conv_lhs=>rw[u1]
  exact Sz wF et
 have ef:Ø (Ą u v)≠⊤:=Ŝ (dS hu) (ć (fun x hx=>hx.1));rw[ŷ,iU ef (dS hv)];ring
lemma mD{u v:ℝ}(hu:0<u)(AO:u≤v):Ç (fun L:ℝ=>L*(a2 (u*L)-a2 (v*L))) ì (𝓝 (2*Ù*(Ø (Ą u v)).toReal)):=by have hv:0<v:=Ā hu AO;have h:=(fK hu).sub (fK hv);rw[ia hu AO,vr];exact h.congr fun L=>by ring
end C3
section
open scoped Real
namespace A5
def Ó(f:ℕ→ℝ→ℝ):ℝ:=∫x,(∫θ in Á (0:ℝ) 1,f (ç x 0) θ)∂A0.Ï
lemma fw(f:ℕ→ℝ→ℝ):cY (fun a θ=>((f a θ:ℝ):ℂ))=((Ó f:ℝ):ℂ):=by unfold cY Ó;rw[←ĳ];congr 1;funext x;rw[ĳ]
def c3(N ē:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ):ℕ→ℝ→ℝ:=fun a θ=>if a≤ē then A1.Μ N (A1.bW N δ (A1.gG δ (Bs a))) θ else 0
def cZ(N ē:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ):ℕ→ℝ→ℝ:=fun a θ=>if a≤ē then A1.Μ N (A1.bV N δ (A1.bM δ (Bs a))) θ else 0
def ϖ(ē:ℕ)(Bs:ℕ→Ļ ℝ):ℕ→ℝ→ℝ:=fun a θ=>if a≤ē then A1.gP (Bs a) θ else 0
lemma kJ{N ē:ℕ}{δ:ℝ}(bF:0<δ)(Bs:ℕ→Ļ ℝ)(a:ℕ)(θ:ℝ):cZ N ē δ Bs a θ≤ϖ ē Bs a θ:=by
 unfold cZ ϖ;by_cases hc:a≤ē;·simp only[ϋ hc];exact A1.kv N bF (A1.bq δ (Bs a)) (A1.j6 δ (Bs a)) (A1.cM (Bs a)) θ (fun t ht=>A1.jc (Bs a) θ ht)
 ·simp[hc]
lemma gy{N ē:ℕ}{δ:ℝ}(bF:0<δ)(Bs:ℕ→Ļ ℝ)(a:ℕ)(θ:ℝ):ϖ ē Bs a θ≤c3 N ē δ Bs a θ:=by
 unfold ϖ c3;by_cases hc:a≤ē;·simp only[ϋ hc];exact A1.kA N bF (A1.cm δ (Bs a)) (A1.mA δ (Bs a)) (A1.cM (Bs a)) (A1.k0 (Bs a)) θ (fun t ht=>A1.kw (Bs a) θ ht)
 ·simp[hc]
lemma oN(D L:ℝ)(ē N:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ)(nr:(ē:ℝ)≤L^D)(oW:(N:ℝ)≤L^D)(mP:((ē:ℝ)+1)*((2*(N:ℝ)+1)*(1+A1.ě N δ))≤L^D):qz D L (fun a θ=>((c3 N ē δ Bs a θ:ℝ):ℂ)):=by
 have ti:(fun a θ=>((c3 N ē δ Bs a θ:ℝ):ℂ))=fun a θ=>if a≤ē then A4.aU N (fun x=>((A1.bW N δ (A1.gG δ (Bs a)) x:ℝ):ℂ)) θ else 0:=by
  funext a θ;unfold c3;by_cases hc:a≤ē;·simp only[ϋ hc];rw[A1.qd]
  ·simp[hc]
 rw[ti];exact A1.uZ D L ē N δ 1 (fun a=>A1.gG δ (Bs a)) (fun a=>A1.cm δ (Bs a)) nr oW mP
lemma xu(D L:ℝ)(ē N:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ)(nr:(ē:ℝ)≤L^D)(oW:(N:ℝ)≤L^D)(mP:((ē:ℝ)+1)*((2*(N:ℝ)+1)*(1+A1.ě N δ))≤L^D):qz D L (fun a θ=>((cZ N ē δ Bs a θ:ℝ):ℂ)):=by
 have ti:(fun a θ=>((cZ N ē δ Bs a θ:ℝ):ℂ))=fun a θ=>if a≤ē then A4.aU N (fun x=>((A1.bV N δ (A1.bM δ (Bs a)) x:ℝ):ℂ)) θ else 0:=by
  funext a θ;unfold cZ;by_cases hc:a≤ē;·simp only[ϋ hc];rw[A1.qa]
  ·simp[hc]
 rw[ti];exact A1.uY D L ē N δ 1 (fun a=>A1.bM δ (Bs a)) (fun a=>A1.bq δ (Bs a)) nr oW mP
lemma fN(N ē:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ)(a:ℕ):á (c3 N ē δ Bs a):=by
 unfold c3;by_cases hc:a≤ē;·simp only[ϋ hc];exact(A1.mr (A1.cx (A1.cm δ (Bs a)) N δ) N).measurable
 ·simp only[ϙ hc];exact Ö
lemma jR(N ē:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ)(a:ℕ):á (cZ N ē δ Bs a):=by
 unfold cZ;by_cases hc:a≤ē;·simp only[ϋ hc];exact(A1.mr (A1.cw (A1.bq δ (Bs a)) N δ) N).measurable
 ·simp only[ϙ hc];exact Ö
lemma cj(ē:ℕ){Bs:ℕ→Ļ ℝ}(zd:∀a,Í (Bs a))(a:ℕ):á (ϖ ē Bs a):=by
 unfold ϖ;by_cases hc:a≤ē;·simp only[ϋ hc];exact A1.oh (zd a)
 ·simp only[ϙ hc];exact Ö
lemma is(N ē:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ)(a:ℕ)(θ:ℝ):|c3 N ē δ Bs a θ|≤1+A1.ě N δ:=by
 unfold c3;by_cases hc:a≤ē;·simp only[ϋ hc];exact A1.qO (A1.cx (A1.cm δ (Bs a)) N δ) N θ
 ·simp only[ϙ hc,fG];have:=A1.ϧ N δ;linarith
lemma k4(N ē:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ)(a:ℕ)(θ:ℝ):|cZ N ē δ Bs a θ|≤1+A1.ě N δ:=by
 unfold cZ;by_cases hc:a≤ē;·simp only[ϋ hc];exact A1.qO (A1.cw (A1.bq δ (Bs a)) N δ) N θ
 ·simp only[ϙ hc,fG];have:=A1.ϧ N δ;linarith
lemma cP(ē:ℕ)(Bs:ℕ→Ļ ℝ)(a:ℕ)(θ:ℝ):|ϖ ē Bs a θ|≤1:=by
 unfold ϖ;by_cases hc:a≤ē;·simp only[ϋ hc];rw[è (A1.cM (Bs a) θ)];exact A1.k0 (Bs a) θ
 ·simp[hc]
lemma jQ{f:ℕ→ℝ→ℝ}(hf:∀a,á (f a))(n j:ℕ):á fun α:ℝ=>f (ç α j) (Ė α n j):=by have Cz:á fun α:ℝ=>(ç α j,Ė α n j):=(gv j).prodMk (po n j);exact(measurable_from_prod_countable_right (f:=fun p:ℕ×ℝ=>f p.1 p.2) (fun a=>hf a)).comp Cz
lemma ő{f:ℕ→ℝ→ℝ}(hf:∀a,á (f a)){M:ℝ}(hb:∀a θ,|f a θ|≤M)(n j:ℕ):é (fun α:ℝ=>f (ç α j) (Ė α n j)) (Á (0:ℝ) 1):=by refine ę (M:=M) (by simp[û]) (jQ hf n j).aestronglyMeasurable (Ê fun α=>?_);rw[ß];exact hb _ _
def ņ(f:ℕ→ℝ→ℝ)(a:ℕ):ℝ:=∫θ in Á (0:ℝ) 1,f a θ
lemma ο(f:ℕ→ℝ→ℝ):Ó f=∫x,ņ f (ç x 0)∂A0.Ï:=rfl
lemma ŗ(f:ℕ→ℝ→ℝ){K:ℝ}(hK:∀a,|ņ f a|≤K):ö (fun x:ℝ=>ņ f (ç x 0)) A0.Ï:=by have hm:á fun x:ℝ=>ņ f (ç x 0):=(sJ (ņ f)).comp (gv 0);refine Ū (Ł K) hm.aestronglyMeasurable (Ê fun x=>?_);rw[ß];exact hK _
lemma pU(N ē:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ)(a:ℕ):|ņ (c3 N ē δ Bs) a|≤1+A1.ě N δ:=by
 unfold ņ;have hI:(volume:õ ℝ).real (Á (0:ℝ) 1)=1:=by simp[Measure.real,û]
 have h:=dh (C:=1+A1.ě N δ) (s:=Á (0:ℝ) 1) (dV (μ:=(volume:õ ℝ)) (a:=0) (b:=1)) (fun θ _=>by rw[ß];exact is N ē δ Bs a θ);rw[hI,ž,ß]at h;exact h
lemma pT(N ē:ℕ)(δ:ℝ)(Bs:ℕ→Ļ ℝ)(a:ℕ):|ņ (cZ N ē δ Bs) a|≤1+A1.ě N δ:=by
 unfold ņ;have hI:(volume:õ ℝ).real (Á (0:ℝ) 1)=1:=by simp[Measure.real,û]
 have h:=dh (C:=1+A1.ě N δ) (s:=Á (0:ℝ) 1) (dV (μ:=(volume:õ ℝ)) (a:=0) (b:=1)) (fun θ _=>by rw[ß];exact k4 N ē δ Bs a θ);rw[hI,ž,ß]at h;exact h
lemma eD{m:ℕ}(N ē:ℕ){δ:ℝ}(bF:0<δ)(Bs:ℕ→Ļ ℝ)(zd:∀a,A8.å m (Bs a)):Ó (c3 N ē δ Bs)-Ó (cZ N ē δ Bs)≤(4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ:=by
 set Γ:ℝ:=(4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ with Gj;have HC:0≤Γ:=by rw[Gj];have:=A1.ϧ N δ;positivity
 have gV:∀a:ℕ,ņ (c3 N ē δ Bs) a-ņ (cZ N ē δ Bs) a≤Γ:=by
  intro a;by_cases hc:a≤ē
  ·have h:=(A1.uw (zd a) bF N).2.2;have IK:ņ (c3 N ē δ Bs) a=∫θ in Á (0:ℝ) 1,A1.Μ N (A1.bW N δ (A1.gG δ (Bs a))) θ:=by unfold ņ c3;simp only[ϋ hc]
   have Po:ņ (cZ N ē δ Bs) a=∫θ in Á (0:ℝ) 1,A1.Μ N (A1.bV N δ (A1.bM δ (Bs a))) θ:=by unfold ņ cZ;simp only[ϋ hc]
   rw[IK,Po,Gj];exact h
  ·have IK:ņ (c3 N ē δ Bs) a=0:=by unfold ņ c3;simp only[ϙ hc];simp
   have Po:ņ (cZ N ē δ Bs) a=0:=by unfold ņ cZ;simp only[ϙ hc];simp
   rw[IK,Po,bZ];exact HC
 have Bf:=ŗ (c3 N ē δ Bs) (pU N ē δ Bs);have R8:=ŗ (cZ N ē δ Bs) (pT N ē δ Bs);rw[ο,ο,←ø Bf R8];calc(∫x,(ņ (c3 N ē δ Bs) (ç x 0)-ņ (cZ N ē δ Bs) (ç x 0))∂A0.Ï)≤∫_x,Γ∂A0.Ï:=aQ (Bf.sub R8) (Ł _) (fun x=>gV _)
 _=Γ:=by rw[QZ];simp
lemma h9(M:ℝ):Ó (fun a θ=>if M<(a:ℝ)*W θ then(1:ℝ)else 0)=C3.a2 M:=rfl
def ĝ(Bs:ℕ→Ļ ℝ):ℕ→ℝ→ℝ:=fun a θ=>A1.gP (Bs a) θ
lemma ca(Bs:ℕ→Ļ ℝ)(a:ℕ)(θ:ℝ):|ĝ Bs a θ|≤1:=by unfold ĝ;rw[è (A1.cM (Bs a) θ)];exact A1.k0 (Bs a) θ
lemma Ř{f:ℕ→ℝ→ℝ}{K:ℝ}(hK:∀a θ,|f a θ|≤K)(a:ℕ):|ņ f a|≤K:=by
 unfold ņ;have hI:(volume:õ ℝ).real (Á (0:ℝ) 1)=1:=by simp[Measure.real,û]
 have h:=dh (C:=K) (s:=Á (0:ℝ) 1) (dV (μ:=(volume:õ ℝ)) (a:=0) (b:=1)) (fun θ _=>by rw[ß];exact hK a θ);rw[hI,ž,ß]at h;exact h
lemma fa(ē:ℕ)(Bs:ℕ→Ļ ℝ):|Ó (ϖ ē Bs)-Ó (ĝ Bs)|≤Å (1+1/((ē:ℝ)+1))/Å 2:=by
 have FL:∀a θ,|ϖ ē Bs a θ|≤1:=cP ē Bs;have Je:=ŗ (ϖ ē Bs) (Ř FL);have DS:=ŗ (ĝ Bs) (Ř (ca Bs));set T:Ļ ℝ:={x:ℝ|ē+1≤ç x 0}with hT;have wI:Í T:=(gv 0) (fE Ö aP);have AV:(fun x:ℝ=>(if ē+1≤ç x 0 then(1:ℝ)else 0))=Æ T (fun _=>(1:ℝ)):=by
  funext x;by_cases hx:ē+1≤ç x 0;·rw[ϋ hx,Ñ (show x∈T from hx)]
  ·rw[ϙ hx,Ì (show x∉T from hx)]
 have Qh:ö (fun x:ℝ=>(if ē+1≤ç x 0 then(1:ℝ)else 0)) A0.Ï:=by rw[AV];exact(Ł (1:ℝ)).indicator wI
 have gV:∀x:ℝ,‖ņ (ϖ ē Bs) (ç x 0)-ņ (ĝ Bs) (ç x 0)‖≤(if ē+1≤ç x 0 then(1:ℝ)else 0):=by
  intro x;rw[ß];by_cases hc:ç x 0≤ē
  ·have he:ņ (ϖ ē Bs) (ç x 0)=ņ (ĝ Bs) (ç x 0):=by unfold ņ ϖ ĝ;simp only[ϋ hc]
   rw[he,ko,fG];positivity
  ·have he:ņ (ϖ ē Bs) (ç x 0)=0:=by unfold ņ ϖ;simp only[ϙ hc];simp
   rw[he,F6,jC,ϋ (Nat.succ_le_of_lt (tw.mp hc))];exact Ř (ca Bs) _
 rw[ο,ο,←ø Je DS];have aG:=dn Qh (Ê gV);refine È aG (ń ?_);rw[AV,ku (1:ℝ) wI];simp only[Κ,ž,Measure.real];have hK:=E5.dY (K:=ē+1) (si 1 ē);push_cast at hK;exact hK
lemma jT:∃C:ℝ,0<C∧∀j ē:ℕ,(volume {α:ℝ|α∈Á (0:ℝ) 1∧ē<ç α j}).toReal≤C/((ē:ℝ)+1):=by
 obtain⟨C,hC,aG⟩:=ς;refine⟨C,hC,fun j ē=>?_⟩;have gg:{α:ℝ|α∈Á (0:ℝ) 1∧ē<ç α j}={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ 1,(fun _:Ķ 1=>(ē:ℝ)+1) i≤(ç α ((fun _:Ķ 1=>j) i):ℝ)}:=by
  ext α;simp only[Č,and_congr_right_iff];intro _;constructor
  ·intro h _;have:(ē:ℝ)+1≤((ç α j:ℕ):ℝ):=by exact_mod_cast h
   simpa using this
  ·intro h;have:=h 0;beta_reduce at this;have h2:(ē:ℝ)+1≤((ç α j:ℕ):ℝ):=this;exact_mod_cast h2
 rw[gg];have h:=aG 1 (fun _=>j) (fun _=>(ē:ℝ)+1) (fun a b _=>Subsingleton.elim a b) (fun _=>by have h0:(0:ℝ)≤(ē:ℝ):=Ĕ _;linarith);refine È h (ń ?_);simp[Ų]
lemma br{h:ℝ→ℝ}{K:ℝ}(hm:á h)(hb:∀θ,|h θ|≤K):é h (Á (0:ℝ) 1):=by refine ę (M:=K) (by simp[û]) hm.aestronglyMeasurable (Ê fun θ=>?_);rw[ß];exact hb θ
lemma ws{f g:ℕ→ℝ→ℝ}{K:ℝ}(hf:∀a,á (f a))(hg:∀a,á (g a))(xx:∀a θ,|f a θ|≤K)(An:∀a θ,|g a θ|≤K)(kc:∀a θ,f a θ≤g a θ)(a:ℕ):ņ f a≤ņ g a:=by unfold ņ;exact ϒ (br (hf a) (xx a)) (br (hg a) (An a)) ó (fun θ _=>kc a θ)
lemma b8{f g:ℕ→ℝ→ℝ}{K:ℝ}(hf:∀a,á (f a))(hg:∀a,á (g a))(xx:∀a θ,|f a θ|≤K)(An:∀a θ,|g a θ|≤K)(kc:∀a θ,f a θ≤g a θ):Ó f≤Ó g:=by rw[ο,ο];exact aQ (ŗ f (Ř xx)) (ŗ g (Ř An)) (fun x=>ws hf hg xx An kc _)
lemma nh{Bs:ℕ→Ļ ℝ}(zd:∀a,Í (Bs a))(a:ℕ):á (ĝ Bs a):=A1.oh (zd a)
lemma c8(ē:ℕ){Bs:ℕ→Ļ ℝ}(zd:∀a,Í (Bs a))(n j:ℕ):|(∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j))-∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j)|≤(volume {α:ℝ|α∈Á (0:ℝ) 1∧ē<ç α j}).toReal:=by
 classical
  have Je:é (fun α:ℝ=>ϖ ē Bs (ç α j) (Ė α n j)) (Á (0:ℝ) 1):=ő (cj ē zd) (cP ē Bs) n j;have DS:é (fun α:ℝ=>ĝ Bs (ç α j) (Ė α n j)) (Á (0:ℝ) 1):=ő (nh zd) (ca Bs) n j;set S:Ļ ℝ:={α:ℝ|ē<ç α j}with hS;have DE:Í S:=(gv j) (Ϟ Ö aP);have yg:á fun α:ℝ=>S.indicator (fun _=>(1:ℝ)) α:=(Ö.indicator DE);have UI:é (fun α:ℝ=>S.indicator (fun _=>(1:ℝ)) α) (Á (0:ℝ) 1):=br (K:=1) yg (fun θ=>by rw[Ϫ];split_ifs<;>simp);have gV:∀α:ℝ,‖ϖ ē Bs (ç α j) (Ė α n j)-ĝ Bs (ç α j) (Ė α n j)‖≤S.indicator (fun _=>(1:ℝ)) α:=by
   intro α;rw[ß];by_cases hc:ç α j≤ē
   ·have he:ϖ ē Bs (ç α j) (Ė α n j)=ĝ Bs (ç α j) (Ė α n j):=by unfold ϖ ĝ;simp only[ϋ hc]
    rw[he,ko,fG];rw[Ϫ];split_ifs<;>simp
   ·have aM:α∈S:=tw.mp hc;have he:ϖ ē Bs (ç α j) (Ė α n j)=0:=by unfold ϖ;simp only[ϙ hc]
    rw[he,F6,jC,Ñ aM];exact ca Bs _ _
  have ū:|(∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j))-∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j)|≤∫α in Á (0:ℝ) 1,S.indicator (fun _=>(1:ℝ)) α:=by rw[←ø Je DS,←ß];refine(cr _).trans ?_;exact ϒ ((Je.sub DS).norm) UI ó (fun α _=>gV α)
  refine ū.trans (ń ?_);rw[Ľ DE,č,Κ,ž];have gg:Á (0:ℝ) 1∩S={α:ℝ|α∈Á (0:ℝ) 1∧ē<ç α j}:=by ext α;simp only[į,Č,hS]
  rw[gg];rfl
def eE(L:ℝ):ℝ:=1/L^2
def lc(L:ℝ):ℕ:=⌈L^6⌉₊
def m7(L:ℝ):ℕ:=⌈L^2⌉₊
lemma uP{L:ℝ}(EB:(4:ℝ)≤L):0<eE L∧L^2≤(m7 L:ℝ)∧A1.ě (lc L) (eE L)≤1/(4*L^2)∧(m7 L:ℝ)≤L^(11:ℝ)∧(lc L:ℝ)≤L^(11:ℝ)∧((m7 L:ℝ)+1)*((2*(lc L:ℝ)+1)*(1+A1.ě (lc L) (eE L)))≤L^(11:ℝ):=by
 have ja:(0:ℝ)<L:=by linarith
 have EC:(1:ℝ)≤L:=by linarith
 have ye:(0:ℝ)<L^2:=by positivity
 have I_:(0:ℝ)<L^4:=by positivity
 have DK:(0:ℝ)<L^6:=by positivity
 set δ:ℝ:=eE L with lY;set N:ℕ:=lc L with xX;set ē:ℕ:=m7 L with ul;have lX:0<δ:=by rw[lY,eE];positivity
 have BZ:δ^2=1/L^4:=by rw[lY,eE];field_simp
 have FO:L^6≤(N:ℝ):=by rw[xX,lc];exact bR _
 have I9:(N:ℝ)<L^6+1:=by rw[xX,lc];exact Ϭ DK.le
 have Bl:L^2≤(ē:ℝ):=by rw[ul,m7];exact bR _
 have Ju:(ē:ℝ)<L^2+1:=by rw[ul,m7];exact Ϭ ye.le
 have zA:0≤A1.ě N δ:=A1.ϧ N δ;have ls:A1.ě N δ≤1/(4*L^2):=by
  unfold A1.ě;rw[BZ];refine cA (by positivity) ?_;have r1:4*((N:ℝ)+1)*(1/L^4)=4*((N:ℝ)+1)/L^4:=by ring
  rw[r1,Ů I_];nlinarith[FO]
 have xS:A1.ě N δ≤1:=by refine ls.trans ?_;rw[kV (by positivity)];nlinarith
 have t8:L^(11:ℝ)=L^(11:ℕ):=by rw[show(11:ℝ)=((11:ℕ):ℝ)by norm_num,Α]
 have Sm:(ē:ℝ)+1≤L^3:=by nlinarith[Ju,EB]
 have R0:(2*(N:ℝ)+1)≤L^7:=by nlinarith[I9,EB,DK]
 refine⟨lX,Bl,ls,?_,?_,?_⟩;·rw[t8];exact(by linarith[Sm]:(ē:ℝ)≤L^3).trans (dg EC (by norm_num))
 ·rw[t8];exact(by linarith[R0]:(N:ℝ)≤L^7).trans (dg EC (by norm_num))
 ·rw[t8];have ww:(1+A1.ě N δ)≤L:=by linarith
  have oU:(2*(N:ℝ)+1)*(1+A1.ě N δ)≤L^7*L:=Ϙ R0 ww (by linarith) (by positivity);have fk:((ē:ℝ)+1)*((2*(N:ℝ)+1)*(1+A1.ě N δ))≤L^3*(L^7*L):=Ϙ Sm oU (by positivity) (by positivity);refine fk.trans (ń ?_);ring
lemma t6{S:Ļ ℝ}(hS:Í S):Ø ((fun x:ℝ=>-x)⁻¹' S)=Ø S:=by
 have LP:∀x:ℝ,Ã (-x)=Ã x:=by intro x;unfold Ã;ring_nf
 unfold Ø;rw[Ĩ _ (hS.preimage measurable_neg),Ĩ _ hS,←vZ (hS.preimage measurable_neg),←vZ hS];rw[←lintegral_neg_eq_self (μ:=(volume:õ ℝ))];congr 1;funext x;by_cases hx:x∈S;·rw[Ñ (show-x∈(fun y:ℝ=>-y)⁻¹' S by simpa using hx),Ñ hx,LP]
 ·rw[Ì (show-x∉(fun y:ℝ=>-y)⁻¹' S by simpa using hx),Ì hx]
def cD(L ε R:ℝ)(a:ℕ):Ļ ℝ:={θ:ℝ|θ∈x2 (0:ℝ) 1∧(a:ℝ)*W θ∈Ą (ε*L) (R*L)}
lemma vz(L ε R:ℝ)(a:ℕ):cD L ε R a=x2 (0:ℝ) 1∩(fun θ:ℝ=>(a:ℝ)*W θ)⁻¹'(Ą (ε*L) (R*L)):=rfl
lemma bp(L ε R:ℝ)(a:ℕ):Í (cD L ε R a):=by rw[vz];exact l8.inter ((Ö.mul eH) Ε)
lemma az(L ε R:ℝ)(a:ℕ):A8.å 2 (cD L ε R a):=by have h:=A8.d' (A8.eK (Ni:(Ą (ε*L) (R*L)).OrdConnected)) ((a:ℝ));rw[show 2*1=2 from rfl]at h;exact h
lemma w1(θ:ℝ):W (ar θ)=W θ:=by unfold W;rw[Hn]
lemma pn(L ε R:ℝ)(a:ℕ)(θ:ℝ):θ∈A1.ϸ (cD L ε R a)↔(ε*L<(a:ℝ)*W θ∧(a:ℝ)*W θ≤R*L):=by unfold A1.ϸ cD;simp only[υ,Č,xf,d6,w1];exact⟨fun h=>h.2,fun h=>⟨⟨cc θ,ce θ⟩,h⟩⟩
lemma sl{f g:ℕ→ℝ→ℝ}{K:ℝ}(hf:∀a,á (f a))(hg:∀a,á (g a))(xx:∀a θ,|f a θ|≤K)(An:∀a θ,|g a θ|≤K):Ó (fun a θ=>f a θ-g a θ)=Ó f-Ó g:=by
 have wC:∀x:ℝ,(∫θ in Á (0:ℝ) 1,(f (ç x 0) θ-g (ç x 0) θ))=ņ f (ç x 0)-ņ g (ç x 0):=by intro x;exact ø (br (hf _) (xx _)) (br (hg _) (An _))
 show(∫x,(∫θ in Á (0:ℝ) 1,(f (ç x 0) θ-g (ç x 0) θ))∂A0.Ï)=_;rw[Ĺ (Ê wC),ο,ο];exact ø (ŗ f (Ř xx)) (ŗ g (Ř An))
lemma gJ(M:ℝ)(a:ℕ):á (fun θ:ℝ=>if M<(a:ℝ)*W θ then(1:ℝ)else 0):=Ö.ite (Ϟ Ö (Ö.mul eH)) Ö
lemma kE(M:ℝ)(a:ℕ)(θ:ℝ):|(if M<(a:ℝ)*W θ then(1:ℝ)else 0)|≤1:=by split_ifs<;>simp
end A5
end
namespace C4
open A5
lemma ao(a b:ℕ→ℝ){K:ℝ}(hK:1≤K)(ha:∀i,|a i|≤K)(hb:∀i,|b i|≤K)(r:ℕ):|∏i∈À r,a i-∏i∈À r,b i|≤K^r*∑i∈À r,|a i-b i|:=by
 have DP:(0:ℝ)≤K:=È b7 hK;have Te:∀s:â ℕ,|∏i∈s,a i|≤K^s.card:=by
  intro s;rw[v'];calc∏i∈s,|a i|≤∏_i∈s,K:=aR (fun i _=>ċ _) (fun i _=>ha i)
  _=K^s.card:=by rw[Į]
 have Td:∀s:â ℕ,|∏i∈s,b i|≤K^s.card:=by
  intro s;rw[v'];calc∏i∈s,|b i|≤∏_i∈s,K:=aR (fun i _=>ċ _) (fun i _=>hb i)
  _=K^s.card:=by rw[Į]
 induction r with
 |zero=>simp
 |succ r ih=>
  rw[bC,bC,rv];have Ez:(∏i∈À r,a i)*a r-(∏i∈À r,b i)*b r=(∏i∈À r,a i)*(a r-b r)+((∏i∈À r,a i)-∏i∈À r,b i)*b r:=by ring
  rw[Ez];have h1:|(∏i∈À r,a i)*(a r-b r)|≤K^r*|a r-b r|:=by rw[ſ];exact Ð (by simpa[Ĉ]using Te (À r)) (ċ _)
  have h2:|((∏i∈À r,a i)-∏i∈À r,b i)*b r|≤(K^r*∑i∈À r,|a i-b i|)*K:=by rw[ſ];exact Ϙ ih (hb r) (ċ _) (by positivity)
  have Rd:(0:ℝ)≤∑i∈À r,|a i-b i|:=ŭ fun i _=>ċ _;have UB:K^r≤K^(r+1):=by
   calc K^r=K^r*1:=by ring
   _≤K^r*K:=by exact Ä hK (by positivity)
   _=K^(r+1):=by ring
  calc|(∏i∈À r,a i)*(a r-b r)+((∏i∈À r,a i)-∏i∈À r,b i)*b r|≤|(∏i∈À r,a i)*(a r-b r)|+|((∏i∈À r,a i)-∏i∈À r,b i)*b r|:=iQ _ _
  _≤K^r*|a r-b r|+(K^r*∑i∈À r,|a i-b i|)*K:=by linarith
  _≤K^(r+1)*|a r-b r|+K^(r+1)*∑i∈À r,|a i-b i|:=by
   have e1:K^r*|a r-b r|≤K^(r+1)*|a r-b r|:=Ð UB (ċ _);have e2:(K^r*∑i∈À r,|a i-b i|)*K=K^(r+1)*∑i∈À r,|a i-b i|:=by ring
   linarith[e2]
  _=K^(r+1)*((∑i∈À r,|a i-b i|)+|a r-b r|):=by ring
lemma ez{f:ℕ→ℕ→ℝ→ℝ}{K:ℝ}(V2:0≤K)(JZ:∀Ô a,á (f Ô a))(xx:∀Ô a θ,|f Ô a θ|≤K)(n r:ℕ)(j:ℕ→ℕ):é (fun α:ℝ=>∏Ô∈À r,f Ô (ç α (j Ô)) (Ė α n (j Ô))) (Á (0:ℝ) 1):=by
 refine ę (M:=K^r) (by simp[û]) ((e8 _ fun Ô _=>jQ (JZ Ô) n (j Ô)).aestronglyMeasurable) (Ê fun α=>?_);rw[ß,v'];calc∏Ô∈À r,|f Ô (ç α (j Ô)) (Ė α n (j Ô))|≤∏Eb∈À r,K:=aR (fun Ô _=>ċ _) (fun Ô _=>xx _ _ _)
 _=K^r:=by rw[Į,Ĉ]
lemma eA{f g:ℕ→ℕ→ℝ→ℝ}{K:ℝ}(hK:1≤K)(JZ:∀Ô a,á (f Ô a))(NH:∀Ô a,á (g Ô a))(xx:∀Ô a θ,|f Ô a θ|≤K)(An:∀Ô a θ,|g Ô a θ|≤K)(n r:ℕ)(j:ℕ→ℕ):|(∫α in Á (0:ℝ) 1,∏Ô∈À r,f Ô (ç α (j Ô)) (Ė α n (j Ô)))-∫α in Á (0:ℝ) 1,∏Ô∈À r,g Ô (ç α (j Ô)) (Ė α n (j Ô))|≤K^r*∑Ô∈À r,∫α in Á (0:ℝ) 1,|f Ô (ç α (j Ô)) (Ė α n (j Ô))-g Ô (ç α (j Ô)) (Ė α n (j Ô))|:=by
 have DP:(0:ℝ)≤K:=È b7 hK;have DS:=ez DP JZ xx n r j;have NR:=ez DP NH An n r j;have GZ:∀Ô:ℕ,é (fun α:ℝ=>|f Ô (ç α (j Ô)) (Ė α n (j Ô))-g Ô (ç α (j Ô)) (Ė α n (j Ô))|) (Á (0:ℝ) 1):=by intro Ô;have h1:é (fun α:ℝ=>f Ô (ç α (j Ô)) (Ė α n (j Ô))) (Á (0:ℝ) 1):=ő (JZ Ô) (xx Ô) n (j Ô);have h2:é (fun α:ℝ=>g Ô (ç α (j Ô)) (Ė α n (j Ô))) (Á (0:ℝ) 1):=ő (NH Ô) (An Ô) n (j Ô);exact(h1.sub h2).abs
 have ln:é (fun α:ℝ=>K^r*∑Ô∈À r,|f Ô (ç α (j Ô)) (Ė α n (j Ô))-g Ô (ç α (j Ô)) (Ė α n (j Ô))|) (Á (0:ℝ) 1):=(ϰ _ (fun Ô _=>GZ Ô)).const_mul _;have gV:∀α:ℝ,|(∏Ô∈À r,f Ô (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À r,g Ô (ç α (j Ô)) (Ė α n (j Ô))|≤K^r*∑Ô∈À r,|f Ô (ç α (j Ô)) (Ė α n (j Ô))-g Ô (ç α (j Ô)) (Ė α n (j Ô))|:=fun α=>ao (fun i=>f i (ç α (j i)) (Ė α n (j i))) (fun i=>g i (ç α (j i)) (Ė α n (j i))) hK (fun i=>xx _ _ _) (fun i=>An _ _ _) r;rw[←ø DS NR];refine È (o8) ?_;refine È (aQ ((DS.sub NR).abs) ln gV) (ń ?_);rw[Î,ī _ (fun Ô _=>GZ Ô)]
lemma aJ{f:ℕ→ℝ→ℝ}{K:ℝ}(hK:∀a θ,|f a θ|≤K):|Ó f|≤K:=by
 have DP:(0:ℝ)≤K:=È (ċ _) (hK 0 0);rw[ο];have EA:∀x:ℝ,‖ņ f (ç x 0)‖≤K:=fun x=>by rw[ß];exact Ř hK _
 have h:=bK (μ:=A0.Ï) (C:=K) (f:=fun x:ℝ=>ņ f (ç x 0)) (Ê EA);rw[ß]at h;have r2:(A0.Ï:õ ℝ).real o5=1:=by simp[Measure.real,measure_univ]
 calc|∫x,ņ f (ç x 0)∂A0.Ï|≤K*(A0.Ï:õ ℝ).real o5:=h
 _=K:=by rw[r2,ž]
def a_(s:ℕ)(L:ℝ):ℝ:=1/L^s
def aF(s:ℕ)(L:ℝ):ℕ:=⌈L^(3*s)⌉₊
def gu(s:ℕ)(L:ℝ):ℕ:=⌈L^s⌉₊
lemma tV(s:ℕ)(hs:1≤ s){L:ℝ}(EB:(4:ℝ)≤L):0<a_ s L∧L^s≤(gu s L:ℝ)∧A1.ě (aF s L) (a_ s L)≤1/(4*L^s)∧(gu s L:ℝ)≤L^(((4*s+3:ℕ):ℝ))∧(aF s L:ℝ)≤L^(((4*s+3:ℕ):ℝ))∧((gu s L:ℝ)+1)*((2*(aF s L:ℝ)+1)*(1+A1.ě (aF s L) (a_ s L)))≤L^(((4*s+3:ℕ):ℝ)):=by
 have ja:(0:ℝ)<L:=by linarith
 have EC:(1:ℝ)≤L:=by linarith
 have NQ:(1:ℝ)≤L^s:=Bp EC;have yd:(0:ℝ)<L^s:=by positivity
 have MF:(1:ℝ)≤L^(3*s):=Bp EC;have Av:(0:ℝ)<L^(3*s):=by positivity
 have hd:a_ s L=1/L^s:=rfl;have lX:(0:ℝ)<a_ s L:=by rw[hd];positivity
 have BZ:(a_ s L)^2=1/L^(2*s):=by rw[hd,zf,pW,←pow_mul,sI s 2]
 have FO:L^(3*s)≤(aF s L:ℝ):=bR _;have I9:(aF s L:ℝ)<L^(3*s)+1:=Ϭ Av.le;have Bl:L^s≤(gu s L:ℝ):=bR _;have Ju:(gu s L:ℝ)<L^s+1:=Ϭ yd.le;have ls:A1.ě (aF s L) (a_ s L)≤1/(4*L^s):=by
  unfold A1.ě;rw[BZ];refine cA (by positivity) ?_;have r1:4*((aF s L:ℝ)+1)*(1/L^(2*s))=4*((aF s L:ℝ)+1)/L^(2*s):=by ring
  rw[r1,Ů (by positivity)];have ŷ:L^(3*s)=L^s*L^(2*s):=by rw[←ze];ring_nf
  nlinarith only[FO,ŷ,yd,Av]
 have zA:(0:ℝ)≤A1.ě (aF s L) (a_ s L):=A1.ϧ _ _;have xS:A1.ě (aF s L) (a_ s L)≤1:=by refine ls.trans ?_;rw[kV (by positivity)];nlinarith only[NQ]
 have t8:L^(((4*s+3:ℕ):ℝ))=L^(4*s+3):=Α L _;have G9:(gu s L:ℝ)+1≤L^(s+1):=by have ū:L^(s+1)=L^s*L:=fC L s;nlinarith only[Ju,NQ,ū,EB]
 have NP:2*(aF s L:ℝ)+1≤L^(3*s+1):=by
  have ū:L^(3*s+1)=L^(3*s)*L:=fC L (3*s);have U3:(4:ℝ)^(3*s)≤L^(3*s):=Ĭ (by norm_num) EB _;have U4:(4:ℝ)≤(4:ℝ)^(3*s):=by
   calc(4:ℝ)=(4:ℝ)^(1:ℕ):=by norm_num
   _≤(4:ℝ)^(3*s):=dg (by norm_num) (by omega)
  nlinarith only[I9,ū,U3,U4,EB,MF]
 refine⟨lX,Bl,ls,?_,?_,?_⟩;·rw[t8];refine È (by linarith[G9]:(gu s L:ℝ)≤L^(s+1)) ?_;exact dg EC (by omega)
 ·rw[t8];refine È (by linarith only[NP,MF,FO]:(aF s L:ℝ)≤L^(3*s+1)) ?_;exact dg EC (by omega)
 ·rw[t8];have mO:1+A1.ě (aF s L) (a_ s L)≤L:=by linarith
  have oU:(2*(aF s L:ℝ)+1)*(1+A1.ě (aF s L) (a_ s L))≤L^(3*s+1)*L:=Ϙ NP mO (by linarith) (by positivity);have fk:((gu s L:ℝ)+1)*((2*(aF s L:ℝ)+1)*(1+A1.ě (aF s L) (a_ s L)))≤L^(s+1)*(L^(3*s+1)*L):=Ϙ G9 oU (by positivity) (by positivity);refine fk.trans (ń ?_);rw[←fC,←ze];congr 1;omega
lemma kQ(c:ℝ):∀ᶠn:ℕ in ì,0<Â n∧1≤ä n∧c*ä n+c≤Â n:=by have yc:Ç (fun n:ℕ=>Â n) ì ì:=cT.comp aB;have hQ:Ç (fun n:ℕ=>(Â n)^(1/4:ℝ)) ì ì:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/4)).comp yc;have hH:Ç (fun n:ℕ=>ä n) ì ì:=D6.wc;filter_upwards[yc.eventually_gt_atTop 0,hH.eventually_ge_atTop 1,hQ.eventually_ge_atTop (2*|c|+2)]with n gj DU Mz;refine⟨gj,DU,?_⟩;have ŷ:Â n=ä n*(Â n)^(1/4:ℝ):=C6.sH gj;have hc:c≤|c|:=vh c;have ū:ä n*(2*|c|+2)≤ä n*(Â n)^(1/4:ℝ):=Ä Mz (by linarith only[DU]);nlinarith only[DU,hc,ċ c,ŷ,ū]
end C4
section
open scoped Real
namespace D2
open A5
lemma sk{F:ℕ→ℝ}{T:ℝ}(h:∀ε:ℝ,0<ε→∃Fl Fu:ℕ→ℝ,∃Tl Tu:ℝ,(∀n,Fl n≤F n)∧(∀n,F n≤Fu n)∧Ç Fl ì (𝓝 Tl)∧Ç Fu ì (𝓝 Tu)∧Tl≤T∧T≤Tu∧Tu-Tl≤ε):Ç F ì (𝓝 T):=by rw[dM];intro ε ś;obtain⟨Fl,Fu,Tl,Tu,Sb,UN,RS,RR,Ue,PP,AY⟩:=h (ε/3) (by linarith);rw[dM]at RS RR;obtain⟨N₁,uh⟩:=RS (ε/3) (by linarith);obtain⟨N₂,wJ⟩:=RR (ε/3) (by linarith);refine⟨max N₁ N₂,fun n hn=>?_⟩;have h1:=uh n (È (Ş _ _) hn);have h2:=wJ n (È (Ũ _ _) hn);rw[ci,JE]at h1 h2;rw[ci,JE];exact⟨by linarith only[Sb n,ś,PP,AY,h1,Sb],by linarith[UN n]⟩
def d_(L:ℝ)(C:Ļ ℝ):ℕ→ℝ→ℝ:=fun a θ=>C.indicator (fun _=>(1:ℝ)) ((a:ℝ)*W θ/L)
def Ν(L:ℝ)(C:Ļ ℝ):ℝ:=Ó (d_ L C)
open scoped Classical in lemma aV(L:ℝ)(C:Ļ ℝ)(a:ℕ)(θ:ℝ):d_ L C a θ=if(a:ℝ)*W θ/L∈C then(1:ℝ)else 0:=Ϫ _ _ _
lemma bA{C:Ļ ℝ}(hC:Í C)(L:ℝ)(a:ℕ):á (d_ L C a):=(Ö.indicator hC).comp ((Ö.mul eH).div_const L)
lemma ds(L:ℝ)(C:Ļ ℝ)(a:ℕ)(θ:ℝ):|d_ L C a θ|≤1:=by rw[aV];split_ifs<;>simp
lemma xt{C D:Ļ ℝ}(h:C⊆D)(L:ℝ)(a:ℕ)(θ:ℝ):d_ L C a θ≤d_ L D a θ:=by
 rw[aV,aV];split_ifs with h1 h2;·exact nC
 ·exact absurd (h h1) h2
 ·norm_num
 ·exact nC
lemma mc{f g:ℕ→ℝ→ℝ}{K:ℝ}(hf:∀a,á (f a))(hg:∀a,á (g a))(xx:∀a θ,|f a θ|≤K)(An:∀a θ,|g a θ|≤K):Ó (fun a θ=>f a θ+g a θ)=Ó f+Ó g:=by have wC:∀x:ℝ,(∫θ in Á (0:ℝ) 1,(f (ç x 0) θ+g (ç x 0) θ))=ņ f (ç x 0)+ņ g (ç x 0):=fun x=>ϡ (br (hf _) (xx _)) (br (hg _) (An _));show(∫x,(∫θ in Á (0:ℝ) 1,(f (ç x 0) θ+g (ç x 0) θ))∂A0.Ï)=_;rw[Ĺ (Ê wC),ο,ο];exact ϡ (ŗ f (Ř xx)) (ŗ g (Ř An))
lemma oI(L:ℝ){C D:Ļ ℝ}(hC:Í C)(hD:Í D):Ν L (C∪D)+Ν L (C∩D)=Ν L C+Ν L D:=by
 have gV:(fun a θ=>d_ L (C∪D) a θ+d_ L (C∩D) a θ)=fun a θ=>d_ L C a θ+d_ L D a θ:=by funext a θ;rw[aV,aV,aV,aV];by_cases h1:(a:ℝ)*W θ/L∈C<;>by_cases h2:(a:ℝ)*W θ/L∈D<;>simp[h1,h2]
 have Mg:=mc (K:=1) (bA (hC.union hD) L) (bA (hC.inter hD) L) (ds L (C∪D)) (ds L (C∩D));have Mf:=mc (K:=1) (bA hC L) (bA hD L) (ds L C) (ds L D);rw[Ν,Ν,Ν,Ν,←Mg,←Mf,gV]
lemma sU(L:ℝ){C D:Ļ ℝ}(hC:Í C)(hD:Í D)(h:C⊆D):Ν L C≤Ν L D:=b8 (K:=1) (bA hC L) (bA hD L) (ds L C) (ds L D) (xt h L)
lemma ni(L:ℝ):Ν L (∅:Ļ ℝ)=0:=by
 have h:d_ L (∅:Ļ ℝ)=fun _ _=>(0:ℝ):=by funext a θ;rw[aV];simp
 rw[Ν,h];simp[Ó]
lemma x6{L u v:ℝ}(hL:0<L)(AO:u≤v):Ν L (Ą u v)=C3.a2 (u*L)-C3.a2 (v*L):=by
 have ti:d_ L (Ą u v)=fun(a:ℕ)(θ:ℝ)=>(if u*L<(a:ℝ)*W θ then(1:ℝ)else 0)-(if v*L<(a:ℝ)*W θ then(1:ℝ)else 0):=by
  funext a θ;rw[aV];have q':(a:ℝ)*W θ/L∈Ą u v↔(u*L<(a:ℝ)*W θ∧(a:ℝ)*W θ≤v*L):=by rw[d6,gL hL,ď hL]
  by_cases h1:u*L<(a:ℝ)*W θ
  ·by_cases h2:(a:ℝ)*W θ≤v*L;·rw[ϋ (q'.mpr ⟨h1,h2⟩),ϋ h1,ϙ (g2.mpr h2)];ring
   ·rw[ϙ (fun h=>h2 (q'.mp h).2),ϋ h1,ϋ (tw.mp h2)];ring
  ·have h2:(a:ℝ)*W θ≤v*L:=È (g2.mp h1) (Ð AO hL.le);rw[ϙ (fun h=>h1 (q'.mp h).1),ϙ h1,ϙ (g2.mpr h2)];ring
 rw[Ν,ti,sl (K:=1) (gJ (u*L)) (gJ (v*L)) (kE (u*L)) (kE (v*L)),h9,h9]
lemma fL{u v:ℝ}(hu:0<u)(AO:u≤v):Ç (fun n:ℕ=>Â n*Ν (Â n) (Ą u v)) ì (𝓝 (2*Ù*(Ø (Ą u v)).toReal)):=by have h:=(C3.mD hu AO).comp A6.Ü;refine h.congr' ?_;filter_upwards[A6.Ü.eventually_gt_atTop 0]with n hn;simp only[bw];rw[x6 hn AO]
lemma Ŷ{δ:ℝ}(bF:0<δ){S:Ļ ℝ}(h:∀x∈S,δ≤x):Ø S≠⊤:=Ŝ (C3.dS (u:=δ/2) (by linarith)) (ć (fun x hx=>by have:=h x hx;exact pX.mpr (by linarith)))
lemma fP{u v:ℝ}(hu:0<u)(AO:u≤v):(Ø (Ą u v)).toReal=1/(2*Ú^2*u)-1/(2*Ú^2*v):=by rw[C3.ia hu AO,C3.dR hu,C3.dR (Ā hu AO)]
lemma hZ{m:ℕ}{C:Ļ ℝ}(h:A8.å m C):Í C:=by obtain⟨s,-,Ah,hC⟩:=h;rw[hC];exact Finset.measurableSet_biUnion _ (fun I hI=>(Ah I hI).measurableSet)
lemma gN{δ R:ℝ}(bF:0<δ){I:Ļ ℝ}(hI:I.OrdConnected)(Jb:∀x∈I,δ≤x)(UH:∀x∈I,x≤R):Ç (fun n:ℕ=>Â n*Ν (Â n) I) ì (𝓝 (2*Ù*(Ø I).toReal)):=by
 rcases Set.eq_empty_or_nonempty I with Pn|oo;·rw[Pn];simp[ni]
 have Bf:Í I:=hI.measurableSet;have PB:BddBelow I:=⟨δ,fun x hx=>Jb x hx⟩;have Mb:BddAbove I:=⟨R,fun x hx=>UH x hx⟩;have Hz:δ≤ sInf I:=le_csInf oo Jb;have ra:sInf I≤ sSup I:=csInf_le_csSup oo PB Mb;have yY:(0:ℝ)<sInf I:=Ā bF Hz;have uf:(0:ℝ)<sSup I:=Ā yY ra;have KQ:Á (sInf I) (sSup I)⊆I:=Q1 ⟨oo,hI.isPreconnected⟩ PB Mb;have Ad:I⊆mZ (sInf I) (sSup I):=subset_Icc_csInf_csSup PB Mb;have lq:(0:ℝ)<Ù:=C6.cG;have Da:Ø I≠⊤:=Ŷ bF Jb;refine sk ?_;intro ε ś;set a:ℝ:=sInf I;set b:ℝ:=sSup I;set K:ℝ:=2*Ù*((1/(2*Ú^2))*(3/δ^2))with MJ;have Ax:0<K:=by
  have h1:(0:ℝ)<2*Ù:=by linarith
  have h2:(0:ℝ)<(1/(2*Ú^2))*(3/δ^2):=by positivity
  exact nK h1 h2
 set η:ℝ:=min (δ/2) (ε/K)with Oj;have nW:0<η:=QR (by linarith) (by positivity);have Q4:η≤δ/2:=n6 _ _;have Ok:K*η≤ε:=by have kc:η≤ε/K:=l7 _ _;have:=Ä kc Ax.le;rw[J_ _ (Τ Ax)]at this;exact this
 have J2:a≤ max a (b-η):=Ş _ _;have Gn:(0:ℝ)< max a (b-η):=Ā yY J2;have FJ:(0:ℝ)<a-η:=by linarith
 have GR:a-η≤b:=by linarith
 have jv:Ą a (max a (b-η))⊆I:=by
  intro x hx;refine KQ ⟨hx.1,?_⟩;rcases le_max_iff.mp hx.2 with h|h;·exact absurd h (tw.mpr hx.1)
  ·linarith
 have za:I⊆Ą (a-η) b:=fun x hx=>⟨by have:=(Ad hx).1;linarith,(Ad hx).2⟩;have C':Ø (Ą (a-η) b)≠⊤:=Ŷ FJ (fun x hx=>hx.1.le);refine⟨fun n=>Â n*Ν (Â n) (Ą a (max a (b-η))),fun n=>Â n*Ν (Â n) (Ą (a-η) b),2*Ù*(Ø (Ą a (max a (b-η)))).toReal,2*Ù*(Ø (Ą (a-η) b)).toReal,fun n=>Ä (sU _ Ε Bf jv) (ap n),fun n=>Ä (sU _ Bf Ε za) (ap n),fL yY J2,fL FJ GR,?_,?_,?_⟩;·exact Ä (Ĥ Da (ć jv)) (by linarith)
 ·exact Ä (Ĥ C' (ć za)) (by linarith)
 ·rw[fP yY J2,fP FJ GR];have hA:1/(2*Ú^2*(a-η))-1/(2*Ú^2*a)≤(1/(2*Ú^2))*(2*η/δ^2):=by
   have he:1/(2*Ú^2*(a-η))-1/(2*Ú^2*a)=(1/(2*Ú^2))*(η/(a*(a-η))):=by have yO:Ú≠0:=ϫ;field_simp;ring
   rw[he];have fk:δ*(δ/2)≤a*(a-η):=Ϙ Hz (by linarith) (by linarith) (by linarith);have h2:η/(a*(a-η))≤2*η/δ^2:=by rw[ŝ (nK yY FJ) (by positivity)];nlinarith only[fk,nW.le,nW]
   exact Ä h2 (by positivity)
  have hB:1/(2*Ú^2*max a (b-η))-1/(2*Ú^2*b)≤(1/(2*Ú^2))*(η/δ^2):=by
   have he:1/(2*Ú^2*max a (b-η))-1/(2*Ú^2*b)=(1/(2*Ú^2))*((b-max a (b-η))/(max a (b-η)*b)):=by have yO:Ú≠0:=ϫ;have h1:max a (b-η)≠0:=Τ Gn;have h2:b≠0:=Τ uf;field_simp
   rw[he];have u2:b-max a (b-η)≤η:=by have:=Ũ a (b-η);linarith
   have nZ:δ^2≤ max a (b-η)*b:=by nlinarith only[Hz,J2,ra,bF,uf]
   have h2:(b-max a (b-η))/(max a (b-η)*b)≤η/δ^2:=by rw[ŝ (nK Gn uf) (by positivity)];nlinarith only[u2,nZ,nW.le,dL δ,nW]
   exact Ä h2 (by positivity)
  have Aq:2*Ù*((1/(2*Ú^2*(a-η))-1/(2*Ú^2*b))-(1/(2*Ú^2*a)-1/(2*Ú^2*max a (b-η))))≤K*η:=by
   have ln:(1/(2*Ú^2*(a-η))-1/(2*Ú^2*b))-(1/(2*Ú^2*a)-1/(2*Ú^2*max a (b-η)))≤(1/(2*Ú^2))*(2*η/δ^2)+(1/(2*Ú^2))*(η/δ^2):=by linarith
   have th:=Ä ln (by linarith:(0:ℝ)≤2*Ù);have pD:2*Ù*((1/(2*Ú^2))*(2*η/δ^2)+(1/(2*Ú^2))*(η/δ^2))=K*η:=by rw[MJ];ring
   linarith
  nlinarith only[Aq,Ok]
lemma dj:∀(m:ℕ){C:Ļ ℝ}{δ R:ℝ},0<δ→A8.å m C→(∀x∈C,δ≤x)→(∀x∈C,x≤R)→Ç (fun n:ℕ=>Â n*Ν (Â n) C) ì (𝓝 (2*Ù*(Ø C).toReal)):=by
 intro m;induction m with
 |zero=>intro C δ R _ hC _ _;obtain⟨s,ĩ,-,Bg⟩:=hC;have hs:s=∅:=Finset.card_eq_zero.mp (Nat.le_zero.mp ĩ);rw[Bg,hs];simp[ni]
 |succ m ih=>
  intro C δ R bF hC zM Jp;classical
   obtain⟨s,ĩ,Ah,Bg⟩:=hC;rcases Finset.eq_empty_or_nonempty s with hs|⟨I₀,DQ⟩;·rw[Bg,hs];simp[ni]
   have x':(s.erase I₀).card≤ m:=by have h1:(s.erase I₀).card=s.card-1:=a0 DQ;omega
   have uk:C=I₀∪⋃I∈s.erase I₀,I:=by
    rw[Bg];conv_lhs=>rw[←z2 DQ]
    rw[Finset.set_biUnion_insert]
   have x9:I₀.OrdConnected:=Ah I₀ DQ;have G6:A8.å m (⋃I∈s.erase I₀,I):=⟨s.erase I₀,x',fun I hI=>Ah I (eo hI),rfl⟩;have Qr:A8.å m (I₀∩⋃I∈s.erase I₀,I):=by
    refine⟨(s.erase I₀).image (fun I=>I₀∩I),lE.trans x',?_,?_⟩;·intro J hJ;obtain⟨I,hI,rfl⟩:=ζ.mp hJ;exact x9.inter (Ah I (eo hI))
    ·ext x;simp only[į,eZ,ζ,Gd,Bt];tauto
   have Ja:Í I₀:=x9.measurableSet;have MW:Í (⋃I∈s.erase I₀,I):=hZ G6;have pB:I₀⊆C:=by rw[uk];exact Set.subset_union_left
   have zu:(⋃I∈s.erase I₀,I)⊆C:=by rw[uk];exact Set.subset_union_right
   have h1:=gN (δ:=δ) (R:=R) bF x9 (fun x hx=>zM x (pB hx)) (fun x hx=>Jp x (pB hx));have h2:=ih (δ:=δ) (R:=R) bF G6 (fun x hx=>zM x (zu hx)) (fun x hx=>Jp x (zu hx));have h3:=ih (δ:=δ) (R:=R) bF Qr (fun x hx=>zM x (pB hx.1)) (fun x hx=>Jp x (pB hx.1));have OX:∀n:ℕ,Â n*Ν (Â n) C=Â n*Ν (Â n) I₀+Â n*Ν (Â n) (⋃I∈s.erase I₀,I)-Â n*Ν (Â n) (I₀∩⋃I∈s.erase I₀,I):=by intro n;have h:=kq (fun t:ℝ=>Â n*t) (oI (Â n) Ja MW);simp only[J']at h;rw[uk];linarith only[h]
   have Ms:2*Ù*(Ø C).toReal=2*Ù*(Ø I₀).toReal+2*Ù*(Ø (⋃I∈s.erase I₀,I)).toReal-2*Ù*(Ø (I₀∩⋃I∈s.erase I₀,I)).toReal:=by
    have Da:Ø I₀≠⊤:=Ŷ bF (fun x hx=>zM x (pB hx));have IF:Ø (⋃I∈s.erase I₀,I)≠⊤:=Ŷ bF (fun x hx=>zM x (zu hx));have C':Ø (I₀∪⋃I∈s.erase I₀,I)≠⊤:=by rw[←uk];exact Ŷ bF zM
    have LH:Ø (I₀∩⋃I∈s.erase I₀,I)≠⊤:=Ŷ bF (fun x hx=>zM x (pB hx.1));have hm:=kq ENNReal.toReal (measure_union_add_inter (μ:=Ø) I₀ MW);rw[iU C' LH,iU Da IF]at hm;have h:=kq (fun t:ℝ=>2*Ù*t) hm;simp only[J']at h;rw[uk];linarith only[h]
   rw[Ms];exact((h1.add h2).sub h3).congr fun n=>(OX n).symm
def ż(σ L:ℝ)(B:Ļ ℝ)(a:ℕ):Ļ ℝ:={θ:ℝ|θ∈x2 (0:ℝ) 1∧σ*(a:ℝ)*W θ/L∈B}
lemma fO{B:Ļ ℝ}(hB:Í B)(σ L:ℝ)(a:ℕ):Í (ż σ L B a):=l8.inter (((Ö.mul eH).div_const L) hB)
lemma dP(σ L:ℝ)(B:Ļ ℝ)(a:ℕ)(θ:ℝ):θ∈A1.ϸ (ż σ L B a)↔σ*(a:ℝ)*W θ/L∈B:=by unfold A1.ϸ ż;simp only[υ,Č,xf,w1];exact⟨fun h=>h.2,fun h=>⟨⟨cc θ,ce θ⟩,h⟩⟩
lemma kx{B:Ļ ℝ}(hB:Í B)(n j:ℕ):unifIoo.real (ğ n B j)=∫α in Á (0:ℝ) 1,ĝ (ż ((-1:ℝ)^j) (Â n) B) (ç α j) (Ė α n j):=by
 have hE:Í (ğ n B j):=(aT n j) hB;have q':∀α:ℝ,Ė α n j∈A1.ϸ (ż ((-1:ℝ)^j) (Â n) B (ç α j))↔α∈ğ n B j:=by
  intro α;rw[dP];have gf:(-1:ℝ)^j*(ç α j:ℝ)*W (Ė α n j)/Â n=ú α n j:=by rw[ú,eI];ring
  rw[gf];exact Iff.rfl
 have AV:∀α:ℝ,ĝ (ż ((-1:ℝ)^j) (Â n) B) (ç α j) (Ė α n j)=Æ (ğ n B j) (fun _=>(1:ℝ)) α:=by
  intro α;unfold ĝ A1.gP;by_cases hc:Ė α n j∈A1.ϸ (ż ((-1:ℝ)^j) (Â n) B (ç α j));·rw[Ñ hc,Ñ ((q' α).mp hc)]
  ·rw[Ì hc,Ì (fun h=>hc ((q' α).mpr h))]
 rw[Ĺ (Ê AV),Ľ hE,č,Κ,ž];show(unifIoo (ğ n B j)).toReal=_;rw[unifIoo,Ŋ hE];congr 2;exact cq _ _
def ϣ(σ:ℝ)(B:Ļ ℝ):Ļ ℝ:={x:ℝ|0≤x∧σ*x∈B}
lemma zq(σ:ℝ)(B:Ļ ℝ):ϣ σ B=Ici (0:ℝ)∩(fun x:ℝ=>σ*x)⁻¹' B:=rfl
lemma ga{m:ℕ}{B:Ļ ℝ}(hB:A8.å m B)(σ:ℝ):A8.å m (ϣ σ B):=by
 rw[zq];refine hB.jU ordConnected_Ici ?_;rcases gF 0 σ with h|h;·exact Or.inl fun x _ y _ tH=>Ä tH h
 ·exact Or.inr fun x _ y _ tH=>rk tH h.le
lemma la{L:ℝ}(hL:0<L)(σ:ℝ)(B:Ļ ℝ):Ó (ĝ (ż σ L B))=Ν L (ϣ σ B):=by
 have ti:ĝ (ż σ L B)=d_ L (ϣ σ B):=by
  funext a θ;have rr:(0:ℝ)≤(a:ℝ)*W θ/L:=cp (ō (Ĕ a) (sd _)) hL.le;have gf:σ*((a:ℝ)*W θ/L)=σ*(a:ℝ)*W θ/L:=by ring
  have q':θ∈A1.ϸ (ż σ L B a)↔(a:ℝ)*W θ/L∈ϣ σ B:=by
   rw[dP];constructor;·intro h;exact⟨rr,by rw[gf];exact h⟩
   ·intro h;rw[←gf];exact h.2
  unfold ĝ A1.gP;rw[aV];by_cases h:θ∈A1.ϸ (ż σ L B a);·rw[Ñ h,ϋ (q'.mp h)]
  ·rw[Ì h,ϙ (fun hc=>h (q'.mpr hc))]
 rw[Ν,ti]
lemma yJ{B:Ļ ℝ}(h0:(0:ℝ)∉B):ϣ 1 B=B∩x1 0:=by
 ext x;simp only[ϣ,Č,į,pX,aZ];constructor
 ·rintro⟨mj,v0⟩;rcases mj.lt_or_eq with h|h;·exact⟨v0,h⟩
  ·rw[←h]at v0;exact absurd v0 h0
 ·rintro⟨v0,mj⟩;exact⟨mj.le,v0⟩
lemma nT{B:Ļ ℝ}(hB:Í B)(h0:(0:ℝ)∉B):Ø (ϣ (-1) B)=Ø (B∩Iio 0):=by
 have pD:ϣ (-1) B=(fun x:ℝ=>-x)⁻¹'(B∩Iio 0):=by
  ext x;simp only[ϣ,Č,υ,į,xe,F'];constructor
  ·rintro⟨mj,v0⟩;refine⟨v0,?_⟩;rcases mj.lt_or_eq with h|h;·linarith
   ·rw[←h]at v0;rw[neg_zero]at v0;exact absurd v0 h0
  ·rintro⟨v0,hx⟩;exact⟨by linarith,v0⟩
 rw[pD,t6 (hB.inter Ka)]
end D2
end
namespace D3
open A5 D2 B2 B0 A6
lemma iI(B:Ļ ℝ)(n j:ℕ)(α:ℝ):ĝ (ż ((-1:ℝ)^j) (Â n) B) (ç α j) (Ė α n j)=Æ (ğ n B j) (fun _=>(1:ℝ)) α:=by
 have q':Ė α n j∈A1.ϸ (ż ((-1:ℝ)^j) (Â n) B (ç α j))↔α∈ğ n B j:=by
  rw[dP];have gf:(-1:ℝ)^j*(ç α j:ℝ)*W (Ė α n j)/Â n=ú α n j:=by rw[ú,eI];ring
  rw[gf];exact Iff.rfl
 unfold ĝ A1.gP;by_cases hc:Ė α n j∈A1.ϸ (ż ((-1:ℝ)^j) (Â n) B (ç α j));·rw[Ñ hc,Ñ (q'.mp hc)]
 ·rw[Ì hc,Ì (fun h=>hc (q'.mpr h))]
lemma rI(k:ℕ)(E:ℕ→Ļ ℝ)(α:ℝ):(∏Ô∈À k,Æ (E Ô) (fun _=>(1:ℝ)) α)=Æ (⋂Ô∈(À k:Ļ ℕ),E Ô) (fun _=>(1:ℝ)) α:=by
 classical
  by_cases h:∀Ô∈À k,α∈E Ô
  ·have aM:α∈⋂Ô∈(À k:Ļ ℕ),E Ô:=by simp only[ł,sj];exact fun Ô bP=>h Ô bP
   rw[Ñ aM,ϓ rfl (fun Ô bP=>Ñ (h Ô bP) _)];simp
  ·push_neg at h;obtain⟨Ô,bP,nY⟩:=h;have Fo:α∉⋂Ô∈(À k:Ļ ℕ),E Ô:=by simp only[ł,sj,not_forall];exact⟨Ô,bP,nY⟩
   rw[Ì Fo,en bP (Ì nY _)]
lemma m9{E:ℕ→Ļ ℝ}(hE:∀x,Í (E x))(n k:ℕ)(j:ℕ→ℕ):unifIoo.real (⋂Ô∈(À k:Ļ ℕ),ğ n (E (j Ô)) (j Ô))=∫α in Á (0:ℝ) 1,∏Ô∈À k,ĝ (ż ((-1:ℝ)^(j Ô)) (Â n) (E (j Ô))) (ç α (j Ô)) (Ė α n (j Ô)):=by
 classical
  have bm:Í (⋂Ô∈(À k:Ļ ℕ),ğ n (E (j Ô)) (j Ô)):=by refine jg (Sy (À k).finite_toSet) ?_;intro Ô _;exact(aT n (j Ô)) (hE (j Ô))
  have gV:∀α:ℝ,(∏Ô∈À k,ĝ (ż ((-1:ℝ)^(j Ô)) (Â n) (E (j Ô))) (ç α (j Ô)) (Ė α n (j Ô)))=Æ (⋂Ô∈(À k:Ļ ℕ),ğ n (E (j Ô)) (j Ô)) (fun _=>(1:ℝ)) α:=by intro α;rw[ϓ rfl (fun Ô _=>iI (E (j Ô)) n (j Ô) α)];exact rI k (fun Ô=>ğ n (E (j Ô)) (j Ô)) α
  rw[Ĺ (Ê gV),Ľ bm,č,Κ,ž];show(unifIoo _).toReal=_;rw[unifIoo,Ŋ bm];congr 2;exact cq _ _
lemma qx(E:Ļ ℝ):|unifIoo.real E|≤1:=by rw[è ĭ];exact measureReal_le_one
def AL(x:ℕ):ℕ→ℕ:=fun i=>if i=0 then x else 0
lemma xL(x:ℕ):AL x 0=x:=by simp[AL]
lemma wO{n x:ℕ}(hx:x∈ģ n):bY n 1 (AL x):=by
 refine⟨⟨?_,?_,?_⟩,?_,?_⟩
 ·intro i hi;have:i≠0:=by omega
  simp[AL,this]
 ·intro i i' _ Lz;omega
 ·intro i hi;have:i=0:=by omega
  subst this;simpa[xL]using hx
 ·intro i hi;omega
 ·intro i i' TE Lz;omega
end D3
namespace C8
open B0 A6 B2
lemma pc(c:ℝ){δ:ℝ}(bF:0<δ)(k:ℕ):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀E:ℕ→Ļ ℝ,(∀x:ℕ,∀y∈E x,δ≤|y|)→∀f:Ķ k↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ (fun j=>Ý c n (E j) j) f)≤(C/Â n)^k:=by
 obtain⟨ϯ,fT,hC⟩:=ς;refine⟨ϯ/(8*δ),by positivity,?_⟩;have h1:∀ᶠn:ℕ in ì,(1:ℝ)≤8*δ*Â n:=by have h:Ç (fun n:ℕ=>8*δ*Â n) ì ì:=ŕ (by positivity) Ü;exact h.eventually_ge_atTop 1
 have h2:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=Ü.eventually_gt_atTop 0;filter_upwards[h1,h2]with n nJ t' E hE f;set qw:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ k,(fun _:Ķ k=>8*δ*Â n) i≤(ç α (ë f i):ℝ)}with ug;have aG:(volume qw).toReal≤ϯ^k*∏_i:Ķ k,(8*δ*Â n)⁻¹:=hC k (ë f) (fun _=>8*δ*Â n) ((rZ _).mp (fs f)) (fun _=>nJ);have Ż:A0.Ċ (fun j=>Ý c n (E j) j) f∩Á (0:ℝ) 1⊆qw:=by rintro α⟨Ŭ,jt⟩;refine⟨jt,fun i=>?_⟩;exact ϳ c (E (ë f i)) (hE _) t' (ł.mp Ŭ i)
 have ef:volume qw≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
 have bm:unifIoo.real (A0.Ċ (fun j=>Ý c n (E j) j) f)≤(volume qw).toReal:=by rw[Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć Ż)
 refine È bm (È aG (ń ?_));rw[Į,Ő,ŋ,←b0,nL,←Ų]
lemma fW{δ:ℝ}(bF:0<δ)(k:ℕ):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀E:ℕ→Ļ ℝ,(∀x:ℕ,∀y∈E x,δ≤|y|)→∀f:Ķ k↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ (fun j=>ã n (E j) j) f)≤(C/Â n)^k:=by
 obtain⟨ϯ,fT,hC⟩:=ς;refine⟨ϯ/(8*δ),by positivity,?_⟩;have h1:∀ᶠn:ℕ in ì,(1:ℝ)≤8*δ*Â n:=by have h:Ç (fun n:ℕ=>8*δ*Â n) ì ì:=ŕ (by positivity) Ü;exact h.eventually_ge_atTop 1
 have h2:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=Ü.eventually_gt_atTop 0;filter_upwards[h1,h2]with n nJ t' E hE f;set qw:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ k,(fun _:Ķ k=>8*δ*Â n) i≤(ç α (ë f i):ℝ)}with ug;have aG:(volume qw).toReal≤ϯ^k*∏_i:Ķ k,(8*δ*Â n)⁻¹:=hC k (ë f) (fun _=>8*δ*Â n) ((rZ _).mp (fs f)) (fun _=>nJ);have Ż:A0.Ċ (fun j=>ã n (E j) j) f∩Á (0:ℝ) 1⊆qw:=by rintro α⟨Ŭ,jt⟩;refine⟨jt,fun i=>?_⟩;exact c6 (E (ë f i)) (hE _) t' (ł.mp Ŭ i).2
 have ef:volume qw≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
 have bm:unifIoo.real (A0.Ċ (fun j=>ã n (E j) j) f)≤(volume qw).toReal:=by rw[Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć Ż)
 refine È bm (È aG (ń ?_));rw[Į,Ő,ŋ,←b0,nL,←Ų]
end C8
namespace D7
open B0 A6 B2 C8
lemma jz{δ:ℝ}(bF:0<δ):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀E:ℕ→Ļ ℝ,(∀x:ℕ,∀y∈E x,δ≤|y|)→∀j:ℕ,unifIoo.real (ã n (E j) j)≤C/Â n:=by
 obtain⟨ϯ,fT,hC⟩:=ς;refine⟨ϯ/(8*δ),by positivity,?_⟩;have h1:∀ᶠn:ℕ in ì,(1:ℝ)≤8*δ*Â n:=by have h:Ç (fun n:ℕ=>8*δ*Â n) ì ì:=ŕ (by positivity) Ü;exact h.eventually_ge_atTop 1
 have h2:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=Ü.eventually_gt_atTop 0;filter_upwards[h1,h2]with n nJ t' E hE j;set qw:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ 1,(fun _:Ķ 1=>8*δ*Â n) i≤(ç α ((fun _:Ķ 1=>j) i):ℝ)}with ug;have aG:(volume qw).toReal≤ϯ^1*∏_i:Ķ 1,(8*δ*Â n)⁻¹:=hC 1 (fun _=>j) (fun _=>8*δ*Â n) (fun a b _=>Subsingleton.elim a b) (fun _=>nJ);have Ż:ã n (E j) j∩Á (0:ℝ) 1⊆qw:=by rintro α⟨Ŭ,jt⟩;exact⟨jt,fun _=>c6 (E j) (hE j) t' Ŭ.2⟩
 have ef:volume qw≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
 have bm:unifIoo.real (ã n (E j) j)≤(volume qw).toReal:=by rw[Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć Ż)
 refine È bm (È aG ?_);rw[Va,Fin.prod_univ_one,nL,←Ų]
lemma lF{k n:ℕ}(E:ℕ→Ļ ℝ)(f:Ķ k↪(À (n+1):â ℕ)):A0.Ċ (fun j=>ã n (E j) j) f=⋂x∈((Ď.image (ë f):â ℕ):Ļ ℕ),ã n (E x) x:=by
 ext α;rw[d4];constructor
 ·intro Ŭ x hx;have HA:α∈⋂i:Ķ k,ã n (E (ë f i)) (ë f i):=Ŭ;have J0:∃i:Ķ k,ë f i=x:=by simpa using hx
  obtain⟨i,hi⟩:=J0;have h2:=ł.mp HA i;rwa[hi]at h2
 ·intro Ŭ;show α∈⋂i:Ķ k,ã n (E (ë f i)) (ë f i);exact ł.mpr fun i=>Ŭ (ë f i) (by simp)
lemma nR{k n:ℕ}(E:ℕ→Ļ ℝ)(f:Ķ k↪(À (n+1):â ℕ)):(∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô)))=∏x∈Ď.image (ë f),unifIoo.real (ã n (E x) x):=s7 (fun x=>unifIoo.real (ã n (E x) x)) f
end D7
namespace B9
open B0 A6 B2
open Classical in noncomputable def zp{ι:Type*}[Vl ι][yG ι]{k M:ℕ}(f:Ķ k↪ι):(ι→Ķ M)≃((Ķ k→Ķ M)×({x:ι//x∉iu f}→Ķ M))where
 toFun V:=(fun Ô=>V (f Ô),fun x=>V x.1);invFun p x:=if h:∃Ô,f Ô=x then p.1 h.choose else p.2 ⟨x,fun hx=>h hx⟩;left_inv V:=by
  funext x;by_cases h:∃Ô,f Ô=x;·simp only[zg h];exact kq V h.choose_spec
  ·simp only[Vi h]
 right_inv p:=by
  refine Prod.ext ?_ ?_;·funext Ô;have h:∃a1,f a1=f Ô:=⟨Ô,rfl⟩;simp only[zg h];exact kq p.1 (f.injective h.choose_spec)
  ·funext x;have h:¬∃Ô,f Ô=x:=x.2;simp only[Vi h]
lemma m5{ι:Type*}[Vl ι][yG ι]{k M:ℕ}(hM:0<M)(a:(Ķ k↪ι)→(Ķ k→Ķ M)→ℝ)(ha:∀f u,0≤a f u){b:ℝ}(hb:∀V:ι→Ķ M,(∑f:Ķ k↪ι,a f (fun Ô=>V (f Ô)))≤b)(u:Ķ k→Ķ M):(∑f:Ķ k↪ι,a f u)≤(M:ℝ)^k*b:=by
 classical
  have R3:(0:ℝ)<(M:ℝ):=by exact_mod_cast hM
  have v2:0≤b:=È (ŭ fun f _=>ha _ _) (hb (fun _=>⟨0,hM⟩));rcases isEmpty_or_nonempty (Ķ k↪ι)with hE|hE;·rw[Finset.univ_eq_empty,Finset.sum_empty];positivity
  ·obtain⟨f₀⟩:=hE;have hk:k≤as ι:=by simpa using Fintype.card_le_of_embedding f₀
   have rq:∀f:Ķ k↪ι,(∑V:ι→Ķ M,a f (fun Ô=>V (f Ô)))=(M:ℝ)^(as ι-k)*∑u':Ķ k→Ķ M,a f u':=by
    intro f;have h1:(∑V:ι→Ķ M,a f (fun Ô=>V (f Ô)))=∑p:(Ķ k→Ķ M)×({x:ι//x∉iu f}→Ķ M),a f p.1:=Equiv.sum_comp (zp f) (fun p=>a f p.1);have ĩ:as ({x:ι//x∉iu f}→Ķ M)=M^(as ι-k):=by rw[BH,ŋ,Fintype.card_subtype_compl,Set.card_range_of_injective f.injective,ŋ]
    rw[h1,Fintype.sum_prod_type];simp only[ą,Ő,ĩ,Ħ];rw[←ĸ];push_cast;ring
   have ū:((M:ℝ)^(as ι-k))*(∑f:Ķ k↪ι,a f u)≤(M:ℝ)^(as ι)*b:=by
    calc((M:ℝ)^(as ι-k))*(∑f:Ķ k↪ι,a f u)=∑f:Ķ k↪ι,((M:ℝ)^(as ι-k))*a f u:=by rw[ĸ]
    _≤∑f:Ķ k↪ι,((M:ℝ)^(as ι-k))*∑u':Ķ k→Ķ M,a f u':=by refine æ (fun f _=>?_);refine Ä ?_ (by positivity);exact zl (f:=fun u'=>a f u') (fun i _=>ha f i) (Ŏ u)
    _=∑f:Ķ k↪ι,∑V:ι→Ķ M,a f (fun Ô=>V (f Ô)):=Û rfl (fun f _=>(rq f).symm)
    _=∑V:ι→Ķ M,∑f:Ķ k↪ι,a f (fun Ô=>V (f Ô)):=iT
    _≤∑_V:ι→Ķ M,b:=æ (fun V _=>hb V)
    _=(M:ℝ)^(as ι)*b:=by rw[ą,Ő,BH,ŋ,Ħ];push_cast;ring
   have oV:(M:ℝ)^(as ι)=(M:ℝ)^(as ι-k)*(M:ℝ)^k:=by rw[←ze];congr 1;omega
   refine le_of_mul_le_mul_left ?_ (show(0:ℝ)<(M:ℝ)^(as ι-k)by positivity);calc((M:ℝ)^(as ι-k))*(∑f:Ķ k↪ι,a f u)≤(M:ℝ)^(as ι)*b:=ū
   _=(M:ℝ)^(as ι-k)*((M:ℝ)^k*b):=by rw[oV];ring
lemma fy{K:Type*}[NormedField K]{α:Type*}[yG α](s:â α)(a b:α→K)(cb:α→ℝ)(ha:∀x∈s,‖a x‖≤cb x)(hb:∀x∈s,‖b x‖≤cb x):‖(∏x∈s,a x)-∏x∈s,b x‖≤∑x∈s,(∏y∈s.erase x,cb y)*‖a x-b x‖:=by
 classical
  induction s using Finset.induction_on with
  |empty=>simp
  |insert z s hz ih=>
   have Px:∀x∈s,0≤cb x:=fun x hx=>È (Ϡ _) (ha x (iA hx));have fk:‖∏x∈s,a x‖≤∏y∈s,cb y:=by rw[yr];exact aR (fun x _=>Ϡ _) (fun x hx=>ha x (iA hx))
   have iL:(∏x∈insert z s,a x)-∏x∈insert z s,b x=(a z-b z)*(∏x∈s,a x)+b z*((∏x∈s,a x)-∏x∈s,b x):=by rw[ji hz,ji hz];ring
   have TG:=ih (fun x hx=>ha x (iA hx)) (fun x hx=>hb x (iA hx));have RM:‖b z‖≤cb z:=hb z (yE z s);have ū:‖(∏x∈insert z s,a x)-∏x∈insert z s,b x‖≤(∏y∈s,cb y)*‖a z-b z‖+cb z*∑x∈s,(∏y∈s.erase x,cb y)*‖a x-b x‖:=by
    rw[iL];refine È (norm_add_le _ _) ?_;rw[cK,cK];have h1:‖a z-b z‖*‖∏x∈s,a x‖≤‖a z-b z‖*∏y∈s,cb y:=Ä fk (Ϡ _);have h2:‖b z‖*‖(∏x∈s,a x)-∏x∈s,b x‖≤cb z*∑x∈s,(∏y∈s.erase x,cb y)*‖a x-b x‖:=by refine Ϙ RM TG (Ϡ _) (È (Ϡ _) RM)
    nlinarith[Ϡ (a z-b z),χ Px]
   refine È ū (ń ?_);rw[Finset.sum_insert hz,g8 hz,ĸ];refine kq (fun r=>(∏y∈s,cb y)*‖a z-b z‖+r) ?_;refine Û rfl (fun x hx=>?_);have Nz:x≠z:=fun h=>hz (h▸hx);rw[Finset.erase_insert_of_ne (Ne.symm Nz),ji (fun h=>hz (eo h))];ring
lemma oC{ι:Type*}[Vl ι][yG ι]{k:ℕ}(a:Ķ k→ι→ℝ)(ha:∀Ô x,0≤a Ô x):(∑f:Ķ k↪ι,∏Ô,a Ô (f Ô))≤∏Ô,∑x:ι,a Ô x:=by
 classical
  have Pb:(∑f:Ķ k↪ι,∏Ô,a Ô (f Ô))=∑g∈(Ď:â (Ķ k↪ι)).image (fun f:Ķ k↪ι=>(f:Ķ k→ι)),∏Ô,a Ô (g Ô):=by rw[BQ];intro f _ f' _ h;exact Wi h
  rw[Pb];refine È (ş (nP _) (fun g _ _=>χ (fun Ô _=>ha Ô (g Ô)))) ?_;refine ń ?_;rw[lD];exact(Û (by simp) (fun g _=>rfl)).symm
def ip{n M:ℕ}(hM:0<M)(V:(À (n+1):â ℕ)→Ķ M):ℕ→Ķ M:=fun j=>if h:j∈À (n+1)then V ⟨j,h⟩else⟨0,hM⟩
@[simp]lemma ot{n M:ℕ}(hM:0<M)(V:(À (n+1):â ℕ)→Ķ M)(x:(À (n+1):â ℕ)):ip hM V (x:ℕ)=V x:=by simp only[ip,zg x.2]
lemma vB(n:ℕ)(F:ℕ→ℝ):(∑f:Ķ 1↪(À (n+1):â ℕ),F (ë f 0))=∑j∈À (n+1),F j:=by rw[←mX (À (n+1)) F];exact AD (vp (À (n+1))) _ _ (fun f=>rfl)
end B9
namespace B3
open C0
def Þ(c ε:ℝ)(n j:ℕ):Ļ ℝ:=B0.Ý c n (A3.ü ε) j
lemma jP{c ε:ℝ}{n j:ℕ}{α:ℝ}:α∈Þ c ε n j↔(j∈ÿ c α n∧ε< |ú α n j|):=Iff.rfl
lemma Ĝ(c ε:ℝ)(n j:ℕ):Í (Þ c ε n j):=B0.Θ c n (A3.Ϲ ε) j
def Ġ(t c ε:ℝ)(n j:ℕ)(α:ℝ):ℂ:=(Þ c ε n j).indicator (fun β:ℝ=>Complex.exp ((t:ℂ)*(ú β n j:ℂ)*ð)-1) α
lemma b9{t c ε:ℝ}{n j:ℕ}{α:ℝ}(h:α∉Þ c ε n j):Ġ t c ε n j α=0:=Ì h _
lemma ok{t c ε:ℝ}{n j:ℕ}{α:ℝ}(h:α∈Þ c ε n j):Ġ t c ε n j α=Complex.exp ((t:ℂ)*(ú α n j:ℂ)*ð)-1:=Ñ h _
lemma wj(t x:ℝ):‖Complex.exp ((t:ℂ)*(x:ℂ)*ð)‖=1:=by
 have gf:(t:ℂ)*(x:ℂ)*ð=((t*x:ℝ):ℂ)*ð:=by push_cast;ring
 rw[gf,cg]
lemma nd(t c ε:ℝ)(n j:ℕ)(α:ℝ):‖Ġ t c ε n j α‖≤2:=by
 by_cases h:α∈Þ c ε n j;·rw[ok h];refine È (yA _ _) ?_;rw[wj];norm_num
 ·rw[b9 h,fD];norm_num
lemma kz(t c ε:ℝ)(n j:ℕ):á (Ġ t c ε n j):=by refine qQ ?_ (Ĝ c ε n j);have h:á fun β:ℝ=>((ú β n j:ℝ):ℂ):=dp.comp (aT n j);fun_prop
open scoped Classical in lemma uX{c ε:ℝ}(ś:0<ε)(α:ℝ)(n j:ℕ)(hj:j∈ÿ c α n):(-1:ℝ)^j*(eI α n j-Ò ε α n j)/Â n=if α∈Þ c ε n j then ú α n j else 0:=by
 classical
  have hL:0≤Â n:=ap n;have hm:0≤eI α n j:=oi α n j;have d3:|ú α n j|=eI α n j/Â n:=by rw[ú,tA,ſ,nM,jC,xH,pW,aZ,è hm,è hL]
  rcases QS hL with gj|ja
  ·have h0:Â n=0:=gj.symm;have nY:α∉Þ c ε n j:=by rw[jP,d3,h0,zS];exact fun h=>absurd h.2 (by simpa using ś.le)
   rw[ϙ nY,h0,zS]
  ·by_cases qo:eI α n j≤ε*Â n
   ·have HN:Ò ε α n j=eI α n j:=by rw[Ò,ϋ qo]
    have nY:α∉Þ c ε n j:=by rw[jP,d3];refine fun h=>absurd h.2 (g2.mpr ?_);rw[ď ja];linarith[qo]
    rw[ϙ nY,HN,ko,mul_zero,F7]
   ·have HN:Ò ε α n j=0:=by rw[Ò,ϙ qo]
    have aM:α∈Þ c ε n j:=by rw[jP,d3];refine⟨hj,?_⟩;rw[gL ja];linarith[tw.mp qo]
    rw[ϋ aM,HN,bZ,ú]
open scoped Classical in lemma qf{c ε:ℝ}(ś:0<ε){α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ):Ϧ c ε α n=∑j∈(À (n+1)).filter (fun j=>α∈Þ c ε n j),ú α n j:=by classical have Ż:=dU c α Ŭ Ŀ n;rw[o',Ϧ];rw[Û rfl (fun j hj=>uX ś α n j hj)];refine aS Ż ?_;intro j _ hj;have:α∉Þ c ε n j:=fun h=>hj (jP.mp h).1;rw[ϙ this]
open scoped Classical in lemma r8{c ε:ℝ}(ś:0<ε)(t:ℝ){α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ):Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð)=∏j∈À (n+1),(1+Ġ t c ε n j α):=by
 classical
  have Fv:(∏j∈(À (n+1)).filter (fun j=>α∈Þ c ε n j),(1+Ġ t c ε n j α))=∏j∈À (n+1),(1+Ġ t c ε n j α):=by
   refine Finset.prod_subset (bj _ _) ?_;intro j hj Ls;have nY:α∉Þ c ε n j:=by intro h;exact Ls (ê.mpr ⟨hj,h⟩)
   rw[b9 nY,kr]
  rw[←Fv];have gf:∀j∈(À (n+1)).filter (fun j=>α∈Þ c ε n j),(1+Ġ t c ε n j α)=Complex.exp ((t:ℂ)*(ú α n j:ℂ)*ð):=by intro j hj;rw[ok (ê.mp hj).2];ring
  rw[ϓ rfl gf,←Complex.exp_sum];congr 1;rw[qf ś Ŭ Ŀ n,Complex.ofReal_sum,ĸ,gs]
lemma kj{c ε:ℝ}(ś:0<ε)(t:ℝ){α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n:ℕ):Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð)=∑S∈(À (n+1)).powerset,∏j∈S,Ġ t c ε n j α:=by classical rw[r8 ś t Ŭ Ŀ n];have h:=Es (fun j=>Ġ t c ε n j α) (fun _=>(1:ℂ)) (À (n+1));simp only[Finset.prod_const_one,ž]at h;rw[←h];exact ϓ rfl fun j _=>zT _ _
def ė(c ε:ℝ)(n:ℕ)(S:â ℕ):Ļ ℝ:=⋂j∈S,Þ c ε n j
lemma Ϝ(c ε:ℝ)(n:ℕ)(S:â ℕ):Í (ė c ε n S):=jg S.countable_toSet fun j _=>Ĝ c ε n j
lemma iZ(t c ε:ℝ)(n:ℕ)(S:â ℕ)(α:ℝ):‖∏j∈S,Ġ t c ε n j α‖≤2^S.card*(ė c ε n S).indicator (fun _=>(1:ℝ)) α:=by
 classical
  by_cases h:α∈ė c ε n S
  ·rw[Ñ h,ž,yr];calc∏j∈S,‖Ġ t c ε n j α‖≤∏_j∈S,(2:ℝ):=aR (fun j _=>Ϡ _) (fun j _=>nd t c ε n j α)
   _=2^S.card:=by rw[Į]
  ·obtain⟨j,zc,hj⟩:∃j∈S,α∉Þ c ε n j:=by by_contra ki;push_neg at ki;exact h (Set.mem_biInter fun j zc=>ki j zc)
   have jY:∏j∈S,Ġ t c ε n j α=0:=en zc (b9 hj);rw[jY,fD,Ì h,mul_zero]
lemma bn(t c ε:ℝ)(n:ℕ)(S:â ℕ):‖∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α‖≤2^S.card*unifIoo.real (ė c ε n S):=by
 classical
  have bm:á fun α:ℝ=>∏j∈S,Ġ t c ε n j α:=e8 _ fun j _=>kz t c ε n j;have aG:∀α:ℝ,‖∏j∈S,Ġ t c ε n j α‖≤2^S.card*(ė c ε n S).indicator (fun _=>(1:ℝ)) α:=fun α=>iZ t c ε n S α;have hint:é (fun α:ℝ=>∏j∈S,Ġ t c ε n j α) (Á (0:ℝ) 1):=by refine ę (M:=2^S.card) (by simp[û]) bm.aestronglyMeasurable (Ê fun α=>?_);refine È (aG α) ?_;rw[Ϫ];split_ifs<;>simp
  have NH:é (fun α:ℝ=>2^S.card*(ė c ε n S).indicator (fun _=>(1:ℝ)) α) (Á (0:ℝ) 1):=by refine ę (M:=2^S.card) (by simp[û]) ((Ö.indicator (Ϝ c ε n S)).const_mul _).aestronglyMeasurable (Ê fun α=>?_);rw[ß,Ϫ];split_ifs<;>simp
  refine È (cr _) ?_;refine È (ϒ hint.norm NH ó (fun α _=>aG α)) ?_;rw[Î];refine ń ?_;congr 1;rw[bg (Ϝ c ε n S),č,Κ,ž];rfl
lemma j9(c ε:ℝ)(n j:ℕ)(hn:1≤n)(hj:2*Â n/Å 2+2<(j:ℝ)):unifIoo (Þ c ε n j)=0:=by
 classical
  have Ż:Þ c ε n j∩Á (0:ℝ) 1⊆{α:ℝ|¬ý α}:=by
   rintro α⟨aM,Ŭ⟩;by_contra Ŀ;rw[Č,not_not]at Ŀ;have hb:=(jP.mp aM).1;have kB:j<þ α n:=à.mp (ê.mp hb).1;have kc:=B7.gO α Ŭ Ŀ n hn;have ai:((j:ℕ):ℝ)<((þ α n:ℕ):ℝ):=by exact_mod_cast kB
   linarith
  have wz:volume {α:ℝ|¬ý α}=0:=by
   have h:{a:ℝ|¬ý a}=iu ((↑):ℚ→ℝ):=by ext a;simp[ý]
   rw[h];exact(eB _).measure_zero volume
  rw[unifIoo,Ś ó];exact cV Ż wz
lemma mB(c ε:ℝ)(n:ℕ)(hn:1≤n)(S:â ℕ){j:ℕ}(zc:j∈S)(hj:2*Â n/Å 2+2<(j:ℝ)):unifIoo (ė c ε n S)=0:=by refine cV ?_ (j9 c ε n j hn hj);intro α Ŭ;exact d4.mp Ŭ j zc
lemma fg(t c ε:ℝ)(n:ℕ)(hn:1≤n)(S:â ℕ){j:ℕ}(zc:j∈S)(hj:2*Â n/Å 2+2<(j:ℝ)):‖∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α‖=0:=by refine vg ?_ (Ϡ _);refine È (bn t c ε n S) ?_;rw[Measure.real,mB c ε n hn S zc hj,g4,mul_zero]
def eb(t c ε:ℝ)(n k:ℕ):ℂ:=∑S∈í k (À (n+1)),∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α
lemma cn(t c ε:ℝ)(n:ℕ)(S:â ℕ):é (fun α:ℝ=>∏j∈S,Ġ t c ε n j α) (Á (0:ℝ) 1):=by classical have bm:á fun α:ℝ=>∏j∈S,Ġ t c ε n j α:=e8 _ fun j _=>kz t c ε n j;refine ę (M:=2^S.card) (by simp[û]) bm.aestronglyMeasurable (Ê fun α=>?_);refine È (iZ t c ε n S α) ?_;rw[Ϫ];split_ifs<;>simp
lemma ij{c ε:ℝ}(ś:0<ε)(t:ℝ)(n:ℕ):(∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð))=∑k∈À (n+2),eb t c ε n k:=by
 classical
  have FK:(fun α:ℝ=>Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð))=ᵐ[volume.restrict (Á (0:ℝ) 1)]fun α:ℝ=>∑S∈(À (n+1)).powerset,∏j∈S,Ġ t c ε n j α:=by refine(No ó).mpr ?_;filter_upwards[B0.xB]with α Ŭ aM;exact kj ś t aM Ŭ n
  rw[Ĺ FK,ī _ (fun S _=>cn t c ε n S),Finset.sum_powerset];simp only[Ĉ,eb]
lemma gl(c:ℝ){ε:ℝ}(ś:0<ε):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀S:â ℕ,unifIoo.real (ė c ε n S)≤(C/Â n)^S.card:=by
 classical
  obtain⟨ϯ,fT,hC⟩:=ς;refine⟨ϯ/(8*ε),by positivity,?_⟩;have h1:∀ᶠn:ℕ in ì,(1:ℝ)≤8*ε*Â n:=by have h:Ç (fun n:ℕ=>8*ε*Â n) ì ì:=ŕ (by positivity) A6.Ü;exact h.eventually_ge_atTop 1
  have h2:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=A6.Ü.eventually_gt_atTop 0;have wN:∀x∈A3.ü ε,ε≤|x|:=fun _ hx=>bE hx;filter_upwards[h1,h2]with n nJ t' S;set k:ℕ:=S.card with hk;set js:Ķ k→ℕ:=fun i=>S.orderEmbOfFin hk.symm i with Rw;set qw:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ k,(fun _:Ķ k=>8*ε*Â n) i≤(ç α (js i):ℝ)}with ug;have sy:bS js:=(S.orderEmbOfFin hk.symm).injective;have aG:(volume qw).toReal≤ϯ^k*∏_i:Ķ k,(8*ε*Â n)⁻¹:=hC k js (fun _=>8*ε*Â n) sy (fun _=>nJ);have Ż:ė c ε n S∩Á (0:ℝ) 1⊆qw:=by rintro α⟨Ŭ,jt⟩;refine⟨jt,fun i=>?_⟩;have aM:α∈Þ c ε n (js i):=d4.mp Ŭ (js i) (S.orderEmbOfFin_mem hk.symm i);exact A6.ϳ c (A3.ü ε) wN t' aM
  have ef:volume qw≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
  have bm:unifIoo.real (ė c ε n S)≤(volume qw).toReal:=by rw[Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć Ż)
  refine È bm (È aG (ń ?_));rw[Į,Ő,ŋ,←b0,nL,←Ų]
def b4(n:ℕ):ℕ:=⌊2*Â n/Å 2⌋₊+3
lemma wo{n j:ℕ}(hj:b4 n≤j):2*Â n/Å 2+2<(j:ℝ):=by
 have h:=Ϛ (2*Â n/Å 2);have ai:((b4 n:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast hj
 simp only[b4,fH,JK]at ai;linarith
lemma qi{n:ℕ}(hL:3≤Â n):(b4 n:ℝ)≤4*Â n:=by
 have gj:(0:ℝ)<Â n:=by linarith
 have jw:(0:ℝ)<Å 2:=by have:=aD;linarith
 have h2:(2:ℝ)≤3*Å 2:=by have:=aD;linarith
 have yU:2*Â n/Å 2≤3*Â n:=by rw[ď jw];nlinarith
 have Ao:(⌊2*Â n/Å 2⌋₊:ℝ)≤2*Â n/Å 2:=aN (by positivity);simp only[b4,fH,JK];linarith
lemma Ϯ(t c ε:ℝ){n:ℕ}(hn:1≤n)(S:â ℕ){j:ℕ}(zc:j∈S)(hj:b4 n≤j):(∫α in Á (0:ℝ) 1,∏i∈S,Ġ t c ε n i α)=0:=norm_eq_zero.mp (fg t c ε n hn S zc (wo hj))
lemma s'(t c ε:ℝ){n:ℕ}(hn:1≤n)(k:ℕ):eb t c ε n k=∑S∈í k (À (min (n+1) (b4 n))),∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α:=by
 classical
  refine(aS ?_ ?_).symm;·intro S hS;rw[Ē]at hS⊢;exact⟨hS.1.trans (fun x hx=>à.mpr (Ā (à.mp hx) (n6 _ _))),hS.2⟩
  ·intro S hS DD;rw[Ē]at hS;have CA:¬S⊆À (min (n+1) (b4 n)):=by intro Ż;exact DD (Ē.mpr ⟨Ż,hS.2⟩)
   obtain⟨j,zc,hj⟩:=BJ.mp CA;have Ls:j<n+1:=à.mp (hS.1 zc);have Ft:b4 n≤j:=by simp only[à,g2]at hj;omega
   exact Ϯ t c ε hn S zc Ft
lemma uT(t c:ℝ){ε C:ℝ}(hC:0<C){n:ℕ}(hn:1≤n)(hL:3≤Â n)(n0:∀S:â ℕ,unifIoo.real (ė c ε n S)≤(C/Â n)^S.card)(k:ℕ):‖eb t c ε n k‖≤(8*C)^k/(Ń k):=by
 classical
  have gj:(0:ℝ)<Â n:=by linarith
  set M:ℕ:=min (n+1) (b4 n)with hM;have Bc:(M:ℝ)≤4*Â n:=È (by exact_mod_cast au.mpr (l7 (n+1) (b4 n))) (qi hL);rw[s' t c ε hn k];refine È (k5 _ _) ?_;have dE:∀S∈í k (À M),‖∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α‖≤2^k*(C/Â n)^k:=by intro S hS;have ĩ:S.card=k:=(Ē.mp hS).2;have h1:=bn t c ε n S;have h2:=n0 S;rw[ĩ]at h1 h2;exact È h1 (Ä h2 (by positivity))
  refine È (æ dE) ?_;rw[ą,pa,Ĉ,Ħ];have ud:(M.choose k:ℝ)≤(M:ℝ)^k/(Ń k):=sN k M;have yR:(0:ℝ)<(Ń k):=by exact_mod_cast kX k
  have qM:(0:ℝ)≤2^k*(C/Â n)^k:=by positivity
  refine È (Ð ud qM) ?_;rw[gp,bH yR];have iL:(M:ℝ)^k*(2^k*(C/Â n)^k)=((M:ℝ)*(2*(C/Â n)))^k:=by rw[b0,b0]
  rw[iL];refine Ĭ (by positivity) ?_ k;have h8:(M:ℝ)*(2*(C/Â n))≤(4*Â n)*(2*(C/Â n)):=Ð Bc (by positivity);refine È h8 (ń ?_);field_simp;ring
lemma qe(t c ε:ℝ){n k:ℕ}(hk:n+1<k):eb t c ε n k=0:=by have h:í k (À (n+1))=∅:=Finset.powersetCard_eq_empty.mpr (by rw[Ĉ];exact hk);simp[eb,h]
lemma gU{c ε:ℝ}(ś:0<ε)(t:ℝ)(n:ℕ):(∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð))=∑' k:ℕ,eb t c ε n k:=by rw[F8 (s:=À (n+2)) (fun k hk=>?_),ij ś t n];exact qe t c ε (by have:=à.not.mp hk;omega)
lemma f_(c:ℝ){ε:ℝ}(ś:0<ε)(t:ℝ)(a:ℕ→ℂ)(pC:∀k:ℕ,Ç (fun n:ℕ=>eb t c ε n k) ì (𝓝 (a k))):Ç (fun n:ℕ=>∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð)) ì (𝓝 (∑' k:ℕ,a k)):=by
 obtain⟨C,hC,NS⟩:=gl c ś;have GW:∀ᶠn:ℕ in ì,(3:ℝ)≤Â n:=A6.Ü.eventually_ge_atTop 3;have wE:∀ᶠn:ℕ in ì,∀k:ℕ,‖eb t c ε n k‖≤(8*C)^k/(Ń k):=by filter_upwards[NS,GW,ϵ 1]with n hn hL nJ k;exact uT t c hC nJ hL hn k
 have ln:zU fun k:ℕ=>(8*C)^k/(Ń k):=Real.summable_pow_div_factorial (8*C);refine(tendsto_tsum_of_dominated_convergence ln pC wE).congr' ?_;filter_upwards with n;exact(gU ś t n).symm
lemma gw(c ε:ℝ)(sx:0<ε)(xY:ε<1)(t:ℝ)(pC:∀k:ℕ,Ç (fun n:ℕ=>eb t c ε n k) ì (𝓝 ((∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ))^k/(Ń k)))):Ç (fun n:ℕ=>∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð)) ì (𝓝 (Complex.exp (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)))):=by
 have no:∀z:ℂ,Complex.exp z=∑' k:ℕ,z^k/(Ń k):=fun z=>by rw[yw,QU]
 rw[no (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ))];exact f_ c sx t _ pC
end B3
namespace B1
lemma aO{M:Type*}[SF M](T:â ℕ)(k:ℕ)(F:â ℕ→ℕ→M):(∑S∈T.powersetCard k,∑j∈T\S,F (insert j S) j)=∑S∈T.powersetCard (k+1),∑j∈S,F S j:=by
 classical
  rw[BI (T.powersetCard k) (fun S=>T\S) (fun S j=>F (insert j S) j),BI (T.powersetCard (k+1)) (fun S=>S) (fun S j=>F S j)];refine Finset.sum_nbij' (i:=fun x:(_:â ℕ)×ℕ=>(⟨insert x.2 x.1,x.2⟩:(_:â ℕ)×ℕ)) (j:=fun y:(_:â ℕ)×ℕ=>(⟨y.1.erase y.2,y.2⟩:(_:â ℕ)×ℕ)) ?_ ?_ ?_ ?_ ?_
  ·rintro⟨S,j⟩hx;rw[p6]at hx⊢;obtain⟨hS,hj⟩:=hx;rw[Ē]at hS;rw[ϑ]at hj;refine⟨Ē.mpr ⟨?_,?_⟩,yE _ _⟩;·exact Finset.insert_subset hj.1 hS.1
   ·rw[Finset.card_insert_of_notMem hj.2,hS.2]
  ·rintro⟨S,j⟩hy;rw[p6]at hy⊢;obtain⟨hS,hj⟩:=hy;rw[Ē]at hS;refine⟨Ē.mpr ⟨?_,?_⟩,?_⟩;·exact(Finset.erase_subset _ _).trans hS.1
   ·rw[a0 hj,hS.2];rfl
   ·exact ϑ.mpr ⟨hS.1 hj,Finset.notMem_erase _ _⟩
  ·rintro⟨S,j⟩hx;rw[p6,ϑ]at hx;simp[g8 hx.2.2]
  ·rintro⟨S,j⟩hy;rw[p6]at hy;simp[z2 hy.2]
  ·rintro⟨S,j⟩_;rfl
lemma qt(T:â ℕ)(m:ℕ)(x:ℕ→ℝ)(hx:∀i,0≤x i):(∑S∈T.powersetCard m,∏i∈S,x i)≤Real.exp (∑i∈T,x i):=by
 classical
  have h1:(∑S∈T.powersetCard m,∏i∈S,x i)≤∑S∈T.powerset,∏i∈S,x i:=by
   refine ş ?_ ?_;·intro S hS;exact Finset.mem_powerset.mpr (Ē.mp hS).1
   ·intro S _ _;exact χ fun i _=>hx i
  have h2:(∑S∈T.powerset,∏i∈S,x i)=∏i∈T,(x i+1):=by rw[Es];simp
  have h3:(∏i∈T,(x i+1))≤∏i∈T,Real.exp (x i):=aR (fun i _=>by have:=hx i;positivity) (fun i _=>by linarith[Real.add_one_le_exp (x i)]);have h4:(∏i∈T,Real.exp (x i))=Real.exp (∑i∈T,x i):=(Real.exp_sum T x).symm;calc(∑S∈T.powersetCard m,∏i∈S,x i)≤∑S∈T.powerset,∏i∈S,x i:=h1
  _=∏i∈T,(x i+1):=h2
  _≤∏i∈T,Real.exp (x i):=h3
  _=Real.exp (∑i∈T,x i):=h4
def pL(T:â ℕ)(μ:ℕ→ℂ)(k:ℕ):ℂ:=∑S∈T.powersetCard k,∏i∈S,μ i
@[simp]lemma Jv(T:â ℕ)(μ:ℕ→ℂ):pL T μ 0=1:=by simp[pL]
lemma xr(T:â ℕ)(μ:ℕ→ℂ)(k:ℕ):(∑j∈T,μ j)*pL T μ k=((k:ℂ)+1)*pL T μ (k+1)+∑S∈T.powersetCard k,∑j∈S,μ j*∏i∈S,μ i:=by
 classical
  have ŷ:∀S∈T.powersetCard k,(∑j∈T,μ j)*∏i∈S,μ i=(∑j∈T\S,∏i∈insert j S,μ i)+∑j∈S,μ j*∏i∈S,μ i:=by
   intro S hS;have Ż:S⊆T:=(Ē.mp hS).1;have S9:(∑j∈T\S,μ j)+∑j∈S,μ j=∑j∈T,μ j:=p5 Ż;have Pa:∀j∈T\S,(∏i∈insert j S,μ i)=μ j*∏i∈S,μ i:=by intro j hj;exact ji (ϑ.mp hj).2
   rw[Û rfl Pa,←S9,add_mul,gs,gs]
  have hL:(∑j∈T,μ j)*pL T μ k=(∑S∈T.powersetCard k,∑j∈T\S,∏i∈insert j S,μ i)+∑S∈T.powersetCard k,∑j∈S,μ j*∏i∈S,μ i:=by rw[pL,ĸ,Û rfl ŷ,Ŕ]
  rw[hL];congr 1;rw[aO T k (fun S _=>∏i∈S,μ i)];rw[pL,ĸ];refine Û rfl ?_;intro S hS;have ĩ:S.card=k+1:=(Ē.mp hS).2;rw[ą,ĩ,Ħ];push_cast;ring
lemma uU(T:â ℕ)(μ:ℕ→ℂ)(k:ℕ):‖∑S∈T.powersetCard k,∑j∈S,μ j*∏i∈S,μ i‖≤(∑j∈T,‖μ j‖^2)*Real.exp (∑j∈T,‖μ j‖):=by
 classical
  rcases aK k with rfl|hk
  ·have:(∑S∈T.powersetCard 0,∑j∈S,μ j*∏i∈S,μ i)=0:=by simp
   rw[this,fD];have h1:(0:ℝ)≤∑j∈T,‖μ j‖^2:=ŭ fun j _=>by positivity
   positivity
  obtain⟨m,rfl⟩:∃m,k=m+1:=⟨k-1,by omega⟩;have dE:‖∑S∈T.powersetCard (m+1),∑j∈S,μ j*∏i∈S,μ i‖≤∑S∈T.powersetCard (m+1),∑j∈S,‖μ j‖^2*∏i∈S.erase j,‖μ i‖:=by refine È (k5 _ _) (æ ?_);intro S _;refine È (k5 _ _) (æ ?_);intro j hj;have fk:(∏i∈S,‖μ i‖)=‖μ j‖*∏i∈S.erase j,‖μ i‖:=(di _ _ hj).symm;rw[cK,yr,fk];exact ń (by ring)
  refine È dE ?_;rw[←aO T m (fun S j=>‖μ j‖^2*∏i∈S.erase j,‖μ i‖)];have r1:∀S∈T.powersetCard m,∀j∈T\S,‖μ j‖^2*∏i∈(insert j S).erase j,‖μ i‖=‖μ j‖^2*∏i∈S,‖μ i‖:=by intro S _ j hj;rw[g8 (ϑ.mp hj).2]
  have ū:(∑S∈T.powersetCard m,∑j∈T\S,‖μ j‖^2*∏i∈(insert j S).erase j,‖μ i‖)≤∑S∈T.powersetCard m,(∑j∈T,‖μ j‖^2)*∏i∈S,‖μ i‖:=by refine æ ?_;intro S hS;rw[Û rfl (r1 S hS),←gs];refine Ð ?_ (χ fun i _=>Ϡ _);exact ş (g7) (fun i _ _=>by positivity)
  refine È ū ?_;rw[←ĸ];refine Ä (qt T m (fun i=>‖μ i‖) (fun i=>Ϡ _)) (ŭ fun j _=>by positivity)
lemma xp{T:ℕ→â ℕ}{μ:ℕ→ℕ→ℂ}{a:ℂ}{M:ℝ}(hM:∀ᶠn:ℕ in ì,(∑j∈T n,‖μ n j‖)≤M)(AT:Ç (fun n:ℕ=>∑j∈T n,μ n j) ì (𝓝 a))(hQ:Ç (fun n:ℕ=>∑j∈T n,‖μ n j‖^2) ì (𝓝 0))(k:ℕ):Ç (fun n:ℕ=>pL (T n) (μ n) k) ì (𝓝 (a^k/(Ń k))):=by
 induction k with
 |zero=>simp
 |succ k ih=>
  have Jl:Ç (fun n:ℕ=>∑S∈(T n).powersetCard k,∑j∈S,μ n j*∏i∈S,μ n i) ì (𝓝 0):=by
   have u3:Ç (fun n:ℕ=>(∑j∈T n,‖μ n j‖^2)*Real.exp M) ì (𝓝 0):=by simpa using hQ.mul_const (Real.exp M)
   refine qB ?_ u3;filter_upwards[hM]with n hn;refine È (uU (T n) (μ n) k) ?_;refine Ä (jE.mpr hn) (ŭ fun j _=>by positivity)
  have Aq:=(AT.mul ih).sub Jl;rw[bZ]at Aq;have Tx:((k:ℂ)+1)≠0:=by have h:((k+1:ℕ):ℂ)≠0:=Gg.mpr (Nat.succ_ne_zero k);simpa using h
  have pD:∀n:ℕ,pL (T n) (μ n) (k+1)=(((∑j∈T n,μ n j)*pL (T n) (μ n) k)-∑S∈(T n).powersetCard k,∑j∈S,μ n j*∏i∈S,μ n i)/((k:ℂ)+1):=by intro n;rw[xr (T n) (μ n) k];field_simp;ring
  have gf:a^(k+1)/(Ń (k+1))=(a*(a^k/(Ń k)))/((k:ℂ)+1):=by have LD:((Ń k:ℕ):ℂ)≠0:=Gg.mpr (Nat.factorial_ne_zero k);rw[Nat.factorial_succ];push_cast;field_simp;ring
  rw[gf];exact Filter.Tendsto.congr (fun n=>(pD n).symm) (Aq.div_const ((k:ℂ)+1))
open B3
def mu(t c ε:ℝ)(n j:ℕ):ℂ:=∫α in Á (0:ℝ) 1,Ġ t c ε n j α
lemma me(t c ε:ℝ)(n j:ℕ):mu t c ε n j=∫α in Á (0:ℝ) 1,∏i∈({j}:â ℕ),Ġ t c ε n i α:=by simp[mu]
lemma wi(t c ε:ℝ){C:ℝ}{n:ℕ}(n0:∀S:â ℕ,unifIoo.real (ė c ε n S)≤(C/Â n)^S.card)(j:ℕ):‖mu t c ε n j‖≤2*(C/Â n):=by have h1:=bn t c ε n ({j}:â ℕ);have h2:=n0 ({j}:â ℕ);rw[rz]at h1 h2;rw[me];simpa using È h1 (Ä h2 (by norm_num))
lemma ky(t c ε:ℝ){n:ℕ}(hn:1≤n){j:ℕ}(hj:b4 n≤j):mu t c ε n j=0:=by rw[me];exact Ϯ t c ε hn ({j}:â ℕ) (Finset.mem_singleton_self j) hj
lemma rD(t c ε:ℝ){C:ℝ}(hC:0<C){n:ℕ}(hn:1≤n)(hL:3≤Â n)(n0:∀S:â ℕ,unifIoo.real (ė c ε n S)≤(C/Â n)^S.card):(∑j∈À (n+1),‖mu t c ε n j‖)≤8*C:=by
 classical
  have gj:(0:ℝ)<Â n:=by linarith
  set M:ℕ:=min (n+1) (b4 n)with hM;have Dr:(∑j∈À (n+1),‖mu t c ε n j‖)=∑j∈À M,‖mu t c ε n j‖:=by
   refine(aS ?_ ?_).symm;·intro j hj;exact à.mpr (Ā (à.mp hj) (n6 _ _))
   ·intro j CN CM;have Ls:j<n+1:=à.mp CN;have Ft:b4 n≤j:=by simp only[hM,à,g2]at CM;omega
    rw[ky t c ε hn Ft,fD]
  rw[Dr];have dE:∀j∈À M,‖mu t c ε n j‖≤2*(C/Â n):=fun j _=>wi t c ε n0 j;refine È (æ dE) ?_;rw[ą,Ĉ,Ħ];have Bc:(M:ℝ)≤4*Â n:=È (by exact_mod_cast au.mpr (l7 (n+1) (b4 n))) (qi hL);have h1:(M:ℝ)*(2*(C/Â n))≤(4*Â n)*(2*(C/Â n)):=Ð Bc (by positivity);refine È h1 (ń ?_);field_simp;ring
lemma tR(t c ε:ℝ){C:ℝ}(hC:0<C){n:ℕ}(hn:1≤n)(hL:3≤Â n)(n0:∀S:â ℕ,unifIoo.real (ė c ε n S)≤(C/Â n)^S.card):(∑j∈À (n+1),‖mu t c ε n j‖^2)≤(2*(C/Â n))*(8*C):=by
 have gj:(0:ℝ)<Â n:=by linarith
 have ū:(∑j∈À (n+1),‖mu t c ε n j‖^2)≤∑j∈À (n+1),(2*(C/Â n))*‖mu t c ε n j‖:=by refine æ ?_;intro j _;have h:=wi t c ε n0 j;have rr:(0:ℝ)≤‖mu t c ε n j‖:=Ϡ _;nlinarith
 refine È ū ?_;rw[←ĸ];exact Ä (rD t c ε hC hn hL n0) (by positivity)
lemma nk(c:ℝ){ε:ℝ}(ś:0<ε)(t:ℝ)(a:ℂ)(k:ℕ)(AT:Ç (fun n:ℕ=>∑j∈À (n+1),mu t c ε n j) ì (𝓝 a))(H9:Ç (fun n:ℕ=>∑S∈í k (À (n+1)),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,mu t c ε n j‖) ì (𝓝 0)):Ç (fun n:ℕ=>eb t c ε n k) ì (𝓝 (a^k/(Ń k))):=by
 classical
  obtain⟨C,hC,NS⟩:=gl c ś;have GW:∀ᶠn:ℕ in ì,(3:ℝ)≤Â n:=A6.Ü.eventually_ge_atTop 3;have hM:∀ᶠn:ℕ in ì,(∑j∈À (n+1),‖mu t c ε n j‖)≤8*C:=by filter_upwards[NS,GW,ϵ 1]with n hn hL nJ;exact rD t c ε hC nJ hL hn
  have hQ:Ç (fun n:ℕ=>∑j∈À (n+1),‖mu t c ε n j‖^2) ì (𝓝 0):=by
   have u3:Ç (fun n:ℕ=>(2*(C/Â n))*(8*C)) ì (𝓝 0):=by have h:Ç (fun n:ℕ=>C/Â n) ì (𝓝 0):=mz ķ A6.Ü;simpa using(h.const_mul (2:ℝ)).mul_const (8*C)
   refine Sv ?_ ?_ u3;·filter_upwards with n;exact ŭ fun j _=>by positivity
   ·filter_upwards[NS,GW,ϵ 1]with n hn hL nJ;exact tR t c ε hC nJ hL hn
  have IJ:Ç (fun n:ℕ=>pL (À (n+1)) (mu t c ε n) k) ì (𝓝 (a^k/(Ń k))):=xp hM AT hQ k;have uc:Ç (fun n:ℕ=>eb t c ε n k-pL (À (n+1)) (mu t c ε n) k) ì (𝓝 0):=by refine qB ?_ H9;filter_upwards with n;rw[eb,pL,←ad];exact k5 _ _
  have h:=uc.add IJ;rw[qA]at h;exact Filter.Tendsto.congr (fun n=>by ring) h
lemma gS(c ε:ℝ)(sx:0<ε)(f2:ε<1)(t:ℝ)(AT:Ç (fun n:ℕ=>∑j∈À (n+1),mu t c ε n j) ì (𝓝 (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ))))(H9:∀k:ℕ,Ç (fun n:ℕ=>∑S∈í k (À (n+1)),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,mu t c ε n j‖) ì (𝓝 0)):Ç (fun n:ℕ=>∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(C0.Ϧ c ε α n:ℂ)*ð)) ì (𝓝 (Complex.exp (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)))):=gw c ε sx f2 t (fun k=>nk c sx t _ k AT (H9 k))
end B1
namespace B4
open B0 A6
def š(ψ:ℝ→ℂ)(c:ℝ)(n j:ℕ):ℂ:=∫α in Á (0:ℝ) 1,Æ {β:ℝ|j∈ÿ c β n} (fun β=>ψ (ú β n j)) α
lemma t3(t c ε:ℝ)(n j:ℕ):B1.mu t c ε n j=š (fun x:ℝ=>Æ (A3.ü ε) (fun y:ℝ=>Complex.exp ((t:ℂ)*(y:ℂ)*ð)-1) x) c n j:=by unfold B1.mu š;refine Ĺ (Ê (fun α=>?_));by_cases hb:j∈ÿ c α n<;>by_cases hs:ú α n j∈A3.ü ε<;>simp[B3.Ġ,B3.Þ,Ý,hb,hs]
lemma q6(c:ℝ){B:Ļ ℝ}(hB:Í B)(n j:ℕ):š (fun x=>Æ B (fun _=>(1:ℂ)) x) c n j=((unifIoo.real (Ý c n B j):ℝ):ℂ):=by
 have hE:Í (Ý c n B j):=Θ c n hB j;have gV:∀α:ℝ,Æ {β:ℝ|j∈ÿ c β n} (fun β=>Æ B (fun _=>(1:ℂ)) (ú β n j)) α=Æ (Ý c n B j) (fun _=>(1:ℂ)) α:=by intro α;by_cases hb:j∈ÿ c α n<;>by_cases hs:ú α n j∈B<;>simp[Ý,hb,hs]
 unfold š;rw[Ĺ (Ê gV),Ľ hE,č,bx,ž];congr 1;simp[Measure.real,unifIoo,Ŋ hE,cq]
lemma uW(c:ℝ){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(hE:∀i,Í (E i))(n j:ℕ):š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j=∑i,w i*((unifIoo.real (Ý c n (E i) j):ℝ):ℂ):=by
 classical
  have gV:∀α:ℝ,Æ {β:ℝ|j∈ÿ c β n} (fun β=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) (ú β n j)) α=∑i,w i*Æ (Ý c n (E i) j) (fun _=>(1:ℂ)) α:=by
   intro α;by_cases hb:j∈ÿ c α n;·rw[Ñ (show α∈{β:ℝ|j∈ÿ c β n}from hb)];refine Û rfl (fun i _=>?_);by_cases hs:ú α n j∈E i<;>simp[Ý,hb,hs]
   ·rw[Ì (show α∉{β:ℝ|j∈ÿ c β n}from hb)];refine(e0 (fun i _=>?_)).symm;rw[Ì (show α∉Ý c n (E i) j from fun h=>hb h.1),mul_zero]
  have hint:∀i:Ķ M,é (fun α:ℝ=>w i*Æ (Ý c n (E i) j) (fun _=>(1:ℂ)) α) (Á (0:ℝ) 1):=by intro i;refine ax ?_ _;exact(Ł (1:ℂ)).indicator (Θ c n (hE i) j)
  unfold š;rw[Ĺ (Ê gV),ī _ (fun i _=>hint i)];refine Û rfl (fun i _=>?_);rw[Î];congr 1;have Rq:=q6 c (hE i) n j;unfold š at Rq;rw[←Rq];refine Ĺ (Ê (fun α=>?_));by_cases hb:j∈ÿ c α n<;>by_cases hs:ú α n j∈E i<;>simp[Ý,hb,hs]
lemma k9(c ε:ℝ){C:ℝ}(V3:0<C){n:ℕ}(hn:1≤n)(hL:3≤Â n)(n0:∀S:â ℕ,unifIoo.real (B3.ė c ε n S)≤(C/Â n)^S.card):(∑j∈À (n+1),unifIoo.real (B3.Þ c ε n j))≤4*C:=by
 classical
  have gj:(0:ℝ)<Â n:=by linarith
  have Ff:∀j:ℕ,B3.ė c ε n ({j}:â ℕ)=B3.Þ c ε n j:=by intro j;simp[B3.ė]
  set M:ℕ:=min (n+1) (B3.b4 n)with hM;have Dr:(∑j∈À (n+1),unifIoo.real (B3.Þ c ε n j))=∑j∈À M,unifIoo.real (B3.Þ c ε n j):=by
   refine(aS ?_ ?_).symm;·intro j hj;exact à.mpr (Ā (à.mp hj) (n6 _ _))
   ·intro j CN CM;have Ls:j<n+1:=à.mp CN;have Ft:B3.b4 n≤j:=by simp only[hM,à,g2]at CM;omega
    rw[Measure.real,B3.j9 c ε n j hn (B3.wo Ft),g4]
  rw[Dr];have dE:∀j∈À M,unifIoo.real (B3.Þ c ε n j)≤C/Â n:=by intro j _;have h:=n0 ({j}:â ℕ);rw[Ff j,rz,Va]at h;exact h
  refine È (æ dE) ?_;rw[ą,Ĉ,Ħ];have Bc:(M:ℝ)≤4*Â n:=È (by exact_mod_cast au.mpr (l7 (n+1) (B3.b4 n))) (B3.qi hL);have Qu:(0:ℝ)≤C/Â n:=by positivity
  refine È (Ð Bc Qu) (ń ?_);field_simp
end B4
namespace A7
open B0 A6 B3
lemma a6(c:ℝ):∃ϯ:ℝ,0<ϯ∧∀ε:ℝ,0<ε→∀ᶠn:ℕ in ì,∀S:â ℕ,unifIoo.real (ė c ε n S)≤(ϯ/(8*ε)/Â n)^S.card:=by
 classical
  obtain⟨ϯ,fT,hC⟩:=ς;refine⟨ϯ,fT,?_⟩;intro ε ś;have h1:∀ᶠn:ℕ in ì,(1:ℝ)≤8*ε*Â n:=by have h:Ç (fun n:ℕ=>8*ε*Â n) ì ì:=ŕ (by positivity) A6.Ü;exact h.eventually_ge_atTop 1
  have h2:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=A6.Ü.eventually_gt_atTop 0;have wN:∀x∈A3.ü ε,ε≤|x|:=fun _ hx=>bE hx;filter_upwards[h1,h2]with n nJ t' S;set k:ℕ:=S.card with hk;set js:Ķ k→ℕ:=fun i=>S.orderEmbOfFin hk.symm i with Rw;set qw:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ k,(fun _:Ķ k=>8*ε*Â n) i≤(ç α (js i):ℝ)}with ug;have sy:bS js:=(S.orderEmbOfFin hk.symm).injective;have aG:(volume qw).toReal≤ϯ^k*∏_i:Ķ k,(8*ε*Â n)⁻¹:=hC k js (fun _=>8*ε*Â n) sy (fun _=>nJ);have Ż:ė c ε n S∩Á (0:ℝ) 1⊆qw:=by rintro α⟨Ŭ,jt⟩;refine⟨jt,fun i=>?_⟩;have aM:α∈Þ c ε n (js i):=d4.mp Ŭ (js i) (S.orderEmbOfFin_mem hk.symm i);exact A6.ϳ c (A3.ü ε) wN t' aM
  have ef:volume qw≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
  have bm:unifIoo.real (ė c ε n S)≤(volume qw).toReal:=by rw[Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć Ż)
  refine È bm (È aG (ń ?_));rw[Į,Ő,ŋ,←b0,nL,←Ų]
lemma a4(c:ℝ){ϯ:ℝ}(hb:∀ε:ℝ,0<ε→∀ᶠn:ℕ in ì,∀S:â ℕ,unifIoo.real (ė c ε n S)≤(ϯ/(8*ε)/Â n)^S.card)(fT:0<ϯ){ε:ℝ}(ś:0<ε):∀ᶠn:ℕ in ì,(∑j∈À (n+1),unifIoo.real (Þ c ε n j))≤ϯ/(2*ε):=by have GW:∀ᶠn:ℕ in ì,(3:ℝ)≤Â n:=A6.Ü.eventually_ge_atTop 3;filter_upwards[hb ε ś,GW,ϵ 1]with n hn hL nJ;have h:=B4.k9 c ε (C:=ϯ/(8*ε)) (by positivity) nJ hL hn;refine È h (ń ?_);field_simp;ring
def psi(t ε:ℝ):ℝ→ℂ:=fun x=>Æ (A3.ü ε) (fun y:ℝ=>Complex.exp ((t:ℂ)*(y:ℂ)*ð)-1) x
lemma q1(t c ε:ℝ)(n j:ℕ):B1.mu t c ε n j=B4.š (psi t ε) c n j:=B4.t3 t c ε n j
lemma ng(t ε:ℝ):á (psi t ε):=by refine qQ ?_ (A3.Ϲ ε);exact(yx.comp (by continuity)).measurable.sub Ö
lemma t2(t x:ℝ):‖Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1‖≤2:=by
 have h1:‖Complex.exp ((t:ℂ)*(x:ℂ)*ð)‖=1:=by
  have:(t:ℂ)*(x:ℂ)*ð=((t*x:ℝ):ℂ)*ð:=by push_cast;ring
  rw[this,cg]
 calc‖Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1‖≤‖Complex.exp ((t:ℂ)*(x:ℂ)*ð)‖+‖(1:ℂ)‖:=yA _ _
 _=2:=by rw[h1];norm_num
lemma od(t ε x:ℝ):‖psi t ε x‖≤2:=by
 unfold psi;by_cases h:x∈A3.ü ε;·rw[Ñ h];exact t2 t x
 ·rw[Ì h];simp
lemma qY(t x y:ℝ):‖(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)-(Complex.exp ((t:ℂ)*(y:ℂ)*ð)-1)‖≤2*|t| *|x-y|:=by
 have tH:(t:ℂ)*(x:ℂ)*ð=(t:ℂ)*(y:ℂ)*ð+((t*(x-y):ℝ):ℂ)*ð:=by push_cast;ring
 have mO:‖Complex.exp ((t:ℂ)*(y:ℂ)*ð)‖=1:=by
  have h:(t:ℂ)*(y:ℂ)*ð=((t*y:ℝ):ℂ)*ð:=by push_cast;ring
  rw[h,cg]
 have Ż:(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)-(Complex.exp ((t:ℂ)*(y:ℂ)*ð)-1)=Complex.exp ((t:ℂ)*(y:ℂ)*ð)*(Complex.exp (((t*(x-y):ℝ):ℂ)*ð)-1):=by rw[tH,qR];ring
 have hz:‖((t*(x-y):ℝ):ℂ)*ð‖=|t| *|x-y|:=by rw[cK,Complex.norm_I,ž,ξ,ß,ſ]
 rw[Ż,cK,mO,aZ];by_cases kc:‖((t*(x-y):ℝ):ℂ)*ð‖≤1;·refine È (Complex.norm_exp_sub_one_le kc) (ń ?_);rw[hz];ring
 ·push_neg at kc;rw[hz]at kc;have h2:‖Complex.exp (((t*(x-y):ℝ):ℂ)*ð)-1‖≤2:=by
   have h1:‖Complex.exp (((t*(x-y):ℝ):ℂ)*ð)‖=1:=cg _;calc‖Complex.exp (((t*(x-y):ℝ):ℂ)*ð)-1‖≤‖Complex.exp (((t*(x-y):ℝ):ℂ)*ð)‖+‖(1:ℂ)‖:=yA _ _
   _=2:=by rw[h1];norm_num
  nlinarith
lemma nv(t:ℝ){ε R η:ℝ}(U_:0<ε)(Ss:ε<R)(xN:0<η):∃(M:ℕ)(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ),(∀i,Í (E i))∧(∀i,E i⊆{x:ℝ|ε< |x|∧|x|≤R})∧(∀i,A8.ű (E i))∧(∀x:ℝ,‖psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x):=by
 classical
  have d3:(0:ℝ)≤|t|:=ċ t;set st:ℝ:=η/(2*(|t|+1))with Cm;have H7:0<st:=by rw[Cm];positivity
  have P3:2*|t| *st≤η:=by rw[Cm,←v5,ď (by positivity)];nlinarith
  set N:ℕ:=⌈R/st⌉₊+1 with xX;have VQ:R≤(N:ℝ)*st:=by
   have h1:R/st≤(⌈R/st⌉₊:ℝ):=bR _;rw[ď H7]at h1;have h2:(⌈R/st⌉₊:ℝ)≤(N:ℝ):=by rw[xX];push_cast;linarith
   nlinarith
  set M:ℕ:=2*N+2 with MC;set A:Ļ ℝ:={x:ℝ|ε< |x|∧|x|≤R}with ul;have Jt:Í A:=by rw[ul];exact(A3.Ϲ ε).inter (fE l9.measurable Ö)
  set ER:Ķ M→ℝ:=fun i=>(((i:ℕ):ℝ)-((N:ℝ)+1))*st with Ak;set yI:Ķ M→ℝ:=fun i=>(((i:ℕ):ℝ)+1-((N:ℝ)+1))*st with Af;refine⟨M,fun i=>Complex.exp ((t:ℂ)*((yI i:ℝ):ℂ)*ð)-1,fun i=>Ą (ER i) (yI i)∩A,fun i=>Ε.inter Jt,fun i x hx=>hx.2,?_,?_⟩;·intro i;have h:=(A8.lj ε R).inter (J:=Ą (ER i) (yI i)) Ni;rw[ul];exact h.finite
  ·intro x;have rr:(0:ℝ)≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x:=by have h1:(0:ℝ)≤Æ (A3.ü ε) (fun _=>(1:ℝ)) x:=ź (fun _ _=>b7) x;have h2:(0:ℝ)≤Æ (A3.ü R) (fun _=>(1:ℝ)) x:=ź (fun _ _=>b7) x;positivity
   by_cases Ou:x∈A
   ·obtain⟨AN,HF⟩:=Ou;have Gl:x∈A3.ü ε:=AN;have KF:∀b:Ķ M,x∈Ą (ER b) (yI b)∩A→((b:ℕ):ℤ)=⌈x/st⌉+(N:ℤ):=by
     intro b hb;obtain⟨vL,IW⟩:=hb.1;have h1:((((b:ℕ):ℤ)-(N:ℤ):ℤ):ℝ)-1<x/st:=by rw[gL H7];push_cast;rw[Ak]at vL;simp only at vL;linarith
     have h2:x/st≤((((b:ℕ):ℤ)-(N:ℤ):ℤ):ℝ):=by rw[ď H7];push_cast;rw[Af]at IW;simp only at IW;linarith
     have:=Int.ceil_eq_iff.mpr ⟨h1,h2⟩;omega
    have L6:-(N:ℤ)≤⌈x/st⌉:=by
     have SW:-R≤x:=neg_le_of_abs_le HF;have Gm:-((N:ℝ))≤x/st:=by rw[Ů H7];nlinarith
     have kB:((-(N:ℤ)-1:ℤ):ℝ)<x/st:=by push_cast;linarith
     have:=Int.lt_ceil.mpr kB;omega
    have L5:⌈x/st⌉≤(N:ℤ):=by
     have SV:x≤R:=le_of_abs_le HF;have Gm:x/st≤(N:ℝ):=by rw[ď H7];nlinarith
     exact Int.ceil_le.mpr (by push_cast;exact Gm)
    have kB:(⌈x/st⌉+(N:ℤ)).toNat<M:=by rw[MC];omega
    set i0:Ķ M:=⟨(⌈x/st⌉+(N:ℤ)).toNat,kB⟩with Iz;have Iy:((i0:ℕ):ℤ)=⌈x/st⌉+(N:ℤ):=by rw[Iz];simp only;omega
    have Ly:((i0:ℕ):ℝ)=(⌈x/st⌉:ℝ)+(N:ℝ):=by have:=kq (fun z:ℤ=>(z:ℝ)) Iy;push_cast at this;exact this
    have Gr:yI i0=(⌈x/st⌉:ℝ)*st:=by rw[Af];simp only[Ly];ring
    have GA:ER i0=((⌈x/st⌉:ℝ)-1)*st:=by rw[Ak];simp only[Ly];ring
    have CD:x∈Ą (ER i0) (yI i0)∩A:=by
     refine⟨⟨?_,?_⟩,AN,HF⟩
     ·rw[GA];have h:(⌈x/st⌉:ℝ)-1<x/st:=by have:=Int.ceil_lt_add_one (x/st);linarith
      calc((⌈x/st⌉:ℝ)-1)*st<(x/st)*st:=k6 h H7
      _=x:=by field_simp
     ·rw[Gr];have h:x/st≤(⌈x/st⌉:ℝ):=Int.le_ceil _;calc x=(x/st)*st:=by field_simp
      _≤(⌈x/st⌉:ℝ)*st:=Ð h H7.le
    have ln:(∑i,(Complex.exp ((t:ℂ)*((yI i:ℝ):ℂ)*ð)-1)*Æ (Ą (ER i) (yI i)∩A) (fun _=>(1:ℂ)) x)=Complex.exp ((t:ℂ)*((yI i0:ℝ):ℂ)*ð)-1:=by
     rw[Finset.sum_eq_single i0];·rw[Ñ CD,ž]
     ·intro b _ hb;have nY:x∉Ą (ER b) (yI b)∩A:=by
       intro aM;have h1:=KF b aM;have:(b:ℕ)=(i0:ℕ):=by omega
       exact hb (Fin.ext this)
      rw[Ì nY,mul_zero]
     ·intro hb;exact absurd (Ŏ i0) hb
    have H':psi t ε x=Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1:=by rw[psi,Ñ Gl]
    have Dg:|x-yI i0|≤ st:=by
     have h1:=CD.1.1;have h2:=CD.1.2;have Ow:yI i0-ER i0=st:=by rw[Gr,GA];ring
     rw[cL];constructor<;>linarith
    have n0:‖psi t ε x-(Complex.exp ((t:ℂ)*((yI i0:ℝ):ℂ)*ð)-1)‖≤η:=by
     rw[H'];refine È (qY t x (yI i0)) ?_;calc 2*|t| *|x-yI i0|≤2*|t| *st:=by exact Ä Dg (by positivity)
     _≤η:=P3
    rw[ln];refine È n0 ?_;have h1:Æ (A3.ü ε) (fun _=>(1:ℝ)) x=1:=Ñ Gl _;have h2:(0:ℝ)≤Æ (A3.ü R) (fun _=>(1:ℝ)) x:=ź (fun _ _=>b7) x;rw[h1,ž];linarith
   ·have ln:(∑i,(Complex.exp ((t:ℂ)*((yI i:ℝ):ℂ)*ð)-1)*Æ (Ą (ER i) (yI i)∩A) (fun _=>(1:ℂ)) x)=0:=by refine e0 (fun i _=>?_);rw[Ì (fun aM=>Ou aM.2),mul_zero]
    rw[ln,bZ];by_cases AN:x∈A3.ü ε
    ·have HF:x∈A3.ü R:=by rw[A3.ü,Č];by_contra hc;push_neg at hc;exact Ou ⟨AN,hc⟩
     have h1:Æ (A3.ü ε) (fun _=>(1:ℝ)) x=1:=Ñ AN _;have h2:Æ (A3.ü R) (fun _=>(1:ℝ)) x=1:=Ñ HF _;rw[h1,h2,ž,ž];have:=od t ε x;linarith
    ·rw[psi,Ì AN,fD];exact rr
lemma Š{S:Ļ ℝ}(hS:Í S):(∫α in Á (0:ℝ) 1,Æ S (fun _=>(1:ℝ)) α)=unifIoo.real S:=by rw[Ľ hS,č,Κ,ž];simp[Measure.real,unifIoo,Ŋ hS,cq]
lemma ĉ{S:Ļ ℝ}(hS:Í S):é (fun α:ℝ=>Æ S (fun _=>(1:ℝ)) α) (Á (0:ℝ) 1) volume:=(Ł (1:ℝ)).indicator hS
lemma fQ(c:ℝ){f:ℝ→ℂ}(hf:á f){K:ℝ}(xx:∀x,‖f x‖≤K)(n j:ℕ):é (fun α:ℝ=>Æ {β:ℝ|j∈ÿ c β n} (fun β=>f (ú β n j)) α) (Á (0:ℝ) 1) volume:=by
 have bm:á (fun α:ℝ=>Æ {β:ℝ|j∈ÿ c β n} (fun β=>f (ú β n j)) α):=qQ (hf.comp (aT n j)) (ϱ c n j);refine ę (M:=K) (by simp[û]) bm.aestronglyMeasurable (Ê fun α=>?_);rw[Ϫ];split_ifs with h;·exact xx _
 ·rw[fD];exact È (Ϡ (f 0)) (xx 0)
lemma pm(c t:ℝ){ε R η:ℝ}{M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(uI:∀i,Í (E i))(gV:∀x:ℝ,‖psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(n j:ℕ):‖B4.š (psi t ε) c n j-B4.š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j‖≤η*unifIoo.real (Þ c ε n j)+2*unifIoo.real (Þ c R n j):=by
 classical
  set σ:ℝ→ℂ:=fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x with JP;have Hv:á σ:=by rw[JP];exact Ď.measurable_sum (fun i _=>Ö.mul ((Ö:á (fun _:ℝ=>(1:ℂ))).indicator (uI i)))
  have Og:∀x,‖σ x‖≤∑i,‖w i‖:=by
   intro x;refine È (k5 _ _) (æ (fun i _=>?_));rw[cK];have:‖Æ (E i) (fun _=>(1:ℂ)) x‖≤1:=by rw[Ϫ];split_ifs<;>simp
   nlinarith[Ϡ (w i),Ϡ (Æ (E i) (fun _=>(1:ℂ)) x)]
  have Jg:=fQ c (ng t ε) (od t ε) n j;have J7:=fQ c Hv Og n j;have uc:B4.š (psi t ε) c n j-B4.š σ c n j=∫α in Á (0:ℝ) 1,(Æ {β:ℝ|j∈ÿ c β n} (fun β=>psi t ε (ú β n j)) α-Æ {β:ℝ|j∈ÿ c β n} (fun β=>σ (ú β n j)) α):=by rw[B4.š,B4.š,←ø Jg J7]
  set G:ℝ→ℝ:=fun α=>η*Æ (Þ c ε n j) (fun _=>(1:ℝ)) α+2*Æ (Þ c R n j) (fun _=>(1:ℝ)) α with hG;have DV:é G (Á (0:ℝ) 1) volume:=by rw[hG];exact((ĉ (Ĝ c ε n j)).const_mul η).add ((ĉ (Ĝ c R n j)).const_mul 2)
  have ON:∀α:ℝ,‖Æ {β:ℝ|j∈ÿ c β n} (fun β=>psi t ε (ú β n j)) α-Æ {β:ℝ|j∈ÿ c β n} (fun β=>σ (ú β n j)) α‖≤G α:=by
   intro α;by_cases hb:α∈{β:ℝ|j∈ÿ c β n}
   ·rw[Ñ hb,Ñ hb];refine È (gV (ú α n j)) (ń ?_);rw[hG];congr 1
    ·congr 1;by_cases hs:ú α n j∈A3.ü ε;·rw[Ñ hs,Ñ (show α∈Þ c ε n j from⟨hb,hs⟩)]
     ·rw[Ì hs,Ì (show α∉Þ c ε n j from fun h=>hs h.2)]
    ·congr 1;by_cases hs:ú α n j∈A3.ü R;·rw[Ñ hs,Ñ (show α∈Þ c R n j from⟨hb,hs⟩)]
     ·rw[Ì hs,Ì (show α∉Þ c R n j from fun h=>hs h.2)]
   ·rw[Ì hb,Ì hb,bZ,fD];have h1:Æ (Þ c ε n j) (fun _=>(1:ℝ)) α=0:=Ì (fun h=>hb h.1) _;have h2:Æ (Þ c R n j) (fun _=>(1:ℝ)) α=0:=Ì (fun h=>hb h.1) _;simp only[hG,h1,h2];norm_num
  rw[uc];refine È (cr _) ?_;have fl:(∫α in Á (0:ℝ) 1,‖Æ {β:ℝ|j∈ÿ c β n} (fun β=>psi t ε (ú β n j)) α-Æ {β:ℝ|j∈ÿ c β n} (fun β=>σ (ú β n j)) α‖)≤∫α in Á (0:ℝ) 1,G α:=aQ (Jg.sub J7).norm DV ON;refine È fl (ń ?_);rw[hG];rw[ϡ ((ĉ (Ĝ c ε n j)).const_mul η) ((ĉ (Ĝ c R n j)).const_mul 2),Î,Î,Š (Ĝ c ε n j),Š (Ĝ c R n j)]
open C1 in lemma h_{ε:ℝ}(ś:0<ε){S:Ļ ℝ}(hS:Í S)(Ż:S⊆{x:ℝ|ε< |x|}):(Ø S).toReal=∫x in S,Ã x:=by have hint:é Ã S volume:=(Ĳ ś).mono_set Ż;rw[Ø,Ĩ _ hS,←af hint (Ê fun x=>ă x),Ž (o7 fun x=>ă x)]
open C1 in lemma lK{ε:ℝ}(ś:0<ε){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(uI:∀i,Í (E i))(np:∀i,E i⊆{x:ℝ|ε< |x|}):(∫x in{x:ℝ|ε< |x|},(∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x)*(Ã x:ℂ))=∑i,w i*(((Ø (E i)).toReal:ℝ):ℂ):=by
 classical
  set T:Ļ ℝ:={x:ℝ|ε< |x|}with hT;have FM:Í T:=C1.Ŧ ε;have Dh:é (fun x:ℝ=>((Ã x:ℝ):ℂ)) T volume:=by exact(Ĳ ś).ofReal
  have tl:∀x:ℝ,(∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x)*(Ã x:ℂ)=∑i,w i*Æ (E i) (fun y:ℝ=>((Ã y:ℝ):ℂ)) x:=by
   intro x;rw[gs];refine Û rfl (fun i _=>?_);by_cases h:x∈E i;·rw[Ñ h,Ñ h];ring
   ·rw[Ì h,Ì h];ring
  rw[Ζ FM (fun x _=>tl x)];rw[ī _ (fun i _=>(Dh.indicator (uI i)).const_mul _)];refine Û rfl (fun i _=>?_);rw[Î,Ľ (uI i),kt (np i),ĳ,h_ ś (uI i) (np i)]
open C1 in lemma rS{ε R:ℝ}(ś:0<ε)(nX:ε≤R):(∫x in{x:ℝ|R< |x|},Ã x)=(∫x in{x:ℝ|ε< |x|},Ã x)-∫x in{x:ℝ|ε< |x|∧|x|≤R},Ã x:=by
 have NW:Í {x:ℝ|ε< |x|∧|x|≤R}:=(Ŧ ε).inter (fE l9.measurable Ö);have MR:Í {x:ℝ|R< |x|}:=Ŧ R;have ŷ:{x:ℝ|ε< |x|}={x:ℝ|ε< |x|∧|x|≤R}∪{x:ℝ|R< |x|}:=by
  ext x;simp only[Č,jD];constructor
  ·intro hx;rcases gF |x| R with h|h;·exact Or.inl ⟨hx,h⟩
   ·exact Or.inr h
  ·rintro(⟨hx,-⟩|hx);·exact hx
   ·linarith
 have wF:vl {x:ℝ|ε< |x|∧|x|≤R} {x:ℝ|R< |x|}:=by rw[pZ];rintro x⟨-,zs⟩Ov;exact absurd Ov (g2.mpr zs)
 have hint:=Ĳ ś;have h1:é Ã {x:ℝ|ε< |x|∧|x|≤R} volume:=hint.mono_set (fun x hx=>hx.1);have h2:é Ã {x:ℝ|R< |x|} volume:=hint.mono_set (fun x hx=>ϻ nX hx);rw[ŷ,setIntegral_union wF MR h1 h2];ring
open C1 in lemma lG{ε:ℝ}(ś:0<ε):Ç (fun m:ℕ=>∫x in{x:ℝ|ε+m< |x|},Ã x) ì (𝓝 0):=by
 set s:ℕ→Ļ ℝ:=fun m=>{x:ℝ|ε< |x|∧|x|≤ε+m}with hs;have OI:∀m,Í (s m):=fun m=>(Ŧ ε).inter (fE l9.measurable Ö);have fl:QX s:=by intro a b ra x hx;refine⟨hx.1,È hx.2 ?_⟩;have:(a:ℝ)≤(b:ℝ):=au.mpr ra;linarith
 have u1:(⋃m,s m)={x:ℝ|ε< |x|}:=by
  ext x;simp only[eZ,Č,hs];constructor;·rintro⟨m,hm,-⟩;exact hm
  ·intro hx;obtain⟨m,hm⟩:=exists_nat_ge (|x|-ε);exact⟨m,hx,by linarith⟩
 have hint:é Ã (⋃m,s m) volume:=by rw[u1];exact Ĳ ś
 have h:=tendsto_setIntegral_of_monotone OI fl hint;rw[u1]at h;have pD:∀m:ℕ,(∫x in{x:ℝ|ε+m< |x|},Ã x)=(∫x in{x:ℝ|ε< |x|},Ã x)-∫x in s m,Ã x:=by
  intro m;have Ol:ε≤ε+m:=by have h0:(0:ℝ)≤(m:ℝ):=Ĕ m;linarith
  exact rS ś Ol
 refine Filter.Tendsto.congr (fun m=>(pD m).symm) ?_;have:=(ķ (x:=(∫x in{x:ℝ|ε< |x|},Ã x)) (f:=(ì:Filter ℕ))).sub h;simpa using this
open C1 in lemma qV(t:ℝ){ε R η:ℝ}(ś:0<ε)(nX:ε≤R){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(uI:∀i,Í (E i))(np:∀i,E i⊆{x:ℝ|ε< |x|})(xN:0≤η)(gV:∀x:ℝ,‖psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x):‖(∑i,w i*(((Ø (E i)).toReal:ℝ):ℂ))-∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)‖≤η*(∫x in{x:ℝ|ε< |x|},Ã x)+2*(∫x in{x:ℝ|R< |x|},Ã x):=by
 classical
  have K4:(∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ))=∫x in{x:ℝ|ε< |x|},psi t ε x*(Ã x:ℂ):=by refine Ζ (Ŧ ε) (fun x hx=>?_);rw[psi,Ñ (show x∈A3.ü ε from hx)]
  rw[K4,←lK ś w E uI np];set T:Ļ ℝ:={x:ℝ|ε< |x|}with hT;set F:Ļ ℝ:={x:ℝ|R< |x|}with hF;have FM:Í T:=Ŧ ε;have MR:Í F:=Ŧ R;have UO:F⊆T:=fun x hx=>ϻ nX hx;have wG:é Ã T volume:=Ĳ ś;set σ:ℝ→ℂ:=fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x with JP;set g:ℝ→ℝ:=fun x=>η*Ã x+2*Æ F (fun y=>Ã y) x with hg;have xR:é g T volume:=by rw[hg];exact(wG.const_mul η).add (((wG.indicator MR)).const_mul 2)
  have Ap:é (fun x=>σ x*(Ã x:ℂ)-psi t ε x*(Ã x:ℂ)) T volume:=by
   refine Ū (xR.const_mul 1|>.congr (Ê (fun x=>aZ (g x)))) ?_ ?_
   ·have Hv:á σ:=by rw[JP];exact Ď.measurable_sum (fun i _=>Ö.mul ((Ö:á (fun _:ℝ=>(1:ℂ))).indicator (uI i)))
    have md:á (fun x:ℝ=>((Ã x:ℝ):ℂ)):=dp.comp Œ;exact((Hv.mul md).sub ((ng t ε).mul md)).aestronglyMeasurable.restrict
   ·filter_upwards[Ź FM]with x hx;rw[←sub_mul,cK,ξ,ß,è (ă x)];have h1:‖σ x-psi t ε x‖≤η+2*Æ F (fun _=>(1:ℝ)) x:=by rw[←F_];have:=gV x;have he:Æ (A3.ü ε) (fun _=>(1:ℝ)) x=1:=Ñ (show x∈A3.ü ε from hx) _;rw[he,ž]at this;have Qk:Æ (A3.ü R) (fun _=>(1:ℝ)) x=Æ F (fun _=>(1:ℝ)) x:=rfl;rw[Qk]at this;simpa using this
    have hd:0≤Ã x:=ă x;have Pe:g x=(η+2*Æ F (fun _=>(1:ℝ)) x)*Ã x:=by
     simp only[hg];by_cases EW:x∈F;·rw[Ñ EW,Ñ EW];ring
     ·rw[Ì EW,Ì EW];ring
    rw[Pe];exact Ð h1 hd
  have Ż:(∫x in T,σ x*(Ã x:ℂ))-∫x in T,psi t ε x*(Ã x:ℂ)=∫x in T,(σ x*(Ã x:ℂ)-psi t ε x*(Ã x:ℂ)):=by
   have Jg:é (fun x=>psi t ε x*(Ã x:ℂ)) T volume:=by
    refine Ū (wG.const_mul 2) ?_ ?_;·exact((ng t ε).mul (dp.comp Œ)).aestronglyMeasurable.restrict
    ·filter_upwards with x;rw[cK,ξ,ß,è (ă x)];exact Ð (od t ε x) (ă x)
   have J7:é (fun x=>σ x*(Ã x:ℂ)) T volume:=by have PH:=Ap.add Jg;exact PH.congr (Ê (fun x=>by simp only[N7];ring))
   exact(ø J7 Jg).symm
  rw[Ż];refine È (cr _) ?_;have fl:(∫x in T,‖σ x*(Ã x:ℂ)-psi t ε x*(Ã x:ℂ)‖)≤∫x in T,g x:=by
   refine aQ Ap.norm xR ?_;intro x;show‖σ x*(Ã x:ℂ)-psi t ε x*(Ã x:ℂ)‖≤g x;by_cases hx:x∈T
   ·rw[←sub_mul,cK,ξ,ß,è (ă x)];have h1:‖σ x-psi t ε x‖≤η+2*Æ F (fun _=>(1:ℝ)) x:=by rw[←F_];have hh:=gV x;have he:Æ (A3.ü ε) (fun _=>(1:ℝ)) x=1:=Ñ (show x∈A3.ü ε from hx) _;rw[he,ž]at hh;rw[neg_sub];exact hh
    have Pe:g x=(η+2*Æ F (fun _=>(1:ℝ)) x)*Ã x:=by
     simp only[hg];by_cases EW:x∈F;·rw[Ñ EW,Ñ EW];ring
     ·rw[Ì EW,Ì EW];ring
    rw[Pe];exact Ð h1 (ă x)
   ·have h0:σ x=0:=by rw[JP];refine e0 (fun i _=>?_);rw[Ì (fun aM=>hx (np i aM)),mul_zero]
    have JV:psi t ε x=0:=by rw[psi,Ì (show x∉A3.ü ε from hx)]
    have hd:0≤Ã x:=ă x;have h2:(0:ℝ)≤Æ F (fun y=>Ã y) x:=ź (fun y _=>ă y) x;have h3:(0:ℝ)≤η*Ã x:=ō xN hd;simp only[h0,JV,zero_mul,bZ,fD,hg];linarith
  refine È fl (ń ?_);rw[hg,ϡ (wG.const_mul η) ((wG.indicator MR).const_mul 2),Î,Î,Ľ MR,kt UO]
end A7
namespace D0
open B0 A6 B2 B3 B9
lemma uo(c:ℝ){δ:ℝ}(bF:0<δ):∃K:ℝ,0≤K∧∀ᶠn:ℕ in ì,∀B:Ļ ℝ,(∀y∈B,δ≤|y|)→(∑j∈À (n+1),unifIoo.real (Ý c n B j))≤K:=by
 classical
  obtain⟨ϯ,fT,n0⟩:=A7.a6 c;refine⟨ϯ/(2*(δ/2)),by positivity,?_⟩;filter_upwards[A7.a4 c n0 fT (half_pos bF)]with n hn B hB;refine È (æ (fun j _=>?_)) hn;refine nG ?_ (iR _ _);intro α Ŭ;refine⟨Ŭ.1,?_⟩;have h:=hB _ Ŭ.2;have:δ/2< |ú α n j|:=by linarith
  exact this
end D0
namespace D8
open B0 A6 B2 B3 B9 D0
def ħ(c:ℝ){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(n j:ℕ)(α:ℝ):ℂ:=∑i,w i*Æ (Ý c n (E i) j) (fun _=>(1:ℂ)) α
lemma sS(c:ℝ){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(n j:ℕ)(α:ℝ):ħ c w E n j α=Æ {β:ℝ|j∈ÿ c β n} (fun β=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) (ú β n j)) α:=by
 classical
  by_cases hb:j∈ÿ c α n;·rw[Ñ (show α∈{β:ℝ|j∈ÿ c β n}from hb)];refine Û rfl (fun i _=>?_);by_cases hs:ú α n j∈E i<;>simp[ħ,Ý,hb,hs]
  ·rw[Ì (show α∉{β:ℝ|j∈ÿ c β n}from hb)];refine e0 (fun i _=>?_);rw[Ì (show α∉Ý c n (E i) j from fun h=>hb h.1),mul_zero]
lemma q2(c:ℝ){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(hE:∀i,Í (E i))(n j:ℕ):á (ħ c w E n j):=by refine kZ _ (fun i _=>?_);exact(Ö.indicator (Θ c n (hE i) j)).const_mul _
lemma s8{t ε R η:ℝ}(nX:ε≤R)(xN:η≤1){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(gV:∀x:ℝ,‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(x:ℝ):‖∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤5*Æ (A3.ü ε) (fun _=>(1:ℝ)) x:=by
 classical
  have h:=gV x;by_cases hx:x∈A3.ü ε
  ·rw[Ñ hx];have h1:‖A7.psi t ε x‖≤2:=A7.od t ε x;have h2:Æ (A3.ü R) (fun _=>(1:ℝ)) x≤1:=by rw[Ϫ];split_ifs<;>norm_num
   have h3:‖∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤‖A7.psi t ε x‖+‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖:=by have:=yA (A7.psi t ε x) (A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x);simpa using this
   rw[Ñ hx]at h;nlinarith
  ·have HF:x∉A3.ü R:=by intro hR;exact hx (ϻ nX hR)
   have H':A7.psi t ε x=0:=Ì hx _;rw[Ì hx,Ì HF,H']at h;simp only[F6,F_,mul_zero,kr]at h;rw[Ì hx];simp only[mul_zero];exact h
lemma nc{t ε R η:ℝ}(nX:ε≤R)(xN:η≤1){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(gV:∀x:ℝ,‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(c:ℝ)(n j:ℕ)(α:ℝ):‖ħ c w E n j α‖≤5*Æ (Þ c ε n j) (fun _=>(1:ℝ)) α:=by
 rw[sS];by_cases hb:j∈ÿ c α n
 ·rw[Ñ (show α∈{β:ℝ|j∈ÿ c β n}from hb)];refine È (s8 nX xN w E gV (ú α n j)) ?_;refine Ä (ń ?_) (by norm_num);by_cases hs:ú α n j∈A3.ü ε;·rw[Ñ hs,Ñ (show α∈Þ c ε n j from⟨hb,hs⟩)]
  ·rw[Ì hs,Ì (show α∉Þ c ε n j from fun h=>hs h.2)]
 ·rw[Ì (show α∉{β:ℝ|j∈ÿ c β n}from hb),fD];refine ō (by norm_num) (ź (fun _ _=>by norm_num) α)
lemma dk{t ε R η:ℝ}(nW:0≤η){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(gV:∀x:ℝ,‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(c:ℝ)(n j:ℕ)(α:ℝ):‖Ġ t c ε n j α-ħ c w E n j α‖≤η*Æ (Þ c ε n j) (fun _=>(1:ℝ)) α+2*Æ (Þ c R n j) (fun _=>(1:ℝ)) α:=by
 rw[sS];by_cases hb:j∈ÿ c α n
 ·rw[Ñ (show α∈{β:ℝ|j∈ÿ c β n}from hb)];have hj:Ġ t c ε n j α=A7.psi t ε (ú α n j):=by
   unfold Ġ A7.psi;by_cases hs:ú α n j∈A3.ü ε;·rw[Ñ (show α∈Þ c ε n j from⟨hb,hs⟩),Ñ hs]
   ·rw[Ì (show α∉Þ c ε n j from fun h=>hs h.2),Ì hs]
  rw[hj];refine È (gV (ú α n j)) (ń ?_);have h1:Æ (A3.ü ε) (fun _=>(1:ℝ)) (ú α n j)=Æ (Þ c ε n j) (fun _=>(1:ℝ)) α:=by
   by_cases hs:ú α n j∈A3.ü ε;·rw[Ñ hs,Ñ (show α∈Þ c ε n j from⟨hb,hs⟩)]
   ·rw[Ì hs,Ì (show α∉Þ c ε n j from fun h=>hs h.2)]
  have h2:Æ (A3.ü R) (fun _=>(1:ℝ)) (ú α n j)=Æ (Þ c R n j) (fun _=>(1:ℝ)) α:=by
   by_cases hs:ú α n j∈A3.ü R;·rw[Ñ hs,Ñ (show α∈Þ c R n j from⟨hb,hs⟩)]
   ·rw[Ì hs,Ì (show α∉Þ c R n j from fun h=>hs h.2)]
  rw[h1,h2]
 ·rw[Ì (show α∉{β:ℝ|j∈ÿ c β n}from hb),b9 (fun h=>hb h.1),bZ,fD];have h1:(0:ℝ)≤η*Æ (Þ c ε n j) (fun _=>(1:ℝ)) α:=ō nW (ź (fun _ _=>by norm_num) α);have h2:(0:ℝ)≤2*Æ (Þ c R n j) (fun _=>(1:ℝ)) α:=ō (by norm_num) (ź (fun _ _=>by norm_num) α);linarith
lemma tW{k:ℕ}(A:Ķ k→Ļ ℝ)(α:ℝ):(∏Ô,Æ (A Ô) (fun _=>(1:ℂ)) α)=Æ (⋂Ô,A Ô) (fun _=>(1:ℂ)) α:=by
 classical
  by_cases h:∀Ô,α∈A Ô;·rw[Ñ (ł.mpr h)];refine AG (fun Ô _=>?_);exact Ñ (h Ô) _
  ·push_neg at h;obtain⟨cW,z_⟩:=h;rw[Ì (fun hh=>z_ (ł.mp hh cW))];exact en (Ŏ cW) (Ì z_ _)
lemma s6{k:ℕ}(c:ℝ){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(n:ℕ)(g:Ķ k→ℕ)(α:ℝ):(∏Ô,ħ c w E n (g Ô) α)=∑u:Ķ k→Ķ M,(∏Ô,w (u Ô))*Æ (⋂Ô,Ý c n (E (u Ô)) (g Ô)) (fun _=>(1:ℂ)) α:=by classical have h1:(∏Ô,ħ c w E n (g Ô) α)=∑u∈cS (fun _:Ķ k=>(Ď:â (Ķ M))),∏Ô,w (u Ô)*Æ (Ý c n (E (u Ô)) (g Ô)) (fun _=>(1:ℂ)) α:=lD _ _;rw[h1,rn];refine Û rfl (fun u _=>?_);rw[ct,tW]
lemma ee{S:Ļ ℝ}(hS:Í S):é (fun α:ℝ=>Æ S (fun _=>(1:ℂ)) α) (Á (0:ℝ) 1) volume:=(Ł (1:ℂ)).indicator hS
lemma ew{S:Ļ ℝ}(hS:Í S):(∫α in Á (0:ℝ) 1,Æ S (fun _=>(1:ℂ)) α)=((unifIoo.real S:ℝ):ℂ):=by rw[Ľ hS,č,bx,ž];congr 1;simp[Measure.real,unifIoo,Ŋ hS,cq]
lemma oO{k:ℕ}(c:ℝ){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(hE:∀i,Í (E i))(n:ℕ)(g:Ķ k→ℕ):(∫α in Á (0:ℝ) 1,∏Ô,ħ c w E n (g Ô) α)=∑u:Ķ k→Ķ M,(∏Ô,w (u Ô))*((unifIoo.real (⋂Ô,Ý c n (E (u Ô)) (g Ô)):ℝ):ℂ):=by classical have bm:∀u:Ķ k→Ķ M,Í (⋂Ô,Ý c n (E (u Ô)) (g Ô)):=fun u=>kb (fun Ô=>Θ c n (hE (u Ô)) (g Ô));rw[Ĺ (Ê (fun α=>s6 c w E n g α)),ī _ (fun u _=>(ee (bm u)).const_mul _)];refine Û rfl (fun u _=>?_);rw[Î,ew (bm u)]
lemma ss(c:ℝ){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(hE:∀i,Í (E i))(n j:ℕ):(∫α in Á (0:ℝ) 1,ħ c w E n j α)=∑i,w i*((unifIoo.real (Ý c n (E i) j):ℝ):ℂ):=by classical simp only[ħ];rw[ī _ (fun i _=>(ee (Θ c n (hE i) j)).const_mul _)];refine Û rfl (fun i _=>?_);rw[Î,ew (Θ c n (hE i) j)]
lemma oF{k:ℕ}(c:ℝ){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(hE:∀i,Í (E i))(n:ℕ)(g:Ķ k→ℕ):(∏Ô,∫α in Á (0:ℝ) 1,ħ c w E n (g Ô) α)=∑u:Ķ k→Ķ M,(∏Ô,w (u Ô))*∏Ô,((unifIoo.real (Ý c n (E (u Ô)) (g Ô)):ℝ):ℂ):=by classical have h1:(∏Ô,∫α in Á (0:ℝ) 1,ħ c w E n (g Ô) α)=∏Ô,∑i,w i*((unifIoo.real (Ý c n (E i) (g Ô)):ℝ):ℂ):=ϓ rfl (fun Ô _=>ss c w hE n (g Ô));rw[h1,lD,rn];refine Û rfl (fun u _=>?_);rw[ct]
lemma s9{k:ℕ}(c:ℝ){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(hE:∀i,Í (E i))(n:ℕ)(g:Ķ k→ℕ):‖(∫α in Á (0:ℝ) 1,∏Ô,ħ c w E n (g Ô) α)-∏Ô,∫α in Á (0:ℝ) 1,ħ c w E n (g Ô) α‖≤∑u:Ķ k→Ķ M,(∏Ô,‖w (u Ô)‖)*|unifIoo.real (⋂Ô,Ý c n (E (u Ô)) (g Ô))-∏Ô,unifIoo.real (Ý c n (E (u Ô)) (g Ô))|:=by
 classical
  rw[oO c w hE n g,oF c w hE n g,←ad];refine È (k5 _ _) (æ (fun u _=>?_));have K0:((unifIoo.real (⋂Ô,Ý c n (E (u Ô)) (g Ô)):ℝ):ℂ)-∏Ô,((unifIoo.real (Ý c n (E (u Ô)) (g Ô)):ℝ):ℂ)=(((unifIoo.real (⋂Ô,Ý c n (E (u Ô)) (g Ô))-∏Ô,unifIoo.real (Ý c n (E (u Ô)) (g Ô)):ℝ)):ℂ):=by push_cast;ring
  rw[←vr,K0,cK,ξ,ß,yr]
lemma oE{β:Type*}[CommMonoid β]{k:ℕ}{S:â ℕ}(h:S.card=k)(F:ℕ→β):(∏i:Ķ k,F (S.orderEmbOfFin h i))=∏j∈S,F j:=by
 classical
  rw[←kd (f:=F) (g:=fun i:Ķ k=>(S.orderEmbOfFin h i)) (fun x _ y _ tH=>(S.orderEmbOfFin h).injective tH)];congr 1;have gg:((Ď.image (fun i:Ķ k=>(S.orderEmbOfFin h i)):â ℕ):Ļ ℕ)=(S:Ļ ℕ):=by rw[BR,Et,JF];exact S.range_orderEmbOfFin h
  exact_mod_cast gg
lemma oX(c:ℝ):∃ϯ:ℝ,0<ϯ∧∀ε:ℝ,0<ε→∀ᶠn:ℕ in ì,∀s5:ℕ→ℝ,(∀j,ε≤ s5 j)→∀S:â ℕ,unifIoo.real (⋂j∈S,Þ c (s5 j) n j)≤∏j∈S,(ϯ/(8*s5 j)/Â n):=by
 classical
  obtain⟨ϯ,fT,hC⟩:=ς;refine⟨ϯ,fT,?_⟩;intro ε ś;have h1:∀ᶠn:ℕ in ì,(1:ℝ)≤8*ε*Â n:=by have h:Ç (fun n:ℕ=>8*ε*Â n) ì ì:=ŕ (by positivity) A6.Ü;exact h.eventually_ge_atTop 1
  have h2:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=A6.Ü.eventually_gt_atTop 0;filter_upwards[h1,h2]with n nJ t' s5 Cq S;set k:ℕ:=S.card with hk;set js:Ķ k→ℕ:=fun i=>S.orderEmbOfFin hk.symm i with Rw;set A:Ķ k→ℝ:=fun i=>8*s5 (js i)*Â n with hA;have sy:bS js:=(S.orderEmbOfFin hk.symm).injective;have G9:∀i,1≤A i:=by
   intro i;have h:=Cq (js i);have th:8*ε*Â n≤8*s5 (js i)*Â n:=by nlinarith
   simp only[hA];linarith
  set qw:Ļ ℝ:={α:ℝ|α∈Á (0:ℝ) 1∧∀i:Ķ k,A i≤(ç α (js i):ℝ)}with ug;have aG:(volume qw).toReal≤ϯ^k*∏i,(A i)⁻¹:=hC k js A sy G9;have Ż:(⋂j∈S,Þ c (s5 j) n j)∩Á (0:ℝ) 1⊆qw:=by rintro α⟨Ŭ,jt⟩;refine⟨jt,fun i=>?_⟩;have aM:α∈Þ c (s5 (js i)) n (js i):=d4.mp Ŭ (js i) (S.orderEmbOfFin_mem hk.symm i);have wN:∀x∈A3.ü (s5 (js i)),s5 (js i)≤|x|:=fun _ hx=>bE hx;exact A6.ϳ c (A3.ü (s5 (js i))) wN t' aM
  have ef:volume qw≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
  have bm:unifIoo.real (⋂j∈S,Þ c (s5 j) n j)≤(volume qw).toReal:=by rw[Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć Ż)
  refine È bm (È aG (ń ?_));have ū:ϯ^k*∏i,(A i)⁻¹=∏i:Ķ k,(ϯ*(A i)⁻¹):=by rw[ct,Į,Ő,ŋ]
  rw[ū];have LI:(∏i:Ķ k,(ϯ*(8*s5 (js i)*Â n)⁻¹))=∏j∈S,(ϯ*(8*s5 j*Â n)⁻¹):=oE hk.symm (fun j=>ϯ*(8*s5 j*Â n)⁻¹);simp only[hA];rw[LI];refine ϓ rfl (fun j _=>?_);rw[nL,Ų]
lemma p9(T:â ℕ)(A:ℕ→Ļ ℝ)(α:ℝ):(∏j∈T,Æ (A j) (fun _=>(1:ℝ)) α)=Æ (⋂j∈T,A j) (fun _=>(1:ℝ)) α:=by
 classical
  by_cases h:∀j∈T,α∈A j;·rw[Ñ (d4.mpr h)];exact AG (fun j hj=>Ñ (h j hj) _)
  ·push_neg at h;obtain⟨Of,CL,GC⟩:=h;rw[Ì (fun hh=>GC (d4.mp hh Of CL))];exact en CL (Ì GC _)
def mF{n k:ℕ}{S:â ℕ}(Ż:S⊆À (n+1))(ĩ:S.card=k):Ķ k↪(À (n+1):â ℕ):=⟨fun Ô=>⟨S.orderEmbOfFin ĩ Ô,Ż (S.orderEmbOfFin_mem ĩ Ô)⟩,fun a b ra=>(S.orderEmbOfFin ĩ).injective (by simpa using kq Subtype.val ra)⟩
@[simp]lemma Bn{n k:ℕ}{S:â ℕ}(Ż:S⊆À (n+1))(ĩ:S.card=k)(Ô:Ķ k):ë (mF Ż ĩ) Ô=S.orderEmbOfFin ĩ Ô:=rfl
lemma qn{n k:ℕ}{S:â ℕ}(Ż:S⊆À (n+1))(ĩ:S.card=k):Ď.image (ë (mF Ż ĩ))=S:=by
 classical
  have gg:((Ď.image (ë (mF Ż ĩ)):â ℕ):Ļ ℕ)=(S:Ļ ℕ):=by rw[BR,Et,JF];exact S.range_orderEmbOfFin ĩ
  exact_mod_cast gg
lemma mE{n k:ℕ}{T:â ℕ}(hT:T⊆À (n+1))(G:â ℕ→ℝ)(F:(Ķ k↪(À (n+1):â ℕ))→ℝ)(hF:∀f,0≤F f)(UM:∀S∈í k T,∃f:Ķ k↪(À (n+1):â ℕ),Ď.image (ë f)=S∧G S≤F f):(∑S∈í k T,G S)≤∑f,F f:=by
 classical
  have yP:∀f∈(Ď:â (Ķ k↪(À (n+1):â ℕ))),Ď.image (ë f)∈í k (À (n+1)):=by intro f _;rw[Ē];refine⟨?_,B2.mw f⟩;intro x hx;obtain⟨Ô,_,rfl⟩:=ζ.mp hx;exact(f Ô).2
  have Pj:=Finset.sum_fiberwise_of_maps_to yP F;have Fd:í k T⊆í k (À (n+1)):=by intro S hS;rw[Ē]at hS⊢;exact⟨fun x hx=>hT (hS.1 hx),hS.2⟩
  calc(∑S∈í k T,G S)≤∑S∈í k T,∑f∈Ď.filter (fun f=>Ď.image (ë f)=S),F f:=by refine æ (fun S hS=>?_);obtain⟨f,TM,UL⟩:=UM S hS;refine È UL (zl (f:=F) (fun g _=>hF g) ?_);exact ê.mpr ⟨Ŏ f,TM⟩
  _≤∑S∈í k (À (n+1)),∑f∈Ď.filter (fun f=>Ď.image (ë f)=S),F f:=by refine ş Fd (fun S _ _=>?_);exact ŭ (fun f _=>hF f)
  _=∑f,F f:=Pj
lemma i_(A B:Ļ ℝ)(α:ℝ):Æ A (fun _=>(1:ℝ)) α*Æ B (fun _=>(1:ℝ)) α=Æ (A∩B) (fun _=>(1:ℝ)) α:=by classical by_cases hA:α∈A<;>by_cases hB:α∈B<;>simp[Ñ,Ì,hA,hB,į]
lemma fd(t c ε:ℝ)(n j:ℕ)(α:ℝ):‖Ġ t c ε n j α‖≤5*Æ (Þ c ε n j) (fun _=>(1:ℝ)) α:=by
 classical
  by_cases h:α∈Þ c ε n j;·rw[Ñ h];have:=nd t c ε n j α;linarith
  ·rw[b9 h,fD,Ì h];norm_num
def ϕ(c ε R:ℝ)(n:ℕ)(S:â ℕ)(i:ℕ):Ļ ℝ:=(⋂j∈S.erase i,Þ c ε n j)∩Þ c R n i
lemma b3(c ε R:ℝ)(n:ℕ)(S:â ℕ)(i:ℕ):Í (ϕ c ε R n S i):=(jg (S.erase i).countable_toSet (fun j _=>Ĝ c ε n j)).inter (Ĝ c R n i)
lemma er{t ε R η:ℝ}(nW:0≤η)(nX:ε≤R)(xv:η≤1){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(gV:∀x:ℝ,‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(c:ℝ)(n:ℕ)(S:â ℕ)(α:ℝ):‖(∏j∈S,Ġ t c ε n j α)-∏j∈S,ħ c w E n j α‖≤∑i∈S,(5:ℝ)^(S.card-1)*(η*Æ (ė c ε n S) (fun _=>(1:ℝ)) α+2*Æ (ϕ c ε R n S i) (fun _=>(1:ℝ)) α):=by
 classical
  have HU:=B9.fy (K:=ℂ) S (fun j=>Ġ t c ε n j α) (fun j=>ħ c w E n j α) (fun j=>5*Æ (Þ c ε n j) (fun _=>(1:ℝ)) α) (fun j _=>fd t c ε n j α) (fun j _=>nc nX xv w E gV c n j α);refine È HU (æ (fun i hi=>?_));have ĩ:(S.erase i).card=S.card-1:=a0 hi;have fk:(∏j∈S.erase i,5*Æ (Þ c ε n j) (fun _=>(1:ℝ)) α)=(5:ℝ)^(S.card-1)*Æ (⋂j∈S.erase i,Þ c ε n j) (fun _=>(1:ℝ)) α:=by rw[ct,Į,ĩ,p9]
  rw[fk];have LR:=dk nW w E gV c n i α;have Ry:(0:ℝ)≤Æ (⋂j∈S.erase i,Þ c ε n j) (fun _=>(1:ℝ)) α:=ź (fun _ _=>by norm_num) α;have th:(5:ℝ)^(S.card-1)*Æ (⋂j∈S.erase i,Þ c ε n j) (fun _=>(1:ℝ)) α*‖Ġ t c ε n i α-ħ c w E n i α‖≤(5:ℝ)^(S.card-1)*Æ (⋂j∈S.erase i,Þ c ε n j) (fun _=>(1:ℝ)) α*(η*Æ (Þ c ε n i) (fun _=>(1:ℝ)) α+2*Æ (Þ c R n i) (fun _=>(1:ℝ)) α):=by refine Ä LR (by positivity)
  refine È th (ń ?_);have hS:(⋂j∈S.erase i,Þ c ε n j)∩Þ c ε n i=ė c ε n S:=by
   rw[ė];ext β;simp only[į,ł,Finset.mem_erase];constructor
   ·rintro⟨h1,h2⟩j hj;by_cases Rx:j=i;·subst Rx;exact h2
    ·exact h1 j ⟨Rx,hj⟩
   ·intro h;exact⟨fun j hj=>h j hj.2,h i hi⟩
  calc(5:ℝ)^(S.card-1)*Æ (⋂j∈S.erase i,Þ c ε n j) (fun _=>(1:ℝ)) α*(η*Æ (Þ c ε n i) (fun _=>(1:ℝ)) α+2*Æ (Þ c R n i) (fun _=>(1:ℝ)) α)=(5:ℝ)^(S.card-1)*(η*(Æ (⋂j∈S.erase i,Þ c ε n j) (fun _=>(1:ℝ)) α*Æ (Þ c ε n i) (fun _=>(1:ℝ)) α)+2*(Æ (⋂j∈S.erase i,Þ c ε n j) (fun _=>(1:ℝ)) α*Æ (Þ c R n i) (fun _=>(1:ℝ)) α)):=by ring
  _=(5:ℝ)^(S.card-1)*(η*Æ (ė c ε n S) (fun _=>(1:ℝ)) α+2*Æ (ϕ c ε R n S i) (fun _=>(1:ℝ)) α):=by rw[i_,i_,hS,ϕ]
lemma oG(c:ℝ){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(n j:ℕ)(α:ℝ):‖ħ c w E n j α‖≤∑i,‖w i‖:=by
 classical
  refine È (k5 _ _) (æ (fun i _=>?_));rw[cK];refine È (Ä ?_ (Ϡ (w i))) (ń (ž _));by_cases h:α∈Ý c n (E i) j;·rw[Ñ h,norm_one]
  ·rw[Ì h,fD];norm_num
lemma fi(c:ℝ){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(hE:∀i,Í (E i))(n:ℕ)(S:â ℕ):é (fun α:ℝ=>∏j∈S,ħ c w E n j α) (Á (0:ℝ) 1) volume:=by classical have bm:á (fun α:ℝ=>∏j∈S,ħ c w E n j α):=e8 _ (fun j _=>q2 c w hE n j);refine ę (M:=(∑i,‖w i‖)^S.card) (by simp[û]) bm.aestronglyMeasurable (Ê fun α=>?_);rw[yr];refine È (aR (fun j _=>Ϡ _) (fun j _=>oG c w E n j α)) ?_;rw[Į]
lemma oS(c ε R η:ℝ)(n:ℕ)(S:â ℕ):é (fun α:ℝ=>∑i∈S,(5:ℝ)^(S.card-1)*(η*Æ (ė c ε n S) (fun _=>(1:ℝ)) α+2*Æ (ϕ c ε R n S i) (fun _=>(1:ℝ)) α)) (Á (0:ℝ) 1) volume:=by
 classical
  refine ϰ _ (fun i _=>?_);refine ax ?_ _;refine Integrable.add (ax ?_ _) (ax ?_ _);·exact A7.ĉ (Ϝ c ε n S)
  ·exact A7.ĉ (b3 c ε R n S i)
lemma rT(c ε R η:ℝ)(n:ℕ)(S:â ℕ):(∫α in Á (0:ℝ) 1,∑i∈S,(5:ℝ)^(S.card-1)*(η*Æ (ė c ε n S) (fun _=>(1:ℝ)) α+2*Æ (ϕ c ε R n S i) (fun _=>(1:ℝ)) α))=∑i∈S,(5:ℝ)^(S.card-1)*(η*unifIoo.real (ė c ε n S)+2*unifIoo.real (ϕ c ε R n S i)):=by
 classical
  rw[ī _ (fun i _=>?_)];·refine Û rfl (fun i _=>?_);rw[Î,ϡ (ax (A7.ĉ (Ϝ c ε n S)) _) (ax (A7.ĉ (b3 c ε R n S i)) _),Î,Î,A7.Š (Ϝ c ε n S),A7.Š (b3 c ε R n S i)]
  ·refine ax ?_ _;refine Integrable.add (ax ?_ _) (ax ?_ _);·exact A7.ĉ (Ϝ c ε n S)
   ·exact A7.ĉ (b3 c ε R n S i)
lemma qW{t ε R η:ℝ}(nW:0≤η)(nX:ε≤R)(xv:η≤1){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(uI:∀i,Í (E i))(gV:∀x:ℝ,‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(c:ℝ)(n:ℕ)(S:â ℕ):‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∫α in Á (0:ℝ) 1,∏j∈S,ħ c w E n j α‖≤∑i∈S,(5:ℝ)^(S.card-1)*(η*unifIoo.real (ė c ε n S)+2*unifIoo.real (ϕ c ε R n S i)):=by classical rw[←ø (cn t c ε n S) (fi c w uI n S)];refine È (dn (oS c ε R η n S) (Ê (fun α=>er nW nX xv w E gV c n S α))) (ń (rT c ε R η n S))
lemma pA(t c ε:ℝ)(n j:ℕ):é (fun α:ℝ=>Ġ t c ε n j α) (Á (0:ℝ) 1) volume:=by have h:=cn t c ε n ({j}:â ℕ);simpa using h
lemma pz(c:ℝ){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(hE:∀i,Í (E i))(n j:ℕ):é (fun α:ℝ=>ħ c w E n j α) (Á (0:ℝ) 1) volume:=by have h:=fi c w hE n ({j}:â ℕ);simpa using h
lemma vG(t c ε:ℝ)(n j:ℕ):‖B1.mu t c ε n j‖≤5*unifIoo.real (Þ c ε n j):=by have h:=dn ((A7.ĉ (Ĝ c ε n j)).const_mul 5) (Ê (fun α=>fd t c ε n j α));refine È h (ń ?_);rw[Î,A7.Š (Ĝ c ε n j)]
lemma jL{t ε R η:ℝ}(nX:ε≤R)(xv:η≤1){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(gV:∀x:ℝ,‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(c:ℝ)(n j:ℕ):‖∫α in Á (0:ℝ) 1,ħ c w E n j α‖≤5*unifIoo.real (Þ c ε n j):=by have h:=dn ((A7.ĉ (Ĝ c ε n j)).const_mul 5) (Ê (fun α=>nc nX xv w E gV c n j α));refine È h (ń ?_);rw[Î,A7.Š (Ĝ c ε n j)]
lemma iF{t ε R η:ℝ}(nW:0≤η){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(uI:∀i,Í (E i))(gV:∀x:ℝ,‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(c:ℝ)(n j:ℕ):‖B1.mu t c ε n j-∫α in Á (0:ℝ) 1,ħ c w E n j α‖≤η*unifIoo.real (Þ c ε n j)+2*unifIoo.real (Þ c R n j):=by rw[B1.mu,←ø (pA t c ε n j) (pz c w uI n j)];have hint:é (fun α:ℝ=>η*Æ (Þ c ε n j) (fun _=>(1:ℝ)) α+2*Æ (Þ c R n j) (fun _=>(1:ℝ)) α) (Á (0:ℝ) 1) volume:=Integrable.add ((A7.ĉ (Ĝ c ε n j)).const_mul η) ((A7.ĉ (Ĝ c R n j)).const_mul 2);refine È (dn hint (Ê (fun α=>dk nW w E gV c n j α))) (ń ?_);rw[ϡ ((A7.ĉ (Ĝ c ε n j)).const_mul η) ((A7.ĉ (Ĝ c R n j)).const_mul 2),Î,Î,A7.Š (Ĝ c ε n j),A7.Š (Ĝ c R n j)]
lemma p'{t ε R η:ℝ}(nW:0≤η)(nX:ε≤R)(xv:η≤1){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(uI:∀i,Í (E i))(gV:∀x:ℝ,‖A7.psi t ε x-∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x)(c:ℝ)(n:ℕ)(S:â ℕ):‖(∏j∈S,∫α in Á (0:ℝ) 1,ħ c w E n j α)-∏j∈S,B1.mu t c ε n j‖≤∑i∈S,(5:ℝ)^(S.card-1)*(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*(η*unifIoo.real (Þ c ε n i)+2*unifIoo.real (Þ c R n i)):=by
 classical
  have HU:=B9.fy (K:=ℂ) S (fun j=>∫α in Á (0:ℝ) 1,ħ c w E n j α) (fun j=>B1.mu t c ε n j) (fun j=>5*unifIoo.real (Þ c ε n j)) (fun j _=>jL nX xv w E gV c n j) (fun j _=>vG t c ε n j);refine È HU (æ (fun i hi=>?_));have ĩ:(S.erase i).card=S.card-1:=a0 hi;have fk:(∏j∈S.erase i,5*unifIoo.real (Þ c ε n j))=(5:ℝ)^(S.card-1)*∏j∈S.erase i,unifIoo.real (Þ c ε n j):=by rw[ct,Į,ĩ]
  have h5:(0:ℝ)≤(5:ℝ)^(S.card-1):=by positivity
  have JV:(0:ℝ)≤∏j∈S.erase i,unifIoo.real (Þ c ε n j):=χ (fun j _=>(ĭ:(0:ℝ)≤unifIoo.real (Þ c ε n j)));have h:=iF nW w uI gV c n i;rw[norm_sub_rev]at h;rw[fk];exact Ä h (ō h5 JV)
lemma mH{n k:ℕ}(c:ℝ){M:ℕ}(w:Ķ M→ℂ){E:Ķ M→Ļ ℝ}(uI:∀i,Í (E i)){S:â ℕ}(Ż:S⊆À (n+1))(ĩ:S.card=k):‖(∫α in Á (0:ℝ) 1,∏j∈S,ħ c w E n j α)-∏j∈S,∫α in Á (0:ℝ) 1,ħ c w E n j α‖≤∑u:Ķ k→Ķ M,(∏Ô,‖w (u Ô)‖)*|unifIoo.real (⋂Ô,Ý c n (E (u Ô)) (ë (mF Ż ĩ) Ô))-∏Ô,unifIoo.real (Ý c n (E (u Ô)) (ë (mF Ż ĩ) Ô))|:=by
 classical
  have h1:(∫α in Á (0:ℝ) 1,∏j∈S,ħ c w E n j α)=∫α in Á (0:ℝ) 1,∏Ô,ħ c w E n (ë (mF Ż ĩ) Ô) α:=by refine Ĺ (Ê (fun α=>?_));exact(oE ĩ (fun j=>ħ c w E n j α)).symm
  have h2:(∏j∈S,∫α in Á (0:ℝ) 1,ħ c w E n j α)=∏Ô,∫α in Á (0:ℝ) 1,ħ c w E n (ë (mF Ż ĩ) Ô) α:=(oE ĩ (fun j=>∫α in Á (0:ℝ) 1,ħ c w E n j α)).symm;rw[h1,h2];exact s9 c w uI n (ë (mF Ż ĩ))
def Ō(n:ℕ):â ℕ:=À (min (n+1) (b4 n))
lemma dr(n:ℕ):Ō n⊆À (n+1):=by intro x hx;exact à.mpr (Ā (à.mp hx) (n6 _ _))
lemma kS{n:ℕ}(hL:3≤Â n):((Ō n).card:ℝ)≤4*Â n:=by rw[Ō,Ĉ];refine È ?_ (qi hL);exact_mod_cast au.mpr (l7 (n+1) (b4 n))
lemma wS{c ε ϩ:ℝ}(ś:0<ε)(nq:0<ϩ){n:ℕ}(k:ℕ)(hL:3≤Â n)(Cq:∀s5:ℕ→ℝ,(∀j,ε≤ s5 j)→∀S:â ℕ,unifIoo.real (⋂j∈S,Þ c (s5 j) n j)≤∏j∈S,(ϩ/(8*s5 j)/Â n)):(∑S∈í k (Ō n),unifIoo.real (ė c ε n S))≤(4*(ϩ/(8*ε)))^k/(Ń k):=by
 classical
  have gj:(0:ℝ)<Â n:=by linarith
  have Jn:(0:ℝ)≤ϩ/(8*ε)/Â n:=by positivity
  have dE:∀S∈í k (Ō n),unifIoo.real (ė c ε n S)≤(ϩ/(8*ε)/Â n)^k:=by intro S hS;have ĩ:S.card=k:=(Ē.mp hS).2;have h:=Cq (fun _=>ε) (fun _=>vs ε) S;rw[Į,ĩ]at h;exact h
  refine È (æ dE) ?_;rw[ą,pa,Ħ];have ud:(((Ō n).card.choose k:ℕ):ℝ)≤((Ō n).card:ℝ)^k/(Ń k):=sN k _;have yR:(0:ℝ)<(Ń k):=by exact_mod_cast kX k
  refine È (Ð ud (by positivity)) ?_;rw[gp,bH yR];have iL:((Ō n).card:ℝ)^k*(ϩ/(8*ε)/Â n)^k=(((Ō n).card:ℝ)*(ϩ/(8*ε)/Â n))^k:=by rw[b0]
  rw[iL];refine Ĭ (by positivity) ?_ k;have h8:((Ō n).card:ℝ)*(ϩ/(8*ε)/Â n)≤(4*Â n)*(ϩ/(8*ε)/Â n):=Ð (kS hL) Jn;refine È h8 (ń ?_);field_simp
lemma y4{c ε R ϩ:ℝ}(ś:0<ε)(nX:ε≤R)(nq:0<ϩ){n:ℕ}(k':ℕ)(hL:3≤Â n)(Cq:∀s5:ℕ→ℝ,(∀j,ε≤ s5 j)→∀S:â ℕ,unifIoo.real (⋂j∈S,Þ c (s5 j) n j)≤∏j∈S,(ϩ/(8*s5 j)/Â n)):(∑S∈í (k'+1) (Ō n),∑i∈S,unifIoo.real (ϕ c ε R n S i))≤4^(k'+1)*((ϩ/(8*ε))^k'*(ϩ/(8*R)))/(Ń k'):=by
 classical
  have gj:(0:ℝ)<Â n:=by linarith
  have hR:(0:ℝ)<R:=Ā ś nX;rw[←B1.aO (Ō n) k' (fun S i=>unifIoo.real (ϕ c ε R n S i))];have dE:∀S∈í k' (Ō n),∀i∈Ō n\S,unifIoo.real (ϕ c ε R n (insert i S) i)≤(ϩ/(8*ε)/Â n)^k'*(ϩ/(8*R)/Â n):=by
   intro S hS i hi;have NG:i∉S:=(ϑ.mp hi).2;have ĩ:S.card=k':=(Ē.mp hS).2;set s5:ℕ→ℝ:=fun j=>if j=i then R else ε with t9;have KX:∀j,ε≤ s5 j:=by intro j;simp only[t9];split<;>[exact nX;exact vs ε]
   have gg:ϕ c ε R n (insert i S) i=⋂j∈insert i S,Þ c (s5 j) n j:=by
    rw[ϕ,g8 NG,Finset.set_biInter_insert];have Lz:s5 i=R:=by simp[t9]
    have PT:(⋂j∈S,Þ c (s5 j) n j)=⋂j∈S,Þ c ε n j:=by refine BP (fun j hj=>?_);have:j≠i:=fun h=>NG (h▸hj);simp[t9,this]
    rw[Lz,PT,cq]
   rw[gg];refine È (Cq s5 KX (insert i S)) (ń ?_);rw[ji NG];have Lz:s5 i=R:=by simp[t9]
   have PT:(∏j∈S,(ϩ/(8*s5 j)/Â n))=∏j∈S,(ϩ/(8*ε)/Â n):=by refine ϓ rfl (fun j hj=>?_);have:j≠i:=fun h=>NG (h▸hj);simp[t9,this]
   rw[Lz,PT,Į,ĩ];ring
  refine È (æ (fun S hS=>æ (fun i hi=>dE S hS i hi))) ?_;have r4:∀S∈í k' (Ō n),(∑_i∈Ō n\S,(ϩ/(8*ε)/Â n)^k'*(ϩ/(8*R)/Â n))≤(4*Â n)*((ϩ/(8*ε)/Â n)^k'*(ϩ/(8*R)/Â n)):=by intro S _;rw[ą,Ħ];refine Ð ?_ (by positivity);refine È ?_ (kS hL);exact_mod_cast au.mpr (ύ (g7))
  refine È (æ r4) ?_;rw[ą,pa,Ħ];have ud:(((Ō n).card.choose k':ℕ):ℝ)≤((Ō n).card:ℝ)^k'/(Ń k'):=sN k' _;have yR:(0:ℝ)<(Ń k'):=by exact_mod_cast kX k'
  refine È (Ð ud (by positivity)) ?_;rw[gp,bH yR];have Dr:((Ō n).card:ℝ)^k'≤(4*Â n)^k':=Ĭ (by positivity) (kS hL) k';have rr:(0:ℝ)≤(4*Â n)*((ϩ/(8*ε)/Â n)^k'*(ϩ/(8*R)/Â n)):=by positivity
  refine È (Ð Dr rr) (ń ?_);have DJ:Â n≠0:=Τ gj;have qp:(Â n)^k'*((Â n)⁻¹)^k'=1:=by rw[←b0,g5 DJ,pW]
  field_simp;linear_combination(ϩ^k'*(ε⁻¹)^k'*((1:ℝ)/8)^k'*4^k'*4)*qp
lemma vP{c ε Λ:ℝ}{n k:ℕ}(r2:(∑j∈À (n+1),unifIoo.real (Þ c ε n j))≤Λ):(∑S∈í k (Ō n),∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c ε n i))≤(k:ℝ)*Real.exp Λ:=by
 classical
  have ū:∀S∈í k (Ō n),(∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c ε n i))=(k:ℝ)*∏j∈S,unifIoo.real (Þ c ε n j):=by intro S hS;have ĩ:S.card=k:=(Ē.mp hS).2;have h:∀i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c ε n i)=∏j∈S,unifIoo.real (Þ c ε n j):=fun i hi=>Finset.prod_erase_mul S _ hi;rw[Û rfl h,ą,ĩ,Ħ]
  rw[Û rfl ū,←ĸ];refine Ä ?_ (Ĕ k);refine È (B1.qt (Ō n) k (fun j=>unifIoo.real (Þ c ε n j)) (fun j=>ĭ)) ?_;refine jE.mpr (È ?_ r2);exact ş (dr n) (fun j _ _=>ĭ)
lemma wT{c ε R Λ ΛR:ℝ}{n k':ℕ}(r2:(∑j∈À (n+1),unifIoo.real (Þ c ε n j))≤Λ)(zy:(∑j∈À (n+1),unifIoo.real (Þ c R n j))≤ΛR)(HB:0≤ΛR):(∑S∈í (k'+1) (Ō n),∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i))≤Real.exp Λ*ΛR:=by
 classical
  rw[←B1.aO (Ō n) k' (fun S i=>(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i))];have ū:∀S∈í k' (Ō n),(∑i∈Ō n\S,(∏j∈(insert i S).erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i))≤(∏j∈S,unifIoo.real (Þ c ε n j))*ΛR:=by
   intro S hS;have h:∀i∈Ō n\S,(∏j∈(insert i S).erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i)=(∏j∈S,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i):=by intro i hi;rw[g8 (ϑ.mp hi).2]
   rw[Û rfl h,←ĸ];refine Ä ?_ (χ (fun j _=>(ĭ:(0:ℝ)≤unifIoo.real (Þ c ε n j))));refine È ?_ zy;refine ş ?_ (fun j _ _=>ĭ);exact fun x hx=>dr n (g7 hx)
  refine È (æ ū) ?_;rw[←gs];refine Ð ?_ HB;refine È (B1.qt (Ō n) k' (fun j=>unifIoo.real (Þ c ε n j)) (fun j=>ĭ)) ?_;refine jE.mpr (È ?_ r2);exact ş (dr n) (fun j _ _=>ĭ)
lemma lz{M:ℕ}(E:Ķ M→Ļ ℝ)(h:∀i,A8.ű (E i)):∃m:ℕ,∀i,A8.å m (E i):=by classical choose mm Tk using h;exact⟨Ď.sup mm,fun i=>(Tk i).mono (x3 (Ŏ i))⟩
lemma xs{M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(x:ℝ):(∑i:Ķ (M+1),(Fin.cons (0:ℂ) w:Ķ (M+1)→ℂ) i*Æ ((Fin.cons (∅:Ļ ℝ) E:Ķ (M+1)→Ļ ℝ) i) (fun _=>(1:ℂ)) x)=∑i:Ķ M,w i*Æ (E i) (fun _=>(1:ℂ)) x:=by rw[Fin.sum_univ_succ];simp
end D8
namespace B8
def ag(ε:ℝ)(α:ℝ)(n j:ℕ):ℝ:=if j∈ģ n then Ò ε α n j/Â n else 0
def ñ(ε:ℝ)(α:ℝ)(n j:ℕ):ℝ:=ag ε α n j-∫β in Á (0:ℝ) 1,ag ε β n j
lemma c2(ε:ℝ)(n j:ℕ):á fun α:ℝ=>ag ε α n j:=by
 unfold ag;by_cases h:j∈ģ n;·simp only[ϋ h];exact(Ć ε n j).div Ö
 ·simp only[ϙ h];exact Ö
lemma el(ε:ℝ)(ś:0≤ε)(α:ℝ)(n j:ℕ):|ag ε α n j|≤ε:=by
 unfold ag;split_ifs with h;·rw[è (Ţ ε α n j)];exact aA ε ś α n j
 ·simpa using ś
lemma td(ε:ℝ)(ś:0≤ε)(n j:ℕ):ö (fun α:ℝ=>ag ε α n j) (volume.restrict (Á (0:ℝ) 1)):=Ğ (c2 ε n j) (fun α=>el ε ś α n j)
lemma pS(ε:ℝ)(ś:0≤ε)(n j:ℕ):|∫α in Á (0:ℝ) 1,ag ε α n j|≤ε:=by haveI:=î;have h:=bK (μ:=volume.restrict (Á (0:ℝ) 1)) (C:=ε) (f:=fun α:ℝ=>ag ε α n j) (Ê fun α=>by rw[ß];exact el ε ś α n j);simpa[ß]using h
lemma bo(ε:ℝ)(n j:ℕ):á fun α:ℝ=>ñ ε α n j:=(c2 ε n j).sub Ö
lemma bv(ε:ℝ)(ś:0≤ε)(α:ℝ)(n j:ℕ):|ñ ε α n j|≤2*ε:=by unfold ñ;refine È (xG _ _) ?_;linarith[el ε ś α n j,pS ε ś n j]
lemma Η(c ε:ℝ)(n j:ℕ):á fun α:ℝ=>Ë c ε α n j:=(ť c ε n j).sub Ö
lemma ϊ(c ε:ℝ)(ś:0≤ε)(α:ℝ)(n j:ℕ):|Ë c ε α n j|≤2*ε:=by unfold Ë;refine È (xG _ _) ?_;linarith[ŧ c ε ś α n j,it c ε ś n j]
lemma c7(ε:ℝ)(n j:ℕ)(hj:j∉ģ n)(α:ℝ):ñ ε α n j=0:=by
 have h0:∀β:ℝ,ag ε β n j=0:=by intro β;unfold ag;rw[ϙ hj]
 unfold ñ;simp only[h0,BF,bZ]
lemma sG(c ε:ℝ)(n j:ℕ)(hH:0≤ä n){α:ℝ}(Ŭ:α∈Á (0:ℝ) 1)(sV:α∉A2.Ť n)(hj:j∉A2.τ c n):ò c ε α n j=ag ε α n j:=by
 unfold ò ag;by_cases h:j∈ģ n;·rw[ϋ h,ϋ ((A2.bz c n hH sV Ŭ hj).mpr h)]
 ·rw[ϙ h,ϙ (fun hc=>h ((A2.bz c n hH sV Ŭ hj).mp hc))]
lemma jq{f:ℝ→ℝ}(hf:á f){M:ℝ}(hM:0≤M)(EA:∀α,|f α|≤M){S:Ļ ℝ}(DC:S⊆Á (0:ℝ) 1)(Cl:∀α∈Á (0:ℝ) 1,f α≠0→α∈S):(∫α in Á (0:ℝ) 1,|f α|)≤M*(volume S).toReal:=by
 classical
  haveI:=î;set T:Ļ ℝ:=Á (0:ℝ) 1∩{α:ℝ|f α≠0}with hT;have wI:Í T:=by
   refine ó.inter ?_;have:{α:ℝ|f α≠0}=(f⁻¹'{0})ᶜ:=by ext α;simp
   rw[this];exact(hf (measurableSet_singleton 0)).compl
  have Ug:T⊆S:=by rintro α⟨Ŭ,oo⟩;exact Cl α Ŭ oo
  have Mq:T⊆Á (0:ℝ) 1:=fun α Ŭ=>Ŭ.1;have CW:ö (fun α:ℝ=>|f α|) (volume.restrict (Á (0:ℝ) 1)):=(Ğ hf EA).abs;have CV:ö (fun α:ℝ=>M*T.indicator (fun _=>(1:ℝ)) α) (volume.restrict (Á (0:ℝ) 1)):=by
   refine Ğ ((Ö.indicator wI).const_mul M) (M:=M) ?_;intro α;rw[ſ,è hM];have h1:|T.indicator (fun _=>(1:ℝ)) α|≤1:=by unfold Æ;split_ifs<;>simp
   nlinarith
  have fl:(∫α in Á (0:ℝ) 1,|f α|)≤∫α in Á (0:ℝ) 1,M*T.indicator (fun _=>(1:ℝ)) α:=by
   refine integral_mono_ae CW CV ?_;filter_upwards[Ź ó]with α Ŭ;by_cases oo:f α=0;·rw[oo];simp only[fG];have:(0:ℝ)≤T.indicator (fun _=>(1:ℝ)) α:=ź (fun _ _=>b7) α;nlinarith
   ·have aM:α∈T:=⟨Ŭ,oo⟩;rw[Ñ aM];simpa using EA α
  refine È fl ?_;rw[Î,Ľ wI];have L7:(∫F5 in Á (0:ℝ) 1∩T,(1:ℝ))=(volume (Á (0:ℝ) 1∩T)).toReal:=by rw[č,Κ,ž];rfl
  rw[L7];have Qh:Á (0:ℝ) 1∩T=T:=kt Mq;rw[Qh];have Mu:volume S≠⊤:=by refine Ŝ ?_ (ć DC);rw[û];exact ļ
  have kc:(volume T).toReal≤(volume S).toReal:=Ĥ Mu (ć Ug);exact Ä kc hM
lemma cy(c ε:ℝ)(ś:0≤ε)(n j:ℕ)(hH:0≤ä n)(hj:j∉A2.τ c n):(∫α in Á (0:ℝ) 1,|ò c ε α n j-ag ε α n j|)≤2*ε*(volume (A2.Ť n)).toReal:=by
 refine jq ((ť c ε n j).sub (c2 ε n j)) (M:=2*ε) (S:=A2.Ť n) (by linarith) ?_ ?_ ?_;·intro α;refine È (xG _ _) ?_;linarith[ŧ c ε ś α n j,el ε ś α n j]
 ·rintro α⟨Ŭ,-⟩;exact Ŭ
 ·intro α Ŭ oo;by_contra ki;exact oo (by rw[N6,sG c ε n j hH Ŭ ki hj,ko])
lemma gZ(c ε:ℝ)(ś:0≤ε)(n j:ℕ)(hH:0≤ä n)(hj:j∉A2.τ c n):|(∫α in Á (0:ℝ) 1,ò c ε α n j)-∫α in Á (0:ℝ) 1,ag ε α n j|≤2*ε*(volume (A2.Ť n)).toReal:=by haveI:=î;have Ż:(∫α in Á (0:ℝ) 1,ò c ε α n j)-∫α in Á (0:ℝ) 1,ag ε α n j=∫α in Á (0:ℝ) 1,(ò c ε α n j-ag ε α n j):=(ø (Ğ (ť c ε n j) (fun α=>ŧ c ε ś α n j)) (td ε ś n j)).symm;rw[Ż];refine È (o8) ?_;exact cy c ε ś n j hH hj
lemma fh(c ε:ℝ)(ś:0≤ε)(n j:ℕ)(hH:0≤ä n)(hj:j∉A2.τ c n):(∫α in Á (0:ℝ) 1,|Ë c ε α n j-ñ ε α n j|)≤4*ε*(volume (A2.Ť n)).toReal:=by
 haveI:=î;set m:ℝ:=(volume (A2.Ť n)).toReal with hm;have Gz:0≤ m:=ro;have zx:∀α:ℝ,|Ë c ε α n j-ñ ε α n j|≤|ò c ε α n j-ag ε α n j|+2*ε*m:=by
  intro α;unfold Ë ñ;have r1:ò c ε α n j-(∫β in Á (0:ℝ) 1,ò c ε β n j)-(ag ε α n j-∫β in Á (0:ℝ) 1,ag ε β n j)=(ò c ε α n j-ag ε α n j)-((∫β in Á (0:ℝ) 1,ò c ε β n j)-∫β in Á (0:ℝ) 1,ag ε β n j):=by ring
  rw[r1];refine È (xG _ _) ?_;linarith[gZ c ε ś n j hH hj]
 have Lx:ö (fun α:ℝ=>|Ë c ε α n j-ñ ε α n j|) (volume.restrict (Á (0:ℝ) 1)):=by refine(Ğ (((Η c ε n j).sub (bo ε n j)).abs) (M:=4*ε) ?_);intro α;rw[Vk];refine È (xG _ _) ?_;linarith[ϊ c ε ś α n j,bv ε ś α n j]
 have Lw:ö (fun α:ℝ=>|ò c ε α n j-ag ε α n j|+2*ε*m) (volume.restrict (Á (0:ℝ) 1)):=by refine Integrable.add ?_ (Ł _);exact(Ğ (((ť c ε n j).sub (c2 ε n j)).abs) (M:=2*ε) (fun α=>by rw[Vk];refine È (xG _ _) ?_;linarith[ŧ c ε ś α n j,el ε ś α n j]))
 have fl:=aQ Lx Lw zx;have r4:(∫F5 in Á (0:ℝ) 1,(|ò c ε F5 n j-ag ε F5 n j|+2*ε*m))=(∫α in Á (0:ℝ) 1,|ò c ε α n j-ag ε α n j|)+2*ε*m:=by
  rw[ϡ (Ğ (f:=fun α=>|ò c ε α n j-ag ε α n j|) (((ť c ε n j).sub (c2 ε n j)).abs) (M:=2*ε) (fun α=>by rw[Vk];refine È (xG _ _) ?_;linarith[ŧ c ε ś α n j,el ε ś α n j])) (Ł _)];have hc:(∫_a in Á (0:ℝ) 1,(2*ε*m))=2*ε*m:=by simp
  rw[hc]
 rw[r4]at fl;linarith[cy c ε ś n j hH hj]
lemma oA(c ε:ℝ)(ś:0≤ε)(n j k:ℕ)(hH:0≤ä n)(hj:j∉A2.τ c n)(hk:k∉A2.τ c n):|(∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k)-∫α in Á (0:ℝ) 1,ñ ε α n j*ñ ε α n k|≤16*ε^2*(volume (A2.Ť n)).toReal:=by
 haveI:=î;set m:ℝ:=(volume (A2.Ť n)).toReal with hm;have Gz:0≤ m:=ro;have xR:∀i:ℕ,ö (fun α:ℝ=>Ë c ε α n i) (volume.restrict (Á (0:ℝ) 1)):=fun i=>Ğ (Η c ε n i) (fun α=>ϊ c ε ś α n i);have Dh:∀i:ℕ,ö (fun α:ℝ=>ñ ε α n i) (volume.restrict (Á (0:ℝ) 1)):=fun i=>Ğ (bo ε n i) (fun α=>bv ε ś α n i);have Cu:ö (fun α:ℝ=>Ë c ε α n j*Ë c ε α n k) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ ((Η c ε n j).mul (Η c ε n k)) (M:=4*ε^2) ?_;intro α;rw[ſ];nlinarith only[ϊ c ε ś α n j,ϊ c ε ś α n k,ċ (Ë c ε α n j),ċ (Ë c ε α n k),ś]
 have Cv:ö (fun α:ℝ=>ñ ε α n j*ñ ε α n k) (volume.restrict (Á (0:ℝ) 1)):=by refine Ğ ((bo ε n j).mul (bo ε n k)) (M:=4*ε^2) ?_;intro α;rw[ſ];nlinarith only[bv ε ś α n j,bv ε ś α n k,ċ (ñ ε α n j),ċ (ñ ε α n k),ś]
 have Ż:(∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k)-∫α in Á (0:ℝ) 1,ñ ε α n j*ñ ε α n k=∫α in Á (0:ℝ) 1,(Ë c ε α n j*Ë c ε α n k-ñ ε α n j*ñ ε α n k):=(ø Cu Cv).symm;rw[Ż];refine È o8 ?_;have zx:∀α:ℝ,|Ë c ε α n j*Ë c ε α n k-ñ ε α n j*ñ ε α n k|≤2*ε*|Ë c ε α n k-ñ ε α n k|+2*ε*|Ë c ε α n j-ñ ε α n j|:=by
  intro α;have r1:Ë c ε α n j*Ë c ε α n k-ñ ε α n j*ñ ε α n k=Ë c ε α n j*(Ë c ε α n k-ñ ε α n k)+ñ ε α n k*(Ë c ε α n j-ñ ε α n j):=by ring
  rw[r1];refine È (iQ _ _) ?_;rw[ſ,ſ];have h1:=ϊ c ε ś α n j;have h2:=bv ε ś α n k;have h3:(0:ℝ)≤|Ë c ε α n k-ñ ε α n k|:=ċ _;have h4:(0:ℝ)≤|Ë c ε α n j-ñ ε α n j|:=ċ _;nlinarith only[h1,h3,h2,h4]
 have ME:ö (fun α:ℝ=>|Ë c ε α n j*Ë c ε α n k-ñ ε α n j*ñ ε α n k|) (volume.restrict (Á (0:ℝ) 1)):=(Cu.sub Cv).abs;have wL:∀i:ℕ,ö (fun α:ℝ=>|Ë c ε α n i-ñ ε α n i|) (volume.restrict (Á (0:ℝ) 1)):=fun i=>((xR i).sub (Dh i)).abs;have Mx:ö (fun α:ℝ=>2*ε*|Ë c ε α n k-ñ ε α n k|+2*ε*|Ë c ε α n j-ñ ε α n j|) (volume.restrict (Á (0:ℝ) 1)):=((wL k).const_mul (2*ε)).add ((wL j).const_mul (2*ε));have fl:=aQ ME Mx zx;refine È fl ?_;rw[ϡ ((wL k).const_mul (2*ε)) ((wL j).const_mul (2*ε)),Î,Î];have T2:=fh c ε ś n k hH hk;have T3:=fh c ε ś n j hH hj;nlinarith only[T2,T3,ś,Gz]
lemma ir(c ε α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ)(hn:1≤n)(hj:A2.g0 n≤j):ò c ε α n j=0:=by unfold ò;rw[ϙ];intro aM;have kB:j<þ α n:=à.mp (d2 j aM);have:=A2.k_ Ŭ Ŀ hn;omega
lemma jp(c ε:ℝ)(n j:ℕ)(hn:1≤n)(hj:A2.g0 n≤j):(∫β in Á (0:ℝ) 1,ò c ε β n j)=0:=by refine Er ?_;filter_upwards[Ź ó,bt]with α Ŭ Ŀ;exact ir c ε α Ŭ Ŀ n j hn hj
lemma dH(c ε α:ℝ)(Ŭ:α∈Á (0:ℝ) 1)(Ŀ:ý α)(n j:ℕ)(hn:1≤n)(hj:A2.g0 n≤j):Ë c ε α n j=0:=by unfold Ë;rw[ir c ε α Ŭ Ŀ n j hn hj,jp c ε n j hn hj,bZ]
lemma na(c ε:ℝ)(n:ℕ)(hn:1≤n)(p:ℕ×ℕ)(hp:A2.g0 n≤p.1∨A2.g0 n≤p.2):(if p.1=p.2 then 0 else|∫α in Á (0:ℝ) 1,Ë c ε α n p.1*Ë c ε α n p.2|)=0:=by
 split_ifs with h;·rfl
 ·have hz:(∫α in Á (0:ℝ) 1,Ë c ε α n p.1*Ë c ε α n p.2)=0:=by
   refine Er ?_;filter_upwards[Ź ó,bt]with α Ŭ Ŀ;rcases hp with h1|h1;·rw[dH c ε α Ŭ Ŀ n p.1 hn h1,zero_mul];rfl
   ·rw[dH c ε α Ŭ Ŀ n p.2 hn h1,mul_zero];rfl
  rw[hz,fG]
def fo(c:ℝ)(n:ℕ):â (ℕ×ℕ):=(À (A2.g0 n)×ˢÀ (A2.g0 n)).filter (fun p=>|(p.1:ℝ)-(p.2:ℝ)|≤ä n∨p.1∈A2.τ c n∨p.2∈A2.τ c n)
lemma vb(c:ℝ)(n:ℕ)(hH:0≤ä n):((fo c n).card:ℝ)≤(A2.g0 n:ℝ)*(2*ä n+1)+2*(A2.g0 n:ℝ)*((A2.τ c n).card:ℝ):=by
 classical
  set m:ℕ:=⌊ä n⌋₊with hm;set T:ℕ:=A2.g0 n with hT;set D:â ℕ:=A2.τ c n with hD;set Na:â (ℕ×ℕ):=(À T).biUnion (fun j=>(Ī (j-m) (j+m)).image (fun k=>(j,k)))with RZ;have Ż:fo c n⊆Na∪((D×ˢÀ T)∪(À T×ˢD)):=by
   intro p hp;simp only[fo,ê,a8,à]at hp;obtain⟨⟨h1,h2⟩,h3⟩:=hp;rcases h3 with wB|hw
   ·refine f0 _ ?_;refine jk.mpr ⟨p.1,à.mpr h1,?_⟩;refine ζ.mpr ⟨p.2,?_,rfl⟩;have d3:=cL.mp wB;refine bD.mpr ⟨?_,?_⟩
    ·rcases le_total p.1 p.2 with kc|kc;·omega
     ·have hd:((p.1-p.2:ℕ):ℝ)≤ä n:=by rw[n7 kc];linarith[d3.2]
      have:p.1-p.2≤ m:=vY hd;omega
    ·rcases le_total p.1 p.2 with kc|kc
     ·have hd:((p.2-p.1:ℕ):ℝ)≤ä n:=by rw[n7 kc];linarith[d3.1]
      have:p.2-p.1≤ m:=vY hd;omega
     ·omega
   ·refine e7 _ ?_;rcases hw with Oz|Oy;·exact f0 _ (a8.mpr ⟨Oz,à.mpr h2⟩)
    ·exact e7 _ (a8.mpr ⟨à.mpr h1,Oy⟩)
  have J4:Na.card≤T*(2*m+1):=by
   refine È yF ?_;calc∑j∈À T,((Ī (j-m) (j+m)).image (fun k=>(j,k))).card≤∑_j∈À T,(2*m+1):=by refine æ fun j _=>?_;refine È lE ?_;rw[zY];omega
   _=T*(2*m+1):=by rw[ą,Ĉ,Κ]
  have ĩ:(fo c n).card≤T*(2*m+1)+(D.card*T+T*D.card):=by
   refine È (ύ Ż) ?_;refine È (bk _ _) ?_;have h2:((D×ˢÀ T)∪(À T×ˢD)).card≤D.card*T+T*D.card:=by refine È (bk _ _) ?_;rw[mY,mY,Ĉ]
   omega
  have ai:((fo c n).card:ℝ)≤(T:ℝ)*(2*(m:ℝ)+1)+2*(T:ℝ)*(D.card:ℝ):=by have:=(au (α:=ℝ)).mpr ĩ;push_cast at this;linarith only[this]
  have To:(m:ℝ)≤ä n:=aN hH;have Au:(0:ℝ)≤(T:ℝ):=Ĕ _;nlinarith only[ai,To,Au]
lemma t5{L:ℝ}(hL:1≤L):1+Å (2+L)≤33*L^(1/16:ℝ):=by
 have gj:(0:ℝ)<L:=Ā ft hL;set v:ℝ:=L^(1/16:ℝ)with hv;have EZ:(0:ℝ)<v:=d0 gj _;have EY:(1:ℝ)≤v:=by have h:=bI (by norm_num:(0:ℝ)≤1) hL (by norm_num:(0:ℝ)≤1/16);simpa[l',hv]using h
 have jw:=Real.log_le_rpow_div (x:=2+L) (by linarith) (show(0:ℝ)<1/16 by norm_num);have yU:(2+L)^(1/16:ℝ)/(1/16:ℝ)=16*(2+L)^(1/16:ℝ):=by ring
 rw[yU]at jw;have U5:(2:ℝ)+L≤3*L:=by linarith only[hL]
 have fl:(2+L)^(1/16:ℝ)≤(3*L)^(1/16:ℝ):=bI (by linarith only[hL]) U5 (by norm_num);have ŷ:(3*L)^(1/16:ℝ)=(3:ℝ)^(1/16:ℝ)*v:=by rw[JI (by norm_num) gj.le,hv]
 have h3:(3:ℝ)^(1/16:ℝ)≤2:=by
  have U2:(3:ℝ)≤65536:=by norm_num
  have kc:=bI (by norm_num:(0:ℝ)≤3) U2 (by norm_num:(0:ℝ)≤1/16);have he:(65536:ℝ)^(1/16:ℝ)=2:=by rw[show(65536:ℝ)=(2:ℝ)^(16:ℕ)by norm_num,←Α (2:ℝ) 16,←l_ (by norm_num:(0:ℝ)≤2)];norm_num
  rw[he]at kc;exact kc
 have Q3:16*(2+L)^(1/16:ℝ)≤16*((3:ℝ)^(1/16:ℝ)*v):=by rw[←ŷ];linarith only[fl]
 have Ku:16*((3:ℝ)^(1/16:ℝ)*v)≤32*v:=by nlinarith only[EZ.le,EZ,h3]
 linarith only[EY,jw,fl,ŷ,Ku]
lemma yk(κ:ℝ)(yy:0≤κ)(n:ℕ)(hL:1≤Â n):κ*Â n*ä n≤(35937*κ)*(Â n)^2/(1+Å (2+Â n))^3:=by
 set L:ℝ:=Â n with GU;have gj:(0:ℝ)<L:=Ā ft hL;set U:ℝ:=1+Å (2+L)with GT;have NL:(1:ℝ)≤U:=by have:(0:ℝ)≤Å (2+L):=fZ (by linarith);simp only[GT];linarith
 have At:(0:ℝ)<U:=Ā ft NL;set v:ℝ:=L^(1/16:ℝ)with hv;have EZ:(0:ℝ)<v:=d0 gj _;have EY:(1:ℝ)≤v:=by have h:=bI (by norm_num:(0:ℝ)≤1) hL (by norm_num:(0:ℝ)≤1/16);simpa[l',hv]using h
 have R4:L=v^(16:ℕ):=by rw[hv,←Α (L^(1/16:ℝ)) 16,←l_ gj.le];norm_num
 have UJ:ä n=v^(12:ℕ):=by rw[ä,←GU,hv,←Α (L^(1/16:ℝ)) 12,←l_ gj.le];norm_num
 have PM:U≤33*v:=by simpa[GT,hv]using t5 hL
 have yV:U^3≤35937*v^3:=by
  have h:=Ĭ (È b7 NL) PM 3;calc U^3≤(33*v)^3:=h
  _=35937*v^3:=by ring
 rw[Ů (by positivity)];have OB:v^(31:ℕ)≤v^(32:ℕ):=by
  have:v^(31:ℕ)*1≤v^(31:ℕ)*v:=Ä EY (by positivity);calc v^(31:ℕ)=v^(31:ℕ)*1:=by ring
  _≤v^(31:ℕ)*v:=this
  _=v^(32:ℕ):=by ring
 calc κ*L*ä n*U^3=(κ*v^(28:ℕ))*U^3:=by rw[UJ,R4];ring
 _≤(κ*v^(28:ℕ))*(35937*v^3):=Ä yV (by positivity)
 _=35937*κ*v^(31:ℕ):=by ring
 _≤35937*κ*v^(32:ℕ):=by refine Ä OB (by positivity)
 _=35937*κ*L^2:=by rw[R4];ring
lemma ho(n:ℕ)(hn:3≤n):(1:ℝ)≤Â n:=by
 have h3:(3:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 have no:Real.exp 1≤(n:ℝ):=by have:=uK;linarith
 simp only[Â];exact(Real.le_log_iff_exp_le (by linarith)).mpr no
lemma uS{n:ℕ}(hL:(1:ℝ)≤Â n):(1:ℝ)≤ä n:=by have h:=bI (by norm_num:(0:ℝ)≤1) hL (by norm_num:(0:ℝ)≤3/4);simpa[ä,l']using h
end B8
namespace A9
variable{Ω:Type*}[o_ Ω]
def ŏ(f:Ω→ℝ)(s:ℝ):Ω→ℝ:=fun ω=>if s<f ω then(1:ℝ)else 0
lemma c0{f:Ω→ℝ}(hf:á f)(s:ℝ):á (ŏ f s):=by unfold ŏ;exact my (Ϟ Ö hf) Ö Ö
lemma rC(f:Ω→ℝ)(s:ℝ)(ω:Ω):0≤ŏ f s ω:=by unfold ŏ;split_ifs<;>norm_num
lemma wd(f:Ω→ℝ)(s:ℝ)(ω:Ω):ŏ f s ω≤1:=by unfold ŏ;split_ifs<;>norm_num
lemma eY(f:Ω→ℝ)(s:ℝ)(ω:Ω):|ŏ f s ω|≤1:=by rw[è (rC f s ω)];exact wd f s ω
lemma yl(δ x:ℝ)(bF:0<δ)(mj:0≤x)(N:ℕ):((((À N).filter (fun i:ℕ=>((i:ℝ)+1)*δ<x)).card:ℕ):ℝ)≤x/δ:=by
 classical
  have HE:(0:ℝ)≤x/δ:=by positivity
  have Ż:(À N).filter (fun i:ℕ=>((i:ℝ)+1)*δ<x)⊆À ⌊x/δ⌋₊:=by
   intro i hi;have kB:=(ê.mp hi).2;have h1:((i:ℝ)+1)<x/δ:=by rw[gL bF];linarith
   have h2:((i+1:ℕ):ℝ)≤x/δ:=by push_cast;linarith
   have h3:i+1≤⌊x/δ⌋₊:=vY h2;exact à.mpr (by omega)
  have h:=ύ Ż;rw[Ĉ]at h;have Ao:((⌊x/δ⌋₊:ℕ):ℝ)≤x/δ:=aN HE;have ai:=(au (α:=ℝ)).mpr h;linarith
lemma x7(δ x:ℝ)(bF:0<δ)(mj:0≤x)(N:ℕ)(Q_:x≤(N:ℝ)*δ):x/δ-2≤((((À N).filter (fun i:ℕ=>((i:ℝ)+1)*δ<x)).card:ℕ):ℝ):=by
 classical
  have HE:(0:ℝ)≤x/δ:=by positivity
  set m:ℕ:=⌊x/δ⌋₊with hm;have VC:m≤N:=by
   have h1:x/δ≤(N:ℝ):=by rw[ď bF];linarith
   have h2:=Nat.floor_le_floor h1;simpa[hm,EG]using h2
  have HX:À (m-1)⊆(À N).filter (fun i:ℕ=>((i:ℝ)+1)*δ<x):=by
   intro i hi;have TC:i< m-1:=à.mp hi;refine ê.mpr ⟨à.mpr (by omega),?_⟩;have ai:((i:ℝ)+1)<(m:ℝ):=by
    have TF:i+1< m:=by omega
    exact_mod_cast TF
   have Ao:(m:ℝ)≤x/δ:=aN HE;have iL:((i:ℝ)+1)<x/δ:=Ā ai Ao;rw[gL bF]at iL;linarith
  have h:=ύ HX;rw[Ĉ]at h;have hc:((m-1:ℕ):ℝ)≤((((À N).filter (fun i:ℕ=>((i:ℝ)+1)*δ<x)).card:ℕ):ℝ):=by exact_mod_cast h
  have LC:x/δ<(m:ℝ)+1:=Ϛ _;have jv:x/δ-2≤((m-1:ℕ):ℝ):=by
   rcases aK m with h0|h0;·rw[h0]at LC⊢;norm_num at LC⊢;linarith
   ·have ai:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by have h1:(1:ℕ)≤ m:=h0;push_cast[n7 h1];ring
    rw[ai];linarith
  linarith
def ô(M:ℝ)(N:ℕ)(f:Ω→ℝ):Ω→ℝ:=fun ω=>(M/N)*∑i∈À N,ŏ f (((i:ℝ)+1)*(M/N)) ω
lemma m6{M:ℝ}{N:ℕ}{f:Ω→ℝ}(ω:Ω):ô M N f ω=(M/N)*((((À N).filter (fun i:ℕ=>((i:ℝ)+1)*(M/N)<f ω)).card:ℕ):ℝ):=by classical unfold ô ŏ;congr 1;simpa using(Finset.sum_boole (s:=À N) (p:=fun i:ℕ=>((i:ℝ)+1)*(M/(N:ℝ))<f ω) (R:=ℝ))
lemma sT{M:ℝ}(hM:0<M){N:ℕ}(hN:0<N){f:Ω→ℝ}(ω:Ω)(mj:0≤f ω):ô M N f ω≤f ω:=by
 have FP:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
 have bF:(0:ℝ)<M/(N:ℝ):=by positivity
 have hc:=yl (M/(N:ℝ)) (f ω) bF mj N;rw[m6];calc(M/(N:ℝ))*((((À N).filter (fun i:ℕ=>((i:ℝ)+1)*(M/(N:ℝ))<f ω)).card:ℕ):ℝ)≤(M/(N:ℝ))*(f ω/(M/(N:ℝ))):=Ä hc bF.le
 _=f ω:=by field_simp
lemma tS{M:ℝ}(hM:0<M){N:ℕ}(hN:0<N){f:Ω→ℝ}(ω:Ω)(mj:0≤f ω)(KG:f ω≤M):f ω-2*M/N≤ô M N f ω:=by
 have FP:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
 have bF:(0:ℝ)<M/(N:ℝ):=by positivity
 have Q_:f ω≤(N:ℝ)*(M/(N:ℝ)):=by rw[J_ _ (Τ FP)];exact KG
 have hc:=x7 (M/(N:ℝ)) (f ω) bF mj N Q_;rw[m6];have ū:(M/(N:ℝ))*(f ω/(M/(N:ℝ))-2)≤(M/(N:ℝ))*((((À N).filter (fun i:ℕ=>((i:ℝ)+1)*(M/(N:ℝ))<f ω)).card:ℕ):ℝ):=Ä hc bF.le;have pD:(M/(N:ℝ))*(f ω/(M/(N:ℝ))-2)=f ω-2*M/(N:ℝ):=by field_simp
 linarith[ū,pD.symm.le,pD.le]
lemma tT{M:ℝ}(hM:0<M){N:ℕ}{f:Ω→ℝ}(ω:Ω):0≤ô M N f ω:=by
 unfold ô;have h1:(0:ℝ)≤M/(N:ℝ):=by positivity
 have h2:(0:ℝ)≤∑i∈À N,ŏ f (((i:ℝ)+1)*(M/(N:ℝ))) ω:=ŭ fun i _=>rC f _ ω;positivity
lemma kD{M:ℝ}(hM:0<M){N:ℕ}(hN:0<N){f:Ω→ℝ}(GG:∀ω,0≤f ω)(Fy:∀ω,f ω≤M)(ω:Ω):|f ω-ô M N f ω|≤2*M/N:=by
 have FP:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
 have h1:=sT hM hN (f:=f) ω (GG ω);have h2:=tS hM hN (f:=f) ω (GG ω) (Fy ω);have iK:(0:ℝ)≤2*M/(N:ℝ):=by positivity
 rw[cL];exact⟨by linarith,by linarith⟩
lemma ox{M:ℝ}(hM:0<M){N:ℕ}(hN:0<N){f:Ω→ℝ}(GG:∀ω,0≤f ω)(Fy:∀ω,f ω≤M)(ω:Ω):|ô M N f ω|≤M:=by have h1:=sT hM hN (f:=f) ω (GG ω);rw[è (tT hM ω)];linarith[Fy ω]
lemma Χ{μ:õ Ω}[o9 μ]{h:Ω→ℝ}(hh:á h){C:ℝ}(hC:∀ω,|h ω|≤C):ö h μ:=sf.mp (sO hh.aestronglyMeasurable C (Ê fun ω=>by rw[ß];exact hC ω))
lemma da{M:ℝ}{N:ℕ}{f:Ω→ℝ}(hf:á f):á (ô M N f):=by unfold ô;exact(kZ _ (fun i _=>c0 hf _)).const_mul _
lemma bu{μ:õ Ω}[ĥ μ]{h:Ω→ℝ}{C:ℝ}(hC:∀ω,|h ω|≤C):|∫ω,h ω∂μ|≤C:=by have:=bK (μ:=μ) (C:=C) (f:=h) (Ê fun ω=>by rw[ß];exact hC ω);simpa[ß]using this
lemma rj{μ:õ Ω}[ĥ μ]{f g:Ω→ℝ}(hf:á f)(hg:á g){M K:ℝ}(hM:0<M)(hK:0≤K){N:ℕ}(hN:0<N)(yW:∀s t:ℝ,|(∫ω,ŏ f s ω*ŏ g t ω∂μ)-(∫ω,ŏ f s ω∂μ)*(∫ω,ŏ g t ω∂μ)|≤K):|(∫ω,ô M N f ω*ô M N g ω∂μ)-(∫ω,ô M N f ω∂μ)*(∫ω,ô M N g ω∂μ)|≤M^2*K:=by
 classical
  have FP:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
  set δ:ℝ:=M/(N:ℝ)with lY;have SL:(0:ℝ)<δ:=by rw[lY];positivity
  set u:ℕ→Ω→ℝ:=fun i=>ŏ f (((i:ℝ)+1)*δ)with hu;set v:ℕ→Ω→ℝ:=fun j=>ŏ g (((j:ℝ)+1)*δ)with hv;have KM:∀i,ö (u i) μ:=fun i=>Χ (c0 hf _) (fun ω=>eY f _ ω);have KJ:∀j,ö (v j) μ:=fun j=>Χ (c0 hg _) (fun ω=>eY g _ ω);have Ch:∀i j,ö (fun ω=>u i ω*v j ω) μ:=by intro i j;refine Χ (((c0 hf _)).mul (c0 hg _)) (C:=1) (fun ω=>?_);rw[ſ];nlinarith[eY f (((i:ℝ)+1)*δ) ω,eY g (((j:ℝ)+1)*δ) ω,ċ (ŏ f (((i:ℝ)+1)*δ) ω),ċ (ŏ g (((j:ℝ)+1)*δ) ω)]
  have fk:∀ω,ô M N f ω*ô M N g ω=δ^2*∑i∈À N,∑j∈À N,u i ω*v j ω:=by intro ω;unfold ô;rw[←lY];rw[show(δ*∑i∈À N,u i ω)*(δ*∑j∈À N,v j ω)=δ^2*((∑i∈À N,u i ω)*∑j∈À N,v j ω)by ring];rw[jh]
  have CR:(∫ω,ô M N f ω*ô M N g ω∂μ)=δ^2*∑i∈À N,∑j∈À N,∫ω,u i ω*v j ω∂μ:=by simp only[fk];rw[Î];congr 1;rw[ī _ (fun i _=>(ϰ _ (fun j _=>Ch i j)))];refine Û rfl fun i _=>?_;exact ī _ (fun j _=>Ch i j)
  have Lv:(∫ω,ô M N f ω∂μ)=δ*∑i∈À N,∫ω,u i ω∂μ:=by unfold ô;rw[←lY,Î,ī _ (fun i _=>KM i)]
  have CS:(∫ω,ô M N g ω∂μ)=δ*∑j∈À N,∫ω,v j ω∂μ:=by unfold ô;rw[←lY,Î,ī _ (fun j _=>KJ j)]
  have uc:(∫ω,ô M N f ω*ô M N g ω∂μ)-(∫ω,ô M N f ω∂μ)*(∫ω,ô M N g ω∂μ)=δ^2*∑i∈À N,∑j∈À N,((∫ω,u i ω*v j ω∂μ)-(∫ω,u i ω∂μ)*∫ω,v j ω∂μ):=by rw[CR,Lv,CS];rw[show(δ*∑i∈À N,∫ω,u i ω∂μ)*(δ*∑j∈À N,∫ω,v j ω∂μ)=δ^2*((∑i∈À N,∫ω,u i ω∂μ)*∑j∈À N,∫ω,v j ω∂μ)by ring];rw[jh,←vr,←ad];congr 1;refine Û rfl fun i _=>?_;rw[ad]
  rw[uc,ſ,è (by positivity:(0:ℝ)≤δ^2)];have wC:|∑i∈À N,∑j∈À N,((∫ω,u i ω*v j ω∂μ)-(∫ω,u i ω∂μ)*∫ω,v j ω∂μ)|≤(N:ℝ)*(N:ℝ)*K:=by
   refine È (dw _ _) ?_;have H8:∀i∈À N,|∑j∈À N,((∫ω,u i ω*v j ω∂μ)-(∫ω,u i ω∂μ)*∫ω,v j ω∂μ)|≤(N:ℝ)*K:=by
    intro i _;refine È (dw _ _) ?_;calc∑j∈À N,|(∫ω,u i ω*v j ω∂μ)-(∫ω,u i ω∂μ)*∫ω,v j ω∂μ|≤∑_j∈À N,K:=æ fun j _=>yW _ _
    _=(N:ℝ)*K:=by rw[ą,Ĉ,Ħ]
   calc∑i∈À N,|∑j∈À N,((∫ω,u i ω*v j ω∂μ)-(∫ω,u i ω∂μ)*∫ω,v j ω∂μ)|≤∑_i∈À N,(N:ℝ)*K:=æ H8
   _=(N:ℝ)*((N:ℝ)*K):=by rw[ą,Ĉ,Ħ]
   _=(N:ℝ)*(N:ℝ)*K:=by ring
  have jZ:δ^2*((N:ℝ)*(N:ℝ)*K)=M^2*K:=by rw[lY];field_simp
  calc δ^2*|∑i∈À N,∑j∈À N,((∫ω,u i ω*v j ω∂μ)-(∫ω,u i ω∂μ)*∫ω,v j ω∂μ)|≤δ^2*((N:ℝ)*(N:ℝ)*K):=Ä wC (by positivity)
  _=M^2*K:=jZ
lemma mV{μ:õ Ω}[ĥ μ]{f g:Ω→ℝ}(hf:á f)(hg:á g){M K:ℝ}(hM:0<M)(hK:0≤K)(GG:∀ω,0≤f ω)(Fy:∀ω,f ω≤M)(Pg:∀ω,0≤g ω)(Pf:∀ω,g ω≤M)(yW:∀s t:ℝ,|(∫ω,ŏ f s ω*ŏ g t ω∂μ)-(∫ω,ŏ f s ω∂μ)*(∫ω,ŏ g t ω∂μ)|≤K):|(∫ω,f ω*g ω∂μ)-(∫ω,f ω∂μ)*(∫ω,g ω∂μ)|≤M^2*K:=by
 classical
  have LM:∀ω,|f ω|≤M:=fun ω=>by rw[è (GG ω)];exact Fy ω
  have RC:∀ω,|g ω|≤M:=fun ω=>by rw[è (Pg ω)];exact Pf ω
  have Ap:ö f μ:=Χ hf LM;have xR:ö g μ:=Χ hg RC;have IG:ö (fun ω=>f ω*g ω) μ:=by refine Χ (hf.mul hg) (C:=M^2) (fun ω=>?_);rw[ſ];nlinarith[LM ω,RC ω,ċ (f ω),ċ (g ω)]
  have iL:∀N:ℕ,0<N→|(∫ω,f ω*g ω∂μ)-(∫ω,f ω∂μ)*(∫ω,g ω∂μ)|≤M^2*K+8*M^2/N:=by
   intro N hN;have FP:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
   have Mw:∀ω,|ô M N f ω|≤M:=ox hM hN GG Fy;have DF:∀ω,|ô M N g ω|≤M:=ox hM hN Pg Pf;have I3:ö (ô M N f) μ:=Χ (da hf) Mw;have I2:ö (ô M N g) μ:=Χ (da hg) DF;have Mv:ö (fun ω=>ô M N f ω*ô M N g ω) μ:=by refine Χ ((da hf).mul (da hg)) (C:=M^2) (fun ω=>?_);rw[ſ];nlinarith[Mw ω,DF ω,ċ (ô M N f ω),ċ (ô M N g ω)]
   have RH:∀ω,|f ω-ô M N f ω|≤2*M/N:=kD hM hN GG Fy;have Pp:∀ω,|g ω-ô M N g ω|≤2*M/N:=kD hM hN Pg Pf;have h2:|(∫ω,f ω*g ω∂μ)-∫ω,ô M N f ω*ô M N g ω∂μ|≤4*M^2/N:=by
    rw[←ø IG Mv];refine bu (fun ω=>?_);have r1:f ω*g ω-ô M N f ω*ô M N g ω=f ω*(g ω-ô M N g ω)+ô M N g ω*(f ω-ô M N f ω):=by ring
    rw[r1];refine È (iQ _ _) ?_;rw[ſ,ſ];have e1:|f ω| *|g ω-ô M N g ω|≤M*(2*M/N):=Ϙ (LM ω) (Pp ω) (ċ _) (È (ċ _) (LM ω));have e2:|ô M N g ω| *|f ω-ô M N f ω|≤M*(2*M/N):=Ϙ (DF ω) (RH ω) (ċ _) (È (ċ _) (DF ω));have:M*(2*M/N)+M*(2*M/N)=4*M^2/N:=by field_simp;ring
    linarith
   have DS:|(∫ω,f ω∂μ)-∫ω,ô M N f ω∂μ|≤2*M/N:=by rw[←ø Ap I3];exact bu RH
   have NR:|(∫ω,g ω∂μ)-∫ω,ô M N g ω∂μ|≤2*M/N:=by rw[←ø xR I2];exact bu Pp
   have MM:|∫ω,f ω∂μ|≤M:=bu LM;have G0:|∫ω,ô M N g ω∂μ|≤M:=bu DF;have h3:|(∫ω,ô M N f ω∂μ)*(∫ω,ô M N g ω∂μ)-(∫ω,f ω∂μ)*∫ω,g ω∂μ|≤4*M^2/N:=by
    have r1:(∫ω,ô M N f ω∂μ)*(∫ω,ô M N g ω∂μ)-(∫ω,f ω∂μ)*∫ω,g ω∂μ=(∫ω,ô M N g ω∂μ)*((∫ω,ô M N f ω∂μ)-∫ω,f ω∂μ)+(∫ω,f ω∂μ)*((∫ω,ô M N g ω∂μ)-∫ω,g ω∂μ):=by ring
    rw[r1];refine È (iQ _ _) ?_;rw[ſ,ſ];have Pm:|(∫ω,ô M N f ω∂μ)-∫ω,f ω∂μ|≤2*M/N:=by rw[b1];exact DS
    have TJ:|(∫ω,ô M N g ω∂μ)-∫ω,g ω∂μ|≤2*M/N:=by rw[b1];exact NR
    have e1:|∫ω,ô M N g ω∂μ| *|(∫ω,ô M N f ω∂μ)-∫ω,f ω∂μ|≤M*(2*M/N):=Ϙ G0 Pm (ċ _) (È (ċ _) G0);have e2:|∫ω,f ω∂μ| *|(∫ω,ô M N g ω∂μ)-∫ω,g ω∂μ|≤M*(2*M/N):=Ϙ MM TJ (ċ _) (È (ċ _) MM);have:M*(2*M/N)+M*(2*M/N)=4*M^2/N:=by field_simp;ring
    linarith
   have h4:=rj (μ:=μ) hf hg hM hK hN yW;have ŷ:(∫ω,f ω*g ω∂μ)-(∫ω,f ω∂μ)*∫ω,g ω∂μ=((∫ω,f ω*g ω∂μ)-∫ω,ô M N f ω*ô M N g ω∂μ)+(((∫ω,ô M N f ω*ô M N g ω∂μ)-(∫ω,ô M N f ω∂μ)*∫ω,ô M N g ω∂μ)+((∫ω,ô M N f ω∂μ)*(∫ω,ô M N g ω∂μ)-(∫ω,f ω∂μ)*∫ω,g ω∂μ)):=by ring
   rw[ŷ];have ww:=iQ ((∫ω,f ω*g ω∂μ)-∫ω,ô M N f ω*ô M N g ω∂μ) (((∫ω,ô M N f ω*ô M N g ω∂μ)-(∫ω,ô M N f ω∂μ)*∫ω,ô M N g ω∂μ)+((∫ω,ô M N f ω∂μ)*(∫ω,ô M N g ω∂μ)-(∫ω,f ω∂μ)*∫ω,g ω∂μ));have oU:=iQ ((∫ω,ô M N f ω*ô M N g ω∂μ)-(∫ω,ô M N f ω∂μ)*∫ω,ô M N g ω∂μ) ((∫ω,ô M N f ω∂μ)*(∫ω,ô M N g ω∂μ)-(∫ω,f ω∂μ)*∫ω,g ω∂μ);have PD:4*M^2/(N:ℝ)+4*M^2/(N:ℝ)=8*M^2/(N:ℝ):=by field_simp;ring
   linarith
  refine le_of_forall_pos_le_add (fun η xN=>?_);obtain⟨N,hN⟩:=exists_nat_gt (8*M^2/η);have FP:(0:ℝ)<(N:ℝ):=ϻ (by positivity) hN;have xW:0<N:=by exact_mod_cast FP
  have qo:8*M^2/(N:ℝ)≤η:=by rw[ď FP];rw[kp xN]at hN;nlinarith[hN,xN,FP]
  linarith[iL N xW]
end A9
namespace D4
def uA(c:ℝ):Prop:=∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∀δ:ℝ,0<δ→∃N:ℕ,∀n:ℕ,N≤n→∃R:â (ℕ×ℕ),((R.card:ℝ)≤κ*Â n*ä n)∧∀j k:ℕ,j∈ģ n→k∈ģ n→ä n< |(j:ℝ)-(k:ℝ)|→(j,k)∉R→|∫α in Á (0:ℝ) 1,B8.ñ ε α n j*B8.ñ ε α n k|≤δ/(Â n)^2
end D4
namespace D9
lemma kh(ε:ℝ)(n j k:ℕ)(ś:0≤ε)(hL:0<Â n)(hj:j∈ģ n)(hk:k∈ģ n):(∫α in Á (0:ℝ) 1,B8.ñ ε α n j*B8.ñ ε α n k)=((∫α in Á (0:ℝ) 1,Ò ε α n j*Ò ε α n k)-(∫α in Á (0:ℝ) 1,Ò ε α n j)*(∫α in Á (0:ℝ) 1,Ò ε α n k))/(Â n)^2:=by
 haveI:=î;set Zj:ℝ→ℝ:=fun α=>Ò ε α n j with RP;set Zk:ℝ→ℝ:=fun α=>Ò ε α n k with RO;have L':∀α,|Zj α|≤ε*Â n:=by intro α;rw[RP,è (ŵ ε α n j)];exact bT ε ś α n j
 have L_:∀α,|Zk α|≤ε*Â n:=by intro α;rw[RO,è (ŵ ε α n k)];exact bT ε ś α n k
 have Al:ö Zj (volume.restrict (Á (0:ℝ) 1)):=A9.Χ (Ć ε n j) L';have CK:ö Zk (volume.restrict (Á (0:ℝ) 1)):=A9.Χ (Ć ε n k) L_;set a:ℝ:=∫α in Á (0:ℝ) 1,Zj α with ha;set b:ℝ:=∫α in Á (0:ℝ) 1,Zk α with hb;have Ba:∀(i:ℕ)(α:ℝ),i∈ģ n→B8.ag ε α n i=Ò ε α n i/Â n:=by intro i α hi;unfold B8.ag;rw[ϋ hi]
 have CU:(∫β in Á (0:ℝ) 1,B8.ag ε β n j)=a/Â n:=by simp only[Ba j _ hj,ha,RP];exact Ρ _ _
 have CT:(∫β in Á (0:ℝ) 1,B8.ag ε β n k)=b/Â n:=by simp only[Ba k _ hk,hb,RO];exact Ρ _ _
 have zx:∀α:ℝ,B8.ñ ε α n j*B8.ñ ε α n k=(Zj α*Zk α-b*Zj α-a*Zk α+a*b)/(Â n)^2:=by intro α;unfold B8.ñ;rw[Ba j α hj,Ba k α hk,CU,CT];field_simp;ring
 have t_:ö (fun α=>Zj α*Zk α) (volume.restrict (Á (0:ℝ) 1)):=by refine A9.Χ ((Ć ε n j).mul (Ć ε n k)) (C:=(ε*Â n)^2) (fun α=>?_);rw[ſ];nlinarith[L' α,L_ α,ċ (Zj α),ċ (Zk α)]
 have ND:ö (fun α=>Zj α*Zk α-b*Zj α-a*Zk α+a*b) (volume.restrict (Á (0:ℝ) 1)):=((t_.sub (Al.const_mul b)).sub (CK.const_mul a)).add (Ł _);have u2:(∫α in Á (0:ℝ) 1,(Zj α*Zk α-b*Zj α-a*Zk α+a*b))=(∫α in Á (0:ℝ) 1,Zj α*Zk α)-a*b:=by
  have e1:(∫α in Á (0:ℝ) 1,((Zj α*Zk α-b*Zj α-a*Zk α)+a*b))=(∫α in Á (0:ℝ) 1,(Zj α*Zk α-b*Zj α-a*Zk α))+∫F5 in Á (0:ℝ) 1,a*b:=ϡ ((t_.sub (Al.const_mul b)).sub (CK.const_mul a)) (Ł _);have e2:(∫α in Á (0:ℝ) 1,((Zj α*Zk α-b*Zj α)-a*Zk α))=(∫α in Á (0:ℝ) 1,(Zj α*Zk α-b*Zj α))-∫α in Á (0:ℝ) 1,a*Zk α:=ø (t_.sub (Al.const_mul b)) (CK.const_mul a);have e3:(∫α in Á (0:ℝ) 1,(Zj α*Zk α-b*Zj α))=(∫α in Á (0:ℝ) 1,Zj α*Zk α)-∫α in Á (0:ℝ) 1,b*Zj α:=ø t_ (Al.const_mul b);have e4:(∫α in Á (0:ℝ) 1,b*Zj α)=b*a:=by rw[Î,←ha]
  have e5:(∫α in Á (0:ℝ) 1,a*Zk α)=a*b:=by rw[Î,←hb]
  have e6:(∫F5 in Á (0:ℝ) 1,a*b)=a*b:=by simp
  rw[e1,e2,e3,e4,e5,e6];ring
 simp only[zx];rw[Ρ,u2]
lemma lA(c:ℝ)(h:∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∀δ:ℝ,0<δ→∃N:ℕ,∀n:ℕ,N≤n→∃R:â (ℕ×ℕ),((R.card:ℝ)≤κ*Â n*ä n)∧∀j k:ℕ,j∈ģ n→k∈ģ n→ä n< |(j:ℝ)-(k:ℝ)|→(j,k)∉R→∀s t:ℝ,|(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α*A9.ŏ (fun β=>Ò ε β n k) t α)-(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α)*(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n k) t α)|≤δ/(Â n)^4):D4.uA c:=by
 classical
  haveI:=î;obtain⟨κ,yy,HN⟩:=h;refine⟨κ,yy,?_⟩;intro ε ś f2 δ bF;obtain⟨N,hN⟩:=HN ε ś f2 δ bF;refine⟨max N 3,fun n hn=>?_⟩;have Th:N≤n:=È (Ş _ _) hn;have Ai:3≤n:=È (Ũ _ _) hn;have xc:(1:ℝ)≤Â n:=B8.ho n Ai;have gj:(0:ℝ)<Â n:=by linarith
  obtain⟨R,zK,PU⟩:=hN n Th;refine⟨R,zK,fun j k hj hk ls hR=>?_⟩;set M:ℝ:=ε*Â n with hM;have R3:0<M:=by rw[hM];positivity
  have yW:=A9.mV (μ:=volume.restrict (Á (0:ℝ) 1)) (f:=fun α=>Ò ε α n j) (g:=fun α=>Ò ε α n k) (Ć ε n j) (Ć ε n k) (M:=M) (K:=δ/(Â n)^4) R3 (by positivity) (fun α=>ŵ ε α n j) (fun α=>bT ε ś.le α n j) (fun α=>ŵ ε α n k) (fun α=>bT ε ś.le α n k) (PU j k hj hk ls hR);rw[kh ε n j k ś.le gj hj hk];rw[tA,è (by positivity:(0:ℝ)≤(Â n)^2)];rw[ŝ (by positivity) (by positivity)];have Uu:M^2*(δ/(Â n)^4)=ε^2*δ/(Â n)^2:=by rw[hM];field_simp
  rw[Uu]at yW;have te:ε^2≤1:=by nlinarith
  have MG:(1:ℝ)≤(Â n)^2:=by nlinarith
  have ū:ε^2*δ/(Â n)^2*(Â n)^2≤δ*(Â n)^2:=by
   have qp:ε^2*δ/(Â n)^2*(Â n)^2=ε^2*δ:=by field_simp
   rw[qp];nlinarith[bF.le,te,MG]
  nlinarith[yW,ū,dL (Â n)]
end D9
namespace E0
lemma dz(ε s:ℝ)(hs:0≤ s)(n j:ℕ)(hL:0<Â n)(α:ℝ):A9.ŏ (fun β=>Ò ε β n j) s α=A5.ĝ (A5.cD (Â n) (s/Â n) ε) (ç α j) (Ė α n j):=by
 classical
  have qp:s/Â n*Â n=s:=div_mul_cancel₀ s (Τ hL);have CE:(ç α j:ℝ)*W (Ė α n j)=eI α n j:=rfl;have q':Ė α n j∈A1.ϸ (A5.cD (Â n) (s/Â n) ε (ç α j))↔s<Ò ε α n j:=by
   rw[A5.pn,qp,CE];unfold Ò;constructor;·rintro⟨h1,h2⟩;rw[ϋ h2];exact h1
   ·intro h;by_cases kc:eI α n j≤ε*Â n;·rw[ϋ kc]at h;exact⟨h,kc⟩
    ·rw[ϙ kc]at h;linarith
  unfold A9.ŏ A5.ĝ A1.gP;by_cases h:s<Ò ε α n j;·rw[ϋ h,Ñ (q'.mpr h)]
  ·rw[ϙ h,Ì (fun hc=>h (q'.mp hc))]
lemma e'(ε s:ℝ)(hs:s<0)(n j:ℕ)(α:ℝ):A9.ŏ (fun β=>Ò ε β n j) s α=1:=by unfold A9.ŏ;rw[ϋ (Ā hs (ŵ ε α n j))]
def d8(j k:ℕ):ℕ→ℕ:=fun Ô=>if Ô=0 then j else if Ô=1 then k else 0
def iW(j:ℕ):ℕ→ℕ:=fun Ô=>if Ô=0 then j else 0
lemma sW(n j:ℕ)(hj:j∈ģ n):bY n 1 (iW j):=by
 refine⟨⟨?_,?_,?_⟩,?_,?_⟩;·intro Ô bP;unfold iW;rw[ϙ (by omega)]
 ·intro Ô a1 _ t7;omega
 ·intro Ô bP;interval_cases Ô;·simpa[iW]using hj
 ·intro Ô bP;omega
 ·intro i Ô _ bP;omega
def dJ(n:ℕ):â (ℕ×ℕ):=((B5.fe n (200*ä n)∪B5.iy n (200*ä n))∪(B5.fe n (200*ä n)∪B5.iy n (200*ä n)).image Prod.swap)
lemma xA{n j k:ℕ}(h:(j,k)∉dJ n):(k,j)∉dJ n:=by
 classical
  intro aM;refine h ?_;unfold dJ at aM⊢;rw[bi]at aM⊢;rcases aM with hm|hm;·exact Or.inr (ζ.mpr ⟨(k,j),hm,rfl⟩)
  ·rw[ζ]at hm;obtain⟨p,hp,Rj⟩:=hm;left;have:p=(j,k):=by have h1:p.2=k:=kq mx Rj;have h2:p.1=j:=kq Hl Rj;exact Prod.ext h2 h1
   rwa[this]at hp
lemma wP{n j k:ℕ}(hj:j∈ģ n)(hk:k∈ģ n)(kB:j<k)(pH:(j,k)∉dJ n):bY n 2 (d8 j k):=by
 classical
  have hp:(j,k)∈je n:=by rw[je,ê,a8];exact⟨⟨hj,hk⟩,kB⟩
  have OV:(j,k)∉B5.fe n (200*ä n):=by intro hc;refine pH ?_;unfold dJ;rw[bi];exact Or.inl (f0 _ hc)
  have Tf:(j,k)∉B5.iy n (200*ä n):=by intro hc;refine pH ?_;unfold dJ;rw[bi];exact Or.inl (e7 _ hc)
  have AY:200*ä n<(k:ℝ)-(j:ℝ):=by by_contra hc;refine OV ?_;rw[B5.fe,ê];exact⟨hp,by simpa using g2.mp hc⟩
  have zw:200*ä n< |(k:ℝ)-((Đ n:ℝ)+(j:ℝ))/2|:=by by_contra hc;refine Tf ?_;rw[B5.iy,ê];exact⟨hp,by simpa using g2.mp hc⟩
  refine⟨⟨?_,?_,?_⟩,?_,?_⟩;·intro Ô bP;unfold d8;rw[ϙ (by omega),ϙ (by omega)]
  ·intro Ô a1 bP t7;have Ky:Ô=0:=by omega
   have BX:a1=1:=by omega
   subst Ky;subst BX;simpa[d8]using kB
  ·intro Ô bP;interval_cases Ô;·simpa[d8]using hj
   ·simpa[d8]using hk
  ·intro Ô bP;have:Ô=0:=by omega
   subst this;simpa[d8]using AY.le
  ·intro i Ô CO bP;have BX:Ô=1:=by omega
   have TI:i=0:=by omega
   subst BX;subst TI;simpa[d8]using zw.le
lemma pR(B:ℕ→Ļ ℝ)(n j:ℕ):|∫α in Á (0:ℝ) 1,A5.ĝ B (ç α j) (Ė α n j)|≤1:=by
 haveI:=î;have h:=bK (μ:=volume.restrict (Á (0:ℝ) 1)) (C:=1) (f:=fun α:ℝ=>A5.ĝ B (ç α j) (Ė α n j)) (Ê (fun α=>by rw[ß];exact A5.ca B _ _));rw[ß]at h;have r2:(volume.restrict (Á (0:ℝ) 1)).real o5=1:=by simp[Measure.real,measure_univ]
 rw[r2,ž]at h;exact h
lemma mU{n:ℕ}{ϩ ό ε:ℝ}(hL:0<Â n)(h2:∀jj:ℕ→ℕ,bY n 2 jj→∀Bs:ℕ→ℕ→Ļ ℝ,(∀Ô a,Í (Bs Ô a))→(∀Ô a,A8.å 2 (Bs Ô a))→|(∫α in Á (0:ℝ) 1,∏Ô∈À 2,A5.ĝ (Bs Ô) (ç α (jj Ô)) (Ė α n (jj Ô)))-∏Ô∈À 2,A5.Ó (A5.ĝ (Bs Ô))|≤ό*(Â n)^(-(5:ℝ)))(h1:∀jj:ℕ→ℕ,bY n 1 jj→∀B:ℕ→Ļ ℝ,(∀a,Í (B a))→(∀a,A8.å 2 (B a))→|(∫α in Á (0:ℝ) 1,A5.ĝ B (ç α (jj 0)) (Ė α n (jj 0)))-A5.Ó (A5.ĝ B)|≤ϩ*(Â n)^(-(5:ℝ))){j k:ℕ}(hj:j∈ģ n)(hk:k∈ģ n)(kB:j<k)(pH:(j,k)∉dJ n){s t:ℝ}(hs:0≤ s)(ht:0≤t):|(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α*A9.ŏ (fun β=>Ò ε β n k) t α)-(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α)*(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n k) t α)|≤(ό+2*ϩ)*(Â n)^(-(5:ℝ)):=by
 classical
  set Bj:ℕ→Ļ ℝ:=A5.cD (Â n) (s/Â n) ε with NU;set Bk:ℕ→Ļ ℝ:=A5.cD (Â n) (t/Â n) ε with NT;set Bs:ℕ→ℕ→Ļ ℝ:=fun Ô=>if Ô=0 then Bj else Bk with zd;have FX:Bs 0=Bj:=by simp[zd]
  have MY:Bs 1=Bk:=by simp[zd]
  have TK:∀α:ℝ,A9.ŏ (fun β=>Ò ε β n j) s α=A5.ĝ Bj (ç α j) (Ė α n j):=fun α=>dz ε s hs n j hL α;have LD:∀α:ℝ,A9.ŏ (fun β=>Ò ε β n k) t α=A5.ĝ Bk (ç α k) (Ė α n k):=fun α=>dz ε t ht n k hL α;have bm:∀Ô a,Í (Bs Ô a):=by
   intro Ô a;rcases sL Ô 0 with rfl|oo;·rw[FX,NU];exact A5.bp _ _ _ _
   ·have:Bs Ô=Bk:=by simp[zd,oo]
    rw[this,NT];exact A5.bp _ _ _ _
  have IQ:∀Ô a,A8.å 2 (Bs Ô a):=by
   intro Ô a;rcases sL Ô 0 with rfl|oo;·rw[FX,NU];exact A5.az _ _ _ _
   ·have:Bs Ô=Bk:=by simp[zd,oo]
    rw[this,NT];exact A5.az _ _ _ _
  have fk:∀α:ℝ,(∏Ô∈À 2,A5.ĝ (Bs Ô) (ç α (d8 j k Ô)) (Ė α n (d8 j k Ô)))=A5.ĝ Bj (ç α j) (Ė α n j)*A5.ĝ Bk (ç α k) (Ė α n k):=by intro α;rw[bC,rx,FX,MY];simp[d8]
  have I0:(∏Ô∈À 2,A5.Ó (A5.ĝ (Bs Ô)))=A5.Ó (A5.ĝ Bj)*A5.Ó (A5.ĝ Bk):=by rw[bC,rx,FX,MY]
  have hA:=h2 (d8 j k) (wP hj hk kB pH) Bs bm IQ;rw[I0]at hA;simp only[fk]at hA;have RY:=h1 (iW j) (sW n j hj) Bj (fun a=>by rw[NU];exact A5.bp _ _ _ _) (fun a=>by rw[NU];exact A5.az _ _ _ _);have NN:=h1 (iW k) (sW n k hk) Bk (fun a=>by rw[NT];exact A5.bp _ _ _ _) (fun a=>by rw[NT];exact A5.az _ _ _ _);simp only[iW]at RY NN;set A:ℝ:=∫α in Á (0:ℝ) 1,A5.ĝ Bj (ç α j) (Ė α n j)*A5.ĝ Bk (ç α k) (Ė α n k)with ul;set P:ℝ:=∫α in Á (0:ℝ) 1,A5.ĝ Bj (ç α j) (Ė α n j)with r5;set Q:ℝ:=∫α in Á (0:ℝ) 1,A5.ĝ Bk (ç α k) (Ė α n k)with RX;set S0:ℝ:=A5.Ó (A5.ĝ Bj)with Um;set S1:ℝ:=A5.Ó (A5.ĝ Bk)with VP;have Uo:|Q|≤1:=pR Bk n k;have PS:|S0|≤1:=C4.aJ (A5.ca Bj);have oV:(0:ℝ)≤(Â n)^(-(5:ℝ)):=g6 hL.le _;have CX:|A-P*Q|≤|A-S0*S1|+(|S0| *|S1-Q|+|Q| *|S0-P|):=by
   have ŷ:A-P*Q=(A-S0*S1)+(S0*(S1-Q)+Q*(S0-P)):=by ring
   calc|A-P*Q|≤|A-S0*S1|+|S0*(S1-Q)+Q*(S0-P)|:=by rw[ŷ];exact iQ _ _
   _≤|A-S0*S1|+(|S0*(S1-Q)|+|Q*(S0-P)|):=by gcongr;exact iQ _ _
   _=|A-S0*S1|+(|S0| *|S1-Q|+|Q| *|S0-P|):=by rw[ſ,ſ]
  have PX:|S1-Q|≤ϩ*(Â n)^(-(5:ℝ)):=by rw[b1];exact NN
  have RU:|S0-P|≤ϩ*(Â n)^(-(5:ℝ)):=by rw[b1];exact RY
  have Si:(0:ℝ)≤ϩ*(Â n)^(-(5:ℝ)):=È (ċ _) RU;have ef:|S0| *|S1-Q|+|Q| *|S0-P|≤2*(ϩ*(Â n)^(-(5:ℝ))):=by
   have e1:|S0| *|S1-Q|≤1*(ϩ*(Â n)^(-(5:ℝ))):=by refine Ϙ PS PX (ċ _) (by norm_num)
   have e2:|Q| *|S0-P|≤1*(ϩ*(Â n)^(-(5:ℝ))):=by refine Ϙ Uo RU (ċ _) (by norm_num)
   linarith
  simp only[TK,LD];calc|A-P*Q|≤|A-S0*S1|+(|S0| *|S1-Q|+|Q| *|S0-P|):=CX
  _≤ό*(Â n)^(-(5:ℝ))+2*(ϩ*(Â n)^(-(5:ℝ))):=by exact tz hA ef
  _=(ό+2*ϩ)*(Â n)^(-(5:ℝ)):=by ring
lemma vc(n:ℕ)(hH:1≤ä n)(hL:1≤Â n):((dJ n).card:ℝ)≤(1210*(1/Ù+1))*Â n*ä n:=by
 classical
  set T:ℝ:=200*ä n with hT;set S:â (ℕ×ℕ):=B5.fe n T∪B5.iy n T with hS;have Au:(0:ℝ)≤T:=by rw[hT];linarith
  have Lb:(dJ n).card≤2*((3*⌊T⌋₊+5)*(ģ n).card):=by
   have h1:(dJ n).card≤S.card+(S.image Prod.swap).card:=bk _ _;have h2:(S.image Prod.swap).card≤S.card:=lE;have h3:S.card≤(B5.fe n T).card+(B5.iy n T).card:=bk _ _;have h4:=B5.va n T;have h5:=B5.vR n T;have h6:S.card≤(3*⌊T⌋₊+5)*(ģ n).card:=by
    refine È h3 ?_;have:(⌊T⌋₊+1)*(ģ n).card+(2*⌊T⌋₊+4)*(ģ n).card=(3*⌊T⌋₊+5)*(ģ n).card:=by ring
    omega
   omega
  have ai:((dJ n).card:ℝ)≤2*((3*(⌊T⌋₊:ℝ)+5)*((ģ n).card:ℝ)):=by exact_mod_cast Lb
  have Ao:(⌊T⌋₊:ℝ)≤T:=aN Au;have hb:=B5.xy n hL;have IT:(0:ℝ)≤((ģ n).card:ℝ):=Ĕ _;have lq:(0:ℝ)<Ù:=C2.cG;have lr:(0:ℝ)<1/Ù:=by positivity
  have ww:3*(⌊T⌋₊:ℝ)+5≤605*ä n:=by rw[hT]at Ao;linarith
  have oU:((ģ n).card:ℝ)≤(1/Ù+1)*Â n:=hb;have zL:(0:ℝ)≤ä n:=by linarith
  have gj:(0:ℝ)≤Â n:=by linarith
  calc((dJ n).card:ℝ)≤2*((3*(⌊T⌋₊:ℝ)+5)*((ģ n).card:ℝ)):=ai
  _≤2*((605*ä n)*((1/Ù+1)*Â n)):=by
   have rr:(0:ℝ)≤3*(⌊T⌋₊:ℝ)+5:=by positivity
   have:=Ϙ ww oU IT (by linarith:(0:ℝ)≤605*ä n);linarith
  _=(1210*(1/Ù+1))*Â n*ä n:=by ring
lemma n3{f g:ℝ→ℝ}(hf:∀α,f α=1):(∫α in Á (0:ℝ) 1,f α*g α)-(∫α in Á (0:ℝ) 1,f α)*(∫α in Á (0:ℝ) 1,g α)=0:=by
 haveI:=î;have mO:(∫F5 in Á (0:ℝ) 1,(1:ℝ))=1:=by simp
 simp only[hf,aZ,mO];ring
lemma nw{f g:ℝ→ℝ}(hg:∀α,g α=1):(∫α in Á (0:ℝ) 1,f α*g α)-(∫α in Á (0:ℝ) 1,f α)*(∫α in Á (0:ℝ) 1,g α)=0:=by
 haveI:=î;have mO:(∫F5 in Á (0:ℝ) 1,(1:ℝ))=1:=by simp
 simp only[hg,ž,mO];ring
lemma Ea(f g:ℝ→ℝ):(∫α in Á (0:ℝ) 1,f α*g α)-(∫α in Á (0:ℝ) 1,f α)*(∫α in Á (0:ℝ) 1,g α)=(∫α in Á (0:ℝ) 1,g α*f α)-(∫α in Á (0:ℝ) 1,g α)*(∫α in Á (0:ℝ) 1,f α):=by
 have h:(∫α in Á (0:ℝ) 1,f α*g α)=∫α in Á (0:ℝ) 1,g α*f α:=by simp_rw[sI]
 rw[h,sI (∫α in Á (0:ℝ) 1,f α)]
end E0
lemma Hp(x:ℝ)(j:ℕ):(Nat.rec (motive:=fun _↦ℕ×ℕ) (1,ç x 0) (fun i p↦(p.2,ç x (i+1)*p.2+p.1)) j:ℕ×ℕ)=(ĵ x j,ĵ x (j+1)):=by induction j with|zero=>rfl|succ i ih=>simp only[ih];rfl
lemma EN(x:ℝ)(n j:ℕ):(Nat.rec (motive:=fun _↦ℕ) n (fun i k↦⌊(k:ℝ)*ù x i⌋.toNat) j:ℕ)=ā x n j:=by induction j with|zero=>rfl|succ i ih=>simp only[ih];rfl
lemma Ks(F:ℕ→ℝ→ℂ):(∫x in Á (0:ℝ) 1,(∫y in Á (0:ℝ) 1,F (ç x 0) y)/(1+x))/Å 2=cY F:=by
 unfold cY;rw[←E7.ly,cO,sK (by fun_prop) (by simp),←Ρ];refine Ζ ó fun x hx=>?_;have h1:(0:ℝ)<1+x:=by linarith[hx.1]
 have h2:(0:ℝ)<Å 2:=Β (by norm_num);have h3:((1:ℂ)+(x:ℂ))≠0:=by exact_mod_cast h1.ne'
 have h4:((Å 2:ℝ):ℂ)≠0:=by exact_mod_cast h2.ne'
 rw[Ž (by positivity),bx];push_cast;field_simp
def NZ:Prop:=∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {α:ℝ|α∈Á (0:ℝ) 1∧v< |Å (ĵ α r:ℝ)-Ù*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Å (r+1))^2))
def Su:Prop:=∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {x:ℝ|x∈Á 0 1∧v< |Å ((Nat.rec (motive:=fun _↦ℕ×ℕ) (1,ç x 0) (fun i p↦(p.2,ç x (i+1)*p.2+p.1)) r:ℕ×ℕ).1:ℝ)-Ú^2/(12*Å 2)*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Å (r+1))^2))
lemma Vp:Su↔NZ:=by unfold Su NZ Ù;simp only[Hp]
def Ef:Prop:=∀(r:ℕ)(D A:ℝ),0<D→0<A→∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀j:ℕ→ℕ,bY n r j→∀F:ℕ→ℕ→ℝ→ℂ,(∀Ô,Ô<r→qz D (Â n) (F Ô))→‖(∫α in Á (0:ℝ) 1,∏Ô∈À r,F Ô (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À r,cY (F Ô)‖≤C*(Â n)^(-A)
def QN:Prop:=∀(r:ℕ)(D A:ℝ),0<D→0<A→∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀j:ℕ→ℕ,(∀l<r,j l∈ģ n)→(∀l,l+1<r→200*ä n≤(j (l+1):ℝ)-j l)→(∀i l,i<l→l<r→200*ä n≤|(j l:ℝ)-(Đ n+j i)/2|)→∀F:ℕ→ℕ→ℝ→ℂ,(∀l<r,∃c:ℕ→ℤ→ℂ,(∀(a:ℕ)(v:ℤ),Å n^D<a∨Å n^D< |(v:ℝ)|→c a v=0)∧∑' p:ℕ×ℤ,‖c p.1 p.2‖≤Å n^D∧∀a y,F l a y=∑' v:ℤ,c a v*đ (v*y))→‖(∫x in Á (0:ℝ) 1,∏l∈À r,F l (ç x (j l)) (ar (n*∏i∈À (j l+1),ù x i)))-∏l∈À r,(∫x in Á (0:ℝ) 1,(∫y in Á (0:ℝ) 1,F l (ç x 0) y)/(1+x))/Å 2‖≤C*Å n^(-A)
lemma Nu(h:QN):Ef:=by intro r D A hD hA;obtain⟨C,hC,h1⟩:=h r D A hD hA;refine⟨C,hC,?_⟩;filter_upwards[h1]with n hn j hj F hF;have h2:=hn j (fun l hl=>hj.1.2.2 l hl) hj.2.1 hj.2.2 F (fun l hl=>by obtain⟨c,h3,h4,h5,h6⟩:=hF l hl;exact⟨c,fun a v J2=>J2.elim (h3 a v) (h4 a v),h5,h6⟩);simp only[Ks]at h2;exact h2
def Jz:Prop:=∃b:ℕ→ℝ,∀y:ℝ,Ç (fun n:ℕ↦(volume {x:ℝ|x∈Á 0 1∧∑j∈À (sInf {j|(Nat.rec (motive:=fun _↦ℕ) n (fun i k↦⌊(k:ℝ)*ù x i⌋.toNat) j:ℕ)=0}),(-1)^j*(ç x j*(ar (n*∏i∈À (j+1),ù x i)*(1-ar (n*∏i∈À (j+1),ù x i))/2))/Å n-b n≤y}).toReal) ì (𝓝 (1/2+bQ (2*Ú*y)/Ú))
lemma Kt(x:ℝ)(n:ℕ):dI 0 x n=∑j∈À (sInf {j|ā x n j=0}),(-1)^j*(ç x j*(ar (n*∏i∈À (j+1),ù x i)*(1-ar (n*∏i∈À (j+1),ù x i))/2))/Å n:=by unfold dI ÿ;rw[Finset.filter_true_of_mem fun j _=>by simp];refine Û rfl fun j _=>?_;unfold ú eI W Ė ň Â;simp only[Hn]
lemma Oc:Jz↔E4.nA 0:=by
 have h:∀y:ℝ,b' y=1/2+bQ (2*Ú*y)/Ú:=fun y=>by unfold b';ring
 unfold Jz E4.nA;simp only[EN,Kt,h]
variable[Fact NZ][Fact Ef]
namespace B6
lemma ny:NZ:=AH
end B6
namespace A2
lemma iD:∃C pM:ℝ,0<C∧0<pM∧∀ᶠn:ℕ in ì,(volume (Ť n)).toReal≤C*Real.exp (-pM*Ģ (Â n)):=by
 classical
  obtain⟨Cd,cd,VW,TV,U8⟩:=B6.qu B6.ny 1 ft;refine⟨2*Cd,cd,by linarith,TV,?_⟩;filter_upwards[U8,gm]with n M5 xQ;obtain⟨hn,gj,zL,NW,mO,GB⟩:=xQ;set jd:ℕ:=Đ n-œ n with VF;set ju:ℕ:=Đ n+œ n with VE;set Bd:Ļ ℝ:={α∈Á (0:ℝ) 1|¬(Real.exp (Ù*(jd:ℝ)-1*ä n)≤(ĵ α jd:ℝ)∧(ĵ α jd:ℝ)≤Real.exp (Ù*(jd:ℝ)+1*ä n))}with VY;set Bu:Ļ ℝ:={α∈Á (0:ℝ) 1|¬(Real.exp (Ù*(ju:ℝ)-1*ä n)≤(ĵ α ju:ℝ)∧(ĵ α ju:ℝ)≤Real.exp (Ù*(ju:ℝ)+1*ä n))}with VX;have Sk:(volume Bd).toReal≤Cd*Real.exp (-cd*Ģ (Â n)):=M5 jd (by omega);have Sj:(volume Bu).toReal≤Cd*Real.exp (-cd*Ģ (Â n)):=M5 ju (by omega);have Ż:Ť n⊆Bd∪Bu∪{x:ℝ|¬ý x}:=by
   rintro α⟨Ŭ,pH⟩;by_cases Ŀ:ý α
   ·by_cases hd:α∈Bd;·exact Or.inl (Or.inl hd)
    ·by_cases hu:α∈Bu;·exact Or.inl (Or.inr hu)
     ·exfalso;have S2:Real.exp (Ù*(jd:ℝ)-1*ä n)≤(ĵ α jd:ℝ)∧(ĵ α jd:ℝ)≤Real.exp (Ù*(jd:ℝ)+1*ä n):=by by_contra ki;exact hd ⟨Ŭ,ki⟩
      have SZ:Real.exp (Ù*(ju:ℝ)-1*ä n)≤(ĵ α ju:ℝ)∧(ĵ α ju:ℝ)≤Real.exp (Ù*(ju:ℝ)+1*ä n):=by by_contra ki;exact hu ⟨Ŭ,ki⟩
      exact pH ⟨Ŀ,qT Ŭ Ŀ hn NW mO SZ.1 S2.2⟩
   ·exact Or.inr Ŀ
  have D_:volume Bd≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
  have DY:volume Bu≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
  have bm:volume (Ť n)≤volume Bd+volume Bu:=by
   refine È (ć Ż) ?_;refine È (fI _ _) ?_;have I6:volume {x:ℝ|¬ý x}=0:=by
    have gg:{x:ℝ|¬ý x}=iu ((↑):ℚ→ℝ):=by ext x;simp[ý]
    rw[gg];exact(eB _).measure_zero _
   rw[I6,kr];exact fI _ _
  calc(volume (Ť n)).toReal≤(volume Bd+volume Bu).toReal:=Ĥ (ENNReal.add_ne_top.mpr ⟨D_,DY⟩) bm
  _=(volume Bd).toReal+(volume Bu).toReal:=iU D_ DY
  _≤2*Cd*Real.exp (-cd*Ģ (Â n)):=by linarith
end A2
section
open scoped Classical
namespace B2
open B0 A6
lemma o1(c:ℝ)(B:Ļ ℝ)(Jy:Í B)(Ee:∃δ>0,∀x∈B,δ≤|x|)(AB:∃R:ℝ,∀x∈B,|x|≤R)(k:ℕ):Ç (fun n:ℕ=>(∑f:Ķ k↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ (Ý c n B) f))-∑f:Ķ k↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ (ã n B) f)) ì (𝓝 0):=by
 classical
  obtain⟨δ,bF,wN⟩:=Ee;rcases aK k with rfl|hk
  ·have hz:(fun n:ℕ=>(∑f:Ķ 0↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ (Ý c n B) f))-∑f:Ķ 0↪(À (n+1):â ℕ),unifIoo.real (A0.Ċ (ã n B) f))=fun _:ℕ=>(0:ℝ):=by
    funext n;have pD:∀f:Ķ 0↪(À (n+1):â ℕ),A0.Ċ (Ý c n B) f=A0.Ċ (ã n B) f:=by intro f;simp[A0.Ċ]
    simp only[pD,ko]
   rw[hz];exact ķ
  obtain⟨m,rfl⟩:∃m,k=m+1:=⟨k-1,(rl hk).symm⟩;obtain⟨ϩ,nq,uj⟩:=A6.uN c B bF wN (m+1);obtain⟨ό,oq,ui⟩:=r_ B bF wN (m+1);obtain⟨Cs,cs,Sg,GM,pH⟩:=A2.iD;set C:ℝ:=max ϩ ό with G5;have UT:0<C:=Ā nq (Ş _ _);set K1:ℝ:=2*((m:ℝ)+1)*6^m*C^(m+1)with J5;set K2:ℝ:=6^(m+1)*Cs with P_;have CF:Ç (fun n:ℕ=>K1*((2*(A2.b5 c n:ℝ)+2*(A2.œ n:ℝ)+1)/Â n)+K2*((Â n)^(m+1)*Real.exp (-cs*Ģ (Â n)))) ì (𝓝 0):=by simpa using((A2.e_ c).const_mul K1).add ((cX GM (m+1)).const_mul K2)
  refine qB ?_ CF;filter_upwards[uj,ui,pH,A2.gm,Ü.eventually_ge_atTop (1:ℝ)]with n QI QH Dx xQ xc;obtain⟨hn,gj,zL,NW,mO,GB⟩:=xQ;set Tc:ℕ:=A2.g0 n with PO;set Dw:â ℕ:=A2.τ c n with Qq;set a:(Ķ (m+1)↪(À (n+1):â ℕ))→ℝ:=fun f=>unifIoo.real (A0.Ċ (Ý c n B) f)with Me;set b:(Ķ (m+1)↪(À (n+1):â ℕ))→ℝ:=fun f=>unifIoo.real (A0.Ċ (ã n B) f)with wH;set P:ℝ:=unifIoo.real (A2.Ť n)with r5;have DG:0≤P:=ĭ;have DH:P≤Cs*Real.exp (-cs*Ģ (Â n)):=by
   refine È ?_ Dx;have ef:volume (A2.Ť n)≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
   rw[r5,Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć b6)
  have HI:∀f,f∉aj n (m+1) Tc→a f-b f=0:=by
   intro f hf;rw[kK]at hf;push_neg at hf;obtain⟨i,hi⟩:=hf;have O':a f=0:=by have Ż:A0.Ċ (Ý c n B) f⊆Ý c n B (ë f i):=pY _ i;have h0:=A2.ev c B hn hi;have kc:a f≤unifIoo.real (Ý c n B (ë f i)):=nG Ż;rw[h0]at kc;exact vg kc ĭ
   have O_:b f=0:=by
    have La:(ë f i)∉ģ n:=A2.hO gj hi;have Ż:A0.Ċ (ã n B) f⊆∅:=by rw[←be La B];exact pY _ i
    rw[wH];simp only;rw[Bx.mp Ż];simp
   rw[O',O_];ring
  have ū:∀S U:Ļ ℝ,S⊆U∪A2.Ť n∪{x:ℝ|x∉Á (0:ℝ) 1}→unifIoo.real S≤unifIoo.real U+P:=by
   intro S U PR;calc unifIoo.real S≤unifIoo.real (U∪A2.Ť n∪{x:ℝ|x∉Á (0:ℝ) 1}):=nG PR
   _≤unifIoo.real (U∪A2.Ť n)+unifIoo.real {x:ℝ|x∉Á (0:ℝ) 1}:=n9 _ _
   _≤(unifIoo.real U+unifIoo.real (A2.Ť n))+unifIoo.real {x:ℝ|x∉Á (0:ℝ) 1}:=by gcongr;exact n9 _ _
   _=unifIoo.real U+P:=by rw[A2.g9,r5];ring
  have Ig:∀f∈aj n (m+1) Tc\ř Dw n (m+1) Tc,|a f-b f|≤P:=by
   intro f hf;rw[ϑ]at hf;have jv:=(kK f).mp hf.1;have K9:∀i,ë f i∉Dw:=fun i hi=>hf.2 ((k1 f).mpr ⟨jv,⟨i,hi⟩⟩);have QF:A0.Ċ (Ý c n B) f⊆A0.Ċ (ã n B) f∪A2.Ť n∪{x:ℝ|x∉Á (0:ℝ) 1}:=by
    intro α Ŭ;by_cases jt:α∈Á (0:ℝ) 1
    ·by_cases hg:α∈A2.Ť n;·exact Or.inl (Or.inr hg)
     ·refine Or.inl (Or.inl (ł.mpr (fun i=>?_)));have hi:=ł.mp Ŭ i;exact⟨(A2.bz c n zL hg jt (K9 i)).mp hi.1,hi.2⟩
    ·exact Or.inr jt
   have Qs:A0.Ċ (ã n B) f⊆A0.Ċ (Ý c n B) f∪A2.Ť n∪{x:ℝ|x∉Á (0:ℝ) 1}:=by
    intro α Ŭ;by_cases jt:α∈Á (0:ℝ) 1
    ·by_cases hg:α∈A2.Ť n;·exact Or.inl (Or.inr hg)
     ·refine Or.inl (Or.inl (ł.mpr (fun i=>?_)));have hi:=ł.mp Ŭ i;exact⟨(A2.bz c n zL hg jt (K9 i)).mpr hi.1,hi.2⟩
    ·exact Or.inr jt
   have h1:=ū _ _ QF;have h2:=ū _ _ Qs;rw[cL];constructor<;>[linarith;linarith]
  have Cf:∀f∈ř Dw n (m+1) Tc,|a f-b f|≤2*(C/Â n)^(m+1):=by intro f _;have ha:=QI f;have hb:=QH f;have PE:0≤a f:=ĭ;have IT:0≤b f:=ĭ;have O4:(ϩ/Â n)^(m+1)≤(C/Â n)^(m+1):=Ĭ (by positivity) (by gcongr;exact Ş _ _) _;have O3:(ό/Â n)^(m+1)≤(C/Â n)^(m+1):=Ĭ (by positivity) (by gcongr;exact Ũ _ _) _;rw[cL];constructor<;>linarith
  have DJ:Â n≠0:=Τ gj;set Wn:ℝ:=2*(A2.b5 c n:ℝ)+2*(A2.œ n:ℝ)+1 with Mo;have PK:0≤Wn:=by rw[Mo];positivity
  have DB:(Tc:ℝ)≤6*Â n:=by have h:=A2.v3 n gj.le;rw[PO];linarith
  have Au:(0:ℝ)≤(Tc:ℝ):=Ĕ _;have MU:((Dw.card:ℕ):ℝ)≤Wn:=by
   have h:=A2.iP c n;rw[←Qq]at h;have h2:((Dw.card:ℕ):ℝ)≤((2*A2.b5 c n+2*A2.œ n+1:ℕ):ℝ):=by exact_mod_cast h
   rw[Mo];push_cast at h2⊢;linarith
  have Ox:((ř Dw n (m+1) Tc).card:ℝ)≤((m:ℝ)+1)*(Wn*(6*Â n)^m):=by
   have h:=ov Dw n (m+1) Tc;simp only[ka]at h;have ai:(((ř Dw n (m+1) Tc).card:ℕ):ℝ)≤((m:ℝ)+1)*((Dw.card:ℝ)*(Tc:ℝ)^m):=by have h3:=(au (α:=ℝ)).mpr h;push_cast at h3;linarith
   refine È ai ?_;have FM:(Tc:ℝ)^m≤(6*Â n)^m:=Ĭ Au DB m;have zD:(0:ℝ)≤(Dw.card:ℝ):=Ĕ _;have h6:(0:ℝ)≤(6*Â n)^m:=by positivity
   have BN:(Dw.card:ℝ)*(Tc:ℝ)^m≤Wn*(6*Â n)^m:=by
    calc(Dw.card:ℝ)*(Tc:ℝ)^m≤(Dw.card:ℝ)*(6*Â n)^m:=by gcongr
    _≤Wn*(6*Â n)^m:=by gcongr
   have Gz:(0:ℝ)≤(m:ℝ)+1:=by positivity
   exact Ä BN Gz
  have O7:((aj n (m+1) Tc).card:ℝ)≤(6*Â n)^(m+1):=by
   have h:=sc n (m+1) Tc;have h2:(((aj n (m+1) Tc).card:ℕ):ℝ)≤((Tc:ℝ))^(m+1):=by have h3:=(au (α:=ℝ)).mpr h;push_cast at h3;linarith
   exact È h2 (Ĭ Au DB _)
  have ŷ:∑f:(Ķ (m+1)↪(À (n+1):â ℕ)),|a f-b f|=∑f∈aj n (m+1) Tc,|a f-b f|:=(aS (nP _) (fun f _ hf=>by rw[HI f hf,fG])).symm;have aG:∑f∈aj n (m+1) Tc,|a f-b f|≤((ř Dw n (m+1) Tc).card:ℝ)*(2*(C/Â n)^(m+1))+((aj n (m+1) Tc).card:ℝ)*P:=by
   rw[←p5 (iV Dw n (m+1) Tc)];have h1:∑f∈ř Dw n (m+1) Tc,|a f-b f|≤((ř Dw n (m+1) Tc).card:ℝ)*(2*(C/Â n)^(m+1)):=by
    calc∑f∈ř Dw n (m+1) Tc,|a f-b f|≤∑_f∈ř Dw n (m+1) Tc,(2*(C/Â n)^(m+1)):=æ Cf
    _=_:=by rw[ą,Ħ]
   have h2:∑f∈aj n (m+1) Tc\ř Dw n (m+1) Tc,|a f-b f|≤((aj n (m+1) Tc).card:ℝ)*P:=by
    calc∑f∈aj n (m+1) Tc\ř Dw n (m+1) Tc,|a f-b f|≤∑_f∈aj n (m+1) Tc\ř Dw n (m+1) Tc,P:=æ Ig
    _=((aj n (m+1) Tc\ř Dw n (m+1) Tc).card:ℝ)*P:=by rw[ą,Ħ]
    _≤((aj n (m+1) Tc).card:ℝ)*P:=by
     have Pw:((aj n (m+1) Tc\ř Dw n (m+1) Tc).card:ℝ)≤((aj n (m+1) Tc).card:ℝ):=by exact_mod_cast ύ g7
     exact Ð Pw DG
   linarith
  have iL:((ř Dw n (m+1) Tc).card:ℝ)*(2*(C/Â n)^(m+1))+((aj n (m+1) Tc).card:ℝ)*P≤K1*(Wn/Â n)+K2*((Â n)^(m+1)*Real.exp (-cs*Ģ (Â n))):=by
   have AT:(0:ℝ)≤2*(C/Â n)^(m+1):=by positivity
   have e1:((ř Dw n (m+1) Tc).card:ℝ)*(2*(C/Â n)^(m+1))≤(((m:ℝ)+1)*(Wn*(6*Â n)^m))*(2*(C/Â n)^(m+1)):=Ð Ox AT;have h6:(0:ℝ)≤(6*Â n)^(m+1):=by positivity
   have e2:((aj n (m+1) Tc).card:ℝ)*P≤(6*Â n)^(m+1)*(Cs*Real.exp (-cs*Ģ (Â n))):=È (Ð O7 DG) (Ä DH h6);have V0:(((m:ℝ)+1)*(Wn*(6*Â n)^m))*(2*(C/Â n)^(m+1))+(6*Â n)^(m+1)*(Cs*Real.exp (-cs*Ģ (Â n)))=K1*(Wn/Â n)+K2*((Â n)^(m+1)*Real.exp (-cs*Ģ (Â n))):=by rw[J5,P_,b0,b0,zf,fC,fC];field_simp
   linarith
  rw[ß,←ad];calc|∑f:(Ķ (m+1)↪(À (n+1):â ℕ)),(a f-b f)|≤∑f:(Ķ (m+1)↪(À (n+1):â ℕ)),|a f-b f|:=dw _ _
  _=∑f∈aj n (m+1) Tc,|a f-b f|:=ŷ
  _≤_:=aG
  _≤_:=iL
end B2
end
namespace F2
lemma ex:Ef:=AH
end F2
lemma ep:Ef:=AH
lemma ex:Ef:=AH
namespace C6
lemma m_(D A:ℝ)(hD:0<D)(hA:0<A):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀j∈ģ n,∀G:ℕ→ℝ→ℂ,qz D (Â n) G→‖(∫α in Á (0:ℝ) 1,G (ç α j) (Ė α n j))-cY G‖≤C*(Â n)^(-A):=by obtain⟨C,hC,tI⟩:=ep 1 D A hD hA;refine⟨C,hC,?_⟩;filter_upwards[tI]with n hn j hj G hG;have h:=hn (rJ j) (tn hj) (fun _=>G) (fun _ _=>hG);simpa using h
end C6
section
open scoped Real
namespace A5
lemma fM(D A:ℝ)(hD:0<D)(hA:0<A):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀j∈ģ n,∀(ē N:ℕ)(δ:ℝ),0<δ→∀Bs:ℕ→Ļ ℝ,(∀a,Í (Bs a))→(ē:ℝ)≤(Â n)^D→(N:ℝ)≤(Â n)^D→((ē:ℝ)+1)*((2*(N:ℝ)+1)*(1+A1.ě N δ))≤(Â n)^D→Ó (cZ N ē δ Bs)-C*(Â n)^(-A)≤(∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j))∧(∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j))≤Ó (c3 N ē δ Bs)+C*(Â n)^(-A):=by
 obtain⟨C,hC,tI⟩:=C6.m_ D A hD hA;refine⟨C,hC,?_⟩;filter_upwards[tI]with n hn j hj ē N δ bF Bs zd nr oW vK;have GF:é (fun α:ℝ=>ϖ ē Bs (ç α j) (Ė α n j)) (Á (0:ℝ) 1):=ő (cj ē zd) (cP ē Bs) n j;have Lh:é (fun α:ℝ=>c3 N ē δ Bs (ç α j) (Ė α n j)) (Á (0:ℝ) 1):=ő (fN N ē δ Bs) (is N ē δ Bs) n j;have Lg:é (fun α:ℝ=>cZ N ē δ Bs (ç α j) (Ė α n j)) (Á (0:ℝ) 1):=ő (jR N ē δ Bs) (k4 N ē δ Bs) n j;have qK:∀f:ℕ→ℝ→ℝ,qz D (Â n) (fun a θ=>((f a θ:ℝ):ℂ))→|(∫α in Á (0:ℝ) 1,f (ç α j) (Ė α n j))-Ó f|≤C*(Â n)^(-A):=by intro f hf;have h:=hn j hj _ hf;rw[fw]at h;have hint:(∫α in Á (0:ℝ) 1,((f (ç α j) (Ė α n j):ℝ):ℂ))=((∫α in Á (0:ℝ) 1,f (ç α j) (Ė α n j):ℝ):ℂ):=ĳ;rw[hint,←tD,ξ,ß]at h;exact h
 have u3:=qK _ (oN D (Â n) ē N δ Bs nr oW vK);have Ik:=qK _ (xu D (Â n) ē N δ Bs nr oW vK);have Ts:(∫α in Á (0:ℝ) 1,cZ N ē δ Bs (ç α j) (Ė α n j))≤∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j):=ϒ Lg GF ó (fun α _=>kJ bF Bs _ _);have Tr:(∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j))≤∫α in Á (0:ℝ) 1,c3 N ē δ Bs (ç α j) (Ė α n j):=ϒ GF Lh ó (fun α _=>gy bF Bs _ _);have Mi:=cL.mp u3;have Mh:=cL.mp Ik;exact⟨by linarith[Mh.2],by linarith[Mi.1]⟩
set_option maxHeartbeats 1000000 in lemma tZ(m:ℕ){ε:ℝ}(ś:0<ε):∀ᶠn:ℕ in ì,∀j∈ģ n,∀Bs:ℕ→Ļ ℝ,(∀a,Í (Bs a))→(∀a,A8.å m (Bs a))→|Â n*(∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j))-Â n*Ó (ĝ Bs)|≤ε:=by
 obtain⟨C,hC,tI⟩:=fM 11 2 (by norm_num) (by norm_num);obtain⟨ό,oq,fj⟩:=jT;have gj:∀ᶠn:ℕ in ì,max 4 ((8*(m:ℝ)+7+C+ό)/ε)≤Â n:=A6.Ü.eventually_ge_atTop _;filter_upwards[tI,gj]with n hn GV j hj Bs r6 wM;have EB:(4:ℝ)≤Â n:=È (Ş _ _) GV;have IV:(8*(m:ℝ)+7+C+ό)/ε≤Â n:=È (Ũ _ _) GV;set L:ℝ:=Â n with GU;have ja:(0:ℝ)<L:=by linarith
 have ye:(0:ℝ)<L^2:=by positivity
 have hu:(0:ℝ)<1/L^2:=by positivity
 have Ij:(0:ℝ)≤(m:ℝ):=Ĕ m;obtain⟨lX,Bl,ls,nr,oW,vK⟩:=uP EB;set δ:ℝ:=eE L with lY;set N:ℕ:=lc L with xX;set ē:ℕ:=m7 L with ul;have tf:δ=1/L^2:=by rw[lY,eE]
 have zA:0≤A1.ě N δ:=A1.ϧ N δ;have Gi:(4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ≤(8*(m:ℝ)+5)*(1/L^2):=by
  have Db:A1.ě N δ≤(1/L^2)/4:=by
   have he:(1:ℝ)/(4*L^2)=(1/L^2)/4:=by ring
   linarith[ls]
  have ū:(4*(m:ℝ)+2)*(2*δ)=(8*(m:ℝ)+4)*(1/L^2):=by rw[tf];ring
  linarith[ū,Db,hu]
 have yM:L^(-(2:ℝ))=1/L^2:=by
  have h2:(2:ℝ)=((2:ℕ):ℝ):=by norm_num
  rw[jf ja.le,h2,Α,jB]
 obtain⟨jv,LA⟩:=hn j hj ē N δ lX Bs r6 nr oW vK;have GX:∀a θ,|ϖ ē Bs a θ|≤1+A1.ě N δ:=fun a θ=>(cP ē Bs a θ).trans (by linarith);have O0:Ó (cZ N ē δ Bs)≤Ó (ϖ ē Bs):=b8 (jR N ē δ Bs) (cj ē r6) (k4 N ē δ Bs) GX (fun a θ=>kJ lX Bs a θ);have PQ:Ó (ϖ ē Bs)≤Ó (c3 N ē δ Bs):=b8 (cj ē r6) (fN N ē δ Bs) GX (is N ē δ Bs) (fun a θ=>gy lX Bs a θ);have AY:=eD (m:=m) N ē lX Bs wM;have CJ:=(c8 ē r6 n j).trans (fj j ē);have AQ:=fa ē Bs;have yM:L^(-(2:ℝ))=1/L^2:=by
  have h2:(2:ℝ)=((2:ℕ):ℝ):=by norm_num
  rw[jf ja.le,h2,Α,jB]
 have tf:δ=1/L^2:=by rw[lY,eE]
 have Ij:(0:ℝ)≤(m:ℝ):=Ĕ m;have hu:(0:ℝ)<1/L^2:=by positivity
 have Gi:(4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ≤(8*(m:ℝ)+5)*(1/L^2):=by
  have Db:A1.ě N δ≤(1/L^2)/4:=by
   have he:(1:ℝ)/(4*L^2)=(1/L^2)/4:=by ring
   linarith[ls]
  have ū:(4*(m:ℝ)+2)*(2*δ)=(8*(m:ℝ)+4)*(1/L^2):=by rw[tf];ring
  linarith[ū,Db,hu]
 have yh:(0:ℝ)<(ē:ℝ)+1:=by positivity
 have QE:L^2≤(ē:ℝ)+1:=by linarith
 have Lo:ό/((ē:ℝ)+1)≤ό*(1/L^2):=by
  rw[ď yh];have r1:ό*(1/L^2)*((ē:ℝ)+1)=ό*(((ē:ℝ)+1)/L^2):=by ring
  rw[r1];have h1:(1:ℝ)≤((ē:ℝ)+1)/L^2:=by rw[Ů ye];linarith
  have h2:=Ä h1 oq.le;rw[ž]at h2;exact h2
 have Lk:Å (1+1/((ē:ℝ)+1))/Å 2≤2*(1/L^2):=by
  have hx:(0:ℝ)<1/((ē:ℝ)+1):=by positivity
  have Ny:1/((ē:ℝ)+1)≤1/L^2:=by rw[ŝ yh ye];linarith
  have u2:Å (1+1/((ē:ℝ)+1))≤1/L^2:=È (C3.nj hx) Ny;have ua:(1:ℝ)/2<Å 2:=by have:=aD;linarith
  rw[ď (by linarith:(0:ℝ)<Å 2)];have h3:(0:ℝ)≤(1/L^2)*(2*Å 2-1):=ō hu.le (by linarith);linarith[u2,h3]
 have MN:|(∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j))-Ó (ϖ ē Bs)|≤((4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ)+C*L^(-(2:ℝ)):=by rw[cL];exact⟨by linarith,by linarith⟩
 have zt:|(∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j))-Ó (ĝ Bs)|≤ό/((ē:ℝ)+1)+(((4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ)+C*L^(-(2:ℝ)))+Å (1+1/((ē:ℝ)+1))/Å 2:=by
  have h1:|(∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j))-(∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j))|≤ό/((ē:ℝ)+1):=by rw[b1];exact CJ
  have ū:=gq (∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j)) (∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j)) (Ó (ĝ Bs));have oU:=gq (∫α in Á (0:ℝ) 1,ϖ ē Bs (ç α j) (Ė α n j)) (Ó (ϖ ē Bs)) (Ó (ĝ Bs));linarith[h1,MN,AQ,ū,oU]
 have Jo:C*L^(-(2:ℝ))=C*(1/L^2):=by rw[yM]
 have HO:|(∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j))-Ó (ĝ Bs)|≤(8*(m:ℝ)+7+C+ό)*(1/L^2):=by
  have no:(8*(m:ℝ)+7+C+ό)*(1/L^2)=(8*(m:ℝ)+5)*(1/L^2)+C*(1/L^2)+ό*(1/L^2)+2*(1/L^2):=by ring
  rw[no];linarith[zt,Gi,Lo,Lk,Jo]
 have d3:|L*(∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j))-L*Ó (ĝ Bs)|=L*|(∫α in Á (0:ℝ) 1,ĝ Bs (ç α j) (Ė α n j))-Ó (ĝ Bs)|:=by rw[←vr,ſ,nD ja]
 rw[d3];have ū:=Ä HO ja.le;have ef:L*((8*(m:ℝ)+7+C+ό)*(1/L^2))=(8*(m:ℝ)+7+C+ό)/L:=by field_simp
 rw[ef]at ū;refine ū.trans ?_;rw[ď ja];rw[ď ś]at IV;linarith
end A5
end
namespace C4
open A5
set_option maxHeartbeats 1000000 in lemma kf(r m:ℕ)(D A:ℝ)(hD:0<D)(hA:0<A):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀j:ℕ→ℕ,bY n r j→∀(ē N:ℕ)(δ:ℝ),0<δ→A1.ě N δ≤1→∀Bs:ℕ→ℕ→Ļ ℝ,(∀Ô a,Í (Bs Ô a))→(∀Ô a,A8.å m (Bs Ô a))→(ē:ℝ)≤(Â n)^D→(N:ℝ)≤(Â n)^D→((ē:ℝ)+1)*((2*(N:ℝ)+1)*(1+A1.ě N δ))≤(Â n)^D→|(∫α in Á (0:ℝ) 1,∏Ô∈À r,ϖ ē (Bs Ô) (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À r,Ó (ϖ ē (Bs Ô))|≤C*((Â n)^(-A)+((4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ)):=by
 classical
  obtain⟨ϩ,nq,zC⟩:=ex r D A hD hA;obtain⟨ό,oq,zB⟩:=fM D A hD hA;obtain⟨f4,DX,II⟩:=C6.m_ D A hD hA;refine⟨ϩ+(2:ℝ)^r*(r+1)*(ό+f4+2),by positivity,?_⟩;filter_upwards[zC,zB,II]with n K8 K7 K6;intro j hj ē N δ bF xS Bs r6 wM nr oW vK;set L:ℝ:=Â n with hL;set Γ:ℝ:=(4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ with Gj;have LL:0≤A1.ě N δ:=A1.ϧ N δ;have HC:0≤Γ:=by rw[Gj];positivity
  have RW:(0:ℝ)≤L^(-A):=g6 (ap n) _;have NF:∀Ô,Ô<r→j Ô∈ģ n:=hj.1.2.2;set M:ℕ→ℕ→ℝ→ℝ:=fun Ô=>c3 N ē δ (Bs Ô)with hM;set I:ℕ→ℕ→ℝ→ℝ:=fun Ô=>ϖ ē (Bs Ô)with hI;set mn:ℕ→ℕ→ℝ→ℝ:=fun Ô=>cZ N ē δ (Bs Ô)with Gx;have P1:∀Ô a θ,|M Ô a θ|≤2:=fun Ô a θ=>(is N ē δ (Bs Ô) a θ).trans (by linarith);have Jf:∀Ô a θ,|I Ô a θ|≤2:=fun Ô a θ=>(cP ē (Bs Ô) a θ).trans (by norm_num);have R1:∀Ô a,á (M Ô a):=fun Ô a=>fN N ē δ (Bs Ô) a;have Bf:∀Ô a,á (I Ô a):=fun Ô a=>cj ē (r6 Ô) a;have ww:|(∫α in Á (0:ℝ) 1,∏Ô∈À r,M Ô (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À r,Ó (M Ô)|≤ϩ*L^(-A):=by
   have hF:∀Ô,Ô<r→qz D L (fun a θ=>((M Ô a θ:ℝ):ℂ)):=fun Ô _=>oN D L ē N δ (Bs Ô) nr oW vK;have h:=K8 j hj (fun Ô a θ=>((M Ô a θ:ℝ):ℂ)) hF;have e1:(fun α:ℝ=>∏Ô∈À r,((M Ô (ç α (j Ô)) (Ė α n (j Ô)):ℝ):ℂ))=fun α:ℝ=>((∏Ô∈À r,M Ô (ç α (j Ô)) (Ė α n (j Ô)):ℝ):ℂ):=by funext α;push_cast;ring
   have e2:∀Ô,cY (fun a θ=>((M Ô a θ:ℝ):ℂ))=((Ó (M Ô):ℝ):ℂ):=fun Ô=>fw (M Ô);rw[e1]at h;simp only[e2]at h;rw[ĳ,←Complex.ofReal_prod,←tD,ξ,ß]at h;exact h
  have CZ:∀Ô,Ô<r→(∫α in Á (0:ℝ) 1,|I Ô (ç α (j Ô)) (Ė α n (j Ô))-M Ô (ç α (j Ô)) (Ė α n (j Ô))|)≤Γ+(ό+f4)*L^(-A):=by
   intro Ô bP;have Qd:∀a θ,I Ô a θ≤M Ô a θ:=fun a θ=>gy bF (Bs Ô) a θ;have Qi:é (fun α:ℝ=>I Ô (ç α (j Ô)) (Ė α n (j Ô))) (Á (0:ℝ) 1):=ő (Bf Ô) (Jf Ô) n (j Ô);have Uv:é (fun α:ℝ=>M Ô (ç α (j Ô)) (Ė α n (j Ô))) (Á (0:ℝ) 1):=ő (R1 Ô) (P1 Ô) n (j Ô);have d3:(∫α in Á (0:ℝ) 1,|I Ô (ç α (j Ô)) (Ė α n (j Ô))-M Ô (ç α (j Ô)) (Ė α n (j Ô))|)=(∫α in Á (0:ℝ) 1,M Ô (ç α (j Ô)) (Ė α n (j Ô)))-∫α in Á (0:ℝ) 1,I Ô (ç α (j Ô)) (Ė α n (j Ô)):=by rw[←ø Uv Qi];refine Ĺ ?_;filter_upwards with α;rw[v8 (by linarith[Qd (ç α (j Ô)) (Ė α n (j Ô))])];ring
   rw[d3];have za:(∫α in Á (0:ℝ) 1,M Ô (ç α (j Ô)) (Ė α n (j Ô)))≤Ó (M Ô)+f4*L^(-A):=by have h:=K6 (j Ô) (NF Ô bP) (fun a θ=>((M Ô a θ:ℝ):ℂ)) (oN D L ē N δ (Bs Ô) nr oW vK);rw[fw,ĳ,←tD,ξ,ß]at h;have:=(cL.mp h).2;linarith
   have jv:Ó (mn Ô)-ό*L^(-A)≤∫α in Á (0:ℝ) 1,I Ô (ç α (j Ô)) (Ė α n (j Ô)):=(K7 (j Ô) (NF Ô bP) ē N δ bF (Bs Ô) (r6 Ô) nr oW vK).1;have AY:Ó (M Ô)-Ó (mn Ô)≤Γ:=eD (m:=m) N ē bF (Bs Ô) (wM Ô);linarith
  have OH:|(∫α in Á (0:ℝ) 1,∏Ô∈À r,I Ô (ç α (j Ô)) (Ė α n (j Ô)))-∫α in Á (0:ℝ) 1,∏Ô∈À r,M Ô (ç α (j Ô)) (Ė α n (j Ô))|≤(2:ℝ)^r*(r*(Γ+(ό+f4)*L^(-A))):=by
   refine È (eA (K:=2) (by norm_num) Bf R1 Jf P1 n r j) ?_;refine Ä ?_ (by positivity);calc∑Ô∈À r,∫α in Á (0:ℝ) 1,|I Ô (ç α (j Ô)) (Ė α n (j Ô))-M Ô (ç α (j Ô)) (Ė α n (j Ô))|≤∑Eb∈À r,(Γ+(ό+f4)*L^(-A)):=æ fun Ô bP=>CZ Ô (à.mp bP)
   _=r*(Γ+(ό+f4)*L^(-A)):=by rw[ą,Ĉ,Ħ]
  have H2:|(∏Ô∈À r,Ó (I Ô))-∏Ô∈À r,Ó (M Ô)|≤(2:ℝ)^r*(r*Γ):=by
   have Uk:∀Ô,|Ó (I Ô)|≤2:=fun Ô=>aJ (Jf Ô);have Uj:∀Ô,|Ó (M Ô)|≤2:=fun Ô=>aJ (P1 Ô);refine È (ao (fun Ô=>Ó (I Ô)) (fun Ô=>Ó (M Ô)) (by norm_num:(1:ℝ)≤2) Uk Uj r) ?_;refine Ä ?_ (by positivity);have dE:∀Ô,|Ó (I Ô)-Ó (M Ô)|≤Γ:=by intro Ô;have VD:Ó (mn Ô)≤Ó (I Ô):=b8 (K:=1+A1.ě N δ) (jR N ē δ (Bs Ô)) (Bf Ô) (k4 N ē δ (Bs Ô)) (fun a θ=>(cP ē (Bs Ô) a θ).trans (by linarith)) (fun a θ=>kJ bF (Bs Ô) a θ);have VU:Ó (I Ô)≤Ó (M Ô):=b8 (K:=1+A1.ě N δ) (Bf Ô) (fN N ē δ (Bs Ô)) (fun a θ=>(cP ē (Bs Ô) a θ).trans (by linarith)) (is N ē δ (Bs Ô)) (fun a θ=>gy bF (Bs Ô) a θ);have AY:Ó (M Ô)-Ó (mn Ô)≤Γ:=eD (m:=m) N ē bF (Bs Ô) (wM Ô);rw[cL];constructor<;>linarith
   calc∑Ô∈À r,|Ó (I Ô)-Ó (M Ô)|≤∑Eb∈À r,Γ:=æ fun Ô _=>dE Ô
   _=r*Γ:=by rw[ą,Ĉ,Ħ]
  have zt:|(∫α in Á (0:ℝ) 1,∏Ô∈À r,I Ô (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À r,Ó (I Ô)|≤(2:ℝ)^r*(r*(Γ+(ό+f4)*L^(-A)))+ϩ*L^(-A)+(2:ℝ)^r*(r*Γ):=by
   have h1:=gq (∫α in Á (0:ℝ) 1,∏Ô∈À r,I Ô (ç α (j Ô)) (Ė α n (j Ô))) (∫α in Á (0:ℝ) 1,∏Ô∈À r,M Ô (ç α (j Ô)) (Ė α n (j Ô))) (∏Ô∈À r,Ó (I Ô));have h2:=gq (∫α in Á (0:ℝ) 1,∏Ô∈À r,M Ô (ç α (j Ô)) (Ė α n (j Ô))) (∏Ô∈À r,Ó (M Ô)) (∏Ô∈À r,Ó (I Ô));have h3:|(∏Ô∈À r,Ó (M Ô))-∏Ô∈À r,Ó (I Ô)|≤(2:ℝ)^r*(r*Γ):=by rw[b1];exact H2
   linarith
  refine È zt ?_;have Ey:(0:ℝ)≤(r:ℝ):=Ĕ r;have U6:(0:ℝ)<(2:ℝ)^r:=by positivity
  have no:(ϩ+(2:ℝ)^r*(r+1)*(ό+f4+2))*(L^(-A)+Γ)=ϩ*L^(-A)+ϩ*Γ+(2:ℝ)^r*(r+1)*(ό+f4+2)*L^(-A)+(2:ℝ)^r*(r+1)*(ό+f4+2)*Γ:=by ring
  rw[no];have e1:(2:ℝ)^r*(r*((ό+f4)*L^(-A)))≤(2:ℝ)^r*(r+1)*(ό+f4+2)*L^(-A):=by
   have rq:(r:ℝ)*(ό+f4)≤((r:ℝ)+1)*(ό+f4+2):=by nlinarith only[oq,DX]
   have hl:(2:ℝ)^r*(r*((ό+f4)*L^(-A)))=((2:ℝ)^r*L^(-A))*((r:ℝ)*(ό+f4)):=by ring
   have Fh:(2:ℝ)^r*(r+1)*(ό+f4+2)*L^(-A)=((2:ℝ)^r*L^(-A))*(((r:ℝ)+1)*(ό+f4+2)):=by ring
   rw[hl,Fh];exact Ä rq (by positivity)
  have e2:(2:ℝ)^r*(r*Γ)+(2:ℝ)^r*(r*Γ)≤(2:ℝ)^r*(r+1)*(ό+f4+2)*Γ:=by
   have rq:2*(r:ℝ)≤((r:ℝ)+1)*(ό+f4+2):=by nlinarith only[oq,DX]
   have hl:(2:ℝ)^r*(r*Γ)+(2:ℝ)^r*(r*Γ)=((2:ℝ)^r*Γ)*(2*(r:ℝ)):=by ring
   have Fh:(2:ℝ)^r*(r+1)*(ό+f4+2)*Γ=((2:ℝ)^r*Γ)*(((r:ℝ)+1)*(ό+f4+2)):=by ring
   rw[hl,Fh];exact Ä rq (by positivity)
  have e3:(0:ℝ)≤ϩ*Γ:=by positivity
  have e4:(2:ℝ)^r*((r:ℝ)*(Γ+(ό+f4)*L^(-A)))=(2:ℝ)^r*(r*Γ)+(2:ℝ)^r*(r*((ό+f4)*L^(-A))):=by ring
  linarith only[e1,e2,e3,e4]
set_option maxHeartbeats 1000000 in lemma jN(r m:ℕ)(D A:ℝ)(hD:0<D)(hA:0<A):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀j:ℕ→ℕ,bY n r j→∀(ē N:ℕ)(δ:ℝ),0<δ→A1.ě N δ≤1→∀Bs:ℕ→ℕ→Ļ ℝ,(∀Ô a,Í (Bs Ô a))→(∀Ô a,A8.å m (Bs Ô a))→(ē:ℝ)≤(Â n)^D→(N:ℝ)≤(Â n)^D→((ē:ℝ)+1)*((2*(N:ℝ)+1)*(1+A1.ě N δ))≤(Â n)^D→|(∫α in Á (0:ℝ) 1,∏Ô∈À r,ĝ (Bs Ô) (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À r,Ó (ĝ (Bs Ô))|≤C*((Â n)^(-A)+((4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ)+1/((ē:ℝ)+1)+Å (1+1/((ē:ℝ)+1))/Å 2):=by
 classical
  obtain⟨y8,Se,IH⟩:=kf r m D A hD hA;obtain⟨g1,DW,fj⟩:=jT;refine⟨y8+(2:ℝ)^r*(r+1)*(g1+1),by positivity,?_⟩;filter_upwards[IH]with n hn;intro j hj ē N δ bF xS Bs r6 wM nr oW vK;set L:ℝ:=Â n with hL;set Γ:ℝ:=(4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ with Gj;set T:ℝ:=1/((ē:ℝ)+1)with hT;set S:ℝ:=Å (1+1/((ē:ℝ)+1))/Å 2 with hS;have LL:0≤A1.ě N δ:=A1.ϧ N δ;have HC:0≤Γ:=by rw[Gj];positivity
  have Au:0≤T:=by rw[hT];positivity
  have Um:0≤S:=by
   rw[hS];have h1:(0:ℝ)≤Å (1+1/((ē:ℝ)+1)):=fZ (by
    have hx:(0:ℝ)<1/((ē:ℝ)+1):=by positivity
    linarith only[hx]);have h2:(0:ℝ)<Å 2:=by have:=aD;linarith only[this]
   exact cp h1 h2.le
  have RW:(0:ℝ)≤L^(-A):=g6 (ap n) _;set I:ℕ→ℕ→ℝ→ℝ:=fun Ô=>ϖ ē (Bs Ô)with hI;set J:ℕ→ℕ→ℝ→ℝ:=fun Ô=>ĝ (Bs Ô)with hJ;have Jf:∀Ô a θ,|I Ô a θ|≤2:=fun Ô a θ=>(cP ē (Bs Ô) a θ).trans (by norm_num);have Qa:∀Ô a θ,|J Ô a θ|≤2:=fun Ô a θ=>(ca (Bs Ô) a θ).trans (by norm_num);have Bf:∀Ô a,á (I Ô a):=fun Ô a=>cj ē (r6 Ô) a;have R6:∀Ô a,á (J Ô a):=fun Ô a=>nh (r6 Ô) a;have kc:∀Ô a θ,I Ô a θ≤J Ô a θ:=by
   intro Ô a θ;simp only[hI,hJ,ϖ,ĝ];by_cases hc:a≤ē;·simp[hc]
   ·simp[hc];exact A1.cM (Bs Ô a) θ
  have CZ:∀Ô:ℕ,(∫α in Á (0:ℝ) 1,|J Ô (ç α (j Ô)) (Ė α n (j Ô))-I Ô (ç α (j Ô)) (Ė α n (j Ô))|)≤g1*T:=by
   intro Ô;have Qi:é (fun α:ℝ=>I Ô (ç α (j Ô)) (Ė α n (j Ô))) (Á (0:ℝ) 1):=ő (Bf Ô) (Jf Ô) n (j Ô);have UF:é (fun α:ℝ=>J Ô (ç α (j Ô)) (Ė α n (j Ô))) (Á (0:ℝ) 1):=ő (R6 Ô) (Qa Ô) n (j Ô);have d3:(∫α in Á (0:ℝ) 1,|J Ô (ç α (j Ô)) (Ė α n (j Ô))-I Ô (ç α (j Ô)) (Ė α n (j Ô))|)=(∫α in Á (0:ℝ) 1,J Ô (ç α (j Ô)) (Ė α n (j Ô)))-∫α in Á (0:ℝ) 1,I Ô (ç α (j Ô)) (Ė α n (j Ô)):=by rw[←ø UF Qi];refine Ĺ ?_;filter_upwards with α;exact è (by linarith[kc Ô (ç α (j Ô)) (Ė α n (j Ô))])
   rw[d3];have h1:=c8 ē (r6 Ô) n (j Ô);have h2:=fj (j Ô) ē;have h3:g1/((ē:ℝ)+1)=g1*T:=by rw[hT];ring
   have h4:=(cL.mp h1).1;linarith[h2,h3,h4]
  have H1:|(∫α in Á (0:ℝ) 1,∏Ô∈À r,J Ô (ç α (j Ô)) (Ė α n (j Ô)))-∫α in Á (0:ℝ) 1,∏Ô∈À r,I Ô (ç α (j Ô)) (Ė α n (j Ô))|≤(2:ℝ)^r*(r*(g1*T)):=by
   refine È (eA (K:=2) (by norm_num) R6 Bf Qa Jf n r j) ?_;refine Ä ?_ (by positivity);calc∑Ô∈À r,∫α in Á (0:ℝ) 1,|J Ô (ç α (j Ô)) (Ė α n (j Ô))-I Ô (ç α (j Ô)) (Ė α n (j Ô))|≤∑Eb∈À r,(g1*T):=æ fun Ô _=>CZ Ô
   _=r*(g1*T):=by rw[ą,Ĉ,Ħ]
  have H0:|(∏Ô∈À r,Ó (I Ô))-∏Ô∈À r,Ó (J Ô)|≤(2:ℝ)^r*(r*S):=by
   refine È (ao (fun Ô=>Ó (I Ô)) (fun Ô=>Ó (J Ô)) (by norm_num:(1:ℝ)≤2) (fun Ô=>aJ (Jf Ô)) (fun Ô=>aJ (Qa Ô)) r) ?_;refine Ä ?_ (by positivity);calc∑Ô∈À r,|Ó (I Ô)-Ó (J Ô)|≤∑Eb∈À r,S:=æ fun Ô _=>fa ē (Bs Ô)
   _=r*S:=by rw[ą,Ĉ,Ħ]
  have HZ:=hn j hj ē N δ bF xS Bs r6 wM nr oW vK;have zt:|(∫α in Á (0:ℝ) 1,∏Ô∈À r,J Ô (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À r,Ó (J Ô)|≤(2:ℝ)^r*(r*(g1*T))+y8*(L^(-A)+Γ)+(2:ℝ)^r*(r*S):=by have h1:=gq (∫α in Á (0:ℝ) 1,∏Ô∈À r,J Ô (ç α (j Ô)) (Ė α n (j Ô))) (∫α in Á (0:ℝ) 1,∏Ô∈À r,I Ô (ç α (j Ô)) (Ė α n (j Ô))) (∏Ô∈À r,Ó (J Ô));have h2:=gq (∫α in Á (0:ℝ) 1,∏Ô∈À r,I Ô (ç α (j Ô)) (Ė α n (j Ô))) (∏Ô∈À r,Ó (I Ô)) (∏Ô∈À r,Ó (J Ô));linarith only[H1,H0,HZ,h1,h2]
  refine È zt ?_;have U6:(0:ℝ)<(2:ℝ)^r:=by positivity
  have Ey:(0:ℝ)≤(r:ℝ):=Ĕ r;have eT:(2:ℝ)^r*((r:ℝ)*(g1*T))≤(2:ℝ)^r*((r:ℝ)+1)*(g1+1)*T:=by
   have rq:(r:ℝ)*g1≤((r:ℝ)+1)*(g1+1):=by nlinarith only[DW]
   have hl:(2:ℝ)^r*((r:ℝ)*(g1*T))=((2:ℝ)^r*T)*((r:ℝ)*g1):=by ring
   have Fh:(2:ℝ)^r*((r:ℝ)+1)*(g1+1)*T=((2:ℝ)^r*T)*(((r:ℝ)+1)*(g1+1)):=by ring
   rw[hl,Fh];exact Ä rq (by positivity)
  have eS:(2:ℝ)^r*((r:ℝ)*S)≤(2:ℝ)^r*((r:ℝ)+1)*(g1+1)*S:=by
   have rq:(r:ℝ)≤((r:ℝ)+1)*(g1+1):=by nlinarith only[DW]
   have hl:(2:ℝ)^r*((r:ℝ)*S)=((2:ℝ)^r*S)*(r:ℝ):=by ring
   have Fh:(2:ℝ)^r*((r:ℝ)+1)*(g1+1)*S=((2:ℝ)^r*S)*(((r:ℝ)+1)*(g1+1)):=by ring
   rw[hl,Fh];exact Ä rq (by positivity)
  have no:(y8+(2:ℝ)^r*((r:ℝ)+1)*(g1+1))*(L^(-A)+Γ+T+S)=y8*(L^(-A)+Γ)+y8*T+y8*S+(2:ℝ)^r*((r:ℝ)+1)*(g1+1)*(L^(-A)+Γ)+(2:ℝ)^r*((r:ℝ)+1)*(g1+1)*T+(2:ℝ)^r*((r:ℝ)+1)*(g1+1)*S:=by ring
  rw[no];have p1:(0:ℝ)≤y8*T:=by positivity
  have p2:(0:ℝ)≤y8*S:=by positivity
  have p3:(0:ℝ)≤(2:ℝ)^r*((r:ℝ)+1)*(g1+1)*(L^(-A)+Γ):=by positivity
  linarith[eT,eS,p1,p2,p3]
set_option maxHeartbeats 1000000 in lemma gQ(r m:ℕ){A:ℝ}(hA:0<A):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀j:ℕ→ℕ,bY n r j→∀Bs:ℕ→ℕ→Ļ ℝ,(∀Ô a,Í (Bs Ô a))→(∀Ô a,A8.å m (Bs Ô a))→|(∫α in Á (0:ℝ) 1,∏Ô∈À r,ĝ (Bs Ô) (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À r,Ó (ĝ (Bs Ô))|≤C*(Â n)^(-A):=by
 classical
  set s:ℕ:=max 1 ⌈A⌉₊with Re;have Rf:1≤ s:=Ş _ _;have S_:A≤(s:ℝ):=by refine È (bR A) ?_;exact_mod_cast Ũ 1 ⌈A⌉₊
  obtain⟨C,hC,tI⟩:=jN r m (((4*s+3:ℕ):ℝ)) A (by positivity) hA;refine⟨C*(8*m+9),by positivity,?_⟩;have UA:∀ᶠn:ℕ in ì,(4:ℝ)≤Â n:=A6.Ü.eventually_ge_atTop 4;filter_upwards[tI,UA]with n hn EB;intro j hj Bs r6 wM;set L:ℝ:=Â n with hL;have ja:(0:ℝ)<L:=by linarith
  have EC:(1:ℝ)≤L:=by linarith
  have NQ:(1:ℝ)≤L^s:=Bp EC;have yd:(0:ℝ)<L^s:=by positivity
  obtain⟨lX,Bl,ls,nr,oW,vK⟩:=tV s Rf EB;set δ:ℝ:=a_ s L with lY;set N:ℕ:=aF s L with xX;set ē:ℕ:=gu s L with ul;have zA:(0:ℝ)≤A1.ě N δ:=A1.ϧ N δ;have xS:A1.ě N δ≤1:=by refine ls.trans ?_;rw[kV (by positivity)];nlinarith only[NQ]
  have qM:=hn j hj ē N δ lX xS Bs r6 wM nr oW vK;refine È qM ?_;have lr:1/L^s≤L^(-A):=by
   have h1:(1:ℝ)/L^s=L^(-(s:ℝ)):=by rw[jf ja.le,Α,jB]
   rw[h1];exact vt EC (by linarith only[S_])
  have tf:δ=1/L^s:=rfl;have Gj:(4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ≤(8*(m:ℝ)+5)*(1/L^s):=by
   have RG:2*A1.ě N δ≤1/L^s:=by
    have:A1.ě N δ≤1/(4*L^s):=ls;have r1:(1:ℝ)/(4*L^s)=(1/L^s)/4:=by ring
    rw[r1]at this;linarith only[lX,tf,this]
   have RI:(4*(m:ℝ)+2)*(2*δ)=(8*(m:ℝ)+4)*(1/L^s):=by rw[tf];ring
   linarith only[RG,RI]
  have yh:(0:ℝ)<(ē:ℝ)+1:=by positivity
  have hT:1/((ē:ℝ)+1)≤1/L^s:=by rw[ŝ yh yd];linarith only[Bl]
  have hS:Å (1+1/((ē:ℝ)+1))/Å 2≤2*(1/L^s):=by
   have hx:(0:ℝ)<1/((ē:ℝ)+1):=by positivity
   have u2:Å (1+1/((ē:ℝ)+1))≤1/L^s:=È (C3.nj hx) hT;have ua:(1:ℝ)/2<Å 2:=by have:=aD;linarith only[this]
   have hu:(0:ℝ)<1/L^s:=by positivity
   rw[ď (by linarith only[ua]:(0:ℝ)<Å 2)];nlinarith only[u2,lX,ua,tf]
  have RW:(0:ℝ)≤L^(-A):=g6 ja.le _;have Gz:(0:ℝ)≤(m:ℝ):=Ĕ m;have HO:L^(-A)+((4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ)+1/((ē:ℝ)+1)+Å (1+1/((ē:ℝ)+1))/Å 2≤(8*(m:ℝ)+9)*L^(-A):=by have ū:(8*(m:ℝ)+5)*(1/L^s)≤(8*(m:ℝ)+5)*L^(-A):=Ä lr (by linarith only[]);have oU:2*(1/L^s)≤2*L^(-A):=Ä lr (by norm_num);linarith only[Gj,hT,hS,lr,ū,oU]
  calc C*(L^(-A)+((4*(m:ℝ)+2)*(2*δ)+2*A1.ě N δ)+1/((ē:ℝ)+1)+Å (1+1/((ē:ℝ)+1))/Å 2)≤C*((8*(m:ℝ)+9)*L^(-A)):=Ä HO hC.le
  _=C*(8*(m:ℝ)+9)*L^(-A):=by ring
lemma i1(m:ℕ){A:ℝ}(hA:0<A):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀j:ℕ→ℕ,bY n 1 j→∀B:ℕ→Ļ ℝ,(∀a,Í (B a))→(∀a,A8.å m (B a))→|(∫α in Á (0:ℝ) 1,ĝ B (ç α (j 0)) (Ė α n (j 0)))-Ó (ĝ B)|≤C*(Â n)^(-A):=by obtain⟨C,hC,tI⟩:=gQ 1 m hA;refine⟨C,hC,?_⟩;filter_upwards[tI]with n hn j hj B UV UX;have h:=hn j hj (fun _=>B) (fun _=>UV) (fun _=>UX);simpa using h
end C4
section
open scoped Real
namespace D2
open A5
lemma fx(B:Ļ ℝ)(Jy:Í B)(Ee:∃δ>0,∀x∈B,δ≤|x|)(AB:∃R:ℝ,∀x∈B,|x|≤R)(Ed:A8.ű B):∃zn zm:ℝ,zn+zm=(Ø B).toReal∧∀ε>0,∀ᶠn:ℕ in ì,∀j∈ģ n,|Â n*unifIoo.real (ğ n B j)-2*Ù*(if JO j then zn else zm)|≤ε:=by
 obtain⟨δ,bF,Bi⟩:=Ee;obtain⟨R,Sl⟩:=AB;obtain⟨m,hm⟩:=Ed;have h0:(0:ℝ)∉B:=by intro h;have:=Bi 0 h;rw[fG]at this;linarith
 have G4:∀x∈ϣ 1 B,δ≤x:=by rintro x⟨mj,v0⟩;rw[aZ]at v0;have:=Bi x v0;rwa[è mj]at this
 have Qx:∀x∈ϣ 1 B,x≤R:=by rintro x⟨mj,v0⟩;rw[aZ]at v0;have:=Sl x v0;rwa[è mj]at this
 have G3:∀x∈ϣ (-1) B,δ≤x:=by rintro x⟨mj,v0⟩;rw[F']at v0;have:=Bi (-x) v0;rwa[jC,è mj]at this
 have Qt:∀x∈ϣ (-1) B,x≤R:=by rintro x⟨mj,v0⟩;rw[F']at v0;have:=Sl (-x) v0;rwa[jC,è mj]at this
 have LG:Ø (ϣ 1 B)≠⊤:=Ŷ bF G4;have LF:Ø (ϣ (-1) B)≠⊤:=Ŷ bF G3;refine⟨(Ø (ϣ 1 B)).toReal,(Ø (ϣ (-1) B)).toReal,?_,?_⟩;·rw[C9.so B Jy ⟨δ,bF,Bi⟩,←yJ h0,←nT Jy h0,iU LG LF]
 intro ε ś;have UQ:∀ᶠn:ℕ in ì,|Â n*Ν (Â n) (ϣ 1 B)-2*Ù*(Ø (ϣ 1 B)).toReal|≤ε/2:=by
  have pC:=dj m bF (ga hm 1) G4 Qx;have QJ:Ç (fun n:ℕ=>|Â n*Ν (Â n) (ϣ 1 B)-2*Ù*(Ø (ϣ 1 B)).toReal|) ì (𝓝 0):=by simpa using(pC.sub (ķ (x:=2*Ù*(Ø (ϣ 1 B)).toReal) (f:=ì))).abs
  exact QJ.eventually_le_const (by linarith)
 have UP:∀ᶠn:ℕ in ì,|Â n*Ν (Â n) (ϣ (-1) B)-2*Ù*(Ø (ϣ (-1) B)).toReal|≤ε/2:=by
  have pC:=dj m bF (ga hm (-1)) G3 Qt;have QJ:Ç (fun n:ℕ=>|Â n*Ν (Â n) (ϣ (-1) B)-2*Ù*(Ø (ϣ (-1) B)).toReal|) ì (𝓝 0):=by simpa using(pC.sub (ķ (x:=2*Ù*(Ø (ϣ (-1) B)).toReal) (f:=ì))).abs
  exact QJ.eventually_le_const (by linarith)
 filter_upwards[tZ (2*m) (half_pos ś),UQ,UP,A6.Ü.eventually_gt_atTop 0]with n HN VK VB hL j hj;have Kw:∀σ:ℝ,σ=(-1:ℝ)^j→|Â n*unifIoo.real (ğ n B j)-Â n*Ν (Â n) (ϣ σ B)|≤ε/2:=by intro σ JP;have tI:=HN j hj (ż σ (Â n) B) (fun a=>fO Jy σ (Â n) a) (fun a=>A8.ck hm σ a (Â n));rw[la hL]at tI;rw[kx Jy n j,←JP];exact tI
 rcases Nat.even_or_odd j with Cy|Cy;·rw[ϋ Cy];have hs:(1:ℝ)=(-1:ℝ)^j:=(Cy.neg_one_pow).symm;have h1:=Kw 1 hs;have ŷ:=gq (Â n*unifIoo.real (ğ n B j)) (Â n*Ν (Â n) (ϣ 1 B)) (2*Ù*(Ø (ϣ 1 B)).toReal);linarith
 ·rw[ϙ (BE.mpr Cy)];have hs:(-1:ℝ)=(-1:ℝ)^j:=(Cy.neg_one_pow).symm;have h1:=Kw (-1) hs;have ŷ:=gq (Â n*unifIoo.real (ğ n B j)) (Â n*Ν (Â n) (ϣ (-1) B)) (2*Ù*(Ø (ϣ (-1) B)).toReal);linarith
lemma eV(B:Ļ ℝ)(Jy:Í B)(Ee:∃δ>0,∀x∈B,δ≤|x|)(AB:∃R:ℝ,∀x∈B,|x|≤R)(Ed:A8.ű B):Ç (fun n:ℕ=>∑j∈ģ n,unifIoo.real (ğ n B j)) ì (𝓝 ((Ø B).toReal)):=by
 obtain⟨zn,zm,ln,KL⟩:=fx B Jy Ee AB Ed;have lq:=C6.cG;set Kr:ℝ:=(Ø B).toReal with SN;set G:ℕ→ℝ:=fun n=>Ù*Kr*(((ģ n).card:ℝ)/Â n)+Ù*(zn-zm)*((∑j∈ģ n,(-1:ℝ)^j)/Â n)with hG;have O9:Ù≠0:=Τ lq;have gf:Ù*Kr*(1/Ù)+Ù*(zn-zm)*0=Kr:=by rw[mul_zero,kr];field_simp
 have MQ:Ç G ì (𝓝 Kr):=by rw[←gf];exact(C9.pe.const_mul _).add (C9.vA.const_mul _)
 have TH:∀j:ℕ,2*Ù*(if JO j then zn else zm)=Ù*(zn+zm)+Ù*(zn-zm)*(-1:ℝ)^j:=by
  intro j;by_cases h:JO j;·rw[ϋ h,h.neg_one_pow];ring
  ·rw[ϙ h,(BE.mp h).neg_one_pow];ring
 have Mt:∀n:ℕ,(∑j∈ģ n,2*Ù*(if JO j then zn else zm))=Ù*Kr*((ģ n).card:ℝ)+Ù*(zn-zm)*(∑j∈ģ n,(-1:ℝ)^j):=by intro n;simp_rw[TH];rw[Ŕ,ą,Ħ,←ĸ,ln];ring
 have uc:Ç (fun n:ℕ=>(∑j∈ģ n,unifIoo.real (ğ n B j))-G n) ì (𝓝 0):=by
  rw[Kk];intro AJ Om;have BY:(0:ℝ)<AJ*Ù/4:=by positivity
  have ĩ:∀ᶠn:ℕ in ì,((ģ n).card:ℝ)/Â n≤2/Ù:=by refine Km ?_ C9.pe;rw[Kb lq lq];nlinarith only[lq]
  filter_upwards[KL (AJ*Ù/4) BY,ĩ,A6.Ü.eventually_gt_atTop 0]with n hn t' hL;have r1:(∑j∈ģ n,unifIoo.real (ğ n B j))-G n=(∑j∈ģ n,(Â n*unifIoo.real (ğ n B j)-2*Ù*(if JO j then zn else zm)))/Â n:=by rw[ad,←ĸ,Mt n,hG];field_simp
  have hb:|∑j∈ģ n,(Â n*unifIoo.real (ğ n B j)-2*Ù*(if JO j then zn else zm))|≤(AJ*Ù/4)*((ģ n).card:ℝ):=by
   refine È (dw _ _) ?_;have h:=d1 (ģ n) (fun j=>|Â n*unifIoo.real (ğ n B j)-2*Ù*(if JO j then zn else zm)|) (AJ*Ù/4) (fun j hj=>hn j hj);rw[Ħ]at h;calc(∑j∈ģ n,|Â n*unifIoo.real (ğ n B j)-2*Ù*(if JO j then zn else zm)|)≤((ģ n).card:ℝ)*(AJ*Ù/4):=h
   _=(AJ*Ù/4)*((ģ n).card:ℝ):=by ring
  have ū:‖(∑j∈ģ n,unifIoo.real (ğ n B j))-G n‖≤(AJ*Ù/4)*(((ģ n).card:ℝ)/Â n):=by
   rw[ß,r1,tA,nD hL,ď hL];calc|∑j∈ģ n,(Â n*unifIoo.real (ğ n B j)-2*Ù*(if JO j then zn else zm))|≤(AJ*Ù/4)*((ģ n).card:ℝ):=hb
   _=(AJ*Ù/4)*(((ģ n).card:ℝ)/Â n)*Â n:=by field_simp
  refine ϻ ū ?_;have h1:(AJ*Ù/4)*(((ģ n).card:ℝ)/Â n)≤(AJ*Ù/4)*(2/Ù):=Ä t' BY.le;have h2:(AJ*Ù/4)*(2/Ù)=AJ/2:=by field_simp;ring
  rw[h2]at h1;linarith only[Om,h1]
 have h:=uc.add MQ;rw[qA]at h;exact Filter.Tendsto.congr (fun n=>by ring) h
end D2
end
namespace D3
open A5 D2 B2 B0 A6
lemma mI(m k:ℕ):∃C:ℝ,0<C∧∀ᶠn:ℕ in ì,∀E:ℕ→Ļ ℝ,(∀x,Í (E x))→(∀x,A8.å m (E x))→∀S:â ℕ,S.card=k→tv n S→|unifIoo.real (⋂x∈(S:Ļ ℕ),ã n (E x) x)-∏x∈S,unifIoo.real (ã n (E x) x)|≤C/(Â n)^(k+1):=by
 classical
  have hA:(0:ℝ)<(k:ℝ)+1:=by positivity
  obtain⟨ϩ,nq,zC⟩:=C4.gQ k (2*m) hA;obtain⟨ό,oq,zB⟩:=C4.i1 (2*m) hA;refine⟨ϩ+k*ό,by positivity,?_⟩;have ja:∀ᶠn:ℕ in ì,(0:ℝ)<Â n:=Ü.eventually_gt_atTop 0;filter_upwards[zC,zB,ja]with n h1 h2 hL E uI FU S ĩ hS;obtain⟨j,hj,fk,iM⟩:=E8.kP ĩ hS;set Bs:ℕ→ℕ→Ļ ℝ:=fun Ô=>ż ((-1:ℝ)^(j Ô)) (Â n) (E (j Ô))with zd;have r6:∀Ô a,Í (Bs Ô a):=fun Ô a=>fO (uI (j Ô)) _ _ a;have wM:∀Ô a,A8.å (2*m) (Bs Ô a):=fun Ô a=>A8.ck (FU (j Ô)) _ a _;have MT:∀Ô,Ô∈À k→ã n (E (j Ô)) (j Ô)=ğ n (E (j Ô)) (j Ô):=fun Ô bP=>mq (hj.1.2.2 Ô (à.mp bP)) _;have P4:unifIoo.real (⋂x∈(S:Ļ ℕ),ã n (E x) x)=∫α in Á (0:ℝ) 1,∏Ô∈À k,ĝ (Bs Ô) (ç α (j Ô)) (Ė α n (j Ô)):=by rw[iM (fun x=>ã n (E x) x)];have L4:(⋂Ô∈(À k:Ļ ℕ),ã n (E (j Ô)) (j Ô))=⋂Ô∈(À k:Ļ ℕ),ğ n (E (j Ô)) (j Ô):=BP (fun Ô bP=>MT Ô (sj.mp bP));rw[L4,m9 uI n k j]
  have PV:∏x∈S,unifIoo.real (ã n (E x) x)=∏Ô∈À k,unifIoo.real (ğ n (E (j Ô)) (j Ô)):=by rw[fk (fun x=>unifIoo.real (ã n (E x) x))];exact ϓ rfl (fun Ô bP=>by rw[MT Ô bP])
  rw[P4,PV];have lo:=h1 j hj Bs r6 wM;have mO:∀Ô∈À k,|unifIoo.real (ğ n (E (j Ô)) (j Ô))-Ó (ĝ (Bs Ô))|≤ό*(Â n)^(-((k:ℝ)+1)):=by intro Ô bP;have sV:bY n 1 (AL (j Ô)):=wO (hj.1.2.2 Ô (à.mp bP));have h:=h2 (AL (j Ô)) sV (Bs Ô) (r6 Ô) (wM Ô);rw[xL]at h;rwa[kx (uI (j Ô)) n (j Ô)]
  have Ct:|(∏Ô∈À k,unifIoo.real (ğ n (E (j Ô)) (j Ô)))-∏Ô∈À k,Ó (ĝ (Bs Ô))|≤(k:ℝ)*(ό*(Â n)^(-((k:ℝ)+1))):=by have qM:=C4.ao (fun Ô=>unifIoo.real (ğ n (E (j Ô)) (j Ô))) (fun Ô=>Ó (ĝ (Bs Ô))) (vs (1:ℝ)) (fun Ô=>qx _) (fun Ô=>C4.aJ (ca (Bs Ô))) k;refine È qM ?_;rw[pW,aZ];refine È (æ mO) ?_;rw[ą,Ĉ,Ħ]
  have ŷ:|(∫α in Á (0:ℝ) 1,∏Ô∈À k,ĝ (Bs Ô) (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À k,unifIoo.real (ğ n (E (j Ô)) (j Ô))|≤(ϩ+(k:ℝ)*ό)*(Â n)^(-((k:ℝ)+1)):=by
   calc|(∫α in Á (0:ℝ) 1,∏Ô∈À k,ĝ (Bs Ô) (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À k,unifIoo.real (ğ n (E (j Ô)) (j Ô))|≤|(∫α in Á (0:ℝ) 1,∏Ô∈À k,ĝ (Bs Ô) (ç α (j Ô)) (Ė α n (j Ô)))-∏Ô∈À k,Ó (ĝ (Bs Ô))|+|(∏Ô∈À k,Ó (ĝ (Bs Ô)))-∏Ô∈À k,unifIoo.real (ğ n (E (j Ô)) (j Ô))|:=gq _ _ _
   _≤ϩ*(Â n)^(-((k:ℝ)+1))+(k:ℝ)*(ό*(Â n)^(-((k:ℝ)+1))):=by refine tz lo ?_;rw[b1];exact Ct
   _=(ϩ+(k:ℝ)*ό)*(Â n)^(-((k:ℝ)+1)):=by ring
  refine È ŷ (ń ?_);have oV:(Â n)^(-((k:ℝ)+1))=((Â n)^(k+1))⁻¹:=by rw[jf hL.le];congr 1;rw[show((k:ℝ)+1)=((k+1:ℕ):ℝ)by push_cast;ring,Α]
  rw[oV,Ų]
lemma nQ(B:Ļ ℝ)(hB:Í B)(wN:∃δ>0,∀x∈B,δ≤|x|)(FY:∃R:ℝ,∀x∈B,|x|≤R)(hint:A8.ű B):Ç (fun n:ℕ=>∑j∈À (n+1),unifIoo.real (ã n B j)) ì (𝓝 ((Ø B).toReal)):=Filter.Tendsto.congr (fun n=>(rF n B).symm) (eV B hB wN FY hint)
lemma iE(c:ℝ)(B:Ļ ℝ)(hB:Í B)(wN:∃δ>0,∀x∈B,δ≤|x|)(FY:∃R:ℝ,∀x∈B,|x|≤R)(hint:A8.ű B):Ç (fun n:ℕ=>∑j∈À (n+1),unifIoo.real (Ý c n B j)) ì (𝓝 ((Ø B).toReal)):=by
 have T0:Ç (fun n:ℕ=>(∑j∈À (n+1),unifIoo.real (Ý c n B j))-∑j∈À (n+1),unifIoo.real (ã n B j)) ì (𝓝 0):=by refine Filter.Tendsto.congr (fun n=>?_) (o1 c B hB wN FY 1);rw[rE n (Ý c n B),rE n (ã n B)]
 have h:=T0.add (nQ B hB wN FY hint);rw[qA]at h;exact Filter.Tendsto.congr (fun n=>by ring) h
end D3
namespace C8
open B0 A6 B2
lemma fV(c:ℝ){δ:ℝ}(bF:0<δ)(k:ℕ):∃wl:ℕ→ℝ,Ç wl ì (𝓝 0)∧∀ᶠn:ℕ in ì,∀E:ℕ→Ļ ℝ,(∀x:ℕ,∀y∈E x,δ≤|y|)→(∑f:Ķ k↪(À (n+1):â ℕ),|unifIoo.real (A0.Ċ (fun j=>Ý c n (E j) j) f)-unifIoo.real (A0.Ċ (fun j=>ã n (E j) j) f)|)≤wl n:=by
 classical
  rcases aK k with rfl|hk
  ·refine⟨fun _=>0,ķ,?_⟩;filter_upwards with n E _;have pD:∀f:Ķ 0↪(À (n+1):â ℕ),A0.Ċ (fun j=>Ý c n (E j) j) f=A0.Ċ (fun j=>ã n (E j) j) f:=by intro f;simp[A0.Ċ]
   simp[pD]
  obtain⟨m,rfl⟩:∃m,k=m+1:=⟨k-1,(rl hk).symm⟩;obtain⟨ϩ,nq,uj⟩:=pc c bF (m+1);obtain⟨ό,oq,ui⟩:=fW bF (m+1);obtain⟨Cs,cs,Sg,GM,pH⟩:=A2.iD;set C:ℝ:=max ϩ ό with G5;have UT:0<C:=Ā nq (Ş _ _);set K1:ℝ:=2*((m:ℝ)+1)*6^m*C^(m+1)with J5;set K2:ℝ:=6^(m+1)*Cs with P_;refine⟨fun n=>K1*((2*(A2.b5 c n:ℝ)+2*(A2.œ n:ℝ)+1)/Â n)+K2*((Â n)^(m+1)*Real.exp (-cs*Ģ (Â n))),?_,?_⟩;·simpa using((A2.e_ c).const_mul K1).add ((cX GM (m+1)).const_mul K2)
  filter_upwards[uj,ui,pH,A2.gm,Ü.eventually_ge_atTop (1:ℝ)]with n QI QH Dx xQ xc E hE;obtain⟨hn,gj,zL,NW,mO,GB⟩:=xQ;set Tc:ℕ:=A2.g0 n with PO;set Dw:â ℕ:=A2.τ c n with Qq;set a:(Ķ (m+1)↪(À (n+1):â ℕ))→ℝ:=fun f=>unifIoo.real (A0.Ċ (fun j=>Ý c n (E j) j) f)with Me;set b:(Ķ (m+1)↪(À (n+1):â ℕ))→ℝ:=fun f=>unifIoo.real (A0.Ċ (fun j=>ã n (E j) j) f)with wH;set P:ℝ:=unifIoo.real (A2.Ť n)with r5;have DG:0≤P:=ĭ;have DH:P≤Cs*Real.exp (-cs*Ģ (Â n)):=by
   refine È ?_ Dx;have ef:volume (A2.Ť n)≠⊤:=by refine Ŝ ?_ (ć (fun x hx=>hx.1));rw[û];exact ļ
   rw[r5,Measure.real,unifIoo,Ś ó];exact Ĥ ef (ć b6)
  have HI:∀f,f∉aj n (m+1) Tc→a f-b f=0:=by
   intro f hf;rw[kK]at hf;push_neg at hf;obtain⟨i,hi⟩:=hf;have O':a f=0:=by have Ż:A0.Ċ (fun j=>Ý c n (E j) j) f⊆Ý c n (E (ë f i)) (ë f i):=pY _ i;have h0:=A2.ev c (E (ë f i)) hn hi;have kc:a f≤unifIoo.real (Ý c n (E (ë f i)) (ë f i)):=nG Ż;rw[h0]at kc;exact vg kc ĭ
   have O_:b f=0:=by
    have La:(ë f i)∉ģ n:=A2.hO gj hi;have Ż:A0.Ċ (fun j=>ã n (E j) j) f⊆∅:=by rw[←be La (E (ë f i))];exact pY _ i
    rw[wH];simp only;rw[Bx.mp Ż];simp
   rw[O',O_];ring
  have ū:∀S U:Ļ ℝ,S⊆U∪A2.Ť n∪{x:ℝ|x∉Á (0:ℝ) 1}→unifIoo.real S≤unifIoo.real U+P:=by
   intro S U PR;calc unifIoo.real S≤unifIoo.real (U∪A2.Ť n∪{x:ℝ|x∉Á (0:ℝ) 1}):=nG PR
   _≤unifIoo.real (U∪A2.Ť n)+unifIoo.real {x:ℝ|x∉Á (0:ℝ) 1}:=n9 _ _
   _≤(unifIoo.real U+unifIoo.real (A2.Ť n))+unifIoo.real {x:ℝ|x∉Á (0:ℝ) 1}:=by gcongr;exact n9 _ _
   _=unifIoo.real U+P:=by rw[A2.g9,r5];ring
  have Ig:∀f∈aj n (m+1) Tc\ř Dw n (m+1) Tc,|a f-b f|≤P:=by
   intro f hf;rw[ϑ]at hf;have jv:=(kK f).mp hf.1;have K9:∀i,ë f i∉Dw:=fun i hi=>hf.2 ((k1 f).mpr ⟨jv,⟨i,hi⟩⟩);have QF:A0.Ċ (fun j=>Ý c n (E j) j) f⊆A0.Ċ (fun j=>ã n (E j) j) f∪A2.Ť n∪{x:ℝ|x∉Á (0:ℝ) 1}:=by
    intro α Ŭ;by_cases jt:α∈Á (0:ℝ) 1
    ·by_cases hg:α∈A2.Ť n;·exact Or.inl (Or.inr hg)
     ·refine Or.inl (Or.inl (ł.mpr (fun i=>?_)));have hi:=ł.mp Ŭ i;exact⟨(A2.bz c n zL hg jt (K9 i)).mp hi.1,hi.2⟩
    ·exact Or.inr jt
   have Qs:A0.Ċ (fun j=>ã n (E j) j) f⊆A0.Ċ (fun j=>Ý c n (E j) j) f∪A2.Ť n∪{x:ℝ|x∉Á (0:ℝ) 1}:=by
    intro α Ŭ;by_cases jt:α∈Á (0:ℝ) 1
    ·by_cases hg:α∈A2.Ť n;·exact Or.inl (Or.inr hg)
     ·refine Or.inl (Or.inl (ł.mpr (fun i=>?_)));have hi:=ł.mp Ŭ i;exact⟨(A2.bz c n zL hg jt (K9 i)).mpr hi.1,hi.2⟩
    ·exact Or.inr jt
   have h1:=ū _ _ QF;have h2:=ū _ _ Qs;rw[cL];constructor<;>[linarith;linarith]
  have Cf:∀f∈ř Dw n (m+1) Tc,|a f-b f|≤2*(C/Â n)^(m+1):=by intro f _;have ha:=QI E hE f;have hb:=QH E hE f;have PE:0≤a f:=ĭ;have IT:0≤b f:=ĭ;have O4:(ϩ/Â n)^(m+1)≤(C/Â n)^(m+1):=Ĭ (by positivity) (by gcongr;exact Ş _ _) _;have O3:(ό/Â n)^(m+1)≤(C/Â n)^(m+1):=Ĭ (by positivity) (by gcongr;exact Ũ _ _) _;rw[cL];constructor<;>linarith
  have DJ:Â n≠0:=Τ gj;set Wn:ℝ:=2*(A2.b5 c n:ℝ)+2*(A2.œ n:ℝ)+1 with Mo;have PK:0≤Wn:=by rw[Mo];positivity
  have DB:(Tc:ℝ)≤6*Â n:=by have h:=A2.v3 n gj.le;rw[PO];linarith
  have Au:(0:ℝ)≤(Tc:ℝ):=Ĕ _;have MU:((Dw.card:ℕ):ℝ)≤Wn:=by
   have h:=A2.iP c n;rw[←Qq]at h;have h2:((Dw.card:ℕ):ℝ)≤((2*A2.b5 c n+2*A2.œ n+1:ℕ):ℝ):=by exact_mod_cast h
   rw[Mo];push_cast at h2⊢;linarith
  have Ox:((ř Dw n (m+1) Tc).card:ℝ)≤((m:ℝ)+1)*(Wn*(6*Â n)^m):=by
   have h:=ov Dw n (m+1) Tc;simp only[ka]at h;have ai:(((ř Dw n (m+1) Tc).card:ℕ):ℝ)≤((m:ℝ)+1)*((Dw.card:ℝ)*(Tc:ℝ)^m):=by have h3:=(au (α:=ℝ)).mpr h;push_cast at h3;linarith
   refine È ai ?_;have FM:(Tc:ℝ)^m≤(6*Â n)^m:=Ĭ Au DB m;have zD:(0:ℝ)≤(Dw.card:ℝ):=Ĕ _;have h6:(0:ℝ)≤(6*Â n)^m:=by positivity
   have BN:(Dw.card:ℝ)*(Tc:ℝ)^m≤Wn*(6*Â n)^m:=by
    calc(Dw.card:ℝ)*(Tc:ℝ)^m≤(Dw.card:ℝ)*(6*Â n)^m:=by gcongr
    _≤Wn*(6*Â n)^m:=by gcongr
   have Gz:(0:ℝ)≤(m:ℝ)+1:=by positivity
   exact Ä BN Gz
  have O7:((aj n (m+1) Tc).card:ℝ)≤(6*Â n)^(m+1):=by
   have h:=sc n (m+1) Tc;have h2:(((aj n (m+1) Tc).card:ℕ):ℝ)≤((Tc:ℝ))^(m+1):=by have h3:=(au (α:=ℝ)).mpr h;push_cast at h3;linarith
   exact È h2 (Ĭ Au DB _)
  have ŷ:∑f:(Ķ (m+1)↪(À (n+1):â ℕ)),|a f-b f|=∑f∈aj n (m+1) Tc,|a f-b f|:=(aS (nP _) (fun f _ hf=>by rw[HI f hf,fG])).symm;have aG:∑f∈aj n (m+1) Tc,|a f-b f|≤((ř Dw n (m+1) Tc).card:ℝ)*(2*(C/Â n)^(m+1))+((aj n (m+1) Tc).card:ℝ)*P:=by
   rw[←p5 (iV Dw n (m+1) Tc)];have h1:∑f∈ř Dw n (m+1) Tc,|a f-b f|≤((ř Dw n (m+1) Tc).card:ℝ)*(2*(C/Â n)^(m+1)):=by
    calc∑f∈ř Dw n (m+1) Tc,|a f-b f|≤∑_f∈ř Dw n (m+1) Tc,(2*(C/Â n)^(m+1)):=æ Cf
    _=_:=by rw[ą,Ħ]
   have h2:∑f∈aj n (m+1) Tc\ř Dw n (m+1) Tc,|a f-b f|≤((aj n (m+1) Tc).card:ℝ)*P:=by
    calc∑f∈aj n (m+1) Tc\ř Dw n (m+1) Tc,|a f-b f|≤∑_f∈aj n (m+1) Tc\ř Dw n (m+1) Tc,P:=æ Ig
    _=((aj n (m+1) Tc\ř Dw n (m+1) Tc).card:ℝ)*P:=by rw[ą,Ħ]
    _≤((aj n (m+1) Tc).card:ℝ)*P:=by refine Ð ?_ DG;exact_mod_cast ύ (g7)
   linarith
  rw[ŷ];refine È aG ?_;have RF:((ř Dw n (m+1) Tc).card:ℝ)*(2*(C/Â n)^(m+1))≤K1*(Wn/Â n):=by
   have hq:(0:ℝ)≤2*(C/Â n)^(m+1):=by positivity
   refine È (Ð Ox hq) (ń ?_);rw[J5,zf,b0,fC (Â n) m];field_simp
  have RE:((aj n (m+1) Tc).card:ℝ)*P≤K2*((Â n)^(m+1)*Real.exp (-cs*Ģ (Â n))):=by
   calc((aj n (m+1) Tc).card:ℝ)*P≤(6*Â n)^(m+1)*P:=Ð O7 DG
   _≤(6*Â n)^(m+1)*(Cs*Real.exp (-cs*Ģ (Â n))):=by refine Ä DH (by positivity)
   _=K2*((Â n)^(m+1)*Real.exp (-cs*Ģ (Â n))):=by rw[P_,b0];ring
  linarith
end C8
namespace D7
open B0 A6 B2 C8
lemma gY(m k:ℕ){δ:ℝ}(bF:0<δ):∃wl:ℕ→ℝ,Ç wl ì (𝓝 0)∧∀ᶠn:ℕ in ì,∀E:ℕ→Ļ ℝ,(∀x,Í (E x))→(∀x,A8.å m (E x))→(∀x:ℕ,∀y∈E x,δ≤|y|)→(∑f:Ķ k↪(À (n+1):â ℕ),|unifIoo.real (A0.Ċ (fun j=>ã n (E j) j) f)-∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô))|)≤wl n:=by
 classical
  rcases aK k with rfl|hk
  ·refine⟨fun _=>0,ķ,?_⟩;filter_upwards with n E _ _ _;have hz:∀f:Ķ 0↪(À (n+1):â ℕ),|unifIoo.real (A0.Ċ (fun j=>ã n (E j) j) f)-∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô))|=0:=by
    intro f;have he:A0.Ċ (fun j=>ã n (E j) j) f=(o5:Ļ ℝ):=Set.iInter_of_empty _;have hu:unifIoo.real (o5:Ļ ℝ)=1:=by rw[Measure.real,unifIoo,ϝ,û];simp
    simp[he,hu]
   exact ń (e0 (fun f _=>hz f))
  obtain⟨m',rfl⟩:∃m',k=m'+1:=⟨k-1,(rl hk).symm⟩;obtain⟨ϩ,nq,uj⟩:=jz bF;obtain⟨ό,oq,ui⟩:=fW bF (m'+1);obtain⟨f4,DX,FW⟩:=D3.mI m (m'+1);obtain⟨g1,DW,FV⟩:=vT (m'+1);set C:ℝ:=max ϩ ό with G5;have hC:0<C:=Ā nq (Ş _ _);refine⟨fun n=>2*C^(m'+1)*g1*(ä n/Â n)+2^(m'+1)*f4*(1/Â n),?_,?_⟩
  ·have Tv:Ç (fun n:ℕ=>2*C^(m'+1)*g1*(ä n/Â n)) ì (𝓝 0):=by simpa using lH.const_mul (2*C^(m'+1)*g1)
   have Tt:Ç (fun n:ℕ=>2^(m'+1)*f4*(1/Â n)) ì (𝓝 0):=by simpa using dy.const_mul ((2:ℝ)^(m'+1)*f4)
   simpa using Tv.add Tt
  filter_upwards[uj,ui,FW,FV,Ü.eventually_ge_atTop 1]with n h1 h2 h3 h4 xc E uI FU Jj;have gj:(0:ℝ)<Â n:=by linarith
  simp only[ka]at h4;set D:(Ķ (m'+1)↪(À (n+1):â ℕ))→ℝ:=fun f=>unifIoo.real (A0.Ċ (fun j=>ã n (E j) j) f)-∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô))with hD;have Fk:∀f:Ķ (m'+1)↪(À (n+1):â ℕ),(∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô)))≤(ϩ/Â n)^(m'+1):=by
   intro f;calc(∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô)))≤∏Eb:Ķ (m'+1),(ϩ/Â n):=aR (fun Ô _=>ĭ) (fun Ô _=>h1 E Jj (ë f Ô))
   _=(ϩ/Â n)^(m'+1):=by rw[Į,Ő,ŋ]
  have on:∀f:Ķ (m'+1)↪(À (n+1):â ℕ),(0:ℝ)≤∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô)):=fun f=>χ fun Ô _=>ĭ;have wF:vl (gz n (m'+1)) (l5 n (m'+1)):=by rw[Finset.disjoint_left];intro f hf Pm;exact((s_ f).mp Pm).2 ((of f).mp hf).2
  have jY:∀f∈(Ď:â (Ķ (m'+1)↪(À (n+1):â ℕ))),f∉gz n (m'+1)∪l5 n (m'+1)→|D f|=0:=by
   intro f _ hf;have CC:¬(∀i,((f i:ℕ))∈ģ n):=by
    intro BN;rcases Vo (qy n (ë f))with hg|hg;·exact hf (f0 _ ((of f).mpr ⟨BN,hg⟩))
    ·exact hf (e7 _ ((s_ f).mpr ⟨BN,hg⟩))
   push_neg at CC;obtain⟨i₀,CQ⟩:=CC;have CP:ë f i₀∉ģ n:=CQ;have he:A0.Ċ (fun j=>ã n (E j) j) f=∅:=by rw[w7];intro α Ŭ;have HA:α∈⋂i:Ķ (m'+1),ã n (E (ë f i)) (ë f i):=Ŭ;have aM:=ł.mp HA i₀;rw[be CP]at aM;exact aM
   have hp:(∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô)))=0:=by refine en (Ŏ i₀) ?_;rw[be CP];simp
   simp[hD,he,hp]
  have ln:(∑f∈gz n (m'+1)∪l5 n (m'+1),|D f|)=∑f:Ķ (m'+1)↪(À (n+1):â ℕ),|D f|:=aS (nP _) jY;have AW:∀f∈gz n (m'+1),|D f|≤f4/(Â n)^(m'+1+1):=by intro f hf;obtain⟨ef,LB⟩:=(of f).mp hf;have zw:=h3 E uI FU (Ď.image (ë f)) (mw f) (qU f ef LB);rw[hD];simp only;rw[lF E f,nR E f];exact zw
  have AX:((gz n (m'+1)).card:ℝ)≤(2*Â n)^(m'+1):=by
   have Ż:((gz n (m'+1)).card:ℕ)≤((ģ n).card)^(m'+1):=by
    have hh:(gz n (m'+1)).card≤(cS (fun _:Ķ (m'+1)=>ģ n)).card:=by
     refine ah (fun f=>ë f) ?_ ?_;·intro f hf;exact cf.2 ((of f).mp hf).1
     ·intro f _ g _ h;exact eU h
    rwa[kF,Į,Ő,ŋ]at hh
   calc((gz n (m'+1)).card:ℝ)≤(((ģ n).card:ℝ))^(m'+1):=by exact_mod_cast Ż
   _≤(2*Â n)^(m'+1):=Ĭ (Ĕ _) (sZ xc) _
  have sV:(∑f∈gz n (m'+1),|D f|)≤2^(m'+1)*f4*(1/Â n):=by
   have hb:=d1 (gz n (m'+1)) (fun f=>|D f|) (f4/(Â n)^(m'+1+1)) AW;rw[Ħ]at hb;refine È hb ?_;have hq:(0:ℝ)≤f4/(Â n)^(m'+1+1):=by positivity
   calc((gz n (m'+1)).card:ℝ)*(f4/(Â n)^(m'+1+1))≤(2*Â n)^(m'+1)*(f4/(Â n)^(m'+1+1)):=Ð AX hq
   _=2^(m'+1)*f4*(1/Â n):=by rw[b0,fC (Â n) (m'+1)];field_simp
  have Jq:ό/Â n≤C/Â n:=by rw[Ų,Ų];exact Ð (Ũ ϩ ό) (ty.mpr gj.le)
  have Jr:ϩ/Â n≤C/Â n:=by rw[Ų,Ų];exact Ð (Ş ϩ ό) (ty.mpr gj.le)
  have Dv:∀f∈l5 n (m'+1),|D f|≤2*(C/Â n)^(m'+1):=by intro f _;have hA:unifIoo.real (A0.Ċ (fun j=>ã n (E j) j) f)≤(C/Â n)^(m'+1):=È (h2 E Jj f) (Ĭ (by positivity) Jq _);have hP:(∏Ô,unifIoo.real (ã n (E (ë f Ô)) (ë f Ô)))≤(C/Â n)^(m'+1):=È (Fk f) (Ĭ (by positivity) Jr _);rw[hD];simp only;rw[cL];constructor<;>[linarith[ĭ (μ:=unifIoo) (s:=A0.Ċ (fun j=>ã n (E j) j) f),on f,hP];linarith[ĭ (μ:=unifIoo) (s:=A0.Ċ (fun j=>ã n (E j) j) f),on f,hA]]
  have pH:(∑f∈l5 n (m'+1),|D f|)≤2*C^(m'+1)*g1*(ä n/Â n):=by
   have hb:=d1 (l5 n (m'+1)) (fun f=>|D f|) (2*(C/Â n)^(m'+1)) Dv;rw[Ħ]at hb;refine È hb ?_;have hq:(0:ℝ)≤2*(C/Â n)^(m'+1):=by positivity
   calc((l5 n (m'+1)).card:ℝ)*(2*(C/Â n)^(m'+1))≤(g1*(Â n)^m'*ä n)*(2*(C/Â n)^(m'+1)):=Ð h4 hq
   _=2*C^(m'+1)*g1*(ä n/Â n):=by rw[zf,fC (Â n) m'];field_simp
  calc(∑f:Ķ (m'+1)↪(À (n+1):â ℕ),|D f|)=(∑f∈gz n (m'+1),|D f|)+∑f∈l5 n (m'+1),|D f|:=by rw[←ln,Finset.sum_union wF]
  _≤2*C^(m'+1)*g1*(ä n/Â n)+2^(m'+1)*f4*(1/Â n):=by linarith
end D7
namespace B9
open B0 A6 B2
lemma l1(c:ℝ){δ:ℝ}(bF:0<δ)(k M:ℕ)(hM:0<M):∃wl:ℕ→ℝ,Ç wl ì (𝓝 0)∧∀ᶠn:ℕ in ì,∀C:Ķ M→Ļ ℝ,(∀i:Ķ M,∀y∈C i,δ≤|y|)→∀u:Ķ k→Ķ M,(∑f:Ķ k↪(À (n+1):â ℕ),|unifIoo.real (⋂Ô,Ý c n (C (u Ô)) (ë f Ô))-unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))|)≤wl n:=by
 classical
  obtain⟨wl,u3,tI⟩:=C8.fV c bF k;refine⟨fun n=>(M:ℝ)^k*wl n,?_,?_⟩;·simpa using u3.const_mul ((M:ℝ)^k)
  filter_upwards[tI]with n hn C hC u;refine m5 (ι:=(À (n+1):â ℕ)) hM (fun f u=>|unifIoo.real (⋂Ô,Ý c n (C (u Ô)) (ë f Ô))-unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))|) (fun f u=>ċ _) ?_ u;intro V;have hE:∀x:ℕ,∀y∈(fun j=>C (ip hM V j)) x,δ≤|y|:=fun x y hy=>hC _ y hy;refine È (ń ?_) (hn (fun j=>C (ip hM V j)) hE);refine Û rfl (fun f _=>?_);simp only[A0.Ċ,ë,ot]
lemma oY(m k M:ℕ){δ:ℝ}(bF:0<δ)(hM:0<M):∃wl:ℕ→ℝ,Ç wl ì (𝓝 0)∧∀ᶠn:ℕ in ì,∀C:Ķ M→Ļ ℝ,(∀i:Ķ M,Í (C i))→(∀i:Ķ M,A8.å m (C i))→(∀i:Ķ M,∀y∈C i,δ≤|y|)→∀u:Ķ k→Ķ M,(∑f:Ķ k↪(À (n+1):â ℕ),|unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))-∏Ô,unifIoo.real (ã n (C (u Ô)) (ë f Ô))|)≤wl n:=by
 classical
  obtain⟨wl,u3,tI⟩:=D7.gY m k bF;refine⟨fun n=>(M:ℝ)^k*wl n,?_,?_⟩;·simpa using u3.const_mul ((M:ℝ)^k)
  filter_upwards[tI]with n hn C Qv Qw hC u;refine m5 (ι:=(À (n+1):â ℕ)) hM (fun f u=>|unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))-∏Ô,unifIoo.real (ã n (C (u Ô)) (ë f Ô))|) (fun f u=>ċ _) ?_ u;intro V;refine È (ń ?_) (hn (fun j=>C (ip hM V j)) (fun x=>Qv _) (fun x=>Qw _) (fun x y hy=>hC _ y hy));refine Û rfl (fun f _=>?_);simp only[A0.Ċ,ë,ot]
lemma qs(c:ℝ){δ:ℝ}(bF:0<δ):∃wl:ℕ→ℝ,Ç wl ì (𝓝 0)∧∀ᶠn:ℕ in ì,∀B:Ļ ℝ,(∀y∈B,δ≤|y|)→(∑j∈À (n+1),|unifIoo.real (Ý c n B j)-unifIoo.real (ã n B j)|)≤wl n:=by
 classical
  obtain⟨wl,u3,tI⟩:=C8.fV c bF 1;refine⟨wl,u3,?_⟩;filter_upwards[tI]with n hn B hB;have h1:∀f:Ķ 1↪(À (n+1):â ℕ),A0.Ċ (fun j=>Ý c n ((fun _=>B) j) j) f=Ý c n B (ë f 0):=by intro f;ext α;simp[A0.Ċ,ł,vk,ë]
  have h2:∀f:Ķ 1↪(À (n+1):â ℕ),A0.Ċ (fun j=>ã n ((fun _=>B) j) j) f=ã n B (ë f 0):=by intro f;ext α;simp[A0.Ċ,ł,vk,ë]
  have h:=hn (fun _=>B) (fun _ y hy=>hB y hy);simp only[h1,h2]at h;refine È (ń ?_) h;exact(vB n (fun j=>|unifIoo.real (Ý c n B j)-unifIoo.real (ã n B j)|)).symm
end B9
namespace B4
open B0 A6
lemma lI(c:ℝ){M:ℕ}(w:Ķ M→ℂ)(E:Ķ M→Ļ ℝ)(hE:∀i,Í (E i))(Jj:∀i,∃δ>0,∀x∈E i,δ≤|x|)(Qo:∀i,∃R:ℝ,∀x∈E i,|x|≤R)(FU:∀i,A8.ű (E i)):Ç (fun n:ℕ=>∑j∈À (n+1),š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j) ì (𝓝 (∑i,w i*(((Ø (E i)).toReal:ℝ):ℂ))):=by
 classical
  have Ck:∀n:ℕ,(∑j∈À (n+1),š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j)=∑i,w i*((∑j∈À (n+1),unifIoo.real (Ý c n (E i) j):ℝ):ℂ):=by intro n;rw[Û rfl (fun j _=>uW c w E hE n j),iT];refine Û rfl (fun i _=>?_);rw[←ĸ];congr 1;push_cast;rfl
  refine Filter.Tendsto.congr (fun n=>(Ck n).symm) ?_;refine tendsto_finset_sum _ (fun i _=>?_);refine Ko _ ?_;exact(bN.tendsto _).comp (D3.iE c (E i) (hE i) (Jj i) (Qo i) (FU i))
end B4
namespace A7
open B0 A6 B3
open C1 in lemma wf(c:ℝ){ε:ℝ}(ś:0<ε)(t:ℝ):Ç (fun n:ℕ=>∑j∈À (n+1),B1.mu t c ε n j) ì (𝓝 (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ))):=by
 classical
  obtain⟨ϯ,fT,n0⟩:=a6 c;set Nb:ℝ:=∫x in{x:ℝ|ε< |x|},Ã x with Ux;have R5:0≤Nb:=o7 fun x=>ă x;have JW:∀n:ℕ,(∑j∈À (n+1),B1.mu t c ε n j)=∑j∈À (n+1),B4.š (psi t ε) c n j:=by intro n;exact Û rfl (fun j _=>q1 t c ε n j)
  refine Filter.Tendsto.congr (fun n=>(JW n).symm) ?_;refine dM.mpr (fun γ z'=>?_);have ls:∀ᶠm:ℕ in ì,2*(∫x in{x:ℝ|ε+m< |x|},Ã x)≤γ/6:=by have h:=(lG ś).const_mul (2:ℝ);rw[mul_zero]at h;exact h.eventually_le_const (by linarith)
  have Jp:∀ᶠm:ℕ in ì,ϯ/(ε+m)≤γ/6:=by
   have yU:Ç (fun m:ℕ=>ϯ/(ε+m)) ì (𝓝 0):=by refine mz ķ ?_;exact iB _ ε aB
   exact yU.eventually_le_const (by linarith)
  obtain⟨m,⟨O4,O3⟩,Tp⟩:=((ls.and Jp).and (ϵ 1)).exists;set R:ℝ:=ε+m with hR;have nX:ε<R:=by
   rw[hR];have:(1:ℝ)≤(m:ℝ):=by exact_mod_cast Tp
   linarith
  have PW:0<R:=eu ś nX;set D:ℝ:=4*(ϯ/(8*ε))+Nb+1 with hD;have Sd:0<D:=by
   rw[hD];have:0<ϯ/(8*ε):=by positivity
   linarith
  set η:ℝ:=(γ/6)/D with xN;have nW:0<η:=by rw[xN];positivity
  have Nx:η*(4*(ϯ/(8*ε)))≤γ/6:=by
   rw[xN,gp,ď Sd];have h1:4*(ϯ/(8*ε))≤D:=by rw[hD];linarith
   nlinarith[bE z',cp (bE z') (by norm_num:(0:ℝ)≤6)]
  have Hy:η*Nb≤γ/6:=by
   rw[xN,gp,ď Sd];have h1:Nb≤D:=by
    rw[hD];have:0<ϯ/(8*ε):=by positivity
    linarith
   nlinarith[cp (bE z') (by norm_num:(0:ℝ)≤6)]
  obtain⟨M,w,E,uI,np,FU,gV⟩:=nv t ś nX nW;have Jj:∀i,∃δ>0,∀x∈E i,δ≤|x|:=fun i=>⟨ε,ś,fun x hx=>bE (np i hx).1⟩;have Qo:∀i,∃S:ℝ,∀x∈E i,|x|≤S:=fun i=>⟨R,fun x hx=>(np i hx).2⟩;have Ji:∀i,E i⊆{x:ℝ|ε< |x|}:=fun i x hx=>(np i hx).1;have Rr:‖(∑i,w i*(((Ø (E i)).toReal:ℝ):ℂ))-∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)‖≤γ/6+γ/6:=by refine È (qV t ś (bE nX) w E uI Ji nW.le gV) ?_;have h1:η*Nb≤γ/6:=Hy;have h2:2*(∫x in{x:ℝ|R< |x|},Ã x)≤γ/6:=O4;linarith
  have Fc:∀n:ℕ,‖(∑j∈À (n+1),B4.š (psi t ε) c n j)-∑j∈À (n+1),B4.š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j‖≤η*(∑j∈À (n+1),unifIoo.real (Þ c ε n j))+2*(∑j∈À (n+1),unifIoo.real (Þ c R n j)):=by intro n;rw[←ad];refine È (k5 _ _) ?_;rw[ĸ,ĸ,←Ŕ];exact æ (fun j _=>pm c t w E uI gV n j)
  have ū:=B4.lI c w E uI Jj Qo FU;have FB:∀ᶠn:ℕ in ì,‖(∑j∈À (n+1),B4.š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j)-∑i,w i*(((Ø (E i)).toReal:ℝ):ℂ)‖≤γ/6:=by have:=dM.mp ū (γ/6) (by linarith);obtain⟨N,hN⟩:=this;filter_upwards[ϵ N]with n hn;have:=hN n hn;rw[Em]at this;exact bE this
  have FA:∀ᶠn:ℕ in ì,(∑j∈À (n+1),unifIoo.real (Þ c ε n j))≤4*(ϯ/(8*ε)):=by have GW:∀ᶠn:ℕ in ì,(3:ℝ)≤Â n:=A6.Ü.eventually_ge_atTop 3;filter_upwards[n0 ε ś,GW,ϵ 1]with n hn hL nJ;exact B4.k9 c ε (C:=ϯ/(8*ε)) (by positivity) nJ hL hn
  have LQ:∀ᶠn:ℕ in ì,(∑j∈À (n+1),unifIoo.real (Þ c R n j))≤ϯ/(2*R):=a4 c n0 fT PW;rw[ay]at FB FA LQ;obtain⟨N1,NP⟩:=FB;obtain⟨N2,PZ⟩:=FA;obtain⟨N3,Up⟩:=LQ;refine⟨max N1 (max N2 N3),fun n hn=>?_⟩;have nJ:=NP n (È (Ş _ _) hn);have t':=PZ n (È (È (Ş _ _) (Ũ N1 _)) hn);have Ai:=Up n (È (È (Ũ _ _) (Ũ N1 _)) hn);have fj:2*(ϯ/(2*R))≤γ/6:=by
   have:2*(ϯ/(2*R))=ϯ/R:=by field_simp
   rw[this];exact O3
  have LR:‖(∑j∈À (n+1),B4.š (psi t ε) c n j)-∑j∈À (n+1),B4.š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j‖≤γ/6+γ/6:=by
   refine È (Fc n) ?_;have hA:η*(∑j∈À (n+1),unifIoo.real (Þ c ε n j))≤η*(4*(ϯ/(8*ε))):=Ä t' nW.le;have hB:2*(∑j∈À (n+1),unifIoo.real (Þ c R n j))≤2*(ϯ/(2*R)):=by linarith
   linarith
  rw[Em];have ŷ:(∑j∈À (n+1),B4.š (psi t ε) c n j)-(∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ))=((∑j∈À (n+1),B4.š (psi t ε) c n j)-∑j∈À (n+1),B4.š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j)+((∑j∈À (n+1),B4.š (fun x=>∑i,w i*Æ (E i) (fun _=>(1:ℂ)) x) c n j)-∑i,w i*(((Ø (E i)).toReal:ℝ):ℂ))+((∑i,w i*(((Ø (E i)).toReal:ℝ):ℂ))-∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)):=by ring
  rw[ŷ];refine ϻ (QQ) ?_;linarith
lemma li(c ε:ℝ)(sx:0<ε)(f2:ε<1)(t:ℝ)(H9:∀k:ℕ,Ç (fun n:ℕ=>∑S∈í k (À (n+1)),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j‖) ì (𝓝 0)):Ç (fun n:ℕ=>∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(C0.Ϧ c ε α n:ℂ)*ð)) ì (𝓝 (Complex.exp (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)))):=B1.gS c ε sx f2 t (wf c sx t) H9
end A7
namespace D0
open B0 A6 B2 B3 B9
lemma n1(c:ℝ)(m k M:ℕ){δ:ℝ}(bF:0<δ)(hM:0<M):∃wl:ℕ→ℝ,Ç wl ì (𝓝 0)∧∀ᶠn:ℕ in ì,∀C:Ķ M→Ļ ℝ,(∀i,Í (C i))→(∀i,A8.å m (C i))→(∀i,∀y∈C i,δ≤|y|)→∀u:Ķ k→Ķ M,(∑f:Ķ k↪(À (n+1):â ℕ),|unifIoo.real (⋂Ô,Ý c n (C (u Ô)) (ë f Ô))-∏Ô,unifIoo.real (Ý c n (C (u Ô)) (ë f Ô))|)≤wl n:=by
 classical
  obtain⟨Hr,M7,h1⟩:=B9.l1 c bF k M hM;obtain⟨BV,M4,h2⟩:=B9.oY m k M bF hM;obtain⟨eJ,G',h3⟩:=B9.qs c bF;obtain⟨K,DP,hK⟩:=uo c bF;refine⟨fun n=>Hr n+BV n+(k:ℝ)*((K+eJ n)^(k-1)*eJ n),?_,?_⟩
  ·have pC:Ç (fun n:ℕ=>(k:ℝ)*((K+eJ n)^(k-1)*eJ n)) ì (𝓝 ((k:ℝ)*((K+0)^(k-1)*0))):=by exact((((ķ.add G').pow (k-1)).mul G').const_mul (k:ℝ))
   simpa using((M7.add M4).add (by simpa using pC))
  filter_upwards[h1,h2,h3,hK]with n nJ t' Ai Ti C Qv Qw hC u;set p:Ķ k→(À (n+1):â ℕ)→ℝ:=fun Ô x=>unifIoo.real (Ý c n (C (u Ô)) (x:ℕ))with hp;set q:Ķ k→(À (n+1):â ℕ)→ℝ:=fun Ô x=>unifIoo.real (ã n (C (u Ô)) (x:ℕ))with hq;set r:Ķ k→(À (n+1):â ℕ)→ℝ:=fun Ô x=>p Ô x+|p Ô x-q Ô x|with hr;have JV:∀Ô x,0≤p Ô x:=fun Ô x=>ĭ;have NC:∀Ô x,0≤q Ô x:=fun Ô x=>ĭ;have Ey:∀Ô x,0≤r Ô x:=fun Ô x=>by have:=JV Ô x;have:=ċ (p Ô x-q Ô x);simp only[hr];linarith
  have ue:∀Ô:Ķ k,(∑x:(À (n+1):â ℕ),|p Ô x-q Ô x|)≤eJ n:=by intro Ô;rw[mX (À (n+1)) (fun j=>|unifIoo.real (Ý c n (C (u Ô)) j)-unifIoo.real (ã n (C (u Ô)) j)|)];exact Ai (C (u Ô)) (fun y hy=>hC (u Ô) y hy)
  have r2:∀Ô:Ķ k,(∑x:(À (n+1):â ℕ),p Ô x)≤K:=by intro Ô;rw[mX (À (n+1)) (fun j=>unifIoo.real (Ý c n (C (u Ô)) j))];exact Ti (C (u Ô)) (fun y hy=>hC (u Ô) y hy)
  have KU:∀Ô:Ķ k,(∑x:(À (n+1):â ℕ),r Ô x)≤K+eJ n:=by intro Ô;have h:=ue Ô;have h':=r2 Ô;simp only[hr,Ŕ];linarith
  have HQ:(∑f:Ķ k↪(À (n+1):â ℕ),|(∏Ô,q Ô (f Ô))-∏Ô,p Ô (f Ô)|)≤(k:ℝ)*((K+eJ n)^(k-1)*eJ n):=by
   have ū:∀f:Ķ k↪(À (n+1):â ℕ),|(∏Ô,q Ô (f Ô))-∏Ô,p Ô (f Ô)|≤∑Ô:Ķ k,(∏a1∈Ď.erase Ô,r a1 (f a1))*|q Ô (f Ô)-p Ô (f Ô)|:=by
    intro f;have h:=B9.fy (K:=ℝ) (Ď:â (Ķ k)) (fun Ô=>q Ô (f Ô)) (fun Ô=>p Ô (f Ô)) (fun Ô=>r Ô (f Ô)) (fun Ô _=>by
     rw[ß,è (NC Ô (f Ô))];have h1:=ċ (p Ô (f Ô)-q Ô (f Ô));have h2:q Ô (f Ô)-p Ô (f Ô)≤|p Ô (f Ô)-q Ô (f Ô)|:=by rw[b1];exact vh _
     simp only[hr];linarith) (fun Ô _=>by rw[ß,è (JV Ô (f Ô))];have h1:=ċ (p Ô (f Ô)-q Ô (f Ô));simp only[hr];linarith);simpa only[ß]using h
   refine È (æ (fun f _=>ū f)) ?_;rw[iT];have dE:∀Ô:Ķ k,(∑f:Ķ k↪(À (n+1):â ℕ),(∏a1∈Ď.erase Ô,r a1 (f a1))*|q Ô (f Ô)-p Ô (f Ô)|)≤(K+eJ n)^(k-1)*eJ n:=by
    intro Ô;set aa:Ķ k→(À (n+1):â ℕ)→ℝ:=fun a1 x=>if a1=Ô then|q Ô x-p Ô x|else r a1 x with Mj;have IX:∀a1 x,0≤aa a1 x:=by
     intro a1 x;simp only[Mj];split;·exact ċ _
     ·exact Ey a1 x
    have Fm:∀f:Ķ k↪(À (n+1):â ℕ),(∏a1,aa a1 (f a1))=(∏a1∈Ď.erase Ô,r a1 (f a1))*|q Ô (f Ô)-p Ô (f Ô)|:=by
     intro f;rw[←di (Ď) (fun a1=>aa a1 (f a1)) (Ŏ Ô)];have h1:aa Ô (f Ô)=|q Ô (f Ô)-p Ô (f Ô)|:=by simp[Mj]
     have h2:(∏a1∈Ď.erase Ô,aa a1 (f a1))=∏a1∈Ď.erase Ô,r a1 (f a1):=by refine ϓ rfl (fun a1 t7=>?_);have:a1≠Ô:=ϔ t7;simp[Mj,this]
     rw[h1,h2];ring
    have hQ:=B9.oC (ι:=(À (n+1):â ℕ)) aa IX;simp only[Fm]at hQ;refine È hQ ?_;rw[←di (Ď) (fun a1=>∑x,aa a1 x) (Ŏ Ô)];have bP:(∑x:(À (n+1):â ℕ),aa Ô x)≤eJ n:=by
     have:∀x:(À (n+1):â ℕ),aa Ô x=|p Ô x-q Ô x|:=by intro x;simp[Mj,b1]
     simp only[this];exact ue Ô
    have Co:(∏a1∈Ď.erase Ô,∑x:(À (n+1):â ℕ),aa a1 x)≤(K+eJ n)^(k-1):=by
     have ĩ:(Ď.erase Ô:â (Ķ k)).card=k-1:=by rw[a0 (Ŏ Ô),Ő,ŋ]
     calc
     (∏a1∈Ď.erase Ô,∑x:(À (n+1):â ℕ),aa a1 x)≤∏Sq∈Ď.erase Ô,(K+eJ n):=by
      refine aR (fun a1 _=>ŭ (fun x _=>IX a1 x)) (fun a1 t7=>?_);have oo:a1≠Ô:=ϔ t7;have:∀x:(À (n+1):â ℕ),aa a1 x=r a1 x:=by intro x;simp[Mj,oo]
      simp only[this];exact KU a1
     _=(K+eJ n)^(k-1):=by rw[Į,ĩ]
    have Lj:0≤eJ n:=È (ŭ (fun x _=>ċ _)) (ue Ô);have Ib:(0:ℝ)≤∏a1∈Ď.erase Ô,∑x:(À (n+1):â ℕ),aa a1 x:=χ (fun a1 _=>ŭ (fun x _=>IX a1 x));calc(∑x:(À (n+1):â ℕ),aa Ô x)*∏a1∈Ď.erase Ô,∑x:(À (n+1):â ℕ),aa a1 x≤eJ n*(K+eJ n)^(k-1):=Ϙ bP Co Ib Lj
    _=(K+eJ n)^(k-1)*eJ n:=sI _ _
   refine È (æ (fun Ô _=>dE Ô)) ?_;rw[ą,Ő,ŋ,Ħ]
  have zt:∀f:Ķ k↪(À (n+1):â ℕ),|unifIoo.real (⋂Ô,Ý c n (C (u Ô)) (ë f Ô))-∏Ô,p Ô (f Ô)|≤|unifIoo.real (⋂Ô,Ý c n (C (u Ô)) (ë f Ô))-unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))|+|unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))-∏Ô,q Ô (f Ô)|+|(∏Ô,q Ô (f Ô))-∏Ô,p Ô (f Ô)|:=by
   intro f;calc|unifIoo.real (⋂Ô,Ý c n (C (u Ô)) (ë f Ô))-∏Ô,p Ô (f Ô)|≤|unifIoo.real (⋂Ô,Ý c n (C (u Ô)) (ë f Ô))-unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))|+|unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))-∏Ô,p Ô (f Ô)|:=by have:=gq (unifIoo.real (⋂Ô,Ý c n (C (u Ô)) (ë f Ô))) (unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))) (∏Ô,p Ô (f Ô));exact this
   _≤_:=by have:=gq (unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))) (∏Ô,q Ô (f Ô)) (∏Ô,p Ô (f Ô));linarith
  have ln:=æ (s:=(Ď:â (Ķ k↪(À (n+1):â ℕ)))) (fun f _=>zt f);simp only[Ŕ]at ln;have NX:=t' C Qv Qw hC u;have So:=nJ C hC u;refine È ln ?_;have Vy:(∑f:Ķ k↪(À (n+1):â ℕ),|unifIoo.real (⋂Ô,ã n (C (u Ô)) (ë f Ô))-∏Ô,q Ô (f Ô)|)≤BV n:=NX;linarith[HQ]
end D0
namespace D8
open B0 A6 B2 B3 B9 D0
lemma H9(c:ℝ){ε:ℝ}(ś:0<ε)(t:ℝ)(k:ℕ):Ç (fun n:ℕ=>∑S∈í k (À (n+1)),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j‖) ì (𝓝 0):=by
 classical
  obtain _|k':=k
  ·have jY:∀n:ℕ,(∑S∈í 0 (À (n+1)),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j‖)=0:=by intro n;rw[Finset.powersetCard_zero];simp only[Finset.sum_singleton,uL];rw[č];simp
   simpa[jY]using ķ (α:=ℕ) (x:=(0:ℝ))
  obtain⟨ϯ,fT,n0⟩:=A7.a6 c;obtain⟨ϩ,nq,Fi⟩:=oX c;set Λ:ℝ:=ϯ/(2*ε)with Vq;set Hb:ℝ:=ϩ/(8*ε)with Jn;set P:ℝ:=(5:ℝ)^k' with hP;set K1:ℝ:=P*((k'+1:ℝ)*((4*Hb)^(k'+1)/(Ń (k'+1))+Real.exp Λ))with DO;set K2:ℝ:=P*2*(4^(k'+1)*(Hb^k'*(ϩ/8))/(Ń k')+Real.exp Λ*(ϯ/2))with DN;have NO:0<P:=by rw[hP];positivity
  have Sf:0<Hb:=by rw[Jn];positivity
  have P':0<K1:=by
   rw[DO];have:(0:ℝ)<(4*Hb)^(k'+1)/(Ń (k'+1)):=by
    have:(0:ℝ)<(Ń (k'+1)):=by exact_mod_cast kX _
    positivity
   have no:(0:ℝ)<Real.exp Λ:=cU _;have Rv:(0:ℝ)<(k'+1:ℝ):=by positivity
   positivity
  have P9:0≤K2:=by
   rw[DN];have yR:(0:ℝ)<(Ń k'):=by exact_mod_cast kX _
   have no:(0:ℝ)<Real.exp Λ:=cU _;positivity
  rw[dM];intro γ z';obtain⟨R,I5,VR⟩:∃R:ℝ,ε<R∧K2/R<γ/3:=by
   refine⟨max (ε+1) (3*K2/γ+1),?_,?_⟩;·exact Ā (by linarith) (Ş _ _)
   ·have PW:(0:ℝ)< max (ε+1) (3*K2/γ+1):=Ā (by linarith) (Ş _ _);rw[kp PW];have h1:3*K2/γ+1≤ max (ε+1) (3*K2/γ+1):=Ũ _ _;have h2:K2=γ/3*(3*K2/γ):=by field_simp
    nlinarith[bE z',P9]
  obtain⟨η,nW,xv,SK⟩:∃η:ℝ,0<η∧η≤1∧K1*η<γ/3:=by
   refine⟨min 1 (γ/(6*K1)),QR (by norm_num) (by positivity),n6 _ _,?_⟩;have h1:min 1 (γ/(6*K1))≤γ/(6*K1):=l7 _ _;have h2:K1*(γ/(6*K1))=γ/6:=by field_simp
   nlinarith[bE z',bE P']
  obtain⟨M,w,E,uI,np,FU,gV⟩:=A7.nv t ś I5 nW;set w':Ķ (M+1)→ℂ:=(Fin.cons (0:ℂ) w:Ķ (M+1)→ℂ)with S3;set E':Ķ (M+1)→Ļ ℝ:=(Fin.cons (∅:Ļ ℝ) E:Ķ (M+1)→Ļ ℝ)with Jk;have K3:∀x:ℝ,‖A7.psi t ε x-∑i,w' i*Æ (E' i) (fun _=>(1:ℂ)) x‖≤η*Æ (A3.ü ε) (fun _=>(1:ℝ)) x+2*Æ (A3.ü R) (fun _=>(1:ℝ)) x:=by intro x;rw[S3,Jk,xs w E x];exact gV x
  have FT:∀i,Í (E' i):=by
   intro i;refine Fin.cases ?_ ?_ i;·simpa[Jk]using MeasurableSet.empty
   ·intro j;simpa[Jk]using uI j
  have Qn:∀i,A8.ű (E' i):=by
   intro i;refine Fin.cases ?_ ?_ i;·simpa[Jk]using(A8.oM 0).finite
   ·intro j;simpa[Jk]using FU j
  have Ql:∀i,∀y∈E' i,ε≤|y|:=by
   intro i;refine Fin.cases ?_ ?_ i;·simp[Jk]
   ·intro j y hy;have:=np j (by simpa[Jk]using hy);exact bE this.1
  obtain⟨m,hm⟩:=lz E' Qn;set W:ℝ:=∑i,‖w' i‖with hW;have VN:0≤W:=ŭ (fun i _=>Ϡ _);obtain⟨BW,CG,Li⟩:=D0.n1 c m (k'+1) (M+1) ś (zW M);have lo:∀ᶠn:ℕ in ì,(∑S∈í (k'+1) (À (n+1)),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j‖)≤K1*η+K2/R+W^(k'+1)*BW n:=by
   filter_upwards[ϵ 1,A6.Ü.eventually_ge_atTop (3:ℝ),Fi ε ś,A7.a4 c n0 fT ś,A7.a4 c n0 fT (eu ś I5),Li]with n nJ MD Gs Aj zy Im;have IS:(∑S∈í (k'+1) (À (n+1)),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j‖)=∑S∈í (k'+1) (Ō n),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j‖:=by
    refine(aS ?_ ?_).symm;·intro S hS;rw[Ē]at hS⊢;exact⟨fun x hx=>dr n (hS.1 hx),hS.2⟩
    ·intro S hS DD;rw[Ē]at hS;have CA:¬S⊆Ō n:=fun Ż=>DD (Ē.mpr ⟨Ż,hS.2⟩);obtain⟨j,zc,hj⟩:=BJ.mp CA;have Ls:j<n+1:=à.mp (hS.1 zc);have Ft:b4 n≤j:=by rw[Ō,à,g2]at hj;omega
     rw[Ϯ t c ε nJ S zc Ft,en zc (B1.ky t c ε nJ Ft)];simp
   rw[IS];have ŷ:∀S∈í (k'+1) (Ō n),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j‖≤(∑i∈S,(5:ℝ)^(S.card-1)*(η*unifIoo.real (ė c ε n S)+2*unifIoo.real (ϕ c ε R n S i)))+‖(∫α in Á (0:ℝ) 1,∏j∈S,ħ c w' E' n j α)-∏j∈S,∫α in Á (0:ℝ) 1,ħ c w' E' n j α‖+(∑i∈S,(5:ℝ)^(S.card-1)*(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*(η*unifIoo.real (Þ c ε n i)+2*unifIoo.real (Þ c R n i))):=by
    intro S _;have h1:=qW nW.le (bE I5) xv w' FT K3 c n S;have h3:=p' nW.le (bE I5) xv w' FT K3 c n S;have IM:(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j=((∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∫α in Á (0:ℝ) 1,∏j∈S,ħ c w' E' n j α)+((∫α in Á (0:ℝ) 1,∏j∈S,ħ c w' E' n j α)-∏j∈S,∫α in Á (0:ℝ) 1,ħ c w' E' n j α)+((∏j∈S,∫α in Á (0:ℝ) 1,ħ c w' E' n j α)-∏j∈S,B1.mu t c ε n j):=by ring
    rw[IM];refine È (QQ) ?_;linarith
   refine È (æ ŷ) ?_;rw[Ŕ,Ŕ];have QC:(∑S∈í (k'+1) (Ō n),∑i∈S,(5:ℝ)^(S.card-1)*(η*unifIoo.real (ė c ε n S)+2*unifIoo.real (ϕ c ε R n S i)))=P*η*(k'+1:ℝ)*(∑S∈í (k'+1) (Ō n),unifIoo.real (ė c ε n S))+P*2*(∑S∈í (k'+1) (Ō n),∑i∈S,unifIoo.real (ϕ c ε R n S i)):=by
    have dE:∀S∈í (k'+1) (Ō n),(∑i∈S,(5:ℝ)^(S.card-1)*(η*unifIoo.real (ė c ε n S)+2*unifIoo.real (ϕ c ε R n S i)))=P*η*(k'+1:ℝ)*unifIoo.real (ė c ε n S)+P*2*∑i∈S,unifIoo.real (ϕ c ε R n S i):=by
     intro S hS;have ĩ:S.card=k'+1:=(Ē.mp hS).2;have oV:(5:ℝ)^(S.card-1)=P:=by rw[ĩ,ka,hP]
     have ū:∀i∈S,(5:ℝ)^(S.card-1)*(η*unifIoo.real (ė c ε n S)+2*unifIoo.real (ϕ c ε R n S i))=P*η*unifIoo.real (ė c ε n S)+P*2*unifIoo.real (ϕ c ε R n S i):=by intro i _;rw[oV];ring
     rw[Û rfl ū,Ŕ,ą,ĩ,Ħ,←ĸ];push_cast;ring
    rw[Û rfl dE,Ŕ,←ĸ,←ĸ]
   have Bg:(∑S∈í (k'+1) (Ō n),∑i∈S,(5:ℝ)^(S.card-1)*(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*(η*unifIoo.real (Þ c ε n i)+2*unifIoo.real (Þ c R n i)))=P*η*(∑S∈í (k'+1) (Ō n),∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c ε n i))+P*2*(∑S∈í (k'+1) (Ō n),∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i)):=by
    have dE:∀S∈í (k'+1) (Ō n),(∑i∈S,(5:ℝ)^(S.card-1)*(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*(η*unifIoo.real (Þ c ε n i)+2*unifIoo.real (Þ c R n i)))=P*η*(∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c ε n i))+P*2*(∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i)):=by
     intro S hS;have ĩ:S.card=k'+1:=(Ē.mp hS).2;have oV:(5:ℝ)^(S.card-1)=P:=by rw[ĩ,ka,hP]
     have ū:∀i∈S,(5:ℝ)^(S.card-1)*(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*(η*unifIoo.real (Þ c ε n i)+2*unifIoo.real (Þ c R n i))=P*η*((∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c ε n i))+P*2*((∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i)):=by intro i _;rw[oV];ring
     rw[Û rfl ū,Ŕ,←ĸ,←ĸ]
    rw[Û rfl dE,Ŕ,←ĸ,←ĸ]
   rw[QC,Bg];have FG:=wS (c:=c) ś nq (k'+1) MD Gs;have FF:=y4 (c:=c) ś (bE I5) nq k' MD Gs;have FE:=vP (c:=c) (ε:=ε) (Λ:=Λ) (n:=n) (k:=k'+1) Aj;have FD:=wT (c:=c) (ε:=ε) (R:=R) (Λ:=Λ) (ΛR:=ϯ/(2*R)) (n:=n) (k':=k') Aj zy (cp fT.le (by linarith[eu ś I5]));have hB:(∑S∈í (k'+1) (Ō n),‖(∫α in Á (0:ℝ) 1,∏j∈S,ħ c w' E' n j α)-∏j∈S,∫α in Á (0:ℝ) 1,ħ c w' E' n j α‖)≤W^(k'+1)*BW n:=by
    have ū:=mE (k:=k'+1) (dr n) (fun S=>‖(∫α in Á (0:ℝ) 1,∏j∈S,ħ c w' E' n j α)-∏j∈S,∫α in Á (0:ℝ) 1,ħ c w' E' n j α‖) (fun f=>∑u:Ķ (k'+1)→Ķ (M+1),(∏Ô,‖w' (u Ô)‖)*|unifIoo.real (⋂Ô,Ý c n (E' (u Ô)) (ë f Ô))-∏Ô,unifIoo.real (Ý c n (E' (u Ô)) (ë f Ô))|) (fun f=>ŭ (fun u _=>ō (χ (fun Ô _=>Ϡ _)) (ċ _))) (fun S hS=>by refine⟨mF (fun x hx=>dr n ((Ē.mp hS).1 hx)) (Ē.mp hS).2,qn _ _,?_⟩;exact mH c w' FT _ _);refine È ū ?_;rw[iT];have OP:∀u:Ķ (k'+1)→Ķ (M+1),(∑f:Ķ (k'+1)↪(À (n+1):â ℕ),(∏Ô,‖w' (u Ô)‖)*|unifIoo.real (⋂Ô,Ý c n (E' (u Ô)) (ë f Ô))-∏Ô,unifIoo.real (Ý c n (E' (u Ô)) (ë f Ô))|)≤(∏Ô,‖w' (u Ô)‖)*BW n:=by intro u;rw[←ĸ];refine Ä ?_ (χ (fun Ô _=>Ϡ _));exact Im E' FT hm Ql u
    refine È (æ (fun u _=>OP u)) (ń ?_);rw[←gs,hW,←rn,←lD (fun _:Ķ (k'+1)=>(Ď:â (Ķ (M+1)))) (fun _ i=>‖w' i‖),Į,Ő,ŋ]
   have HB:ϯ/(2*R)=(ϯ/2)/R:=by rw[nL]
   have Jp:ϩ/(8*R)=(ϩ/8)/R:=by rw[nL]
   have RV:(0:ℝ)<R:=eu ś I5;have Ez:P*η*(k'+1:ℝ)*((4*Hb)^(k'+1)/(Ń (k'+1)))+P*2*(4^(k'+1)*(Hb^k'*(ϩ/(8*R)))/(Ń k'))+(P*η*((k'+1:ℝ)*Real.exp Λ)+P*2*(Real.exp Λ*(ϯ/(2*R))))=K1*η+K2/R:=by rw[DO,DN,HB,Jp];field_simp;ring
   have OW:(0:ℝ)≤P*η:=by positivity
   have Lc:(0:ℝ)≤P*2:=by positivity
   have Ro:P*η*(k'+1:ℝ)*(∑S∈í (k'+1) (Ō n),unifIoo.real (ė c ε n S))≤P*η*(k'+1:ℝ)*((4*Hb)^(k'+1)/(Ń (k'+1))):=by refine Ä FG (by positivity)
   have Rn:P*2*(∑S∈í (k'+1) (Ō n),∑i∈S,unifIoo.real (ϕ c ε R n S i))≤P*2*(4^(k'+1)*(Hb^k'*(ϩ/(8*R)))/(Ń k')):=Ä FF Lc;have Rm:P*η*(∑S∈í (k'+1) (Ō n),∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c ε n i))≤P*η*((k'+1:ℝ)*Real.exp Λ):=by refine Ä ?_ OW;exact_mod_cast FE
   have Rl:P*2*(∑S∈í (k'+1) (Ō n),∑i∈S,(∏j∈S.erase i,unifIoo.real (Þ c ε n j))*unifIoo.real (Þ c R n i))≤P*2*(Real.exp Λ*(ϯ/(2*R))):=Ä FD Lc;linarith
  have pC:Ç (fun n:ℕ=>K1*η+K2/R+W^(k'+1)*BW n) ì (𝓝 (K1*η+K2/R+W^(k'+1)*0)):=ķ.add ((CG.const_mul (W^(k'+1))));rw[mul_zero,kr]at pC;have tI:=(dM.mp pC) (γ/3) (by linarith);obtain⟨N,hN⟩:=tI;rw[ay]at lo;obtain⟨N',Uq⟩:=lo;refine⟨max N N',fun n hn=>?_⟩;have h1:=hN n (È (Ş _ _) hn);have h2:=Uq n (È (Ũ _ _) hn);have rr:(0:ℝ)≤∑S∈í (k'+1) (À (n+1)),‖(∫α in Á (0:ℝ) 1,∏j∈S,Ġ t c ε n j α)-∏j∈S,B1.mu t c ε n j‖:=ŭ (fun S _=>Ϡ _);rw[ci,è (by linarith:(0:ℝ)≤_-0)];rw[ci]at h1;have h3:W^(k'+1)*BW n<γ/3:=by have d3:=JE.mp h1;linarith[d3.2]
  linarith
lemma qg(c ε:ℝ)(sx:0<ε)(f2:ε<1)(t:ℝ):Ç (fun n:ℕ=>∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(C0.Ϧ c ε α n:ℂ)*ð)) ì (𝓝 (Complex.exp (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)))):=A7.li c ε sx f2 t (fun k=>H9 c sx t k)
end D8
section
open scoped Real
namespace E6
open C0
lemma s2(c ε:ℝ)(w0:0<ε)(xY:ε<1)(t:ℝ)(AI:ℕ→ï ℝ)(Ec:∀n,(AI n:õ ℝ)=unifIoo.map (fun α=>∫x in A3.ü ε,x∂(A3.fr c α n))):Ç (fun n=>Ŵ (AI n:õ ℝ) t) ì (𝓝 (Complex.exp (∫x in{x:ℝ|ε< |x|},(Complex.exp ((t:ℂ)*(x:ℂ)*ð)-1)*(Ã x:ℂ)))):=by have h:∀n:ℕ,Ŵ (AI n:õ ℝ) t=∫α in Á (0:ℝ) 1,Complex.exp ((t:ℂ)*(Ϧ c ε α n:ℂ)*ð):=fun n=>C7.sa c ε w0.le n t (AI n) (Ec n);simp only[h];exact D8.qg c ε w0 xY t
lemma k8(c ε:ℝ)(w0:0<ε)(xY:ε<1)(r:ℝ≥0)(ν:ï ℝ)(QL:(r:ℝ≥0∞)=Ø (A3.ü ε))(Jw:(r:ℝ≥0∞)•(ν:õ ℝ)=Ø.restrict (A3.ü ε))(AI:ℕ→ï ℝ)(Ec:∀n,(AI n:õ ℝ)=unifIoo.map (fun α=>∫x in A3.ü ε,x∂(A3.fr c α n))):Ç AI ì (𝓝 (A0.ĺ r ν)):=by refine A0.lf AI _ (fun t=>?_);have Is:(r:ℝ≥0∞)•(ν:õ ℝ)=Ø.restrict {x:ℝ|ε< |x|}:=Jw;have L2:((A0.ĺ r ν:ï ℝ):õ ℝ)=A0.ŀ r ν:=A0.Ű r ν;rw[C1.fq w0 t (A0.ĺ r ν) r ν Is L2];exact s2 c ε w0 xY t AI Ec
lemma cN(c ε:ℝ)(sx:0<ε)(f2:ε<1):∃(r:ℝ≥0)(ν:ï ℝ),(r:ℝ≥0∞)=Ø (A3.ü ε)∧(r:ℝ≥0∞)•(ν:õ ℝ)=Ø.restrict (A3.ü ε)∧Ç (fun n=>cQ c ε n) ì (𝓝 (A0.ĺ r ν)):=by obtain⟨r,ν,vn,vo⟩:=A3.mS sx;exact⟨r,ν,vn,vo,k8 c ε sx f2 r ν vn vo (fun n=>cQ c ε n) (fun n=>A3.sp c ε sx.le n)⟩
lemma qh(c ε:ℝ)(w0:0<ε)(xY:ε<1):∃ρ:ï ℝ,Ç (fun n=>cQ c ε n) ì (𝓝 ρ):=by obtain⟨r,ν,-,-,Dk⟩:=cN c ε w0 xY;exact⟨A0.ĺ r ν,Dk⟩
lemma n4(c:ℝ)(e:ℕ→ℝ)(Jx:∀k,0<e k)(QM:∀k,e k<1)(U':Ç e ì (𝓝 0))(ρ:ℕ→ï ℝ)(M_:∀k,Ç (fun n=>cQ c (e k) n) ì (𝓝 (ρ k))):Ç ρ ì (𝓝 bX):=by refine E1.fp e Jx U' ρ fun k=>?_;obtain⟨r,ν,-,vo,Dk⟩:=cN c (e k) (Jx k) (QM k);have pD:ρ k=A0.ĺ r ν:=Hd (M_ k) Dk;refine⟨r,ν,vo,?_⟩;rw[pD,A0.Ű]
end E6
end
namespace B8
set_option maxHeartbeats 1000000 in lemma kn(c:ℝ)(Ba:∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∀δ:ℝ,0<δ→∃N:ℕ,∀n:ℕ,N≤n→∃R:â (ℕ×ℕ),((R.card:ℝ)≤κ*Â n*ä n)∧∀j k:ℕ,j∈ģ n→k∈ģ n→ä n< |(j:ℝ)-(k:ℝ)|→(j,k)∉R→|∫α in Á (0:ℝ) 1,ñ ε α n j*ñ ε α n k|≤δ/(Â n)^2):∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→∃B:â (ℕ×ℕ),((B.card:ℝ)≤κ*(Â n)^2/(1+Å (2+Â n))^3)∧∑p∈(À (n+1)×ˢÀ (n+1))\B,(if p.1=p.2 then 0 else|∫α in Á (0:ℝ) 1,Ë c ε α n p.1*Ë c ε α n p.2|)≤ε/2:=by
 classical
  obtain⟨Kq,SJ,IM⟩:=Ba;obtain⟨Cs,pM,Sg,RJ,KR⟩:=A2.iD;set Kd:ℝ:=2*|c|+405+2*A2.bU with DM;have P8:0<Kd:=by have h1:=A2.sQ;have h2:=ċ c;rw[DM];linarith
  set y7:ℝ:=18+12*Kd with y0;have P7:0<y7:=by rw[y0];linarith
  refine⟨35937*(y7+Kq),by positivity,?_⟩;intro ε ś f2;obtain⟨N₁,uh⟩:=IM ε ś f2 (ε/144) (by positivity);have pC:Ç (fun n:ℕ=>Cs*((Â n*Real.exp (-(pM/2)*Ģ (Â n)))*(Â n*Real.exp (-(pM/2)*Ģ (Â n))))) ì (𝓝 0):=by have h:=A2.kH (cs:=pM/2) (by linarith);have h2:=(h.mul h).const_mul Cs;simpa using h2
  have qo:∀ᶠn:ℕ in ì,Cs*((Â n*Real.exp (-(pM/2)*Ģ (Â n)))*(Â n*Real.exp (-(pM/2)*Ģ (Â n))))<1/2304:=pC.eventually (V8 (by norm_num));have fj:∀ᶠn:ℕ in ì,(Â n)^2*(volume (A2.Ť n)).toReal≤1/2304:=by
   filter_upwards[KR,qo]with n HY Fe;have he:Real.exp (-(pM/2)*Ģ (Â n))*Real.exp (-(pM/2)*Ģ (Â n))=Real.exp (-pM*Ģ (Â n)):=by rw[←Kj];ring_nf
   have Ae:Cs*((Â n*Real.exp (-(pM/2)*Ģ (Â n)))*(Â n*Real.exp (-(pM/2)*Ģ (Â n))))=(Â n)^2*(Cs*Real.exp (-pM*Ģ (Â n))):=by
    calc Cs*((Â n*Real.exp (-(pM/2)*Ģ (Â n)))*(Â n*Real.exp (-(pM/2)*Ģ (Â n))))=(Â n)^2*(Cs*(Real.exp (-(pM/2)*Ģ (Â n))*Real.exp (-(pM/2)*Ģ (Â n)))):=by ring
    _=(Â n)^2*(Cs*Real.exp (-pM*Ģ (Â n))):=by rw[he]
   have MG:(0:ℝ)≤(Â n)^2:=dL _;have fl:(Â n)^2*(volume (A2.Ť n)).toReal≤(Â n)^2*(Cs*Real.exp (-pM*Ģ (Â n))):=Ä HY MG;rw[Ae]at Fe;linarith
  obtain⟨N₂,wJ⟩:=ay.mp fj;refine⟨max (max N₁ N₂) 3,fun n hn=>?_⟩;have nJ:N₁≤n:=È (È (Ş _ _) (Ş _ _)) hn;have t':N₂≤n:=È (È (Ũ _ _) (Ş _ _)) hn;have Ai:3≤n:=È (Ũ _ _) hn;have CB:1≤n:=by omega
  have xc:(1:ℝ)≤Â n:=ho n Ai;have DU:(1:ℝ)≤ä n:=uS xc;have gj:(0:ℝ)<Â n:=by linarith
  have Gz:(0:ℝ)≤(volume (A2.Ť n)).toReal:=ro;have Ii:(Â n)^2*(volume (A2.Ť n)).toReal≤1/2304:=wJ n t';obtain⟨R,zK,My⟩:=uh n nJ;refine⟨fo c n∪R,?_,?_⟩
  ·have hT:(A2.g0 n:ℝ)≤6*Â n:=by have:=A2.v3 n gj.le;linarith
   have Au:(0:ℝ)≤(A2.g0 n:ℝ):=Ĕ _;have Jm:(((A2.τ c n).card:ℕ):ℝ)≤2*(A2.b5 c n:ℝ)+2*(A2.œ n:ℝ)+1:=by have h1:=A2.iP c n;have:=(au (α:=ℝ)).mpr h1;push_cast at this;linarith
   have hD:(((A2.τ c n).card:ℕ):ℝ)≤Kd*ä n:=by have h2:=A2.wW c n (by linarith);have h3:=A2.s4 n (by linarith);have hc:=A2.sQ;have d3:=ċ c;rw[DM];nlinarith only[Jm,h2,h3,DU,ś,f2,hc]
   have TO:=vb c n (by linarith);have LO:((fo c n).card:ℝ)≤y7*Â n*ä n:=by
    have ū:(A2.g0 n:ℝ)*(2*ä n+1)+2*(A2.g0 n:ℝ)*(((A2.τ c n).card:ℕ):ℝ)≤y7*Â n*ä n:=by rw[y0];nlinarith only[hT,Au,hD,DU,xc,P8.le,ś,f2]
    linarith
   have u1:(((fo c n∪R).card:ℕ):ℝ)≤((fo c n).card:ℝ)+(R.card:ℝ):=by have:=(au (α:=ℝ)).mpr (bk (fo c n) R);push_cast at this;linarith
   have ef:(((fo c n∪R).card:ℕ):ℝ)≤(y7+Kq)*Â n*ä n:=by
    have:Kq*Â n*ä n+y7*Â n*ä n=(y7+Kq)*Â n*ä n:=by ring
    linarith[u1,LO,zK]
   exact È ef (yk (y7+Kq) (by positivity) n xc)
  ·set P:â (ℕ×ℕ):=À (n+1)×ˢÀ (n+1)with r5;set Hc:â (ℕ×ℕ):=fo c n∪R with FZ;set F:(ℕ×ℕ)→ℝ:=fun p=>if p.1=p.2 then 0 else|∫α in Á (0:ℝ) 1,Ë c ε α n p.1*Ë c ε α n p.2|with MS;set JA:â (ℕ×ℕ):=(P\Hc).filter (fun p=>p.1<A2.g0 n∧p.2<A2.g0 n)with NK;have kO:∑p∈P\Hc,F p=∑p∈JA,F p:=by refine(aS (bj _ _) ?_).symm;intro p hp nY;rw[ê,not_and]at nY;have h:=nY hp;simp only[zQ,g2]at h;exact na c ε n CB p h
   have hQ:(0:ℝ)≤ε/144/(Â n)^2+16*ε^2*(volume (A2.Ť n)).toReal:=by positivity
   have EA:∀p∈JA,F p≤ε/144/(Â n)^2+16*ε^2*(volume (A2.Ť n)).toReal:=by
    intro p hp;rw[ê]at hp;obtain⟨OQ,GN⟩:=hp;obtain⟨VA,OR⟩:=ϑ.mp OQ;rw[FZ,bi,not_or]at OR;have GI:¬(|(p.1:ℝ)-(p.2:ℝ)|≤ä n∨p.1∈A2.τ c n∨p.2∈A2.τ c n):=by intro ki;exact OR.1 (ê.mpr ⟨a8.mpr ⟨à.mpr GN.1,à.mpr GN.2⟩,ki⟩)
    push_neg at GI;obtain⟨ls,Oz,Oy⟩:=GI;have oo:p.1≠p.2:=by intro pD;rw[pD]at ls;simp only[ko,fG]at ls;linarith
    simp only[MS,ϙ oo];have ue:=oA c ε ś.le n p.1 p.2 (by linarith) Oz Oy;have TS:|∫α in Á (0:ℝ) 1,ñ ε α n p.1*ñ ε α n p.2|≤ε/144/(Â n)^2:=by
     by_cases h1:p.1∈ģ n
     ·by_cases h2:p.2∈ģ n;·exact My p.1 p.2 h1 h2 ls (by simpa using OR.2)
      ·have hz:(∫α in Á (0:ℝ) 1,ñ ε α n p.1*ñ ε α n p.2)=0:=by simp only[c7 ε n p.2 h2,mul_zero,BF]
       rw[hz,fG];positivity
     ·have hz:(∫α in Á (0:ℝ) 1,ñ ε α n p.1*ñ ε α n p.2)=0:=by simp only[c7 ε n p.1 h1,zero_mul,BF]
      rw[hz,fG];positivity
    set A:ℝ:=∫α in Á (0:ℝ) 1,Ë c ε α n p.1*Ë c ε α n p.2 with ul;set Bv:ℝ:=∫α in Á (0:ℝ) 1,ñ ε α n p.1*ñ ε α n p.2 with Qy;have ŷ:A=Bv+(A-Bv):=by ring
    calc|A|=|Bv+(A-Bv)|:=by rw[←ŷ]
    _≤|Bv|+|A-Bv|:=iQ _ _
    _≤ε/144/(Â n)^2+16*ε^2*(volume (A2.Ť n)).toReal:=by linarith[TS,ue]
   have Dq:((JA.card:ℕ):ℝ)≤36*(Â n)^2:=by
    have Ż:JA⊆À (A2.g0 n)×ˢÀ (A2.g0 n):=by intro p hp;rw[ê]at hp;exact a8.mpr ⟨à.mpr hp.2.1,à.mpr hp.2.2⟩
    have hc:=ύ Ż;rw[mY,Ĉ]at hc;have ai:((JA.card:ℕ):ℝ)≤(A2.g0 n:ℝ)*(A2.g0 n:ℝ):=by have:=(au (α:=ℝ)).mpr hc;push_cast at this;linarith
    have hT:(A2.g0 n:ℝ)≤6*Â n:=by have:=A2.v3 n gj.le;linarith
    have Au:(0:ℝ)≤(A2.g0 n:ℝ):=Ĕ _;nlinarith only[ai,hT,Au,gj.le,ś,f2,xc]
   have ln:=d1 JA F (ε/144/(Â n)^2+16*ε^2*(volume (A2.Ť n)).toReal) EA;rw[Ħ]at ln;rw[kO];refine È ln ?_;have ū:((JA.card:ℕ):ℝ)*(ε/144/(Â n)^2+16*ε^2*(volume (A2.Ť n)).toReal)≤(36*(Â n)^2)*(ε/144/(Â n)^2+16*ε^2*(volume (A2.Ť n)).toReal):=Ð Dq hQ;refine È ū ?_;have mO:(36*(Â n)^2)*(ε/144/(Â n)^2)=ε/4:=by
    have DJ:((Â n)^2:ℝ)≠0:=by positivity
    field_simp;ring
   have Fz:(36*(Â n)^2)*(ε/144/(Â n)^2+16*ε^2*(volume (A2.Ť n)).toReal)=(36*(Â n)^2)*(ε/144/(Â n)^2)+576*ε^2*((Â n)^2*(volume (A2.Ť n)).toReal):=by ring
   rw[Fz,mO];have te:ε^2≤ε:=by nlinarith only[ś,f2]
   have jZ:576*ε^2*((Â n)^2*(volume (A2.Ť n)).toReal)≤ε/4:=by
    have h1:(0:ℝ)≤(Â n)^2*(volume (A2.Ť n)).toReal:=by positivity
    nlinarith only[Ii,te,ś.le,dL ε]
   linarith only[jZ]
end B8
namespace D4
lemma dT(c:ℝ)(h:uA c):∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→∃B:â (ℕ×ℕ),((B.card:ℝ)≤κ*(Â n)^2/(1+Å (2+Â n))^3)∧∑p∈(À (n+1)×ˢÀ (n+1))\B,C7.ϥ c ε n p≤ε/2:=B8.kn c h
end D4
namespace D9
lemma dG(c:ℝ)(h:∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∀δ:ℝ,0<δ→∃N:ℕ,∀n:ℕ,N≤n→∃R:â (ℕ×ℕ),((R.card:ℝ)≤κ*Â n*ä n)∧∀j k:ℕ,j∈ģ n→k∈ģ n→ä n< |(j:ℝ)-(k:ℝ)|→(j,k)∉R→∀s t:ℝ,|(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α*A9.ŏ (fun β=>Ò ε β n k) t α)-(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α)*(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n k) t α)|≤δ/(Â n)^4):∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→∃B:â (ℕ×ℕ),((B.card:ℝ)≤κ*(Â n)^2/(1+Å (2+Â n))^3)∧∑p∈(À (n+1)×ˢÀ (n+1))\B,C7.ϥ c ε n p≤ε/2:=D4.dT c (lA c h)
end D9
namespace E0
lemma xq:∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∀δ:ℝ,0<δ→∃N:ℕ,∀n:ℕ,N≤n→∃R:â (ℕ×ℕ),((R.card:ℝ)≤κ*Â n*ä n)∧∀j k:ℕ,j∈ģ n→k∈ģ n→ä n< |(j:ℝ)-(k:ℝ)|→(j,k)∉R→∀s t:ℝ,|(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α*A9.ŏ (fun β=>Ò ε β n k) t α)-(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α)*(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n k) t α)|≤δ/(Â n)^4:=by
 classical
  obtain⟨ό,oq,FA⟩:=C4.gQ 2 2 (A:=5) (by norm_num);obtain⟨ϩ,nq,FB⟩:=C4.i1 2 (A:=5) (by norm_num);have lq:(0:ℝ)<Ù:=C2.cG;have lr:(0:ℝ)<1/Ù:=by positivity
  refine⟨1210*(1/Ù+1),by linarith,?_⟩;intro ε ś f2 δ bF;have tI:∀ᶠn:ℕ in ì,((∀jj:ℕ→ℕ,bY n 2 jj→∀Bs:ℕ→ℕ→Ļ ℝ,(∀Ô a,Í (Bs Ô a))→(∀Ô a,A8.å 2 (Bs Ô a))→|(∫α in Á (0:ℝ) 1,∏Ô∈À 2,A5.ĝ (Bs Ô) (ç α (jj Ô)) (Ė α n (jj Ô)))-∏Ô∈À 2,A5.Ó (A5.ĝ (Bs Ô))|≤ό*(Â n)^(-(5:ℝ)))∧(∀jj:ℕ→ℕ,bY n 1 jj→∀B:ℕ→Ļ ℝ,(∀a,Í (B a))→(∀a,A8.å 2 (B a))→|(∫α in Á (0:ℝ) 1,A5.ĝ B (ç α (jj 0)) (Ė α n (jj 0)))-A5.Ó (A5.ĝ B)|≤ϩ*(Â n)^(-(5:ℝ))))∧(1≤Â n∧1≤ä n∧ό+2*ϩ≤δ*Â n):=by
   filter_upwards[FA,FB,C4.kQ 1,A6.Ü.eventually_ge_atTop ((ό+2*ϩ)/δ)]with n h2 h1 UK ug;obtain⟨gj,DU,ln⟩:=UK;refine⟨⟨h2,h1⟩,?_,DU,?_⟩;·linarith
   ·rw[ď bF]at ug;linarith[ug,sI (Â n) δ]
  obtain⟨N,hN⟩:=ay.mp tI;refine⟨N,fun n hn=>?_⟩;obtain⟨⟨h2,h1⟩,xc,DU,ug⟩:=hN n hn;have gj:(0:ℝ)<Â n:=by linarith
  refine⟨dJ n,vc n DU xc,?_⟩;have vn:(ό+2*ϩ)*(Â n)^(-(5:ℝ))≤δ/(Â n)^4:=by
   have oV:(Â n)^(-(5:ℝ))=1/(Â n)^(5:ℕ):=by rw[jf gj.le,show((5:ℝ))=((5:ℕ):ℝ)by norm_num,Α,jB]
   have G_:(0:ℝ)<(Â n)^(4:ℕ):=by positivity
   have M1:(0:ℝ)<(Â n)^(5:ℕ):=by positivity
   rw[oV,Ga,ŝ M1 G_];have h5:(Â n)^(5:ℕ)=(Â n)^(4:ℕ)*Â n:=by ring
   rw[h5];have th:=Ð ug G_.le;nlinarith[th]
  have lo:∀j k:ℕ,j∈ģ n→k∈ģ n→j<k→(j,k)∉dJ n→∀s t:ℝ,|(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α*A9.ŏ (fun β=>Ò ε β n k) t α)-(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n j) s α)*(∫α in Á (0:ℝ) 1,A9.ŏ (fun β=>Ò ε β n k) t α)|≤δ/(Â n)^4:=by
   intro j k hj hk kB pH s t;rcases Gc s 0 with hs|hs;·rw[n3 (f:=fun α=>A9.ŏ (fun β=>Ò ε β n j) s α) (g:=fun α=>A9.ŏ (fun β=>Ò ε β n k) t α) (fun α=>e' ε s hs n j α)];simp only[fG];positivity
   ·rcases Gc t 0 with ht|ht;·rw[nw (f:=fun α=>A9.ŏ (fun β=>Ò ε β n j) s α) (g:=fun α=>A9.ŏ (fun β=>Ò ε β n k) t α) (fun α=>e' ε t ht n k α)];simp only[fG];positivity
    ·exact È (mU (ε:=ε) gj h2 h1 hj hk kB pH hs ht) vn
  intro j k hj hk ls pH s t;rcases v6 j k with kB|pD|RB;·exact lo j k hj hk kB pH s t
  ·exfalso;rw[pD]at ls;simp at ls;linarith
  ·rw[Ea];exact lo k j hk hj RB (xA pH) t s
lemma gE(c:ℝ):∃κ:ℝ,0<κ∧∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→∃B:â (ℕ×ℕ),((B.card:ℝ)≤κ*(Â n)^2/(1+Å (2+Â n))^3)∧∑p∈(À (n+1)×ˢÀ (n+1))\B,C7.ϥ c ε n p≤ε/2:=D9.dG c xq
end E0
section
open scoped Real
namespace E9
open C0 C7
lemma l3(c:ℝ):∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→∑j∈À (n+1),∑k∈À (n+1),(if j=k then 0 else|∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k|)≤ε:=by
 classical
  obtain⟨Cp,Sh,Cz⟩:=E2.kT c;obtain⟨κ,yy,ls⟩:=E0.gE c;intro ε ś f2;obtain⟨N₁,uh⟩:=ls ε ś f2;obtain⟨N₂,wJ⟩:=qZ κ Cp (ε/2) yy Sh (by positivity);refine⟨max (max N₁ N₂) 3,fun n hn=>?_⟩;have nJ:N₁≤n:=È (È (Ş _ _) (Ş _ _)) hn;have t':N₂≤n:=È (È (Ũ _ _) (Ş _ _)) hn;have Ai:3≤n:=È (Ũ _ _) hn;have hL:0<Â n:=by
   unfold Â;refine Β ?_;have h3:(3:ℝ)≤(n:ℝ):=by exact_mod_cast Ai
   linarith
  obtain⟨B,Js,MZ⟩:=uh n nJ;rw[tQ c ε n];set P:â (ℕ×ℕ):=À (n+1)×ˢÀ (n+1)with hP;have ŷ:(∑p∈P.filter (fun p=>p∈B),ϥ c ε n p)+∑p∈P.filter (fun p=>¬p∈B),ϥ c ε n p=∑p∈P,ϥ c ε n p:=Finset.sum_filter_add_sum_filter_not P (fun p=>p∈B) _;have K_:P.filter (fun p=>¬p∈B)=P\B:=(Finset.sdiff_eq_filter P B).symm;have NM:(0:ℝ)≤Cp*(1+Å (2+Â n))^2/(Â n)^2:=by positivity
  have aG:∀p∈P.filter (fun p=>p∈B),ϥ c ε n p≤Cp*(1+Å (2+Â n))^2/(Â n)^2:=by
   intro p _;simp only[ϥ];by_cases yz:p.1=p.2;·rw[ϋ yz];exact NM
   ·rw[ϙ yz];exact Cz ε ś f2 n p.1 p.2 yz hL
  have wB:(∑p∈P.filter (fun p=>p∈B),ϥ c ε n p)≤ε/2:=by
   have hb:=d1 (P.filter (fun p=>p∈B)) (ϥ c ε n) (Cp*(1+Å (2+Â n))^2/(Â n)^2) aG;rw[Ħ]at hb;refine È hb ?_;have ĩ:(((P.filter (fun p=>p∈B)).card:ℕ):ℝ)≤κ*(Â n)^2/(1+Å (2+Â n))^3:=by refine È ?_ Js;exact_mod_cast ύ (fun p hp=>(ê.mp hp).2)
   calc(((P.filter (fun p=>p∈B)).card:ℕ):ℝ)*(Cp*(1+Å (2+Â n))^2/(Â n)^2)≤(κ*(Â n)^2/(1+Å (2+Â n))^3)*(Cp*(1+Å (2+Â n))^2/(Â n)^2):=Ð ĩ NM
   _≤ε/2:=wJ n t'
  have Fw:(∑p∈P.filter (fun p=>¬p∈B),ϥ c ε n p)≤ε/2:=by rw[K_];exact MZ
  linarith[ŷ,wB,Fw]
lemma mT(c:ℝ):∃C:ℝ,0<C∧∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→(∑j∈À (n+1),∑k∈À (n+1),|∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k|)≤C*ε:=by classical obtain⟨D,hD,LW⟩:=C7.kl c;refine⟨D+1,by linarith,?_⟩;intro ε ś f2;obtain⟨N₁,uh⟩:=LW ε ś f2;obtain⟨N₂,wJ⟩:=l3 c ε ś f2;refine⟨max N₁ N₂,fun n hn=>?_⟩;have nJ:N₁≤n:=È (Ş _ _) hn;have t':N₂≤n:=È (Ũ _ _) hn;rw[B7.we (n+1) (fun j k=>|∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k|)];have Dj:∀j:ℕ,|∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j|=∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j:=fun j=>è (o7 fun α=>mul_self_nonneg _);have LV:(∑j∈À (n+1),|∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j|)=∑j∈À (n+1),∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n j:=Û rfl fun j _=>Dj j;rw[LV];have jZ:D*ε+ε≤(D+1)*ε:=ń (by ring);linarith[uh n nJ,wJ n t',jZ]
lemma lb(c:ℝ):∃C:ℝ,0<C∧∀ε:ℝ,0<ε→ε<1→∃N:ℕ,∀n:ℕ,N≤n→(∫α,(ũ c ε α n-Ϣ c ε n)^2∂unifIoo)≤C*ε:=by
 obtain⟨C,hC,yW⟩:=mT c;refine⟨C,hC,fun ε ś f2=>?_⟩;obtain⟨N,hN⟩:=yW ε ś f2;refine⟨N,fun n hn=>?_⟩;have r1:(∫α,(ũ c ε α n-Ϣ c ε n)^2∂unifIoo)=∫α in Á (0:ℝ) 1,(ũ c ε α n-Ϣ c ε n)^2:=by simp only[unifIoo]
 rw[r1,E1.ie c ε ś.le n];refine È (æ fun j _=>æ fun k _=>?_) (hN n hn);have d3:|((-1:ℝ)^j*(-1:ℝ)^k)|=1:=by rw[ſ,nM,nM,jC,xH,pW,pW,aZ]
 calc((-1:ℝ)^j*(-1:ℝ)^k)*∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k≤|((-1:ℝ)^j*(-1:ℝ)^k)*∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k|:=vh _
 _=|∫α in Á (0:ℝ) 1,Ë c ε α n j*Ë c ε α n k|:=by rw[ſ,d3,aZ]
lemma p_(c:ℝ):∃b:ℕ→ℝ,∀x:ℝ,Ç (fun n:ℕ=>(volume {α:ℝ|α∈Á (0:ℝ) 1∧dI c α n-b n≤x}).toReal) ì (𝓝 (b' x)):=by
 classical
  obtain⟨C,hC,HH⟩:=lb c;set uq:ℕ→ℝ:=fun k=>1/((k:ℝ)+2)with Dd;set e:ℕ→ℝ:=fun k=>uq k^3/(C+1)with he;have zD:∀k,0<uq k:=fun k=>by simp only[Dd];positivity
  have J1:∀k,uq k≤1/2:=fun k=>by simp only[Dd];refine jF (by norm_num) (by norm_num) ?_;have:(0:ℝ)≤(k:ℝ):=Ĕ k;linarith
  have GJ:∀k,0<e k:=fun k=>by simp only[he];have:=zD k;positivity
  have IK:∀k,e k<1:=fun k=>by
   have h1:uq k^3≤1:=by
    have h2:=J1 k;have h3:=(zD k).le;calc uq k^3≤(1/2:ℝ)^3:=by gcongr
    _≤1:=by norm_num
   have:e k≤1/(C+1):=by simp only[he];exact div_le_div_of_nonneg_right h1 (by linarith)
   have kB:1/(C+1)<1:=by rw[JD (by linarith)];linarith
   linarith
  have Df:Ç uq ì (𝓝 0):=by have h:Ç (fun n:ℕ=>1/((n:ℝ)+1)) ì (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat;have h2:=h.comp (tendsto_add_atTop_nat 1);refine h2.congr fun k=>?_;simp only[bw,Dd];push_cast;ring_nf
  have LS:Ç e ì (𝓝 0):=by
   have h3:Ç (fun k=>uq k^3) ì (𝓝 0):=by simpa using Df.pow 3
   simpa[he]using h3.div_const (C+1)
  have Ip:∀k:ℕ,∃ρ:ï ℝ,Ç (fun n=>cQ c (e k) n) ì (𝓝 ρ):=fun k=>E6.qh c (e k) (GJ k) (IK k);choose ρ JQ using Ip;have FI:Ç ρ ì (𝓝 bX):=E6.n4 c e GJ IK LS ρ JQ;set Φ:ï ℝ→BG (ï ℝ):=nI with SM;have Aa:al Φ:=Ns;set z:BG (ï ℝ):=Φ bX with hz;set Pk:ℕ→ℕ→BG (ï ℝ):=fun k n=>Φ (gD c (e k) n)with NN;set η:ℕ→ℝ:=fun k=>uq k+uq k+dist (Φ (ρ k)) z with xN;have Hx:Ç η ì (𝓝 0):=by
   have Dg:Ç (fun k=>dist (Φ (ρ k)) z) ì (𝓝 0):=by
    have h1:Ç (fun k=>Φ (ρ k)) ì (𝓝 z):=by simpa[hz,tK]using(Aa.tendsto bX).comp FI
    have h2:=h1.dist (ķ (x:=z) (f:=ì));simpa using h2
   have:=(Df.add Df).add Dg;simpa[xN]using this
  have DI:∀k,∀ᶠn in ì,dist (Pk k n) z≤η k:=by
   intro k;obtain⟨N,hN⟩:=HH (e k) (GJ k) (IK k);have Tq:Ç (fun n=>Φ (cQ c (e k) n)) ì (𝓝 (Φ (ρ k))):=(Aa.tendsto (ρ k)).comp (JQ k);have tI:=s1.mp Tq (uq k) (zD k);filter_upwards[ϵ N,tI]with n hn OV;have h1:dist (Pk k n) (Φ (cQ c (e k) n))≤uq k:=by
    refine kR c (e k) (GJ k).le n (zD k).le ?_;refine(hN n hn).trans ?_;have iK:(0:ℝ)<C+1:=by linarith
    have yV:(0:ℝ)≤uq k^3:=pow_nonneg (zD k).le 3;simp only[he];rw[←v5,ď iK];nlinarith[yV]
   calc dist (Pk k n) z≤dist (Pk k n) (Φ (cQ c (e k) n))+dist (Φ (cQ c (e k) n)) z:=Sw _ _ _
   _≤dist (Pk k n) (Φ (cQ c (e k) n))+(dist (Φ (cQ c (e k) n)) (Φ (ρ k))+dist (Φ (ρ k)) z):=by gcongr;exact Sw _ _ _
   _≤uq k+(uq k+dist (Φ (ρ k)) z):=tz h1 (tz OV.le nC)
   _=η k:=by simp only[xN];ring
  obtain⟨κ,yy⟩:=pK Pk z η Hx DI;have Cg:Ç (fun n=>gD c (e (κ n)) n) ì (𝓝 bX):=by have r3:al (Np (α:=ï ℝ)):=Nr;have h:=(r3.tendsto z).comp yy;simpa[NN,SM,hz,tK]using h
  refine⟨fun n=>Ϣ c (e (κ n)) n,fun x=>?_⟩;exact km c (fun n=>Ϣ c (e (κ n)) n) (fun n=>gD c (e (κ n)) n) (fun n=>rfl) Cg x
end E9
end
lemma z3:Jz:=Oc.2 (E9.p_ 0)
end F0
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R3.H3 := fun h i =>
  haveI : Fact F0.NZ := ⟨F0.Vp.1 h⟩
  haveI : Fact F0.Ef := ⟨F0.Nu i⟩
  F0.z3
