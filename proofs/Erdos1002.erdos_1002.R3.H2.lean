import OMAReductions.R_Erdos1002_erdos_1002_R3
import Mathlib
-- Problem: Erdős Problem 1002, step R3.H2
-- Credit: @gearashi
-- Source: https://github.com/ronut01/erdos1002-lean/tree/60c60f2af44d6d57f8ec80889ae834064e0c7b72
-- Source: https://github.com/ShouqiaoW/erdos/tree/d28713ac8245ca86a686b8c67370a8d19d81b242
/-!
# Mixing along the bulk: factorization of means and alternating averages

A port of a part of the public Lean development erdos1002-lean, which formalizes Sangyoon Kwon's proof (first source, Apache
License 2.0). It includes files by Shouqiao Wang (second source, MIT License, notice below).
Outline. For the factorization the functions are expanded in Fourier modes of the phases, and the unit interval is cut into
continued fraction cylinders; by the large deviation bound those with denominators of the wrong size have small measure.
The zero mode factors by the mixing of the Gauss map. In any other mode the phase is frozen on the later cylinders, the
later factors are replaced by their Gauss means, and the oscillating integral that remains is small, because its frequency
does not degenerate away from the resonances. The means of products of two windows are treated in the same way, with three
cases for the modes, so up to small errors they are products of stationary means, and the alternating signs cancel these.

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
open Classical renaming choose_spec→W',not_not→W_
open Complex renaming I_ne_zero→zW,I→ô,abs_im_le_norm→wD,abs_re_le_norm→iE,continuous_exp→n4,continuous_ofReal→l9,exp_add→Bd,exp_int_mul_two_pi_mul_I→ rC,measurable_im→wR,measurable_ofReal→fJ,measurable_re→ oG,norm_I→iD,norm_exp_ofReal_mul_I→sL,norm_real→ź,ofReal→ϸ,re_add_im→zV,real_smul→iC
open ContinuousAt renaming continuousWithinAt→O'
open ContinuousOn renaming div→eQ,intervalIntegrable_of_Icc→O_,intervalIntegrable→ gQ
open Convex renaming lipschitzOnWith_of_nnnorm_deriv_le→ep
open ENNReal renaming add_ne_top→q',ofReal_add→q_,ofReal_le_ofReal→ż,ofReal_lt_top→eG,ofReal_mul→ϙ,ofReal_ne_top→eF,ofReal_one→y7,ofReal_sum_of_nonneg→tf,ofReal_zero→qh,ofReal→Ð,one_ne_top→q9,toReal_add→y6,toReal_mono→κ,toReal_nonneg→σ,toReal_ofReal→Š,toReal_sum→lH,toReal_zero→x3
open Filter renaming Tendsto→ê,atTop→Ę,eventuallyEq_set→ g9,eventually_ge_atTop→ŝ,tendsto_atTop_add_const_right→wQ,tendsto_congr'→SS
open Filter.Eventually renaming of_forall→ä
open Filter.EventuallyEq renaming of_eq→pO
open Filter.Tendsto renaming div_atTop→KN,eventually_const_lt→KM,eventually_le_const→KL,eventually_lt_const→KJ
open Fin renaming eta→XB,prod_univ_eq_prod_range→ϔ
open Finset renaming Icc→Ğ,Ico→KI,abs_prod→kK,abs_sum_le_sum_abs→u8,card_biUnion_le→wP,card_le_card_of_injOn→kJ,card_le_card→k5,card_le_mul_card_image_of_maps_to→ oQ,card_powerset→x2,card_product→k4,card_range→Ϯ,coe_filter→iF,filter_subset→x1,finite_toSet→qG,le_sup'→Eu,measurableSet_biUnion→kI,measurable_prod→Ϥ,measurable_sum→jx,mem_Icc→Η,mem_biUnion→zU,mem_coe→Ō,mem_filter→Ú,mem_image_of_mem→nC,mem_image→Ů,mem_powerset→y5,mem_product→ő,mem_range→ò,mem_sdiff→Bc,mem_union_left→xN,mem_union_right→wO,mem_univ→tv,mul_sum→Ĺ,orderEmbOfFin_mem→vE,prod_add→DZ,prod_congr→ė,prod_const→Λ,prod_empty→AR,prod_eq_zero→y4,prod_le_prod→ς,prod_mul_distrib→nB,prod_range_one→ oP,prod_range_succ'→wB,prod_range_succ→ oj,prod_sdiff→AQ,range_zero→ rG,range→Æ,single_le_sum→j3,sum_add_distrib→Ũ,sum_comm→tu,sum_congr→â,sum_const_zero→xM,sum_const→fI,sum_empty→sK,sum_fiberwise_of_maps_to→dh,sum_filter_add_sum_filter_not→qF,sum_image→sJ,sum_le_card_nsmul→m5,sum_le_sum→ġ,sum_mul_sum→ gP,sum_mul→uD,sum_nonneg→c1,sum_pos→Et,sum_product→ rc,sum_range_sub'→ oO,sum_range_sub→x0,sum_range_succ→jw,sum_sub_distrib→Υ,univ→J_
open Fintype renaming mem_piFinset→jY,piFinset→so
open Function renaming comp_apply→xL,comp_def→l8,iterate_add_apply→ts,iterate_succ_apply'→ı,iterate_succ_apply→υ,iterate_succ→XA,leftLim→zT,onFun→ oN
open Int renaming cast_abs→Oy,cast_natCast→kx,cast_ne_zero→ oF,cast_one→Ox,cast_zero→n2,floor_eq_iff→uv,floor_le→pC,floor_mono→J9,fract_eq_self→Es,fract_lt_one→d9,fract_nonneg→d8,fract→be,le_floor→jv,lt_toNat→Ow,natCast_nonneg→cL,one_le_abs→J8,sub_one_lt_floor→ϣ,toNat_le→Ov,toNat_natCast→Er,toNat_of_nonneg→Κ,toNat→T7
open Irrational renaming inv→T6,sub_intCast→T5
open LipschitzWith renaming of_dist_le_mul→Ou
open List renaming cons_append→tr,ext_getElem→ oi,foldl_append→DY,getD_eq_default→zS,getD_eq_getElem→fH,getElem_take→sI,length_cons→dT,length_drop→Ep,length_nil→uC,length_reverse→lG,length_take→aw,mem_append→uB,mem_cons→ gO,mem_map→xZ,mem_ofFn→J7,mem_of_mem_drop→zR,mem_of_mem_take→df,mem_reverse→j2,ofFn→Eo,reverse→xY,take_append_drop→Ϻ,take_of_length_le→xX,take_take→dS,twoStepInduction→y3
open Measurable renaming ennreal_tsum→T4,ite→zQ,mul→sH,of_discrete→T3,prodMk→T2,real_toNNReal→T1,sub→zP
open MeasurableSet renaming biInter→Ot,diff→Os,iInter→nx,univ→u7
open MeasureTheory renaming IntegrableOn→ť,Integrable→ł,Ioo_ae_eq_Ioc→T0,IsFiniteMeasure→fx,IsProbabilityMeasure→ gx,Measure→ϑ,abs_integral_le_integral_abs→xK,ae_eq_set_inter→O9,ae_eq_set→Ϸ,ae_iff→wx,ae_restrict_mem→ſ,ae_restrict_of_ae→aX,integrable_const→ g8,integrable_finset_sum→En,integral_Icc_eq_integral_Ioc→l7,integral_Icc_eq_integral_Ioo→l6,integral_Ioc_eq_integral_Ioo→ap,integral_add→W9,integral_biUnion_finset→qf,integral_congr_ae→Ď,integral_const_mul→ĝ,integral_div→u5,integral_finset_sum→Ķ,integral_indicator_const→ω,integral_indicator→J6,integral_inter_add_diff→jD,integral_map→W8,integral_mono_ae→cY,integral_nonneg_of_ae→Em,integral_nonneg→m0,integral_prod_mul→pN,integral_sub→fi,lintegral_congr_ae→J5,lintegral_iUnion→ww,lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn→cJ,lintegral_mono_ae→KH,lintegral_prod→sm,lintegral_zero_measure→DX,measureReal_def→ħ,measureReal_restrict_apply→y2,measure_biUnion_finset→fh,measure_congr→iW,measure_diff→W7,measure_empty→iV,measure_eq_zero_iff_ae_notMem→l5,measure_iUnion_null→Oq,measure_mono_null→ċ,measure_mono→Ĕ,measure_ne_top→SQ,measure_union_le→eE,measure_union_null→pB,memLp_one_iff_integrable→AP,mem_ae_iff_prob_eq_one→DW,norm_integral_le_of_norm_le_const→aP,norm_setIntegral_le_of_norm_le_const_ae→ gh,norm_setIntegral_le_of_norm_le_const→cv,ofReal_integral_eq_lintegral_ofReal→iU,prod_withDensity_left→Op,setIntegral_congr_ae→sl,setIntegral_congr_fun→aq,setIntegral_congr_set→fR,setIntegral_const→dH,setLIntegral_congr_fun→q7,setLIntegral_congr→uu,setLIntegral_withDensity_eq_setLIntegral_mul→qe,withDensity_absolutelyContinuous→dG,withDensity_apply→ĥ,withDensity_indicator_one→m4,withDensity_indicator→Oo,withDensity_mul→On
open MeasureTheory.Integrable renaming of_bound→ē
open MeasureTheory.Measure renaming ext_of_Iic→q8,integrableOn_of_bounded→aQ,map_apply→c0,map→jX,measure_inter_eq_of_ae→sn,prod_prod→cZ,prod_restrict→cq,restrict_apply_univ→ŧ,restrict_apply→wz,restrict_congr_set→fj,restrict_empty→wy,restrict_eq_zero→u6,restrict_restrict→cK,restrict_univ→ oE,volume_eq_prod→ŗ
open MeasureTheory.MemLp renaming of_bound→qg
open NNReal renaming coe_div→pM,coe_le_coe→ rF,coe_ofNat→nA,coe_one→pL
open Nat renaming add_comm→Om,add_mul→O8,add_zero→y1,card_Icc→Ol,cast_add→bj,cast_le→O7,cast_nonneg→Ħ,cast_ofNat→J4,cast_one→cl,cast_sub→Ok,cast_zero→n0,eq_zero_or_pos→Β,even_or_odd→u4,floor_le→Ω,floor_mono→J3,floor_natCast→El,le_add_left→Hh,le_add_right→ay,le_ceil→O6,le_floor→te,le_mul_of_pos_left→ju,lt_floor_add_one→Ĩ,lt_succ_iff→hO,lt_succ_of_le→td,lt_succ_self→F',mul_le_mul_right→k3,mul_le_mul→J2,not_lt_of_ge→F_,not_lt_zero→Hg,sub_add_cancel→DV,sub_le→SP,succ_le_of_lt→Ek,zero_add→Oj
open Nat.succ renaming injEq→Xz
open Pi renaming add_apply→O5,mul_apply→zO
open Prod renaming fst→cz,snd→zN
open Prod.mk renaming eta→pA
open Real renaming coe_toNNReal→nw,dist_eq→b8,exp_add→Ņ,exp_le_exp→ĉ,exp_log→lL,exp_neg→KG,exp_one_gt_d9→ rE,exp_pos→ã,exp_zero→wN,log_div→xW,log_exp→KF,log_inv→KE,log_le_sub_one_of_pos→mx,log_lt_log_iff→AO,log_neg→KD,log_nonneg→ţ,log_one→KC,log_pos→ĳ,log_rpow→J1,log_two_gt_d9→Bb,log_two_lt_d9→mv,log→Å,norm_eq_abs→à,one_le_rpow→dR,one_rpow→wM,pi_gt_d6→J0,pi_gt_three→Ej,pi_ne_zero→F9,pi_pos→nv,pi→å,rpow_add→eW,rpow_def_of_pos→de,rpow_le_rpow_of_exponent_ge→ń,rpow_le_rpow_of_exponent_le→i7,rpow_le_rpow→aK,rpow_mul→eV,rpow_natCast→Ų,rpow_nonneg→a7,rpow_one→dl,rpow_pos_of_pos→į,rpow_sub→kw,sqrt_eq_rpow→nu,sqrt_lt_sqrt→DU,sqrt_nonneg→dQ,sqrt_one→JZ,sqrt_pos→wL,sqrt→Ò,tendsto_exp_atBot→xV,tendsto_log_atTop→ř,tendsto_sqrt_atTop→xJ,volume_Icc→pz,volume_Ioc→c_,volume_Ioo→Ι
open Set renaming Icc→Ø,Ico→Ba,Iic→xI,InjOn→TZ,Ioc_insert_left→O4,Ioc→Ą,Ioi→Ei,Ioo_subset_Icc_self→ŋ,Ioo→Ä,countable_range→ϊ,diff_eq_empty→jt,diff_subset→ g_,disjoint_left→aO,disjoint_of_subset→yZ,iUnion_congr→F8,iUnion₂_subset→k2,indicator_apply→Θ,indicator_nonneg→AN,indicator_of_mem→ñ,indicator_of_notMem→ì,inter_comm→d7,inter_iUnion→ut,inter_self→JY,inter_subset_left→j1,inter_subset_right→ϧ,mem_Iic→ oM,mem_Ioc→DT,mem_Ioo→W6,mem_biUnion→Hf,mem_empty_iff_false→m3,mem_iInter→wv,mem_iUnion₂→tc,mem_iUnion→mZ,mem_inter_iff→aN,mem_preimage→kv,mem_setOf_eq→ gf,mem_singleton_iff→j0,mem_uIcc→Oi,mem_univ→Oh,ncard_coe_finset→dg,ncard_le_ncard→sk,range→eX,to_countable→F7,uIcc_of_le→fQ,uIcc→eU,uIoc_of_le→JX,univ→AM
open Set.Subset renaming antisymm→TY
open Summable renaming of_norm_bounded→uA,tsum_le_tsum→Xy
open _root_ renaming AntitoneOn→J',ContinuousOn→u9,Continuous→n3,DifferentiableAt→wC,Disjoint→sp,Finset→ĩ,Fin→ϛ,HasDerivAt→Ϩ,IntervalIntegrable→ĺ,Irrational→Õ,IsPreconnected→SR,List→û,MeasurableSet→ü,Measurable→Ô,MonotoneOn→n1,Monotone→ gw,Pairwise→y0,Set→b0,Summable→nZ,abs_abs→DS,abs_add_le→ah,abs_div→lK,abs_le→ gv,abs_mul→Ĳ,abs_neg→fV,abs_nonneg→ÿ,abs_of_nonneg→æ,abs_of_pos→ű,abs_one→q6,abs_pow→nt,abs_sub_comm→ku,abs_sub→W5,abs_zero→F6,add_assoc→A_,add_comm→u3,add_le_add→Ĝ,add_left_comm→AL,add_nonneg→yY,add_pos_of_pos_of_nonneg→Ζ,add_zero→kt,coe_nnnorm→JW,congrArg→bi,continuousAt_const→ur,continuousOn_const→fg,continuous_const→eD,continuous_id→TX,convex_Icc→JV,dif_pos→ks,div_le_div_iff₀→kr,div_le_div_of_nonneg_left→bg,div_le_div_of_nonneg_right→yX,div_le_iff₀→ϓ,div_le_one→jr,div_le_self→F5,div_lt_iff₀→AK,div_mul_eq_mul_div→uq,div_nonneg→ag,div_pos→W4,div_self→yW,eVariationOn→ú,edist_dist→JU,eq_or_lt_of_le→SO,funext_iff→JT,hasDerivAt_const→lF,hasDerivAt_id→d6,hasSum_iff_tendsto_nat_of_nonneg→u0,iSup_le→W3,if_neg→Ψ,if_pos→af,iff_false→AZ,integral_complex_ofReal→eC,integral_exp_mul_complex→AJ,integral_re→Xx,integral_withDensity_eq_integral_toReal_smul→aI,intervalIntegrable_const→py,inv_anti₀→wK,inv_inv→lJ,inv_mul_eq_div→SN,inv_one→W2,inv_pos→KB,le_abs_self→ gu,le_add_of_nonneg_right→cI,le_antisymm→ oL,le_div_iff₀→ϭ,le_inv_comm₀→yV,le_max_left→Ă,le_max_right→ā,le_of_eq→ gt,le_of_lt→fw,le_of_not_gt→DR,le_refl→fT,le_rfl→mY,le_total→uZ,le_trans→Ñ,lt_div_iff₀→AI,lt_min→lE,lt_of_le_of_lt→Α,lt_of_le_of_ne→ϋ,lt_of_lt_of_le→ý,lt_of_not_ge→W1,lt_or_eq_of_le→nY,lt_top_iff_ne_top→ oK,lt_trans→yU,lt_trichotomy→AH,max_eq_right→q5,max_lt→sj,measurableSet_Ico→uY,measurableSet_Iic→kq,measurableSet_Ioc→ϝ,measurableSet_Ioo→Đ,measurable_const→Ċ,measurable_from_top→ad,measurable_fst→au,measurable_id→lI,measurable_snd→si,min_eq_left→ oJ,min_eq_right→DQ,min_le_left→aH,min_le_right→ο,monotone_nat_of_le_succ→AY,mul_assoc→lD,mul_comm→l4,mul_div_assoc→TW,mul_inv_cancel₀→uX,mul_le_mul_of_nonneg_left→È,mul_le_mul_of_nonneg_right→Î,mul_le_mul_right→wu,mul_le_mul→ī,mul_le_of_le_one_right→DP,mul_lt_mul_of_pos_left→q4,mul_ne_zero→cM,mul_nonneg→ß,mul_one→Ϝ,mul_pos→bf,mul_pow→uW,mul_sub→xU,ne_of_gt→Ń,ne_top_of_le_ne_top→ϖ,neg_neg→DO,neg_nonpos→JS,neg_one_mul→Xw,norm_add_le→dF,norm_mul→ŭ,norm_neg→SM,norm_nonneg→Ī,norm_pow→uV,norm_prod→AX,norm_sub_le→wJ,norm_sub_rev→W0,norm_sum_le→aG,norm_zero→sE,not_and→WZ,not_le_of_gt→WY,not_le→pw,not_lt_of_ge→WX,nsmul_eq_mul→dE,one_add_one_eq_two→uo,one_div_div→F4,one_div_le_one_div_of_le→ϒ,one_div_lt_one_div_of_lt→AG,one_div_pos→ oI,one_div→ko,one_le_mul_of_one_le_of_one_le→wt,one_mul→ŵ,one_pos→aW,one_pow→fS,pow_le_pow_left₀→c9,pow_le_pow_of_le_one→l3,pow_le_pow_right₀→Ha,pow_mul→WW,pow_ne_zero→Xv,pow_nonneg→c8,pow_pos→KA,pow_succ→sh,propext→Kz,smul_eq_mul→dD,sq_nonneg→bB,sq_pos_of_pos→TV,squeeze_zero'→TU,starRingEnd→ oH,sub_eq_add_neg→kn,sub_nonneg→ gs,sub_self→SL,sub_zero→fv,tendsto_const_nhds→ff,tendsto_natCast_atTop_atTop→Ě,tendsto_rpow_neg_atTop→DN,tsum_congr→q3,tsum_eq_sum→wI,zero_add→uU,zero_le_one→ľ,zero_le→WV,zero_lt_one→sg
open eVariationOn renaming constant_on→sG,eq_of_eqOn→a6,sum_le→jq
open intervalIntegral renaming integral_add_adjacent_intervals→ĕ,integral_add→He,integral_comp_add_left→Hd,integral_comp_add_right→Hc,integral_congr→Hb,integral_const_mul→eP,integral_const→fU,integral_eq_sub_of_hasDerivAt→ϟ,integral_mono_on→fk,integral_nonneg→bZ,integral_of_le→ŀ,integral_sub→px,integral_symm→ gi,norm_integral_le_of_norm_le_const→ģ
open variationOnFromTo renaming eq_of_ge→F3,eq_of_le→F2,monotoneOn→F1,sub_self_monotoneOn→F0
noncomputable section
namespace D4
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
def í(x:ℝ):ℝ:=be x⁻¹
def Ï(α:ℝ)(j:ℕ):ℝ:=í^[j] α
def ç(α:ℝ)(j:ℕ):ℕ:=⌊(Ï α j)⁻¹⌋.toNat
@[simp]lemma ph(α:ℝ):Ï α 0=α:=rfl
lemma iv(α:ℝ)(j:ℕ):Ï α (j+1)=í (Ï α j):=by simp[Ï,ı]
lemma p_{x:ℝ}(ć:Õ x):Õ (í x):=by have h:í x=x⁻¹-(⌊x⁻¹⌋:ℝ):=rfl;rw[h];exact T5 (T6 ć) ⌊x⁻¹⌋
lemma pj{α:ℝ}(ć:Õ α)(j:ℕ):Õ (Ï α j):=by induction j with|zero=>simpa using ć|succ j ih=>rw[iv];exact p_ ih
lemma r5{x:ℝ}(ć:Õ x):í x∈Ä (0:ℝ) 1:=by refine⟨(d8 _).lt_of_ne' ?_,d9 _⟩;intro h0;have hd:x⁻¹-(⌊x⁻¹⌋:ℝ)=0:=h0;exact(ć.inv.ne_int ⌊x⁻¹⌋) (by linarith)
lemma Ş{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):Ï α j∈Ä (0:ℝ) 1:=by cases j with|zero=>simpa using Ľ|succ j=>rw[iv];exact r5 (pj ć j)
lemma aA{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):1≤ç α j:=by
 have hj:=Ş Ľ ć j;have h1:(1:ℝ)≤(Ï α j)⁻¹:=by rw[yV aW hj.1];simpa using hj.2.le
 have wF:(1:ℤ)≤⌊(Ï α j)⁻¹⌋:=by exact_mod_cast jv.mpr (by exact_mod_cast h1)
 simpa[ç]using Int.toNat_le_toNat wF
lemma fq{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):(Ï α j)⁻¹=(ç α j:ℝ)+Ï α (j+1):=by
 have hj:=Ş Ľ ć j;have wF:(0:ℤ)≤⌊(Ï α j)⁻¹⌋:=Int.floor_nonneg.mpr (inv_nonneg.mpr hj.1.le);have Ϗ:((⌊(Ï α j)⁻¹⌋.toNat:ℕ):ℝ)=((⌊(Ï α j)⁻¹⌋:ℤ):ℝ):=by exact_mod_cast Κ wF
 rw[iv];unfold í ç;rw[Ϗ];unfold be;ring
def Am(α:ℝ)(n:ℕ):ℕ→ℕ|0=>n|j+1=>⌊(Am α n j:ℝ)*Ï α j⌋.toNat
def ϥ(α:ℝ)(j:ℕ):ℝ:=∏i∈Æ (j+1),Ï α i
def aY(α:ℝ)(n:ℕ)(j:ℕ):ℝ:=be ((n:ℝ)*ϥ α j)
def b4(α:ℝ)(n:ℕ):ℕ→ℝ|0=>0|j+1=>aY α n j
lemma mT(α:ℝ):ϥ α 0=Ï α 0:=by unfold ϥ;simp
lemma mU(α:ℝ)(j:ℕ):ϥ α (j+1)=ϥ α j*Ï α (j+1):=by unfold ϥ;rw[oj]
def Ö(α:ℝ):ℕ→ℕ|0=>1|1=>ç α 0|j+2=>ç α (j+1)*Ö α (j+1)+Ö α j
namespace A0
def ώ(x:ℝ):ℝ:=max 0 (min x 1)
lemma fl(x:ℝ):0≤ώ x:=by exact Ă _ _
lemma tw:gw ώ:=by intro x y o8;unfold ώ;exact max_le_max_left 0 (min_le_min_right 1 o8)
lemma ύ{x:ℝ}(hx:x∈Ø (0:ℝ) 1):ώ x=x:=by simp[ώ,hx.1,hx.2]
lemma m8{x:ℝ}(hx:x≤0):ώ x=0:=by simp[ώ,hx]
lemma nD{x:ℝ}(hx:1≤x):ώ x=1:=by simp[ώ,hx]
def Œ(x:ℝ):ℝ:=Å (1+ώ x)/Å 2
lemma kF:n3 Œ:=by
 unfold Œ;have hc:n3 (fun x:ℝ↦1+ώ x):=by unfold ώ;fun_prop
 exact(hc.log (fun x↦Ń (by linarith[fl x]))).div_const _
lemma qx:gw Œ:=by
 intro x y o8;have Q3:ώ x≤ώ y:=tw o8;have Bm:0<1+ώ x:=by linarith[fl x]
 have Lj:0<1+ώ y:=by linarith[fl y]
 have kY:Å (1+ώ x)≤Å (1+ώ y):=by exact(Real.strictMonoOn_log.le_iff_le (a:=1+ώ x) (b:=1+ώ y) Bm Lj).mpr (by linarith)
 exact(div_le_div_iff_of_pos_right (ĳ (by norm_num:(1:ℝ)<2))).mpr kY
def ϳ:StieltjesFunction ℝ where toFun:=Œ;mono':=qx;right_continuous':=fun _↦kF.continuousWithinAt
lemma aC{x:ℝ}(hx:x≤0):Œ x=0:=by rw[Œ,m8 hx];simp
lemma co{x:ℝ}(hx:1≤x):Œ x=1:=by rw[Œ,nD hx];norm_num
lemma bI:ê Œ atBot (nhds 0):=by
 have h:Œ=ᶠ[atBot]fun _↦0:=by filter_upwards[eventually_le_atBot (0:ℝ)]with x hx;exact aC hx
 rw[SS h];exact ff
lemma nF:ê Œ Ę (nhds 1):=by
 have h:Œ=ᶠ[Ę]fun _↦1:=by filter_upwards[ŝ (1:ℝ)]with x hx;exact co hx
 rw[SS h];exact ff
def Á:ϑ ℝ:=ϳ.measure
instance rb:gx Á where measure_univ:=by rw[Á,ϳ.measure_univ bI nF];norm_num
lemma ey{a b:ℝ}(ha:0≤a)(ny:a≤b)(hb:b≤1):Á.real (Ą a b)=(Å (1+b)-Å (1+a))/Å 2:=by have VP:a∈Ø (0:ℝ) 1:=⟨ha,ny.trans hb⟩;have VN:b∈Ø (0:ℝ) 1:=⟨ha.trans ny,hb⟩;have ro:0≤Œ b-Œ a:=gs.mpr (qx ny);rw[ħ,Á,ϳ.measure_Ioc,show((ϳ:ℝ→ℝ) b-(ϳ:ℝ→ℝ) a)=Œ b-Œ a by rfl,Š ro];rw[Œ,Œ,ύ VP,ύ VN];ring
def ð(q:ℕ):b0 ℝ:=Ą (1/((q+1:ℕ):ℝ)) (1/(q:ℝ))
def í(x:ℝ):ℝ:=be x⁻¹
def bz(x:ℝ):ℤ:=⌊x⁻¹⌋
def Ã(q:ℕ)(y:ℝ):ℝ:=1/((q:ℝ)+y)
lemma Ϧ:Ô í:=by exact measurable_inv.fract
lemma iQ(q:ℕ)(hq:0<q):u9 (Ã q) (Ø (0:ℝ) 1):=by
 unfold Ã;apply eQ fg (eD.add TX).continuousOn;intro y hy;have mn:(0:ℝ)<q:=by exact_mod_cast hq
 change(q:ℝ)+y≠0;exact Ń (Ζ mn hy.1)
lemma a9(q:ℕ):Ô (Ã q):=Ċ.div (Ċ.add lI)
lemma ó{x:ℝ}(hx:x∈Ą (0:ℝ) 1)(q:ℕ)(hq:0<q):bz x=(q:ℤ)↔x∈ð q:=by
 have sX:0<x:=hx.1;have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have LS:(0:ℝ)<(q+1:ℕ):=by positivity
 rw[bz,uv];constructor
 ·rintro⟨hl,hu⟩;rw[ð];constructor;·apply(one_div_lt LS sX).2;simpa only[ko,bj,cl,kx]using hu
  ·apply(le_one_div sX mn).2;simpa only[ko,kx]using hl
 ·rintro⟨hl,hu⟩;constructor;·have h:=(le_one_div sX mn).1 hu;simpa only[ko,kx]using h
  ·have h:=(one_div_lt LS sX).1 hl;simpa only[ko,bj,cl,kx]using h
lemma ū(q:ℕ)(hq:0<q):ð q⊆Ą (0:ℝ) 1:=by
 intro x hx;have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have HW:(1:ℝ)≤q:=by exact_mod_cast hq
 constructor;·exact ý (by positivity:(0:ℝ)<1/((q+1:ℕ):ℝ)) hx.1.le
 ·exact hx.2.trans ((jr mn).2 HW)
lemma ě{y:ℝ}(hy:y∈Ba (0:ℝ) 1)(q:ℕ)(hq:0<q):Ã q y∈ð q:=by
 have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have bh:0<(q:ℝ)+y:=Ζ mn hy.1;rw[Ã,ð];constructor;·apply AG bh;norm_num only[bj,cl];linarith[hy.2]
 ·exact ϒ mn (cI hy.1)
lemma bM{y:ℝ}(hy:y∈Ba (0:ℝ) 1)(q:ℕ)(hq:0<q):í (Ã q y)=y:=by
 have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have bh:(q:ℝ)+y≠0:=Ń (Ζ mn hy.1);rw[í,Ã];simp only[ko,lJ];rw[Int.fract_natCast_add];exact Es.mpr hy
lemma bN{x:ℝ}{q:ℕ}(hq:0<q)(hx:x∈ð q):Ã q (í x)=x:=by have Bl:=ū q hq hx;have CN:=(ó Bl q hq).2 hx;have HD:x≠0:=Ń Bl.1;change⌊x⁻¹⌋=(q:ℤ)at CN;unfold Ã í;rw[be,CN];norm_num only[kx];field_simp;ring
lemma Ρ(s:b0 ℝ)(q:ℕ)(hq:0<q):í⁻¹' s∩ð q=Ã q ''(s∩Ba (0:ℝ) 1):=by
 ext x;constructor;·rintro⟨Pu,Bn⟩;refine⟨í x,⟨Pu,d8 _,d9 _⟩,?_⟩;exact bN hq Bn
 ·rintro⟨y,⟨Pq,vT⟩,rfl⟩;exact⟨by simpa[bM vT q hq]using Pq,ě vT q hq⟩
lemma da(q:ℕ)(hq:0<q):StrictAntiOn (Ã q) (Ø (0:ℝ) 1):=by
 intro a ha b hb ny;have mn:(0:ℝ)<q:=by exact_mod_cast hq
 unfold Ã;apply AG;·exact Ζ mn ha.1
 ·linarith
lemma ki{a b:ℝ}(ha:0≤a)(ny:a≤b)(hb:b<1)(q:ℕ)(hq:0<q):Ã q '' Ą a b=Ba (Ã q b) (Ã q a):=by
 have zx:=da q hq;have Df:Ø a b⊆Ø (0:ℝ) 1:=by intro y hy;exact⟨ha.trans hy.1,hy.2.trans hb.le⟩
 apply oL;·exact(zx.mono Df).image_Ioc_subset
 ·intro x hx;have zy:a∈Ø (0:ℝ) 1:=⟨ha,ny.trans hb.le⟩;have we:b∈Ba (0:ℝ) 1:=⟨ha.trans ny,hb⟩;have Dc:=ě we q hq;have OR:Ã q a≤Ã q 0:=zx.antitoneOn (by simp) zy ha;have Rl:Ã q a≤1/(q:ℝ):=by simpa[Ã]using OR
  have Bn:x∈ð q:=by
   rw[ð]at Dc⊢;constructor;·exact Dc.1.trans_le hx.1
   ·exact hx.2.le.trans Rl
  let y:=í x;have zd:y∈Ba (0:ℝ) 1:=⟨d8 _,d9 _⟩;have tG:y∈Ø (0:ℝ) 1:=⟨zd.1,zd.2.le⟩;have yD:b∈Ø (0:ℝ) 1:=⟨we.1,we.2.le⟩;have wd:Ã q y=x:=bN hq Bn;refine⟨y,?_,wd⟩;constructor;·by_contra OS;have Uj:y≤a:=DR OS;have k6:Ã q a≤Ã q y:=zx.antitoneOn tG zy Uj;rw[wd]at k6;exact(WY hx.2) k6
  ·by_contra Kd;have VK:b<y:=W1 Kd;have vh:Ã q y<Ã q b:=zx yD tG VK;rw[wd]at vh;exact(WX hx.1) vh
lemma gZ{b:ℝ}(mJ:0≤b)(lX:b<1)(q:ℕ)(hq:0<q):Ã q '' Ø (0:ℝ) b=Ø (Ã q b) (Ã q 0):=by
 have k6:Ã q b≤Ã q 0:=by
  have mn:(0:ℝ)<q:=by exact_mod_cast hq
  simpa[Ã]using(ϒ mn (cI mJ))
 rw[←O4 mJ,Set.image_insert_eq,ki (a:=0) (b:=b) (by positivity) mJ lX q hq,Ico_insert_right k6]
lemma bD:y0 fun m n:ℕ=>sp (ð (m+1)) (ð (n+1)):=by intro m n H_;apply aO.2;intro x SY Gg;have wZ:=ū (m+1) (by omega) SY;have OQ:=(ó wZ (m+1) (by omega)).2 SY;have VA:=(ó wZ (n+1) (by omega)).2 Gg;apply H_;exact Nat.add_right_cancel (by exact_mod_cast OQ.symm.trans VA)
lemma lV:(⋃n:ℕ,ð (n+1))=Ą (0:ℝ) 1:=by
 ext x;constructor;·rintro hx;rcases mZ.1 hx with⟨n,hn⟩;exact ū (n+1) (by omega) hn
 ·intro hx;have w0:(1:ℝ)≤x⁻¹:=by rw[yV (by positivity) hx.1];simpa only[W2]using hx.2
  have EF:(1:ℤ)≤⌊x⁻¹⌋:=by apply jv.mpr;simpa only[Ox]using w0
  have z7:(0:ℤ)≤⌊x⁻¹⌋:=ľ.trans EF;let k:ℕ:=⌊x⁻¹⌋.toNat;have Ip:1≤k:=by rw[←Int.ofNat_le];simpa only[k,Κ z7,cl]using EF
  have Io:(k:ℤ)=⌊x⁻¹⌋:=Κ z7;apply mZ.2;refine⟨k-1,?_⟩;have Im:k-1+1=k:=DV Ip;rw[Im];apply(ó hx k (by omega)).1;exact Io.symm
lemma ej(s:b0 ℝ):í⁻¹' s∩Ą (0:ℝ) 1=⋃n:ℕ,Ã (n+1)''(s∩Ba (0:ℝ) 1):=by rw[←lV,ut];congr 1;funext n;exact Ρ s (n+1) (by omega)
lemma iu{b:ℝ}(mJ:0≤b)(lX:b<1):í⁻¹' xI b∩Ą (0:ℝ) 1=⋃n:ℕ,Ø (Ã (n+1) b) (Ã (n+1) 0):=by
 rw[ej];have gn:xI b∩Ba (0:ℝ) 1=Ø 0 b:=by
  ext y;simp only[aN,oM,mem_Ico,mem_Icc];constructor;·rintro⟨Kd,tH,-⟩;exact⟨tH,Kd⟩
  ·rintro⟨tH,Kd⟩;exact⟨Kd,tH,Kd.trans_lt lX⟩
 rw[gn];congr 1;funext n;exact gZ mJ lX (n+1) (by omega)
lemma qY(b:ℝ)(n:ℕ):(∑k∈Æ n,((Å ((k:ℝ)+2)-Å ((k:ℝ)+1))-(Å ((k:ℝ)+b+2)-Å ((k:ℝ)+b+1))))=(Å ((n:ℝ)+1)-Å 1)-(Å ((n:ℝ)+b+1)-Å (b+1)):=by
 rw[Υ];have z1:=x0 (fun k:ℕ=>Å ((k:ℝ)+1)) n;have EA:=x0 (fun k:ℕ=>Å ((k:ℝ)+b+1)) n;have KV:(∑k∈Æ n,(Å ((k:ℝ)+2)-Å ((k:ℝ)+1)))=Å ((n:ℝ)+1)-Å 1:=by simpa only[bj,cl,n0,A_,u3,AL,uo,uU]using z1
 have KU:(∑k∈Æ n,(Å ((k:ℝ)+b+2)-Å ((k:ℝ)+b+1)))=Å ((n:ℝ)+b+1)-Å (b+1):=by simpa only[bj,cl,n0,A_,u3,AL,uo,uU]using EA
 rw[KV,KU]
lemma aB(x:ℝ):Á {x}=0:=by rw[Á,ϳ.measure_singleton];have Cq:zT Œ x=Œ x:=kF.continuousAt.continuousWithinAt.leftLim_eq;change Ð (Œ x-zT Œ x)=0;rw[Cq,SL,qh]
lemma oy{a b:ℝ}(ha:0≤a)(ny:a≤b)(hb:b≤1):Á.real (Ø a b)=(Å (1+b)-Å (1+a))/Å 2:=by rw[←O4 ny,insert_eq,measureReal_union (disjoint_singleton_left.2 fun h=>(lt_irrefl a h.1)) ϝ];rw[ħ,aB,x3,uU];exact ey ha ny hb
lemma f8{b:ℝ}(mJ:0≤b)(q:ℕ)(hq:0<q):Á.real (Ø (Ã q b) (Ã q 0))=((Å ((q:ℝ)+1)-Å (q:ℝ))-(Å ((q:ℝ)+b+1)-Å ((q:ℝ)+b)))/Å 2:=by
 have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have US:0<(q:ℝ)+b:=Ζ mn mJ;have Ru:Ã q b≤Ã q 0:=by simpa[Ã]using(ϒ mn (cI mJ))
 rw[oy (by simp[Ã,US.le]) Ru (by simp only[Ã,kt];exact(jr mn).2 (by exact_mod_cast hq))];have z1:1+Ã q 0=((q:ℝ)+1)/(q:ℝ):=by simp only[Ã,kt];field_simp
 have EA:1+Ã q b=((q:ℝ)+b+1)/((q:ℝ)+b):=by unfold Ã;field_simp
 rw[z1,EA,xW (by positivity) (by positivity),xW (by positivity) (by positivity)]
lemma av{b:ℝ}(mJ:0≤b)(lX:b<1)(q:ℕ)(hq:0<q):Ø (Ã q b) (Ã q 0)⊆ð q:=by
 intro x hx;have Nf:b∈Ba (0:ℝ) 1:=⟨mJ,lX⟩;have t9:(0:ℝ)∈Ba (0:ℝ) 1:=by simp
 have GR:=ě Nf q hq;have G8:=ě t9 q hq;rw[ð]at GR G8⊢;exact⟨GR.1.trans_le hx.1,hx.2.trans G8.2⟩
lemma fY{b:ℝ}(mJ:0≤b)(lX:b<1):y0 fun m n:ℕ=>sp (Ø (Ã (m+1) b) (Ã (m+1) 0)) (Ø (Ã (n+1) b) (Ã (n+1) 0)):=by intro m n H_;exact(bD H_).mono (av mJ lX (m+1) (by omega)) (av mJ lX (n+1) (by omega))
lemma ei{b:ℝ}(mJ:0≤b)(lX:b<1):Á.real (í⁻¹' xI b∩Ą (0:ℝ) 1)=∑' n:ℕ,Á.real (Ø (Ã (n+1) b) (Ã (n+1) 0)):=by rw[iu mJ lX,ħ,measure_iUnion (fY mJ lX) (fun _=>measurableSet_Icc),ENNReal.tsum_toReal_eq (fun _=>by finiteness)];rfl
lemma aj{b:ℝ}(mJ:0≤b)(lX:b<1):Á.real (í⁻¹' xI b∩Ą (0:ℝ) 1)=Å (1+b)/Å 2:=by
 rw[ei mJ lX];have gW:HasSum (fun n:ℕ=>Á.real (Ø (Ã (n+1) b) (Ã (n+1) 0))) (Å (1+b)/Å 2):=by
  rw[u0 (fun _=>measureReal_nonneg)];have BT(n:ℕ):(∑k∈Æ n,Á.real (Ø (Ã (k+1) b) (Ã (k+1) 0)))=((Å ((n:ℝ)+1)-Å 1)-(Å ((n:ℝ)+b+1)-Å (b+1)))/Å 2:=by
   calc _=∑k∈Æ n,(((Å (((k+1:ℕ):ℝ)+1)-Å ((k+1:ℕ):ℝ))-(Å (((k+1:ℕ):ℝ)+b+1)-Å (((k+1:ℕ):ℝ)+b)))/Å 2):=by apply â rfl;intro k hk;exact f8 mJ (k+1) (by omega)
   _=_:=by rw[←Finset.sum_div];congr 1;simpa only[bj,cl,A_,u3,AL,uo]using qY b n
  simp_rw[BT];have hn:ê (fun n:ℕ=>(n:ℝ)+1) Ę Ę:=wQ _ _ Ě;have kY:=(Real.tendsto_log_comp_add_sub_log b).comp hn;have fD:ê (fun n:ℕ=>((Å ((n:ℝ)+1)-Å 1)-(Å ((n:ℝ)+b+1)-Å (b+1)))) Ę (𝓝 (Å (1+b))):=by
   convert kY.neg.add_const (Å (b+1))using 1;·funext n;simp only[xL,KC,fv];ring_nf
   ·simp[u3]
  exact fD.div_const (Å 2)
 exact gW.tsum_eq
lemma mr:Á (Ą (0:ℝ) 1)=1:=by have gH:=ey (a:=0) (b:=1) (by positivity) (by norm_num) (by norm_num);rw[ħ]at gH;norm_num at gH;exact(ENNReal.toReal_eq_one_iff _).mp gH
lemma ï:∀ᵐx∂Á,x∈Ą (0:ℝ) 1:=(DW ϝ).2 mr
lemma s0(x:ℝ):0≤Œ x:=by unfold Œ;exact ag (ţ (by linarith[fl x])) (ĳ (by norm_num:(1:ℝ)<2)).le
lemma gX(x:ℝ):Á.real (xI x)=Œ x:=by rw[ħ,Á,ϳ.measure_Iic bI];change(Ð (Œ x-0)).toReal=Œ x;rw[fv,Š (s0 x)]
lemma d0(b:ℝ):Á.real (í⁻¹' xI b)=Œ b:=by
 rcases AH b 0 with GQ|Ra|GP
 ·have yy:í⁻¹' xI b=∅:=by ext x;simp only[kv,oM,m3,AZ,í];exact WY (GQ.trans_le (d8 x⁻¹))
  rw[yy,measureReal_empty,aC GQ.le]
 ·subst b;have ni:=aj (b:=0) (by positivity) (by norm_num);have gn:Á (í⁻¹' xI 0∩Ą (0:ℝ) 1)=Á (í⁻¹' xI 0):=by simpa[d7]using(sn (s:=í⁻¹' xI 0) ï)
  rw[ħ,gn]at ni;rw[ħ,Œ,ύ (by norm_num:(0:ℝ)∈Ø 0 1)];simpa using ni
 ·by_cases lX:b<1
  ·have ni:=aj GP.le lX;have gn:Á (í⁻¹' xI b∩Ą (0:ℝ) 1)=Á (í⁻¹' xI b):=by simpa[d7]using(sn (s:=í⁻¹' xI b) ï)
   rw[ħ,gn]at ni;rw[ħ,Œ,ύ ⟨GP.le,lX.le⟩];exact ni
  ·have Nh:1≤b:=DR lX;have Lv:í⁻¹' xI b=AM:=by ext x;simp only[kv,oM,Oh,iff_true];exact(d9 x⁻¹).le.trans Nh
   rw[Lv,co Nh];exact probReal_univ
lemma lS:jX í Á=Á:=by apply q8;intro b;rw[c0 Ϧ kq];apply(ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp;change Á.real (í⁻¹' xI b)=Á.real (xI b);rw[d0,gX]
end A0
section
open scoped Interval
namespace A0
def đ(x:ℝ):ℝ:=1/(Å 2*(1+x))
def al(x:ℝ):ℝ≥0∞:=Ð (đ x)
def ŕ(x:ℝ):ℝ≥0∞:=(Ą (0:ℝ) 1).indicator al x
def Ĉ(x:ℝ):ℝ:=Å 2*(1+x)
def Ė(x:ℝ):ℝ≥0∞:=Ð (Ĉ x)
lemma kS:Ô đ:=by unfold đ;fun_prop
lemma dq:Ô ŕ:=by unfold ŕ al;exact kS.ennreal_ofReal.indicator ϝ
lemma eS:n3 Ĉ:=by unfold Ĉ;fun_prop
lemma aZ:Ô Ĉ:=eS.measurable
lemma bU:Ô Ė:=by exact aZ.ennreal_ofReal
lemma ϲ{x:ℝ}(hx:x∈Ø (0:ℝ) 1):Å 2≤Ĉ x∧Ĉ x≤2*Å 2:=by have kY:0<Å 2:=ĳ (by norm_num);unfold Ĉ;constructor<;>nlinarith[hx.1,hx.2]
lemma dd{x:ℝ}(hx:x∈Ą (0:ℝ) 1):0≤đ x:=by unfold đ;have kY:0<Å 2:=ĳ (by norm_num);have bh:0<Å 2*(1+x):=bf kY (by linarith[hx.1]);exact(one_div_nonneg.mpr bh.le)
lemma jN{a b:ℝ}(ha:0≤a)(ny:a≤b):∫x in a..b,đ x=(Å (1+b)-Å (1+a))/Å 2:=by
 unfold đ;have kY:Å 2≠0:=Ń (ĳ (by norm_num));calc∫x in a..b,1/(Å 2*(1+x))=(Å 2)⁻¹*∫x in a..b,(1+x)⁻¹:=by rw[←eP];apply Hb;intro x _;field_simp
 _=(Å 2)⁻¹*(Å (1+b)-Å (1+a)):=by
  rw[Hd,integral_inv_of_pos];·rw[xW (Ń (by linarith)) (Ń (by linarith))]
  ·linarith
  ·linarith
 _=(Å (1+b)-Å (1+a))/Å 2:=by field_simp
lemma f1{a b:ℝ}(ha:0≤a)(ny:a≤b):ĺ đ volume a b:=by
 apply O_ ny;intro x hx;apply O';unfold đ;have Bm:0<1+x:=by linarith[ha,hx.1]
 have kY:0<Å 2:=ĳ (by norm_num);have bh:Å 2*(1+x)≠0:=Ń (bf kY Bm);exact ur.div (ur.mul (ur.add continuousAt_id)) bh
lemma dr{a b:ℝ}(ha:0≤a)(ny:a≤b)(hb:b≤1):∫⁻x in Ą a b,al x∂volume=Ð ((Å (1+b)-Å (1+a))/Å 2):=by
 have hint:ť đ (Ą a b) volume:=(intervalIntegrable_iff_integrableOn_Ioc_of_le ny).mp (f1 ha ny);have rm:0≤ᵐ[volume.restrict (Ą a b)]đ:=by filter_upwards[ſ ϝ]with x hx;apply dd;exact⟨ha.trans_lt hx.1,hx.2.trans hb⟩
 unfold al;rw[←iU hint rm,←ŀ ny,jN ha ny]
lemma f_(x:ℝ):Á (xI x)=Ð (Œ x):=by rw[Á,ϳ.measure_Iic bI];change Ð (Œ x-0)=Ð (Œ x);simp
lemma Ĵ:Á=volume.withDensity ŕ:=by
 rw[show volume.withDensity ŕ=(volume.restrict (Ą (0:ℝ) 1)).withDensity al by exact Oo ϝ al];apply q8;intro x;rw[f_,ĥ _ kq,cK kq];rcases AH x 0 with hx|rfl|hx
 ·have gn:xI x∩Ą (0:ℝ) 1=∅:=by ext y;simp only[aN,oM,DT,m3,AZ];intro hy;linarith
  rw[gn,wy,DX,aC hx.le,qh]
 ·have gn:xI (0:ℝ)∩Ą (0:ℝ) 1=∅:=by ext y;simp only[aN,oM,DT,m3,AZ];intro hy;exact(WX hy.1) hy.2.1
  rw[gn,wy,DX,aC (fT 0),qh]
 ·by_cases rR:x<1
  ·have gn:xI x∩Ą (0:ℝ) 1=Ą 0 x:=by
    ext y;simp only[aN,oM,DT];constructor;·intro hy;exact⟨hy.2.1,hy.1⟩
    ·intro hy;exact⟨hy.2,hy.1,(hy.2.trans_lt rR).le⟩
   rw[gn,dr (a:=0) (b:=x) (by norm_num) hx.le rR.le];unfold Œ;rw[ύ ⟨hx.le,rR.le⟩];simp
  ·have Ln:1≤x:=DR rR;have gn:xI x∩Ą (0:ℝ) 1=Ą 0 1:=by
    ext y;simp only[aN,oM,DT];constructor;·exact fun hy↦hy.2
    ·intro hy;exact⟨hy.2.trans Ln,hy⟩
   rw[gn,dr (a:=0) (b:=1) (by norm_num) (by norm_num) (by norm_num),co Ln];norm_num
lemma aV{x:ℝ}(hx:x∈Ą (0:ℝ) 1):ŕ x=Ð (1/(Å 2*(1+x))):=by simp[ŕ,al,đ,hx]
lemma ek:ŕ*Ė=(Ą (0:ℝ) 1).indicator 1:=by
 funext x;by_cases hx:x∈Ą (0:ℝ) 1
 ·simp only[zO,ŕ,ñ hx,al,Ė];rw[←ϙ (dd hx)];have kD:đ x*Ĉ x=1:=by unfold đ Ĉ;have EG:1+x≠0:=Ń (by linarith[hx.1]);field_simp[EG]
  rw[kD];simp
 ·simp[ŕ,hx]
lemma Ϟ:Á.withDensity Ė=volume.restrict (Ą (0:ℝ) 1):=by
 calc Á.withDensity Ė=(volume.withDensity ŕ).withDensity Ė:=by rw[Ĵ]
 _=volume.withDensity (ŕ*Ė):=by exact(On volume dq bU).symm
 _=volume.withDensity ((Ą (0:ℝ) 1).indicator 1):=by rw[ek]
 _=volume.restrict (Ą (0:ℝ) 1):=by exact m4 ϝ
end A0
end
namespace A0
def Â:û ℕ→ℝ→ℝ|[],x=>x|q::qs,x=>Ã q (Â qs x)
def Ű:û ℕ→ℕ|[]=>0|[_]=>0|_::_::qs=>Ű qs+1
lemma fL(qs:û ℕ):Ű qs=qs.length/2:=by induction qs using y3 with|nil=>simp[Ű]|singleton q=>simp[Ű]|cons_cons q r qs ih=>simp only[Ű,dT,ih];omega
lemma fe(q:ℕ)(hq:0<q){x y:ℝ}(hx:0≤x)(hy:0≤y):|Ã q x-Ã q y|=|x-y|/(((q:ℝ)+x)*((q:ℝ)+y)):=by
 have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have Gh:0<(q:ℝ)+x:=Ζ mn hx;have Gf:0<(q:ℝ)+y:=Ζ mn hy;unfold Ã;rw[show 1/((q:ℝ)+x)-1/((q:ℝ)+y)=(y-x)/(((q:ℝ)+x)*((q:ℝ)+y))by field_simp;ring,lK,Ĳ,ű Gh,ű Gf,ku]
lemma İ(q:ℕ)(hq:0<q){x:ℝ}(hx:x∈Ø (0:ℝ) 1):Ã q x∈Ø (0:ℝ) 1:=by
 have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have sy:(1:ℝ)≤q:=by exact_mod_cast hq
 unfold Ã;constructor;·exact(oI.mpr (Ζ mn hx.1)).le
 ·apply(jr (Ζ mn hx.1)).2;exact sy.trans (cI hx.1)
lemma lu(q:ℕ)(hq:0<q){x y:ℝ}(hx:x∈Ø (0:ℝ) 1)(hy:y∈Ø (0:ℝ) 1):dist (Ã q x) (Ã q y)≤dist x y:=by
 rw[b8,b8,fe q hq hx.1 hy.1];have sy:(1:ℝ)≤q:=by exact_mod_cast hq
 have bh:1≤((q:ℝ)+x)*((q:ℝ)+y):=by nlinarith[hx.1,hy.1]
 exact F5 (ÿ _) bh
lemma iP(q r:ℕ)(hq:0<q)(hr:0<r){x y:ℝ}(hx:x∈Ø (0:ℝ) 1)(hy:y∈Ø (0:ℝ) 1):dist (Ã q (Ã r x)) (Ã q (Ã r y))≤(1/4:ℝ)*dist x y:=by
 have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have UO:(0:ℝ)<r:=by exact_mod_cast hr
 have PX:0<(q:ℝ)*((r:ℝ)+x)+1:=by nlinarith[hx.1]
 have Gu:0<(q:ℝ)*((r:ℝ)+y)+1:=by nlinarith[hy.1]
 rw[b8,b8];unfold Ã;rw[show 1/((q:ℝ)+1/((r:ℝ)+x))-1/((q:ℝ)+1/((r:ℝ)+y))=(x-y)/(((q:ℝ)*((r:ℝ)+x)+1)*((q:ℝ)*((r:ℝ)+y)+1))by have Gh:(r:ℝ)+x≠0:=Ń (by nlinarith[hx.1]);have Gf:(r:ℝ)+y≠0:=Ń (by nlinarith[hy.1]);field_simp;ring,lK,Ĳ,ű PX,ű Gu];have sy:(1:ℝ)≤q:=by exact_mod_cast hq
 have Gt:(1:ℝ)≤r:=by exact_mod_cast hr
 have bh:4≤((q:ℝ)*((r:ℝ)+x)+1)*((q:ℝ)*((r:ℝ)+y)+1):=by
  have UM:(1:ℝ)≤(r:ℝ)+x:=Gt.trans (cI hx.1);have UL:(1:ℝ)≤(r:ℝ)+y:=Gt.trans (cI hy.1);have ME:(2:ℝ)≤(q:ℝ)*((r:ℝ)+x)+1:=by have:=wt sy UM;linarith
  have MD:(2:ℝ)≤(q:ℝ)*((r:ℝ)+y)+1:=by have:=wt sy UL;linarith
  nlinarith[ß (gs.mpr ME) (gs.mpr MD)]
 have rm:0≤|x-y|:=ÿ _;calc|x-y|/(((q:ℝ)*((r:ℝ)+x)+1)*((q:ℝ)*((r:ℝ)+y)+1))≤|x-y|/4:=bg rm (by positivity) bh
 _=(1/4:ℝ)*|x-y|:=by ring
lemma a3{qs:û ℕ}(ö:∀q∈qs,0<q){x:ℝ}(hx:x∈Ø (0:ℝ) 1):Â qs x∈Ø (0:ℝ) 1:=by induction qs with|nil=>simpa[Â]using hx|cons q qs ih=>simp only[Â];apply İ q (ö q (by simp));apply ih;intro r hr;exact ö r (by simp[hr])
lemma mP{qs:û ℕ}(ö:∀q∈qs,0<q){x y:ℝ}(hx:x∈Ø (0:ℝ) 1)(hy:y∈Ø (0:ℝ) 1):dist (Â qs x) (Â qs y)≤(1/4:ℝ)^Ű qs*dist x y:=by
 induction qs using y3 generalizing x y with
 |nil=>simp[Â,Ű]
 |singleton q=>simpa[Â,Ű]using lu q (ö q (by simp)) hx hy
 |cons_cons q r qs ih=>
  have hq:0<q:=ö q (by simp);have hr:0<r:=ö r (by simp);have ai:∀s∈qs,0<s:=by intro s hs;exact ö s (by simp[hs])
  have Up:=a3 ai hx;have Ps:=a3 ai hy;calc dist (Â (q::r::qs) x) (Â (q::r::qs) y)≤(1/4:ℝ)*dist (Â qs x) (Â qs y):=by simpa only[Â]using iP q r hq hr Up Ps
  _≤(1/4:ℝ)*((1/4:ℝ)^Ű qs*dist x y):=È (ih ai hx hy) (by positivity)
  _=(1/4:ℝ)^Ű (q::r::qs)*dist x y:=by simp only[Ű,sh];ring
lemma iO{qs:û ℕ}(ö:∀q∈qs,0<q){x y:ℝ}(hx:x∈Ø (0:ℝ) 1)(hy:y∈Ø (0:ℝ) 1):dist (Â qs x) (Â qs y)≤(1/4:ℝ)^(qs.length/2)*dist x y:=by rw[←fL];exact mP ö hx hy
def Þ(qs:û ℕ):b0 ℝ:=Â qs '' Ø (0:ℝ) 1
lemma br{qs:û ℕ}(ö:∀q∈qs,0<q):Þ qs⊆Ø (0:ℝ) 1:=by rintro z⟨x,hx,rfl⟩;exact a3 ö hx
lemma eB{qs:û ℕ}(ö:∀q∈qs,0<q){u v:ℝ}(hu:u∈Þ qs)(hv:v∈Þ qs):dist u v≤(1/4:ℝ)^(qs.length/2):=by
 rcases hu with⟨x,hx,rfl⟩;rcases hv with⟨y,hy,rfl⟩;calc dist (Â qs x) (Â qs y)≤(1/4:ℝ)^(qs.length/2)*dist x y:=iO ö hx hy
 _≤(1/4:ℝ)^(qs.length/2)*1:=by
  apply È;·rw[b8];exact abs_sub_le_iff.mpr ⟨by linarith[hx.2,hy.1],by linarith[hy.2,hx.1]⟩
  ·positivity
 _=(1/4:ℝ)^(qs.length/2):=Ϝ _
def À:û ℕ→b0 ℝ|[]=>Ba (0:ℝ) 1|q::qs=>ð q∩í⁻¹' À qs
lemma Ó(qs:û ℕ):ü (À qs):=by induction qs with|nil=>exact uY|cons q qs ih=>exact ϝ.inter (ih.preimage Ϧ)
lemma Ň{qs:û ℕ}(ö:∀q∈qs,0<q):À qs⊆Þ qs:=by
 induction qs with
 |nil=>intro x hx;exact⟨x,⟨hx.1,hx.2.le⟩,by simp[Â]⟩
 |cons q qs ih=>
  intro x hx;have hq:0<q:=ö q (by simp);have ai:∀r∈qs,0<r:=by intro r hr;exact ö r (by simp[hr])
  obtain⟨y,hy,HB⟩:=ih ai hx.2;refine⟨y,hy,?_⟩;change Ã q (Â qs y)=x;rw[HB];exact bN hq hx.1
lemma mM{qs:û ℕ}(ö:∀q∈qs,0<q){x:ℝ}(hx:x∈Ä (0:ℝ) 1):Â qs x∈Ä (0:ℝ) 1:=by
 induction qs with
 |nil=>simpa[Â]using hx
 |cons q qs ih=>
  have hq:0<q:=ö q (by simp);have ai:∀r∈qs,0<r:=by intro r hr;exact ö r (by simp[hr])
  have hy:=ih ai;have mn:(0:ℝ)<q:=by exact_mod_cast hq
  have sy:(1:ℝ)≤q:=by exact_mod_cast hq
  change 0<1/((q:ℝ)+Â qs x)∧1/((q:ℝ)+Â qs x)<1;constructor;·exact oI.mpr (by linarith[hy.1])
  ·apply(div_lt_one (by linarith[hy.1])).2;linarith[hy.1,sy]
lemma ø{qs rs:û ℕ}(Ŵ:qs.length=rs.length)(BJ:∀q∈qs,0<q)(BE:∀r∈rs,0<r)(qp:qs≠rs):sp (À qs) (À rs):=by
 induction qs generalizing rs with
 |nil=>cases rs with|nil=>exact(qp rfl).elim|cons r rs=>simp at Ŵ
 |cons q qs ih=>
  cases rs with
  |nil=>simp at Ŵ
  |cons r rs=>
   simp only[dT,Xz]at Ŵ;by_cases UP:q=r
   ·subst r;have EP:qs≠rs:=by intro h;exact qp (by simp[h])
    have ai:=ih Ŵ (fun s hs↦BJ s (by simp[hs])) (fun s hs↦BE s (by simp[hs])) EP;rw[aO];intro x AS Ke;exact(aO.mp ai AS.2) Ke.2
   ·rw[aO];intro x AS Ke;have HV:=ū q (BJ q (by simp)) AS.1;have Vz:=(ó HV q (BJ q (by simp))).2 AS.1;have QV:=ū r (BE r (by simp)) Ke.1;have Vy:=(ó QV r (BE r (by simp))).2 Ke.1;have Ϗ:(q:ℤ)=(r:ℤ):=Vz.symm.trans Vy;exact UP (by exact_mod_cast Ϗ)
def bL(b:ℕ):b0 ℝ:=(Ą (0:ℝ) 1∩⋃k:ϛ b,(í^[k.1])⁻¹'({0}:b0 ℝ))∪{1}
lemma cw(k:ℕ):jX (í^[k]) Á=Á:=by induction k with|zero=>simp|succ k ih=>rw[XA];rw[←Measure.map_map (Ϧ.iterate k) Ϧ,lS,ih]
lemma du(k:ℕ):Á ((í^[k])⁻¹'({0}:b0 ℝ))=0:=by have h:=bi (fun μ:ϑ ℝ=>μ ({0}:b0 ℝ)) (cw k);change(jX (í^[k]) Á) ({0}:b0 ℝ)=Á ({0}:b0 ℝ)at h;rw[c0 (Ϧ.iterate k) (measurableSet_singleton 0),aB]at h;exact h
lemma f9(b:ℕ):Á (bL b)=0:=by
 apply pB;·apply ċ ϧ;exact Oq fun k=>du k.1
 ·exact aB 1
end A0
def xG(α:ℝ):ℕ→ℝ|0=>0|(j+1)=>(Ö α j:ℝ)/(Ö α (j+1):ℝ)
def dj(α:ℝ):ℕ→û ℕ|0=>[]|(j+1)=>ç α j::dj α j
lemma tA(α:ℝ)(j:ℕ):(dj α j).length=j:=by induction j with|zero=>rfl|succ j ih=>simp[dj,ih]
lemma wS{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):∀q∈dj α j,0<q:=by
 induction j with
 |zero=>simp[dj]
 |succ j ih=>
  intro q hq;simp only[dj,gO]at hq;rcases hq with h|h;·exact h▸aA Ľ ć j
  ·exact ih q h
lemma r7{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α):∀j:ℕ,0<Ö α j∧0<Ö α (j+1):=by intro j;induction j with|zero=>refine⟨by norm_num[Ö],?_⟩;have h:Ö α 1=ç α 0:=rfl;rw[h];exact aA Ľ ć 0|succ j ih=>refine⟨ih.2,?_⟩;have h:Ö α (j+1+1)=ç α (j+1)*Ö α (j+1)+Ö α j:=rfl;rw[h];exact ý ih.1 (Hh _ _)
lemma nS{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):0<Ö α j:=(r7 Ľ ć j).1
lemma AE{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):xG α (j+1)=A0.Ã (ç α j) (xG α j):=by
 cases j with
 |zero=>have h0:Ö α 0=1:=rfl;have h1:Ö α 1=ç α 0:=rfl;simp[xG,A0.Ã,h0,h1]
 |succ j=>
  have h:Ö α (j+1+1)=ç α (j+1)*Ö α (j+1)+Ö α j:=rfl;have hA:(0:ℝ)<(Ö α (j+1):ℝ):=by exact_mod_cast nS Ľ ć (j+1)
  have hC:(0:ℝ)<(Ö α (j+1+1):ℝ):=by exact_mod_cast nS Ľ ć (j+1+1)
  rw[h]at hC;push_cast at hC;simp only[xG,A0.Ã,h,bj,Nat.cast_mul];have th:(ç α (j+1):ℝ)+(Ö α j:ℝ)/(Ö α (j+1):ℝ)=((ç α (j+1):ℝ)*(Ö α (j+1):ℝ)+(Ö α j:ℝ))/(Ö α (j+1):ℝ):=by field_simp
  rw[th,F4]
lemma mV{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):xG α j=A0.Â (dj α j) 0:=by induction j with|zero=>simp[xG,dj,A0.Â]|succ j ih=>rw[AE Ľ ć j,ih];simp[dj,A0.Â]
lemma gY(u:û ℕ)(q:ℕ)(x:ℝ):A0.Â (u++[q]) x=A0.Â u (A0.Ã q x):=by induction u with|nil=>simp[A0.Â]|cons p u ih=>simp[A0.Â,ih]
lemma lr{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):A0.Â (dj α j).reverse (Ï α j)=α:=by
 induction j with
 |zero=>simp[dj,A0.Â]
 |succ j ih=>
  have Ŏ:A0.Ã (ç α j) (Ï α (j+1))=Ï α j:=by have h:=fq Ľ ć j;rw[A0.Ã,←h,ko,lJ]
  have HR:(dj α (j+1)).reverse=(dj α j).reverse++[ç α j]:=by simp[dj]
  rw[HR,gY,Ŏ,ih]
lemma jL{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):α∈A0.Þ (dj α j).reverse:=by refine⟨Ï α j,?_,lr Ľ ć j⟩;have h:=Ş Ľ ć j;exact⟨h.1.le,h.2.le⟩
lemma my(P:ℝ→Prop):volume {α:ℝ|α∈Ä (0:ℝ) 1∧P α}≠⊤:=by refine ϖ ?_ (Ĕ (fun x hx=>hx.1));simp[Ι]
def aT(t δ:ℝ)(n:ℕ):b0 (û ℕ):={w|w.length=n∧(∀q∈w,0<q)∧|A0.Â w.reverse 0-t|<δ}
lemma nM{t δ:ℝ}{n:ℕ}{w:û ℕ}(hw:w∈aT t δ n):A0.À w.reverse⊆Ø (t-δ-(1/4:ℝ)^(n/2)) (t+δ+(1/4:ℝ)^(n/2)):=by
 obtain⟨Ŵ,ö,L6⟩:=hw;have xc:∀q∈w.reverse,0<q:=fun q hq=>ö q (j2.mp hq);intro x hx;have Ur:x∈A0.Þ w.reverse:=A0.Ň xc hx;have Vx:A0.Â w.reverse 0∈A0.Þ w.reverse:=⟨0,by norm_num,rfl⟩;have xk:=A0.eB xc Ur Vx;rw[b8]at xk;have Mh:w.reverse.length=n:=by rw[lG];exact Ŵ
 rw[Mh]at xk;obtain⟨h1,h2⟩:=gv.mp xk;obtain⟨h3,h4⟩:=abs_lt.mp L6;exact⟨by linarith,by linarith⟩
def uI:û ℕ→ℤ×ℤ×ℤ×ℤ|[]=>(1,0,0,1)|q::w=>((uI w).2.2.1,(uI w).2.2.2,(q:ℤ)*(uI w).2.2.1+(uI w).1,(q:ℤ)*(uI w).2.2.2+(uI w).2.1)
def qA(w:û ℕ):ℤ:=(uI w).1
def qB(w:û ℕ):ℤ:=(uI w).2.1
def qC(w:û ℕ):ℤ:=(uI w).2.2.1
def qD(w:û ℕ):ℤ:=(uI w).2.2.2
@[simp]lemma Hp:qA []=1:=rfl
@[simp]lemma Ho:qB []=0:=rfl
@[simp]lemma Hm:qC []=0:=rfl
@[simp]lemma Hl:qD []=1:=rfl
@[simp]lemma pE(q:ℕ)(w:û ℕ):qA (q::w)=qC w:=rfl
@[simp]lemma kN(q:ℕ)(w:û ℕ):qB (q::w)=qD w:=rfl
@[simp]lemma kM(q:ℕ)(w:û ℕ):qC (q::w)=(q:ℤ)*qC w+qA w:=rfl
@[simp]lemma ia(q:ℕ)(w:û ℕ):qD (q::w)=(q:ℤ)*qD w+qB w:=rfl
lemma Ϫ{w:û ℕ}(ö:∀q∈w,0<q):0≤qA w∧0≤qB w∧0≤qC w∧0<qD w∧qB w≤qD w:=by
 induction w with
 |nil=>norm_num
 |cons q w ih=>
  have hq:0<q:=ö q (by simp);have ai:∀p∈w,0<p:=fun p hp=>ö p (by simp[hp]);obtain⟨hA,hB,hC,hD,St⟩:=ih ai;have uK:(1:ℤ)≤(q:ℤ):=by exact_mod_cast hq
  refine⟨by simpa using hC,by simpa using hD.le,?_,?_,?_⟩<;>simp only[kN,kM,ia]<;>nlinarith
lemma wT(w:û ℕ):qA w*qD w-qB w*qC w=(-1)^w.length:=by induction w with|nil=>norm_num|cons q w ih=>simp only[pE,kN,kM,ia,dT,sh];rw[←ih];ring
lemma om(w:û ℕ)(q:ℕ):qA (w++[q])=qB w∧qB (w++[q])=qA w+(q:ℤ)*qB w∧qC (w++[q])=qD w∧qD (w++[q])=qC w+(q:ℤ)*qD w:=by
 induction w with
 |nil=>refine⟨by simp,by simp,by simp,by simp⟩
 |cons p u ih=>
  obtain⟨h1,h2,h3,h4⟩:=ih;rw[tr];refine⟨?_,?_,?_,?_⟩;·rw[pE,kN,h3]
  ·rw[kN,pE,kN,h4]
  ·rw[kM,ia,h3,h1]
  ·rw[ia,kM,ia,h4,h2];ring
lemma vH(w:û ℕ):qA w.reverse=qA w∧qB w.reverse=qC w∧qC w.reverse=qB w∧qD w.reverse=qD w:=by
 induction w with
 |nil=>simp
 |cons q u ih=>
  obtain⟨h1,h2,h3,h4⟩:=ih;obtain⟨g1,g2,g3,g4⟩:=om u.reverse q;rw[List.reverse_cons];refine⟨?_,?_,?_,?_⟩;·rw[g1,h2,pE]
  ·rw[g2,h1,h2,kM];ring
  ·rw[g3,h4,kN]
  ·rw[g4,h3,h4,ia];ring
lemma a4{w:û ℕ}(ö:∀q∈w,0<q){x:ℝ}(hx:0≤x):A0.Â w x=((qA w:ℝ)*x+(qB w:ℝ))/((qC w:ℝ)*x+(qD w:ℝ)):=by
 induction w with
 |nil=>simp[A0.Â]
 |cons q w ih=>
  have hq:0<q:=ö q (by simp);have ai:∀p∈w,0<p:=fun p hp=>ö p (by simp[hp]);obtain⟨hA,hB,hC,hD,_⟩:=Ϫ ai;have DI:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
  have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
  have bh:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith
  have Ŏ:A0.Â (q::w) x=A0.Ã q (A0.Â w x):=rfl;rw[Ŏ,A0.Ã,ih ai];have os:((q:ℝ)+((qA w:ℝ)*x+(qB w:ℝ))/((qC w:ℝ)*x+(qD w:ℝ)))=(((q:ℝ)*(qC w:ℝ)+(qA w:ℝ))*x+((q:ℝ)*(qD w:ℝ)+(qB w:ℝ)))/((qC w:ℝ)*x+(qD w:ℝ)):=by field_simp;ring
  rw[os,F4,pE,kN,kM,ia];push_cast;ring
lemma Ϭ{w:û ℕ}(ö:∀q∈w,0<q){x y:ℝ}(hx:0≤x)(hy:0≤y):|A0.Â w x-A0.Â w y|=|x-y|/(((qC w:ℝ)*x+(qD w:ℝ))*((qC w:ℝ)*y+(qD w:ℝ))):=by
 obtain⟨hA,hB,hC,hD,_⟩:=Ϫ ö;have DI:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have Iz:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith
 have Tv:(0:ℝ)<(qC w:ℝ)*y+(qD w:ℝ):=by nlinarith
 rw[a4 ö hx,a4 ö hy];have qT:((qA w:ℝ)*x+(qB w:ℝ))/((qC w:ℝ)*x+(qD w:ℝ))-((qA w:ℝ)*y+(qB w:ℝ))/((qC w:ℝ)*y+(qD w:ℝ))=((qA w:ℝ)*(qD w:ℝ)-(qB w:ℝ)*(qC w:ℝ))*(x-y)/(((qC w:ℝ)*x+(qD w:ℝ))*((qC w:ℝ)*y+(qD w:ℝ))):=by field_simp;ring
 have CQ:|((qA w:ℝ)*(qD w:ℝ)-(qB w:ℝ)*(qC w:ℝ))|=1:=by
  have h:=wT w;have Ϗ:((qA w:ℝ)*(qD w:ℝ)-(qB w:ℝ)*(qC w:ℝ))=((((-1:ℤ))^w.length:ℤ):ℝ):=by rw[←h];push_cast;ring
  rw[Ϗ];push_cast;simp[nt]
 rw[qT,lK,Ĳ,ű (bf Iz Tv),CQ,ŵ]
lemma dP{w:û ℕ}(ö:∀q∈w,0<q):u9 (A0.Â w) (Ø (0:ℝ) 1):=by induction w with|nil=>exact continuousOn_id (s:=Ø (0:ℝ) 1)|cons q w ih=>have hq:0<q:=ö q (by simp);have ai:∀p∈w,0<p:=fun p hp=>ö p (by simp[hp]);have qq:MapsTo (A0.Â w) (Ø (0:ℝ) 1) (Ø (0:ℝ) 1):=fun x hx=>A0.a3 ai hx;exact(A0.iQ q hq).comp (ih ai) qq
lemma fC{w:û ℕ}(ö:∀q∈w,0<q):A0.Â w '' Ä (0:ℝ) 1⊆A0.À w:=by induction w with|nil=>rintro z⟨y,hy,rfl⟩;exact⟨hy.1.le,hy.2⟩|cons q w ih=>have hq:0<q:=ö q (by simp);have ai:∀p∈w,0<p:=fun p hp=>ö p (by simp[hp]);rintro z⟨y,hy,rfl⟩;have SU:A0.Â w y∈Ä (0:ℝ) 1:=A0.mM ai hy;have NO:A0.Â w y∈Ba (0:ℝ) 1:=⟨SU.1.le,SU.2⟩;refine⟨A0.ě NO q hq,?_⟩;show A0.í (A0.Ã q (A0.Â w y))∈A0.À w;rw[A0.bM NO q hq];exact ih ai ⟨y,hy,rfl⟩
lemma dK{v:û ℕ}(ö:∀q∈v,0<q):Ð |A0.Â v (1/4)-A0.Â v (3/4)|≤volume (A0.À v):=by
 have CU:SR (A0.Â v '' Ä (0:ℝ) 1):=isPreconnected_Ioo.image _ ((dP ö).mono ŋ);have WT:A0.Â v (1/4)∈A0.Â v '' Ä (0:ℝ) 1:=⟨1/4,by norm_num,rfl⟩;have WL:A0.Â v (3/4)∈A0.Â v '' Ä (0:ℝ) 1:=⟨3/4,by norm_num,rfl⟩;have a':eU (A0.Â v (1/4)) (A0.Â v (3/4))⊆A0.Â v '' Ä (0:ℝ) 1:=CU.ordConnected.uIcc_subset WT WL;calc Ð |A0.Â v (1/4)-A0.Â v (3/4)|=volume (eU (A0.Â v (1/4)) (A0.Â v (3/4))):=by rw[Real.volume_interval,ku]
 _≤volume (A0.Â v '' Ä (0:ℝ) 1):=Ĕ a'
 _≤volume (A0.À v):=Ĕ (fC ö)
lemma iG{w:û ℕ}(ö:∀q∈w,0<q):volume (A0.Þ w)≤Ð (2/((qD w:ℝ)*(qD w:ℝ))):=by
 obtain⟨hA,hB,hC,hD,St⟩:=Ϫ ö;have DI:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have a':A0.Þ w⊆Ø (A0.Â w 0-1/((qD w:ℝ)*(qD w:ℝ))) (A0.Â w 0+1/((qD w:ℝ)*(qD w:ℝ))):=by
  rintro z⟨x,hx,rfl⟩;have hd:=Ϭ ö hx.1 (fT (0:ℝ));rw[fv,æ hx.1]at hd;have MW:((qC w:ℝ)*x+(qD w:ℝ))*((qC w:ℝ)*0+(qD w:ℝ))=((qC w:ℝ)*x+(qD w:ℝ))*(qD w:ℝ):=by ring
  rw[MW]at hd;have qV:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith[ß DI hx.1]
  have BQ:(0:ℝ)<((qC w:ℝ)*x+(qD w:ℝ))*(qD w:ℝ):=bf qV ux;have k6:x/(((qC w:ℝ)*x+(qD w:ℝ))*(qD w:ℝ))≤1/((qD w:ℝ)*(qD w:ℝ)):=by rw[kr BQ (by positivity)];nlinarith[ß (ß DI hx.1) ux.le,ß (ß ux.le ux.le) (gs.mpr hx.2)]
  have p7:|A0.Â w x-A0.Â w 0|≤1/((qD w:ℝ)*(qD w:ℝ)):=by rw[hd];exact k6
  obtain⟨u1,u2⟩:=gv.mp p7;exact⟨by linarith,by linarith⟩
 calc volume (A0.Þ w)≤volume (Ø (A0.Â w 0-1/((qD w:ℝ)*(qD w:ℝ))) (A0.Â w 0+1/((qD w:ℝ)*(qD w:ℝ)))):=Ĕ a'
 _=Ð (2/((qD w:ℝ)*(qD w:ℝ))):=by rw[pz];congr 1;ring
lemma cC{w:û ℕ}(ö:∀q∈w,0<q):volume (A0.Þ w)≤16*volume (A0.À w.reverse):=by
 have xc:∀q∈w.reverse,0<q:=fun q hq=>ö q (j2.mp hq);obtain⟨hA,hB,hC,hD,St⟩:=Ϫ ö;obtain⟨r1,r2,r3,r4⟩:=vH w;have Xr:(0:ℝ)≤(qB w:ℝ):=by exact_mod_cast hB
 have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have WE:(qB w:ℝ)≤(qD w:ℝ):=by exact_mod_cast St
 have eg:|A0.Â w.reverse (1/4)-A0.Â w.reverse (3/4)|=(1/2)/(((qB w:ℝ)*(1/4)+(qD w:ℝ))*((qB w:ℝ)*(3/4)+(qD w:ℝ))):=by rw[Ϭ xc (by norm_num) (by norm_num),r3,r4];norm_num
 have zA:(0:ℝ)<((qB w:ℝ)*(1/4)+(qD w:ℝ))*((qB w:ℝ)*(3/4)+(qD w:ℝ)):=by nlinarith
 have qT:2/((qD w:ℝ)*(qD w:ℝ))≤16*|A0.Â w.reverse (1/4)-A0.Â w.reverse (3/4)|:=by rw[eg,show(16:ℝ)*((1/2)/(((qB w:ℝ)*(1/4)+(qD w:ℝ))*((qB w:ℝ)*(3/4)+(qD w:ℝ))))=8/(((qB w:ℝ)*(1/4)+(qD w:ℝ))*((qB w:ℝ)*(3/4)+(qD w:ℝ)))from by ring,kr (by positivity) zA];nlinarith[bB ((qD w:ℝ)-(qB w:ℝ))]
 calc volume (A0.Þ w)≤Ð (2/((qD w:ℝ)*(qD w:ℝ))):=iG ö
 _≤Ð (16*|A0.Â w.reverse (1/4)-A0.Â w.reverse (3/4)|):=ż qT
 _=16*Ð |A0.Â w.reverse (1/4)-A0.Â w.reverse (3/4)|:=by rw[ϙ (by norm_num)];norm_num
 _≤16*volume (A0.À w.reverse):=wu (dK xc) 16
lemma g7:∃C c:ℝ,0<C∧0<c∧∀(t:ℝ)(k:ℕ)(δ:ℝ),0<δ→(volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(Ö α k:ℝ)-t*(Ö α (k+1):ℝ)|<δ*(Ö α (k+1):ℝ)}).toReal≤C*(δ+Real.exp (-c*((k:ℝ)+1))):=by
 refine⟨64,Å 2,by norm_num,ĳ (by norm_num),?_⟩;intro t k δ mj;have TP:(aT t δ (k+1)).Countable:=F7 _;have Jg:volume {x:ℝ|¬Õ x}=0:=by
  have rT:{x:ℝ|¬Õ x}=eX ((↑):ℚ→ℝ):=by ext x;simp[Õ]
  rw[rT];exact(ϊ _).measure_zero _
 have tT:{α:ℝ|α∈Ä (0:ℝ) 1∧|(Ö α k:ℝ)-t*(Ö α (k+1):ℝ)|<δ*(Ö α (k+1):ℝ)}⊆(⋃w∈aT t δ (k+1),A0.Þ w)∪{x:ℝ|¬Õ x}:=by
  rintro α⟨Ľ,Mq⟩;by_cases ć:Õ α
  ·left;have hQ:(0:ℝ)<(Ö α (k+1):ℝ):=by exact_mod_cast nS Ľ ć (k+1)
   have hY:|xG α (k+1)-t|<δ:=by
    have VT:xG α (k+1)=(Ö α k:ℝ)/(Ö α (k+1):ℝ):=rfl;have os:(Ö α k:ℝ)/(Ö α (k+1):ℝ)-t=((Ö α k:ℝ)-t*(Ö α (k+1):ℝ))/(Ö α (k+1):ℝ):=by field_simp
    rw[VT,os,lK,ű hQ,AK hQ];exact Mq
   refine Hf (show(dj α (k+1)).reverse∈aT t δ (k+1)from ?_) (jL Ľ ć (k+1));refine⟨by rw[lG,tA],?_,?_⟩;·intro q hq;exact wS Ľ ć (k+1) q (j2.mp hq)
   ·rw[List.reverse_reverse,←mV Ľ ć];exact hY
  ·right;exact ć
 have lk:volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(Ö α k:ℝ)-t*(Ö α (k+1):ℝ)|<δ*(Ö α (k+1):ℝ)}≤∑' w:aT t δ (k+1),volume (A0.Þ (w:û ℕ)):=by
  calc volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(Ö α k:ℝ)-t*(Ö α (k+1):ℝ)|<δ*(Ö α (k+1):ℝ)}≤volume ((⋃w∈aT t δ (k+1),A0.Þ w)∪{x:ℝ|¬Õ x}):=Ĕ tT
  _≤volume (⋃w∈aT t δ (k+1),A0.Þ w)+volume {x:ℝ|¬Õ x}:=eE _ _
  _=volume (⋃w∈aT t δ (k+1),A0.Þ w):=by rw[Jg,kt]
  _≤∑' w:aT t δ (k+1),volume (A0.Þ (w:û ℕ)):=by exact measure_biUnion_le _ TP _
 have HP:∑' w:aT t δ (k+1),volume (A0.Þ (w:û ℕ))≤∑' w:aT t δ (k+1),16*volume (A0.À (w:û ℕ).reverse):=ENNReal.tsum_le_tsum (fun w=>cC w.2.2.1);have nl:(aT t δ (k+1)).PairwiseDisjoint (fun w:û ℕ=>A0.À w.reverse):=by
  intro w1 h1 w2 h2 qp;refine A0.ø ?_ ?_ ?_ ?_;·rw[lG,lG,h1.1,h2.1]
  ·intro q hq;exact h1.2.1 q (j2.mp hq)
  ·intro q hq;exact h2.2.1 q (j2.mp hq)
  ·intro h;exact qp (by simpa using bi xY h)
 have HO:∑' w:aT t δ (k+1),16*volume (A0.À (w:û ℕ).reverse)=16*volume (⋃w∈aT t δ (k+1),A0.À (xY w)):=by rw[ENNReal.tsum_mul_left];congr 1;exact(measure_biUnion TP nl (fun w _=>A0.Ó _)).symm
 have w5:(⋃w∈aT t δ (k+1),A0.À (xY w))⊆Ø (t-δ-(1/4:ℝ)^((k+1)/2)) (t+δ+(1/4:ℝ)^((k+1)/2)):=by refine k2 ?_;intro w hw;exact nM hw
 have JA:volume (Ø (t-δ-(1/4:ℝ)^((k+1)/2)) (t+δ+(1/4:ℝ)^((k+1)/2)))=Ð (2*δ+2*(1/4:ℝ)^((k+1)/2)):=by rw[pz];congr 1;ring
 have yC:volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(Ö α k:ℝ)-t*(Ö α (k+1):ℝ)|<δ*(Ö α (k+1):ℝ)}≤16*Ð (2*δ+2*(1/4:ℝ)^((k+1)/2)):=by refine lk.trans (HP.trans ?_);rw[HO,←JA];exact wu (Ĕ w5) 16
 have zf:(volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(Ö α k:ℝ)-t*(Ö α (k+1):ℝ)|<δ*(Ö α (k+1):ℝ)}).toReal≤16*(2*δ+2*(1/4:ℝ)^((k+1)/2)):=by
  have qp:(16:ℝ≥0∞)*Ð (2*δ+2*(1/4:ℝ)^((k+1)/2))≠⊤:=by simp[ENNReal.mul_eq_top]
  have:=κ qp yC;rwa[ENNReal.toReal_mul,Š (by positivity),ENNReal.toReal_ofNat]at this
 have rU:Real.exp (-Å 2*((k:ℝ)+1))=(1/2:ℝ)^(k+1):=by rw[←Ų (1/2:ℝ) (k+1),de (by norm_num)];congr 1;rw[ko,KE];push_cast;ring
 have Vf:k≤2*((k+1)/2):=by omega
 have BP:(1/4:ℝ)^((k+1)/2)=(1/2:ℝ)^(2*((k+1)/2)):=by rw[WW];norm_num
 have dL:(1/2:ℝ)^(2*((k+1)/2))≤(1/2:ℝ)^k:=by exact l3 (by norm_num) (by norm_num) Vf
 have zr:(1/2:ℝ)^(k+1)=(1/2:ℝ)^k*(1/2):=by rw[sh]
 rw[rU,zr];rw[BP]at zf;linarith[zf,dL,mj]
lemma bu:∃C c:ℝ,0<c∧∀r s:ℤ,(r,s)≠(0,0)→∀j:ℕ,1≤j→∀η:ℝ,0<η→η<1/2→(MeasureTheory.volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(s:ℝ)*Ö α j-(r:ℝ)*Ö α (j-1)|<η*Ö α j}).toReal≤C*(η+Real.exp (-c*j)):=by
 obtain⟨C,c,hC,hc,fD⟩:=g7;refine⟨C,c,hc,?_⟩;intro r s UN j hj η Ub z4;obtain⟨k,rfl⟩:∃k,j=k+1:=⟨j-1,by omega⟩;simp only[Nat.add_sub_cancel];have Ϗ:((k+1:ℕ):ℝ)=(k:ℝ)+1:=by push_cast;ring
 by_cases hr:r=0
 ·subst hr;have hs:s≠0:=by intro h;exact UN (by simp[h])
  have yy:{α:ℝ|α∈Ä (0:ℝ) 1∧|(s:ℝ)*Ö α (k+1)-((0:ℤ):ℝ)*Ö α k|<η*Ö α (k+1)}=∅:=by
   rw[Set.eq_empty_iff_forall_notMem];rintro α⟨-,h⟩;rw[n2,zero_mul,fv,Ĳ,æ (by positivity:(0:ℝ)≤(Ö α (k+1):ℝ))]at h;have S':(1:ℝ)≤|(s:ℝ)|:=by
    have:(1:ℤ)≤|s|:=J8 (by omega);calc(1:ℝ)=((1:ℤ):ℝ):=by norm_num
    _≤((|s|:ℤ):ℝ):=by exact_mod_cast this
    _=|(s:ℝ)|:=by push_cast;ring
   have hQ:(0:ℝ)≤(Ö α (k+1):ℝ):=by positivity
   nlinarith
  rw[yy];simp only[iV,x3];positivity
 ·have UO:((r:ℝ))≠0:=oF.mpr hr;have V3:(1:ℝ)≤|(r:ℝ)|:=by
   have:(1:ℤ)≤|r|:=J8 (by omega);calc(1:ℝ)=((1:ℤ):ℝ):=by norm_num
   _≤((|r|:ℤ):ℝ):=by exact_mod_cast this
   _=|(r:ℝ)|:=by push_cast;ring
  have a':{α:ℝ|α∈Ä (0:ℝ) 1∧|(s:ℝ)*Ö α (k+1)-(r:ℝ)*Ö α k|<η*Ö α (k+1)}⊆{α:ℝ|α∈Ä (0:ℝ) 1∧|(Ö α k:ℝ)-((s:ℝ)/(r:ℝ))*(Ö α (k+1):ℝ)|<η*(Ö α (k+1):ℝ)}:=by
   rintro α⟨Ľ,h⟩;refine⟨Ľ,?_⟩;set Q:ℝ:=(Ö α (k+1):ℝ)with zD;set P:ℝ:=(Ö α k:ℝ)with ob;have hQ:(0:ℝ)≤Q:=by rw[zD];positivity
   have f7:(s:ℝ)*Q-(r:ℝ)*P=-((r:ℝ)*(P-((s:ℝ)/(r:ℝ))*Q)):=by field_simp;ring
   rw[f7,fV,Ĳ]at h;have hX:(0:ℝ)≤|P-((s:ℝ)/(r:ℝ))*Q|:=ÿ _;nlinarith
  calc(volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(s:ℝ)*Ö α (k+1)-(r:ℝ)*Ö α k|<η*Ö α (k+1)}).toReal≤(volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(Ö α k:ℝ)-((s:ℝ)/(r:ℝ))*(Ö α (k+1):ℝ)|<η*(Ö α (k+1):ℝ)}).toReal:=κ (my _) (Ĕ a')
  _≤C*(η+Real.exp (-c*((k:ℝ)+1))):=fD _ _ _ Ub
  _=C*(η+Real.exp (-c*((k+1:ℕ):ℝ))):=by rw[Ϗ]
namespace A0
def aU(x:ℝ):ℕ:=(bz x).toNat
lemma dc{x:ℝ}(hx:x∈Ą (0:ℝ) 1):0<bz x:=by
 have w0:(1:ℝ)≤x⁻¹:=by rw[yV (by positivity) hx.1];simpa only[W2]using hx.2
 have yv:(1:ℤ)≤⌊x⁻¹⌋:=jv.mpr (by simpa using w0);simpa only[bz]using ý (by norm_num:(0:ℤ)<1) yv
lemma dv{x:ℝ}(hx:x∈Ą (0:ℝ) 1):(aU x:ℤ)=bz x:=by unfold aU;exact Κ (dc hx).le
lemma iw{x:ℝ}(hx:x∈Ą (0:ℝ) 1):0<aU x:=by rw[←Int.ofNat_lt];simpa only[Int.ofNat_zero,dv hx]using dc hx
end A0
section
open scoped symmDiff
namespace A0
def Ü(n:ℕ)(x:ℝ):ℝ:=(í^[n]) x
def bO(n:ℕ)(x:ℝ):ℕ:=aU (Ü n x)
lemma bx(x:ℝ):Ü 0 x=x:=by simp[Ü]
lemma od(n:ℕ)(x:ℝ):Ü (n+1) x=í (Ü n x):=by simp[Ü,ı]
lemma gK(n:ℕ)(x:ℝ):Ü (n+1) x∈Ba (0:ℝ) 1:=by rw[od];exact⟨d8 _,d9 _⟩
lemma Γ(n:ℕ):Ô (Ü n):=by exact Ϧ.iterate n
lemma eh{b k:ℕ}{x:ℝ}(hx:x∈Ą (0:ℝ) 1)(Kn:x∉bL b)(hk:k<b):Ü k x∈Ą (0:ℝ) 1:=by
 have qp:Ü k x≠0:=by intro eN;apply Kn;left;refine⟨hx,mZ.2 ⟨⟨k,hk⟩,?_⟩⟩;simpa only[kv,j0,Ü]using eN
 cases k with|zero=>simpa[Ü]using hx|succ k=>have v6:=gK k x;exact⟨ϋ v6.1 (Ne.symm qp),v6.2.le⟩
end A0
end
namespace A0
def Ê(q:ℕ)(y:ℝ):ℝ:=(1+y)/(((q:ℝ)+y)*((q:ℝ)+y+1))
lemma kT(q:ℕ):Ô (Ê q):=by unfold Ê;fun_prop
lemma ϻ(q:ℕ):Ô fun y=>Ð (Ê q y):=(kT q).ennreal_ofReal
lemma ň{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ø (0:ℝ) 1):0<Ê q y:=by
 have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have qT:0<1+y:=by linarith[hy.1]
 have Fq:0<(q:ℝ)+y:=by linarith[hy.1]
 have Fp:0<(q:ℝ)+y+1:=by linarith
 unfold Ê;exact W4 qT (bf Fq Fp)
lemma fM(n:ℕ){y:ℝ}(hy:0≤y):Ê (n+1) y=(1+y)*(1/((n:ℝ)+1+y)-1/((n:ℝ)+2+y)):=by
 have z1:(n:ℝ)+1+y≠0:=by positivity
 have EA:(n:ℝ)+2+y≠0:=by positivity
 unfold Ê;norm_num only[bj,cl];field_simp;ring
lemma ϐ(y:ℝ)(hy:y∈Ø (0:ℝ) 1):HasSum (fun n:ℕ=>Ê (n+1) y) 1:=by
 have is:HasSum (fun n:ℕ=>1/((n:ℝ)+1+y)-1/((n:ℝ)+2+y)) (1/(1+y)):=by
  rw[u0]
  ·have ai:ê (fun n:ℕ=>1/((n:ℝ)+1+y)) Ę (nhds 0):=by
    have bh:ê (fun n:ℕ=>(n:ℝ)+1+y) Ę Ę:=by simpa only[A_]using(wQ _ (1+y) Ě)
    simpa only[ko,l8]using tendsto_inv_atTop_zero.comp bh
   have PL:(fun N:ℕ=>∑n∈Æ N,(1/((n:ℝ)+1+y)-1/((n:ℝ)+2+y)))=fun N:ℕ=>1/(1+y)-1/((N:ℝ)+1+y):=by
    funext N;calc(∑n∈Æ N,(1/((n:ℝ)+1+y)-1/((n:ℝ)+2+y)))=∑n∈Æ N,(1/((n:ℝ)+1+y)-1/(((n+1:ℕ):ℝ)+1+y)):=by apply â rfl;intro n Xt;congr 2;norm_num[bj];ring
    _=1/(((0:ℕ):ℝ)+1+y)-1/((N:ℝ)+1+y):=oO (fun n:ℕ=>1/((n:ℝ)+1+y)) N
    _=1/(1+y)-1/((N:ℝ)+1+y):=by norm_num
   rw[PL];simpa only[fv]using(ff.sub ai:ê (fun N:ℕ=>1/(1+y)-1/((N:ℝ)+1+y)) Ę (nhds (1/(1+y)-0)))
  ·intro n;have E4:(0:ℝ)≤n:=Ħ n;have z1:0<(n:ℝ)+1+y:=by linarith[hy.1]
   have k6:(n:ℝ)+1+y≤(n:ℝ)+2+y:=by linarith
   exact gs.mpr (ϒ z1 k6)
 have EX:=is.mul_left (1+y);convert! EX using 1;·funext n;exact fM n hy.1
 ·have sW:1+y≠0:=by linarith[hy.1]
  field_simp
def î(f:ℝ→ℝ)(y:ℝ):ℝ:=∑' n:ℕ,Ê (n+1) y*f (Ã (n+1) y)
def bQ(q:ℕ)(y:ℝ):ℝ:=1/(Å 2*((q:ℝ)+y)*((q:ℝ)+y+1))
lemma bP{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ø (0:ℝ) 1):bQ q y=Ê q y*đ y:=by
 have kY:Å 2≠0:=Ń (ĳ (by norm_num));have Gu:(q:ℝ)+y≠0:=by
  have mn:(0:ℝ)<q:=by exact_mod_cast hq
  linarith[hy.1]
 have Ac:(q:ℝ)+y+1≠0:=by linarith[hy.1]
 have sW:1+y≠0:=by linarith[hy.1]
 unfold bQ Ê đ;field_simp
lemma jO{q:ℕ}{y:ℝ}(bh:(q:ℝ)+y≠0):Ϩ (Ã q) (-1/(((q:ℝ)+y)^2)) y:=by unfold Ã;convert!(lF y (1:ℝ)).div ((lF y (q:ℝ)).add (d6 y)) bh using 1;simp only[O5,id_eq];field_simp[bh];ring
lemma am{q:ℕ}(hq:0<q){s:b0 ℝ}(hs:s⊆Ø (0:ℝ) 1):J' (Ã q) s:=(da q hq).antitoneOn.mono hs
lemma dW{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ø (0:ℝ) 1):1/(((q:ℝ)+y)^2)*đ (Ã q y)=bQ q y:=by
 have kY:Å 2≠0:=Ń (ĳ (by norm_num));have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have Gu:(q:ℝ)+y≠0:=by linarith[hy.1]
 have Ac:(q:ℝ)+y+1≠0:=by linarith[hy.1]
 unfold đ Ã bQ;field_simp
lemma bF{q:ℕ}(hq:0<q){s:b0 ℝ}(hs:s⊆Ø (0:ℝ) 1):Ã q '' s⊆Ą (0:ℝ) 1:=by
 rintro _⟨y,hy,rfl⟩;have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have sy:(1:ℝ)≤q:=by exact_mod_cast hq
 have bh:0<(q:ℝ)+y:=by linarith[(hs hy).1]
 unfold Ã;constructor;·exact oI.mpr bh
 ·exact(jr bh).2 (by linarith[(hs hy).1])
lemma a_{q:ℕ}(hq:0<q){s:b0 ℝ}(BC:ü s)(hs:s⊆Ø (0:ℝ) 1):ü (Ã q '' s):=BC.image_of_antitoneOn (am hq hs)
lemma oz:Á (Ba (0:ℝ) 1)=1:=by
 have h0:∀ᵐx∂Á,x∉({0}:b0 ℝ):=l5.mp (aB 0);have h1:∀ᵐx∂Á,x∉({1}:b0 ℝ):=l5.mp (aB 1);calc
 Á (Ba (0:ℝ) 1)=Á (Ą (0:ℝ) 1):=by
  apply iW;filter_upwards[h0,h1]with x sX rR;simp only[j0]at sX rR;apply Kz;constructor;·intro hx;exact⟨ϋ hx.1 (Ne.symm sX),hx.2.le⟩
  ·intro hx;exact⟨hx.1.le,ϋ hx.2 rR⟩
 _=1:=mr
lemma Ž{q:ℕ}{y:ℝ}(Gu:(q:ℝ)+y≠0)(Ac:(q:ℝ)+y+1≠0):Ϩ (Ê q) (((q:ℝ)^2-(q:ℝ)-(y+1)^2)/(((q:ℝ)+y)^2*((q:ℝ)+y+1)^2)) y:=by unfold Ê;have h:=((lF y (1:ℝ)).add (d6 y)).div (((lF y (q:ℝ)).add (d6 y)).mul (((lF y (q:ℝ)).add (d6 y)).add_const 1)) (cM Gu Ac);convert! h using 1;simp only[O5,zO,id_eq];field_simp[Gu,Ac];ring
lemma iT{y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1):|Ê 1 y-Ê 1 z|≤(1/4:ℝ)*|y-z|:=by
 have jk:∀x∈Ø (0:ℝ) 1,wC ℝ (Ê 1) x:=by intro x hx;exact(Ž (by norm_num;linarith[hx.1]) (by norm_num;linarith[hx.1])).differentiableAt
 have go:∀x∈Ø (0:ℝ) 1,‖deriv (Ê 1) x‖₊≤(1/4:ℝ≥0):=by
  intro x hx;rw[(Ž (q:=1) (y:=x) (by norm_num;linarith[hx.1]) (by norm_num;linarith[hx.1])).deriv];apply rF.mp;simp only[JW,à,pM,pL,nA];norm_num only[cl,fS];have Uu:2≤2+x:=by linarith[hx.1]
  have Px:0<2+x:=by linarith[hx.1]
  have SE:0<1+x:=by linarith[hx.1]
  have mo:0<(1+x)^2*(1+x+1)^2:=by positivity
  rw[lK,ku,fv,æ (bB _),ű mo,ϓ mo];have vc:(4:ℝ)≤(2+x)^2:=by nlinarith only[ß hx.1 (by linarith[hx.1]:0≤x+4),hx,Uu]
  have Ag:=È vc (bB (1+x));nlinarith
 have tP:=ep jk go (JV (0:ℝ) 1);simpa only[à,pM,pL,nA]using tP.norm_sub_le hy hz
lemma iS{y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1):|Ê 2 y-Ê 2 z|≤(1/18:ℝ)*|y-z|:=by
 have jk:∀x∈Ø (0:ℝ) 1,wC ℝ (Ê 2) x:=by intro x hx;exact(Ž (by norm_num;linarith[hx.1]) (by norm_num;linarith[hx.1])).differentiableAt
 have go:∀x∈Ø (0:ℝ) 1,‖deriv (Ê 2) x‖₊≤(1/18:ℝ≥0):=by
  intro x hx;rw[(Ž (q:=2) (y:=x) (by norm_num;linarith[hx.1]) (by norm_num;linarith[hx.1])).deriv];apply rF.mp;simp only[JW,à,pM,pL,nA];norm_num only[J4];have ET:(x+1)^2≤4:=by nlinarith[ß (by linarith[hx.2]:0≤1-x) (by linarith[hx.1]:0≤3+x)]
  have qT:|(2:ℝ)-(x+1)^2|≤2:=by rw[gv];constructor<;>nlinarith[bB (x+1)]
  have MY:2≤2+x:=by linarith[hx.1]
  have MX:3≤2+x+1:=by linarith[hx.1]
  have mo:0<(2+x)^2*(2+x+1)^2:=by positivity
  rw[lK,ű mo,ϓ mo];calc|(2:ℝ)-(x+1)^2|≤2:=qT
  _≤(1/18:ℝ)*((2+x)^2*(2+x+1)^2):=by
   have By:(4:ℝ)≤(2+x)^2:=by nlinarith
   have EU:(9:ℝ)≤(2+x+1)^2:=by nlinarith
   nlinarith[ī By EU (by norm_num:(0:ℝ)≤9) (bB (2+x))]
 have tP:=ep jk go (JV (0:ℝ) 1);simpa only[à,pM,pL,nA]using tP.norm_sub_le hy hz
lemma eT{q:ℕ}(hq:3≤q){y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1):|Ê q y-Ê q z|≤(((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2))*|y-z|:=by
 let C:ℝ:=((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2);have mn:(3:ℝ)≤q:=by exact_mod_cast hq
 have hC:0≤C:=by
  dsimp[C];have rD:(0:ℝ)<q:=by positivity
  have uK:(0:ℝ)<(q:ℝ)+1:=by positivity
  exact ag (by linarith) (ß rD.le (bB _))
 have jk:∀x∈Ø (0:ℝ) 1,wC ℝ (Ê q) x:=by intro x hx;exact(Ž (by linarith[hx.1]) (by linarith[hx.1])).differentiableAt
 have go:∀x∈Ø (0:ℝ) 1,‖deriv (Ê q) x‖₊≤C.toNNReal:=by
  intro x hx;rw[(Ž (q:=q) (y:=x) (by linarith[hx.1]) (by linarith[hx.1])).deriv];apply rF.mp;rw[JW,à,nw C hC];have sX:0≤x:=hx.1;have rR:x≤1:=hx.2;have ET:(x+1)^2≤4:=by nlinarith[ß (by linarith:0≤1-x) (by linarith:0≤3+x)]
  have L5:0≤(q:ℝ)^2-q-(x+1)^2:=by nlinarith[ß (by linarith:0≤(q:ℝ)-3) (by linarith:0≤(q:ℝ)+2)]
  have qT:(q:ℝ)^2-q-(x+1)^2≤(q:ℝ)^2-q:=by nlinarith only[bB (x+1)]
  have MY:(q:ℝ)≤q+x:=by linarith[hx.1]
  have MX:(q:ℝ)+1≤q+x+1:=by linarith[hx.1]
  have PX:0<(q:ℝ)+x:=by linarith
  have PW:0<(q:ℝ)+x+1:=by linarith
  have mo:0<(q+x)^2*(q+x+1)^2:=bf (TV PX) (TV PW);rw[lK,æ L5,ű mo,ϓ mo];have By:(q:ℝ)^2≤(q+x)^2:=by nlinarith
  have EU:((q:ℝ)+1)^2≤(q+x+1)^2:=by nlinarith only[sX,By]
  have kD:(q:ℝ)^2*((q:ℝ)+1)^2≤(q+x)^2*(q+x+1)^2:=ī By EU (bB _) (bB _);dsimp[C];have is:0<(q:ℝ)*((q:ℝ)+1)^2:=by positivity
  rw[uq,ϭ is];calc((q:ℝ)^2-q-(x+1)^2)*((q:ℝ)*((q:ℝ)+1)^2)≤((q:ℝ)^2-q)*((q:ℝ)*((q:ℝ)+1)^2):=by gcongr
  _=((q:ℝ)-1)*((q:ℝ)^2*((q:ℝ)+1)^2):=by ring
  _≤((q:ℝ)-1)*((q+x)^2*(q+x+1)^2):=by exact È kD (by linarith)
 have tP:=ep jk go (JV (0:ℝ) 1);simpa only[à,nw C hC,C]using tP.norm_sub_le hy hz
def ù(n:ℕ):ℝ:=if n=0 then 3/4 else if n=1 then 7/90 else(1/((n+1:ℕ):ℝ)^3-1/((n+2:ℕ):ℝ)^3)+(1/((n+1:ℕ):ℝ)^2-1/((n+2:ℕ):ℝ)^2)
lemma bW:ù 0=3/4:=by simp[ù]
lemma ce:ù 1=7/90:=by simp[ù]
lemma ba(n:ℕ):ù (n+2)=(1/((n+3:ℕ):ℝ)^3-1/((n+4:ℕ):ℝ)^3)+(1/((n+3:ℕ):ℝ)^2-1/((n+4:ℕ):ℝ)^2):=by simp only[ù,Ψ (by omega:n+2≠0),Ψ (by omega:n+2≠1)]
lemma cE(R:ℕ):(∑n∈Æ (R+2),ù n)=3/4+7/90+(1/(3:ℝ)^3-1/((R+3:ℕ):ℝ)^3)+(1/(3:ℝ)^2-1/((R+3:ℕ):ℝ)^2):=by rw[show R+2=2+R by omega];rw[Finset.sum_range_add];simp only[jw,Finset.sum_range_zero,uU,bW,ce];simp_rw[show∀n:ℕ,ù (2+n)=(1/((n+3:ℕ):ℝ)^3-1/((n+4:ℕ):ℝ)^3)+(1/((n+3:ℕ):ℝ)^2-1/((n+4:ℕ):ℝ)^2)by intro n;rw[u3];exact ba n];rw[Ũ];have h3:=oO (fun n:ℕ=>1/((n+3:ℕ):ℝ)^3) R;have h2:=oO (fun n:ℕ=>1/((n+3:ℕ):ℝ)^2) R;simp only[Oj]at h3 h2;rw[h3,h2];norm_num[bj];ring
lemma dA(R:ℕ):(∑n∈Æ R,ù n)≤(527/540:ℝ):=by
 cases R with
 |zero=>norm_num
 |succ R=>
  cases R with
  |zero=>norm_num[ù]
  |succ R=>
   rw[show R+1+1=R+2 by omega,cE];have LX:0≤1/(((R:ℝ)+3)^3):=by positivity
   have LY:0≤1/(((R:ℝ)+3)^2):=by positivity
   norm_num[bj];have hc:(149/180:ℝ)+1/27+1/9=527/540:=by norm_num
   rw[←hc];simp only[ko]at LX LY;linarith
lemma kk{y:ℝ}(hy:y∈Ø (0:ℝ) 1):Ê 1 y≤(1/2:ℝ):=by
 have h1:0<1+y:=by linarith[hy.1]
 have h2:0<1+y+1:=by linarith[hy.1]
 unfold Ê;norm_num only[cl];have sz:(1+y)/((1+y)*(1+y+1))=1/(2+y):=by field_simp[Ń h1,show 2+y≠0 by linarith[hy.1]];ring
 rw[sz];exact ϒ (by norm_num) (by linarith[hy.1])
lemma g0{y:ℝ}(hy:y∈Ø (0:ℝ) 1):Ê 2 y≤(1/5:ℝ):=by
 have h2:0<2+y:=by linarith[hy.1]
 have h3:0<2+y+1:=by linarith[hy.1]
 unfold Ê;norm_num only[J4];rw[ϓ (bf h2 h3)];nlinarith only[bB y]
lemma ez{q:ℕ}(hq:3≤q){y:ℝ}(hy:y∈Ø (0:ℝ) 1):Ê q y≤2/(((q:ℝ)+1)*((q:ℝ)+2)):=by
 have mn:(3:ℝ)≤q:=by exact_mod_cast hq
 have Gu:0<(q:ℝ)+y:=by linarith[hy.1]
 have Ac:0<(q:ℝ)+y+1:=by linarith[hy.1]
 have uK:0<(q:ℝ)+1:=by linarith
 have BL:0<(q:ℝ)+2:=by linarith
 unfold Ê;rw[kr (bf Gu Ac) (bf uK BL)];have vS:0≤1-y:=gs.mpr hy.2;have zj:0≤(q:ℝ)-3:=by linarith
 nlinarith only[ß hy.1 vS,ß zj vS,vS,zj]
lemma gb{y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1):Ê 1 y/(((1:ℝ)+y)*((1:ℝ)+z))≤1/2:=by
 have bh:1≤((1:ℝ)+y)*((1:ℝ)+z):=by nlinarith[hy.1,hz.1,ß hy.1 hz.1]
 exact(F5 (ň (by omega) hy).le bh).trans (kk hy)
lemma ga{y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1):Ê 2 y/(((2:ℝ)+y)*((2:ℝ)+z))≤1/20:=by
 have bh:4≤((2:ℝ)+y)*((2:ℝ)+z):=by nlinarith[hy.1,hz.1,ß hy.1 hz.1]
 calc Ê 2 y/(((2:ℝ)+y)*((2:ℝ)+z))≤Ê 2 y/4:=by exact bg (ň (by omega) hy).le (by norm_num) bh
 _≤(1/5:ℝ)/4:=by gcongr;exact g0 hy
 _=1/20:=by norm_num
lemma eA{q:ℕ}(hq:3≤q){y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1):Ê q y/(((q:ℝ)+y)*((q:ℝ)+z))≤1/(q:ℝ)^3-1/((q:ℝ)+1)^3:=by
 have mn:(3:ℝ)≤q:=by exact_mod_cast hq
 have Uh:0≤y+z:=yY hy.1 hz.1;have bh:(q:ℝ)^2≤((q:ℝ)+y)*((q:ℝ)+z):=by nlinarith[hy.1,hz.1,ß hy.1 hz.1,ß (by linarith:0≤(q:ℝ)) Uh]
 have yl:=ez hq hy;have Cq:Ê q y/(((q:ℝ)+y)*((q:ℝ)+z))≤(2/(((q:ℝ)+1)*((q:ℝ)+2)))/(q:ℝ)^2:=by
  calc Ê q y/(((q:ℝ)+y)*((q:ℝ)+z))≤Ê q y/(q:ℝ)^2:=by exact bg (ň (by omega) hy).le (by positivity) bh
  _≤(2/(((q:ℝ)+1)*((q:ℝ)+2)))/(q:ℝ)^2:=by gcongr
 refine Cq.trans ?_;have rD:0<(q:ℝ):=by positivity
 have uK:0<(q:ℝ)+1:=by positivity
 have BL:0<(q:ℝ)+2:=by positivity
 field_simp;nlinarith only[bB ((q:ℝ)-1),mn]
lemma d1{q:ℕ}(hq:3≤q){z:ℝ}(hz:z∈Ø (0:ℝ) 1):(((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2))/((q:ℝ)+z)≤1/(q:ℝ)^2-1/((q:ℝ)+1)^2:=by
 have mn:(3:ℝ)≤q:=by exact_mod_cast hq
 have PV:(q:ℝ)≤q+z:=by linarith[hz.1]
 have rm:0≤((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2):=by exact ag (by linarith) (ß (by linarith) (bB _))
 calc(((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2))/((q:ℝ)+z)≤(((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2))/(q:ℝ):=by exact bg rm (by positivity) PV
 _≤1/(q:ℝ)^2-1/((q:ℝ)+1)^2:=by field_simp;nlinarith only[mn]
def ë(K:ℝ)(f:ℝ→ℝ):Prop:=∀⦃x⦄,x∈Ø (0:ℝ) 1→∀⦃y⦄,y∈Ø (0:ℝ) 1→|f x-f y|≤K*|x-y|
lemma ϵ{q:ℕ}(hq:0<q){K A D:ℝ}{f:ℝ→ℝ}(hK:0≤K)(G5:0≤D)(jZ:f 0=0)(hf:ë K f){y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1)(hA:Ê q y/(((q:ℝ)+y)*((q:ℝ)+z))≤A)(hD:|Ê q y-Ê q z|≤D*|y-z|):|Ê q y*f (Ã q y)-Ê q z*f (Ã q z)|≤K*|y-z| *(A+D/((q:ℝ)+z)):=by
 have mn:(0:ℝ)<q:=by exact_mod_cast hq
 have PV:0<(q:ℝ)+z:=by linarith[hz.1]
 have bh:0<((q:ℝ)+y)*((q:ℝ)+z):=by exact bf (by linarith[hy.1]) PV
 have Ps:=İ q hq hy;have SV:=İ q hq hz;have CI:=hf Ps SV;rw[fe q hq hy.1 hz.1]at CI;have Ix:=hf SV (show(0:ℝ)∈Ø (0:ℝ) 1 by norm_num);have Fc:0<Ã q z:=by unfold Ã;positivity
 have Fd:|Ã q z-0|=1/((q:ℝ)+z):=by rw[fv,ű Fc];rfl
 rw[jZ,Fd]at Ix;simp only[fv]at Ix;have Mj:0≤Ê q y:=(ň hq hy).le;have yw:|Ê q y*(f (Ã q y)-f (Ã q z))|≤K*|y-z| *A:=by
  calc|Ê q y*(f (Ã q y)-f (Ã q z))|=Ê q y*|f (Ã q y)-f (Ã q z)|:=by rw[Ĳ,æ Mj]
  _≤Ê q y*(K*(|y-z|/(((q:ℝ)+y)*((q:ℝ)+z)))):=by exact È CI Mj
  _=K*|y-z| *(Ê q y/(((q:ℝ)+y)*((q:ℝ)+z))):=by ring
  _≤K*|y-z| *A:=by exact È hA (ß hK (ÿ _))
 have N3:0≤D*|y-z|:=ß G5 (ÿ _);have R9:0≤K*(1/((q:ℝ)+z)):=by positivity
 have tg:|(Ê q y-Ê q z)*f (Ã q z)|≤K*|y-z| *(D/((q:ℝ)+z)):=by
  calc|(Ê q y-Ê q z)*f (Ã q z)|=|Ê q y-Ê q z| *|f (Ã q z)|:=Ĳ _ _
  _≤(D*|y-z|)*(K*(1/((q:ℝ)+z))):=by exact ī hD Ix (ÿ _) N3
  _=K*|y-z| *(D/((q:ℝ)+z)):=by ring
 calc|Ê q y*f (Ã q y)-Ê q z*f (Ã q z)|=|Ê q y*(f (Ã q y)-f (Ã q z))+(Ê q y-Ê q z)*f (Ã q z)|:=by congr 1;ring
 _≤|Ê q y*(f (Ã q y)-f (Ã q z))|+|(Ê q y-Ê q z)*f (Ã q z)|:=ah _ _
 _≤K*|y-z| *A+K*|y-z| *(D/((q:ℝ)+z)):=Ĝ yw tg
 _=K*|y-z| *(A+D/((q:ℝ)+z)):=by ring
lemma dy(n:ℕ){K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(jZ:f 0=0)(hf:ë K f){y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1):|Ê (n+1) y*f (Ã (n+1) y)-Ê (n+1) z*f (Ã (n+1) z)|≤K*|y-z| *ù n:=by
 rcases n with(_|_|n)
 ·have is:=ϵ (q:=1) (K:=K) (A:=1/2) (D:=1/4) (by omega) hK (by norm_num) jZ hf hy hz (by norm_num only[cl];exact gb hy hz) (iT hy hz);have bh:(1:ℝ)≤1+z:=by linarith[hz.1]
  have uM:(1/4:ℝ)/(1+z)≤1/4:=F5 (by norm_num) bh;calc|Ê (0+1) y*f (Ã (0+1) y)-Ê (0+1) z*f (Ã (0+1) z)|≤K*|y-z| *(1/2+(1/4)/(1+z)):=by norm_num only[uU]at is⊢;exact is
  _≤K*|y-z| *(3/4):=by apply È _ (ß hK (ÿ _));linarith
  _=K*|y-z| *ù 0:=by rw[bW]
 ·have is:=ϵ (q:=2) (K:=K) (A:=1/20) (D:=1/18) (by omega) hK (by norm_num) jZ hf hy hz (ga hy hz) (iS hy hz);have bh:(2:ℝ)≤2+z:=by linarith[hz.1]
  have uM:(1/18:ℝ)/(2+z)≤1/36:=by
   calc(1/18:ℝ)/(2+z)≤(1/18:ℝ)/2:=by exact bg (by norm_num) (by norm_num) bh
   _=1/36:=by norm_num
  calc|Ê (1+1) y*f (Ã (1+1) y)-Ê (1+1) z*f (Ã (1+1) z)|≤K*|y-z| *(1/20+(1/18)/(2+z)):=by norm_num at is⊢;exact is
  _≤K*|y-z| *(7/90):=by apply È _ (ß hK (ÿ _));norm_num at uM⊢;linarith only[uM]
  _=K*|y-z| *ù 1:=by rw[ce]
 ·let q:ℕ:=n+3;have hq:3≤q:=by dsimp[q];omega
  let A:ℝ:=1/(q:ℝ)^3-1/((q:ℝ)+1)^3;let D:ℝ:=((q:ℝ)-1)/((q:ℝ)*((q:ℝ)+1)^2);have G5:0≤D:=by
   dsimp[D];exact ag (by
    have:(3:ℝ)≤q:=by exact_mod_cast hq
    linarith) (by
    have rD:(0:ℝ)<q:=by positivity
    exact ß rD.le (bB _))
  have is:=ϵ (q:=q) (K:=K) (A:=A) (D:=D) (by dsimp[q];omega) hK G5 jZ hf hy hz (by dsimp[A];exact eA hq hy hz) (by dsimp[D];exact eT hq hy hz);have OA:D/((q:ℝ)+z)≤1/(q:ℝ)^2-1/((q:ℝ)+1)^2:=by dsimp[D];exact d1 hq hz
  calc|Ê (n+2+1) y*f (Ã (n+2+1) y)-Ê (n+2+1) z*f (Ã (n+2+1) z)|≤K*|y-z| *(A+D/((q:ℝ)+z)):=by simpa[q]using is
  _≤K*|y-z| *(A+(1/(q:ℝ)^2-1/((q:ℝ)+1)^2)):=by apply È _ (ß hK (ÿ _));linarith
  _=K*|y-z| *ù (n+2):=by
   rw[ba];dsimp[A,q];have IN:(((n+3:ℕ):ℝ)+1)=((n+4:ℕ):ℝ):=by norm_num[bj];ring
   rw[IN]
def Ϙ(R:ℕ)(f:ℝ→ℝ)(y:ℝ):ℝ:=∑n∈Æ R,Ê (n+1) y*f (Ã (n+1) y)
lemma iR(R:ℕ){K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(jZ:f 0=0)(hf:ë K f){y z:ℝ}(hy:y∈Ø (0:ℝ) 1)(hz:z∈Ø (0:ℝ) 1):|Ϙ R f y-Ϙ R f z|≤(527/540:ℝ)*K*|y-z|:=by
 unfold Ϙ;rw[←Υ];calc|∑n∈Æ R,(Ê (n+1) y*f (Ã (n+1) y)-Ê (n+1) z*f (Ã (n+1) z))|≤∑n∈Æ R,|Ê (n+1) y*f (Ã (n+1) y)-Ê (n+1) z*f (Ã (n+1) z)|:=u8 _ _
 _≤∑n∈Æ R,K*|y-z| *ù n:=by apply ġ;intro n hn;exact dy n hK jZ hf hy hz
 _=K*|y-z| *(∑n∈Æ R,ù n):=by rw[Ĺ]
 _≤K*|y-z| *(527/540:ℝ):=by exact È (dA R) (ß hK (ÿ _))
 _=(527/540:ℝ)*K*|y-z|:=by ring
lemma b5{K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(jZ:f 0=0)(hf:ë K f){y:ℝ}(hy:y∈Ø (0:ℝ) 1):nZ fun n:ℕ=>Ê (n+1) y*f (Ã (n+1) y):=by
 have o9:nZ fun n:ℕ=>Ê (n+1) y:=(ϐ y hy).summable;have yn:nZ fun n:ℕ=>K*Ê (n+1) y:=o9.mul_left K;apply uA yn;intro n;have hn:0<n+1:=by omega
 have hi:=İ (n+1) hn hy;have zs:=hf hi (show(0:ℝ)∈Ø (0:ℝ) 1 by norm_num);simp only[jZ,fv]at zs;have yp:0≤Ã (n+1) y:=hi.1;have It:|Ã (n+1) y|≤1:=by rw[æ yp];exact hi.2
 have MB:|f (Ã (n+1) y)|≤K:=by
  calc|f (Ã (n+1) y)|≤K*|Ã (n+1) y|:=zs
  _≤K*1:=by apply È _ hK;simpa only[fv]using It
  _=K:=Ϝ _
 rw[à,Ĳ,æ (ň hn hy).le];simpa only[l4]using(È MB (ň hn hy).le)
lemma d_{K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(jZ:f 0=0)(hf:ë K f){y:ℝ}(hy:y∈Ø (0:ℝ) 1):ê (fun R:ℕ=>Ϙ R f y) Ę (𝓝 (î f y)):=by have hs:=b5 hK jZ hf hy;unfold Ϙ î;exact hs.hasSum.tendsto_sum_nat
lemma dZ{K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(jZ:f 0=0)(hf:ë K f):ë ((527/540:ℝ)*K) (î f):=by intro y hy z hz;have Uk:=d_ hK jZ hf hy;have Ue:=d_ hK jZ hf hz;have Qm:ê (fun R:ℕ=>|Ϙ R f y-Ϙ R f z|) Ę (𝓝 |î f y-î f z|):=(Uk.sub Ue).abs;exact le_of_tendsto' Qm fun R=>iR R hK jZ hf hy hz
end A0
namespace C7
open A0
lemma fN(f g:ℝ→ℝ)(s:b0 ℝ):ú (fun x=>f x+g x) s≤ú f s+ú g s:=by
 refine W3 ?_;rintro⟨n,⟨u,hu,us⟩⟩;have os:∀i:ℕ,edist (f (u (i+1))+g (u (i+1))) (f (u i)+g (u i))≤edist (f (u (i+1))) (f (u i))+edist (g (u (i+1))) (g (u i)):=by
  intro i;simp only[JU,b8];rw[←q_ (ÿ _) (ÿ _)];refine ż ?_;calc|f (u (i+1))+g (u (i+1))-(f (u i)+g (u i))|=|(f (u (i+1))-f (u i))+(g (u (i+1))-g (u i))|:=by ring_nf
  _≤|f (u (i+1))-f (u i)|+|g (u (i+1))-g (u i)|:=ah _ _
 calc(∑i∈Æ n,edist (f (u (i+1))+g (u (i+1))) (f (u i)+g (u i)))≤∑i∈Æ n,(edist (f (u (i+1))) (f (u i))+edist (g (u (i+1))) (g (u i))):=ġ fun i _=>os i
 _=(∑i∈Æ n,edist (f (u (i+1))) (f (u i)))+∑i∈Æ n,edist (g (u (i+1))) (g (u i)):=Ũ
 _≤ú f s+ú g s:=Ĝ (jq (f:=f) (n:=n) hu us) (jq (f:=g) (n:=n) hu us)
lemma nO(F:ℕ→ℝ→ℝ)(s:b0 ℝ)(N:ℕ):ú (fun x=>∑i∈Æ N,F i x) s≤∑i∈Æ N,ú (F i) s:=by induction N with|zero=>simp only[rG,sK];refine gt (sG ?_);rintro a⟨x,_,rfl⟩b⟨y,_,rfl⟩;rfl|succ m ih=>simp only[jw];exact Ñ (fN _ _ s) (Ĝ ih mY)
end C7
namespace A0
lemma kj{q:ℕ}(hq:0<q){s:b0 ℝ}(BC:ü s)(hs:s⊆Ø (0:ℝ) 1)(u:ℝ→ℝ≥0∞)(hu:Ô u):(∫⁻x in Ã q '' s,u x∂Á)=∫⁻y in s,Ð (Ê q y)*u (Ã q y)∂Á:=by
 have wa:=a_ hq BC hs;have Qu:=bF hq hs;have M4:Ô fun y=>Ð (Ê q y)*u (Ã q y):=(ϻ q).mul (hu.comp (a9 q));rw[Ĵ,qe volume dq hu wa];calc
 (∫⁻x in Ã q '' s,(ŕ*u) x∂volume)=∫⁻y in s,Ð (1/(((q:ℝ)+y)^2))*((ŕ*u) (Ã q y))∂volume:=by
  have wc:=cJ (f:=Ã q) (f':=fun y:ℝ=>-1/(((q:ℝ)+y)^2)) BC (fun y hy=>by
   have mn:(0:ℝ)<q:=by exact_mod_cast hq
   exact(jO (q:=q) (y:=y) (by linarith[(hs hy).1])).hasDerivWithinAt) (am hq hs) (ŕ*u);simpa only[neg_div,DO]using wc
 _=∫⁻y in s,ŕ y*(Ð (Ê q y)*u (Ã q y))∂volume:=by
  have eN:volume.restrict s ({0}:b0 ℝ)=0:=by rw[wz (measurableSet_singleton 0)];exact ċ j1 (measure_singleton 0)
  have Rs:∀ᵐy∂volume.restrict s,y∉({0}:b0 ℝ):=l5.mp eN;apply J5;filter_upwards[ſ BC,Rs]with y hy tH;have f4:y∈Ø (0:ℝ) 1:=hs hy;have Pr:y≠0:=by simpa only[j0]using tH
  have vT:y∈Ą (0:ℝ) 1:=⟨ϋ f4.1 (Ne.symm Pr),f4.2⟩;have Lk:=bF hq hs ⟨y,hy,rfl⟩;simp only[zO];rw[aV vT,aV Lk];have o_:Ð (1/(((q:ℝ)+y)^2))*Ð (đ (Ã q y))=Ð (đ y)*Ð (Ê q y):=by rw[←ϙ (by positivity:0≤1/(((q:ℝ)+y)^2)),dW hq f4,bP hq f4,ϙ (ň hq f4).le];rw[l4]
  calc Ð (1/(((q:ℝ)+y)^2))*(Ð (đ (Ã q y))*u (Ã q y))=(Ð (1/(((q:ℝ)+y)^2))*Ð (đ (Ã q y)))*u (Ã q y):=by rw[lD]
  _=(Ð (đ y)*Ð (Ê q y))*u (Ã q y):=by rw[o_]
  _=Ð (đ y)*(Ð (Ê q y)*u (Ã q y)):=by rw[lD]
 _=∫⁻y in s,Ð (Ê q y)*u (Ã q y)∂volume.withDensity ŕ:=by have Lo:=qe volume dq M4 BC;exact Lo.symm
def ŏ(f:ℝ→ℝ≥0∞)(y:ℝ):ℝ≥0∞:=∑' n:ℕ,Ð (Ê (n+1) y)*f (Ã (n+1) y)
lemma kR{f:ℝ→ℝ≥0∞}(hf:Ô f):Ô (ŏ f):=by unfold ŏ;apply T4;intro n;exact(ϻ (n+1)).mul (hf.comp (a9 (n+1)))
lemma p9:∀ᵐy∂Á,y∈Ba (0:ℝ) 1:=(DW uY).2 oz
lemma dC(s:b0 ℝ):y0 fun m n:ℕ=>sp (Ã (m+1)''(s∩Ba (0:ℝ) 1)) (Ã (n+1)''(s∩Ba (0:ℝ) 1)):=by
 intro m n H_;apply(bD H_).mono;·rw[←Ρ s (m+1) (by omega)];exact ϧ
 ·rw[←Ρ s (n+1) (by omega)];exact ϧ
lemma jH{f:ℝ→ℝ≥0∞}(hf:Ô f){s:b0 ℝ}(BC:ü s):(∫⁻y in s,ŏ f y∂Á)=∫⁻x in í⁻¹' s,f x∂Á:=by
 let vG:b0 ℝ:=s∩Ba (0:ℝ) 1;have Bt:ü vG:=BC.inter uY;have ai:vG⊆Ø (0:ℝ) 1:=by intro y hy;exact⟨hy.2.1,hy.2.2.le⟩
 have PR:s=ᵐ[Á]vG:=by
  filter_upwards[p9]with y hy;apply Kz;constructor;·intro Pq;exact⟨Pq,hy⟩
  ·intro HA;exact HA.1
 have HY:(í⁻¹' s:b0 ℝ)=ᵐ[Á]((í⁻¹' s)∩Ą (0:ℝ) 1:b0 ℝ):=by
  filter_upwards[ï]with x hx;apply Kz;constructor;·intro Pu;exact⟨Pu,hx⟩
  ·intro EH;exact EH.1
 have wa:∀n:ℕ,ü (Ã (n+1)'' vG):=by intro n;exact a_ (by omega) Bt ai
 calc(∫⁻y in s,ŏ f y∂Á)=∫⁻y in vG,ŏ f y∂Á:=by rw[fj PR]
 _=∫⁻y in vG,∑' n:ℕ,Ð (Ê (n+1) y)*f (Ã (n+1) y)∂Á:=rfl
 _=∑' n:ℕ,∫⁻y in vG,Ð (Ê (n+1) y)*f (Ã (n+1) y)∂Á:=by rw[lintegral_tsum];intro n;exact((ϻ (n+1)).mul (hf.comp (a9 (n+1)))).aemeasurable
 _=∑' n:ℕ,∫⁻x in Ã (n+1)'' vG,f x∂Á:=by apply q3;intro n;exact(kj (q:=n+1) (by omega) Bt ai f hf).symm
 _=∫⁻x in⋃n:ℕ,Ã (n+1)'' vG,f x∂Á:=by exact(ww wa (dC s) f).symm
 _=∫⁻x in í⁻¹' s∩Ą (0:ℝ) 1,f x∂Á:=by rw[ej]
 _=∫⁻x in í⁻¹' s,f x∂Á:=by rw[fj HY]
lemma ϱ{f:ℝ→ℝ≥0∞}(hf:Ô f)(m:ℕ):Ô ((ŏ^[m]) f):=by induction m with|zero=>simpa using hf|succ m ih=>rw[ı];exact kR ih
lemma fm{f:ℝ→ℝ≥0∞}(hf:Ô f)(m:ℕ){s:b0 ℝ}(BC:ü s):(∫⁻y in s,(ŏ^[m]) f y∂Á)=∫⁻x in(Ü m)⁻¹' s,f x∂Á:=by
 induction m generalizing s with
 |zero=>
  have v6:Ü 0=id:=by funext x;exact bx x
  rw[v6,Set.preimage_id];rfl
 |succ m ih=>
  rw[ı];rw[jH (ϱ hf m) BC];rw[ih (BC.preimage Ϧ)];have rT:(Ü m)⁻¹'(í⁻¹' s)=(Ü (m+1))⁻¹' s:=by ext x;change(í (Ü m x)∈s)↔(Ü (m+1) x∈s);rw[od]
  rw[rT]
def Û(f:ℝ→ℝ):Prop:=∀⦃x⦄,x∈Ø (0:ℝ) 1→0≤f x
def Ý(A:ℝ)(f:ℝ→ℝ):Prop:=∀⦃x⦄,x∈Ø (0:ℝ) 1→f x≤A
lemma Ε{A:ℝ}{f:ℝ→ℝ}(jZ:Û f)(rn:Ý A f){y:ℝ}(hy:y∈Ø (0:ℝ) 1):nZ fun n:ℕ=>Ê (n+1) y*f (Ã (n+1) y):=by
 have o9:nZ fun n:ℕ=>Ê (n+1) y:=(ϐ y hy).summable;have yn:nZ fun n:ℕ=>Ê (n+1) y*A:=o9.mul_right A;apply uA yn;intro n;have hn:0<n+1:=by omega
 have hi:=İ (n+1) hn hy;have yl:0≤Ê (n+1) y:=(ň hn hy).le;have kC:0≤Ê (n+1) y*f (Ã (n+1) y):=ß yl (jZ hi);rw[à,æ kC];exact È (rn hi) yl
lemma ex{f:ℝ→ℝ}(jZ:Û f):Û (î f):=by intro y hy;unfold î;exact tsum_nonneg fun n=>ß (ň (by omega) hy).le (jZ (İ (n+1) (by omega) hy))
lemma eR{A:ℝ}{f:ℝ→ℝ}(jZ:Û f)(rn:Ý A f):Ý A (î f):=by
 intro y hy;have hs:=Ε jZ rn hy;have o9:nZ fun n:ℕ=>Ê (n+1) y:=(ϐ y hy).summable;unfold î;calc(∑' n:ℕ,Ê (n+1) y*f (Ã (n+1) y))≤∑' n:ℕ,Ê (n+1) y*A:=by exact Xy (fun n=>È (rn (İ (n+1) (by omega) hy)) (ň (by omega) hy).le) hs (o9.mul_right A)
 _=A*∑' n:ℕ,Ê (n+1) y:=by simp_rw[l4 (Ê _ _) A];rw[tsum_mul_left]
 _=A:=by rw[(ϐ y hy).tsum_eq,Ϝ]
lemma es{A:ℝ}{f:ℝ→ℝ}(jZ:Û f)(rn:Ý A f){y:ℝ}(hy:y∈Ø (0:ℝ) 1):Ð (î f y)=ŏ (fun x=>Ð (f x)) y:=by
 have hs:=Ε jZ rn hy;unfold î ŏ;rw[ENNReal.ofReal_tsum_of_nonneg]
 ·apply q3;intro n;have hn:0<n+1:=by omega
  have hi:=İ (n+1) hn hy;rw[ϙ (ň hn hy).le]
 ·intro n;exact ß (ň (by omega) hy).le (jZ (İ (n+1) (by omega) hy))
 ·exact hs
lemma Ř{A:ℝ}{f:ℝ→ℝ}(jZ:Û f)(rn:Ý A f)(m:ℕ):Û ((î^[m]) f)∧Ý A ((î^[m]) f):=by induction m with|zero=>exact⟨jZ,rn⟩|succ m ih=>rw[ı];exact⟨ex ih.1,eR ih.1 ih.2⟩
lemma Į{A:ℝ}{f:ℝ→ℝ}(jZ:Û f)(rn:Ý A f)(m:ℕ){y:ℝ}(hy:y∈Ø (0:ℝ) 1):Ð ((î^[m]) f y)=(ŏ^[m]) (fun x=>Ð (f x)) y:=by induction m generalizing y with|zero=>rfl|succ m ih=>rw[ı,ı];have hb:=Ř jZ rn m;rw[es hb.1 hb.2 hy];unfold ŏ;apply q3;intro n;congr 1;exact ih (İ (n+1) (by omega) hy)
lemma dM{A:ℝ}{f:ℝ→ℝ}(jZ:Û f)(rn:Ý A f){y:ℝ}(hy:y∈Ø (0:ℝ) 1):î f y=î (fun x=>f x-f 0) y+f 0:=by
 let g:ℝ→ℝ:=fun x=>f x-f 0;let c:ℕ→ℝ:=fun n=>Ê (n+1) y*f 0;have UG:=Ε jZ rn hy;have S_:nZ c:=((ϐ y hy).summable.mul_right (f 0));have UF:nZ fun n:ℕ=>Ê (n+1) y*g (Ã (n+1) y):=by have a':=UG.sub S_;apply a'.congr;intro n;dsimp only[g,c];ring
 unfold î;calc(∑' n:ℕ,Ê (n+1) y*f (Ã (n+1) y))=∑' n:ℕ,(Ê (n+1) y*g (Ã (n+1) y)+c n):=by apply q3;intro n;dsimp only[g,c];ring
 _=(∑' n:ℕ,Ê (n+1) y*g (Ã (n+1) y))+∑' n:ℕ,c n:=by exact UF.tsum_add S_
 _=(∑' n:ℕ,Ê (n+1) y*g (Ã (n+1) y))+f 0:=by rw[show(∑' n:ℕ,c n)=f 0 by dsimp only[c];rw[tsum_mul_right,(ϐ y hy).tsum_eq,ŵ]]
lemma cd{A K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(jZ:Û f)(rn:Ý A f)(hf:ë K f):ë ((527/540:ℝ)*K) (î f):=by
 let g:ℝ→ℝ:=fun x=>f x-f 0;have Mw:g 0=0:=by simp[g]
 have hg:ë K g:=by intro y hy z hz;simpa only[g,sub_sub_sub_cancel_right]using hf hy hz
 have Ao:=dZ hK Mw hg;intro y hy z hz;rw[dM jZ rn hy,dM jZ rn hz];simpa only[g,add_sub_add_right_eq_sub]using Ao hy hz
lemma iL{A K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(jZ:Û f)(rn:Ý A f)(hf:ë K f)(m:ℕ):ë ((527/540:ℝ)^m*K) ((î^[m]) f):=by induction m with|zero=>simpa using hf|succ m ih=>rw[ı];have hb:=Ř jZ rn m;have Ŏ:=cd (ß (by positivity) hK) hb.1 hb.2 ih;convert Ŏ using 1;ring
lemma bw{f:ℝ→ℝ≥0∞}(hf:Ô f)(m:ℕ):jX (Ü m) (Á.withDensity f)=Á.withDensity ((ŏ^[m]) f):=by apply Measure.ext;intro s hs;rw[c0 (Γ m) hs,ĥ f (hs.preimage (Γ m)),ĥ ((ŏ^[m]) f) hs];exact(fm hf m hs).symm
lemma ğ{A:ℝ}{f g:ℝ→ℝ}(CJ:Ô f)(ON:Ô g)(jZ:Û f)(rn:Ý A f)(m:ℕ):(∫x,f x*g (Ü m x)∂Á)=∫y,((î^[m]) f y)*g y∂Á:=by
 let fE:ℝ→ℝ≥0∞:=fun x=>Ð (f x);let ν:ϑ ℝ:=Á.withDensity fE;let hE:ℝ→ℝ≥0∞:=(ŏ^[m]) fE;have Fk:Ô fE:=CJ.ennreal_ofReal;have Iv:Ô hE:=ϱ Fk m;have Iy:∀ᵐx∂Á,fE x<∞:=ä fun _=>eG;have Iu:∀ᵐy∂Á,hE y<∞:=by filter_upwards[ï]with y hy;have f4:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;dsimp only[hE,fE];rw[←Į jZ rn m f4];exact eG
 calc(∫x,f x*g (Ü m x)∂Á)=∫x,g (Ü m x)∂ν:=by unfold ν;rw[aI Fk Iy];apply Ď;filter_upwards[ï]with x hx;have EI:x∈Ø (0:ℝ) 1:=⟨hx.1.le,hx.2⟩;dsimp only[fE];rw[Š (jZ EI)];simp only[dD]
 _=∫y,g y∂jX (Ü m) ν:=by exact(W8 (Γ m).aemeasurable ON.aestronglyMeasurable).symm
 _=∫y,g y∂Á.withDensity hE:=by rw[show jX (Ü m) ν=Á.withDensity hE by unfold ν hE fE;exact bw CJ.ennreal_ofReal m]
 _=∫y,(hE y).toReal*g y∂Á:=by rw[aI Iv Iu];simp only[dD]
 _=∫y,((î^[m]) f y)*g y∂Á:=by apply Ď;filter_upwards[ï]with y hy;have f4:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;dsimp only[hE,fE];rw[←Į jZ rn m f4,Š ((Ř jZ rn m).1 f4)]
lemma Ÿ{A:ℝ}{f:ℝ→ℝ}(CJ:Ô f)(jZ:Û f)(rn:Ý A f)(m:ℕ):ł ((î^[m]) f) Á:=by
 let fE:ℝ→ℝ≥0∞:=fun x=>Ð (f x);let hE:ℝ→ℝ≥0∞:=(ŏ^[m]) fE;have Fk:Ô fE:=CJ.ennreal_ofReal;have Iv:Ô hE:=ϱ Fk m;have tq:=Ř jZ rn m;have xQ:(fun y=>(hE y).toReal)=ᵐ[Á]((î^[m]) f):=by filter_upwards[ï]with y hy;have f4:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;dsimp only[hE,fE];rw[←Į jZ rn m f4,Š (tq.1 f4)]
 have NZ:ł (fun y=>(hE y).toReal) Á:=by apply ē Iv.ennreal_toReal.aestronglyMeasurable |A|;filter_upwards[ï]with y hy;have f4:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;dsimp only[hE,fE];rw[←Į jZ rn m f4,Š (tq.1 f4),à,æ (tq.1 f4)];exact(tq.2 f4).trans (gu A)
 exact NZ.congr xQ
lemma cj{fs:ℝ}{h:ℝ→ℝ}(CK:0≤fs)(hint:ł h Á)(tP:ë fs h){y:ℝ}(hy:y∈Ø (0:ℝ) 1):|h y-∫z,h z∂Á|≤fs:=by
 have BR:∀ᵐz∂Á,h y-fs≤h z∧h z≤h y+fs:=by
  filter_upwards[ï]with z hz;have Hz:z∈Ø (0:ℝ) 1:=⟨hz.1.le,hz.2⟩;have xk:|y-z|≤1:=by rw[gv];constructor<;>linarith[hy.1,hy.2,Hz.1,Hz.2]
  have P5:=tP hy Hz;have Ag:fs*|y-z|≤fs:=by simpa only[Ϝ]using È xk CK
  rw[gv]at P5;constructor<;>linarith
 have Qi:h y-fs≤∫z,h z∂Á:=by
  calc h y-fs=∫_z,h y-fs∂Á:=by simp
  _≤∫z,h z∂Á:=by exact cY (g8 _) hint (BR.mono fun _ hz=>hz.1)
 have PD:(∫z,h z∂Á)≤h y+fs:=by
  calc(∫z,h z∂Á)≤∫_z,h y+fs∂Á:=by exact cY hint (g8 _) (BR.mono fun _ hz=>hz.2)
  _=h y+fs:=by simp
 rw[gv];constructor<;>linarith
lemma aJ{A K:ℝ}{f:ℝ→ℝ}(hK:0≤K)(CJ:Ô f)(jZ:Û f)(rn:Ý A f)(MF:ë K f)(m:ℕ){y:ℝ}(hy:y∈Ø (0:ℝ) 1):|(î^[m]) f y-∫x,f x∂Á|≤(527/540:ℝ)^m*K:=by
 have Dv:=Ÿ CJ jZ rn m;have FK:=iL hK jZ rn MF m;have Cj:(∫y,(î^[m]) f y∂Á)=∫x,f x∂Á:=by have M1:=ğ CJ Ċ jZ rn m (g:=fun _=>(1:ℝ));simpa only[Ϝ]using M1.symm
 rw[←Cj];exact cj (ß (by positivity) hK) Dv FK hy
lemma c5(h:ℝ→ℝ)(hh:Ô h)(i:ℕ):(∫x,h (Ü i x)∂Á)=∫x,h x∂Á:=by
 have Cn:=W8 (μ:=Á) (Γ i).aemeasurable hh.aestronglyMeasurable;have Ci:jX (Ü i) Á=Á:=by exact cw i
 rw[Ci]at Cn;exact Cn.symm
end A0
namespace A4
open A0
lemma r6(x:ℝ):A0.í x∈Ø (0:ℝ) 1:=by
 constructor;·simp[A0.í,d8]
 ·simpa[A0.í]using(d9 x⁻¹).le
lemma cg(m:ℕ){x:ℝ}(hx:x∈Ø (0:ℝ) 1):Ü m x∈Ø (0:ℝ) 1:=by
 induction m with
 |zero=>simpa[Ü]using hx
 |succ m _=>
  have h:Ü (m+1) x=A0.í (Ü m x):=by simp[Ü,ı]
  rw[h];exact r6 _
lemma mK{A A':ℝ}{f:ℝ→ℝ}(hf:Ý A f)(h:A≤A'):Ý A' f:=fun _ hx=>(hf hx).trans h
lemma ke{K K':ℝ}{f:ℝ→ℝ}(hf:ë K f)(h:K≤K'):ë K' f:=by intro x hx y hy;exact(hf hx hy).trans (Î h (ÿ _))
def Í:û (ℕ×(ℝ→ℝ))→ℝ→ℝ|[],_=>1|p::õ,x=>p.2 (Ü p.1 x)*Í õ (Ü p.1 x)
@[simp]lemma AD(x:ℝ):Í [] x=1:=rfl
@[simp]lemma ϫ(p:ℕ×(ℝ→ℝ))(õ:û (ℕ×(ℝ→ℝ)))(x:ℝ):Í (p::õ) x=p.2 (Ü p.1 x)*Í õ (Ü p.1 x):=rfl
def Ć(ĸ:û (ℕ×(ℝ→ℝ))):ℝ:=(ĸ.map (fun p=>∫x,p.2 x∂Á)).prod
@[simp]lemma Eh:Ć []=1:=rfl
@[simp]lemma bc(p:ℕ×(ℝ→ℝ))(õ:û (ℕ×(ℝ→ℝ))):Ć (p::õ)=(∫x,p.2 x∂Á)*Ć õ:=rfl
lemma Ĭ(ĸ:û (ℕ×(ℝ→ℝ)))(h:∀p∈ĸ,Ô p.2):Ô (Í ĸ):=by induction ĸ with|nil=>exact Ċ|cons p õ ih=>have hp:Ô p.2:=h p (by simp);have hr:Ô (Í õ):=ih (fun q hq=>h q (by simp[hq]));show Ô fun x=>p.2 (Ü p.1 x)*Í õ (Ü p.1 x);exact(hp.comp (Γ p.1)).mul (hr.comp (Γ p.1))
lemma œ(ĸ:û (ℕ×(ℝ→ℝ)))(h0:∀p∈ĸ,Û p.2):Û (Í ĸ):=by induction ĸ with|nil=>intro x _;simp|cons p õ ih=>intro x hx;have hy:Ü p.1 x∈Ø (0:ℝ) 1:=cg _ hx;exact ß (h0 p (by simp) hy) (ih (fun q hq=>h0 q (by simp[hq])) hy)
lemma Ϲ(ĸ:û (ℕ×(ℝ→ℝ))){A:ℝ}(h0:∀p∈ĸ,Û p.2)(hA:∀p∈ĸ,Ý A p.2):Ý (A^ĸ.length) (Í ĸ):=by
 induction ĸ with
 |nil=>intro x _;simp
 |cons p õ ih=>
  intro x hx;have hy:Ü p.1 x∈Ø (0:ℝ) 1:=cg _ hx;have h1:p.2 (Ü p.1 x)≤A:=hA p (by simp) hy;have h4:0≤p.2 (Ü p.1 x):=h0 p (by simp) hy;have h2:Í õ (Ü p.1 x)≤A^õ.length:=ih (fun q hq=>h0 q (by simp[hq])) (fun q hq=>hA q (by simp[hq])) hy;have h3:0≤Í õ (Ü p.1 x):=œ õ (fun q hq=>h0 q (by simp[hq])) hy;have fb:p.2 (Ü p.1 x)*Í õ (Ü p.1 x)≤A^(õ.length+1):=by
   calc p.2 (Ü p.1 x)*Í õ (Ü p.1 x)≤A*A^õ.length:=ī h1 h2 h3 (h4.trans h1)
   _=A^(õ.length+1):=by ring
  simpa using fb
lemma rh{A K:ℝ}(hK:0≤K)(M:ℕ):∀ĸ:û (ℕ×(ℝ→ℝ)),(∀p∈ĸ,Ô p.2)→(∀p∈ĸ,Û p.2)→(∀p∈ĸ,Ý A p.2)→(∀p∈ĸ,ë K p.2)→(∀p∈ĸ,M≤p.1)→∀φ:ℝ→ℝ,Ô φ→Û φ→Ý A φ→ë K φ→|(∫x,φ x*Í ĸ x∂Á)-(∫x,φ x∂Á)*Ć ĸ|≤(ĸ.length:ℝ)*((527/540:ℝ)^M*K*A^ĸ.length):=by
 intro ĸ;induction ĸ with
 |nil=>intro _ _ _ _ _ φ _ _ _ _;simp
 |cons p õ ih=>
  intro hM h0 Kx Kr eg φ z3 tF wY Hq;have v3:∀q∈õ,Ô q.2:=fun q hq=>hM q (by simp[hq]);have v4:∀q∈õ,Û q.2:=fun q hq=>h0 q (by simp[hq]);have BG:∀q∈õ,Ý A q.2:=fun q hq=>Kx q (by simp[hq]);have HT:∀q∈õ,ë K q.2:=fun q hq=>Kr q (by simp[hq]);have BF:∀q∈õ,M≤q.1:=fun q hq=>eg q (by simp[hq]);have ON:Ô p.2:=hM p (by simp);have Mw:Û p.2:=h0 p (by simp);have QH:Ý A p.2:=Kx p (by simp);have Vk:ë K p.2:=Kr p (by simp);have Vd:M≤p.1:=eg p (by simp);have eN:(0:ℝ)∈Ø (0:ℝ) 1:=by norm_num
  have t8:0≤A:=(Mw eN).trans (QH eN);have hE:(0:ℝ)≤(527/540:ℝ)^M*K:=ß (by positivity) hK;have LW:(0:ℝ)≤A^õ.length:=c8 t8 _;obtain⟨G,t4⟩:∃G:ℝ→ℝ,G=fun y=>p.2 y*Í õ y:=⟨_,rfl⟩;have i4:∀y,G y=p.2 y*Í õ y:=fun y=>by rw[t4]
  have Sd:Ô G:=by rw[t4];exact ON.mul (Ĭ õ v3)
  have NU:Û G:=by intro y hy;rw[i4];exact ß (Mw hy) (œ õ v4 hy)
  have Sg:Ý (A^(õ.length+1)) G:=by
   intro y hy;rw[i4];calc p.2 y*Í õ y≤A*A^õ.length:=ī (QH hy) (Ϲ õ v4 BG hy) (œ õ v4 hy) t8
   _=A^(õ.length+1):=by ring
  have Nd:∀x:ℝ,Í (p::õ) x=G (Ü p.1 x):=by intro x;rw[i4];rfl
  have Ŏ:(∫x,φ x*Í (p::õ) x∂Á)=∫y,((î^[p.1]) φ y)*G y∂Á:=by simp_rw[Nd];exact ğ z3 Sd tF wY p.1
  have Hr:ł φ Á:=by refine ē z3.aestronglyMeasurable A ?_;filter_upwards[ï]with x hx;have EI:x∈Ø (0:ℝ) 1:=⟨hx.1.le,hx.2⟩;rw[à,æ (tF EI)];exact wY EI
  have wG:0≤∫x,φ x∂Á:=by apply Em;filter_upwards[ï]with x hx;exact tF ⟨hx.1.le,hx.2⟩
  have M7:∀ᵐx∂Á,φ x≤A:=by filter_upwards[ï]with x hx;exact wY ⟨hx.1.le,hx.2⟩
  have VI:(∫x,φ x∂Á)≤A:=by simpa using cY Hr (g8 A) M7
  have zH:ł G Á:=by refine ē Sd.aestronglyMeasurable (A^(õ.length+1)) ?_;filter_upwards[ï]with y hy;have f4:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;rw[à,æ (NU f4)];exact Sg f4
  have Do:ł ((î^[p.1]) φ) Á:=Ÿ z3 tF wY p.1;have OU:=Ř tF wY p.1;have nj:ł (fun y=>((î^[p.1]) φ y)*G y) Á:=by refine ē (Do.aestronglyMeasurable.mul Sd.aestronglyMeasurable) (A*A^(õ.length+1)) ?_;filter_upwards[ï]with y hy;have f4:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;rw[à,Ĳ,æ (OU.1 f4),æ (NU f4)];exact ī (OU.2 f4) (Sg f4) (NU f4) t8
  have IU:ł (fun y=>(∫x,φ x∂Á)*G y) Á:=zH.const_mul _;have ś:(∫y,((î^[p.1]) φ y)*G y∂Á)-(∫x,φ x∂Á)*(∫y,G y∂Á)=∫y,(((î^[p.1]) φ y)-(∫x,φ x∂Á))*G y∂Á:=by rw[←ĝ,←fi nj IU];exact Ď (ä fun y=>by ring)
  have Fy:|∫y,(((î^[p.1]) φ y)-(∫x,φ x∂Á))*G y∂Á|≤(527/540:ℝ)^M*K*A^(õ.length+1):=by
   have hb:∀ᵐy∂Á,‖(((î^[p.1]) φ y)-(∫x,φ x∂Á))*G y‖≤(527/540:ℝ)^M*K*A^(õ.length+1):=by filter_upwards[ï]with y hy;have f4:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;have h1:|((î^[p.1]) φ y)-(∫x,φ x∂Á)|≤(527/540:ℝ)^p.1*K:=aJ hK z3 tF wY Hq p.1 f4;have h2:(527/540:ℝ)^p.1≤(527/540:ℝ)^M:=l3 (by norm_num) (by norm_num) Vd;have h3:|((î^[p.1]) φ y)-(∫x,φ x∂Á)|≤(527/540:ℝ)^M*K:=h1.trans (Î h2 hK);rw[à,Ĳ,æ (NU f4)];exact ī h3 (Sg f4) (NU f4) hE
   simpa using aP hb
  have Eb:=ih v3 v4 BG HT BF p.2 ON Mw QH Vk;have Sb:(∫y,G y∂Á)=∫x,p.2 x*Í õ x∂Á:=by simp only[i4]
  have gW:(∫x,φ x*Í (p::õ) x∂Á)-(∫x,φ x∂Á)*Ć (p::õ)=((∫y,((î^[p.1]) φ y)*G y∂Á)-(∫x,φ x∂Á)*(∫y,G y∂Á))+(∫x,φ x∂Á)*((∫y,G y∂Á)-(∫x,p.2 x∂Á)*Ć õ):=by rw[Ŏ,bc];ring
  have p7:|(∫x,φ x*Í (p::õ) x∂Á)-(∫x,φ x∂Á)*Ć (p::õ)|≤((527/540:ℝ)^M*K*A^(õ.length+1))+(∫x,φ x∂Á)*((õ.length:ℝ)*((527/540:ℝ)^M*K*A^õ.length)):=by
   rw[gW];refine(ah _ _).trans (Ĝ ?_ ?_);·rw[ś];exact Fy
   ·rw[Ĳ,æ wG];refine È ?_ wG;rw[Sb];exact Eb
  refine p7.trans ?_;have lk:(∫x,φ x∂Á)*((õ.length:ℝ)*((527/540:ℝ)^M*K*A^õ.length))≤A*((õ.length:ℝ)*((527/540:ℝ)^M*K*A^õ.length)):=Î VI (ß (Ħ _) (ß hE LW));have tR:((527/540:ℝ)^M*K*A^(õ.length+1))+A*((õ.length:ℝ)*((527/540:ℝ)^M*K*A^õ.length))=((õ.length:ℝ)+1)*((527/540:ℝ)^M*K*A^(õ.length+1)):=by ring
  have:((527/540:ℝ)^M*K*A^(õ.length+1))+(∫x,φ x∂Á)*((õ.length:ℝ)*((527/540:ℝ)^M*K*A^õ.length))≤((õ.length:ℝ)+1)*((527/540:ℝ)^M*K*A^(õ.length+1)):=by rw[←tR];linarith only[lk]
  simpa using this
def ψ(S:b0 ℝ)(F:ℝ→ℝ):ℝ:=(∫x in S,F x∂Á)/(Á S).toReal
def mW(S:b0 ℝ)(d:ℕ)(φ:ℝ→ℝ):Prop:=∀F:ℝ→ℝ,Ô F→ψ S (fun α=>F (Ü d α))=∫y,φ y*F y∂Á
lemma jU{S:b0 ℝ}{d:ℕ}{A K:ℝ}(hK:0≤K)(M:ℕ){φ:ℝ→ℝ}(z3:Ô φ)(tF:Û φ)(wY:Ý A φ)(Hq:ë K φ)(EB:(∫x,φ x∂Á)=1)(uJ:mW S d φ)(ĸ:û (ℕ×(ℝ→ℝ)))(hM:∀p∈ĸ,Ô p.2)(h0:∀p∈ĸ,Û p.2)(Kx:∀p∈ĸ,Ý A p.2)(Kr:∀p∈ĸ,ë K p.2)(eg:∀p∈ĸ,M≤p.1):|ψ S (fun α=>Í ĸ (Ü d α))-Ć ĸ|≤(ĸ.length:ℝ)*((527/540:ℝ)^M*K*A^ĸ.length):=by have th:=uJ (Í ĸ) (Ĭ ĸ hM);rw[th];have:=rh (A:=A) (K:=K) hK M ĸ hM h0 Kx Kr eg φ z3 tF wY Hq;rwa[EB,ŵ]at this
def Ο(a b y:ℝ):ℝ:=(1+y)/((1+a*y)*(1+b*y))
lemma i0(a b:ℝ):Ô (Ο a b):=by unfold Ο;fun_prop
lemma cS{a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(hb:b∈Ø (0:ℝ) 1){y:ℝ}(hy:y∈Ø (0:ℝ) 1):1/4≤Ο a b y∧Ο a b y≤2:=by
 obtain⟨vq,xs⟩:=ha;obtain⟨mJ,lX⟩:=hb;obtain⟨tH,sW⟩:=hy;have xr:(0:ℝ)≤a*y:=ß vq tH;have As:(0:ℝ)≤b*y:=ß mJ tH;have Rm:a*y≤1:=by nlinarith only[xs,vq,sW]
 have M_:b*y≤1:=by nlinarith only[lX,mJ,sW]
 have hd:(0:ℝ)<(1+a*y)*(1+b*y):=by nlinarith only[xr,As]
 have VF:(1+a*y)*(1+b*y)≤4:=by nlinarith only[ß xr (gs.mpr M_),Rm,M_,xr]
 constructor;·rw[Ο,ϭ hd];nlinarith only[tH,VF]
 ·rw[Ο,ϓ hd];nlinarith only[sW,xr,As]
lemma o4{a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(hb:b∈Ø (0:ℝ) 1):ë 6 (Ο a b):=by
 obtain⟨vq,xs⟩:=ha;obtain⟨mJ,lX⟩:=hb;intro y hy z hz;obtain⟨tH,sW⟩:=hy;obtain⟨z7,EF⟩:=hz;have xr:(0:ℝ)≤a*y:=ß vq tH;have As:(0:ℝ)≤b*y:=ß mJ tH;have I2:(0:ℝ)≤a*z:=ß vq z7;have IW:(0:ℝ)≤b*z:=ß mJ z7;have p1:(0:ℝ)<1+a*y:=by linarith
 have p2:(0:ℝ)<1+b*y:=by linarith
 have p3:(0:ℝ)<1+a*z:=by linarith
 have p4:(0:ℝ)<1+b*z:=by linarith
 have os:Ο a b y-Ο a b z=((y-z)*(1-(a+b)-a*b*(y+z)-a*b*y*z))/(((1+a*y)*(1+b*y))*((1+a*z)*(1+b*z))):=by unfold Ο;field_simp;ring
 have hD:(1:ℝ)≤((1+a*y)*(1+b*y))*((1+a*z)*(1+b*z)):=by nlinarith only[ß xr As,ß I2 IW,ß (ß xr As) (ß I2 IW),xr,As,I2,IW]
 have zI:(0:ℝ)<((1+a*y)*(1+b*y))*((1+a*z)*(1+b*z)):=ý sg hD;have hE:|1-(a+b)-a*b*(y+z)-a*b*y*z|≤4:=by
  have Np:(0:ℝ)≤a*b:=ß vq mJ;have FC:a*b≤1:=by nlinarith only[xs,vq,lX]
  have Li:(0:ℝ)≤y*z:=ß tH z7;have Lh:y*z≤1:=by nlinarith only[sW,tH,EF]
  have h1:a*b*(y+z)≤2:=by nlinarith only[Î FC (yY tH z7),sW,EF,FC,tH,z7]
  have h2:a*b*y*z≤1:=by nlinarith only[ī FC Lh Li ľ,FC,Lh,Li]
  have SG:(0:ℝ)≤a*b*(y+z):=ß Np (yY tH z7);have TR:(0:ℝ)≤a*b*y*z:=ß (ß Np tH) z7;rw[gv];constructor<;>linarith
 rw[os,lK,Ĳ,ű zI,ϓ zI];nlinarith only[È hE (ÿ (y-z)),ÿ (y-z),ß (ÿ (y-z)) (gs.mpr hD),hE,hD]
lemma ou{a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(hb:b∈Ø (0:ℝ) 1):ł (Ο a b) Á:=by refine ē (i0 a b).aestronglyMeasurable 2 ?_;filter_upwards[ï]with y hy;have h:=cS ha hb (⟨hy.1.le,hy.2⟩:y∈Ø (0:ℝ) 1);rw[à,æ (by linarith[h.1])];exact h.2
def dt(a b:ℝ):ℝ:=∫z,Ο a b z∂Á
lemma ed{a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(hb:b∈Ø (0:ℝ) 1):1/4≤dt a b∧dt a b≤2:=by
 have hint:=ou ha hb;constructor
 ·have GS:∀ᵐy∂Á,(1/4:ℝ)≤Ο a b y:=by filter_upwards[ï]with y hy;exact(cS ha hb (⟨hy.1.le,hy.2⟩:y∈Ø (0:ℝ) 1)).1
  simpa[dt]using cY (g8 (1/4:ℝ)) hint GS
 ·have GS:∀ᵐy∂Á,Ο a b y≤(2:ℝ):=by filter_upwards[ï]with y hy;exact(cS ha hb (⟨hy.1.le,hy.2⟩:y∈Ø (0:ℝ) 1)).2
  simpa[dt]using cY hint (g8 (2:ℝ)) GS
def Μ(a b:ℝ):ℝ→ℝ:=fun y=>Ο a b y/dt a b
lemma ii(a b:ℝ):Ô (Μ a b):=(i0 a b).div_const _
lemma li{a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(hb:b∈Ø (0:ℝ) 1):Û (Μ a b):=by intro y hy;have h:=cS ha hb hy;have hZ:=ed ha hb;exact ag (by linarith[h.1]) (by linarith[hZ.1])
lemma o5{a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(hb:b∈Ø (0:ℝ) 1):Ý 8 (Μ a b):=by
 intro y hy;have h:=cS ha hb hy;have hZ:=ed ha hb;have I8:(0:ℝ)<dt a b:=by linarith[hZ.1]
 rw[Μ,ϓ I8];nlinarith only[h.2,hZ.1,h,hZ]
lemma or{a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(hb:b∈Ø (0:ℝ) 1):ë 24 (Μ a b):=by
 intro y hy z hz;have hZ:=ed ha hb;have I8:(0:ℝ)<dt a b:=by linarith[hZ.1]
 have tP:=o4 ha hb hy hz;have th:Μ a b y-Μ a b z=(Ο a b y-Ο a b z)/dt a b:=by simp only[Μ];ring
 rw[th,lK,ű I8,ϓ I8];nlinarith only[ÿ (y-z),hZ.1,tP,hZ]
lemma kV{a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(hb:b∈Ø (0:ℝ) 1):(∫y,Μ a b y∂Á)=1:=by have hZ:=ed ha hb;have I8:dt a b≠0:=Ń (by linarith[hZ.1]);simp only[Μ];rw[u5];exact yW I8
lemma Ť:∀ᵐy∂Á,y∈Ä (0:ℝ) 1:=by
 have h1:Á {(1:ℝ)}=0:=by rw[Ĵ];exact dG volume ŕ (by simp)
 have h2:∀ᵐy∂Á,y≠(1:ℝ):=by rw[wx];simpa using h1
 filter_upwards[ï,h2]with y hy sW;exact⟨hy.1,ϋ hy.2 sW⟩
end A4
namespace C9
open A0 A4
lemma kZ{q:ℕ}(hq:0<q){y:ℝ}(hy:y∈Ä (0:ℝ) 1):Ã q y∈Ä (0:ℝ) 1:=by
 have mn:(1:ℝ)≤q:=by exact_mod_cast hq
 have bh:(0:ℝ)<(q:ℝ)+y:=by linarith[hy.1]
 constructor;·exact oI.mpr bh
 ·rw[Ã,div_lt_one bh];linarith[hy.1]
lemma no{F G:ℝ→ℝ}(h:∀z∈Ä (0:ℝ) 1,F z=G z){y:ℝ}(hy:y∈Ä (0:ℝ) 1):î F y=î G y:=by unfold î;refine q3 fun n=>?_;rw[h _ (kZ (q:=n+1) (by omega) hy)]
lemma iM{F G:ℝ→ℝ}(h:∀z∈Ä (0:ℝ) 1,F z=G z)(d:ℕ){y:ℝ}(hy:y∈Ä (0:ℝ) 1):(î^[d]) F y=(î^[d]) G y:=by induction d generalizing F G with|zero=>exact h y hy|succ d ih=>rw[υ,υ];exact ih (fun z hz=>no h hz)
lemma kl{q r:ℕ}(hq:0<q)(hr:0<r){x:ℝ}(AS:x∈ð q)(Ke:x∈ð r):q=r:=by have hu:=ū q hq AS;have h1:=(ó hu q hq).2 AS;have h2:=(ó hu r hr).2 Ke;have:(q:ℤ)=(r:ℤ):=h1.symm.trans h2;exact_mod_cast this
lemma kf(q:ℕ)(hq:0<q)(v:û ℕ)(g:ℝ→ℝ){y:ℝ}(hy:y∈Ä (0:ℝ) 1):î (fun x=>(À (q::v)).indicator (fun _=>(1:ℝ)) x*g x) y=Ê q y*((À v).indicator (fun _=>(1:ℝ)) y*g (Ã q y)):=by
 have Bk:y∈Ba (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;have f7:∀n:ℕ,n≠q-1→Ê (n+1) y*((À (q::v)).indicator (fun _=>(1:ℝ)) (Ã (n+1) y)*g (Ã (n+1) y))=0:=by
  intro n hn;have p5:Ã (n+1) y∉À (q::v):=by intro aL;have h1:Ã (n+1) y∈ð (n+1):=ě Bk (n+1) (by omega);have h2:Ã (n+1) y∈ð q:=aL.1;have:=kl (by omega:0<n+1) hq h1 h2;omega
  rw[ì p5];ring
 unfold î;rw[tsum_eq_single (q-1) f7];have uK:q-1+1=q:=by omega
 rw[uK];have Ch:Ã q y∈ð q:=ě Bk q hq;have Cn:í (Ã q y)=y:=bM Bk q hq;by_cases hv:y∈À v
 ·have aL:Ã q y∈À (q::v):=by refine⟨Ch,?_⟩;show í (Ã q y)∈À v;rw[Cn];exact hv
  rw[ñ aL,ñ hv]
 ·have p5:Ã q y∉À (q::v):=by intro aL;apply hv;have:í (Ã q y)∈À v:=aL.2;rwa[Cn]at this
  rw[ì p5,ì hv]
def eo:û ℕ→ℝ→ℝ|[],_=>1|q::v,y=>Ê q (Â v y)*eo v y
@[simp]lemma Ef(y:ℝ):eo [] y=1:=rfl
@[simp]lemma uh(q:ℕ)(v:û ℕ)(y:ℝ):eo (q::v) y=Ê q (Â v y)*eo v y:=rfl
lemma i9(w:û ℕ)(hw:∀q∈w,0<q)(g:ℝ→ℝ){y:ℝ}(hy:y∈Ä (0:ℝ) 1):(î^[w.length]) (fun x=>(À w).indicator (fun _=>(1:ℝ)) x*g x) y=eo w y*g (Â w y):=by
 induction w generalizing g y with
 |nil=>have aL:y∈À ([]:û ℕ):=⟨hy.1.le,hy.2⟩;simp[ñ aL,Â]
 |cons q v ih=>
  have hq:0<q:=hw q (by simp);have hv:∀r∈v,0<r:=fun r hr=>hw r (by simp[hr]);have Ŵ:(q::v).length=v.length+1:=rfl;rw[Ŵ,υ];have Ŏ:∀z∈Ä (0:ℝ) 1,î (fun x=>(À (q::v)).indicator (fun _=>(1:ℝ)) x*g x) z=(À v).indicator (fun _=>(1:ℝ)) z*(Ê q z*g (Ã q z)):=by intro z hz;rw[kf q hq v g hz];ring
  rw[iM Ŏ v.length hy,ih hv (fun z=>Ê q z*g (Ã q z)) hy];show eo v y*_=Ê q (Â v y)*eo v y*g (Ã q (Â v y));ring
lemma e6(w:û ℕ)(hw:∀q∈w,0<q){y:ℝ}(hy:y∈Ä (0:ℝ) 1):(î^[w.length]) ((À w).indicator (fun _=>(1:ℝ))) y=eo w y:=by have h:=i9 w hw (fun _=>(1:ℝ)) hy;simpa using h
structure WU where
 P:ℝ
 P':ℝ
 Q:ℝ
 Q':ℝ
def bJ:û ℕ→WU|[]=>⟨0,1,1,0⟩|q::v=>⟨(bJ v).Q,(bJ v).Q',(q:ℝ)*(bJ v).Q+(bJ v).P,(q:ℝ)*(bJ v).Q'+(bJ v).P'⟩
@[simp]lemma z0:(bJ []).P=0:=rfl
@[simp]lemma x7:(bJ []).P'=1:=rfl
@[simp]lemma zZ:(bJ []).Q=1:=rfl
@[simp]lemma x6:(bJ []).Q'=0:=rfl
@[simp]lemma qM(q:ℕ)(v:û ℕ):(bJ (q::v)).P=(bJ v).Q:=rfl
@[simp]lemma o0(q:ℕ)(v:û ℕ):(bJ (q::v)).P'=(bJ v).Q':=rfl
@[simp]lemma qL(q:ℕ)(v:û ℕ):(bJ (q::v)).Q=(q:ℝ)*(bJ v).Q+(bJ v).P:=rfl
@[simp]lemma oZ(q:ℕ)(v:û ℕ):(bJ (q::v)).Q'=(q:ℝ)*(bJ v).Q'+(bJ v).P':=rfl
lemma x5(w:û ℕ)(hw:∀q∈w,0<q):0≤(bJ w).P∧0≤(bJ w).P'∧0<(bJ w).Q∧0≤(bJ w).Q'∧(bJ w).Q'≤(bJ w).Q∧(bJ w).Q'+(bJ w).P'≤(bJ w).Q+(bJ w).P:=by
 induction w with
 |nil=>norm_num
 |cons q v ih=>
  have hq:0<q:=hw q (by simp);have mn:(1:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  obtain⟨hP,TE,hQ,OT,RW,gW⟩:=ih (fun r hr=>hw r (by simp[hr]));have f7:(q:ℝ)*(bJ v).Q'+(bJ v).P'≤(q:ℝ)*(bJ v).Q+(bJ v).P:=by nlinarith[ß (gs.mpr mn) (gs.mpr RW)]
  simp only[qM,o0,qL,oZ];exact⟨hQ.le,OT,by nlinarith,by nlinarith,f7,by linarith⟩
lemma lf{w:û ℕ}(hw:∀q∈w,0<q){y:ℝ}(hy:0≤y):0<(bJ w).Q+(bJ w).Q'*y:=by obtain⟨_,_,hQ,OT,_,_⟩:=x5 w hw;nlinarith
lemma qK{w:û ℕ}(hw:∀q∈w,0<q){y:ℝ}(hy:0≤y):0<((bJ w).Q+(bJ w).P)+((bJ w).Q'+(bJ w).P')*y:=by obtain⟨hP,TE,hQ,OT,_,_⟩:=x5 w hw;nlinarith
lemma jo{t X N:ℝ}(hN:N≠0):t+X/N=(t*N+X)/N:=by rw[add_div,TW,yW hN,Ϝ]
lemma np(w:û ℕ)(hw:∀q∈w,0<q){y:ℝ}(hy:0≤y):Â w y=((bJ w).P+(bJ w).P'*y)/((bJ w).Q+(bJ w).Q'*y):=by
 induction w with
 |nil=>simp[Â]
 |cons q v ih=>
  have hv:∀r∈v,0<r:=fun r hr=>hw r (by simp[hr]);have hN:(0:ℝ)<(bJ v).Q+(bJ v).Q'*y:=lf hv hy;have Kp:(0:ℝ)<(bJ (q::v)).Q+(bJ (q::v)).Q'*y:=lf hw hy;have ND:(bJ v).Q+(bJ v).Q'*y≠0:=Ń hN;have bh:(q:ℝ)+((bJ v).P+(bJ v).P'*y)/((bJ v).Q+(bJ v).Q'*y)=((q:ℝ)*(bJ v).Q+(bJ v).P+((q:ℝ)*(bJ v).Q'+(bJ v).P')*y)/((bJ v).Q+(bJ v).Q'*y):=by rw[jo ND];congr 1;ring
  show Ã q (Â v y)=_;rw[Ã,ih hv,bh,F4];simp only[qM,o0,qL,oZ]
lemma wW{N M JQ JR u qr z:ℝ}(hN:N≠0)(hM:M≠0)(TF:JQ≠0)(TG:JR≠0)(h1:1+u=M/N)(h2:qr+u=JQ/N)(h3:qr+u+1=JR/N):(1+u)/((qr+u)*(qr+u+1))*(z/(M*N))=z/(JR*JQ):=by rw[h3,h2,h1];field_simp
lemma sc(w:û ℕ)(hw:∀q∈w,0<q){y:ℝ}(hy:0≤y):eo w y=(1+y)/((((bJ w).Q+(bJ w).P)+((bJ w).Q'+(bJ w).P')*y)*((bJ w).Q+(bJ w).Q'*y)):=by
 induction w with
 |nil=>
  have h:((1:ℝ)+y)≠0:=by linarith
  show(1:ℝ)=_;simp only[z0,x7,zZ,x6];rw[show((1:ℝ)+0+(0+1)*y)*(1+0*y)=1+y by ring,yW h]
 |cons q v ih=>
  have hq:0<q:=hw q (by simp);have hv:∀r∈v,0<r:=fun r hr=>hw r (by simp[hr]);set m:=bJ v with hm;have hN:(0:ℝ)< m.Q+m.Q'*y:=lf hv hy;have hM:(0:ℝ)<(m.Q+m.P)+(m.Q'+m.P')*y:=qK hv hy;have Kp:(0:ℝ)<((q:ℝ)*m.Q+m.P)+((q:ℝ)*m.Q'+m.P')*y:=by have:=lf hw hy;simpa using this
  have Wa:(0:ℝ)<(((q:ℝ)*m.Q+m.P)+m.Q)+(((q:ℝ)*m.Q'+m.P')+m.Q')*y:=by have:=qK hw hy;simpa using this
  have ND:m.Q+m.Q'*y≠0:=Ń hN;have hu:Â v y=(m.P+m.P'*y)/(m.Q+m.Q'*y):=np v hv hy;have h1:1+Â v y=((m.Q+m.P)+(m.Q'+m.P')*y)/(m.Q+m.Q'*y):=by rw[hu,jo ND];congr 1;ring
  have h2:(q:ℝ)+Â v y=(((q:ℝ)*m.Q+m.P)+((q:ℝ)*m.Q'+m.P')*y)/(m.Q+m.Q'*y):=by rw[hu,jo ND];congr 1;ring
  have h3:(q:ℝ)+Â v y+1=((((q:ℝ)*m.Q+m.P)+m.Q)+(((q:ℝ)*m.Q'+m.P')+m.Q')*y)/(m.Q+m.Q'*y):=by
   have D6:(q:ℝ)+Â v y+1=((q:ℝ)+1)+Â v y:=by ring
   rw[D6,hu,jo ND];congr 1;ring
  rw[uh,ih hv,Ê];simp only[qM,o0,qL,oZ];exact wW (Ń hN) (Ń hM) (Ń Kp) (Ń Wa) h1 h2 h3
lemma x_{Q R N M z:ℝ}(hQ:Q≠0)(hR:R≠0)(hN:N≠0)(hM:M≠0):z/(M*N)=1/(Q*R)*(z/(N/Q*(M/R))):=by field_simp
lemma nr(w:û ℕ)(hw:∀q∈w,0<q):∃a b c:ℝ,a∈Ø (0:ℝ) 1∧b∈Ø (0:ℝ) 1∧0<c∧∀y:ℝ,0≤y→eo w y=c*Ο a b y:=by
 obtain⟨hP,TE,hQ,OT,RW,gW⟩:=x5 w hw;have RX:(0:ℝ)<(bJ w).Q+(bJ w).P:=by linarith
 refine⟨(bJ w).Q'/(bJ w).Q,((bJ w).Q'+(bJ w).P')/((bJ w).Q+(bJ w).P),1/((bJ w).Q*((bJ w).Q+(bJ w).P)),⟨by positivity,?_⟩,⟨by positivity,?_⟩,by positivity,?_⟩;·rw[jr hQ];exact RW
 ·rw[jr RX];exact gW
 ·intro y hy;have hN:(0:ℝ)<(bJ w).Q+(bJ w).Q'*y:=lf hw hy;have hM:(0:ℝ)<(bJ w).Q+(bJ w).P+((bJ w).Q'+(bJ w).P')*y:=qK hw hy;have e1:1+(bJ w).Q'/(bJ w).Q*y=((bJ w).Q+(bJ w).Q'*y)/(bJ w).Q:=by rw[uq,jo (Ń hQ)];congr 1;ring
  have e2:1+((bJ w).Q'+(bJ w).P')/((bJ w).Q+(bJ w).P)*y=((bJ w).Q+(bJ w).P+((bJ w).Q'+(bJ w).P')*y)/((bJ w).Q+(bJ w).P):=by rw[uq,jo (Ń RX)];congr 1;ring
  rw[sc w hw hy,Ο,e1,e2];exact x_ (Ń hQ) (Ń RX) (Ń hN) (Ń hM)
lemma Ť:∀ᵐy∂Á,y∈Ä (0:ℝ) 1:=by
 have h1:Á {(1:ℝ)}=0:=by rw[Ĵ];exact dG volume ŕ (by simp)
 have h2:∀ᵐy∂Á,y≠(1:ℝ):=by rw[wx];simpa using h1
 filter_upwards[ï,h2]with y hy sW;exact⟨hy.1,ϋ hy.2 sW⟩
lemma fO(w:û ℕ)(hw:∀q∈w,0<q):∃a b:ℝ,a∈Ø (0:ℝ) 1∧b∈Ø (0:ℝ) 1∧∀y∈Ä (0:ℝ) 1,(î^[w.length]) ((À w).indicator (fun _=>(1:ℝ))) y=(Á (À w)).toReal*Μ a b y:=by
 obtain⟨a,b,c,ha,hb,hc,vk⟩:=nr w hw;refine⟨a,b,ha,hb,?_⟩;have xR:ü (À w):=Ó w;have CJ:Ô ((À w).indicator (fun _=>(1:ℝ))):=Ċ.indicator xR;have jZ:Û ((À w).indicator (fun _=>(1:ℝ))):=fun x _=>AN (fun _ _=>ľ) x;have zt:Ý 1 ((À w).indicator (fun _=>(1:ℝ))):=by
  intro x _;by_cases hx:x∈À w;·simp[ñ hx]
  ·simp[ì hx]
 have tN:(∫y,(î^[w.length]) ((À w).indicator (fun _=>(1:ℝ))) y∂Á)=(Á (À w)).toReal:=by have h:=ğ CJ (Ċ:Ô (fun _:ℝ=>(1:ℝ))) jZ zt w.length;simp only[Ϝ]at h;rw[←h,ω (1:ℝ) xR];simp[ħ]
 have hZ:=ed ha hb;have I8:(0:ℝ)<dt a b:=by linarith[hZ.1]
 have hint:(∫y,(î^[w.length]) ((À w).indicator (fun _=>(1:ℝ))) y∂Á)=c*dt a b:=by rw[dt,←ĝ];refine Ď ?_;filter_upwards[Ť]with y hy;rw[e6 w hw hy,vk y hy.1.le]
 have VG:c*dt a b=(Á (À w)).toReal:=by rw[←hint,tN]
 intro y hy;rw[e6 w hw hy,vk y hy.1.le,←VG,Μ];field_simp
lemma io{S:b0 ℝ}(hS:ü S){d:ℕ}(Nv:0<(Á S).toReal){a b:ℝ}(vk:∀y∈Ä (0:ℝ) 1,(î^[d]) (S.indicator (fun _=>(1:ℝ))) y=(Á S).toReal*Μ a b y):mW S d (Μ a b):=by
 intro F hF;set f:ℝ→ℝ:=S.indicator (fun _=>(1:ℝ))with hf;have CJ:Ô f:=Ċ.indicator hS;have jZ:Û f:=fun x _=>AN (fun _ _=>ľ) x;have zt:Ý 1 f:=by
  intro x _;by_cases hx:x∈S;·simp[hf,ñ hx]
  ·simp[hf,ì hx]
 have yt:∀x:ℝ,f x*F (Ü d x)=S.indicator (fun z=>F (Ü d z)) x:=by
  intro x;by_cases hx:x∈S;·simp[hf,ñ hx]
  ·simp[hf,ì hx]
 have h1:(∫x in S,F (Ü d x)∂Á)=∫x,f x*F (Ü d x)∂Á:=by simp_rw[yt];exact(J6 hS).symm
 have h2:(∫x,f x*F (Ü d x)∂Á)=∫y,((î^[d]) f y)*F y∂Á:=ğ CJ hF jZ zt d;have h3:(∫y,((î^[d]) f y)*F y∂Á)=(Á S).toReal*∫y,Μ a b y*F y∂Á:=by rw[←ĝ];refine Ď ?_;filter_upwards[Ť]with y hy;rw[vk y hy];ring
 rw[ψ,h1,h2,h3,l4,TW,yW (Ń Nv),Ϝ]
lemma el(w:û ℕ)(hw:∀q∈w,0<q)(ö:0<(Á (À w)).toReal):∃a b:ℝ,a∈Ø (0:ℝ) 1∧b∈Ø (0:ℝ) 1∧mW (À w) w.length (Μ a b):=by obtain⟨a,b,ha,hb,vk⟩:=fO w hw;exact⟨a,b,ha,hb,io (Ó w) ö vk⟩
lemma x9(w:û ℕ)(hw:∀q∈w,0<q)(ö:0<(Á (À w)).toReal)(A K:ℝ)(WI:8≤A)(Wj:24≤K)(M:ℕ)(ĸ:û (ℕ×(ℝ→ℝ)))(hM:∀p∈ĸ,Ô p.2)(h0:∀p∈ĸ,Û p.2)(Kx:∀p∈ĸ,Ý A p.2)(Kr:∀p∈ĸ,ë K p.2)(eg:∀p∈ĸ,M≤p.1):|ψ (À w) (fun α=>Í ĸ (Ü w.length α))-Ć ĸ|≤(ĸ.length:ℝ)*((527/540:ℝ)^M*K*A^ĸ.length):=by obtain⟨a,b,ha,hb,uJ⟩:=el w hw ö;exact jU (by linarith) M (ii a b) (li ha hb) (mK (o5 ha hb) WI) (ke (or ha hb) Wj) (kV ha hb) uJ ĸ hM h0 Kx Kr eg
end C9
namespace B9
open A0 A4
lemma jR:Á≤Ð (1/Å 2)•volume.restrict (Ą (0:ℝ) 1):=by
 have kY:(0:ℝ)<Å 2:=ĳ (by norm_num);have yt:Ô ((Ą (0:ℝ) 1).indicator (1:ℝ→ℝ≥0∞)):=Ċ.indicator ϝ;have f7:∀x:ℝ,ŕ x≤(Ð (1/Å 2)•((Ą (0:ℝ) 1).indicator (1:ℝ→ℝ≥0∞))) x:=by
  intro x;by_cases hx:x∈Ą (0:ℝ) 1;·rw[aV hx];simp only[Pi.smul_apply,ñ hx,Pi.one_apply,dD,Ϝ];apply ż;exact ϒ kY (by nlinarith[hx.1])
  ·simp[ŕ,ì hx]
 calc Á=volume.withDensity ŕ:=Ĵ
 _≤volume.withDensity (Ð (1/Å 2)•((Ą (0:ℝ) 1).indicator (1:ℝ→ℝ≥0∞))):=withDensity_mono (ä f7)
 _=Ð (1/Å 2)•volume.withDensity ((Ą (0:ℝ) 1).indicator (1:ℝ→ℝ≥0∞)):=withDensity_smul _ yt
 _=Ð (1/Å 2)•volume.restrict (Ą (0:ℝ) 1):=by rw[m4 ϝ]
lemma gV{F:ℝ→ℝ}(wj:∀x,0≤F x)(Wq:ť F (Ą (0:ℝ) 1) volume):(∫x,F x∂Á)≤(1/Å 2)*∫x in Ą (0:ℝ) 1,F x:=by
 have hc:Ð (1/Å 2)≠∞:=eF;have Dv:ł F (Ð (1/Å 2)•volume.restrict (Ą (0:ℝ) 1)):=Wq.smul_measure hc;have h:=integral_mono_measure jR (ä wj) Dv;rw[integral_smul_measure]at h;have kY:(0:ℝ)<Å 2:=ĳ (by norm_num);have ö:(0:ℝ)≤1/Å 2:=by positivity
 rwa[Š ö,dD]at h
def ž(δ t:ℝ):ℝ:=max δ (min (1-δ) t)
def Ŋ(δ:ℝ)(g:ℝ→ℝ)(x:ℝ):ℝ:=max 0 ((1/δ)*∫t in x..(x+δ),g (ž δ t))
lemma fd{δ:ℝ}(mj:0<δ)(f3:δ≤1/2)(t:ℝ):ž δ t∈Ä (0:ℝ) 1:=by
 constructor;·exact ý mj (Ă _ _)
 ·rcases uZ (1-δ) t with h|h;·rw[ž,oJ h,q5 (by linarith)];linarith
  ·rw[ž,DQ h];rcases uZ δ t with h2|h2;·rw[q5 h2];linarith
   ·rw[max_eq_left h2];linarith
lemma s4{δ:ℝ}(mj:0<δ)(f3:δ≤1/2)(t:ℝ):ž δ t∈Ø (0:ℝ) 1:=ŋ (fd mj f3 t)
lemma r9{δ:ℝ}:gw (ž δ):=by intro s t PP;exact max_le_max mY (min_le_min mY PP)
lemma s5{δ t:ℝ}(h1:δ≤t)(h2:t≤1-δ):ž δ t=t:=by rw[ž,DQ h2,q5 h1]
def AW(g:ℝ→ℝ):ℝ→ℝ:=variationOnFromTo g (Ä (0:ℝ) 1) (1/2)
def G_(g:ℝ→ℝ):ℝ→ℝ:=AW g-g
lemma pq(g:ℝ→ℝ)(x:ℝ):AW g x-G_ g x=g x:=by simp[G_]
lemma tV:(1/2:ℝ)∈Ä (0:ℝ) 1:=by norm_num
lemma n'{K:ℝ}{g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K):LocallyBoundedVariationOn g (Ä (0:ℝ) 1):=by have:BoundedVariationOn g (Ä (0:ℝ) 1):=ne_of_lt (Α hV eG);exact this.locallyBoundedVariationOn
lemma lz{K:ℝ}{g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K):n1 (AW g) (Ä (0:ℝ) 1):=F1 (n' hV) tV
lemma ly{K:ℝ}{g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K):n1 (G_ g) (Ä (0:ℝ) 1):=F0 (n' hV) tV
lemma q2{K:ℝ}(hK:0≤K){g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K){x:ℝ}(hx:x∈Ä (0:ℝ) 1):|AW g x|≤K:=by
 have fD:∀a b:ℝ,a≤b→(ú g (Ä (0:ℝ) 1∩Ø a b)).toReal≤K:=by intro a b _;have h1:ú g (Ä (0:ℝ) 1∩Ø a b)≤Ð K:=Ñ (eVariationOn.mono g j1) hV;have h2:=κ eF h1;rwa[Š hK]at h2
 rcases uZ (1/2:ℝ) x with h|h;·rw[AW,F2 _ _ h,æ σ];exact fD _ _ h
 ·rw[AW,F3 _ _ h,fV,æ σ];exact fD _ _ h
lemma uj{K:ℝ}(hK:0≤K){g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K)(ov:∀y∈Ä (0:ℝ) 1,|g y|≤K){x:ℝ}(hx:x∈Ä (0:ℝ) 1):|G_ g x|≤2*K:=by
 have h1:=q2 hK hV hx;have h2:=ov x hx;have:G_ g x=AW g x-g x:=rfl;rw[this];calc|AW g x-g x|≤|AW g x|+|g x|:=W5 _ _
 _≤K+K:=Ĝ h1 h2
 _=2*K:=by ring
lemma cn{δ:ℝ}(mj:0<δ)(f3:δ≤1/2){f:ℝ→ℝ}(hf:n1 f (Ä (0:ℝ) 1)):gw (fun t=>f (ž δ t)):=by intro s t PP;exact hf (fd mj f3 s) (fd mj f3 t) (r9 PP)
lemma db{δ K:ℝ}(mj:0<δ)(f3:δ≤1/2){g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K)(a b:ℝ):ĺ (fun t=>g (ž δ t)) volume a b:=by
 have hP:=(cn mj f3 (lz hV)).intervalIntegrable (μ:=volume) (a:=a) (b:=b);have hQ:=(cn mj f3 (ly hV)).intervalIntegrable (μ:=volume) (a:=a) (b:=b);have sz:(fun t=>g (ž δ t))=fun t=>AW g (ž δ t)-G_ g (ž δ t):=by funext t;exact(pq g (ž δ t)).symm
 rw[sz];exact hP.sub hQ
lemma of(δ:ℝ)(g:ℝ→ℝ)(x:ℝ):0≤Ŋ δ g x:=Ă _ _
lemma ui{δ K:ℝ}(mj:0<δ)(f3:δ≤1/2){g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K)(ov:∀y∈Ä (0:ℝ) 1,|g y|≤K)(x:ℝ):|(1/δ)*∫t in x..(x+δ),g (ž δ t)|≤K:=by
 have xq:∀t∈uIoc x (x+δ),‖g (ž δ t)‖≤K:=by intro t _;exact ov _ (fd mj f3 t)
 have h:=ģ xq;rw[Ĳ,æ (by positivity:(0:ℝ)≤1/δ)];have Uq:|x+δ-x|=δ:=by rw[show x+δ-x=δ by ring,ű mj]
 rw[à,Uq]at h;calc(1/δ)*|∫t in x..(x+δ),g (ž δ t)|≤(1/δ)*(K*δ):=È h (by positivity)
 _=K:=by field_simp
lemma sD{δ K:ℝ}(mj:0<δ)(f3:δ≤1/2)(hK:0≤K){g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K)(ov:∀y∈Ä (0:ℝ) 1,|g y|≤K)(x:ℝ):Ŋ δ g x≤K:=by have h:=ui mj f3 hV ov x;exact max_le hK ((gu _).trans h)
lemma lA{δ K:ℝ}(mj:0<δ)(f3:δ≤1/2){g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K)(ov:∀y∈Ä (0:ℝ) 1,|g y|≤K)(x y:ℝ):|Ŋ δ g x-Ŋ δ g y|≤(2*K/δ)*|x-y|:=by
 set f:ℝ→ℝ:=fun t=>g (ž δ t)with hf;have OM:∀a b:ℝ,ĺ f volume a b:=fun a b=>db mj f3 hV a b;have xq:∀t:ℝ,‖f t‖≤K:=fun t=>ov _ (fd mj f3 t);have ś:(∫t in x..(x+δ),f t)-(∫t in y..(y+δ),f t)=(∫t in x..y,f t)+(∫t in(y+δ)..(x+δ),f t):=by
  have h1:(∫t in x..y,f t)+(∫t in y..(y+δ),f t)+(∫t in(y+δ)..(x+δ),f t)=∫t in x..(x+δ),f t:=by rw[ĕ (OM x y) (OM y (y+δ)),ĕ (OM x (y+δ)) (OM (y+δ) (x+δ))]
  linarith[h1]
 have lX:|∫t in x..y,f t|≤K*|x-y|:=by
  have:=ģ (f:=f) (a:=x) (b:=y) (C:=K) (fun t _=>xq t);rw[à]at this;calc|∫t in x..y,f t|≤K*|y-x|:=this
  _=K*|x-y|:=by rw[ku]
 have D':|∫t in(y+δ)..(x+δ),f t|≤K*|x-y|:=by
  have:=ģ (f:=f) (a:=y+δ) (b:=x+δ) (C:=K) (fun t _=>xq t);rw[à]at this;calc|∫t in(y+δ)..(x+δ),f t|≤K*|x+δ-(y+δ)|:=this
  _=K*|x-y|:=by ring_nf
 have fD:|(1/δ)*(∫t in x..(x+δ),f t)-(1/δ)*(∫t in y..(y+δ),f t)|≤(2*K/δ)*|x-y|:=by
  rw[←xU,Ĳ,æ (by positivity:(0:ℝ)≤1/δ),ś];have h3:|(∫t in x..y,f t)+(∫t in(y+δ)..(x+δ),f t)|≤2*K*|x-y|:=by
   calc|(∫t in x..y,f t)+(∫t in(y+δ)..(x+δ),f t)|≤|∫t in x..y,f t|+|∫t in(y+δ)..(x+δ),f t|:=ah _ _
   _≤K*|x-y|+K*|x-y|:=Ĝ lX D'
   _=2*K*|x-y|:=by ring
  calc(1/δ)*|(∫t in x..y,f t)+(∫t in(y+δ)..(x+δ),f t)|≤(1/δ)*(2*K*|x-y|):=È h3 (by positivity)
  _=(2*K/δ)*|x-y|:=by field_simp
 have tP:|max 0 ((1/δ)*∫t in x..(x+δ),f t)-max 0 ((1/δ)*∫t in y..(y+δ),f t)|≤|(1/δ)*(∫t in x..(x+δ),f t)-(1/δ)*(∫t in y..(y+δ),f t)|:=by rw[max_comm 0 ((1/δ)*∫t in x..(x+δ),f t),max_comm 0 ((1/δ)*∫t in y..(y+δ),f t)];exact abs_max_sub_max_le_abs _ _ _
 exact tP.trans fD
lemma kH{δ K:ℝ}(mj:0<δ)(f3:δ≤1/2){g:ℝ→ℝ}(hV:ú g (Ä (0:ℝ) 1)≤Ð K)(ov:∀y∈Ä (0:ℝ) 1,|g y|≤K):Ô (Ŋ δ g):=by have hK:0≤K:=Ñ (ÿ _) (ov _ tV);have hL:LipschitzWith (Real.toNNReal (2*K/δ)) (Ŋ δ g):=Ou (fun x y=>by rw[b8,b8,nw _ (by positivity)];exact lA mj f3 hV ov x y);exact hL.continuous.measurable
lemma lj{f:ℝ→ℝ}{a b C:ℝ}(ny:a≤b)(hf:ĺ f volume a b)(hb:∀x,f x≤C):(∫x in a..b,f x)≤(b-a)*C:=by have h:=fk ny hf py (fun x _=>hb x);rwa[fU,dD]at h
lemma lx{f:ℝ→ℝ}{a b C:ℝ}(ny:a≤b)(hf:ĺ f volume a b)(hb:∀x,C≤f x):(b-a)*C≤∫x in a..b,f x:=by have h:=fk ny py hf (fun x _=>hb x);rwa[fU,dD]at h
lemma ip{h:ℝ→ℝ}{C:ℝ}(hm:Ô h)(hb:∀x∈Ø (0:ℝ) 1,‖h x‖≤C){a b:ℝ}(ha:a∈Ø (0:ℝ) 1)(GS:b∈Ø (0:ℝ) 1):ĺ h volume a b:=by
 rw[intervalIntegrable_iff];refine aQ (M:=C) ?_ hm.aestronglyMeasurable ?_;·rw[Real.volume_uIoc];exact eF
 ·filter_upwards[ſ measurableSet_uIoc]with x hx;refine hb x ⟨?_,?_⟩;·exact Ñ (le_min ha.1 GS.1) (fw hx.1)
  ·exact Ñ hx.2 (max_le ha.2 GS.2)
lemma n_:(1:ℝ)/2≤Å 2:=by have h:=mx (show(0:ℝ)<2⁻¹by norm_num);rw[KE]at h;linarith
lemma xF{δ K:ℝ}(mj:0<δ)(f3:δ≤1/2)(hK:1≤K){g:ℝ→ℝ}(D9:Ô g)(h0:∀y∈Ø (0:ℝ) 1,0≤g y)(rS:∀y∈Ø (0:ℝ) 1,g y≤K)(hV:ú g (Ä (0:ℝ) 1)≤Ð K):(∫y,|g y-Ŋ δ g y|∂Á)≤100*K*δ:=by
 have yL:(0:ℝ)≤K:=Ñ ľ hK;have ov:∀y∈Ä (0:ℝ) 1,|g y|≤K:=by intro y hy;have yf:y∈Ø (0:ℝ) 1:=ŋ hy;rw[æ (h0 y yf)];exact rS y yf
 set P:ℝ→ℝ:=fun t=>AW g (ž δ t)with ob;set Q:ℝ→ℝ:=fun t=>G_ g (ž δ t)with zD;have rY:gw P:=cn mj f3 (lz hV);have rX:gw Q:=cn mj f3 (ly hV);have OU:∀t,|P t|≤K:=fun t=>q2 yL hV (fd mj f3 t);have RV:∀t,|Q t|≤2*K:=fun t=>uj yL hV ov (fd mj f3 t);have D_:∀t,g (ž δ t)=P t-Q t:=fun t=>(pq g (ž δ t)).symm;set D:ℝ→ℝ:=fun x=>(P (x+δ)-P x)+(Q (x+δ)-Q x)with G4;have G5:∀x,0≤D x:=by intro x;have h1:P x≤P (x+δ):=rY (by linarith);have h2:Q x≤Q (x+δ):=rX (by linarith);simp only[G4];linarith
 have RY:gw (fun x:ℝ=>P (x+δ)):=fun u v h=>rY (by linarith);have RT:gw (fun x:ℝ=>Q (x+δ)):=fun u v h=>rX (by linarith);have Jo:∀a b:ℝ,ĺ P volume a b:=fun a b=>rY.intervalIntegrable (μ:=volume);have Jj:∀a b:ℝ,ĺ Q volume a b:=fun a b=>rX.intervalIntegrable (μ:=volume);have GZ:∀a b:ℝ,ĺ (fun x=>P (x+δ)) volume a b:=fun a b=>RY.intervalIntegrable (μ:=volume);have GX:∀a b:ℝ,ĺ (fun x=>Q (x+δ)) volume a b:=fun a b=>RT.intervalIntegrable (μ:=volume);have DF:∀a b:ℝ,ĺ D volume a b:=fun a b=>((GZ a b).sub (Jo a b)).add ((GX a b).sub (Jj a b));have tL:∀(R:ℝ→ℝ)(C:ℝ),gw R→(∀t,|R t|≤C)→(∀a b:ℝ,ĺ R volume a b)→(∫x in(0:ℝ)..1,(R (x+δ)-R x))≤2*C*δ:=by intro R C V2 TA yK;have RN:gw (fun x:ℝ=>R (x+δ)):=fun u v h=>V2 (by linarith);have e1:(∫x in(0:ℝ)..1,(R (x+δ)-R x))=(∫x in(0:ℝ)..1,R (x+δ))-∫x in(0:ℝ)..1,R x:=px (RN.intervalIntegrable (μ:=volume)) (yK 0 1);have e2:(∫x in(0:ℝ)..1,R (x+δ))=∫x in(0+δ)..(1+δ),R x:=Hc R δ;have e3:(∫x in(0+δ:ℝ)..(1+δ),R x)=(∫x in(0+δ:ℝ)..1,R x)+∫x in(1:ℝ)..(1+δ),R x:=(ĕ (yK _ _) (yK _ _)).symm;have e4:(∫x in(0:ℝ)..1,R x)=(∫x in(0:ℝ)..(0+δ),R x)+∫x in(0+δ:ℝ)..1,R x:=(ĕ (yK _ _) (yK _ _)).symm;have b1:(∫x in(1:ℝ)..(1+δ),R x)≤(1+δ-1)*C:=lj (by linarith) (yK _ _) (fun x=>(gu _).trans (TA x));have b2:(0+δ-0)*(-C)≤∫x in(0:ℝ)..(0+δ),R x:=lx (by linarith) (yK _ _) (fun x=>neg_le_of_abs_le (TA x));rw[e1,e2,e3,e4];nlinarith only[b1,b2]
 have N5:(∫x in(0:ℝ)..1,D x)≤6*K*δ:=by
  have ś:(∫x in(0:ℝ)..1,D x)=(∫x in(0:ℝ)..1,(P (x+δ)-P x))+∫x in(0:ℝ)..1,(Q (x+δ)-Q x):=by rw[←He ((GZ 0 1).sub (Jo 0 1)) ((GX 0 1).sub (Jj 0 1))]
  have h1:=tL P K rY OU Jo;have h2:=tL Q (2*K) rX RV Jj;rw[ś];nlinarith only[h1,h2]
 have Qg:∀y∈Ø (2*δ) (1-2*δ),|g y-Ŋ δ g y|≤D y:=by
  intro y hy;obtain⟨sW,Xc⟩:=hy;have Pk:δ≤y:=by linarith
  have Pt:y≤1-δ:=by linarith
  have Fs:ž δ y=y:=s5 Pk Pt;have Qz:g y=P y-Q y:=by have h:=D_ y;rwa[Fs]at h
  have vW:∀t∈Ø y (y+δ),|g (ž δ t)-g y|≤D y:=by
   intro t ht;rw[D_ t,Qz];have h1:P y≤P t:=rY ht.1;have h2:P t≤P (y+δ):=rY ht.2;have h3:Q y≤Q t:=rX ht.1;have h4:Q t≤Q (y+δ):=rX ht.2;have D6:P t-Q t-(P y-Q y)=(P t-P y)-(Q t-Q y):=by ring
   rw[D6,gv];simp only[G4];constructor<;>linarith
  have a':(∫t in y..(y+δ),(g (ž δ t)-g y))=(∫t in y..(y+δ),g (ž δ t))-δ*g y:=by rw[px (db mj f3 hV _ _) py,fU,dD];congr 2;ring
  have Ri:|(∫t in y..(y+δ),g (ž δ t))-δ*g y|≤D y*δ:=by
   rw[←a'];have h:=ģ (f:=fun t=>g (ž δ t)-g y) (a:=y) (b:=y+δ) (C:=D y) (fun t ht=>by rw[JX (by linarith)]at ht;exact vW t ⟨ht.1.le,ht.2⟩);rw[à]at h;calc|∫t in y..(y+δ),(g (ž δ t)-g y)|≤D y*|y+δ-y|:=h
   _=D y*δ:=by rw[show y+δ-y=δ by ring,ű mj]
  have Qc:0≤(1/δ)*∫t in y..(y+δ),g (ž δ t):=by refine ß (by positivity) ?_;exact bZ (by linarith) (fun t _=>h0 _ (s4 mj f3 t))
  have I5:Ŋ δ g y=(1/δ)*∫t in y..(y+δ),g (ž δ t):=by rw[Ŋ,q5 Qc]
  rw[I5];have PU:g y-(1/δ)*(∫t in y..(y+δ),g (ž δ t))=-((1/δ)*((∫t in y..(y+δ),g (ž δ t))-δ*g y)):=by field_simp;ring
  rw[PU,fV,Ĳ,ű (show(0:ℝ)<1/δ by positivity)];calc(1/δ)*|(∫t in y..(y+δ),g (ž δ t))-δ*g y|≤(1/δ)*(D y*δ):=È Ri (by positivity)
  _=D y:=by field_simp
 have yN:Ô (fun y=>|g y-Ŋ δ g y|):=(D9.sub (kH mj f3 hV ov)).abs;have wj:∀y,0≤|g y-Ŋ δ g y|:=fun _=>ÿ _;have OY:∀y∈Ø (0:ℝ) 1,‖|g y-Ŋ δ g y|‖≤2*K:=by
  intro y hy;rw[à,DS];have e1:|g y|≤K:=by rw[æ (h0 y hy)];exact rS y hy
  have e2:|Ŋ δ g y|≤K:=by rw[æ (of δ g y)];exact sD mj f3 yL hV ov y
  calc|g y-Ŋ δ g y|≤|g y|+|Ŋ δ g y|:=by have:=ah (g y) (-(Ŋ δ g y));simpa[kn]using this
  _≤K+K:=Ĝ e1 e2
  _=2*K:=by ring
 have DB:∀a b:ℝ,a∈Ø (0:ℝ) 1→b∈Ø (0:ℝ) 1→ĺ (fun y=>|g y-Ŋ δ g y|) volume a b:=fun a b ha hb=>ip yN OY ha hb;have GB:(0:ℝ)∈Ø (0:ℝ) 1:=by norm_num
 have Ch:(1:ℝ)∈Ø (0:ℝ) 1:=by norm_num
 have Cg:(2*δ)∈Ø (0:ℝ) 1:=⟨by linarith,by linarith⟩;have zm:(1-2*δ)∈Ø (0:ℝ) 1:=⟨by linarith,by linarith⟩;have vi:(∫y in Ą (0:ℝ) 1,|g y-Ŋ δ g y|)≤14*K*δ:=by
  rw[←ŀ (by norm_num:(0:ℝ)≤1)];have e1:(∫y in(0:ℝ)..1,|g y-Ŋ δ g y|)=((∫y in(0:ℝ)..(2*δ),|g y-Ŋ δ g y|)+∫y in(2*δ)..(1-2*δ),|g y-Ŋ δ g y|)+∫y in(1-2*δ)..1,|g y-Ŋ δ g y|:=by rw[ĕ (DB _ _ GB Cg) (DB _ _ Cg zm),ĕ (DB _ _ GB zm) (DB _ _ zm Ch)]
  have b1:(∫y in(0:ℝ)..(2*δ),|g y-Ŋ δ g y|)≤4*K*δ:=by have h:=ģ (f:=fun y=>|g y-Ŋ δ g y|) (a:=(0:ℝ)) (b:=2*δ) (C:=2*K) (fun t ht=>by rw[JX (by linarith)]at ht;exact OY t ⟨ht.1.le,by linarith[ht.2]⟩);rw[à]at h;have h2:(∫y in(0:ℝ)..(2*δ),|g y-Ŋ δ g y|)≤2*K*|2*δ-0|:=Ñ (gu _) h;rw[show(2:ℝ)*δ-0=2*δ by ring,ű (by linarith:(0:ℝ)<2*δ)]at h2;linarith
  have b3:(∫y in(1-2*δ)..1,|g y-Ŋ δ g y|)≤4*K*δ:=by have h:=ģ (f:=fun y=>|g y-Ŋ δ g y|) (a:=1-2*δ) (b:=(1:ℝ)) (C:=2*K) (fun t ht=>by rw[JX (by linarith)]at ht;exact OY t ⟨by linarith[ht.1],ht.2⟩);rw[à]at h;have h2:(∫y in(1-2*δ)..(1:ℝ),|g y-Ŋ δ g y|)≤2*K*|1-(1-2*δ)|:=Ñ (gu _) h;rw[show(1:ℝ)-(1-2*δ)=2*δ by ring,ű (by linarith:(0:ℝ)<2*δ)]at h2;linarith
  have b2:(∫y in(2*δ)..(1-2*δ),|g y-Ŋ δ g y|)≤6*K*δ:=by
   rcases uZ (2*δ) (1-2*δ)with hc|hc
   ·have dL:=fk hc (DB _ _ Cg zm) (DF _ _) (fun y hy=>Qg y hy);have QO:(∫y in(2*δ)..(1-2*δ),D y)≤∫y in(0:ℝ)..1,D y:=by
     have e2:(∫y in(0:ℝ)..1,D y)=((∫y in(0:ℝ)..(2*δ),D y)+∫y in(2*δ)..(1-2*δ),D y)+∫y in(1-2*δ)..1,D y:=by rw[ĕ (DF _ _) (DF _ _),ĕ (DF _ _) (DF _ _)]
     have p1:0≤∫y in(0:ℝ)..(2*δ),D y:=bZ (by linarith) (fun t _=>G5 t);have p2:0≤∫y in(1-2*δ)..1,D y:=bZ (by linarith) (fun t _=>G5 t);rw[e2];linarith
    linarith[dL,QO,N5]
   ·have HM:(∫y in(2*δ)..(1-2*δ),|g y-Ŋ δ g y|)=-∫y in(1-2*δ)..(2*δ),|g y-Ŋ δ g y|:=gi (1-2*δ) (2*δ);have oa:(0:ℝ)≤∫y in(1-2*δ)..(2*δ),|g y-Ŋ δ g y|:=bZ hc (fun t _=>wj t);have ö:(0:ℝ)≤6*K*δ:=by positivity
    rw[HM];linarith
  rw[e1];linarith
 have Jx:ť (fun y=>|g y-Ŋ δ g y|) (Ą (0:ℝ) 1) volume:=by refine aQ (M:=2*K) (by simp) yN.aestronglyMeasurable ?_;filter_upwards[ſ ϝ]with y hy;exact OY y ⟨hy.1.le,hy.2⟩
 have Ŏ:=gV wj Jx;have kY:(1:ℝ)/Å 2≤2:=by have h:=n_;rw[ϓ (by linarith)];linarith
 have oa:(0:ℝ)≤∫y in Ą (0:ℝ) 1,|g y-Ŋ δ g y|:=m0 (fun _=>wj _);calc(∫y,|g y-Ŋ δ g y|∂Á)≤(1/Å 2)*∫y in Ą (0:ℝ) 1,|g y-Ŋ δ g y|:=Ŏ
 _≤2*(14*K*δ):=by
  have ö:(0:ℝ)<1/Å 2:=by have:=n_;positivity
  nlinarith only[vi,oa,kY,ö,mj,f3]
 _≤100*K*δ:=by nlinarith only[yL,mj.le,vi,oa]
def ņ(F:(ℝ→ℝ)→ℝ→ℝ)(bs:û (ℕ×(ℝ→ℝ))):û (ℕ×(ℝ→ℝ)):=bs.map (fun p=>(p.1,F p.2))
lemma f0(F:(ℝ→ℝ)→ℝ→ℝ)(bs:û (ℕ×(ℝ→ℝ))):(ņ F bs).length=bs.length:=by simp[ņ]
lemma bv{F:(ℝ→ℝ)→ℝ→ℝ}{bs:û (ℕ×(ℝ→ℝ))}{q:ℕ×(ℝ→ℝ)}(h:q∈ņ F bs):∃p∈bs,q=(p.1,F p.2):=by obtain⟨p,hp,hq⟩:=xZ.1 h;exact⟨p,hp,hq.symm⟩
def bV(F:(ℝ→ℝ)→ℝ→ℝ)(bs:û (ℕ×(ℝ→ℝ))):ℝ:=(bs.map (fun p=>∫y,|p.2 y-F p.2 y|∂Á)).sum
lemma vJ(F:(ℝ→ℝ)→ℝ→ℝ)(bs:û (ℕ×(ℝ→ℝ))):0≤bV F bs:=by refine List.sum_nonneg ?_;intro z hz;obtain⟨p,_,rfl⟩:=xZ.1 hz;exact m0 (fun _=>ÿ _)
lemma Ŕ{f:ℝ→ℝ}{C:ℝ}(hm:Ô f)(hb:∀x∈Ø (0:ℝ) 1,|f x|≤C):ł f Á:=by refine ē hm.aestronglyMeasurable C ?_;filter_upwards[ï]with x hx;rw[à];exact hb x ⟨hx.1.le,hx.2⟩
lemma e'{A:ℝ}{f:ℝ→ℝ}(hm:Ô f)(h0:Û f)(rS:Ý A f):0≤(∫y,f y∂Á)∧(∫y,f y∂Á)≤A:=by
 have hint:ł f Á:=Ŕ hm (fun x hx=>by rw[æ (h0 hx)];exact rS hx);constructor;·refine Em ?_;filter_upwards[ï]with x hx;exact h0 ⟨hx.1.le,hx.2⟩
 ·have xQ:∀ᵐx∂Á,f x≤A:=by filter_upwards[ï]with x hx;exact rS ⟨hx.1.le,hx.2⟩
  simpa using cY hint (g8 A) xQ
lemma ns{A:ℝ}(bs:û (ℕ×(ℝ→ℝ)))(hm:∀p∈bs,Ô p.2)(h0:∀p∈bs,Û p.2)(rS:∀p∈bs,Ý A p.2):0≤Ć bs∧Ć bs≤A^bs.length:=by
 induction bs with
 |nil=>simp
 |cons p õ ih=>
  have Gs:∀q∈õ,Ô q.2:=fun q hq=>hm q (by simp[hq]);have sx:∀q∈õ,Û q.2:=fun q hq=>h0 q (by simp[hq]);have v2:∀q∈õ,Ý A q.2:=fun q hq=>rS q (by simp[hq]);obtain⟨wH,Sv⟩:=ih Gs sx v2;obtain⟨vq,Rx⟩:=e' (hm p (by simp)) (h0 p (by simp)) (rS p (by simp));constructor;·rw[bc];exact ß vq wH
  ·rw[bc];calc(∫x,p.2 x∂Á)*Ć õ≤A*A^õ.length:=ī Rx Sv wH (vq.trans Rx)
   _=A^(õ.length+1):=by ring
lemma iq(F:(ℝ→ℝ)→ℝ→ℝ){A:ℝ}(hA:1≤A):∀bs:û (ℕ×(ℝ→ℝ)),(∀p∈bs,Ô p.2)→(∀p∈bs,Ô (F p.2))→(∀p∈bs,Û p.2)→(∀p∈bs,Ý A p.2)→(∀p∈bs,Û (F p.2))→(∀p∈bs,Ý A (F p.2))→(∫x,|Í bs x-Í (ņ F bs) x|∂Á)≤A^bs.length*bV F bs:=by
 have t8:(0:ℝ)≤A:=Ñ ľ hA;intro bs;induction bs with
 |nil=>intro _ _ _ _ _ _;simp[ņ,bV]
 |cons p õ ih=>
  intro hm yN h0 rS wj xw;have Gs:∀q∈õ,Ô q.2:=fun q hq=>hm q (by simp[hq]);have BH:∀q∈õ,Ô (F q.2):=fun q hq=>yN q (by simp[hq]);have sx:∀q∈õ,Û q.2:=fun q hq=>h0 q (by simp[hq]);have v2:∀q∈õ,Ý A q.2:=fun q hq=>rS q (by simp[hq]);have BI:∀q∈õ,Û (F q.2):=fun q hq=>wj q (by simp[hq]);have w9:∀q∈õ,Ý A (F q.2):=fun q hq=>xw q (by simp[hq]);have Eb:=ih Gs BH sx v2 BI w9;have vg:∀q∈ņ F õ,Û q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact BI u hu
  have v8:∀q∈ņ F õ,Ý A q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact w9 u hu
  have zn:∀q∈ņ F õ,Ô q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact BH u hu
  set n:=õ.length with hn;set G:ℝ→ℝ:=fun y=>A^n*|p.2 y-F p.2 y|+A*|Í õ y-Í (ņ F õ) y|with i4;have vu:Ô G:=by
   refine Measurable.add ?_ ?_;·exact((hm p (by simp)).sub (yN p (by simp))).abs.const_mul _
   ·exact(((Ĭ õ Gs).sub (Ĭ (ņ F õ) zn)).abs).const_mul _
  have ra:∀x∈Ø (0:ℝ) 1,|Í (p::õ) x-Í (ņ F (p::õ)) x|≤G (Ü p.1 x):=by
   intro x hx;have ho:Ü p.1 x∈Ø (0:ℝ) 1:=cg _ hx;set o:=Ü p.1 x with Tb;have TD:0≤Í õ o:=œ õ sx ho;have V':Í õ o≤A^n:=Ϲ õ sx v2 ho;have WJ:0≤F p.2 o:=wj p (by simp) ho;have Sy:F p.2 o≤A:=xw p (by simp) ho;have ś:p.2 o*Í õ o-F p.2 o*Í (ņ F õ) o=(p.2 o-F p.2 o)*Í õ o+F p.2 o*(Í õ o-Í (ņ F õ) o):=by ring
   have If:Í (ņ F (p::õ)) x=F p.2 o*Í (ņ F õ) o:=rfl;rw[ϫ,If,ś];calc|(p.2 o-F p.2 o)*Í õ o+F p.2 o*(Í õ o-Í (ņ F õ) o)|≤|(p.2 o-F p.2 o)*Í õ o|+|F p.2 o*(Í õ o-Í (ņ F õ) o)|:=ah _ _
   _=|p.2 o-F p.2 o| *Í õ o+F p.2 o*|Í õ o-Í (ņ F õ) o|:=by rw[Ĳ,Ĳ,æ TD,æ WJ]
   _≤A^n*|p.2 o-F p.2 o|+A*|Í õ o-Í (ņ F õ) o|:=by
    have h1:|p.2 o-F p.2 o| *Í õ o≤A^n*|p.2 o-F p.2 o|:=by rw[l4];exact Î V' (ÿ _)
    have h2:F p.2 o*|Í õ o-Í (ņ F õ) o|≤A*|Í õ o-Í (ņ F õ) o|:=Î Sy (ÿ _);linarith
  have Wb:Ô (fun x=>|Í (p::õ) x-Í (ņ F (p::õ)) x|):=by
   refine(zP ?_ ?_).abs;·exact Ĭ (p::õ) hm
   ·refine Ĭ _ ?_;intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact yN u hu
  have Ks:∀y∈Ø (0:ℝ) 1,|G y|≤A^n*(2*A)+A*(2*A^n):=by
   intro y hy;have h1:|p.2 y-F p.2 y|≤2*A:=by
    have e1:|p.2 y|≤A:=by rw[æ (h0 p (by simp) hy)];exact rS p (by simp) hy
    have e2:|F p.2 y|≤A:=by rw[æ (wj p (by simp) hy)];exact xw p (by simp) hy
    calc|p.2 y-F p.2 y|≤|p.2 y|+|F p.2 y|:=by have:=ah (p.2 y) (-(F p.2 y));simpa[kn]using this
    _≤A+A:=Ĝ e1 e2
    _=2*A:=by ring
   have h2:|Í õ y-Í (ņ F õ) y|≤2*A^n:=by
    have e1:|Í õ y|≤A^n:=by rw[æ (œ õ sx hy)];exact Ϲ õ sx v2 hy
    have e2:|Í (ņ F õ) y|≤A^n:=by rw[æ (œ _ vg hy)];have:=Ϲ (ņ F õ) vg v8 hy;rwa[f0]at this
    calc|Í õ y-Í (ņ F õ) y|≤|Í õ y|+|Í (ņ F õ) y|:=by have:=ah (Í õ y) (-(Í (ņ F õ) y));simpa[kn]using this
    _≤A^n+A^n:=Ĝ e1 e2
    _=2*A^n:=by ring
   have FU:(0:ℝ)≤A^n:=c8 t8 n;set u1:=|p.2 y-F p.2 y|with PH;set u2:=|Í õ y-Í (ņ F õ) y|with PF;have PI:(0:ℝ)≤u1:=ÿ _;have PG:(0:ℝ)≤u2:=ÿ _;have Wp:G y=A^n*u1+A*u2:=rfl;rw[Wp,æ (yY (ß FU PI) (ß t8 PG))];have e1:=È h1 FU;have e2:=È h2 t8;linarith
  have Wc:∀x∈Ø (0:ℝ) 1,|Í (p::õ) x-Í (ņ F (p::õ)) x|≤A^n*(2*A)+A*(2*A^n):=by intro x hx;exact(ra x hx).trans ((gu _).trans (Ks _ (cg _ hx)))
  have NG:ł (fun x=>|Í (p::õ) x-Í (ņ F (p::õ)) x|) Á:=by refine Ŕ (C:=A^n*(2*A)+A*(2*A^n)) Wb ?_;intro x hx;rw[DS];exact Wc x hx
  have Ax:ł (fun x=>G (Ü p.1 x)) Á:=Ŕ (vu.comp (Γ p.1)) (fun x hx=>Ks _ (cg _ hx));have jf:(∫x,|Í (p::õ) x-Í (ņ F (p::õ)) x|∂Á)≤∫x,G (Ü p.1 x)∂Á:=by refine cY NG Ax ?_;filter_upwards[ï]with x hx;exact ra x ⟨hx.1.le,hx.2⟩
  have lk:(∫x,G (Ü p.1 x)∂Á)=∫y,G y∂Á:=c5 G vu p.1;have CO:ł (fun y=>|p.2 y-F p.2 y|) Á:=by
   refine Ŕ (C:=2*A) (((hm p (by simp)).sub (yN p (by simp))).abs) ?_;intro y hy;have e1:|p.2 y|≤A:=by rw[æ (h0 p (by simp) hy)];exact rS p (by simp) hy
   have e2:|F p.2 y|≤A:=by rw[æ (wj p (by simp) hy)];exact xw p (by simp) hy
   rw[DS];calc|p.2 y-F p.2 y|≤|p.2 y|+|F p.2 y|:=by have:=ah (p.2 y) (-(F p.2 y));simpa[kn]using this
   _≤A+A:=Ĝ e1 e2
   _≤2*A:=by linarith
  have IZ:ł (fun y=>|Í õ y-Í (ņ F õ) y|) Á:=by
   refine Ŕ (C:=2*A^n) (((Ĭ õ Gs).sub (Ĭ (ņ F õ) zn)).abs) ?_;intro y hy;have e1:|Í õ y|≤A^n:=by rw[æ (œ õ sx hy)];exact Ϲ õ sx v2 hy
   have e2:|Í (ņ F õ) y|≤A^n:=by rw[æ (œ _ vg hy)];have:=Ϲ (ņ F õ) vg v8 hy;rwa[f0]at this
   rw[DS];calc|Í õ y-Í (ņ F õ) y|≤|Í õ y|+|Í (ņ F õ) y|:=by have:=ah (Í õ y) (-(Í (ņ F õ) y));simpa[kn]using this
   _≤A^n+A^n:=Ĝ e1 e2
   _≤2*A^n:=by linarith
  have yh:(∫y,G y∂Á)=A^n*(∫y,|p.2 y-F p.2 y|∂Á)+A*∫y,|Í õ y-Í (ņ F õ) y|∂Á:=by rw[i4,W9 (CO.const_mul _) (IZ.const_mul _),ĝ,ĝ]
  have qu:0≤∫y,|p.2 y-F p.2 y|∂Á:=m0 (fun _=>ÿ _);have FU:(0:ℝ)≤A^n:=c8 t8 n;have OL:bV F (p::õ)=(∫y,|p.2 y-F p.2 y|∂Á)+bV F õ:=by simp[bV]
  have Ŵ:(p::õ).length=n+1:=rfl;rw[Ŵ,OL,sh];have dL:A^n≤A^n*A:=by nlinarith only[hA,FU]
  calc(∫x,|Í (p::õ) x-Í (ņ F (p::õ)) x|∂Á)≤∫x,G (Ü p.1 x)∂Á:=jf
  _=∫y,G y∂Á:=lk
  _=A^n*(∫y,|p.2 y-F p.2 y|∂Á)+A*∫y,|Í õ y-Í (ņ F õ) y|∂Á:=yh
  _≤A^n*(∫y,|p.2 y-F p.2 y|∂Á)+A*(A^n*bV F õ):=by have:=È Eb t8;linarith
  _≤A^n*A*((∫y,|p.2 y-F p.2 y|∂Á)+bV F õ):=by
   have e1:A^n*A*((∫y,|p.2 y-F p.2 y|∂Á)+bV F õ)=A^n*A*(∫y,|p.2 y-F p.2 y|∂Á)+A*(A^n*bV F õ):=by ring
   have e2:A^n*(∫y,|p.2 y-F p.2 y|∂Á)≤A^n*A*(∫y,|p.2 y-F p.2 y|∂Á):=by have kD:0≤(∫y,|p.2 y-F p.2 y|∂Á)*A^n*(A-1):=ß (ß qu FU) (by linarith);nlinarith only[kD]
   rw[e1];linarith
lemma pu(F:(ℝ→ℝ)→ℝ→ℝ){A:ℝ}(hA:1≤A):∀bs:û (ℕ×(ℝ→ℝ)),(∀p∈bs,Ô p.2)→(∀p∈bs,Ô (F p.2))→(∀p∈bs,Û p.2)→(∀p∈bs,Ý A p.2)→(∀p∈bs,Û (F p.2))→(∀p∈bs,Ý A (F p.2))→|Ć bs-Ć (ņ F bs)|≤A^bs.length*bV F bs:=by
 have t8:(0:ℝ)≤A:=Ñ ľ hA;intro bs;induction bs with
 |nil=>intro _ _ _ _ _ _;simp[ņ,bV]
 |cons p õ ih=>
  intro hm yN h0 rS wj xw;have Gs:∀q∈õ,Ô q.2:=fun q hq=>hm q (by simp[hq]);have BH:∀q∈õ,Ô (F q.2):=fun q hq=>yN q (by simp[hq]);have sx:∀q∈õ,Û q.2:=fun q hq=>h0 q (by simp[hq]);have v2:∀q∈õ,Ý A q.2:=fun q hq=>rS q (by simp[hq]);have BI:∀q∈õ,Û (F q.2):=fun q hq=>wj q (by simp[hq]);have w9:∀q∈õ,Ý A (F q.2):=fun q hq=>xw q (by simp[hq]);have Eb:=ih Gs BH sx v2 BI w9;have vg:∀q∈ņ F õ,Û q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact BI u hu
  have v8:∀q∈ņ F õ,Ý A q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact w9 u hu
  have zn:∀q∈ņ F õ,Ô q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact BH u hu
  set n:=õ.length with hn;obtain⟨wH,Sv⟩:=ns (A:=A) õ Gs sx v2;obtain⟨WF,Su⟩:=ns (A:=A) (ņ F õ) zn vg v8;rw[f0]at Su;obtain⟨vq,Rx⟩:=e' (hm p (by simp)) (h0 p (by simp)) (rS p (by simp));obtain⟨Rz,Rv⟩:=e' (yN p (by simp)) (wj p (by simp)) (xw p (by simp));have L0:ł p.2 Á:=Ŕ (hm p (by simp)) (fun x hx=>by rw[æ (h0 p (by simp) hx)];exact rS p (by simp) hx);have JD:ł (F p.2) Á:=Ŕ (yN p (by simp)) (fun x hx=>by rw[æ (wj p (by simp) hx)];exact xw p (by simp) hx);have VC:|(∫y,p.2 y∂Á)-∫y,F p.2 y∂Á|≤∫y,|p.2 y-F p.2 y|∂Á:=by rw[←fi L0 JD];exact xK
  have qu:0≤∫y,|p.2 y-F p.2 y|∂Á:=m0 (fun _=>ÿ _);have FU:(0:ℝ)≤A^n:=c8 t8 n;have f7:|Ć (p::õ)-Ć (ņ F (p::õ))|≤(∫y,|p.2 y-F p.2 y|∂Á)*A^n+A*(A^n*bV F õ):=by
   have Cm:Ć (ņ F (p::õ))=(∫y,F p.2 y∂Á)*Ć (ņ F õ):=rfl;rw[bc,Cm];have ś:(∫y,p.2 y∂Á)*Ć õ-(∫y,F p.2 y∂Á)*Ć (ņ F õ)=((∫y,p.2 y∂Á)-∫y,F p.2 y∂Á)*Ć õ+(∫y,F p.2 y∂Á)*(Ć õ-Ć (ņ F õ)):=by ring
   rw[ś];calc|((∫y,p.2 y∂Á)-∫y,F p.2 y∂Á)*Ć õ+(∫y,F p.2 y∂Á)*(Ć õ-Ć (ņ F õ))|≤|((∫y,p.2 y∂Á)-∫y,F p.2 y∂Á)*Ć õ|+|(∫y,F p.2 y∂Á)*(Ć õ-Ć (ņ F õ))|:=ah _ _
   _=|(∫y,p.2 y∂Á)-∫y,F p.2 y∂Á| *Ć õ+(∫y,F p.2 y∂Á)*|Ć õ-Ć (ņ F õ)|:=by rw[Ĳ,Ĳ,æ wH,æ Rz]
   _≤(∫y,|p.2 y-F p.2 y|∂Á)*A^n+A*(A^n*bV F õ):=by have h1:|(∫y,p.2 y∂Á)-∫y,F p.2 y∂Á| *Ć õ≤(∫y,|p.2 y-F p.2 y|∂Á)*A^n:=ī VC Sv wH qu;have h2:(∫y,F p.2 y∂Á)*|Ć õ-Ć (ņ F õ)|≤A*(A^n*bV F õ):=ī Rv Eb (ÿ _) t8;linarith
  have OL:bV F (p::õ)=(∫y,|p.2 y-F p.2 y|∂Á)+bV F õ:=by simp[bV]
  have Ŵ:(p::õ).length=n+1:=rfl;rw[Ŵ,OL,sh];refine f7.trans ?_;have e1:A^n*A*((∫y,|p.2 y-F p.2 y|∂Á)+bV F õ)=A^n*A*(∫y,|p.2 y-F p.2 y|∂Á)+A*(A^n*bV F õ):=by ring
  have e2:(∫y,|p.2 y-F p.2 y|∂Á)*A^n≤A^n*A*(∫y,|p.2 y-F p.2 y|∂Á):=by have kD:0≤(∫y,|p.2 y-F p.2 y|∂Á)*A^n*(A-1):=ß (ß qu FU) (by linarith);nlinarith only[kD]
  rw[e1];linarith
set_option maxHeartbeats 1600000 in lemma vI(w:û ℕ)(hw:∀q∈w,0<q)(ö:0<(Á (À w)).toReal)(K:ℝ)(hK:1≤K)(M:ℕ)(bs:û (ℕ×(ℝ→ℝ)))(Kj:∀p∈bs,Ô p.2)(h0:∀p∈bs,Û p.2)(rS:∀p∈bs,Ý K p.2)(Bq:∀p∈bs,ú p.2 (Ä (0:ℝ) 1)≤Ð K)(eg:∀p∈bs,M≤p.1):|ψ (À w) (fun α=>Í bs (Ü w.length α))-Ć bs|≤478*((bs.length:ℝ)+1)*(8*K)^bs.length*K*Ò (527/540)^M:=by
 have yL:(0:ℝ)≤K:=Ñ ľ hK;obtain⟨r,zi⟩:∃r:ℝ,r=Ò (527/540):=⟨_,rfl⟩;have sx:0<r:=by rw[zi];exact wL.2 (by norm_num)
 have D7:r<1:=by have h:Ò (527/540)<Ò 1:=DU (by norm_num) (by norm_num);rw[JZ]at h;rw[zi];exact h
 have PS:r^2=527/540:=by rw[zi];exact Real.sq_sqrt (by norm_num)
 have Ea:(0:ℝ)<r^M:=KA sx M;have RC:r^M≤1:=pow_le_one₀ sx.le D7.le;have VU:(r:ℝ)^M≠0:=Ń Ea;obtain⟨A,pb⟩:∃A:ℝ,A=8*K:=⟨_,rfl⟩;have Ob:(1:ℝ)≤A:=by rw[pb];linarith
 have t8:(0:ℝ)≤A:=Ñ ľ Ob;rw[←zi,←pb];obtain⟨δ,vP⟩:∃δ:ℝ,δ=r^M/2:=⟨_,rfl⟩;have mj:0<δ:=by rw[vP];linarith
 have f3:δ≤1/2:=by rw[vP];linarith
 obtain⟨L,Dt⟩:∃L:ℝ,L=24+2*K/δ:=⟨_,rfl⟩;have R8:(24:ℝ)≤L:=by rw[Dt];have h:(0:ℝ)≤2*K/δ:=ag (by linarith) mj.le;linarith
 obtain⟨F,xx⟩:∃F:(ℝ→ℝ)→ℝ→ℝ,F=Ŋ δ:=⟨_,rfl⟩;set s:=bs.length with hs;set oB:=ņ F bs with Na;have v1:∀p∈bs,∀y∈Ä (0:ℝ) 1,|p.2 y|≤K:=by intro p hp y hy;have yf:y∈Ø (0:ℝ) 1:=ŋ hy;rw[æ (h0 p hp yf)];exact rS p hp yf
 have yN:∀p∈bs,Ô (F p.2):=by intro p hp;rw[xx];exact kH mj f3 (Bq p hp) (v1 p hp)
 have wj:∀p∈bs,Û (F p.2):=by intro p _ x _;rw[xx];exact of _ _ _
 have Wr:∀p∈bs,Ý K (F p.2):=by intro p hp x _;rw[xx];exact sD mj f3 yL (Bq p hp) (v1 p hp) x
 have Si:∀p∈bs,Ý A (F p.2):=fun p hp x hx=>(Wr p hp hx).trans (by rw[pb];linarith);have Br:∀p∈bs,Ý A p.2:=fun p hp x hx=>(rS p hp hx).trans (by rw[pb];linarith);have NW:∀p∈bs,ë L (F p.2):=by intro p hp x _ y _;rw[xx];have h:=lA mj f3 (Bq p hp) (v1 p hp) x y;refine h.trans (Î ?_ (ÿ _));rw[Dt];linarith only[sx,D7]
 have Sh:∀p∈bs,(∫y,|p.2 y-F p.2 y|∂Á)≤100*K*δ:=by intro p hp;rw[xx];exact xF mj f3 hK (Kj p hp) (h0 p hp) (rS p hp) (Bq p hp)
 have Uc:bV F bs≤(s:ℝ)*(100*K*δ):=by have CZ:=List.sum_le_card_nsmul (bs.map (fun p=>∫y,|p.2 y-F p.2 y|∂Á)) (100*K*δ) (by intro z hz;obtain⟨p,hp,rfl⟩:=xZ.1 hz;exact Sh p hp);simpa[bV,hs,dE]using CZ
 have Pn:0≤bV F bs:=vJ F bs;obtain⟨a,b,ha,hb,uJ⟩:=C9.el w hw ö;set φ:ℝ→ℝ:=Μ a b with Xb;have M':Ô (Í bs):=Ĭ bs Kj;have tn:∀q∈oB,Ô q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact yN u hu
 have xo:∀q∈oB,Û q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact wj u hu
 have zw:∀q∈oB,Ý A q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact Si u hu
 have Fw:∀q∈oB,ë L q.2:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact NW u hu
 have Fx:∀q∈oB,M≤q.1:=by intro q hq;obtain⟨u,hu,rfl⟩:=bv hq;exact eg u hu
 have GO:Ô (Í oB):=Ĭ oB tn;have tF:Û φ:=li ha hb;have KW:Ý 8 φ:=o5 ha hb;have Pb:Ô φ:=ii a b;have nj:∀(u:û (ℕ×(ℝ→ℝ))),(∀q∈u,Ô q.2)→(∀q∈u,Û q.2)→(∀q∈u,Ý A q.2)→ł (fun y=>φ y*Í u y) Á:=by intro u OD PJ UA;refine Ŕ (C:=8*A^u.length) (Pb.mul (Ĭ u OD)) ?_;intro y hy;rw[Ĳ,æ (tF hy),æ (œ u PJ hy)];exact ī (KW hy) (Ϲ u PJ UA hy) (œ u PJ hy) (by norm_num)
 have Kv:|ψ (À w) (fun α=>Í bs (Ü w.length α))-ψ (À w) (fun α=>Í oB (Ü w.length α))|≤8*(A^s*bV F bs):=by
  rw[uJ (Í bs) M',uJ (Í oB) GO,←fi (nj bs Kj h0 Br) (nj oB tn xo zw)];have go:∀y∈Ø (0:ℝ) 1,|φ y*Í bs y-φ y*Í oB y|≤8*|Í bs y-Í oB y|:=by intro y hy;rw[←xU,Ĳ,æ (tF hy)];exact Î (KW hy) (ÿ _)
  have p7:|∫y,(φ y*Í bs y-φ y*Í oB y)∂Á|≤∫y,|φ y*Í bs y-φ y*Í oB y|∂Á:=xK;refine p7.trans ?_;have xj:ł (fun y=>|φ y*Í bs y-φ y*Í oB y|) Á:=((nj bs Kj h0 Br).sub (nj oB tn xo zw)).abs;have IB:Ô (fun y=>|Í bs y-Í oB y|):=(M'.sub GO).abs;have Cz:ł (fun y=>8*|Í bs y-Í oB y|) Á:=by
   refine(Ŕ (C:=2*A^s) IB ?_).const_mul 8;intro y hy;rw[DS];have e1:|Í bs y|≤A^s:=by rw[æ (œ bs h0 hy)];exact Ϲ bs h0 Br hy
   have e2:|Í oB y|≤A^s:=by rw[æ (œ oB xo hy)];have h:=Ϲ oB xo zw hy;rwa[Na,f0,←hs]at h
   calc|Í bs y-Í oB y|≤|Í bs y|+|Í oB y|:=by have:=ah (Í bs y) (-(Í oB y));simpa[kn]using this
   _≤A^s+A^s:=Ĝ e1 e2
   _≤2*A^s:=by linarith
  have dL:(∫y,|φ y*Í bs y-φ y*Í oB y|∂Á)≤∫y,8*|Í bs y-Í oB y|∂Á:=by refine cY xj Cz ?_;filter_upwards[ï]with y hy;exact go y ⟨hy.1.le,hy.2⟩
  refine dL.trans ?_;rw[ĝ];refine È ?_ (by norm_num);exact iq F Ob bs Kj yN h0 Br wj Si
 have FK:=C9.x9 w hw ö A L (by rw[pb];linarith) R8 M oB tn xo zw Fw Fx;rw[Na,f0,←hs]at FK;have Kt:|Ć bs-Ć oB|≤A^s*bV F bs:=pu F Ob bs Kj yN h0 Br wj Si;have vZ:|ψ (À w) (fun α=>Í bs (Ü w.length α))-Ć bs|≤8*(A^s*bV F bs)+(s:ℝ)*((527/540:ℝ)^M*L*A^s)+A^s*bV F bs:=by
  have h1:|ψ (À w) (fun α=>Í bs (Ü w.length α))-Ć bs|≤|ψ (À w) (fun α=>Í bs (Ü w.length α))-ψ (À w) (fun α=>Í oB (Ü w.length α))|+|ψ (À w) (fun α=>Í oB (Ü w.length α))-Ć oB|+|Ć oB-Ć bs|:=by have:=abs_sub_le (ψ (À w) (fun α=>Í bs (Ü w.length α))) (ψ (À w) (fun α=>Í oB (Ü w.length α))) (Ć bs);have h2:=abs_sub_le (ψ (À w) (fun α=>Í oB (Ü w.length α))) (Ć oB) (Ć bs);linarith only[this,h2]
  have h3:|Ć oB-Ć bs|=|Ć bs-Ć oB|:=ku _ _;rw[h3]at h1;linarith[Kv,FK,Kt]
 refine vZ.trans ?_;have V9:(527/540:ℝ)^M=(r^M)^2:=by rw[←PS,←WW,←WW,Nat.mul_comm]
 have V_:(527/540:ℝ)^M*L=24*(r^M)^2+4*K*r^M:=by rw[V9,Dt,vP];field_simp;ring
 have RA:(r^M)^2≤r^M:=by nlinarith only[sx,D7,Ea,RC]
 have O1:(0:ℝ)≤A^s:=c8 t8 s;have Kh:(0:ℝ)≤(s:ℝ):=Ħ s;have lX:8*(A^s*bV F bs)+A^s*bV F bs≤450*(s:ℝ)*K*r^M*A^s:=by
  have h1:bV F bs≤(s:ℝ)*(100*K*δ):=Uc;have h2:(s:ℝ)*(100*K*δ)=50*(s:ℝ)*K*r^M:=by rw[vP];ring
  rw[h2]at h1;nlinarith only[O1,Pn,sx,D7,h1]
 have D':(s:ℝ)*((527/540:ℝ)^M*L*A^s)≤28*(s:ℝ)*K*r^M*A^s:=by
  have h1:(527/540:ℝ)^M*L≤28*K*r^M:=by rw[V_];nlinarith only[RA,Ea,hK]
  nlinarith only[O1,Kh,ß Kh O1,sx,D7,h1]
 have tR:478*(s:ℝ)*K*r^M*A^s≤478*((s:ℝ)+1)*A^s*K*r^M:=by have oa:(0:ℝ)≤A^s*K*r^M:=ß (ß O1 yL) Ea.le;nlinarith only[oa]
 calc 8*(A^s*bV F bs)+(s:ℝ)*((527/540:ℝ)^M*L*A^s)+A^s*bV F bs≤450*(s:ℝ)*K*r^M*A^s+28*(s:ℝ)*K*r^M*A^s:=by linarith
 _=478*(s:ℝ)*K*r^M*A^s:=by ring
 _≤478*((s:ℝ)+1)*A^s*K*r^M:=tR
end B9
def Ë(n:ℕ):ℝ:=Å (n:ℝ)
def Ç(n:ℕ):ℝ:=(Ë n)^(3/4:ℝ)
def Ù(t:ℝ):ℂ:=Complex.exp (2*(å:ℂ)*ô*(t:ℂ))
def É:ℝ:=å^2/(12*Å 2)
def þ(n:ℕ):ℕ:=⌊Ë n/É⌋₊
def ď(n:ℕ):ĩ ℕ:=(Æ (þ n+1)).filter (fun j=>200*Ç n≤(j:ℝ)∧(j:ℝ)≤(þ n:ℝ)-200*Ç n)
def Č(n:ℕ):ĩ (ℕ×ℕ):=(ď n×ˢď n).filter (fun p=>p.1<p.2)
def ul(D L:ℝ)(F:ℕ→ℝ→ℂ):Prop:=∃c:ℕ→ℤ→ℂ,(∀a:ℕ,∀v:ℤ,L^D<(a:ℝ)→c a v=0)∧(∀a:ℕ,∀v:ℤ,L^D< |(v:ℝ)|→c a v=0)∧(∑' p:ℕ×ℤ,‖c p.1 p.2‖)≤L^D∧(∀a:ℕ,∀θ:ℝ,F a θ=∑' v:ℤ,c a v*Ù ((v:ℝ)*θ))
def rz(n r:ℕ)(j:ℕ→ℕ):Prop:=(∀á,r≤á→j á=0)∧(∀á Hi,á<Hi→Hi<r→j á<j Hi)∧(∀á,á<r→j á∈ď n)
def ao(n r:ℕ)(j:ℕ→ℕ):Prop:=rz n r j∧(∀á,á+1<r→200*Ç n≤(j (á+1):ℝ)-(j á:ℝ))∧(∀i á,i<á→á<r→200*Ç n≤|(j á:ℝ)-((þ n:ℝ)+(j i:ℝ))/2|)
def ů(F:ℕ→ℝ→ℂ):ℂ:=∫x,(∫θ in Ä (0:ℝ) 1,F (ç x 0) θ)∂A0.Á
def Ś(R:ℕ)(α:ℝ)(j:ℕ):ϛ (2*R)→ℕ:=fun t=>ç α (j+(t:ℕ)-R)
def aS(α:ℝ)(j:ℕ)(r s:ℤ):ℤ:=s*(Ö α j:ℤ)-r*(Ö α (j-1):ℤ)
structure è(R K:ℕ)where
 coeff:(ϛ (2*R)→ℕ)→ℤ→ℤ→ℂ
 gy:ĩ (ϛ (2*R)→ℕ)
 coeff_support:∀w r s,w∉gy→coeff w r s=0
 ld:∀w r s,K<r.natAbs+s.natAbs→coeff w r s=0
def è.at{R K:ℕ}(U:è R K)(α:ℝ)(n j:ℕ):ℂ:=∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),U.coeff (Ś R α j) r s*Ù ((r:ℝ)*b4 α n j+(s:ℝ)*aY α n j)
def ln:ϑ ((ℝ×ℝ)×ℝ×ℝ):=(volume.restrict ((Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)×ˢ(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1))).withDensity (fun z=>Ð (1/(Å 2*(1+z.1.1*z.1.2)^2)))
def Ż(R:ℕ)(p:ℝ×ℝ):ϛ (2*R)→ℕ:=fun t=>if(t:ℕ)<R then ç p.2 (R-1-(t:ℕ))else ç p.1 ((t:ℕ)-R)
def è.eval{R K:ℕ}(U:è R K)(z:(ℝ×ℝ)×ℝ×ℝ):ℂ:=∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),U.coeff (Ż R z.1) r s*Ù ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2)
def è.é{R K:ℕ}(U:è R K):ℂ:=∫z,U.eval z∂ln
lemma l_(t:ℝ)(m:ℤ):Ù (t+(m:ℝ))=Ù t:=by
 unfold Ù;have h:((t+(m:ℝ):ℝ):ℂ)=(t:ℂ)+(m:ℂ):=by push_cast;ring
 rw[h,mul_add,Bd];have h2:Complex.exp (2*(å:ℂ)*ô*(m:ℂ))=1:=by rw[show(2*(å:ℂ)*ô*(m:ℂ))=(m:ℂ)*(2*(å:ℂ)*ô)by ring];exact rC m
 rw[h2,Ϝ]
lemma s_{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α):ϥ α 1=1-(ç α 0:ℝ)*ϥ α 0:=by
 have h:=fq Ľ ć 0;have hx:Ï α 0≠0:=Ń (Ş Ľ ć 0).1;have h2:Ï α 1=(Ï α 0)⁻¹-(ç α 0:ℝ):=by rw[h];ring
 rw[mU α 0,mT,h2,xU,uX hx];ring
lemma se{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(k:ℕ):ϥ α (k+2)=ϥ α k-(ç α (k+1):ℝ)*ϥ α (k+1):=by
 have h:=fq Ľ ć (k+1);have hx:Ï α (k+1)≠0:=Ń (Ş Ľ ć (k+1)).1;have h2:Ï α (k+2)=(Ï α (k+1))⁻¹-(ç α (k+1):ℝ):=by rw[h];ring
 have hb:ϥ α (k+2)=ϥ α (k+1)*Ï α (k+2):=mU α (k+1);rw[hb,h2,mU α k,xU,lD,uX hx];ring
def oW(α:ℝ):ℕ→ℕ|0=>0|1=>1|j+2=>ç α (j+1)*oW α (j+1)+oW α j
lemma nV{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(k:ℕ):ϥ α k=(-1:ℝ)^k*((Ö α k:ℝ)*α-(oW α k:ℝ)):=by
 have os:∀k:ℕ,(ϥ α k=(-1:ℝ)^k*((Ö α k:ℝ)*α-(oW α k:ℝ)))∧(ϥ α (k+1)=(-1:ℝ)^(k+1)*((Ö α (k+1):ℝ)*α-(oW α (k+1):ℝ))):=by
  intro k;induction k with
  |zero=>
   have qu:Ö α 0=1:=rfl;have E4:oW α 0=0:=rfl;have CR:Ö α 1=ç α 0:=rfl;have tj:oW α 1=1:=rfl;refine⟨?_,?_⟩
   ·have:ϥ α 0=α:=by rw[mT];rfl
    rw[this,qu,E4];push_cast;ring
   ·have hb:ϥ α 0=α:=by rw[mT];rfl
    rw[s_ Ľ ć,hb,CR,tj];push_cast;ring
  |succ k ih=>refine⟨ih.2,?_⟩;have hd:Ö α (k+2)=ç α (k+1)*Ö α (k+1)+Ö α k:=rfl;have hn:oW α (k+2)=ç α (k+1)*oW α (k+1)+oW α k:=rfl;rw[show k+1+1=k+2 from rfl,se Ľ ć k,ih.1,ih.2,hd,hn];push_cast;ring
 exact(os k).1
lemma nE{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(n k:ℕ):∃m:ℤ,aY α n k=(-1:ℝ)^k*(Ö α k:ℝ)*(n:ℝ)*α+(m:ℝ):=by obtain⟨F,hF⟩:∃F:ℤ,aY α n k=(n:ℝ)*ϥ α k-(F:ℝ):=⟨⌊(n:ℝ)*ϥ α k⌋,rfl⟩;refine⟨-((-1)^k*(oW α k:ℤ)*(n:ℤ))-F,?_⟩;rw[hF,nV Ľ ć k];push_cast;ring
lemma dJ{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(n j:ℕ)(hj:1≤j)(r s:ℤ):Ù ((r:ℝ)*b4 α n j+(s:ℝ)*aY α n j)=Ù ((-1:ℝ)^j*(aS α j r s:ℝ)*(n:ℝ)*α):=by
 obtain⟨j,rfl⟩:∃j',j=j'+1:=⟨j-1,by omega⟩;obtain⟨m1,h1⟩:=nE Ľ ć n j;obtain⟨m2,h2⟩:=nE Ľ ć n (j+1);have hp:b4 α n (j+1)=aY α n j:=rfl;have hQ:aS α (j+1) r s=s*(Ö α (j+1):ℤ)-r*(Ö α j:ℤ):=by simp[aS]
 have f7:(r:ℝ)*b4 α n (j+1)+(s:ℝ)*aY α n (j+1)=(-1:ℝ)^(j+1)*(aS α (j+1) r s:ℝ)*(n:ℝ)*α+((r*m1+s*m2:ℤ):ℝ):=by rw[hp,h1,h2,hQ];push_cast;ring
 rw[f7,l_]
def ļ(p:ℝ×ℝ):ℝ×ℝ:=(í p.1,((ç p.1 0:ℝ)+p.2)⁻¹)
abbrev cV(R:ℕ):Type:=(ϛ (2*R+1)→ℕ)×(ϛ (2*R+1)→ℝ)×(ϛ (2*R+2)→ℝ)
def wA{R:ℕ}(w:cV R)(t:ℤ):ℕ:=if h:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1 then w.1 ⟨(t+(R:ℤ)).toNat,by omega⟩else 0
def D5{R:ℕ}(w:cV R)(t:ℤ):ℝ:=if h:0≤t+(R:ℤ)+1∧t+(R:ℤ)+1<2*(R:ℤ)+2 then w.2.2 ⟨(t+(R:ℤ)+1).toNat,by omega⟩else 0
def bS(R:ℕ)(α:ℝ)(n j:ℕ):cV R:=(fun i=>ç α (j+(i:ℕ)-R),fun i=>Ï α (j+(i:ℕ)-R),fun i=>aY α n (j+(i:ℕ)-R-1))
lemma sM(R:ℕ)(α:ℝ)(n j:ℕ)(hj:R≤j){t:ℤ}(h1:-(R:ℤ)≤t)(h2:t≤(R:ℤ)):wA (bS R α n j) t=ç α ((j:ℤ)+t).toNat:=by have hc:0≤t+(R:ℤ)∧t+(R:ℤ)<2*(R:ℤ)+1:=⟨by omega,by omega⟩;simp only[wA,bS,ks hc];congr 1;omega
lemma m7(R:ℕ)(α:ℝ)(n j:ℕ)(hj:R+1≤j){t:ℤ}(h1:-(R:ℤ)-1≤t)(h2:t≤(R:ℤ)):D5 (bS R α n j) t=aY α n ((j:ℤ)+t).toNat:=by have hc:0≤t+(R:ℤ)+1∧t+(R:ℤ)+1<2*(R:ℤ)+2:=⟨by omega,by omega⟩;simp only[D5,bS,ks hc];congr 1;omega
def kL(R':ℕ)(w:cV R'):ϛ (2*R')→ℕ:=fun i=>wA w ((i:ℤ)-(R':ℤ))
def è.aa{R' K:ℕ}(U:è R' K)(w:cV R'):ℂ:=∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),U.coeff (kL R' w) r s*Ù ((r:ℝ)*D5 w (-1)+(s:ℝ)*D5 w 0)
lemma è.gM{R' K:ℕ}(U:è R' K)(α:ℝ)(n j:ℕ)(hj:R'+1≤j):U.aa (bS R' α n j)=U.at α n j:=by
 have w4:kL R' (bS R' α n j)=Ś R' α j:=by
  funext i;change wA (bS R' α n j) ((i:ℤ)-(R':ℤ))=ç α (j+(i:ℕ)-R');rw[sM (R:=R') (α:=α) (n:=n) (j:=j) (t:=(i:ℤ)-(R':ℤ)) (by omega) (by omega) (by omega)];have v7:((j:ℤ)+((i:ℤ)-(R':ℤ))).toNat=j+(i:ℕ)-R':=by omega
  simpa[v7]
 have V1:D5 (bS R' α n j) 0=aY α n j:=by
  rw[m7 R' α n j hj (by omega) (by omega)];have v7:((j:ℤ)+0).toNat=j:=by omega
  simpa[v7]
 have VW:D5 (bS R' α n j) (-1)=b4 α n j:=by
  rw[m7 R' α n j hj (by omega) (by omega)];have LV:b4 α n j=aY α n (j-1):=by obtain⟨m,hm⟩:∃m,j=m+1:=⟨j-1,by omega⟩;rw[hm];rfl
  rw[show((j:ℤ)+(-1)).toNat=j-1 by omega,←LV]
 unfold è.aa è.at;simp[w4,VW,V1]
namespace A2
lemma qw(n r:ℕ)(j:ℕ→ℕ)(hj:ao n r j)(á:ℕ)(ζ:á+1<r):j á+⌊200*Ç n⌋₊≤j (á+1):=by
 have h:=hj.2.1 á ζ;rcases uZ (200*Ç n) 0 with h0|h0;·have hz:⌊200*Ç n⌋₊=0:=Nat.floor_eq_zero.2 (Α h0 aW);rw[hz,y1];exact fw (hj.1.2.1 á (á+1) (F' á) ζ)
 ·have wF:((⌊200*Ç n⌋₊:ℕ):ℝ)≤200*Ç n:=Ω h0;have Ϗ:((j á+⌊200*Ç n⌋₊:ℕ):ℝ)≤((j (á+1):ℕ):ℝ):=by push_cast;linarith
  exact_mod_cast Ϗ
def č(n:ℕ)(ji:ℕ):ℝ:=((þ n:ℝ)+(ji:ℝ))/2
def Φ(n ji:ℕ):ℤ:=⌊č n ji-40*Ç n⌋
def a0(n ji:ℕ):ℤ:=⌊č n ji+40*Ç n⌋
lemma kd(n r:ℕ)(j:ℕ→ℕ)(hj:ao n r j)(hH:1≤Ç n)(i á:ℕ)(Ml:i<á)(ζ:á<r):(j á:ℝ)≤(Φ n (j i):ℝ)-100*Ç n∨(a0 n (j i):ℝ)+100*Ç n≤(j á:ℝ):=by
 have h:=hj.2.2 i á Ml ζ;set Hn:ℝ:=Ç n with Xq;set R:ℝ:=č n (j i)with hR;have Nx:(j á:ℝ)-((þ n:ℝ)+(j i:ℝ))/2=(j á:ℝ)-R:=by rw[hR,č]
 rw[Nx]at h;rcases le_abs.1 h with CY|CY;·right;have wF:((a0 n (j i):ℤ):ℝ)≤R+40*Hn:=pC _;linarith
 ·left;have wF:R-40*Hn-1<((Φ n (j i):ℤ):ℝ):=ϣ _;linarith
def jT(c ρ L:ℝ):ℝ:=Real.exp (-c*Ò L)+Real.exp (-c*L^(3/4:ℝ))+ρ^(c*L^(3/4:ℝ))
def Τ(c ρ:ℝ)(n:ℕ):ℝ:=Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)
lemma uO(c ρ:ℝ)(n:ℕ):Τ c ρ n=jT c ρ (Ë n):=rfl
lemma ue(c ρ:ℝ)(hc:0<c)(a2:0<ρ)(ef:ρ<1):∀ᶠL:ℝ in Ę,jT c ρ L≤3*Real.exp (-min c (c*(-Å ρ))*Ò L):=by
 have yo:Å ρ<0:=KD a2 ef;set aD:ℝ:=min c (c*(-Å ρ))with tS;have vn:0<aD:=lE hc (bf hc (neg_pos.2 yo));filter_upwards[ŝ (1:ℝ)]with L nz;have lo:(0:ℝ)≤L:=Ñ ľ nz;have Kh:(0:ℝ)≤Ò L:=dQ L;have hs:Ò L≤L^(3/4:ℝ):=by rw[nu];exact i7 nz (by norm_num)
 have hp:(0:ℝ)≤L^(3/4:ℝ):=Ñ Kh hs;have e1:Real.exp (-c*Ò L)≤Real.exp (-aD*Ò L):=by apply ĉ.2;have h1:aD≤c:=aH _ _;nlinarith
 have e2:Real.exp (-c*L^(3/4:ℝ))≤Real.exp (-aD*Ò L):=by
  apply ĉ.2;have h1:aD≤c:=aH _ _;have KQ:aD*Ò L≤c*L^(3/4:ℝ):=by nlinarith
  linarith
 have e3:ρ^(c*L^(3/4:ℝ))≤Real.exp (-aD*Ò L):=by
  rw[de a2];apply ĉ.2;have h1:aD≤c*(-Å ρ):=ο _ _;have KQ:aD*Ò L≤(c*(-Å ρ))*L^(3/4:ℝ):=by nlinarith
  nlinarith[KQ]
 simp only[jT];linarith
lemma nq(A B c ρ:ℝ)(hc:0<c)(a2:0<ρ)(ef:ρ<1):∀ᶠL:ℝ in Ę,L^B*jT c ρ L≤L^(-A):=by
 have yo:Å ρ<0:=KD a2 ef;set aD:ℝ:=min c (c*(-Å ρ))with tS;have vn:0<aD:=lE hc (bf hc (neg_pos.2 yo));have os:∀ᶠL:ℝ in Ę,(3:ℝ)*(L^(A+B)*Real.exp (-aD*Ò L))≤1:=by
  have h0:ê (fun x:ℝ=>x^(2*(A+B))*Real.exp (-aD*x)) Ę (𝓝 0):=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*(A+B)) aD vn;have h1:∀ᶠx:ℝ in Ę,x^(2*(A+B))*Real.exp (-aD*x)≤1/3:=KL (by norm_num) h0;have h2:=xJ.eventually h1;filter_upwards[h2,ŝ (0:ℝ)]with L hL lo;have vc:(Ò L)^(2*(A+B))=L^(A+B):=by rw[nu,←eV lo];congr 1;ring
  rw[vc]at hL;linarith
 filter_upwards[os,ue c ρ hc a2 ef,eventually_gt_atTop (0:ℝ)]with L f7 Pl lo;have Wf:L^B=L^(-A)*L^(A+B):=by rw[←eW lo];congr 1;ring
 have ö:(0:ℝ)<L^(-A):=į lo _;calc L^B*jT c ρ L≤L^B*(3*Real.exp (-aD*Ò L)):=È Pl (a7 lo.le B)
 _=L^(-A)*(3*(L^(A+B)*Real.exp (-aD*Ò L))):=by rw[Wf];ring
 _≤L^(-A)*1:=È f7 ö.le
 _=L^(-A):=Ϝ _
lemma g5(A B c ρ:ℝ)(hc:0<c)(a2:0<ρ)(ef:ρ<1):∀ᶠn:ℕ in Ę,(Ë n)^B*Τ c ρ n≤(Ë n)^(-A):=by have ew:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;simpa only[uO]using ew.eventually (nq A B c ρ hc a2 ef)
def cylinder(d:ℕ)(w:ℕ→ℕ):b0 ℝ:={α∈Ä (0:ℝ) 1|∀i,i<d→ç α i=w i}
def Ģ(K:ℝ)(g:ℝ→ℝ):Prop:=(∀x∈Ä (0:ℝ) 1,|g x|≤K)∧ú g (Ä (0:ℝ) 1)≤Ð K
end A2
namespace B4
open A2
def Ŗ(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ):Prop:=∀á,á<r→(∀a:ℕ,∀v:ℤ,L^D<(a:ℝ)→c á a v=0)∧(∀a:ℕ,∀v:ℤ,L^D< |(v:ℝ)|→c á a v=0)∧(∑' p:ℕ×ℤ,‖c á p.1 p.2‖)≤L^D∧(∀a:ℕ,∀θ:ℝ,F á a θ=∑' v:ℤ,c á a v*Ù ((v:ℝ)*θ))
lemma qa(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(hF:∀á,á<r→ul D L (F á)):∃c:ℕ→ℕ→ℤ→ℂ,Ŗ r D L F c:=by classical refine⟨fun á=>if h:á<r then(hF á h).choose else fun _ _=>0,?_⟩;intro á ζ;simp only[ks ζ];exact(hF á ζ).choose_spec
def ō(D L:ℝ):ĩ ℤ:=Ğ (-(⌊L^D⌋₊:ℤ)) (⌊L^D⌋₊:ℤ)
def ξ(r:ℕ)(D L:ℝ):ĩ (ϛ r→ℤ):=so (fun _=>ō D L)
def Ŷ(n r:ℕ)(j:ℕ→ℕ)(c:ℕ→ℕ→ℤ→ℂ)(v:ϛ r→ℤ):ℂ:=∫α in Ä (0:ℝ) 1,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù (∑á:ϛ r,(v á:ℝ)*aY α n (j á))
lemma wo(D L:ℝ):((ō D L).card:ℤ)=2*(⌊L^D⌋₊:ℤ)+1:=by have hk:(0:ℤ)≤(⌊L^D⌋₊:ℤ):=cL _;have h:=Int.card_Icc_of_le (a:=-(⌊L^D⌋₊:ℤ)) (b:=(⌊L^D⌋₊:ℤ)) (by omega);rw[ō,h];ring
lemma s7(r:ℕ)(D L:ℝ):(ξ r D L).card=(ō D L).card^r:=Fintype.card_piFinset_const _ _
lemma q1(r:ℕ)(D L:ℝ)(hL:1≤L)(hD:0≤D):((ξ r D L).card:ℝ)≤3^r*L^(D*r):=by
 have lo:(0:ℝ)≤L:=Ñ ľ hL;have Kq:(1:ℝ)≤L^D:=dR hL hD;have xp:((ō D L).card:ℝ)≤3*L^D:=by
  have h1:((ō D L).card:ℤ)=2*(⌊L^D⌋₊:ℤ)+1:=wo D L;have h2:((ō D L).card:ℝ)=2*((⌊L^D⌋₊:ℕ):ℝ)+1:=by exact_mod_cast h1
  have h3:((⌊L^D⌋₊:ℕ):ℝ)≤L^D:=Ω (by linarith);rw[h2];linarith
 have Ϗ:((ξ r D L).card:ℝ)=((ō D L).card:ℝ)^r:=by rw[s7];push_cast;ring
 rw[Ϗ];have Ŏ:((ō D L).card:ℝ)^r≤(3*L^D)^r:=by gcongr
 refine Ñ Ŏ (gt ?_);rw[uW,←Ų (L^D) r,←eV lo]
lemma ϕ(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c)(á:ℕ)(ζ:á<r)(a:ℕ)(v:ℤ)(hv:v∉ō D L):c á a v=0:=by
 refine(hc á ζ).2.1 a v ?_;rw[ō,Η]at hv;push_neg at hv;have hint:((⌊L^D⌋₊:ℤ))+1≤|v|:=by
  rcases lt_or_ge v (-(⌊L^D⌋₊:ℤ))with h|h;·rw[abs_of_nonpos (by omega)];omega
  ·have h2:=hv h;rw[æ (by omega)];omega
 have hR:((⌊L^D⌋₊:ℕ):ℝ)+1≤|(v:ℝ)|:=by rw[←Oy];exact_mod_cast hint
 have wF:L^D<(⌊L^D⌋₊:ℕ)+1:=Ĩ (L^D);linarith
lemma ru{c ρ:ℝ}(K6:0<ρ)(n:ℕ):0≤Τ c ρ n:=by have h1:(0:ℝ)<Real.exp (-c*Ò (Ë n)):=ã _;have h2:(0:ℝ)<Real.exp (-c*Ç n):=ã _;have h3:(0:ℝ)<ρ^(c*Ç n):=į K6 _;unfold Τ;linarith
lemma lN{c ρ ρ₂:ℝ}(n:ℕ)(nK:0<ρ₂)(mg:ρ₂<1)(K6:ρ₂≤ρ)(wG:0<c)(Ty:c≤200)(hH:0≤Ç n):ρ₂^(200*Ç n)≤Τ c ρ n:=by
 have rU:c*Ç n≤200*Ç n:=by nlinarith
 have e1:ρ₂^(200*Ç n)≤ρ₂^(c*Ç n):=ń nK mg.le rU;have e2:ρ₂^(c*Ç n)≤ρ^(c*Ç n):=aK nK.le K6 (by nlinarith);have h1:(0:ℝ)<Real.exp (-c*Ò (Ë n)):=ã _;have h2:(0:ℝ)<Real.exp (-c*Ç n):=ã _;unfold Τ;linarith
lemma ka{c ρ c₃ ρ₃:ℝ}(n:ℕ)(a2:0<ρ)(ef:ρ<1)(vM:0<ρ₃)(Ht:ρ₃≤ρ)(wG:0<c)(Ar:c≤c₃)(hH:0≤Ç n):Real.exp (-c₃*Ò (Ë n))+Real.exp (-c₃*Ç n)+ρ₃^(c₃*Ç n)≤Τ c ρ n:=by
 have hs:(0:ℝ)≤Ò (Ë n):=dQ _;have e1:Real.exp (-c₃*Ò (Ë n))≤Real.exp (-c*Ò (Ë n)):=by apply ĉ.2;nlinarith
 have e2:Real.exp (-c₃*Ç n)≤Real.exp (-c*Ç n):=by apply ĉ.2;nlinarith
 have e3:ρ₃^(c₃*Ç n)≤ρ^(c*Ç n):=by have h1:ρ₃^(c₃*Ç n)≤ρ^(c₃*Ç n):=aK vM.le Ht (by nlinarith);have h2:ρ^(c₃*Ç n)≤ρ^(c*Ç n):=ń a2 ef.le (by nlinarith);linarith
 unfold Τ;linarith
lemma jz(w:ℕ→ℕ):cylinder 0 w=Ä (0:ℝ) 1:=by
 ext α;constructor;·exact fun h=>h.1
 ·exact fun h=>⟨h,fun i hi=>absurd hi (Hg i)⟩
lemma pf:0<(A0.Á (Ä (0:ℝ) 1)).toReal:=by
 have a':Ą (0:ℝ) (1/2)⊆Ä (0:ℝ) 1:=by intro x hx;exact⟨hx.1,by linarith[hx.2]⟩
 have h1:A0.Á.real (Ą (0:ℝ) (1/2))=(Å (1+1/2)-Å (1+0))/Å 2:=A0.ey mY (by norm_num) (by norm_num);have h2:0<A0.Á.real (Ą (0:ℝ) (1/2)):=by
  rw[h1];have e:(1:ℝ)+0=1:=by norm_num
  rw[e,KC,fv];exact W4 (ĳ (by norm_num)) (ĳ (by norm_num))
 have h3:A0.Á.real (Ą (0:ℝ) (1/2))≤A0.Á.real (Ä (0:ℝ) 1):=measureReal_mono a' (SQ _ _);have h4:A0.Á.real (Ä (0:ℝ) 1)=(A0.Á (Ä (0:ℝ) 1)).toReal:=ħ _ _;linarith[h4▸h3]
end B4
namespace B3
open A2
lemma pd(m n:ℕ)(x:ℝ):A0.Ü m (A0.Ü n x)=A0.Ü (m+n) x:=by simp[A0.Ü,ts]
lemma ak(α:ℝ)(j:ℕ):Ï α j=A0.Ü j α:=rfl
def ua(bs:û (ℕ×(ℝ→ℝ))):ℕ:=(bs.map cz).sum
@[simp]lemma JO:ua []=0:=rfl
@[simp]lemma xA(p:ℕ×(ℝ→ℝ))(bs:û (ℕ×(ℝ→ℝ))):ua (p::bs)=p.1+ua bs:=rfl
lemma fP(as cs:û (ℕ×(ℝ→ℝ)))(x:ℝ):A4.Í (as++cs) x=A4.Í as x*A4.Í cs (A0.Ü (ua as) x):=by induction as generalizing x with|nil=>simp[A0.bx]|cons p as ih=>rw[tr,A4.ϫ,A4.ϫ,ih,xA,pd,Om p.1 (ua as)];ring
lemma jn(as cs:û (ℕ×(ℝ→ℝ))):A4.Ć (as++cs)=A4.Ć as*A4.Ć cs:=by simp[A4.Ć,List.map_append,List.prod_append]
structure d5(A:ℝ)(g:ℝ→ℝ):Prop where
 x8:Ô g
 bd:∀x,|g x|≤A
structure cX(A:ℝ)(g:ℝ→ℝ):Prop where
 x8:Ô g
 nonneg:∀x,0≤g x
 le:∀x,g x≤A
 var:ú g (Ä (0:ℝ) 1)≤Ð A
lemma cX.pc{A:ℝ}{g:ℝ→ℝ}(h:cX A g):A0.Û g:=fun _ _=>h.nonneg _
lemma cX.p8{A:ℝ}{g:ℝ→ℝ}(h:cX A g):A0.Ý A g:=fun _ _=>h.le _
lemma cX.rt{A:ℝ}{g:ℝ→ℝ}(h:cX A g):d5 A g:=⟨h.x8,fun x=>gv.2 ⟨by linarith[h.nonneg x,h.le x],h.le x⟩⟩
lemma l2(f:ℝ→ℝ)(c:ℝ)(s:b0 ℝ):ú (fun x=>f x+c) s≤ú f s:=by
 refine W3 ?_;rintro⟨n,⟨u,hu,us⟩⟩;have Ŏ:∀i:ℕ,edist (f (u (i+1))+c) (f (u i)+c)=edist (f (u (i+1))) (f (u i)):=by intro i;simp only[JU,b8];congr 1;ring_nf
 calc∑i∈Æ n,edist ((fun x=>f x+c) (u (i+1))) ((fun x=>f x+c) (u i))=∑i∈Æ n,edist (f (u (i+1))) (f (u i)):=â rfl (fun i _=>Ŏ i)
 _≤ú f s:=jq (f:=f) (n:=n) hu us
lemma aR(c:ℝ)(f:ℝ→ℝ)(s:b0 ℝ):ú (fun x=>c*f x) s≤Ð |c| *ú f s:=by
 refine W3 ?_;rintro⟨n,⟨u,hu,us⟩⟩;have Ŏ:∀i:ℕ,edist (c*f (u (i+1))) (c*f (u i))=Ð |c| *edist (f (u (i+1))) (f (u i)):=by intro i;simp only[JU,b8];rw[←ϙ (ÿ c),←Ĳ];congr 2;ring
 calc∑i∈Æ n,edist ((fun x=>c*f x) (u (i+1))) ((fun x=>c*f x) (u i))=Ð |c| *∑i∈Æ n,edist (f (u (i+1))) (f (u i)):=by rw[Ĺ];exact â rfl (fun i _=>Ŏ i)
 _≤Ð |c| *ú f s:=by gcongr;exact jq (f:=f) (n:=n) hu us
def me(B:ℝ)(p:ℝ→ℝ):ℝ→ℝ:=fun x=>if x≤0 then-B else if 1≤x then B else p x
lemma md{B:ℝ}{p:ℝ→ℝ}{x:ℝ}(hx:x∈Ä (0:ℝ) 1):me B p x=p x:=by rw[me,Ψ (pw.2 hx.1),Ψ (pw.2 hx.2)]
lemma rL{B:ℝ}{p:ℝ→ℝ}(hp:n1 p (Ä (0:ℝ) 1))(hb:∀x∈Ä (0:ℝ) 1,|p x|≤B):gw (me B p):=by
 have wH:(0:ℝ)≤B:=Ñ (ÿ _) (hb (1/2) (by norm_num));intro a b ny;rw[me,me];by_cases vq:a≤0
 ·rw[af vq];by_cases mJ:b≤0;·rw[af mJ]
  ·rw[Ψ mJ];by_cases lX:1≤b;·rw[af lX];linarith
   ·rw[Ψ lX];have aL:b∈Ä (0:ℝ) 1:=⟨pw.1 mJ,pw.1 lX⟩;have h2:=gv.1 (hb b aL);linarith[h2.1]
 ·rw[Ψ vq];by_cases xs:1≤a
  ·have lX:1≤b:=Ñ xs ny;have mJ:¬b≤0:=by intro h;linarith
   rw[af xs,Ψ mJ,af lX]
  ·rw[Ψ xs];have Dd:a∈Ä (0:ℝ) 1:=⟨pw.1 vq,pw.1 xs⟩;have mJ:¬b≤0:=by intro h;linarith[Dd.1]
   rw[Ψ mJ];by_cases lX:1≤b;·rw[af lX];exact Ñ (gu _) (hb a Dd)
   ·rw[Ψ lX];exact hp Dd ⟨pw.1 mJ,pw.1 lX⟩ ny
lemma lg{B:ℝ}{p:ℝ→ℝ}(hp:n1 p (Ä (0:ℝ) 1))(hb:∀x∈Ä (0:ℝ) 1,|p x|≤B):Ô (me B p):=(rL hp hb).measurable
def wp(K:ℝ)(g:ℝ→ℝ):ℝ→ℝ:=fun x=>me K (B9.AW g) x-me (2*K) (B9.G_ g) x
lemma rj{K:ℝ}(hK:0≤K){g:ℝ→ℝ}(sZ:Ģ K g):Ô (wp K g):=zP (lg (B9.lz sZ.2) (fun _ hx=>B9.q2 hK sZ.2 hx)) (lg (B9.ly sZ.2) (fun _ hx=>B9.uj hK sZ.2 sZ.1 hx))
lemma sa{K:ℝ}{g:ℝ→ℝ}{x:ℝ}(hx:x∈Ä (0:ℝ) 1):wp K g x=g x:=by rw[wp,md hx,md hx];exact B9.pq g x
def jB(K:ℝ)(g:ℝ→ℝ):ℝ→ℝ:=fun x=>max (-K) (min K (wp K g x))
lemma qP{K:ℝ}(hK:0≤K){g:ℝ→ℝ}(sZ:Ģ K g):Ô (jB K g):=Ċ.max (Ċ.min (rj hK sZ))
lemma ms{K:ℝ}{g:ℝ→ℝ}(sZ:Ģ K g){x:ℝ}(hx:x∈Ä (0:ℝ) 1):jB K g x=g x:=by have h:=gv.1 (sZ.1 x hx);rw[jB,sa hx,DQ h.2,q5 h.1]
lemma pr{K:ℝ}(hK:0≤K)(g:ℝ→ℝ)(x:ℝ):-K≤jB K g x∧jB K g x≤K:=⟨Ă _ _,max_le (by linarith) (aH _ _)⟩
lemma r0{K:ℝ}(hK:0≤K){g:ℝ→ℝ}(sZ:Ģ K g):cX (2*K) (fun x=>jB K g x+K):=by
 refine⟨(qP hK sZ).add_const K,?_,?_,?_⟩;·intro x;linarith[(pr hK g x).1]
 ·intro x;linarith[(pr hK g x).2]
 ·have sz:EqOn (fun x=>jB K g x+K) (fun x=>g x+K) (Ä (0:ℝ) 1):=by intro x hx;show jB K g x+K=g x+K;rw[ms sZ hx]
  rw[a6 sz];exact Ñ (l2 g K (Ä (0:ℝ) 1)) (Ñ sZ.2 (ż (by linarith)))
lemma t_{K:ℝ}(hK:0≤K):cX (2*K) (fun _:ℝ=>K):=by
 refine⟨Ċ,fun _=>hK,fun _=>by linarith,?_⟩;have a':(((fun _:ℝ=>K)''(Ä (0:ℝ) 1))).Subsingleton:=by rintro a⟨x,-,rfl⟩b⟨y,-,rfl⟩;rfl
 rw[sG a'];exact WV
lemma ps{A:ℝ}(hA:0≤A):∀(bs:û (ℕ×(ℝ→ℝ))),(∀p∈bs,d5 A p.2)→∀x:ℝ,|A4.Í bs x|≤A^bs.length:=by
 intro bs;induction bs with
 |nil=>intro _ x;simp
 |cons p õ ih=>
  intro h x;have hp:d5 A p.2:=h p (by simp);have hr:∀q∈õ,d5 A q.2:=fun q hq=>h q (by simp[hq]);have h1:=ih hr (A0.Ü p.1 x);rw[A4.ϫ,Ĳ,dT];calc|p.2 (A0.Ü p.1 x)| *|A4.Í õ (A0.Ü p.1 x)|≤A*A^õ.length:=ī (hp.bd _) h1 (ÿ _) hA
  _=A^(õ.length+1):=by ring
lemma ee{A:ℝ}(hA:0≤A)(bs:û (ℕ×(ℝ→ℝ)))(h:∀p∈bs,d5 A p.2)(d:ℕ):ł (fun α=>A4.Í bs (A0.Ü d α)) A0.Á:=by have hm:Ô (fun α=>A4.Í bs (A0.Ü d α)):=(A4.Ĭ bs (fun p hp=>(h p hp).x8)).comp (A0.Γ d);refine ē hm.aestronglyMeasurable (A^bs.length) ?_;refine ä (fun α=>?_);rw[à];exact ps hA bs h _
lemma i2{A:ℝ}{g:ℝ→ℝ}(h:d5 A g):ł g A0.Á:=by refine ē h.x8.aestronglyMeasurable A ?_;refine ä (fun x=>?_);rw[à];exact h.bd x
def bl(S:b0 ℝ)(d:ℕ)(bs:û (ℕ×(ℝ→ℝ))):ℝ:=A4.ψ S (fun α=>A4.Í bs (A0.Ü d α))-A4.Ć bs
lemma wn(S:b0 ℝ){F G:ℝ→ℝ}(hF:ť F S A0.Á)(hG:ť G S A0.Á):A4.ψ S (fun x=>F x-G x)=A4.ψ S F-A4.ψ S G:=by rw[A4.ψ,A4.ψ,A4.ψ,fi hF hG,sub_div]
lemma sS(S:b0 ℝ)(d:ℕ){A:ℝ}(hA:0≤A)(as õ:û (ℕ×(ℝ→ℝ)))(p:ℕ×(ℝ→ℝ)){h c:ℝ→ℝ}(D_:∀x,p.2 x=h x-c x)(VO:∀q∈as,d5 A q.2)(LO:∀q∈õ,d5 A q.2)(hh:d5 A h)(hc:d5 A c):bl S d (as++p::õ)=bl S d (as++(p.1,h)::õ)-bl S d (as++(p.1,c)::õ):=by
 have aL:∀(u:ℝ→ℝ),d5 A u→∀q∈as++(p.1,u)::õ,d5 A q.2:=by
  intro u hu q hq;rcases uB.1 hq with BN|BN;·exact VO q BN
  ·rcases gO.1 BN with rfl|BM;·exact hu
   ·exact LO q BM
 have ra:∀x,A4.Í (as++p::õ) x=A4.Í (as++(p.1,h)::õ) x-A4.Í (as++(p.1,c)::õ) x:=by intro x;rw[fP,fP,fP,A4.ϫ,A4.ϫ,A4.ϫ];simp only[D_];ring
 have fr:(fun α=>A4.Í (as++p::õ) (A0.Ü d α))=fun α=>A4.Í (as++(p.1,h)::õ) (A0.Ü d α)-A4.Í (as++(p.1,c)::õ) (A0.Ü d α):=funext (fun α=>ra _);have Rj:A4.Ć (as++p::õ)=A4.Ć (as++(p.1,h)::õ)-A4.Ć (as++(p.1,c)::õ):=by
  have hint:(∫x,p.2 x∂A0.Á)=(∫x,h x∂A0.Á)-(∫x,c x∂A0.Á):=by rw[←fi (i2 hh) (i2 hc)];exact Ď (ä D_)
  rw[jn,jn,jn,A4.bc,A4.bc,A4.bc,hint];ring
 rw[bl,bl,bl,fr,Rj,wn S (ee hA _ (aL h hh) d).integrableOn (ee hA _ (aL c hc) d).integrableOn];ring
def jC(A:ℝ)(M n:ℕ):ℝ:=478*((n:ℝ)+1)*(8*A)^n*A*Ò (527/540)^M
def jp(A:ℝ)(g:ℝ→ℝ):Prop:=∃h c:ℝ→ℝ,(∀x,g x=h x-c x)∧cX A h∧cX A c
lemma jp.rt{A:ℝ}{g:ℝ→ℝ}(hg:jp A g):d5 A g:=by
 obtain⟨h,c,D_,hh,hc⟩:=hg;refine⟨?_,?_⟩;·have:g=fun x=>h x-c x:=funext D_;rw[this];exact hh.x8.sub hc.x8
 ·intro x;rw[D_ x];exact gv.2 ⟨by linarith[hh.nonneg x,hc.le x],by linarith[hh.le x,hc.nonneg x]⟩
lemma pT(w:û ℕ)(hw:∀q∈w,0<q)(ö:0<(A0.Á (A0.À w)).toReal){A:ℝ}(hA:1≤A)(M:ℕ):∀(bs as:û (ℕ×(ℝ→ℝ))),(∀p∈as,cX A p.2)→(∀p∈as,M≤p.1)→(∀p∈bs,jp A p.2)→(∀p∈bs,M≤p.1)→|bl (A0.À w) w.length (as++bs)|≤2^bs.length*jC A M (as.length+bs.length):=by
 have t8:(0:ℝ)≤A:=Ñ ľ hA;intro bs;induction bs with
 |nil=>intro as yF I3 _ _;have is:=B9.vI w hw ö A hA M as (fun p hp=>(yF p hp).x8) (fun p hp=>(yF p hp).pc) (fun p hp=>(yF p hp).p8) (fun p hp=>(yF p hp).var) I3;rw[List.append_nil];simp only[uC,y1,pow_zero,ŵ,jC,bl];exact is
 |cons p õ ih=>
  intro as yF I3 LJ eg;obtain⟨h,c,D_,hh,hc⟩:=LJ p (by simp);have zh:∀q∈õ,jp A q.2:=fun q hq=>LJ q (by simp[hq]);have v3:∀q∈õ,M≤q.1:=fun q hq=>eg q (by simp[hq]);have UX:M≤p.1:=eg p (by simp);have Rp:∀q∈as,d5 A q.2:=fun q hq=>(yF q hq).rt;have HU:∀q∈õ,d5 A q.2:=fun q hq=>(zh q hq).rt;have ś:=sS (A0.À w) w.length t8 as õ p D_ Rp HU hh.rt hc.rt;have MH:∀(u:ℝ→ℝ),cX A u→∀q∈as++[(p.1,u)],cX A q.2:=by
   intro u hu q hq;rcases uB.1 hq with BN|BN;·exact yF q BN
   ·rcases gO.1 BN with rfl|BM;·exact hu
    ·simp at BM
  have MG:∀(u:ℝ→ℝ),∀q∈as++[(p.1,u)],M≤q.1:=by
   intro u q hq;rcases uB.1 hq with BN|BN;·exact I3 q BN
   ·rcases gO.1 BN with rfl|BM;·exact UX
    ·simp at BM
  have os:∀u:ℝ→ℝ,cX A u→|bl (A0.À w) w.length (as++(p.1,u)::õ)|≤2^õ.length*jC A M (as.length+(õ.length+1)):=by
   intro u hu;have D6:as++(p.1,u)::õ=(as++[(p.1,u)])++õ:=by simp
   rw[D6];have Eb:=ih (as++[(p.1,u)]) (MH u hu) (MG u) zh v3;have Ŵ:(as++[(p.1,u)]).length+õ.length=as.length+(õ.length+1):=by simp only[List.length_append,dT,uC];omega
   rwa[Ŵ]at Eb
  rw[ś,dT];calc|bl (A0.À w) w.length (as++(p.1,h)::õ)-bl (A0.À w) w.length (as++(p.1,c)::õ)|≤|bl (A0.À w) w.length (as++(p.1,h)::õ)|+|bl (A0.À w) w.length (as++(p.1,c)::õ)|:=W5 _ _
  _≤2^õ.length*jC A M (as.length+(õ.length+1))+2^õ.length*jC A M (as.length+(õ.length+1)):=Ĝ (os h hh) (os c hc)
  _=2^(õ.length+1)*jC A M (as.length+(õ.length+1)):=by ring
def ĸ:(ℕ→ℕ)→(ℕ→ℝ→ℝ)→ℕ→ℕ→û (ℕ×(ℝ→ℝ))|_,_,_,0=>[]|t,G,jK,(n+1)=>(t 0-jK,G 0)::ĸ (fun i=>t (i+1)) (fun i=>G (i+1)) (t 0) n
@[simp]lemma G'(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(jK:ℕ):ĸ t G jK 0=[]:=rfl
@[simp]lemma mu(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(jK n:ℕ):ĸ t G jK (n+1)=(t 0-jK,G 0)::ĸ (fun i=>t (i+1)) (fun i=>G (i+1)) (t 0) n:=rfl
lemma uR:∀(n:ℕ)(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(jK:ℕ),(ĸ t G jK n).length=n:=by intro n;induction n with|zero=>intro _ _ _;simp|succ n ih=>intro t G jK;simp[ih]
lemma yS:∀(n:ℕ)(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(jK:ℕ),∀p∈ĸ t G jK n,∃i,i<n∧p.2=G i:=by
 intro n;induction n with
 |zero=>intro _ _ _ p hp;simp at hp
 |succ n ih=>
  intro t G jK p hp;rw[mu]at hp;rcases gO.1 hp with rfl|Ki;·exact⟨0,by omega,rfl⟩
  ·obtain⟨i,hi,QB⟩:=ih (fun i=>t (i+1)) (fun i=>G (i+1)) (t 0) p Ki;exact⟨i+1,by omega,QB⟩
lemma yT(M:ℕ):∀(n:ℕ)(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(jK:ℕ),jK+M≤t 0→(∀i,t i+M≤t (i+1))→∀p∈ĸ t G jK n,M≤p.1:=by
 intro n;induction n with
 |zero=>intro _ _ _ _ _ p hp;simp at hp
 |succ n ih=>
  intro t G jK Gw ht p hp;rw[mu]at hp;rcases gO.1 hp with rfl|Ki;·exact Nat.le_sub_of_add_le (by omega)
  ·exact ih (fun i=>t (i+1)) (fun i=>G (i+1)) (t 0) (ht 0) (fun i=>ht (i+1)) p Ki
lemma qd:∀(n:ℕ)(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(jK:ℕ)(α:ℝ),jK≤t 0→(∀i,t i≤t (i+1))→A4.Í (ĸ t G jK n) (A0.Ü jK α)=∏i∈Æ n,G i (A0.Ü (t i) α):=by
 intro n;induction n with
 |zero=>intro _ _ _ _ _ _;simp
 |succ n ih=>
  intro t G jK α Gw ht;have Ŏ:A0.Ü (t 0-jK) (A0.Ü jK α)=A0.Ü (t 0) α:=by rw[pd,DV Gw]
  rw[mu,A4.ϫ,Ŏ,ih (fun i=>t (i+1)) (fun i=>G (i+1)) (t 0) α (ht 0) (fun i=>ht (i+1)),wB];ring
lemma sd:∀(n:ℕ)(t:ℕ→ℕ)(G:ℕ→ℝ→ℝ)(jK:ℕ),A4.Ć (ĸ t G jK n)=∏i∈Æ n,∫x,G i x∂A0.Á:=by intro n;induction n with|zero=>intro _ _ _;simp|succ n ih=>intro t G jK;rw[mu,A4.bc,ih (fun i=>t (i+1)) (fun i=>G (i+1)) (t 0),wB];ring
def ty(M s:ℕ)(t:ℕ→ℕ):ℕ→ℕ:=fun i=>if i<s then t i else t (s-1)+M*(i+1-s)
lemma Ex{M s:ℕ}{t:ℕ→ℕ}{i:ℕ}(h:i<s):ty M s t i=t i:=af h
lemma u_{d M s:ℕ}{t:ℕ→ℕ}(h0:d+M≤t 0):d+M≤ty M s t 0:=by
 rw[ty];by_cases hs:0<s;·rw[af hs];exact h0
 ·rw[Ψ hs];have:s=0:=by omega
  subst this;simp;omega
lemma u'{M s:ℕ}{t:ℕ→ℕ}(Ŏ:∀i,i+1<s→t i+M≤t (i+1))(i:ℕ):ty M s t i+M≤ty M s t (i+1):=by
 rw[ty,ty];by_cases hi:i<s
 ·by_cases CE:i+1<s;·rw[af hi,af CE];exact Ŏ i CE
  ·rw[af hi,Ψ CE];have UE:s=i+1:=by omega
   subst UE;simp
 ·have hs:s≤ i:=Nat.not_lt.1 hi;have CE:¬(i+1<s):=by omega
  have lW:i+1+1-s=(i+1-s)+1:=by omega
  rw[Ψ hi,Ψ CE,lW,Nat.mul_succ];exact gt (by ring)
lemma ta(N:ℕ):∀ᵐα∂A0.Á,∀k,k<N→A0.Ü k α∈Ä (0:ℝ) 1:=by
 have Kn:A0.Á (A0.bL N)=0:=A0.f9 N;have MK:∀ᵐα∂A0.Á,α∉A0.bL N:=by rw[wx];simpa using Kn
 filter_upwards[A4.Ť,MK]with α Ľ Lb;intro k hk;have h1:A0.Ü k α∈Ą (0:ℝ) 1:=A0.eh ⟨Ľ.1,Ľ.2.le⟩ Lb hk;cases k with|zero=>rw[A0.bx];exact Ľ|succ j=>exact⟨h1.1,(A0.gK j α).2⟩
lemma nW:∀ᵐα∂A0.Á,∀k:ℕ,A0.Ü k α∈Ä (0:ℝ) 1:=by rw[ae_all_iff];intro k;filter_upwards[ta (k+1)]with α Ľ;exact Ľ k (by omega)
def b6(d:ℕ)(w:ℕ→ℕ):û ℕ:=(List.range d).map w
@[simp]lemma AB(d:ℕ)(w:ℕ→ℕ):(b6 d w).length=d:=by simp[b6]
lemma gL:A0.ð 0=(∅:b0 ℝ):=by rw[A0.ð];rw[Set.Ioc_eq_empty];push_neg;norm_num
lemma jP:∀(v:û ℕ),0∈v→A0.À v=∅:=by
 intro v;induction v with
 |nil=>intro h;simp at h
 |cons q qs ih=>
  intro h;rcases gO.1 h with hq|h';·show A0.ð q∩_=∅;rw[←hq,gL,Set.empty_inter]
  ·show A0.ð q∩_=∅;rw[ih h',Set.preimage_empty,Set.inter_empty]
lemma m6{v:û ℕ}(ö:0<(A0.Á (A0.À v)).toReal):∀q∈v,0<q:=by
 intro q hq;rcases Β q with rfl|h;·exfalso;rw[jP v hq]at ö;simp at ö
 ·exact h
lemma cp(α:ℝ)(i:ℕ):ç α i=A0.bO i α:=rfl
lemma fo:∀(v:û ℕ)(α:ℝ),(∀k:ℕ,A0.Ü k α∈Ä (0:ℝ) 1)→(α∈A0.À v↔∀i,∀h:i<v.length,A0.bO i α=v[i]'h):=by
 intro v;induction v with
 |nil=>
  intro α Ľ;constructor;·intro _ i hi;simp at hi
  ·intro _;show α∈Ba (0:ℝ) 1;have h0:=Ľ 0;rw[A0.bx]at h0;exact⟨h0.1.le,h0.2⟩
 |cons q qs ih=>
  intro α Ľ;have h0:=Ľ 0;rw[A0.bx]at h0;have ze:α∈Ą (0:ℝ) 1:=⟨h0.1,h0.2.le⟩;have tL:∀k:ℕ,A0.Ü k (A0.í α)=A0.Ü (k+1) α:=by intro k;simp[A0.Ü,υ]
  have zb:∀k:ℕ,A0.Ü k (A0.í α)∈Ä (0:ℝ) 1:=by intro k;rw[tL k];exact Ľ (k+1)
  have mH:∀i:ℕ,A0.bO i (A0.í α)=A0.bO (i+1) α:=by intro i;rw[A0.bO,A0.bO,tL i]
  have qu:A0.bO 0 α=A0.aU α:=by rw[A0.bO,A0.bx]
  have Ϗ:=A0.dv ze;have Tt:α∈A0.ð q↔A0.bO 0 α=q:=by
   constructor
   ·intro hm;rcases Β q with rfl|hq;·rw[gL]at hm;exact absurd hm (Set.notMem_empty _)
    ·have Vq:=(A0.ó ze q hq).2 hm;rw[qu];exact_mod_cast Ϗ.trans Vq
   ·intro hm;rw[qu]at hm;have hq:0<q:=by rw[←hm];exact A0.iw ze
    refine(A0.ó ze q hq).1 ?_;rw[←Ϗ,hm]
  have EN:A0.À (q::qs)=A0.ð q∩A0.í⁻¹' A0.À qs:=rfl;rw[EN];constructor
  ·rintro⟨h1,h2⟩i hi;cases i with
   |zero=>simpa using Tt.1 h1
   |succ j=>
    have hj:j<qs.length:=by simpa using hi
    have Aa:=(ih (A0.í α) zb).1 h2 j hj;rw[mH j]at Aa;simpa using Aa
  ·intro h;refine⟨Tt.2 (h 0 (by simp)),?_⟩;refine(ih (A0.í α) zb).2 (fun j hj=>?_);rw[mH j];have tl:=h (j+1) (by simpa using hj);simpa using tl
lemma gN(d:ℕ)(w:ℕ→ℕ):(cylinder d w:b0 ℝ)=ᵐ[A0.Á]A0.À (b6 d w):=by
 rw[g9];filter_upwards[nW]with α Ľ;have Qv:=fo (b6 d w) α Ľ;have h0:=Ľ 0;rw[A0.bx]at h0;have Mu:∀i(h:i<(b6 d w).length),(b6 d w)[i]'h=w i:=by intro i h;simp[b6]
 rw[Qv];constructor;·intro aL i hi;rw[Mu i hi,←cp];exact aL.2 i (by simpa[b6]using hi)
 ·intro h;refine⟨h0,fun i hi=>?_⟩;rw[cp];have xP:i<(b6 d w).length:=by simpa[b6]using hi
  have:=h i xP;rwa[Mu i xP]at this
lemma uP(s d M:ℕ)(w:ℕ→ℕ)(t:ℕ→ℕ)(g:ℕ→ℝ→ℝ)(sZ:∀i,i<s→Ģ 1 (g i))(h0:d+M≤t 0)(Ŏ:∀i,i+1<s→t i+M≤t (i+1))(ö:0<(A0.Á (cylinder d w)).toReal):|(∫α in cylinder d w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á)/(A0.Á (cylinder d w)).toReal-∏i∈Æ s,∫x,g i x∂A0.Á|≤2^s*jC 2 M s:=by
 classical
  set W:û ℕ:=b6 d w with hW;have Nk:=gN d w;have ll:A0.Á (cylinder d w)=A0.Á (A0.À W):=iW Nk;have HS:A0.Á.restrict (cylinder d w)=A0.Á.restrict (A0.À W):=fj Nk;have Gx:0<(A0.Á (A0.À W)).toReal:=by rwa[ll]at ö
  have ml:∀q∈W,0<q:=m6 Gx;set G:ℕ→ℝ→ℝ:=fun i=>jB 1 (g i)with hG;have ś:∀i,i<s→jp 2 (G i):=by
   intro i hi;refine⟨fun x=>jB 1 (g i) x+1,fun _=>1,fun x=>by ring,?_,?_⟩;·simpa using r0 (K:=1) ľ (sZ i hi)
   ·simpa using t_ (K:=1) ľ
  have FE:d≤ty M s t 0:=by have:=u_ (d:=d) (M:=M) (s:=s) (t:=t) h0;omega
  have FF:∀i,ty M s t i≤ty M s t (i+1):=fun i=>by have:=u' (M:=M) (s:=s) (t:=t) Ŏ i;omega
  set T:ℕ→ℕ:=ty M s t with hT;set bs:û (ℕ×(ℝ→ℝ)):=ĸ T G d s with Xm;have Rg:∀p∈bs,jp 2 p.2:=by intro p hp;obtain⟨i,hi,QB⟩:=yS s T G d p hp;rw[QB];exact ś i hi
  have Re:∀p∈bs,M≤p.1:=yT M s T G d (u_ h0) (u' Ŏ);have nL:=pT W ml Gx (A:=2) (by norm_num) M bs [] (by simp) (by simp) Rg Re;rw[List.nil_append,uC,Oj,uR]at nL;have Nd:∀α:ℝ,A4.Í bs (A0.Ü W.length α)=∏i∈Æ s,G i (A0.Ü (T i) α):=by
   intro α;have Ŵ:W.length=d:=by rw[hW];simp
   rw[Ŵ];exact qd s T G d α FE FF
  have Rj:A4.Ć bs=∏i∈Æ s,∫x,G i x∂A0.Á:=sd s T G d;have TM:∀i,i<s→∀x∈Ä (0:ℝ) 1,G i x=g i x:=by intro i hi x hx;exact ms (sZ i hi) hx
  have Cj:∀i,i<s→(∫x,G i x∂A0.Á)=∫x,g i x∂A0.Á:=by intro i hi;refine Ď ?_;filter_upwards[A4.Ť]with x hx;exact TM i hi x hx
  have Ad:(∏i∈Æ s,∫x,G i x∂A0.Á)=∏i∈Æ s,∫x,g i x∂A0.Á:=ė rfl (fun i hi=>Cj i (ò.1 hi));have yr:∀ᵐα∂A0.Á,(∏i∈Æ s,G i (A0.Ü (T i) α))=∏i∈Æ s,g i (Ï α (t i)):=by filter_upwards[nW]with α Ľ;refine ė rfl (fun i hi=>?_);have xP:i<s:=ò.1 hi;rw[ak,←Ex (M:=M) (t:=t) xP];exact TM i xP _ (Ľ (T i))
  have M3:A4.ψ (A0.À W) (fun α=>A4.Í bs (A0.Ü W.length α))=(∫α in cylinder d w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á)/(A0.Á (cylinder d w)).toReal:=by rw[A4.ψ,←ll,←HS];congr 1;refine Ď ?_;filter_upwards[aX yr]with α Ľ;rw[Nd α];exact Ľ
  rw[bl,M3,Rj,Ad]at nL;exact nL
lemma iA(n:ℕ)(f:ℕ→ℝ){K:ℝ}(hK:K≠0):K^n*∏i∈Æ n,(f i/K)=∏i∈Æ n,f i:=by rw[Finset.prod_div_distrib,Λ,Ϯ];field_simp
lemma ϗ(s:ℕ):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀(d M:ℕ)(w:ℕ→ℕ)(t:ℕ→ℕ)(g:ℕ→ℝ→ℝ)(K:ℝ),0≤K→(∀i,i<s→Ģ K (g i))→d+M≤t 0→(∀i,i+1<s→t i+M≤t (i+1))→0<(A0.Á (cylinder d w)).toReal→|(∫α in cylinder d w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á)/(A0.Á (cylinder d w)).toReal-∏i∈Æ s,∫x,g i x∂A0.Á|≤C*ρ^M*K^s:=by
 refine⟨2^s*(478*((s:ℝ)+1)*16^s*2),Ò (527/540),by positivity,wL.2 (by norm_num),?_,?_⟩;·have h:Ò (527/540)<Ò 1:=DU (by norm_num) (by norm_num);rwa[JZ]at h
 ·intro d M w t g K hK sZ h0 Ŏ ö;have Sl:(2:ℝ)^s*jC 2 M s=2^s*(478*((s:ℝ)+1)*16^s*2)*Ò (527/540)^M:=by rw[jC,show(8:ℝ)*2=16 by norm_num];ring
  set X:ℝ:=(∫α in cylinder d w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á)/(A0.Á (cylinder d w)).toReal-∏i∈Æ s,∫x,g i x∂A0.Á with hX;have KS:∀K':ℝ,0<K'→(∀i,i<s→Ģ K' (g i))→|X|≤2^s*(478*((s:ℝ)+1)*16^s*2)*Ò (527/540)^M*K'^s:=by
   intro K' OX Rd;obtain⟨g',hg'⟩:∃g':ℕ→ℝ→ℝ,∀i x,g' i x=g i x/K':=⟨fun i x=>g i x/K',fun _ _=>rfl⟩;have Rc:∀i,i<s→Ģ 1 (g' i):=by
    intro i hi;obtain⟨ov,Bq⟩:=Rd i hi;refine⟨?_,?_⟩;·intro x hx;rw[hg' i x,lK,ű OX,jr OX];exact ov x hx
    ·have sz:ú (g' i) (Ä (0:ℝ) 1)=ú (fun x=>(1/K')*g i x) (Ä (0:ℝ) 1):=by refine a6 (fun x _=>?_);rw[hg' i x];field_simp
     rw[sz];refine Ñ (aR (1/K') (g i) (Ä (0:ℝ) 1)) ?_;rw[ű (by positivity:(0:ℝ)<1/K')];calc Ð (1/K')*ú (g i) (Ä (0:ℝ) 1)≤Ð (1/K')*Ð K':=by gcongr
     _=Ð 1:=by rw[←ϙ (by positivity)];congr 1;field_simp
   have o_:=uP s d M w t g' Rc h0 Ŏ ö;have PZ:∀α:ℝ,(∏i∈Æ s,g i (Ï α (t i)))=K'^s*∏i∈Æ s,g' i (Ï α (t i)):=by intro α;rw[←iA s (fun i=>g i (Ï α (t i))) (Ń OX)];congr 1;exact ė rfl (fun i _=>(hg' i _).symm)
   have hA:(∫α in cylinder d w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á)=K'^s*∫α in cylinder d w,∏i∈Æ s,g' i (Ï α (t i))∂A0.Á:=by rw[←ĝ];exact Ď (ä PZ)
   have hB:(∏i∈Æ s,∫x,g i x∂A0.Á)=K'^s*∏i∈Æ s,∫x,g' i x∂A0.Á:=by rw[←iA s (fun i=>∫x,g i x∂A0.Á) (Ń OX)];congr 1;refine ė rfl (fun i _=>?_);rw[←u5];exact Ď (ä (fun x=>(hg' i x).symm))
   rw[hX,hA,hB];have th:K'^s*(∫α in cylinder d w,∏i∈Æ s,g' i (Ï α (t i))∂A0.Á)/(A0.Á (cylinder d w)).toReal-K'^s*∏i∈Æ s,∫x,g' i x∂A0.Á=K'^s*((∫α in cylinder d w,∏i∈Æ s,g' i (Ï α (t i))∂A0.Á)/(A0.Á (cylinder d w)).toReal-∏i∈Æ s,∫x,g' i x∂A0.Á):=by ring
   rw[th,Ĳ,æ (by positivity:(0:ℝ)≤K'^s)];calc K'^s*|(∫α in cylinder d w,∏i∈Æ s,g' i (Ï α (t i))∂A0.Á)/(A0.Á (cylinder d w)).toReal-∏i∈Æ s,∫x,g' i x∂A0.Á|≤K'^s*(2^s*jC 2 M s):=È o_ (by positivity)
   _=2^s*(478*((s:ℝ)+1)*16^s*2)*Ò (527/540)^M*K'^s:=by rw[Sl];ring
  rcases SO hK with yL|NJ
  ·rcases Β s with Kh|hs;·subst Kh;simpa using KS 1 aW (by intro i hi;omega)
   ·have hz:∀i,i<s→∀x∈Ä (0:ℝ) 1,g i x=0:=by intro i hi x hx;have k6:=(sZ i hi).1 x hx;rw[←yL]at k6;exact abs_eq_zero.1 (oL k6 (ÿ _))
    have Ib:(∫x,g 0 x∂A0.Á)=0:=by rw[show(0:ℝ)=∫_x,(0:ℝ)∂A0.Á by simp];refine Ď ?_;filter_upwards[A4.Ť]with x hx;exact hz 0 hs x hx
    have HX:(∏i∈Æ s,∫x,g i x∂A0.Á)=0:=y4 (ò.2 hs) Ib;have Mp:(∫α in cylinder d w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á)=0:=by rw[show(0:ℝ)=∫SH in cylinder d w,(0:ℝ)∂A0.Á by simp];refine Ď ?_;filter_upwards[aX nW]with α Ľ;refine y4 (ò.2 hs) ?_;rw[ak];exact hz 0 hs _ (Ľ (t 0))
    rw[hX,Mp,HX,zero_div,fv,F6,←yL,zero_pow (by omega),mul_zero]
  ·exact KS K NJ sZ
end B3
def x4:b0 (ℝ×ℝ):=Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1
lemma uE:volume x4=1:=by simp[x4,ŗ,cZ,Ι]
def gJ:ϑ (ℝ×ℝ):=(volume.restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)).withDensity (fun p=>Ð (1/(Å 2*(1+p.1*p.2)^2)))
def bX:ϑ ℝ:=(volume.restrict (Ä (0:ℝ) 1)).withDensity (fun x=>Ð (1/(Å 2*(1+x))))
namespace C0
lemma bn:Ô (fun p:ℝ×ℝ=>Ð (1/(Å 2*(1+p.1*p.2)^2))):=by refine ENNReal.measurable_ofReal.comp ?_;fun_prop
lemma gD:(0:ℝ)<Å 2:=ĳ (by norm_num)
lemma kX(x:ℝ)(hx:0≤x):∫y in(0:ℝ)..1,1/(1+x*y)^2=1/(1+x):=by
 have ö:∀y∈eU (0:ℝ) 1,(0:ℝ)<1+x*y:=by intro y hy;rw[fQ (by norm_num)]at hy;nlinarith[hy.1,hy.2]
 have jk:∀y∈eU (0:ℝ) 1,Ϩ (fun t:ℝ=>t/(1+x*t)) (1/(1+x*y)^2) y:=by
  intro y hy;have qp:(1+x*y)≠0:=(ö y hy).ne';have h1:Ϩ (fun t:ℝ=>t) 1 y:=d6 y;have h2:Ϩ (fun t:ℝ=>1+x*t) x y:=by simpa using((d6 y).const_mul x).const_add (1:ℝ)
  have hq:=h1.div h2 qp;convert! hq using 1;ring
 have hint:ĺ (fun y:ℝ=>1/(1+x*y)^2) volume 0 1:=by
  apply gQ;apply eQ fg;·fun_prop
  ·intro y hy;exact Xv _ (ö y hy).ne'
 rw[ϟ jk hint];simp
lemma o6:∫x in(0:ℝ)..1,1/(1+x)=Å 2:=by
 have ö:∀y∈eU (0:ℝ) 1,(0:ℝ)<1+y:=by intro y hy;rw[fQ (by norm_num)]at hy;linarith[hy.1]
 have jk:∀y∈eU (0:ℝ) 1,Ϩ (fun t:ℝ=>Å (1+t)) (1/(1+y)) y:=by
  intro y hy;have h2:Ϩ (fun t:ℝ=>1+t) 1 y:=by simpa using(d6 y).const_add (1:ℝ)
  exact h2.log (ö y hy).ne'
 have hint:ĺ (fun y:ℝ=>1/(1+y)) volume 0 1:=by
  apply gQ;apply eQ fg;·fun_prop
  ·intro y hy;exact(ö y hy).ne'
 rw[ϟ jk hint];norm_num
lemma gF{f:ℝ→ℝ}(hf:u9 f (Ø (0:ℝ) 1))(oa:∀y∈Ø (0:ℝ) 1,0≤f y):∫⁻y in Ä (0:ℝ) 1,Ð (f y)=Ð (∫y in(0:ℝ)..1,f y):=by
 have JA:ť f (Ø (0:ℝ) 1) volume:=hf.integrableOn_Icc;have Jw:ť f (Ä (0:ℝ) 1) volume:=JA.mono_set ŋ;have P8:(0:ℝ→ℝ)≤ᶠ[ae (volume.restrict (Ä (0:ℝ) 1))]f:=by filter_upwards[ſ (Đ:ü (Ä (0:ℝ) 1))]with y hy;exact oa y (ŋ hy)
 rw[←iU Jw P8];congr 1;rw[ŀ (by norm_num:(0:ℝ)≤1),ap]
lemma ec{x:ℝ}(hx:0≤x):(∫⁻y in Ä (0:ℝ) 1,Ð (1/(Å 2*(1+x*y)^2)))=Ð (1/(Å 2*(1+x))):=by
 have hl:=gD;have ö:∀y∈Ø (0:ℝ) 1,(0:ℝ)<1+x*y:=by intro y hy;nlinarith[hy.1,hy.2]
 rw[gF (f:=fun y=>1/(Å 2*(1+x*y)^2))]
 ·congr 1;have ś:(fun y:ℝ=>1/(Å 2*(1+x*y)^2))=fun y:ℝ=>(Å 2)⁻¹*(1/(1+x*y)^2):=by funext y;field_simp
  rw[ś,eP,kX x hx];field_simp
 ·apply eQ fg;·fun_prop
  ·intro y hy;exact cM hl.ne' (Xv _ (ö y hy).ne')
 ·intro y hy;positivity
lemma gB:(volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)=((volume:ϑ ℝ).restrict (Ä (0:ℝ) 1)).prod ((volume:ϑ ℝ).restrict (Ä (0:ℝ) 1)):=by rw[cq,←ŗ]
lemma oT:(volume:ϑ ((ℝ×ℝ)×ℝ×ℝ)).restrict ((Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)×ˢ(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1))=((volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)).prod ((volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):=by rw[cq,←ŗ]
lemma lm:gJ.map cz=bX:=by refine Measure.ext fun A hA=>?_;rw[c0 au hA,gJ,bX,ĥ _ (au hA),ĥ _ hA,gB,←Set.prod_univ,←cq,oE,sm _ bn.aemeasurable,cK hA];refine J5 ?_;filter_upwards[ſ (hA.inter Đ)]with x hx;exact ec hx.2.1.le
end C0
open C0 in lemma yE:gJ AM=1:=by
 have hl:=gD;rw[gJ,ĥ _ u7,oE,gB,sm _ bn.aemeasurable];rw[q7 Đ (fun x hx=>ec hx.1.le),gF (f:=fun x=>1/(Å 2*(1+x)))]
 ·have ś:(fun x:ℝ=>1/(Å 2*(1+x)))=fun x:ℝ=>(Å 2)⁻¹*(1/(1+x)):=by funext x;field_simp
  rw[ś,eP,o6,inv_mul_cancel₀ hl.ne'];simp
 ·apply eQ fg;·fun_prop
  ·intro y hy;have sW:(0:ℝ)<1+y:=by linarith[hy.1]
   exact cM hl.ne' sW.ne'
 ·intro y hy;have sW:(0:ℝ)<1+y:=by linarith[hy.1]
  positivity
instance tE:gx gJ:=⟨yE⟩
instance pX:gx ((volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):=by constructor;rw[ŧ];simpa[x4]using uE
lemma tU:ln=gJ.prod ((volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):=by rw[ln,C0.oT,gJ,Op C0.bn]
lemma wr(n:ℕ):0≤Ë n:=by
 unfold Ë;rcases Β n with rfl|hn;·simp
 ·exact ţ (by exact_mod_cast hn)
lemma ŷ(j:ℕ):Ô fun α:ℝ=>Ï α j:=by
 induction j with
 |zero=>exact(lI:Ô fun α:ℝ=>α)
 |succ j ih=>
  have h:(fun α:ℝ=>Ï α (j+1))=fun α:ℝ=>be (Ï α j)⁻¹:=by funext α;rw[iv];rfl
  rw[h];exact ih.inv.fract
lemma o2(j:ℕ):Ô fun α:ℝ=>(ç α j:ℝ):=by
 have h:(fun α:ℝ=>(ç α j:ℝ))=(fun z:ℤ=>(z.toNat:ℝ))∘fun α:ℝ=>⌊(Ï α j)⁻¹⌋:=by funext α;rfl
 rw[h];exact ad.comp ((ŷ j).inv.floor)
lemma pV(j:ℕ):Ô fun α:ℝ=>ϥ α j:=by unfold ϥ;exact Ϥ _ fun i _=>ŷ i
lemma fp(n j:ℕ):Ô fun α:ℝ=>aY α n j:=by unfold aY;exact(Ċ.mul (pV j)).fract
lemma nX:∀ᵐα∂(volume.restrict (Ä (0:ℝ) 1)),Õ α:=by
 refine aX ?_;have hc:(eX ((↑):ℚ→ℝ)).Countable:=ϊ _;have h0:volume (eX ((↑):ℚ→ℝ))=0:=hc.measure_zero volume;have rT:{x:ℝ|¬Õ x}=eX ((↑):ℚ→ℝ):=by ext x;simp[Õ]
 rw[wx,rT];exact h0
namespace A1
lemma ϡ:0<É:=by have h2:0<Å 2:=ĳ (by norm_num);have hp:(0:ℝ)<å^2:=KA nv 2;exact W4 hp (by linarith)
lemma d2:94<80*É∧80*É<95:=by
 have UW:3.141592<å:=J0;have UV:å<3.141593:=Real.pi_lt_d6;have OL:0.6931471803<Å 2:=Bb;have Xh:Å 2<0.6931471808:=mv;have hd:(0:ℝ)<12*Å 2:=by linarith
 have By:(9.8696:ℝ)<å^2:=by nlinarith[nv]
 have EU:å^2<(9.869607:ℝ):=by nlinarith[nv]
 have os:80*É=80*å^2/(12*Å 2):=by unfold É;ring
 rw[os];constructor;·rw[AI hd];nlinarith
 ·rw[AK hd];nlinarith
def Ē(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ)(α:ℝ)(n j:ℕ):ℂ:=(if Ś R α j=w then(1:ℂ)else 0)*Ù ((r:ℝ)*b4 α n j+(s:ℝ)*aY α n j)
def eb(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ)(z:(ℝ×ℝ)×ℝ×ℝ):ℂ:=(if Ż R z.1=w then(1:ℂ)else 0)*Ù ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2)
def ą(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ):ℂ:=∫z,eb R w r s z∂ln
def ō(K:ℕ):ĩ (ℤ×ℤ):=Ğ (-(K:ℤ)) (K:ℤ)×ˢĞ (-(K:ℤ)) (K:ℤ)
def Ĥ{R K:ℕ}(U:è R K):ĩ ((ϛ (2*R)→ℕ)×ℤ×ℤ):=U.gy×ˢō K
lemma oR{R K:ℕ}(U:è R K)(W:ϛ (2*R)→ℕ)(τ:ℤ→ℤ→ℂ):∑t∈Ĥ U,U.coeff t.1 t.2.1 t.2.2*((if W=t.1 then(1:ℂ)else 0)*τ t.2.1 t.2.2)=∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),U.coeff W r s*τ r s:=by
 classical
  have KT:∀r s:ℤ,∑w∈U.gy,U.coeff w r s*((if W=w then(1:ℂ)else 0)*τ r s)=U.coeff W r s*τ r s:=by
   intro r s;have IF:∀w∈U.gy,U.coeff w r s*((if W=w then(1:ℂ)else 0)*τ r s)=if W=w then U.coeff w r s*τ r s else 0:=by intro w _;by_cases h:W=w<;>simp[h]
   rw[â rfl IF,Finset.sum_ite_eq];by_cases h:W∈U.gy;·simp[h]
   ·simp[h,U.coeff_support W r s h]
  rw[Ĥ,rc];simp only[ō,rc];rw[tu];refine â rfl fun r _=>?_;rw[tu];exact â rfl fun s _=>KT r s
lemma vC{R K:ℕ}(U:è R K)(α:ℝ)(n j:ℕ):U.at α n j=∑t∈Ĥ U,U.coeff t.1 t.2.1 t.2.2*Ē R t.1 t.2.1 t.2.2 α n j:=by exact(oR U (Ś R α j) (fun r s=>Ù ((r:ℝ)*b4 α n j+(s:ℝ)*aY α n j))).symm
lemma xC{R K:ℕ}(U:è R K)(z:(ℝ×ℝ)×ℝ×ℝ):U.eval z=∑t∈Ĥ U,U.coeff t.1 t.2.1 t.2.2*eb R t.1 t.2.1 t.2.2 z:=by exact(oR U (Ż R z.1) (fun r s=>Ù ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2))).symm
lemma Ź:n3 Ù:=by unfold Ù;exact n4.comp (eD.mul l9)
lemma ϰ(t:ℝ):‖Ù t‖=1:=by
 have h:(2*(å:ℂ)*ô*(t:ℂ))=((2*å*t:ℝ):ℂ)*ô:=by push_cast;ring
 rw[Ù,h,sL]
lemma ĵ(j:ℕ):Ô fun α:ℝ=>ç α j:=by
 have h:(fun α:ℝ=>ç α j)=T7∘fun α:ℝ=>⌊(Ï α j)⁻¹⌋:=by funext α;rfl
 rw[h];exact(ad (f:=T7)).comp ((ŷ j).inv.floor)
lemma jM(n j:ℕ):Ô fun α:ℝ=>b4 α n j:=by cases j with|zero=>simp only[b4];exact Ċ|succ j=>simpa[b4]using fp n j
lemma eL(R:ℕ)(w:ϛ (2*R)→ℕ)(j:ℕ):ü {α:ℝ|Ś R α j=w}:=by
 have h:{α:ℝ|Ś R α j=w}=⋂t:ϛ (2*R),{α:ℝ|ç α (j+(t:ℕ)-R)=w t}:=by ext α;simp only[gf,wv,Ś,JT]
 rw[h];exact nx fun t=>ĵ (j+(t:ℕ)-R) (measurableSet_singleton (w t))
lemma eM(R:ℕ)(w:ϛ (2*R)→ℕ):ü {z:(ℝ×ℝ)×ℝ×ℝ|Ż R z.1=w}:=by
 have h:{z:(ℝ×ℝ)×ℝ×ℝ|Ż R z.1=w}=⋂t:ϛ (2*R),{z:(ℝ×ℝ)×ℝ×ℝ|(if(t:ℕ)<R then ç z.1.2 (R-1-(t:ℕ))else ç z.1.1 ((t:ℕ)-R))=w t}:=by ext z;simp only[gf,wv,Ż,JT]
 rw[h];refine nx fun t=>?_;by_cases ht:(t:ℕ)<R;·simp only[ht,if_true];exact((ĵ (R-1-(t:ℕ))).comp au.snd) (measurableSet_singleton (w t))
 ·simp only[ht,if_false];exact((ĵ ((t:ℕ)-R)).comp au.fst) (measurableSet_singleton (w t))
lemma bm(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ)(n j:ℕ):Ô fun α:ℝ=>Ē R w r s α n j:=by
 unfold Ē;refine sH ?_ ?_;·exact zQ (eL R w j) Ċ Ċ
 ·exact Ź.measurable.comp (((jM n j).const_mul _).add ((fp n j).const_mul _))
lemma pU(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ):Ô fun z:(ℝ×ℝ)×ℝ×ℝ=>eb R w r s z:=by
 unfold eb;refine sH ?_ ?_;·exact zQ (eM R w) Ċ Ċ
 ·exact Ź.measurable.comp ((si.fst.const_mul _).add (si.snd.const_mul _))
lemma dn(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ)(α:ℝ)(n j:ℕ):‖Ē R w r s α n j‖≤1:=by unfold Ē;rw[ŭ,ϰ,Ϝ];by_cases h:Ś R α j=w<;>simp[h]
lemma rK(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ)(z:(ℝ×ℝ)×ℝ×ℝ):‖eb R w r s z‖≤1:=by unfold eb;rw[ŭ,ϰ,Ϝ];by_cases h:Ż R z.1=w<;>simp[h]
lemma o3:ü (((Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)×ˢ(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 ((ℝ×ℝ)×ℝ×ℝ)):=(Đ.prod Đ).prod (Đ.prod Đ)
lemma uF:volume (((Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)×ˢ(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 ((ℝ×ℝ)×ℝ×ℝ))=1:=by simp[ŗ,cZ,Ι]
instance vK:fx ln:=by
 constructor;rw[ln,ĥ _ u7,oE];have go:∀ᵐz∂(volume.restrict (((Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)×ˢ(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 ((ℝ×ℝ)×ℝ×ℝ))),Ð (1/(Å 2*(1+z.1.1*z.1.2)^2))≤Ð (1/Å 2):=by
  filter_upwards[ſ o3]with z hz;have hx:z.1.1∈Ä (0:ℝ) 1:=hz.1.1;have hy:z.1.2∈Ä (0:ℝ) 1:=hz.1.2;have hp:(0:ℝ)<z.1.1*z.1.2:=bf hx.1 hy.1;have hl:(0:ℝ)<Å 2:=ĳ (by norm_num);have h1:(1:ℝ)≤(1+z.1.1*z.1.2)^2:=by nlinarith
  refine ż ?_;rw[kr (by nlinarith) hl];nlinarith
 calc∫⁻z,Ð (1/(Å 2*(1+z.1.1*z.1.2)^2))∂(volume.restrict (((Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)×ˢ(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 ((ℝ×ℝ)×ℝ×ℝ)))≤∫⁻_,Ð (1/Å 2)∂(volume.restrict (((Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)×ˢ(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 ((ℝ×ℝ)×ℝ×ℝ))):=KH go
 _=Ð (1/Å 2)*1:=by rw[lintegral_const,ŧ,uF]
 _<⊤:=by simp[eG]
lemma p0(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ):ł (fun z=>eb R w r s z) ln:=AP.mp (qg (pU R w r s).aestronglyMeasurable 1 (ä fun z=>rK R w r s z))
instance isFiniteMeasure_restrict_Ioo:fx (volume.restrict (Ä (0:ℝ) 1)):=by constructor;rw[ŧ,Ι];simp
lemma i3(R:ℕ)(w w':ϛ (2*R)→ℕ)(r s r' s':ℤ)(n j k:ℕ):ť (fun α=>Ē R w r s α n j*Ē R w' r' s' α n k) (Ä (0:ℝ) 1) volume:=by refine AP.mp (qg (((bm R w r s n j).mul (bm R w' r' s' n k)).aestronglyMeasurable) 1 (ä fun α=>?_));rw[ŭ];have h1:=dn R w r s α n j;have h2:=dn R w' r' s' α n k;nlinarith[Ī (Ē R w r s α n j),Ī (Ē R w' r' s' α n k)]
lemma fB{R K:ℕ}(U:è R K):U.é=∑t∈Ĥ U,U.coeff t.1 t.2.1 t.2.2*ą R t.1 t.2.1 t.2.2:=by unfold è.é ą;simp only[xC U];rw[Ķ _ fun t _=>(p0 R t.1 t.2.1 t.2.2).const_mul _];exact â rfl fun t _=>ĝ _ _
lemma qR{R K:ℕ}(U V:è R K)(n j k:ℕ):(∫α in Ä (0:ℝ) 1,U.at α n j*V.at α n k)=∑t∈Ĥ U,∑t'∈Ĥ V,(U.coeff t.1 t.2.1 t.2.2*V.coeff t'.1 t'.2.1 t'.2.2)*∫α in Ä (0:ℝ) 1,Ē R t.1 t.2.1 t.2.2 α n j*Ē R t'.1 t'.2.1 t'.2.2 α n k:=by
 have ra:∀α:ℝ,U.at α n j*V.at α n k=∑t∈Ĥ U,∑t'∈Ĥ V,(U.coeff t.1 t.2.1 t.2.2*V.coeff t'.1 t'.2.1 t'.2.2)*(Ē R t.1 t.2.1 t.2.2 α n j*Ē R t'.1 t'.2.1 t'.2.2 α n k):=by intro α;rw[vC U α n j,vC V α n k,gP];exact â rfl fun t _=>â rfl fun t' _=>by ring
 simp only[ra];rw[Ķ _ fun t _=>En _ fun t' _=>(i3 R t.1 t'.1 t.2.1 t.2.2 t'.2.1 t'.2.2 n j k).const_mul _];refine â rfl fun t _=>?_;rw[Ķ _ fun t' _=>(i3 R t.1 t'.1 t.2.1 t.2.2 t'.2.1 t'.2.2 n j k).const_mul _];exact â rfl fun t' _=>ĝ _ _
lemma gz{R K:ℕ}(U V:è R K)(n j k:ℕ)(M:ℝ)(h:∀t∈Ĥ U,∀t'∈Ĥ V,‖(∫α in Ä (0:ℝ) 1,Ē R t.1 t.2.1 t.2.2 α n j*Ē R t'.1 t'.2.1 t'.2.2 α n k)-ą R t.1 t.2.1 t.2.2*ą R t'.1 t'.2.1 t'.2.2‖≤M):‖(∫α in Ä (0:ℝ) 1,U.at α n j*V.at α n k)-U.é*V.é‖≤(∑t∈Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*M:=by
 have ro:(∫α in Ä (0:ℝ) 1,U.at α n j*V.at α n k)-U.é*V.é=∑t∈Ĥ U,∑t'∈Ĥ V,(U.coeff t.1 t.2.1 t.2.2*V.coeff t'.1 t'.2.1 t'.2.2)*((∫α in Ä (0:ℝ) 1,Ē R t.1 t.2.1 t.2.2 α n j*Ē R t'.1 t'.2.1 t'.2.2 α n k)-ą R t.1 t.2.1 t.2.2*ą R t'.1 t'.2.1 t'.2.2):=by rw[qR U V n j k,fB U,fB V,gP,←Υ];refine â rfl fun t _=>?_;rw[←Υ];exact â rfl fun t' _=>by ring
 rw[ro];have os:(∑t∈Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*M=∑t∈Ĥ U,∑t'∈Ĥ V,‖U.coeff t.1 t.2.1 t.2.2‖*‖V.coeff t'.1 t'.2.1 t'.2.2‖*M:=by rw[gP,uD];exact â rfl fun t _=>uD _ _ _
 rw[os];refine Ñ (aG _ _) (ġ fun t ht=>?_);refine Ñ (aG _ _) (ġ fun t' Lz=>?_);rw[ŭ,ŭ];exact È (h t ht t' Lz) (by positivity)
lemma ge{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):Ö α j≤Ö α (j+1):=by cases j with|zero=>exact aA Ľ ć 0|succ i=>have Aa:Ö α (i+2)=ç α (i+1)*Ö α (i+1)+Ö α i:=rfl;have h1:1≤ç α (i+1):=aA Ľ ć (i+1);have h2:Ö α (i+1)≤ç α (i+1)*Ö α (i+1):=ju _ (by omega);rw[Aa];exact Ñ h2 (ay _ _)
lemma lv{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α):gw (Ö α):=AY (ge Ľ ć)
lemma i8{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):2*Ö α j≤Ö α (j+2):=by have Aa:Ö α (j+2)=ç α (j+1)*Ö α (j+1)+Ö α j:=rfl;have h1:1≤ç α (j+1):=aA Ľ ć (j+1);have h2:Ö α j≤Ö α (j+1):=ge Ľ ć j;have h3:Ö α (j+1)≤ç α (j+1)*Ö α (j+1):=ju _ (by omega);rw[Aa];omega
lemma e7{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j m:ℕ):2^m*Ö α j≤Ö α (j+2*m):=by
 induction m with
 |zero=>simp
 |succ m ih=>
  have uL:j+2*(m+1)=j+2*m+2:=by ring
  rw[uL];calc 2^(m+1)*Ö α j=2*(2^m*Ö α j):=by ring
  _≤2*Ö α (j+2*m):=Nat.mul_le_mul_left 2 ih
  _≤Ö α (j+2*m+2):=i8 Ľ ć _
lemma rx{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ)(hj:1≤j)(r s:ℤ):|((aS α j r s:ℤ):ℝ)|≤(|(r:ℝ)|+|(s:ℝ)|)*(Ö α j:ℝ):=by
 have dL:Ö α (j-1)≤Ö α j:=lv Ľ ć (by omega);have h1:((Ö α (j-1):ℕ):ℝ)≤((Ö α j:ℕ):ℝ):=by exact_mod_cast dL
 have h0:(0:ℝ)≤((Ö α (j-1):ℕ):ℝ):=Ħ _;have hr:(0:ℝ)≤|(r:ℝ)|:=ÿ _;have hs:(0:ℝ)≤|(s:ℝ)|:=ÿ _;unfold aS;push_cast;set X:ℝ:=((Ö α j:ℕ):ℝ);set Y:ℝ:=((Ö α (j-1):ℕ):ℝ);calc|(s:ℝ)*X-(r:ℝ)*Y|=|(s:ℝ)*X+-((r:ℝ)*Y)|:=by ring_nf
 _≤|(s:ℝ)*X|+|-((r:ℝ)*Y)|:=ah _ _
 _=|(s:ℝ)| *X+|(r:ℝ)| *Y:=by rw[fV,Ĳ,Ĳ,æ (Ñ h0 h1),æ h0]
 _≤(|(r:ℝ)|+|(s:ℝ)|)*X:=by nlinarith
lemma lT{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α){j k m:ℕ}(hj:1≤j)(eg:j+2*m≤k){b' b_ ct cr:ℤ}{Kc η:ℝ}(tM:|(b':ℝ)|+|(b_:ℝ)|≤Kc)(qU:η*(Ö α k:ℝ)≤|((aS α k ct cr:ℤ):ℝ)|)(hm:2*Kc≤η*2^m):(1/2)*η*(Ö α k:ℝ)≤|(-1:ℝ)^j*((aS α j b' b_:ℤ):ℝ)+(-1:ℝ)^k*((aS α k ct cr:ℤ):ℝ)|:=by
 have PY:(0:ℝ)≤((Ö α j:ℕ):ℝ):=Ħ _;have xb:(0:ℝ)≤((Ö α k:ℕ):ℝ):=Ħ _;have FM:(0:ℝ)≤Kc:=Ñ (by positivity) tM;have WP:(0:ℝ)<2^m:=by positivity
 have hq:(2:ℝ)^m*((Ö α j:ℕ):ℝ)≤((Ö α k:ℕ):ℝ):=by have h:=Ñ (e7 Ľ ć j m) (lv Ľ ć eg);exact_mod_cast h
 have WG:|(-1:ℝ)^j*((aS α j b' b_:ℤ):ℝ)|≤Kc*((Ö α j:ℕ):ℝ):=by rw[Ĳ,nt,fV,q6,fS,ŵ];exact Ñ (rx Ľ ć j hj b' b_) (by nlinarith)
 have hB:η*((Ö α k:ℕ):ℝ)≤|(-1:ℝ)^k*((aS α k ct cr:ℤ):ℝ)|:=by rw[Ĳ,nt,fV,q6,fS,ŵ];exact qU
 have vZ:∀A B:ℝ,|B|-|A|≤|A+B|:=by intro A B;have h:=ah (A+B) (-A);rw[fV,show A+B+-A=B by ring]at h;linarith
 have f7:Kc*((Ö α j:ℕ):ℝ)≤(η/2)*((Ö α k:ℕ):ℝ):=by have e1:Kc*((2:ℝ)^m*((Ö α j:ℕ):ℝ))≤Kc*((Ö α k:ℕ):ℝ):=È hq FM;have e2:2*Kc*((Ö α k:ℕ):ℝ)≤(η*2^m)*((Ö α k:ℕ):ℝ):=Î hm xb;refine le_of_mul_le_mul_left ?_ WP;nlinarith
 have:=vZ ((-1:ℝ)^j*((aS α j b' b_:ℤ):ℝ)) ((-1:ℝ)^k*((aS α k ct cr:ℤ):ℝ));linarith
lemma j8{L H lam del cc A t k qt qk Q nn:ℝ}(w_:0≤qt)(EY:qt≤Real.exp (lam*t+del*H))(BK:Real.exp (lam*k-del*H)≤qk)(hQ:(1/2)*Real.exp (-cc*H)*qk≤Q)(oa:Real.exp L≤nn)(ht:2*(lam*t)=L+lam*k-80*lam*H+A):qt^2≤2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*(nn*Q):=by
 have xb:0≤qk:=Ñ (ã _).le BK;have Aw:0≤Q:=Ñ (by positivity) hQ;have Af:0≤nn:=Ñ (ã _).le oa;have h1:qt^2≤Real.exp (L+lam*k-80*lam*H+A+2*(del*H)):=by
  calc qt^2≤(Real.exp (lam*t+del*H))^2:=by nlinarith[w_,EY,(ã (lam*t+del*H)).le]
  _=Real.exp ((lam*t+del*H)+(lam*t+del*H)):=by rw[pow_two,←Ņ]
  _=Real.exp (L+lam*k-80*lam*H+A+2*(del*H)):=by congr 1;linarith
 have h2:(1/2)*Real.exp (L+lam*k-cc*H-del*H)≤nn*Q:=by
  have qV:(1/2)*Real.exp (-cc*H)*Real.exp (lam*k-del*H)≤Q:=Ñ (È BK (by positivity)) hQ;have ś:Real.exp (L+lam*k-cc*H-del*H)=Real.exp L*Real.exp (-cc*H)*Real.exp (lam*k-del*H):=by rw[←Ņ,←Ņ];congr 1;ring
  calc(1/2)*Real.exp (L+lam*k-cc*H-del*H)=Real.exp L*((1/2)*Real.exp (-cc*H)*Real.exp (lam*k-del*H)):=by rw[ś];ring
  _≤nn*Q:=ī oa qV (by positivity) Af
 have hM:(0:ℝ)<2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H):=by positivity
 have h4:2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*((1/2)*Real.exp (L+lam*k-cc*H-del*H))=Real.exp (L+lam*k-80*lam*H+A+2*(del*H)):=by rw[show(2:ℝ)*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*((1/2)*Real.exp (L+lam*k-cc*H-del*H))=Real.exp A*(Real.exp (-(80*lam-3*del-cc)*H)*Real.exp (L+lam*k-cc*H-del*H))by ring,←Ņ,←Ņ];congr 1;ring
 calc qt^2≤Real.exp (L+lam*k-80*lam*H+A+2*(del*H)):=h1
 _=2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*((1/2)*Real.exp (L+lam*k-cc*H-del*H)):=h4.symm
 _≤2*Real.exp A*Real.exp (-(80*lam-3*del-cc)*H)*(nn*Q):=È h2 hM.le
end A1
namespace A9
lemma qm(a b:ℝ):Ù (a+b)=Ù a*Ù b:=by unfold Ù;rw[←Bd];congr 1;push_cast;ring
lemma ca{r:ℤ}(hr:r≠0):(∫θ in Ä (0:ℝ) 1,Ù ((r:ℝ)*θ))=0:=by
 set c:ℂ:=2*(å:ℂ)*ô*(r:ℂ)with hc;have Q2:c≠0:=by
  rw[hc];have h1:(å:ℂ)≠0:=by exact_mod_cast F9
  have h2:(r:ℂ)≠0:=oF.mpr hr;exact cM (cM (cM two_ne_zero h1) zW) h2
 have ra:∀θ:ℝ,Ù ((r:ℝ)*θ)=Complex.exp (c*θ):=by intro θ;unfold Ù;congr 1;rw[hc];push_cast;ring
 have Ŏ:(∫θ in Ä (0:ℝ) 1,Ù ((r:ℝ)*θ))=∫θ in(0:ℝ)..1,Complex.exp (c*θ):=by rw[ŀ (by norm_num:(0:ℝ)≤1),ap];exact aq Đ (fun θ _=>ra θ)
 rw[Ŏ,AJ Q2];have h1:c*(1:ℝ)=(r:ℂ)*(2*(å:ℂ)*ô):=by rw[hc];push_cast;ring
 have h0:c*(0:ℝ)=0:=by simp
 rw[h1,h0,rC,Complex.exp_zero,SL,zero_div]
lemma iK{r s:ℤ}(h:(r,s)≠(0,0)):(∫q in(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1),Ù ((r:ℝ)*q.1+(s:ℝ)*q.2))=0:=by
 have xp:(volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)=((volume:ϑ ℝ).restrict (Ä (0:ℝ) 1)).prod ((volume:ϑ ℝ).restrict (Ä (0:ℝ) 1)):=by rw[cq,←ŗ]
 have ś:∀q:ℝ×ℝ,Ù ((r:ℝ)*q.1+(s:ℝ)*q.2)=Ù ((r:ℝ)*q.1)*Ù ((s:ℝ)*q.2):=fun q=>qm _ _;rw[xp];simp only[ś];rw[pN (f:=fun x:ℝ=>Ù ((r:ℝ)*x)) (g:=fun y:ℝ=>Ù ((s:ℝ)*y))];rcases(by by_contra mI;push_neg at mI;exact h (by rw[mI.1,mI.2]):r≠0∨s≠0)with hr|hs;·rw[ca hr,zero_mul]
 ·rw[ca hs,mul_zero]
def sC(p:ℝ×ℝ):ℝ:=1/(Å 2*(1+p.1*p.2)^2)
lemma wl(p:ℝ×ℝ):0≤ sC p:=by have hl:(0:ℝ)≤Å 2:=ţ (by norm_num);exact ag ľ (ß hl (bB _))
lemma lR:Ô fun z:(ℝ×ℝ)×ℝ×ℝ=>(sC z.1).toNNReal:=by refine T1 ?_;unfold sC;exact Ċ.div ((Ċ.mul (((au.fst.mul au.snd).const_add 1).pow_const 2)))
lemma ie(R:ℕ)(w:ϛ (2*R)→ℕ){r s:ℤ}(h:(r,s)≠(0,0)):A1.ą R w r s=0:=by
 classical
  set Bx:b0 (ℝ×ℝ):=Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1 with WA;have bh:ln=(volume.restrict (Bx×ˢBx)).withDensity (fun z=>((sC z.1).toNNReal:ℝ≥0∞)):=rfl;have jf:A1.ą R w r s=∫z in(Bx×ˢBx),((sC z.1).toNNReal:ℝ≥0)•A1.eb R w r s z:=by rw[A1.ą,bh,integral_withDensity_eq_integral_smul lR]
  have LK:∀z:(ℝ×ℝ)×ℝ×ℝ,((sC z.1).toNNReal:ℝ≥0)•A1.eb R w r s z=((sC z.1*(if Ż R z.1=w then(1:ℝ)else 0):ℝ):ℂ)*Ù ((r:ℝ)*z.2.1+(s:ℝ)*z.2.2):=by intro z;rw[NNReal.smul_def,nw _ (wl z.1),iC,A1.eb];push_cast;by_cases hw:Ż R z.1=w<;>simp[hw]
  rw[jf];simp only[LK];have xp:(volume:ϑ ((ℝ×ℝ)×ℝ×ℝ)).restrict (Bx×ˢBx)=((volume:ϑ (ℝ×ℝ)).restrict Bx).prod ((volume:ϑ (ℝ×ℝ)).restrict Bx):=by rw[cq,←ŗ]
  rw[xp,pN (f:=fun p:ℝ×ℝ=>((sC p*(if Ż R p=w then(1:ℝ)else 0):ℝ):ℂ)) (g:=fun q:ℝ×ℝ=>Ù ((r:ℝ)*q.1+(s:ℝ)*q.2)),WA,iK h,mul_zero]
def cO(n:ℕ)(T:ℝ):ĩ (ℕ×ℕ):=(Č n).filter (fun p=>(p.2:ℝ)-(p.1:ℝ)≤T)
def eJ(n:ℕ)(T:ℝ):ĩ (ℕ×ℕ):=(Č n).filter (fun p=>|(p.2:ℝ)-((þ n:ℝ)+(p.1:ℝ))/2|≤T)
lemma mS(n:ℕ)(nz:1≤Ë n):((ď n).card:ℝ)≤(1/É+1)*Ë n:=by
 have Cr:(0:ℝ)<É:=A1.ϡ;have LG:ď n⊆Æ (þ n+1):=x1 _ _;have h1:((ď n).card:ℝ)≤(þ n:ℝ)+1:=by
  have h:=k5 LG;rw[Ϯ]at h;have h':((ď n).card:ℝ)≤((þ n+1:ℕ):ℝ):=by exact_mod_cast h
  push_cast at h';linarith
 have h2:(þ n:ℝ)≤Ë n/É:=Ω (ag (by linarith) Cr.le);have h3:Ë n/É=(1/É)*Ë n:=by ring
 rw[h3]at h2;nlinarith
lemma χ{n:ℕ}{p:ℕ×ℕ}(hp:p∈Č n):p.1∈ď n:=by rw[Č,Ú,ő]at hp;exact hp.1.1
lemma dp{n:ℕ}{p:ℕ×ℕ}(hp:p∈Č n):p.1<p.2:=by rw[Č,Ú]at hp;exact hp.2
lemma r_(n:ℕ)(T:ℝ):(cO n T).card≤(⌊T⌋₊+1)*(ď n).card:=by
 classical
  refine oQ (f:=cz) ?_ _ ?_;·intro p hp;rw[cO,Ú]at hp;exact χ hp.1
  ·intro a _;have qq:∀p∈(cO n T).filter (fun p=>cz p=a),p.2∈Ğ (a+1) (a+⌊T⌋₊+1):=by
    intro p hp;rw[Ú]at hp;obtain⟨xd,zk⟩:=hp;rw[cO,Ú]at xd;obtain⟨Nd,hT⟩:=xd;have vh:p.1<p.2:=dp Nd;have H4:p.1=a:=zk;refine Η.mpr ⟨by omega,?_⟩;have VX:T≤(⌊T⌋₊:ℝ)+1:=(Ĩ T).le;have ha:((p.1:ℕ):ℝ)=((a:ℕ):ℝ):=by exact_mod_cast H4
    have Ϗ:((p.2:ℕ):ℝ)≤((a+⌊T⌋₊+1:ℕ):ℝ):=by push_cast;linarith
    exact_mod_cast Ϗ
   have hinj:TZ zN (((cO n T).filter (fun p=>cz p=a):ĩ (ℕ×ℕ)):b0 (ℕ×ℕ)):=by
    intro p hp q hq hpq;rw[iF,gf]at hp hq;have h1:p.1=q.1:=by rw[hp.2,hq.2]
    exact Prod.ext h1 hpq
   calc((cO n T).filter (fun p=>cz p=a)).card≤(Ğ (a+1) (a+⌊T⌋₊+1)).card:=kJ zN qq hinj
   _=⌊T⌋₊+1:=by rw[Ol];omega
lemma s6(n:ℕ)(T:ℝ):(eJ n T).card≤(2*⌊T⌋₊+4)*(ď n).card:=by
 classical
  refine oQ (f:=cz) ?_ _ ?_;·intro p hp;rw[eJ,Ú]at hp;exact χ hp.1
  ·intro a _;set c:ℝ:=((þ n:ℝ)+(a:ℝ))/2 with xm;have wG:(0:ℝ)≤c:=by rw[xm];positivity
   have qq:∀p∈(eJ n T).filter (fun p=>cz p=a),p.2+⌊T⌋₊+1∈Ğ ⌊c⌋₊ (⌊c⌋₊+2*⌊T⌋₊+3):=by
    intro p hp;rw[Ú]at hp;obtain⟨xd,zk⟩:=hp;rw[eJ,Ú]at xd;obtain⟨-,hT⟩:=xd;have H4:p.1=a:=zk;have ha:((p.1:ℕ):ℝ)=((a:ℕ):ℝ):=by exact_mod_cast H4
    have RJ:|(p.2:ℝ)-c|≤T:=by rw[xm,←ha];exact hT
    have p7:=gv.mp RJ;have Xk:((⌊c⌋₊:ℕ):ℝ)≤c:=Ω wG;have Vr:c<((⌊c⌋₊:ℕ):ℝ)+1:=Ĩ c;have VX:T≤(⌊T⌋₊:ℝ)+1:=(Ĩ T).le;refine Η.mpr ⟨?_,?_⟩
    ·have Ϗ:((⌊c⌋₊:ℕ):ℝ)≤((p.2+⌊T⌋₊+1:ℕ):ℝ):=by push_cast;linarith
     exact_mod_cast Ϗ
    ·have Ϗ:((p.2+⌊T⌋₊+1:ℕ):ℝ)≤((⌊c⌋₊+2*⌊T⌋₊+3:ℕ):ℝ):=by push_cast;linarith
     exact_mod_cast Ϗ
   have hinj:TZ (fun p:ℕ×ℕ=>p.2+⌊T⌋₊+1) (((eJ n T).filter (fun p=>cz p=a):ĩ (ℕ×ℕ)):b0 (ℕ×ℕ)):=by
    intro p hp q hq hpq;rw[iF,gf]at hp hq;simp only at hpq;have h1:p.1=q.1:=by rw[hp.2,hq.2]
    have h2:p.2=q.2:=by omega
    exact Prod.ext h1 h2
   calc((eJ n T).filter (fun p=>cz p=a)).card≤(Ğ ⌊c⌋₊ (⌊c⌋₊+2*⌊T⌋₊+3)).card:=kJ _ qq hinj
   _=2*⌊T⌋₊+4:=by rw[Ol];omega
lemma mD{n:ℕ}(nz:1≤Ë n):(1:ℝ)≤Ç n:=by
 show(1:ℝ)≤(Ë n)^(3/4:ℝ);calc(1:ℝ)=(1:ℝ)^(3/4:ℝ):=(wM _).symm
 _≤(Ë n)^(3/4:ℝ):=aK (by norm_num) nz (by norm_num)
lemma ub(n:ℕ)(b:ℝ)(mJ:0≤b)(nz:1≤Ë n):(((cO n (b*Ç n)∪eJ n (100*Ç n)).card:ℕ):ℝ)≤((1/É+1)*(b+205))*Ë n*Ç n:=by
 have pI:(1:ℝ)≤Ç n:=mD nz;have ox:(0:ℝ)≤Ç n:=by linarith
 have lo:(0:ℝ)≤Ë n:=by linarith
 set A:ℝ:=1/É+1 with pb;have t8:0<A:=by have h:=oI.2 A1.ϡ;rw[pb];linarith
 have hJ:((ď n).card:ℝ)≤A*Ë n:=mS n nz;have TJ:(0:ℝ)≤((ď n).card:ℝ):=Ħ _;have vY:(((cO n (b*Ç n)∪eJ n (100*Ç n)).card:ℕ):ℝ)≤((cO n (b*Ç n)).card:ℝ)+((eJ n (100*Ç n)).card:ℝ):=by have h:=Finset.card_union_le (cO n (b*Ç n)) (eJ n (100*Ç n));exact_mod_cast h
 have zt:((⌊b*Ç n⌋₊:ℕ):ℝ)≤b*Ç n:=Ω (by positivity);have Tu:((⌊100*Ç n⌋₊:ℕ):ℝ)≤100*Ç n:=Ω (by positivity);have h1:((cO n (b*Ç n)).card:ℝ)≤((b+1)*Ç n)*(A*Ë n):=by
  have k6:=r_ n (b*Ç n);have Ϗ:((cO n (b*Ç n)).card:ℝ)≤(((⌊b*Ç n⌋₊:ℕ):ℝ)+1)*((ď n).card:ℝ):=by have:=(O7 (α:=ℝ)).2 k6;push_cast at this;linarith
  refine Ñ Ϗ (ī ?_ hJ TJ (by nlinarith));nlinarith
 have h2:((eJ n (100*Ç n)).card:ℝ)≤(204*Ç n)*(A*Ë n):=by
  have k6:=s6 n (100*Ç n);have Ϗ:((eJ n (100*Ç n)).card:ℝ)≤(2*((⌊100*Ç n⌋₊:ℕ):ℝ)+4)*((ď n).card:ℝ):=by have:=(O7 (α:=ℝ)).2 k6;push_cast at this;linarith
  refine Ñ Ϗ (ī ?_ hJ TJ (by nlinarith));nlinarith
 have fb:((b+1)*Ç n)*(A*Ë n)+(204*Ç n)*(A*Ë n)=(A*(b+205))*Ë n*Ç n:=by ring
 linarith
lemma uc{C C' c c' ρ pD L H:ℝ}(Ee:0<C)(Sp:C≤C')(VJ:0<c')(Ar:c'≤c)(a2:0<ρ)(Ga:ρ≤pD)(K5:pD<1)(Xu:0≤L)(hH:0≤H):C*(Real.exp (-c*Ò L)+Real.exp (-c*H)+ρ^(c*H))≤C'*(Real.exp (-c'*Ò L)+Real.exp (-c'*H)+pD^(c'*H)):=by
 have ef:ρ≤1:=fw (Α Ga K5);have vc:(0:ℝ)≤Ò L:=dQ L;have e1:Real.exp (-c*Ò L)≤Real.exp (-c'*Ò L):=ĉ.2 (by nlinarith);have e2:Real.exp (-c*H)≤Real.exp (-c'*H):=ĉ.2 (by nlinarith);have e3:ρ^(c*H)≤pD^(c'*H):=by have h1:ρ^(c*H)≤ρ^(c'*H):=ń a2 ef (by nlinarith);have h2:ρ^(c'*H)≤pD^(c'*H):=aK a2.le Ga (ß VJ.le hH);linarith
 have Bv:(0:ℝ)≤Real.exp (-c*Ò L)+Real.exp (-c*H)+ρ^(c*H):=by have:=ã (-c*Ò L);have:=ã (-c*H);have:=į a2 (c*H);linarith
 exact ī Sp (by linarith) Bv (by linarith)
end A9
namespace A8
open A2 B4
lemma uG{r:ℕ}(t:ϛ r→ℝ):Ù (∑i,t i)=∏i,Ù (t i):=by unfold Ù;rw[←Complex.exp_sum];congr 1;push_cast;rw[Ĺ]
lemma jA(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c)(á:ℕ)(ζ:á<r)(a:ℕ)(v:ℤ):‖c á a v‖≤L^D:=by
 classical
  set Eg:ĩ (ℕ×ℤ):=Æ (⌊L^D⌋₊+1)×ˢō D L with tp;have eN:∀p∉Eg,‖c á p.1 p.2‖=0:=by
   intro p hp;by_cases hv:p.2∈ō D L
   ·have h1:p.1∉Æ (⌊L^D⌋₊+1):=by intro h;exact hp (by rw[tp];exact ő.2 ⟨h,hv⟩)
    rw[ò,not_lt]at h1;have hR:L^D<(p.1:ℝ):=by
     have wF:L^D<(⌊L^D⌋₊:ℕ)+1:=Ĩ (L^D);have Ϗ:((⌊L^D⌋₊+1:ℕ):ℝ)≤(p.1:ℝ):=by exact_mod_cast h1
     push_cast at Ϗ;linarith
    rw[(hc á ζ).1 p.1 p.2 hR,sE]
   ·rw[ϕ r D L F c hc á ζ p.1 p.2 hv,sE]
  have Bs:(∑' p:ℕ×ℤ,‖c á p.1 p.2‖)=∑p∈Eg,‖c á p.1 p.2‖:=wI eN;have k6:∑p∈Eg,‖c á p.1 p.2‖≤L^D:=by rw[←Bs];exact(hc á ζ).2.2.1
  by_cases aL:(a,v)∈Eg;·refine Ñ ?_ k6;exact j3 (f:=fun p:ℕ×ℤ=>‖c á p.1 p.2‖) (fun p _=>Ī _) aL
  ·have h0:‖c á a v‖=0:=eN (a,v) aL;have oa:(0:ℝ)≤∑p∈Eg,‖c á p.1 p.2‖:=c1 (fun p _=>Ī _);rw[h0];linarith
lemma rI(n r:ℕ)(D:ℝ)(j:ℕ→ℕ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D (Ë n) F c)(α:ℝ):(∏á∈Æ r,F á (ç α (j á)) (aY α n (j á)))=∑v∈ξ r D (Ë n),(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù (∑á:ϛ r,(v á:ℝ)*aY α n (j á)):=by
 classical
  rw[←ϔ (fun á=>F á (ç α (j á)) (aY α n (j á))) r];have Ŏ:∀á:ϛ r,F (á:ℕ) (ç α (j á)) (aY α n (j á))=∑v∈ō D (Ë n),c (á:ℕ) (ç α (j á)) v*Ù ((v:ℝ)*aY α n (j á)):=by intro á;rw[(hc (á:ℕ) á.isLt).2.2.2 (ç α (j á)) (aY α n (j á))];refine wI ?_;intro v hv;rw[ϕ r D (Ë n) F c hc (á:ℕ) á.isLt _ v hv,zero_mul]
  simp only[Ŏ];rw[Finset.prod_univ_sum];refine â rfl ?_;intro v _;rw[nB,uG]
lemma o7(n r:ℕ)(D:ℝ)(j:ℕ→ℕ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D (Ë n) F c)(v:ϛ r→ℤ):ť (fun α:ℝ=>(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù (∑á:ϛ r,(v á:ℝ)*aY α n (j á))) (Ä (0:ℝ) 1) volume:=by
 classical
  have Ii:Ô fun α:ℝ=>∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á):=by refine Ϥ _ ?_;intro á _;exact(ad (f:=fun a:ℕ=>c (á:ℕ) a (v á))).comp (A1.ĵ (j á))
  have Md:Ô fun α:ℝ=>Ù (∑á:ϛ r,(v á:ℝ)*aY α n (j á)):=by refine A1.Ź.measurable.comp ?_;refine jx _ ?_;intro á _;exact(fp n (j á)).const_mul _
  have xq:∀α:ℝ,‖(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù (∑á:ϛ r,(v á:ℝ)*aY α n (j á))‖≤((Ë n)^D)^r:=by
   intro α;rw[ŭ,A1.ϰ,Ϝ,Complex.norm_prod];calc∏á:ϛ r,‖c (á:ℕ) (ç α (j á)) (v á)‖≤∏FZ:ϛ r,(Ë n)^D:=ς (fun á _=>Ī _) (fun á _=>jA r D (Ë n) F c hc (á:ℕ) á.isLt _ _)
   _=((Ë n)^D)^r:=by simp
  refine aQ (M:=((Ë n)^D)^r) ?_ (Ii.mul Md).aestronglyMeasurable ?_;·simp[Ι]
  ·filter_upwards with α using xq α
lemma lU(n r:ℕ)(D:ℝ)(j:ℕ→ℕ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D (Ë n) F c):(∫α in Ä (0:ℝ) 1,∏á∈Æ r,F á (ç α (j á)) (aY α n (j á)))=∑v∈ξ r D (Ë n),Ŷ n r j c v:=by classical have ra:=rI n r D j F c hc;simp only[ra];rw[Ķ _ (fun v _=>o7 n r D j F c hc v)];rfl
def Ū(c:ℕ→ℕ→ℤ→ℂ)(á:ℕ)(x:ℝ):ℂ:=c á (ç x 0) 0
lemma a8:Ù 0=1:=by simp[Ù]
lemma bA(α:ℝ)(k:ℕ):ç (Ï α k) 0=ç α k:=by simp[ç]
lemma gG(v:ℤ):(∫θ in Ä (0:ℝ) 1,Ù ((v:ℝ)*θ))=if v=0 then 1 else 0:=by
 by_cases hv:v=0
 ·subst hv;have ra:∀θ:ℝ,Ù (((0:ℤ):ℝ)*θ)=1:=by intro θ;rw[n2,zero_mul,a8]
  simp only[ra];rw[dH];simp
 ·rw[Ψ hv];exact A9.ca hv
lemma pZ(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c)(á:ℕ)(ζ:á<r)(a:ℕ):(∫θ in Ä (0:ℝ) 1,F á a θ)=c á a 0:=by
 classical
  have rU:∀θ:ℝ,F á a θ=∑v∈ō D L,c á a v*Ù ((v:ℝ)*θ):=by intro θ;rw[(hc á ζ).2.2.2 a θ];refine wI ?_;intro v hv;rw[ϕ r D L F c hc á ζ a v hv,zero_mul]
  have hint:∀v∈ō D L,ť (fun θ:ℝ=>c á a v*Ù ((v:ℝ)*θ)) (Ä (0:ℝ) 1) volume:=by intro v _;have xl:n3 fun θ:ℝ=>c á a v*Ù ((v:ℝ)*θ):=eD.mul (A1.Ź.comp (eD.mul TX));refine aQ (M:=‖c á a v‖) (by simp[Ι]) xl.measurable.aestronglyMeasurable ?_;filter_upwards with θ;rw[ŭ,A1.ϰ,Ϝ]
  simp only[rU];rw[Ķ _ hint];have t9:(0:ℤ)∈ō D L:=by rw[ō,Η];exact⟨JS.2 (cL _),cL _⟩
  refine(Finset.sum_eq_single (0:ℤ) ?_ ?_).trans ?_;·intro v _ hv;rw[ĝ,gG,Ψ hv,mul_zero]
  ·intro h;exact absurd t9 h
  ·rw[ĝ,gG,af rfl,Ϝ]
lemma rd(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c)(á:ℕ)(ζ:á<r):ů (F á)=∫x,Ū c á x∂A0.Á:=by unfold ů Ū;refine Ď (ä fun x=>?_);exact pZ r D L F c hc á ζ (ç x 0)
lemma rM(n r:ℕ)(j:ℕ→ℕ)(c:ℕ→ℕ→ℤ→ℂ):Ŷ n r j c 0=∫α in Ä (0:ℝ) 1,∏á:ϛ r,Ū c á (Ï α (j á)):=by unfold Ŷ Ū;refine aq Đ (fun α _=>?_);simp only[Pi.zero_apply,n2,zero_mul,xM,a8,Ϝ];exact ė rfl (fun á _=>by rw[bA])
lemma pP(n r:ℕ)(D:ℝ)(j:ℕ→ℕ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D (Ë n) F c):Ŷ n r j c 0-∏á∈Æ r,ů (F á)=(∫α in Ä (0:ℝ) 1,∏á:ϛ r,Ū c á (Ï α (j á)))-∏á:ϛ r,∫x,Ū c á x∂A0.Á:=by rw[rM,←ϔ (fun á=>ů (F á)) r];congr 1;exact ė rfl (fun á _=>rd r D (Ë n) F c hc (á:ℕ) á.isLt)
lemma ja(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c)(á:ℕ)(ζ:á<r)(x:ℝ):‖Ū c á x‖≤L^D:=jA r D L F c hc á ζ (ç x 0) 0
end A8
namespace C5
open A2 B4
lemma jQ(r:ℕ)(hr:0<r):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀(n:ℕ)(j:ℕ→ℕ),ao n r j→∀(g:ℕ→ℝ→ℝ)(K:ℝ),0≤K→(∀i,i<r→Ģ K (g i))→|(∫α in Ä (0:ℝ) 1,∏i∈Æ r,g i (Ï α (j i))∂A0.Á)/(A0.Á (Ä (0:ℝ) 1)).toReal-∏i∈Æ r,∫x,g i x∂A0.Á|≤C*ρ^(⌊200*Ç n⌋₊)*K^r:=by
 obtain⟨C,ρ,hC,a2,ef,h⟩:=B3.ϗ r;refine⟨C,ρ,hC,a2,ef,?_⟩;intro n j hj g K hK hg;have Fr:cylinder 0 (fun _=>0)=Ä (0:ℝ) 1:=jz _;have Ce:j 0∈ď n:=hj.1.2.2 0 hr;have QD:200*Ç n≤((j 0:ℕ):ℝ):=((Ú.1 Ce).2).1;have yi:0+⌊200*Ç n⌋₊≤j 0:=by have h1:⌊200*Ç n⌋₊≤⌊((j 0:ℕ):ℝ)⌋₊:=J3 QD;rw[El]at h1;omega
 have eg:∀i,i+1<r→j i+⌊200*Ç n⌋₊≤j (i+1):=fun i hi=>qw n r j hj i hi;have ö:0<(A0.Á (cylinder 0 (fun _=>0))).toReal:=by rw[Fr];exact pf
 have fD:=h 0 (⌊200*Ç n⌋₊) (fun _=>0) j g K hK hg yi eg ö;rwa[Fr]at fD
lemma je(p x:ℝ):(Ei p).indicator (fun _=>(1:ℝ)) x=0∨(Ei p).indicator (fun _=>(1:ℝ)) x=1:=by
 by_cases hx:x∈Ei p;·exact Or.inr (ñ hx _)
 ·exact Or.inl (ì hx _)
lemma dO(p:ℝ):ú ((Ei p).indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1)≤Ð 1:=by
 have dL:n1 ((Ei p).indicator (fun _=>(1:ℝ))) (Ø (0:ℝ) 1):=by
  intro x _ y _ o8;by_cases hx:x∈Ei p;·have hy:y∈Ei p:=ý hx o8;rw[ñ hx,ñ hy]
  ·rw[ì hx];rcases je p y with h|h;·rw[h]
   ·rw[h];norm_num
 have h0:(0:ℝ)∈Ø (0:ℝ) 1:=by norm_num
 have h1:(1:ℝ)∈Ø (0:ℝ) 1:=by norm_num
 have k6:=dL.eVariationOn_le h0 h1;rw[JY]at k6;refine Ñ (Ñ (eVariationOn.mono _ ŋ) k6) (ż ?_);rcases je p 1 with ha|ha<;>rcases je p 0 with hb|hb<;>rw[ha,hb]<;>norm_num
lemma jS(p q:ℝ):ú ((Ą p q).indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1)≤Ð 2:=by
 have ra:∀x:ℝ,(Ą p q).indicator (fun _=>(1:ℝ)) x=(Ei p).indicator (fun _=>(1:ℝ)) x+(-1)*(Ei (max p q)).indicator (fun _=>(1:ℝ)) x:=by
  intro x;by_cases EG:p<x
  ·by_cases AS:x≤q;·have Cl:x∉Ei (max p q):=fun h=>absurd (Ñ AS (ā p q)) (pw.2 h);rw[ñ (show x∈Ą p q from⟨EG,AS⟩),ñ (show x∈Ei p from EG),ì Cl];ring
   ·have hq:q<x:=W1 AS;have Cl:x∈Ei (max p q):=sj EG hq;rw[ì (show x∉Ą p q from fun h=>AS h.2),ñ (show x∈Ei p from EG),ñ Cl];ring
  ·have Cl:x∉Ei (max p q):=fun h=>EG (Α (Ă p q) h);rw[ì (show x∉Ą p q from fun h=>EG h.1),ì (show x∉Ei p from EG),ì Cl];ring
 have sz:ú ((Ą p q).indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1)=ú (fun x=>(Ei p).indicator (fun _=>(1:ℝ)) x+(-1)*(Ei (max p q)).indicator (fun _=>(1:ℝ)) x) (Ä (0:ℝ) 1):=a6 (fun x _=>ra x);rw[sz];refine Ñ (C7.fN _ _ _) ?_;have hA:=dO p;have hB:ú (fun x=>(-1:ℝ)*(Ei (max p q)).indicator (fun _=>(1:ℝ)) x) (Ä (0:ℝ) 1)≤Ð 1:=by
  refine Ñ (B3.aR (-1) _ _) ?_;have p7:|(-1:ℝ)|=1:=by norm_num
  rw[p7,y7,ŵ];simpa using dO (max p q)
 calc ú ((Ei p).indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1)+ú (fun x=>(-1:ℝ)*(Ei (max p q)).indicator (fun _=>(1:ℝ)) x) (Ä (0:ℝ) 1)≤Ð 1+Ð 1:=Ĝ hA hB
 _=Ð 2:=by rw[←q_ (by norm_num) (by norm_num)];norm_num
lemma e8{x:ℝ}(hx:x∈Ä (0:ℝ) 1)(a:ℕ):x∈A0.ð a↔a=ç x 0:=by
 have va:x∈Ą (0:ℝ) 1:=⟨hx.1,hx.2.le⟩;have mH:ç x 0=A0.aU x:=rfl;have Ϗ:((ç x 0:ℕ):ℤ)=A0.bz x:=by rw[mH];exact A0.dv va
 have ö:0<ç x 0:=by rw[mH];exact A0.iw va
 rcases Β a with ha|ha
 ·subst ha;constructor
  ·intro aL;exfalso;rw[A0.ð]at aL;have h1:(1:ℝ)<x:=by have hm:=aL.1;norm_num at hm;exact hm
   linarith[hx.2]
  ·intro h;omega
 ·rw[←A0.ó va a ha,←Ϗ];constructor
  ·intro h;have v7:ç x 0=a:=by exact_mod_cast h
   exact v7.symm
  ·intro h;have v7:ç x 0=a:=h.symm;exact_mod_cast v7
lemma i5(φ:ℕ→ℝ)(S:ℕ)(B:ℝ)(hB:0≤B)(Go:∀a,S≤a→φ a=0)(gW:∑a∈Æ S,|φ a|≤B):Ģ (2*B) (fun x=>φ (ç x 0)):=by
 classical
  have oa:∀a,(0:ℝ)≤|φ a|:=fun a=>ÿ _;have uJ:EqOn (fun x=>∑a∈Æ S,φ a*(A0.ð a).indicator (fun _=>(1:ℝ)) x) (fun x=>φ (ç x 0)) (Ä (0:ℝ) 1):=by
   intro x hx;have kC:∀a∈Æ S,φ a*(A0.ð a).indicator (fun _=>(1:ℝ)) x=if a=ç x 0 then φ a else 0:=by
    intro a _;by_cases ha:a=ç x 0;·rw[ñ ((e8 hx a).2 ha),Ϝ,af ha]
    ·rw[ì (fun aL=>ha ((e8 hx a).1 aL)),mul_zero,Ψ ha]
   simp only[];rw[â rfl kC,Finset.sum_ite_eq' (Æ S) (ç x 0) φ];by_cases hd:ç x 0∈Æ S;·rw[af hd]
   ·rw[Ψ hd];exact(Go (ç x 0) (by simpa[ò,not_lt]using hd)).symm
  constructor
  ·intro x _;show|φ (ç x 0)|≤2*B;by_cases hd:ç x 0<S;·have h1:|φ (ç x 0)|≤∑a∈Æ S,|φ a|:=j3 (f:=fun a=>|φ a|) (fun a _=>oa a) (ò.2 hd);linarith
   ·rw[Go (ç x 0) (by omega)];simp only[F6];linarith
  ·rw[←a6 uJ];refine Ñ (C7.nO (fun a x=>φ a*(A0.ð a).indicator (fun _=>(1:ℝ)) x) (Ä (0:ℝ) 1) S) ?_;have Ŏ:∀a∈Æ S,ú (fun x=>φ a*(A0.ð a).indicator (fun _=>(1:ℝ)) x) (Ä (0:ℝ) 1)≤Ð (2*|φ a|):=by intro a _;refine Ñ (B3.aR (φ a) _ _) ?_;rw[A0.ð];refine Ñ (wu (jS _ _) _) ?_;rw[←ϙ (oa a)];exact gt (by rw[l4])
   refine Ñ (ġ Ŏ) ?_;rw[←tf (fun a _=>by positivity)];refine ż ?_;rw[←Ĺ];linarith
lemma ma(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c)(á:ℕ)(ζ:á<r):∑a∈Æ (⌊L^D⌋₊+1),‖c á a 0‖≤L^D:=by
 classical
  set Eg:ĩ (ℕ×ℤ):=Æ (⌊L^D⌋₊+1)×ˢō D L with tp;have eN:∀p∉Eg,‖c á p.1 p.2‖=0:=by
   intro p hp;by_cases hv:p.2∈ō D L
   ·have h1:p.1∉Æ (⌊L^D⌋₊+1):=by intro h;exact hp (by rw[tp];exact ő.2 ⟨h,hv⟩)
    rw[ò,not_lt]at h1;have hR:L^D<(p.1:ℝ):=by
     have wF:L^D<(⌊L^D⌋₊:ℕ)+1:=Ĩ (L^D);have Ϗ:((⌊L^D⌋₊+1:ℕ):ℝ)≤(p.1:ℝ):=by exact_mod_cast h1
     push_cast at Ϗ;linarith
    rw[(hc á ζ).1 p.1 p.2 hR,sE]
   ·rw[ϕ r D L F c hc á ζ p.1 p.2 hv,sE]
  have Bs:(∑' p:ℕ×ℤ,‖c á p.1 p.2‖)=∑p∈Eg,‖c á p.1 p.2‖:=wI eN;have k6:∑p∈Eg,‖c á p.1 p.2‖≤L^D:=by rw[←Bs];exact(hc á ζ).2.2.1
  have t9:(0:ℤ)∈ō D L:=by rw[ō,Η];exact⟨JS.2 (cL _),cL _⟩
  have hinj:∀a∈Æ (⌊L^D⌋₊+1),(a,(0:ℤ))∈Eg:=by intro a ha;rw[tp];exact ő.2 ⟨ha,t9⟩
  have Qt:∑a∈Æ (⌊L^D⌋₊+1),‖c á a 0‖=∑p∈(Æ (⌊L^D⌋₊+1)).image (fun a:ℕ=>(a,(0:ℤ))),‖c á p.1 p.2‖:=by rw[sJ];intro a _ b _ h;exact(Prod.mk.injEq _ _ _ _▸h).1
  rw[Qt];refine Ñ (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _=>Ī _)) k6;intro p hp;rw[Ů]at hp;obtain⟨a,ha,rfl⟩:=hp;exact hinj a ha
lemma pk(r:ℕ)(D L:ℝ)(hL:0≤L^D)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c)(á:ℕ)(ζ:á<r):Ģ (2*L^D) (fun x=>(A8.Ū c á x).re):=by
 refine i5 (fun a=>(c á a 0).re) (⌊L^D⌋₊+1) (L^D) hL ?_ ?_
 ·intro a ha;show(c á a 0).re=0;have hR:L^D<(a:ℝ):=by
   have wF:L^D<(⌊L^D⌋₊:ℕ)+1:=Ĩ (L^D);have Ϗ:((⌊L^D⌋₊+1:ℕ):ℝ)≤(a:ℝ):=by exact_mod_cast ha
   push_cast at Ϗ;linarith
  rw[(hc á ζ).1 a 0 hR];simp
 ·refine Ñ (ġ (fun a _=>iE (c á a 0))) ?_;exact ma r D L F c hc á ζ
lemma pl(r:ℕ)(D L:ℝ)(hL:0≤L^D)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c)(á:ℕ)(ζ:á<r):Ģ (2*L^D) (fun x=>(A8.Ū c á x).im):=by
 refine i5 (fun a=>(c á a 0).im) (⌊L^D⌋₊+1) (L^D) hL ?_ ?_
 ·intro a ha;show(c á a 0).im=0;have hR:L^D<(a:ℝ):=by
   have wF:L^D<(⌊L^D⌋₊:ℕ)+1:=Ĩ (L^D);have Ϗ:((⌊L^D⌋₊+1:ℕ):ℝ)≤(a:ℝ):=by exact_mod_cast ha
   push_cast at Ϗ;linarith
  rw[(hc á ζ).1 a 0 hR];simp
 ·refine Ñ (ġ (fun a _=>wD (c á a 0))) ?_;exact ma r D L F c hc á ζ
end C5
def kG(α:ℝ):ℕ→ℕ|0=>0|1=>1|j+2=>ç α (j+1)*kG α (j+1)+kG α j
def aF(α:ℝ):ℕ→ℕ|0=>0|k+1=>Ö α k
def b7(α:ℝ):ℕ→ℕ|0=>1|k+1=>kG α k
lemma gr(α:ℝ)(k:ℕ):Ö α (k+1)=ç α k*Ö α k+aF α k:=by cases k with|zero=>simp[Ö,aF]|succ j=>rfl
lemma nU(α:ℝ)(k:ℕ):kG α (k+1)=ç α k*kG α k+b7 α k:=by cases k with|zero=>simp[kG,b7]|succ j=>rfl
@[simp]lemma pp(α:ℝ)(k:ℕ):aF α (k+1)=Ö α k:=rfl
@[simp]lemma po(α:ℝ)(k:ℕ):b7 α (k+1)=kG α k:=rfl
lemma vA{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(k:ℕ):0<Ö α k:=by
 induction k with
 |zero=>simp[Ö]
 |succ k ih=>
  rw[gr];have h1:1≤ç α k:=aA Ľ ć k;calc 0<1*1:=by norm_num
  _≤ç α k*Ö α k:=J2 h1 ih
  _≤ç α k*Ö α k+aF α k:=ay _ _
lemma G9{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(k:ℕ):α*((Ö α k:ℝ)+(aF α k:ℝ)*Ï α k)=(kG α k:ℝ)+(b7 α k:ℝ)*Ï α k:=by
 induction k with
 |zero=>norm_num[Ö,kG,aF,b7]
 |succ k ih=>
  have hy:=Ş Ľ ć k;have tH:Ï α k≠0:=Ń hy.1;have HB:Ï α k*((ç α k:ℝ)+Ï α (k+1))=1:=by rw[←fq Ľ ć k];field_simp
  rw[gr,nU,pp,po];push_cast;linear_combination((ç α k:ℝ)+Ï α (k+1))*ih+((b7 α k:ℝ)-α*(aF α k:ℝ))*HB
lemma Oe(α:ℝ)(k:ℕ):(kG α k:ℤ)*(aF α k:ℤ)-(b7 α k:ℤ)*(Ö α k:ℤ)=(-1)^(k+1):=by induction k with|zero=>simp[Ö,kG,aF,b7]|succ k ih=>rw[gr,nU,pp,po];push_cast;linear_combination-ih
lemma xD(α uw:ℝ):∀k:ℕ,(∀i,i<k→ç α i=ç uw i)→Ö α k=Ö uw k∧kG α k=kG uw k∧aF α k=aF uw k∧b7 α k=b7 uw k:=by
 intro k;induction k with
 |zero=>intro _;simp[Ö,kG,aF,b7]
 |succ k ih=>
  intro hd;obtain⟨h1,h2,h3,h4⟩:=ih fun i hi=>hd i (Nat.lt_succ_of_lt hi);have Ko:ç α k=ç uw k:=hd k (F' k);refine⟨?_,?_,by simpa using h1,by simpa using h2⟩;·rw[gr,gr,h1,Ko,h3]
  ·rw[nU,nU,h2,Ko,h4]
lemma eO{α uw:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(Le:uw∈Ä (0:ℝ) 1)(ć:Õ α)(GE:Õ uw)(k:ℕ)(hd:∀i,i<k→ç α i=ç uw i):|α-uw| *(Ö α k:ℝ)^2≤1:=by
 obtain⟨hq,hp,UQ,P0⟩:=xD α uw k hd;set q:ℝ:=(Ö α k:ℝ)with Gv;set Q:ℝ:=(aF α k:ℝ)with zD;set p:ℝ:=(kG α k:ℝ)with L2;set P:ℝ:=(b7 α k:ℝ)with ob;have hx:=Ş Ľ ć k;have EJ:=Ş Le GE k;set x:ℝ:=Ï α k;set x':ℝ:=Ï uw k;have uJ:α*(q+Q*x)=p+P*x:=G9 Ľ ć k;have LP:uw*(q+Q*x')=p+P*x':=by have h:=G9 Le GE k;rw[←hq,←hp,←UQ,←P0]at h;exact h
 have os:(α-uw)*((q+Q*x)*(q+Q*x'))=(x-x')*(P*q-p*Q):=by linear_combination(q+Q*x')*uJ-(q+Q*x)*LP
 have CQ:P*q-p*Q=-((-1:ℝ)^(k+1)):=by
  have h:=Oe α k;have h':(kG α k:ℝ)*(aF α k:ℝ)-(b7 α k:ℝ)*(Ö α k:ℝ)=(-1:ℝ)^(k+1):=by exact_mod_cast bi (fun z:ℤ=>(z:ℝ)) h
  rw[ob,Gv,L2,zD];linarith[h']
 have MV:|P*q-p*Q|=1:=by rw[CQ,fV,nt,fV,q6,fS]
 have uK:(1:ℝ)≤q:=by rw[Gv];exact_mod_cast vA Ľ ć k
 have Aw:(0:ℝ)≤Q:=Ħ _;have Fj:0<(q+Q*x)*(q+Q*x'):=by
  have h1:0<q+Q*x:=by nlinarith[hx.1,hx.2]
  have h2:0<q+Q*x':=by nlinarith[EJ.1,EJ.2]
  exact bf h1 h2
 have yx:q^2≤(q+Q*x)*(q+Q*x'):=by
  have rD:(0:ℝ)≤q:=by linarith
  have Gg:(0:ℝ)≤x:=hx.1.le;have Ll:(0:ℝ)≤x':=EJ.1.le;have rU:(q+Q*x)*(q+Q*x')-q^2=q*(Q*x')+(Q*x)*q+(Q*Q)*(x*x'):=by ring
  have t1:0≤q*(Q*x'):=ß rD (ß Aw Ll);have t2:0≤(Q*x)*q:=ß (ß Aw Gg) rD;have t3:0≤(Q*Q)*(x*x'):=ß (ß Aw Aw) (ß Gg Ll);linarith
 have p7:|α-uw| *((q+Q*x)*(q+Q*x'))=|x-x'|:=by have h:=bi abs os;rw[Ĳ (α-uw) ((q+Q*x)*(q+Q*x')),ű Fj,Ĳ (x-x') (P*q-p*Q),MV,Ϝ]at h;exact h
 have Um:|x-x'|≤1:=gv.mpr ⟨by linarith[hx.1,hx.2,EJ.1,EJ.2],by linarith[hx.1,hx.2,EJ.1,EJ.2]⟩;nlinarith[ÿ (α-uw),yx,p7,Um]
namespace B2
lemma n5:1<É:=by have P1:3.141592<å:=J0;have kY:Å 2<0.6931471808:=mv;have tO:(0:ℝ)<Å 2:=ĳ (by norm_num);rw[É,AI (by positivity)];nlinarith
lemma qn:0<É:=yU aW n5
lemma pe:A0.Á≪(volume:ϑ ℝ):=by rw[A0.Ĵ];exact dG _ _
lemma Ν:∀ᵐx:ℝ∂volume,Õ x:=by
 rw[wx];have h:{x:ℝ|¬Õ x}=eX ((↑):ℚ→ℝ):=by ext x;simp[Õ]
 rw[h];exact(ϊ ((↑):ℚ→ℝ)).measure_zero volume
lemma c7:∀ᵐx∂A0.Á,x∈Ä (0:ℝ) 1∧Õ x:=by have h1:∀ᵐx∂A0.Á,x∈Ą (0:ℝ) 1:=A0.ï;have h2:∀ᵐx∂A0.Á,Õ x:=pe.ae_le Ν;filter_upwards[h1,h2]with x hx ć;refine⟨⟨hx.1,ϋ hx.2 ?_⟩,ć⟩;intro SF;exact ć.ne_int 1 (by simpa using SF)
lemma k7{E:b0 ℝ}(Sj:ü E)(DC:E⊆Ä (0:ℝ) 1):volume E≤2*A0.Á E:=by
 have xQ:∀ᵐx∂(A0.Á.restrict E),A0.Ė x≤2:=by
  refine(ae_restrict_iff' Sj).mpr (ä (fun x hx=>?_));have rR:x∈Ø (0:ℝ) 1:=⟨(DC hx).1.le,(DC hx).2.le⟩;have hb:=(A0.ϲ rR).2;have kY:Å 2<0.6931471808:=mv;calc A0.Ė x=Ð (A0.Ĉ x):=rfl
  _≤Ð 2:=ż (by linarith)
  _=2:=by simp
 have h1:volume E=(volume.restrict (Ą (0:ℝ) 1)) E:=by rw[wz Sj,inter_eq_self_of_subset_left (DC.trans Ioo_subset_Ioc_self)]
 rw[h1,←A0.Ϟ,ĥ _ Sj];calc∫⁻x in E,A0.Ė x∂A0.Á≤∫⁻_ in E,2∂A0.Á:=KH xQ
 _=2*A0.Á E:=setLIntegral_const _ _
end B2
lemma o1:Ô í:=by unfold í;exact lI.inv.fract
lemma cQ:Ô ļ:=by unfold ļ;refine T2 (o1.comp au) ?_;exact(((o2 0).comp au).add si).inv
namespace D2
lemma bp{u v:ℝ}(hu:0<u)(h:u<v):v⁻¹<u⁻¹:=by by_contra hc;push_neg at hc;have h2:=wK (KB.mpr hu) hc;rw[lJ,lJ]at h2;linarith
def Χ(a:ℕ):b0 ℝ:=Ä (((a:ℝ)+1)⁻¹) (((a:ℝ))⁻¹)
lemma cR(a:ℕ):ü (Χ a):=Đ
lemma mc{a:ℕ}(ha:1≤a):(1:ℝ)≤(a:ℝ):=by exact_mod_cast ha
lemma lB{a:ℕ}{x:ℝ}(hx:x∈Χ a):0<x:=yU (by positivity) hx.1
lemma qy{a:ℕ}{x:ℝ}(hx:x∈Χ a):(a:ℝ)<x⁻¹:=by have h:=bp (lB hx) hx.2;rwa[lJ]at h
lemma qz{a:ℕ}{x:ℝ}(hx:x∈Χ a):x⁻¹<(a:ℝ)+1:=by
 have ö:(0:ℝ)<((a:ℝ)+1)⁻¹:=by positivity
 have h:=bp ö hx.1;rwa[lJ]at h
lemma uQ{a:ℕ}(ha:1≤a):Χ a⊆Ä (0:ℝ) 1:=by intro x hx;refine⟨lB hx,ý hx.2 (inv_le_one_of_one_le₀ (mc ha))⟩
lemma fc{a:ℕ}{x:ℝ}(hx:x∈Χ a):⌊x⁻¹⌋=(a:ℤ):=by
 rw[uv];refine⟨fw ?_,?_⟩;·exact_mod_cast qy hx
 ·push_cast;exact qz hx
lemma d3{a:ℕ}{x:ℝ}(hx:x∈Χ a):ç x 0=a:=by have h:⌊x⁻¹⌋=(a:ℤ):=fc hx;simp only[ç,ph,h];exact Er a
lemma l0{a:ℕ}{x:ℝ}(hx:x∈Χ a):í x=x⁻¹-(a:ℝ):=by simp[í,be,fc hx]
lemma og{a b:ℕ}(ny:a≠b):sp (Χ a) (Χ b):=by rw[aO];intro x HE Us;exact ny (by rw[←d3 HE,←d3 Us])
def wV(a:ℕ)(x:ℝ):ℝ:=x⁻¹-(a:ℝ)
def xT(a:ℕ)(y:ℝ):ℝ:=((a:ℝ)+y)⁻¹
lemma lc{a:ℕ}{x:ℝ}(hx:x∈Χ a)(y:ℝ):ļ (x,y)=(wV a x,xT a y):=by simp only[ļ,wV,xT];rw[l0 hx,d3 hx]
lemma pn{a:ℕ}(ha:1≤a){y:ℝ}(hy:y∈Ä (0:ℝ) 1):xT a y∈Χ a:=by
 have hA:(1:ℝ)≤(a:ℝ):=mc ha;have h0:(0:ℝ)<(a:ℝ):=by linarith
 have h1:(0:ℝ)<(a:ℝ)+y:=by linarith[hy.1]
 exact⟨bp h1 (by linarith[hy.2]),bp h0 (by linarith[hy.1])⟩
lemma st{a:ℕ}{x:ℝ}(hx:x∈Χ a):wV a x∈Ä (0:ℝ) 1:=by have h1:=qy hx;have h2:=qz hx;exact⟨by simp only[wV];linarith,by simp only[wV];linarith⟩
lemma zY{a:ℕ}(ha:1≤a):wV a '' Χ a=Ä (0:ℝ) 1:=by
 ext u;constructor;·rintro⟨x,hx,rfl⟩;exact st hx
 ·intro hu;refine⟨xT a u,pn ha hu,?_⟩;simp only[wV,xT,lJ];ring
lemma AC{a:ℕ}(ha:1≤a):xT a '' Ä (0:ℝ) 1=Χ a:=by
 ext v;constructor;·rintro⟨y,hy,rfl⟩;exact pn ha hy
 ·intro hv;refine⟨wV a v,st hv,?_⟩;simp only[wV,xT];rw[show(a:ℝ)+(v⁻¹-(a:ℝ))=v⁻¹by ring,lJ]
lemma tC(a:ℕ):J' (wV a) (Χ a):=by intro x hx y _ o8;simp only[wV];have:=wK (lB hx) o8;linarith
lemma ug(a:ℕ):J' (xT a) (Ä (0:ℝ) 1):=by intro x hx y _ o8;simp only[xT];exact wK (by linarith[hx.1,Ħ (α:=ℝ) a]) (by linarith)
lemma tB{a:ℕ}{x:ℝ}(hx:x≠0):Ϩ (wV a) (-((x^2)⁻¹)) x:=by have h:Ϩ (fun t:ℝ=>t⁻¹-(a:ℝ)) (-((x^2)⁻¹)) x:=(hasDerivAt_inv hx).sub_const ((a:ℝ));exact h
lemma uf{a:ℕ}{y:ℝ}(hy:(a:ℝ)+y≠0):Ϩ (xT a) (-((((a:ℝ)+y)^2)⁻¹)) y:=by
 have h1:Ϩ (fun t:ℝ=>(a:ℝ)+t) 1 y:=by simpa using(d6 y).const_add ((a:ℝ))
 have h2:Ϩ (fun t:ℝ=>((a:ℝ)+t)⁻¹) (-1/((a:ℝ)+y)^2) y:=h1.inv hy;have h3:Ϩ (fun t:ℝ=>((a:ℝ)+t)⁻¹) (-((((a:ℝ)+y)^2)⁻¹)) y:=by rw[show-((((a:ℝ)+y)^2)⁻¹)=-1/((a:ℝ)+y)^2 by rw[neg_div,ko]];exact h2
 exact h3
lemma qJ{a x y:ℝ}(hx:x≠0)(OS:a+y≠0):1+(x⁻¹-a)*(a+y)⁻¹=(1+x*y)/(x*(a+y)):=by field_simp;ring
def q0(p:ℝ×ℝ):ℝ≥0∞:=Ð (1/(Å 2*(1+p.1*p.2)^2))
lemma n9:Ô q0:=C0.bn
lemma wm{a:ℕ}(ha:1≤a){x y:ℝ}(hx:x∈Χ a)(hy:y∈Ä (0:ℝ) 1):Ð ((x^2)⁻¹)*Ð ((((a:ℝ)+y)^2)⁻¹)*q0 (wV a x,xT a y)=q0 (x,y):=by
 have hA:(1:ℝ)≤(a:ℝ):=mc ha;have sX:0<x:=lB hx;have HD:x≠0:=sX.ne';have OS:(0:ℝ)<(a:ℝ)+y:=by linarith[hy.1]
 have GT:(a:ℝ)+y≠0:=OS.ne';have kY:(0:ℝ)<Å 2:=C0.gD;have Qj:Å 2≠0:=kY.ne';have o8:(0:ℝ)<1+x*y:=by nlinarith[hy.1,hy.2,sX]
 have SX:(1:ℝ)+x*y≠0:=o8.ne';simp only[q0,wV,xT];rw[←ϙ (by positivity),←ϙ (by positivity)];congr 1;rw[qJ HD GT];have kD:x*((a:ℝ)+y)≠0:=cM HD GT;field_simp
lemma na(A B:b0 ℝ):(volume:ϑ (ℝ×ℝ)).restrict (A×ˢB)=((volume:ϑ ℝ).restrict A).prod ((volume:ϑ ℝ).restrict B):=by rw[cq,←ŗ]
lemma sb{a:ℕ}(ha:1≤a){F:ℝ×ℝ→ℝ≥0∞}(hF:Ô F):∫⁻p in Χ a×ˢÄ (0:ℝ) 1,q0 p*F (ļ p)=∫⁻q in Ä (0:ℝ) 1×ˢΧ a,q0 q*F q:=by
 have hA:(1:ℝ)≤(a:ℝ):=mc ha;have hL:∫⁻p in Χ a×ˢÄ (0:ℝ) 1,q0 p*F (ļ p)=∫⁻x in Χ a,∫⁻y in Ä (0:ℝ) 1,q0 (x,y)*F (ļ (x,y)):=by rw[na];exact sm _ ((n9.mul (hF.comp cQ)).aemeasurable)
 have hR:∫⁻q in Ä (0:ℝ) 1×ˢΧ a,q0 q*F q=∫⁻u in Ä (0:ℝ) 1,∫⁻v in Χ a,q0 (u,v)*F (u,v):=by rw[na];exact sm _ ((n9.mul hF).aemeasurable)
 have H5:∀H:ℝ→ℝ≥0∞,(∫⁻u in Ä (0:ℝ) 1,H u)=∫⁻x in Χ a,Ð ((x^2)⁻¹)*H (wV a x):=by intro H;have os:=cJ (s:=Χ a) (f:=wV a) (f':=fun x=>-((x^2)⁻¹)) (cR a) (fun x hx=>(tB (a:=a) (lB hx).ne').hasDerivWithinAt) (tC a) H;rw[zY ha]at os;rw[os];simp only[DO]
 have qV:∀u:ℝ,(∫⁻v in Χ a,q0 (u,v)*F (u,v))=∫⁻y in Ä (0:ℝ) 1,Ð ((((a:ℝ)+y)^2)⁻¹)*(q0 (u,xT a y)*F (u,xT a y)):=by
  intro u;have hd:∀y∈Ä (0:ℝ) 1,HasDerivWithinAt (xT a) ((fun t:ℝ=>-((((a:ℝ)+t)^2)⁻¹)) y) (Ä (0:ℝ) 1) y:=by
   intro y hy;exact(uf (a:=a) (by
    have:(0:ℝ)<(a:ℝ)+y:=by linarith[hy.1]
    exact this.ne')).hasDerivWithinAt
  have os:=cJ (s:=Ä (0:ℝ) 1) (f:=xT a) (f':=fun t:ℝ=>-((((a:ℝ)+t)^2)⁻¹)) Đ hd (ug a) (fun v=>q0 (u,v)*F (u,v));rw[AC ha]at os;rw[os];simp only[DO]
 rw[hL,hR,H5 (fun u=>∫⁻v in Χ a,q0 (u,v)*F (u,v))];refine q7 (cR a) (fun x hx=>?_);rw[qV (wV a x),←lintegral_const_mul' _ _ eF];refine q7 Đ (fun y hy=>?_);rw[lc hx y,←lD,←lD,wm ha hx hy]
lemma kB:(⋃n:ℕ,Χ (n+1))=ᵐ[volume]Ä (0:ℝ) 1:=by
 have a':(⋃n:ℕ,Χ (n+1))⊆Ä (0:ℝ) 1:=Set.iUnion_subset (fun n=>uQ (by omega));have rW:Ä (0:ℝ) 1\(⋃n:ℕ,Χ (n+1))⊆eX (fun m:ℕ=>((m:ℝ))⁻¹):=by
  rintro x⟨hx,Gg⟩;have sX:(0:ℝ)<x:=hx.1;have w0:(1:ℝ)<x⁻¹:=by have:=bp sX hx.2;rwa[W2]at this
  have QL:(1:ℤ)≤⌊x⁻¹⌋:=jv.mpr (by exact_mod_cast w0.le);set m:ℕ:=⌊x⁻¹⌋.toNat with hm;have Ck:((m:ℕ):ℝ)=((⌊x⁻¹⌋:ℤ):ℝ):=by rw[hm];exact_mod_cast Κ (by omega)
  have Ii:1≤ m:=by omega
  have qU:((m:ℕ):ℝ)≤x⁻¹:=by rw[Ck];exact pC _
  have zq:x⁻¹<((m:ℕ):ℝ)+1:=by rw[Ck];exact Int.lt_floor_add_one _
  have wE:(0:ℝ)<(m:ℝ):=by
   have:(1:ℝ)≤(m:ℝ):=by exact_mod_cast Ii
   linarith
  have Pv:x≤((m:ℝ))⁻¹:=by have:=wK wE qU;rwa[lJ]at this
  have Pw:(((m:ℝ))+1)⁻¹<x:=by have:=bp (KB.mpr sX) zq;rwa[lJ]at this
  rcases nY Pv with vh|sz
  ·exfalso;refine Gg (mZ.mpr ⟨m-1,?_⟩);have uL:m-1+1=m:=by omega
   rw[uL];exact⟨Pw,vh⟩
  ·exact⟨m,sz.symm⟩
 refine Ϸ.mpr ⟨?_,?_⟩;·rw[jt.mpr a',iV]
 ·exact ċ rW ((ϊ _).measure_zero _)
lemma sR{A B C:b0 ℝ}(h:A=ᵐ[volume]B):(A×ˢC)=ᵐ[volume](B×ˢC):=by
 rw[Ϸ]at h⊢;constructor
 ·refine ċ (?_:(A×ˢC)\(B×ˢC)⊆(A\B)×ˢC) ?_;·rintro⟨x,y⟩⟨⟨hx,hy⟩,p5⟩;exact⟨⟨hx,fun hb=>p5 ⟨hb,hy⟩⟩,hy⟩
  ·rw[ŗ,cZ,h.1,zero_mul]
 ·refine ċ (?_:(B×ˢC)\(A×ˢC)⊆(B\A)×ˢC) ?_;·rintro⟨x,y⟩⟨⟨hx,hy⟩,p5⟩;exact⟨⟨hx,fun hb=>p5 ⟨hb,hy⟩⟩,hy⟩
  ·rw[ŗ,cZ,h.2,zero_mul]
lemma rJ{A B C:b0 ℝ}(h:A=ᵐ[volume]B):(C×ˢA)=ᵐ[volume](C×ˢB):=by
 rw[Ϸ]at h⊢;constructor
 ·refine ċ (?_:(C×ˢA)\(C×ˢB)⊆C×ˢ(A\B)) ?_;·rintro⟨x,y⟩⟨⟨hx,hy⟩,p5⟩;exact⟨hx,⟨hy,fun hb=>p5 ⟨hx,hb⟩⟩⟩
  ·rw[ŗ,cZ,h.1,mul_zero]
 ·refine ċ (?_:(C×ˢB)\(C×ˢA)⊆C×ˢ(B\A)) ?_;·rintro⟨x,y⟩⟨⟨hx,hy⟩,p5⟩;exact⟨hx,⟨hy,fun hb=>p5 ⟨hx,hb⟩⟩⟩
  ·rw[ŗ,cZ,h.2,mul_zero]
lemma sB{A:b0 (ℝ×ℝ)}(hA:ü A):gJ A=∫⁻p in A∩(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1),q0 p:=by simp only[gJ];rw[ĥ _ hA,cK hA];rfl
lemma iY{T A:b0 (ℝ×ℝ)}(hA:ü A)(g:ℝ×ℝ→ℝ≥0∞):∫⁻p in T∩A,g p=∫⁻p in T,g p*A.indicator (fun _=>1) p:=by
 have ra:∀p,g p*A.indicator (fun _=>(1:ℝ≥0∞)) p=A.indicator g p:=by
  intro p;by_cases h:p∈A;·simp[ñ h]
  ·simp[ì h]
 simp_rw[ra];rw[lintegral_indicator hA,cK hA,d7]
lemma kQ:MeasurePreserving ļ gJ gJ:=by
 refine⟨cQ,?_⟩;refine Measure.ext (fun S hS=>?_);rw[c0 cQ hS];have BO:ü (ļ⁻¹' S):=cQ hS;rw[sB BO,sB hS];have Ve:∀n:ℕ,ü ((Χ (n+1)×ˢÄ (0:ℝ) 1)∩ļ⁻¹' S):=fun n=>((cR _).prod Đ).inter BO;have Vc:∀n:ℕ,ü ((Ä (0:ℝ) 1×ˢΧ (n+1))∩S):=fun n=>(Đ.prod (cR _)).inter hS;have VE:y0 (oN sp (fun n:ℕ=>(Χ (n+1)×ˢÄ (0:ℝ) 1)∩ļ⁻¹' S)):=by intro m n H_;rw[oN,aO];rintro⟨x,y⟩⟨⟨hx,_⟩,_⟩⟨⟨EJ,_⟩,_⟩;exact(aO.mp (og (by omega:m+1≠n+1))) hx EJ
 have VD:y0 (oN sp (fun n:ℕ=>(Ä (0:ℝ) 1×ˢΧ (n+1))∩S)):=by intro m n H_;rw[oN,aO];rintro⟨x,y⟩⟨⟨_,hy⟩,_⟩⟨⟨_,yf⟩,_⟩;exact(aO.mp (og (by omega:m+1≠n+1))) hy yf
 have Vw:(((ļ⁻¹' S)∩(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 (ℝ×ℝ))=ᵐ[volume]((⋃n:ℕ,(Χ (n+1)×ˢÄ (0:ℝ) 1)∩ļ⁻¹' S):b0 (ℝ×ℝ)):=by have h1:(((ļ⁻¹' S)∩(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 (ℝ×ℝ))=ᵐ[volume](((ļ⁻¹' S)∩((⋃n:ℕ,Χ (n+1))×ˢÄ (0:ℝ) 1)):b0 (ℝ×ℝ)):=O9 (Filter.EventuallyEq.refl _ (ļ⁻¹' S)) (sR kB).symm;refine h1.trans (pO ?_);rw[Set.iUnion_prod_const,ut];exact F8 (fun n=>d7 _ _)
 have Vv:((S∩(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 (ℝ×ℝ))=ᵐ[volume]((⋃n:ℕ,(Ä (0:ℝ) 1×ˢΧ (n+1))∩S):b0 (ℝ×ℝ)):=by have h1:((S∩(Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)):b0 (ℝ×ℝ))=ᵐ[volume]((S∩(Ä (0:ℝ) 1×ˢ(⋃n:ℕ,Χ (n+1)))):b0 (ℝ×ℝ)):=O9 (Filter.EventuallyEq.refl _ S) (rJ kB).symm;refine h1.trans (pO ?_);rw[Set.prod_iUnion,ut];exact F8 (fun n=>d7 _ _)
 rw[uu Vw,uu Vv,ww Ve VE,ww Vc VD];refine q3 (fun n=>?_);rw[iY BO,iY hS];have yt:∀p:ℝ×ℝ,(ļ⁻¹' S).indicator (fun _=>(1:ℝ≥0∞)) p=S.indicator (fun _=>(1:ℝ≥0∞)) (ļ p):=by
  intro p;by_cases h:ļ p∈S;·simp[ñ,h,kv]
  ·simp[ì,h,kv]
 simp_rw[yt];exact sb (by omega) (Ċ.indicator hS)
end D2
section
open Metric
namespace C6
lemma iZ(m:ℕ)(p:ℝ×ℝ):(ļ^[m] p).1=Ï p.1 m:=by induction m generalizing p with|zero=>simp|succ m ih=>rw[υ,ih,ļ];simp[Ï,υ]
instance:gx ((volume:ϑ ℝ).restrict (Ä (0:ℝ) 1)):=by constructor;rw[ŧ];simp[Ι]
instance:gx bX:=by rw[←C0.lm];exact Measure.isProbabilityMeasure_map au.aemeasurable
def Od(p:ℝ×ℝ):ℝ:=1/(Å 2*(1+p.1*p.2)^2)
def ϴ(x:ℝ):ℝ:=1/(Å 2*(1+x))
lemma gD:(0:ℝ)<Å 2:=ĳ (by norm_num)
lemma gE{a:ℝ}(ha:a∈Ø (0:ℝ) 1):∫⁻x in Ą (0:ℝ) a,Ð (ϴ x)=Ð (Å (1+a)/Å 2):=by
 have xl:u9 ϴ (Ø (0:ℝ) a):=by
  unfold ϴ;refine eQ fg (by fun_prop) ?_;intro x hx;have h1:(0:ℝ)<1+x:=by linarith[hx.1]
  exact cM gD.ne' h1.ne'
 have Dv:ť ϴ (Ą (0:ℝ) a) volume:=xl.integrableOn_Icc.mono_set Ioc_subset_Icc_self;have oa:0≤ᵐ[volume.restrict (Ą (0:ℝ) a)]ϴ:=by
  filter_upwards[ſ ϝ]with x hx;have h1:(0:ℝ)<1+x:=by linarith[hx.1]
  unfold ϴ;positivity
 rw[←iU Dv oa];congr 1;rw[←ŀ ha.1];have jk:∀y∈eU (0:ℝ) a,Ϩ (fun t:ℝ=>Å (1+t)/Å 2) (ϴ y) y:=by
  intro y hy;rw[fQ ha.1]at hy;have h1:(0:ℝ)<1+y:=by linarith[hy.1]
  have h2:Ϩ (fun t:ℝ=>1+t) 1 y:=by simpa using(d6 y).const_add (1:ℝ)
  have h3:Ϩ (fun t:ℝ=>Å (1+t)) (1/(1+y)) y:=h2.log h1.ne';have h4:=h3.div_const (Å 2);convert! h4 using 1;unfold ϴ;field_simp
 have hint:ĺ ϴ volume 0 a:=by refine gQ ?_;rwa[fQ ha.1]
 rw[ϟ jk hint];simp
lemma dN:bX=A0.Á:=by
 refine q8 bX A0.Á (fun a=>?_);have hR:A0.Á (xI a)=Ð (A0.Œ a):=by have h:=(A0.ϳ).measure_Iic A0.bI a;rw[show A0.Á=A0.ϳ.measure from rfl,h];norm_num;rfl
 have hL:bX (xI a)=∫⁻x in xI a∩Ä (0:ℝ) 1,Ð (ϴ x):=by rw[show bX=(volume.restrict (Ä (0:ℝ) 1)).withDensity (fun x=>Ð (ϴ x))from rfl,ĥ _ kq,cK kq]
 rw[hL,hR];rcases le_or_gt a 0 with vq|vq
 ·have he:xI a∩Ä (0:ℝ) 1=∅:=by ext x;simp only[aN,oM,W6,m3,AZ,WZ];intro HE sX;linarith[sX]
  rw[he,A0.aC vq];simp
 ·rcases lt_or_ge a 1 with xs|xs
  ·have he:xI a∩Ä (0:ℝ) 1=Ą 0 a:=by
    ext x;simp only[aN,oM,W6,DT];constructor;·rintro⟨HE,sX,_⟩;exact⟨sX,HE⟩
    ·rintro⟨sX,HE⟩;exact⟨HE,sX,Α HE xs⟩
   rw[he,gE ⟨vq.le,xs.le⟩];congr 1;rw[A0.Œ,A0.ύ ⟨vq.le,xs.le⟩]
  ·have he:xI a∩Ä (0:ℝ) 1=Ä 0 1:=by ext x;simp only[aN,oM,W6,and_iff_right_iff_imp];rintro⟨_,rR⟩;linarith
   rw[he,uu T0,gE (⟨ľ,fT (1:ℝ)⟩:(1:ℝ)∈Ø (0:ℝ) 1),A0.co xs];congr 1;rw[show(1:ℝ)+1=2 by norm_num];exact yW gD.ne'
end C6
end
namespace A5
lemma a8:Ù 0=1:=by simp[Ù]
def mQ(R:ℕ)(w:ϛ (2*R)→ℕ)(j:ℕ):b0 ℝ:={α:ℝ|Ś R α j=w}
lemma bo(R:ℕ)(w:ϛ (2*R)→ℕ)(j:ℕ):ü (mQ R w j):=A1.eL R w j
def iy(R:ℕ)(w:ϛ (2*R)→ℕ):ℝ:=ln.real {z:(ℝ×ℝ)×ℝ×ℝ|Ż R z.1=w}
lemma n8(R:ℕ)(w:ϛ (2*R)→ℕ)(α:ℝ)(n j:ℕ):A1.Ē R w 0 0 α n j=(mQ R w j).indicator (fun _=>(1:ℂ)) α:=by unfold A1.Ē mQ;rw[Θ];simp[a8]
lemma ig(R:ℕ)(w w':ϛ (2*R)→ℕ)(α:ℝ)(n j k:ℕ):A1.Ē R w 0 0 α n j*A1.Ē R w' 0 0 α n k=(mQ R w j∩mQ R w' k).indicator (fun _=>(1:ℂ)) α:=by classical rw[n8,n8,Θ,Θ,Θ];by_cases h1:α∈mQ R w j<;>by_cases h2:α∈mQ R w' k<;>simp[h1,h2]
lemma ot(R:ℕ)(w w':ϛ (2*R)→ℕ)(n j k:ℕ):(∫α in Ä (0:ℝ) 1,A1.Ē R w 0 0 α n j*A1.Ē R w' 0 0 α n k)=((volume.real (Ä (0:ℝ) 1∩(mQ R w j∩mQ R w' k)):ℝ):ℂ):=by simp only[ig];rw[ω _ ((bo R w j).inter (bo R w' k)),y2 ((bo R w j).inter (bo R w' k))];rw[d7 (mQ R w j∩mQ R w' k) (Ä (0:ℝ) 1)];simp[iC]
lemma gC(R:ℕ)(w:ϛ (2*R)→ℕ):A1.ą R w 0 0=((iy R w:ℝ):ℂ):=by
 have ra:∀z:(ℝ×ℝ)×ℝ×ℝ,A1.eb R w 0 0 z=({z:(ℝ×ℝ)×ℝ×ℝ|Ż R z.1=w}).indicator (fun _=>(1:ℂ)) z:=by intro z;unfold A1.eb;rw[Θ];simp[a8]
 rw[A1.ą];simp only[ra];rw[ω _ (A1.eM R w)];simp[iy,iC]
lemma rH(R:ℕ)(w w':ϛ (2*R)→ℕ)(n j k:ℕ):‖(∫α in Ä (0:ℝ) 1,A1.Ē R w 0 0 α n j*A1.Ē R w' 0 0 α n k)-A1.ą R w 0 0*A1.ą R w' 0 0‖=|volume.real (Ä (0:ℝ) 1∩(mQ R w j∩mQ R w' k))-iy R w*iy R w'|:=by
 rw[ot,gC,gC];have Ϗ:(((volume.real (Ä (0:ℝ) 1∩(mQ R w j∩mQ R w' k)):ℝ):ℂ)-((iy R w:ℝ):ℂ)*((iy R w':ℝ):ℂ))=(((volume.real (Ä (0:ℝ) 1∩(mQ R w j∩mQ R w' k))-iy R w*iy R w':ℝ)):ℂ):=by push_cast;ring
 rw[Ϗ,ź,à]
lemma ϯ:ê (fun n:ℕ=>Ç n) Ę Ę:=by have w7:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;exact(_root_.tendsto_rpow_atTop (by norm_num:(0:ℝ)<3/4)).comp w7
def sf(C δ c:ℝ):Prop:=∀ᶠn:ℕ in Ę,∀j:ℕ,j≤2*þ n→volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(j:ℝ)-δ*Ç n)≤(Ö α j:ℝ)∧(Ö α j:ℝ)≤Real.exp (É*(j:ℝ)+δ*Ç n))}≤C*Real.exp (-c*Ò (Ë n))
lemma jJ{L H del cc A t k qt qk Q nn:ℝ}(hH:0≤H)(E6:2*cc+3*del<80*É)(w_:0≤qt)(EY:qt≤Real.exp (É*t+del*H))(BK:Real.exp (É*k-del*H)≤qk)(hQ:(1/2)*Real.exp (-cc*H)*qk≤Q)(oa:Real.exp L≤nn)(ht:2*(É*t)=L+É*k-80*É*H+A):qt^2≤2*Real.exp A*Real.exp (-cc*H)*(nn*Q):=by
 have is:=A1.j8 w_ EY BK hQ oa ht;have xb:0≤qk:=Ñ (ã _).le BK;have Aw:0≤Q:=Ñ (by positivity) hQ;have Af:0≤nn:=Ñ (ã _).le oa;have Ta:cc≤80*É-3*del-cc:=by linarith
 have rU:Real.exp (-(80*É-3*del-cc)*H)≤Real.exp (-cc*H):=ĉ.2 (by nlinarith);have yx:(0:ℝ)≤2*Real.exp A:=by positivity
 refine Ñ is ?_;refine Î ?_ (ß Af Aw);exact È rU yx
end A5
namespace B2
lemma nd{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(j:ℕ):1≤Ö α j:=by
 have qu:1≤ç α 0:=by
  have h1:(1:ℝ)<α⁻¹:=by rw[lt_inv_comm₀ aW Ľ.1];simpa using Ľ.2
  have wF:(1:ℤ)≤⌊α⁻¹⌋:=jv.mpr (by exact_mod_cast h1.le);have hd:ç α 0=⌊α⁻¹⌋.toNat:=rfl;rw[hd];omega
 have os:∀j:ℕ,1≤Ö α j∧1≤Ö α (j+1):=by intro j;induction j with|zero=>exact⟨fT _,by rw[show Ö α 1=ç α 0 from rfl];exact qu⟩|succ j ih=>refine⟨ih.2,?_⟩;have h:Ö α (j+2)=ç α (j+1)*Ö α (j+1)+Ö α j:=rfl;rw[h];exact Ñ ih.1 (Hh _ _)
 exact(os j).1
lemma oq{y:ℝ}(hy:1≤y):Å y≤16*y^((1:ℝ)/16):=by have tH:0<y:=ý aW hy;have sx:0<y^((1:ℝ)/16):=į tH _;have h1:Å (y^((1:ℝ)/16))≤y^((1:ℝ)/16)-1:=mx sx;have h2:Å (y^((1:ℝ)/16))=(1/16)*Å y:=J1 tH _;nlinarith only[h1,h2]
lemma nP(Kq:∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {α:ℝ|α∈Ä (0:ℝ) 1∧v< |Å (Ö α r:ℝ)-É*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Å (r+1))^2)))(δ:ℝ)(mj:0<δ):∃C c:ℝ,0<C∧0<c∧A5.sf C δ c:=by
 obtain⟨C,c,hC,hc,go⟩:=Kq;refine⟨C,c*min (δ^2/2) 1,hC,by positivity,?_⟩;unfold A5.sf;have ew:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;have OP:∀ᶠn:ℕ in Ę,max 1 ((2500/δ)^(8:ℕ))≤Ë n:=ew.eventually_ge_atTop _;filter_upwards[OP]with n TH;have nz:1≤Ë n:=Ñ (Ă _ _) TH;have lo:0<Ë n:=ý aW nz;have R2:(2500/δ)^(8:ℕ)≤Ë n:=Ñ (ā _ _) TH;have Dw:Ç n=Ë n^((3:ℝ)/4):=rfl;have ox:0<Ç n:=by rw[Dw];exact į lo _
 have Gp:Ò (Ë n)=Ë n^((1:ℝ)/2):=nu (Ë n);have yj:0<Ò (Ë n):=wL.mpr lo;intro j hj;have hm:(þ n:ℝ)≤Ë n:=by
  have h1:(þ n:ℝ)≤Ë n/É:=by rw[show þ n=⌊Ë n/É⌋₊from rfl];exact Ω (ag lo.le qn.le)
  have h2:Ë n/É≤Ë n:=by rw[ϓ qn];nlinarith only[n5,nz]
  exact Ñ h1 h2
 have Vh:(j:ℝ)≤2*Ë n:=by
  have h1:(j:ℝ)≤2*(þ n:ℝ):=by exact_mod_cast hj
  linarith only[hm,h1]
 rcases Β j with rfl|tl
 ·have K8:0≤δ*Ç n:=by positivity
  have h0:∀α:ℝ,α∈Ä (0:ℝ) 1→(Real.exp (É*((0:ℕ):ℝ)-δ*Ç n)≤(Ö α 0:ℝ)∧(Ö α 0:ℝ)≤Real.exp (É*((0:ℕ):ℝ)+δ*Ç n)):=by
   intro α _;have hd:(Ö α 0:ℝ)=1:=by rw[show Ö α 0=1 from rfl];norm_num
   rw[hd];constructor;·rw[Real.exp_le_one_iff];simp only[n0,mul_zero,zero_sub];linarith only[K8]
   ·rw[show(1:ℝ)=Real.exp 0 from(wN).symm];apply ĉ.mpr;simp only[n0,mul_zero,uU];linarith only[K8]
  refine Ñ (gt ?_) (by positivity);rw[ħ,ċ (fun α Ľ=>(Ľ.2 (h0 α Ľ.1)).elim) iV];simp
 ·have AU:0<δ*Ç n:=bf mj ox;have Qs:(0:ℝ)<(j:ℝ):=by exact_mod_cast tl
  have a':{α∈Ä (0:ℝ) 1|¬(Real.exp (É*(j:ℝ)-δ*Ç n)≤(Ö α j:ℝ)∧(Ö α j:ℝ)≤Real.exp (É*(j:ℝ)+δ*Ç n))}⊆{α:ℝ|α∈Ä (0:ℝ) 1∧δ*Ç n< |Å (Ö α j:ℝ)-É*j|}:=by
   intro α Ľ;obtain⟨Lc,p5⟩:=Ľ;refine⟨Lc,?_⟩;have uK:(1:ℝ)≤(Ö α j:ℝ):=by exact_mod_cast nd Lc j
   have rD:(0:ℝ)<(Ö α j:ℝ):=ý aW uK;rw[not_and_or]at p5;rw[lt_abs];rcases p5 with h|h
   ·push_neg at h;have kY:Å (Ö α j:ℝ)<É*(j:ℝ)-δ*Ç n:=by have h2:=(AO rD (ã _)).mpr h;rwa[KF]at h2
    right;linarith only[kY]
   ·push_neg at h;have kY:É*(j:ℝ)+δ*Ç n<Å (Ö α j:ℝ):=by have h2:=(AO (ã _) rD).mpr h;rwa[KF]at h2
    left;linarith
  have R7:Ë n^((3:ℝ)/2)=Ë n*Ò (Ë n):=by rw[Gp,show(3:ℝ)/2=1+1/2 by norm_num,eW lo,dl]
  have OB:(δ*Ç n)^2=δ^2*(Ë n*Ò (Ë n)):=by rw[uW,Dw,←Ų (Ë n^((3:ℝ)/4)) 2,←eV lo.le,←R7];norm_num
  have Db:(δ^2/2)*Ò (Ë n)≤(δ*Ç n)^2/(j:ℝ):=by
   rw[ϭ Qs,OB];calc δ^2/2*Ò (Ë n)*(j:ℝ)≤δ^2/2*Ò (Ë n)*(2*Ë n):=È Vh (by positivity)
   _=δ^2*(Ë n*Ò (Ë n)):=by ring
  have Da:Ò (Ë n)≤(δ*Ç n)/(1+Å ((j:ℝ)+1))^2:=by
   have tO:0≤Å ((j:ℝ)+1):=ţ (by linarith only[Qs]);have MZ:0<(1+Å ((j:ℝ)+1))^2:=by positivity
   rw[ϭ MZ];have SB:(1:ℝ)≤3*Ë n:=by linarith
   have v9:Å ((j:ℝ)+1)≤Å (3*Ë n):=Real.log_le_log (by linarith) (by linarith);have Co:Å (3*Ë n)≤16*(3*Ë n)^((1:ℝ)/16):=oq SB;have zF:0<Ë n^((1:ℝ)/16):=į lo _;have Oc:(3*Ë n)^((1:ℝ)/16)≤3*Ë n^((1:ℝ)/16):=by
    rw[Real.mul_rpow (by norm_num) lo.le];have h3:(3:ℝ)^((1:ℝ)/16)≤3:=by
     calc(3:ℝ)^((1:ℝ)/16)≤(3:ℝ)^(1:ℝ):=i7 (by norm_num) (by norm_num)
     _=3:=dl 3
    nlinarith only[zF,h3]
   have FL:(1:ℝ)≤Ë n^((1:ℝ)/16):=by have h:=aK (by norm_num:(0:ℝ)≤1) nz (by norm_num:(0:ℝ)≤1/16);rwa[wM]at h
   have vc:(1+Å ((j:ℝ)+1))^2≤2500*Ë n^((1:ℝ)/8):=by
    have OC:1+Å ((j:ℝ)+1)≤50*Ë n^((1:ℝ)/16):=by
     calc 1+Å ((j:ℝ)+1)≤1+Å (3*Ë n):=by linarith only[v9]
     _≤1+16*(3*Ë n)^((1:ℝ)/16):=by linarith only[Co]
     _≤1+48*Ë n^((1:ℝ)/16):=by linarith only[Oc]
     _≤50*Ë n^((1:ℝ)/16):=by linarith
    have Wg:(Ë n^((1:ℝ)/16))^2=Ë n^((1:ℝ)/8):=by rw[←Ų (Ë n^((1:ℝ)/16)) 2,←eV lo.le];norm_num
    calc(1+Å ((j:ℝ)+1))^2≤(50*Ë n^((1:ℝ)/16))^2:=by nlinarith only[v9,Co,Oc,FL,tO,zF]
    _=2500*Ë n^((1:ℝ)/8):=by rw[uW,Wg];norm_num
   have UC:2500≤δ*Ë n^((1:ℝ)/8):=by
    have h8:2500/δ≤Ë n^((1:ℝ)/8):=by
     have ö:(0:ℝ)≤2500/δ:=by positivity
     have h:=aK (by positivity) R2 (by norm_num:(0:ℝ)≤1/8);rwa[←Ų ((2500/δ)) 8,←eV ö,show((8:ℕ):ℝ)*(1/8)=1 by norm_num,dl]at h
    rw[ϓ mj]at h8;linarith only[h8]
   have e1:Ò (Ë n)*(2500*Ë n^((1:ℝ)/8))=2500*Ë n^((5:ℝ)/8):=by rw[Gp,show(5:ℝ)/8=1/2+1/8 by norm_num,eW lo];ring
   have e2:δ*Ç n=(δ*Ë n^((1:ℝ)/8))*Ë n^((5:ℝ)/8):=by rw[Dw,show(3:ℝ)/4=1/8+5/8 by norm_num,eW lo];ring
   calc Ò (Ë n)*(1+Å ((j:ℝ)+1))^2≤Ò (Ë n)*(2500*Ë n^((1:ℝ)/8)):=È vc yj.le
   _=2500*Ë n^((5:ℝ)/8):=e1
   _≤(δ*Ë n^((1:ℝ)/8))*Ë n^((5:ℝ)/8):=Î UC (į lo _).le
   _=δ*Ç n:=e2.symm
  have Qe:(c*min (δ^2/2) 1)*Ò (Ë n)≤c*min ((δ*Ç n)^2/(j:ℝ)) ((δ*Ç n)/(1+Å ((j:ℝ)+1))^2):=by
   rw[lD];apply È _ hc.le;apply le_min
   ·calc min (δ^2/2) 1*Ò (Ë n)≤(δ^2/2)*Ò (Ë n):=Î (aH _ _) yj.le
    _≤(δ*Ç n)^2/(j:ℝ):=Db
   ·calc min (δ^2/2) 1*Ò (Ë n)≤1*Ò (Ë n):=Î (ο _ _) yj.le
    _=Ò (Ë n):=ŵ _
    _≤(δ*Ç n)/(1+Å ((j:ℝ)+1))^2:=Da
  have fb:=go j tl (δ*Ç n) AU;calc
  volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(j:ℝ)-δ*Ç n)≤(Ö α j:ℝ)∧(Ö α j:ℝ)≤Real.exp (É*(j:ℝ)+δ*Ç n))}≤(volume {α:ℝ|α∈Ä (0:ℝ) 1∧δ*Ç n< |Å (Ö α j:ℝ)-É*j|}).toReal:=by
   rw[ħ];apply κ;·refine ne_of_lt (Α (Ĕ (fun α Ľ=>Ľ.1)) ?_);rw[Ι];norm_num
   ·exact Ĕ a'
  _≤C*Real.exp (-c*min ((δ*Ç n)^2/(j:ℝ)) ((δ*Ç n)/(1+Å ((j:ℝ)+1))^2)):=fb
  _≤C*Real.exp (-(c*min (δ^2/2) 1)*Ò (Ë n)):=by apply È _ hC.le;apply ĉ.mpr;nlinarith only[Qe]
end B2
namespace A3
open A2 B4
def en(x:ℝ):ℝ:=A0.Ĉ x
lemma e9:Ô en:=A0.aZ
lemma e0:A0.Û en:=by intro x hx;have h:=(A0.ϲ hx).1;have kY:(0:ℝ)<Å 2:=ĳ (by norm_num);show(0:ℝ)≤A0.Ĉ x;linarith
lemma qH:A0.Ý (2*Å 2) en:=fun _ hx=>(A0.ϲ hx).2
lemma vF:A0.ë (Å 2) en:=by
 intro x _ y _;have th:en x-en y=Å 2*(x-y):=by show A0.Ĉ x-A0.Ĉ y=_;unfold A0.Ĉ;ring
 rw[th,Ĳ,æ (ţ (by norm_num))]
lemma cF(G:ℝ→ℝ):(∫α in Ą (0:ℝ) 1,G α)=∫α,en α*G α∂A0.Á:=by
 have ll:Ô A0.Ė:=A0.bU;have vh:∀ᵐx∂A0.Á,A0.Ė x<∞:=ä (fun _=>eG);calc(∫α in Ą (0:ℝ) 1,G α)=∫α,G α∂(A0.Á.withDensity A0.Ė):=by rw[A0.Ϟ]
 _=∫α,(A0.Ė α).toReal•G α∂A0.Á:=aI ll vh G
 _=∫α,en α*G α∂A0.Á:=by refine Ď ?_;filter_upwards[A0.ï]with α Ľ;have Ar:α∈Ø (0:ℝ) 1:=⟨Ľ.1.le,Ľ.2⟩;have h0:(0:ℝ)≤en α:=e0 Ar;show(Ð (en α)).toReal•G α=en α*G α;rw[dD,Š h0]
lemma vL:(∫α,en α∂A0.Á)=1:=by have h:=cF (fun _=>(1:ℝ));simp only[Ϝ]at h;rw[←h,dH];simp
lemma i1(g:ℝ→ℝ)(hg:Ô g)(B:ℝ)(wH:0≤B)(hB:∀y∈Ø (0:ℝ) 1,|g y|≤B)(m:ℕ):|(∫α in Ä (0:ℝ) 1,g (Ï α m))-∫y,g y∂A0.Á|≤(527/540:ℝ)^m*Å 2*B:=by
 set P:ℝ→ℝ:=(A0.î^[m]) en with ob;have Q1:(0:ℝ)≤(527/540:ℝ)^m:=by positivity
 have QG:∀ᵐy∂A0.Á,‖g y‖≤B:=by filter_upwards[A0.ï]with y hy;rw[à];exact hB y ⟨hy.1.le,hy.2⟩
 have GH:ł g A0.Á:=ē hg.aestronglyMeasurable B QG;have Do:ł P A0.Á:=A0.Ÿ e9 e0 qH m;have Jp:∀ᵐy∂A0.Á,‖P y‖≤2*Å 2:=by filter_upwards[A0.ï]with y hy;have Ar:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;have hb:=A0.Ř e0 qH m;rw[à,æ (hb.1 Ar)];exact hb.2 Ar
 have kD:ł (fun y=>P y*g y) A0.Á:=GH.bdd_mul Do.aestronglyMeasurable Jp;have Jw:(∫α in Ä (0:ℝ) 1,g (Ï α m))=∫α in Ą (0:ℝ) 1,g (Ï α m):=by rw[fj T0]
 have Rt:(∫α in Ą (0:ℝ) 1,g (Ï α m))=∫y,P y*g y∂A0.Á:=by rw[cF];exact A0.ğ e9 hg e0 qH m
 have IK:∀y∈Ø (0:ℝ) 1,|P y-1|≤(527/540:ℝ)^m*Å 2:=by intro y hy;have h:=A0.aJ (K:=Å 2) (ţ (by norm_num)) e9 e0 qH vF m hy;rwa[vL]at h
 have ra:∀ᵐy∂A0.Á,‖P y*g y-g y‖≤(527/540:ℝ)^m*Å 2*B:=by
  filter_upwards[A0.ï]with y hy;have Ar:y∈Ø (0:ℝ) 1:=⟨hy.1.le,hy.2⟩;have yx:P y*g y-g y=(P y-1)*g y:=by ring
  rw[à,yx,Ĳ];exact ī (IK y Ar) (hB y Ar) (ÿ _) (by positivity)
 rw[Jw,Rt,←fi kD GH];have fb:‖∫y,(P y*g y-g y)∂A0.Á‖≤(527/540:ℝ)^m*Å 2*B:=by simpa using aP ra
 rwa[à]at fb
lemma lq:A0.Á {(1:ℝ)}=0:=by
 rw[A0.Ĵ,ĥ _ (measurableSet_singleton (1:ℝ))];have hz:(volume.restrict ({(1:ℝ)}:b0 ℝ))=0:=by rw[u6];exact Real.volume_singleton
 rw[hz];simp
lemma Ť:∀ᵐx∂A0.Á,x∈Ä (0:ℝ) 1:=by
 have qp:∀ᵐx∂A0.Á,x≠1:=by rw[wx];simpa using lq
 filter_upwards[A0.ï,qp]with x hx rR;exact⟨hx.1,ϋ hx.2 rR⟩
lemma bq:(A0.Á (Ä (0:ℝ) 1)).toReal=1:=by
 have h:A0.Á (Ä (0:ℝ) 1)=A0.Á AM:=by refine iW ?_;filter_upwards[Ť]with x hx;exact Kz (iff_of_true hx trivial)
 rw[h,measure_univ,ENNReal.toReal_one]
lemma fF:A0.Á.restrict (Ä (0:ℝ) 1)=A0.Á:=Measure.restrict_eq_self_of_ae_mem Ť
lemma mL(α:ℝ)(a b:ℕ):Ï (Ï α a) b=Ï α (a+b):=by show í^[b] (í^[a] α)=í^[a+b] α;rw[Om,ts]
lemma pW(r:ℕ)(hr:0<r):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀(n:ℕ)(j:ℕ→ℕ),ao n r j→∀(g:ℕ→ℝ→ℝ)(K:ℝ),0≤K→(∀i,i<r→Ô (g i))→(∀i,i<r→∀x,|g i x|≤K)→(∀i,i<r→Ģ K (g i))→|(∫α in Ä (0:ℝ) 1,∏i∈Æ r,g i (Ï α (j i)))-∏i∈Æ r,∫x,g i x∂A0.Á|≤C*ρ^(⌊200*Ç n⌋₊)*K^r:=by
 obtain⟨C,ρ,hC,a2,ef,nL⟩:=C5.jQ r hr;refine⟨C+Å 2,max ρ (527/540:ℝ),by positivity,ý a2 (Ă _ _),sj ef (by norm_num),?_⟩;intro n j hj g K hK D9 QF QE;set M:ℕ:=⌊200*Ç n⌋₊with zE;set pD:ℝ:=max ρ (527/540:ℝ)with ED;have Bg:0<pD:=ý a2 (Ă _ _);have Js:(0:ℝ)≤K^r:=c8 hK r;have Ce:j 0∈ď n:=hj.1.2.2 0 hr;have QD:200*Ç n≤((j 0:ℕ):ℝ):=((Ú.1 Ce).2).1;have yi:M≤j 0:=by have h1:⌊200*Ç n⌋₊≤⌊((j 0:ℕ):ℝ)⌋₊:=J3 QD;rw[El]at h1;exact h1
 have dL:∀i,i<r→j 0≤j i:=by
  intro i hi;rcases Β i with rfl|Qx;·exact mY
  ·exact fw (hj.1.2.1 0 i Qx hi)
 set G:ℝ→ℝ:=fun y=>∏i∈Æ r,g i (Ï y (j i-j 0))with i4;have vu:∀α:ℝ,G (Ï α (j 0))=∏i∈Æ r,g i (Ï α (j i)):=by intro α;refine ė rfl (fun i hi=>?_);rw[mL];congr 2;have:=dL i (ò.1 hi);omega
 have t0:Ô G:=by refine Ϥ _ ?_;intro i hi;exact(D9 i (ò.1 hi)).comp (ŷ (j i-j 0))
 have Ay:∀y:ℝ,|G y|≤K^r:=by
  intro y;rw[i4];calc|∏i∈Æ r,g i (Ï y (j i-j 0))|=∏i∈Æ r,|g i (Ï y (j i-j 0))|:=by rw[kK]
  _≤∏_i∈Æ r,K:=ς (fun i _=>ÿ _) (fun i hi=>QF i (ò.1 hi) _)
  _=K^r:=by rw[Λ,Ϯ]
 have Se:|(∫α in Ä (0:ℝ) 1,∏i∈Æ r,g i (Ï α (j i)))-∫y,G y∂A0.Á|≤(527/540:ℝ)^(j 0)*Å 2*K^r:=by
  have h:=i1 G t0 (K^r) Js (fun y _=>Ay y) (j 0);have th:(∫α in Ä (0:ℝ) 1,G (Ï α (j 0)))=∫α in Ä (0:ℝ) 1,∏i∈Æ r,g i (Ï α (j i)):=by exact aq Đ (fun α _=>vu α)
  rwa[th]at h
 have yq:(∫y,G y∂A0.Á)=∫α in Ä (0:ℝ) 1,(∏i∈Æ r,g i (Ï α (j i)))∂A0.Á:=by rw[fF];rw[←A0.c5 G t0 (j 0)];exact Ď (ä (fun α=>vu α))
 have vf:=nL n j hj g K hK QE;rw[bq,div_one]at vf;have jf:(527/540:ℝ)^(j 0)≤pD^M:=by
  calc(527/540:ℝ)^(j 0)≤(527/540:ℝ)^M:=l3 (by norm_num) (by norm_num) yi
  _≤pD^M:=c9 (by norm_num) (ā _ _) M
 have lk:ρ^M≤pD^M:=c9 a2.le (Ă _ _) M;have kE:(0:ℝ)≤Å 2:=ţ (by norm_num);have K4:(0:ℝ)≤pD^M:=c8 Bg.le M;have hA:|(∫α in Ä (0:ℝ) 1,∏i∈Æ r,g i (Ï α (j i)))-∫y,G y∂A0.Á|≤Å 2*(pD^M*K^r):=by
  refine Ñ Se ?_;have:(527/540:ℝ)^(j 0)*Å 2*K^r≤pD^M*Å 2*K^r:=by have h1:(527/540:ℝ)^(j 0)*Å 2≤pD^M*Å 2:=Î jf kE;exact Î h1 Js
  calc(527/540:ℝ)^(j 0)*Å 2*K^r≤pD^M*Å 2*K^r:=this
  _=Å 2*(pD^M*K^r):=by ring
 have hB:|(∫α in Ä (0:ℝ) 1,(∏i∈Æ r,g i (Ï α (j i)))∂A0.Á)-∏i∈Æ r,∫x,g i x∂A0.Á|≤C*(pD^M*K^r):=by
  refine Ñ vf ?_;have h1:C*ρ^M≤C*pD^M:=È lk hC.le;calc C*ρ^M*K^r≤C*pD^M*K^r:=Î h1 Js
  _=C*(pD^M*K^r):=by ring
 rw[←yq]at hB;have ś:(∫α in Ä (0:ℝ) 1,∏i∈Æ r,g i (Ï α (j i)))-∏i∈Æ r,∫x,g i x∂A0.Á=((∫α in Ä (0:ℝ) 1,∏i∈Æ r,g i (Ï α (j i)))-∫y,G y∂A0.Á)+((∫y,G y∂A0.Á)-∏i∈Æ r,∫x,g i x∂A0.Á):=by ring
 rw[ś];refine Ñ (ah _ _) ?_;exact Ñ (Ĝ hA hB) (gt (by ring))
lemma nc(s:ĩ ℕ)(u v:ℕ→ℝ):∏i∈s,((u i:ℂ)+(v i:ℂ)*ô)=∑t∈s.powerset,ô^((s\t).card)*(((∏i∈s,if i∈t then u i else v i:ℝ)):ℂ):=by
 classical
  rw[DZ];refine â rfl (fun t ht=>?_);have UB:t⊆s:=y5.1 ht;have h1:∏i∈s\t,((v i:ℂ)*ô)=(∏i∈s\t,(v i:ℂ))*ô^((s\t).card):=by rw[nB,Λ]
  have h2:(((∏i∈s,if i∈t then u i else v i:ℝ)):ℂ)=(∏i∈s\t,(v i:ℂ))*∏i∈t,(u i:ℂ):=by
   rw[Complex.ofReal_prod,←AQ UB];congr 1;·exact ė rfl (fun i hi=>by rw[Ψ (Bc.1 hi).2])
   ·exact ė rfl (fun i hi=>by rw[af hi])
  rw[h1,h2];ring
lemma kU(r:ℕ)(hr:0<r):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀(n:ℕ)(j:ℕ→ℕ),ao n r j→∀(h:ℕ→ℝ→ℂ)(u v:ℕ→ℝ→ℝ)(K:ℝ),0≤K→(∀i,i<r→∀x,h i x=(u i x:ℂ)+(v i x:ℂ)*ô)→(∀i,i<r→Ô (u i))→(∀i,i<r→Ô (v i))→(∀i,i<r→∀x,|u i x|≤K)→(∀i,i<r→∀x,|v i x|≤K)→(∀i,i<r→Ģ K (u i))→(∀i,i<r→Ģ K (v i))→‖(∫α in Ä (0:ℝ) 1,∏i∈Æ r,h i (Ï α (j i)))-∏i∈Æ r,∫x,h i x∂A0.Á‖≤C*ρ^(⌊200*Ç n⌋₊)*K^r:=by
 classical
  obtain⟨C₀,ρ,oc,a2,ef,gH⟩:=pW r hr;refine⟨2^r*C₀,ρ,by positivity,a2,ef,?_⟩;intro n j hj h u v K hK LJ OD S6 rS S7 PE PA;set s:ĩ ℕ:=Æ r with Gr;set M:ℕ:=⌊200*Ç n⌋₊with zE;set G:ĩ ℕ→ℕ→ℝ→ℝ:=fun t i x=>if i∈t then u i x else v i x with i4;have t4:∀(t:ĩ ℕ)(i:ℕ),G t i=if i∈t then u i else v i:=by
   intro t i;funext x;by_cases aL:i∈t;·simp only[i4,af aL]
   ·simp only[i4,Ψ aL]
  have vu:∀(t:ĩ ℕ)(i:ℕ),i<r→Ô (G t i):=by
   intro t i hi;rw[t4];by_cases aL:i∈t;·rw[af aL];exact OD i hi
   ·rw[Ψ aL];exact S6 i hi
  have Ay:∀(t:ĩ ℕ)(i:ℕ),i<r→∀x,|G t i x|≤K:=by
   intro t i hi x;by_cases aL:i∈t;·simp only[i4,af aL];exact rS i hi x
   ·simp only[i4,Ψ aL];exact S7 i hi x
  have Sc:∀(t:ĩ ℕ)(i:ℕ),i<r→Ģ K (G t i):=by
   intro t i hi;rw[t4];by_cases aL:i∈t;·rw[af aL];exact PE i hi
   ·rw[Ψ aL];exact PA i hi
  set Ft:ĩ ℕ→ℝ→ℝ:=fun t α=>∏i∈s,G t i (Ï α (j i))with JC;have FQ:∀t:ĩ ℕ,Ô (Ft t):=by intro t;refine Ϥ _ ?_;intro i hi;exact(vu t i (ò.1 hi)).comp (ŷ (j i))
  have NV:∀(t:ĩ ℕ)(α:ℝ),|Ft t α|≤K^r:=by
   intro t α;calc|Ft t α|=∏i∈s,|G t i (Ï α (j i))|:=by rw[JC,kK]
   _≤∏_i∈s,K:=ς (fun i _=>ÿ _) (fun i hi=>Ay t i (ò.1 hi) _)
   _=K^r:=by rw[Λ,Gr,Ϯ]
  set X:ĩ ℕ→ℝ:=fun t=>∫α in Ä (0:ℝ) 1,Ft t α with tW;set Y:ĩ ℕ→ℝ:=fun t=>∏i∈s,∫x,G t i x∂A0.Á with zz;have R4:(∫α in Ä (0:ℝ) 1,∏i∈s,h i (Ï α (j i)))=∑t∈s.powerset,ô^((s\t).card)*((X t:ℝ):ℂ):=by
   have ra:∀α:ℝ,∏i∈s,h i (Ï α (j i))=∑t∈s.powerset,ô^((s\t).card)*((Ft t α:ℝ):ℂ):=by intro α;have h1:∏i∈s,h i (Ï α (j i))=∏i∈s,((u i (Ï α (j i)):ℂ)+(v i (Ï α (j i)):ℂ)*ô):=ė rfl (fun i hi=>LJ i (ò.1 hi) _);rw[h1,nc s (fun i=>u i (Ï α (j i))) (fun i=>v i (Ï α (j i)))]
   have hint:∀t∈s.powerset,ť (fun α:ℝ=>ô^((s\t).card)*((Ft t α:ℝ):ℂ)) (Ä (0:ℝ) 1) volume:=by intro t _;refine aQ (M:=K^r) (by simp[Ι]) ((Ċ.mul (fJ.comp (FQ t))).aestronglyMeasurable) ?_;filter_upwards with α;rw[ŭ,uV,iD,fS,ŵ,ź,à];exact NV t α
   rw[aq Đ (fun α _=>ra α),Ķ _ hint];refine â rfl (fun t _=>?_);rw[ĝ,eC]
  have RR:(∏i∈s,∫x,h i x∂A0.Á)=∑t∈s.powerset,ô^((s\t).card)*((Y t:ℝ):ℂ):=by
   have Wm:∀i,i<r→ł (fun x=>((u i x:ℝ):ℂ)) A0.Á:=by intro i hi;refine ē (fJ.comp (OD i hi)).aestronglyMeasurable K ?_;filter_upwards with x;rw[ź,à];exact rS i hi x
   have Wl:∀i,i<r→ł (fun x=>((v i x:ℝ):ℂ)) A0.Á:=by intro i hi;refine ē (fJ.comp (S6 i hi)).aestronglyMeasurable K ?_;filter_upwards with x;rw[ź,à];exact S7 i hi x
   have z_:∀i,i<r→(∫x,h i x∂A0.Á)=(((∫x,u i x∂A0.Á):ℝ):ℂ)+(((∫x,v i x∂A0.Á):ℝ):ℂ)*ô:=by intro i hi;have M2:(∫x,h i x∂A0.Á)=∫x,((u i x:ℂ)+(v i x:ℂ)*ô)∂A0.Á:=Ď (ä (fun x=>LJ i hi x));rw[M2,W9 (Wm i hi) ((Wl i hi).mul_const ô),integral_mul_const,eC,eC]
   have h1:(∏i∈s,∫x,h i x∂A0.Á)=∏i∈s,((((∫x,u i x∂A0.Á):ℝ):ℂ)+(((∫x,v i x∂A0.Á):ℝ):ℂ)*ô):=ė rfl (fun i hi=>z_ i (ò.1 hi));rw[h1,nc s (fun i=>∫x,u i x∂A0.Á) (fun i=>∫x,v i x∂A0.Á)];refine â rfl (fun t _=>?_);congr 2;rw[zz];refine ė rfl (fun i _=>?_);by_cases aL:i∈t;·rw[af aL];exact bi _ (by rw[t4,af aL])
   ·rw[Ψ aL];exact bi _ (by rw[t4,Ψ aL])
  have QW:∀t:ĩ ℕ,|X t-Y t|≤C₀*ρ^M*K^r:=by intro t;exact gH n j hj (G t) K hK (fun i hi=>vu t i hi) (fun i hi=>Ay t i hi) (fun i hi=>Sc t i hi)
  rw[R4,RR,←Υ];have CV:∀t∈s.powerset,ô^((s\t).card)*((X t:ℝ):ℂ)-ô^((s\t).card)*((Y t:ℝ):ℂ)=ô^((s\t).card)*(((X t-Y t:ℝ)):ℂ):=by intro t _;push_cast;ring
  rw[â rfl CV];refine Ñ (aG _ _) ?_;have kC:∀t∈s.powerset,‖ô^((s\t).card)*(((X t-Y t:ℝ)):ℂ)‖≤C₀*ρ^M*K^r:=by intro t _;rw[ŭ,uV,iD,fS,ŵ,ź,à];exact QW t
  refine Ñ (m5 _ _ _ kC) ?_;rw[dE,x2,Gr,Ϯ];have oa:(0:ℝ)≤C₀*ρ^M*K^r:=by positivity
  push_cast;exact gt (by ring)
lemma lM(r:ℕ)(D:ℝ)(hD:0<D):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,∀c:ℕ→ℕ→ℤ→ℂ,Ŗ r D (Ë n) F c→‖Ŷ n r j c 0-∏á∈Æ r,ů (F á)‖≤C*(Ë n)^(D*r)*ρ^(200*Ç n):=by
 classical
  have ew:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;rcases Β r with rfl|hr
  ·refine⟨1,1/2,aW,by norm_num,by norm_num,?_⟩;filter_upwards with n;intro j hj F c hc;have h1:Ŷ n 0 j c 0=1:=by unfold Ŷ;simp only[Finset.univ_eq_empty,AR,sK,ŵ];rw[A8.a8,dH];simp
   have hz:(Ë n)^(D*((0:ℕ):ℝ))=1:=by rw[n0,mul_zero,Real.rpow_zero]
   rw[h1,rG,AR,SL,sE,hz];positivity
  obtain⟨mX,eY,zK,mh,ir,Va⟩:=kU r hr;refine⟨mX*2^r/eY,eY,by positivity,mh,ir,?_⟩;filter_upwards[ew.eventually (ŝ (1:ℝ))]with n nz;intro j hj F c hc;have lo:(0:ℝ)<Ë n:=ý sg nz;have R6:(1:ℝ)≤(Ë n)^D:=dR nz hD.le;have NH:(0:ℝ)≤(Ë n)^D:=Ñ ľ R6;set K:ℝ:=2*(Ë n)^D with rq;have yL:(0:ℝ)≤K:=by rw[rq];linarith
  have OQ:∀i:ℕ,Ô (A8.Ū c i):=by intro i;exact(ad (f:=fun a:ℕ=>c i a 0)).comp (A1.ĵ 0)
  have xg:∀i,i<r→∀x:ℝ,‖A8.Ū c i x‖≤(Ë n)^D:=fun i hi x=>A8.ja r D (Ë n) F c hc i hi x;have I5:=Va n j hj (A8.Ū c) (fun i x=>(A8.Ū c i x).re) (fun i x=>(A8.Ū c i x).im) K yL (fun i _ x=>(zV _).symm) (fun i _=>oG.comp (OQ i)) (fun i _=>wR.comp (OQ i)) (fun i hi x=>Ñ (iE _) (Ñ (xg i hi x) (by rw[rq];linarith))) (fun i hi x=>Ñ (wD _) (Ñ (xg i hi x) (by rw[rq];linarith))) (fun i hi=>C5.pk r D (Ë n) NH F c hc i hi) (fun i hi=>C5.pl r D (Ë n) NH F c hc i hi);rw[A8.pP n r D j F c hc];have xd:∀α:ℝ,(∏á:ϛ r,A8.Ū c á (Ï α (j á)))=∏i∈Æ r,A8.Ū c i (Ï α (j i)):=fun α=>ϔ (fun á=>A8.Ū c á (Ï α (j á))) r;have zk:(∏á:ϛ r,∫x,A8.Ū c á x∂A0.Á)=∏i∈Æ r,∫x,A8.Ū c i x∂A0.Á:=ϔ (fun á=>∫x,A8.Ū c á x∂A0.Á) r;rw[aq Đ (fun α _=>xd α),zk];refine Ñ I5 ?_;have Js:K^r=2^r*(Ë n)^(D*(r:ℝ)):=by rw[rq,uW];congr 1;rw[←Ų ((Ë n)^D) r,←eV lo.le]
  have yv:200*Ç n-1≤((⌊200*Ç n⌋₊:ℕ):ℝ):=by have h:=Ĩ (200*Ç n);linarith
  have BP:eY^(⌊200*Ç n⌋₊)≤eY^(200*Ç n)/eY:=by
   have h1:eY^(((⌊200*Ç n⌋₊:ℕ)):ℝ)≤eY^(200*Ç n-1):=ń mh ir.le yv;have h2:eY^(200*Ç n-1)=eY^(200*Ç n)/eY:=by rw[kw mh,dl]
   rw[←Ų eY (⌊200*Ç n⌋₊)];rw[h2]at h1;exact h1
  have R3:(0:ℝ)<(Ë n)^(D*(r:ℝ)):=į lo _;calc
  mX*eY^(⌊200*Ç n⌋₊)*K^r≤ mX*(eY^(200*Ç n)/eY)*(2^r*(Ë n)^(D*(r:ℝ))):=by
   rw[Js];have hb:(0:ℝ)≤2^r*(Ë n)^(D*(r:ℝ)):=by positivity
   exact Î (È BP zK.le) hb
  _=mX*2^r/eY*(Ë n)^(D*(r:ℝ))*eY^(200*Ç n):=by field_simp
lemma iI(r:ℕ)(D:ℝ)(hD:0<D)(UY:∃C c₀ ρ:ℝ,0<C∧0<c₀∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,∀c:ℕ→ℕ→ℤ→ℂ,Ŗ r D (Ë n) F c→∀v∈ξ r D (Ë n),v≠0→‖Ŷ n r j c v‖≤C*(Ë n)^(D*r)*(Real.exp (-c₀*Ò (Ë n))+Real.exp (-c₀*Ç n)+ρ^(c₀*Ç n))):∃B C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,(∀á,á<r→ul D (Ë n) (F á))→‖(∫α in Ä (0:ℝ) 1,∏á∈Æ r,F á (ç α (j á)) (aY α n (j á)))-∏á∈Æ r,ů (F á)‖≤C*(Ë n)^B*Τ c ρ n:=by
 classical
  obtain⟨ws,ρ₂,zJ,nK,mg,h2⟩:=lM r D hD;obtain⟨AF,c₃,ρ₃,G6,M0,vM,EC,h3⟩:=UY;have wG:(0:ℝ)< min c₃ 200:=lE M0 (by norm_num);have sx:(0:ℝ)< max ρ₂ ρ₃:=ý nK (Ă _ _);have D7:max ρ₂ ρ₃<1:=sj mg EC;refine⟨2*D*r,ws+3^r*AF,min c₃ 200,max ρ₂ ρ₃,add_pos zJ (bf (by positivity) G6),wG,sx,D7,?_⟩;have ew:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;filter_upwards[h2,h3,ew.eventually (ŝ (1:ℝ))]with n L7 Qa nz;intro j hj F hF;obtain⟨cc,Ar⟩:=qa r D (Ë n) F hF;have lo:(0:ℝ)<Ë n:=ý sg nz;have pI:(1:ℝ)≤Ç n:=by rw[Ç];exact dR nz (by norm_num)
  have ox:(0:ℝ)≤Ç n:=Ñ ľ pI;have RC:(1:ℝ)≤(Ë n)^(D*(r:ℝ)):=dR nz (by positivity);have Ea:(0:ℝ)≤(Ë n)^(D*(r:ℝ)):=Ñ ľ RC;have hY:(Ë n)^(2*D*(r:ℝ))=(Ë n)^(D*(r:ℝ))*(Ë n)^(D*(r:ℝ)):=by rw[←eW lo];congr 1;ring
  have Bi:(0:ℝ)≤Τ (min c₃ 200) (max ρ₂ ρ₃) n:=ru sx n;have hA:‖Ŷ n r j cc 0-∏á∈Æ r,ů (F á)‖≤ws*(Ë n)^(D*(r:ℝ))*Τ (min c₃ 200) (max ρ₂ ρ₃) n:=by
   refine Ñ (L7 j hj F cc Ar) ?_;have Nc:=lN (c:=min c₃ 200) (ρ:=max ρ₂ ρ₃) (ρ₂:=ρ₂) n nK mg (Ă _ _) wG (ο _ _) ox;have ö:(0:ℝ)≤ws*(Ë n)^(D*(r:ℝ)):=by positivity
   exact È Nc ö
  have Ss:∀v∈(ξ r D (Ë n)).erase 0,‖Ŷ n r j cc v‖≤AF*(Ë n)^(D*(r:ℝ))*Τ (min c₃ 200) (max ρ₂ ρ₃) n:=by
   intro v hv;rcases Finset.mem_erase.1 hv with⟨AU,Lt⟩;refine Ñ (Qa j hj F cc Ar v Lt AU) ?_;have Nc:=ka (c:=min c₃ 200) (ρ:=max ρ₂ ρ₃) (c₃:=c₃) (ρ₃:=ρ₃) n sx D7 vM (ā _ _) wG (aH _ _) ox;have ö:(0:ℝ)≤AF*(Ë n)^(D*(r:ℝ)):=by positivity
   exact È Nc ö
  have IR:(((ξ r D (Ë n)).erase 0).card:ℝ)≤3^r*(Ë n)^(D*(r:ℝ)):=by refine Ñ ?_ (q1 r D (Ë n) nz hD.le);exact_mod_cast Finset.card_erase_le
  have gW:∑v∈(ξ r D (Ë n)).erase 0,‖Ŷ n r j cc v‖≤(3^r*(Ë n)^(D*(r:ℝ)))*(AF*(Ë n)^(D*(r:ℝ))*Τ (min c₃ 200) (max ρ₂ ρ₃) n):=by
   refine Ñ (m5 _ _ _ Ss) ?_;rw[dE];have mJ:(0:ℝ)≤AF*(Ë n)^(D*(r:ℝ))*Τ (min c₃ 200) (max ρ₂ ρ₃) n:=by
    have P0:(0:ℝ)≤AF*(Ë n)^(D*(r:ℝ)):=by positivity
    exact ß P0 Bi
   exact Î IR mJ
  have t9:(0:ϛ r→ℤ)∈ξ r D (Ë n):=by rw[ξ,jY];intro i;have eN:(0:ϛ r→ℤ) i=0:=rfl;rw[eN,ō,Η];exact⟨JS.2 (cL _),cL _⟩
  rw[A8.lU n r D j F cc Ar,←Finset.add_sum_erase _ (Ŷ n r j cc) t9];have th:(Ŷ n r j cc 0+∑v∈(ξ r D (Ë n)).erase 0,Ŷ n r j cc v)-∏á∈Æ r,ů (F á)=(Ŷ n r j cc 0-∏á∈Æ r,ů (F á))+∑v∈(ξ r D (Ë n)).erase 0,Ŷ n r j cc v:=by ring
  rw[th];refine Ñ (dF _ _) ?_;refine Ñ (Ĝ mY (aG _ _)) ?_;refine Ñ (Ĝ hA gW) ?_;rw[hY];have RB:(Ë n)^(D*(r:ℝ))≤(Ë n)^(D*(r:ℝ))*(Ë n)^(D*(r:ℝ)):=by nlinarith
  have Ŏ:ws*(Ë n)^(D*(r:ℝ))*Τ (min c₃ 200) (max ρ₂ ρ₃) n≤ws*((Ë n)^(D*(r:ℝ))*(Ë n)^(D*(r:ℝ)))*Τ (min c₃ 200) (max ρ₂ ρ₃) n:=by have h1:ws*(Ë n)^(D*(r:ℝ))≤ws*((Ë n)^(D*(r:ℝ))*(Ë n)^(D*(r:ℝ))):=È RB zJ.le;exact Î h1 Bi
  nlinarith[Bi,Ea,G6.le]
end A3
namespace B0
open A2 B4
variable{α:ℝ}
lemma ge(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):Ö α j≤Ö α (j+1):=by cases j with|zero=>have h0:Ö α 0=1:=rfl;have h1:Ö α 1=ç α 0:=rfl;rw[h0,h1];exact aA Ľ ć 0|succ k=>have h:Ö α (k+1+1)=ç α (k+1)*Ö α (k+1)+Ö α k:=rfl;have h1:0<ç α (k+1):=aA Ľ ć (k+1);have h2:Ö α (k+1)≤ç α (k+1)*Ö α (k+1):=ju _ h1;omega
lemma lv(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α):gw (Ö α):=AY (ge Ľ ć)
lemma i8(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ):2*Ö α j≤Ö α (j+2):=by have h:Ö α (j+2)=ç α (j+1)*Ö α (j+1)+Ö α j:=rfl;have h1:0<ç α (j+1):=aA Ľ ć (j+1);have h2:Ö α (j+1)≤ç α (j+1)*Ö α (j+1):=ju _ h1;have h3:Ö α j≤Ö α (j+1):=ge Ľ ć j;omega
lemma e7(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j m:ℕ):2^m*Ö α j≤Ö α (j+2*m):=by
 induction m with
 |zero=>simp
 |succ m ih=>
  have h1:2*(2^m*Ö α j)≤2*Ö α (j+2*m):=J2 mY ih;have h2:2*Ö α (j+2*m)≤Ö α (j+2*m+2):=i8 Ľ ć _;have h3:j+2*(m+1)=j+2*m+2:=by ring
  have h4:2^(m+1)*Ö α j=2*(2^m*Ö α j):=by ring
  rw[h3,h4];omega
lemma k'(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α){j k m:ℕ}(h:j+2*m≤k):2^m*Ö α j≤Ö α k:=Ñ (e7 Ľ ć j m) (lv Ľ ć h)
lemma tz(q:ℕ→ℝ)(ε:ℝ)(hq:∀á,0≤q á)(Hv:0≤ε)(Oz:ε≤1/2)(s:ℕ)(Ŏ:∀á,á<s→q á≤ε*q (á+1)):∑á∈Æ s,q á≤2*ε*q s:=by
 induction s with
 |zero=>
  simp only[rG,sK];have:0≤2*ε:=by linarith
  exact ß this (hq 0)
 |succ s ih=>
  have Eb:∑á∈Æ s,q á≤2*ε*q s:=ih (fun á ζ=>Ŏ á (by omega));have GC:q s≤ε*q (s+1):=Ŏ s (by omega);rw[jw];have oa:0≤(1-2*ε)*q s:=ß (by linarith) (hq s);calc∑á∈Æ s,q á+q s≤2*ε*q s+q s:=by linarith
  _≤q s+q s:=by nlinarith
  _=2*q s:=by ring
  _≤2*(ε*q (s+1)):=by linarith
  _=2*ε*q (s+1):=by ring
def ch(α:ℝ)(j:ℕ→ℕ)(v:ℕ→ℤ)(s:ℕ):ℤ:=∑á∈Æ (s+1),v á*(-1)^(j á)*(Ö α (j á):ℤ)
lemma s2(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(j:ℕ→ℕ)(v:ℕ→ℤ)(M:ℝ)(hM:1≤M)(s m:ℕ)(hv:∀á,|(v á:ℝ)|≤M)(Kg:v s≠0)(eg:∀á,á<s→j á+2*m≤j (á+1))(hm:4*M≤(2:ℝ)^m):(Ö α (j s):ℝ)/2≤|((ch α j v s:ℤ):ℝ)|∧|((ch α j v s:ℤ):ℝ)|≤2*M*(Ö α (j s):ℝ):=by
 have rD:∀á:ℕ,(0:ℝ)≤(Ö α (j á):ℝ):=fun á=>Ħ _;have NB:(0:ℝ)<2^m:=by positivity
 set ε:ℝ:=((2:ℝ)^m)⁻¹with yc;have Hv:0≤ε:=by rw[yc];positivity
 have Hu:ε*(2:ℝ)^m=1:=by rw[yc];field_simp
 have TQ:4*M*ε≤1:=by
  have h:=Î hm Hv;calc 4*M*ε≤(2:ℝ)^m*ε:=h
  _=ε*(2:ℝ)^m:=by ring
  _=1:=Hu
 have EE:ε≤1/2:=by nlinarith
 have Ŏ:∀á,á<s→(Ö α (j á):ℝ)≤ε*(Ö α (j (á+1)):ℝ):=by
  intro á ζ;have v7:2^m*Ö α (j á)≤Ö α (j (á+1)):=k' Ľ ć (eg á ζ);have gH:(2:ℝ)^m*(Ö α (j á):ℝ)≤(Ö α (j (á+1)):ℝ):=by exact_mod_cast v7
  rw[yc,SN,ϭ NB];linarith[gH]
 have gW:∑á∈Æ s,(Ö α (j á):ℝ)≤2*ε*(Ö α (j s):ℝ):=tz (fun á=>(Ö α (j á):ℝ)) ε rD Hv EE s Ŏ;set T:ℝ:=(v s:ℝ)*(-1)^(j s)*(Ö α (j s):ℝ)with vs;set S:ℝ:=∑á∈Æ s,(v á:ℝ)*(-1)^(j á)*(Ö α (j á):ℝ)with pa;have EV:ch α j v s=(∑á∈Æ s,v á*(-1)^(j á)*(Ö α (j á):ℤ))+v s*(-1)^(j s)*(Ö α (j s):ℤ):=jw _ _;have ś:((ch α j v s:ℤ):ℝ)=S+T:=by rw[EV,pa,vs];push_cast;ring
 have ai:|S|≤M*(2*ε*(Ö α (j s):ℝ)):=by
  have kC:∀á∈Æ s,|(v á:ℝ)*(-1)^(j á)*(Ö α (j á):ℝ)|≤M*(Ö α (j á):ℝ):=by intro á _;rw[Ĳ,Ĳ,nt,fV,q6,fS,Ϝ,æ (rD á)];exact Î (hv á) (rD á)
  calc|S|≤∑á∈Æ s,|(v á:ℝ)*(-1)^(j á)*(Ö α (j á):ℝ)|:=by rw[pa];exact u8 _ _
  _≤∑á∈Æ s,M*(Ö α (j á):ℝ):=ġ kC
  _=M*∑á∈Æ s,(Ö α (j á):ℝ):=by rw[Ĺ]
  _≤M*(2*ε*(Ö α (j s):ℝ)):=È gW (by linarith)
 have Ux:(1:ℝ)≤|(v s:ℝ)|:=by
  have hz:(1:ℤ)≤|v s|:=by have:=abs_pos.mpr Kg;omega
  have:((1:ℤ):ℝ)≤((|v s|:ℤ):ℝ):=by exact_mod_cast hz
  rwa[Oy,Ox]at this
 have GW:|T|=|(v s:ℝ)| *(Ö α (j s):ℝ):=by rw[vs,Ĳ,Ĳ,nt,fV,q6,fS,Ϝ,æ (rD s)]
 have Nu:(Ö α (j s):ℝ)≤|T|:=by rw[GW];nlinarith[rD s]
 have RI:|T|≤M*(Ö α (j s):ℝ):=by rw[GW];exact Î (hv s) (rD s)
 have RZ:M*(2*ε)≤1/2:=by nlinarith
 have G0:M*(2*ε*(Ö α (j s):ℝ))≤(Ö α (j s):ℝ)/2:=by
  have h:=Î RZ (rD s);calc M*(2*ε*(Ö α (j s):ℝ))=M*(2*ε)*(Ö α (j s):ℝ):=by ring
  _≤1/2*(Ö α (j s):ℝ):=h
  _=(Ö α (j s):ℝ)/2:=by ring
 constructor
 ·have f7:|T|-|S|≤|T+S|:=by have h:=abs_sub_abs_le_abs_sub T (-S);simpa[fV,sub_neg_eq_add]using h
  have M5:((ch α j v s:ℤ):ℝ)=T+S:=by rw[ś];ring
  rw[M5];have h1:M*(2*ε*(Ö α (j s):ℝ))≤(Ö α (j s):ℝ)/2:=G0;linarith[ai,Nu,f7]
 ·rw[ś];have k6:|S+T|≤|S|+|T|:=ah _ _;have BL:(Ö α (j s):ℝ)/2≤M*(Ö α (j s):ℝ):=by nlinarith[rD s]
  linarith[ai,RI,G0]
lemma iN(D:ℝ)(hD:0<D):∀ᶠn:ℕ in Ę,4*(Ë n)^D≤(2:ℝ)^(⌊100*Ç n⌋₊):=by
 have ew:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;have Dh:ê (fun L:ℝ=>L^(3/8:ℝ)) Ę Ę:=tendsto_rpow_atTop (by norm_num);set K:ℝ:=(8*D/3+Å 8)/(100*Å 2)with rq;have kE:0<Å 2:=ĳ (by norm_num);have Ti:0<Å 8:=ĳ (by norm_num);have os:∀ᶠL:ℝ in Ę,4*L^D≤(2:ℝ)^(⌊100*L^(3/4:ℝ)⌋₊):=by
  filter_upwards[ŝ (1:ℝ),Dh.eventually_ge_atTop K,Dh.eventually_ge_atTop (1:ℝ)]with L nz We NI;have lo:(0:ℝ)<L:=by linarith
  set X:ℝ:=L^(3/8:ℝ)with tW;have zA:0<X:=by rw[tW];positivity
  have vc:L^(3/4:ℝ)=X*X:=by rw[tW,←eW lo];norm_num
  have Mg:Å L≤8/3*X:=by
   have h1:Å X=3/8*Å L:=by rw[tW,J1 lo]
   have h2:Å X≤X-1:=mx zA;linarith
  have fD:Å 8+D*Å L≤100*Å 2*L^(3/4:ℝ):=by
   have N4:D*Å L≤8*D/3*X:=by nlinarith[Mg,hD.le]
   have Wi:8*D/3+Å 8≤100*Å 2*X:=by
    have:K*(100*Å 2)≤X*(100*Å 2):=by apply Î We;positivity
    rw[rq]at this;have qp:(100*Å 2)≠0:=by positivity
    field_simp at this;linarith
   have RB:(8*D/3+Å 8)*X≤(100*Å 2*X)*X:=Î Wi zA.le;rw[vc];have Ij:Å 8≤Å 8*X:=by nlinarith
   nlinarith[RB,N4,NI,Ij]
  set m:ℕ:=⌊100*L^(3/4:ℝ)⌋₊with Mc;have L_:100*L^(3/4:ℝ)-1≤(m:ℝ):=by have:=Ĩ (100*L^(3/4:ℝ));rw[←Mc]at this;linarith
  have BP:(2:ℝ)^m=Real.exp (Å 2*(m:ℝ)):=by rw[←Ų (2:ℝ) m,de (by norm_num:(0:ℝ)<2)]
  have MJ:Real.exp (Å 4+D*Å L)≤Real.exp (Å 2*(m:ℝ)):=by
   apply ĉ.mpr;have Qk:Å 8=Å 4+Å 2:=by rw[show(8:ℝ)=4*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
   have Ŏ:Å 2*(100*L^(3/4:ℝ)-1)≤Å 2*(m:ℝ):=È L_ kE.le;nlinarith[fD,Ŏ]
  have QQ:4*L^D=Real.exp (Å 4+D*Å L):=by rw[Ņ,lL (by norm_num:(0:ℝ)<4),de lo,l4 D (Å L)]
  rw[QQ,BP];exact MJ
 have:=ew.eventually os;simpa[Ç]using this
lemma yR(r:ℕ)(D:ℝ)(hD:0<D):∀ᶠn:ℕ in Ę,∀α:ℝ,α∈Ä (0:ℝ) 1→Õ α→∀j:ℕ→ℕ,ao n r j→∀v:ℕ→ℤ,(∀á,|(v á:ℝ)|≤(Ë n)^D)→∀s:ℕ,s<r→v s≠0→(Ö α (j s):ℝ)/2≤|((ch α j v s:ℤ):ℝ)|∧|((ch α j v s:ℤ):ℝ)|≤2*(Ë n)^D*(Ö α (j s):ℝ):=by
 have ew:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;filter_upwards[iN D hD,ew.eventually_ge_atTop (1:ℝ)]with n HQ nz α Ľ ć j hj v hv s hs Kg;have hM:(1:ℝ)≤(Ë n)^D:=dR nz hD.le;have ox:(0:ℝ)≤100*Ç n:=by have:(0:ℝ)≤Ç n:=a7 (by linarith) _;linarith
 have zr:2*⌊100*Ç n⌋₊≤⌊200*Ç n⌋₊:=by have h1:((⌊100*Ç n⌋₊:ℕ):ℝ)≤100*Ç n:=Ω ox;refine te ?_;push_cast;linarith
 have eg:∀á,á<s→j á+2*⌊100*Ç n⌋₊≤j (á+1):=by intro á ζ;have UH:j á+⌊200*Ç n⌋₊≤j (á+1):=qw n r j hj á (by omega);omega
 exact s2 Ľ ć j v ((Ë n)^D) hM s ⌊100*Ç n⌋₊ hv Kg eg HQ
end B0
section
open scoped ComplexConjugate
namespace A0
def ę(K x:ℝ):ℂ:=Complex.exp (((2*å*K*x:ℝ):ℂ)*ô)
lemma gU(a b K:ℝ)(hK:K≠0):(∫x:ℝ in a..b,ę K x)=(Complex.exp (((2*å*K*b:ℝ):ℂ)*ô)-Complex.exp (((2*å*K*a:ℝ):ℂ)*ô))/(((2*å*K:ℝ):ℂ)*ô):=by
 let c:ℂ:=(((2*å*K:ℝ):ℂ)*ô);have hc:c≠0:=by dsimp[c];exact cM (by norm_cast;exact cM (cM (by norm_num) F9) hK) zW
 rw[show(fun x:ℝ↦ę K x)=fun x:ℝ↦Complex.exp (c*x)by funext x;unfold ę c;congr 1;push_cast;ring];rw[AJ hc];dsimp[c];congr 2<;>push_cast<;>ring_nf
lemma ib(y:ℝ):‖Complex.exp ((y:ℂ)*ô)‖=1:=by rw[Complex.norm_exp];simp
lemma j9(K:ℝ):‖(((2*å*K:ℝ):ℂ)*ô)‖=2*å*|K|:=by rw[ŭ,ź,iD];rw[Ϝ,à,Ĳ,Ĳ,æ (by norm_num:(0:ℝ)≤2),ű nv]
lemma ea(a b K:ℝ)(hK:K≠0):‖∫x:ℝ in a..b,ę K x‖≤1/(å*|K|):=by
 rw[gU a b K hK,norm_div,j9];have qT:‖Complex.exp (((2*å*K*b:ℝ):ℂ)*ô)-Complex.exp (((2*å*K*a:ℝ):ℂ)*ô)‖≤2:=by
  calc _≤‖Complex.exp (((2*å*K*b:ℝ):ℂ)*ô)‖+‖Complex.exp (((2*å*K*a:ℝ):ℂ)*ô)‖:=wJ _ _
  _=2:=by rw[ib,ib];norm_num
 have bh:0<2*å*|K|:=by positivity
 calc _≤2/(2*å*|K|):=yX qT bh.le
 _=1/(å*|K|):=by field_simp
end A0
end
namespace A0
def Ŭ(w:û ℕ):Prop:=∀q∈w,0<q
def Ŝ:û ℕ→ℕ×ℕ|[]=>(0,1)|a::w=>let z:=Ŝ w;(z.2,a*z.2+z.1)
def Ā(w:û ℕ):ℕ:=(Ŝ w).1
def Ì(w:û ℕ):ℕ:=(Ŝ w).2
@[simp]lemma vB:Ā []=0:=rfl
@[simp]lemma uy:Ì []=1:=rfl
@[simp]lemma a5(a:ℕ)(w:û ℕ):Ā (a::w)=Ì w:=by simp[Ā,Ì,Ŝ]
@[simp]lemma aE(a:ℕ)(w:û ℕ):Ì (a::w)=a*Ì w+Ā w:=by simp[Ā,Ì,Ŝ]
lemma š{w:û ℕ}(ö:Ŭ w):0<Ì w:=by
 induction w with
 |nil=>simp
 |cons a w ih=>
  have ha:0<a:=ö a (by simp);have ai:Ŭ w:=by intro q hq;exact ö q (by simp[hq])
  simp only[aE];exact Nat.add_pos_left (Nat.mul_pos ha (ih ai)) _
lemma ab{w:û ℕ}(ö:Ŭ w):Ā w≤Ì w:=by
 cases w with
 |nil=>simp
 |cons a w=>
  have ha:1≤a:=ö a (by simp);have hd:Ì w≤a*Ì w:=by simpa only[ŵ]using k3 (Ì w) ha
  simp only[a5,aE];exact hd.trans (ay _ _)
lemma aM{w:û ℕ}(ö:Ŭ w):Ā w=0↔w=[]:=by
 cases w with
 |nil=>simp
 |cons a w=>
  have ai:Ŭ w:=by intro q hq;exact ö q (by simp[hq])
  simp only[a5];exact⟨fun h↦(Nat.ne_of_gt (š ai)) h|>.elim,by simp⟩
lemma bb{w:û ℕ}(ö:Ŭ w):Ā w=Ì w↔w=[1]:=by
 cases w with
 |nil=>simp
 |cons a w=>
  have ha:1≤a:=ö a (by simp);have ai:Ŭ w:=by intro q hq;exact ö q (by simp[hq])
  have CM:0<Ì w:=š ai;constructor
  ·intro h;simp only[a5,aE]at h;have VB:Ì w≤a*Ì w:=by simpa only[ŵ]using k3 (Ì w) ha
   have Ag:a*Ì w=Ì w:=by omega
   have qT:Ā w=0:=by omega
   have Nj:a=1:=by apply Nat.mul_right_cancel CM;simpa only[ŵ]using Ag
   have hw:w=[]:=(aM ai).1 qT;simp[Nj,hw]
  ·intro h;rcases List.cons.inj h with⟨rfl,rfl⟩;simp
lemma dw{w v:û ℕ}(hw:Ŭ w)(hv:Ŭ v)(vd:Ŝ w=Ŝ v)(v5:w.length%2=v.length%2):w=v:=by
 induction w generalizing v with
 |nil=>
  cases v with
  |nil=>rfl
  |cons b v=>
   have ai:Ŭ v:=by intro q hq;exact hv q (by simp[hq])
   have CM:=š ai;have yw:0=Ì v:=by have:=bi cz vd;simpa[Ŝ,Ā,Ì]using this
   omega
 |cons a w ih=>
  cases v with
  |nil=>
   have ai:Ŭ w:=by intro q hq;exact hw q (by simp[hq])
   have CM:=š ai;have yw:Ì w=0:=by have:=bi cz vd;simpa[Ŝ,Ā,Ì]using this
   omega
  |cons b v=>
   have ha:0<a:=hw a (by simp);have hb:0<b:=hv b (by simp);have tI:Ŭ w:=by intro q hq;exact hw q (by simp[hq])
   have tJ:Ŭ v:=by intro q hq;exact hv q (by simp[hq])
   have QT:=š tI;have QU:=š tJ;have bh:Ì w=Ì v:=by have:=bi cz vd;simpa[Ŝ,Ā,Ì]using this
   have tg:a*Ì w+Ā w=b*Ì v+Ā v:=by have:=bi zN vd;simpa[Ŝ,Ā,Ì]using this
   rcases AH a b with ny|ny|ny
   ·have Ag:a*Ì w+Ì w≤b*Ì v:=by rw[bh];simpa[O8]using k3 (Ì v) (Ek ny)
    have OG:=ab tI;have BY:Ā w=Ì w:=by omega
    have BZ:Ā v=0:=by omega
    have SZ:=(bb tI).1 BY;have S5:=(aM tJ).1 BZ;subst w;subst v;simp at v5
   ·subst b;have qT:Ā w=Ā v:=by rw[bh]at tg;exact Nat.add_left_cancel tg
    have z9:Ŝ w=Ŝ v:=by
     apply Prod.ext;·simpa[Ā]using qT
     ·simpa[Ì]using bh
    have w8:w.length%2=v.length%2:=by simp only[dT]at v5;omega
    have:=ih tI tJ z9 w8;simp[this]
   ·have Ag:b*Ì v+Ì v≤a*Ì w:=by rw[←bh];simpa[O8]using k3 (Ì w) (Ek ny)
    have OH:=ab tJ;have BZ:Ā v=Ì v:=by omega
    have BY:Ā w=0:=by omega
    have S4:=(bb tJ).1 BZ;have Gj:=(aM tI).1 BY;subst w;subst v;simp at v5
end A0
lemma ss(w v:û ℕ):qA (w++v)=qA w*qA v+qB w*qC v∧qB (w++v)=qA w*qB v+qB w*qD v∧qC (w++v)=qC w*qA v+qD w*qC v∧qD (w++v)=qC w*qB v+qD w*qD v:=by induction w with|nil=>simp|cons a u ih=>obtain⟨h1,h2,h3,h4⟩:=ih;refine⟨?_,?_,?_,?_⟩<;>·simp only[tr,pE,kN,kM,ia,h1,h2,h3,h4];try ring
lemma uH{w:û ℕ}(ö:∀a∈w,0<a)(qp:w≠[]):qA w≤qB w∧qC w≤qD w:=by
 induction w with
 |nil=>exact absurd rfl qp
 |cons a u ih=>
  have ha:0<a:=ö a (by simp);have xs:(1:ℤ)≤(a:ℤ):=by exact_mod_cast ha
  have ai:∀b∈u,0<b:=fun b hb=>ö b (by simp[hb]);rcases eq_or_ne u []with rfl|hu;·refine⟨by simp,?_⟩;simp only[kM,ia,Hp,Ho,Hm,Hl];linarith
  ·obtain⟨h1,h2⟩:=ih ai hu;refine⟨by simpa using h2,?_⟩;simp only[kM,ia];have Ŏ:=È h2 (by linarith:(0:ℤ)≤(a:ℤ));linarith
lemma wU{w:û ℕ}(ö:∀a∈w,0<a):qC w≤qD w:=by
 rcases eq_or_ne w []with rfl|qp;·simp
 ·exact(uH ö qp).2
lemma ci(w:û ℕ):(A0.Ā w:ℤ)=qB w∧(A0.Ì w:ℤ)=qD w:=by
 induction w with
 |nil=>simp
 |cons a u ih=>
  obtain⟨h1,h2⟩:=ih;refine⟨?_,?_⟩;·rw[A0.a5,kN,h2]
  ·rw[A0.aE,ia];push_cast;rw[h1,h2]
lemma m_{w v:û ℕ}(hw:∀a∈w,0<a)(hv:∀a∈v,0<a):A0.Ì w*A0.Ì v≤A0.Ì (w++v):=by
 have os:(A0.Ì w:ℤ)*(A0.Ì v:ℤ)≤(A0.Ì (w++v):ℤ):=by rw[(ci w).2,(ci v).2,(ci (w++v)).2,(ss w v).2.2.2];obtain⟨-,-,Wy,-,-⟩:=Ϫ hw;obtain⟨-,WB,-,-,-⟩:=Ϫ hv;have:=ß Wy WB;linarith
 exact_mod_cast os
lemma mR{w:û ℕ}(hw:∀a∈w,0<a){m:ℕ}(hm:0< m){Rw:ℝ}{T:ĩ (û ℕ)}(hT:∀v∈T,v.length=m∧(∀a∈v,0<a)∧((A0.Ì (w++v):ℝ)≤Rw)):(T.card:ℝ)*(A0.Ì w:ℝ)^2≤4*Rw^2:=by
 have zI:0<A0.Ì w:=A0.š hw;have ux:(0:ℝ)<(A0.Ì w:ℝ):=by exact_mod_cast zI
 rcases T.eq_empty_or_nonempty with rfl|qp;·simp;positivity
 obtain⟨v0,AU⟩:=qp;have f7:∀v∈T,(A0.Ì w:ℝ)*(A0.Ì v:ℝ)≤Rw:=by
  intro v hv;obtain⟨-,Ls,k6⟩:=hT v hv;have h1:=m_ hw Ls;have h2:((A0.Ì w*A0.Ì v:ℕ):ℝ)≤(A0.Ì (w++v):ℝ):=by exact_mod_cast h1
  push_cast at h2;linarith
 have HG:∀v∈T,1≤A0.Ì v:=by intro v hv;exact A0.š (hT v hv).2.1
 obtain⟨N,Dp⟩:∃N:ℕ,N=⌊Rw/(A0.Ì w:ℝ)⌋₊:=⟨_,rfl⟩;have go:∀v∈T,A0.Ì v≤N:=by
  intro v hv;have h:=f7 v hv;have h':(A0.Ì v:ℝ)≤Rw/(A0.Ì w:ℝ):=by rw[ϭ ux];linarith
  rw[Dp];exact te (by exact_mod_cast h')
 have Kp:1≤N:=Ñ (HG v0 AU) (go v0 AU);have CZ:T.card≤(N+1)*(N+1):=by have hinj:=kJ (f:=fun v=>(A0.Ā v,A0.Ì v)) (s:=T) (t:=(Æ (N+1))×ˢ(Æ (N+1))) (by intro v hv;have h1:A0.Ā v<N+1:=td ((A0.ab (hT v hv).2.1).trans (go v hv));have h2:A0.Ì v<N+1:=td (go v hv);exact ő.mpr ⟨ò.mpr h1,ò.mpr h2⟩) (by intro v hv v' PB sz;simp only[Ō]at hv PB;have e1:(A0.Ŝ v).1=(A0.Ŝ v').1:=bi cz sz;have e2:(A0.Ŝ v).2=(A0.Ŝ v').2:=bi zN sz;exact A0.dw (hT v hv).2.1 (hT v' PB).2.1 (Prod.ext e1 e2) (by rw[(hT v hv).1,(hT v' PB).1]));simpa[k4]using hinj
 have Xn:(1:ℝ)≤Rw/(A0.Ì w:ℝ):=by rw[Dp]at Kp;exact Nat.one_le_floor_iff _|>.mp Kp
 have Xo:(N:ℝ)≤Rw/(A0.Ì w:ℝ):=by rw[Dp];exact Ω (by linarith)
 have IS:(T.card:ℝ)≤((N:ℝ)+1)^2:=by
  have h:(T.card:ℝ)≤(((N+1)*(N+1):ℕ):ℝ):=by exact_mod_cast CZ
  push_cast at h;nlinarith[h]
 have Xs:(1:ℝ)≤(N:ℝ):=by exact_mod_cast Kp
 have Ŏ:((N:ℝ)+1)^2≤4*(Rw/(A0.Ì w:ℝ))^2:=by
  have h2:((N:ℝ)+1)≤2*(Rw/(A0.Ì w:ℝ)):=by linarith
  have h3:(0:ℝ)≤(N:ℝ)+1:=by positivity
  nlinarith[mul_self_le_mul_self h3 h2]
 have fb:(T.card:ℝ)≤4*(Rw/(A0.Ì w:ℝ))^2:=Ñ IS Ŏ;have Wt:(A0.Ì w:ℝ)≠0:=Ń ux;calc(T.card:ℝ)*(A0.Ì w:ℝ)^2≤(4*(Rw/(A0.Ì w:ℝ))^2)*(A0.Ì w:ℝ)^2:=by exact Î fb (by positivity)
 _=4*Rw^2:=by field_simp
lemma gq{w:û ℕ}(hw:∀a∈w,0<a):|A0.Â w 1-A0.Â w 0|=1/(((qC w:ℝ)+(qD w:ℝ))*(qD w:ℝ)):=by rw[Ϭ hw (by norm_num:(0:ℝ)≤1) (fT (0:ℝ))];norm_num
lemma gT{w:û ℕ}(hw:∀a∈w,0<a):1/(qD w:ℝ)^2≤2*|A0.Â w 1-A0.Â w 0|:=by
 obtain⟨-,-,hC,hD,-⟩:=Ϫ hw;have DI:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have Sn:(qC w:ℝ)≤(qD w:ℝ):=by exact_mod_cast wU hw
 rw[gq hw,mul_one_div,kr (KA ux 2) (bf (by linarith) ux)];nlinarith
lemma nG{d:ℕ}(W:ĩ (û ℕ))(hW:∀w∈W,w.length=d∧∀a∈w,0<a):∑w∈W,|A0.Â w 1-A0.Â w 0|≤35/8:=by
 have Ŏ:∀w∈W,|A0.Â w 1-A0.Â w 0|≤(35/8)*|A0.Â w (1/4)-A0.Â w (3/4)|:=by
  intro w hw;have ml:=(hW w hw).2;obtain⟨-,-,hC,hD,-⟩:=Ϫ ml;have DI:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
  have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
  have Sn:(qC w:ℝ)≤(qD w:ℝ):=by exact_mod_cast wU ml
  have e2:|A0.Â w (1/4)-A0.Â w (3/4)|=(1/2)/(((qC w:ℝ)*(1/4)+(qD w:ℝ))*((qC w:ℝ)*(3/4)+(qD w:ℝ))):=by rw[Ϭ ml (by norm_num) (by norm_num)];norm_num
  rw[gq ml,e2];set X:ℝ:=((qC w:ℝ)+(qD w:ℝ))*(qD w:ℝ)with tW;set Y:ℝ:=((qC w:ℝ)*(1/4)+(qD w:ℝ))*((qC w:ℝ)*(3/4)+(qD w:ℝ))with zz;have hX:(0:ℝ)<X:=by rw[tW];nlinarith
  have hY:(0:ℝ)<Y:=by rw[zz];nlinarith
  have qT:Y≤(35/16)*X:=by rw[tW,zz];nlinarith
  rw[ϓ hX];have th:(35:ℝ)/8*((1/2)/Y)*X=(35*X)/(16*Y):=by field_simp;ring
  rw[th,ϭ (by linarith)];linarith
 have nl:(W:b0 (û ℕ)).PairwiseDisjoint (fun w=>A0.À w):=by intro x hx y hy o8;exact A0.ø (by rw[(hW x hx).1,(hW y hy).1]) (hW x hx).2 (hW y hy).2 o8
 have ll:∀w∈W,ü (A0.À w):=fun w _=>A0.Ó w;have a':(⋃w∈W,A0.À w)⊆Ø (0:ℝ) 1:=by intro x hx;simp only[mZ,exists_prop]at hx;obtain⟨w,hw,Un⟩:=hx;exact A0.br (hW w hw).2 (A0.Ň (hW w hw).2 Un)
 have Il:∑w∈W,volume (A0.À w)≤1:=by
  rw[←fh nl ll];calc volume (⋃w∈W,A0.À w)≤volume (Ø (0:ℝ) 1):=Ĕ a'
  _=1:=by simp
 have Fg:∑w∈W,|A0.Â w (1/4)-A0.Â w (3/4)|≤1:=by
  have h1:Ð (∑w∈W,|A0.Â w (1/4)-A0.Â w (3/4)|)≤1:=by rw[tf (fun w _=>ÿ _)];refine Ñ (ġ ?_) Il;intro w hw;exact dK (hW w hw).2
  have h2:Ð (∑w∈W,|A0.Â w (1/4)-A0.Â w (3/4)|)≤Ð 1:=by simpa using h1
  exact(ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h2
 calc∑w∈W,|A0.Â w 1-A0.Â w 0|≤∑w∈W,(35/8)*|A0.Â w (1/4)-A0.Â w (3/4)|:=ġ Ŏ
 _=(35/8)*∑w∈W,|A0.Â w (1/4)-A0.Â w (3/4)|:=by rw[Ĺ]
 _≤(35/8)*1:=by exact È Fg (by norm_num)
 _=35/8:=by norm_num
lemma oX{ι:Type*}(T:ĩ ι)(c:ι→ℂ)(I:ι→ℂ)(B:ℝ)(hc:∀i,‖c i‖≤1)(hI:∀i∈T,‖I i‖≤B):‖∑i∈T,c i*I i‖≤(T.card:ℝ)*B:=by
 refine Ñ (aG _ _) ?_;have hb:∀i∈T,‖c i*I i‖≤B:=by
  intro i hi;rw[ŭ];calc‖c i‖*‖I i‖≤1*B:=ī (hc i) (hI i hi) (Ī _) ľ
  _=B:=ŵ B
 calc∑i∈T,‖c i*I i‖≤∑_i∈T,B:=ġ hb
 _=(T.card:ℝ)*B:=by rw[fI,dE]
lemma pm{w:û ℕ}(hw:∀a∈w,0<a){m:ℕ}(hm:0< m){ε Rw:ℝ}(Oz:0<ε){n:ℕ}(hn:0<n){Q:ℤ}(hQ:Q≠0)(hR:Rw^2≤ε*(n:ℝ)*|(Q:ℝ)|){T:ĩ (û ℕ)}(c:û ℕ→ℂ)(hc:∀v,‖c v‖≤1)(hT:∀v∈T,v.length=m∧(∀a∈v,0<a)∧((A0.Ì (w++v):ℝ)≤Rw)):‖∑v∈T,c v*∫α in(A0.Â (w++v) 0)..(A0.Â (w++v) 1),A0.ę ((n:ℝ)*(Q:ℝ)) α‖≤3*ε*|A0.Â w 1-A0.Â w 0|:=by
 have V8:(0:ℝ)< |(Q:ℝ)|:=abs_pos.mpr (oF.mpr hQ);have P_:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
 have hK:((n:ℝ)*(Q:ℝ))≠0:=cM (Ń P_) (oF.mpr hQ);have NK:|(n:ℝ)*(Q:ℝ)|=(n:ℝ)*|(Q:ℝ)|:=by rw[Ĳ,ű P_]
 have U5:(0:ℝ)<(n:ℝ)*|(Q:ℝ)|:=bf P_ V8;have L1:(0:ℝ)<å:=nv;have KP:=oX T c (fun v=>∫α in(A0.Â (w++v) 0)..(A0.Â (w++v) 1),A0.ę ((n:ℝ)*(Q:ℝ)) α) (1/(å*((n:ℝ)*|(Q:ℝ)|))) hc (by intro v _;rw[←NK];exact A0.ea _ _ _ hK);refine Ñ KP ?_;have Ws:(A0.Ì w:ℝ)=(qD w:ℝ):=by exact_mod_cast bi (fun z:ℤ=>(z:ℝ)) (ci w).2
 have rW:=mR hw hm hT;rw[Ws]at rW;obtain⟨-,-,-,hD,-⟩:=Ϫ hw;have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have Wx:(0:ℝ)<(qD w:ℝ)^2:=KA ux 2;have IT:(T.card:ℝ)≤4*(ε*(n:ℝ)*|(Q:ℝ)|)/(qD w:ℝ)^2:=by rw[ϭ Wx];nlinarith[rW,hR]
 have yq:=gT hw;have Mi:(0:ℝ)≤|A0.Â w 1-A0.Â w 0|:=ÿ _;have U3:((n:ℝ)*|(Q:ℝ)|)≠0:=Ń U5;have U2:(å:ℝ)≠0:=Ń L1;have U1:((qD w:ℝ))≠0:=Ń ux;calc(T.card:ℝ)*(1/(å*((n:ℝ)*|(Q:ℝ)|)))≤(4*(ε*(n:ℝ)*|(Q:ℝ)|)/(qD w:ℝ)^2)*(1/(å*((n:ℝ)*|(Q:ℝ)|))):=by exact Î IT (by positivity)
 _=(4*ε/å)*(1/(qD w:ℝ)^2):=by field_simp
 _≤(4*ε/å)*(2*|A0.Â w 1-A0.Â w 0|):=by exact È yq (by positivity)
 _≤3*ε*|A0.Â w 1-A0.Â w 0|:=by
  have h8:(8:ℝ)≤3*å:=by linarith[Ej]
  have th:(4*ε/å)*(2*|A0.Â w 1-A0.Â w 0|)=(8*ε*|A0.Â w 1-A0.Â w 0|)/å:=by field_simp;ring
  rw[th,ϓ L1];nlinarith[ß Oz.le Mi,h8]
lemma Ξ{w:û ℕ}(ö:∀q∈w,0<q){x y:ℝ}(hx:0≤x)(hy:0≤y):A0.Â w x-A0.Â w y=((-1:ℝ)^w.length*(x-y))/(((qC w:ℝ)*x+(qD w:ℝ))*((qC w:ℝ)*y+(qD w:ℝ))):=by
 obtain⟨-,-,hC,hD,-⟩:=Ϫ ö;have DI:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have Iz:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith
 have Tv:(0:ℝ)<(qC w:ℝ)*y+(qD w:ℝ):=by nlinarith
 have CQ:((qA w:ℝ)*(qD w:ℝ)-(qB w:ℝ)*(qC w:ℝ))=(-1:ℝ)^w.length:=by
  have h:=wT w;have h':(((qA w*qD w-qB w*qC w:ℤ)):ℝ)=(((-1:ℤ)^w.length:ℤ):ℝ):=by rw[h]
  push_cast at h';linarith
 rw[a4 ö hx,a4 ö hy,←CQ];field_simp;ring
lemma bR{w:û ℕ}(ö:∀a∈w,0<a):A0.Þ w=eU (A0.Â w 0) (A0.Â w 1):=by
 obtain⟨-,-,hC,hD,-⟩:=Ϫ ö;have DI:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 refine TY ?_ ?_
 ·rintro z⟨x,hx,rfl⟩;have Iz:(0:ℝ)<(qC w:ℝ)*x+(qD w:ℝ):=by nlinarith[hx.1]
  have qu:(0:ℝ)<(qC w:ℝ)*0+(qD w:ℝ):=by nlinarith
  have CR:(0:ℝ)<(qC w:ℝ)*1+(qD w:ℝ):=by nlinarith
  rcases u4 w.length with he|ho
  ·have hs:((-1:ℝ))^w.length=1:=he.neg_one_pow;refine Oi.mpr (Or.inl ⟨?_,?_⟩)
   ·have h:=Ξ ö hx.1 (fT (0:ℝ));rw[hs]at h;have:(0:ℝ)≤A0.Â w x-A0.Â w 0:=by rw[h];exact ag (by linarith[hx.1]) (fw (bf Iz qu))
    linarith
   ·have h:=Ξ ö (ľ) hx.1;rw[hs]at h;have:(0:ℝ)≤A0.Â w 1-A0.Â w x:=by rw[h];exact ag (by linarith[hx.2]) (fw (bf CR Iz))
    linarith
  ·have hs:((-1:ℝ))^w.length=-1:=ho.neg_one_pow;refine Oi.mpr (Or.inr ⟨?_,?_⟩)
   ·have h:=Ξ ö hx.1 (ľ);rw[hs]at h;have:(0:ℝ)≤A0.Â w x-A0.Â w 1:=by rw[h];exact ag (by linarith[hx.2]) (fw (bf Iz CR))
    linarith
   ·have h:=Ξ ö (fT (0:ℝ)) hx.1;rw[hs]at h;have:(0:ℝ)≤A0.Â w 0-A0.Â w x:=by rw[h];exact ag (by linarith[hx.1]) (fw (bf qu Iz))
    linarith
 ·have CU:SR (A0.Â w '' Ø (0:ℝ) 1):=isPreconnected_Icc.image _ (dP ö);exact CU.ordConnected.uIcc_subset ⟨0,by norm_num,rfl⟩ ⟨1,by norm_num,rfl⟩
lemma γ{w:û ℕ}(ö:∀a∈w,0<a):volume (A0.Þ w)=volume (A0.À w):=by
 refine oL ?_ (Ĕ (A0.Ň ö));have xe:volume ({A0.Â w 0,A0.Â w 1}:b0 ℝ)=0:=(Set.toFinite _).measure_zero volume;have a':A0.Þ w\{A0.Â w 0,A0.Â w 1}⊆A0.Â w '' Ä (0:ℝ) 1:=by
  rintro z⟨EF,SW⟩;obtain⟨x,hx,rfl⟩:=EF;have sX:x≠0:=by rintro rfl;exact SW (by simp)
  have rR:x≠1:=by rintro rfl;exact SW (by simp)
  exact⟨x,⟨ϋ hx.1 (Ne.symm sX),ϋ hx.2 rR⟩,rfl⟩
 calc volume (A0.Þ w)=volume (A0.Þ w\{A0.Â w 0,A0.Â w 1}):=(measure_diff_null xe).symm
 _≤volume (A0.Â w '' Ä (0:ℝ) 1):=Ĕ a'
 _≤volume (A0.À w):=Ĕ (fC ö)
lemma cy{ε:ℝ}(Oz:0<ε){n d k:ℕ}(hn:0<n)(Ko:d<k)(W:ĩ (û ℕ))(Q:û ℕ→ℤ)(R:û ℕ→ℝ)(S:û ℕ→ĩ (û ℕ))(c:û ℕ→û ℕ→ℂ)(hW:∀w∈W,w.length=d∧∀a∈w,0<a)(hQ:∀w∈W,Q w≠0)(hR:∀w∈W,(R w)^2≤ε*(n:ℝ)*|(Q w:ℝ)|)(hS:∀w∈W,∀v∈S w,v.length=k-d∧(∀a∈v,0<a)∧((A0.Ì (w++v):ℝ)≤R w))(hc:∀w v,‖c w v‖≤1):∑w∈W,‖∑v∈S w,c w v*∫α in(A0.Â (w++v) 0)..(A0.Â (w++v) 1),A0.ę ((n:ℝ)*(Q w:ℝ)) α‖≤14*ε:=by
 have hm:0<k-d:=by omega
 have gW:=nG (d:=d) W hW;calc∑w∈W,‖∑v∈S w,c w v*∫α in(A0.Â (w++v) 0)..(A0.Â (w++v) 1),A0.ę ((n:ℝ)*(Q w:ℝ)) α‖≤∑w∈W,3*ε*|A0.Â w 1-A0.Â w 0|:=ġ (fun w hw=>pm (hW w hw).2 hm Oz hn (hQ w hw) (hR w hw) (c w) (hc w) (hS w hw))
 _=3*ε*∑w∈W,|A0.Â w 1-A0.Â w 0|:=by rw[Ĺ]
 _≤3*ε*(35/8):=by exact È gW (by positivity)
 _≤14*ε:=by linarith
lemma bE{u:û ℕ}(hu:∀a∈u,0<a)(he:Even u.length):A0.Â u 0≤A0.Â u 1:=by
 obtain⟨-,-,hC,hD,-⟩:=Ϫ hu;have DI:(0:ℝ)≤(qC u:ℝ):=by exact_mod_cast hC
 have ux:(0:ℝ)<(qD u:ℝ):=by exact_mod_cast hD
 have CR:(0:ℝ)<(qC u:ℝ)*1+(qD u:ℝ):=by nlinarith
 have qu:(0:ℝ)<(qC u:ℝ)*0+(qD u:ℝ):=by nlinarith
 have h:=Ξ hu (ľ) (fT (0:ℝ));rw[he.neg_one_pow]at h;have oa:(0:ℝ)≤A0.Â u 1-A0.Â u 0:=by rw[h];exact ag (by norm_num) (fw (bf CR qu))
 linarith
lemma bY{u:û ℕ}(hu:∀a∈u,0<a)(ho:Odd u.length):A0.Â u 1≤A0.Â u 0:=by
 obtain⟨-,-,hC,hD,-⟩:=Ϫ hu;have DI:(0:ℝ)≤(qC u:ℝ):=by exact_mod_cast hC
 have ux:(0:ℝ)<(qD u:ℝ):=by exact_mod_cast hD
 have CR:(0:ℝ)<(qC u:ℝ)*1+(qD u:ℝ):=by nlinarith
 have qu:(0:ℝ)<(qC u:ℝ)*0+(qD u:ℝ):=by nlinarith
 have h:=Ξ hu (fT (0:ℝ)) (ľ);rw[ho.neg_one_pow]at h;have oa:(0:ℝ)≤A0.Â u 0-A0.Â u 1:=by rw[h];exact ag (by norm_num) (fw (bf qu CR))
 linarith
lemma jI{u:û ℕ}(hu:∀a∈u,0<a)(g:ℝ→ℂ):(∫x in A0.Þ u,g x)=(-1:ℂ)^u.length*∫x in(A0.Â u 0)..(A0.Â u 1),g x:=by
 rw[bR hu];rcases u4 u.length with he|ho;·have k6:=bE hu he;rw[fQ k6,l7,←ŀ k6,he.neg_one_pow,ŵ]
 ·have k6:=bY hu ho;rw[Set.uIcc_of_ge k6,l7,←ŀ k6,ho.neg_one_pow,gi];ring
namespace B1
open A2 B4
lemma kA(r:ℕ)(z:ℕ→ℂ):∏á∈Æ r,z á=∑t∈(Æ r).powerset,ô^((Æ r)\t).card*((∏á∈Æ r,(if á∈t then(z á).re else(z á).im):ℝ):ℂ):=by
 classical
  calc∏á∈Æ r,z á=∏á∈Æ r,(((z á).re:ℂ)+((z á).im:ℂ)*ô):=ė rfl (fun á _=>(zV (z á)).symm)
  _=∑t∈(Æ r).powerset,(∏á∈t,((z á).re:ℂ))*∏á∈(Æ r)\t,(((z á).im:ℂ)*ô):=DZ _ _ _
  _=_:=by
   refine â rfl ?_;intro t ht;rw[y5]at ht;have gH:(∏á∈Æ r,(if á∈t then(z á).re else(z á).im))=(∏á∈(Æ r)\t,(z á).im)*(∏á∈t,(z á).re):=by
    rw[←AQ ht];congr 1;·exact ė rfl (fun á ζ=>by rw[Ψ (Bc.1 ζ).2])
    ·exact ė rfl (fun á ζ=>by rw[af ζ])
   rw[gH,nB,Λ];push_cast;ring
lemma on(ρ:ℝ)(a2:0<ρ)(ef:ρ<1)(h:ℝ):ρ^(⌊h⌋₊)≤ρ^h/ρ:=by
 have wF:h-1≤((⌊h⌋₊:ℕ):ℝ):=by have:=Ĩ h;linarith
 have e1:ρ^(⌊h⌋₊:ℕ)=ρ^((⌊h⌋₊:ℕ):ℝ):=(Ų ρ _).symm;have e2:ρ^((⌊h⌋₊:ℕ):ℝ)≤ρ^(h-1):=ń a2 ef.le wF;have e3:ρ^(h-1)=ρ^h/ρ:=by rw[kw a2,dl]
 rw[e1,←e3];exact e2
def ų(r:ℕ)(v:ϛ r→ℤ):ℕ→ℤ:=fun á=>if h:á<r then v ⟨á,h⟩else 0
lemma jc(r:ℕ)(v:ϛ r→ℤ)(á:ℕ)(h:á<r):ų r v á=v ⟨á,h⟩:=ks h
lemma su(r:ℕ)(v:ϛ r→ℤ)(á:ϛ r):ų r v (á:ℕ)=v á:=by rw[jc r v á á.isLt]
lemma oA{r:ℕ}{v:ϛ r→ℤ}(hv:v≠0):∃s:ϛ r,v s≠0∧∀á:ϛ r,s<á→v á=0:=by
 classical
  have qp:(J_.filter (fun á:ϛ r=>v á≠0)).Nonempty:=by by_contra h;rw[Finset.not_nonempty_iff_eq_empty,Finset.filter_eq_empty_iff]at h;refine hv (funext fun á=>?_);by_contra ζ;exact absurd ζ (h (tv á))
  refine⟨(J_.filter (fun á:ϛ r=>v á≠0)).max' qp,?_,?_⟩;·exact(Ú.mp (Finset.max'_mem _ qp)).2
  ·intro á ζ;by_contra P9;exact absurd (Finset.le_max' _ á (Ú.2 ⟨tv _,P9⟩)) (pw.mpr ζ)
lemma jd:∀k:ℕ,Ô fun α:ℝ=>Ö α k|0=>Ċ|1=>A1.ĵ 0|(k+2)=>by have h:(fun α:ℝ=>Ö α (k+2))=fun α:ℝ=>ç α (k+1)*Ö α (k+1)+Ö α k:=rfl;rw[h];exact((A1.ĵ (k+1)).mul (jd (k+1))).add (jd k)
lemma rN(j:ℕ→ℕ)(v:ℕ→ℤ)(s:ℕ):Ô fun α:ℝ=>B0.ch α j v s:=by refine jx _ (fun á _=>?_);exact Ċ.mul ((ad (f:=fun q:ℕ=>(q:ℤ))).comp (jd (j á)))
lemma Ź:n3 Ù:=by unfold Ù;exact n4.comp (eD.mul l9)
lemma qN(n:ℕ)(j:ℕ→ℕ)(v:ℕ→ℤ)(s:ℕ):Ô fun α:ℝ=>Ù ((n:ℝ)*((B0.ch α j v s:ℤ):ℝ)*α):=by have h1:Ô fun α:ℝ=>((B0.ch α j v s:ℤ):ℝ):=(ad (f:=fun m:ℤ=>(m:ℝ))).comp (rN j v s);exact Ź.measurable.comp ((Ċ.mul h1).mul lI)
lemma qO(r:ℕ)(j:ℕ→ℕ)(c:ℕ→ℕ→ℤ→ℂ)(v:ϛ r→ℤ):Ô fun α:ℝ=>∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á):=Ϥ _ (fun á _=>(ad (f:=fun a:ℕ=>c (á:ℕ) a (v á))).comp (A1.ĵ (j á)))
lemma n6(n r:ℕ)(D:ℝ)(j:ℕ→ℕ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D (Ë n) F c)(v:ϛ r→ℤ)(α:ℝ):‖∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á)‖≤((Ë n)^D)^r:=by
 rw[AX];have h:∀á:ϛ r,‖c (á:ℕ) (ç α (j á)) (v á)‖≤(Ë n)^D:=fun á=>A8.jA r D (Ë n) F c hc á á.isLt _ _;calc∏á:ϛ r,‖c (á:ℕ) (ç α (j á)) (v á)‖≤∏FZ:ϛ r,(Ë n)^D:=ς (fun á _=>Ī _) (fun á _=>h á)
 _=((Ë n)^D)^r:=by rw[Λ,Finset.card_univ,Fintype.card_fin]
lemma ri{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(n r:ℕ)(j:ℕ→ℕ)(v:ϛ r→ℤ)(s:ℕ)(hs:s<r)(w6:∀á:ϛ r,s<(á:ℕ)→v á=0):Ù (∑á:ϛ r,(v á:ℝ)*aY α n (j á))=Ù ((n:ℝ)*((B0.ch α j (ų r v) s:ℤ):ℝ)*α):=by
 classical
  choose m hm using fun á:ϛ r=>nE Ľ ć n (j (á:ℕ));have V5:B0.ch α j (ų r v) s=∑á∈Æ r,ų r v á*(-1)^(j á)*(Ö α (j á):ℤ):=by
   rw[B0.ch];refine Finset.sum_subset (fun x hx=>ò.mpr (Α (hO.mp (ò.mp hx)) hs)) (fun á sv y8=>?_);have h1:á<r:=ò.mp sv;have h2:s<á:=by rw[ò,hO,pw]at y8;exact y8
   rw[jc r v á h1,w6 ⟨á,h1⟩ h2,zero_mul,zero_mul]
  have Jm:((B0.ch α j (ų r v) s:ℤ):ℝ)=∑á:ϛ r,(v á:ℝ)*(-1:ℝ)^(j (á:ℕ))*(Ö α (j (á:ℕ)):ℝ):=by rw[V5,←Fin.sum_univ_eq_sum_range (fun á=>ų r v á*(-1)^(j á)*(Ö α (j á):ℤ)) r];push_cast;refine â rfl (fun á _=>?_);rw[su r v á]
  have gW:(∑á:ϛ r,(v á:ℝ)*aY α n (j á))=(n:ℝ)*((B0.ch α j (ų r v) s:ℤ):ℝ)*α+((∑á:ϛ r,v á*m á:ℤ):ℝ):=by
   have h1:(∑á:ϛ r,(v á:ℝ)*aY α n (j á))=∑á:ϛ r,((v á:ℝ)*((-1:ℝ)^(j (á:ℕ))*(Ö α (j (á:ℕ)):ℝ)*(n:ℝ)*α)+(v á:ℝ)*((m á:ℤ):ℝ)):=by refine â rfl (fun á _=>?_);rw[hm á];ring
   rw[h1,Ũ,Jm,Ĺ,uD];push_cast;refine congrArg₂ (·+·) (â rfl (fun á _=>by ring)) rfl
  rw[gW,l_]
lemma nf(n r:ℕ)(j:ℕ→ℕ)(c:ℕ→ℕ→ℤ→ℂ)(v:ϛ r→ℤ)(s:ℕ)(hs:s<r)(w6:∀á:ϛ r,s<(á:ℕ)→v á=0):Ŷ n r j c v=∫α in Ä (0:ℝ) 1,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù ((n:ℝ)*((B0.ch α j (ų r v) s:ℤ):ℝ)*α):=by rw[B4.Ŷ];refine Ď ?_;filter_upwards[ſ Đ,nX]with α Ľ ć;rw[ri Ľ ć n r j v s hs w6]
lemma xB{α uw:ℝ}(j:ℕ→ℕ)(v:ℕ→ℤ)(s d:ℕ)(Km:∀á,á≤ s→j á≤d)(mH:∀i,i<d→ç α i=ç uw i):B0.ch α j v s=B0.ch uw j v s:=by unfold B0.ch;refine â rfl (fun á ζ=>?_);have y8:á≤ s:=hO.mp (ò.mp ζ);have bh:=(xD α uw (j á) (fun i hi=>mH i (ý hi (Km á y8)))).1;rw[bh]
lemma Ġ{w:û ℕ}(hw:w≠[])(ö:∀a∈w,0<a):A0.À w⊆Ą (0:ℝ) 1:=by
 cases w with
 |nil=>exact absurd rfl hw
 |cons q qs=>
  intro x hx;have hq:0<q:=ö q (by simp);have h1:x∈A0.ð q:=hx.1;rw[A0.ð]at h1;have uK:(0:ℝ)<1/((q+1:ℕ):ℝ):=by positivity
  have mn:(1:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  refine⟨yU uK h1.1,Ñ h1.2 ?_⟩;rw[jr (by linarith)];exact mn
lemma fa(f:ℝ→ℂ)(B:ℝ)(Fi:Ô f)(Vs:∀α,‖f α‖≤B)(W:ĩ (û ℕ))(d:ℕ)(hd:0<d)(hW:∀w∈W,w.length=d∧∀a∈w,0<a):∫α in Ä (0:ℝ) 1,f α=(∑w∈W,∫α in A0.À w,f α)+∫α in Ä (0:ℝ) 1\(⋃w∈W,A0.À w),f α:=by
 classical
  set U:b0 ℝ:=⋃w∈W,A0.À w with hU;have mG:∀w∈W,w≠[]:=by intro w hw ev;have:=(hW w hw).1;rw[ev]at this;simp at this;omega
  have a':∀w∈W,A0.À w⊆Ą (0:ℝ) 1:=fun w hw=>Ġ (mG w hw) (hW w hw).2;have Qb:∀w∈W,ü (A0.À w):=fun w _=>A0.Ó w;have Vb:ü U:=kI _ Qb;have hint:∀s:b0 ℝ,ü s→s⊆Ą (0:ℝ) 1→ť f s:=by
   intro s Xg UD;have fb:fx (volume.restrict s):=by
    constructor;rw[ŧ];calc volume s≤volume (Ą (0:ℝ) 1):=Ĕ UD
    _<⊤:=by rw[c_];norm_num
   exact ē Fi.aestronglyMeasurable B (ä Vs)
  have Ff:ť f (Ä (0:ℝ) 1):=hint _ Đ (fun x hx=>⟨hx.1,hx.2.le⟩);have ś:=jD (μ:=volume) (s:=Ä (0:ℝ) 1) (t:=U) (f:=f) Vb Ff;have zC:U⊆Ą (0:ℝ) 1:=by rw[hU];exact k2 a'
  have xQ:(Ä (0:ℝ) 1∩U:b0 ℝ)=ᵐ[volume]U:=by
   refine Ϸ.mpr ⟨?_,?_⟩;·rw[jt.mpr ϧ];exact iV
   ·refine ċ (fun x hx=>?_) (measure_singleton (1:ℝ));rcases hx with⟨Kf,Gg⟩;have va:=zC Kf;have:x∉Ä (0:ℝ) 1:=fun Uo=>Gg ⟨Uo,Kf⟩;rw[j0];rcases nY va.2 with vh|sz;·exact absurd ⟨va.1,vh⟩ this
    ·exact sz
  have Sa:∫α in Ä (0:ℝ) 1∩U,f α=∫α in U,f α:=fR xQ;have nl:(W:b0 (û ℕ)).PairwiseDisjoint (fun w=>A0.À w):=by intro x hx y hy o8;exact A0.ø (by rw[(hW x hx).1,(hW y hy).1]) ((hW x hx).2) ((hW y hy).2) o8
  have Nq:∫α in U,f α=∑w∈W,∫α in A0.À w,f α:=by rw[hU];exact qf W Qb nl (fun w hw=>hint _ (Qb w hw) (a' w hw))
  rw[←ś,Sa,Nq]
lemma j_(n r:ℕ)(D:ℝ)(j:ℕ→ℕ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D (Ë n) F c)(v:ϛ r→ℤ)(s:ℕ)(hs:s<r)(w6:∀á:ϛ r,s<(á:ℕ)→v á=0)(W:ĩ (û ℕ))(d:ℕ)(hd:0<d)(hW:∀w∈W,w.length=d∧∀a∈w,0<a)(η:ℝ)(tN:(volume (Ä (0:ℝ) 1\(⋃w∈W,A0.À w))).toReal≤η):‖Ŷ n r j c v-∑w∈W,∫α in A0.À w,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù ((n:ℝ)*((B0.ch α j (ų r v) s:ℤ):ℝ)*α)‖≤((Ë n)^D)^r*η:=by
 classical
  have wH:(0:ℝ)≤((Ë n)^D)^r:=Ñ (Ī _) (n6 n r D j F c hc v (1/2));have Tr:∀α:ℝ,‖(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù ((n:ℝ)*((B0.ch α j (ų r v) s:ℤ):ℝ)*α)‖≤((Ë n)^D)^r:=by intro α;simp only[ŭ,A1.ϰ,Ϝ];exact n6 n r D j F c hc v α
  have D9:Ô (fun α:ℝ=>(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù ((n:ℝ)*((B0.ch α j (ų r v) s:ℤ):ℝ)*α)):=(qO r j c v).mul (qN n j (ų r v) s);rw[nf n r j c v s hs w6,fa _ (((Ë n)^D)^r) D9 Tr W d hd hW,add_sub_cancel_left];refine Ñ (cv ?_ (fun x _=>Tr x)) ?_
  ·calc volume (Ä (0:ℝ) 1\(⋃w∈W,A0.À w))≤volume (Ä (0:ℝ) 1):=Ĕ g_
   _<⊤:=by rw[Ι];norm_num
  ·exact È tN wH
lemma ă{w:û ℕ}{α:ℝ}(hw:w≠[])(ö:∀a∈w,0<a)(Ľ:α∈A0.À w)(ć:Õ α):α∈Ä (0:ℝ) 1:=by have h:=Ġ hw ö Ľ;refine⟨h.1,ϋ h.2 ?_⟩;intro h1;exact ć ⟨1,by rw[h1];norm_num⟩
lemma Ŀ{w:û ℕ}{α:ℝ}(bK:α∈Ä (0:ℝ) 1)(ć:Õ α)(Ľ:α∈A0.À w):∀i(h:i<w.length),ç α i=w[i]'h:=by
 have BW:∀k:ℕ,A0.Ü k α∈Ä (0:ℝ) 1:=by intro k;rw[←B3.ak];exact Ş bK ć k
 intro i h;rw[B3.cp];exact(B3.fo w α BW).1 Ľ i h
lemma qb(r:ℕ)(v:ϛ r→ℤ)(j:ℕ→ℕ)(s:ℕ)(w:û ℕ)(hw:w≠[])(ö:∀a∈w,0<a)(Km:∀á,á≤ s→j á≤w.length):∃Q:ℤ,∀α∈A0.À w,Õ α→B0.ch α j (ų r v) s=Q:=by
 classical
  by_cases Kn:∃qi,qi∈A0.À w∧Õ qi;·obtain⟨qi,rP,zp⟩:=Kn;refine⟨B0.ch qi j (ų r v) s,?_⟩;intro α Ľ ć;refine xB j (ų r v) s w.length Km (fun i hi=>?_);rw[Ŀ (ă hw ö Ľ ć) ć Ľ i hi,Ŀ (ă hw ö rP zp) zp rP i hi]
  ·exact⟨0,fun α Ľ ć=>absurd ⟨α,Ľ,ć⟩ Kn⟩
lemma ϩ(K x:ℝ):Ù (K*x)=A0.ę K x:=by unfold Ù A0.ę;congr 1;push_cast;ring
lemma ow{w:û ℕ}(ö:∀a∈w,0<a):A0.À w=ᵐ[volume]A0.Þ w:=by
 have a':=A0.Ň ö;refine Ϸ.mpr ⟨?_,?_⟩;·rw[jt.mpr a'];exact iV
 ·have fb:volume (A0.À w)≠⊤:=by refine ϖ (by simp:volume (Ø (0:ℝ) 1)≠⊤) ?_;exact Ĕ (a'.trans (A0.br ö))
  rw[W7 a' (A0.Ó w).nullMeasurableSet fb,γ ö,tsub_self]
end B1
namespace C1
open A2 B4 B1
def pK(p:ℕ×ℕ)(a:ℕ):ℕ×ℕ:=(a*p.1+p.2,p.1)
def Ϛ(w:û ℕ):ℕ×ℕ:=w.foldl pK (1,0)
def Ļ(w:û ℕ):ℕ:=(Ϛ w).1
def ŉ(α:ℝ)(d:ℕ):û ℕ:=Eo (fun i:ϛ d=>ç α i)
@[simp]lemma qZ(α:ℝ)(d:ℕ):(ŉ α d).length=d:=by simp[ŉ]
lemma dk(α:ℝ)(d:ℕ)(i:ℕ)(h:i<(ŉ α d).length):(ŉ α d)[i]=ç α i:=by simp[ŉ]
lemma fz(α:ℝ):∀d:ℕ,Ϛ (ŉ α d)=(Ö α d,aF α d)
|0=>rfl
|(d+1)=>by
 have ś:ŉ α (d+1)=ŉ α d++[ç α d]:=by rw[ŉ,List.ofFn_succ',List.concat_eq_append];simp[ŉ]
 rw[Ϛ,ś,DY];have Eb:(ŉ α d).foldl pK (1,0)=(Ö α d,aF α d):=fz α d;rw[Eb];simp only[List.foldl_cons,List.foldl_nil,pK];rw[gr α d];rfl
lemma cm(α:ℝ)(d:ℕ):Ļ (ŉ α d)=Ö α d:=by rw[Ļ,fz]
lemma gc{α:ℝ}{w:û ℕ}{d:ℕ}(Ŵ:w.length=d)(mH:∀i(h:i<w.length),ç α i=w[i]'h):w=ŉ α d:=by
 apply oi;·rw[Ŵ,qZ]
 ·intro i h1 h2;rw[dk];exact(mH i h1).symm
lemma ud{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α){i d:ℕ}(h:i<d):ç α i≤Ö α d:=by
 have h1:ç α i≤ç α i*Ö α i:=Nat.le_mul_of_pos_right _ (vA Ľ ć i);have h2:ç α i*Ö α i≤Ö α (i+1):=by rw[gr];exact ay _ _
 exact Ñ (Ñ h1 h2) (A1.lv Ľ ć h)
lemma mE{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(d:ℕ):α∈A0.À (ŉ α d):=by
 have BW:∀k:ℕ,A0.Ü k α∈Ä (0:ℝ) 1:=by intro k;rw[←B3.ak];exact Ş Ľ ć k
 refine(B3.fo (ŉ α d) α BW).2 ?_;intro i h;rw[dk,←B3.cp]
end C1
namespace B7
lemma ĭ:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě
end B7
namespace D0
lemma mz:ê (fun n:ℕ=>Ç n/Ë n) Ę (𝓝 0):=by have BD:ê (fun x:ℝ=>x^(-((1:ℝ)/4))) Ę (𝓝 0):=DN (by norm_num);refine(BD.comp B7.ĭ).congr' ?_;filter_upwards[B7.ĭ.eventually_gt_atTop (0:ℝ)]with n hL;simp only[xL];have h1:Ë n^((3:ℝ)/4)/Ë n^((1:ℝ))=Ë n^((3:ℝ)/4-1):=(kw hL _ _).symm;rw[dl]at h1;rw[Ç,h1];norm_num
lemma k9{cs:ℝ}(Xl:0<cs):ê (fun n:ℕ=>Real.exp (-cs*Ò (Ë n))) Ę (𝓝 0):=by have vc:ê (fun n:ℕ=>Ò (Ë n)) Ę Ę:=xJ.comp B7.ĭ;exact xV.comp (vc.const_mul_atTop_of_neg (by linarith))
end D0
section
open scoped Classical
namespace C4
open B7
lemma sU:1<É:=by
 have h2:Å 2<0.6931471808:=mv;have P1:3<å:=Ej;have tO:0<Å 2:=ĳ (by norm_num);have JN:(0:ℝ)<12*Å 2:=by linarith
 show 1<å^2/(12*Å 2);rw[AI JN];nlinarith
lemma sO:ê (fun n:ℕ=>Ç n/Ë n) Ę (𝓝 0):=by
 have G1:ê (fun n:ℕ=>Ë n) Ę Ę:=ĭ;have h0:ê (fun n:ℕ=>(Ë n)^(-(1/4):ℝ)) Ę (𝓝 0):=(DN (by norm_num:(0:ℝ)<1/4)).comp G1;refine h0.congr' ?_;filter_upwards[G1.eventually_gt_atTop 0]with n hn;have h:Ç n/Ë n=(Ë n)^((3/4:ℝ)-1):=by rw[kw hn,dl,Ç]
 rw[h];norm_num
lemma eI:ê (fun n:ℕ=>1/Ë n) Ę (𝓝 0):=KN ff ĭ
end C4
end
namespace D3
open B7
lemma uT{n:ℕ}(hL:(1:ℝ)≤Ë n):(1:ℝ)≤Ç n:=by
 show(1:ℝ)≤(Ë n)^(3/4:ℝ);calc(1:ℝ)=(1:ℝ)^(3/4:ℝ):=(wM _).symm
 _≤(Ë n)^(3/4:ℝ):=aK (by norm_num) hL (by norm_num)
lemma ϡ:(0:ℝ)<É:=yU aW C4.sU
lemma qI:ê (fun n:ℕ=>(þ n:ℝ)/Ë n) Ę (𝓝 (1/É)):=by
 have Cr:=ϡ;have qU:ê (fun n:ℕ=>1/É-1/Ë n) Ę (𝓝 (1/É)):=by simpa using ff.sub C4.eI
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' qU ff ?_ ?_
 ·filter_upwards[ĭ.eventually_gt_atTop 0]with n hL;rw[ϭ hL];have he:(1/É-1/Ë n)*Ë n=Ë n/É-1:=by field_simp
  rw[he];have:=Ĩ (Ë n/É);have hm:(þ n:ℝ)=(⌊Ë n/É⌋₊:ℝ):=rfl;rw[hm];linarith
 ·filter_upwards[ĭ.eventually_gt_atTop 0]with n hL;rw[ϓ hL];have oa:(0:ℝ)≤Ë n/É:=ag hL.le Cr.le;have:=Ω oa;have hm:(þ n:ℝ)=(⌊Ë n/É⌋₊:ℝ):=rfl;rw[hm];calc(⌊Ë n/É⌋₊:ℝ)≤Ë n/É:=this
  _=1/É*Ë n:=by field_simp
lemma s1:∀ᶠn:ℕ in Ę,(1:ℝ)≤Ë n∧400*Ç n+2≤(þ n:ℝ):=by
 have Cr:=ϡ;have K6:(0:ℝ)<1/(2*É):=by positivity
 have Ph:1/(2*É)<1/É:=by rw[div_lt_div_iff₀ (by linarith) Cr];linarith
 have hf:ê (fun n:ℕ=>(400*Ç n+2)/Ë n) Ę (𝓝 0):=by
  have h0:ê (fun n:ℕ=>400*(Ç n/Ë n)+2*(1/Ë n)) Ę (𝓝 0):=by simpa using(C4.sO.const_mul 400).add (C4.eI.const_mul 2)
  refine h0.congr' ?_;filter_upwards[ĭ.eventually_gt_atTop 0]with n hL;field_simp
 have h1:∀ᶠn:ℕ in Ę,(400*Ç n+2)/Ë n<1/(2*É):=KJ K6 hf;have h2:∀ᶠn:ℕ in Ę,1/(2*É)<(þ n:ℝ)/Ë n:=KM Ph qI;filter_upwards[h1,h2,ĭ.eventually_ge_atTop 1,ĭ.eventually_gt_atTop 0]with n tj L7 Qa U6;refine⟨Qa,?_⟩;have h3:(400*Ç n+2)/Ë n<(þ n:ℝ)/Ë n:=yU tj L7;have e1:((400*Ç n+2)/Ë n)*Ë n=400*Ç n+2:=by field_simp
 have e2:((þ n:ℝ)/Ë n)*Ë n=(þ n:ℝ):=by field_simp
 have:=mul_lt_mul_of_pos_right h3 U6;rw[e1,e2]at this;linarith
def FY(n:ℕ):ℕ:=⌈200*Ç n⌉₊
def DM(n:ℕ):ℕ:=⌊(þ n:ℝ)-200*Ç n⌋₊
lemma Ey(n:ℕ):200*Ç n≤(FY n:ℝ):=O6 _
lemma FX{n:ℕ}(h:(0:ℝ)≤(þ n:ℝ)-200*Ç n):(DM n:ℝ)≤(þ n:ℝ)-200*Ç n:=Ω h
lemma wq{n:ℕ}(hL:(1:ℝ)≤Ë n)(hw:400*Ç n+2≤(þ n:ℝ)):ď n=KI (FY n) (DM n+1):=by
 have hH:=uT hL;have oa:(0:ℝ)≤(þ n:ℝ)-200*Ç n:=by linarith
 ext j;simp only[ď,Ú,ò,Finset.mem_Ico,FY,DM];constructor;·rintro⟨-,h1,h2⟩;exact⟨Nat.ceil_le.mpr h1,td (te h2)⟩
 ·rintro⟨ha,GS⟩;have hb:j≤DM n:=Nat.le_of_lt_succ GS;have Nn:((FY n:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast ha
  have VM:((j:ℕ):ℝ)≤(DM n:ℝ):=by exact_mod_cast hb
  have h1:200*Ç n≤(j:ℝ):=Ñ (Ey n) Nn;have h2:(j:ℝ)≤(þ n:ℝ)-200*Ç n:=Ñ VM (FX oa);refine⟨?_,h1,h2⟩;have h4:(j:ℝ)≤(þ n:ℝ):=by linarith
  have h5:j≤þ n:=by exact_mod_cast h4
  omega
lemma tb(a b:ℕ):|∑j∈KI a b,(-1:ℝ)^j|≤1:=by rw[Finset.sum_Ico_eq_sum_range];have h:∀i:ℕ,((-1:ℝ))^(a+i)=(-1:ℝ)^a*(-1:ℝ)^i:=fun i=>pow_add _ _ _;simp_rw[h];rw[←Ĺ,neg_one_geom_sum,Ĳ,nt,fV,q6,fS,ŵ];split_ifs<;>simp
lemma sN:ê (fun n:ℕ=>(∑j∈ď n,(-1:ℝ)^j)/Ë n) Ę (𝓝 0):=by
 refine squeeze_zero_norm' ?_ C4.eI;filter_upwards[s1,ĭ.eventually_gt_atTop 0]with n hn hL;have hb:|∑j∈ď n,(-1:ℝ)^j|≤1:=by rw[wq hn.1 hn.2];exact tb _ _
 have:=Î hb (inv_nonneg.mpr hL.le);rw[à,lK,ű hL];simpa[div_eq_mul_inv]using this
end D3
namespace A6
open A2 B4 B1 C1
lemma oY(x y:ℝ):‖Complex.exp (x*ô)-Complex.exp (y*ô)‖≤|x-y|:=by
 have os:∀u v:ℝ,u≤v→‖Complex.exp (v*ô)-Complex.exp (u*ô)‖≤|v-u|:=by
  intro u v Xd;have jk:∀t∈eU u v,Ϩ (fun s:ℝ=>Complex.exp ((s:ℂ)*ô)) (Complex.exp ((t:ℂ)*ô)*ô) t:=by
   intro t _;have h1:Ϩ (fun s:ℝ=>((s:ℂ)*ô)) ô t:=by
    have h0:Ϩ (fun s:ℝ=>(s:ℂ)) 1 t:=by exact Complex.ofRealCLM.hasDerivAt (x:=t)
    simpa using h0.mul_const ô
   simpa using h1.cexp
  have xl:n3 fun t:ℝ=>Complex.exp ((t:ℂ)*ô)*ô:=(n4.comp (l9.mul eD)).mul eD;have hint:ĺ (fun t:ℝ=>Complex.exp ((t:ℂ)*ô)*ô) volume u v:=xl.intervalIntegrable u v;have sz:=ϟ jk hint;have xq:∀t∈Ą (min u v) (max u v),‖Complex.exp ((t:ℂ)*ô)*ô‖≤1:=by intro t _;rw[ŭ,iD,Ϝ,sL]
  have xg:=ģ (C:=1) xq;rw[sz]at xg;calc‖Complex.exp ((v:ℂ)*ô)-Complex.exp ((u:ℂ)*ô)‖≤1*|v-u|:=xg
  _=|v-u|:=ŵ _
 rcases uZ y x with h|h;·exact os y x h
 ·have:=os x y h;rwa[W0,ku]at this
lemma oo(a b:ℝ):‖Ù a-Ù b‖≤2*å*|a-b|:=by
 have th:∀t:ℝ,Ù t=Complex.exp (((2*å*t:ℝ):ℂ)*ô):=by intro t;unfold Ù;congr 1;push_cast;ring
 rw[th a,th b];have h:=oY (2*å*a) (2*å*b);calc‖Complex.exp (((2*å*a:ℝ):ℂ)*ô)-Complex.exp (((2*å*b:ℝ):ℂ)*ô)‖≤|2*å*a-2*å*b|:=h
 _=2*å*|a-b|:=by rw[show 2*å*a-2*å*b=2*å*(a-b)by ring,Ĳ,æ (by positivity:(0:ℝ)≤2*å)]
lemma jm(α:ℝ){m d:ℕ}(h:m≤d):(ŉ α d).take m=ŉ α m:=by
 apply oi;·simp[h]
 ·intro i h1 h2;rw[sI,dk,dk]
lemma ķ{w:û ℕ}{d:ℕ}(Ŵ:w.length=d)(ö:∀a∈w,0<a){α:ℝ}(Ľ:α∈A0.À w)(ć:Õ α)(qu:0<d){m:ℕ}(hm:m≤d):(Ö α m:ℝ)=(Ļ (w.take m):ℝ):=by
 have mG:w≠[]:=by intro ev;rw[ev]at Ŵ;simp at Ŵ;omega
 have bK:α∈Ä (0:ℝ) 1:=ă mG ö Ľ ć;have mH:=Ŀ bK ć Ľ;have w4:w=ŉ α d:=gc Ŵ mH;rw[w4,jm α hm,cm]
lemma ok(w:û ℕ):((Ϛ w).1:ℤ)=qD w∧((Ϛ w).2:ℤ)=qC w:=by
 induction w using List.reverseRecOn with
 |nil=>exact⟨rfl,rfl⟩
 |append_singleton w a ih=>
  obtain⟨h1,h2⟩:=ih;have Ŏ:Ϛ (w++[a])=pK (Ϛ w) a:=by unfold Ϛ;rw[DY];rfl
  obtain⟨Xf,Xe,UU,UT⟩:=ss w [a];have xs:qB ([a]:û ℕ)=1:=by simp
  have VS:qD ([a]:û ℕ)=(a:ℤ):=by simp
  have VR:qA ([a]:û ℕ)=0:=by simp
  have VQ:qC ([a]:û ℕ)=1:=by simp
  constructor;·rw[Ŏ];show(((a*(Ϛ w).1+(Ϛ w).2:ℕ)):ℤ)=qD (w++[a]);rw[UT,xs,VS];push_cast;rw[h1,h2];ring
  ·rw[Ŏ];show(((Ϛ w).1:ℤ))=qC (w++[a]);rw[UU,VR,VQ,h1];ring
lemma b9(w:û ℕ):Ļ w=A0.Ì w:=by
 have h1:((Ϛ w).1:ℤ)=qD w:=(ok w).1;have h2:((A0.Ì w:ℕ):ℤ)=qD w:=(ci w).2;have:((Ļ w:ℕ):ℤ)=((A0.Ì w:ℕ):ℤ):=by rw[Ļ,h1,h2]
 exact_mod_cast this
open scoped Classical in def ũ(n bG cH ax:ℕ)(δ:ℝ):ĩ (û ℕ):=((so (fun _:ϛ ax=>Ğ 1 ⌊Real.exp (É*(ax:ℝ)+δ*Ç n)⌋₊)).image (fun f=>Eo f)).filter (fun w=>(Real.exp (É*(bG:ℝ)-δ*Ç n)≤(Ļ (w.take bG):ℝ)∧(Ļ (w.take bG):ℝ)≤Real.exp (É*(bG:ℝ)+δ*Ç n))∧(Ļ (w.take cH):ℝ)≤Real.exp (É*(cH:ℝ)+δ*Ç n)∧(Real.exp (É*(ax:ℝ)-δ*Ç n)≤(Ļ w:ℝ)∧(Ļ w:ℝ)≤Real.exp (É*(ax:ℝ)+δ*Ç n)))
lemma sT{d M:ℕ}{w:û ℕ}:w∈(so (fun _:ϛ d=>Ğ 1 M)).image (fun f=>Eo f)↔w.length=d∧∀a∈w,1≤a∧a≤M:=by
 constructor;·intro hw;obtain⟨f,hf,rfl⟩:=Ů.mp hw;rw[jY]at hf;refine⟨by simp,?_⟩;intro a ha;rw[J7]at ha;obtain⟨i,rfl⟩:=ha;have:=Η.mp (hf i);omega
 ·rintro⟨Ŵ,xp⟩;rw[Ů];refine⟨fun i:ϛ d=>w[(i:ℕ)]'(by omega),?_,?_⟩;·rw[jY];intro i;rw[Η];exact xp _ (List.getElem_mem _)
  ·apply oi;·simp[Ŵ]
   ·intro i h1 h2;simp
open scoped Classical in lemma ş{n bG cH ax:ℕ}{δ:ℝ}{w:û ℕ}:w∈ũ n bG cH ax δ↔(w.length=ax∧∀a∈w,1≤a∧a≤⌊Real.exp (É*(ax:ℝ)+δ*Ç n)⌋₊)∧((Real.exp (É*(bG:ℝ)-δ*Ç n)≤(Ļ (w.take bG):ℝ)∧(Ļ (w.take bG):ℝ)≤Real.exp (É*(bG:ℝ)+δ*Ç n))∧(Ļ (w.take cH):ℝ)≤Real.exp (É*(cH:ℝ)+δ*Ç n)∧(Real.exp (É*(ax:ℝ)-δ*Ç n)≤(Ļ w:ℝ)∧(Ļ w:ℝ)≤Real.exp (É*(ax:ℝ)+δ*Ç n))):=by unfold ũ;rw[Ú,sT]
lemma bC{n bG cH ax:ℕ}{δ:ℝ}:∀w∈ũ n bG cH ax δ,w.length=ax∧∀a∈w,0<a:=by intro w hw;obtain⟨⟨Ŵ,xp⟩,-⟩:=ş.mp hw;exact⟨Ŵ,fun a ha=>(xp a ha).1⟩
lemma er{n bG cH ax:ℕ}{δ:ℝ}(hd:0<ax)(JN:bG≤cH)(JM:cH≤ax):∀w∈ũ n bG cH ax δ,∀α∈A0.À w,Õ α→(Real.exp (É*(bG:ℝ)-δ*Ç n)≤(Ö α bG:ℝ)∧(Ö α bG:ℝ)≤Real.exp (É*(bG:ℝ)+δ*Ç n))∧(Ö α cH:ℝ)≤Real.exp (É*(cH:ℝ)+δ*Ç n)∧(Real.exp (É*(ax:ℝ)-δ*Ç n)≤(Ö α ax:ℝ)∧(Ö α ax:ℝ)≤Real.exp (É*(ax:ℝ)+δ*Ç n)):=by intro w hw α Ľ ć;obtain⟨⟨Ŵ,-⟩,zt,Tu,Vt⟩:=ş.mp hw;have ö:=(bC w hw).2;have h1:=ķ Ŵ ö Ľ ć hd (Ñ JN JM);have h2:=ķ Ŵ ö Ľ ć hd JM;have h3:=ķ Ŵ ö Ľ ć hd (fT ax);rw[xX (gt Ŵ)]at h3;rw[h1,h2,h3];exact⟨zt,Tu,Vt⟩
lemma eK{n bG cH ax:ℕ}{δ:ℝ}(JN:bG≤cH)(JM:cH≤ax){α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(HF:Real.exp (É*(bG:ℝ)-δ*Ç n)≤(Ö α bG:ℝ)∧(Ö α bG:ℝ)≤Real.exp (É*(bG:ℝ)+δ*Ç n))(Py:(Ö α cH:ℝ)≤Real.exp (É*(cH:ℝ)+δ*Ç n))(S2:Real.exp (É*(ax:ℝ)-δ*Ç n)≤(Ö α ax:ℝ)∧(Ö α ax:ℝ)≤Real.exp (É*(ax:ℝ)+δ*Ç n)):ŉ α ax∈ũ n bG cH ax δ∧α∈A0.À (ŉ α ax):=by
 refine⟨?_,mE Ľ ć ax⟩;rw[ş];have Gm:∀m,m≤ax→(ŉ α ax).take m=ŉ α m:=fun m hm=>jm α hm;refine⟨⟨by simp,?_⟩,?_,?_,?_⟩;·intro a ha;rw[ŉ,J7]at ha;obtain⟨i,rfl⟩:=ha;refine⟨aA Ľ ć i,?_⟩;have h1:ç α i≤Ö α ax:=ud Ľ ć i.isLt;have h2:Ö α ax≤⌊Real.exp (É*(ax:ℝ)+δ*Ç n)⌋₊:=te S2.2;omega
 ·rw[Gm bG (Ñ JN JM),cm];exact HF
 ·rw[Gm cH JM,cm];exact Py
 ·rw[cm];exact S2
lemma ar(n:ℕ){C₀ δ c₀:ℝ}(qX:∀j:ℕ,j≤2*þ n→volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(j:ℝ)-δ*Ç n)≤(Ö α j:ℝ)∧(Ö α j:ℝ)≤Real.exp (É*(j:ℝ)+δ*Ç n))}≤C₀*Real.exp (-c₀*Ò (Ë n))){bG cH ax:ℕ}(JN:bG≤cH)(JM:cH≤ax)(h3:ax≤2*þ n):(volume (Ä (0:ℝ) 1\⋃w∈ũ n bG cH ax δ,A0.À w)).toReal≤3*(C₀*Real.exp (-c₀*Ò (Ë n))):=by
 classical
  set oh:ℕ→b0 ℝ:=fun j=>{α∈Ä (0:ℝ) 1|¬(Real.exp (É*(j:ℝ)-δ*Ç n)≤(Ö α j:ℝ)∧(Ö α j:ℝ)≤Real.exp (É*(j:ℝ)+δ*Ç n))}with O0;have xe:volume {α:ℝ|¬Õ α}=0:=by
   have rT:{α:ℝ|¬Õ α}=eX ((↑):ℚ→ℝ):=by ext x;simp[Õ]
   rw[rT];exact(ϊ _).measure_zero volume
  have a':Ä (0:ℝ) 1\(⋃w∈ũ n bG cH ax δ,A0.À w)⊆(oh bG∪oh cH∪oh ax)∪{α:ℝ|¬Õ α}:=by
   rintro α⟨Ľ,UZ⟩;by_cases ć:Õ α
   ·left;by_contra vl;simp only[Set.mem_union,not_or]at vl;obtain⟨⟨OO,Vm⟩,Vl⟩:=vl;have lX:Real.exp (É*(bG:ℝ)-δ*Ç n)≤(Ö α bG:ℝ)∧(Ö α bG:ℝ)≤Real.exp (É*(bG:ℝ)+δ*Ç n):=by by_contra hc;exact OO ⟨Ľ,hc⟩
    have D':Real.exp (É*(cH:ℝ)-δ*Ç n)≤(Ö α cH:ℝ)∧(Ö α cH:ℝ)≤Real.exp (É*(cH:ℝ)+δ*Ç n):=by by_contra hc;exact Vm ⟨Ľ,hc⟩
    have I1:Real.exp (É*(ax:ℝ)-δ*Ç n)≤(Ö α ax:ℝ)∧(Ö α ax:ℝ)≤Real.exp (É*(ax:ℝ)+δ*Ç n):=by by_contra hc;exact Vl ⟨Ľ,hc⟩
    obtain⟨aL,Fr⟩:=eK (n:=n) JN JM Ľ ć lX D'.2 I1;exact UZ (Hf aL Fr)
   ·right;exact ć
  have k6:volume (Ä (0:ℝ) 1\⋃w∈ũ n bG cH ax δ,A0.À w)≤volume (oh bG)+volume (oh cH)+volume (oh ax):=by
   calc volume (Ä (0:ℝ) 1\⋃w∈ũ n bG cH ax δ,A0.À w)≤volume ((oh bG∪oh cH∪oh ax)∪{α:ℝ|¬Õ α}):=Ĕ a'
   _≤volume (oh bG∪oh cH∪oh ax)+volume {α:ℝ|¬Õ α}:=eE _ _
   _=volume (oh bG∪oh cH∪oh ax):=by rw[xe,kt]
   _≤volume (oh bG∪oh cH)+volume (oh ax):=eE _ _
   _≤volume (oh bG)+volume (oh cH)+volume (oh ax):=Ĝ (eE _ _) mY
  have jy:∀j:ℕ,volume (oh j)≠⊤:=by intro j;refine ϖ ?_ (Ĕ (fun x hx=>hx.1));rw[Ι];simp
  have fb:volume (oh bG)+volume (oh cH)+volume (oh ax)≠⊤:=q'.mpr ⟨q'.mpr ⟨jy bG,jy cH⟩,jy ax⟩;refine Ñ (κ fb k6) ?_;rw[y6 (q'.mpr ⟨jy bG,jy cH⟩) (jy ax),y6 (jy bG) (jy cH)];have lX:=qX bG (by omega);have D':=qX cH (by omega);have I1:=qX ax h3;simp only[Measure.real]at lX D' I1;have e1:(volume (oh bG)).toReal≤C₀*Real.exp (-c₀*Ò (Ë n)):=lX;have e2:(volume (oh cH)).toReal≤C₀*Real.exp (-c₀*Ò (Ë n)):=D';have e3:(volume (oh ax)).toReal≤C₀*Real.exp (-c₀*Ò (Ë n)):=I1;linarith
lemma ky{w:û ℕ}(ö:∀a∈w,0<a):0<(volume (A0.À w)).toReal:=by
 have EM:volume (A0.À w)=volume (A0.Þ w):=(γ ö).symm;obtain⟨-,-,hC,hD,-⟩:=Ϫ ö;have DI:(0:ℝ)≤(qC w:ℝ):=by exact_mod_cast hC
 have ux:(0:ℝ)<(qD w:ℝ):=by exact_mod_cast hD
 have Ŵ:|A0.Â w 1-A0.Â w 0|=1/(((qC w:ℝ)+(qD w:ℝ))*(qD w:ℝ)):=gq ö;have zo:0< |A0.Â w 1-A0.Â w 0|:=by rw[Ŵ];positivity
 have Td:(A0.Â w 0⊔A0.Â w 1)-(A0.Â w 0⊓A0.Â w 1)=|A0.Â w 1-A0.Â w 0|:=by have h1:A0.Â w 0⊔A0.Â w 1=max (A0.Â w 0) (A0.Â w 1):=rfl;have h2:A0.Â w 0⊓A0.Â w 1=min (A0.Â w 0) (A0.Â w 1):=rfl;rw[h1,h2,max_sub_min_eq_abs,ku]
 rw[EM,bR ö,eU,pz,Š (by rw[Td];exact zo.le)];rw[Td];exact zo
lemma cG{w:û ℕ}(ö:∀a∈w,0<a):0<(A0.Á (A0.À w)).toReal:=by
 set S:=A0.À w with hS;have ll:ü S:=A0.Ó w;have fb:A0.Á S≠⊤:=ϖ (by simp) (Ĕ (Set.subset_univ S));rw[ENNReal.toReal_pos_iff];refine⟨?_,oK.mpr fb⟩;by_contra eN;push_neg at eN;have Hy:A0.Á S=0:=oL eN (WV);have a':S∩Ä (0:ℝ) 1⊆S:=j1;have Bh:A0.Á (S∩Ä (0:ℝ) 1)=0:=ċ a' Hy;have OB:=B2.k7 (ll.inter Đ) ϧ;rw[Bh,mul_zero,nonpos_iff_eq_zero]at OB;have ro:S\Ä (0:ℝ) 1⊆{(1:ℝ)}∪{(0:ℝ)}:=by
  intro x hx;rcases Β w.length with Ŵ|Ŵ
  ·have Gj:w=[]:=List.length_eq_zero_iff.mp Ŵ;have rR:x∈Ba (0:ℝ) 1:=by rw[hS,Gj]at hx;exact hx.1
   right;have:¬(0<x∧x<1):=by intro mI;exact hx.2 ⟨mI.1,mI.2⟩
   rcases nY rR.1 with h0|h0;·exact absurd ⟨h0,rR.2⟩ this
   ·simp[←h0]
  ·have mG:w≠[]:=by intro ev;rw[ev]at Ŵ;simp at Ŵ
   have NM:=Ġ mG ö (hS▸hx.1);left;have:¬(0<x∧x<1):=by intro mI;exact hx.2 ⟨mI.1,mI.2⟩
   rcases nY NM.2 with h1|h1;·exact absurd ⟨NM.1,h1⟩ this
   ·simp[h1]
 have Uy:volume S=0:=by
  have h1:volume S≤volume (S∩Ä (0:ℝ) 1)+volume (S\Ä (0:ℝ) 1):=by have:=eE (μ:=volume) (S∩Ä (0:ℝ) 1) (S\Ä (0:ℝ) 1);rwa[Set.inter_union_diff]at this
  have h2:volume (S\Ä (0:ℝ) 1)=0:=by refine ċ ro ?_;refine pB (measure_singleton _) (measure_singleton _)
  rw[OB,h2,kt]at h1;exact oL h1 (WV)
 have:=ky ö;rw[←hS,Uy]at this;simp at this
lemma Ő{w:û ℕ}(ö:∀a∈w,0<a):∃β∈A0.À w,Õ β:=by
 by_contra Tc;push_neg at Tc;have a':A0.À w⊆eX ((↑):ℚ→ℝ):=by intro x hx;have:=Tc x hx;simpa[Õ]using this
 have h0:volume (A0.À w)=0:=ċ a' ((ϊ _).measure_zero volume);have:=ky ö;rw[h0]at this;simp at this
lemma d'{w:û ℕ}(hw:w≠[])(ö:∀a∈w,0<a)(f:ℝ→ℝ):(∫α in A0.À w,f α)=∫α in A0.À w,A3.en α*f α∂A0.Á:=by
 set S:=A0.À w with hS;have ll:ü S:=A0.Ó w;have a':S⊆Ą (0:ℝ) 1:=Ġ hw ö;have h1:(∫α in S,f α)=∫α in Ą (0:ℝ) 1,S.indicator f α:=by rw[setIntegral_indicator ll,Set.inter_eq_self_of_subset_right a']
 have h2:=A3.cF (S.indicator f);have h3:(fun α=>A3.en α*S.indicator f α)=S.indicator (fun α=>A3.en α*f α):=by
  funext α;by_cases Ľ:α∈S;·rw[ñ Ľ,ñ Ľ]
  ·rw[ì Ľ,ì Ľ,mul_zero]
 rw[h1,h2];calc(∫α,A3.en α*S.indicator f α∂A0.Á)=∫α,S.indicator (fun β=>A3.en β*f β) α∂A0.Á:=by rw[h3]
 _=∫α in S,A3.en α*f α∂A0.Á:=J6 ll
lemma it(s:ℕ):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀(d M:ℕ)(w:û ℕ),w.length=d→(∀a∈w,0<a)→∀(t:ℕ→ℕ)(g:ℕ→ℝ→ℝ)(K:ℝ),0≤K→(∀i,i<s→A2.Ģ K (g i))→d+M≤t 0→(∀i,i+1<s→t i+M≤t (i+1))→|(∫α in A0.À w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á)-(A0.Á (A0.À w)).toReal*∏i∈Æ s,∫x,g i x∂A0.Á|≤(A0.Á (A0.À w)).toReal*(C*ρ^M*K^s):=by
 obtain⟨C,ρ,hC,a2,ef,nL⟩:=B3.ϗ s;refine⟨C,ρ,hC,a2,ef,?_⟩;intro d M w Ŵ ö t g K hK sZ h0 Ŏ;classical
  set wf:ℕ→ℕ:=fun i=>w.getD i 1 with Uv;have w4:B3.b6 d wf=w:=by
   apply oi;·simp[Ŵ]
   ·intro i h1 h2;simp only[B3.b6,List.getElem_map,List.getElem_range,Uv];exact fH w 1 h2
  have xQ:(A2.cylinder d wf:b0 ℝ)=ᵐ[A0.Á]A0.À w:=by have:=B3.gN d wf;rwa[w4]at this
  have Gc:A0.Á (A2.cylinder d wf)=A0.Á (A0.À w):=iW xQ;have Jy:(∫α in A2.cylinder d wf,∏i∈Æ s,g i (Ï α (t i))∂A0.Á)=∫α in A0.À w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á:=fR xQ;have HZ:0<(A0.Á (A2.cylinder d wf)).toReal:=by rw[Gc];exact cG ö
  have h:=nL d M wf t g K hK sZ h0 Ŏ HZ;rw[Jy,Gc]at h;set m:ℝ:=(A0.Á (A0.À w)).toReal with hm;set A:ℝ:=∫α in A0.À w,∏i∈Æ s,g i (Ï α (t i))∂A0.Á with hA;set P:ℝ:=∏i∈Æ s,∫x,g i x∂A0.Á with hP;have wE:0< m:=by rw[hm];exact cG ö
  have Fv:m*(A/m)=A:=by field_simp
  have f7:A-m*P=m*(A/m-P):=by rw[xU,Fv]
  rw[f7,Ĳ,ű wE];exact È h wE.le
lemma oC{g:ℝ→ℝ}{K:ℝ}(hK:0≤K)(xq:∀x∈Ä (0:ℝ) 1,|g x|≤K):|∫x,g x∂A0.Á|≤K:=by
 have xQ:∀ᵐx∂A0.Á,‖g x‖≤K:=by filter_upwards[B2.c7]with x hx;rw[à];exact xq x hx.1
 have h:=aP (μ:=A0.Á) xQ;rw[à]at h;simpa[ħ]using h
lemma ds(s:ℕ):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀(d M:ℕ)(w:û ℕ),w.length=d→(∀a∈w,0<a)→0<d→∀Δ:ℝ,(∀x∈A0.À w,∀y∈A0.À w,Õ x→Õ y→|x-y|≤Δ)→∀(t:ℕ→ℕ)(g:ℕ→ℝ→ℝ)(K:ℝ),0≤K→(∀i,i<s→A2.Ģ K (g i))→(∀i,i<s→Ô (g i))→d+M≤t 0→(∀i,i+1<s→t i+M≤t (i+1))→|(∫α in A0.À w,∏i∈Æ s,g i (Ï α (t i)))-(volume (A0.À w)).toReal*∏i∈Æ s,∫x,g i x∂A0.Á|≤(A0.Á (A0.À w)).toReal*(2*Å 2)*(C*ρ^M+Δ)*K^s:=by
 obtain⟨C,ρ,hC,a2,ef,nL⟩:=it s;refine⟨C,ρ,hC,a2,ef,?_⟩;intro d M w Ŵ ö qu Δ Bj t g K hK sZ D9 h0 Ŏ;have kE:(0:ℝ)<Å 2:=ĳ (by norm_num);set ν:=A0.Á with Ua;set S:=A0.À w with pa;have xR:ü S:=A0.Ó w;have mG:w≠[]:=by intro ev;rw[ev]at Ŵ;simp at Ŵ;omega
 obtain⟨β,sV,cb⟩:=Ő ö;have Hw:β∈Ä (0:ℝ) 1:=ă mG ö sV cb;have vQ:β∈Ø (0:ℝ) 1:=ŋ Hw;set F:ℝ→ℝ:=fun α=>∏i∈Æ s,g i (Ï α (t i))with hF;have DA:Ô F:=Ϥ _ (fun i hi=>(D9 i (ò.1 hi)).comp (ŷ (t i)));have OV:(0:ℝ)≤K^s:=by positivity
 have wi:∀α∈Ä (0:ℝ) 1,Õ α→|F α|≤K^s:=by
  intro α Ľ ć;rw[hF];calc|∏i∈Æ s,g i (Ï α (t i))|=∏i∈Æ s,|g i (Ï α (t i))|:=kK _ _
  _≤∏_i∈Æ s,K:=by refine ς (fun i _=>ÿ _) (fun i hi=>?_);exact(sZ i (ò.1 hi)).1 _ (Ş Ľ ć (t i))
  _=K^s:=by rw[Λ,Ϯ]
 have o':∀ᵐα∂(ν.restrict S),α∈Ä (0:ℝ) 1∧Õ α:=aX B2.c7;have Nl:∀ᵐα∂(ν.restrict S),α∈S:=ſ xR;have NX:ť F S ν:=by refine ē DA.aestronglyMeasurable (K^s) ?_;filter_upwards[o']with α Ľ;rw[à];exact wi α Ľ.1 Ľ.2
 have Bp:ť (fun α=>A3.en α*F α) S ν:=by
  refine ē ((A3.e9.mul DA).aestronglyMeasurable) (2*Å 2*K^s) ?_;filter_upwards[o']with α Ľ;rw[à,Ĳ];have h1:|A3.en α|≤2*Å 2:=by rw[æ (A3.e0 (ŋ Ľ.1))];exact A3.qH (ŋ Ľ.1)
  have h2:=wi α Ľ.1 Ľ.2;calc|A3.en α| *|F α|≤(2*Å 2)*(K^s):=by exact ī h1 h2 (ÿ _) (by positivity)
  _=2*Å 2*K^s:=by ring
 set m:ℝ:=(ν S).toReal with hm;set v:ℝ:=(volume S).toReal with hv;set P:ℝ:=∏i∈Æ s,∫x,g i x∂ν with hP;have wE:0< m:=cG ö;have vO:ν S<⊤:=measure_lt_top _ _;have wc:(∫α in S,F α)=∫α in S,A3.en α*F α∂ν:=d' mG ö F;have Pz:v=∫α in S,A3.en α∂ν:=by have h1:=d' mG ö (fun _=>(1:ℝ));simp only[Ϝ]at h1;rw[hv,←h1,dH,dD,Ϝ,ħ]
 have CG:|(∫α in S,A3.en α*F α∂ν)-A3.en β*∫α in S,F α∂ν|≤Å 2*Δ*K^s*m:=by
  have ś:(∫α in S,A3.en α*F α∂ν)-A3.en β*∫α in S,F α∂ν=∫α in S,(A3.en α-A3.en β)*F α∂ν:=by rw[←ĝ,←fi Bp (NX.const_mul _)];congr 1;funext α;ring
  rw[ś];have hb:=gh (μ:=ν) (f:=fun α=>(A3.en α-A3.en β)*F α) (s:=S) (C:=Å 2*Δ*K^s) vO ?_
  ·rw[à]at hb;calc|∫α in S,(A3.en α-A3.en β)*F α∂ν|≤Å 2*Δ*K^s*ν.real S:=hb
   _=Å 2*Δ*K^s*m:=by rw[ħ]
  ·filter_upwards[o',Nl]with α Ľ yd;rw[à,Ĳ];have h1:|A3.en α-A3.en β|≤Å 2*|α-β|:=A3.vF (ŋ Ľ.1) vQ;have h2:|α-β|≤Δ:=Bj α yd β sV Ľ.2 cb;have h3:=wi α Ľ.1 Ľ.2;have vR:(0:ℝ)≤Δ:=Ñ (ÿ _) h2;calc
   |A3.en α-A3.en β| *|F α|≤(Å 2*Δ)*(K^s):=by
    refine ī ?_ h3 (ÿ _) (by positivity);calc|A3.en α-A3.en β|≤Å 2*|α-β|:=h1
    _≤Å 2*Δ:=by exact È h2 kE.le
   _=Å 2*Δ*K^s:=by ring
 have CH:|v-A3.en β*m|≤Å 2*Δ*m:=by
  have ś:v-A3.en β*m=∫α in S,(A3.en α-A3.en β)∂ν:=by
   have yB:(∫SH in S,A3.en β∂ν)=A3.en β*m:=by rw[dH,dD,ħ,←hm,l4]
   have xj:ť (fun α=>A3.en α) S ν:=by refine ē A3.e9.aestronglyMeasurable (2*Å 2) ?_;filter_upwards[o']with α Ľ;rw[à,æ (A3.e0 (ŋ Ľ.1))];exact A3.qH (ŋ Ľ.1)
   rw[Pz,←yB,←fi xj (integrableOn_const ?_)];·exact vO.ne
  rw[ś];have hb:=gh (μ:=ν) (f:=fun α=>A3.en α-A3.en β) (s:=S) (C:=Å 2*Δ) vO ?_
  ·rw[à]at hb;calc|∫α in S,(A3.en α-A3.en β)∂ν|≤Å 2*Δ*ν.real S:=hb
   _=Å 2*Δ*m:=by rw[ħ]
  ·filter_upwards[o',Nl]with α Ľ yd;rw[à];have h1:|A3.en α-A3.en β|≤Å 2*|α-β|:=A3.vF (ŋ Ľ.1) vQ;have h2:|α-β|≤Δ:=Bj α yd β sV Ľ.2 cb;calc|A3.en α-A3.en β|≤Å 2*|α-β|:=h1
   _≤Å 2*Δ:=È h2 kE.le
 have L':|(∫α in S,F α∂ν)-m*P|≤ m*(C*ρ^M*K^s):=nL d M w Ŵ ö t g K hK sZ h0 Ŏ;have Jp:|P|≤K^s:=by
  rw[hP];calc|∏i∈Æ s,∫x,g i x∂ν|=∏i∈Æ s,|∫x,g i x∂ν|:=kK _ _
  _≤∏_i∈Æ s,K:=by refine ς (fun i _=>ÿ _) (fun i hi=>?_);exact oC hK (sZ i (ò.1 hi)).1
  _=K^s:=by rw[Λ,Ϯ]
 have EL:0≤A3.en β:=A3.e0 vQ;have EK:A3.en β≤2*Å 2:=A3.qH vQ;rw[wc];have QX:(∫α in S,A3.en α*F α∂ν)-v*P=((∫α in S,A3.en α*F α∂ν)-A3.en β*∫α in S,F α∂ν)+A3.en β*((∫α in S,F α∂ν)-m*P)-(v-A3.en β*m)*P:=by ring
 rw[QX];have vR:(0:ℝ)≤Δ:=Ñ (ÿ _) (Bj β sV β sV cb cb);have e2:|A3.en β*((∫α in S,F α∂ν)-m*P)|≤2*Å 2*(m*(C*ρ^M*K^s)):=by rw[Ĳ,æ EL];refine ī EK L' (ÿ _) (by positivity)
 have e3:|(v-A3.en β*m)*P|≤(Å 2*Δ*m)*K^s:=by rw[Ĳ];exact ī CH Jp (ÿ _) (by positivity)
 calc|((∫α in S,A3.en α*F α∂ν)-A3.en β*∫α in S,F α∂ν)+A3.en β*((∫α in S,F α∂ν)-m*P)-(v-A3.en β*m)*P|≤|((∫α in S,A3.en α*F α∂ν)-A3.en β*∫α in S,F α∂ν)+A3.en β*((∫α in S,F α∂ν)-m*P)|+|(v-A3.en β*m)*P|:=W5 _ _
 _≤|(∫α in S,A3.en α*F α∂ν)-A3.en β*∫α in S,F α∂ν|+|A3.en β*((∫α in S,F α∂ν)-m*P)|+|(v-A3.en β*m)*P|:=by exact Ĝ (ah _ _) mY
 _≤(Å 2*Δ*K^s*m)+2*Å 2*(m*(C*ρ^M*K^s))+(Å 2*Δ*m)*K^s:=by exact Ĝ (Ĝ CG e2) e3
 _=m*(2*Å 2)*(C*ρ^M+Δ)*K^s:=by ring
lemma e_(s:ℕ):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀(d M:ℕ)(w:û ℕ),w.length=d→(∀a∈w,0<a)→0<d→∀Δ:ℝ,(∀x∈A0.À w,∀y∈A0.À w,Õ x→Õ y→|x-y|≤Δ)→∀(t:ℕ→ℕ)(G:ℕ→ℝ→ℂ)(K:ℝ),0≤K→(∀i,i<s→Ô (G i))→(∀i,i<s→A2.Ģ K (fun x=>(G i x).re))→(∀i,i<s→A2.Ģ K (fun x=>(G i x).im))→d+M≤t 0→(∀i,i+1<s→t i+M≤t (i+1))→‖(∫α in A0.À w,∏i∈Æ s,G i (Ï α (t i)))-((volume (A0.À w)).toReal:ℂ)*∏i∈Æ s,∫x,G i x∂A0.Á‖≤(A0.Á (A0.À w)).toReal*2^s*(2*Å 2)*(C*ρ^M+Δ)*K^s:=by
 obtain⟨C,ρ,hC,a2,ef,gH⟩:=ds s;refine⟨C,ρ,hC,a2,ef,?_⟩;intro d M w Ŵ ö qu Δ Bj t G K hK vu D6 Mr h0 Ŏ;classical
  set ν:=A0.Á with Ua;set S:=A0.À w with pa;have xR:ü S:=A0.Ó w;have mG:w≠[]:=by intro ev;rw[ev]at Ŵ;simp at Ŵ;omega
  have Gk:volume S<⊤:=by refine Α (Ĕ (Ġ mG ö)) ?_;rw[c_];simp
  haveI Ts:fx (volume.restrict S):=⟨by rwa[ŧ]⟩;have OV:(0:ℝ)≤K^s:=by positivity
  have BA:∀T:ĩ ℕ,∀i,i<s→A2.Ģ K (fun x=>if i∈T then(G i x).re else(G i x).im):=by
   intro T i hi;by_cases h:i∈T;·simpa[h]using D6 i hi
   ·simpa[h]using Mr i hi
  have Gq:∀T:ĩ ℕ,∀i,i<s→Ô (fun x=>if i∈T then(G i x).re else(G i x).im):=by
   intro T i hi;by_cases h:i∈T;·simpa[h,l8]using oG.comp (vu i hi)
   ·simpa[h,l8]using wR.comp (vu i hi)
  have ra:∀α:ℝ,(∏i∈Æ s,G i (Ï α (t i)))=∑T∈(Æ s).powerset,ô^((Æ s)\T).card*((∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im):ℝ):ℂ):=fun α=>B1.kA s (fun i=>G i (Ï α (t i)));have RM:∀T:ĩ ℕ,Ô (fun α:ℝ=>(∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im):ℝ)):=by intro T;refine Ϥ _ (fun i hi=>?_);exact(Gq T i (ò.1 hi)).comp (ŷ (t i))
  have Nw:∀T:ĩ ℕ,∀α∈Ä (0:ℝ) 1,Õ α→|(∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im):ℝ)|≤K^s:=by
   intro T α Ľ ć;calc|(∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im):ℝ)|=∏i∈Æ s,|(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im:ℝ)|:=kK _ _
   _≤∏_i∈Æ s,K:=by refine ς (fun i _=>ÿ _) (fun i hi=>?_);exact(BA T i (ò.1 hi)).1 _ (Ş Ľ ć (t i))
   _=K^s:=by rw[Λ,Ϯ]
  have rp:∀ᵐα∂(volume.restrict S),α∈S∧Õ α:=by filter_upwards[ſ xR,aX (B2.Ν)]with α h1 h2;exact⟨h1,h2⟩
  have hint:∀T:ĩ ℕ,ť (fun α:ℝ=>ô^((Æ s)\T).card*((∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im):ℝ):ℂ)) S volume:=by
   intro T;refine ē (C:=K^s) ?_ ?_;·exact((Ċ.mul (fJ.comp (RM T))).aestronglyMeasurable)
   ·filter_upwards[rp]with α Ľ;have bK:α∈Ä (0:ℝ) 1:=ă mG ö Ľ.1 Ľ.2;rw[ŭ,uV,iD,fS,ŵ,ź,à];exact Nw T α bK Ľ.2
  have NN:(∫α in S,∏i∈Æ s,G i (Ï α (t i)))=∑T∈(Æ s).powerset,ô^((Æ s)\T).card*ϸ (∫α in S,∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im)):=by rw[Ď (ä (fun α=>ra α))];rw[Ķ _ (fun T _=>hint T)];refine â rfl (fun T _=>?_);rw[ĝ];congr 1;exact eC
  have zH:∀i,i<s→ł (G i) ν:=by
   intro i hi;refine ē (C:=K+K) (vu i hi).aestronglyMeasurable ?_;filter_upwards[B2.c7]with x hx;calc‖G i x‖≤|(G i x).re|+|(G i x).im|:=Complex.norm_le_abs_re_add_abs_im _
   _≤K+K:=Ĝ ((D6 i hi).1 x hx.1) ((Mr i hi).1 x hx.1)
  have NC:(∏i∈Æ s,∫x,G i x∂ν)=∑T∈(Æ s).powerset,ô^((Æ s)\T).card*ϸ (∏i∈Æ s,∫x,(if i∈T then(G i x).re else(G i x).im)∂ν):=by
   rw[B1.kA s (fun i=>∫x,G i x∂ν)];refine â rfl (fun T _=>?_);congr 1;refine bi ϸ (ė rfl (fun i hi=>?_));by_cases h:i∈T;·simp only[af h];simpa using(Xx (𝕜:=ℂ) (zH i (ò.1 hi))).symm
   ·simp only[Ψ h];simpa using(integral_im (𝕜:=ℂ) (zH i (ò.1 hi))).symm
  rw[NN,NC,Ĺ,←Υ];have kC:∀T∈(Æ s).powerset,‖ô^((Æ s)\T).card*ϸ (∫α in S,∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im))-((volume S).toReal:ℂ)*(ô^((Æ s)\T).card*ϸ (∏i∈Æ s,∫x,(if i∈T then(G i x).re else(G i x).im)∂ν))‖≤(ν S).toReal*(2*Å 2)*(C*ρ^M+Δ)*K^s:=by
   intro T _;have CW:ô^((Æ s)\T).card*ϸ (∫α in S,∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im))-((volume S).toReal:ℂ)*(ô^((Æ s)\T).card*ϸ (∏i∈Æ s,∫x,(if i∈T then(G i x).re else(G i x).im)∂ν))=ô^((Æ s)\T).card*ϸ ((∫α in S,∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im))-(volume S).toReal*∏i∈Æ s,∫x,(if i∈T then(G i x).re else(G i x).im)∂ν):=by push_cast;ring
   rw[CW,ŭ,uV,iD,fS,ŵ,ź,à];exact gH d M w Ŵ ö qu Δ Bj t (fun i x=>if i∈T then(G i x).re else(G i x).im) K hK (fun i hi=>BA T i hi) (fun i hi=>Gq T i hi) h0 Ŏ
  calc‖∑T∈(Æ s).powerset,(ô^((Æ s)\T).card*ϸ (∫α in S,∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im))-((volume S).toReal:ℂ)*(ô^((Æ s)\T).card*ϸ (∏i∈Æ s,∫x,(if i∈T then(G i x).re else(G i x).im)∂ν)))‖≤∑T∈(Æ s).powerset,‖ô^((Æ s)\T).card*ϸ (∫α in S,∏i∈Æ s,(if i∈T then(G i (Ï α (t i))).re else(G i (Ï α (t i))).im))-((volume S).toReal:ℂ)*(ô^((Æ s)\T).card*ϸ (∏i∈Æ s,∫x,(if i∈T then(G i x).re else(G i x).im)∂ν))‖:=aG _ _
  _≤((Æ s).powerset.card:ℝ)*((ν S).toReal*(2*Å 2)*(C*ρ^M+Δ)*K^s):=by have:=m5 _ _ ((ν S).toReal*(2*Å 2)*(C*ρ^M+Δ)*K^s) kC;rwa[dE]at this
  _=(ν S).toReal*2^s*(2*Å 2)*(C*ρ^M+Δ)*K^s:=by rw[x2,Ϯ];push_cast;ring
end A6
namespace A7
lemma jz(w:ℕ→ℕ):A2.cylinder 0 w=Ä (0:ℝ) 1:=by ext y;simp[A2.cylinder]
lemma qQ:∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀(M gR ol:ℕ)(lZ lY:ℝ→ℝ)(K:ℝ),0≤K→Ô lZ→Ô lY→(∀x,|lZ x|≤K)→(∀x,|lY x|≤K)→A2.Ģ K lZ→A2.Ģ K lY→M≤gR→ gR+M≤ol→|(∫α in Ä (0:ℝ) 1,lZ (Ï α gR)*lY (Ï α ol))-(∫x,lZ x∂A0.Á)*(∫x,lY x∂A0.Á)|≤C*ρ^M*K^2:=by
 classical
  obtain⟨C,ρ,hC,a2,ef,nL⟩:=B3.ϗ 2;refine⟨C+Å 2,max ρ (527/540:ℝ),by positivity,ý a2 (Ă _ _),sj ef (by norm_num),?_⟩;intro M gR ol lZ lY K hK L9 L8 M9 M8 IY IX Dq Jq;set pD:ℝ:=max ρ (527/540:ℝ)with ED;have Bg:0<pD:=ý a2 (Ă _ _);have OW:(0:ℝ)≤K^2:=by positivity
  set g:ℕ→ℝ→ℝ:=fun i=>if i=0 then lZ else lY with vm;set t:ℕ→ℕ:=fun i=>if i=0 then gR else ol with vb;have kD:∀α:ℝ,(∏i∈Æ 2,g i (Ï α (t i)))=lZ (Ï α gR)*lY (Ï α ol):=by intro α;rw[oj,oP];simp[vm,vb]
  have Aj:(∏i∈Æ 2,∫x,g i x∂A0.Á)=(∫x,lZ x∂A0.Á)*(∫x,lY x∂A0.Á):=by rw[oj,oP];simp[vm]
  set G:ℝ→ℝ:=fun y=>lZ y*lY (Ï y (ol-gR))with i4;have vu:∀α:ℝ,G (Ï α gR)=lZ (Ï α gR)*lY (Ï α ol):=by
   intro α;have Vi:Ï (Ï α gR) (ol-gR)=Ï α ol:=by rw[A3.mL];congr 1;omega
   show lZ (Ï α gR)*lY (Ï (Ï α gR) (ol-gR))=_;rw[Vi]
  have t0:Ô G:=L9.mul (L8.comp (ŷ (ol-gR)));have Ay:∀y:ℝ,|G y|≤K^2:=by intro y;rw[i4,Ĳ,sq];exact ī (M9 y) (M8 _) (ÿ _) hK
  have Se:|(∫α in Ä (0:ℝ) 1,lZ (Ï α gR)*lY (Ï α ol))-∫y,G y∂A0.Á|≤(527/540:ℝ)^gR*Å 2*K^2:=by have h:=A3.i1 G t0 (K^2) OW (fun y _=>Ay y) gR;have th:(∫α in Ä (0:ℝ) 1,G (Ï α gR))=∫α in Ä (0:ℝ) 1,lZ (Ï α gR)*lY (Ï α ol):=aq Đ (fun α _=>vu α);rwa[th]at h
  have yq:(∫y,G y∂A0.Á)=∫α in Ä (0:ℝ) 1,(lZ (Ï α gR)*lY (Ï α ol))∂A0.Á:=by rw[A3.fF,←A0.c5 G t0 gR];exact Ď (ä (fun α=>vu α))
  have Rb:∀i,i<2→A2.Ģ K (g i):=by
   intro i hi;interval_cases i;·simpa[vm]using IY
   ·simpa[vm]using IX
  have ö:0<(A0.Á (A2.cylinder 0 (fun _=>0))).toReal:=by rw[jz,A3.bq];norm_num
  have vf:=nL 0 M (fun _=>0) t g K hK Rb (by simpa[vb]using Dq) (by
   intro i hi;have Qx:i=0:=by omega
   subst Qx;simpa[vb]using Jq) ö;rw[jz,A3.bq,div_one]at vf;simp only[kD,Aj]at vf;have jf:(527/540:ℝ)^gR≤pD^M:=by
   calc(527/540:ℝ)^gR≤(527/540:ℝ)^M:=l3 (by norm_num) (by norm_num) Dq
   _≤pD^M:=c9 (by norm_num) (ā _ _) M
  have lk:ρ^M≤pD^M:=c9 a2.le (Ă _ _) M;have kE:(0:ℝ)≤Å 2:=ţ (by norm_num);have K4:(0:ℝ)≤pD^M:=c8 Bg.le M;have hA:|(∫α in Ä (0:ℝ) 1,lZ (Ï α gR)*lY (Ï α ol))-∫y,G y∂A0.Á|≤Å 2*(pD^M*K^2):=by
   refine Ñ Se ?_;have h1:(527/540:ℝ)^gR*Å 2≤pD^M*Å 2:=Î jf kE;calc(527/540:ℝ)^gR*Å 2*K^2≤pD^M*Å 2*K^2:=Î h1 OW
   _=Å 2*(pD^M*K^2):=by ring
  have hB:|(∫α in Ä (0:ℝ) 1,(lZ (Ï α gR)*lY (Ï α ol))∂A0.Á)-(∫x,lZ x∂A0.Á)*(∫x,lY x∂A0.Á)|≤C*(pD^M*K^2):=by
   refine Ñ vf ?_;have h1:C*ρ^M≤C*pD^M:=È lk hC.le;calc C*ρ^M*K^2≤C*pD^M*K^2:=Î h1 OW
   _=C*(pD^M*K^2):=by ring
  rw[←yq]at hB;have ś:(∫α in Ä (0:ℝ) 1,lZ (Ï α gR)*lY (Ï α ol))-(∫x,lZ x∂A0.Á)*(∫x,lY x∂A0.Á)=((∫α in Ä (0:ℝ) 1,lZ (Ï α gR)*lY (Ï α ol))-∫y,G y∂A0.Á)+((∫y,G y∂A0.Á)-(∫x,lZ x∂A0.Á)*(∫x,lY x∂A0.Á)):=by ring
  rw[ś];refine Ñ (ah _ _) ?_;exact Ñ (Ĝ hA hB) (gt (by ring))
lemma p'(i:ℕ):Ï (0:ℝ) i=0:=by induction i with|zero=>rfl|succ i ih=>show í^[i+1] (0:ℝ)=0;rw[ı];show í (Ï (0:ℝ) i)=0;rw[ih];simp[í,be]
lemma s3(i:ℕ):ç (0:ℝ) i=0:=by show⌊(Ï (0:ℝ) i)⁻¹⌋.toNat=0;rw[p'];simp
lemma gp(y:ℝ)(i:ℕ):ç y (i+1)=ç (í y) i:=by
 show⌊(Ï y (i+1))⁻¹⌋.toNat=⌊(Ï (í y) i)⁻¹⌋.toNat;have h:Ï y (i+1)=Ï (í y) i:=by show í^[i+1] y=í^[i] (í y);rw[υ]
 rw[h]
lemma mb{y:ℝ}(hy:y∈Ä (0:ℝ) 1):1<y⁻¹:=by have ö:0<y⁻¹:=KB.2 hy.1;have Ag:y*y⁻¹=1:=uX (Ń hy.1);nlinarith[hy.1,hy.2]
lemma dx{y:ℝ}(hy:y∈Ä (0:ℝ) 1):((ç y 0:ℕ):ℤ)=⌊y⁻¹⌋:=by
 have h1:(1:ℤ)≤⌊y⁻¹⌋:=by have:=mb hy;exact jv.2 (by exact_mod_cast this.le)
 show((⌊(Ï y 0)⁻¹⌋.toNat:ℕ):ℤ)=⌊y⁻¹⌋;have hg:Ï y 0=y:=rfl;rw[hg];exact Κ (by omega)
lemma rg{y:ℝ}(hy:y∈Ä (0:ℝ) 1):1≤ç y 0:=by
 have h:=dx hy;have h1:(1:ℤ)≤⌊y⁻¹⌋:=by have:=mb hy;exact jv.2 (by exact_mod_cast this.le)
 omega
lemma kh{y:ℝ}(hy:y∈Ä (0:ℝ) 1):í y=y⁻¹-((ç y 0:ℕ):ℝ):=by have h:=dx hy;show be y⁻¹=_;rw[be];congr 1;exact_mod_cast h.symm
lemma kg(y:ℝ):0≤í y:=d8 _
lemma oe(y:ℝ):í y<1:=d9 _
lemma uN:∀(d:ℕ)(y z y':ℝ),y∈Ä (0:ℝ) 1→y'∈Ä (0:ℝ) 1→y≤z→z≤y'→(∀i,i<d→ç y i=ç y' i)→∀i,i<d→ç z i=ç y i:=by
 intro d;induction d with
 |zero=>intro y z y' _ _ _ _ _ i hi;omega
 |succ d ih=>
  intro y z y' hy yf h1 h2 h i hi;have hz:z∈Ä (0:ℝ) 1:=⟨ý hy.1 h1,Α h2 yf.2⟩;have Mo:z⁻¹≤y⁻¹:=by have tH:=hy.1;gcongr
  have Mn:y'⁻¹≤z⁻¹:=by have z7:=hz.1;gcongr
  have Vn:((ç y 0:ℕ):ℤ)=⌊y⁻¹⌋:=dx hy;have QI:((ç y' 0:ℕ):ℤ)=⌊y'⁻¹⌋:=dx yf;have Xj:((ç z 0:ℕ):ℤ)=⌊z⁻¹⌋:=dx hz;have MO:ç y 0=ç y' 0:=h 0 (by omega);have QL:⌊z⁻¹⌋≤⌊y⁻¹⌋:=J9 Mo;have Vp:⌊y'⁻¹⌋≤⌊z⁻¹⌋:=J9 Mn;have hq:ç z 0=ç y 0:=by
   have Ui:⌊y'⁻¹⌋=⌊y⁻¹⌋:=by rw[←Vn,←QI,MO]
   omega
  have Qz:í y=y⁻¹-((ç y 0:ℕ):ℝ):=kh hy;have Tq:í z=z⁻¹-((ç y 0:ℕ):ℝ):=by rw[kh hz,hq]
  have Qy:í y'=y'⁻¹-((ç y 0:ℕ):ℝ):=by rw[kh yf,←MO]
  have Gz:í z≤í y:=by rw[Qz,Tq];linarith only[Mo]
  have L4:í y'≤í z:=by rw[Tq,Qy];linarith only[Mn]
  rcases Β i with rfl|Tm;·exact hq
  ·obtain⟨i',rfl⟩:∃i',i=i'+1:=⟨i-1,by omega⟩;have xP:i'<d:=by omega
   rw[gp,gp];by_cases Iw:í y=0;·have z7:í z=0:=oL (by rw[←Iw];exact Gz) (kg z);rw[z7,Iw]
   ·have sw:í y∈Ä (0:ℝ) 1:=⟨ϋ (kg y) (Ne.symm Iw),oe y⟩;by_cases GF:í y'=0;·exfalso;have WS:ç y 1=ç y' 1:=h 1 (by omega);rw[gp,gp,GF,s3]at WS;have:=rg sw;omega
    ·have HC:í y'∈Ä (0:ℝ) 1:=⟨ϋ (kg y') (Ne.symm GF),oe y'⟩;have Ŏ:∀k,k<d→ç (í y') k=ç (í y) k:=by intro k hk;rw[←gp,←gp];exact(h (k+1) (by omega)).symm
     have:=ih (í y') (í z) (í y) HC sw L4 Gz Ŏ i' xP;rw[this];exact Ŏ i' xP
def JP(d:ℕ)(v:ℕ→ℕ):b0 ℝ:={y∈Ä (0:ℝ) 1|∀i,i<d→ç y i=v i}
lemma pR(d:ℕ)(v:ℕ→ℕ):(JP d v).OrdConnected:=by constructor;intro y hy y' yf z hz;refine⟨⟨ý hy.1.1 hz.1,Α hz.2 yf.1.2⟩,?_⟩;intro i hi;have Ng:=uN d y z y' hy.1 yf.1 hz.1 hz.2 (fun k hk=>by rw[hy.2 k hk,yf.2 k hk]) i hi;rw[Ng];exact hy.2 i hi
lemma fG{U:b0 ℝ}(hU:∀x y:ℝ,x≤y→x∈U→y∈U):ú (U.indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1)≤Ð 1:=by
 have vW:∀x:ℝ,U.indicator (fun _=>(1:ℝ)) x=0∨U.indicator (fun _=>(1:ℝ)) x=1:=by
  intro x;by_cases hx:x∈U;·exact Or.inr (ñ hx _)
  ·exact Or.inl (ì hx _)
 have dL:n1 (U.indicator (fun _=>(1:ℝ))) (Ø (0:ℝ) 1):=by
  intro x _ y _ o8;by_cases hx:x∈U;·rw[ñ hx,ñ (hU x y o8 hx)]
  ·rw[ì hx];rcases vW y with h|h;·rw[h]
   ·rw[h];norm_num
 have h0:(0:ℝ)∈Ø (0:ℝ) 1:=by norm_num
 have h1:(1:ℝ)∈Ø (0:ℝ) 1:=by norm_num
 have k6:=dL.eVariationOn_le h0 h1;rw[JY]at k6;refine Ñ (Ñ (eVariationOn.mono _ ŋ) k6) (ż ?_);rcases vW 1 with ha|ha<;>rcases vW 0 with hb|hb<;>rw[ha,hb]<;>norm_num
lemma gd{S:b0 ℝ}(hS:S.OrdConnected):ú (S.indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1)≤Ð 2:=by
 classical
  set U:b0 ℝ:={x|∃s∈S,s≤x}with Di;set V:b0 ℝ:={x|(∃s∈S,s<x)∧x∉S}with GV;have RG:∀x y:ℝ,x≤y→x∈U→y∈U:=by rintro x y o8⟨s,hs,EQ⟩;exact⟨s,hs,Ñ EQ o8⟩
  have RF:∀x y:ℝ,x≤y→x∈V→y∈V:=by rintro x y o8⟨⟨s,hs,EQ⟩,Gi⟩;refine⟨⟨s,hs,ý EQ o8⟩,?_⟩;intro Ul;exact Gi (hS.out hs Ul ⟨fw EQ,o8⟩)
  have ra:∀x:ℝ,S.indicator (fun _=>(1:ℝ)) x=U.indicator (fun _=>(1:ℝ)) x+(-1)*V.indicator (fun _=>(1:ℝ)) x:=by
   intro x;by_cases Gi:x∈S;·rw[ñ Gi,ñ (show x∈U from⟨x,Gi,mY⟩),ì (show x∉V from fun hv=>hv.2 Gi)];ring
   ·rw[ì Gi];by_cases Kf:x∈U;·obtain⟨s,hs,EQ⟩:=Kf;have PO:s<x:=ϋ EQ (fun he=>Gi (he▸hs));rw[ñ (show x∈U from⟨s,hs,EQ⟩),ñ (show x∈V from⟨⟨s,hs,PO⟩,Gi⟩)];ring
    ·have Ut:x∉V:=by rintro⟨⟨s,hs,EQ⟩,-⟩;exact Kf ⟨s,hs,fw EQ⟩
     rw[ì Kf,ì Ut];ring
  have sz:ú (S.indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1)=ú (fun x=>U.indicator (fun _=>(1:ℝ)) x+(-1)*V.indicator (fun _=>(1:ℝ)) x) (Ä (0:ℝ) 1):=a6 (fun x _=>ra x);rw[sz];refine Ñ (C7.fN _ _ _) ?_;have hB:ú (fun x=>(-1:ℝ)*V.indicator (fun _=>(1:ℝ)) x) (Ä (0:ℝ) 1)≤Ð 1:=by
   refine Ñ (B3.aR (-1) _ _) ?_;have p7:|(-1:ℝ)|=1:=by norm_num
   rw[p7,y7,ŵ];simpa using fG RF
  calc ú (U.indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1)+ú (fun x=>(-1:ℝ)*V.indicator (fun _=>(1:ℝ)) x) (Ä (0:ℝ) 1)≤Ð 1+Ð 1:=Ĝ (fG RG) hB
  _=Ð 2:=by rw[←q_ (by norm_num) (by norm_num)];norm_num
def gj(R:ℕ)(w:ϛ (2*R)→ℕ):ℕ→ℕ:=fun i=>if h:i<2*R then w ⟨i,h⟩else 0
def di(R:ℕ)(w:ϛ (2*R)→ℕ):b0 ℝ:={y:ℝ|∀i,i<2*R→ç y i=gj R w i}
def c6(R:ℕ)(w:ϛ (2*R)→ℕ):ℝ→ℝ:=(di R w).indicator (fun _=>(1:ℝ))
lemma eH(R:ℕ)(w:ϛ (2*R)→ℕ):∀y∈Ä (0:ℝ) 1,(y∈di R w↔y∈A2.cylinder (2*R) (gj R w)):=by
 intro y hy;constructor;·intro h;exact⟨hy,h⟩
 ·intro h;exact h.2
lemma et(R:ℕ)(w:ϛ (2*R)→ℕ):ü (di R w):=by
 have h:di R w=⋂i∈(Set.Iio (2*R)),{y:ℝ|ç y i=gj R w i}:=by ext y;simp[di]
 rw[h];exact Ot (F7 _) (fun i _=>A1.ĵ i (measurableSet_singleton _))
lemma ij(R:ℕ)(w:ϛ (2*R)→ℕ):Ô (c6 R w):=(Ċ.indicator (et R w))
lemma nT(R:ℕ)(w:ϛ (2*R)→ℕ)(y:ℝ):|c6 R w y|≤2:=by
 unfold c6;by_cases h:y∈di R w;·rw[ñ h];norm_num
 ·rw[ì h];norm_num
lemma r8(R:ℕ)(w:ϛ (2*R)→ℕ):A2.Ģ 2 (c6 R w):=by
 refine⟨fun x _=>nT R w x,?_⟩;have sz:ú (c6 R w) (Ä (0:ℝ) 1)=ú ((A2.cylinder (2*R) (gj R w)).indicator (fun _=>(1:ℝ))) (Ä (0:ℝ) 1):=by
  refine a6 (fun x hx=>?_);unfold c6;by_cases h:x∈di R w;·rw[ñ h,ñ ((eH R w x hx).1 h)]
  ·rw[ì h,ì (fun hc=>h ((eH R w x hx).2 hc))]
 rw[sz];exact gd (pR (2*R) (gj R w))
lemma bA(α:ℝ)(m i:ℕ):ç (Ï α m) i=ç α (m+i):=by show⌊(Ï (Ï α m) i)⁻¹⌋.toNat=⌊(Ï α (m+i))⁻¹⌋.toNat;rw[A3.mL]
lemma iz(R j:ℕ)(hj:R≤j)(w:ϛ (2*R)→ℕ)(α:ℝ):c6 R w (Ï α (j-R))=(A5.mQ R w j).indicator (fun _=>(1:ℝ)) α:=by
 have aL:Ï α (j-R)∈di R w↔α∈A5.mQ R w j:=by
  constructor
  ·intro h;show Ś R α j=w;funext t;have ht:=h (t:ℕ) t.isLt;rw[bA]at ht;show ç α (j+(t:ℕ)-R)=w t;have uL:j+(t:ℕ)-R=(j-R)+(t:ℕ):=by omega
   rw[uL,ht];simp[gj,t.isLt]
  ·intro h;have hw:Ś R α j=w:=h;intro i hi;rw[bA];have uL:(j-R)+i=j+i-R:=by omega
   rw[uL];have:=congrFun hw ⟨i,hi⟩;rw[show ç α (j+i-R)=Ś R α j ⟨i,hi⟩from rfl,this];simp[gj,hi]
 unfold c6;by_cases h:α∈A5.mQ R w j;·rw[ñ (aL.2 h),ñ h]
 ·rw[ì (fun hc=>h (aL.1 hc)),ì h]
lemma pY(R j k:ℕ)(hj:R≤j)(hk:R≤k)(w w':ϛ (2*R)→ℕ):(∫α in Ä (0:ℝ) 1,c6 R w (Ï α (j-R))*c6 R w' (Ï α (k-R)))=volume.real (Ä (0:ℝ) 1∩(A5.mQ R w j∩A5.mQ R w' k)):=by
 classical
  have Tg:=A5.bo R w j;have Tf:=A5.bo R w' k;have ra:∀α:ℝ,c6 R w (Ï α (j-R))*c6 R w' (Ï α (k-R))=(A5.mQ R w j∩A5.mQ R w' k).indicator (fun _=>(1:ℝ)) α:=by intro α;rw[iz R j hj,iz R k hk,Θ,Θ,Θ];by_cases h1:α∈A5.mQ R w j<;>by_cases h2:α∈A5.mQ R w' k<;>simp[h1,h2]
  simp only[ra];rw[ω _ (Tg.inter Tf),y2 (Tg.inter Tf)];rw[d7 (A5.mQ R w j∩A5.mQ R w' k) (Ä (0:ℝ) 1)];simp
lemma eu(R:ℕ)(w:ϛ (2*R)→ℕ):(∫x,c6 R w x∂A0.Á)=(A0.Á (A2.cylinder (2*R) (gj R w))).toReal:=by
 have rT:A0.Á (di R w)=A0.Á (A2.cylinder (2*R) (gj R w)):=by refine iW ?_;rw[g9];filter_upwards[A3.Ť]with y hy;exact eH R w y hy
 rw[c6,ω _ (et R w),dD,Ϝ];show(A0.Á (di R w)).toReal=_;rw[rT]
lemma s9{d:ℕ}(hd:1≤d){Y:ℝ}(hY:Y∈Ä (0:ℝ) 1):((d:ℝ)+Y)⁻¹∈Ä (0:ℝ) 1:=by
 have CR:(1:ℝ)≤(d:ℝ):=by exact_mod_cast hd
 have ö:(0:ℝ)<(d:ℝ)+Y:=by linarith[hY.1]
 have h1:(1:ℝ)<(d:ℝ)+Y:=by linarith[hY.1]
 exact⟨KB.2 ö,(inv_lt_one₀ ö).2 h1⟩
lemma nQ(d:ℕ){Y:ℝ}(hY:Y∈Ä (0:ℝ) 1):ç ((d:ℝ)+Y)⁻¹ 0=d:=by
 have wF:⌊(d:ℝ)+Y⌋=(d:ℤ):=by
  rw[uv];constructor;·push_cast;linarith[hY.1]
  ·push_cast;linarith[hY.2]
 show⌊(Ï ((d:ℝ)+Y)⁻¹ 0)⁻¹⌋.toNat=d;rw[ph,lJ,wF,Er]
lemma pg(d:ℕ){Y:ℝ}(hY:Y∈Ä (0:ℝ) 1):í ((d:ℝ)+Y)⁻¹=Y:=by show be (((d:ℝ)+Y)⁻¹)⁻¹=Y;rw[lJ,u3,Int.fract_add_natCast];exact Es.2 ⟨hY.1.le,hY.2⟩
lemma nR(d:ℕ){Y:ℝ}(hY:Y∈Ä (0:ℝ) 1)(k:ℕ):ç ((d:ℝ)+Y)⁻¹ (k+1)=ç Y k:=by rw[gp,pg d hY]
lemma tD{x:ℝ}(hx:x∈Ä (0:ℝ) 1)(ć:Õ x){y:ℝ}(hy:y∈Ä (0:ℝ) 1):∀m:ℕ,(ļ^[m] (x,y)).2∈Ä (0:ℝ) 1∧∀k,k< m→ç (ļ^[m] (x,y)).2 k=ç x (m-1-k):=by
 intro m;induction m with
 |zero=>exact⟨hy,fun k hk=>absurd hk (Hg k)⟩
 |succ m ih=>
  obtain⟨aL,mH⟩:=ih;have Ŏ:(ļ^[m+1] (x,y)).2=((ç x m:ℝ)+(ļ^[m] (x,y)).2)⁻¹:=by rw[ı];show((ç (ļ^[m] (x,y)).1 0:ℝ)+(ļ^[m] (x,y)).2)⁻¹=_;rw[C6.iZ m (x,y)];norm_num[bA]
  have CR:1≤ç x m:=aA hx ć m;refine⟨?_,?_⟩;·rw[Ŏ];exact s9 CR aL
  ·intro k hk;rw[Ŏ];cases k with|zero=>rw[nQ (ç x m) aL];rfl|succ k=>rw[nR (ç x m) aL,mH k (by omega)];congr 1;omega
lemma lb{x y:ℝ}(hx:x∈Ä (0:ℝ) 1)(ć:Õ x)(hy:y∈Ä (0:ℝ) 1)(R:ℕ)(t:ϛ (2*R)):Ż R (ļ^[R] (x,y)) t=ç x (t:ℕ):=by
 obtain⟨_,mH⟩:=tD hx ć hy R;show(if(t:ℕ)<R then ç (ļ^[R] (x,y)).2 (R-1-(t:ℕ))else ç (ļ^[R] (x,y)).1 ((t:ℕ)-R))=ç x (t:ℕ);by_cases ht:(t:ℕ)<R;·rw[af ht,mH (R-1-(t:ℕ)) (by omega)];congr 1;omega
 ·rw[Ψ ht,C6.iZ R (x,y),bA];congr 1;omega
lemma jb{x y:ℝ}(hx:x∈Ä (0:ℝ) 1)(ć:Õ x)(hy:y∈Ä (0:ℝ) 1)(R:ℕ)(w:ϛ (2*R)→ℕ):Ż R (ļ^[R] (x,y))=w↔x∈di R w:=by
 constructor;·intro h i hi;have Tx:=congrFun h ⟨i,hi⟩;rw[lb hx ć hy R ⟨i,hi⟩]at Tx;rw[Tx];simp[gj,hi]
 ·intro h;funext t;rw[lb hx ć hy R t];have:=h (t:ℕ) t.isLt;rw[this];simp[gj,t.isLt]
lemma kb(R:ℕ)(w:ϛ (2*R)→ℕ):ü {p:ℝ×ℝ|Ż R p=w}:=by
 have h:{p:ℝ×ℝ|Ż R p=w}=⋂t:ϛ (2*R),{p:ℝ×ℝ|(if(t:ℕ)<R then ç p.2 (R-1-(t:ℕ))else ç p.1 ((t:ℕ)-R))=w t}:=by ext p;simp only[gf,wv,Ż,JT]
 rw[h];refine nx fun t=>?_;by_cases ht:(t:ℕ)<R;·simp only[ht,if_true];exact((A1.ĵ (R-1-(t:ℕ))).comp si) (measurableSet_singleton (w t))
 ·simp only[ht,if_false];exact((A1.ĵ ((t:ℕ)-R)).comp au) (measurableSet_singleton (w t))
lemma rv:∀ᵐp:ℝ×ℝ∂((volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)),Õ p.1:=by
 refine aX ?_;have h0:(volume:ϑ (ℝ×ℝ)) (eX ((↑):ℚ→ℝ)×ˢ(AM:b0 ℝ))=0:=by rw[ŗ,cZ,(ϊ _).measure_zero (volume:ϑ ℝ),zero_mul]
 rw[wx];refine ċ (fun p hp=>?_) h0;simp only[gf,Õ]at hp;exact⟨W_.mp hp,Oh _⟩
lemma n7(R:ℕ)(w:ϛ (2*R)→ℕ):A5.iy R w=(A0.Á (A2.cylinder (2*R) (gj R w))).toReal:=by
 classical
  set S:b0 (ℝ×ℝ):={p|Ż R p=w}with pa;have Dk:ü S:=kb R w;have h1:ln {z:(ℝ×ℝ)×ℝ×ℝ|Ż R z.1=w}=gJ S:=by have BO:{z:(ℝ×ℝ)×ℝ×ℝ|Ż R z.1=w}=cz⁻¹' S:=rfl;rw[BO,←c0 au Dk,tU,Measure.map_fst_prod,measure_univ,one_smul]
  have h2:gJ S=gJ (ļ^[R]⁻¹' S):=((D2.kQ.iterate R).measure_preimage Dk.nullMeasurableSet).symm;have h3:gJ (ļ^[R]⁻¹' S)=gJ (cz⁻¹' di R w):=by
   refine iW ?_;have p7:gJ≪(volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1):=by have:gJ=((volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)).withDensity (fun p=>Ð (1/(Å 2*(1+p.1*p.2)^2))):=rfl;rw[this];exact dG _ _
   have OP:∀ᵐp:ℝ×ℝ∂((volume:ϑ (ℝ×ℝ)).restrict (Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1)),p∈Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1∧Õ p.1:=by filter_upwards[ſ (Đ.prod Đ),rv]with p SG TR;exact⟨SG,TR⟩
   have QP:∀ᵐp:ℝ×ℝ∂gJ,p∈Ä (0:ℝ) 1×ˢÄ (0:ℝ) 1∧Õ p.1:=by rw[wx]at OP⊢;exact p7 OP
   rw[g9];filter_upwards[QP]with p hp;obtain⟨⟨hx,hy⟩,ć⟩:=hp;show ļ^[R] p∈S↔p.1∈di R w;exact jb hx ć hy R w
  have h4:gJ (cz⁻¹' di R w)=A0.Á (di R w):=by rw[←c0 au (et R w),C0.lm,C6.dN]
  have h5:A0.Á (di R w)=A0.Á (A2.cylinder (2*R) (gj R w)):=by refine iW ?_;rw[g9];filter_upwards[A3.Ť]with y hy;exact eH R w y hy
  show(ln {z:(ℝ×ℝ)×ℝ×ℝ|Ż R z.1=w}).toReal=_;rw[h1,h2,h3,h4,h5]
lemma lO(R:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀w'∈Wv,∀p∈Č n,C*Ç n<(p.2:ℝ)-(p.1:ℝ)→|volume.real (Ä (0:ℝ) 1∩(A5.mQ R w p.1∩A5.mQ R w' p.2))-A5.iy R w*A5.iy R w'|≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=by
 classical
  obtain⟨C₀,fy,oc,mi,rk,nL⟩:=qQ;refine⟨max 1 (4*C₀/fy),1,fy,ý aW (Ă _ _),aW,mi,rk,?_⟩;set C:ℝ:=max 1 (4*C₀/fy)with vz;have Ed:(1:ℝ)≤C:=Ă _ _;have N7:4*C₀/fy≤C:=ā _ _;filter_upwards[A5.ϯ.eventually_ge_atTop 1,(A5.ϯ.const_mul_atTop (by norm_num:(0:ℝ)<199)).eventually_ge_atTop (R:ℝ)]with n pI NQ;intro w hw w' AT p hp eg;have ox:(0:ℝ)≤Ç n:=by linarith
  set H:ℝ:=Ç n with nm;set M:ℕ:=⌊H⌋₊with zE;have NE:(M:ℝ)≤H:=Ω ox;have R1:H-1<(M:ℝ):=by have:=Ĩ H;push_cast at this⊢;linarith only[this]
  have xd:p.1∈ď n:=A9.χ hp;have vp:200*H≤(p.1:ℝ):=((Ú.1 xd).2).1;have vh:p.1<p.2:=A9.dp hp;have Jd:R≤p.1:=by
   have:(R:ℝ)≤(p.1:ℝ):=by linarith only[mi,rk,pI,NQ,vp]
   exact_mod_cast this
  have RO:R≤p.2:=Ñ Jd vh.le;have LN:M≤p.1-R:=by
   have Ϗ:((p.1-R:ℕ):ℝ)=(p.1:ℝ)-(R:ℝ):=by push_cast[Ok Jd];ring
   have:(M:ℝ)≤((p.1-R:ℕ):ℝ):=by rw[Ϗ];linarith only[NQ,NE,vp]
   exact_mod_cast this
  have LM:(p.1-R)+M≤p.2-R:=by
   have IP:((p.2-p.1:ℕ):ℝ)=(p.2:ℝ)-(p.1:ℝ):=by push_cast[Ok vh.le];ring
   have R0:(M:ℝ)≤((p.2-p.1:ℕ):ℝ):=by rw[IP];nlinarith only[eg,NE,ox,Ed,mi,rk,pI]
   have Xp:M≤p.2-p.1:=by exact_mod_cast R0
   omega
  have f7:=nL M (p.1-R) (p.2-R) (c6 R w) (c6 R w') 2 (by norm_num) (ij R w) (ij R w') (nT R w) (nT R w') (r8 R w) (r8 R w') LN LM;rw[pY R p.1 p.2 Jd RO w w',eu,eu,←n7 R w,←n7 R w']at f7;refine Ñ f7 ?_;have BD:fy^M=fy^((M:ℕ):ℝ):=(Ų fy M).symm;have Ŏ:fy^((M:ℕ):ℝ)≤fy^(H-1):=ń mi rk.le (by linarith only[R1]);have ś:fy^(H-1)=fy^H/fy:=by rw[kw mi,dl]
  have NP:(0:ℝ)<fy^H:=į mi H;have fD:C₀*fy^M*(2:ℝ)^2≤C*fy^(1*H):=by
   rw[ŵ,BD];have h1:C₀*fy^((M:ℕ):ℝ)*(2:ℝ)^2≤C₀*(fy^H/fy)*4:=by have:=Ñ Ŏ (gt ś);nlinarith only[oc,į mi ((M:ℕ):ℝ),Ŏ,ś]
   refine Ñ h1 ?_;have h2:C₀*(fy^H/fy)*4=(4*C₀/fy)*fy^H:=by field_simp
   rw[h2];exact Î N7 NP.le
  have BQ:(0:ℝ)<Real.exp (-1*Ò (Ë n)):=ã _;have LZ:(0:ℝ)<Real.exp (-1*H):=ã _;have Sr:(0:ℝ)<C:=ý aW Ed;nlinarith only[fD,BQ,LZ,Sr,mi,rk,Ed]
lemma dU(R:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀w'∈Wv,∀p∈Č n,C*Ç n<(p.2:ℝ)-(p.1:ℝ)→‖(∫α in Ä (0:ℝ) 1,A1.Ē R w 0 0 α n p.1*A1.Ē R w' 0 0 α n p.2)-A1.ą R w 0 0*A1.ą R w' 0 0‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=by obtain⟨C,c,ρ,hC,hc,a2,ef,nL⟩:=lO R Wu Wv;refine⟨C,c,ρ,hC,hc,a2,ef,?_⟩;filter_upwards[nL]with n hn;intro w hw w' AT p hp eg;rw[A5.rH];exact hn w hw w' AT p hp eg
lemma f6(n:ℕ):0≤Ç n:=by
 have hL:(0:ℝ)≤Ë n:=by
  show(0:ℝ)≤Å n;rcases Β n with h|h;·simp[h]
  ·exact ţ (by exact_mod_cast h)
 exact a7 hL _
lemma cP{n:ℕ}{p:ℕ×ℕ}(hp:p∈Č n):p.2∈ď n:=(ő.1 (Ú.1 hp).1).2
lemma qo(n j:ℕ):((A2.Φ n j:ℤ):ℝ)≤A2.č n j-40*Ç n:=pC _
lemma kW(n j:ℕ):((A2.a0 n j:ℤ):ℝ)≤A2.č n j+40*Ç n:=pC _
lemma il{n j:ℕ}(hj:j∈ď n):(j:ℝ)+60*Ç n-1<((A2.Φ n j:ℤ):ℝ):=by
 have OC:(j:ℝ)≤(þ n:ℝ)-200*Ç n:=((Ú.1 hj).2).2;have wF:A2.č n j-40*Ç n-1<((A2.Φ n j:ℤ):ℝ):=ϣ _;have lW:(j:ℝ)+100*Ç n≤A2.č n j:=by show(j:ℝ)+100*Ç n≤((þ n:ℝ)+(j:ℝ))/2;linarith
 linarith
lemma mB{n j R:ℕ}(hj:j∈ď n)(hR:(R:ℝ)+1≤60*Ç n):((j+R:ℕ):ℝ)<((A2.Φ n j:ℤ):ℝ):=by have:=il hj;push_cast;linarith
lemma Ϡ{n j R:ℕ}(hj:j∈ď n)(hR:(R:ℝ)+1≤60*Ç n):j+R<(A2.Φ n j).toNat:=by rw[Ow];exact_mod_cast mB hj hR
lemma j7{n j:ℕ}(hj:j∈ď n)(hH:(1:ℝ)≤30*Ç n):j+1<(A2.Φ n j).toNat:=Ϡ (R:=1) hj (by push_cast;linarith)
lemma jG{n j k R:ℕ}(hk:(k:ℝ)<A2.č n j-100*Ç n)(hR:(R:ℝ)+1≤60*Ç n):((k+R:ℕ):ℝ)<((A2.Φ n j:ℤ):ℝ):=by have wF:A2.č n j-40*Ç n-1<((A2.Φ n j:ℤ):ℝ):=ϣ _;push_cast;linarith
lemma fX{n j k R:ℕ}(hk:(k:ℝ)<A2.č n j-100*Ç n)(hR:(R:ℝ)+1≤60*Ç n):k+R<(A2.Φ n j).toNat:=by rw[Ow];exact_mod_cast jG hk hR
lemma k0(R:ℕ):∀ᶠn:ℕ in Ę,∀p∈Č n,p.1+R<(A2.Φ n p.1).toNat∧p.2+R<(A2.Φ n p.2).toNat:=by filter_upwards[(A5.ϯ.const_mul_atTop (by norm_num:(0:ℝ)<60)).eventually_ge_atTop ((R:ℝ)+1)]with n hH;intro p hp;exact⟨Ϡ (A9.χ hp) hH,Ϡ (cP hp) hH⟩
lemma gm{n j:ℕ}(hj:j∈ď n):(A2.Φ n j).toNat≤2*þ n:=by
 have Kl:j≤þ n:=hO.1 (ò.1 (Ú.1 hj).1);have hH:=f6 n;have k6:=qo n j;have lW:A2.č n j≤(þ n:ℝ):=by
  show((þ n:ℝ)+(j:ℝ))/2≤(þ n:ℝ);have:(j:ℝ)≤(þ n:ℝ):=by exact_mod_cast Kl
  linarith
 have h2:((A2.Φ n j:ℤ):ℝ)≤((2*þ n:ℕ):ℝ):=by push_cast;linarith only[hH,k6,lW]
 have h3:A2.Φ n j≤((2*þ n:ℕ):ℤ):=by exact_mod_cast h2
 exact_mod_cast Ov.2 h3
lemma gS{n j:ℕ}(hj:j∈ď n):(A2.a0 n j).toNat≤2*þ n:=by
 have Kl:j≤þ n:=hO.1 (ò.1 (Ú.1 hj).1);have aL:=Ú.1 hj;have OJ:200*Ç n≤(j:ℝ):=aL.2.1;have OC:(j:ℝ)≤(þ n:ℝ)-200*Ç n:=aL.2.2;have hH:=f6 n;have hm:400*Ç n≤(þ n:ℝ):=by linarith
 have k6:=kW n j;have lW:A2.č n j≤(þ n:ℝ):=by
  show((þ n:ℝ)+(j:ℝ))/2≤(þ n:ℝ);have:(j:ℝ)≤(þ n:ℝ):=by exact_mod_cast Kl
  linarith only[aL,hH]
 have h2:((A2.a0 n j:ℤ):ℝ)≤((2*þ n:ℕ):ℝ):=by push_cast;linarith
 have h3:A2.a0 n j≤((2*þ n:ℕ):ℤ):=by exact_mod_cast h2
 exact_mod_cast Ov.2 h3
def i6(α:ℝ)(j k:ℕ)(b' b_ ct cr:ℤ):ℤ:=(-1)^j*aS α j b' b_+(-1)^k*aS α k ct cr
lemma nH{α:ℝ}(Ľ:α∈Ä (0:ℝ) 1)(ć:Õ α)(R:ℕ)(w w':ϛ (2*R)→ℕ)(b' b_ ct cr:ℤ)(n:ℕ){j k:ℕ}(hj:1≤j)(hk:1≤k):A1.Ē R w b' b_ α n j*A1.Ē R w' ct cr α n k=(A5.mQ R w j∩A5.mQ R w' k).indicator (fun _=>(1:ℂ)) α*Ù (((i6 α j k b' b_ ct cr:ℤ):ℝ)*(n:ℝ)*α):=by
 classical
  have H0:Ù ((-1:ℝ)^j*((aS α j b' b_:ℤ):ℝ)*(n:ℝ)*α)*Ù ((-1:ℝ)^k*((aS α k ct cr:ℤ):ℝ)*(n:ℝ)*α)=Ù (((i6 α j k b' b_ ct cr:ℤ):ℝ)*(n:ℝ)*α):=by rw[←A9.qm];congr 1;unfold i6;push_cast;ring
  simp only[A1.Ē];rw[dJ Ľ ć n j hj b' b_,dJ Ľ ć n k hk ct cr];simp only[Θ,aN];by_cases h1:Ś R α j=w<;>by_cases h2:Ś R α k=w';·have Ii:α∈A5.mQ R w j:=h1;have Md:α∈A5.mQ R w' k:=h2;rw[af h1,af h2,af ⟨Ii,Md⟩,ŵ,ŵ,ŵ,H0]
  ·rw[af h1,Ψ h2,Ψ (fun hc:α∈A5.mQ R w j∧α∈A5.mQ R w' k=>h2 hc.2)];ring
  ·rw[Ψ h1,af h2,Ψ (fun hc:α∈A5.mQ R w j∧α∈A5.mQ R w' k=>h1 hc.1)];ring
  ·rw[Ψ h1,Ψ h2,Ψ (fun hc:α∈A5.mQ R w j∧α∈A5.mQ R w' k=>h1 hc.1)];ring
lemma ik(n:ℕ):Ë n-É<É*(þ n:ℝ)∧É*(þ n:ℝ)≤Ë n:=by
 have gI:=A1.ϡ;have hL:(0:ℝ)≤Ë n:=by
  show(0:ℝ)≤Å n;rcases Β n with h|h;·simp[h]
  ·exact ţ (by exact_mod_cast h)
 have uM:(0:ℝ)≤Ë n/É:=ag hL gI.le;constructor
 ·have h2:Ë n/É<(þ n:ℝ)+1:=by have:=Ĩ (Ë n/É);exact_mod_cast this
  have h3:Ë n<((þ n:ℝ)+1)*É:=(AK gI).1 h2;nlinarith only[h3]
 ·have h2:(þ n:ℝ)≤Ë n/É:=by have:=Ω uM;exact_mod_cast this
  have h3:(þ n:ℝ)*É≤Ë n:=(ϭ gI).1 h2;nlinarith only[h3]
lemma mF{n k:ℕ}(hk:k∈ď n):∃A:ℝ,2*(É*(((A2.Φ n k).toNat:ℕ):ℝ))=Ë n+É*(k:ℝ)-80*É*Ç n+A∧-3*É<A∧A≤0:=by
 have gI:=A1.ϡ;have hH:=f6 n;obtain⟨Ie,Ic⟩:=ik n;have OJ:200*Ç n≤(k:ℝ):=(Ú.1 hk).2.1;have ö:(0:ℤ)≤A2.Φ n k:=by
  have h:=il hk;have Xi:(0:ℝ)≤(k:ℝ):=Ħ k;have D8:(-1:ℝ)<((A2.Φ n k:ℤ):ℝ):=by linarith
  have QA:(-1:ℤ)<A2.Φ n k:=by exact_mod_cast D8
  omega
 have PM:(((A2.Φ n k).toNat:ℕ):ℝ)=((A2.Φ n k:ℤ):ℝ):=by exact_mod_cast bi (fun z:ℤ=>(z:ℝ)) (Κ ö)
 set t:ℝ:=((A2.Φ n k:ℤ):ℝ)with vb;have rS:t≤A2.č n k-40*Ç n:=pC _;have OK:A2.č n k-40*Ç n-1<t:=ϣ _;have lW:A2.č n k=((þ n:ℝ)+(k:ℝ))/2:=rfl;rw[lW]at rS OK;refine⟨2*(É*t)-(Ë n+É*(k:ℝ)-80*É*Ç n),?_,?_,?_⟩;·rw[PM];ring
 ·have h1:(þ n:ℝ)+(k:ℝ)-80*Ç n-2<2*t:=by linarith only[OK]
  have h2:É*((þ n:ℝ)+(k:ℝ)-80*Ç n-2)<É*(2*t):=by exact q4 h1 gI
  nlinarith only[Ie,h2]
 ·have h1:2*t≤(þ n:ℝ)+(k:ℝ)-80*Ç n:=by linarith
  have h2:É*(2*t)≤É*((þ n:ℝ)+(k:ℝ)-80*Ç n):=È h1 gI.le;nlinarith only[Ic,h2]
lemma nh{n j:ℕ}(hj:j∈ď n):∃A:ℝ,2*(É*(((A2.a0 n j).toNat:ℕ):ℝ))=Ë n+É*(j:ℝ)+80*É*Ç n+A∧-3*É<A∧A≤0:=by
 have gI:=A1.ϡ;have hH:=f6 n;obtain⟨Ie,Ic⟩:=ik n;have OJ:200*Ç n≤(j:ℝ):=(Ú.1 hj).2.1;have Qs:(0:ℝ)≤(j:ℝ):=Ħ j;have wE:(0:ℝ)≤(þ n:ℝ):=Ħ _;have lW:A2.č n j=((þ n:ℝ)+(j:ℝ))/2:=rfl;have rS:((A2.a0 n j:ℤ):ℝ)≤((þ n:ℝ)+(j:ℝ))/2+40*Ç n:=by have:=kW n j;rw[lW]at this;exact this
 have OK:((þ n:ℝ)+(j:ℝ))/2+40*Ç n-1<((A2.a0 n j:ℤ):ℝ):=by have h:=ϣ (A2.č n j+40*Ç n);rw[lW]at h;exact h
 have ö:(0:ℤ)≤A2.a0 n j:=by
  have D8:(-1:ℝ)<((A2.a0 n j:ℤ):ℝ):=by linarith
  have QA:(-1:ℤ)<A2.a0 n j:=by exact_mod_cast D8
  omega
 have PM:(((A2.a0 n j).toNat:ℕ):ℝ)=((A2.a0 n j:ℤ):ℝ):=by exact_mod_cast bi (fun z:ℤ=>(z:ℝ)) (Κ ö)
 set t:ℝ:=((A2.a0 n j:ℤ):ℝ)with vb;refine⟨2*(É*t)-(Ë n+É*(j:ℝ)+80*É*Ç n),?_,?_,?_⟩;·rw[PM];ring
 ·have h1:(þ n:ℝ)+(j:ℝ)+80*Ç n-2<2*t:=by linarith only[OK]
  have h2:É*((þ n:ℝ)+(j:ℝ)+80*Ç n-2)<É*(2*t):=q4 h1 gI;nlinarith only[Ie,h2]
 ·have h1:2*t≤(þ n:ℝ)+(j:ℝ)+80*Ç n:=by linarith only[rS]
  have h2:É*(2*t)≤É*((þ n:ℝ)+(j:ℝ)+80*Ç n):=È h1 gI.le;nlinarith only[Ic,h2]
lemma h_{n k:ℕ}(hk:k∈ď n){del cc qt qk Q nn:ℝ}(E6:2*cc+3*del<80*É)(w_:0≤qt)(EY:qt≤Real.exp (É*(((A2.Φ n k).toNat:ℕ):ℝ)+del*Ç n))(BK:Real.exp (É*(k:ℝ)-del*Ç n)≤qk)(hQ:(1/2)*Real.exp (-cc*Ç n)*qk≤Q)(oa:Real.exp (Ë n)≤nn):qt^2≤2*Real.exp (-cc*Ç n)*(nn*Q):=by
 obtain⟨A,hA,_,t8⟩:=mF hk;have is:=A5.jJ (f6 n) E6 w_ EY BK hQ oa hA;have rU:Real.exp A≤1:=by have:=ĉ.2 t8;simpa using this
 have xb:(0:ℝ)≤qk:=(ã _).le.trans BK;have Aw:(0:ℝ)≤Q:=Ñ (ß (ß (by norm_num) (ã _).le) xb) hQ;have Af:(0:ℝ)≤nn:=(ã _).le.trans oa;nlinarith only[is,rU,ß (ã (-cc*Ç n)).le (ß Af Aw),Af,Aw]
lemma iB{Kc del:ℝ}(R_:1≤Kc)(ö:0<80*É-3*del):∀ᶠn:ℕ in Ę,∀j∈ď n,∀qt qj Q nn:ℝ,0≤Q→Real.exp (É*(((A2.a0 n j).toNat:ℕ):ℝ)-del*Ç n)≤qt→qj≤Real.exp (É*(j:ℝ)+del*Ç n)→Q≤Kc*qj→nn≤Real.exp (Ë n)→Real.exp ((40*É-3/2*del)*Ç n)*(nn*Q)≤qt^2:=by
 have zr:(0:ℝ)<40*É-3/2*del:=by linarith
 have FM:(0:ℝ)<Kc:=ý aW R_;filter_upwards[(A5.ϯ.const_mul_atTop zr).eventually_ge_atTop (3*É+Å Kc)]with n Ly;intro j hj qt qj Q nn Aw EY UR FI oa;obtain⟨A,hA,N_,_⟩:=nh hj;set H:ℝ:=Ç n;set t:ℝ:=(((A2.a0 n j).toNat:ℕ):ℝ);have w_:(0:ℝ)≤Real.exp (É*t-del*H):=(ã _).le;have vc:Real.exp (2*(É*t)-2*(del*H))≤qt^2:=by
  have h:=ī EY EY w_ (Ñ w_ EY);calc Real.exp (2*(É*t)-2*(del*H))=Real.exp (É*t-del*H)*Real.exp (É*t-del*H):=by rw[←Ņ];ring_nf
  _≤qt*qt:=h
  _=qt^2:=by ring
 have tN:nn*Q≤Kc*Real.exp (Ë n+É*(j:ℝ)+del*H):=by
  have h1:nn*Q≤Real.exp (Ë n)*Q:=Î oa Aw;have h2:Real.exp (Ë n)*Q≤Real.exp (Ë n)*(Kc*qj):=È FI (ã _).le;have PY:(0:ℝ)≤qj:=by by_contra mI;push_neg at mI;nlinarith only[Aw,FI,mI,R_]
  have h3:Real.exp (Ë n)*(Kc*qj)≤Real.exp (Ë n)*(Kc*Real.exp (É*(j:ℝ)+del*H)):=by refine È ?_ (ã _).le;exact È UR FM.le
  calc nn*Q≤Real.exp (Ë n)*(Kc*Real.exp (É*(j:ℝ)+del*H)):=Ñ h1 (Ñ h2 h3)
  _=Kc*Real.exp (Ë n+É*(j:ℝ)+del*H):=by simp only[Ņ];ring
 have OI:Å Kc≤(2*(É*t)-2*(del*H))-((40*É-3/2*del)*H+(Ë n+É*(j:ℝ)+del*H)):=by
  have:(2*(É*t)-2*(del*H))-((40*É-3/2*del)*H+(Ë n+É*(j:ℝ)+del*H))=(40*É-3/2*del)*H+A:=by rw[hA];ring
  rw[this];linarith only[N_,Ly]
 calc Real.exp ((40*É-3/2*del)*H)*(nn*Q)≤Real.exp ((40*É-3/2*del)*H)*(Kc*Real.exp (Ë n+É*(j:ℝ)+del*H)):=È tN (ã _).le
 _=Real.exp (Å Kc+((40*É-3/2*del)*H+(Ë n+É*(j:ℝ)+del*H))):=by simp only[Ņ,lL FM];ring
 _≤Real.exp (2*(É*t)-2*(del*H)):=by refine ĉ.2 ?_;linarith only[N_,Ly,hA]
 _≤qt^2:=vc
end A7
namespace A9
lemma dU(R:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀w'∈Wv,∀p∈Č n,C*Ç n<(p.2:ℝ)-(p.1:ℝ)→‖(∫α in Ä (0:ℝ) 1,A1.Ē R w 0 0 α n p.1*A1.Ē R w' 0 0 α n p.2)-A1.ą R w 0 0*A1.ą R w' 0 0‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=A7.dU R Wu Wv
end A9
namespace B8
open A2 B4 B1 C1 A6
lemma lh(r:ℕ):∃C ρ:ℝ,0<C∧0<ρ∧ρ<1∧∀s,s≤r→∀(d M:ℕ)(w:û ℕ),w.length=d→(∀a∈w,0<a)→0<d→∀Δ:ℝ,(∀x∈A0.À w,∀y∈A0.À w,Õ x→Õ y→|x-y|≤Δ)→∀(t:ℕ→ℕ)(G:ℕ→ℝ→ℂ)(K:ℝ),0≤K→(∀i,i<s→Ô (G i))→(∀i,i<s→A2.Ģ K (fun x=>(G i x).re))→(∀i,i<s→A2.Ģ K (fun x=>(G i x).im))→d+M≤t 0→(∀i,i+1<s→t i+M≤t (i+1))→‖(∫α in A0.À w,∏i∈Æ s,G i (Ï α (t i)))-((volume (A0.À w)).toReal:ℂ)*∏i∈Æ s,∫x,G i x∂A0.Á‖≤(A0.Á (A0.À w)).toReal*2^r*(2*Å 2)*(C*ρ^M+Δ)*K^s:=by
 classical
  have H:=fun s:ℕ=>e_ s;choose Cf zX OZ y_ KY LI using H;have qp:(Æ (r+1)).Nonempty:=Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r);refine⟨∑i∈Æ (r+1),Cf i,(Æ (r+1)).sup' qp zX,Et (fun i _=>OZ i) qp,?_,?_,?_⟩;·obtain⟨i,hi⟩:=qp;exact ý (y_ i) (Eu zX hi)
  ·exact(Finset.sup'_lt_iff qp).mpr (fun i _=>KY i)
  ·intro s hs d M w Ŵ ö qu Δ Bj t G K hK vu D6 Mr h0 Ŏ;have is:=LI s d M w Ŵ ö qu Δ Bj t G K hK vu D6 Mr h0 Ŏ;refine Ñ is ?_;have Bh:(0:ℝ)≤(A0.Á (A0.À w)).toReal:=σ;have vR:(0:ℝ)≤Δ:=by
    obtain⟨β,zb,cb⟩:=Ő ö;have:=Bj β zb β zb cb cb;calc(0:ℝ)≤|β-β|:=ÿ _
    _≤Δ:=this
   have aL:s∈Æ (r+1):=ò.mpr (by omega);have Sk:Cf s≤∑i∈Æ (r+1),Cf i:=j3 (fun i _=>(OZ i).le) aL;have KX:zX s≤(Æ (r+1)).sup' qp zX:=Eu zX aL;have Pg:zX s^M≤((Æ (r+1)).sup' qp zX)^M:=c9 (y_ s).le KX M;have Bv:(0:ℝ)<∑i∈Æ (r+1),Cf i:=Et (fun i _=>OZ i) qp;have Rh:Cf s*zX s^M+Δ≤(∑i∈Æ (r+1),Cf i)*((Æ (r+1)).sup' qp zX)^M+Δ:=by have:=ī Sk Pg (c8 (y_ s).le M) Bv.le;linarith
   have WM:(2:ℝ)^s≤2^r:=by exact Ha (by norm_num) hs
   have Nb:(0:ℝ)≤Cf s*zX s^M+Δ:=by have:=ß (OZ s).le (c8 (y_ s).le M);linarith
   have tO:(0:ℝ)≤2*Å 2:=by positivity
   have OV:(0:ℝ)≤K^s:=by positivity
   calc(A0.Á (A0.À w)).toReal*2^s*(2*Å 2)*(Cf s*zX s^M+Δ)*K^s≤(A0.Á (A0.À w)).toReal*2^r*(2*Å 2)*(Cf s*zX s^M+Δ)*K^s:=by have h1:(A0.Á (A0.À w)).toReal*2^s≤(A0.Á (A0.À w)).toReal*2^r:=È WM Bh;exact Î (Î (Î h1 tO) Nb) OV
   _≤(A0.Á (A0.À w)).toReal*2^r*(2*Å 2)*((∑i∈Æ (r+1),Cf i)*((Æ (r+1)).sup' qp zX)^M+Δ)*K^s:=by refine Î (È Rh ?_) OV;positivity
lemma a1{w:û ℕ}(hw:w≠[])(ö:∀a∈w,0<a)(G:ℝ→ℂ)(vu:Ô G)(B:ℝ)(wH:0≤B)(Ks:∀α∈A0.À w,Õ α→‖G α‖≤B)(K:ℝ){β:ℝ}(zb:β∈A0.À w)(cb:Õ β)(Δ:ℝ)(Bj:∀α∈A0.À w,Õ α→|α-β|≤Δ):‖(∫α in A0.À w,G α*Ù (K*α))-Ù (K*β)*∫α in A0.À w,G α‖≤2*å*|K| *Δ*B*(volume (A0.À w)).toReal:=by
 set S:=A0.À w with pa;have xR:ü S:=A0.Ó w;have Gk:volume S<⊤:=by refine Α (Ĕ (Ġ hw ö)) ?_;rw[c_];simp
 have rp:∀ᵐα∂(volume.restrict S),α∈S∧Õ α:=by filter_upwards[ſ xR,aX (B2.Ν)]with α h1 h2;exact⟨h1,h2⟩
 haveI:fx (volume.restrict S):=⟨by rwa[ŧ]⟩;have BU:Ô fun α:ℝ=>Ù (K*α):=B1.Ź.measurable.comp (Ċ.mul lI);have xj:ť (fun α=>G α*Ù (K*α)) S volume:=by refine ē (C:=B) ((vu.mul BU).aestronglyMeasurable) ?_;filter_upwards[rp]with α Ľ;rw[ŭ,A1.ϰ,Ϝ];exact Ks α Ľ.1 Ľ.2
 have Cz:ť G S volume:=by refine ē (C:=B) (vu.aestronglyMeasurable) ?_;filter_upwards[rp]with α Ľ;exact Ks α Ľ.1 Ľ.2
 have ś:(∫α in S,G α*Ù (K*α))-Ù (K*β)*∫α in S,G α=∫α in S,G α*(Ù (K*α)-Ù (K*β)):=by rw[←ĝ,←fi xj (Cz.const_mul _)];congr 1;funext α;ring
 rw[ś];have vR:(0:ℝ)≤Δ:=Ñ (ÿ _) (Bj β zb cb);have hb:=gh (μ:=volume) (f:=fun α=>G α*(Ù (K*α)-Ù (K*β))) (s:=S) (C:=B*(2*å*|K| *Δ)) Gk ?_
 ·calc‖∫α in S,G α*(Ù (K*α)-Ù (K*β))‖≤B*(2*å*|K| *Δ)*volume.real S:=hb
  _=2*å*|K| *Δ*B*(volume S).toReal:=by rw[ħ];ring
 ·filter_upwards[rp]with α Ľ;rw[ŭ];have h1:‖G α‖≤B:=Ks α Ľ.1 Ľ.2;have h2:‖Ù (K*α)-Ù (K*β)‖≤2*å*|K| *Δ:=by
   refine Ñ (A6.oo _ _) ?_;have:|K*α-K*β|=|K| *|α-β|:=by rw[←xU,Ĳ]
   rw[this];have h3:|α-β|≤Δ:=Bj α Ľ.1 Ľ.2;calc 2*å*(|K| *|α-β|)≤2*å*(|K| *Δ):=by refine È ?_ (by positivity);exact È h3 (ÿ _)
   _=2*å*|K| *Δ:=by ring
  exact ī h1 h2 (Ī _) wH
lemma mf{w:û ℕ}(hw:w≠[])(ö:∀a∈w,0<a){α:ℝ}(Ľ:α∈A0.À w)(ć:Õ α)(m:ℕ):α∈A0.À (w.take m):=by
 have bK:α∈Ä (0:ℝ) 1:=ă hw ö Ľ ć;have BW:∀k:ℕ,A0.Ü k α∈Ä (0:ℝ) 1:=by intro k;rw[←B3.ak];exact Ş bK ć k
 rw[B3.fo _ α BW]at Ľ⊢;intro i hi;have xP:i<w.length:=by have:=hi;rw[aw]at this;omega
 rw[sI];exact Ľ i xP
lemma pt{r:ℕ}{D L:ℝ}(hL:0≤L^D){v:ϛ r→ℤ}(hv:v∈ξ r D L):∀á:ℕ,|((ų r v á:ℤ):ℝ)|≤L^D:=by
 intro á;by_cases h:á<r
 ·rw[jc r v á h];have aL:v ⟨á,h⟩∈ō D L:=by rw[ξ,jY]at hv;exact hv _
  rw[ō,Η]at aL;have h1:|v ⟨á,h⟩|≤(⌊L^D⌋₊:ℤ):=by rw[gv];omega
  have h2:((⌊L^D⌋₊:ℤ):ℝ)≤L^D:=by push_cast;exact Ω hL
  have h3:|((v ⟨á,h⟩:ℤ):ℝ)|≤((⌊L^D⌋₊:ℤ):ℝ):=by exact_mod_cast h1
  exact Ñ h3 h2
 ·have:ų r v á=0:=dif_neg h;rw[this];simpa using hL
lemma lP(r:ℕ)(D L:ℝ)(F:ℕ→ℕ→ℝ→ℂ)(c:ℕ→ℕ→ℤ→ℂ)(hc:Ŗ r D L F c){á:ℕ}(ζ:á<r):‖∫x,A8.Ū c á x∂A0.Á‖≤L^D:=by have xQ:∀ᵐx∂A0.Á,‖A8.Ū c á x‖≤L^D:=ä (fun x=>A8.ja r D L F c hc á ζ x);have h:=aP (μ:=A0.Á) xQ;simpa[ħ]using h
lemma gA(W:ĩ (û ℕ))(d:ℕ)(qu:0<d)(hW:∀w∈W,w.length=d∧∀a∈w,0<a):∑w∈W,(volume (A0.À w)).toReal≤1:=by
 classical
  have nl:(W:b0 (û ℕ)).PairwiseDisjoint (fun w=>A0.À w):=by intro x hx y hy o8;exact A0.ø (by rw[(hW x hx).1,(hW y hy).1]) ((hW x hx).2) ((hW y hy).2) o8
  have ll:∀w∈W,ü (A0.À w):=fun w _=>A0.Ó w;have vY:∑w∈W,volume (A0.À w)=volume (⋃w∈W,A0.À w):=(fh nl ll).symm;have a':(⋃w∈W,A0.À w)⊆Ą (0:ℝ) 1:=by
   refine k2 (fun w hw=>?_);have mG:w≠[]:=by intro ev;have:=(hW w hw).1;rw[ev]at this;simp at this;omega
   exact B1.Ġ mG (hW w hw).2
  have k6:volume (⋃w∈W,A0.À w)≤1:=by refine Ñ (Ĕ a') ?_;rw[c_];simp
  have fb:∀w∈W,volume (A0.À w)≠⊤:=by intro w hw;refine ϖ q9 ?_;exact Ñ (Ĕ (Set.subset_biUnion_of_mem hw)) k6
  calc∑w∈W,(volume (A0.À w)).toReal=(∑w∈W,volume (A0.À w)).toReal:=(lH fb).symm
  _≤(1:ℝ≥0∞).toReal:=by refine κ q9 ?_;rw[vY];exact k6
  _=1:=by simp
lemma fA(W:ĩ (û ℕ))(d:ℕ)(hW:∀w∈W,w.length=d∧∀a∈w,0<a):∑w∈W,(A0.Á (A0.À w)).toReal≤1:=by
 classical
  have nl:(W:b0 (û ℕ)).PairwiseDisjoint (fun w=>A0.À w):=by intro x hx y hy o8;exact A0.ø (by rw[(hW x hx).1,(hW y hy).1]) ((hW x hx).2) ((hW y hy).2) o8
  have ll:∀w∈W,ü (A0.À w):=fun w _=>A0.Ó w;have vY:∑w∈W,A0.Á (A0.À w)=A0.Á (⋃w∈W,A0.À w):=(fh nl ll).symm;have k6:A0.Á (⋃w∈W,A0.À w)≤1:=prob_le_one;have fb:∀w∈W,A0.Á (A0.À w)≠⊤:=fun w _=>SQ _ _;calc∑w∈W,(A0.Á (A0.À w)).toReal=(∑w∈W,A0.Á (A0.À w)).toReal:=(lH fb).symm
  _≤(1:ℝ≥0∞).toReal:=by refine κ q9 ?_;rw[vY];exact k6
  _=1:=by simp
lemma k_{M:Type*}[CommMonoid M](s:ĩ ℕ)(f:ℕ→M):∏i:ϛ s.card,f (s.orderEmbOfFin rfl i)=∏á∈s,f á:=by
 classical
  refine Finset.prod_bij (fun i _=>s.orderEmbOfFin rfl i) ?_ ?_ ?_ ?_;·intro i _;exact vE s rfl i
  ·intro i _ i' _ h;exact(s.orderEmbOfFin rfl).injective h
  ·intro á ζ;have:á∈eX (s.orderEmbOfFin rfl):=by rw[Finset.range_orderEmbOfFin];exact ζ
   obtain⟨i,hi⟩:=this;exact⟨i,tv i,hi⟩
  ·intro i _;rfl
set_option maxHeartbeats 1600000 in lemma oS(n js km kp:ℕ){C₀ c₀:ℝ}(E_:0<km)(jh:js≤km)(jg:km≤kp)(G7:volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(kp:ℝ)-(1/2:ℝ)*Ç n)≤(Ö α kp:ℝ)∧(Ö α kp:ℝ)≤Real.exp (É*(kp:ℝ)+(1/2:ℝ)*Ç n))}≤C₀*Real.exp (-c₀*Ò (Ë n))):∑z∈(A6.ũ n js km kp (1/2)).image (fun w=>w.take km),(volume (A0.À z\⋃w∈(A6.ũ n js km kp (1/2)).filter (fun w=>w.take km=z),A0.À w)).toReal≤C₀*Real.exp (-c₀*Ò (Ë n)):=by
 set W:=A6.ũ n js km kp (1/2)with zB;set Z:=W.image (fun w=>w.take km)with qv;have p6:0<kp:=by omega
 have Ţ:∀w∈W,w.length=kp∧∀a∈w,0<a:=A6.bC;have tX:∀w∈W,w≠[]:=by intro w hw ev;have:=(Ţ w hw).1;rw[ev]at this;simp at this;omega
 have Ϣ:∀z∈Z,z.length=km∧∀a∈z,0<a:=by
  intro z hz;rw[qv]at hz;obtain⟨jE,f5,rfl⟩:=Ů.mp hz;constructor;·rw[aw,(Ţ jE f5).1];omega
  ·intro a ha;exact(Ţ jE f5).2 a (df ha)
 have qW:∀z∈Z,∃jE∈W,z=jE.take km:=by intro z hz;rw[qv]at hz;obtain⟨jE,f5,rfl⟩:=Ů.mp hz;exact⟨jE,f5,rfl⟩
 have Dg:∀z∈Z,z≠[]:=by intro z hz ev;have:=(Ϣ z hz).1;rw[ev]at this;simp at this;omega
 have vV:∀z∈Z,volume (A0.À z)<⊤:=by intro z hz;refine Α (Ĕ (B1.Ġ (Dg z hz) (Ϣ z hz).2)) ?_;rw[c_];simp
 set Ez:û ℕ→b0 ℝ:=fun z=>A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w with t6;have JE:∀z,ü (Ez z):=by intro z;rw[t6];refine Os (A0.Ó z) ?_;refine kI _ ?_;intro w _;exact A0.Ó w
 have JF:(Z:b0 (û ℕ)).PairwiseDisjoint Ez:=by
  intro x hx y hy o8;have rR:=Ō.mp hx;have sW:=Ō.mp hy;refine yZ ?_ ?_ (A0.ø (by rw[(Ϣ x rR).1,(Ϣ y sW).1]) ((Ϣ x rR).2) ((Ϣ y sW).2) o8);·rw[t6];exact g_
  ·rw[t6];exact g_
 have N0:∀z∈Z,volume (Ez z)≠⊤:=by intro z hz;rw[t6];exact ϖ (vV z hz).ne (Ĕ g_)
 have NY:∑z∈Z,volume (Ez z)=volume (⋃z∈Z,Ez z):=(fh JF (fun z _=>JE z)).symm;set un:b0 ℝ:={α∈Ä (0:ℝ) 1|¬(Real.exp (É*(kp:ℝ)-(1/2:ℝ)*Ç n)≤(Ö α kp:ℝ)∧(Ö α kp:ℝ)≤Real.exp (É*(kp:ℝ)+(1/2:ℝ)*Ç n))}with JK;have H6:volume {α:ℝ|¬Õ α}=0:=by
  have rT:{α:ℝ|¬Õ α}=eX ((↑):ℚ→ℝ):=by ext x;simp[Õ]
  rw[rT];exact(ϊ _).measure_zero volume
 have tT:(⋃z∈Z,Ez z)⊆un∪{α:ℝ|¬Õ α}:=by
  intro α Ľ;obtain⟨z,rl,Ld⟩:=tc.mp Ľ;rw[t6]at Ld;obtain⟨z6,K_⟩:=Ld;by_cases ć:Õ α
  ·left;have bK:α∈Ä (0:ℝ) 1:=ă (Dg z rl) (Ϣ z rl).2 z6 ć;rw[JK];refine⟨bK,fun w5=>?_⟩;obtain⟨jE,f5,Ge⟩:=qW z rl;have ID:(Ö α js:ℝ)=(Ļ (z.take js):ℝ):=A6.ķ (Ϣ z rl).1 (Ϣ z rl).2 z6 ć E_ jh;have IC:(Ö α km:ℝ)=(Ļ z:ℝ):=by have h1:=A6.ķ (Ϣ z rl).1 (Ϣ z rl).2 z6 ć E_ (fT km);rwa[xX (gt (Ϣ z rl).1)]at h1
   have EO:z.take js=jE.take js:=by rw[Ge,dS];congr 1;omega
   have Lr:=(A6.ş.mp f5).2.1;have Lq:=(A6.ş.mp f5).2.2.1;have HF:Real.exp (É*(js:ℝ)-1/2*Ç n)≤(Ö α js:ℝ)∧(Ö α js:ℝ)≤Real.exp (É*(js:ℝ)+1/2*Ç n):=by rw[ID,EO];exact Lr
   have Py:(Ö α km:ℝ)≤Real.exp (É*(km:ℝ)+1/2*Ç n):=by rw[IC,Ge];exact Lq
   obtain⟨Mb,E5⟩:=A6.eK (n:=n) jh jg bK ć HF Py w5;have Hx:(ŉ α kp).take km=z:=by rw[A6.jm α jg];exact(gc (Ϣ z rl).1 (Ŀ bK ć z6)).symm
   exact K_ (tc.mpr ⟨ŉ α kp,Ú.mpr ⟨Mb,Hx⟩,E5⟩)
  ·right;exact ć
 have FB:volume un≠⊤:=by refine ϖ ?_ (Ĕ (fun x hx=>hx.1));rw[Ι];simp
 have Il:volume (⋃z∈Z,Ez z)≤volume un:=by
  calc volume (⋃z∈Z,Ez z)≤volume (un∪{α:ℝ|¬Õ α}):=Ĕ tT
  _≤volume un+volume {α:ℝ|¬Õ α}:=eE _ _
  _=volume un:=by rw[H6,kt]
 simp only[Measure.real]at G7;calc∑z∈Z,(volume (Ez z)).toReal=(∑z∈Z,volume (Ez z)).toReal:=(lH N0).symm
 _≤(volume un).toReal:=by refine κ FB ?_;rw[NY];exact Il
 _≤C₀*Real.exp (-c₀*Ò (Ë n)):=G7
set_option maxHeartbeats 3200000 in lemma pS(r:ℕ)(D:ℝ)(hD:0<D)(Cu fW:ℝ)(TO:0<Cu)(cx:0<fW)(cT:fW<1)(C₀ c₀:ℝ)(oc:0<C₀)(QY:0<c₀)(n:ℕ)(HI:∀s,s≤r→∀(d M:ℕ)(w:û ℕ),w.length=d→(∀a∈w,0<a)→0<d→∀Δ:ℝ,(∀x∈A0.À w,∀y∈A0.À w,Õ x→Õ y→|x-y|≤Δ)→∀(t:ℕ→ℕ)(G:ℕ→ℝ→ℂ)(K:ℝ),0≤K→(∀i,i<s→Ô (G i))→(∀i,i<s→A2.Ģ K (fun x=>(G i x).re))→(∀i,i<s→A2.Ģ K (fun x=>(G i x).im))→d+M≤t 0→(∀i,i+1<s→t i+M≤t (i+1))→‖(∫α in A0.À w,∏i∈Æ s,G i (Ï α (t i)))-((volume (A0.À w)).toReal:ℂ)*∏i∈Æ s,∫x,G i x∂A0.Á‖≤(A0.Á (A0.À w)).toReal*2^r*(2*Å 2)*(Cu*fW^M+Δ)*K^s)(qX:∀jj:ℕ,jj≤2*þ n→volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(jj:ℝ)-(1/2:ℝ)*Ç n)≤(Ö α jj:ℝ)∧(Ö α jj:ℝ)≤Real.exp (É*(jj:ℝ)+(1/2:ℝ)*Ç n))}≤C₀*Real.exp (-c₀*Ò (Ë n)))(FV:∀α:ℝ,α∈Ä (0:ℝ) 1→Õ α→∀j:ℕ→ℕ,ao n r j→∀vv:ℕ→ℤ,(∀á,|(vv á:ℝ)|≤(Ë n)^D)→∀s:ℕ,s<r→vv s≠0→(Ö α (j s):ℝ)/2≤|((B0.ch α j vv s:ℤ):ℝ)|∧|((B0.ch α j vv s:ℤ):ℝ)|≤2*(Ë n)^D*(Ö α (j s):ℝ))(tj:1≤n)(nz:1≤Ë n)(pI:1≤Ç n)(Kq:(Ë n)^D≤Real.exp (Ç n))(Ih:40*Ç n≤(þ n:ℝ)):∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,∀c:ℕ→ℕ→ℤ→ℂ,Ŗ r D (Ë n) F c→∀v∈ξ r D (Ë n),v≠0→∃jW jV:ℂ,‖Ŷ n r j c v-jW‖≤((Ë n)^D)^r*(3*(C₀*Real.exp (-c₀*Ò (Ë n))))∧‖jW-jV‖≤((Ë n)^D)^r*((8*å+2^(2*r+1)*Å 2)*Real.exp (-Ç n)+2^(2*r+1)*Å 2*Cu*fW^⌊100*Ç n⌋₊+C₀*Real.exp (-c₀*Ò (Ë n)))∧‖jV‖≤((Ë n)^D)^r*(14*Real.exp (-Ç n)):=by
 classical
  intro j hj F c hc v hv AU;obtain⟨sF,Kg,Lx⟩:=oA AU;set s:ℕ:=(sF:ℕ)with BB;have hs:s<r:=sF.isLt;have w6:∀á:ϛ r,s<(á:ℕ)→v á=0:=fun á h=>Lx á (Fin.lt_def.mpr h);set js:ℕ:=j s with tk;have vp:js∈ď n:=hj.1.2.2 s hs;obtain⟨Te,FW,E'⟩:=Ú.mp vp;have gI:(0:ℝ)<É:=A1.ϡ;have AV:=A1.d2;have ox:(0:ℝ)≤Ç n:=Ñ ľ pI;set HH:ℝ:=Ç n with TL;set LL:ℝ:=Ë n with Wd;set K:ℝ:=(Ë n)^D with rq;have TI:(1:ℝ)≤K:=dR nz hD.le;have yL:(0:ℝ)<K:=ý aW TI;set km:ℕ:=(A2.Φ n js).toNat with E9;set kp:ℕ:=(A2.a0 n js).toNat with E8;have Qp:(0:ℝ)<((A2.Φ n js:ℤ):ℝ):=by have h1:=A7.il vp;nlinarith only[FW,pI,cx,cT,h1]
  have xh:((km:ℕ):ℝ)=((A2.Φ n js:ℤ):ℝ):=by
   rw[E9];have h0:(0:ℤ)≤A2.Φ n js:=by exact_mod_cast Qp.le
   exact_mod_cast bi (fun z:ℤ=>(z:ℝ)) (Κ h0)
  have In:(0:ℝ)<((A2.a0 n js:ℤ):ℝ):=by
   have h1:A2.č n js+40*Ç n-1<((A2.a0 n js:ℤ):ℝ):=ϣ _;have h2:(js:ℝ)≤A2.č n js:=by
    rw[A2.č];have:(js:ℝ)≤(þ n:ℝ):=by linarith only[ox,cx,cT,pI,E']
    linarith
   nlinarith only[FW,pI,cx,cT,h1,h2]
  have nk:((kp:ℕ):ℝ)=((A2.a0 n js:ℤ):ℝ):=by
   rw[E8];have h0:(0:ℤ)≤A2.a0 n js:=by exact_mod_cast In.le
   exact_mod_cast bi (fun z:ℤ=>(z:ℝ)) (Κ h0)
  have Cx:(km:ℝ)≤((þ n:ℝ)+(js:ℝ))/2-40*HH:=by rw[xh];have:=A7.qo n js;rw[A2.č]at this;exact this
  have Ct:(kp:ℝ)≤((þ n:ℝ)+(js:ℝ))/2+40*HH:=by rw[nk];have:=A7.kW n js;rw[A2.č]at this;exact this
  have tQ:((þ n:ℝ)+(js:ℝ))/2+40*HH-1<(kp:ℝ):=by rw[nk];have h1:A2.č n js+40*Ç n-1<((A2.a0 n js:ℤ):ℝ):=ϣ _;rw[A2.č]at h1;exact h1
  have Iq:js+1<km:=A7.j7 vp (by linarith only[cx,cT,pI]);have Qo:km<kp:=by
   have gH:(km:ℝ)<(kp:ℝ):=by nlinarith only[Cx,tQ,pI,cx,cT]
   exact_mod_cast gH
  have p6:0<kp:=by omega
  have Cv:kp≤2*þ n:=by
   have Kl:(js:ℝ)≤(þ n:ℝ):=by linarith only[ox,cx,cT,pI,E']
   have gH:(kp:ℝ)≤((2*þ n:ℕ):ℝ):=by push_cast;nlinarith only[Ct,Ih,cx,cT,pI,FW,E']
   exact_mod_cast gH
  have Ik:É*(þ n:ℝ)≤LL:=by
   have h1:((þ n:ℕ):ℝ)≤LL/É:=by rw[show þ n=⌊Ë n/É⌋₊from rfl];exact Ω (by positivity)
   calc É*(þ n:ℝ)≤É*(LL/É):=by exact È h1 gI.le
   _=LL:=by field_simp
  have Cp:LL-É<É*(þ n:ℝ):=by
   have h1:LL/É<(þ n:ℝ)+1:=by rw[show þ n=⌊Ë n/É⌋₊from rfl];exact Ĩ _
   have h2:É*(LL/É)=LL:=by field_simp
   nlinarith only[q4 h1 gI,h2,h1,gI]
  have GA:((n:ℕ):ℝ)=Real.exp LL:=by rw[Wd,show Ë n=Å (n:ℝ)from rfl,lL];exact_mod_cast ý sg (by exact_mod_cast tj)
  set W:ĩ (û ℕ):=A6.ũ n js km kp (1/2)with zB;have Ţ:∀w∈W,w.length=kp∧∀a∈w,0<a:=A6.bC;have jh:js≤km:=by omega
  have jg:km≤kp:=by omega
  have tN:(volume (Ä (0:ℝ) 1\⋃w∈W,A0.À w)).toReal≤3*(C₀*Real.exp (-c₀*Ò (Ë n))):=A6.ar n qX jh jg Cv;have Jk:∀u:û ℕ,u≠[]→(∀a∈u,0<a)→(∀á,á≤ s→j á≤u.length)→∃Q:ℤ,∀α∈A0.À u,Õ α→B0.ch α j (ų r v) s=Q:=fun u h1 h2 h3=>qb r v j s u h1 h2 h3;set uS:û ℕ→ℤ:=fun u=>if h:u≠[]∧(∀a∈u,0<a)∧(∀á,á≤ s→j á≤u.length)then Classical.choose (Jk u h.1 h.2.1 h.2.2)else 0 with FJ;have NA:∀(u:û ℕ)(h1:u≠[])(h2:∀a∈u,0<a)(h3:∀á,á≤ s→j á≤u.length),∀α∈A0.À u,Õ α→B0.ch α j (ų r v) s=uS u:=by
   intro u h1 h2 h3 α Ľ ć;have sz:uS u=Classical.choose (Jk u h1 h2 h3):=by rw[FJ];exact ks ⟨h1,h2,h3⟩
   rw[sz];exact W' (Jk u h1 h2 h3) α Ľ ć
  have vj:∀a b:ℕ,a≤b→b<r→j a≤j b:=by
   intro a b ny Nc;rcases SO ny with rfl|h;·exact mY
   ·exact(hj.1.2.1 a b h Nc).le
  have v_:∀á:ℕ,á≤ s→j á≤js:=fun á h=>vj á s h hs;set M:ℕ:=⌊100*Ç n⌋₊with hM;have Dr:(M:ℝ)≤100*HH:=by rw[hM,TL];exact Ω (by positivity)
  set zM:ĩ ℕ:=(Æ r).filter (fun á=>j á<km)with Dn;set ck:ĩ ℕ:=(Æ r).filter (fun á=>¬j á<km)with pJ;have vx:∀á∈ck,s<á:=by intro á ζ;rw[pJ,Ú]at ζ;by_contra k6;push_neg at k6;have h1:j á≤js:=v_ á k6;exact ζ.2 (by omega)
  have Dz:∀á∈ck,kp+M≤j á:=by
   intro á ζ;have D8:=vx á ζ;rw[pJ,Ú,ò]at ζ;have Tk:km≤j á:=by omega
   have MT:=A2.kd n r j hj pI s á D8 ζ.1;rcases MT with qU|zq
   ·exfalso;have h1:(j á:ℝ)<(km:ℝ):=by rw[xh];nlinarith only[pI,cx,cT,qU]
    have:j á<km:=by exact_mod_cast h1
    omega
   ·have h2:((kp+M:ℕ):ℝ)≤(j á:ℝ):=by push_cast;rw[←nk]at zq;nlinarith only[Dr,zq]
    exact_mod_cast h2
  have IQ:zM.card+ck.card=r:=by rw[Dn,pJ];rw[Finset.card_filter_add_card_filter_not];exact Ϯ r
  have vy:ck.card≤r:=by omega
  set P:ℂ:=∏á∈ck,∫x,A8.Ū c á x∂A0.Á with ob;have wg:‖P‖≤K^ck.card:=by
   rw[ob];calc‖∏á∈ck,∫x,A8.Ū c á x∂A0.Á‖=∏á∈ck,‖∫x,A8.Ū c á x∂A0.Á‖:=AX _ _
   _≤∏FZ∈ck,K:=by
    refine ς (fun á _=>Ī _) (fun á ζ=>?_);have sv:á<r:=by have:=(Ú.mp (pJ▸ζ)).1;exact ò.mp this
    exact lP r D (Ë n) F c hc sv
   _=K^ck.card:=by rw[Λ]
  set qE:û ℕ→ℂ:=fun u=>∏á∈zM,c á (u.getD (j á) 1) (ų r v á)with JL;have wk:∀u:û ℕ,‖qE u‖≤K^zM.card:=by
   intro u;rw[JL];calc‖∏á∈zM,c á (u.getD (j á) 1) (ų r v á)‖=∏á∈zM,‖c á (u.getD (j á) 1) (ų r v á)‖:=AX _ _
   _≤∏FZ∈zM,K:=by
    refine ς (fun á _=>Ī _) (fun á ζ=>?_);have sv:á<r:=by have:=(Ú.mp (Dn▸ζ)).1;exact ò.mp this
    exact A8.jA r D (Ë n) F c hc á sv _ _
   _=K^zM.card:=by rw[Λ]
  have pH:K^zM.card*K^ck.card=K^r:=by rw[←pow_add,IQ]
  set Z:ĩ (û ℕ):=W.image (fun w=>w.take km)with qv;set kO:û ℕ→ℝ→ℂ:=fun u α=>Ù ((n:ℝ)*((uS (u.take (js+1)):ℤ):ℝ)*α)with ti;set jW:ℂ:=∑w∈W,∫α in A0.À w,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*kO w α with xu;set jV:ℂ:=∑z∈Z,(qE z*P)*∫α in A0.À z,kO z α with xt;have tX:∀w∈W,w≠[]:=by intro w hw ev;have:=(Ţ w hw).1;rw[ev]at this;simp at this;omega
  have yG:∀w∈W,∀m:ℕ,∀a∈w.take m,0<a:=by intro w hw m a ha;exact(Ţ w hw).2 a (df ha)
  have RE:∀w∈W,∀á,á≤ s→j á≤(w.take (js+1)).length:=by
   intro w hw á ζ;have h1:(w.take (js+1)).length=js+1:=by rw[aw,(Ţ w hw).1];omega
   rw[h1];exact Ñ (v_ á ζ) (by omega)
  have At:∀w∈W,w.take (js+1)≠[]:=by
   intro w hw ev;have h1:(w.take (js+1)).length=js+1:=by rw[aw,(Ţ w hw).1];omega
   rw[ev]at h1;simp at h1
  have CF:∀w∈W,∀α∈A0.À w,Õ α→B0.ch α j (ų r v) s=uS (w.take (js+1)):=by intro w hw α Ľ ć;have qS:α∈A0.À (w.take (js+1)):=mf (tX w hw) (Ţ w hw).2 Ľ ć (js+1);exact NA (w.take (js+1)) (At w hw) (yG w hw (js+1)) (RE w hw) α qS ć
  have Ai:∀á:ℕ,|((ų r v á:ℤ):ℝ)|≤(Ë n)^D:=pt (by positivity) hv;have Ah:ų r v s≠0:=by rw[BB,jc r v (sF:ℕ) sF.isLt];simpa using Kg
  refine⟨jW,jV,?_,?_,?_⟩
  ·have QZ:=j_ n r D j F c hc v s hs w6 W kp p6 Ţ (3*(C₀*Real.exp (-c₀*Ò (Ë n)))) tN;have FD:jW=∑w∈W,∫α in A0.À w,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*Ù ((n:ℝ)*((B0.ch α j (ų r v) s:ℤ):ℝ)*α):=by rw[xu];refine â rfl (fun w hw=>?_);refine Ď ?_;have xR:ü (A0.À w):=A0.Ó w;filter_upwards[ſ xR,aX (B2.Ν)]with α h1 h2;rw[ti];rw[CF w hw α h1 h2]
   rw[FD];exact QZ
  ·have E4:0<n:=tj;set Δ:ℝ:=Real.exp (Ç n-2*É*(kp:ℝ))with rQ;have vR:(0:ℝ)<Δ:=ã _;have Gd:Δ≤Real.exp (-Ç n):=by
    rw[rQ];refine ĉ.mpr ?_;have h1:É*(þ n:ℝ)+É*(js:ℝ)+80*É*HH-2*É<2*É*(kp:ℝ):=by nlinarith only[tQ,gI]
    have h2:(0:ℝ)≤É*(þ n:ℝ):=by positivity
    have h3:(0:ℝ)≤É*(js:ℝ):=by positivity
    nlinarith only[AV.1,AV.2,pI,cx,cT,FW,E',tQ,AV]
   have zc:∀w∈W,∀x∈A0.À w,∀y∈A0.À w,Õ x→Õ y→|x-y|≤Δ:=by
    intro w hw x hx y hy Fb Is;have w3:x∈Ä (0:ℝ) 1:=ă (tX w hw) (Ţ w hw).2 hx Fb;have sw:y∈Ä (0:ℝ) 1:=ă (tX w hw) (Ţ w hw).2 hy Is;have mH:∀i,i<kp→ç x i=ç y i:=by
     intro i hi;have xP:i<w.length:=by rw[(Ţ w hw).1];exact hi
     rw[Ŀ w3 Fb hx i xP,Ŀ sw Is hy i xP]
    have xa:=((A6.er p6 jh jg w hw x hx Fb).2.2).1;have kD:=eO w3 sw Fb Is kp mH;have rD:(0:ℝ)<Real.exp (É*(kp:ℝ)-1/2*Ç n):=ã _;have uK:(0:ℝ)<(Ö x kp:ℝ):=ý rD xa;have vc:Real.exp (É*(kp:ℝ)-1/2*Ç n)^2≤(Ö x kp:ℝ)^2:=by exact c9 rD.le xa 2
    have tK:Real.exp (É*(kp:ℝ)-1/2*Ç n)^2=Real.exp (2*É*(kp:ℝ)-Ç n):=by rw[sq,←Ņ];ring_nf
    have ye:Δ=(Real.exp (2*É*(kp:ℝ)-Ç n))⁻¹:=by rw[rQ,←KG];congr 1;ring
    calc|x-y|≤1/(Ö x kp:ℝ)^2:=by rw[ϭ (by positivity)];exact kD
    _≤1/Real.exp (2*É*(kp:ℝ)-Ç n):=by refine ϒ (by positivity) ?_;rw[←tK];exact vc
    _=Δ:=by rw[ye,ko]
   have yu:∀(l:û ℕ)(m i:ℕ),i< m→(l.take m).getD i 1=l.getD i 1:=by
    intro l m i Mr;by_cases h:i<l.length
    ·have h1:i<(l.take m).length:=by rw[aw];omega
     rw[fH l 1 h,fH _ 1 h1,sI]
    ·push_neg at h;have h1:(l.take m).length≤ i:=by rw[aw];omega
     rw[zS l 1 (by omega),zS _ 1 h1]
   have Az:∀w∈W,qE (w.take km)=qE w:=by intro w hw;rw[JL];refine ė rfl (fun á ζ=>?_);have wX:=ζ;rw[Dn]at wX;have Be:j á<km:=(Ú.mp wX).2;rw[yu w km (j á) Be]
   have Ae:∀w∈W,kO (w.take km)=kO w:=by
    intro w hw;funext α;simp only[ti];have Lw:(w.take km).take (js+1)=w.take (js+1):=by rw[dS];congr 1;omega
    rw[Lw]
   have CL:∀i:ϛ ck.card,(ck.orderEmbOfFin rfl i:ℕ)∈ck:=fun i=>vE ck rfl i;have wh:∀á∈ck,á<r:=by intro á ζ;rw[pJ]at ζ;exact ò.mp (Ú.mp ζ).1
   have tm:∀i:ϛ ck.card,(ck.orderEmbOfFin rfl i:ℕ)<r:=fun i=>wh _ (CL i);set tt:ℕ→ℕ:=fun i=>if h:i<ck.card then j (ck.orderEmbOfFin rfl ⟨i,h⟩)else kp+M+i with yg;set GG:ℕ→ℝ→ℂ:=fun i=>if h:i<ck.card then A8.Ū c (ck.orderEmbOfFin rfl ⟨i,h⟩)else fun _=>1 with t5;have PK:kp+M≤tt 0:=by
    rw[yg];by_cases h:0<ck.card;·simp only[ks h];exact Dz _ (CL ⟨0,h⟩)
    ·simp only[dif_neg h];omega
   have HJ:∀i,i+1<ck.card→tt i+M≤tt (i+1):=by
    intro i CE;have hi:i<ck.card:=by omega
    rw[yg];simp only[ks hi,ks CE];have vh:(ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ)<(ck.orderEmbOfFin rfl ⟨i+1,CE⟩:ℕ):=by
     have h1:(⟨i,hi⟩:ϛ ck.card)<⟨i+1,CE⟩:=by rw[Fin.mk_lt_mk];omega
     exact(ck.orderEmbOfFin rfl).strictMono h1
    have Ry:(ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ)+1<r:=by have:=tm ⟨i+1,CE⟩;omega
    have eg:=hj.2.1 (ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ) Ry;have dL:=vj ((ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ)+1) (ck.orderEmbOfFin rfl ⟨i+1,CE⟩:ℕ) (by omega) (tm _);have gH:((j (ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ)+M:ℕ):ℝ)≤(j ((ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ)+1):ℝ):=by push_cast;nlinarith only[Dr,eg,ox,hi,cx,cT,pI]
    have h2:j (ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ)+M≤j ((ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ)+1):=by exact_mod_cast gH
    omega
   have FP:∀i,i<ck.card→Ô (GG i):=by intro i hi;rw[t5];simp only[ks hi];exact(ad (f:=fun a:ℕ=>c (ck.orderEmbOfFin rfl ⟨i,hi⟩:ℕ) a 0)).comp (A1.ĵ 0)
   have NS:∀i,i<ck.card→A2.Ģ (2*K) (fun x=>((GG i) x).re):=by intro i hi;rw[t5];simp only[ks hi];exact C5.pk r D (Ë n) (by positivity) F c hc _ (tm ⟨i,hi⟩)
   have NT:∀i,i<ck.card→A2.Ģ (2*K) (fun x=>((GG i) x).im):=by intro i hi;rw[t5];simp only[ks hi];exact C5.pl r D (Ë n) (by positivity) F c hc _ (tm ⟨i,hi⟩)
   have FO:∀α:ℝ,(∏i∈Æ ck.card,GG i (Ï α (tt i)))=∏á∈ck,A8.Ū c á (Ï α (j á)):=by intro α;rw[←ϔ (fun i=>GG i (Ï α (tt i))) ck.card];rw[←k_ ck (fun á=>A8.Ū c á (Ï α (j á)))];refine ė rfl (fun i _=>?_);simp only[t5,yg,ks i.isLt,XB]
   have JB:(∏i∈Æ ck.card,∫x,GG i x∂A0.Á)=P:=by rw[ob];rw[←ϔ (fun i=>∫x,GG i x∂A0.Á) ck.card];rw[←k_ ck (fun á=>∫x,A8.Ū c á x∂A0.Á)];refine ė rfl (fun i _=>?_);simp only[t5,ks i.isLt,XB]
   set ry:ℂ:=∑w∈W,(qE w*P)*∫α in A0.À w,kO w α with vr;have ym:∀w:û ℕ,∀α:ℝ,kO w α=Ù (((n:ℝ)*((uS (w.take (js+1)):ℤ):ℝ))*α):=by intro w α;rw[ti]
   have ES:∀w∈W,‖(∫α in A0.À w,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*kO w α)-(qE w*P)*∫α in A0.À w,kO w α‖≤K^r*(8*å*Real.exp (-Ç n)*(volume (A0.À w)).toReal+2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*(A0.Á (A0.À w)).toReal):=by
    intro w hw;have mG:=tX w hw;have ml:=(Ţ w hw).2;have Bo:=(Ţ w hw).1;obtain⟨β,zb,cb⟩:=Ő ml;set S:=A0.À w with pa;have xR:ü S:=A0.Ó w;set KK:ℝ:=(n:ℝ)*((uS (w.take (js+1)):ℤ):ℝ)with Jv;set vw:ℝ:=(volume S).toReal with vU;set mw:ℝ:=(A0.Á S).toReal with H9;have Uw:0≤vw:=σ;have U9:0≤ mw:=σ;set oD:ℝ→ℂ:=fun α=>∏á∈ck,A8.Ū c á (Ï α (j á))with rr;have yM:Ô oD:=by rw[rr];refine Ϥ _ (fun á ζ=>?_);exact((ad (f:=fun a:ℕ=>c á a 0)).comp (A1.ĵ 0)).comp (ŷ (j á))
    have Dy:∀α:ℝ,‖oD α‖≤K^ck.card:=by
     intro α;rw[rr];calc‖∏á∈ck,A8.Ū c á (Ï α (j á))‖=∏á∈ck,‖A8.Ū c á (Ï α (j á))‖:=AX _ _
     _≤∏FZ∈ck,K:=by refine ς (fun á _=>Ī _) (fun á ζ=>?_);exact A8.ja r D (Ë n) F c hc á (wh á ζ) _
     _=K^ck.card:=by rw[Λ]
    have ve:kO w=fun α=>Ù (KK*α):=by funext α;exact ym w α
    have yk:∀f:ℕ→ℂ,∏á∈Æ r,f á=(∏á∈zM,f á)*∏á∈ck,f á:=by intro f;rw[Dn,pJ];exact(Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have Rq:∀ᵐα∂(volume.restrict S),(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))=qE w*oD α:=by
     filter_upwards[ſ xR,aX (B2.Ν)]with α Ľ ć;have bK:α∈Ä (0:ℝ) 1:=ă mG ml Ľ ć;have h1:(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))=∏á∈Æ r,c á (ç α (j á)) (ų r v á):=by rw[←ϔ (fun á=>c á (ç α (j á)) (ų r v á)) r];exact ė rfl (fun á _=>by rw[su])
     rw[h1,yk (fun á=>c á (ç α (j á)) (ų r v á))];congr 1
     ·rw[JL];refine ė rfl (fun á ζ=>?_);have wX:=ζ;rw[Dn]at wX;have Be:j á<km:=(Ú.mp wX).2;have y9:j á<w.length:=by rw[Bo];omega
      rw[Ŀ bK ć Ľ (j á) y9,fH w 1 y9]
     ·rw[rr];refine ė rfl (fun á ζ=>?_);have D8:=vx á ζ;have sv:=wh á ζ;have eN:ų r v á=0:=by rw[jc r v á sv];exact w6 ⟨á,sv⟩ D8
      rw[eN];show c á (ç α (j á)) 0=c á (ç (Ï α (j á)) 0) 0;rw[A7.bA α (j á) 0,y1]
    have Jy:(∫α in S,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*kO w α)=qE w*∫α in S,oD α*kO w α:=by rw[←ĝ];refine Ď ?_;filter_upwards[Rq]with α Ľ;rw[Ľ];ring
    have sV:β∈S:=zb;have Lf:∀α∈S,Õ α→|α-β|≤Δ:=fun α Ľ ć=>zc w hw α Ľ β sV ć cb;have H1:=a1 mG ml oD yM (K^ck.card) (by positivity) (fun α Ľ ć=>Dy α) KK sV cb Δ Lf;rw[←pa]at H1;rw[←vU]at H1;have BS:=a1 mG ml (fun _=>(1:ℂ)) Ċ 1 ľ (fun α _ _=>by simp) KK sV cb Δ Lf;rw[←pa]at BS;rw[←vU]at BS;have BX:(∫α in S,(1:ℂ)*Ù (KK*α))=∫α in S,Ù (KK*α):=by refine Ď (ä (fun α=>?_));simp only[ŵ]
    have VH:(∫SH in S,(1:ℂ))=((vw:ℝ):ℂ):=by rw[dH,vU];simp[ħ,iC]
    rw[BX,VH]at BS;simp only[Ϝ]at BS;have zl:=HI ck.card vy kp M w Bo ml p6 Δ (zc w hw) tt GG (2*K) (by positivity) FP NS NT PK HJ;rw[←pa]at zl;rw[←vU,←H9]at zl;have Cc:(∫α in S,∏i∈Æ ck.card,GG i (Ï α (tt i)))=∫α in S,oD α:=by refine Ď (ä (fun α=>?_));simp only[rr];exact FO α
    rw[Cc,JB]at zl;have RS:|((uS (w.take (js+1)):ℤ):ℝ)|≤2*K*Real.exp (É*(js:ℝ)+1/2*Ç n):=by
     have Ky:=(FV β (ă mG ml sV cb) cb j hj (ų r v) Ai s hs Ah).2;rw[CF w hw β sV cb]at Ky;refine Ñ Ky ?_;have bh:(Ö β js:ℝ)=(Ļ (w.take js):ℝ):=by have:=A6.ķ Bo ml sV cb p6 (Ñ jh jg);rw[tk];exact this
     have OC:=(A6.ş.mp hw).2.1.2;rw[tk]at bh;rw[bh];have OW:(0:ℝ)≤2*K:=by positivity
     calc 2*(Ë n)^D*(Ļ (w.take js):ℝ)≤2*(Ë n)^D*Real.exp (É*(js:ℝ)+1/2*Ç n):=by refine È ?_ (by positivity);exact OC
     _=2*K*Real.exp (É*(js:ℝ)+1/2*Ç n):=by rw[rq]
    have NL:|KK| *Δ≤2*Real.exp (-Ç n):=by
     rw[Jv,Ĳ,Nat.abs_cast,rQ];have h1:(n:ℝ)*|((uS (w.take (js+1)):ℤ):ℝ)|≤Real.exp LL*(2*K*Real.exp (É*(js:ℝ)+1/2*Ç n)):=by rw[←GA];exact È RS (Ħ n)
     calc(n:ℝ)*|((uS (w.take (js+1)):ℤ):ℝ)| *Real.exp (Ç n-2*É*(kp:ℝ))≤Real.exp LL*(2*K*Real.exp (É*(js:ℝ)+1/2*Ç n))*Real.exp (Ç n-2*É*(kp:ℝ)):=by exact Î h1 (ã _).le
     _=2*K*Real.exp (LL+É*(js:ℝ)+3/2*Ç n-2*É*(kp:ℝ)):=by
      have Vu:Real.exp LL*Real.exp (É*(js:ℝ)+1/2*Ç n)*Real.exp (Ç n-2*É*(kp:ℝ))=Real.exp (LL+É*(js:ℝ)+3/2*Ç n-2*É*(kp:ℝ)):=by rw[←Ņ,←Ņ];congr 1;ring
      calc Real.exp LL*(2*K*Real.exp (É*(js:ℝ)+1/2*Ç n))*Real.exp (Ç n-2*É*(kp:ℝ))=2*K*(Real.exp LL*Real.exp (É*(js:ℝ)+1/2*Ç n)*Real.exp (Ç n-2*É*(kp:ℝ))):=by ring
      _=2*K*Real.exp (LL+É*(js:ℝ)+3/2*Ç n-2*É*(kp:ℝ)):=by rw[Vu]
     _≤2*Real.exp (Ç n)*Real.exp (LL+É*(js:ℝ)+3/2*Ç n-2*É*(kp:ℝ)):=by refine Î ?_ (ã _).le;rw[rq];nlinarith only[Kq]
     _=2*Real.exp (LL+É*(js:ℝ)+5/2*Ç n-2*É*(kp:ℝ)):=by rw[lD,←Ņ];congr 1;ring
     _≤2*Real.exp (-Ç n):=by
      refine È ?_ (by norm_num);refine ĉ.mpr ?_;have h2:É*(þ n:ℝ)+É*(js:ℝ)+80*É*HH-2*É<2*É*(kp:ℝ):=by nlinarith only[tQ,gI]
      have h3:LL<É*(þ n:ℝ)+É:=by linarith only[Cp]
      nlinarith only[AV.1,AV.2,pI,gI,cx,cT,AV,Cp,h2]
    rw[Jy];have wb:qE w*(∫α in S,oD α*kO w α)-(qE w*P)*∫α in S,kO w α=qE w*(((∫α in S,oD α*kO w α)-Ù (KK*β)*∫α in S,oD α)+Ù (KK*β)*((∫α in S,oD α)-((vw:ℝ):ℂ)*P)+(Ù (KK*β)*((vw:ℝ):ℂ)-∫α in S,kO w α)*P):=by ring
    rw[wb,ŭ];have EZ:(∫α in S,oD α*kO w α)=∫α in S,oD α*Ù (KK*α):=by rw[ve]
    have BV:(∫α in S,kO w α)=∫α in S,Ù (KK*α):=by rw[ve]
    have e1:‖(∫α in S,oD α*kO w α)-Ù (KK*β)*∫α in S,oD α‖≤2*å*|KK| *Δ*K^ck.card*vw:=by rw[EZ];exact H1
    have e2:‖Ù (KK*β)*((∫α in S,oD α)-((vw:ℝ):ℂ)*P)‖≤ mw*2^r*(2*Å 2)*(Cu*fW^M+Δ)*(2*K)^ck.card:=by rw[ŭ,A1.ϰ,ŵ];exact zl
    have e3:‖(Ù (KK*β)*((vw:ℝ):ℂ)-∫α in S,kO w α)*P‖≤(2*å*|KK| *Δ*vw)*K^ck.card:=by
     rw[ŭ];have h1:‖Ù (KK*β)*((vw:ℝ):ℂ)-∫α in S,kO w α‖≤2*å*|KK| *Δ*vw:=by rw[BV,W0];exact BS
     exact ī h1 wg (Ī _) (by positivity)
    have vZ:‖((∫α in S,oD α*kO w α)-Ù (KK*β)*∫α in S,oD α)+Ù (KK*β)*((∫α in S,oD α)-((vw:ℝ):ℂ)*P)+(Ù (KK*β)*((vw:ℝ):ℂ)-∫α in S,kO w α)*P‖≤2*å*|KK| *Δ*K^ck.card*vw+mw*2^r*(2*Å 2)*(Cu*fW^M+Δ)*(2*K)^ck.card+(2*å*|KK| *Δ*vw)*K^ck.card:=by refine Ñ (dF _ _) ?_;refine Ĝ (Ñ (dF _ _) (Ĝ e1 e2)) e3
    refine Ñ (È vZ (Ī (qE w))) ?_;have N':=wk w;have t8:(0:ℝ)≤‖qE w‖:=Ī _;have Wh:(0:ℝ)≤K^ck.card:=by positivity
    have ya:(0:ℝ)≤2*å:=by positivity
    have Ju:(0:ℝ)≤|KK| *Δ:=ß (ÿ _) vR.le;have VL:(0:ℝ)≤Cu*fW^M+Δ:=by positivity
    have HL:‖qE w‖*(2*å*|KK| *Δ*K^ck.card*vw+(2*å*|KK| *Δ*vw)*K^ck.card)≤K^r*(8*å*Real.exp (-Ç n)*vw):=by
     have h1:2*å*|KK| *Δ*K^ck.card*vw+(2*å*|KK| *Δ*vw)*K^ck.card=(2*å)*(|KK| *Δ)*(2*(K^ck.card*vw)):=by ring
     have h2:(2*å)*(|KK| *Δ)*(2*(K^ck.card*vw))≤(2*å)*(2*Real.exp (-Ç n))*(2*(K^ck.card*vw)):=by refine Î (È NL ya) ?_;positivity
     calc‖qE w‖*(2*å*|KK| *Δ*K^ck.card*vw+(2*å*|KK| *Δ*vw)*K^ck.card)≤K^zM.card*((2*å)*(2*Real.exp (-Ç n))*(2*(K^ck.card*vw))):=by rw[h1];refine ī N' (Ñ h2 mY) ?_ (by positivity);have:=ß (ß ya Ju) (by positivity:(0:ℝ)≤2*(K^ck.card*vw));linarith only[this]
     _=K^zM.card*K^ck.card*(8*å*Real.exp (-Ç n)*vw):=by ring
     _=K^r*(8*å*Real.exp (-Ç n)*vw):=by rw[pH]
    have HK:‖qE w‖*(mw*2^r*(2*Å 2)*(Cu*fW^M+Δ)*(2*K)^ck.card)≤K^r*(2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*mw):=by
     have WR:(2*K)^ck.card=2^ck.card*K^ck.card:=uW 2 K ck.card;have WN:(2:ℝ)^ck.card≤2^r:=Ha (by norm_num) vy;calc
     ‖qE w‖*(mw*2^r*(2*Å 2)*(Cu*fW^M+Δ)*(2*K)^ck.card)≤K^zM.card*(mw*2^r*(2*Å 2)*(Cu*fW^M+Δ)*(2*K)^ck.card):=by
      refine Î N' ?_;have:(0:ℝ)≤(2*K)^ck.card:=by positivity
      positivity
     _=K^zM.card*K^ck.card*((2:ℝ)^ck.card*(mw*2^r*(2*Å 2)*(Cu*fW^M+Δ))):=by rw[WR];ring
     _≤K^zM.card*K^ck.card*((2:ℝ)^r*(mw*2^r*(2*Å 2)*(Cu*fW^M+Δ))):=by refine È ?_ (by positivity);refine Î WN ?_;positivity
     _=K^r*(2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*mw):=by rw[pH];ring
    calc‖qE w‖*(2*å*|KK| *Δ*K^ck.card*vw+mw*2^r*(2*Å 2)*(Cu*fW^M+Δ)*(2*K)^ck.card+(2*å*|KK| *Δ*vw)*K^ck.card)=‖qE w‖*(2*å*|KK| *Δ*K^ck.card*vw+(2*å*|KK| *Δ*vw)*K^ck.card)+‖qE w‖*(mw*2^r*(2*Å 2)*(Cu*fW^M+Δ)*(2*K)^ck.card):=by ring
    _≤K^r*(8*å*Real.exp (-Ç n)*vw)+K^r*(2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*mw):=Ĝ HL HK
    _=K^r*(8*å*Real.exp (-Ç n)*vw+2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*mw):=by ring
   have yI:‖jW-ry‖≤K^r*((8*å+2^(2*r+1)*Å 2)*Real.exp (-Ç n)+2^(2*r+1)*Å 2*Cu*fW^M):=by
    have a':jW-ry=∑w∈W,((∫α in A0.À w,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*kO w α)-(qE w*P)*∫α in A0.À w,kO w α):=by rw[xu,vr,←Υ]
    rw[a'];have ER:=gA W kp p6 Ţ;have LB:=fA W kp Ţ;have mJ:(0:ℝ)≤8*å*Real.exp (-Ç n):=by positivity
    have Q_:(0:ℝ)≤2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ):=by positivity
    calc‖∑w∈W,((∫α in A0.À w,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*kO w α)-(qE w*P)*∫α in A0.À w,kO w α)‖≤∑w∈W,‖(∫α in A0.À w,(∏á:ϛ r,c (á:ℕ) (ç α (j á)) (v á))*kO w α)-(qE w*P)*∫α in A0.À w,kO w α‖:=aG _ _
    _≤∑w∈W,(K^r*(8*å*Real.exp (-Ç n)*(volume (A0.À w)).toReal+2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*(A0.Á (A0.À w)).toReal)):=ġ ES
    _=K^r*(8*å*Real.exp (-Ç n)*∑w∈W,(volume (A0.À w)).toReal+2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*∑w∈W,(A0.Á (A0.À w)).toReal):=by
     have Ŏ:∀w∈W,K^r*(8*å*Real.exp (-Ç n)*(volume (A0.À w)).toReal+2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*(A0.Á (A0.À w)).toReal)=K^r*(8*å*Real.exp (-Ç n))*(volume (A0.À w)).toReal+K^r*(2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ))*(A0.Á (A0.À w)).toReal:=by intro w _;ring
     rw[â rfl Ŏ,Ũ,←Ĺ,←Ĺ];ring
    _≤K^r*(8*å*Real.exp (-Ç n)*1+2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)*1):=by refine È ?_ (by positivity);exact Ĝ (È ER mJ) (È LB Q_)
    _≤K^r*((8*å+2^(2*r+1)*Å 2)*Real.exp (-Ç n)+2^(2*r+1)*Å 2*Cu*fW^M):=by
     refine È ?_ (by positivity);have Pm:2^(2*r)*(2*Å 2)*(Cu*fW^M+Δ)≤2^(2*r)*(2*Å 2)*(Cu*fW^M)+2^(2*r)*(2*Å 2)*Real.exp (-Ç n):=by
      have h1:(0:ℝ)≤2^(2*r)*(2*Å 2):=by positivity
      nlinarith only[Gd,cx,cT,h1]
     have QS:2^(2*r)*(2*Å 2)*(Cu*fW^M)=2^(2*r+1)*Å 2*Cu*fW^M:=by rw[sh];ring
     have QR:2^(2*r)*(2*Å 2)=2^(2*r+1)*Å 2:=by rw[sh];ring
     nlinarith only[Pm,QS,cx,cT,vR,QR,Gd]
   have yH:‖ry-jV‖≤K^r*(C₀*Real.exp (-c₀*Ò (Ë n))):=by
    have Ϣ:∀z∈Z,z.length=km∧∀a∈z,0<a:=by
     intro z hz;rw[qv]at hz;obtain⟨jE,f5,rfl⟩:=Ů.mp hz;constructor;·rw[aw,(Ţ jE f5).1];omega
     ·intro a ha;exact(Ţ jE f5).2 a (df ha)
    have qW:∀z∈Z,∃jE∈W,z=jE.take km:=by intro z hz;rw[qv]at hz;obtain⟨jE,f5,rfl⟩:=Ů.mp hz;exact⟨jE,f5,rfl⟩
    have E_:0<km:=by omega
    have Dg:∀z∈Z,z≠[]:=by intro z hz ev;have:=(Ϣ z hz).1;rw[ev]at this;simp at this;omega
    have BU:∀u:û ℕ,Ô (kO u):=by intro u;have L3:kO u=fun α=>Ù ((n:ℝ)*((uS (u.take (js+1)):ℤ):ℝ)*α):=funext (ym u);rw[L3];exact B1.Ź.measurable.comp ((Ċ.mul Ċ).mul lI)
    have Gy:∀(u:û ℕ)(α:ℝ),‖kO u α‖=1:=by intro u α;rw[ym u α,A1.ϰ]
    have vV:∀z∈Z,volume (A0.À z)<⊤:=by intro z hz;refine Α (Ĕ (B1.Ġ (Dg z hz) (Ϣ z hz).2)) ?_;rw[c_];simp
    have qq:∀w∈W,w.take km∈Z:=by intro w hw;rw[qv];exact nC _ hw
    have Av:ry=∑z∈Z,∑w∈W.filter (fun w=>w.take km=z),(qE z*P)*∫α in A0.À w,kO z α:=by rw[vr,←dh qq (fun w=>(qE w*P)*∫α in A0.À w,kO w α)];refine â rfl (fun z hz=>?_);refine â rfl (fun w hw=>?_);rw[Ú]at hw;rw[←hw.2,Az w hw.1,Ae w hw.1]
    have ys:∀z∈Z,(∫α in A0.À z,kO z α)=(∑w∈W.filter (fun w=>w.take km=z),∫α in A0.À w,kO z α)+∫α in A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w,kO z α:=by
     intro z hz;set Wz:=W.filter (fun w=>w.take km=z)with RD;set Uz:b0 ℝ:=⋃w∈Wz,A0.À w with I9;have Qh:ü Uz:=Wz.measurableSet_biUnion (fun w _=>A0.Ó w);have Cy:∀(T:b0 ℝ),ü T→T⊆A0.À z→ť (kO z) T volume:=by intro T hT Nt;have Tz:volume T<⊤:=Α (Ĕ Nt) (vV z hz);haveI:fx (volume.restrict T):=⟨by rwa[ŧ]⟩;refine ē (C:=1) ((BU z).aestronglyMeasurable) ?_;exact ä (fun α=>gt (Gy z α))
     have ś:=jD (μ:=volume) (s:=A0.À z) (t:=Uz) (f:=kO z) Qh (Cy _ (A0.Ó z) (subset_refl _));have gn:(∫α in A0.À z∩Uz,kO z α)=∑w∈Wz,∫α in A0.À w,kO z α:=by
      have Sa:A0.À z∩Uz=⋃w∈Wz,(A0.À z∩A0.À w):=by rw[I9,Set.inter_iUnion₂]
      have nl:(Wz:b0 (û ℕ)).PairwiseDisjoint (fun w=>A0.À z∩A0.À w):=by intro x hx y hy o8;have rR:=Ú.mp (Ō.mp hx);have sW:=Ú.mp (Ō.mp hy);refine yZ ϧ ϧ ?_;exact A0.ø (by rw[(Ţ x rR.1).1,(Ţ y sW.1).1]) ((Ţ x rR.1).2) ((Ţ y sW.1).2) o8
      rw[Sa,qf Wz (fun w _=>(A0.Ó z).inter (A0.Ó w)) nl (fun w hw=>Cy _ ((A0.Ó z).inter (A0.Ó w)) j1)];refine â rfl (fun w hw=>?_);refine fR ?_;have HF:=Ú.mp hw;refine Ϸ.mpr ⟨?_,?_⟩;·rw[jt.mpr ϧ];exact iV
      ·refine ċ (fun α Ľ=>?_) ((ϊ ((↑):ℚ→ℝ)).measure_zero volume);obtain⟨K9,La⟩:=Ľ;by_cases ć:Õ α
       ·exfalso;have z6:α∈A0.À z:=by rw[←HF.2];exact mf (tX w HF.1) (Ţ w HF.1).2 K9 ć km
        exact La ⟨z6,K9⟩
       ·simpa[Õ]using ć
     rw[←ś,gn]
    have ro:ry-jV=-∑z∈Z,(qE z*P)*∫α in A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w,kO z α:=by rw[Av,xt,←Υ,←Finset.sum_neg_distrib];refine â rfl (fun z hz=>?_);rw[ys z hz,←Ĺ];ring
    rw[ro,SM];have Sx:∀z:û ℕ,‖qE z*P‖≤K^r:=by intro z;rw[ŭ,←pH];exact ī (wk _) wg (Ī _) (c8 yL.le _)
    have FS:∀z∈Z,‖(qE z*P)*∫α in A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w,kO z α‖≤K^r*(volume (A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w)).toReal:=by
     intro z hz;rw[ŭ];have fb:volume (A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w)<⊤:=by refine Α (Ĕ g_) ?_;refine Α (Ĕ (B1.Ġ (Dg z hz) (Ϣ z hz).2)) ?_;rw[c_];simp
     have TK:=cv (μ:=volume) (f:=kO z) (C:=1) fb (fun α _=>gt (Gy z α));rw[ŵ,ħ]at TK;exact ī (Sx z) TK (Ī _) (by positivity)
    have Bu:∑z∈Z,(volume (A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w)).toReal≤C₀*Real.exp (-c₀*Ò (Ë n)):=by have:=oS n js km kp E_ jh jg (qX kp Cv);rw[←zB,←qv]at this;exact this
    calc‖∑z∈Z,(qE z*P)*∫α in A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w,kO z α‖≤∑z∈Z,‖(qE z*P)*∫α in A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w,kO z α‖:=aG _ _
    _≤∑z∈Z,K^r*(volume (A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w)).toReal:=ġ FS
    _=K^r*∑z∈Z,(volume (A0.À z\⋃w∈W.filter (fun w=>w.take km=z),A0.À w)).toReal:=(Ĺ _ _ _).symm
    _≤K^r*(C₀*Real.exp (-c₀*Ò (Ë n))):=by refine È Bu (by positivity)
   calc‖jW-jV‖=‖(jW-ry)+(ry-jV)‖:=by ring_nf
   _≤‖jW-ry‖+‖ry-jV‖:=dF _ _
   _≤K^r*((8*å+2^(2*r+1)*Å 2)*Real.exp (-Ç n)+2^(2*r+1)*Å 2*Cu*fW^M)+K^r*(C₀*Real.exp (-c₀*Ò (Ë n))):=Ĝ yI yH
   _=K^r*((8*å+2^(2*r+1)*Å 2)*Real.exp (-Ç n)+2^(2*r+1)*Å 2*Cu*fW^M+C₀*Real.exp (-c₀*Ò (Ë n))):=by ring
  ·have E4:0<n:=tj;have Ϣ:∀z∈Z,z.length=km∧∀a∈z,0<a:=by
    intro z hz;rw[qv]at hz;obtain⟨jE,f5,rfl⟩:=Ů.mp hz;constructor;·rw[aw,(Ţ jE f5).1];omega
    ·intro a ha;exact(Ţ jE f5).2 a (df ha)
   have qW:∀z∈Z,∃jE∈W,z=jE.take km:=by intro z hz;rw[qv]at hz;obtain⟨jE,f5,rfl⟩:=Ů.mp hz;exact⟨jE,f5,rfl⟩
   have I6:∀z∈Z,(Ļ z:ℝ)≤Real.exp (É*(km:ℝ)+1/2*Ç n):=by intro z hz;obtain⟨jE,f5,rfl⟩:=qW z hz;exact(A6.ş.mp f5).2.2.1
   have I7:∀z∈Z,Real.exp (É*(js:ℝ)-1/2*Ç n)≤(Ļ (z.take js):ℝ)∧(Ļ (z.take js):ℝ)≤Real.exp (É*(js:ℝ)+1/2*Ç n):=by
    intro z hz;obtain⟨jE,f5,rfl⟩:=qW z hz;have Lw:(jE.take km).take js=jE.take js:=by rw[dS];congr 1;omega
    rw[Lw];exact(A6.ş.mp f5).2.1
   set U:ĩ (û ℕ):=Z.image (fun z=>z.take (js+1))with Di;have mq:∀u∈U,u.length=js+1∧∀a∈u,0<a:=by
    intro u hu;rw[Di]at hu;obtain⟨z,hz,rfl⟩:=Ů.mp hu;constructor;·rw[aw,(Ϣ z hz).1];omega
    ·intro a ha;exact(Ϣ z hz).2 a (df ha)
   have Nr:∀u∈U,u≠[]:=by intro u hu ev;have:=(mq u hu).1;rw[ev]at this;simp at this
   have I_:∀u∈U,Real.exp (É*(js:ℝ)-1/2*Ç n)≤(Ļ (u.take js):ℝ)∧(Ļ (u.take js):ℝ)≤Real.exp (É*(js:ℝ)+1/2*Ç n):=by
    intro u hu;rw[Di]at hu;obtain⟨z,hz,rfl⟩:=Ů.mp hu;have Lw:(z.take (js+1)).take js=z.take js:=by rw[dS];congr 1;omega
    rw[Lw];exact I7 z hz
   have RH:∀u∈U,∀á,á≤ s→j á≤u.length:=by intro u hu á ζ;rw[(mq u hu).1];exact Ñ (v_ á ζ) (by omega)
   have B':∀á:ℕ,|((ų r v á:ℤ):ℝ)|≤(Ë n)^D:=pt (by positivity) hv;have B_:ų r v s≠0:=by rw[BB,jc r v (sF:ℕ) sF.isLt];simpa using Kg
   have Nz:∀u∈U,Real.exp (É*(js:ℝ)-1/2*Ç n)/2≤|((uS u:ℤ):ℝ)|:=by intro u hu;obtain⟨qi,rP,pG⟩:=Ő (mq u hu).2;have z5:qi∈Ä (0:ℝ) 1:=ă (Nr u hu) (mq u hu).2 rP pG;have Ky:=(FV qi z5 pG j hj (ų r v) B' s hs B_).1;have Vo:B0.ch qi j (ų r v) s=uS u:=NA u (Nr u hu) (mq u hu).2 (RH u hu) qi rP pG;rw[Vo]at Ky;refine Ñ ?_ Ky;have bh:(Ö qi js:ℝ)=(Ļ (u.take js):ℝ):=A6.ķ (mq u hu).1 (mq u hu).2 rP pG (by omega) (by omega);rw[tk]at bh⊢;rw[bh]at Ky⊢;have:=(I_ u hu).1;rw[tk]at this;linarith only[this]
   have Jh:∀u∈U,uS u≠0:=by intro u hu h0;have h1:=Nz u hu;rw[h0]at h1;simp only[n2,F6]at h1;have:=ã (É*(js:ℝ)-1/2*Ç n);linarith only[h1,this]
   set Ka:ℝ:=Real.exp (-(90:ℝ)*Ç n)with za;have K7:0<Ka:=ã _;have Je:∀u∈U,(Real.exp (É*(km:ℝ)+1/2*Ç n))^2≤Ka*(n:ℝ)*|((uS u:ℤ):ℝ)|:=by
    intro u hu;have vc:(Real.exp (É*(km:ℝ)+1/2*Ç n))^2=Real.exp (2*É*(km:ℝ)+Ç n):=by rw[sq,←Ņ];ring_nf
    have Qq:2*É*(km:ℝ)≤É*(þ n:ℝ)+É*(js:ℝ)-80*É*HH:=by nlinarith only[Cx,gI,cx,cT]
    have hX:(1:ℝ)≤LL+É*(js:ℝ)-(91.5:ℝ)*HH-2*É*(km:ℝ):=by nlinarith only[Ik,AV.1,pI,gI,Qq,cx,cT,AV]
    have RV:=Nz u hu;have Fl:Real.exp (2*É*(km:ℝ)+Ç n)*2≤Real.exp (-(90:ℝ)*Ç n)*Real.exp LL*Real.exp (É*(js:ℝ)-1/2*Ç n):=by
     have WQ:(2:ℝ)≤Real.exp (LL+É*(js:ℝ)-(91.5:ℝ)*HH-2*É*(km:ℝ)):=by have:=Real.add_one_le_exp (LL+É*(js:ℝ)-(91.5:ℝ)*HH-2*É*(km:ℝ));linarith only[hX,this]
     have CV:Real.exp (2*É*(km:ℝ)+Ç n)*Real.exp (LL+É*(js:ℝ)-(91.5:ℝ)*HH-2*É*(km:ℝ))=Real.exp (-(90:ℝ)*Ç n)*Real.exp LL*Real.exp (É*(js:ℝ)-1/2*Ç n):=by rw[←Ņ,←Ņ,←Ņ];congr 1;simp only[TL];ring
     calc Real.exp (2*É*(km:ℝ)+Ç n)*2≤Real.exp (2*É*(km:ℝ)+Ç n)*Real.exp (LL+É*(js:ℝ)-(91.5:ℝ)*HH-2*É*(km:ℝ)):=by exact È WQ (ã _).le
     _=Real.exp (-(90:ℝ)*Ç n)*Real.exp LL*Real.exp (É*(js:ℝ)-1/2*Ç n):=CV
    have Jf:Ka*(n:ℝ)*(Real.exp (É*(js:ℝ)-1/2*Ç n)/2)≤Ka*(n:ℝ)*|((uS u:ℤ):ℝ)|:=by refine È RV ?_;have U7:(0:ℝ)≤(n:ℝ):=Ħ n;positivity
    refine Ñ ?_ Jf;rw[vc,za,GA];nlinarith only[Fl]
   set B:ℝ:=K^r with xz;have Sw:(1:ℝ)≤B:=one_le_pow₀ TI;have wH:(0:ℝ)<B:=ý aW Sw;set xE:û ℕ→û ℕ→ℂ:=fun u vv=>(qE (u++vv)*P)/(B:ℂ)with vo;have IM:∀u vv,‖xE u vv‖≤1:=by
    intro u vv;rw[vo];have WH:‖qE (u++vv)*P‖≤B:=by rw[ŭ,←pH];exact ī (wk _) wg (Ī _) (c8 yL.le _)
    have H8:‖((B:ℝ):ℂ)‖=B:=by rw[ź,à,ű wH]
    rw[norm_div,H8,jr wH];exact WH
   set xH:û ℕ→ĩ (û ℕ):=fun u=>(Z.filter (fun z=>z.take (js+1)=u)).image (fun z=>z.drop (js+1))with vt;have Jc:∀u∈U,∀vv∈xH u,vv.length=km-(js+1)∧(∀a∈vv,0<a)∧((A0.Ì (u++vv):ℝ)≤Real.exp (É*(km:ℝ)+1/2*Ç n)):=by
    intro u hu vv S3;rw[vt]at S3;obtain⟨z,hz,rfl⟩:=Ů.mp S3;rw[Ú]at hz;have PC:u++z.drop (js+1)=z:=by rw[←hz.2,Ϻ]
    refine⟨?_,?_,?_⟩;·rw[Ep,(Ϣ z hz.1).1]
    ·intro a ha;exact(Ϣ z hz.1).2 a (zR ha)
    ·rw[PC,←A6.b9];exact I6 z hz.1
   have o_:=cy (ε:=Ka) K7 (n:=n) (d:=js+1) (k:=km) E4 Iq U uS (fun _=>Real.exp (É*(km:ℝ)+1/2*Ç n)) xH xE mq Jh (fun u hu=>Je u hu) Jc (fun u vv=>IM u vv);have Au:jV=((-1:ℂ))^km*(B:ℂ)*∑u∈U,∑vv∈xH u,xE u vv*∫α in(A0.Â (u++vv) 0)..(A0.Â (u++vv) 1),A0.ę ((n:ℝ)*((uS u:ℤ):ℝ)) α:=by
    rw[xt];rw[←dh (g:=fun z:û ℕ=>z.take (js+1)) (t:=U) (fun z hz=>nC _ hz)];rw[Ĺ];refine â rfl (fun u hu=>?_);rw[Ĺ];rw[vt,sJ ?hinj];case hinj=>intro z hz z' Ug MR;have EF:=Ú.mp (Ō.mp hz);have Pp:=Ú.mp (Ō.mp Ug);have h1:z=z.take (js+1)++z.drop (js+1):=(Ϻ _ _).symm;have h2:z'=z'.take (js+1)++z'.drop (js+1):=(Ϻ _ _).symm;have IA:List.drop (js+1) z=List.drop (js+1) z':=MR;rw[h1,h2,EF.2,Pp.2,IA]
    refine â rfl (fun z hz=>?_);rw[Ú]at hz;have PC:u++z.drop (js+1)=z:=by rw[←hz.2,Ϻ]
    have E0:(kO z)=fun α=>A0.ę ((n:ℝ)*((uS u:ℤ):ℝ)) α:=by funext α;simp only[ti];rw[hz.2];exact ϩ _ _
    have Fe:(∫α in A0.À z,kO z α)=((-1:ℂ))^km*∫α in(A0.Â z 0)..(A0.Â z 1),A0.ę ((n:ℝ)*((uS u:ℤ):ℝ)) α:=by rw[show(∫α in A0.À z,kO z α)=∫α in A0.Þ z,kO z α from fR (ow (Ϣ z hz.1).2)];rw[E0];rw[jI (Ϣ z hz.1).2];rw[(Ϣ z hz.1).1]
    rw[Fe];simp only[vo];rw[PC];have WC:((B:ℝ):ℂ)≠0:=by exact_mod_cast Ń wH
    field_simp
   rw[Au];rw[ŭ,ŭ,uV,SM,norm_one,fS,ŵ,ź,à,ű wH];calc B*‖∑u∈U,∑vv∈xH u,xE u vv*∫α in(A0.Â (u++vv) 0)..(A0.Â (u++vv) 1),A0.ę ((n:ℝ)*((uS u:ℤ):ℝ)) α‖≤B*∑u∈U,‖∑vv∈xH u,xE u vv*∫α in(A0.Â (u++vv) 0)..(A0.Â (u++vv) 1),A0.ę ((n:ℝ)*((uS u:ℤ):ℝ)) α‖:=È (aG _ _) wH.le
   _≤B*(14*Ka):=È o_ wH.le
   _≤K^r*(14*Real.exp (-Ç n)):=by
    rw[xz];refine È ?_ (by positivity);rw[za];have:Real.exp (-(90:ℝ)*Ç n)≤Real.exp (-Ç n):=by refine ĉ.mpr ?_;nlinarith only[ox,cx,cT,pI]
    nlinarith only[this]
end B8
namespace B5
lemma jF{w:û ℕ}(ö:∀a∈w,0<a):volume (A0.Þ w)≠⊤:=by rw[bR ö,eU,pz];exact eF
lemma dm{w:û ℕ}(ö:∀a∈w,0<a)(f:ℝ→ℂ):(∫α in A0.Þ w,f α)=∫α in A0.À w,f α:=by
 have a':A0.À w⊆A0.Þ w:=A0.Ň ö;have EM:volume (A0.Þ w)=volume (A0.À w):=γ ö;have Al:ü (A0.À w):=A0.Ó w;have ro:volume (A0.Þ w\A0.À w)=0:=by
  have fb:volume (A0.À w)≠⊤:=by rw[←EM];exact jF ö
  rw[W7 a' Al.nullMeasurableSet fb,←EM,tsub_self]
 have xQ:A0.Þ w=ᵐ[volume]A0.À w:=by rw[Ϸ];exact⟨ro,by rw[jt.2 a',iV]⟩
 exact fR xQ
lemma kc{w:û ℕ}(ö:∀a∈w,0<a)(f:ℝ→ℂ):(∫α in(A0.Â w 0)..(A0.Â w 1),f α)=(-1:ℂ)^w.length*∫α in A0.À w,f α:=by
 set a:=A0.Â w 0 with ha;set b:=A0.Â w 1 with hb;have zv:A0.Þ w=eU a b:=bR ö;rcases u4 w.length with he|ho;·have ny:a≤b:=bE ö he;have hu:eU a b=Ø a b:=fQ ny;have Bz:(-1:ℂ)^w.length=1:=he.neg_one_pow;rw[Bz,ŵ,ŀ ny,ap,←l6,←hu,←zv];exact dm ö f
 ·have OR:b≤a:=bY ö ho;have hu:eU a b=Ø b a:=Set.uIcc_comm a b▸fQ OR;have Bz:(-1:ℂ)^w.length=-1:=ho.neg_one_pow;rw[Bz,gi,ŀ OR,ap,←l6,←hu,←zv,dm ö f];ring
lemma dX{s:b0 ℝ}(hs:volume s≠⊤){f:ℝ→ℂ}(Fi:Ô f){B:ℝ}(hf:∀α,‖f α‖≤B):ť f s volume:=by haveI:fx (volume.restrict s):=⟨by rw[ŧ];exact oK.2 hs⟩;exact ē Fi.aestronglyMeasurable B (ä (fun α=>hf α))
lemma dV{w:û ℕ}(ö:∀a∈w,0<a):volume (A0.À w)≠⊤:=by rw[←γ ö];exact jF ö
lemma c4{d:ℕ}(hd:0<d)(W:ĩ (û ℕ))(hW:∀w∈W,w.length=d∧∀a∈w,0<a){f:ℝ→ℂ}(Fi:Ô f)(zt:∀α,‖f α‖≤1):‖(∫α in Ä (0:ℝ) 1,f α)-∑w∈W,∫α in A0.À w,f α‖≤(volume (Ä (0:ℝ) 1\⋃w∈W,A0.À w)).toReal:=by
 classical
  set U:b0 ℝ:=⋃w∈W,A0.À w with hU;have mG:∀w∈W,w≠[]:=by intro w hw ev;have hl:=(hW w hw).1;rw[ev]at hl;simp at hl;omega
  have I':ü U:=by rw[hU];exact kI _ (fun w _=>A0.Ó w)
  have zC:U⊆Ą (0:ℝ) 1:=by rw[hU];refine k2 (fun w hw=>?_);exact B1.Ġ (mG w hw) (hW w hw).2
  have Ns:volume U≠⊤:=by refine ϖ ?_ (Ĕ zC);rw[c_];simp
  have zG:volume (Ä (0:ℝ) 1)≠⊤:=by rw[Ι];simp
  have nl:(W:b0 (û ℕ)).PairwiseDisjoint (fun w=>A0.À w):=by intro x hx y hy o8;exact A0.ø (by rw[(hW x (Ō.1 hx)).1,(hW y (Ō.1 hy)).1]) (hW x (Ō.1 hx)).2 (hW y (Ō.1 hy)).2 o8
  have gW:(∫α in U,f α)=∑w∈W,∫α in A0.À w,f α:=by rw[hU];exact qf W (fun w _=>A0.Ó w) nl (fun w hw=>dX (dV (hW w hw).2) Fi zt)
  have xe:volume (U\Ä (0:ℝ) 1)=0:=by
   refine ċ (fun x hx=>?_) (measure_singleton (1:ℝ));have h1:=zC hx.1;have h2:¬(0<x∧x<1):=fun hc=>hx.2 ⟨hc.1,hc.2⟩;rcases nY h1.2 with h|h;·exact absurd ⟨h1.1,h⟩ h2
   ·simpa using h
  have eN:(∫α in U\Ä (0:ℝ) 1,f α)=0:=by rw[u6.2 xe,integral_zero_measure]
  have EW:(∫α in Ä (0:ℝ) 1∩U,f α)+∫α in Ä (0:ℝ) 1\U,f α=∫α in Ä (0:ℝ) 1,f α:=jD I' (dX zG Fi zt);have zg:(∫α in U∩Ä (0:ℝ) 1,f α)+∫α in U\Ä (0:ℝ) 1,f α=∫α in U,f α:=jD Đ (dX Ns Fi zt);rw[eN,kt,d7]at zg;have f7:(∫α in Ä (0:ℝ) 1,f α)-∑w∈W,∫α in A0.À w,f α=∫α in Ä (0:ℝ) 1\U,f α:=by rw[←gW,←EW,←zg];ring
  rw[f7];have vh:volume (Ä (0:ℝ) 1\U)<⊤:=oK.2 (ϖ zG (Ĕ g_));have xq:‖∫α in Ä (0:ℝ) 1\U,f α‖≤1*(volume (Ä (0:ℝ) 1\U)).toReal:=cv vh (fun x _=>zt x);rw[ŵ]at xq;exact xq
def Ŧ(R:ℕ)(u:û ℕ)(j:ℕ):ϛ (2*R)→ℕ:=fun t=>u.getD (j+(t:ℕ)-R) 0
lemma eZ{R j:ℕ}{u:û ℕ}(ö:∀a∈u,0<a)(hR:R≤j)(Ŵ:j+R≤u.length){α:ℝ}(Ľ:α∈A0.À u)(ć:Õ α):Ś R α j=Ŧ R u j:=by
 funext t;have ht:(t:ℕ)<2*R:=t.isLt;have V3:1≤R:=by omega
 have sY:u≠[]:=by intro ev;rw[ev]at Ŵ;simp at Ŵ;omega
 have bK:α∈Ä (0:ℝ) 1:=B1.ă sY ö Ľ ć;have uL:j+(t:ℕ)-R<u.length:=by omega
 have mH:=B1.Ŀ bK ć Ľ (j+(t:ℕ)-R) uL;show ç α (j+(t:ℕ)-R)=u.getD (j+(t:ℕ)-R) 0;rw[mH,fH u 0 uL]
end B5
namespace B6
open C1 A6 B5
def d4(u:û ℕ)(k:ℕ)(r s:ℤ):ℤ:=s*(Ļ (u.take k):ℤ)-r*(Ļ (u.take (k-1)):ℤ)
def an(u:û ℕ)(j k:ℕ)(b' b_ ct cr:ℤ):ℤ:=(-1)^j*d4 u j b' b_+(-1)^k*d4 u k ct cr
lemma k1{u:û ℕ}{d i:ℕ}(h:i≤d)(r s:ℤ):d4 (u.take d) i r s=d4 u i r s:=by unfold d4;rw[dS,dS,oJ h,oJ (Ñ (SP i 1) h)]
lemma pv{u:û ℕ}{d j k:ℕ}(hj:j≤d)(hk:k≤d)(b' b_ ct cr:ℤ):an (u.take d) j k b' b_ ct cr=an u j k b' b_ ct cr:=by unfold an;rw[k1 hj,k1 hk]
lemma dz{u:û ℕ}{d:ℕ}(Ŵ:u.length=d)(ö:∀a∈u,0<a){α:ℝ}(Ľ:α∈A0.À u)(ć:Õ α)(qu:0<d){i:ℕ}(hi:i≤d)(r s:ℤ):aS α i r s=d4 u i r s:=by
 have h1:=ķ Ŵ ö Ľ ć qu hi;have h2:=ķ Ŵ ö Ľ ć qu (Ñ (SP i 1) hi);have e1:Ö α i=Ļ (u.take i):=by exact_mod_cast h1
 have e2:Ö α (i-1)=Ļ (u.take (i-1)):=by exact_mod_cast h2
 unfold aS d4;rw[e1,e2]
lemma lC{u:û ℕ}{d:ℕ}(Ŵ:u.length=d)(ö:∀a∈u,0<a){α:ℝ}(Ľ:α∈A0.À u)(ć:Õ α)(qu:0<d){j k:ℕ}(hj:j≤d)(hk:k≤d)(b' b_ ct cr:ℤ):A7.i6 α j k b' b_ ct cr=an u j k b' b_ ct cr:=by unfold A7.i6 an;rw[dz Ŵ ö Ľ ć qu hj,dz Ŵ ö Ľ ć qu hk]
lemma ϩ(K x:ℝ):Ù (K*x)=A0.ę K x:=by unfold Ù A0.ę;congr 1;push_cast;ring
lemma f2{R j k:ℕ}(xS:R≤j)(FH:R≤k)(tl:1≤j)(Ip:1≤k){u:û ℕ}{t:ℕ}(Ŵ:u.length=t)(ö:∀a∈u,0<a)(Qr:j+R≤t)(Qn:k+R≤t)(w w':ϛ (2*R)→ℕ)(b' b_ ct cr:ℤ)(n:ℕ){α:ℝ}(Ľ:α∈A0.À u)(ć:Õ α):A1.Ē R w b' b_ α n j*A1.Ē R w' ct cr α n k=(if Ŧ R u j=w∧Ŧ R u k=w' then(1:ℂ)else 0)*A0.ę ((n:ℝ)*((an u j k b' b_ ct cr:ℤ):ℝ)) α:=by
 classical
  have Gn:0<t:=by omega
  have sY:u≠[]:=by intro ev;rw[ev]at Ŵ;simp at Ŵ;omega
  have bK:α∈Ä (0:ℝ) 1:=B1.ă sY ö Ľ ć;rw[A7.nH bK ć R w w' b' b_ ct cr n tl Ip];have S1:Ś R α j=Ŧ R u j:=eZ ö xS (by rw[Ŵ];exact Qr) Ľ ć;have S0:Ś R α k=Ŧ R u k:=eZ ö FH (by rw[Ŵ];exact Qn) Ľ ć;have hQ:A7.i6 α j k b' b_ ct cr=an u j k b' b_ ct cr:=lC Ŵ ö Ľ ć Gn (by omega) (by omega) b' b_ ct cr;have yt:(A5.mQ R w j∩A5.mQ R w' k).indicator (fun _=>(1:ℂ)) α=(if Ŧ R u j=w∧Ŧ R u k=w' then(1:ℂ)else 0):=by
   rw[Θ];by_cases hc:Ŧ R u j=w∧Ŧ R u k=w';·rw[af hc,af ⟨show Ś R α j=w by rw[S1];exact hc.1,show Ś R α k=w' by rw[S0];exact hc.2⟩]
   ·rw[Ψ hc,Ψ ?_];rintro⟨h1,h2⟩;exact hc ⟨by rw[←S1];exact h1,by rw[←S0];exact h2⟩
  rw[yt,hQ];congr 1;rw[show((an u j k b' b_ ct cr:ℤ):ℝ)*(n:ℝ)*α=((n:ℝ)*((an u j k b' b_ ct cr:ℤ):ℝ))*α by ring];exact ϩ _ _
lemma iH{u:û ℕ}(ö:∀a∈u,0<a)(g:ℝ→ℂ):(∫α in A0.À u,g α)=(-1:ℂ)^u.length*∫α in(A0.Â u 0)..(A0.Â u 1),g α:=by rw[B5.kc ö g,←lD,←uW];norm_num
set_option maxHeartbeats 1600000 in lemma c2{n:ℕ}(tj:1≤n){R:ℕ}{j k a:ℕ}(ny:a∈ď n)(tl:1≤j)(xS:R≤j)(Ir:j≤k)(Nm:a≤k+R)(w w':ϛ (2*R)→ℕ){b' b_ ct cr rA sA:ℤ}(Fn:k+R<(A2.Φ n a).toNat)(yz:∀u:û ℕ,u.length=(A2.Φ n a).toNat→(∀x∈u,0<x)→∀α∈A0.À u,Õ α→Real.exp (-Ç n)*(Ö α a:ℝ)≤|((aS α a rA sA:ℤ):ℝ)|→(1/2)*Real.exp (-Ç n)*(Ö α a:ℝ)≤|((A7.i6 α j k b' b_ ct cr:ℤ):ℝ)|){C₀ c₀:ℝ}(AA:∀i:ℕ,i≤2*þ n→volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(i:ℝ)-1*Ç n)≤(Ö α i:ℝ)∧(Ö α i:ℝ)≤Real.exp (É*(i:ℝ)+1*Ç n))}≤C₀*Real.exp (-c₀*Ò (Ë n))){Cac:ℝ}(Nn:(volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(sA:ℝ)*(Ö α a:ℝ)-(rA:ℝ)*(Ö α (a-1):ℝ)|<Real.exp (-Ç n)*(Ö α a:ℝ)}).toReal≤Cac):‖∫α in Ä (0:ℝ) 1,A1.Ē R w b' b_ α n j*A1.Ē R w' ct cr α n k‖≤3*(C₀*Real.exp (-c₀*Ò (Ë n)))+Cac+28*Real.exp (-Ç n):=by
 classical
  set H:ℝ:=Ç n with nm;set η:ℝ:=Real.exp (-H)with yb;have rO:(0:ℝ)<η:=ã _;set d:ℕ:=k+R with Tw;set t:ℕ:=(A2.Φ n a).toNat with vb;have FH:R≤k:=Ñ xS Ir;have Ip:1≤k:=by omega
  have qu:0<d:=by omega
  have MQ:d<t:=Fn;have Gn:0<t:=by omega
  have Tl:k≤d:=by omega
  have Km:j≤d:=by omega
  have MP:d≤t:=MQ.le;have Qr:j+R≤t:=by omega
  have Qn:k+R≤t:=by omega
  have PN:t≤2*þ n:=A7.gm ny;set T:ĩ (û ℕ):=A6.ũ n a d t 1 with vs;have cU:∀u∈T,u.length=t∧∀a∈u,0<a:=fun u hu=>A6.bC u hu;set Z:ĩ (û ℕ):=T.image (fun u=>u.take d)with qv;set uk:û ℕ→Prop:=fun z=>η*(Ļ (z.take a):ℝ)≤|((d4 z a rA sA:ℤ):ℝ)|with ob;set G:ĩ (û ℕ):=Z.filter uk with i4;set B:ĩ (û ℕ):=Z.filter (fun z=>¬uk z)with xz;set f:ℝ→ℂ:=fun α=>A1.Ē R w b' b_ α n j*A1.Ē R w' ct cr α n k with MC;have Fi:Ô f:=(A1.bm R w b' b_ n j).mul (A1.bm R w' ct cr n k);have zt:∀α,‖f α‖≤1:=by intro α;rw[MC,ŭ];have h1:=A1.dn R w b' b_ α n j;have h2:=A1.dn R w' ct cr α n k;nlinarith only[Ī (A1.Ē R w b' b_ α n j),Ī (A1.Ē R w' ct cr α n k),h2,h1]
  have Ϣ:∀z∈Z,z.length=d∧∀a∈z,0<a:=by intro z hz;obtain⟨u,hu,rfl⟩:=Ů.mp hz;exact⟨by rw[aw,(cU u hu).1,oJ MP],fun a ha=>(cU u hu).2 a (df ha)⟩
  have qW:∀z∈Z,∃u∈T,z=u.take d:=by intro z hz;obtain⟨u,hu,rfl⟩:=Ů.mp hz;exact⟨u,hu,rfl⟩
  have jf:‖(∫α in Ä (0:ℝ) 1,f α)-∑u∈T,∫α in A0.À u,f α‖≤3*(C₀*Real.exp (-c₀*Ò (Ë n))):=by refine Ñ (B5.c4 Gn T cU Fi zt) ?_;rw[vs];exact A6.ar n AA Nm MP PN
  have qq:∀u∈T,u.take d∈Z:=fun u hu=>nC _ hu;have QN:∑z∈Z,∑u∈T.filter (fun u=>u.take d=z),(∫α in A0.À u,f α)=∑u∈T,∫α in A0.À u,f α:=dh qq _;have ś:∑z∈Z,∑u∈T.filter (fun u=>u.take d=z),(∫α in A0.À u,f α)=(∑z∈G,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.À u,f α)+∑z∈B,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.À u,f α:=by rw[i4,xz];exact(qF Z uk _).symm
  set T':ĩ (û ℕ):=T.filter (fun u=>¬uk (u.take d))with yJ;have FG:∀u∈T',u.take d∈B:=by intro u hu;rw[yJ,Ú]at hu;rw[xz,Ú];exact⟨qq u hu.1,hu.2⟩
  have QM:∀z∈B,T'.filter (fun u=>u.take d=z)=T.filter (fun u=>u.take d=z):=by
   intro z hz;rw[xz,Ú]at hz;ext u;simp only[yJ,Ú];constructor;·rintro⟨⟨hu,-⟩,he⟩;exact⟨hu,he⟩
   ·rintro⟨hu,he⟩;exact⟨⟨hu,by rw[he];exact hz.2⟩,he⟩
  have FA:∑z∈B,∑u∈T.filter (fun u=>u.take d=z),‖∫α in A0.À u,f α‖=∑u∈T',‖∫α in A0.À u,f α‖:=by rw[←dh FG (fun u=>‖∫α in A0.À u,f α‖)];exact â rfl (fun z hz=>by rw[QM z hz])
  set vD:b0 ℝ:={α:ℝ|α∈Ä (0:ℝ) 1∧|(sA:ℝ)*(Ö α a:ℝ)-(rA:ℝ)*(Ö α (a-1):ℝ)|<η*(Ö α a:ℝ)}with Kw;have Dj:∀u∈T',u∈T∧¬uk (u.take d):=by intro u hu;rw[yJ,Ú]at hu;exact hu
  have tY:∀u∈T',u∈T:=fun u hu=>(Dj u hu).1;have tT:(⋃u∈T',A0.À u)⊆vD∪{α:ℝ|¬Õ α}:=by
   intro α Ľ;obtain⟨u,hu,qS⟩:=tc.mp Ľ;by_cases ć:Õ α
   ·left;have z8:u∈T:=tY u hu;have Ŵ:=(cU u z8).1;have ö:=(cU u z8).2;have sY:u≠[]:=by intro ev;rw[ev]at Ŵ;simp at Ŵ;omega
    have bK:α∈Ä (0:ℝ) 1:=B1.ă sY ö qS ć;have BK:(Ö α a:ℝ)=(Ļ (u.take a):ℝ):=A6.ķ Ŵ ö qS ć Gn (by omega);have Jl:aS α a rA sA=d4 u a rA sA:=dz Ŵ ö qS ć Gn (by omega) rA sA;have xf:¬uk (u.take d):=(Dj u hu).2;rw[ob]at xf;simp only[pw]at xf;rw[dS,oJ Nm,k1 Nm]at xf;refine⟨bK,?_⟩;have Ϗ:|((d4 u a rA sA:ℤ):ℝ)|=|(sA:ℝ)*(Ö α a:ℝ)-(rA:ℝ)*(Ö α (a-1):ℝ)|:=by rw[←Jl];unfold aS;push_cast;ring_nf
    rw[Ϗ,BK]at xf;rw[BK];exact xf
   ·right;exact ć
  have H7:volume {α:ℝ|¬Õ α}=0:=by
   have rT:{α:ℝ|¬Õ α}=eX ((↑):ℚ→ℝ):=by ext x;simp[Õ]
   rw[rT];exact(ϊ _).measure_zero volume
  have Fo:(T':b0 (û ℕ)).PairwiseDisjoint (fun u=>A0.À u):=by intro x hx y hy o8;have rR:=tY x (Ō.1 hx);have sW:=tY y (Ō.1 hy);exact A0.ø (by rw[(cU x rR).1,(cU y sW).1]) (cU x rR).2 (cU y sW).2 o8
  have Fz:∑u∈T',‖∫α in A0.À u,f α‖≤Cac:=by
   have kC:∀u∈T',‖∫α in A0.À u,f α‖≤(volume (A0.À u)).toReal:=by intro u hu;have ö:=(cU u (tY u hu)).2;have vh:volume (A0.À u)<⊤:=oK.2 (B5.dV ö);have hb:=cv (μ:=volume) (s:=A0.À u) (f:=f) (C:=1) vh (fun x _=>zt x);simpa[ħ]using hb
   refine Ñ (ġ kC) ?_;have fb:∀u∈T',volume (A0.À u)≠⊤:=fun u hu=>B5.dV (cU u (tY u hu)).2;have gW:∑u∈T',volume (A0.À u)=volume (⋃u∈T',A0.À u):=(fh Fo (fun u _=>A0.Ó u)).symm;have jy:volume vD≠⊤:=by refine ϖ ?_ (Ĕ (fun x hx=>hx.1));rw[Ι];simp
   calc∑u∈T',(volume (A0.À u)).toReal=(∑u∈T',volume (A0.À u)).toReal:=(lH fb).symm
   _=(volume (⋃u∈T',A0.À u)).toReal:=by rw[gW]
   _≤(volume vD).toReal:=by
    refine κ jy ?_;calc volume (⋃u∈T',A0.À u)≤volume (vD∪{α:ℝ|¬Õ α}):=Ĕ tT
    _≤volume vD+volume {α:ℝ|¬Õ α}:=eE _ _
    _=volume vD:=by rw[H7,kt]
   _≤Cac:=Nn
  have I0:‖∑z∈B,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.À u,f α‖≤Cac:=by refine Ñ (aG _ _) ?_;refine Ñ (ġ (fun z _=>aG _ _)) ?_;rw[FA];exact Fz
  have G3:∀z∈G,z∈Z∧uk z:=by intro z hz;rw[i4,Ú]at hz;exact hz
  set Sf:û ℕ→ĩ (û ℕ):=fun z=>(T.filter (fun u=>u.take d=z)).image (fun u=>u.drop d)with Dl;set Qf:û ℕ→ℤ:=fun z=>an z j k b' b_ ct cr with RU;set Rf:û ℕ→ℝ:=fun _=>Real.exp (É*(t:ℝ)+1*H)with RP;set cf:û ℕ→û ℕ→ℂ:=fun z v=>if Ŧ R (z++v) j=w∧Ŧ R (z++v) k=w' then(1:ℂ)else 0 with IL;have f7:∀z∈G,∃qk:ℝ,Real.exp (É*(a:ℝ)-1*H)≤qk∧(1/2)*η*qk≤|((Qf z:ℤ):ℝ)|∧0<qk:=by
   intro z hz;obtain⟨Ud,Uf⟩:=G3 z hz;obtain⟨u,z8,Lg⟩:=qW z Ud;have Ŵ:=(cU u z8).1;have ö:=(cU u z8).2;have sY:u≠[]:=by intro ev;rw[ev]at Ŵ;simp at Ŵ;omega
   have Cd:u∈A6.ũ n a d t 1:=by rw[←vs];exact z8
   have w5:=(A6.ş.mp Cd).2.1;refine⟨(Ļ (u.take a):ℝ),w5.1,?_,ý (ã _) w5.1⟩;obtain⟨α,qS,ć⟩:=A6.Ő ö;have bK:α∈Ä (0:ℝ) 1:=B1.ă sY ö qS ć;have Ko:(Ö α a:ℝ)=(Ļ (u.take a):ℝ):=A6.ķ Ŵ ö qS ć Gn (by omega);have V7:aS α a rA sA=d4 u a rA sA:=dz Ŵ ö qS ć Gn (by omega) rA sA;have qU:η*(Ö α a:ℝ)≤|((aS α a rA sA:ℤ):ℝ)|:=by rw[Ko,V7];have hp:=Uf;rw[ob]at hp;rw[Lg,dS,oJ Nm,k1 Nm]at hp;exact hp
   have MS:=yz u Ŵ ö α qS ć qU;have V6:A7.i6 α j k b' b_ ct cr=Qf z:=by show A7.i6 α j k b' b_ ct cr=an z j k b' b_ ct cr;rw[Lg,pv Km Tl];exact lC Ŵ ö qS ć Gn (by omega) (by omega) b' b_ ct cr
   rw[←V6,←Ko];exact MS
  have FN:∀z∈G,z.length=d∧∀a∈z,0<a:=fun z hz=>Ϣ z (G3 z hz).1;have Jh:∀z∈G,Qf z≠0:=by intro z hz h0;obtain⟨qk,LQ,xv,xb⟩:=f7 z hz;rw[h0]at xv;simp only[n2,F6]at xv;nlinarith only[xv,rO,xb]
  have oa:Real.exp (Ë n)≤(n:ℝ):=by
   have E4:(0:ℝ)<(n:ℝ):=by exact_mod_cast tj
   rw[Ë,lL E4]
  have E6:2*(1:ℝ)+3*1<80*É:=by have h:=A1.d2.1;linarith only[h]
  have RQ:∀z∈G,(Rf z)^2≤(2*η)*(n:ℝ)*|((Qf z:ℤ):ℝ)|:=by
   intro z hz;obtain⟨qk,LQ,xv,xb⟩:=f7 z hz;have Ji:(1/2)*Real.exp (-1*H)*qk≤|((Qf z:ℤ):ℝ)|:=by rw[Xw,←yb];exact xv
   have lW:=A7.h_ (n:=n) (k:=a) ny (del:=1) (cc:=1) E6 (fw (ã _)) (fT (Rf z)) LQ Ji oa;calc(Rf z)^2≤2*Real.exp (-1*H)*((n:ℝ)*|((Qf z:ℤ):ℝ)|):=lW
   _=(2*η)*(n:ℝ)*|((Qf z:ℤ):ℝ)|:=by rw[Xw,←yb];ring
  have Jb:∀z∈G,∀v∈Sf z,v.length=t-d∧(∀a∈v,0<a)∧((A0.Ì (z++v):ℕ):ℝ)≤Rf z:=by
   intro z hz v hv;rw[Dl]at hv;obtain⟨u,hu,rfl⟩:=Ů.mp hv;rw[Ú]at hu;obtain⟨z8,vX⟩:=hu;have Ŵ:=(cU u z8).1;have ö:=(cU u z8).2;have Fu:z++u.drop d=u:=by rw[←vX,Ϻ]
   have Cd:u∈A6.ũ n a d t 1:=by rw[←vs];exact z8
   refine⟨by rw[Ep,Ŵ],fun x hx=>ö x (zR hx),?_⟩;rw[Fu,←A6.b9];exact(A6.ş.mp Cd).2.2.2.2
  have Q4:∀z v,‖cf z v‖≤1:=by
   intro z v;rw[IL];by_cases hc:Ŧ R (z++v) j=w∧Ŧ R (z++v) k=w';·simp[hc]
   ·simp[hc]
  have o_:=cy (ε:=2*η) (by positivity) (n:=n) (d:=d) (k:=t) (by omega) MQ G Qf Rf Sf cf FN Jh RQ Jb Q4;have Po:∀z∈G,∑u∈T.filter (fun u=>u.take d=z),(∫α in A0.À u,f α)=(-1:ℂ)^t*∑v∈Sf z,cf z v*∫α in(A0.Â (z++v) 0)..(A0.Â (z++v) 1),A0.ę ((n:ℝ)*((Qf z:ℤ):ℝ)) α:=by
   intro z hz;have hinj:∀x∈T.filter (fun u=>u.take d=z),∀y∈T.filter (fun u=>u.take d=z),x.drop d=y.drop d→x=y:=by
    intro x hx y hy o8;rw[Ú]at hx hy;calc x=x.take d++x.drop d:=(Ϻ d x).symm
    _=y.take d++y.drop d:=by rw[hx.2,hy.2,o8]
    _=y:=Ϻ d y
   rw[Dl,Ĺ,sJ hinj];refine â rfl (fun u hu=>?_);have S8:=hu;rw[Ú]at S8;obtain⟨z8,vX⟩:=S8;have Ŵ:=(cU u z8).1;have ö:=(cU u z8).2;have Fu:z++u.drop d=u:=by rw[←vX,Ϻ]
   have V4:Qf z=an u j k b' b_ ct cr:=by show an z j k b' b_ ct cr=an u j k b' b_ ct cr;rw[←vX,pv Km Tl]
   have ra:(∫α in A0.À u,f α)=cf z (u.drop d)*∫α in A0.À u,A0.ę ((n:ℝ)*((Qf z:ℤ):ℝ)) α:=by
    rw[←ĝ];refine sl (A0.Ó u) ?_;filter_upwards[B2.Ν]with α ć qS;have vW:cf z (u.drop d)=(if Ŧ R u j=w∧Ŧ R u k=w' then(1:ℂ)else 0):=by show(if Ŧ R (z++u.drop d) j=w∧Ŧ R (z++u.drop d) k=w' then(1:ℂ)else 0)=_;rw[Fu]
    show A1.Ē R w b' b_ α n j*A1.Ē R w' ct cr α n k=cf z (u.drop d)*A0.ę ((n:ℝ)*((Qf z:ℤ):ℝ)) α;rw[vW,V4];exact f2 xS FH tl Ip Ŵ ö Qr Qn w w' b' b_ ct cr n qS ć
   rw[ra,iH ö,Ŵ,Fu];ring
  have vl:‖∑z∈G,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.À u,f α‖≤28*η:=by
   refine Ñ (aG _ _) ?_;have kC:∀z∈G,‖∑u∈T.filter (fun u=>u.take d=z),(∫α in A0.À u,f α)‖=‖∑v∈Sf z,cf z v*∫α in(A0.Â (z++v) 0)..(A0.Â (z++v) 1),A0.ę ((n:ℝ)*((Qf z:ℤ):ℝ)) α‖:=by intro z hz;rw[Po z hz,ŭ,uV,SM,norm_one,fS,ŵ]
   rw[â rfl kC];linarith only[o_]
  have LD:∑u∈T,(∫α in A0.À u,f α)=(∑z∈G,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.À u,f α)+∑z∈B,∑u∈T.filter (fun u=>u.take d=z),∫α in A0.À u,f α:=by rw[←QN,ś]
  have Ja:‖∑u∈T,(∫α in A0.À u,f α)‖≤28*η+Cac:=by rw[LD];exact Ñ (dF _ _) (Ĝ vl I0)
  calc‖∫α in Ä (0:ℝ) 1,f α‖=‖((∫α in Ä (0:ℝ) 1,f α)-∑u∈T,∫α in A0.À u,f α)+∑u∈T,∫α in A0.À u,f α‖:=by congr 1;ring
  _≤‖(∫α in Ä (0:ℝ) 1,f α)-∑u∈T,∫α in A0.À u,f α‖+‖∑u∈T,∫α in A0.À u,f α‖:=dF _ _
  _≤3*(C₀*Real.exp (-c₀*Ò (Ë n)))+(28*η+Cac):=Ĝ jf Ja
  _=3*(C₀*Real.exp (-c₀*Ò (Ë n)))+Cac+28*Real.exp (-Ç n):=by rw[yb,nm];ring
lemma qc{Kc H:ℝ}(R_:1≤Kc)(hH:0≤H):∃m:ℕ,2*Kc≤Real.exp (-H)*2^m∧(m:ℝ)≤(H+Å (2*Kc))/Å 2+1:=by
 have kE:(0:ℝ)<Å 2:=ĳ (by norm_num);set A:ℝ:=Å (2*Kc)with pb;have t8:0≤A:=ţ (by linarith);set x:ℝ:=(H+A)/Å 2 with Lm;have sX:0≤x:=ag (by linarith) kE.le;refine⟨⌈x⌉₊,?_,?_⟩
 ·have U8:x≤((⌈x⌉₊:ℕ):ℝ):=O6 x;have vW:(2:ℝ)^x=Real.exp (H+A):=by rw[de (by norm_num:(0:ℝ)<2),Lm];congr 1;field_simp
  have h2:(2:ℝ)^x≤(2:ℝ)^((⌈x⌉₊:ℕ):ℝ):=i7 (by norm_num) U8;rw[vW,Ų]at h2;have MI:Real.exp A=2*Kc:=lL (by linarith);calc 2*Kc=Real.exp (-H)*Real.exp (H+A):=by rw[←Ņ,show-H+(H+A)=A by ring,MI]
  _≤Real.exp (-H)*(2:ℝ)^(⌈x⌉₊:ℕ):=È h2 (ã _).le
 ·exact(Nat.ceil_lt_add_one sX).le
end B6
namespace C8
open C1 A6 B5 B6
lemma fZ(R:ℕ)(w:ϛ (2*R)→ℕ)(r s:ℤ)(α:ℝ)(n j:ℕ):A1.Ē R w r s α n j*A1.Ē R w 0 0 α n j=A1.Ē R w r s α n j:=by
 have hz:A1.Ē R w 0 0 α n j=(if Ś R α j=w then(1:ℂ)else 0):=by unfold A1.Ē;norm_num[A5.a8]
 rw[hz];unfold A1.Ē;by_cases h:Ś R α j=w;·rw[af h];ring
 ·rw[Ψ h];ring
lemma mC{n:ℕ}(tj:1≤n){R j:ℕ}(xO:j∈ď n)(tl:1≤j)(xS:R≤j)(w:ϛ (2*R)→ℕ){r s:ℤ}(Fn:j+R<(A2.Φ n j).toNat){C₀ c₀:ℝ}(AA:∀i:ℕ,i≤2*þ n→volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(i:ℝ)-1*Ç n)≤(Ö α i:ℝ)∧(Ö α i:ℝ)≤Real.exp (É*(i:ℝ)+1*Ç n))}≤C₀*Real.exp (-c₀*Ò (Ë n))){Cac:ℝ}(Nn:(volume {α:ℝ|α∈Ä (0:ℝ) 1∧|(s:ℝ)*(Ö α j:ℝ)-(r:ℝ)*(Ö α (j-1):ℝ)|<Real.exp (-Ç n)*(Ö α j:ℝ)}).toReal≤Cac):‖∫α in Ä (0:ℝ) 1,A1.Ē R w r s α n j‖≤3*(C₀*Real.exp (-c₀*Ò (Ë n)))+Cac+28*Real.exp (-Ç n):=by
 have yz:∀u:û ℕ,u.length=(A2.Φ n j).toNat→(∀x∈u,0<x)→∀α∈A0.À u,Õ α→Real.exp (-Ç n)*(Ö α j:ℝ)≤|((aS α j r s:ℤ):ℝ)|→(1/2)*Real.exp (-Ç n)*(Ö α j:ℝ)≤|((A7.i6 α j j r s 0 0:ℤ):ℝ)|:=by
  intro u _ _ α _ _ qU;have hz:aS α j (0:ℤ) (0:ℤ)=0:=by unfold aS;ring
  have hQ:A7.i6 α j j r s 0 0=(-1)^j*aS α j r s:=by unfold A7.i6;rw[hz];ring
  rw[hQ];push_cast;rw[Ĳ,nt,fV,q6,fS,ŵ];have rD:(0:ℝ)≤(Ö α j:ℝ):=Ħ _;have rU:(0:ℝ)<Real.exp (-Ç n):=ã _;nlinarith only[qU,ß rU.le rD]
 have h:=B6.c2 tj xO tl xS (fT j) (ay j R) w w Fn yz (C₀:=C₀) (c₀:=c₀) AA (Cac:=Cac) Nn;simpa only[fZ]using h
lemma lQ{R k:ℕ}(FH:R≤k)(w':ϛ (2*R)→ℕ)(α:ℝ)(n:ℕ):A1.Ē R w' 0 0 α n k=((A7.c6 R w' (Ï α (k-R)):ℝ):ℂ):=by
 classical
  rw[A7.iz R k FH w' α];unfold A1.Ē;rw[Θ];by_cases h:α∈A5.mQ R w' k;·have h':Ś R α k=w':=h;rw[af h',af h];norm_num[A5.a8]
  ·have h':¬Ś R α k=w':=h;rw[Ψ h',Ψ h];norm_num
set_option maxHeartbeats 1600000 in lemma nI{n R j k:ℕ}{r s:ℤ}(tl:1≤j)(xS:R≤j)(FH:R≤k)(w w':ϛ (2*R)→ℕ){C₀ c₀:ℝ}(AA:∀i:ℕ,i≤2*þ n→volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(i:ℝ)-1*Ç n)≤(Ö α i:ℝ)∧(Ö α i:ℝ)≤Real.exp (É*(i:ℝ)+1*Ç n))}≤C₀*Real.exp (-c₀*Ò (Ë n))){Kc gam:ℝ}(tM:|(r:ℝ)|+|(s:ℝ)|≤Kc)(Ro:∀qt qj Q nn:ℝ,0≤Q→Real.exp (É*(((A2.a0 n j).toNat:ℕ):ℝ)-1*Ç n)≤qt→qj≤Real.exp (É*(j:ℝ)+1*Ç n)→Q≤Kc*qj→nn≤Real.exp (Ë n)→Real.exp (gam*Ç n)*(nn*Q)≤qt^2)(oa:(n:ℝ)≤Real.exp (Ë n))(xi:j+R≤(A2.a0 n j).toNat)(p6:0<(A2.a0 n j).toNat)(Cw:(A2.a0 n j).toNat≤2*þ n)(JH:Real.exp (2*Ç n-2*É*(((A2.a0 n j).toNat:ℕ):ℝ))≤Real.exp (-Ç n)){fu ό:ℝ}{M:ℕ}(DH:0<fu)(Pd:0<ό)(nL:∀(d Mm:ℕ)(u:û ℕ),u.length=d→(∀a∈u,0<a)→0<d→∀Δ:ℝ,(∀x∈A0.À u,∀y∈A0.À u,Õ x→Õ y→|x-y|≤Δ)→∀(t:ℕ→ℕ)(gg:ℕ→ℝ→ℝ)(K:ℝ),0≤K→(∀i,i<1→A2.Ģ K (gg i))→(∀i,i<1→Ô (gg i))→d+Mm≤t 0→(∀i,i+1<1→t i+Mm≤t (i+1))→|(∫α in A0.À u,∏i∈Æ 1,gg i (Ï α (t i)))-(volume (A0.À u)).toReal*∏i∈Æ 1,∫x,gg i x∂A0.Á|≤(A0.Á (A0.À u)).toReal*(2*Å 2)*(fu*ό^Mm+Δ)*K^1)(eg:(A2.a0 n j).toNat+M+R≤k):‖∫α in Ä (0:ℝ) 1,A1.Ē R w r s α n j*A1.Ē R w' 0 0 α n k‖≤‖∫α in Ä (0:ℝ) 1,A1.Ē R w r s α n j‖+6*(C₀*Real.exp (-c₀*Ò (Ë n)))+4*å*Real.exp (-gam*Ç n)+4*Å 2*(fu*ό^M+Real.exp (-Ç n)):=by
 classical
  set H:ℝ:=Ç n with nm;set kp:ℕ:=(A2.a0 n j).toNat with Cs;set Δ:ℝ:=Real.exp (2*H-2*É*(kp:ℝ))with rQ;have vR:(0:ℝ)<Δ:=ã _;set W:ĩ (û ℕ):=A6.ũ n j (j+R) kp 1 with zB;have Ţ:∀u∈W,u.length=kp∧∀a∈u,0<a:=A6.bC;have tX:∀u∈W,u≠[]:=by intro u hu ev;have hl:=(Ţ u hu).1;rw[ev]at hl;simp at hl;omega
  set dY:ℝ→ℂ:=fun α=>A1.Ē R w r s α n j with vm;set fr:ℝ→ℂ:=fun α=>A1.Ē R w' 0 0 α n k with To;have D9:Ô dY:=A1.bm R w r s n j;have Tn:Ô fr:=A1.bm R w' 0 0 n k;have OO:∀α,‖dY α‖≤1:=fun α=>A1.dn R w r s α n j;have Tp:∀α,‖fr α‖≤1:=fun α=>A1.dn R w' 0 0 α n k;have QC:∀α,‖dY α*fr α‖≤1:=by intro α;rw[ŭ];nlinarith only[OO α,Tp α,Ī (dY α),Ī (fr α)]
  set cW:ℝ:=∫x,A7.c6 R w' x∂A0.Á with ob;have GY:cW=(A0.Á (A2.cylinder (2*R) (A7.gj R w'))).toReal:=A7.eu R w';have TD:(0:ℝ)≤cW:=by rw[GY];exact σ
  have TC:|cW|≤1:=by
   rw[GY,æ σ];have a':A2.cylinder (2*R) (A7.gj R w')⊆Ä (0:ℝ) 1:=fun x hx=>hx.1;have k6:=Ĕ (μ:=A0.Á) a';have BX:(A0.Á (Ä (0:ℝ) 1)).toReal=1:=A3.bq;have fb:A0.Á (Ä (0:ℝ) 1)≠⊤:=by intro hc;rw[hc]at BX;simp at BX
   have dL:=κ fb k6;rw[BX]at dL;exact dL
  have GM:(volume (Ä (0:ℝ) 1\⋃u∈W,A0.À u)).toReal≤3*(C₀*Real.exp (-c₀*Ò (Ë n))):=by rw[zB];exact A6.ar n AA (ay _ _) xi Cw
  have Ob:‖(∫α in Ä (0:ℝ) 1,dY α*fr α)-∑u∈W,∫α in A0.À u,dY α*fr α‖≤3*(C₀*Real.exp (-c₀*Ò (Ë n))):=Ñ (B5.c4 p6 W Ţ (D9.mul Tn) QC) GM;have Sw:‖(∫α in Ä (0:ℝ) 1,dY α)-∑u∈W,∫α in A0.À u,dY α‖≤3*(C₀*Real.exp (-c₀*Ò (Ë n))):=Ñ (B5.c4 p6 W Ţ D9 OO) GM;set Qw:û ℕ→ℤ:=fun u=>an u j j r s 0 0 with Dm;set Ku:û ℕ→ℝ:=fun u=>(n:ℝ)*((Qw u:ℤ):ℝ)with Du;set cu:û ℕ→ℂ:=fun u=>if Ŧ R u j=w then(1:ℂ)else 0 with IE;have Q0:∀u,‖cu u‖≤1:=by intro u;rw[IE];by_cases hc:Ŧ R u j=w<;>simp[hc]
  have GI:∀u∈W,∀α∈A0.À u,Õ α→dY α=cu u*Ù (Ku u*α):=by intro u hu α Ľ ć;have Ŵ:=(Ţ u hu).1;have ö:=(Ţ u hu).2;have vk:=B6.f2 xS xS tl tl Ŵ ö (by omega) (by omega) w w r s 0 0 n Ľ ć;rw[fZ]at vk;rw[vm];simp only at vk⊢;rw[vk];simp only[and_self];congr 1;rw[Du,Dm];exact(B6.ϩ _ _).symm
  have CP:∀u∈W,∀x∈A0.À u,∀y∈A0.À u,Õ x→Õ y→|x-y|≤Δ:=by
   intro u hu x hx y hy Fb Is;have Ŵ:=(Ţ u hu).1;have ö:=(Ţ u hu).2;have w3:x∈Ä (0:ℝ) 1:=B1.ă (tX u hu) ö hx Fb;have sw:y∈Ä (0:ℝ) 1:=B1.ă (tX u hu) ö hy Is;have mH:∀i,i<kp→ç x i=ç y i:=by
    intro i hi;have xP:i<u.length:=by rw[Ŵ];exact hi
    rw[B1.Ŀ w3 Fb hx i xP,B1.Ŀ sw Is hy i xP]
   have xa:Real.exp (É*(kp:ℝ)-1*H)≤(Ö x kp:ℝ):=by have:=A6.er (n:=n) (δ:=1) p6 (ay _ _) xi u hu x hx Fb;exact this.2.2.1
   have kD:=eO w3 sw Fb Is kp mH;have rD:(0:ℝ)<Real.exp (É*(kp:ℝ)-1*H):=ã _;have uK:(0:ℝ)<(Ö x kp:ℝ):=ý rD xa;have vc:Real.exp (É*(kp:ℝ)-1*H)^2≤(Ö x kp:ℝ)^2:=c9 rD.le xa 2;have tK:Real.exp (É*(kp:ℝ)-1*H)^2=Real.exp (2*É*(kp:ℝ)-2*H):=by rw[sq,←Ņ];ring_nf
   have ye:Δ=(Real.exp (2*É*(kp:ℝ)-2*H))⁻¹:=by rw[rQ,←KG];congr 1;ring
   calc|x-y|≤1/(Ö x kp:ℝ)^2:=by rw[ϭ (by positivity)];exact kD
   _≤1/Real.exp (2*É*(kp:ℝ)-2*H):=by refine ϒ (by positivity) ?_;rw[←tK];exact vc
   _=Δ:=by rw[ye,ko]
  have My:∀u∈W,|Ku u| *Δ≤Real.exp (-gam*H):=by
   intro u hu;have Ŵ:=(Ţ u hu).1;have ö:=(Ţ u hu).2;obtain⟨α,Ľ,ć⟩:=A6.Ő ö;have bK:α∈Ä (0:ℝ) 1:=B1.ă (tX u hu) ö Ľ ć;have w5:=A6.er (n:=n) (δ:=1) p6 (ay _ _) xi u hu α Ľ ć;have LR:(Ö α j:ℝ)≤Real.exp (É*(j:ℝ)+1*H):=w5.1.2;have eN:d4 u j (0:ℤ) (0:ℤ)=0:=by unfold d4;ring
   have Ny:Qw u=(-1)^j*d4 u j r s:=by rw[Dm];show an u j j r s 0 0=_;unfold an;rw[eN];ring
   have Jl:aS α j r s=d4 u j r s:=B6.dz Ŵ ö Ľ ć p6 (by omega) r s;have No:|((Qw u:ℤ):ℝ)|=|((aS α j r s:ℤ):ℝ)|:=by rw[Ny,Jl];push_cast;rw[Ĳ,nt,fV,q6,fS,ŵ]
   have FI:|((Qw u:ℤ):ℝ)|≤Kc*(Ö α j:ℝ):=by rw[No];refine Ñ (A1.rx bK ć j tl r s) ?_;exact Î tM (Ħ _)
   have GU:=Ro (Real.exp (É*(kp:ℝ)-1*H)) (Ö α j:ℝ) |((Qw u:ℤ):ℝ)| (n:ℝ) (ÿ _) (fT _) LR FI oa;have tK:Real.exp (É*(kp:ℝ)-1*H)^2=Real.exp (2*É*(kp:ℝ)-2*H):=by rw[sq,←Ņ];ring_nf
   rw[tK]at GU;have Jr:|Ku u|=(n:ℝ)*|((Qw u:ℤ):ℝ)|:=by rw[Du];simp only;rw[Ĳ,æ (Ħ n:(0:ℝ)≤(n:ℝ))]
   have yq:Δ*Real.exp (2*É*(kp:ℝ)-2*H)=1:=by rw[rQ,←Ņ];rw[show 2*H-2*É*(kp:ℝ)+(2*É*(kp:ℝ)-2*H)=0 by ring,wN]
   have Mt:Real.exp (gam*H)*Real.exp (-gam*H)=1:=by rw[←Ņ,show gam*H+-gam*H=0 by ring,wN]
   have Ms:(0:ℝ)<Real.exp (gam*H):=ã _;rw[Jr];have fD:Real.exp (gam*H)*((n:ℝ)*|((Qw u:ℤ):ℝ)|)*Δ≤1:=by
    calc Real.exp (gam*H)*((n:ℝ)*|((Qw u:ℤ):ℝ)|)*Δ≤Real.exp (2*É*(kp:ℝ)-2*H)*Δ:=Î GU vR.le
    _=1:=by rw[l4];exact yq
   have P7:(0:ℝ)≤(n:ℝ)*|((Qw u:ℤ):ℝ)|:=ß (Ħ n) (ÿ _);nlinarith only[fD,Mt,Ms,vR,P7,ã (-gam*H)]
  have f7:∀u∈W,‖(∫α in A0.À u,dY α*fr α)-(cW:ℂ)*∫α in A0.À u,dY α‖≤4*å*Real.exp (-gam*H)*(volume (A0.À u)).toReal+4*Å 2*(fu*ό^M+Real.exp (-H))*(A0.Á (A0.À u)).toReal:=by
   intro u hu;have Ŵ:=(Ţ u hu).1;have ö:=(Ţ u hu).2;have sY:=tX u hu;obtain⟨β,zb,cb⟩:=A6.Ő ö;have QK:=B8.a1 sY ö fr Tn 1 ľ (fun α _ _=>Tp α) (Ku u) zb cb Δ (fun α Ľ ć=>CP u hu α Ľ β zb ć cb);have QJ:=B8.a1 sY ö (fun _=>(1:ℂ)) Ċ 1 ľ (fun α _ _=>by simp) (Ku u) zb cb Δ (fun α Ľ ć=>CP u hu α Ľ β zb ć cb);have Ca:=nL kp M u Ŵ ö p6 Δ (CP u hu) (fun _=>k-R) (fun _=>A7.c6 R w') 2 (by norm_num) (fun i _=>A7.r8 R w') (fun i _=>A7.ij R w') (by show kp+M≤k-R;omega) (fun i hi=>absurd hi (by omega));simp only[oP,pow_one]at Ca;rw[←ob]at Ca;set S:b0 ℝ:=A0.À u with pa;set V:ℝ:=(volume S).toReal with GV;set ν:ℝ:=(A0.Á S).toReal with Pj;have VV:(0:ℝ)≤V:=σ;have Bh:(0:ℝ)≤ν:=σ;have xR:ü S:=A0.Ó u;set τ:ℂ:=Ù (Ku u*β)with Hs;have Pc:‖τ‖=1:=A1.ϰ _;have Wo:(∫α in S,dY α*fr α)=cu u*∫α in S,fr α*Ù (Ku u*α):=by rw[←ĝ];refine sl xR ?_;filter_upwards[B2.Ν]with α ć yd;rw[GI u hu α yd ć];ring
   have Wn:(∫α in S,dY α)=cu u*∫α in S,Ù (Ku u*α):=by rw[←ĝ];refine sl xR ?_;filter_upwards[B2.Ν]with α ć yd;exact GI u hu α yd ć
   have GK:2*å*|Ku u| *Δ*1*V≤2*å*Real.exp (-gam*H)*V:=by
    have h1:|Ku u| *Δ≤Real.exp (-gam*H):=My u hu;have hc:(0:ℝ)≤2*å*V:=ß (by positivity) VV;calc 2*å*|Ku u| *Δ*1*V=(2*å*V)*(|Ku u| *Δ):=by ring
    _≤(2*å*V)*Real.exp (-gam*H):=È h1 hc
    _=2*å*Real.exp (-gam*H)*V:=by ring
   have yB:(∫SH in S,(1:ℂ))=(V:ℂ):=by rw[dH,GV];simp[ħ]
   have MA:‖(∫α in S,fr α*Ù (Ku u*α))-τ*∫α in S,fr α‖≤2*å*Real.exp (-gam*H)*V:=Ñ QK GK;have Mz:‖(∫α in S,Ù (Ku u*α))-(V:ℂ)*τ‖≤2*å*Real.exp (-gam*H)*V:=by
    have sz:(∫α in S,(fun _:ℝ=>(1:ℂ)) α*Ù (Ku u*α))-Ù (Ku u*β)*(∫α in S,(fun _:ℝ=>(1:ℂ)) α)=(∫α in S,Ù (Ku u*α))-(V:ℂ)*τ:=by simp only[ŵ];rw[yB,Hs];ring
    rw[←sz];exact Ñ QJ GK
   have Wk:(∫α in S,fr α)=((∫α in S,A7.c6 R w' (Ï α (k-R)):ℝ):ℂ):=by rw[←eC];refine aq xR ?_;intro α _;exact lQ FH w' α n
   have Ma:‖(∫α in S,fr α)-(V:ℂ)*(cW:ℂ)‖≤4*Å 2*(fu*ό^M+Real.exp (-H))*ν:=by
    have Ϗ:(∫α in S,fr α)-(V:ℂ)*(cW:ℂ)=(((∫α in S,A7.c6 R w' (Ï α (k-R)))-V*cW:ℝ):ℂ):=by rw[Wk];push_cast;ring
    rw[Ϗ,ź,à];refine Ñ Ca ?_;have Ŏ:fu*ό^M+Δ≤fu*ό^M+Real.exp (-H):=by have hd:Δ≤Real.exp (-Ç n):=JH;rw[nm];linarith
    have tO:(0:ℝ)≤4*Å 2*ν:=by
     have h3:(0:ℝ)≤Å 2:=ţ (by norm_num);have:(0:ℝ)≤4*Å 2:=by linarith
     exact ß this Bh
    calc ν*(2*Å 2)*(fu*ό^M+Δ)*2=(4*Å 2*ν)*(fu*ό^M+Δ):=by ring
    _≤(4*Å 2*ν)*(fu*ό^M+Real.exp (-H)):=È Ŏ tO
    _=4*Å 2*(fu*ό^M+Real.exp (-H))*ν:=by ring
   have Jn:‖(cW:ℂ)‖≤1:=by rw[ź,à];exact TC
   have qV:‖(∫α in S,fr α*Ù (Ku u*α))-(cW:ℂ)*(∫α in S,Ù (Ku u*α))‖≤4*å*Real.exp (-gam*H)*V+4*Å 2*(fu*ό^M+Real.exp (-H))*ν:=by
    have ś:(∫α in S,fr α*Ù (Ku u*α))-(cW:ℂ)*(∫α in S,Ù (Ku u*α))=((∫α in S,fr α*Ù (Ku u*α))-τ*∫α in S,fr α)+τ*((∫α in S,fr α)-(V:ℂ)*(cW:ℂ))-(cW:ℂ)*((∫α in S,Ù (Ku u*α))-(V:ℂ)*τ):=by ring
    rw[ś];refine Ñ (wJ _ _) ?_;refine Ñ (Ĝ (dF _ _) (fT _)) ?_;have e2:‖τ*((∫α in S,fr α)-(V:ℂ)*(cW:ℂ))‖≤4*Å 2*(fu*ό^M+Real.exp (-H))*ν:=by rw[ŭ,Pc,ŵ];exact Ma
    have e3:‖(cW:ℂ)*((∫α in S,Ù (Ku u*α))-(V:ℂ)*τ)‖≤2*å*Real.exp (-gam*H)*V:=by rw[ŭ];refine Ñ (Î Jn (Ī _)) ?_;rw[ŵ];exact Mz
    linarith[MA,e2,e3]
   rw[Wo,Wn];rw[show(cu u*∫α in S,fr α*Ù (Ku u*α))-(cW:ℂ)*(cu u*∫α in S,Ù (Ku u*α))=cu u*((∫α in S,fr α*Ù (Ku u*α))-(cW:ℂ)*∫α in S,Ù (Ku u*α))from by ring,ŭ];refine Ñ (Î (Q0 u) (Ī _)) ?_;rw[ŵ];exact qV
  have LC:∑u∈W,(volume (A0.À u)).toReal≤1:=B8.gA W kp p6 Ţ;have HN:∑u∈W,(A0.Á (A0.À u)).toReal≤1:=B8.fA W kp Ţ;have Ia:(0:ℝ)≤4*Å 2*(fu*ό^M+Real.exp (-H)):=by
   have h1:(0:ℝ)≤fu*ό^M:=by positivity
   have h2:(0:ℝ)<Real.exp (-H):=ã _;have h3:(0:ℝ)≤Å 2:=ţ (by norm_num);positivity
  have Mx:(0:ℝ)≤4*å*Real.exp (-gam*H):=by positivity
  have RL:‖(∑u∈W,∫α in A0.À u,dY α*fr α)-(cW:ℂ)*∑u∈W,∫α in A0.À u,dY α‖≤4*å*Real.exp (-gam*H)+4*Å 2*(fu*ό^M+Real.exp (-H)):=by rw[Ĺ,←Υ];refine Ñ (aG _ _) ?_;refine Ñ (ġ f7) ?_;rw[Ũ,←Ĺ,←Ĺ];have h1:4*å*Real.exp (-gam*H)*∑u∈W,(volume (A0.À u)).toReal≤4*å*Real.exp (-gam*H):=DP Mx LC;have h2:4*Å 2*(fu*ό^M+Real.exp (-H))*∑u∈W,(A0.Á (A0.À u)).toReal≤4*Å 2*(fu*ό^M+Real.exp (-H)):=DP Ia HN;linarith
  have TB:‖(cW:ℂ)‖≤1:=by rw[ź,à];exact TC
  have tR:‖(∫α in Ä (0:ℝ) 1,dY α*fr α)-(cW:ℂ)*∫α in Ä (0:ℝ) 1,dY α‖≤6*(C₀*Real.exp (-c₀*Ò (Ë n)))+4*å*Real.exp (-gam*H)+4*Å 2*(fu*ό^M+Real.exp (-H)):=by
   have vk:(∫α in Ä (0:ℝ) 1,dY α*fr α)-(cW:ℂ)*∫α in Ä (0:ℝ) 1,dY α=((∫α in Ä (0:ℝ) 1,dY α*fr α)-∑u∈W,∫α in A0.À u,dY α*fr α)+((∑u∈W,∫α in A0.À u,dY α*fr α)-(cW:ℂ)*∑u∈W,∫α in A0.À u,dY α)-(cW:ℂ)*((∫α in Ä (0:ℝ) 1,dY α)-∑u∈W,∫α in A0.À u,dY α):=by ring
   rw[vk];refine Ñ (wJ _ _) ?_;refine Ñ (Ĝ (dF _ _) (fT _)) ?_;have e3:‖(cW:ℂ)*((∫α in Ä (0:ℝ) 1,dY α)-∑u∈W,∫α in A0.À u,dY α)‖≤3*(C₀*Real.exp (-c₀*Ò (Ë n))):=by rw[ŭ];have h0:(0:ℝ)≤‖(∫α in Ä (0:ℝ) 1,dY α)-∑u∈W,∫α in A0.À u,dY α‖:=Ī _;nlinarith only[TB,Sw,h0,Ī ((cW:ℂ))]
   linarith[Ob,RL,e3]
  have GC:‖(cW:ℂ)*∫α in Ä (0:ℝ) 1,dY α‖≤‖∫α in Ä (0:ℝ) 1,dY α‖:=by rw[ŭ];have h0:(0:ℝ)≤‖∫α in Ä (0:ℝ) 1,dY α‖:=Ī _;nlinarith only[TB,h0]
  have vZ:‖∫α in Ä (0:ℝ) 1,dY α*fr α‖≤‖(∫α in Ä (0:ℝ) 1,dY α*fr α)-(cW:ℂ)*∫α in Ä (0:ℝ) 1,dY α‖+‖(cW:ℂ)*∫α in Ä (0:ℝ) 1,dY α‖:=by have:=dF ((∫α in Ä (0:ℝ) 1,dY α*fr α)-(cW:ℂ)*∫α in Ä (0:ℝ) 1,dY α) ((cW:ℂ)*∫α in Ä (0:ℝ) 1,dY α);simpa using this
  linarith[vZ,tR,GC]
end C8
namespace C2
lemma sr{K:ℕ}(f:ℤ→ℂ):∑r∈Ğ (-(K:ℤ)) (K:ℤ),f (-r)=∑r∈Ğ (-(K:ℤ)) (K:ℤ),f r:=by
 refine Finset.sum_nbij' (fun r=>-r) (fun r=>-r) ?_ ?_ ?_ ?_ ?_;·intro a ha;simp only[Η]at ha⊢;omega
 ·intro a ha;simp only[Η]at ha⊢;omega
 ·intro a _;exact DO a
 ·intro a _;exact DO a
 ·intro a _;rfl
lemma tx(t:ℝ):(oH ℂ) (Ù t)=Ù (-t):=by simp only[Ù,←Complex.exp_conj];congr 1;simp only[map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat];push_cast;ring
def j5{R K:ℕ}(U:è R K):è R K where
 coeff w r s:=(oH ℂ) (U.coeff w (-r) (-s));gy:=U.gy;coeff_support:=by intro w r s hw;rw[U.coeff_support w (-r) (-s) hw,map_zero]
 ld:=by intro w r s h;rw[U.ld w (-r) (-s) (by simpa using h),map_zero]
def k8{R K:ℕ}(U V:è R K):è R K where
 coeff w r s:=U.coeff w r s+V.coeff w r s;gy:=U.gy∪V.gy;coeff_support:=by intro w r s hw;rw[U.coeff_support w r s (fun h=>hw (xN _ h)),V.coeff_support w r s (fun h=>hw (wO _ h)),kt]
 ld:=by intro w r s h;rw[U.ld w r s h,V.ld w r s h,kt]
def j4{R K:ℕ}(c:ℂ)(U:è R K):è R K where
 coeff w r s:=c*U.coeff w r s;gy:=U.gy;coeff_support:=by intro w r s hw;rw[U.coeff_support w r s hw,mul_zero]
 ld:=by intro w r s h;rw[U.ld w r s h,mul_zero]
lemma l1{R K:ℕ}(U V:è R K)(w:cV R):(k8 U V).aa w=U.aa w+V.aa w:=by simp only[è.aa,k8,add_mul,Ũ]
lemma ls{R K:ℕ}(c:ℂ)(U:è R K)(w:cV R):(j4 c U).aa w=c*U.aa w:=by simp only[è.aa,j4,lD,Ĺ]
lemma lt{R K:ℕ}(U:è R K)(w:cV R):(j5 U).aa w=(oH ℂ) (U.aa w):=by
 have os:∀G:ℤ→ℤ→ℂ,∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),G r s=∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),G (-r) (-s):=by intro G;rw[←sr (fun r=>∑s∈Ğ (-(K:ℤ)) (K:ℤ),G r s)];exact â rfl fun r _=>(sr (fun s=>G (-r) s)).symm
 have LH:(oH ℂ) (U.aa w)=∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),(oH ℂ) (U.coeff (kL R w) r s)*Ù (-((r:ℝ)*D5 w (-1)+(s:ℝ)*D5 w 0)):=by simp only[è.aa,map_sum,map_mul,tx]
 rw[LH,os (fun r s=>(oH ℂ) (U.coeff (kL R w) r s)*Ù (-((r:ℝ)*D5 w (-1)+(s:ℝ)*D5 w 0)))];refine â rfl fun r _=>â rfl fun s _=>?_;simp only[j5];congr 2;push_cast;ring
def bT{R K:ℕ}(U:è R K):è R K:=j4 (1/2) (k8 U (j5 U))
lemma mN{R K:ℕ}(U:è R K)(w:cV R):(bT U).aa w=((U.aa w).re:ℂ):=by rw[bT,ls,l1,lt,Complex.add_conj];push_cast;ring
lemma e5{R K:ℕ}(P:è R K)(n j:ℕ):Ô fun α:ℝ=>P.at α n j:=by
 unfold è.at;refine jx _ fun r _=>jx _ fun s _=>sH ?_ ?_;·exact(T3 (f:=fun v:ϛ (2*R)→ℕ=>P.coeff v r s)).comp (measurable_pi_lambda _ fun _=>A1.ĵ _)
 ·exact A1.Ź.measurable.comp (((A1.jM n j).const_mul _).add ((fp n j).const_mul _))
lemma bH{R K:ℕ}(P:è R K)(α:ℝ)(n j:ℕ):‖P.at α n j‖≤∑w∈P.gy,∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖:=by
 classical
  have Ŏ:‖P.at α n j‖≤∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),‖P.coeff (Ś R α j) r s‖:=by refine(aG _ _).trans (ġ fun r _=>?_);refine(aG _ _).trans (ġ fun s _=>?_);rw[ŭ,A1.ϰ,Ϝ]
  refine Ŏ.trans ?_;by_cases hw:Ś R α j∈P.gy;·exact j3 (f:=fun w=>∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖) (fun w _=>c1 fun _ _=>c1 fun _ _=>Ī _) hw
  ·have eN:∀r s:ℤ,P.coeff (Ś R α j) r s=0:=fun r s=>P.coeff_support _ r s hw;simp only[eN,sE,xM];exact c1 fun _ _=>c1 fun _ _=>c1 fun _ _=>Ī _
lemma iX{R K:ℕ}(P:è R K)(n j:ℕ):MemLp (fun α=>(P.at α n j).re) 2 (volume.restrict (Ä (0:ℝ) 1)):=by classical refine qg ((oG.comp (e5 P n j)).aestronglyMeasurable) (∑w∈P.gy,∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),‖P.coeff w r s‖) (ä fun α=>?_);refine Ñ ?_ (bH P α n j);rw[à];exact iE _
abbrev rf:ϑ ℝ:=volume.restrict (Ä (0:ℝ) 1)
def oU{R' K:ℕ}(P:è R' K)(n:ℕ)(α:ℝ):ℝ:=(1/Ë n)*∑j∈ď n,(-1:ℝ)^j*(P.at α n j).re
lemma nN(R':ℕ):∀ᶠn:ℕ in Ę,∀j∈ď n,R'+1≤j:=by
 filter_upwards[A5.ϯ.eventually_ge_atTop ((R'+1:ℝ)/200)]with n hn;intro j hj;rw[ď,Ú]at hj;have OJ:=hj.2.1;have Ϗ:(R'+1:ℝ)≤200*Ç n:=by nlinarith
 exact_mod_cast(Ϗ.trans OJ)
lemma h9{R' K:ℕ}(P:è R' K)(n j:ℕ)(hj:R'+1≤j)(α:ℝ):(bT P).at α n j=((P.at α n j).re:ℂ):=by rw[←è.gM (bT P) α n j hj,mN,è.gM P α n j hj]
lemma pQ{R' K:ℕ}(P:è R' K)(n j:ℕ)(hj:R'+1≤j)(α:ℝ):((bT P).at α n j).re=(P.at α n j).re:=by rw[h9 P n j hj];simp
lemma nb{R M K:ℕ}(P:è (R+M) K)(n:ℕ)(hn:∀j∈ď n,R+M+1≤j):oU (bT P) n=oU P n:=by funext α;unfold oU;congr 1;apply â rfl;intro j hj;rw[pQ P n j (hn j hj)]
lemma kz(n:ℕ)(F:ℕ→ℕ→ℝ):∑j∈ď n,∑k∈ď n,(if j<k then F j k else 0)=∑p∈Č n,F p.1 p.2:=by simp[Č,Finset.sum_filter,rc]
lemma j6(n:ℕ)(F:ℕ→ℕ→ℝ)(HM:∀j k,F j k=F k j):∑j∈ď n,∑k∈ď n,(if j=k then 0 else F j k)=2*∑p∈Č n,F p.1 p.2:=by
 have ś:∀j k:ℕ,(if j=k then 0 else F j k)=(if j<k then F j k else 0)+(if k<j then F j k else 0):=by
  intro j k;by_cases h:j=k;·simp[h]
  ·rcases lt_or_gt_of_ne h with vh|D8;·simp[h,vh,F_ vh.le]
   ·simp[h,D8,F_ D8.le]
 simp_rw[ś,Ũ];rw[kz n F];have HR:(∑j∈ď n,∑k∈ď n,(if k<j then F j k else 0))=∑j∈ď n,∑k∈ď n,(if j<k then F j k else 0):=by rw[tu];apply â rfl;intro j hj;apply â rfl;intro k hk;rw[HM]
 rw[HR,kz n F];ring
lemma sP{s:ĩ (ℕ×ℕ)}(F:(ℕ×ℕ)→ℝ)(uz:ĩ (ℕ×ℕ))(D δ:ℝ)(wj:∀p,0≤F p)(G5:0≤D)(Bi:0≤δ)(hD:∀p∈s,F p≤D)(vl:∀p∈s,p∉uz→F p≤δ):∑p∈s,F p≤(uz.card:ℝ)*D+(s.card:ℝ)*δ:=by
 classical
  rw[←qF s (fun p=>p∈uz)];calc
  ∑p∈s.filter (fun p=>p∈uz),F p+∑p∈s.filter (fun p=>¬p∈uz),F p≤((s.filter (fun p=>p∈uz)).card:ℝ)*D+((s.filter (fun p=>¬p∈uz)).card:ℝ)*δ:=by
   gcongr
   ·calc∑p∈s.filter (fun p=>p∈uz),F p≤∑_p∈s.filter (fun p=>p∈uz),D:=by gcongr with p hp;exact hD p (Ú.mp hp).1
    _=((s.filter (fun p=>p∈uz)).card:ℝ)*D:=by rw[fI,dE]
   ·calc∑p∈s.filter (fun p=>¬p∈uz),F p≤∑_p∈s.filter (fun p=>¬p∈uz),δ:=by gcongr with p hp;exact vl p (Ú.mp hp).1 (Ú.mp hp).2
    _=((s.filter (fun p=>¬p∈uz)).card:ℝ)*δ:=by rw[fI,dE]
  _≤(uz.card:ℝ)*D+(s.card:ℝ)*δ:=by
   have hb:((s.filter (fun p=>p∈uz)).card:ℝ)≤uz.card:=by exact_mod_cast k5 (by intro p hp;simp_all)
   have hs:((s.filter (fun p=>¬p∈uz)).card:ℝ)≤ s.card:=by exact_mod_cast k5 (x1 _ _)
   exact Ĝ (Î hb G5) (Î hs Bi)
def bk{R' K:ℕ}(Q:è R' K)(n:ℕ)(p:ℕ×ℕ):ℝ:=‖(∫α in Ä (0:ℝ) 1,Q.at α n p.1*Q.at α n p.2)-Q.é*Q.é‖
def bt{R' K:ℕ}(Q:è R' K):ℝ:=∑w∈Q.gy,∑r∈Ğ (-(K:ℤ)) (K:ℤ),∑s∈Ğ (-(K:ℤ)) (K:ℤ),‖Q.coeff w r s‖
lemma oV{R' K:ℕ}(Q:è R' K)(n:ℕ)(p:ℕ×ℕ):0≤bk Q n p:=Ī _
lemma kP{R' K:ℕ}(Q:è R' K)(n j k:ℕ):‖∫α in Ä (0:ℝ) 1,Q.at α n j*Q.at α n k‖≤(bt Q)^2:=by
 have h:=aP (μ:=rf) (C:=(bt Q)^2) (f:=fun α:ℝ=>Q.at α n j*Q.at α n k) (ä fun α=>by
  rw[ŭ];have xO:‖Q.at α n j‖≤bt Q:=by simpa[bt]using bH Q α n j
  have Kk:‖Q.at α n k‖≤bt Q:=by simpa[bt]using bH Q α n k
  rw[sq];exact ī xO Kk (Ī _) (by exact Ñ (Ī _) xO));simpa[bt,sq]using h
lemma la{R' K:ℕ}(Q:è R' K)(n:ℕ)(p:ℕ×ℕ):bk Q n p≤(bt Q)^2+‖Q.é*Q.é‖:=by exact(wJ _ _).trans (Ĝ (kP Q n p.1 p.2) mY)
def Ł{R' K:ℕ}(Q:è R' K)(n j k:ℕ):ℝ:=∫α in Ä (0:ℝ) 1,(Q.at α n j).re*(Q.at α n k).re
lemma dI{R' K:ℕ}(Q:è R' K)(n j:ℕ):MemLp (fun α:ℝ=>Q.at α n j) 2 rf:=by refine qg (e5 Q n j).aestronglyMeasurable (bt Q) ?_;filter_upwards[]with α;simpa[bt]using bH Q α n j
lemma sQ{R' K:ℕ}(Q:è R' K)(n j k:ℕ):Ł Q n j k=Ł Q n k j:=by apply Ď;filter_upwards[]with α;ring
lemma fK{R' K:ℕ}(Q:è R' K)(n j k:ℕ)(hj:R'+1≤j)(hk:R'+1≤k)(gH:∀α,Q.at α n j=(((Q.at α n j).re:ℝ):ℂ)∧Q.at α n k=(((Q.at α n k).re:ℝ):ℂ)):|Ł Q n j k-(Q.é*Q.é).re|≤bk Q n (j,k):=by
 have hint:(∫α in Ä (0:ℝ) 1,Q.at α n j*Q.at α n k).re=Ł Q n j k:=by
  change(∫α,Q.at α n j*Q.at α n k∂rf).re=_;have hi:ł (fun α:ℝ=>Q.at α n j*Q.at α n k) rf:=(dI Q n j).integrable_mul (dI Q n k);calc(∫α,Q.at α n j*Q.at α n k∂rf).re=∫α,(Q.at α n j*Q.at α n k).re∂rf:=(Xx (𝕜:=ℂ) hi).symm
  _=Ł Q n j k:=by unfold Ł;apply Ď;filter_upwards[]with α;rw[(gH α).1,(gH α).2];simp
 rw[←hint];change|((∫α in Ä (0:ℝ) 1,Q.at α n j*Q.at α n k)-Q.é*Q.é).re|≤_;exact iE _
lemma mA{R' K:ℕ}(Q:è R' K)(n:ℕ):∫α,(oU Q n α)^2∂rf=(1/Ë n)^2*∑j∈ď n,∑k∈ď n,((-1:ℝ)^j*(-1:ℝ)^k)*Ł Q n j k:=by
 unfold oU;have hp:∀α:ℝ,((1/Ë n)*∑j∈ď n,(-1:ℝ)^j*(Q.at α n j).re)^2=(1/Ë n)^2*∑j∈ď n,∑k∈ď n,(((-1:ℝ)^j*(-1:ℝ)^k)*((Q.at α n j).re*(Q.at α n k).re)):=by
  intro α;calc((1/Ë n)*∑j∈ď n,(-1:ℝ)^j*(Q.at α n j).re)^2=(1/Ë n)^2*((∑j∈ď n,(-1:ℝ)^j*(Q.at α n j).re)*∑k∈ď n,(-1:ℝ)^k*(Q.at α n k).re):=by ring
  _=_:=by rw[gP];ring
 rw[Ď (ä hp),ĝ];congr 1;change(∫a,∑j∈ď n,∑k∈ď n,(-1:ℝ)^j*(-1:ℝ)^k*((Q.at a n j).re*(Q.at a n k).re)∂rf)=_;have kC(j k:ℕ):ł (fun a:ℝ=>(-1:ℝ)^j*(-1:ℝ)^k*((Q.at a n j).re*(Q.at a n k).re)) rf:=((iX Q n j).integrable_mul (iX Q n k)).const_mul _;rw[Ķ (μ:=rf) (ď n) (fun j _=>En (ď n) (fun k _=>kC j k))];apply â rfl;intro j hj;rw[Ķ (μ:=rf) (ď n) (fun k _=>kC j k)];apply â rfl;intro k hk;rw[ĝ];rfl
end C2
lemma Hk(x:ℝ)(j:ℕ):(Nat.rec (motive:=fun _↦ℕ×ℕ) (1,ç x 0) (fun i p↦(p.2,ç x (i+1)*p.2+p.1)) j:ℕ×ℕ)=(Ö x j,Ö x (j+1)):=by induction j with|zero=>rfl|succ i ih=>simp only[ih];rfl
lemma Hj(x:ℝ)(n j:ℕ):be ((n:ℝ)*∏i∈Æ j,Ï x i)=b4 x n j:=by cases j with|zero=>simp[b4]|succ i=>rfl
lemma KO(F:ℕ→ℝ→ℂ):(∫x in Ä (0:ℝ) 1,(∫y in Ä (0:ℝ) 1,F (ç x 0) y)/(1+x))/Å 2=ů F:=by
 unfold ů;rw[←C6.dN,bX,aI (by fun_prop) (by simp),←u5];refine aq Đ fun x hx=>?_;have h1:(0:ℝ)<1+x:=by linarith[hx.1]
 have h2:(0:ℝ)<Å 2:=ĳ (by norm_num);have h3:((1:ℂ)+(x:ℂ))≠0:=by exact_mod_cast h1.ne'
 have h4:((Å 2:ℝ):ℂ)≠0:=by exact_mod_cast h2.ne'
 rw[Š (by positivity),iC];push_cast;field_simp
def O2:Prop:=∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {α:ℝ|α∈Ä (0:ℝ) 1∧v< |Å (Ö α r:ℝ)-É*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Å (r+1))^2))
def TT:Prop:=∃C c:ℝ,0<C∧0<c∧∀r:ℕ,1≤r→∀v:ℝ,0<v→(volume {x:ℝ|x∈Ä 0 1∧v< |Å ((Nat.rec (motive:=fun _↦ℕ×ℕ) (1,ç x 0) (fun i p↦(p.2,ç x (i+1)*p.2+p.1)) r:ℕ×ℕ).1:ℝ)-å^2/(12*Å 2)*r|}).toReal≤C*Real.exp (-c*min (v^2/r) (v/(1+Å (r+1))^2))
lemma Xa:TT↔O2:=by unfold TT O2 É;simp only[Hk]
def SK:Prop:=∀(r:ℕ)(D A:ℝ),0<D→0<A→∃C:ℝ,0<C∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,(∀á,á<r→ul D (Ë n) (F á))→‖(∫α in Ä (0:ℝ) 1,∏á∈Æ r,F á (ç α (j á)) (aY α n (j á)))-∏á∈Æ r,ů (F á)‖≤C*(Ë n)^(-A)
def Og:Prop:=∀(r:ℕ)(D A:ℝ),0<D→0<A→∃C:ℝ,0<C∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,(∀l<r,j l∈ď n)→(∀l,l+1<r→200*Ç n≤(j (l+1):ℝ)-j l)→(∀i l,i<l→l<r→200*Ç n≤|(j l:ℝ)-(þ n+j i)/2|)→∀F:ℕ→ℕ→ℝ→ℂ,(∀l<r,∃c:ℕ→ℤ→ℂ,(∀(a:ℕ)(v:ℤ),Å n^D<a∨Å n^D< |(v:ℝ)|→c a v=0)∧∑' p:ℕ×ℤ,‖c p.1 p.2‖≤Å n^D∧∀a y,F l a y=∑' v:ℤ,c a v*Ù (v*y))→‖(∫x in Ä (0:ℝ) 1,∏l∈Æ r,F l (ç x (j l)) (be (n*∏i∈Æ (j l+1),Ï x i)))-∏l∈Æ r,(∫x in Ä (0:ℝ) 1,(∫y in Ä (0:ℝ) 1,F l (ç x 0) y)/(1+x))/Å 2‖≤C*Å n^(-A)
lemma Ew(h:SK):Og:=by
 intro r D A hD hA;obtain⟨C,hC,h1⟩:=h r D A hD hA;refine⟨C,hC,?_⟩;filter_upwards[h1,ŝ 2]with n hn L7 j hj eg lW F hF;have hL:0<Ë n:=ĳ (by exact_mod_cast L7);have hH:0<Ç n:=į hL _;let j':ℕ→ℕ:=fun l=>if l<r then j l else 0;have GD:∀l<r,j' l=j l:=fun l hl=>af hl;have Ŏ:∀l,l+1<r→j l<j (l+1):=fun l hl=>by
  have:=eg l hl;have h2:(j l:ℝ)<j (l+1):=by linarith
  exact_mod_cast h2
 have dL:∀l l',l<l'→l'<r→j l<j l':=by intro l l' Ql;induction l',Ql using Nat.le_induction with|base=>exact fun hr=>Ŏ l hr|succ k _ ih=>exact fun hr=>(ih (by omega)).trans (Ŏ k hr)
 have hg:ao n r j':=by
  refine⟨⟨fun l hl=>Ψ (by omega),fun l l' Ql Tj=>?_,fun l hl=>?_⟩,fun l hl=>?_,fun i l Vj hl=>?_⟩;·rw[GD l (by omega),GD l' Tj];exact dL l l' Ql Tj
  ·rw[GD l hl];exact hj l hl
  ·rw[GD l (by omega),GD (l+1) hl];exact eg l hl
  ·rw[GD l hl,GD i (by omega)];exact lW i l Vj hl
 have h2:=hn j' hg F (fun l hl=>by obtain⟨c,h3,h5,h6⟩:=hF l hl;exact⟨c,fun a v Rn=>h3 a v (Or.inl Rn),fun a v Rn=>h3 a v (Or.inr Rn),h5,h6⟩);have h3:∀x:ℝ,∏á∈Æ r,F á (ç x (j' á)) (aY x n (j' á))=∏á∈Æ r,F á (ç x (j á)) (aY x n (j á)):=fun x=>ė rfl fun l hl=>by rw[GD l (ò.1 hl)]
 simp only[h3]at h2;simp only[KO];exact h2
def SJ:Prop:=∀(R M K:ℕ)(P:è (R+M) K),ê (fun n:ℕ=>∫α,(C2.oU P n α)^2∂C2.rf) Ę (𝓝 0)
def Of:Prop:=∀(R K:ℕ)(c:(ϛ (2*R)→ℕ)→ℤ→ℤ→ℂ),{w|c w≠0}.Finite→(∀w r s,K<r.natAbs+s.natAbs→c w r s=0)→ê (fun n:ℕ↦(∫x in Ä (0:ℝ) 1,(∑j∈ď n,(-1)^j*(∑r∈Ğ (-K:ℤ) K,∑s∈Ğ (-K:ℤ) K,c (fun i↦ç x (j+i-R)) r s*Ù (r*be (n*∏i∈Æ j,Ï x i)+s*be (n*∏i∈Æ (j+1),Ï x i))).re)^2)/Å n^2) Ę (𝓝 0)
lemma Pa{R K:ℕ}(P:è R K)(n:ℕ):∫α,(C2.oU P n α)^2∂C2.rf=(∫x in Ä (0:ℝ) 1,(∑j∈ď n,(-1)^j*(∑r∈Ğ (-K:ℤ) K,∑s∈Ğ (-K:ℤ) K,P.coeff (fun i↦ç x (j+i-R)) r s*Ù (r*be (n*∏i∈Æ j,Ï x i)+s*be (n*∏i∈Æ (j+1),Ï x i))).re)^2)/Å n^2:=by rw[←u5];refine Ď (ä fun x=>?_);simp only[Hj];change(1/Ë n*_)^2=_/Ë n^2;rw[uW,ko,inv_pow,SN];rfl
lemma Ev(h:SJ):Of:=by
 intro R K c fb Q5;have h1:=h R 0 K ⟨c,fb.toFinset,fun w r s hw=>by
  have h2:c w=0:=by by_contra h3;exact hw (fb.mem_toFinset.2 h3)
  rw[h2];rfl,Q5⟩;simp only[Pa]at h1;exact h1
variable[Fact O2]
namespace B2
lemma lw:O2:=Fact.out
lemma ft(δ:ℝ)(mj:0<δ):∃C c:ℝ,0<C∧0<c∧A5.sf C δ c:=nP lw δ mj
end B2
namespace B8
open A2 B4 B1 C1 A6
set_option maxHeartbeats 1600000 in lemma fn(r:ℕ)(D:ℝ)(hD:0<D):∃C c₀ ρ:ℝ,0<C∧0<c₀∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,∀c:ℕ→ℕ→ℤ→ℂ,Ŗ r D (Ë n) F c→∀v∈ξ r D (Ë n),v≠0→∃jW jV:ℂ,‖Ŷ n r j c v-jW‖≤C*(Ë n)^(D*r)*Real.exp (-c₀*Ò (Ë n))∧‖jW-jV‖≤C*(Ë n)^(D*r)*(Real.exp (-c₀*Ò (Ë n))+Real.exp (-c₀*Ç n)+ρ^(c₀*Ç n))∧‖jV‖≤C*(Ë n)^(D*r)*Real.exp (-c₀*Ç n):=by
 obtain⟨Cu,fW,TO,cx,cT,HI⟩:=lh r;obtain⟨C₀,c₀,oc,zu,AA⟩:=B2.ft (1/2) (by norm_num);have SD:∀ᶠn:ℕ in Ę,∀jj:ℕ,jj≤2*þ n→volume.real {α∈Ä (0:ℝ) 1|¬(Real.exp (É*(jj:ℝ)-(1/2:ℝ)*Ç n)≤(Ö α jj:ℝ)∧(Ö α jj:ℝ)≤Real.exp (É*(jj:ℝ)+(1/2:ℝ)*Ç n))}≤C₀*Real.exp (-c₀*Ò (Ë n)):=AA;set aD:ℝ:=min c₀ 1 with tS;have rV:0<aD:=lE zu aW;have ya:(0:ℝ)<å:=nv;have kE:(0:ℝ)<Å 2:=ĳ (by norm_num);set CC:ℝ:=4*C₀+8*å+2^(2*r+1)*Å 2+14+2^(2*r+1)*Å 2*Cu/fW with rZ;have DJ:0<CC:=by rw[rZ];positivity
 refine⟨CC,aD,fW,DJ,rV,cx,cT,?_⟩;have ew:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;have MM:=B0.yR r D hD;have ML:∀ᶠn:ℕ in Ę,80*É≤(Ë n)^((1:ℝ)/4):=by
  filter_upwards[ew.eventually_ge_atTop (max ((80*É)^(4:ℕ)) 1)]with n hn;have Rk:((80*É)^(4:ℕ))≤Ë n:=Ñ (Ă _ _) hn;have NI:(1:ℝ)≤Ë n:=Ñ (ā _ _) hn;have mJ:(0:ℝ)≤80*É:=by have:=A1.ϡ;linarith
  have dL:((80*É)^(4:ℕ))^((1:ℝ)/4)≤(Ë n)^((1:ℝ)/4):=aK (c8 mJ 4) Rk (by norm_num);have vk:((80*É)^(4:ℕ))^((1:ℝ)/4)=80*É:=by rw[←Ų (80*É) 4,←eV mJ];norm_num
  rwa[vk]at dL
 filter_upwards[SD,MM,ew.eventually_ge_atTop 1,ŝ 1,ew.eventually_ge_atTop (16*D^2),ML,ew.eventually_ge_atTop (2*É)]with n qX FV nz tj R5 Sz SC;intro j hj F c hc v hv AU;have lo:(0:ℝ)<Ë n:=ý aW nz;have pI:(1:ℝ)≤Ç n:=dR nz (by norm_num);have ox:(0:ℝ)≤Ç n:=Ñ ľ pI;have gI:(0:ℝ)<É:=A1.ϡ;have Kq:(Ë n)^D≤Real.exp (Ç n):=by
  have v9:Å (Ë n)≤(Ë n)^((1:ℝ)/4)/(1/4):=Real.log_le_rpow_div lo.le (by norm_num);have WK:4*D≤(Ë n)^((1:ℝ)/2):=by
   have vc:Ò (Ë n)=(Ë n)^((1:ℝ)/2):=nu _;rw[←vc];have h1:(4*D)^2≤Ë n:=by nlinarith only[R5]
   have h2:(0:ℝ)≤4*D:=by positivity
   have h3:Ò ((4*D)^2)≤Ò (Ë n):=Real.sqrt_le_sqrt h1;rwa[Real.sqrt_sq h2]at h3
  have ś:(Ë n)^((1:ℝ)/2)*(Ë n)^((1:ℝ)/4)=Ç n:=by rw[show Ç n=(Ë n)^((3:ℝ)/4)from rfl,←eW lo];norm_num
  have f7:D*Å (Ë n)≤Ç n:=by
   have h1:D*Å (Ë n)≤D*(4*(Ë n)^((1:ℝ)/4)):=by
    refine È ?_ hD.le;calc Å (Ë n)≤(Ë n)^((1:ℝ)/4)/(1/4):=v9
    _=4*(Ë n)^((1:ℝ)/4):=by ring
   have h2:D*(4*(Ë n)^((1:ℝ)/4))=(4*D)*(Ë n)^((1:ℝ)/4):=by ring
   have h3:(4*D)*(Ë n)^((1:ℝ)/4)≤(Ë n)^((1:ℝ)/2)*(Ë n)^((1:ℝ)/4):=by refine Î WK ?_;positivity
   rw[←ś];linarith only[h1,h3]
  calc(Ë n)^D=Real.exp (Å (Ë n)*D):=de lo D
  _≤Real.exp (Ç n):=by refine ĉ.mpr ?_;rw[l4];exact f7
 have Ih:40*Ç n≤(þ n:ℝ):=by
  have ś:(Ë n)^((3:ℝ)/4)*(Ë n)^((1:ℝ)/4)=Ë n:=by rw[←eW lo];norm_num
  have SA:80*É*Ç n≤Ë n:=by
   calc 80*É*Ç n=Ç n*(80*É):=by ring
   _≤Ç n*(Ë n)^((1:ℝ)/4):=by refine È Sz ox
   _=Ë n:=by rw[show Ç n=(Ë n)^((3:ℝ)/4)from rfl];exact ś
  have U':Ë n/É<(þ n:ℝ)+1:=by rw[show þ n=⌊Ë n/É⌋₊from rfl];exact Ĩ _
  have h1:40*Ç n≤Ë n/(2*É):=by rw[ϭ (by positivity)];nlinarith only[SA]
  have h2:Ë n/(2*É)≤Ë n/É-1:=by
   have he:Ë n/É=2*(Ë n/(2*É)):=by field_simp
   have SG:(1:ℝ)≤Ë n/(2*É):=by rw[ϭ (by positivity)];linarith only[SC]
   linarith only[cx,cT,pI,h1,he]
  linarith
 obtain⟨jW,jV,lX,D',I1⟩:=pS r D hD Cu fW TO cx cT C₀ c₀ oc zu n HI qX FV tj nz pI Kq Ih j hj F c hc v hv AU;have Js:((Ë n)^D)^r=(Ë n)^(D*(r:ℝ)):=by rw[←Ų ((Ë n)^D) r,←eV lo.le]
 have Ea:(0:ℝ)≤(Ë n)^(D*(r:ℝ)):=a7 lo.le _;have An:aD≤c₀:=aH _ _;have CT:aD≤1:=ο _ _;have PQ:(0:ℝ)≤Ò (Ë n):=dQ _;have Kv:Real.exp (-c₀*Ò (Ë n))≤Real.exp (-aD*Ò (Ë n)):=by refine ĉ.mpr ?_;nlinarith only[cx,cT,An,PQ]
 have Kt:Real.exp (-Ç n)≤Real.exp (-aD*Ç n):=by refine ĉ.mpr ?_;nlinarith only[CT,cx,cT,pI]
 have Bf:fW^⌊100*Ç n⌋₊≤fW^((100:ℝ)*Ç n)/fW:=B1.on fW cx cT _;have Pe:fW^((100:ℝ)*Ç n)≤fW^(aD*Ç n):=by refine ń cx cT.le ?_;nlinarith only[pI,CT,cx,cT]
 have N2:(0:ℝ)≤Real.exp (-aD*Ò (Ë n)):=(ã _).le;have N1:(0:ℝ)≤Real.exp (-aD*Ç n):=(ã _).le;have JG:(0:ℝ)≤fW^(aD*Ç n):=(į cx _).le;have IJ:3*C₀≤CC:=by
  rw[rZ];have h1:(0:ℝ)≤2^(2*r+1)*Å 2*Cu/fW:=by positivity
  have h2:(0:ℝ)≤2^(2*r+1)*Å 2:=by positivity
  nlinarith only[oc,ya,cx,cT,h1,h2]
 have Aq:C₀≤CC:=by
  rw[rZ];have h1:(0:ℝ)≤2^(2*r+1)*Å 2*Cu/fW:=by positivity
  have h2:(0:ℝ)≤2^(2*r+1)*Å 2:=by positivity
  nlinarith only[oc,ya,cx,cT,h1,h2]
 have II:8*å+2^(2*r+1)*Å 2≤CC:=by
  rw[rZ];have h1:(0:ℝ)≤2^(2*r+1)*Å 2*Cu/fW:=by positivity
  nlinarith only[oc,cx,cT,h1]
 have IH:2^(2*r+1)*Å 2*Cu/fW≤CC:=by
  rw[rZ];have h2:(0:ℝ)≤2^(2*r+1)*Å 2:=by positivity
  nlinarith only[oc,ya,cx,cT,h2]
 have IG:(14:ℝ)≤CC:=by
  rw[rZ];have h1:(0:ℝ)≤2^(2*r+1)*Å 2*Cu/fW:=by positivity
  have h2:(0:ℝ)≤2^(2*r+1)*Å 2:=by positivity
  nlinarith only[oc,ya,h1,h2]
 rw[Js]at lX D' I1;refine⟨jW,jV,?_,?_,?_⟩
 ·refine Ñ lX ?_;have h1:3*(C₀*Real.exp (-c₀*Ò (Ë n)))≤CC*Real.exp (-aD*Ò (Ë n)):=by
   calc 3*(C₀*Real.exp (-c₀*Ò (Ë n)))=3*C₀*Real.exp (-c₀*Ò (Ë n)):=by ring
   _≤CC*Real.exp (-aD*Ò (Ë n)):=ī IJ Kv (ã _).le DJ.le
  calc(Ë n)^(D*(r:ℝ))*(3*(C₀*Real.exp (-c₀*Ò (Ë n))))≤(Ë n)^(D*(r:ℝ))*(CC*Real.exp (-aD*Ò (Ë n))):=È h1 Ea
  _=CC*(Ë n)^(D*(r:ℝ))*Real.exp (-aD*Ò (Ë n)):=by ring
 ·refine Ñ D' ?_;have p1:(8*å+2^(2*r+1)*Å 2)*Real.exp (-Ç n)≤CC*Real.exp (-aD*Ç n):=ī II Kt (ã _).le DJ.le;have p2:2^(2*r+1)*Å 2*Cu*fW^⌊100*Ç n⌋₊≤CC*fW^(aD*Ç n):=by
   have h1:fW^⌊100*Ç n⌋₊≤fW^(aD*Ç n)/fW:=by refine Ñ Bf ?_;gcongr
   calc 2^(2*r+1)*Å 2*Cu*fW^⌊100*Ç n⌋₊≤2^(2*r+1)*Å 2*Cu*(fW^(aD*Ç n)/fW):=by refine È h1 (by positivity)
   _=(2^(2*r+1)*Å 2*Cu/fW)*fW^(aD*Ç n):=by field_simp
   _≤CC*fW^(aD*Ç n):=Î IH JG
  have p3:C₀*Real.exp (-c₀*Ò (Ë n))≤CC*Real.exp (-aD*Ò (Ë n)):=ī Aq Kv (ã _).le DJ.le;have gW:(8*å+2^(2*r+1)*Å 2)*Real.exp (-Ç n)+2^(2*r+1)*Å 2*Cu*fW^⌊100*Ç n⌋₊+C₀*Real.exp (-c₀*Ò (Ë n))≤CC*(Real.exp (-aD*Ò (Ë n))+Real.exp (-aD*Ç n)+fW^(aD*Ç n)):=by nlinarith only[p1,p2,p3]
  calc(Ë n)^(D*(r:ℝ))*((8*å+2^(2*r+1)*Å 2)*Real.exp (-Ç n)+2^(2*r+1)*Å 2*Cu*fW^⌊100*Ç n⌋₊+C₀*Real.exp (-c₀*Ò (Ë n)))≤(Ë n)^(D*(r:ℝ))*(CC*(Real.exp (-aD*Ò (Ë n))+Real.exp (-aD*Ç n)+fW^(aD*Ç n))):=È gW Ea
  _=CC*(Ë n)^(D*(r:ℝ))*(Real.exp (-aD*Ò (Ë n))+Real.exp (-aD*Ç n)+fW^(aD*Ç n)):=by ring
 ·refine Ñ I1 ?_;have h1:(14:ℝ)*Real.exp (-Ç n)≤CC*Real.exp (-aD*Ç n):=ī IG Kt (ã _).le DJ.le;calc(Ë n)^(D*(r:ℝ))*(14*Real.exp (-Ç n))≤(Ë n)^(D*(r:ℝ))*(CC*Real.exp (-aD*Ç n)):=È h1 Ea
  _=CC*(Ë n)^(D*(r:ℝ))*Real.exp (-aD*Ç n):=by ring
end B8
namespace B6
open C1 A6 B5
set_option maxHeartbeats 1600000 in lemma ng(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈A1.ō K,∀w'∈Wv,∀m'∈A1.ō K,m'≠(0,0)→∀p∈Č n,C*Ç n<(p.2:ℝ)-(p.1:ℝ)→‖(∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1*A1.Ē R w' m'.1 m'.2 α n p.2)‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=by
 classical
  obtain⟨um,s8,DK,C_,AA⟩:=B2.ft 1 aW;obtain⟨C3,c3,Q9,Oa⟩:=bu;set rB:ℝ:=max C3 0 with zL;have xy:(0:ℝ)≤rB:=ā _ _;have t7:C3≤rB:=Ă _ _;set Kc:ℝ:=2*(K:ℝ)+1 with tZ;have Jt:(1:ℝ)≤Kc:=by have:(0:ℝ)≤(K:ℝ):=Ħ K;rw[tZ];linarith
  set c:ℝ:=min 1 (min s8 (200*c3))with xm;have wG:0<c:=lE aW (lE C_ (by linarith));have IV:c≤1:=aH _ _;have xn:c≤ s8:=Ñ (ο _ _) (aH _ _);have CX:c≤200*c3:=Ñ (ο _ _) (ο _ _);set C:ℝ:=max 10 (max (3*um) (2*rB+28))with vz;have JJ:(10:ℝ)≤C:=Ă _ _;have Ee:0<C:=by linarith
  have FT:3*um≤C:=Ñ (Ă _ _) (ā _ _);have N8:2*rB+28≤C:=Ñ (ā _ _) (ā _ _);refine⟨C,c,1/2,Ee,wG,by norm_num,by norm_num,?_⟩;set M:ℝ:=max 1 (max ((R:ℝ)/200) ((3*Å (2*Kc)+2)/7))with zE;filter_upwards[AA,A7.k0 R,A5.ϯ.eventually_ge_atTop M,ŝ 1]with n qX LU Ec tj;intro w hw m hm w' AT m' Th Ak p hp GJ;set H:ℝ:=Ç n with nm;have pI:(1:ℝ)≤H:=Ñ (Ă _ _) Ec;have ox:(0:ℝ)≤H:=by linarith
  have NQ:(R:ℝ)/200≤H:=Ñ (Ñ (Ă _ _) (ā _ _)) Ec;have Dx:(3*Å (2*Kc)+2)/7≤H:=Ñ (Ñ (ā _ _) (ā _ _)) Ec;have xO:p.1∈ď n:=A9.χ hp;have Kk:p.2∈ď n:=A7.cP hp;have Ir:p.1<p.2:=A9.dp hp;have Fa:200*H≤(p.1:ℝ):=((Ú.1 xO).2).1;have Mk:200*H≤(p.2:ℝ):=((Ú.1 Kk).2).1;have xS:R≤p.1:=by
   have:(R:ℝ)≤(p.1:ℝ):=by linarith
   exact_mod_cast this
  have tl:1≤p.1:=by
   have:(1:ℝ)≤(p.1:ℝ):=by linarith
   exact_mod_cast this
  have Ip:1≤p.2:=by omega
  obtain⟨mm,Qd,H'⟩:=qc Jt ox;have kE:(2:ℝ)/3<Å 2:=by have:=Bb;linarith only[this]
  have eg:p.1+2*mm≤p.2:=by
   have t8:(0:ℝ)≤Å (2*Kc):=ţ (by linarith);have uM:(H+Å (2*Kc))/Å 2≤(H+Å (2*Kc))/(2/3):=bg (by linarith) (by norm_num) kE.le;have U_:(mm:ℝ)≤(3/2)*(H+Å (2*Kc))+1:=by
    have:(H+Å (2*Kc))/(2/3)=(3/2)*(H+Å (2*Kc)):=by field_simp
    linarith only[H',uM,this▸uM]
   have TS:(10:ℝ)*H≤C*H:=Î JJ ox;have WO:(2:ℝ)*(mm:ℝ)≤(p.2:ℝ)-(p.1:ℝ):=by
    have h7:3*Å (2*Kc)+2≤7*H:=by linarith only[Dx]
    linarith only[GJ,Dx,H',uM,TS]
   have Ϗ:((p.1+2*mm:ℕ):ℝ)≤((p.2:ℕ):ℝ):=by push_cast;linarith only[GJ,Dx,H',uM,TS]
   exact_mod_cast Ϗ
  have tM:|((m.1:ℤ):ℝ)|+|((m.2:ℤ):ℝ)|≤Kc:=by
   rw[A1.ō,ő,Η,Η]at hm;have h1:|((m.1:ℤ):ℝ)|≤(K:ℝ):=by
    rw[gv];constructor;·exact_mod_cast hm.1.1
    ·exact_mod_cast hm.1.2
   have h2:|((m.2:ℤ):ℝ)|≤(K:ℝ):=by
    rw[gv];constructor;·exact_mod_cast hm.2.1
    ·exact_mod_cast hm.2.2
   rw[tZ];linarith only[h1,h2]
  have rO:(0:ℝ)<Real.exp (-H):=ã _;have z4:Real.exp (-H)<1/2:=by
   have h1:Real.exp (-H)≤Real.exp (-1:ℝ):=ĉ.2 (by linarith only[pI]);have he:(2:ℝ)<Real.exp 1:=by have:=rE;linarith only[this]
   have hp:(0:ℝ)<Real.exp (-1:ℝ):=ã _;have vk:Real.exp (-1:ℝ)*Real.exp 1=1:=by rw[←Ņ];norm_num
   nlinarith only[h1,vk,rO,he]
  have De:=Oa m'.1 m'.2 (by rw[pA];exact Ak) p.2 Ip (Real.exp (-H)) rO z4;have Fn:p.2+R<(A2.Φ n p.2).toNat:=(LU p hp).2;have yz:∀u:û ℕ,u.length=(A2.Φ n p.2).toNat→(∀x∈u,0<x)→∀α∈A0.À u,Õ α→Real.exp (-Ç n)*(Ö α p.2:ℝ)≤|((aS α p.2 m'.1 m'.2:ℤ):ℝ)|→(1/2)*Real.exp (-Ç n)*(Ö α p.2:ℝ)≤|((A7.i6 α p.1 p.2 m.1 m.2 m'.1 m'.2:ℤ):ℝ)|:=by
   intro u Gl Lu α qS ć qU;have sY:u≠[]:=by intro ev;rw[ev]at Gl;simp at Gl;omega
   have bK:α∈Ä (0:ℝ) 1:=B1.ă sY Lu qS ć;have hd:=A1.lT bK ć tl eg tM qU Qd;have Ϗ:|((A7.i6 α p.1 p.2 m.1 m.2 m'.1 m'.2:ℤ):ℝ)|=|(-1:ℝ)^p.1*((aS α p.1 m.1 m.2:ℤ):ℝ)+(-1:ℝ)^p.2*((aS α p.2 m'.1 m'.2:ℤ):ℝ)|:=by unfold A7.i6;push_cast;ring_nf
   rw[Ϗ];exact hd
  have fD:=c2 tj Kk tl xS Ir.le (ay _ _) w w' Fn yz (C₀:=um) (c₀:=s8) qX (Cac:=C3*(Real.exp (-H)+Real.exp (-c3*(p.2:ℝ)))) De;refine Ñ fD ?_;have Ds:(0:ℝ)≤Ò (Ë n):=dQ _;have e1:Real.exp (-s8*Ò (Ë n))≤Real.exp (-c*Ò (Ë n)):=ĉ.2 (by nlinarith only[xn,Ds]);have e2:Real.exp (-H)≤Real.exp (-c*H):=ĉ.2 (by nlinarith only[IV,pI]);have e3:Real.exp (-c3*(p.2:ℝ))≤Real.exp (-c*H):=by refine ĉ.2 ?_;nlinarith only[CX,wG,Mk]
  have xd:(0:ℝ)<Real.exp (-H):=ã _;have zk:(0:ℝ)<Real.exp (-c3*(p.2:ℝ)):=ã _;have P4:(0:ℝ)<Real.exp (-c*H):=ã _;have P3:(0:ℝ)<Real.exp (-s8*Ò (Ë n)):=ã _;have P2:(0:ℝ)<Real.exp (-c*Ò (Ë n)):=ã _;have a2:(0:ℝ)≤(1/2:ℝ)^(c*H):=a7 (by norm_num) _;have JI:C3*(Real.exp (-H)+Real.exp (-c3*(p.2:ℝ)))≤2*rB*Real.exp (-c*H):=by have jf:C3*(Real.exp (-H)+Real.exp (-c3*(p.2:ℝ)))≤rB*(Real.exp (-H)+Real.exp (-c3*(p.2:ℝ))):=Î t7 (by linarith only[rO,zk]);have lk:rB*(Real.exp (-H)+Real.exp (-c3*(p.2:ℝ)))≤rB*(2*Real.exp (-c*H)):=È (by linarith only[e2,e3]) xy;linarith
  have yQ:3*(um*Real.exp (-s8*Ò (Ë n)))≤C*Real.exp (-c*Ò (Ë n)):=by
   have h1:3*(um*Real.exp (-s8*Ò (Ë n)))≤3*(um*Real.exp (-c*Ò (Ë n))):=by nlinarith only[DK,e1]
   nlinarith only[e1,JJ,FT,P3]
  have yP:2*rB*Real.exp (-c*H)+28*Real.exp (-H)≤C*Real.exp (-c*H):=by nlinarith only[e2,N8,rO]
  nlinarith only[yQ,yP,JI,a2,Ee,P4,P2,JJ]
set_option maxHeartbeats 1600000 in lemma jl(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈A1.ō K,m≠(0,0)→∀w'∈Wv,∀p∈Č n,(p.2:ℝ)<A2.č n p.1-100*Ç n→‖(∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1*A1.Ē R w' 0 0 α n p.2)‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=by
 classical
  obtain⟨um,s8,DK,C_,AA⟩:=B2.ft 1 aW;obtain⟨C3,c3,Q9,Oa⟩:=bu;set rB:ℝ:=max C3 0 with zL;have xy:(0:ℝ)≤rB:=ā _ _;have t7:C3≤rB:=Ă _ _;set c:ℝ:=min 1 (min s8 (200*c3))with xm;have wG:0<c:=lE aW (lE C_ (by linarith));have IV:c≤1:=aH _ _;have xn:c≤ s8:=Ñ (ο _ _) (aH _ _);have CX:c≤200*c3:=Ñ (ο _ _) (ο _ _);set C:ℝ:=max 1 (max (3*um) (2*rB+28))with vz;have Ed:(1:ℝ)≤C:=Ă _ _;have Ee:0<C:=by linarith
  have FT:3*um≤C:=Ñ (Ă _ _) (ā _ _);have N8:2*rB+28≤C:=Ñ (ā _ _) (ā _ _);refine⟨C,c,1/2,Ee,wG,by norm_num,by norm_num,?_⟩;filter_upwards[AA,(A5.ϯ.const_mul_atTop (by norm_num:(0:ℝ)<60)).eventually_ge_atTop ((R:ℝ)+1),A5.ϯ.eventually_ge_atTop (max 1 ((R:ℝ)/200)),ŝ 1]with n qX NR Ec tj;intro w hw m hm wE w' AT p hp lW;set H:ℝ:=Ç n with nm;have pI:(1:ℝ)≤H:=Ñ (Ă _ _) Ec;have ox:(0:ℝ)≤H:=by linarith
  have NQ:(R:ℝ)/200≤H:=Ñ (ā _ _) Ec;have xO:p.1∈ď n:=A9.χ hp;have Ir:p.1<p.2:=A9.dp hp;have Fa:200*H≤(p.1:ℝ):=((Ú.1 xO).2).1;have xS:R≤p.1:=by
   have:(R:ℝ)≤(p.1:ℝ):=by linarith
   exact_mod_cast this
  have tl:1≤p.1:=by
   have:(1:ℝ)≤(p.1:ℝ):=by linarith
   exact_mod_cast this
  have rO:(0:ℝ)<Real.exp (-H):=ã _;have z4:Real.exp (-H)<1/2:=by
   have h1:Real.exp (-H)≤Real.exp (-1:ℝ):=ĉ.2 (by linarith);have he:(2:ℝ)<Real.exp 1:=by have:=rE;linarith
   have Ki:(0:ℝ)<Real.exp (-1:ℝ):=ã _;have vk:Real.exp (-1:ℝ)*Real.exp 1=1:=by rw[←Ņ];norm_num
   nlinarith only[h1,vk,rO,he]
  have De:=Oa m.1 m.2 (by rw[pA];exact wE) p.1 tl (Real.exp (-H)) rO z4;have Fn:p.2+R<(A2.Φ n p.1).toNat:=A7.fX lW NR;have yz:∀u:û ℕ,u.length=(A2.Φ n p.1).toNat→(∀x∈u,0<x)→∀α∈A0.À u,Õ α→Real.exp (-Ç n)*(Ö α p.1:ℝ)≤|((aS α p.1 m.1 m.2:ℤ):ℝ)|→(1/2)*Real.exp (-Ç n)*(Ö α p.1:ℝ)≤|((A7.i6 α p.1 p.2 m.1 m.2 0 0:ℤ):ℝ)|:=by
   intro u _ _ α _ _ qU;have hz:aS α p.2 (0:ℤ) (0:ℤ)=0:=by unfold aS;ring
   have hQ:A7.i6 α p.1 p.2 m.1 m.2 0 0=(-1)^p.1*aS α p.1 m.1 m.2:=by unfold A7.i6;rw[hz];ring
   rw[hQ];push_cast;rw[Ĳ,nt,fV,q6,fS,ŵ];have rD:(0:ℝ)≤(Ö α p.1:ℝ):=Ħ _;have rU:(0:ℝ)<Real.exp (-Ç n):=ã _;nlinarith only[qU,rO]
  have fD:=c2 tj xO tl xS Ir.le (Ñ Ir.le (ay _ _)) w w' Fn yz (C₀:=um) (c₀:=s8) qX (Cac:=C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))) De;refine Ñ fD ?_;have Ds:(0:ℝ)≤Ò (Ë n):=dQ _;have e1:Real.exp (-s8*Ò (Ë n))≤Real.exp (-c*Ò (Ë n)):=ĉ.2 (by nlinarith only[xn,Ds]);have e2:Real.exp (-H)≤Real.exp (-c*H):=ĉ.2 (by nlinarith only[IV,NR]);have e3:Real.exp (-c3*(p.1:ℝ))≤Real.exp (-c*H):=by refine ĉ.2 ?_;nlinarith only[CX,wG,Fa]
  have xd:(0:ℝ)<Real.exp (-H):=ã _;have zk:(0:ℝ)<Real.exp (-c3*(p.1:ℝ)):=ã _;have P4:(0:ℝ)<Real.exp (-c*H):=ã _;have P3:(0:ℝ)<Real.exp (-s8*Ò (Ë n)):=ã _;have P2:(0:ℝ)<Real.exp (-c*Ò (Ë n)):=ã _;have a2:(0:ℝ)≤(1/2:ℝ)^(c*H):=a7 (by norm_num) _;have JI:C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))≤2*rB*Real.exp (-c*H):=by have jf:C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))≤rB*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ))):=Î t7 (by linarith);have lk:rB*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))≤rB*(2*Real.exp (-c*H)):=È (by linarith) xy;linarith
  have yQ:3*(um*Real.exp (-s8*Ò (Ë n)))≤C*Real.exp (-c*Ò (Ë n)):=by
   have h1:3*(um*Real.exp (-s8*Ò (Ë n)))≤3*(um*Real.exp (-c*Ò (Ë n))):=by nlinarith only[DK,e1]
   nlinarith only[e1,Ed,FT,P3]
  have yP:2*rB*Real.exp (-c*H)+28*Real.exp (-H)≤C*Real.exp (-c*H):=by nlinarith only[e2,N8,rO]
  nlinarith only[yQ,yP,JI,a2,Ee,P4,P2,Ed]
end B6
namespace C8
open C1 A6 B5 B6
set_option maxHeartbeats 6400000 in lemma g6(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈A1.ō K,m≠(0,0)→∀w'∈Wv,∀p∈Č n,A2.č n p.1+100*Ç n<(p.2:ℝ)→‖(∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1*A1.Ē R w' 0 0 α n p.2)‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=by
 classical
  obtain⟨um,s8,DK,C_,AA⟩:=B2.ft 1 aW;obtain⟨C3,c3,Q9,Oa⟩:=bu;obtain⟨fu,ό,DH,pF,vN,nL⟩:=A6.ds 1;set rB:ℝ:=max C3 0 with zL;have xy:(0:ℝ)≤rB:=ā _ _;have t7:C3≤rB:=Ă _ _;set Kc:ℝ:=2*(K:ℝ)+1 with tZ;have Jt:(1:ℝ)≤Kc:=by have:(0:ℝ)≤(K:ℝ):=Ħ K;rw[tZ];linarith
  have AV:=A1.d2;have gI:(0:ℝ)<É:=A1.ϡ;set gam:ℝ:=40*É-3/2*1 with Fh;have Mv:(1:ℝ)≤gam:=by rw[Fh];linarith[AV.1]
  set c:ℝ:=min 1 (min s8 (200*c3))with xm;have wG:0<c:=lE aW (lE C_ (by linarith));have IV:c≤1:=aH _ _;have xn:c≤ s8:=Ñ (ο _ _) (aH _ _);have CX:c≤200*c3:=Ñ (ο _ _) (ο _ _);set ρ:ℝ:=max (1/2) ό with Pf;have a2:(0:ℝ)<ρ:=ý (by norm_num) (Ă _ _);have ef:ρ<1:=sj (by norm_num) vN;have kE:(0:ℝ)≤Å 2:=ţ (by norm_num);set C:ℝ:=max (9*um) (max (2*rB+28+4*å+4*Å 2) (max (4*Å 2*fu/ό) 1))with vz;have FT:9*um≤C:=Ă _ _;have N8:2*rB+28+4*å+4*Å 2≤C:=Ñ (Ă _ _) (ā _ _);have Sp:4*Å 2*fu/ό≤C:=Ñ (Ñ (Ă _ _) (ā _ _)) (ā _ _);have Ed:(1:ℝ)≤C:=Ñ (Ñ (ā _ _) (ā _ _)) (ā _ _);have Ee:0<C:=ý aW Ed;refine⟨C,c,ρ,Ee,wG,a2,ef,?_⟩;filter_upwards[AA,A7.iB (Kc:=Kc) (del:=1) Jt (by linarith[AV.1]),A5.ϯ.eventually_ge_atTop (max 1 (max ((R:ℝ)) (((R:ℝ)+1)/60))),ŝ 1]with n qX Ni Ec tj;intro w hw m hm wE w' AT p hp lW;set H:ℝ:=Ç n with nm;have pI:(1:ℝ)≤H:=Ñ (Ă _ _) Ec;have ox:(0:ℝ)≤H:=by linarith
  have NQ:(R:ℝ)≤H:=Ñ (Ñ (Ă _ _) (ā _ _)) Ec;have G2:(R:ℝ)+1≤60*H:=by have:=Ñ (Ñ (ā _ _) (ā _ _)) Ec;rw[ϓ (by norm_num:(0:ℝ)<60)]at this;linarith
  have xO:p.1∈ď n:=A9.χ hp;have Kk:p.2∈ď n:=A7.cP hp;have Ir:p.1<p.2:=A9.dp hp;have Fa:200*H≤(p.1:ℝ):=((Ú.1 xO).2).1;have Mk:200*H≤(p.2:ℝ):=((Ú.1 Kk).2).1;have Kl:p.1≤þ n:=hO.1 (ò.1 (Ú.1 xO).1);have Vg:(p.1:ℝ)≤(þ n:ℝ):=by exact_mod_cast Kl
  have xS:R≤p.1:=by
   have:(R:ℝ)≤(p.1:ℝ):=by linarith
   exact_mod_cast this
  have FH:R≤p.2:=by
   have:(R:ℝ)≤(p.2:ℝ):=by linarith
   exact_mod_cast this
  have tl:1≤p.1:=by
   have:(1:ℝ)≤(p.1:ℝ):=by linarith
   exact_mod_cast this
  set kp:ℕ:=(A2.a0 n p.1).toNat with Cs;have PT:(p.1:ℝ)≤A2.č n p.1:=by show(p.1:ℝ)≤((þ n:ℝ)+(p.1:ℝ))/2;linarith
  have In:(0:ℝ)<((A2.a0 n p.1:ℤ):ℝ):=by have h1:A2.č n p.1+40*Ç n-1<((A2.a0 n p.1:ℤ):ℝ):=ϣ _;rw[←nm]at h1;linarith
  have nk:((kp:ℕ):ℝ)=((A2.a0 n p.1:ℤ):ℝ):=by
   rw[Cs];have h0:(0:ℤ)≤A2.a0 n p.1:=by exact_mod_cast In.le
   exact_mod_cast bi (fun z:ℤ=>(z:ℝ)) (Κ h0)
  have tQ:A2.č n p.1+40*H-1<(kp:ℝ):=by rw[nk];have h1:A2.č n p.1+40*Ç n-1<((A2.a0 n p.1:ℤ):ℝ):=ϣ _;rw[←nm]at h1;exact h1
  have Ct:(kp:ℝ)≤A2.č n p.1+40*H:=by rw[nk,nm];exact A7.kW n p.1
  have E7:240*H-1<(kp:ℝ):=by linarith
  have p6:0<kp:=by
   have:(0:ℝ)<(kp:ℝ):=by linarith
   exact_mod_cast this
  have xi:p.1+R≤kp:=by
   have:((p.1+R:ℕ):ℝ)≤(kp:ℝ):=by push_cast;linarith
   exact_mod_cast this
  have Cw:kp≤2*þ n:=A7.gS xO;have JH:Real.exp (2*Ç n-2*É*((kp:ℕ):ℝ))≤Real.exp (-Ç n):=by refine ĉ.2 ?_;rw[←nm];nlinarith only[AV.1,E7,pI]
  set M:ℕ:=⌊H⌋₊with zE;have Dr:(M:ℝ)≤H:=Ω ox;have NF:H-1≤(M:ℝ):=by have:=Ĩ H;linarith
  have eg:kp+M+R≤p.2:=by
   have:((kp+M+R:ℕ):ℝ)≤(p.2:ℝ):=by push_cast;linarith
   exact_mod_cast this
  have oa:(n:ℝ)≤Real.exp (Ë n):=by
   have E4:(0:ℝ)<(n:ℝ):=by exact_mod_cast tj
   rw[Ë,lL E4]
  have tM:|((m.1:ℤ):ℝ)|+|((m.2:ℤ):ℝ)|≤Kc:=by
   rw[A1.ō,ő,Η,Η]at hm;have h1:|((m.1:ℤ):ℝ)|≤(K:ℝ):=by rw[gv];exact⟨by exact_mod_cast hm.1.1,by exact_mod_cast hm.1.2⟩
   have h2:|((m.2:ℤ):ℝ)|≤(K:ℝ):=by rw[gv];exact⟨by exact_mod_cast hm.2.1,by exact_mod_cast hm.2.2⟩
   rw[tZ];linarith
  have yh:=nI (n:=n) (R:=R) (j:=p.1) (k:=p.2) (r:=m.1) (s:=m.2) tl xS FH w w' qX (Kc:=Kc) (gam:=gam) tM (Ni p.1 xO) oa xi p6 Cw JH DH pF nL eg;have rO:(0:ℝ)<Real.exp (-H):=ã _;have z4:Real.exp (-H)<1/2:=by
   have h1:Real.exp (-H)≤Real.exp (-1:ℝ):=ĉ.2 (by linarith);have he:(2:ℝ)<Real.exp 1:=by have:=rE;linarith
   have Ki:(0:ℝ)<Real.exp (-1:ℝ):=ã _;have vk:Real.exp (-1:ℝ)*Real.exp 1=1:=by rw[←Ņ];norm_num
   nlinarith only[h1,he,Ki,vk]
  have De:=Oa m.1 m.2 (by rw[pA];exact wE) p.1 tl (Real.exp (-H)) rO z4;have Fn:p.1+R<(A2.Φ n p.1).toNat:=A7.Ϡ xO (by rw[nm]at G2;exact G2);have jf:=mC tj xO tl xS w Fn (C₀:=um) (c₀:=s8) qX (Cac:=C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))) De;have Ds:(0:ℝ)≤Ò (Ë n):=dQ _;set E1:ℝ:=Real.exp (-c*Ò (Ë n))with Kv;set E2:ℝ:=Real.exp (-c*H)with Kt;set E3:ℝ:=ρ^(c*H)with TN;have N2:(0:ℝ)<E1:=ã _;have N1:(0:ℝ)<E2:=ã _;have JG:(0:ℝ)<E3:=į a2 _;have e1:Real.exp (-s8*Ò (Ë n))≤E1:=ĉ.2 (by nlinarith only[xn,Ds]);have e2:Real.exp (-H)≤E2:=ĉ.2 (by nlinarith only[IV,ox]);have e3:Real.exp (-c3*(p.1:ℝ))≤E2:=by refine ĉ.2 ?_;nlinarith only[CX,Fa,Q9,ox]
  have e4:Real.exp (-gam*H)≤E2:=ĉ.2 (by nlinarith only[Mv,IV,ox]);have Cb:fu*ό^M≤(fu/ό)*E3:=by
   have th:ό^M=ό^((M:ℕ):ℝ):=(Ų ό M).symm;have S':ό^((M:ℕ):ℝ)≤ό^(H-1):=ń pF vN.le NF;have UK:ό^(H-1)=ό^H/ό:=by rw[kw pF,dl]
   have UJ:ό^H≤ό^(c*H):=ń pF vN.le (by nlinarith only[IV,ox]);have UI:ό^(c*H)≤E3:=by rw[TN];exact aK pF.le (ā _ _) (by positivity)
   have yC:ό^M≤E3/ό:=by rw[th];refine Ñ S' ?_;rw[UK];exact yX (Ñ UJ UI) pF.le
   calc fu*ό^M≤fu*(E3/ό):=È yC DH.le
   _=(fu/ό)*E3:=by field_simp
  have V0:9*(um*Real.exp (-s8*Ò (Ë n)))≤C*E1:=by
   have h1:9*(um*Real.exp (-s8*Ò (Ë n)))≤9*(um*E1):=by nlinarith only[DK,e1]
   nlinarith only[h1,FT,N2]
  have VZ:C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))+28*Real.exp (-H)+4*å*Real.exp (-gam*H)+4*Å 2*Real.exp (-H)≤(2*rB+28+4*å+4*Å 2)*E2:=by
   have lX:C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))≤2*rB*E2:=by have OF:C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))≤rB*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ))):=Î t7 (by positivity);have OE:rB*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))≤rB*(2*E2):=È (by linarith) xy;linarith
   have P1:(0:ℝ)≤4*å:=by positivity
   nlinarith only[lX,e2,e4,P1,kE]
  have RK:C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))+28*Real.exp (-H)+4*å*Real.exp (-gam*H)+4*Å 2*Real.exp (-H)≤C*E2:=by have:=VZ;nlinarith only[this,N8,N1]
  have VY:4*Å 2*(fu*ό^M)≤C*E3:=by
   have h1:4*Å 2*(fu*ό^M)≤4*Å 2*((fu/ό)*E3):=by nlinarith only[Cb,kE]
   have h2:4*Å 2*((fu/ό)*E3)=(4*Å 2*fu/ό)*E3:=by field_simp
   rw[h2]at h1;nlinarith only[h1,Sp,JG]
  have fb:‖∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1‖≤3*(um*Real.exp (-s8*Ò (Ë n)))+C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))+28*Real.exp (-H):=by rw[nm];exact jf
  have Ap:=Ñ yh (by linarith[fb]:‖∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1‖+6*(um*Real.exp (-s8*Ò (Ë n)))+4*å*Real.exp (-gam*Ç n)+4*Å 2*(fu*ό^M+Real.exp (-Ç n))≤9*(um*Real.exp (-s8*Ò (Ë n)))+(C3*(Real.exp (-H)+Real.exp (-c3*(p.1:ℝ)))+28*Real.exp (-H)+4*å*Real.exp (-gam*H)+4*Å 2*Real.exp (-H))+4*Å 2*(fu*ό^M));refine Ñ Ap ?_;have:C*(E1+E2+E3)=C*E1+C*E2+C*E3:=by ring
  rw[Kv,Kt,TN]at this⊢;linarith[V0,RK,VY]
end C8
namespace B8
open A2 B4
lemma ic(r:ℕ)(D:ℝ)(hD:0<D):∃C c₀ ρ:ℝ,0<C∧0<c₀∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,∀c:ℕ→ℕ→ℤ→ℂ,Ŗ r D (Ë n) F c→∀v∈ξ r D (Ë n),v≠0→‖Ŷ n r j c v‖≤C*(Ë n)^(D*r)*(Real.exp (-c₀*Ò (Ë n))+Real.exp (-c₀*Ç n)+ρ^(c₀*Ç n)):=by
 obtain⟨C,c₀,ρ,hC,zu,a2,ef,xq⟩:=fn r D hD;have ew:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;refine⟨3*C,c₀,ρ,by linarith,zu,a2,ef,?_⟩;filter_upwards[xq,ew.eventually (ŝ (1:ℝ))]with n hn nz j hj F c hc v hv AU;obtain⟨jW,jV,h1,h2,h3⟩:=hn j hj F c hc v hv AU;have lo:(0:ℝ)<Ë n:=ý sg nz;have hX:(0:ℝ)≤(Ë n)^(D*(r:ℝ)):=a7 lo.le _;have e1:(0:ℝ)<Real.exp (-c₀*Ò (Ë n)):=ã _;have e2:(0:ℝ)<Real.exp (-c₀*Ç n):=ã _;have e3:(0:ℝ)<ρ^(c₀*Ç n):=į a2 _;have vZ:‖Ŷ n r j c v‖≤‖Ŷ n r j c v-jW‖+‖jW-jV‖+‖jV‖:=by
  calc‖Ŷ n r j c v‖=‖(Ŷ n r j c v-jW)+((jW-jV)+jV)‖:=by ring_nf
  _≤‖Ŷ n r j c v-jW‖+‖(jW-jV)+jV‖:=dF _ _
  _≤‖Ŷ n r j c v-jW‖+(‖jW-jV‖+‖jV‖):=Ĝ mY (dF _ _)
  _=‖Ŷ n r j c v-jW‖+‖jW-jV‖+‖jV‖:=by ring
 refine Ñ vZ ?_;have gW:=Ĝ (Ĝ h1 h2) h3;refine Ñ gW ?_;nlinarith[hX,e1.le,e2.le,e3.le,hC.le,ß hX e1.le,ß hX e2.le,ß hX e3.le]
lemma gl(r:ℕ)(D:ℝ)(hD:0<D):∃B C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,(∀á,á<r→ul D (Ë n) (F á))→‖(∫α in Ä (0:ℝ) 1,∏á∈Æ r,F á (ç α (j á)) (aY α n (j á)))-∏á∈Æ r,ů (F á)‖≤C*(Ë n)^B*Τ c ρ n:=A3.iI r D hD (ic r D hD)
end B8
lemma dB(r:ℕ)(D A:ℝ)(hD:0<D)(hA:0<A):∃C:ℝ,0<C∧∀ᶠn:ℕ in Ę,∀j:ℕ→ℕ,ao n r j→∀F:ℕ→ℕ→ℝ→ℂ,(∀á,á<r→ul D (Ë n) (F á))→‖(∫α in Ä (0:ℝ) 1,∏á∈Æ r,F á (ç α (j á)) (aY α n (j á)))-∏á∈Æ r,ů (F á)‖≤C*(Ë n)^(-A):=by
 obtain⟨B,C,c,ρ,hC,hc,a2,ef,xq⟩:=B8.gl r D hD;refine⟨C,hC,?_⟩;filter_upwards[xq,A2.g5 A B c ρ hc a2 ef]with n hn I4 j hj F hF;calc‖(∫α in Ä (0:ℝ) 1,∏á∈Æ r,F á (ç α (j á)) (aY α n (j á)))-∏á∈Æ r,ů (F á)‖≤C*(Ë n)^B*A2.Τ c ρ n:=hn j hj F hF
 _=C*((Ë n)^B*A2.Τ c ρ n):=by ring
 _≤C*(Ë n)^(-A):=È I4 hC.le
namespace D1
lemma nJ(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈A1.ō K,∀w'∈Wv,∀m'∈A1.ō K,m'≠(0,0)→∀p∈Č n,C*Ç n<(p.2:ℝ)-(p.1:ℝ)→‖(∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1*A1.Ē R w' m'.1 m'.2 α n p.2)‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=B6.ng R K Wu Wv
lemma ix(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈A1.ō K,m≠(0,0)→∀w'∈Wv,∀p∈Č n,A2.č n p.1+100*Ç n<(p.2:ℝ)→‖(∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1*A1.Ē R w' 0 0 α n p.2)‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=C8.g6 R K Wu Wv
lemma mO(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈A1.ō K,m≠(0,0)→∀w'∈Wv,∀p∈Č n,100*Ç n< |(p.2:ℝ)-((þ n:ℝ)+(p.1:ℝ))/2|→‖(∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1*A1.Ē R w' 0 0 α n p.2)‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)):=by
 obtain⟨mX,aD,eY,zK,vn,mh,ir,a'⟩:=B6.jl R K Wu Wv;obtain⟨ws,c₂,ρ₂,zJ,CS,nK,mg,ov⟩:=ix R K Wu Wv;refine⟨max mX ws,min aD c₂,max eY ρ₂,ý zK (Ă _ _),lE vn CS,ý mh (Ă _ _),sj ir mg,?_⟩;have w7:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;filter_upwards[a',ov,w7.eventually_ge_atTop 1]with n LF LA nz;intro w hw m hm wE w' AT p hp p7;have lo:(0:ℝ)≤Ë n:=by linarith
 have ox:(0:ℝ)≤Ç n:=by have:=A9.mD nz;linarith
 have lW:A2.č n p.1=((þ n:ℝ)+(p.1:ℝ))/2:=rfl;rcases lt_abs.1 p7 with CY|CY;·refine Ñ (LA w hw m hm wE w' AT p hp (by rw[lW];linarith)) ?_;exact A9.uc zJ (ā _ _) (lE vn CS) (ο _ _) nK (ā _ _) (sj ir mg) lo ox
 ·refine Ñ (LF w hw m hm wE w' AT p hp (by rw[lW];linarith)) ?_;exact A9.uc zK (Ă _ _) (lE vn CS) (aH _ _) mh (Ă _ _) (sj ir mg) lo ox
lemma az(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈A1.ō K,∀w'∈Wv,∀m'∈A1.ō K,(({p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1*A1.Ē R w' m'.1 m'.2 α n p.2)-A1.ą R w m.1 m.2*A1.ą R w' m'.1 m'.2‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n))}).ncard:ℝ)≤C*Ë n*Ç n:=by
 classical
  obtain⟨CA,cA,T_,N9,Q8,Gb,K3,hA⟩:=A7.dU R Wu Wv;obtain⟨CB,cB,T9,Sq,Q7,K2,K1,hB⟩:=nJ R K Wu Wv;obtain⟨CD,cD,T8,So,Q6,K0,KZ,hD⟩:=mO R K Wu Wv;set mX:ℝ:=max CA (max CB CD)with N6;set aD:ℝ:=min cA (min cB cD)with tS;set eY:ℝ:=max T_ (max T9 T8)with Kb;set A:ℝ:=1/É+1 with pb;have t8:0<A:=by have h:=oI.2 A1.ϡ;rw[pb];linarith
  set C:ℝ:=max mX (A*(mX+205))with vz;have DG:0< mX:=ý N9 (Ă _ _);have rV:0<aD:=lE Q8 (lE Q7 Q6);have mh:0<eY:=ý Gb (Ă _ _);have ir:eY<1:=sj K3 (sj K1 KZ);have Ee:0<C:=ý DG (Ă _ _);have yO:mX≤C:=Ă _ _;refine⟨C,aD,eY,Ee,rV,mh,ir,?_⟩;have w7:ê (fun n:ℕ=>Ë n) Ę Ę:=ř.comp Ě;filter_upwards[hA,hB,hD,w7.eventually_ge_atTop 1]with n FU WD Ww nz;intro w hw m hm w' AT m' Th;have lo:(0:ℝ)≤Ë n:=by linarith
  have pI:(1:ℝ)≤Ç n:=A9.mD nz;have ox:(0:ℝ)≤Ç n:=by linarith
  set O3:ĩ (ℕ×ℕ):=A9.cO n (mX*Ç n)∪A9.eJ n (100*Ç n)with FR;have a':{p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,A1.Ē R w m.1 m.2 α n p.1*A1.Ē R w' m'.1 m'.2 α n p.2)-A1.ą R w m.1 m.2*A1.ą R w' m'.1 m'.2‖≤C*(Real.exp (-aD*Ò (Ë n))+Real.exp (-aD*Ç n)+eY^(aD*Ç n))}⊆↑O3:=by
   rintro p⟨xd,zk⟩;by_contra mI;apply zk;have H2:p∈Č n:=Ō.mp xd;have U4:p∉A9.cO n (mX*Ç n):=fun h=>mI (Ō.2 (xN _ h));have U0:p∉A9.eJ n (100*Ç n):=fun h=>mI (Ō.2 (wO _ h));have eg:mX*Ç n<(p.2:ℝ)-(p.1:ℝ):=by by_contra hg;push_neg at hg;exact U4 (Ú.2 ⟨H2,hg⟩)
   have lW:100*Ç n< |(p.2:ℝ)-((þ n:ℝ)+(p.1:ℝ))/2|:=by by_contra hg;push_neg at hg;exact U0 (Ú.2 ⟨H2,hg⟩)
   by_cases Ak:m'=(0,0)
   ·have Mf:m'.1=0:=by rw[Ak]
    have Me:m'.2=0:=by rw[Ak]
    by_cases wE:m=(0,0)
    ·have Ii:m.1=0:=by rw[wE]
     have Md:m.2=0:=by rw[wE]
     rw[Ii,Md,Mf,Me];refine Ñ (FU w hw w' AT p H2 ?_) ?_
     ·calc CA*Ç n≤ mX*Ç n:=Î (Ă _ _) ox
      _<_:=eg
     ·exact A9.uc N9 (Ñ (Ă _ _) yO) rV (aH _ _) Gb (Ă _ _) ir lo ox
    ·have Bw:A1.ą R w m.1 m.2=0:=A9.ie R w (by rw[pA];exact wE);rw[Mf,Me,Bw,zero_mul,fv];refine Ñ (Ww w hw m hm wE w' AT p H2 lW) ?_;exact A9.uc So (Ñ (Ñ (ā _ _) (ā _ _)) yO) rV (Ñ (ο _ _) (ο _ _)) K0 (Ñ (ā _ _) (ā _ _)) ir lo ox
   ·have Bw:A1.ą R w' m'.1 m'.2=0:=A9.ie R w' (by rw[pA];exact Ak);rw[Bw,mul_zero,fv];refine Ñ (WD w hw m hm w' AT m' Th Ak p H2 ?_) ?_
    ·calc CB*Ç n≤ mX*Ç n:=Î (Ñ (Ă _ _) (ā _ _)) ox
     _<_:=eg
    ·exact A9.uc Sq (Ñ (Ñ (Ă _ _) (ā _ _)) yO) rV (Ñ (ο _ _) (aH _ _)) K2 (Ñ (Ă _ _) (ā _ _)) ir lo ox
  have fb:=sk a' (qG _);rw[dg]at fb;have rW:((O3.card:ℕ):ℝ)≤C*Ë n*Ç n:=by
   have h1:((O3.card:ℕ):ℝ)≤(A*(mX+205))*Ë n*Ç n:=by rw[FR,pb];exact A9.ub n mX DG.le nz
   have h2:A*(mX+205)≤C:=ā _ _;calc((O3.card:ℕ):ℝ)≤(A*(mX+205))*Ë n*Ç n:=h1
   _=(A*(mX+205))*(Ë n*Ç n):=by ring
   _≤C*(Ë n*Ç n):=Î h2 (ß lo ox)
   _=C*Ë n*Ç n:=by ring
  refine Ñ ?_ rW;exact_mod_cast fb
end D1
namespace A1
lemma m9(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈ō K,∀w'∈Wv,∀m'∈ō K,(({p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,Ē R w m.1 m.2 α n p.1*Ē R w' m'.1 m'.2 α n p.2)-ą R w m.1 m.2*ą R w' m'.1 m'.2‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n))}).ncard:ℝ)≤C*Ë n*Ç n:=D1.az R K Wu Wv
lemma az(R K:ℕ)(Wu Wv:ĩ (ϛ (2*R)→ℕ)):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,∀w∈Wu,∀m∈ō K,∀w'∈Wv,∀m'∈ō K,(({p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,Ē R w m.1 m.2 α n p.1*Ē R w' m'.1 m'.2 α n p.2)-ą R w m.1 m.2*ą R w' m'.1 m'.2‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n))}).ncard:ℝ)≤C*Ë n*Ç n:=D1.az R K Wu Wv
end A1
lemma gk{R K:ℕ}(U V:è R K):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,(({p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n))}).ncard:ℝ)≤C*Ë n*Ç n:=by
 classical
  obtain⟨C₀,c,ρ,oc,hc,a2,ef,o_⟩:=A1.az R K U.gy V.gy;set C:ℝ:=max 1 (max ((∑t∈A1.Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈A1.Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*C₀) ((((A1.Ĥ U).card*(A1.Ĥ V).card:ℕ):ℝ)*C₀))with vz;have Ed:(1:ℝ)≤C:=Ă _ _;have FT:(∑t∈A1.Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈A1.Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*C₀≤C:=Ñ (Ă _ _) (ā _ _);have Sm:(((A1.Ĥ U).card*(A1.Ĥ V).card:ℕ):ℝ)*C₀≤C:=Ñ (ā _ _) (ā _ _);refine⟨C,c,ρ,by linarith,hc,a2,ef,?_⟩;filter_upwards[o_,ŝ 1]with n hn tj;have hL:(0:ℝ)≤Ë n:=ţ (by exact_mod_cast tj);have hH:(0:ℝ)≤Ç n:=a7 hL _;set E:ℝ:=Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)with DE;have DD:0<E:=by have h1:=ã (-c*Ò (Ë n));have h2:=ã (-c*Ç n);have h3:=į a2 (c*Ç n);rw[DE];linarith
  set oh:(((ϛ (2*R)→ℕ)×ℤ×ℤ)×((ϛ (2*R)→ℕ)×ℤ×ℤ))→ĩ (ℕ×ℕ):=fun q=>(Č n).filter (fun p=>¬‖(∫α in Ä (0:ℝ) 1,A1.Ē R q.1.1 q.1.2.1 q.1.2.2 α n p.1*A1.Ē R q.2.1 q.2.2.1 q.2.2.2 α n p.2)-A1.ą R q.1.1 q.1.2.1 q.1.2.2*A1.ą R q.2.1 q.2.2.1 q.2.2.2‖≤C₀*E)with DL;have Jz:∀q∈A1.Ĥ U×ˢA1.Ĥ V,((oh q).card:ℝ)≤C₀*Ë n*Ç n:=by intro q hq;rw[ő]at hq;obtain⟨uK,BL⟩:=hq;rw[A1.Ĥ,ő]at uK BL;have yA:=hn q.1.1 uK.1 q.1.2 uK.2 q.2.1 BL.1 q.2.2 BL.2;rw[DL];rw[←dg,iF];exact yA
  have a':{p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤C*E}⊆↑((A1.Ĥ U×ˢA1.Ĥ V).biUnion oh):=by
   rintro p⟨xd,zk⟩;rw[Ō,zU];by_contra mI;push_neg at mI;apply zk;have dL:∀t∈A1.Ĥ U,∀t'∈A1.Ĥ V,‖(∫α in Ä (0:ℝ) 1,A1.Ē R t.1 t.2.1 t.2.2 α n p.1*A1.Ē R t'.1 t'.2.1 t'.2.2 α n p.2)-A1.ą R t.1 t.2.1 t.2.2*A1.ą R t'.1 t'.2.1 t'.2.2‖≤C₀*E:=by intro t ht t' Lz;have hq:=mI (t,t') (ő.mpr ⟨ht,Lz⟩);simp only[DL,Ú,WZ,W_]at hq;exact hq (Ō.mp xd)
   calc‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤(∑t∈A1.Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈A1.Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*(C₀*E):=A1.gz U V n p.1 p.2 (C₀*E) dL
   _=((∑t∈A1.Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈A1.Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*C₀)*E:=by ring
   _≤C*E:=Î FT DD.le
  calc(({p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤C*E}).ncard:ℝ)≤((((A1.Ĥ U×ˢA1.Ĥ V).biUnion oh).card:ℕ):ℝ):=by have h:=sk a' (qG _);rw[dg]at h;exact_mod_cast h
  _≤∑q∈A1.Ĥ U×ˢA1.Ĥ V,((oh q).card:ℝ):=by exact_mod_cast wP
  _≤∑_q∈A1.Ĥ U×ˢA1.Ĥ V,C₀*Ë n*Ç n:=ġ Jz
  _=(((A1.Ĥ U).card*(A1.Ĥ V).card:ℕ):ℝ)*C₀*(Ë n*Ç n):=by rw[fI,k4,dE];push_cast;ring
  _≤C*(Ë n*Ç n):=Î Sm (ß hL hH)
  _=C*Ë n*Ç n:=by ring
lemma cN{R K:ℕ}(U V:è R K):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,(({p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n))}).ncard:ℝ)≤C*Ë n*Ç n:=gk U V
namespace A1
lemma cN{R K:ℕ}(U V:è R K):∃C c ρ:ℝ,0<C∧0<c∧0<ρ∧ρ<1∧∀ᶠn:ℕ in Ę,(({p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n))}).ncard:ℝ)≤C*Ë n*Ç n:=by
 classical
  obtain⟨C₀,c,ρ,oc,hc,a2,ef,o_⟩:=m9 R K U.gy V.gy;set C:ℝ:=max 1 (max ((∑t∈Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*C₀) ((((Ĥ U).card*(Ĥ V).card:ℕ):ℝ)*C₀))with vz;have Ed:(1:ℝ)≤C:=Ă _ _;have FT:(∑t∈Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*C₀≤C:=Ñ (Ă _ _) (ā _ _);have Sm:(((Ĥ U).card*(Ĥ V).card:ℕ):ℝ)*C₀≤C:=Ñ (ā _ _) (ā _ _);refine⟨C,c,ρ,by linarith,hc,a2,ef,?_⟩;filter_upwards[o_,ŝ 1]with n hn tj;have hL:(0:ℝ)≤Ë n:=ţ (by exact_mod_cast tj);have hH:(0:ℝ)≤Ç n:=a7 hL _;set E:ℝ:=Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+ρ^(c*Ç n)with DE;have DD:0<E:=by have h1:=ã (-c*Ò (Ë n));have h2:=ã (-c*Ç n);have h3:=į a2 (c*Ç n);rw[DE];linarith
  set oh:(((ϛ (2*R)→ℕ)×ℤ×ℤ)×((ϛ (2*R)→ℕ)×ℤ×ℤ))→ĩ (ℕ×ℕ):=fun q=>(Č n).filter (fun p=>¬‖(∫α in Ä (0:ℝ) 1,Ē R q.1.1 q.1.2.1 q.1.2.2 α n p.1*Ē R q.2.1 q.2.2.1 q.2.2.2 α n p.2)-ą R q.1.1 q.1.2.1 q.1.2.2*ą R q.2.1 q.2.2.1 q.2.2.2‖≤C₀*E)with DL;have Jz:∀q∈Ĥ U×ˢĤ V,((oh q).card:ℝ)≤C₀*Ë n*Ç n:=by intro q hq;rw[ő]at hq;obtain⟨uK,BL⟩:=hq;rw[Ĥ,ő]at uK BL;have yA:=hn q.1.1 uK.1 q.1.2 uK.2 q.2.1 BL.1 q.2.2 BL.2;rw[DL];rw[←dg,iF];exact yA
  have a':{p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤C*E}⊆↑((Ĥ U×ˢĤ V).biUnion oh):=by
   rintro p⟨xd,zk⟩;rw[Ō,zU];by_contra mI;push_neg at mI;apply zk;have dL:∀t∈Ĥ U,∀t'∈Ĥ V,‖(∫α in Ä (0:ℝ) 1,Ē R t.1 t.2.1 t.2.2 α n p.1*Ē R t'.1 t'.2.1 t'.2.2 α n p.2)-ą R t.1 t.2.1 t.2.2*ą R t'.1 t'.2.1 t'.2.2‖≤C₀*E:=by intro t ht t' Lz;have hq:=mI (t,t') (ő.mpr ⟨ht,Lz⟩);simp only[DL,Ú,WZ,W_]at hq;exact hq (Ō.mp xd)
   calc‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤(∑t∈Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*(C₀*E):=gz U V n p.1 p.2 (C₀*E) dL
   _=((∑t∈Ĥ U,‖U.coeff t.1 t.2.1 t.2.2‖)*(∑t'∈Ĥ V,‖V.coeff t'.1 t'.2.1 t'.2.2‖)*C₀)*E:=by ring
   _≤C*E:=Î FT DD.le
  calc(({p∈(Č n:b0 (ℕ×ℕ))|¬‖(∫α in Ä (0:ℝ) 1,U.at α n p.1*V.at α n p.2)-U.é*V.é‖≤C*E}).ncard:ℝ)≤((((Ĥ U×ˢĤ V).biUnion oh).card:ℕ):ℝ):=by have h:=sk a' (qG _);rw[dg]at h;exact_mod_cast h
  _≤∑q∈Ĥ U×ˢĤ V,((oh q).card:ℝ):=by exact_mod_cast wP
  _≤∑_q∈Ĥ U×ˢĤ V,C₀*Ë n*Ç n:=ġ Jz
  _=(((Ĥ U).card*(Ĥ V).card:ℕ):ℝ)*C₀*(Ë n*Ç n):=by rw[fI,k4,dE];push_cast;ring
  _≤C*(Ë n*Ç n):=Î Sm (ß hL hH)
  _=C*Ë n*Ç n:=by ring
end A1
namespace C2
lemma iJ{R' K:ℕ}(Q:è R' K):ê (fun n:ℕ=>(1/Ë n)^2*∑p∈Č n,bk Q n p) Ę (𝓝 0):=by
 obtain⟨C,c,KR,hC,hc,sx,D7,yx⟩:=cN Q Q;let D:ℝ:=(bt Q)^2+‖Q.é*Q.é‖;let A:ℝ:=1/É+1;let E:ℕ→ℝ:=fun n=>Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+KR^(c*Ç n);have hE:ê E Ę (𝓝 0):=by
  have h1:=D0.k9 hc;have hH:ê (fun n:ℕ=>c*Ç n) Ę Ę:=A5.ϯ.const_mul_atTop hc;have h2:ê (fun n:ℕ=>Real.exp (-c*Ç n)) Ę (𝓝 0):=by have hn:ê (fun x:ℝ=>-x) Ę atBot:=tendsto_neg_atTop_atBot;have ht:=xV.comp (hn.comp hH);simpa only[l8,neg_mul]using ht
  have h3:ê (fun n:ℕ=>KR^(c*Ç n)) Ę (𝓝 0):=(tendsto_rpow_atTop_of_base_lt_one KR (by linarith) D7).comp hH;change ê (fun n:ℕ=>Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+KR^(c*Ç n)) Ę (𝓝 0);simpa using(h1.add h2).add h3
 have Ig:ê (fun n:ℕ=>D*C*(Ç n/Ë n)+A^2*C*E n) Ę (𝓝 0):=by change ê (fun n:ℕ=>D*C*(Ç n/Ë n)+A^2*C*(Real.exp (-c*Ò (Ë n))+Real.exp (-c*Ç n)+KR^(c*Ç n))) Ę (𝓝 0);have gW:=(D0.mz.const_mul (D*C)).add (hE.const_mul (A^2*C));simp only[mul_zero,kt]at gW;exact gW
 refine TU ?_ ?_ Ig;·filter_upwards[]with n;exact ß (bB _) (c1 fun p _=>oV Q n p)
 ·filter_upwards[yx,B7.ĭ.eventually_ge_atTop (1:ℝ),B7.ĭ.eventually_gt_atTop (0:ℝ)]with n hn nz hL;let uz:=(Č n).filter (fun p=>¬bk Q n p≤C*E n);have I0:((uz.card:ℕ):ℝ)≤C*Ë n*Ç n:=by rw[show uz=(Č n).filter (fun p=>¬bk Q n p≤C*E n)from rfl,←dg,iF];simpa[bk,E]using hn
  have gW:∑p∈Č n,bk Q n p≤(uz.card:ℝ)*D+((Č n).card:ℝ)*(C*E n):=by exact sP (s:=Č n) (F:=bk Q n) uz D (C*E n) (oV Q n) (by dsimp[D];positivity) (by dsimp[E];positivity) (fun p hp=>la Q n p) (fun p hp H2=>by by_contra p5;apply H2;change p∈(Č n).filter (fun p=>¬bk Q n p≤C*E n);exact Ú.mpr ⟨hp,p5⟩)
  have hJ:=A9.mS n nz;have vd:(((Č n).card:ℕ):ℝ)≤(A*Ë n)^2:=by
   have GN:(Č n).card≤(ď n×ˢď n).card:=by apply k5;intro p hp;exact ő.mpr ⟨A9.χ hp,A7.cP hp⟩
   have M6:((Č n).card:ℝ)≤((ď n).card:ℝ)*((ď n).card:ℝ):=by rw[k4]at GN;exact_mod_cast GN
   have hc:((Č n).card:ℝ)≤((ď n).card:ℝ)^2:=by simpa[sq]using M6
   calc((Č n).card:ℝ)≤((ď n).card:ℝ)^2:=hc
   _≤(A*Ë n)^2:=(sq_le_sq₀ (Ħ _) ((Ħ _).trans hJ)).2 hJ
  have S9:=gW.trans (Ĝ (Î I0 (by positivity)) (Î vd (by positivity)));calc(1/Ë n)^2*∑p∈Č n,bk Q n p≤(1/Ë n)^2*((C*Ë n*Ç n)*D+(A*Ë n)^2*(C*E n)):=by gcongr
  _=D*C*(Ç n/Ë n)+A^2*C*E n:=by field_simp
lemma i_{R M K:ℕ}(P:è (R+M) K):ê (fun n:ℕ=>∫α,(oU P n α)^2∂rf) Ę (𝓝 0):=by
 let Q:=bT P;let D:ℝ:=(bt Q)^2+‖Q.é*Q.é‖;let q:ℝ:=(Q.é*Q.é).re;let A:ℝ:=1/É+1;have H3:=iJ Q;have Rr:ê (fun n:ℕ=>|∑j∈ď n,(-1:ℝ)^j|/Ë n) Ę (𝓝 0):=by simpa[lK,æ (wr _)]using D3.sN.abs
 have MU:ê (fun n:ℕ=>D*A*(1/Ë n)) Ę (𝓝 0):=by simpa using C4.eI.const_mul (D*A)
 have Ig:ê (fun n:ℕ=>|q| *(|∑j∈ď n,(-1:ℝ)^j|/Ë n)^2+D*A*(1/Ë n)+2*((1/Ë n)^2*∑p∈Č n,bk Q n p)) Ę (𝓝 0):=by simpa using(((Rr.pow 2).const_mul |q|).add MU|>.add (H3.const_mul 2))
 refine TU ?_ ?_ Ig;·filter_upwards[]with n;exact m0 fun α=>bB _
 ·filter_upwards[nN (R+M),B7.ĭ.eventually_ge_atTop (1:ℝ),B7.ĭ.eventually_gt_atTop (0:ℝ)]with n hn nz hL;rw[←nb P n hn,mA Q n];have MN:∀j∈ď n,∀k∈ď n,|Ł Q n j k-q|≤bk Q n (j,k):=by intro j hj k hk;apply fK Q n j k (hn j hj) (hn k hk);intro α;constructor<;>rw[show Q=bT P from rfl,h9 P n _ (hn _ (by assumption))]<;>simp
  have gW:∑j∈ď n,∑k∈ď n,|Ł Q n j k-q|≤(ď n).card*D+2*∑p∈Č n,bk Q n p:=by
   have P6:=j6 n (fun j k=>|Ł Q n j k-q|) (fun j k=>by simpa only using bi (fun x=>|x-q|) (sQ Q n j k));calc
   ∑j∈ď n,∑k∈ď n,|Ł Q n j k-q|=(∑j∈ď n,|Ł Q n j j-q|)+∑j∈ď n,∑k∈ď n,(if j=k then 0 else|Ł Q n j k-q|):=by
    rw[←Ũ];apply â rfl;intro j hj;calc∑k∈ď n,|Ł Q n j k-q|=∑k∈ď n,((if j=k then|Ł Q n j j-q|else 0)+(if j=k then 0 else|Ł Q n j k-q|)):=by apply â rfl;intro k hk;by_cases h:j=k<;>simp[h]
    _=|Ł Q n j j-q|+∑k∈ď n,(if j=k then 0 else|Ł Q n j k-q|):=by rw[Ũ];simp[hj]
   _≤(ď n).card*D+2*∑p∈Č n,bk Q n p:=by
    rw[P6];apply Ĝ
    ·calc∑j∈ď n,|Ł Q n j j-q|≤∑_j∈ď n,D:=by gcongr with j hj;exact(MN j hj j hj).trans (la Q n (j,j))
     _=(ď n).card*D:=by rw[fI,dE]
    ·apply È _ (by norm_num);gcongr with p hp;exact MN p.1 (A9.χ hp) p.2 (A7.cP hp)
  have hJ:=A9.mS n nz;have fD:∑j∈ď n,∑k∈ď n,((-1:ℝ)^j*(-1:ℝ)^k)*Ł Q n j k≤|q| *(∑j∈ď n,(-1:ℝ)^j)^2+(ď n).card*D+2*∑p∈Č n,bk Q n p:=by
   have wb:∑j∈ď n,∑k∈ď n,((-1:ℝ)^j*(-1:ℝ)^k)*Ł Q n j k=q*(∑j∈ď n,(-1:ℝ)^j)^2+∑j∈ď n,∑k∈ď n,((-1:ℝ)^j*(-1:ℝ)^k)*(Ł Q n j k-q):=by rw[sq,gP];simp_rw[Ĺ];rw[←Ũ];apply â rfl;intro j hj;rw[←Ũ];apply â rfl;intro k hk;ring
   rw[wb];have Fm:∑j∈ď n,∑k∈ď n,((-1:ℝ)^j*(-1:ℝ)^k)*(Ł Q n j k-q)≤(ď n).card*D+2*∑p∈Č n,bk Q n p:=by
    calc
    _≤∑j∈ď n,∑k∈ď n,|Ł Q n j k-q|:=by
     gcongr with j hj k hk;calc((-1:ℝ)^j*(-1:ℝ)^k)*(Ł Q n j k-q)≤|(((-1:ℝ)^j*(-1:ℝ)^k)*(Ł Q n j k-q))|:=gu _
     _=|Ł Q n j k-q|:=by simp[Ĳ,nt]
    _≤_:=gW
   calc q*(∑j∈ď n,(-1:ℝ)^j)^2+∑j∈ď n,∑k∈ď n,((-1:ℝ)^j*(-1:ℝ)^k)*(Ł Q n j k-q)≤|q| *(∑j∈ď n,(-1:ℝ)^j)^2+((ď n).card*D+2*∑p∈Č n,bk Q n p):=Ĝ (Î (gu q) (bB _)) Fm
   _=_:=by ring
  calc(1/Ë n)^2*∑j∈ď n,∑k∈ď n,((-1:ℝ)^j*(-1:ℝ)^k)*Ł Q n j k≤(1/Ë n)^2*(|q| *(∑j∈ď n,(-1:ℝ)^j)^2+(A*Ë n)*D+2*∑p∈Č n,bk Q n p):=by gcongr;exact fD.trans (by gcongr)
  _=|q| *(|∑j∈ď n,(-1:ℝ)^j|/Ë n)^2+D*A*(1/Ë n)+2*((1/Ë n)^2*∑p∈Č n,bk Q n p):=by rw[show(∑j∈ď n,(-1:ℝ)^j)^2=|∑j∈ď n,(-1:ℝ)^j|^2 by simp[sq]];field_simp[Ń hL]<;>ring
end C2
lemma z2:Og∧Of:=⟨Ew dB,Ev fun _ _ _ P=>C2.i_ P⟩
end D4
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R3.H2 := fun h =>
  haveI : Fact D4.O2 := ⟨D4.Xa.1 h⟩
  D4.z2
