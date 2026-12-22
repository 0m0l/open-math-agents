import FormalConjectures.ErdosProblems.«1057»
import Mathlib
open Monoid renaming exponent -> r
open Real renaming log->C,log_le_log->Í,log_nonneg->â,exp->U,exp_nat_mul->ĭ,exp_log -> oT,exp_pos->Ů,exp_add->Ż,log_zero -> rk,log_pow->Ē,rpow_le_rpow->ë,rpow_two->pM,one_le_rpow->Þ,rpow_le_rpow_of_exponent_le->Å,rpow_one->Ï,rpow_natCast->ô,rpow_mul->Ī,rpow_add->i,rpow_def_of_pos->û,add_one_le_exp->qj,log_le_iff_le_exp->pv,log_two_gt_d9->nZ,log_le_sub_one_of_pos->ā,norm_eq_abs->Q,pi->k,pi_pos->ų,sqrt->J,sqrt_sq -> rG,sq_sqrt->ã,sqrt_nonneg->s,sqrt_le_sqrt->Ă,sqrt_mul->pN,log_pos->ē,sqrt_eq_rpow->ă,rpow_nonneg->w,sqrt_le_left -> oB,rpow_zero->pk,rpow_pos_of_pos->Õ,rpow_neg->Ý,rpow_sub->pO,rpow_le_rpow_of_nonpos->þ,mul_rpow->ÿ,rpow_mul_natCast->Ď,pi_gt_three -> rg,norm_of_nonneg->pK,deriv_log'->se,deriv_inv_log_apply->Ź
open Nat renaming card -> o5,Coprime->R,prime_dvd_prime_iff_eq->ņ,cast_prod->pL,cast_one->Ĩ,cast_sub->Ś,modEq_iff_dvd'->Œ,le_of_dvd->å,le_floor->ś,le_ceil->Ň,mul_le_mul_right -> o6,cast_nonneg->V,pos_of_dvd_of_pos->č,card_eq_fintype_card->é,totient->K,coprime_primes->œ,log->f,factorial_ne_zero->Ť,le_log_of_pow_le -> o8,pow_le_pow_left->Ŷ,pos_of_ne_zero->ï,factorization_eq_zero_of_not_prime->ě,zero_le->x,card_Icc -> o9,primeFactors->qs,primeFactors_prod->ļ,totient_le->Ŝ,factorial_le_pow->pa,factorial_pos->p7,floor_natCast->Ā,coprime_one_left->pb,totient_super_multiplicative->ŝ,floor_le->Ü,lt_floor_add_one->Ñ,ceil_lt_add_one->Ō,totient_prime->p8,pow_log_le_self->Ÿ,div_pos->qH,div_le_self->Ļ,div_mul_cancel->Ŕ,cast_mul->ż,mul_div_cancel'->pC,cast_sum -> rz,mod_eq_of_lt->Į,cast_pow -> oW,sum_totient->qS,mul_le_mul->pg,cast_zero->Ű,sub_le -> r7,add_le_add_right->ĩ,le_div_iff_mul_le->ť,div_le_div_left->pI,le_succ->qI,div_eq_of_lt->qx,mul_le_mul_left->pJ,log_mono_right->pX,floor_mono->ph,cast_ofNat->pj,add_sub_of_le -> oC,cast_add -> rH,strong_induction_on -> oK,sub_lt -> r8,range_succ_eq_Icc_zero -> og,measurable_floor->pl,add_sub_cancel->pY,dvd_prime_pow->qf,support_factorization->Ħ,prime_of_mem_primeFactors->ö,succ_pos -> rJ,le_floor_iff->Ū,mod_lt -> oj,pos_of_mem_divisors -> oP,gcd->q0,count_eq_card_filter_range->ı,count->Ŋ,mul_add_mod->qW,count_add -> rs,mod_add_div->ħ,add_mul_mod_self_left -> oz,mod_mod_of_dvd->p3,Prime->ū,dvd_add_left->qE,dvd_mod_iff->qX,eq_zero_of_dvd_of_lt -> oG,div_le_div_right->ű,cast_div_le->qY,pow_factorization_choose_le->ſ
open Finset renaming mem_of_mem_erase->ŕ,prod_congr->đ,prod_eq_one->Ŵ,dvd_prod_of_mem->Ą,le_sup -> rh,induction_on->ŵ,natCast_card_filter->nl,sum_comm->î,sum_le_sum->H,prod_dvd_prod_of_subset->ŧ,mul_sum->Z,prod_pos->Ĭ,prod_le_prod->ŷ,Icc->B,sum_sigma->be,sum_congr->Ã,sum_div -> oa,sum_image->ü,sum_le_sum_of_subset_of_nonneg->v,sum_product->Ž,sum_mul->z,sum_nonneg->Ô,Ioc->P,range->M,sum_filter->Ì,sum_sub_distrib->ý,sum_ite_eq'->pD,mem_univ->Ő,sup_le -> rl,sum_add_distrib->Ê,sum_const->ê,card_univ->qt,univ->y,sum_eq_zero->ĝ,sum_filter_add_sum_filter_not->ì,sum_erase_add->pd,filter_subset->ð,sum_sigma'->qd,sum_bij->q5,sum_subset -> oA,mem_filter->Ä,mem_range->qw,abs_sum_le_sum_abs->ŉ,Ico -> oX,mem_Ico->q6,sum_range_succ->Ń,card_filter_le->ń,card_range -> os,mem_Icc -> oe,mem_Ioc->ğ,mem_union->qy,sum_union->qz,insert_Icc_add_one_left_eq_Icc->Ę,prod_nonneg->ñ,mem_insert_self -> ow,prod_mul_distrib->Đ,prod_one_add->ŋ,card_biUnion_le->qZ,mem_powersetCard->qF,prod_const -> oo,sum_range_add -> rt,sum_insert->p4,add_sum_Ioc_eq_sum_Icc -> oY,filter_congr -> rM,filter_insert->pS,prod_filter_of_ne->qh,prod_inv_distrib->Ŭ,mem_product->Ų,coe_filter->Ě,card_eq_sum_card_fiberwise -> oq,prod_div_distrib->ŭ,mem_coe->qi,union_sdiff_of_subset->Ŧ,prod_union_inter->qG,sum_mul_sum->qP,card_filter->ps,prod_le_prod_of_subset_of_one_le'->ř
open Dvd renaming intro_left->q2
open ZMod renaming unitOfCoprime->pT,natCast_eq_natCast_iff->ź,coe_unitOfCoprime -> oS,natCast_eq_zero_iff -> oE,intCast_zmod_eq_zero_iff_dvd->ŗ,natCast_zmod_val->ţ,isUnit_iff_coprime->í,inv_coe_unit->p9,stdAddChar->ä,stdAddChar_apply -> o1,dft -> rT,stdAddChar_coe->pH
open Fintype renaming card->n,ofFinite->ss,card_pos->qr,card_congr -> r5,card_ne_zero -> rQ,sum_of_injective -> ro,sum_bijective -> rN,sum_sigma->qc
open Or renaming inl->q3,inr->qo
open Function renaming update->qQ,update_of_ne->Č,Injective -> ob,comp_def->sj
open Additive renaming ofMul -> o7
open Polynomial renaming nthRootsFinset -> rb,mem_nthRootsFinset->Ĵ,card_nthRoots -> ri
open Multiset renaming toFinset_card_le -> rd
open AddChar renaming card_eq->sB,sum_apply_eq_ite -> rj,map_neg_eq_inv -> rC,mulShift_apply -> rD
open Finsupp renaming le_def->sE,smul_apply -> r6,prod->sM
open Filter renaming atTop->ł,eventually_ge_atTop->Û,Tendsto->sn
open ArithmeticFunction renaming zeta->t,mul_zeta_apply->p5,one_apply->qR,vonMangoldt->D,vonMangoldt_nonneg->É,vonMangoldt_sum->Ğ,zeta_apply_ne->Ş,moebius->A,log->Ķ,vonMangoldt_mul_zeta->ů,coe_moebius_mul_coe_zeta -> oR,coe_mul_zeta_apply->pw,mul_apply->ù,add_apply->qT,abs_moebius_le_one->ė,natCoe_apply->qk,intCoe_apply->š,pmul_comm->qU,pmul_apply->ĕ,LSeries_mul'->ĉ,LSeriesSummable_mul->Ø,vonMangoldt_le_log->pB
open Set renaming InjOn -> oI,Icc->ő,Ioc->qe,uIcc->sG,uIcc_of_le -> oh,mem_Ioc->qM,mem_ofPred_eq->Ł,mem_Iio -> rX
open Prod renaming fst -> rR,snd -> rS,ext -> rW
open Rat renaming cast_sum -> oU,cast_inv -> oV,cast_natCast->Ũ
open NNReal renaming mk->su
open DirichletCharacter renaming sum_char_inv_mul_char_eq->ĳ,changeLevel_primitiveCharacter->ĥ,changeLevel_one->pV,primitiveCharacter_one -> oZ,card_eq_totient_of_hasEnoughRootsOfUnity->á,IsPrimitive->ß,changeLevel->qu,conductor_inv->qb,isPrimitive_def->pW,conductor_one->ş,differentiable_LFunction->Æ,LFunction_ne_zero_of_one_le_re->ò,LSeries_twist_vonMangoldt_eq -> oD,LFunction_eq_LSeries->Ņ,deriv_LFunction_eq_deriv_LSeries->cl,LFunction->ú,LFunctionTrivChar->Ð,LFunction_modOne_eq->Î,isMultiplicative_toArithmeticFunction->Ö,zetaMul->Ĥ,zetaMul_nonneg->Ë,LFunction_apply_one_ne_zero->à,conductor->qV,conductor_changeLevel->ľ,LSeriesSummable_twist_vonMangoldt->ž
open Complex renaming ofReal_sum->pU,norm_natCast->pc,norm_real->m,norm_conj->qa,re_le_norm->Ò,normSq_eq_norm_sq -> ot,mul_conj->qv,exp->sN,I -> ru,exp_add->sC,exp_conj->sv,conj_I->sF,conj_ofReal -> rY,exp_nat_mul -> rZ,norm_exp_I_mul_ofReal_sub_one->py,exp_int_mul -> r0,exp_two_pi_mul_I -> rm,real_smul->ŀ,norm_intCast -> rU,cpow_one -> oL,cpow_add -> oM,re->u,ne_zero_of_re_pos -> rf,continuousAt_ofReal_cpow_const->pn,ofReal_natCast->ó,ofReal_one->ę,norm_cpow_eq_rpow_re_of_pos->Ó,neg_re->ō,ofReal_sub->Ġ,sub_re->ġ,norm_deriv_le_of_forall_mem_sphere_norm_le->Ģ,hasSum_taylorSeries_on_ball->pP,reCLM->sJ,continuous_re -> rO,ofReal_pow -> r9,mul_re->ģ,ofReal_re->q,ofReal_im->õ,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le->ď,abs_re_le_norm -> rI,differentiableOn_dslope->qm,ofReal_cpow -> r4,mul_im->Ė,continuous_ofReal -> ov,ext->qL,ofReal_div -> oi,ofReal_ofNat->po,norm_le_abs_re_add_abs_im->Ř,add_re->ĸ,one_re->pZ,I_re->Ĺ,I_im->ĺ,add_im->İ,one_im->pq,norm_I->sH,abs_im_le_norm->ç,smul_im->sD,sub_im->sI,re_add_im->si,im->sO,ofReal_neg->sa,ofReal_mul->p0,mul_cpow_ofReal_nonneg->qA,cpow_neg->sx,cpow_neg_one->pr,ofReal_add->sb,one_cpow -> ra,VerticalIntegrable->è
open MulChar renaming one_apply->sf,star_apply'->pE,inv_apply->sg,map_nonunit->pG,sum_eq_zero_of_ne_one->qJ,mul_apply->sh
open Int renaming cast_natCast->į,one_le_abs->q4,cast_zero -> rn,cast_sub -> rE,cast_mul -> rF
open InnerProductSpace renaming norm_sq_eq_re_inner->px
open Ne renaming symm->sK
open WithLp renaming toLp->pe
open PiLp renaming inner_apply -> oJ
open RCLike renaming inner_apply -> oc
open Fin renaming sum_univ_eq_sum_range->Ú,ext->sL
open EuclideanSpace renaming norm_sq_eq -> ou
open Units renaming val_injective->pF
open NeZero renaming pos -> od,ne->pz
open intervalIntegral renaming integral_of_le->Ĉ,integral_Ioi_sub_Ioi->pA,intervalIntegrable_cpow -> o2,integral_const_mul->Ŏ,integral_add->qK,integral_congr->ql,norm_integral_le_of_norm_le -> oN,intervalIntegrable_rpow->Ľ,integral_mul_deriv_eq_deriv_mul -> ox,integral_sub->qN,norm_integral_le_of_norm_le_const -> om,integral_symm->qD,integral_add_adjacent_intervals -> oy,intervalIntegrable_log' -> o4,integral_eq_sub_of_hasDerivAt -> oF
open DifferentiableOn renaming analyticOnNhd->ũ,diffContOnCl->Ĕ
open Metric renaming ball->Ŗ,sphere -> rp,closedBall->j,sphere_subset_closedBall->ī,mem_closedBall->Ù,closedBall_subset_closedBall->ø
open LSeries renaming abscissaOfAbsConv->ċ,iteratedDeriv_alternating->p6,term_nonneg -> r3,term->ķ,positive->sw,abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable->æ,term_of_ne_zero -> oO,norm_term_eq -> rV
open Convex renaming norm_image_sub_le_of_norm_deriv_le->ą
open Continuous renaming div->q7
open VectorFourier renaming norm_fourierIntegral_le_integral_norm->ls
open ContinuousAt renaming sub->sy,mul->sA,continuousWithinAt->Ċ
open Chebyshev renaming psi->Ĝ,theta->Ć,psi_sub_theta_eq_sum_not_prime -> o3,psi_sub_theta_le->q8,psi_le_const_mul_self->qn,psi_eq_sum_Icc -> rq,theta_eq_sum_Icc->q9,psi_sub_theta_le_mul_sqrt->pR,theta_le_psi -> rK
open ContinuousLinearMap renaming hasDerivAt->qB
open IntervalIntegrable renaming continuousOn_mul->pQ
open ContinuousOn renaming intervalIntegrable->Ţ,integrableOn_Icc->ĵ
open MonotoneOn renaming integral_le_sum_Ico->qC
open StrictMonoOn renaming monotoneOn -> rv
open ContinuousWithinAt renaming congr -> rr
open BoundingSieve renaming selbergTerms_apply->qg,siftedSum -> rx,rem->sm,multSum -> rP,lambdaSquared->ŏ
open Squarefree renaming of_mul_left -> rL,of_mul_right -> ry
open MeasureTheory renaming IntegrableOn->Š,ae_restrict_mem -> o0,setIntegral_congr_fun->Ŀ,Integrable->ň,ae_restrict_iff' -> oQ
noncomputable abbrev Ç:=Finset
noncomputable abbrev À {α : Type*} [Mul α] [Zero α] [Preorder α] {a b c : α} [PosMulMono α] (h : b <= c) (ha : 0 <= a) : a * b <= a * c := mul_le_mul_of_nonneg_left h ha
noncomputable abbrev Â {α : Type*} [Mul α] [Zero α] [Preorder α] {a b c : α} [MulPosMono α] (h : b <= c) (ha : 0 <= a) : b * a <= c * a := mul_le_mul_of_nonneg_right h ha
noncomputable abbrev O:=DirichletCharacter
noncomputable abbrev È {G₀ : Type*} [GroupWithZero G₀] [PartialOrder G₀] [MulPosReflectLT G₀] {a b c : G₀} (h : a <= b) (hc : 0 <= c) : a / c <= b / c := div_le_div_of_nonneg_right h hc
noncomputable abbrev oH:=AnalyticOnNhd
noncomputable abbrev Ĳ:=DifferentiableOn
noncomputable abbrev ć:=LSeriesSummable
noncomputable abbrev E:=riemannZeta
noncomputable abbrev qO:=starRingEnd
abbrev Á:=ℝ
abbrev Y:=ℂ
section
namespace OMA.bm
open Finset
def H1:Prop:=
 ∀(G:Type) [CommGroup G] [Finite G] (T:Ç ℕ) (g:ℕ->G),
  (r G:Á)*(1+C ((o5 G:Á)/(r G:Á)))
   <=(T.card:Á)->
  ∃I⊆T,I.Nonempty/\∏i∈I,g i=1
def H2:Prop:=
 ∀M:ℕ,∃k L:ℕ,M<L/\R k L/\∃T:Ç ℕ,
  (∀p∈T,p.Prime/\¬p∣k*L/\k∣p-1/\(p-1)∣k*L/\¬L∣p-1)/\
  (r (ZMod L)ˣ:Á)*
    (1+C ((o5 (ZMod L)ˣ:Á)/(r (ZMod L)ˣ:Á)))
   <=(T.card:Á)
def H3:Prop:=
 ∀n:ℕ,1<n->¬n.Prime->Squarefree n->
  (∀p:ℕ,p.Prime->p∣n->(p-1)∣(n-1))->IsCarmichael n
lemma b0 {I:Ç ℕ} (hI:∀q∈I,q.Prime) {p:ℕ} (hp:p.Prime)
  (h:p∣∏q∈I,q):p∈I:=by
 obtain⟨q,hq,hpq⟩:=(Prime.dvd_finsetProd_iff hp.prime (fun q=>q)).1 h
 rwa[(ņ hp (hI q hq)).1 hpq]
lemma jd {I:Ç ℕ} (hI:∀q∈I,q.Prime):
  Squarefree (∏q∈I,q):=by
 rw[Nat.squarefree_iff_prime_squarefree]
 intro p hp a1
 have a2:p∈I:=b0 hI hp (dvd_trans (Dvd.intro p rfl) a1)
 rw[←Finset.mul_prod_erase I (fun q=>q) a2]at a1
 have h2:p∣∏q∈I.erase p,q:=
  Nat.dvd_of_mul_dvd_mul_left hp.pos a1
 have:=b0 (fun q hq=>hI q (ŕ hq)) hp h2
 simp at this
lemma jG (h1:H1) (h2:H2) (h3:H3) (M:ℕ):
  ∃n,M<n/\IsCarmichael n:=by
 obtain⟨k,L,hF,ht,T,hT,f1⟩:=h2 M
 have:NeZero L:=⟨by omega⟩
 have h5:∀p∈T,R p L:=by
  intro p hp
  obtain⟨hA,f3,-⟩:=hT p hp
  exact(Nat.Coprime.coprime_dvd_right (q2 k rfl)
   ((Nat.Prime.coprime_iff_not_dvd hA).2 f3))
 classical
 let g:ℕ->(ZMod L)ˣ:=fun p=>
  if h:R p L then pT p h else 1
 obtain⟨I,a2,h4,f5⟩:=h1 (ZMod L)ˣ T g f1
 have a1:∀q∈I,q.Prime:=fun q hq=>(hT q (a2 hq)).1
 set n:=∏q∈I,q with hn
 have d1:n≡1 [MOD L]:=by
  rw[←ź]
  have:((∏q∈I,g q:(ZMod L)ˣ):ZMod L)=1:=by rw[f5];rfl
  rw[Units.coe_prod]at this
  rw[hn,pL,Ĩ,←this]
  refine đ rfl fun q hq=> ?_
  simp only[g,dif_pos (h5 q (a2 hq)),oS]
 have hv:n≡1 [MOD k]:=by
  rw[←ź,hn,pL,Ĩ]
  refine Ŵ fun q hq=> ?_
  obtain⟨b3,-,hu,-⟩:=hT q (a2 hq)
  have hl:1<=q:=b3.one_lt.le
  have:((q-1:ℕ):ZMod k)=0:=(oE _ _).2 hu
  rw[Ś hl,Ĩ,sub_eq_zero]at this
  exact this
 have h8:n≡1 [MOD k*L]:=(Nat.modEq_and_modEq_iff_modEq_mul ht).1 ⟨hv,d1⟩
 have b2:1<=n:=Nat.one_le_iff_ne_zero.2
  (Finset.prod_ne_zero_iff.2 fun q hq=>(a1 q hq).ne_zero)
 have h6:k*L∣n-1:=(Œ b2).1 h8.symm
 have b4:L∣n-1:=(Œ b2).1 d1.symm
 obtain⟨p,b1⟩:=h4
 have ew:∃q∈I,q≠p:=by
  by_contra d0
  push_neg at d0
  have h0:I={p}:=by
   ext q;constructor
   ·intro hq;simp[d0 q hq]
   ·intro hq;rw[Finset.mem_singleton]at hq;rw[hq];exact b1
  have:n=p:=by rw[hn,h0,Finset.prod_singleton]
  exact(hT p (a2 b1)).2.2.2.2 (this▸b4)
 obtain⟨q,e4,b3⟩:=ew
 have e3:p∣n:=Ą _ b1
 have hB:q∣n:=Ą _ e4
 have hz:1<p:=(a1 p b1).one_lt
 have f4:0<n:=b2
 have f2:1<n:=lt_of_lt_of_le hz (å f4 e3)
 have ey:¬n.Prime:=by
  intro d2
  have e1:=(ņ (a1 p b1) d2).1 e3
  have e2:=(ņ (a1 q e4) d2).1 hB
  exact b3 (e2.trans e1.symm)
 refine⟨n, ?_,h3 n f2 ey (jd a1) ?_⟩
 ·have hh:0<n-1:=by omega
  have:=å hh b4
  omega
 ·intro r hr hE
  have hC:=b0 a1 hr hE
  exact dvd_trans (hT r (a2 hC)).2.2.2.1 h6
theorem main:H1->H2->H3->type_of%@Erdos1057.erdos_1057.variants.agp_infinite:=by
 intro h1 h2 h3
 have a2:{n:ℕ | IsCarmichael n}.Infinite:=by
  refine Set.infinite_of_not_bddAbove ?_
  rintro⟨B,hB⟩
  obtain⟨n,hn,hc⟩:=jG h1 h2 h3 B
  exact absurd (hB hc) (not_le.2 hn)
 rw[Filter.tendsto_atTop]
 intro b
 obtain⟨t,b3,b2⟩:=a2.exists_subset_card_eq (⌈b⌉₊)
 refine Filter.eventually_atTop.2 ⟨(t.sup id:ℕ),fun x hx=> ?_⟩
 have a1:{n:ℕ | IsCarmichael n/\(n:Á)<=x}.Finite:=by
  refine(Set.finite_Iic ⌊x⌋₊).subset fun n hn=> ?_
  exact ś hn.2
 have b1:(t:Set ℕ)⊆{n:ℕ | IsCarmichael n/\(n:Á)<=x}:=by
  intro n hn
  refine⟨b3 hn,le_trans ?_ hx⟩
  exact_mod_cast(rh (f:=id) hn)
 have:=Set.ncard_le_ncard b1 a1
 rw[Set.ncard_coe_finset,b2]at this
 unfold Erdos1057.carmichaelCounting
 calc b<=(⌈b⌉₊:Á):=Ň b
  _<=_:=by exact_mod_cast this
end OMA.bm
end
section
namespace eC
open Finset Real
open scoped Classical
private theorem cover {α β:Type*} [Fintype α] [DecidableEq β] (f:ℕ->α->β)
  (R:Ç β) (hR:R.Nonempty) {e:ℕ} (he:0<e)
  (hc:R.card<=e) (hf:∀i x,f i x∈R) (hn:e<=n α)
  (T:Ç ℕ) (hT:(e:Á)*(1+log ((n α:Á)/e))<=T.card):
  ∃w:ℕ->β,(∀i,w i∈R)/\∀x,∃i∈T,f i x=w i:=by
 have hr:(0:Á)<e:=by exact_mod_cast he
 have aux (U:Ç ℕ) (S:Ç α)
   (h:S.card<=U.card\/e<=U.card/\
    (S.card:Á)<=e*exp ((U.card:Á)/e-1)):
   ∃w:ℕ->β,(∀i,w i∈R)/\∀x∈S,∃i∈U,f i x=w i:=by
  induction U using ŵ generalizing S with
  | empty=>
   rw[card_empty]at h
   obtain⟨b,hb⟩:=hR
   have:S= ∅ :=card_eq_zero.mp (by omega)
   exact⟨fun _=>b,fun _=>hb,by simp[this]⟩
  | @insert i U hi ih=>
   rw[card_insert_of_notMem hi]at h
   let F:=fun b=>S.filter fun x=>f i x=b
   obtain⟨b,hb,hm⟩:=exists_max_image R (fun y=>(F y).card) hR
   have a1:S.card<=e*(F b).card:=calc
    _=∑y∈R,(F y).card:=by
     symm
     exact(sum_card_fiberwise_eq_card_filter S R (f i)).trans (by
      rw[filter_eq_self.mpr (fun x _=>hf i x)])
    _<=∑_y∈R,(F b).card:=H hm
    _<=_:=by simpa using o6 (F b).card hc
   obtain⟨w,hw,hs⟩:=ih (S\F b) (by
    rw[card_sdiff_of_subset (ð _ _)]
    have lin (hl:S.card<=U.card+1):S.card-(F b).card<=U.card:=by
     by_cases hz:(F b).card=0
     ·rw[hz,mul_zero]at a1
      omega
     omega
    rcases h with h |⟨hu,h⟩
    ·exact q3 (lin h)
    rcases hu.eq_or_lt with heq | hu
    ·rw[←heq,div_self hr.ne',sub_self,exp_zero,mul_one]at h
     exact q3 (lin (heq▸(show S.card<=e by exact_mod_cast h)))
    refine qo ⟨by omega, ?_⟩
    rw[Ś (show(F b).card<=S.card from ń _ _)]
    have hdiv:(S.card:Á)/e<=(F b).card:=
     (div_le_iff₀ hr).mpr (by rw[mul_comm];exact_mod_cast a1)
    calc
     _<=(S.card:Á)*exp (-1/e):=by
      have:=À (qj (-1/(e:Á))) (V (α:=Á) S.card)
      rw[mul_add,mul_one,←mul_div_assoc,mul_neg_one,neg_div]at this
      linarith
     _<=_:=(Â h (Ů _).le).trans_eq (by
      rw[mul_assoc,←exp_add,Nat.cast_add_one]
      congr 2
      ring))
   refine⟨qQ w i b,fun j=> ?_,fun x hx=> ?_⟩
   ·by_cases hj:j=i<;>simp[qQ,hj,hb,hw]
   by_cases h:f i x=b
   ·exact⟨i,ow ..,by simpa using h⟩
   obtain⟨j,hj,heq⟩:=hs x (mem_sdiff.mpr ⟨hx,by simp[F,h]⟩)
   exact⟨j,mem_insert_of_mem hj,by rw[Č (ne_of_mem_of_not_mem hj hi),heq]⟩
 have a2:(e:Á)<=n α:=by exact_mod_cast hn
 have hl:=â ((one_le_div hr).mpr a2)
 have ht:(e:Á)<=T.card:=by nlinarith
 have b1:=(pv (div_pos (hr.trans_le a2) hr)).mp
  (show log ((n α:Á)/e)<=(T.card:Á)/e-1 by
   rw[le_sub_iff_add_le,le_div_iff₀ hr];linarith)
 simpa only[mem_univ,forall_true_left]using aux T univ
  (qo ⟨by exact_mod_cast ht,by rw[card_univ,mul_comm];exact(div_le_iff₀ hr).mp b1⟩)
abbrev Dual (G:Type*) [CommGroup G]:=AddChar (Additive G) Y
def cG {G:Type*} [CommGroup G] (ψ:Dual G):G→*Y where
 toFun t:=ψ (o7 t)
 map_one':=ψ.map_zero_eq_one
 map_mul' x y:=ψ.map_add_eq_mul _ _
private theorem lE (G:Type) [CommGroup G] [Finite G] (T:Ç ℕ) (g:ℕ->G)
  (hT:(r G:Á)*(1+log ((o5 G:Á)/(r G:Á)))<=T.card):
  ∃I⊆T,I.Nonempty/\∏i∈I,g i=1:=by
 classical
 letI:=ss G
 let e:=r G
 have hd:e∣n G:=Group.exponent_dvd_card
 have he:0<e:=č hd qr
 let R:=rb e (1:Y)
 have hR:R.Nonempty:=⟨1,(Ĵ he _).mpr (one_pow _)⟩
 have b2:R.card<=e:=(rd _).trans (ri e 1)
 let f (i:ℕ) (ψ:Dual G):=cG ψ (g i)
 have hf (i:ℕ) (ψ:Dual G):f i ψ∈R:=by
  apply(Ĵ he _).mpr
  change(cG ψ (g i))^r G=1
  rw[←map_pow,Monoid.pow_exponent_eq_one,map_one]
 have a1:n (Dual G)=o5 G:=by
  rw[é,sB]
  exact r5 Additive.ofMul.symm
 have hle:e<=n (Dual G):=by
  rw[a1,é];exact å qr hd
 obtain⟨w,hw,b1⟩:=cover f R hR he b2 hf hle T (by rwa[a1])
 have b4 (i:ℕ):w i≠0:=by
  have eq:=(Ĵ he _).mp (hw i)
  rintro hz
  simp[hz,zero_pow he.ne']at eq
 let b (i:ℕ):=-(w i)⁻¹
 have kill (ψ:Dual G):∏i∈T,(1+b i*f i ψ)=0:=by
  obtain⟨i,hi,equal⟩:=b1 ψ
  exact prod_eq_zero hi (by simp[b,equal,b4 i])
 by_contra! hfree
 have b3 (I:Ç ℕ) (hI:I∈T.powerset):
   (∑ψ:Dual G,∏i∈I,(b i*f i ψ))=if I=∅then(n G:Y)else 0:=by
  by_cases hi:I=∅
  ·simp[hi,a1,é]
  ·have hg:=hfree I (mem_powerset.mp hI) (nonempty_iff_ne_empty.mpr hi)
   have H (ψ:Dual G):(∏i∈I,f i ψ)=ψ (o7 (∏i∈I,g i)):=
    (map_prod (cG ψ) g I).symm
   simp_rw[Đ,H]
   rw[←Z,rj]
   have h0:o7 (∏i∈I,g i)≠0:=hg
   rw[if_neg h0,if_neg hi,mul_zero]
 have a2:(∑ψ:Dual G,∏i∈T,(1+b i*f i ψ))=(n G:Y):=by
  simp_rw[ŋ]
  rw[î,Ã rfl b3]
  simp
 simp only[kill,sum_const_zero]at a2
 exact(Nat.cast_ne_zero.mpr rQ) a2.symm
end eC
theorem mc:OMA.bm.H1:=eC.lE
end
section
section
open scoped Classical
namespace OMA.bF
open Finset
def H1:Prop:=
 ∀A:Á,0<A->∃x₀:Á,∀x:Á,x₀<=x->∀d:ℕ,1<=d->(d:Á)<=C x^A->
  x/(2*(K d:Á)*C x)<=
   (((Iic ⌊x⌋₊).filter (fun p:ℕ=>p.Prime/\p≡1 [MOD d])).card:Á)
def H2:Prop:=
 ∃α:Á,0<α/\α<1/\∃a1:Á,∀z:Á,a1<=z->
  z^((1+α)/2)<=(((Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\z/2<q/\
   ∀ℓ:ℕ,ℓ.Prime->ℓ∣q-1->(ℓ:Á)<=z^α)).card:Á)
def H3:Prop:=
 ∀ε:Á,0<ε->∀u:Á,1<u->∃a1:ℕ,∀q b:ℕ,a1<=q->b.Coprime q->∀x:Á,
  (q:Á)^u<=x->
  (((Iic ⌊x⌋₊).filter (fun p:ℕ=>p.Prime/\p≡b [MOD q])).card:Á)<=
   (2+ε)*x/((K q:Á)*C (x/q))
lemma gR {Q:Ç ℕ} (hQ:∀q∈Q,q.Prime) {m:ℕ}
  (hm:∀q∈Q,q-1∣m):r (ZMod (∏q∈Q,q))ˣ∣m:=by
 have b3:(∏q∈Q,q)≠0:=Finset.prod_ne_zero_iff.mpr (fun q hq=>(hQ q hq).ne_zero)
 have:NeZero (∏q∈Q,q):=⟨b3⟩
 apply Monoid.exponent_dvd_of_forall_pow_eq_one
 intro g
 ext
 rw[Units.val_pow_eq_pow_val,Units.val_one]
 set a:ZMod (∏q∈Q,q):=((g:(ZMod (∏q∈Q,q))ˣ):ZMod (∏q∈Q,q))with ha
 have key:∀q∈Q,(q:ℤ)∣(a.val:ℤ)^m-1:=by
  intro q hq
  have a2:=hQ q hq
  have:=Fact.mk a2
  have b1:R a.val q:=
   (ZMod.val_coe_unit_coprime g).coprime_dvd_right (Ą _ hq)
  rw[←ŗ]
  push_cast
  have a1:((a.val:ℕ):ZMod q)≠0:=by
   rw[Ne,oE]
   intro h
   exact a2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd b1.symm h)
  obtain⟨c,hc⟩:=hm q hq
  rw[hc,pow_mul,ZMod.pow_card_sub_one_eq_one a1,one_pow,sub_self]
 have b2:((∏q∈Q,q:ℕ):ℤ)∣(a.val:ℤ)^m-1:=by
  push_cast
  apply Finset.prod_dvd_of_coprime
  ·intro q hq q' b4 a1
   exact Nat.isCoprime_iff_coprime.mpr ((œ (hQ q hq) (hQ q' b4)).mpr a1)
  ·exact key
 have:=(ŗ _ _).mpr b2
 push_cast at this
 rw[ţ]at this
 exact sub_eq_zero.mp this
lemma kj {n w Z:ℕ} (hn:n≠0) (a2:n<=Z)
  (hs:∀ℓ,ℓ.Prime->ℓ∣n->ℓ<=w):n∣(w.factorial)^(f 2 Z):=by
 rw[←Nat.factorization_le_iff_dvd hn (pow_ne_zero _ (Ť w)),sE]
 intro p
 by_cases hp:p.Prime
 ·by_cases a1:p∣n
  ·have h1:n.factorization p<=f 2 Z:=by
    apply o8 (by norm_num)
    calc 2^n.factorization p<=p^n.factorization p:=Ŷ hp.two_le _
     _<=n:=å (ï hn) (Nat.ordProj_dvd n p)
     _<=Z:=a2
   have h2:0<(w.factorial).factorization p:=
    hp.factorization_pos_of_dvd (Ť w) (Nat.dvd_factorial hp.pos (hs p hp a1))
   rw[Nat.factorization_pow]
   simp only[r6,smul_eq_mul]
   nlinarith
  ·simp[Nat.factorization_eq_zero_of_not_dvd a1]
 ·rw[ě n hp];exact x _
lemma m1 (d X:ℕ) (hd:1<=d) (Q:Ç ℕ) (hQ:∀q∈Q,q.Prime):
  ((Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d])).card<=
   ((Icc 1 X).filter (fun k=>R k (∏q∈Q,q)/\(d*k+1).Prime)).card+
   ∑q∈Q,((Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d*q])).card:=by
 set K:=(Icc 1 X).filter (fun k=>R k (∏q∈Q,q)/\(d*k+1).Prime)
 set B:=Q.biUnion (fun q=>(Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d*q]))
 calc _<=(K.image (fun k=>d*k+1)∪B).card:=by
       apply card_le_card
       intro p hp
       simp only[Ä,mem_Iic]at hp
       obtain⟨b4,a1,b3⟩:=hp
       have a2:d∣p-1:=(Œ a1.one_le).mp b3.symm
       obtain⟨k,hk⟩:=a2
       have d1:=a1.two_le
       by_cases hB:p∈B
       ·exact mem_union_right _ hB
       ·apply mem_union_left
        rw[mem_image]
        refine⟨k, ?_,by omega⟩
        simp only[K,Ä,mem_Icc]
        have b2:k≠0:=by rintro rfl;omega
        have b1:d*k<=d*X:=by omega
        refine⟨⟨ï b2,Nat.le_of_mul_le_mul_left b1 hd⟩, ?_,by
         rw[show d*k+1=p by omega];exact a1⟩
        apply Nat.Coprime.prod_right
        intro q hq
        refine((Nat.Prime.coprime_iff_not_dvd (hQ q hq)).mpr ?_).symm
        intro d0
        apply hB
        simp only[B,mem_biUnion,Ä,mem_Iic]
        refine⟨q,hq,b4,a1, ?_⟩
        exact((Œ a1.one_le).mpr (hk▸mul_dvd_mul_left d d0)).symm
  _<=(K.image (fun k=>d*k+1)).card+B.card:=card_union_le _ _
  _<=K.card+∑q∈Q,((Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d*q])).card:=
    add_le_add card_image_le qZ
lemma ma (D:Ç ℕ) (X:ℕ) (hX:1<=X) (P:ℕ->ℕ->Prop) (c:Á)
  (h:∀d∈D,c<=(((Icc 1 X).filter (fun k=>P d k)).card:Á)):
  ∃k∈Icc 1 X,∃D'⊆D,(∀d∈D',P d k)/\(D.card:Á)*c/X<=(D'.card:Á):=by
 have hsum:(D.card:Á)*c<=∑k∈Icc 1 X,((D.filter (fun d=>P d k)).card:Á):=by
  simp only[nl]
  rw[î]
  calc(D.card:Á)*c=∑d∈D,c:=by simp[mul_comm]
   _<=_:=H (fun d hd=>(h d hd).trans_eq (nl _ _))
 have a2:(0:Á)<X:=by exact_mod_cast hX
 have hle:∑k∈Icc 1 X,(D.card:Á)*c/X<=
   ∑k∈Icc 1 X,((D.filter (fun d=>P d k)).card:Á):=by
  calc∑k∈Icc 1 X,(D.card:Á)*c/X=D.card*c:=by
       simp only[ê,o9,nsmul_eq_mul]
       push_cast
       field_simp
   _<=_:=hsum
 obtain⟨k,hk,a1⟩:=Finset.exists_le_of_sum_le ⟨1,Finset.mem_Icc.mpr ⟨le_refl 1,hX⟩⟩ hle
 exact⟨k,hk,D.filter (fun d=>P d k),ð _ _,fun d hd=>(mem_filter.mp hd).2,a1⟩
lemma lZ (Q:Ç ℕ) (hQ:∀q∈Q,q.Prime) (u:ℕ) (hu:u<Q.card) (k:ℕ)
  (hk:1<=k) (d1:R k (∏q∈Q,q))
  (D':Ç ℕ) (d0:D'⊆(Q.powersetCard u).image (fun S=>∏q∈S,q))
  (a2:∀d∈D',∀q∈Q,q<=d) (d2:∀d∈D',(d*k+1).Prime):
  ∀p∈D'.image (fun d=>d*k+1),p.Prime/\¬p∣k*(∏q∈Q,q)/\k∣p-1/\
   (p-1)∣k*(∏q∈Q,q)/\¬(∏q∈Q,q)∣p-1:=by
 intro p hp
 obtain⟨d,hd,rfl⟩:=mem_image.mp hp
 obtain⟨S,hS,rfl⟩:=mem_image.mp (d0 hd)
 rw[qF]at hS
 have a1:=d2 _ hd
 have b4:(∏q∈S,q)*k+1-1=(∏q∈S,q)*k:=by omega
 rw[b4]
 have b2:Q.Nonempty:=Finset.card_pos.mp (by omega)
 obtain⟨q1,b1⟩:=b2
 have e4:=a2 _ hd q1 b1
 have e3:=(hQ q1 b1).two_le
 refine⟨a1, ?_,q2 _ rfl, ?_, ?_⟩
 ·intro h
  rcases(Nat.Prime.dvd_mul a1).mp h with h | h
  ·have:=å (by omega) h
   nlinarith
  ·have b3:=OMA.bm.b0 hQ a1 h
   have:=a2 _ hd _ b3
   nlinarith
 ·rw[mul_comm]
  exact mul_dvd_mul_left k (ŧ _ _ _ hS.1)
 ·intro h
  have h2:(∏q∈Q,q)∣∏q∈S,q:=
   Nat.Coprime.dvd_of_dvd_mul_right d1.symm h
  have heq:∏q∈S,q=∏q∈Q,q:=
   Nat.dvd_antisymm (ŧ _ _ _ hS.1) h2
  have:=congrArg qs heq
  rw[ļ (fun q hq=>hQ q (hS.1 hq)),ļ hQ]at this
  rw[this]at hS
  omega
lemma lk (L:ℕ) (hL:0<L) (E:ℕ) (hE:r (ZMod L)ˣ∣E) (a2:0<E)
  (B:Á) (a1:C L<=B):
  (r (ZMod L)ˣ:Á)*(1+C ((o5 (ZMod L)ˣ:Á)/
   (r (ZMod L)ˣ:Á)))<=E*(1+B):=by
 have:NeZero L:=⟨hL.ne'⟩
 have b3:r (ZMod L)ˣ≠0:=Monoid.exponent_ne_zero_of_finite
 have d0:r (ZMod L)ˣ<=E:=å a2 hE
 have b1:o5 (ZMod L)ˣ=L.totient:=by
  rw[é,ZMod.card_units_eq_totient]
 have d2:0<L.totient:=Nat.totient_pos.mpr hL
 have b2:L.totient<=L:=Ŝ L
 have b4:(1:Á)<=(r (ZMod L)ˣ:Á):=by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr b3
 have d1:C ((L.totient:Á)/(r (ZMod L)ˣ:Á))<=B:=by
  calc C ((L.totient:Á)/(r (ZMod L)ˣ:Á))<=C L:=by
        apply Í (by positivity)
        calc(L.totient:Á)/(r (ZMod L)ˣ:Á)<=L.totient:=
             div_le_self (by positivity) b4
         _<=L:=by exact_mod_cast b2
   _<=B:=a1
 have hB:0<=B:=le_trans (â (by exact_mod_cast hL)) a1
 rw[b1]
 calc(r (ZMod L)ˣ:Á)*(1+C ((L.totient:Á)/
    (r (ZMod L)ˣ:Á)))<=(r (ZMod L)ˣ:Á)*(1+B):=by
      gcongr
  _<=E*(1+B):=Â (by exact_mod_cast d0) (by linarith)
lemma jH (w K:ℕ) (hw:1<=w):
  (((w.factorial)^K:ℕ):Á)<=U (K*(w*C w)):=by
 have a1:(0:Á)<w:=by exact_mod_cast hw
 push_cast
 calc((w.factorial:ℕ):Á)^K<=((w:Á)^w)^K:=by
      gcongr
      exact_mod_cast pa w
  _=U (K*(w*C w)):=by
    rw[ĭ,ĭ,oT a1]
lemma kX (W:Á) (u N:ℕ) (hu:1<=u) (d0:u<=N) (b3:0<=W)
  (h:W*u+u<=(N:Á)+1):W^u<=(N.choose u:Á):=by
 have a1:=Nat.pow_le_choose (α:=Á) u N
 have hcast:(((N+1-u:ℕ)):Á)=N+1-u:=by
  rw[Ś (by omega)];push_cast;ring
 rw[hcast]at a1
 have b4:(0:Á)<u:=by exact_mod_cast hu
 have b2:(u.factorial:Á)<=(u:Á)^u:=by exact_mod_cast pa u
 have a2:(0:Á)<u.factorial:=by exact_mod_cast p7 u
 have b1:(W*u)^u<=((N:Á)+1-u)^u:=
  pow_le_pow_left₀ (by positivity) (by linarith) u
 refine le_trans ?_ a1
 rw[le_div_iff₀ a2]
 calc W^u*(u.factorial:Á)<=W^u*(u:Á)^u:=by gcongr
  _=(W*u)^u:=by rw[mul_pow]
  _<=_:=b1
lemma mg (A ℓ:Á) (u:ℕ) (hA:0<A) (hℓ:4*A^2<=ℓ) (a1:2<=u):
  ((u:Á)+2)*ℓ<=U (ℓ*((u:Á)/A)):=by
 have hℓ0:0<=ℓ:=le_trans (by positivity) hℓ
 have a2:0<=ℓ*((u:Á)/A):=by positivity
 refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg a2)
 have b2:(ℓ*((u:Á)/A))^2/2=ℓ^2*(u:Á)^2/(2*A^2):=by
  field_simp
 have b1:(2:Á)<=u:=by exact_mod_cast a1
 have key:((u:Á)+2)*ℓ<=ℓ^2*(u:Á)^2/(2*A^2):=by
  rw[le_div_iff₀ (by positivity)]
  have h5:((u:Á)+2)<=2*(u:Á)^2:=by nlinarith
  calc((u:Á)+2)*ℓ*(2*A^2)<=(2*(u:Á)^2)*ℓ*(2*A^2):=by
       gcongr
   _=(u:Á)^2*ℓ*(4*A^2):=by ring
   _<=(u:Á)^2*ℓ*ℓ:=by gcongr
   _=ℓ^2*(u:Á)^2:=by ring
 have h0:0<=1+ℓ*((u:Á)/A):=by linarith
 linarith
lemma kO (s A W Z' ℓ P E:Á) (u N:ℕ) (f2:0<s) (b1:A=16/s)
  (hW:32*(16/s+5)/s<=W) (h6:1<=W) (ew:1<=Z') (hℓ1:1<=ℓ)
  (hℓW:ℓ<=8*W/s) (a2:Z'*W^2<=2*u) (_hE0:0<=E)
  (d1:E<=U (2*Z'*ℓ^2))
  (d2:1+(N:Á)*ℓ<=U (2*ℓ)) (b3:0<=1+(N:Á)*ℓ)
  (h5:P<=2*U (ℓ*((u:Á)/A))) (h4:0<=P)
  (a1:U ((u:Á)*(ℓ*(s/8)))<=(N.choose u:Á)):
  E*(1+N*ℓ)*(8*P)<=(N.choose u:Á):=by
 have d0:ℓ*((u:Á)/A)=(u:Á)*ℓ*s/16:=by
  rw[b1];field_simp
 have b2:2*Z'*ℓ^2+2*ℓ+3+ℓ*((u:Á)/A)<=(u:Á)*(ℓ*(s/8)):=by
  rw[d0]
  have h1:16/s+5<= s*W/32:=by
   have h0:32*(16/s+5)<=W*s:=(div_le_iff₀ f2).mp hW
   linarith
  have h8:16*W/s+5<= s*W^2/32:=by
   have e1:s*W^2/32=(s*W/32)*W:=by ring
   have e2:16*W/s=16/s*W:=by ring
   rw[e1,e2]
   have:(16/s+5)*W<=(s*W/32)*W:=Â h1 (by linarith)
   have e3:(16/s+5)*W=16/s*W+5*W:=by ring
   linarith
  have hh:ℓ<=Z'*ℓ:=le_mul_of_one_le_left (by linarith) ew
  have f3:2*Z'*ℓ^2+2*ℓ+3<=Z'*ℓ*(2*ℓ+5):=by
   have e:Z'*ℓ*(2*ℓ+5)=2*Z'*ℓ^2+5*(Z'*ℓ):=by ring
   linarith
  have f4:Z'*ℓ*(2*ℓ+5)<=Z'*ℓ*(s*W^2/32):=by
   have:2*ℓ+5<= s*W^2/32:=by
    have:2*(8*W/s)=16*W/s:=by ring
    linarith
   exact À this (by positivity)
  have f5:Z'*ℓ*(s*W^2/32)<=(u:Á)*ℓ*s/16:=by
   have e1:Z'*ℓ*(s*W^2/32)=(Z'*W^2)*(ℓ*s/32):=by ring
   have e2:(u:Á)*ℓ*s/16=(2*u)*(ℓ*s/32):=by ring
   rw[e1,e2]
   exact Â a2 (by positivity)
  have e4:(u:Á)*(ℓ*(s/8))=(u:Á)*ℓ*s/16+(u:Á)*ℓ*s/16:=by ring
  linarith
 have b4:(16:Á)<=U 3:=by
  have h2:U 3=U 1^3:=by rw[←ĭ];norm_num
  have h3:(2.7:Á)<=U 1:=by linarith[Real.exp_one_gt_d9]
  rw[h2]
  calc(16:Á)<=2.7^3:=by norm_num
   _<=U 1^3:=by gcongr
 have ey:E*(1+N*ℓ)<=U (2*Z'*ℓ^2)*U (2*ℓ):=
  mul_le_mul d1 d2 b3 (Ů _).le
 have f1:8*P<=8*(2*U (ℓ*((u:Á)/A))):=by linarith
 calc E*(1+N*ℓ)*(8*P)
   <=(U (2*Z'*ℓ^2)*U (2*ℓ))*(8*(2*U (ℓ*((u:Á)/A)))):=
       mul_le_mul ey f1 (by positivity) (by positivity)
  _=16*(U (2*Z'*ℓ^2)*U (2*ℓ)*U (ℓ*((u:Á)/A))):=by ring
  _<=U 3*(U (2*Z'*ℓ^2)*U (2*ℓ)*U (ℓ*((u:Á)/A))):=
    Â b4 (by positivity)
  _=U (2*Z'*ℓ^2+2*ℓ+3+ℓ*((u:Á)/A)):=by
    rw[←Ż,←Ż,←Ż];ring_nf
  _<=U ((u:Á)*(ℓ*(s/8))):=Real.exp_le_exp.mpr b2
  _<=(N.choose u:Á):=a1
lemma l9 (A x₀ z t:Á) (b1 d X u:ℕ) (Q:Ç ℕ) (d2:∀q∈Q,q.Prime)
  (h3:∀x:Á,x₀<=x->∀d:ℕ,1<=d->(d:Á)<=C x^A->
   x/(2*(K d:Á)*C x)<=
   (((Iic ⌊x⌋₊).filter (fun p:ℕ=>p.Prime/\p≡1 [MOD d])).card:Á))
  (h0:∀q b:ℕ,b1<=q->b.Coprime q->∀x:Á,(q:Á)^(2:Á)<=x->
   (((Iic ⌊x⌋₊).filter (fun p:ℕ=>p.Prime/\p≡b [MOD q])).card:Á)<=
   (2+1)*x/((K q:Á)*C (x/q)))
  (hA:0<A) (b3:1<=d) (ew:1<=z)
  (e3:(d:Á)<=z^u) (b4:z^(u+2)<=X) (hH:x₀<=X) (hu:0<=t)
  (hv:t^A=z^u) (hJ:t<=C X) (b2:0<C X)
  (hl:∀q∈Q,(q:Á)<=z/\(b1:Á)<q)
  (hN:∑q∈Q,1/(q.totient:Á)<=1/48):
  (X:Á)/(8*C X)<=
   (((Icc 1 X).filter (fun k=>R k (∏q∈Q,q)/\(d*k+1).Prime)).card:Á):=by
 set P:=C X with hP
 have a1:(0:Á)<X:=by
  by_contra h
  push Not at h
  have:(X:Á)=0:=le_antisymm h (V X)
  rw[hP,this,rk]at b2
  exact lt_irrefl _ b2
 have hX:0<z:=by linarith
 have hz:z^u<=X:=le_trans (pow_le_pow_right₀ ew (by omega)) b4
 have ht:(d:Á)<=X:=le_trans e3 hz
 have d1:(1:Á)<=d:=by exact_mod_cast b3
 set x:Á:=((d*X:ℕ):Á)with hx
 have a2:x=d*X:=by rw[hx];push_cast;ring
 have hn:(X:Á)<=x:=by
  rw[a2];exact le_mul_of_one_le_left a1.le d1
 have d0:0<x:=by linarith
 have hC:P<=C x:=Í a1 hn
 have ey:C x<=2*P:=by
  have:x<=(X:Á)^2:=by
   rw[a2,sq];exact Â ht a1.le
  calc C x<=C ((X:Á)^2):=Í d0 this
   _=2*P:=by rw[Ē];push_cast;ring
 have hr:(d:Á)<=C x^A:=by
  calc(d:Á)<=z^u:=e3
   _=t^A:=hv.symm
   _<=C x^A:=ë hu (by linarith) hA.le
 have hG:=h3 x (by linarith) d b3 hr
 rw[hx,Ā]at hG
 rw[←hx]at hG
 have hK:0<(d.totient:Á):=by exact_mod_cast Nat.totient_pos.mpr b3
 have f1:(d.totient:Á)<=d:=by exact_mod_cast Ŝ d
 set c':Á:=x/((d.totient:Á)*P)with hc'
 have hO:0<c':=by positivity
 have hR:c'/4<=(((Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d])).card:Á):=by
  refine le_trans ?_ hG
  have e:c'/4=x/(2*(d.totient:Á)*(2*P)):=by rw[hc'];field_simp;ring
  rw[e]
  apply div_le_div_of_nonneg_left d0.le (mul_pos (by positivity) (by linarith))
  exact À ey (by positivity)
 have hh:∀q∈Q,(((Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d*q])).card:Á)
   <=6*c'*(1/(q.totient:Á)):=by
  intro q hq
  obtain⟨hV,hU⟩:=hl q hq
  have e4:=d2 q hq
  have hT:(2:Á)<=q:=by exact_mod_cast e4.two_le
  have f5:b1<=d*q:=by
   have:(b1:Á)<=d*q:=by
    have:(q:Á)<=d*q:=le_mul_of_one_le_left (by linarith) d1
    linarith
   exact_mod_cast this
  have h6:(q:Á)^2<=X:=by
   calc(q:Á)^2<=z^2:=by gcongr
    _<=z^(u+2):=pow_le_pow_right₀ ew (by omega)
    _<=X:=b4
  have h5:(d:Á)*q^2<=X:=by
   calc(d:Á)*q^2<=z^u*z^2:=by gcongr
    _=z^(u+2):=by rw[pow_add]
    _<=X:=b4
  have hpow:(((d*q:ℕ):Á))^(2:Á)<=x:=by
   rw[pM,a2];push_cast
   calc((d:Á)*(q:Á))^2=(d:Á)*((d:Á)*(q:Á)^2):=by ring
    _<=(d:Á)*(X:Á):=À h5 (by positivity)
  have hB:=h0 (d*q) 1 f5 (pb _) x hpow
  rw[hx,Ā]at hB
  rw[←hx]at hB
  have hF:0<(q.totient:Á):=by exact_mod_cast Nat.totient_pos.mpr e4.pos
  have f4:(d.totient:Á)*q.totient<=((d*q).totient:Á):=by
   exact_mod_cast ŝ d q
  have h8:x/((d*q:ℕ):Á)=X/q:=by
   rw[a2];push_cast;field_simp
  have f3:P/2<=C (x/((d*q:ℕ):Á)):=by
   rw[h8]
   have hS:0<(X:Á)/q:=by positivity
   have:(X:Á)<=((X:Á)/q)^2:=by
    rw[div_pow,le_div_iff₀ (by positivity)]
    calc(X:Á)*q^2<=X*X:=À h6 a1.le
     _=(X:Á)^2:=by ring
   have:=Í a1 this
   rw[Ē]at this
   push_cast at this
   linarith
  refine le_trans hB ?_
  have h4:(d.totient:Á)*q.totient*(P/2)<=
    ((d*q).totient:Á)*C (x/((d*q:ℕ):Á)):=by
   apply mul_le_mul f4 f3 (by positivity) (by positivity)
  calc(2+1)*x/(((d*q).totient:Á)*C (x/((d*q:ℕ):Á)))
    <=(2+1)*x/((d.totient:Á)*q.totient*(P/2)):=by
       apply div_le_div_of_nonneg_left (by positivity) (by positivity) h4
   _=6*c'*(1/(q.totient:Á)):=by
     rw[hc'];field_simp;ring
 have f2:=m1 d X b3 Q d2
 have hE:((((Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d])).card:ℕ):Á)<=
   (((Icc 1 X).filter (fun k=>R k (∏q∈Q,q)/\(d*k+1).Prime)).card:Á)+
   ∑q∈Q,((((Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d*q])).card:ℕ):Á):=by
  exact_mod_cast f2
 have hM:∑q∈Q,((((Iic (d*X)).filter (fun p=>p.Prime/\p≡1 [MOD d*q])).card:ℕ):Á)
   <=c'/8:=by
  calc _<=∑q∈Q,6*c'*(1/(q.totient:Á)):=H hh
   _=6*c'*∑q∈Q,1/(q.totient:Á):=by rw[Z]
   _<=6*c'*(1/48):=by gcongr
   _=c'/8:=by ring
 have hQ:(X:Á)/P<=c':=by
  rw[hc',div_le_div_iff₀ b2 (by positivity),a2]
  have:(X:Á)*((d.totient:Á)*P)<=X*(d*P):=
   À (Â f1 b2.le) (by positivity)
  linarith
 have:(X:Á)/(8*P)=(X/P)/8:=by ring
 rw[this]
 linarith
set_option maxHeartbeats 1000000 in
theorem main:H1->H2->H3->OMA.bm.H2:=by
 intro h1 h2 h3 M
 obtain⟨α,n1,n2,hJ,mP⟩:=h2
 obtain⟨s,hs⟩:∃s:Á,s=(1-α)/2:=⟨_,rfl⟩
 have nk:0<s:=by rw[hs];linarith
 obtain⟨A,hn⟩:∃A:Á,A=16/s:=⟨_,rfl⟩
 have hA:0<A:=by rw[hn];positivity
 obtain⟨x₀,mO⟩:=h1 A hA
 obtain⟨b4,mL⟩:=h3 1 one_pos 2 one_lt_two
 obtain⟨C0,nO⟩:∃C0:Á,C0=32*(16/s+5)/s+2*A+106:=⟨_,rfl⟩
 have ev:∀ᶠ z:Á in ł,
   (hJ<=z/\2*((M:Á)+b4+4)<=z/\x₀<=z/\1<=z)/\
   4*A^2+1<=C z/\C0<=z^(s/8):=by
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
  ·filter_upwards[Û
    (max (max hJ (2*((M:Á)+b4+4))) (max x₀ 1))]with z hz
   simp only[max_le_iff]at hz
   exact⟨hz.1.1,hz.1.2,hz.2.1,hz.2.2⟩
  ·exact Real.tendsto_log_atTop.eventually_ge_atTop _
  ·exact(tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
 obtain⟨z,⟨kb,nY,ny,e3⟩,mJ,hW⟩:=ev.exists
 have a1:0<z:=by linarith
 have nP:(0:Á)<=M:=V M
 have nL:(0:Á)<=b4:=V b4
 have nM:(8:Á)<=z:=by linarith
 have nx:(b4:Á)<=z/2:=by linarith
 have nQ:(M:Á)<=z/2:=by linarith
 obtain⟨ℓ,hℓ⟩:∃ℓ:Á,ℓ=C z:=⟨_,rfl⟩
 obtain⟨W,e4⟩:∃W:Á,W=z^(s/8):=⟨_,rfl⟩
 obtain⟨Z',d2⟩:∃Z':Á,Z'=z^α:=⟨_,rfl⟩
 rw[←hℓ]at mJ
 rw[←e4]at hW
 have nv:0<=32*(16/s+5)/s:=by positivity
 have f5:100<=W:=by linarith
 have nB:2*A+106<=W:=by linarith
 have i2:32*(16/s+5)/s<=W:=by linarith
 have d1:1<=W:=by linarith
 have ey:1<=Z':=by rw[d2];exact Þ e3 n1.le
 have nT:Z'<=z:=by
  calc Z'<=z^(1:Á):=by rw[d2];exact Å e3 n2.le
   _=z:=Ï z
 have hQ:∀n:ℕ,W^n=z^(s/8*n):=fun n=>by
  rw[e4,←ô,←Ī a1.le]
 have mY:z=Z'*W^16:=by
  rw[hQ,d2,←i a1]
  conv_lhs=>rw[←Ï z]
  congr 1
  rw[hs];push_cast;ring
 have nt:z^((1+α)/2)=Z'*W^8:=by
  rw[hQ,d2,←i a1]
  congr 1
  rw[hs];push_cast;ring
 have mF:W=U (ℓ*(s/8)):=by rw[e4,hℓ];exact û a1 _
 have nN:0<=A^2:=sq_nonneg A
 have hℓ1:1<=ℓ:=by linarith
 have hℓ0:0<=ℓ:=by linarith
 have hℓW:ℓ<=8*W/s:=by
  have:=Real.log_le_rpow_div a1.le (show 0<s/8 by positivity)
  rw[←hℓ,←e4]at this
  calc ℓ<=W/(s/8):=this
   _=8*W/s:=by field_simp
 obtain⟨u,hC⟩:∃u:ℕ,u=⌊Z'*W^2⌋₊:=⟨_,rfl⟩
 obtain⟨N,ht⟩:∃N:ℕ,N=⌊Z'*W^4⌋₊:=⟨_,rfl⟩
 have hO:0<=Z'*W^2:=by positivity
 have mN:(u:Á)<=Z'*W^2:=by rw[hC];exact Ü hO
 have nH:Z'*W^2-1<u:=by
  have:=Ñ (Z'*W^2);rw[←hC]at this;linarith
 have nD:(N:Á)<=Z'*W^4:=by rw[ht];exact Ü (by positivity)
 have nC:Z'*W^4-1<N:=by
  have:=Ñ (Z'*W^4);rw[←ht]at this;linarith
 have nJ:W^2<=Z'*W^2:=le_mul_of_one_le_left (by positivity) ey
 have nR:W<=W^2:=le_self_pow₀ d1 (by norm_num)
 have nX:A+2<=(u:Á):=by linarith
 have mV:(2:Á)<=u:=by linarith
 have hT:2<=u:=by exact_mod_cast mV
 have i1:Z'*W^2<=2*(u:Á):=by linarith
 have nb:Z'*W^4=W^2*(Z'*W^2):=by ring
 have nA:100*W<=W^2:=by
  rw[sq];exact Â f5 (by linarith)
 have nq:W*u+u<=(N:Á)+1:=by
  have h1:W*u+u<=(W+1)*(Z'*W^2):=by
   have:W*u+u=(W+1)*u:=by ring
   rw[this];exact À mN (by linarith)
  have h2:(W+1)*(Z'*W^2)<=Z'*W^4:=by
   rw[nb];exact Â (by linarith) hO
  linarith
 have nw:100*(u:Á)<=W*u:=Â f5 (by linarith)
 have hH:u<N:=by
  have:(u:Á)<N:=by linarith
  exact_mod_cast this
 obtain⟨ew,hu⟩:∃ew:Ç ℕ,ew=(Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\
   z/2<q/\∀ℓ:ℕ,ℓ.Prime->ℓ∣q-1->(ℓ:Á)<=z^α):=⟨_,rfl⟩
 have hV:N<=ew.card:=by
  have h:=mP z kb
  rw[nt,←hu]at h
  have:(N:Á)<=ew.card:=by
   have:Z'*W^4<=Z'*W^8:=by
    have:W^4<=W^8:=pow_le_pow_right₀ d1 (by norm_num)
    exact À this (by linarith)
   linarith
  exact_mod_cast this
 obtain⟨Q,mE,f1⟩:=exists_subset_card_eq hV
 have a2:∀q∈Q,q.Prime/\z/2<q/\(q:Á)<=z/\q<=⌊z⌋₊/\
   ∀ℓ:ℕ,ℓ.Prime->ℓ∣q-1->(ℓ:Á)<=z^α:=by
  intro q hq
  have:=mE hq
  rw[hu]at this
  simp only[Ä,mem_Iic]at this
  exact⟨this.2.1,this.2.2.1,le_trans (Nat.cast_le.mpr this.1) (Ü a1.le),
   this.1,this.2.2.2⟩
 have b2:∀q∈Q,q.Prime:=fun q hq=>(a2 q hq).1
 obtain⟨L,b1⟩:∃L:ℕ,L=∏q∈Q,q:=⟨_,rfl⟩
 have h0:0<L:=by rw[b1];exact Ĭ (fun q hq=>(b2 q hq).pos)
 obtain⟨D,f2⟩:∃D:Ç ℕ,D=(Q.powersetCard u).image (fun S=>∏q∈S,q):=
  ⟨_,rfl⟩
 have hh:D.card=N.choose u:=by
  rw[f2,card_image_of_injOn,card_powersetCard,f1]
  intro S hS S' n9 h
  have na:=(mem_powersetCard.mp (Finset.mem_coe.mp hS)).1
  have mS:=(mem_powersetCard.mp (Finset.mem_coe.mp n9)).1
  have:=congrArg qs h
  simp only at this
  rwa[ļ (fun q hq=>b2 q (na hq)),
   ļ (fun q hq=>b2 q (mS hq))]at this
 have hr:∀d∈D,1<=d/\(d:Á)<=z^u/\z<=(d:Á):=by
  intro d hd
  rw[f2]at hd
  obtain⟨S,hS,rfl⟩:=mem_image.mp hd
  rw[qF]at hS
  refine⟨Ĭ (fun q hq=>(b2 q (hS.1 hq)).pos), ?_, ?_⟩
  ·push_cast
   calc∏q∈S,(q:Á)<=∏q∈S,z:=
        ŷ (fun q _=>by positivity) (fun q hq=>(a2 q (hS.1 hq)).2.2.1)
    _=z^u:=by rw[oo,hS.2]
  ·push_cast
   calc z<=z*(z/4):=le_mul_of_one_le_right a1.le (by linarith)
    _=(z/2)^2:=by ring
    _<=(z/2)^u:=pow_le_pow_right₀ (by linarith) hT
    _=∏q∈S,(z/2):=by rw[oo,hS.2]
    _<=∏q∈S,(q:Á):=
      ŷ (fun q _=>by positivity) (fun q hq=>(a2 q (hS.1 hq)).2.1.le)
 obtain⟨t,f3⟩:∃t:Á,t=z^((u:Á)/A):=⟨_,rfl⟩
 have mW:1<=(u:Á)/A:=by rw[le_div_iff₀ hA];linarith
 have nG:z<=t:=by
  calc z=z^(1:Á):=(Ï z).symm
   _<=t:=by rw[f3];exact Å e3 mW
 have np:t^A=z^u:=by
  rw[f3,←Ī a1.le,div_mul_cancel₀ _ hA.ne',ô]
 have nn:0<=t:=by linarith
 have hB:t=U (ℓ*((u:Á)/A)):=by
  rw[f3,hℓ];exact û a1 _
 have mZ:z^(u+2)<=U t:=by
  have hy:((u:Á)+2)*ℓ<=t:=by
   rw[hB];exact mg A ℓ u hA (by linarith) hT
  calc z^(u+2)=U (((u+2:ℕ):Á)*ℓ):=by
        rw[ĭ,hℓ,oT a1]
   _<=U t:=by
     apply Real.exp_le_exp.mpr
     push_cast;exact hy
 obtain⟨X,hv⟩:∃X:ℕ,X=⌈U t⌉₊:=⟨_,rfl⟩
 have h4:U t<=X:=by rw[hv];exact Ň _
 have nS:(X:Á)<U t+1:=by rw[hv];exact Ō (Ů t).le
 have nE:t+1<=U t:=qj t
 have b3:(0:Á)<X:=lt_of_lt_of_le (Ů t) h4
 have mG:1<=X:=by
  have:(1:Á)<=X:=by linarith
  exact_mod_cast this
 have hX:t<=C X:=by
  rw[Real.le_log_iff_exp_le b3];exact h4
 have hY:C X<=2*t:=by
  rw[pv b3]
  have:U (2*t)=U t*U t:=by rw[←Ż];ring_nf
  rw[this]
  have h2:2<=U t:=by linarith
  have:2*U t<=U t*U t:=
   Â h2 (Ů t).le
  linarith
 have n0:z^(u+2)<=X:=le_trans mZ h4
 have ka:x₀<=X:=by linarith
 have hN:0<C X:=by linarith
 have hl:0<z/2-1:=by linarith
 have mK:∀q∈Q,z/2-1<=(q.totient:Á):=by
  intro q hq
  have hq:=a2 q hq
  rw[p8 hq.1]
  have:((q-1:ℕ):Á)=q-1:=by
   rw[Ś hq.1.one_le];simp
  rw[this];linarith[hq.2.1]
 have mM:∑q∈Q,1/(q.totient:Á)<=1/48:=by
  calc∑q∈Q,1/(q.totient:Á)<=∑q∈Q,1/(z/2-1):=
       H (fun q hq=>one_div_le_one_div_of_le hl (mK q hq))
   _=N/(z/2-1):=by rw[ê,f1,nsmul_eq_mul];ring
   _<=1/48:=by
     rw[div_le_div_iff₀ hl (by norm_num)]
     have mT:100<=W^12:=le_trans f5 (le_self_pow₀ d1 (by norm_num))
     have nK:1<=Z'*W^4:=
      one_le_mul_of_one_le_of_one_le ey (one_le_pow₀ d1)
     have nI:(Z'*W^4)*100<=z:=by
      rw[show z=(Z'*W^4)*W^12 by rw[mY];ring]
      exact À mT (by linarith)
     linarith
 have hK:∀d∈D,(X:Á)/(8*C X)<=
   (((Icc 1 X).filter (fun k=>R k L/\(d*k+1).Prime)).card:Á):=by
  intro d hd
  obtain⟨nd,ng,-⟩:=hr d hd
  rw[b1]
  exact l9 A x₀ z t b4 d X u Q b2 mO mL hA nd e3 ng n0 ka nn np hX
   hN (fun q hq=>⟨(a2 q hq).2.2.1,by linarith[(a2 q hq).2.1]⟩) mM
 obtain⟨k,mH,D',h6,hF,hk⟩:=ma D X mG
  (fun d k=>R k L/\(d*k+1).Prime)
  ((X:Á)/(8*C X)) (fun d hd=>by convert hK d hd)
 have hR:1<=k:=(mem_Icc.mp mH).1
 have l1:(0:Á)<D.card:=by
  rw[hh];exact_mod_cast Nat.choose_pos hH.le
 have i3:0<D'.card:=by
  have h8:(0:Á)<(D.card:Á)*((X:Á)/(8*C X))/X:=
   div_pos (mul_pos l1 (div_pos b3 (by linarith))) b3
  have:(0:Á)<D'.card:=lt_of_lt_of_le h8 hk
  exact_mod_cast this
 obtain⟨d0,nc⟩:=Finset.card_pos.mp i3
 have h5:R k L:=(hF d0 nc).1
 refine⟨k,L, ?_,h5,D'.image (fun d=>d*k+1), ?_, ?_⟩
 ·
  have mR:Q.Nonempty:=Finset.card_pos.mp (by omega)
  obtain⟨q,hq⟩:=mR
  have nV:q<=L:=by rw[b1];exact å (by rw[←b1];exact h0) (Ą _ hq)
  have:(M:Á)<q:=by linarith[(a2 q hq).2.1]
  have:M<q:=by exact_mod_cast this
  omega
 ·rw[b1]at h5⊢
  refine lZ Q b2 u (by omega) k hR h5 D' ?_ ?_ ?_
  ·rw[←f2];exact h6
  ·intro d hd q hq
   have h1:=(hr d (h6 hd)).2.2
   have h2:=(a2 q hq).2.2.1
   exact_mod_cast le_trans h2 h1
  ·intro d hd
   exact(hF d hd).2
 ·
  have ih:(D'.image (fun d=>d*k+1)).card=D'.card:=by
   apply card_image_of_injective
   intro a b hab
   simp only at hab
   exact Nat.eq_of_mul_eq_mul_right hR (by omega)
  rw[ih]
  obtain⟨w,f4⟩:∃w:ℕ,w=⌊Z'⌋₊:=⟨_,rfl⟩
  obtain⟨Kk,hM⟩:∃Kk:ℕ,Kk=f 2 ⌊z⌋₊:=⟨_,rfl⟩
  have hU:1<=w:=by rw[f4];exact ś (by simpa using ey)
  have l2:r (ZMod L)ˣ∣(w.factorial)^Kk:=by
   rw[b1]
   apply gR b2
   intro q hq
   obtain⟨nj,-,-,nW,nm⟩:=a2 q hq
   rw[hM]
   apply kj (by have:=nj.two_le;omega) (by omega)
   intro ℓ' hℓ' nf
   rw[f4]
   exact ś (by rw[d2];exact nm ℓ' hℓ' nf)
  have mz:C L<=N*ℓ:=by
   have:(L:Á)<=z^N:=by
    rw[b1];push_cast
    calc∏q∈Q,(q:Á)<=∏q∈Q,z:=
         ŷ (fun q _=>by positivity) (fun q hq=>(a2 q hq).2.2.1)
     _=z^N:=by rw[oo,f1]
   calc C L<=C (z^N):=Í (by exact_mod_cast h0) this
    _=N*ℓ:=by rw[Ē,hℓ]
  have mU:=lk L h0 _ l2 (pow_pos (p7 w) _) (N*ℓ) mz
  refine le_trans mU ?_
  refine le_trans ?_ hk
  have hE:=jH w Kk hU
  have mQ:(Kk:Á)<=2*ℓ:=by
   have nh:⌊z⌋₊≠0:=by
    have:1<=⌊z⌋₊:=ś (by simpa using e3)
    omega
   have n3:((2:ℕ):Á)^Kk<=z:=by
    have:=Ÿ 2 nh
    rw[←hM]at this
    calc((2:ℕ):Á)^Kk=((2^Kk:ℕ):Á):=by push_cast;ring
     _<=(⌊z⌋₊:Á):=by exact_mod_cast this
     _<=z:=Ü a1.le
   have:=Í (by positivity) n3
   rw[Ē,←hℓ]at this
   have nU:=nZ
   push_cast at this
   have n5:(0:Á)<=Kk:=V Kk
   have:(Kk:Á)*(1/2)<=Kk*C 2:=
    À (by linarith) n5
   linarith
  have nr:(w:Á)<=Z':=by rw[f4];exact Ü (by positivity)
  have mX:(1:Á)<=w:=by exact_mod_cast hU
  have mI:C w<=ℓ:=by rw[hℓ];exact Í (by positivity) (by linarith)
  have k2:0<=C w:=â mX
  have n4:(((w.factorial)^Kk:ℕ):Á)<=U (2*Z'*ℓ^2):=by
   refine le_trans hE (Real.exp_le_exp.mpr ?_)
   calc(Kk:Á)*(w*C w)<=(2*ℓ)*(Z'*ℓ):=by
        apply mul_le_mul mQ (mul_le_mul nr mI k2 (by positivity))
          (by positivity) (by positivity)
    _=2*Z'*ℓ^2:=by ring
  have n6:1+(N:Á)*ℓ<=U (2*ℓ):=by
   have e:U (2*ℓ)=z^2:=by
    rw[show 2*ℓ=((2:ℕ):Á)*ℓ by norm_num,ĭ,hℓ,oT a1]
   rw[e]
   have n7:(N:Á)<=z:=by
    have:W^4<=W^16:=pow_le_pow_right₀ d1 (by norm_num)
    have:Z'*W^4<=Z'*W^16:=À this (by linarith)
    linarith
   have ni:ℓ<=z-1:=by rw[hℓ];exact ā a1
   have hm:(N:Á)*ℓ<=z*(z-1):=mul_le_mul n7 ni hℓ0 a1.le
   have e2:z^2=1+z*(z-1)+(z-1):=by ring
   linarith
  have n8:C X<=2*U (ℓ*((u:Á)/A)):=by rw[←hB];exact hY
  have hZ:U ((u:Á)*(ℓ*(s/8)))<=(N.choose u:Á):=by
   have:U ((u:Á)*(ℓ*(s/8)))=W^u:=by
    rw[mF,←ĭ]
   rw[this]
   exact kX W u N (by omega) hH.le (by linarith) nq
  have nF:=kO s A W Z' ℓ (C X) (((w.factorial)^Kk:ℕ):Á) u N nk
   hn i2 d1 ey hℓ1 hℓW i1 (by positivity) n4 n6 (by positivity) n8 hN.le
   hZ
  rw[hh]
  rw[le_div_iff₀ b3]
  have e:(N.choose u:Á)*((X:Á)/(8*C X))=
    ((N.choose u:Á)/(8*C X))*X:=by ring
  rw[e]
  apply Â _ b3.le
  rw[le_div_iff₀ (by positivity)]
  linarith
end OMA.bF
end
section
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def ba (k n:ℕ):ℕ:=(t^k) n
theorem dn (k n:ℕ):
  ba (k+1) n=∑d∈n.divisors,ba k d:=by
 simp only[ba,pow_succ,p5]
theorem iy (f:ℕ->Á) (hf:∀n,0<=f n) (Q:ℕ):
  (∑q∈B 1 Q,(∑d∈q.divisors,f d)/(q:Á))<=
   (∑d∈B 1 Q,f d/(d:Á))*(harmonic Q:Á):=by
 classical
 let s:=(B 1 Q).sigma fun q=>q.divisors
 let t:=(B 1 Q)×ˢ (B 1 Q)
 let e:(a:ℕ)×ℕ->ℕ×ℕ:=fun x=>(x.2,x.1/x.2)
 have d1:∀x∈s,e x∈t:=by
  rintro⟨q,d⟩ hx
  obtain⟨hq,hd⟩:=Finset.mem_sigma.mp hx
  obtain⟨b2,b3⟩:=Finset.mem_Icc.mp hq
  obtain⟨a1,ey⟩:=Nat.mem_divisors.mp hd
  have b1:0<d:=č a1 b2
  have a2:d<=q:=å b2 a1
  have b4:0<q/d:=qH a2 b1
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨b1,a2.trans b3⟩,
   Finset.mem_Icc.mpr ⟨b4,(Ļ q d).trans b3⟩⟩
 have d0:oI e s:=by
  rintro⟨q,d⟩ hx ⟨q',d'⟩ hy he
  obtain⟨hq,hd⟩:=Finset.mem_sigma.mp hx
  obtain⟨ew,e3⟩:=Finset.mem_sigma.mp hy
  have e4:d=d':=congrArg rR he
  have heq:q/d=q'/d':=congrArg rS he
  have a1:d∣q:=(Nat.mem_divisors.mp hd).1
  have d2:d'∣q':=(Nat.mem_divisors.mp e3).1
  have f1:q=q':=by
   rw[←Ŕ a1,←Ŕ d2,heq,e4]
  subst d'
  subst q'
  rfl
 have hsum:(∑q∈B 1 Q,(∑d∈q.divisors,f d)/(q:Á))=
   ∑x∈s,f (e x).1/(e x).1/(e x).2:=by
  dsimp only[s]
  rw[be]
  apply Ã rfl
  intro q hq
  rw[oa]
  apply Ã rfl
  intro d hd
  have a1:=(Nat.mem_divisors.mp hd).1
  dsimp only[e]
  rw[div_div,←ż,pC a1]
 rw[hsum]
 calc
  _=∑x∈s.image e,f x.1/(x.1:Á)/(x.2:Á):=by
   rw[ü d0]
  _<=∑x∈t,f x.1/(x.1:Á)/(x.2:Á):=
   v (Finset.image_subset_iff.mpr d1)
    (fun x _ _=>div_nonneg (div_nonneg (hf _) (V _)) (V _))
  _=_:=by
   simp only[t,Ž,div_eq_mul_inv,z,Z,
    harmonic_eq_sum_Icc,oU,oV,Ũ]
   rw[î]
theorem fc (k Q:ℕ):
  (∑q∈B 1 Q,(ba k q:Á)/(q:Á))<=
   (harmonic Q:Á)^k:=by
 induction k with
 | zero=>
  by_cases hQ:Q=0
  ·subst Q;simp
  ·have a1:1<=Q:=Nat.one_le_iff_ne_zero.mpr hQ
   simp[ba,qR,ite_div,a1]
 | succ k ih=>
  have h:=iy (fun n=>(ba k n:Á))
   (fun n=>V _) Q
  simp only[dn,rz]at⊢
  apply h.trans
  rw[pow_succ]
  exact Â ih (by
   simp only[harmonic_eq_sum_Icc,oU,oV,Ũ]
   exact Ô fun _ _=>inv_nonneg.mpr (V _))
noncomputable def cD (f:ℕ->Á) (L U q c:ℕ):Á:=
 ∑n∈(P L U).filter (fun n=>n%q=c),f n
noncomputable def aN (f:ℕ->Á) (Y q c:ℕ):Á:=
 cD f 0 Y q c
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def an (x:Á) (q:ℕ):NNReal:=
 (M q).sup fun c=>if R c q then
  su (|aN D ⌊x⌋₊ q c-x/q.totient|)
   (abs_nonneg _)else 0
theorem jn (X:ℕ) {q c:ℕ} (hc:c<q) (a1:R c q):
  |aN D X q c-(X:Á)/q.totient| <=
   (an X q:Á):=by
 have h:=rh (f:=fun c=>if R c q then
  su (|aN D ⌊(X:Á)⌋₊ q c-
   (X:Á)/q.totient|) (abs_nonneg _)else 0) (Finset.mem_range.mpr hc)
 have hr:=NNReal.coe_le_coe.mpr h
 simpa only[if_pos a1,NNReal.coe_mk,Ā,an]using hr
def dR:Prop:=
 ∀A:Á,0<A->∃b:Á,0<b/\∃M:Á,0<M/\∃x₀:Á,1<x₀/\
  ∀x:Á,x₀<=x->
   (∑q∈B 1 ⌊x^(1/2:Á)*(C x)^(-b)⌋₊,
    (an x q:Á))<=M*x*(C x)^(-A)
theorem dD {Q X:ℕ} (a1:Q<=X) (hL:1<=C (X:Á)):
  (harmonic Q:Á)<=2*C (X:Á):=by
 have a2:(harmonic Q:Á)<=(harmonic X:Á):=by
  simp only[harmonic,oU,oV,Ũ]
  exact v (Finset.range_mono a1) (by intros;positivity)
 have hh:=harmonic_le_one_add_log X
 linarith
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def aU (x:Á) {q:ℕ} (χ:O Y q):Y:=
 ∑n∈P 0 ⌊x⌋₊,χ (n:ZMod q)*(D n:Y)
noncomputable def ag (x:Á) {q:ℕ} (χ:O Y q):Y:=
 aU x χ-if χ=1 then(x:Y)else 0
theorem fX (x:Á) {q c:ℕ} (hq:0<q)
  (hc:c<q) (a1:R c q):
  ∑χ:O Y q,χ (c:ZMod q)⁻¹*aU x χ=
   (q.totient:Y)*(aN D ⌊x⌋₊ q c:Y):=by
 classical
 have:NeZero q:=⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):=(í c q).mpr a1
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q)↔n%q=c:=by
  rw[ZMod.natCast_eq_natCast_iff',Į hc]
  exact eq_comm
 unfold aU
 simp_rw[Z,←mul_assoc]
 rw[î]
 simp_rw[←z,ĳ Y hu,he]
 simp only[aN,cD,pU,Ì,Z]
 apply Ã rfl
 intro n _
 split_ifs<;>simp
theorem g9 (x:Á) {q c:ℕ} (hq:0<q)
  (hc:c<q) (a1:R c q):
  ∑χ:O Y q,χ (c:ZMod q)⁻¹*ag x χ=
   (q.totient:Y)*((aN D ⌊x⌋₊ q c-x/q.totient:Á):Y):=by
 classical
 have:NeZero q:=⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):=(í c q).mpr a1
 have a2:IsUnit (c:ZMod q)⁻¹:=by
  obtain⟨u,hu⟩:=hu
  rw[←hu,p9]
  exact(u⁻¹).isUnit
 have ht:(q.totient:Y)≠0:=by exact_mod_cast ne_of_gt (Nat.totient_pos.mpr hq)
 simp only[ag,mul_sub,ý]
 rw[fX x hq hc a1]
 simp only[mul_ite,mul_zero,pD,Ő,↓reduceIte,sf a2,one_mul]
 push_cast
 field_simp
theorem cL (x:Á) {q c:ℕ} (hq:0<q)
  (hc:c<q) (a1:R c q):
  |aN D ⌊x⌋₊ q c-x/q.totient|<=
   (∑χ:O Y q,‖ag x χ‖)/(q.totient:Á):=by
 have a2:(0:Á)<q.totient:=by exact_mod_cast Nat.totient_pos.mpr hq
 apply(le_div_iff₀ a2).mpr
 have hh:=g9 x hq hc a1
 calc
  _=‖(q.totient:Y)*((aN D ⌊x⌋₊ q c-x/q.totient:Á):Y)‖ :=by
   rw[norm_mul,pc,m,Q,mul_comm]
  _=‖∑χ:O Y q,χ (c:ZMod q)⁻¹*ag x χ‖ :=congrArg norm hh.symm
  _<=∑χ:O Y q,‖χ (c:ZMod q)⁻¹*ag x χ‖ :=norm_sum_le _ _
  _<=_:=by
   apply H
   intro χ _
   rw[norm_mul]
   exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
noncomputable def bs (x:Á) (q:ℕ):Á:=
 (∑χ:O Y q,‖ag x χ‖)/(q.totient:Á)
theorem ik (x:Á) (q:ℕ):0<=bs x q:=by
 unfold bs
 positivity
theorem fm (x:Á) {q:ℕ} (hq:0<q):
  (an x q:Á)<=bs x q:=by
 change(an x q:Á)<=(⟨bs x q,ik x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply rl
 intro c hc
 split_ifs with a1
 ·exact NNReal.coe_le_coe.mp (cL x hq (Finset.mem_range.mp hc) a1)
 ·exact bot_le
theorem gz (X:ℕ) {q:ℕ} (hq:0<q):
  (∑n∈(P 0 X).filter (fun n=>¬R n q),
   D n)<=(f 2 X:Á)*C q:=by
 classical
 let S:=(P 0 X).filter (fun n=>¬R n q/\D n≠0)
 have he:(∑n∈(P 0 X).filter (fun n=>¬R n q),
   D n)=∑n∈S,D n:=by
  simp only[S,Ì]
  apply Ã rfl
  intro n _
  by_cases b1:R n q<;>by_cases hn:D n=0<;>simp[b1,hn]
 rw[he]
 have b2:S⊆(q^(f 2 X)).divisors:=by
  intro n hn
  obtain⟨d0,d1,d2⟩:=Finset.mem_filter.mp hn
  obtain⟨p,k,hp,_hk,a1⟩:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp d2
  have a2:p.Prime:=Nat.prime_iff.mpr hp
  have b3:p∣q:=by
   by_contra hd
   have hc:=(a2.coprime_iff_not_dvd).mpr hd
   exact d1 (a1▸hc.pow_left k)
  have b4:k<=f 2 X:=by
   apply o8 (by norm_num:1<2)
   calc
    2^k<=p^k:=Ŷ a2.two_le k
    _=n:=a1
    _<=X:=(Finset.mem_Ioc.mp d0).2
  apply Nat.mem_divisors.mpr
  refine⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
  rw[←a1]
  exact(pow_dvd_pow_of_dvd b3 k).trans (pow_dvd_pow q b4)
 calc
  _<=∑n∈(q^(f 2 X)).divisors,D n:=
   v b2 (fun _ _ _=>É)
  _=C ((q^(f 2 X):ℕ):Á):=Ğ
  _=_:=by rw[oW,Ē]
theorem gj {q:ℕ} (hq:0<q) (χ:O Y q):
  χ.primitiveCharacter=1↔χ=1:=by
 have:NeZero q:=⟨ne_of_gt hq⟩
 constructor
 ·intro h
  rw[←ĥ χ,h,pV]
 ·rintro rfl
  exact oZ
theorem eU (x:Á) {q:ℕ} (hq:0<q)
  (χ:O Y q):
  ‖aU x χ-aU x χ.primitiveCharacter‖<=
   (f 2 ⌊x⌋₊:Á)*C q:=by
 have a1 (n:ℕ) (hn:R n q):
   χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):=by
  simpa only[į]using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬R n q):χ (n:ZMod q)=0:=
  χ.map_nonunit (fun h=>hn ((í n q).mp h))
 calc
  _=‖∑n∈P 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
    (D n:Y)‖ :=by
   congr 1
   simp only[aU,sub_mul,ý]
  _<=∑n∈P 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
    (D n:Y)‖ :=norm_sum_le _ _
  _<=∑n∈(P 0 ⌊x⌋₊).filter (fun n=>¬R n q),D n:=by
   rw[Ì]
   apply H
   intro n _
   by_cases hn:R n q
   ·simp[hn,a1 n hn]
   ·simp only[if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,m,Q,
     abs_of_nonneg É]
    exact mul_le_of_le_one_left É
     (χ.primitiveCharacter.norm_le_one _)
  _<=_:=gz _ hq
theorem eX (x:Á) {q:ℕ} (hq:0<q)
  (χ:O Y q):
  ‖ag x χ-ag x χ.primitiveCharacter‖<=
   (f 2 ⌊x⌋₊:Á)*C q:=by
 have he:ag x χ-ag x χ.primitiveCharacter=
   aU x χ-aU x χ.primitiveCharacter:=by
  simp only[ag,gj hq χ]
  ring
 rw[he]
 exact eU x hq χ
theorem fH (x:Á) {q:ℕ} (hq:0<q)
  (χ:O Y q):
  ‖ag x χ‖<=‖ag x χ.primitiveCharacter‖+
   (f 2 ⌊x⌋₊:Á)*C q:=by
 have hn:=norm_add_le (ag x χ.primitiveCharacter)
  (ag x χ-ag x χ.primitiveCharacter)
 rw[add_sub_cancel]at hn
 exact hn.trans (add_le_add_right (eX x hq χ) _)
theorem cH (x:Á) {q:ℕ} (hq:0<q):
  bs x q<=
   (∑χ:O Y q,‖ag x χ.primitiveCharacter‖)/(q.totient:Á)+
   (f 2 ⌊x⌋₊:Á)*C q:=by
 have:NeZero q:=⟨ne_of_gt hq⟩
 have a1:(0:Á)<q.totient:=by exact_mod_cast Nat.totient_pos.mpr hq
 have a2:n (O Y q)=q.totient:=by
  simpa only[é]using
   á Y q
 unfold bs
 calc
  _<=(∑χ:O Y q,(‖ag x χ.primitiveCharacter‖+
    (f 2 ⌊x⌋₊:Á)*C q))/(q.totient:Á):=
   È (H (fun χ _=>fH x hq χ)) a1.le
  _=_:=by
   rw[Ê,ê,qt,a2,nsmul_eq_mul,add_div]
   congr 1
   exact mul_div_cancel_left₀ _ a1.ne'
noncomputable def ai (x:Á) (d:ℕ):Á:=
 ∑χ∈(y:Ç (O Y d)).filter ß,
  ‖ag x χ‖
theorem df (x:Á) (d:ℕ):0<=ai x d:=by
 unfold ai
 positivity
theorem dq (x:Á) {q:ℕ} (hq:0<q):
  (∑χ:O Y q,‖ag x χ.primitiveCharacter‖)<=
   ∑d∈q.divisors,ai x d:=by
 classical
 let i:O Y q->Sigma (O Y):=
  fun χ=>⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (O Y)->O Y q:=
  fun p=>if h:p.1∣q then qu h p.2 else 1
 have a1 (χ:O Y q):lift (i χ)=χ:=by
  dsimp [lift,i]
  rw[dif_pos χ.conductor_dvd_level,ĥ]
 have hi:ob i:=by
  intro χ ψ h
  simpa only[a1]using congrArg lift h
 let S:=q.divisors.sigma (fun d=>
  (y:Ç (O Y d)).filter ß)
 have a2:Finset.univ.image i⊆S:=by
  intro p hp
  obtain⟨χ,_,rfl⟩:=Finset.mem_image.mp hp
  exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
   Finset.mem_filter.mpr ⟨Ő _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
  _=∑p∈Finset.univ.image i,‖ag x p.2‖ :=by
   rw[ü (fun _ _ _ _ h=>hi h)]
  _<=∑p∈S,‖ag x p.2‖ :=
   v a2 (fun _ _ _=>norm_nonneg _)
  _=_:=by rw[be];rfl
theorem f8 (x:Á) {q:ℕ} (hq:0<q):
  (an x q:Á)<=(∑d∈q.divisors,ai x d)/(q.totient:Á)+
   (f 2 ⌊x⌋₊:Á)*C q:=by
 apply(fm x hq).trans
 apply(cH x hq).trans
 exact add_le_add_left (È (dq x hq) (V _)) _
theorem fG (q:ℕ):q<=q.divisors.card*q.totient:=by
 calc
  q=∑d∈q.divisors,d.totient:=(qS q).symm
  _<=∑_d∈q.divisors,q.totient:=by
   apply H
   intro d hd
   exact å (Nat.totient_pos.mpr (ï (Nat.mem_divisors.mp hd).2))
    (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
  _=_:=by simp
theorem iT (q:ℕ):ba 2 q=q.divisors.card:=by
 rw[show 2=1+1 from rfl,dn]
 calc
  _=∑_d∈q.divisors,1:=by
   apply Ã rfl
   intro d hd
   simp[ba,Ş
    (č (Nat.mem_divisors.mp hd).1 (ï (Nat.mem_divisors.mp hd).2)).ne']
  _=_:=by simp
theorem dj (Q:ℕ):
  (∑q∈B 1 Q,(1:Á)/(q.totient:Á))<=(harmonic Q:Á)^2:=by
 apply le_trans (H (g:=fun q=>(ba 2 q:Á)/(q:Á)) ?_)
  (fc 2 Q)
 intro q hq
 have a1:(0:Á)<q:=by exact_mod_cast(Finset.mem_Icc.mp hq).1
 have hp:(0:Á)<q.totient:=by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1
 rw[iT,div_le_div_iff₀ hp a1,one_mul]
 exact_mod_cast fG q
theorem fy (f:ℕ->Á) (hf:∀n,0<=f n) (Q:ℕ):
  (∑q∈B 1 Q,(∑d∈q.divisors,f d)/(q.totient:Á))<=
   (∑d∈B 1 Q,f d/(d.totient:Á))*(harmonic Q:Á)^2:=by
 classical
 let s:=(B 1 Q).sigma fun q=>q.divisors
 let t:=(B 1 Q)×ˢ (B 1 Q)
 let e:(a:ℕ)×ℕ->ℕ×ℕ:=fun x=>(x.2,x.1/x.2)
 have d2:∀x∈s,e x∈t:=by
  rintro⟨q,d⟩ hx
  obtain⟨hq,hd⟩:=Finset.mem_sigma.mp hx
  obtain⟨b3,b4⟩:=Finset.mem_Icc.mp hq
  obtain⟨a1,b1⟩:=Nat.mem_divisors.mp hd
  have a2:0<d:=č a1 b3
  have b2:d<=q:=å b3 a1
  have d0:0<q/d:=qH b2 a2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a2,b2.trans b4⟩,
   Finset.mem_Icc.mpr ⟨d0,(Ļ q d).trans b4⟩⟩
 have d1:oI e s:=by
  rintro⟨q,d⟩ hx ⟨q',d'⟩ hy he
  obtain⟨hq,hd⟩:=Finset.mem_sigma.mp hx
  obtain⟨f1,e4⟩:=Finset.mem_sigma.mp hy
  have ew:d=d':=congrArg rR he
  have heq:q/d=q'/d':=congrArg rS he
  have a1:d∣q:=(Nat.mem_divisors.mp hd).1
  have e3:d'∣q':=(Nat.mem_divisors.mp e4).1
  have f2:q=q':=by
   rw[←Ŕ a1,←Ŕ e3,heq,ew]
  subst d'
  subst q'
  rfl
 have hsum:(∑q∈B 1 Q,(∑d∈q.divisors,f d)/(q.totient:Á))<=
   ∑x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:=by
  dsimp only[s]
  rw[be]
  apply H
  intro q hq
  rw[oa]
  apply H
  intro d hd
  have a1:=(Nat.mem_divisors.mp hd).1
  have b1:0<q:=(Finset.mem_Icc.mp hq).1
  have a2:0<d:=č a1 b1
  have ey:0<q/d:=qH (å b1 a1) a2
  have ht:(d.totient:Á)*(q/d).totient<=q.totient:=by
   have hh:=ŝ d (q/d)
   rw[pC a1]at hh
   exact_mod_cast hh
  dsimp only[e]
  rw[div_div]
  exact div_le_div_of_nonneg_left (hf d) (mul_pos
   (by exact_mod_cast Nat.totient_pos.mpr a2) (by exact_mod_cast Nat.totient_pos.mpr ey)) ht
 apply hsum.trans
 calc
  _=∑x∈s.image e,f x.1/(x.1.totient:Á)/(x.2.totient:Á):=by
   rw[ü d1]
  _<=∑x∈t,f x.1/(x.1.totient:Á)/(x.2.totient:Á):=
   v (Finset.image_subset_iff.mpr d2)
    (fun x _ _=>div_nonneg (div_nonneg (hf _) (V _)) (V _))
  _=(∑d∈B 1 Q,f d/(d.totient:Á))*(∑k∈B 1 Q,(1:Á)/k.totient):=by
   simp only[t,Ž,div_eq_mul_inv,one_mul,z,Z]
   rw[î]
  _<=_:=À (dj Q)
   (Ô (fun _ _=>div_nonneg (hf _) (V _)))
theorem eV (x:Á) (Q:ℕ):
  (∑q∈B 1 Q,(an x q:Á))<=
   (∑d∈B 1 Q,ai x d/(d.totient:Á))*(harmonic Q:Á)^2+
   (Q:Á)*(f 2 ⌊x⌋₊:Á)*C Q:=by
 calc
  _<=∑q∈B 1 Q,((∑d∈q.divisors,ai x d)/(q.totient:Á)+
    (f 2 ⌊x⌋₊:Á)*C q):=
   H (fun q hq=>f8 x (Finset.mem_Icc.mp hq).1)
  _=(∑q∈B 1 Q,(∑d∈q.divisors,ai x d)/(q.totient:Á))+
    ∑q∈B 1 Q,(f 2 ⌊x⌋₊:Á)*C q:=Ê
  _<=_:=by
   apply add_le_add (fy _ (df x) Q)
   calc
    _<=∑_q∈B 1 Q,(f 2 ⌊x⌋₊:Á)*C Q:=by
     apply H
     intro q hq
     exact À (Í
      (by exact_mod_cast(Finset.mem_Icc.mp hq).1) (by exact_mod_cast(Finset.mem_Icc.mp hq).2))
      (V _)
    _=_:=by simp[mul_assoc]
noncomputable def a3 (T:ℕ) (f:ArithmeticFunction Á):ArithmeticFunction Á:=
 ⟨fun n=>if n<=T then f n else 0,by simp⟩
@[simp]theorem bo (T n:ℕ) (f:ArithmeticFunction ℝ):
  a3 T f n=if n<=T then f n else 0:=rfl
theorem kv (U V:ℕ):
  D=
   a3 U D+
   a3 V (A:ArithmeticFunction Á)*Ķ-
   a3 V (A:ArithmeticFunction Á)*
    a3 U D*(t:ArithmeticFunction Á)+
   ((A:ArithmeticFunction Á)-a3 V A)*
    (D-a3 U D)*
    (t:ArithmeticFunction Á):=by
 rw[←ů]
 have a1:(A:ArithmeticFunction Á)*t=1:=
  oR
 linear_combination
  (a3 U D-D)*a1
noncomputable def ak (U:ℕ):ArithmeticFunction Á:=
 (D-a3 U D)*
  (t:ArithmeticFunction Á)
theorem cf (U n:ℕ):
  ak U n=
   ∑d∈n.divisors,if U<d then D d else 0:=by
 rw[ak,pw]
 apply Ã rfl
 intro d _
 change D d-(if d<=U then D d else 0)=_
 by_cases hd:d<=U
 ·simp[hd,not_lt_of_ge hd]
 ·simp[hd,lt_of_not_ge hd]
theorem fS (U n:ℕ):
  0<=ak U n:=by
 rw[cf]
 exact Ô (fun _ _=>by split_ifs<;>positivity)
theorem fR (U n:ℕ):
  ak U n<=C n:=by
 rw[cf,←Ğ]
 apply H
 intro d _
 split_ifs
 ·rfl
 ·exact É
theorem fp {U n:ℕ} (hn:n<=U):
  ak U n=0:=by
 rw[cf]
 apply ĝ
 intro d hd
 have a1:=å (ï (Nat.mem_divisors.mp hd).2)
  (Nat.mem_divisors.mp hd).1
 exact if_neg (by omega)
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem gs {ι:Type*} (s:Ç ι) (a:ι->Á)
  (w:ι->ι->Á) (hw:∀i∈s,∀j∈s,0<=w i j)
  (hs:∀i∈s,∀j∈s,w i j=w j i):
  (∑i∈s,∑j∈s,a i*a j*w i j)<=∑i∈s,a i^2*(∑j∈s,w i j):=by
 have hh:(∑i∈s,∑j∈s,a i*a j*w i j)<=
   ∑i∈s,∑j∈s,(a i^2*w i j+a j^2*w i j)/2:=by
  apply H
  intro i hi
  apply H
  intro j hj
  have h:=mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
  nlinarith
 have a1:(∑i∈s,∑j∈s,a j^2*w i j)=(∑i∈s,∑j∈s,a i^2*w i j):=by
  rw[î]
  apply Ã rfl
  intro i hi
  apply Ã rfl
  intro j hj
  rw[hs j hj i hi]
 calc
  _<=_:=hh
  _=_:=by
   simp_rw[←oa,Ê]
   rw[a1]
   simp only[Z]
   ring
theorem dr {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace Y E]
  (s:Ç ι) (v:ι->E) (c:ι->Y):
  ‖∑i∈s,c i•v i‖^2<=∑i∈s,‖c i‖^2*(∑j∈s,‖inner Y (v i) (v j)‖):=by
 calc
  _=∑i∈s,∑j∈s,(conj (c i)*(c j*inner Y (v i) (v j))).re:=by
   rw[px (𝕜:=Y)]
   simp only[sum_inner,inner_sum,inner_smul_left,inner_smul_right,Z,map_sum]
   rw[î]
   apply Ã rfl
   intro i _
   apply Ã rfl
   intro j _
   change(c j*(conj (c i)*inner Y (v i) (v j))).re=_
   congr 1
   ring
  _<=∑i∈s,∑j∈s,‖c i‖*‖c j‖*‖inner Y (v i) (v j)‖ :=by
   apply H
   intro i _
   apply H
   intro j _
   simpa only[norm_mul,qa,mul_assoc]using
    Ò (conj (c i)*(c j*inner Y (v i) (v j)))
  _<=_:=gs s (fun i=>‖c i‖)
   (fun i j=>‖inner Y (v i) (v j)‖) (fun _ _ _ _=>norm_nonneg _)
   (fun i _ j _=>by rw[←inner_conj_symm,qa])
theorem kq {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace Y E]
  (s:Ç ι) (v:ι->E) {B:Á} (hB:0<=B)
  (b1:∀i∈s,(∑j∈s,‖inner Y (v i) (v j)‖)<=B) (x:E):
  (∑i∈s,‖inner Y (v i) x‖^2)<=B*‖x‖^2:=by
 let c:ι->Y:=fun i=>inner Y (v i) x
 let y:E:=∑i∈s,c i•v i
 let A:Á:=∑i∈s,‖c i‖^2
 have hA:0<=A:=Ô (fun _ _=>sq_nonneg _)
 have hy:‖y‖^2<=B*A:=by
  apply(dr s v c).trans
  calc
   _<=∑i∈s,‖c i‖^2*B:=H
    (fun i hi=>À (b1 i hi) (sq_nonneg _))
   _=B*A:=by rw[←z,mul_comm]
 have b3:inner Y x y=(A:Y):=by
  simp only[y,inner_sum,inner_smul_right,A,pU]
  apply Ã rfl
  intro i _
  change inner Y (v i) x*inner Y x (v i)=_
  rw[←inner_conj_symm x (v i)]
  simpa only[ot,c]using qv (inner Y (v i) x)
 have hn:=norm_inner_le_norm (𝕜:=Y) x y
 rw[b3,m,Q,abs_of_nonneg hA]at hn
 have b2:A^2<=‖x‖^2*‖y‖^2:=by
  nlinarith[norm_nonneg x,norm_nonneg y]
 have a2:=À hy (sq_nonneg ‖x‖)
 change A<=B*‖x‖^2
 by_cases a1:A=0
 ·rw[a1]
  exact mul_nonneg hB (sq_nonneg _)
 ·apply le_of_mul_le_mul_right (a:=A) ?_ (lt_of_le_of_ne hA (sK a1))
  calc
   A*A=A^2:=by ring
   _<=_:=b2.trans a2
   _=(B*‖x‖^2)*A:=by ring
noncomputable def a0 (x:Á):Y:=sN (ru*(2*k*x:Á))
@[simp]theorem mB:a0 0=1:=by simp[a0]
@[simp]theorem mC (x:ℝ):‖a0 x‖=1:=by simp[a0,Complex.norm_exp]
theorem ez (x y:Á):a0 (x+y)=a0 x*a0 y:=by
 unfold a0
 rw[←sC]
 congr 1
 push_cast
 ring
theorem ep (x:Á):conj (a0 x)=a0 (-x):=by
 unfold a0
 rw[←sv]
 congr 1
 simp only[map_mul,sF,rY]
 push_cast
 ring
theorem ei (n:ℕ) (x:Á):a0 ((n:Á)*x)=a0 x^n:=by
 unfold a0
 rw[←rZ]
 congr 1
 push_cast
 ring
theorem jS {x:Á} (hx:|x|<=1/2):
  4*|x|<=‖a0 x-1‖ :=by
 rw[a0,py]
 have hs:|k*x|<=k/2:=by
  rw[abs_mul,abs_of_pos ų]
  nlinarith[ų]
 have h:=Real.mul_abs_le_abs_sin hs
 rw[abs_mul,abs_of_pos ų]at h
 have a2:k≠0:=ne_of_gt ų
 have he:2/k*(k*|x|)=2*|x| :=by field_simp
 rw[he]at h
 have a1:2*k*x/2=k*x:=by ring
 rw[a1,Q,abs_mul,abs_of_pos (by norm_num:(0:Á)<2)]
 linarith
theorem jo (N:ℕ) {x:Á} (hx:|x|<=1/2) (b1:x≠0):
  ‖∑n∈M N,a0 ((n:Á)*x)‖<=1/(2*|x|):=by
 have ha:0< |x| :=abs_pos.mpr b1
 have a2:=jS hx
 have hn:0<‖a0 x-1‖ :=lt_of_lt_of_le (by positivity:0<4*|x|) a2
 have he:=geom_sum_mul (a0 x) N
 have a1:=congrArg norm he
 rw[norm_mul]at a1
 have hu:‖a0 x^N-1‖<=2:=by
  calc
   _<=‖a0 x^N‖+‖(1:Y)‖ :=norm_sub_le _ _
   _=2:=by simp[norm_pow];norm_num
 have b2:‖∑n∈M N,a0 x^n‖*(4*|x|)<=2:=by
  exact(À a2 (norm_nonneg _)).trans (a1.trans_le hu)
 simp_rw[ei]
 apply(le_div_iff₀ (by positivity:(0:Á)<2*|x|)).mpr
 nlinarith
theorem i9 {ι:Type*} (s:Ç ι) (t:ι->Á) (D:ℕ)
  (ht:∀i∈s,1<=t i/\t i<=D)
  (a1:∀i∈s,∀j∈s,i≠j->1<=|t i-t j|):
  (∑i∈s,1/t i)<=(harmonic D:Á):=by
 classical
 let r:ι->ℕ:=fun i=>⌊t i⌋₊
 have hr:∀i∈s,r i∈B 1 D:=by
  intro i hi
  exact Finset.mem_Icc.mpr ⟨ś (by simpa using(ht i hi).1),
   Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:oI r s:=by
  intro i hi j hj he
  by_contra hij
  have h:=a1 i hi j hj hij
  have a2:=Ü (le_trans (by norm_num:(0:Á)<=1) (ht i hi).1)
  have b2:=Ü (le_trans (by norm_num:(0:Á)<=1) (ht j hj).1)
  have b1:=Ñ (t i)
  have b3:=Ñ (t j)
  change⌊t i⌋₊=⌊t j⌋₊ at he
  rw[he]at a2 b1
  rcases le_abs.mp h with h|h<;>linarith
 calc
  _<=∑i∈s,1/(r i:Á):=by
   apply H
   intro i hi
   apply one_div_le_one_div_of_le
   ·exact_mod_cast(Finset.mem_Icc.mp (hr i hi)).1
   ·exact Ü (le_trans (by norm_num:(0:Á)<=1) (ht i hi).1)
  _=∑k∈s.image r,1/(k:Á):=(ü (f:=fun k:ℕ=>(1:Á)/k) hinj).symm
  _<=∑k∈B 1 D,1/(k:Á):=
   v (Finset.image_subset_iff.mpr hr)
    (fun _ _ _=>by positivity)
  _=_:=by simp[harmonic_eq_sum_Icc]
theorem fx {ι:Type*} (s:Ç ι) (t:ι->Á)
  {D:ℕ} (hD:0<D) (ht:∀i∈s,1/(D:Á)<=t i/\t i<=1)
  (a2:∀i∈s,∀j∈s,i≠j->1/(D:Á)<=|t i-t j|):
  (∑i∈s,1/t i)<=(D:Á)*(harmonic D:Á):=by
 have a1:0<(D:Á):=by exact_mod_cast hD
 have hh:=i9 s (fun i=>(D:Á)*t i) D
  (fun i hi=>⟨by have h:=À (ht i hi).1 a1.le
                 field_simp at h
                 nlinarith,
   by nlinarith[(ht i hi).2]⟩)
  (fun i hi j hj hij=>by
   rw[←mul_sub,abs_mul,abs_of_pos a1]
   have h:=(div_le_iff₀ a1).mp (a2 i hi j hj hij)
   nlinarith)
 have hm:=À hh a1.le
 rw[Z]at hm
 calc
  _=∑i∈s,(D:Á)*(1/((D:Á)*t i)):=by
   apply Ã rfl
   intro i _
   field_simp
  _<=_:=hm
@[simp]theorem lC (m:ℤ):a0 m=1:=by
 unfold a0
 have he:ru*((2*k*(m:Á):Á):Y)=(m:Y)*(2*k*ru):=by
  push_cast
  ring
 rw[he,r0,rm,one_zpow]
theorem kN (x:Á) (m:ℤ):a0 (x-m)=a0 x:=by
 rw[sub_eq_add_neg,ez]
 have h:a0 (-(m:Á))=1:=by simpa using lC (-m)
 rw[h,mul_one]
noncomputable def bj (x:Á):Á:=x-(⌊x+1/2⌋:ℤ)
theorem dX (x:Á):|bj x|<=1/2:=by
 have hl:=Int.floor_le (x+1/2)
 have hu:=Int.lt_floor_add_one (x+1/2)
 dsimp [bj]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem kH (x:Á):a0 (bj x)=a0 x:=kN _ _
theorem iG (N:ℕ) (x:Á):
  (∑n∈M N,a0 ((n:Á)*bj x))=
   ∑n∈M N,a0 ((n:Á)*x):=by
 simp_rw[ei,kH]
theorem g8 {ι:Type*} (s:Ç ι) (θ:ι->Á) {D:ℕ}
  (a1:∀i∈s,∀j∈s,i≠j->∀m:ℤ,1/(D:Á)<=|θ i-θ j-m|)
  (a:Á) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j):
  1/(D:Á)<=|bj (θ i-a)-bj (θ j-a)| :=by
 have h:=a1 i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [bj]
 convert h using 2
 push_cast
 ring
theorem cT {ι:Type*} (s:Ç ι) (θ:ι->Á)
  {D:ℕ} (hD:0<D)
  (b3:∀i∈s,∀j∈s,i≠j->∀m:ℤ,1/(D:Á)<=|θ i-θ j-m|)
  (N:ℕ) {i:ι} (hi:i∈s):
  (∑j∈s,‖∑n∈M N,a0 ((n:Á)*(θ j-θ i))‖)<=
   (N:Á)+(D:Á)*(harmonic D:Á):=by
 classical
 let t:=s.erase i
 let r:=fun j=>bj (θ j-θ i)
 have d0:0<(D:Á):=by exact_mod_cast hD
 have hr:∀j∈t,1/(D:Á)<=|r j| :=by
  intro j hj
  rcases Finset.mem_erase.mp hj with⟨d2,e3⟩
  exact b3 j e3 i hi d2 ⌊θ j-θ i+1/2⌋
 have hn:∀j∈t,r j≠0:=by
  intro j hj d1
  have h:=hr j hj
  rw[d1,abs_zero]at h
  exact(not_le_of_gt (one_div_pos.mpr d0)) h
 have b4:∀j∈t,∀k∈t,j≠k->1/(D:Á)<=|r j-r k| :=by
  intro j hj k hk a2
  exact g8 s θ b3 (θ i)
   (ŕ hj) (ŕ hk) a2
 have b2:∀b:Bool,
   (∑j∈t.filter (fun j=>decide (0<=r j)=b),1/|r j|)<=(D:Á)*(harmonic D:Á):=by
  intro b
  apply fx _ _ hD
  ·intro j hj
   exact⟨hr j ((Finset.mem_filter.mp hj).1),(dX _).trans (by norm_num)⟩
  ·intro j hj k hk a2
   have h:=b4 j ((Finset.mem_filter.mp hj).1) k ((Finset.mem_filter.mp hk).1) a2
   have a1:=(Finset.mem_filter.mp hj).2
   have b1:=(Finset.mem_filter.mp hk).2
   cases b<;>simp only[decide_eq_false_iff_not,decide_eq_true_eq,not_le]at a1 b1
   ·simpa only[abs_of_neg a1,abs_of_neg b1,neg_sub_neg,abs_sub_comm]using h
   ·simpa only[abs_of_nonneg a1,abs_of_nonneg b1]using h
 have hrec:(∑j∈t,1/|r j|)<=2*(D:Á)*(harmonic D:Á):=by
  have hp:=b2 true
  have hm:=b2 false
  simp only[decide_eq_true_eq,decide_eq_false_iff_not]at hp hm
  have he:=ì t (fun j=>0<=r j) (fun j=>1/|r j|)
  linarith
 have e4:(∑j∈t,‖∑n∈M N,a0 ((n:Á)*(θ j-θ i))‖)<=
   (D:Á)*(harmonic D:Á):=by
  calc
   _<=∑j∈t,1/(2*|r j|):=by
    apply H
    intro j hj
    rw[←iG]
    exact jo N (dX _) (hn j hj)
   _=(∑j∈t,1/|r j|)/2:=by
    rw[oa]
    apply Ã rfl
    intro j _
    ring
   _<=_:=by linarith
 rw[←pd _ _ hi]
 have hd:‖∑n∈M N,a0 ((n:Á)*(θ i-θ i))‖=(N:Á):=by simp
 rw[hd]
 linarith
noncomputable def bg (N:ℕ) (θ:Á):EuclideanSpace Y (Fin N):=
 pe 2 (fun n=>a0 (-((n:ℕ):Á)*θ))
theorem iq (N:ℕ) (θ η:Á):
  inner Y (bg N θ) (bg N η)=
   ∑n∈M N,a0 ((n:Á)*(θ-η)):=by
 simp only[oJ,oc,bg]
 simp_rw[mul_comm (a0 _)]
 simp_rw[ep,←ez]
 have he:∀n:Fin N,-(-((n:ℕ):Á)*θ)+(-((n:ℕ):Á)*η)=((n:ℕ):Á)*(θ-η):=by
  intro n
  ring
 simp_rw[he]
 exact Ú (fun n:ℕ=>a0 ((n:Á)*(θ-η))) N
theorem f6 (N:ℕ) (θ:Á) (a:Fin N->Y):
  inner Y (bg N θ) (pe 2 a)=
   ∑n:Fin N,a n*a0 (((n:ℕ):Á)*θ):=by
 simp only[oJ,oc,bg]
 apply Ã rfl
 intro n _
 rw[ep]
 congr 2
 ring
theorem jE {ι:Type*} (s:Ç ι) (θ:ι->Á)
  {D:ℕ} (hD:0<D)
  (a1:∀i∈s,∀j∈s,i≠j->∀m:ℤ,1/(D:Á)<=|θ i-θ j-m|)
  (N:ℕ) (a:Fin N->Y):
  (∑i∈s,‖∑n:Fin N,a n*a0 (((n:ℕ):Á)*θ i)‖^2)<=
   ((N:Á)+(D:Á)*(harmonic D:Á))*(∑n:Fin N,‖a n‖^2):=by
 have hH:0<=(harmonic D:Á):=by
  rw[harmonic_eq_sum_Icc,oU]
  exact Ô (fun _ _=>by simp only[oV,Ũ];positivity)
 have hB:0<=(N:Á)+(D:Á)*(harmonic D:Á):=by positivity
 have hr:∀i∈s,(∑j∈s,‖inner Y (bg N (θ i))
   (bg N (θ j))‖)<=(N:Á)+(D:Á)*(harmonic D:Á):=by
  intro i hi
  simp_rw[iq]
  have hh:=cT s (fun i=>-θ i) hD
   (fun j hj k hk a2 m=>by
    have h:=a1 j hj k hk a2 (-m)
    have he:-θ j- -θ k-(m:Á)=-(θ j-θ k-(-m:ℤ)):=by
     push_cast
     ring
    rw[he,abs_neg]
    exact h) N hi
  convert hh using 1
  apply Ã rfl
  intro j _
  congr 1
  apply Ã rfl
  intro n _
  congr 1
  ring
 have h:=kq s (fun i=>bg N (θ i)) hB hr (pe 2 a)
 simpa only[f6,ou,WithLp.ofLp_toLp]using h
theorem kT (r:ℚ) (hr:r≠0):1/(r.den:Á)<=|(r:Á)| :=by
 have hn:r.num≠0:=fun h=>hr (Rat.zero_of_num_zero h)
 have ha:(1:Á)<=|(r.num:Á)| :=by
  exact_mod_cast q4 hn
 rw[Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:Á)<r.den)]
 exact È ha (V _)
theorem gq {r t:ℚ} {Q:ℕ}
  (hr:0<=r/\r<1) (ht:0<=t/\t<1) (b2:r≠t)
  (b1:r.den<=Q) (b3:t.den<=Q) (m:ℤ):
  1/((Q^2:ℕ):Á)<=|(r:Á)-(t:Á)-m| :=by
 have b4:r-t-(m:ℚ)≠0:=by
  intro he
  have a2:m=0:=by
   have a1:(-1:ℚ)<(m:ℚ):=by linarith[hr.1,ht.2]
   have d0:(m:ℚ)<1:=by linarith[ht.1,hr.2]
   have h1:(-1:ℤ)< m:=by exact_mod_cast a1
   have h2:m<1:=by exact_mod_cast d0
   omega
  simp only[a2,rn,sub_zero,sub_eq_zero]at he
  exact b2 he
 have hd:(r-t-(m:ℚ)).den<=Q^2:=by
  rw[Rat.sub_intCast_den]
  calc
   _<=r.den*t.den:=å (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
   _<=Q*Q:=pg b1 b3
   _=_:=by ring
 have hl:=kT (r-t-(m:ℚ)) b4
 push_cast at hl
 exact(one_div_le_one_div_of_le
  (by exact_mod_cast(r-t-(m:ℚ)).den_pos:(0:Á)<(r-t-(m:ℚ)).den)
  (by exact_mod_cast hd)).trans hl
theorem gp (s:Ç ℚ) {Q:ℕ} (hQ:0<Q)
  (hs:∀r∈s,0<=r/\r<1/\r.den<=Q) (N:ℕ) (a:Fin N->Y):
  (∑r∈s,‖∑n:Fin N,a n*a0 (((n:ℕ):Á)*(r:Á))‖^2)<=
   ((N:Á)+(Q:Á)^2*(harmonic (Q^2):Á))*(∑n:Fin N,‖a n‖^2):=by
 have h:=jE s (fun r=>(r:Á)) (pow_pos hQ 2)
  (fun r hr t ht a1 m=>gq
   ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ a1
   (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only[oW]using h
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem ky {q:ℕ} [NeZero q] (a:ZMod q):
  conj (ä a)=ä (-a):=by
 rw[o1,o1,rC]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a)|>.symm
theorem gC {q:ℕ} [NeZero q] (χ:O Y q):
  conj (gaussSum χ ä)=rT (χ⁻¹:O Y q) 1:=by
 simp only[gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply Ã rfl
 intro a _
 rw[ky]
 have h:conj (χ a)=(χ⁻¹) a:=pE χ a
 rw[h,mul_comm]
theorem gl {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ.IsPrimitive):
  gaussSum χ ä*conj (gaussSum χ ä)=(q:Y):=by
 have hf:rT χ=(fun k=>χ⁻¹ (-k)*gaussSum χ ä):=by
  funext k
  exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:=congrFun (ZMod.dft_dft χ) (-1)
 rw[hf,ZMod.dft_mul_const,ZMod.dft_comp_neg]at hh
 change rT (χ⁻¹:O Y q) (-(-1))*gaussSum χ ä=_ at hh
 simp only[neg_neg,map_one,smul_eq_mul,mul_one]at hh
 rw[gC,mul_comm]
 exact hh
theorem du {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ.IsPrimitive):‖gaussSum χ ä‖^2=(q:Á):=by
 have h:=gl hχ
 rw[qv,ot]at h
 exact_mod_cast h
noncomputable def br {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):
  EuclideanSpace Y (O Y q):=pe 2 (fun χ=>χ u)
theorem jU {q:ℕ} [NeZero q] (χ:O Y q) (u:(ZMod q)ˣ):
  conj (χ u)=χ (u.val⁻¹):=by
 change star (χ (u:ZMod q))=_
 rw[pE,sg,Ring.inverse_unit,p9]
theorem ir {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ):
  inner Y (br u) (br v)=if u=v then(q.totient:Y)else 0:=by
 classical
 simp only[oJ,oc,br]
 simp_rw[jU]
 have he:(∑χ:O Y q,χ v*χ (u.val⁻¹))=
   ∑χ:O Y q,χ (u.val⁻¹)*χ v:=by
  apply Ã rfl
  intro χ _
  rw[mul_comm]
 rw[he,ĳ Y u.isUnit]
 simp only[Units.val_inj]
theorem il {q:ℕ} [NeZero q] (f:(ZMod q)ˣ->Y):
  (∑χ:O Y q,‖∑u:(ZMod q)ˣ,f u*χ u‖^2)<=
   (q.totient:Á)*(∑u:(ZMod q)ˣ,‖f u‖^2):=by
 classical
 have hv:∀u:(ZMod q)ˣ,(∑v:(ZMod q)ˣ,
   ‖inner Y (br u) (br v)‖)=(q.totient:Á):=by
  intro u
  simp only[ir]
  simp_rw[apply_ite norm]
  simp
 have h:=dr y (fun u:(ZMod q)ˣ=>br u) f
 simp_rw[hv]at h
 rw[←z,mul_comm]at h
 rw[ou]at h
 simpa only[WithLp.ofLp_sum,WithLp.ofLp_smul,br,Finset.sum_apply,Pi.smul_apply,
  smul_eq_mul]using h
noncomputable def av {q N:ℕ} (a:Fin N->Y) (χ:O Y q):Y:=
 ∑n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def aF {q N:ℕ} [NeZero q] (a:Fin N->Y) (u:ZMod q):Y:=
 ∑n:Fin N,a n*ä (((n:ℕ):ZMod q)*u)
theorem cz {q:ℕ} {χ:O Y q} (hχ:χ.IsPrimitive):
  (χ⁻¹).IsPrimitive:=by
 change(χ⁻¹).conductor=q
 rw[qb]
 exact hχ
theorem kc {q:ℕ} [NeZero q] (χ:O Y q) (f:ZMod q->Y):
  (∑x:ZMod q,χ x*f x)=∑u:(ZMod q)ˣ,χ u*f u:=by
 symm
 apply ro Units.val pF
 ·intro x hx
  have hu:¬IsUnit x:=by
   rintro⟨u,rfl⟩
   exact hx ⟨u,rfl⟩
  rw[pG _ hu,zero_mul]
 ·intro u
  rfl
theorem cM {q N:ℕ} [NeZero q]
  (a:Fin N->Y) {χ:O Y q} (hχ:χ.IsPrimitive):
  gaussSum (χ⁻¹) ä*av a χ=
   ∑u:(ZMod q)ˣ,aF (q:=q) a (u:ZMod q)*(χ⁻¹) u:=by
 have hg (n:Fin N):=gaussSum_mulShift_of_isPrimitive ä
  (cz hχ) (((n:ℕ):ZMod q))
 simp only[inv_inv]at hg
 unfold av
 rw[Z]
 calc
  _=∑n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):=by
   apply Ã rfl
   intro n _
   rw[hg]
   ring
  _=∑x:ZMod q,(χ⁻¹) x*aF a x:=by
   simp only[gaussSum,rD,Z,aF]
   rw[î]
   apply Ã rfl
   intro x _
   apply Ã rfl
   intro n _
   ring
  _=∑u:(ZMod q)ˣ,(χ⁻¹) u*aF (q:=q) a (u:ZMod q):=kc _ _
  _=_:=by
   apply Ã rfl
   intro u _
   rw[mul_comm]
theorem gk {q N:ℕ} [NeZero q] (a:Fin N->Y):
  (q:Á)/(q.totient:Á)*
    (∑χ∈(y:Ç (O Y q)).filter (fun χ=>χ.IsPrimitive),
     ‖av a χ‖^2)<=
   ∑u:(ZMod q)ˣ,‖aF (q:=q) a (u:ZMod q)‖^2:=by
 classical
 have a1:(0:Á)<q.totient:=by exact_mod_cast Nat.totient_pos.mpr (od q)
 have hs:(q:Á)*
    (∑χ∈(y:Ç (O Y q)).filter (fun χ=>χ.IsPrimitive),
     ‖av a χ‖^2)<=
   (q.totient:Á)*(∑u:(ZMod q)ˣ,‖aF (q:=q) a (u:ZMod q)‖^2):=by
  rw[Z]
  calc
   _=∑χ∈(y:Ç (O Y q)).filter (fun χ=>χ.IsPrimitive),
     ‖∑u:(ZMod q)ˣ,aF (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=by
    apply Ã rfl
    intro χ hχ
    have hp:=(Finset.mem_filter.mp hχ).2
    have h:=congrArg (fun z:Y=>‖z‖^2) (cM a hp)
    rwa[norm_mul,mul_pow,du (cz hp)]at h
   _<=∑χ:O Y q,‖∑u:(ZMod q)ˣ,aF (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=
    v (ð _ _) (fun _ _ _=>sq_nonneg _)
   _=∑χ:O Y q,‖∑u:(ZMod q)ˣ,aF (q:=q) a (u:ZMod q)*χ u‖^2:=by
    exact rN (fun χ:O Y q=>χ⁻¹)
     inv_involutive.bijective _ _ (fun _=>rfl)
   _<=_:=il _
 rw[div_mul_eq_mul_div]
 exact(div_le_iff₀ a1).mpr (by simpa only[mul_comm]using hs)
noncomputable def bh {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:=(u.val.val:ℚ)/q
theorem e5 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(bh u).den=q:=by
 have hc:R u.val.val q:=(í _ _).mp
  (by simpa only[ţ]using u.isUnit)
 have he:bh u=Rat.divInt (u.val.val:ℤ) (q:ℤ):=by
  rw[Rat.divInt_eq_div]
  simp only[bh,į]
 rw[he,Rat.den_divInt]
 simp only[if_neg (Int.natCast_ne_zero.mpr (pz q)),Int.natAbs_natCast,
  Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
theorem dK {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):
  0<=bh u/\bh u<1:=by
 have hq:(0:ℚ)<q:=by exact_mod_cast od q
 exact⟨div_nonneg (V _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
noncomputable def c2 {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:=bh x.2
theorem iH (Q:ℕ):
  ob (c2 (Q:=Q)):=by
 rintro⟨q,u⟩ ⟨r,v⟩ he
 have hd:=congrArg Rat.den he
 simp only[c2,e5]at hd
 have a2:q=r:=sL (by omega)
 subst r
 have hv:u=v:=by
  apply pF
  apply ZMod.val_injective
  change(u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ)at he
  have hq:((q.val+1:ℕ):ℚ)≠0:=by positivity
  have a1:=(div_left_inj' hq).mp he
  exact_mod_cast a1
 subst v
 rfl
theorem i4 {q N:ℕ} [NeZero q] (a:Fin N->Y) (u:(ZMod q)ˣ):
  aF (q:=q) a (u:ZMod q)=
   ∑n:Fin N,a n*a0 (((n:ℕ):Á)*(bh u:Á)):=by
 unfold aF
 apply Ã rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):=by simp
 rw[←he]
 have hh:=pH (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only[į]at hh
 rw[hh]
 unfold a0 bh
 push_cast
 congr 1
 ring
theorem ck (Q N:ℕ) (a:Fin N->Y):
  (∑q:Fin Q,((q.val+1:ℕ):Á)/((q.val+1).totient:Á)*
   (∑χ∈(y:Ç (O Y (q.val+1))).filter (fun χ=>χ.IsPrimitive),
    ‖av a χ‖^2))<=
   ((N:Á)+(Q:Á)^2*(harmonic (Q^2):Á))*(∑n:Fin N,‖a n‖^2):=by
 classical
 by_cases hQ:Q=0
 ·subst Q
  simp only[Finset.univ_eq_empty,Finset.sum_empty,Ű,zero_pow (by decide:2≠0),
   zero_mul,add_zero]
  positivity
 have a1:0<Q:=ï hQ
 let s:Ç ℚ:=Finset.univ.image (c2 (Q:=Q))
 have hs:∀r∈s,0<=r/\r<1/\r.den<=Q:=by
  intro r hr
  obtain⟨⟨q,u⟩,_,rfl⟩:=Finset.mem_image.mp hr
  exact⟨(dK u).1,(dK u).2,by
   rw[c2,e5]
   omega⟩
 calc
  _<=∑q:Fin Q,∑u:(ZMod (q.val+1))ˣ,‖aF (q:=q.val+1) a (u:ZMod (q.val+1))‖^2:=
   H (fun _ _=>gk a)
  _=∑r∈s,‖∑n:Fin N,a n*a0 (((n:ℕ):Á)*(r:Á))‖^2:=by
   dsimp only[s]
   rw[ü (iH Q).injOn,qc]
   apply Ã rfl
   intro q _
   apply Ã rfl
   intro u _
   rw[i4]
   rfl
  _<=_:=gp s a1 hs N a
theorem ji {ι:Type*} (s:Ç ι) (w f g:ι->Á)
  (hw:∀i∈s,0<=w i):
  (∑i∈s,w i*(f i*g i))^2<=(∑i∈s,w i*f i^2)*(∑i∈s,w i*g i^2):=by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 ·intro i hi
  exact mul_nonneg (hw i hi) (sq_nonneg _)
 ·intro i hi
  exact mul_nonneg (hw i hi) (sq_nonneg _)
 ·intro i _
  exact le_of_eq (by ring)
noncomputable def ah (Q:ℕ)
  (f:(q:Fin Q)->O Y (q.val+1)->Á):Á:=
 ∑q:Fin Q,((q.val+1:ℕ):Á)/((q.val+1).totient:Á)*
  ∑χ∈(y:Ç (O Y (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
theorem c7 {Q:ℕ}
  (f:(q:Fin Q)->O Y (q.val+1)->Á)
  (hf:∀q χ,0<=f q χ):0<=ah Q f:=by
 apply Ô
 intro q _
 exact mul_nonneg (by positivity) (Ô (fun χ _=>hf q χ))
theorem gh {Q:ℕ}
  (f g:(q:Fin Q)->O Y (q.val+1)->Á):
  (ah Q (fun q χ=>f q χ*g q χ))^2<=
   ah Q (fun q χ=>f q χ^2)*
   ah Q (fun q χ=>g q χ^2):=by
 classical
 let w:(Σ q:Fin Q,O Y (q.val+1))->Á:=fun x=>
  if x.2.IsPrimitive then((x.1.val+1:ℕ):Á)/((x.1.val+1).totient:Á)else 0
 have hw (x:Σ q:Fin Q,O Y (q.val+1)):0<=w x:=by
  dsimp [w]
  split<;>positivity
 have hsum (a:(q:Fin Q)->O Y (q.val+1)->Á):
   (∑x:Σ q:Fin Q,O Y (q.val+1),w x*a x.1 x.2)=
    ah Q a:=by
  rw[qc]
  unfold ah
  apply Ã rfl
  intro q _
  rw[Z,Ì]
  apply Ã rfl
  intro χ _
  dsimp [w]
  split<;>simp_all
 have h:=ji y w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
  (fun x _=>hw x)
 rw[←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
  ←hsum (fun q χ=>g q χ^2)]
 exact h
theorem fj (Q M N:ℕ) (a:Fin M->Y) (b:Fin N->Y):
  (ah Q (fun _ χ=>‖av a χ*av b χ‖))^2<=
   (((M:Á)+(Q:Á)^2*(harmonic (Q^2):Á))*(∑m:Fin M,‖a m‖^2))*
   (((N:Á)+(Q:Á)^2*(harmonic (Q^2):Á))*(∑n:Fin N,‖b n‖^2)):=by
 have h:=gh (Q:=Q)
  (fun _ χ=>‖av a χ‖) (fun _ χ=>‖av b χ‖)
 simp only[norm_mul]
 exact h.trans (mul_le_mul (ck Q M a) (ck Q N b)
  (c7 _ (fun _ _=>sq_nonneg _))
  ((c7 _ (fun _ _=>sq_nonneg _)).trans (ck Q M a)))
theorem fe {ι:Type*} [DecidableEq ι] (s:Ç ι) (θ:ι->Á)
  {D:ℕ} (hD:0<D)
  (a1:∀i∈s,∀j∈s,i≠j->∀m:ℤ,1/(D:Á)<=|θ i-θ j-m|)
  (N:ℕ) {i:ι} (hi:i∈s):
  (∑j∈s.erase i,‖∑n∈M N,a0 ((n:Á)*(θ j-θ i))‖)<=
   (D:Á)*(harmonic D:Á):=by
 have h:=cT s θ hD a1 N hi
 rw[←pd _ _ hi]at h
 have hd:‖∑n∈M N,a0 ((n:Á)*(θ i-θ i))‖=(N:Á):=by simp
 rw[hd]at h
 linarith
theorem gJ {q:ℕ} [NeZero q] {a b:ZMod q}
  (hab:a≠b) (m:ℤ):
  1/(q:Á)<=|(a.val:Á)/q-(b.val:Á)/q-m| :=by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:=by
  intro he
  have h:=congrArg (fun t:ℤ=>(t:ZMod q)) he
  simp only[rE,į,rF,ZMod.natCast_self,mul_zero,
   sub_zero,rn,ţ]at h
  exact hab (sub_eq_zero.mp h)
 have a1:(1:Á)<=|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):Á)| :=by
  exact_mod_cast q4 hz
 have hq:(0:Á)<q:=by exact_mod_cast od q
 have he:(a.val:Á)/q-(b.val:Á)/q-m=
   ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):Á)/(q:Á):=by
  push_cast
  field_simp
 rw[he,abs_div,abs_of_pos hq]
 simpa only[rE,rF,į]using
  È a1 hq.le
theorem js {q N:ℕ} [NeZero q] (u:ZMod q):
  aF (q:=q) (fun _:Fin N=>1) u=
   ∑n∈M N,a0 ((n:Á)*((u.val:Á)/q)):=by
 unfold aF
 rw[←Ú]
 apply Ã rfl
 intro n _
 rw[one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:=by simp
 rw[←he]
 have hh:=pH (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only[į]at hh
 rw[hh]
 unfold a0
 push_cast
 congr 1
 ring
theorem d7 {q:ℕ} (hq:1<q) {χ:O Y q}
  (hχ:χ.IsPrimitive) (N:ℕ):
  ‖∑n:Fin N,χ ((n:ℕ):ZMod q)‖<=J q*(harmonic q:Á):=by
 classical
 let:NeZero q:=⟨by omega⟩
 let:Fact (1<q):=⟨hq⟩
 let θ:ZMod q->Á:=fun x=>(x.val:Á)/q
 let f:ZMod q->Á:=fun u=>‖∑n∈M N,a0 ((n:Á)*θ u)‖
 have hr:(∑u∈(y:Ç (ZMod q)).erase 0,f u)<=(q:Á)*(harmonic q:Á):=by
  have h:=fe y θ (by omega:0<q)
   (fun _ _ _ _ b2 m=>gJ b2 m) N (Ő (0:ZMod q))
  simpa only[θ,ZMod.val_zero,Ű,zero_div,sub_zero,f]using h
 have hu:Finset.univ.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(y:Ç (ZMod q)).erase 0:=by
  intro x hx
  obtain⟨u,_,rfl⟩:=Finset.mem_image.mp hx
  exact Finset.mem_erase.mpr ⟨Units.ne_zero u,Ő _⟩
 have hg:=cM (fun _:Fin N=>1) hχ
 have a1:‖gaussSum (χ⁻¹) ä‖*
   ‖∑n:Fin N,χ ((n:ℕ):ZMod q)‖<=(q:Á)*(harmonic q:Á):=by
  calc
   _=‖∑u:(ZMod q)ˣ,aF (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ :=by
    simpa only[norm_mul,av,one_mul]using congrArg norm hg
   _<=∑u:(ZMod q)ˣ,‖aF (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ :=norm_sum_le _ _
   _<=∑u:(ZMod q)ˣ,f (u:ZMod q):=by
    apply H
    intro u _
    rw[norm_mul,js]
    exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
   _=∑x∈Finset.univ.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:=by
    rw[ü Units.val_injective.injOn]
   _<=∑x∈(y:Ç (ZMod q)).erase 0,f x:=
    v hu (fun _ _ _=>norm_nonneg _)
   _<=_:=hr
 have b1:‖gaussSum (χ⁻¹) ä‖=J q:=by
  have hs:=du (cz hχ)
  rw[←hs,rG (norm_nonneg _)]
 rw[b1]at a1
 have b3:(J (q:Á))^2=(q:Á):=ã (V _)
 have a2:0<J (q:Á):=Real.sqrt_pos.mpr (by exact_mod_cast(show 0<q by omega))
 have he:(q:Á)*(harmonic q:Á)=J q*(J q*(harmonic q:Á)):=by
  calc
   _=(J (q:Á))^2*(harmonic q:Á):=by rw[b3]
   _=_:=by ring
 rw[he]at a1
 exact(mul_le_mul_iff_right₀ a2).mp a1
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem g2 (g:ℕ->Y) (w:ℕ->Á) (hw:Monotone w)
  (a2:0<=w 0) {B:Á} (hB:0<=B) (N:ℕ)
  (hg:∀n≤N,‖∑i∈M n,g i‖<=B):
  ‖∑i∈M N,(w i:Y)*g i‖<=2*w (N-1)*B:=by
 have a1 (n:ℕ):0<=w n:=a2.trans (hw (x n))
 have hd (n:ℕ):0<=w (n+1)-w n:=sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only[ŀ]at he
 rw[he]
 calc
  _<=‖(w (N-1):Y)*(∑i∈M N,g i)‖+
    ‖∑i∈M (N-1),((w (i+1)-w i:Á):Y)*(∑j∈M (i+1),g j)‖ :=norm_sub_le _ _
  _<=w (N-1)*B+(∑i∈M (N-1),(w (i+1)-w i)*B):=by
   apply add_le_add
   ·rw[norm_mul,m,Q,abs_of_nonneg (a1 _)]
    exact À (hg N le_rfl) (a1 _)
   ·refine(norm_sum_le _ _).trans (H ?_)
    intro i hi
    rw[norm_mul,m,Q,abs_of_nonneg (hd _)]
    exact À (hg (i+1) (by have h:=Finset.mem_range.mp hi;omega)) (hd _)
  _=w (N-1)*B+(w (N-1)-w 0)*B:=by
   rw[←z,Finset.sum_range_sub]
  _<=_:=by nlinarith
theorem aB:Monotone (fun n:ℕ=>C n):=by
 intro n m a1
 by_cases hn:n=0
 ·subst n
  simp only[Ű,rk]
  by_cases hm:m=0
  ·simp[hm]
  ·exact â (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
 ·exact Í (by exact_mod_cast ï hn) (by exact_mod_cast a1)
theorem gm {q:ℕ} (hq:1<q) {χ:O Y q}
  (hχ:χ.IsPrimitive) (N:ℕ):
  ‖∑n∈M N,(C n:Y)*χ (n:ZMod q)‖<=
   2*C N*(J q*(harmonic q:Á)):=by
 have hH:0<=(harmonic q:Á):=by exact_mod_cast(harmonic_pos (by omega:q≠0)).le
 have hB:0<=J q*(harmonic q:Á):=mul_nonneg (s _) hH
 have h:=g2 (fun n=>χ (n:ZMod q)) (fun n:ℕ=>C n)
  aB (by simp) hB N (fun n _=>by
   rw[←Ú (fun i:ℕ=>χ (i:ZMod q)) n]
   exact d7 hq hχ n)
 exact h.trans (Â
  (À (aB (r7 N 1)) (by norm_num)) hB)
theorem iw {q:ℕ} (hq:1<q) {χ:O Y q}
  (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ->Y):
  ‖∑d∈B 1 D,a d*χ (d:ZMod q)*
   (∑n∈M (X/d+1),(C n:Y)*χ (n:ZMod q))‖<=
   (∑d∈B 1 D,‖a d‖)*
    (2*C (X+1:ℕ)*(J q*(harmonic q:Á))):=by
 calc
  _<=∑d∈B 1 D,‖a d*χ (d:ZMod q)*
   (∑n∈M (X/d+1),(C n:Y)*χ (n:ZMod q))‖ :=norm_sum_le _ _
  _<=∑d∈B 1 D,‖a d‖*(2*C (X+1:ℕ)*(J q*(harmonic q:Á))):=by
   apply H
   intro d _
   rw[norm_mul,norm_mul]
   apply mul_le_mul
   ·exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
   ·exact(gm hq hχ _).trans
     (Â
      (À (aB (ĩ (Ļ X d) 1)) (by norm_num))
      (mul_nonneg (s _) (by exact_mod_cast(harmonic_pos (by omega:q≠0)).le)))
   ·exact norm_nonneg _
   ·exact norm_nonneg _
  _=_:=by rw[z]
theorem jt {q:ℕ} (hq:1<q) {χ:O Y q}
  (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ->Y):
  ‖∑d∈B 1 D,a d*χ (d:ZMod q)*
   (∑n∈M (X/d+1),χ (n:ZMod q))‖<=
   (∑d∈B 1 D,‖a d‖)*(J q*(harmonic q:Á)):=by
 calc
  _<=∑d∈B 1 D,‖a d*χ (d:ZMod q)*
   (∑n∈M (X/d+1),χ (n:ZMod q))‖ :=norm_sum_le _ _
  _<=∑d∈B 1 D,‖a d‖*(J q*(harmonic q:Á)):=by
   apply H
   intro d _
   rw[norm_mul,norm_mul]
   apply mul_le_mul
   ·exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
   ·rw[←Ú (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
    exact d7 hq hχ (X/d+1)
   ·exact norm_nonneg _
   ·exact norm_nonneg _
  _=_:=by rw[z]
noncomputable def a5 {N:ℕ} (a:Fin N->Y):Á:=
 J (∑n:Fin N,‖a n‖^2)
theorem aO {N:ℕ} (a:Fin N->Y):0<= a5 a:=s _
theorem bA {N:ℕ} (a:Fin N->Y):
  a5 a^2=∑n:Fin N,‖a n‖^2:=ã (Ô (fun _ _=>sq_nonneg _))
noncomputable def a6 {N:ℕ} (p:Fin N->Prop) (a:Fin N->Y):Fin N->Y:=
 fun n=>if p n then a n else 0
theorem bP {N:ℕ} (p:Fin N->Prop) (a:Fin N->Y):
  a5 (a6 p a)<= a5 a:=by
 apply Ă
 apply H
 intro n _
 dsimp [a6]
 split<;>simp
theorem d3 {N:ℕ} (p:Fin N->Prop) (a:Fin N->Y):
  a5 (a6 p a)^2+a5 (a6 (fun n=>¬p n) a)^2=
   a5 a^2:=by
 rw[bA,bA,bA,←Ê]
 apply Ã rfl
 intro n _
 by_cases h:p n<;>simp[a6,h]
theorem k3 {M N:ℕ} (p:Fin M->Prop) (r:Fin N->Prop)
  (a:Fin M->Y) (b:Fin N->Y):
  a5 (a6 p a)*a5 (a6 r b)+
   a5 (a6 (fun m=>¬p m) a)*a5 (a6 (fun n=>¬r n) b)<=
   a5 a*a5 b:=by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (y:Ç Bool)
  (fun z=>if z then a5 (a6 p a)else a5 (a6 (fun m=>¬p m) a))
  (fun z=>if z then a5 (a6 r b)else a5 (a6 (fun n=>¬r n) b))
 simp at h
 rw[d3,d3,←mul_pow]at h
 exact(sq_le_sq₀ (add_nonneg (mul_nonneg (aO _) (aO _))
  (mul_nonneg (aO _) (aO _))) (mul_nonneg (aO a) (aO b))).mp h
noncomputable def aM (Q M N:ℕ):Á:=
 J ((M:Á)+(Q:Á)^2*(harmonic (Q^2):Á))*
  J ((N:Á)+(Q:Á)^2*(harmonic (Q^2):Á))
theorem bU (Q M N:ℕ):0<= aM Q M N:=by
 unfold aM
 positivity
theorem d6 (Q M N:ℕ) (a:Fin M->Y) (b:Fin N->Y):
  ah Q (fun _ χ=>‖av a χ*av b χ‖)<=
   aM Q M N*a5 a*a5 b:=by
 have h:=fj Q M N a b
 have hH:0<=(harmonic (Q^2):Á):=by
  by_cases hh:Q=0
  ·simp[hh]
  ·exact_mod_cast(harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0<=(M:Á)+(Q:Á)^2*(harmonic (Q^2):Á):=by positivity
 have hN:0<=(N:Á)+(Q:Á)^2*(harmonic (Q^2):Á):=by positivity
 have he:(aM Q M N*a5 a*a5 b)^2=
   (((M:Á)+(Q:Á)^2*(harmonic (Q^2):Á))*(∑m:Fin M,‖a m‖^2))*
   (((N:Á)+(Q:Á)^2*(harmonic (Q^2):Á))*(∑n:Fin N,‖b n‖^2)):=by
  rw[mul_pow,mul_pow,bA,bA]
  unfold aM
  rw[mul_pow,ã hM,ã hN]
  ring
 rw[←he]at h
 exact(sq_le_sq₀ (c7 _ (fun _ _=>norm_nonneg _))
  (mul_nonneg (mul_nonneg (bU _ _ _) (aO _))
   (aO _))).mp h
theorem cZ {Q:ℕ}
  {f g:(q:Fin Q)->O Y (q.val+1)->Á}
  (h:∀q χ,f q χ<=g q χ):ah Q f<=ah Q g:=by
 apply H
 intro q _
 exact À (H (fun χ _=>h q χ)) (by positivity)
theorem bW {Q:ℕ}
  (f g:(q:Fin Q)->O Y (q.val+1)->Á):
  ah Q (fun q χ=>f q χ+g q χ)=
   ah Q f+ah Q g:=by
 simp only[ah,Ê,mul_add]
noncomputable def aq {q M N:ℕ} (a:Fin M->Y) (b:Fin N->Y)
  (t:Fin M->ℕ) (χ:O Y q):Y:=
 ∑m:Fin M,∑n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q)else 0
theorem gL {q M N:ℕ} (a:Fin M->Y) (b:Fin N->Y)
  (t:Fin M->ℕ) (χ:O Y q) (H:ℕ):
  aq a b t χ=
   aq (a6 (fun m=>t m<=H) a) (a6 (fun n=>n.val<H) b) t χ+
   av (a6 (fun m=>¬t m<=H) a) χ*
    av (a6 (fun n=>n.val<H) b) χ+
   aq (a6 (fun m=>¬t m<=H) a) (a6 (fun n=>¬n.val<H) b) t χ:=by
 unfold aq av
 rw[z]
 simp only[Z,←Ê]
 apply Ã rfl
 intro m _
 apply Ã rfl
 intro n _
 by_cases hm:t m<=H<;>by_cases hn:n.val<H<;>by_cases ht:n.val<t m<;>
  simp[a6,hm,hn,ht]<;>(try omega);ring
theorem gu {q M N L:ℕ} (a:Fin M->Y) (b:Fin N->Y)
  (t:Fin M->ℕ) (χ:O Y q) (hb:∀n,b n≠0->n.val=L):
  aq a b t χ=
   av (a6 (fun m=>L<t m) a) χ*av b χ:=by
 unfold aq av
 rw[z]
 simp only[Z]
 apply Ã rfl
 intro m _
 apply Ã rfl
 intro n _
 by_cases hn:b n=0
 ·simp[hn,a6]
 ·have he:=hb n hn
  by_cases ht:L<t m<;>simp[a6,he,ht];ring
theorem fL (Q M N k L:ℕ) (a:Fin M->Y) (b:Fin N->Y)
  (t:Fin M->ℕ) (hb:∀n,b n≠0->L<=n.val/\n.val<L+2^k):
  ah Q (fun _ χ=>‖aq a b t χ‖)<=
   ((k:Á)+1)*aM Q M N*a5 a*a5 b:=by
 induction k generalizing L a b with
 | zero=>
  have he (q:Fin Q) (χ:O Y (q.val+1)):=
   gu a b t χ (fun n hn=>by have h:=hb n hn;simpa using(by omega:n.val=L))
  simp only[he,Ű,zero_add,one_mul]
  exact(d6 Q M N _ _).trans
   (Â
    (À (bP _ _) (bU _ _ _))
    (aO _))
 | succ k ih=>
  let H:=L+2^k
  let p:Fin M->Prop:=fun m=>t m<=H
  let r:Fin N->Prop:=fun n=>n.val<H
  let b1:=a6 p a
  let a₁:=a6 (fun m=>¬p m) a
  let a1:=a6 r b
  let a2:=a6 (fun n=>¬r n) b
  have d1:∀n,a1 n≠0->L<=n.val/\n.val<L+2^k:=by
   intro n hn
   have b2:b n≠0/\n.val<H:=by
    dsimp [a1,a6,r]at hn
    split at hn<;>simp_all
   exact⟨(hb n b2.1).1,b2.2⟩
  have d2:∀n,a2 n≠0->H<=n.val/\n.val<H+2^k:=by
   intro n hn
   have b2:b n≠0/\¬n.val<H:=by
    dsimp [a2,a6,r]at hn
    split at hn<;>simp_all
   have h:=hb n b2.1
   simp only[pow_succ]at h
   dsimp [H]
   omega
  have b3:=cZ (Q:=Q)
   (f:=fun _ χ=>‖aq a b t χ‖)
   (g:=fun _ χ=>‖aq b1 a1 t χ‖+
    ‖av a₁ χ*av a1 χ‖+
    ‖aq a₁ a2 t χ‖) (fun _ χ=>by
     rw[gL a b t χ H]
     exact(norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
  rw[bW,bW]at b3
  have h0:=ih L b1 a1 d1
  have h1:=ih H a₁ a2 d2
  have hR:=d6 Q M N a₁ a1
  have b4:=k3 p r a b
  have d0:a5 a₁*a5 a1<= a5 a*a5 b:=
   mul_le_mul (bP _ _) (bP _ _)
    (aO _) (aO _)
  have hC:=bU Q M N
  have hk:0<=(k:Á)+1:=by positivity
  have hp:=À b4 (mul_nonneg hk hC)
  have hc:=À d0 hC
  change a5 b1*a5 a1+a5 a₁*a5 a2<=_ at b4
  change((k:Á)+1)*aM Q M N*
   (a5 b1*a5 a1+a5 a₁*a5 a2)<=_ at hp
  push_cast
  nlinarith only[b3,h0,h1,hR,hp,hc]
theorem gM (Q M N k:ℕ) (hk:N<=2^k)
  (a:Fin M->Y) (b:Fin N->Y) (t:Fin M->ℕ):
  ah Q (fun _ χ=>‖aq a b t χ‖)<=
   ((k:Á)+1)*aM Q M N*a5 a*a5 b:=by
 apply fL Q M N k 0 a b t
 intro n _
 exact⟨x _,by simpa only[zero_add]using n.isLt.trans_le hk⟩
theorem fu (X:ℕ) (F:ℕ->ℕ->Y):
  (∑n∈B 1 X,∑p∈n.divisorsAntidiagonal,F p.1 p.2)=
   ∑d∈B 1 X,∑m∈B 1 (X/d),F d m:=by
 rw[qd,qd]
 apply q5 (fun x _=>(⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 ·rintro⟨n,d,m⟩ hx
  obtain⟨hn,a1⟩:=Finset.mem_sigma.mp hx
  obtain⟨b4,d0⟩:=Finset.mem_Icc.mp hn
  obtain⟨a1,b3⟩:=Nat.mem_divisorsAntidiagonal.mp a1
  dsimp only at b4 d0 a1 b3
  have hd:0<d:=by
   by_contra hh
   have he:d=0:=by omega
   simp only[he,zero_mul]at a1
   omega
  have hm:0< m:=by
   by_contra hh
   have he:m=0:=by omega
   simp only[he,mul_zero]at a1
   omega
  exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd,by nlinarith⟩,
   Finset.mem_Icc.mpr ⟨hm,(ť hd).mpr (by nlinarith)⟩⟩
 ·rintro⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
  have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
  have hd:d=d':=congrArg rR hv
  have hm:m=m':=congrArg rS hv
  have hn:d*m=n:=(Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
  have b2:d'*m'=n':=(Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy).2).1
  subst d';subst m'
  have d1:n=n':=hn.symm.trans b2
  cases d1;rfl
 ·rintro⟨d,m⟩ hy
  obtain⟨hd,hm⟩:=Finset.mem_sigma.mp hy
  obtain⟨a2,d2⟩:=Finset.mem_Icc.mp hd
  obtain⟨e3,b1⟩:=Finset.mem_Icc.mp hm
  refine⟨⟨d*m,(d,m)⟩,?_,rfl⟩
  exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
   by have h:m*d<=X:=(ť a2).mp b1;nlinarith⟩,
   Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 ·intro x _;rfl
noncomputable def ab {q:ℕ} (X:ℕ) (f:ArithmeticFunction Á)
  (χ:O Y q):Y:=
 ∑n∈B 1 X,(f n:Y)*χ (n:ZMod q)
theorem bS {q:ℕ} (X:ℕ)
  (f g:ArithmeticFunction Á) (χ:O Y q):
  ab X (f*g) χ=
   ∑d∈B 1 X,(f d:Y)*χ (d:ZMod q)*
    (∑m∈B 1 (X/d),(g m:Y)*χ (m:ZMod q)):=by
 unfold ab
 calc
  _=∑n∈B 1 X,∑p∈n.divisorsAntidiagonal,
    (f p.1:Y)*χ (p.1:ZMod q)*((g p.2:Y)*χ (p.2:ZMod q)):=by
   apply Ã rfl
   intro n _
   rw[ù]
   push_cast
   rw[z]
   apply Ã rfl
   intro p hp
   have he:p.1*p.2=n:=(Nat.mem_divisorsAntidiagonal.mp hp).1
   rw[←he,ż,map_mul]
   ring
  _=_:=by
   rw[fu X (fun d m=>(f d:Y)*χ (d:ZMod q)*((g m:Y)*χ (m:ZMod q)))]
   simp only[Z,mul_assoc]
@[simp]theorem h7 {q:ℕ} (X:ℕ)
  (f g:ArithmeticFunction Á) (χ:O Y q):
  ab X (f+g) χ=ab X f χ+ab X g χ:=by
 simp[ab,qT,add_mul,Ê]
@[simp]theorem h9 {q:ℕ} (X:ℕ)
  (f g:ArithmeticFunction Á) (χ:O Y q):
  ab X (f-g) χ=ab X f χ-ab X g χ:=by
 unfold ab
 rw[←ý]
 apply Ã rfl
 intro n _
 change((f n-g n:Á):Y)*χ (n:ZMod q)=_
 push_cast
 ring
theorem ie {q:ℕ} (X U V:ℕ) (χ:O Y q):
  ab X D χ=
   ab X (a3 U D) χ+
   ab X (a3 V A*Ķ) χ-
   ab X (a3 V A*
    a3 U D*t) χ+
   ab X ((A-a3 V A)*
    ak U) χ:=by
 have h:=congrArg (fun f=>ab X f χ) (kv U V)
 simpa only[h7,h9,ak,mul_assoc]using h
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem d8 {N:ℕ} (a:Fin N->Y) {A:Á}
  (hA:0<=A) (ha:∀n,‖a n‖ <=A):a5 a<=J N*A:=by
 have hh:a5 a^2<=(N:Á)*A^2:=by
  rw[bA]
  calc
   _<=∑_n:Fin N,A^2:=H (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
   _=_:=by simp
 have hs:(J (N:Á))^2=(N:Á):=ã (V _)
 apply(sq_le_sq₀ (aO _) (mul_nonneg (s _) hA)).mp
 simpa only[mul_pow,hs]using hh
noncomputable def aV (V M:ℕ):Fin M->Y:=
 fun m=>if V< m.val then(A m.val:Y)else 0
noncomputable def b5 (U N:ℕ):Fin N->Y:=
 fun n=>(ak U n.val:Y)
theorem gN (V M:ℕ) (m:Fin M):
  ‖aV V M m‖ <=1:=by
 unfold aV
 split_ifs
 ·rw[rU]
  exact_mod_cast(ė (n:=m.val))
 ·simp
theorem gO (V M:ℕ):
  a5 (aV V M)<=J M:=by
 simpa only[mul_one]using d8 (aV V M)
  zero_le_one (gN V M)
theorem gw (U N:ℕ) (n:Fin N):
  ‖b5 U N n‖ <=C N:=by
 rw[b5,m,Q,
  abs_of_nonneg (fS _ _)]
 exact(fR _ _).trans (aB n.isLt.le)
theorem gx (U N:ℕ):
  a5 (b5 U N)<=J N*C N:=by
 apply d8 _ _ (gw U N)
 simpa using aB (x N)
theorem iC (Q X U V M N k:ℕ) (hk:N<=2^k)
  (p:Fin M->Prop) (r:Fin N->Prop):
  ah Q (fun _ χ=>‖aq
   (a6 p (aV V M))
   (a6 r (b5 U N)) (fun m=>X/m.val+1) χ‖)<=
   ((k:Á)+1)*aM Q M N*J M*(J N*C N):=by
 have h:=gM Q M N k hk
  (a6 p (aV V M))
  (a6 r (b5 U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0<=((k:Á)+1)*aM Q M N:=
  mul_nonneg (by positivity) (bU _ _ _)
 apply mul_le_mul
 ·exact À
   ((bP _ _).trans (gO _ _)) hC
 ·exact(bP _ _).trans (gx _ _)
 ·exact aO _
 ·exact mul_nonneg hC (s _)
theorem bH {E:Type*} [AddCommMonoid E]
  (F:ℕ->E) (hF:F 0=0) (N:ℕ):
  (∑n∈B 1 N,F n)=∑n∈M (N+1),F n:=by
 apply oA
 ·intro n hn
  have h:=Finset.mem_Icc.mp hn
  exact Finset.mem_range.mpr (by omega)
 ·intro n hn a1
  have h:=Finset.mem_range.mp hn
  have hh:¬(1<=n/\n<=N):=by simpa using a1
  have he:n=0:=by omega
  simpa[he]using hF
theorem dx {E:Type*} [AddCommMonoid E]
  (F:ℕ->E) {N K:ℕ} (hK:K<=N):
  (∑n∈M (N+1),if n<K+1 then F n else 0)=
   ∑n∈M (K+1),F n:=by
 rw[←Ì]
 congr 1
 ext n
 simp only[Ä,qw]
 omega
theorem eQ {q:ℕ} (X:ℕ)
  (f g:ArithmeticFunction Á) (χ:O Y q):
  ab X (f*g) χ=
   aq (fun m:Fin (X+1)=>(f m.val:Y))
    (fun n:Fin (X+1)=>(g n.val:Y)) (fun m=>X/m.val+1) χ:=by
 rw[bS]
 rw[bH (fun d=>(f d:Y)*χ (d:ZMod q)*
  (∑m∈B 1 (X/d),(g m:Y)*χ (m:ZMod q))) (by simp)]
 have he:aq (fun m:Fin (X+1)=>(f m.val:Y))
   (fun n:Fin (X+1)=>(g n.val:Y)) (fun m=>X/m.val+1) χ=
   ∑m∈M (X+1),∑n∈M (X+1),
    if n<X/m+1 then(f m:Y)*(g n:Y)*χ (m:ZMod q)*χ (n:ZMod q)else 0:=by
  unfold aq
  trans∑m:Fin (X+1),∑n∈M (X+1),
   if n<X/m.val+1 then(f m.val:Y)*(g n:Y)*χ (m.val:ZMod q)*χ (n:ZMod q)else 0
  ·apply Ã rfl
   intro m _
   exact Ú (fun n:ℕ=>
    if n<X/m.val+1 then(f m.val:Y)*(g n:Y)*χ (m.val:ZMod q)*χ (n:ZMod q)else 0) _
  ·exact Ú (fun m:ℕ=>∑n∈M (X+1),
    if n<X/m+1 then(f m:Y)*(g n:Y)*χ (m:ZMod q)*χ (n:ZMod q)else 0) _
 rw[he]
 apply Ã rfl
 intro m _
 rw[bH (fun n=>(g n:Y)*χ (n:ZMod q)) (by simp)]
 rw[←dx (fun n=>(g n:Y)*χ (n:ZMod q)) (Ļ X m)]
 rw[Z]
 apply Ã rfl
 intro n _
 split_ifs<;>ring
theorem dL {q:ℕ} (X U V:ℕ) (χ:O Y q):
  ab X
   ((A-a3 V A)*
    ak U) χ=
   aq (aV V (X+1))
    (b5 U (X+1)) (fun m=>X/m.val+1) χ:=by
 rw[eQ]
 congr 1
 funext m
 change(((A m.val:Á)-
  (if m.val<=V then(A m.val:Á)else 0):Á):Y)=_
 by_cases hm:m.val<=V
 ·simp[aV,hm,not_lt_of_ge hm]
 ·simp[aV,hm,lt_of_not_ge hm]
noncomputable def aT (X:ℕ) (f:ArithmeticFunction Á):Á:=
 ∑n∈B 1 X,|f n|
theorem gA {q:ℕ} (X:ℕ)
  (f:ArithmeticFunction Á) (χ:O Y q):
  ‖ab X f χ‖ <=aT X f:=by
 apply(norm_sum_le _ _).trans
 apply H
 intro n _
 rw[norm_mul,m,Q]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
theorem cq (X D:ℕ) (f:ArithmeticFunction Á) {A:Á}
  (hA:0<=A) (hf:∀n∈B 1 D,|f n| <=A):
  aT X (a3 D f)<=(D:Á)*A:=by
 have he:aT X (a3 D f)=
   ∑n∈(B 1 X).filter (fun n=>n<=D),|f n| :=by
  simp only[aT,bo,Ì]
  apply Ã rfl
  intro n _
  split_ifs<;>simp
 rw[he]
 have hs:(B 1 X).filter (fun n=>n<=D)⊆B 1 D:=by
  intro n hn
  obtain⟨hn,a1⟩:=Finset.mem_filter.mp hn
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,a1⟩
 calc
  _<=∑_n∈(B 1 X).filter (fun n=>n<=D),A:=
   H (fun n hn=>hf n (hs hn))
  _=(((B 1 X).filter (fun n=>n<=D)).card:Á)*A:=by simp
  _<=(D:Á)*A:=by
   apply Â _ hA
   exact_mod_cast(by simpa using Finset.card_le_card hs)
theorem eS {q:ℕ} (hq:1<q)
  {χ:O Y q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction Á):
  ‖ab X (f*Ķ) χ‖ <=
   aT X f*(2*C (X+1:ℕ)*(J q*(harmonic q:Á))):=by
 rw[bS]
 have he (d:ℕ):(∑n∈B 1 (X/d),
   (Ķ n:Y)*χ (n:ZMod q))=
   ∑n∈M (X/d+1),(C n:Y)*χ (n:ZMod q):=by
  exact bH _ (by simp) _
 simp only[he]
 have h:=iw hq hχ X X (fun d=>(f d:Y))
 simpa only[aT,m,Q]using h
theorem eR {q:ℕ} (hq:1<q)
  {χ:O Y q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction Á):
  ‖ab X (f*(t:ArithmeticFunction Á)) χ‖ <=
   aT X f*(J q*(harmonic q:Á)):=by
 rw[bS]
 have he (d:ℕ):(∑n∈B 1 (X/d),
   ((t:ArithmeticFunction Á) n:Y)*χ (n:ZMod q))=
   ∑n∈M (X/d+1),χ (n:ZMod q):=by
  trans∑n∈B 1 (X/d),χ (n:ZMod q)
  ·apply Ã rfl
   intro n hn
   have a1:n≠0:=by have h:=(Finset.mem_Icc.mp hn).1;omega
   simp[qk,Ş a1]
  ·exact bH _ (by simpa using χ.map_zero' (by omega)) _
 simp only[he]
 have h:=jt hq hχ X X (fun d=>(f d:Y))
 simpa only[aT,m,Q]using h
theorem gB (U V n:ℕ) (f g:ArithmeticFunction Á)
  (hn:U*V<n):(a3 U f*a3 V g) n=0:=by
 rw[ù]
 apply ĝ
 intro p hp
 have he:p.1*p.2=n:=(Nat.mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1<=U
 ·by_cases h2:p.2<=V
  ·have h:=pg h1 h2
   omega
  ·simp[bo,h2]
 ·simp[bo,h1]
theorem g6 (U V n:ℕ):
  |(a3 V (A:ArithmeticFunction Á)*
   a3 U D) n| <=C n:=by
 rw[ù]
 calc
  _<=∑p∈n.divisorsAntidiagonal,
    |a3 V (A:ArithmeticFunction Á) p.1*
     a3 U D p.2| :=ŉ _ _
  _<=∑p∈n.divisorsAntidiagonal,D p.2:=by
   apply H
   intro p _
   rw[abs_mul]
   have hm:|a3 V (A:ArithmeticFunction Á) p.1| <=1:=by
    rw[bo]
    split_ifs
    ·rw[š]
     exact_mod_cast(ė (n:=p.1))
    ·simp
   have hl:|a3 U D p.2| <=
     D p.2:=by
    rw[bo]
    split_ifs
    ·exact(abs_of_nonneg É).le
    ·simp
   exact(mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  _=_:=by
   rw[Nat.sum_divisorsAntidiagonal' (fun _ d=>D d),
    Ğ]
theorem fU (D:ℕ) (f:ArithmeticFunction Á)
  (hf:∀n,D<n->f n=0):a3 D f=f:=by
 ext n
 by_cases hn:n<=D
 ·simp[bo,hn]
 ·simp[bo,hn,hf n (lt_of_not_ge hn)]
theorem jA (X U:ℕ):
  aT X (a3 U D)<=(U:Á)*C U:=by
 apply cq
 ·simpa using aB (x U)
 ·intro n hn
  rw[abs_of_nonneg É]
  exact ArithmeticFunction.vonMangoldt_le_log.trans (aB (Finset.mem_Icc.mp hn).2)
theorem kk (X V:ℕ):
  aT X (a3 V (A:ArithmeticFunction Á))<=V:=by
 have h:=cq X V (A:ArithmeticFunction Á)
  zero_le_one (fun n _=>by
   rw[š]
   exact_mod_cast(ė (n:=n)))
 simpa only[mul_one]using h
theorem ic (X U V:ℕ):
  aT X (a3 V (A:ArithmeticFunction Á)*
   a3 U D)<=(V*U:ℕ)*C (V*U:ℕ):=by
 let f:=a3 V (A:ArithmeticFunction Á)*
  a3 U D
 have he:a3 (V*U) f=f:=
  fU _ _ (fun n hn=>gB V U n _ _ hn)
 change aT X f<=_
 rw[←he]
 apply cq
 ·simpa using aB (x (V*U))
 ·intro n hn
  exact(g6 U V n).trans (aB (Finset.mem_Icc.mp hn).2)
theorem iY {q:ℕ} (hq:1<q)
  {χ:O Y q} (hχ:χ.IsPrimitive) (X U V:ℕ):
  ‖ab X D χ‖ <=
   (U:Á)*C U+
   (V:Á)*(2*C (X+1:ℕ)*(J q*(harmonic q:Á)))+
   ((V*U:ℕ)*C (V*U:ℕ))*(J q*(harmonic q:Á))+
   ‖aq (aV V (X+1))
    (b5 U (X+1)) (fun m=>X/m.val+1) χ‖ :=by
 have hH:0<=(harmonic q:Á):=by exact_mod_cast(harmonic_pos (by omega:q≠0)).le
 have hK:0<=J q*(harmonic q:Á):=mul_nonneg (s _) hH
 have hL:0<=(2:Á)*C (X+1:ℕ)*(J q*(harmonic q:Á)):=
  mul_nonneg (mul_nonneg (by norm_num) (â (by exact_mod_cast(show 1<=X+1 by omega)))) hK
 have h0:=(gA X (a3 U D) χ).trans
  (jA X U)
 have h1:=(eS hq hχ X
  (a3 V (A:ArithmeticFunction Á))).trans
   (Â (kk X V) hL)
 have h2:=(eR hq hχ X
  (a3 V (A:ArithmeticFunction Á)*
   a3 U D)).trans
   (Â (ic X U V) hK)
 rw[ie,dL]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact(norm_add_le _ _).trans (add_le_add h0 h1)
noncomputable def aJ {q:ℕ} (X D E:ℕ)
  (a b:ℕ->Y) (χ:O Y q):Y:=
 ∑m∈oX D E,a m*χ (m:ZMod q)*
  (∑n∈M (X/m+1),b n*χ (n:ZMod q))
theorem i0 {q:ℕ} (X D E:ℕ) (hD:0<D)
  (a b:ℕ->Y) (χ:O Y q):
  aJ X D E a b χ=
   aq (a6 (fun m:Fin E=>D<= m.val) (fun m=>a m.val))
    (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:=by
 classical
 have hf:(M E).filter (fun m=>D<= m)=oX D E:=by
  ext m
  simp only[Ä,qw,q6]
  omega
 have he:aq
   (a6 (fun m:Fin E=>D<= m.val) (fun m=>a m.val))
   (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
   ∑m∈M E,∑n∈M (X/D+1),
    if n<X/m+1 then(if D<= m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q)else 0:=by
  unfold aq a6
  trans∑m:Fin E,∑n∈M (X/D+1),
   if n<X/m.val+1 then(if D<= m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q)else 0
  ·apply Ã rfl
   intro m _
   by_cases hm:D<= m.val<;>
    simpa only[hm,ite_true,ite_false]using
     (Ú (fun n:ℕ=>
      if n<X/m.val+1 then(if D<= m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q)else 0) (X/D+1))
  ·exact Ú (fun m:ℕ=>∑n∈M (X/D+1),
    if n<X/m+1 then(if D<= m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q)else 0) _
 rw[he]
 unfold aJ
 rw[←hf,Ì]
 apply Ã rfl
 intro m _
 by_cases hm:D<= m
 ·simp only[hm,ite_true]
  rw[←dx (fun n=>b n*χ (n:ZMod q)) (pI hm hD)]
  rw[Z]
  apply Ã rfl
  intro n _
  split_ifs<;>ring
 ·simp[hm]
theorem k4 {A:Type*} [AddCommMonoid A] (F:ℕ->A) (k:ℕ):
  (∑m∈oX 1 (2^k),F m)=
   ∑j∈M k,∑m∈oX (2^j) (2^(j+1)),F m:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[Ń,←ih,Finset.sum_Ico_consecutive]
  ·exact one_le_pow₀ (by omega)
  ·exact pow_le_pow_right₀ (by omega) (qI k)
theorem gW (Q X U V D E k:ℕ) (hD:0<D)
  (hk:X/D+1<=2^k):
  ah Q (fun _ χ=>‖aJ X D E
   (fun m=>if V< m then(A m:Y)else 0)
   (fun n=>(ak U n:Y)) χ‖)<=
   ((k:Á)+1)*aM Q E (X/D+1)*J E*
    (J ((X/D+1:ℕ):Á)*C ((X/D+1:ℕ):Á)):=by
 have h:=iC Q X U V E (X/D+1) k hk
  (fun m=>D<= m.val) (fun _=>True)
 have hr:a6 (fun _:Fin (X/D+1)=>True)
   (b5 U (X/D+1))=b5 U (X/D+1):=by
  funext n
  simp[a6]
 rw[hr]at h
 have he:(fun(_q:Fin Q) (χ:O Y (_q.val+1))=>‖aJ X D E
   (fun m=>if V< m then(A m:Y)else 0)
   (fun n=>(ak U n:Y)) χ‖)=
   (fun(_q:Fin Q) (χ:O Y (_q.val+1))=>‖aq
    (a6 (fun m:Fin E=>D<= m.val) (aV V E))
    (b5 U (X/D+1)) (fun m=>X/m.val+1) χ‖):=by
  funext q χ
  rw[i0 X D E hD]
  rfl
 rw[he]
 exact h
theorem jr {q:ℕ} (X E:ℕ) (hE:X+1<=E)
  (a b:ℕ->Y) (hb:b 0=0) (χ:O Y q):
  aJ X 1 (X+1) a b χ=aJ X 1 E a b χ:=by
 unfold aJ
 apply oA
 ·intro m hm
  exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
   ((Finset.mem_Ico.mp hm).2).trans_le hE⟩
 ·intro m hm a1
  have hx:X< m:=by
   have h:=Finset.mem_Ico.mp hm
   have hh:¬(1<= m/\m<X+1):=by simpa only[q6]using a1
   omega
  simp[qx hx,hb]
theorem eT {q:ℕ} (X k:ℕ)
  (hk:X+1<=2^k) (f g:ArithmeticFunction Á) (χ:O Y q):
  ab X (f*g) χ=
   ∑j∈M k,aJ X (2^j) (2^(j+1))
    (fun m=>(f m:Y)) (fun n=>(g n:Y)) χ:=by
 rw[bS]
 have he:(∑m∈B 1 X,(f m:Y)*χ (m:ZMod q)*
   ∑n∈B 1 (X/m),(g n:Y)*χ (n:ZMod q))=
   aJ X 1 (X+1) (fun m=>(f m:Y)) (fun n=>(g n:Y)) χ:=by
  unfold aJ
  rw[show oX 1 (X+1)=B 1 X by ext m;simp]
  apply Ã rfl
  intro m _
  rw[bH (fun n=>(g n:Y)*χ (n:ZMod q)) (by simp)]
 rw[he,jr X (2^k) hk _ _ (by simp)]
 exact k4 _ k
theorem jz {q:ℕ} (X U V k:ℕ) (hk:X+1<=2^k)
  (χ:O Y q):
  ab X
   ((A-a3 V A)*
    ak U) χ=
   ∑j∈M k,aJ X (2^j) (2^(j+1))
    (fun m=>if V< m then(A m:Y)else 0)
    (fun n=>(ak U n:Y)) χ:=by
 rw[eT X k hk]
 have hf:(fun m=>(((A-
    a3 V A):ArithmeticFunction Á) m:Y))=
   (fun m=>if V< m then(A m:Y)else 0):=by
  funext m
  change(((A m:Á)-
   (if m<=V then(A m:Á)else 0):Á):Y)=_
  by_cases hm:m<=V
  ·simp[hm,not_lt_of_ge hm]
  ·simp[hm,lt_of_not_ge hm]
 rw[hf]
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem i6 {ι:Type*} (Q:ℕ) (s:Ç ι)
  (f:ι->(q:Fin Q)->O Y (q.val+1)->Á):
  ah Q (fun q χ=>∑i∈s,f i q χ)=
   ∑i∈s,ah Q (f i):=by
 induction s using Finset.cons_induction with
 | empty=>simp[ah]
 | cons a s ha ih=>
  simp only[Finset.sum_cons,bW,ih]
theorem fM {q:ℕ} (X U V D E:ℕ)
  (hE:E<=V+1) (χ:O Y q):
  aJ X D E
   (fun m=>if V< m then(A m:Y)else 0)
   (fun n=>(ak U n:Y)) χ=0:=by
 apply ĝ
 intro m hm
 have h:=Finset.mem_Ico.mp hm
 have hn:¬V< m:=by omega
 simp[hn]
theorem fA {q:ℕ} (X U V D E:ℕ)
  (hD:0<D) (hU:X/D<=U) (χ:O Y q):
  aJ X D E
   (fun m=>if V< m then(A m:Y)else 0)
   (fun n=>(ak U n:Y)) χ=0:=by
 apply ĝ
 intro m hm
 have a2:D<= m:=(Finset.mem_Ico.mp hm).1
 have b1:X/m<=U:=(pI a2 hD).trans hU
 have hz:(∑n∈M (X/m+1),(ak U n:Y)*χ (n:ZMod q))=0:=by
  apply ĝ
  intro n hn
  have a1:n<=U:=by have h:=Finset.mem_range.mp hn;omega
  simp[fp a1]
 rw[hz,mul_zero]
theorem gP {q:ℕ} (X U V k:ℕ) (hk:X+1<=2^k)
  (χ:O Y q):
  ab X
   ((A-a3 V A)*
    ak U) χ=
   ∑j∈(M k).filter (fun j=>V+1<2^(j+1)/\U<X/2^j),
    aJ X (2^j) (2^(j+1))
     (fun m=>if V< m then(A m:Y)else 0)
     (fun n=>(ak U n:Y)) χ:=by
 rw[jz X U V k hk]
 symm
 apply oA (ð _ _)
 intro j hj a1
 have a2:¬(V+1<2^(j+1)/\U<X/2^j):=by
  simpa only[Ä,hj,true_and]using a1
 by_cases hl:V+1<2^(j+1)
 ·exact fA X U V (2^j) (2^(j+1))
   (pow_pos (by omega) _) (by omega) χ
 ·exact fM X U V (2^j) (2^(j+1)) (by omega) χ
theorem ig (Q X U V k:ℕ) (hk:X+1<=2^k):
  ah Q (fun _ χ=>‖ab X
   ((A-a3 V A)*
    ak U) χ‖)<=
   ∑j∈(M k).filter (fun j=>V+1<2^(j+1)/\U<X/2^j),
    ((k:Á)+1)*aM Q (2^(j+1)) (X/2^j+1)*
     J ((2^(j+1):ℕ):Á)*
      (J ((X/2^j+1:ℕ):Á)*C ((X/2^j+1:ℕ):Á)):=by
 have h:=cZ (Q:=Q)
  (f:=fun _ χ=>‖ab X
   ((A-a3 V A)*
    ak U) χ‖)
  (g:=fun _ χ=>∑j∈(M k).filter (fun j=>V+1<2^(j+1)/\U<X/2^j),
   ‖aJ X (2^j) (2^(j+1))
    (fun m=>if V< m then(A m:Y)else 0)
    (fun n=>(ak U n:Y)) χ‖) (fun _ χ=>by
     rw[gP X U V k hk]
     exact norm_sum_le _ _)
 rw[i6]at h
 apply h.trans
 apply H
 intro j _
 exact gW Q X U V (2^j) (2^(j+1)) k
  (pow_pos (by omega) _) ((ĩ (Ļ _ _) 1).trans hk)
theorem di {a b:Á} (ha:0<=a) (hb:0<=b):
  J (a+b)<=J a+J b:=by
 apply(sq_le_sq₀ (s _) (add_nonneg (s _) (s _))).mp
 rw[ã (add_nonneg ha hb)]
 nlinarith[ã ha,ã hb,s a,s b]
theorem j0 {m n z:Á} (hm:0<= m) (hn:0<=n) (hz:0<=z):
  (J (m+z)*J (n+z))*J m*J n<=
   m*n+J z*(m*J n+n*J m)+z*J m*J n:=by
 have h:=mul_le_mul (di hm hz) (di hn hz)
  (s _) (by positivity:0<=J m+J z)
 calc
  _<=((J m+J z)*(J n+J z))*J m*J n:=
   Â (Â h (s _)) (s _)
  _=(J m)^2*(J n)^2+
    J z*((J m)^2*J n+(J n)^2*J m)+
    (J z)^2*J m*J n:=by ring
  _=_:=by rw[ã hm,ã hn,ã hz]
theorem cw {a b x:Á} (ha:0<=a) (hb:0<=b)
  (hx:0<=x) (hab:a*b<=4*x):
  J a*J b<=2*J x:=by
 apply(sq_le_sq₀ (by positivity) (by positivity)).mp
 rw[mul_pow,mul_pow,ã ha,ã hb,ã hx]
 norm_num
 exact hab
theorem g4 {m n x t z:Á}
  (hm:0<= m) (hn:0<=n) (hx:0<=x) (ht:0<t) (hz:0<=z)
  (a2:m*n<=4*x) (b2:m*t<=4*x) (b3:n*t<=4*x):
  (J (m+z)*J (n+z))*J m*J n<=
   4*x+J z*(8*x/J t)+z*(2*J x):=by
 have a1:=cw hm hn hx a2
 have b4:=cw hm ht.le hx b2
 have d0:=cw hn ht.le hx b3
 have b1:(m*J n+n*J m)*J t<=8*x:=by
  calc
   _=(J m*J n)*
     (J m*J t+J n*J t):=by
    calc
     _=((J m)^2*J n+(J n)^2*J m)*J t:=by
      rw[ã hm,ã hn]
     _=_:=by ring
   _<=(2*J x)*(4*J x):=
    mul_le_mul a1 (by linarith) (by positivity) (by positivity)
   _=_:=by nlinarith[ã hx]
 have hc:m*J n+n*J m<=8*x/J t:=
  (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr b1
 apply(j0 hm hn hz).trans
 simpa only[mul_assoc]using
  (add_le_add (add_le_add a2 (À hc (s _)))
   (À a1 hz))
theorem iB (X T j:ℕ)
  (a2:T+1<2^(j+1)) (b1:T<X/2^j):
  (2^(j+1))*(X/2^j+1)<=4*X/\
  (2^(j+1))*(T+1)<=4*X/\(X/2^j+1)*(T+1)<=4*X:=by
 have hD:0<2^j:=pow_pos (by omega) _
 have b2:(T+1)*2^j<=X:=(ť hD).mp (by omega)
 have hX:2^j<=X:=by nlinarith
 have hdiv:=Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:=by rw[pow_succ];omega
 have a1:(2^(j+1))*(X/2^j+1)<=4*X:=by rw[hpow];nlinarith
 refine⟨a1,?_,?_⟩
 ·rw[hpow]
  nlinarith
 ·exact(pJ (X/2^j+1) a2.le).trans (by simpa only[Nat.mul_comm]using a1)
noncomputable def b9 (Q X T:ℕ):Á:=
 let z:Á:=(Q:Á)^2*(harmonic (Q^2):Á)
 4*(X:Á)+J z*(8*(X:Á)/J (T+1:ℕ))+z*(2*J X)
theorem bO (n:ℕ):0<=(harmonic n:Á):=by
 by_cases hn:n=0
 ·simp[hn]
 ·exact_mod_cast(harmonic_pos hn).le
theorem d5 (Q X T:ℕ):0<=b9 Q X T:=by
 have hh:=bO (Q^2)
 unfold b9
 positivity
theorem gy (Q X T j:ℕ)
  (a2:T+1<2^(j+1)) (a1:T<X/2^j):
  aM Q (2^(j+1)) (X/2^j+1)*
   J ((2^(j+1):ℕ):Á)*J ((X/2^j+1:ℕ):Á)<=
    b9 Q X T:=by
 obtain⟨b1,b2,b3⟩:=iB X T j a2 a1
 apply g4 (V _) (V _)
  (V _) (by positivity) (mul_nonneg (sq_nonneg _) (bO _))
 ·exact_mod_cast b1
 ·exact_mod_cast b2
 ·exact_mod_cast b3
theorem fN (Q X T k:ℕ) (hk:X+1<=2^k):
  ah Q (fun _ χ=>‖ab X
   ((A-a3 T A)*
    ak T) χ‖)<=
   (k:Á)*((k:Á)+1)*b9 Q X T*C (X+1:ℕ):=by
 apply(ig Q X T T k hk).trans
 let K:=((k:Á)+1)*b9 Q X T*C (X+1:ℕ)
 have hK:0<=K:=mul_nonneg
  (mul_nonneg (by positivity) (d5 _ _ _))
   (â (by exact_mod_cast(show 1<=X+1 by omega)))
 apply le_trans (b:=∑_j∈(M k).filter (fun j=>T+1<2^(j+1)/\T<X/2^j),K)
 ·apply H
  intro j hj
  obtain⟨hl,hr⟩:=(Finset.mem_filter.mp hj).2
  have hb:=gy Q X T j hl hr
  have a2:C ((X/2^j+1:ℕ):Á)<=C (X+1:ℕ):=
   aB (ĩ (Ļ _ _) 1)
  have a1:0<=C ((X/2^j+1:ℕ):Á):=
   â (by exact_mod_cast(show 1<=X/2^j+1 by omega))
  calc
   _=((k:Á)+1)*(aM Q (2^(j+1)) (X/2^j+1)*
     J ((2^(j+1):ℕ):Á)*J ((X/2^j+1:ℕ):Á))*
      C ((X/2^j+1:ℕ):Á):=by ring
   _<=K:=mul_le_mul (À hb (by positivity)) a2 a1
    (mul_nonneg (by positivity) (d5 _ _ _))
 ·rw[ê,nsmul_eq_mul]
  have hc:(((M k).filter (fun j=>T+1<2^(j+1)/\T<X/2^j)).card:Á)<=k:=by
   exact_mod_cast(ń (M k) _).trans_eq (os k)
  exact(Â hc hK).trans_eq (by dsimp [K];ring)
theorem f9 {Q:ℕ}
  {f g:(q:Fin Q)->O Y (q.val+1)->Á}
  (h:∀q χ,χ.IsPrimitive->f q χ<=g q χ):
  ah Q f<=ah Q g:=by
 apply H
 intro q _
 apply À _ (by positivity)
 apply H
 intro χ hχ
 exact h q χ (Finset.mem_filter.mp hχ).2
theorem fq (Q:ℕ) {A:Á} (hA:0<=A):
  ah Q (fun _ _=>A)<=(Q:Á)^2*A:=by
 classical
 calc
  _<=∑_q:Fin Q,(Q:Á)*A:=by
   apply H
   intro q _
   let d:=q.val+1
   have hd:0<d:=by dsimp [d];omega
   let:NeZero d:=⟨by omega⟩
   have b1:0<(d.totient:Á):=by exact_mod_cast Nat.totient_pos.mpr hd
   have a1:n (O Y d)=d.totient:=by
    simpa only[é]using
     á Y d
   have a2:(((y:Ç (O Y d)).filter
     ß).card:Á)<=d.totient:=by
    exact_mod_cast(ń (y:Ç (O Y d)) _).trans_eq
     (by rw[qt,a1])
   change(d:Á)/d.totient*(∑_χ∈(y:Ç (O Y d)).filter
    ß,A)<=_
   rw[ê,nsmul_eq_mul]
   calc
    _<=(d:Á)/d.totient*((d.totient:Á)*A):=
     À (Â a2 hA) (by positivity)
    _=(d:Á)*A:=by field_simp
    _<=(Q:Á)*A:=Â (by exact_mod_cast(show d<=Q by dsimp [d];omega)) hA
  _=_:=by simp;ring
noncomputable def aA (Q X T:ℕ):Á:=
 let K:=J Q*(1+C Q)
 (T:Á)*C T+(T:Á)*(2*C (X+1:ℕ)*K)+
  ((T*T:ℕ)*C (T*T:ℕ))*K
theorem aK (n:ℕ):0<=C (n:Á):=by
 simpa using aB (x n)
theorem bL (Q X T:ℕ):0<=aA Q X T:=by
 have hQ:=aK Q
 have hT:=aK T
 have hX:=aK (X+1)
 have a1:=aK (T*T)
 unfold aA
 positivity
theorem dZ {q Q:ℕ} (a1:q<=Q):
  J q*(harmonic q:Á)<=J Q*(1+C Q):=by
 apply mul_le_mul (Ă (by exact_mod_cast a1))
  ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (aB a1)))
  (bO _) (s _)
theorem fQ {q Q:ℕ} (hq:1<q) (a1:q<=Q)
  {χ:O Y q} (hχ:χ.IsPrimitive) (X T:ℕ):
  ‖ab X D χ‖ <=
   aA Q X T+
   ‖ab X
    ((A-a3 T A)*
     ak T) χ‖ :=by
 rw[dL]
 apply(iY hq hχ X T T).trans
 apply add_le_add_left
 unfold aA
 apply add_le_add
 ·apply add_le_add_right
  exact À (À (dZ a1)
   (mul_nonneg (by norm_num) (aK _))) (V _)
 ·exact À (dZ a1)
   (mul_nonneg (V _) (aK _))
theorem gd (Q X T k:ℕ) (hk:X+1<=2^k):
  ah Q (fun q χ=>if 1<q.val+1 then
   ‖ab X D χ‖ else 0)<=
   (Q:Á)^2*aA Q X T+
    (k:Á)*((k:Á)+1)*b9 Q X T*C (X+1:ℕ):=by
 have h:=f9 (Q:=Q)
  (f:=fun q χ=>if 1<q.val+1 then‖ab X D χ‖ else 0)
  (g:=fun _ χ=>aA Q X T+
   ‖ab X
    ((A-a3 T A)*
     ak T) χ‖) (fun q χ hχ=>by
   by_cases hq:1<q.val+1
   ·rw[if_pos hq]
    exact fQ hq (by omega) hχ X T
   ·rw[if_neg hq]
    exact add_nonneg (bL _ _ _) (norm_nonneg _))
 rw[bW]at h
 exact h.trans (add_le_add (fq _ (bL _ _ _))
  (fN Q X T k hk))
theorem kr {q:ℕ} (hq:1<q) {χ:O Y q}
  (hχ:χ.IsPrimitive):χ≠1:=by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw[pW,he,ş]at hc
 omega
theorem iL {q:ℕ} (X:ℕ) (χ:O Y q):
  aU (X:Á) χ=ab X D χ:=by
 have he:P 0 X=B 1 X:=by ext n;simp;omega
 simp only[aU,ab,Ā,he,mul_comm]
theorem fa (X:ℕ) {q:ℕ} (hq:1<q):
  ai (X:Á) q=
   ∑χ∈(y:Ç (O Y q)).filter ß,
    ‖ab X D χ‖ :=by
 apply Ã rfl
 intro χ hχ
 rw[ag,if_neg (kr hq (Finset.mem_filter.mp hχ).2),
  sub_zero,iL]
theorem je {A:Type*} [AddCommMonoid A] (F:ℕ->A) (Q:ℕ):
  (∑d∈B 1 Q,F d)=∑q:Fin Q,F (q.val+1):=by
 classical
 apply q5 (fun d hd=>(⟨d-1,by have h:=Finset.mem_Icc.mp hd;omega⟩:Fin Q))
 ·intro d hd
  exact Ő _
 ·intro a ha b hb he
  have hh:=congrArg Fin.val he
  have h1:=Finset.mem_Icc.mp ha
  have h2:=Finset.mem_Icc.mp hb
  dsimp at hh
  omega
 ·intro q _
  refine⟨q.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  apply sL
  simp
 ·intro d hd
  have h:=Finset.mem_Icc.mp hd
  simp only[show d-1+1=d by omega]
theorem fl (Q X T k R:ℕ) (hR:1<=R)
  (hk:X+1<=2^k):
  (R:Á)*(∑d∈P R Q,ai (X:Á) d/(d.totient:Á))<=
   (Q:Á)^2*aA Q X T+
    (k:Á)*((k:Á)+1)*b9 Q X T*C (X+1:ℕ):=by
 have hf:(B 1 Q).filter (fun d=>R<d)=P R Q:=by
  ext d
  simp only[Ä,oe,ğ]
  omega
 have he:(∑d∈P R Q,ai (X:Á) d/(d.totient:Á))=
   ∑q:Fin Q,if R<q.val+1 then ai (X:Á) (q.val+1)/((q.val+1).totient:Á)else 0:=by
  rw[←hf,Ì,je]
 rw[he,Z]
 apply le_trans (b:=ah Q (fun q χ=>if 1<q.val+1 then
  ‖ab X D χ‖ else 0))
 ·apply H
  intro q _
  by_cases hq:R<q.val+1
  ·have a1:1<q.val+1:=by omega
   simp only[if_pos hq,if_pos a1]
   rw[←fa X a1]
   have a2:(R:Á)<=q.val+1:=by exact_mod_cast hq.le
   calc
    _<=((q.val+1:ℕ):Á)*(ai (X:Á) (q.val+1)/((q.val+1).totient:Á)):=
     Â (by exact_mod_cast hq.le)
      (div_nonneg (df _ _) (V _))
    _=_:=by ring
  ·simp only[if_neg hq,mul_zero]
   apply mul_nonneg (by positivity)
   apply Ô
   intro χ _
   split_ifs<;>positivity
 ·exact gd Q X T k hk
theorem jg {Q P:ℕ} (a1:Q<=P) (X T:ℕ):
  aA Q X T<=aA P X T:=by
 have hK:J Q*(1+C Q)<=J P*(1+C P):=
  mul_le_mul (Ă (by exact_mod_cast a1))
   (add_le_add le_rfl (aB a1))
   (by have h:=aK Q;positivity) (s _)
 unfold aA
 exact add_le_add (add_le_add le_rfl
  (À (À hK
   (mul_nonneg (by norm_num) (aK _))) (V _)))
  (À hK (mul_nonneg (V _) (aK _)))
noncomputable def aI (Q:ℕ):Á:=1+C (Q^2:ℕ)
theorem ch (Q:ℕ):0<aI Q:=by
 unfold aI
 have h:=aK (Q^2)
 linarith
theorem jm {q Q:ℕ} (a1:q<=Q):
  (harmonic (q^2):Á)<=aI Q:=by
 exact(harmonic_le_one_add_log _).trans
  (add_le_add le_rfl (aB (Ŷ a1 2)))
noncomputable def aH (Q X T R k:ℕ):Á:=
 2*(Q:Á)*aA Q X T+
  ((k:Á)*((k:Á)+1)*C (X+1:ℕ))*
   (4*(X:Á)/(R:Á)+16*J (aI Q)*(X:Á)/J (T+1:ℕ)+
    4*(Q:Á)*aI Q*J X)
theorem g0 (Q X T R k:ℕ):
  0<=aH Q X T R k:=by
 have hs:=bL Q X T
 have hh:=(ch Q).le
 have hl:=aK (X+1)
 unfold aH
 positivity
theorem gv (Q X T D:ℕ) (hD:1<=D) (hQ:2*D<=Q):
  b9 (2*D) X T<=(D:Á)*
   (4*(X:Á)/(D:Á)+16*J (aI Q)*(X:Á)/J (T+1:ℕ)+
    4*(Q:Á)*aI Q*J X):=by
 let H:=aI Q
 have hH:0<=H:=(ch Q).le
 have b1:0<(D:Á):=by exact_mod_cast(show 0<D by omega)
 have a2:2*(D:Á)<=Q:=by exact_mod_cast hQ
 have hz:((2*D:ℕ):Á)^2*(harmonic ((2*D)^2):Á)<=((2*D:ℕ):Á)^2*H:=
  À (jm hQ) (sq_nonneg _)
 have hs:J (((2*D:ℕ):Á)^2*(harmonic ((2*D)^2):Á))<=
   ((2*D:ℕ):Á)*J H:=by
  apply(Ă hz).trans_eq
  rw[pN (sq_nonneg _),rG (V _)]
 have a1:(((2*D:ℕ):Á)^2*H)*(2*J X)<=
   (D:Á)*(4*(Q:Á)*H*J X):=by
  calc
   _=(2*(D:Á))*(4*(D:Á)*H*J X):=by push_cast;ring
   _<=(Q:Á)*(4*(D:Á)*H*J X):=
    Â a2 (by positivity)
   _=_:=by ring
 unfold b9
 calc
  _<=4*(X:Á)+(((2*D:ℕ):Á)*J H)*(8*(X:Á)/J (T+1:ℕ))+
    ((((2*D:ℕ):Á)^2*H)*(2*J X)):=
   add_le_add (add_le_add le_rfl (Â hs (by positivity)))
    (Â hz (by positivity))
  _<=4*(X:Á)+(((2*D:ℕ):Á)*J H)*(8*(X:Á)/J (T+1:ℕ))+
    (D:Á)*(4*(Q:Á)*H*J X):=add_le_add le_rfl a1
  _=_:=by
   change _=(D:Á)*(4*(X:Á)/(D:Á)+16*J H*(X:Á)/J (T+1:ℕ)+
    4*(Q:Á)*H*J X)
   push_cast
   field_simp
   ring
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem gQ (Q X T k D:ℕ) (hD:1<=D)
  (hQ:2*D<=Q) (hk:X+1<=2^k):
  (∑d∈P D (2*D),ai (X:Á) d/(d.totient:Á))<=
   aH Q X T D k:=by
 have b1:0<(D:Á):=by exact_mod_cast(show 0<D by omega)
 have b3:((2*D:ℕ):Á)<=Q:=by exact_mod_cast hQ
 have b2:(((2*D:ℕ):Á)^2)<=((2*D:ℕ):Á)*(Q:Á):=by
  nlinarith[show(0:Á)<=((2*D:ℕ):Á) from V _]
 have a2:(((2*D:ℕ):Á)^2)*aA (2*D) X T<=
   (D:Á)*(2*(Q:Á)*aA Q X T):=by
  calc
   _<=(((2*D:ℕ):Á)^2)*aA Q X T:=
    À (jg hQ X T) (sq_nonneg _)
   _<=(((2*D:ℕ):Á)*(Q:Á))*aA Q X T:=
    Â b2 (bL _ _ _)
   _=_:=by push_cast;ring
 have a1:=gv Q X T D hD hQ
 have hC:0<=(k:Á)*((k:Á)+1)*C (X+1:ℕ):=by
  have h:=aK (X+1)
  positivity
 have h:=(fl (2*D) X T k D hD hk).trans
  (add_le_add a2 (by
   convert À a1 hC using 1
   ring))
 apply(mul_le_mul_iff_right₀ b1).mp
 convert h using 1
 unfold aH
 ring
theorem eY (Q X T k:ℕ) {R D:ℕ}
  (hR:1<=R) (a1:R<=D):
  aH Q X T D k<=aH Q X T R k:=by
 have hdiv:4*(X:Á)/(D:Á)<=4*(X:Á)/(R:Á):=
  div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast(show 0<R by omega))
   (by exact_mod_cast a1)
 have hC:0<=(k:Á)*((k:Á)+1)*C (X+1:ℕ):=by
  have h:=aK (X+1)
  positivity
 unfold aH
 exact add_le_add le_rfl (À
  (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
theorem kM {A:Type*} [AddCommMonoid A] (F:ℕ->A) (r n:ℕ):
  (∑d∈P (2^r) (2^(r+n)),F d)=
   ∑j∈M n,∑d∈P (2^(r+j)) (2^(r+j+1)),F d:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Ń,←ih]
  exact(Finset.sum_Ioc_consecutive F (show 2^r<=2^(r+n) from
   pow_le_pow_right₀ (by omega) (by omega))
   (show 2^(r+n)<=2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
theorem iU (X T k r n:ℕ) (hk:X+1<=2^k):
  (∑d∈P (2^r) (2^(r+n)),ai (X:Á) d/(d.totient:Á))<=
   (n:Á)*aH (2^(r+n)) X T (2^r) k:=by
 rw[kM]
 calc
  _<=∑_j∈M n,aH (2^(r+n)) X T (2^r) k:=by
   apply H
   intro j hj
   have a1:=Finset.mem_range.mp hj
   have hD:1<=2^(r+j):=one_le_pow₀ (by omega)
   have hpow:2^(r+j+1)=2*2^(r+j):=by rw[pow_succ];omega
   rw[hpow]
   apply(gQ (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
   ·exact eY _ _ _ _ (one_le_pow₀ (by omega))
     (pow_le_pow_right₀ (by omega) (by omega))
   ·rw[←hpow]
    exact pow_le_pow_right₀ (by omega) (by omega)
  _=_:=by simp
theorem eW (X T k r n:ℕ) (hk:X+1<=2^k):
  (∑q∈B 1 (2^(r+n)),(an (X:Á) q:Á))<=
   ((∑d∈B 1 (2^r),ai (X:Á) d/(d.totient:Á))+
    (n:Á)*aH (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):Á)^2+
   ((2^(r+n):ℕ):Á)*(f 2 X:Á)*C (2^(r+n):ℕ):=by
 have hR:2^r<=2^(r+n):=pow_le_pow_right₀ (by omega) (by omega)
 have a1:1<=2^r:=one_le_pow₀ (by omega)
 have he:B 1 (2^(r+n))=B 1 (2^r)∪P (2^r) (2^(r+n)):=by
  ext d
  simp only[oe,qy,ğ]
  omega
 have hd:Disjoint (B 1 (2^r)) (P (2^r) (2^(r+n))):=by
  apply Finset.disjoint_left.mpr
  intro d h1 h2
  have a2:=Finset.mem_Icc.mp h1
  have b1:=Finset.mem_Ioc.mp h2
  omega
 have h:=eV (X:Á) (2^(r+n))
 simp only[Ā]at h
 apply h.trans
 rw[he,qz hd]
 exact add_le_add (Â
  (add_le_add le_rfl (iU X T k r n hk)) (sq_nonneg _)) le_rfl
theorem eP (X T k r n Q:ℕ)
  (hk:X+1<=2^k) (hQ:Q<=2^(r+n)):
  (∑q∈B 1 Q,(an (X:Á) q:Á))<=
   ((∑d∈B 1 (2^r),ai (X:Á) d/(d.totient:Á))+
    (n:Á)*aH (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):Á)^2+
   ((2^(r+n):ℕ):Á)*(f 2 X:Á)*C (2^(r+n):ℕ):=by
 apply le_trans ?_ (eW X T k r n hk)
 apply v
 ·intro q hq
  have h:=Finset.mem_Icc.mp hq
  exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans hQ⟩
 ·intro q _ _
  exact NNReal.coe_nonneg _
theorem j4 (x:Á) (q:ℕ):
  (an x q:Á)<=(an (⌊x⌋₊:Á) q:Á)+
   |x-(⌊x⌋₊:Á)|/(q.totient:Á):=by
 have hb:0<=(an (⌊x⌋₊:Á) q:Á)+|x-(⌊x⌋₊:Á)|/(q.totient:Á):=by
  positivity
 change(an x q:Á)<=
  ((⟨(an (⌊x⌋₊:Á) q:Á)+|x-(⌊x⌋₊:Á)|/(q.totient:Á),hb⟩:NNReal):Á)
 apply NNReal.coe_le_coe.mpr
 apply rl
 intro c hc
 split_ifs with a1
 ·apply NNReal.coe_le_coe.mp
  change|aN D ⌊x⌋₊ q c-x/q.totient| <=_
  calc
   _<=|aN D ⌊x⌋₊ q c-(⌊x⌋₊:Á)/q.totient|+
     |(⌊x⌋₊:Á)/q.totient-x/q.totient| :=abs_sub_le _ _ _
   _<=(an (⌊x⌋₊:Á) q:Á)+|x-(⌊x⌋₊:Á)|/(q.totient:Á):=by
    apply add_le_add (jn ⌊x⌋₊ (Finset.mem_range.mp hc) a1)
    rw[←sub_div,abs_div,abs_of_nonneg (show(0:Á)<=q.totient from V _),abs_sub_comm]
 ·exact bot_le
theorem ia (x:Á) (Q:ℕ):
  (∑q∈B 1 Q,(an x q:Á))<=
   (∑q∈B 1 Q,(an (⌊x⌋₊:Á) q:Á))+
    |x-(⌊x⌋₊:Á)| *(harmonic Q:Á)^2:=by
 apply(H (fun q _=>j4 x q)).trans
 rw[Ê]
 apply add_le_add le_rfl
 calc
  _=|x-(⌊x⌋₊:Á)| *(∑q∈B 1 Q,(1:Á)/(q.totient:Á)):=by
   rw[Z]
   apply Ã rfl
   intro q _
   ring
  _<=_:=À (dj Q) (abs_nonneg _)
theorem f0 {x:Á} (hx:0<=x) (Q:ℕ):
  (∑q∈B 1 Q,(an x q:Á))<=
   (∑q∈B 1 Q,(an (⌊x⌋₊:Á) q:Á))+(harmonic Q:Á)^2:=by
 apply(ia x Q).trans
 apply add_le_add le_rfl
 have h1:0<=x-(⌊x⌋₊:Á):=sub_nonneg.mpr (Ü hx)
 have h2:|x-(⌊x⌋₊:Á)| <=1:=by
  rw[abs_of_nonneg h1]
  have h:=Ñ x
  linarith
 simpa only[one_mul]using Â h2 (sq_nonneg (harmonic Q:Á))
open Filter Topology
def eh:Prop:=
 ∀A B:Á,0<A->0<B->∃M:Á,0<M/\∃x₀:Á,1<x₀/\
  ∀x:Á,x₀<=x->∀d:ℕ,0<d->(d:Á)<=(C x)^B->
   ∀χ:O Y d,χ.IsPrimitive->
    ‖ag x χ‖ <=M*x*(C x)^(-A)
theorem de {x M:Á} (hM:0<=M) {d:ℕ} (hd:0<d)
  (h:∀χ:O Y d,χ.IsPrimitive->‖ag x χ‖ <=M):
  ai x d/(d.totient:Á)<=M:=by
 classical
 let:NeZero d:=⟨by omega⟩
 have a2:0<(d.totient:Á):=by exact_mod_cast Nat.totient_pos.mpr hd
 have a1:n (O Y d)=d.totient:=by
  simpa only[é]using
   á Y d
 apply(div_le_iff₀ a2).mpr
 calc
  _<=∑_χ∈(y:Ç (O Y d)).filter
    ß,M:=by
   exact H (fun χ hχ=>h χ (Finset.mem_filter.mp hχ).2)
  _<=∑_χ:O Y d,M:=
   v (ð _ _) (fun _ _ _=>hM)
  _=_:=by simp[a1,mul_comm]
theorem iZ {x M:Á} (hM:0<=M) (R:ℕ)
  (h:∀d:ℕ,0<d->d<=R->∀χ:O Y d,
   χ.IsPrimitive->‖ag x χ‖ <=M):
  (∑d∈B 1 R,ai x d/(d.totient:Á))<=(R:Á)*M:=by
 calc
  _<=∑_d∈B 1 R,M:=by
   apply H
   intro d hd
   obtain⟨a2,a1⟩:=Finset.mem_Icc.mp hd
   exact de hM (by omega) (h d (by omega) a1)
  _=_:=by simp
noncomputable def aQ (x:Á):ℕ:=f 2 ⌊x⌋₊+1
theorem dO:Monotone aQ:=by
 intro x y a1
 exact ĩ (pX (ph a1)) 1
theorem cy {x:Á} (hx:1<=x):
  x<((2^(aQ x):ℕ):Á)/\((2^(aQ x):ℕ):Á)<=2*x:=by
 have hf:0<⌊x⌋₊:=Nat.floor_pos.mpr hx
 have a1:=Nat.lt_pow_succ_log_self (by norm_num:1<2) ⌊x⌋₊
 have a2:=Ÿ 2 (by omega:⌊x⌋₊≠0)
 constructor
 ·apply(Ñ x).trans_le
  exact_mod_cast a1
 ·unfold aQ
  rw[pow_succ]
  push_cast
  have hh:((2^(f 2 ⌊x⌋₊):ℕ):Á)<=x:=
   (by exact_mod_cast a2:((2^(f 2 ⌊x⌋₊):ℕ):Á)<=⌊x⌋₊).trans
    (Ü (by linarith))
  push_cast at hh
  nlinarith
theorem c1 {X:ℕ} (hX:2<=X):
  C (X+1:ℕ)<=2*C (X:Á):=by
 have hx:(2:Á)<=X:=by exact_mod_cast hX
 calc
  _<=C ((X:Á)^2):=Í (by positivity) (by push_cast;nlinarith)
  _=_:=by rw[Ē];ring
theorem cW {X:ℕ} (hX:2<=X) (hL:1<=C (X:Á)):
  X+1<=2^(aQ (X+1:ℕ))/\
   (aQ (X+1:ℕ):Á)<=6*C (X:Á):=by
 constructor
 ·exact_mod_cast(cy (show(1:Á)<=(X+1:ℕ) by exact_mod_cast(by omega:1<=X+1))).1.le
 ·rw[aQ,Ā]
  push_cast
  have hn:=Real.natLog_le_logb (X+1) 2
  have a1:(1:Á)/2<=C 2:=by linarith[nZ]
  have hd:C (X+1:ℕ)/C 2<=4*C (X:Á):=by
   apply(div_le_iff₀ (ē (by norm_num:(1:Á)<2))).mpr
   have h:=c1 hX
   nlinarith
  norm_num only[Real.logb,pj]at hn
  linarith
theorem ib {Q X T:ℕ} (hX:2<=X)
  (hL:1<=C (X:Á)) (b2:Q<=X)
  (hQ:(Q:Á)<=4*(X:Á)^(1/2:Á))
  (hT:(T:Á)<=(X:Á)^(1/16:Á)):
  aA Q X T<=32*(X:Á)^(3/8:Á)*(C (X:Á))^2:=by
 let x:Á:=X
 let L:Á:=C x
 have a1:1<=x:=by dsimp [x];exact_mod_cast(by omega:1<=X)
 have hx:0<x:=lt_of_lt_of_le zero_lt_one a1
 have d2:0<=L:=by dsimp [L,x];linarith
 have a2:(T:Á)<=x:=hT.trans (by
  simpa only[Ï]using Å a1
   (by norm_num:(1/16:Á)<=1))
 have b4:C (T:Á)<=L:=aB (by change(T:Á)<=(X:Á)at a2;exact_mod_cast a2)
 have e4:C (Q:Á)<=L:=aB b2
 have d1:C (X+1:ℕ)<=2*L:=c1 hX
 have b1:J Q<=2*x^(1/4:Á):=by
  apply(Ă hQ).trans_eq
  rw[pN (by norm_num:(0:Á)<=4),ă,
   ă,←Ī hx.le]
  norm_num
 have hK:J Q*(1+C Q)<=4*x^(1/4:Á)*L:=by
  calc
   _<=(2*x^(1/4:Á))*(2*L):=mul_le_mul b1 (by dsimp [L,x]at*;linarith)
    (by have hh:=aK Q;linarith) (by positivity)
   _=_:=by ring
 have ew:((T*T:ℕ):Á)<=x^(1/8:Á):=by
  calc
   _=(T:Á)^2:=by push_cast;ring
   _<=(x^(1/16:Á))^2:=pow_le_pow_left₀ (V T) hT 2
   _=_:=by rw[←ô,←Ī hx.le];norm_num
 have d0:C (T*T:ℕ)<=2*L:=by
  calc
   _=2*C (T:Á):=by rw[ż,←pow_two,Ē];norm_num
   _<=_:=by linarith
 have b3:x^(1/16:Á)<=x^(3/8:Á):=
  Å a1 (by norm_num)
 have e3:x^(5/16:Á)<=x^(3/8:Á):=
  Å a1 (by norm_num)
 have h1:(T:Á)*C T<=x^(3/8:Á)*L^2:=by
  calc
   _<=x^(3/8:Á)*L:=mul_le_mul (hT.trans b3) b4 (aK _) (by positivity)
   _<=_:=À (by dsimp [L,x]at*;nlinarith) (by positivity)
 have h2:(T:Á)*(2*C (X+1:ℕ)*(J Q*(1+C Q)))<=
   16*x^(3/8:Á)*L^2:=by
  calc
   _<=x^(1/16:Á)*(2*(2*L)*(4*x^(1/4:Á)*L)):=by gcongr
   _=16*x^(5/16:Á)*L^2:=by
    rw[show(5/16:Á)=1/16+1/4 by norm_num,i hx];ring
   _<=_:=by gcongr
 have h3:(((T*T:ℕ):Á)*C (T*T:ℕ))*(J Q*(1+C Q))<=
   8*x^(3/8:Á)*L^2:=by
  calc
   _<=(x^(1/8:Á)*(2*L))*(4*x^(1/4:Á)*L):=by gcongr
   _=_:=by rw[show(3/8:Á)=1/8+1/4 by norm_num,i hx];ring
 unfold aA
 dsimp only
 change _<=32*x^(3/8:Á)*L^2
 nlinarith[mul_nonneg (w hx.le (3/8:Á)) (sq_nonneg L)]
theorem da {Q X:ℕ} (hQ:Q<=X)
  (hL:1<=C (X:Á)):
  aI Q<=3*C (X:Á):=by
 unfold aI
 rw[oW,Ē]
 have h:=aB hQ
 norm_num only[pj]
 linarith
theorem g5 {Q X:ℕ} (hQ:Q<=X)
  (hL:1<=C (X:Á)):
  J (aI Q)<=2*C (X:Á):=by
 apply(Ă (da hQ hL)).trans
 apply(oB (by linarith)).mpr
 nlinarith
theorem kC {x L a b c:Á} (hx:0<x) (hL:0<L)
  (h:L^a<=x^b):x^(1-b)*L^c<=x*L^(c-a):=by
 calc
  _=(x^(1-b)*L^(c-a))*L^a:=by
   rw[mul_assoc,←i hL,sub_add_cancel]
  _<=(x^(1-b)*L^(c-a))*x^b:=
   À h (by positivity)
  _=_:=by
   rw[mul_right_comm,←i hx,sub_add_cancel,Ï]
theorem ca {x L a b a' b' c:Á}
  (hx:1<=x) (hL:1<=L) (h:L^a<=x^b) (ha:a'<=a) (hb:b<=b'):
  x^(1-b')*L^c<=x*L^(c-a'):=
 kC (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
  ((Å hL ha).trans
   (h.trans (Å hx hb)))
theorem cb (a:Á) {s:Á} (hs:0<s):
  ∀ᶠ x:Á in ł,(C x)^a<=x^s:=by
 filter_upwards[(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:Á)<1),
  Û (1:Á)]with x h hx
 simpa only[Q,abs_of_nonneg (w (â hx) _),
  abs_of_nonneg (w (by linarith:0<=x) _),one_mul]using h
theorem fZ {Q X T R k:ℕ} {A:Á}
  (hA:0<A) (hX:2<=X) (hL:1<=C (X:Á)) (b1:Q<=X)
  (hQ:(Q:Á)<=4*(X:Á)^(1/2:Á)*(C (X:Á))^(-A-10))
  (hR:(C (X:Á))^(A+10)<=(R:Á))
  (hk:(k:Á)<=6*C (X:Á))
  (hT:(T:Á)<=(X:Á)^(1/16:Á))
  (d2:(X:Á)^(1/32:Á)<=J (T+1:ℕ))
  (b3:(C (X:Á))^(A+10)<=(X:Á)^(1/32:Á)):
  aH Q X T R k<=
   8000*(X:Á)*(C (X:Á))^(-A-3):=by
 let x:Á:=X
 let L:Á:=C x
 have b2:1<=x:=by dsimp [x];exact_mod_cast(by omega:1<=X)
 have hx:0<x:=lt_of_lt_of_le zero_lt_one b2
 have a2:1<=L:=hL
 have a1:0<L:=lt_of_lt_of_le zero_lt_one a2
 have ew:L^(-A-10)<=1:=by
  simpa only[pk]using Å a2
   (show-A-10<=0 by linarith)
 have d1:(Q:Á)<=4*x^(1/2:Á):=by
  apply hQ.trans
  exact(À ew (by positivity)).trans_eq (mul_one _)
 have f5:=bL Q X T
 have f4:=(ch Q).le
 have h3:=ib hX hL b1 d1 hT
 have b4:x^(7/8:Á)*L^2<=x*L^(-A-3):=by
  convert ca (c:=2) b2 a2 b3
   (show A+5<=A+10 by linarith) (show(1/32:Á)<=1/8 by norm_num)using 1<;>norm_num
  all_goals ring_nf
  all_goals simp
 have f3:2*(Q:Á)*aA Q X T<=256*x*L^(-A-3):=by
  calc
   _<=2*(4*x^(1/2:Á))*(32*x^(3/8:Á)*L^2):=by gcongr
   _=256*(x^(7/8:Á)*L^2):=by
    rw[show(7/8:Á)=1/2+3/8 by norm_num,i hx];ring
   _<=_:=by nlinarith[b4]
 have e4:(k:Á)*((k:Á)+1)*C (X+1:ℕ)<=84*L^3:=by
  calc
   _<=(6*L)*(7*L)*(2*L):=by
    gcongr
    ·dsimp [L,x]at*;linarith
    ·exact c1 hX
   _=_:=by ring
 have h4:0<(R:Á):=(Õ a1 _).trans_le hR
 have ey:4*x/(R:Á)<=4*x*L^(-A-6):=by
  calc
   _<=4*x/L^(A+10):=div_le_div_of_nonneg_left (by positivity)
    (Õ a1 _) hR
   _=4*x*L^(-A-10):=by
    rw[show-A-10=-(A+10) by ring,Ý a1.le,div_eq_mul_inv]
   _<=_:=À
    (Å a2 (by linarith)) (by positivity)
 have e3:x^(31/32:Á)*L<=x*L^(-A-6):=by
  convert ca (c:=1) b2 a2 b3
   (show A+7<=A+10 by linarith) (le_refl (1/32:Á))using 1<;>norm_num
  all_goals ring_nf
  all_goals simp
 have f1:16*J (aI Q)*x/J (T+1:ℕ)<=
   32*x*L^(-A-6):=by
  calc
   _<=16*(2*L)*x/x^(1/32:Á):=by
    apply div_le_div₀ (by positivity) ?_ (Õ hx _) d2
    gcongr
    exact g5 b1 hL
   _=32*(x^(31/32:Á)*L):=by
    rw[show(31/32:Á)=1-1/32 by norm_num,pO hx,Ï]
    ring
   _<=_:=by nlinarith[e3]
 have f2:4*(Q:Á)*aI Q*J X<=48*x*L^(-A-6):=by
  calc
   _<=4*(4*x^(1/2:Á)*L^(-A-10))*(3*L)*x^(1/2:Á):=by
    rw[ă]
    gcongr
    exact da b1 hL
   _=48*x*L^(-A-9):=by
    rw[show-A-9=(-A-10)+1 by ring,i a1,Ï]
    have hh:x^(1/2:Á)*x^(1/2:Á)=x:=by rw[←i hx];norm_num
    calc
     _=48*(x^(1/2:Á)*x^(1/2:Á))*(L^(-A-10)*L):=by ring
     _=_:=by rw[hh]
   _<=_:=À
    (Å a2 (by linarith)) (by positivity)
 have d0:=add_le_add (add_le_add ey f1) f2
 have h0:((k:Á)*((k:Á)+1)*C (X+1:ℕ))*
   (4*x/(R:Á)+16*J (aI Q)*x/J (T+1:ℕ)+
    4*(Q:Á)*aI Q*J X)<=7056*x*L^(-A-3):=by
  calc
   _<=(84*L^3)*(84*x*L^(-A-6)):=by
    apply mul_le_mul e4 (by linarith[d0]) (by positivity) (by positivity)
   _=_:=by
    rw[show-A-3=(-A-6)+3 by ring,i a1]
    norm_num
    ring
 unfold aH
 change _<=8000*x*L^(-A-3)
 nlinarith[mul_pos hx (Õ a1 (-A-3))]
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
theorem gb {A:Á} (hA:0<A) {X:ℕ}
  (hX:16<=X) (hL:2<=C (X:Á))
  (b3:(C (X:Á))^(A+10)<=(X:Á)^(1/32:Á)):
  ∃T k r n:ℕ,
   X+1<=2^k/\
   2*(X:Á)^(1/2:Á)*(C (X:Á))^(-A-10)<=((2^(r+n):ℕ):Á)/\
   2^(r+n)<=X/\
   ((2^(r+n):ℕ):Á)<=4*(X:Á)^(1/2:Á)*(C (X:Á))^(-A-10)/\
   (C (X:Á))^(A+10)<=((2^r:ℕ):Á)/\
   ((2^r:ℕ):Á)<=2*(C (X:Á))^(A+10)/\
   (n:Á)<=6*C (X:Á)/\
   (k:Á)<=6*C (X:Á)/\
   (T:Á)<=(X:Á)^(1/16:Á)/\
   (X:Á)^(1/32:Á)<=J (T+1:ℕ):=by
 let x:Á:=X
 let L:Á:=C x
 let B:Á:=A+10
 let y:Á:=2*x^(1/2:Á)*L^(-B)
 let T:ℕ:=⌊x^(1/16:Á)⌋₊
 let k:ℕ:=aQ (X+1:ℕ)
 let r:ℕ:=aQ (L^B)
 let m:ℕ:=aQ y
 have h5:(16:Á)<=x:=by dsimp [x];exact_mod_cast hX
 have h3:1<=x:=by linarith
 have hx:0<x:=by linarith
 have d1:1<=L:=by dsimp [L,x];linarith
 have d0:0<L:=by linarith
 have hB:0<B:=by dsimp [B];linarith
 have d2:1<=L^B:=Þ d1 hB.le
 have ew:L^(-B)<=1:=by
  simpa only[pk]using Å d1 (neg_nonpos.mpr hB.le)
 have f2:L^B*L^B<=x^(1/2:Á):=by
  calc
   _<=x^(1/32:Á)*x^(1/32:Á):=mul_le_mul b3 b3 (by positivity) (by positivity)
   _=x^(1/16:Á):=by rw[←i hx];norm_num
   _<=_:=Å h3 (by norm_num)
 have f3:-B=-A-10:=by dsimp [B];ring
 have b4:y=2*(X:Á)^(1/2:Á)*(C (X:Á))^(-A-10):=by
  simp only[y,f3,L,x]
 have e3:L^B<=y:=by
  have he:L^B*L^(-B)=1:=by rw[←i d0];simp
  calc
   _=(L^B*L^B)*L^(-B):=by rw[mul_assoc,he,mul_one]
   _<=x^(1/2:Á)*L^(-B):=Â f2 (by positivity)
   _<=y:=by dsimp [y];nlinarith[mul_nonneg (w hx.le (1/2:Á)) (w d0.le (-B))]
 have h4:1<=y:=d2.trans e3
 have h0:r<= m:=dO e3
 have b2:=cy d2
 have a2:=cy h4
 have e4:4*x^(1/2:Á)<=x:=by
  rw[←ă]
  have hs:J x<=x/4:=by
   apply(oB (by positivity)).mpr
   nlinarith
  linarith
 have ey:2*y<=x:=by
  calc
   _=4*x^(1/2:Á)*L^(-B):=by dsimp [y];ring
   _<=4*x^(1/2:Á):=(À ew (by positivity)).trans_eq (mul_one _)
   _<=_:=e4
 have f4:2^m<=X:=by
  have hh:((2^m:ℕ):Á)<=(X:Á):=a2.2.trans ey
  exact_mod_cast hh
 have f1:y<=(X+1:ℕ):=by
  have h6:0<=y:=by positivity
  have h8:y<=x:=by linarith
  push_cast
  change y<=x+1
  linarith
 have f5:m<=k:=dO f1
 have a1:=cW (show 2<=X by omega) (show 1<=C (X:Á) by linarith)
 have b1:r+(m-r)=m:=oC h0
 refine⟨T,k,r,m-r,a1.1,?_,?_,?_,?_,?_,?_,a1.2,?_,?_⟩
 ·rw[b1,←b4]
  exact a2.1.le
 ·simpa only[b1]using f4
 ·rw[b1]
  calc
   _<=2*y:=a2.2
   _=_:=by rw[b4];ring
 ·exact b2.1.le
 ·exact b2.2
 ·exact(by exact_mod_cast(r7 m r).trans f5:((m-r:ℕ):Á)<=k).trans a1.2
 ·exact Ü (w hx.le _)
 ·have ht:=(Ñ (x^(1/16:Á))).le
  have hh:=Ă ht
  change J (x^(1/16:Á))<=J ((T:Á)+1)at hh
  rw[ă,←Ī hx.le]at hh
  norm_num at hh
  simpa only[rH,Ĩ]using hh
theorem ga {A M:Á} (hA:0<A) (hM:0<=M)
  {X Q:ℕ} (hX:16<=X) (hL:2<=C (X:Á))
  (b2:(C (X:Á))^(A+10)<=(X:Á)^(1/32:Á))
  (hQ:(Q:Á)<=2*(X:Á)^(1/2:Á)*(C (X:Á))^(-A-10))
  (f1:∀d:ℕ,0<d->(d:Á)<=(C (X:Á))^(A+11)->
   ∀χ:O Y d,χ.IsPrimitive->
    ‖ag (X:Á) χ‖ <=M*(X:Á)*(C (X:Á))^(-2*A-14)):
  (∑q∈B 1 Q,(an (X:Á) q:Á))<=
   (8*M+192024)*(X:Á)*(C (X:Á))^(-A):=by
 obtain⟨T,k,r,n,hk,ey,b1,hP,f4,b3,hn,h4,hT,ew⟩:=
  gb hA hX hL b2
 let P:ℕ:=2^(r+n)
 let R:ℕ:=2^r
 let x:Á:=X
 let L:Á:=C x
 have d0:1<=x:=by dsimp [x];exact_mod_cast(by omega:1<=X)
 have hx:0<x:=lt_of_lt_of_le zero_lt_one d0
 have a2:1<=L:=by dsimp [L,x];linarith
 have a1:0<L:=lt_of_lt_of_le zero_lt_one a2
 have f5:Q<=P:=by
  change Q<=2^(r+n)
  exact_mod_cast hQ.trans ey
 have hH:(harmonic P:Á)<=2*L:=dD b1 a2
 have b4:(harmonic P:Á)^2<=4*L^2:=by nlinarith[bO P]
 have e4:(∑d∈B 1 R,ai x d/(d.totient:Á))<=
   (R:Á)*(M*x*L^(-2*A-14)):=by
  apply iZ (by positivity)
  intro d hd h0 χ hχ
  apply f1 d hd ?_ χ hχ
  calc
   (d:Á)<=R:=by exact_mod_cast h0
   _<=2*L^(A+10):=b3
   _<=L*L^(A+10):=Â hL (by positivity)
   _=L^(A+11):=by rw[show A+11=1+(A+10) by ring,i a1 1 (A+10),Ï]
 have d1:(∑d∈B 1 R,ai x d/(d.totient:Á))*
   (harmonic P:Á)^2<=8*M*x*L^(-A):=by
  calc
   _<=(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
    apply mul_le_mul (e4.trans (Â b3 (by positivity))) b4
     (sq_nonneg _) (by positivity)
   _=8*M*x*L^(-A-2):=by
    conv_rhs=>rw[show-A-2=(A+10)+(-2*A-14)+2 by ring,
     i a1,i a1,pM]
    ring
   _<=_:=À
    (Å a2 (by linarith)) (by positivity)
 have h3:=fZ hA (show 2<=X by omega) a2 b1
  hP f4 h4 hT ew b2
 have d2:((n:Á)*aH P X T R k)*(harmonic P:Á)^2<=
   192000*x*L^(-A):=by
  calc
   _<=((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
    apply mul_le_mul (mul_le_mul hn h3 (g0 _ _ _ _ _) (by positivity))
     b4 (sq_nonneg _) (by positivity)
   _=_:=by
    conv_rhs=>rw[show-A=(-A-3)+1+2 by ring,i a1,i a1,
     Ï,pM]
    ring
 have h6:(f 2 X:Á)<=6*L:=by
  have f3:f 2 X<=aQ (X+1:ℕ):=by
   unfold aQ
   rw[Ā]
   exact(pX (qI X)).trans (qI _)
  exact(by exact_mod_cast f3:(f 2 X:Á)<=(aQ (X+1:ℕ):Á)).trans
   (cW (show 2<=X by omega) a2).2
 have h8:C (P:Á)<=L:=aB b1
 have f2:(P:Á)*(f 2 X:Á)*C P<=24*x*L^(-A):=by
  calc
   _<=(4*x^(1/2:Á)*L^(-A-10))*(6*L)*L:=by
    gcongr
   _=24*x^(1/2:Á)*L^(-A-8):=by
    rw[show-A-8=(-A-10)+1+1 by ring,i a1,i a1,Ï]
    ring
   _<=_:=by
    have h5:x^(1/2:Á)<=x:=by
     simpa only[Ï]using(Å d0
      (by norm_num:(1/2:Á)<=1))
    apply mul_le_mul (À h5 (by norm_num:(0:Á)<=24))
     (Å a2 (by linarith)) (by positivity) (by positivity)
 have e3:=eP X T k r n Q hk f5
 apply e3.trans
 change((∑d∈B 1 R,ai x d/(d.totient:Á))+
  (n:Á)*aH P X T R k)*(harmonic P:Á)^2+
   (P:Á)*(f 2 X:Á)*C P<=(8*M+192024)*x*L^(-A)
 rw[add_mul]
 nlinarith[d1,d2,f2]
theorem fY {A M x:Á} (hA:0<A) (hM:0<=M)
  (hx:0<=x) (hX:16<=⌊x⌋₊) (hL:2<=C (⌊x⌋₊:Á))
  (b2:(C (⌊x⌋₊:Á))^(A+10)<=(⌊x⌋₊:Á)^(1/32:Á))
  (d1:∀d:ℕ,0<d->(d:Á)<=(C (⌊x⌋₊:Á))^(A+11)->
   ∀χ:O Y d,χ.IsPrimitive->
    ‖ag (⌊x⌋₊:Á) χ‖ <=M*(⌊x⌋₊:Á)*(C (⌊x⌋₊:Á))^(-2*A-14)):
  (∑q∈B 1 ⌊x^(1/2:Á)*(C x)^(-(A+10))⌋₊,(an x q:Á))<=
   ((8*M+192028)*(2:Á)^A)*x*(C x)^(-A):=by
 let X:ℕ:=⌊x⌋₊
 let Q:ℕ:=⌊x^(1/2:Á)*(C x)^(-(A+10))⌋₊
 let L:Á:=C (X:Á)
 have h5:(16:Á)<=X:=by
  change(16:Á)<=(⌊x⌋₊:Á)
  exact_mod_cast hX
 have f4:(1:Á)<=X:=by linarith
 have b4:(0:Á)<X:=by linarith
 have a2:(X:Á)<=x:=Ü hx
 have h4:x<(X:Á)+1:=Ñ x
 have a1:1<=L:=by dsimp [L,X];linarith
 have b3:0<L:=by linarith
 have b1:L<=C x:=Í b4 a2
 have h3:0<C x:=b3.trans_le b1
 have h0:C x<=2*L:=
  calc
   _<=C (X+1:ℕ):=Í (b4.trans_le a2) (by push_cast;linarith)
   _<=_:=c1 (by omega)
 have e4:x^(1/2:Á)<=2*(X:Á)^(1/2:Á):=by
  rw[←ă,←ă]
  calc
   _<=J (4*(X:Á)):=Ă (by linarith)
   _=_:=by rw[pN (by norm_num:(0:Á)<=4)];norm_num
 have hQ:(Q:Á)<=2*(X:Á)^(1/2:Á)*L^(-A-10):=by
  calc
   _<=x^(1/2:Á)*(C x)^(-(A+10)):=Ü (by positivity)
   _<=(2*(X:Á)^(1/2:Á))*L^(-(A+10)):=mul_le_mul e4
    (þ b3 b1 (by linarith)) (by positivity) (by positivity)
   _=_:=by congr 1;congr 1;ring
 have f1:L^(-A-10)<=1:=by
  simpa only[pk]using Å a1
   (show-A-10<=0 by linarith)
 have f3:Q<=X:=by
  have d0:2*(X:Á)^(1/2:Á)<=X:=by
   rw[←ă]
   have hs:J (X:Á)<=(X:Á)/2:=by
    apply(oB (by positivity)).mpr
    nlinarith
   linarith
  have e3:2*(X:Á)^(1/2:Á)*L^(-A-10)<=2*(X:Á)^(1/2:Á):=by
   simpa only[mul_one]using À f1
    (by positivity:0<=2*(X:Á)^(1/2:Á))
  have hh:(Q:Á)<=X:=hQ.trans (e3.trans d0)
  exact_mod_cast hh
 have ey:=ga hA hM hX hL b2 hQ d1
 have hH:(harmonic Q:Á)<=2*L:=dD f3 a1
 have ew:L^2<=(X:Á)*L^(-A):=by
  convert ca (c:=2) f4 a1 b2
   (show A+2<=A+10 by linarith) (show(1/32:Á)<=1 by norm_num)using 1<;>norm_num
 have d2:(∑q∈B 1 Q,(an x q:Á))<=
   (8*M+192028)*(X:Á)*L^(-A):=by
  have hh:=f0 hx Q
  have f2:(harmonic Q:Á)^2<=4*L^2:=by nlinarith[bO Q]
  nlinarith[ey,hh,ew,f2]
 have f5:L^(-A)<=(2:Á)^A*(C x)^(-A):=by
  calc
   _<=(C x/2)^(-A):=þ (by linarith)
    (by linarith) (by linarith)
   _=_:=by
    rw[Real.div_rpow (by linarith:0<=C x) (by norm_num:(0:Á)<=2),
     Ý (by norm_num:(0:Á)<=2),div_inv_eq_mul]
    ring
 apply d2.trans
 calc
  _<=(8*M+192028)*x*((2:Á)^A*(C x)^(-A)):=by gcongr
  _=_:=by ring
theorem fk (hs:eh):dR:=by
 intro A hA
 obtain⟨M,hM,x₀,b2,a2⟩:=hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine⟨A+10,by linarith,(8*M+192028)*(2:Á)^A,by positivity,?_⟩
 have hf:sn (fun x:Á=>(⌊x⌋₊:Á)) ł ł:=
  tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:Á in ł,
   (∑q∈B 1 ⌊x^(1/2:Á)*(C x)^(-(A+10))⌋₊,(an x q:Á))<=
    ((8*M+192028)*(2:Á)^A)*x*(C x)^(-A):=by
  filter_upwards[Û (0:Á),
   tendsto_nat_floor_atTop.eventually (Û (16:ℕ)),
   (Real.tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
   hf.eventually_ge_atTop x₀,
   hf.eventually (cb (A+10) (by norm_num:(0:Á)<1/32))]
   with x hx hX hL a1 hp
  apply fY hA hM.le hx hX hL hp
  intro d hd b1 χ hχ
  convert a2 (⌊x⌋₊:Á) a1 d hd b1 χ hχ using 1
  congr 1
  congr 1
  ring
 obtain⟨z,hz⟩:=eventually_atTop.mp he
 refine⟨max z 2,by linarith[le_max_right z (2:Á)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:Á)).trans hx)
open Complex Filter Topology
noncomputable def a9 {q:ℕ} [NeZero q] (χ:O Y q):Y->Y:=
 if χ=1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
noncomputable def bw {q:ℕ} [NeZero q]
  (χ:O Y q) (s:Y):Y:=
 -deriv (a9 χ) s/a9 χ s
theorem cd {q:ℕ} [NeZero q]
  (χ:O Y q):Differentiable Y (a9 χ):=by
 unfold a9
 split_ifs with hχ
 ·exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 ·exact Æ hχ
theorem cx {q:ℕ} [NeZero q]
  (χ:O Y q) {s:Y} (hs:1<= s.re):
  a9 χ s≠0:=by
 unfold a9
 split_ifs with hχ
 ·rcases eq_or_ne s 1 with rfl | a1
  ·exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  ·rw[DirichletCharacter.LFunctionTrivChar₁,Č a1]
   refine mul_ne_zero (sub_ne_zero.mpr a1) ?_
   exact ò 1 (.inr a1) hs
 ·exact ò χ (.inl hχ) hs
theorem ff {q:ℕ} [NeZero q]
  (χ:O Y q) {s:Y} (hs:a9 χ s≠0):
  AnalyticAt Y (bw χ) s:=by
 have h:=(cd χ).analyticAt s
 exact h.deriv.neg.div h hs
theorem gH {q:ℕ} [NeZero q]
  (χ:O Y q) {s:Y} (hs:1<s.re):
  bw χ s=
   LSeries (fun n:ℕ=>χ (n:ZMod q)*(D n:Y)) s-
    (if χ=1 then 1/(s-1)else 0):=by
 have a1:s≠1:=by intro h;simp[h]at hs
 have hL:=oD χ hs
 change LSeries (fun n:ℕ=>χ (n:ZMod q)*(D n:Y)) s=
  -deriv (LSeries (fun n:ℕ=>χ (n:ZMod q))) s/
   LSeries (fun n:ℕ=>χ (n:ZMod q)) s at hL
 rw[hL,←Ņ χ hs,
  ←cl χ hs]
 by_cases hχ:χ=1
 ·subst χ
  have hn:=ò
   (1:O Y q) (.inr a1) hs.le
  simp only[bw,a9,↓reduceIte]
  rw[DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q a1,
   DirichletCharacter.LFunctionTrivChar₁,Č a1]
  change-((s-1)*deriv (ú (1:O Y q)) s+
   ú (1:O Y q) s)/
   ((s-1)*ú (1:O Y q) s)=_
  field_simp
  ring
 ·simp[bw,a9,hχ]
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def aG (A:Á->Y) (u:Á) (s:Y):Y:=
 ∫t in Ioi u,A t*(t:Y)^(-(s+1))
lemma cj {A:Á->Y} {u D:Á} (hu:0<u) (hD:0<=D)
  (hA:Measurable A) (hbound:∀t,u<t->‖A t‖ <=D) {s:Y} (hs:0<s.re):
  Š (fun t=>A t*(t:Y)^(-(s+1))) (Ioi u):=by
 have hp:(-(s+1)).re< -1:=by simp only[ō,ĸ,pZ];linarith
 have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards[o0 measurableSet_Ioi]with t ht
 rw[norm_mul,Q,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact Â (hbound t ht) (norm_nonneg _)
lemma dt {A:Á->Y} {u D:Á} (hu:0<u) (_hD:0<=D)
  (_hA:Measurable A) (hbound:∀t,u<t->‖A t‖ <=D) {s:Y} (hs:0<s.re):
  ‖aG A u s‖ <=D*u^(-s.re)/s.re:=by
 have hi:=(integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) hu).const_mul D
 calc
  _<=∫t in Ioi u,D*t^(-s.re-1):=by
   apply norm_integral_le_of_norm_le hi
   filter_upwards[o0 measurableSet_Ioi]with t ht
   rw[norm_mul,Ó (hu.trans ht)]
   simp only[ō,ĸ,pZ,neg_add_rev]
   have he:-1+-s.re=-s.re-1:=by ring
   rw[he]
   exact Â (hbound t ht) (w (hu.trans ht).le _)
  _=_:=by
   rw[integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) hu]
   ring_nf
lemma ip {A:Á->Y} {u:Á} (hu:0<=u) (s:Y):
  aG A u s=mellin ((Ioi u).indicator A) (-s):=by
 rw[mellin]
 simp_rw[←Set.indicator_smul]
 rw[integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u∩Ioi 0=Ioi u:=Set.inter_eq_left.mpr (fun t ht=>hu.trans_lt ht)
 rw[he]
 unfold aG
 apply Ŀ measurableSet_Ioi
 intro t ht
 simp only[smul_eq_mul]
 rw[mul_comm]
 congr 2
 ring
lemma fE {A:Á->Y} {u D:Á} (hu:0<u) (hD:0<=D)
  (hA:Measurable A) (hbound:∀t,u<t->‖A t‖ <=D) {s:Y} (hs:0<s.re):
  DifferentiableAt Y (aG A u) s:=by
 let B:=(Ioi u).indicator A
 have hm:Measurable B:=hA.indicator measurableSet_Ioi
 have hb:∀t,‖B t‖ <=D:=by
  intro t
  by_cases ht:u<t
  ·simpa[B,ht]using hbound t ht
  ·simpa[B,ht]using hD
 have a2:LocallyIntegrableOn B (Ioi 0):=
  ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
   (.of_forall (fun t=>(hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have b1:B=O[ł] (fun t:Á=>t^(-(0:Á))):=by
  refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
  intro t
  simpa using hb t
 have a1:B=O[𝓝[>] 0] (fun t:Á=>t^(-(-s.re-1))):=by
  refine isBigO_iff.mpr ⟨0,?_⟩
  filter_upwards[nhdsWithin_le_nhds (gt_mem_nhds hu)]with t ht
  simp[B,not_lt.mpr ht.le]
 have hd:=mellin_differentiableAt_of_isBigO_rpow a2 b1
  (by simpa using hs:(-s).re<0) a1 (by simp:-s.re-1<(-s).re)
 have he:aG A u=fun z=>mellin B (-z):=funext (ip hu.le)
 rw[he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma jK {f:ℕ->Y} {q:ℕ} (hq:0<q)
  (hp:∀n,f (q+n)=f n) (hz:∑n∈range q,f n=0)
  (hb:∀n,‖f n‖ <=1) (N:ℕ):‖∑n∈range N,f n‖ <=q:=by
 induction N using oK with
 | h N ih=>
  by_cases hN:N<q
  ·calc
    _<=∑n∈range N,‖f n‖ :=norm_sum_le _ _
    _<=∑_n∈range N,(1:Á):=H (fun n _=>hb n)
    _=N:=by simp
    _<=q:=by exact_mod_cast hN.le
  ·have he:q+(N-q)=N:=oC (not_lt.mp hN)
   rw[←he,rt,hz,zero_add]
   simp_rw[hp]
   exact ih _ (r8 (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma dN {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1):∑n∈range q,χ (n:ZMod q)=0:=by
 rw[←Ú]
 have he:=(ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero=>exact(pz 0 rfl).elim
 | succ q=>
  have hz:=he.trans (qJ hχ)
  change(∑i:Fin (q+1),χ i)=0 at hz
  calc
   _=∑i:Fin (q+1),χ (i:Fin (q+1)):=by
    apply Ã rfl
    intro i hi
    congr 1
    exact Fin.cast_val_eq_self i
   _=0:=hz
lemma jF {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) (N:ℕ):‖∑n∈Icc 1 N,χ (n:ZMod q)‖ <=q+1:=by
 have hr:=jK (od q)
  (f:=fun n=>χ (n:ZMod q)) (by intro n;simp)
  (dN hχ) (fun n=>χ.norm_le_one _) (N+1)
 have he:∑n∈range (N+1),χ (n:ZMod q)=
   χ (0:ZMod q)+∑n∈Icc 1 N,χ (n:ZMod q):=by
  rw[og,←Ę (x N)]
  simp
 rw[he]at hr
 calc
  _=‖(χ (0:ZMod q)+∑n∈Icc 1 N,χ (n:ZMod q))-χ 0‖ :=by congr 1;ring
  _<=‖χ (0:ZMod q)+∑n∈Icc 1 N,χ (n:ZMod q)‖ +‖χ 0‖ :=norm_sub_le _ _
  _<=q+1:=add_le_add hr (χ.norm_le_one _)
noncomputable def a4 (f:ℕ->Y) (c:Y) (t:Á):Y:=
 (∑n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma bt (f:ℕ->Y) (c:Y):
  Measurable (a4 f c):=by
 exact((measurable_of_countable (fun N:ℕ=>∑n∈Icc 1 N,f n)).comp
  pl).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def ax (f:ℕ->Y) (c:Y) (s:Y):Y:=
 c+s*aG (a4 f c) 1 s
lemma c5 {f:ℕ->Y} {c:Y} {D:Á} (hD:0<=D)
  (hb:∀t,1<t->‖a4 f c t‖ <=D) {s:Y} (hs:0<s.re):
  DifferentiableAt Y (ax f c) s:=by
 exact(differentiableAt_const c).add (differentiableAt_id.mul
  (fE zero_lt_one hD (bt f c) hb hs))
lemma c9 {f:ℕ->Y} {c:Y} {D:Á}
  (hf:∀n,‖f n‖ <=1) (hD:0<=D)
  (hb:∀t,1<t->‖a4 f c t‖ <=D) {s:Y} (hs:1<s.re):
  ax f c s=LSeries f s-c/(s-1):=by
 have hO:(fun n=>∑k∈Icc 1 n,‖f k‖)=O[ł] (fun n=>(n:Á)^(1:Á)):=by
  refine isBigO_iff.mpr ⟨1, .of_forall (fun n=> ?_)⟩
  simp only[Ï,one_mul,Q]
  rw[abs_of_nonneg (Ô (fun _ _=>norm_nonneg _))]
  calc
   _<=∑_k∈Icc 1 n,(1:Á):=H (fun n _=>hf n)
   _<=|(n:Á)| :=by simp
 rw[LSeries_eq_mul_integral' f zero_le_one hs hO]
 have a1:=cj zero_lt_one hD (bt f c) hb
  (zero_lt_one.trans hs)
 have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re< -1) zero_lt_one
 have he (t:Á) (ht:1<t):
   (∑k∈Icc 1 ⌊t⌋₊,f k)*(t:Y)^(-(s+1))=
   a4 f c t*(t:Y)^(-(s+1))+c*(t:Y)^(-s):=by
  have b1:(t:Y)≠0:=by exact_mod_cast(zero_lt_one.trans ht).ne'
  have b2:(t:Y)*(t:Y)^(-(s+1))=(t:Y)^(-s):=by
   nth_rw 1 [←oL (t:Y)]
   rw[←oM _ _ b1]
   congr 1
   ring
  dsimp [a4]
  rw[sub_mul,mul_assoc c,b2]
  ring
 have a2:s-1≠0:=by intro h;have:=congrArg u h;simp at this;linarith
 have hv:∫t in Ioi (1:Á),(t:Y)^(-s)=1/(s-1):=by
  rw[integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re< -1) zero_lt_one]
  simp only[ę,ra]
  have he:-s+1=-(s-1):=by ring
  rw[he,neg_div_neg_eq]
 rw[Ŀ measurableSet_Ioi he,
  integral_add a1 (hi.const_mul c),integral_const_mul,hv]
 dsimp [ax,aG]
 field_simp[a2]
 ring
lemma e9 {f:ℕ->Y} (hf:f 0=0) (N:ℕ):
  ∑k∈Icc 0 N,f k=∑k∈Icc 1 N,f k:=by
 rw[←Ę (x N)]
 simp[hf]
lemma kn {f:ℕ->Y} (hf:f 0=0) {N:ℕ} (hN:1<=N)
  {s:Y} (hs:0<s.re):
  ∑n∈Icc 1 N,f n*(n:Y)^(-s)=
   (∑n∈Icc 1 N,f n)*(N:Y)^(-s)+
    s*∫t in(1:Á)..N,(∑n∈Icc 1 ⌊t⌋₊,f n)*(t:Y)^(-(s+1)):=by
 have a2:(1:Á)<=N:=by exact_mod_cast hN
 have b1:s≠0:=rf hs
 have hd (t:Á) (ht:t∈ő 1 (N:Á)):
   HasDerivAt (fun t:Á=>(t:Y)^(-s)) ((-s)*(t:Y)^(-(s+1))) t:=by
  rw[show-(s+1)=-s-1 by ring]
  exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr b1)
 have a1:ContinuousOn (fun t:Á=>(-s)*(t:Y)^(-(s+1))) (ő 1 (N:Á)):=by
  intro t ht
  exact(continuousAt_const.mul (pn _ _
   (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:Š (deriv (fun t:Á=>(t:Y)^(-s))) (ő 1 (N:Á)):=
  a1.integrableOn_Icc.congr_fun (fun t ht=>(hd t ht).deriv.symm) measurableSet_Icc
 have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht=>(hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (P 1 N):Ç ℕ)=B 1 N:=by
  ext k
  simp only[Finset.mem_insert,ğ,oe]
  omega
 have hint:(∫t in qe (1:Á) (N:Á),
   deriv (fun t:Á=>(t:Y)^(-s)) t*∑k∈Icc 0 ⌊t⌋₊,f k)=
   (-s)*∫t in(1:Á)..N,(∑k∈Icc 1 ⌊t⌋₊,f k)*(t:Y)^(-(s+1)):=by
  rw[Ĉ a2,←integral_const_mul]
  apply Ŀ measurableSet_Ioc
  intro t ht
  dsimp only
  rw[(hd t ⟨ht.1.le,ht.2⟩).deriv,e9 hf]
  ring
 simp only[Ĩ,ó,ę]at ha
 rw[hint]at ha
 simp only[ra,one_mul,e9 hf,Finset.Icc_self,sum_singleton]at ha
 conv_lhs=>rw[←he,p4 (by simp)]
 simp only[Ĩ,ra,mul_one]
 simp_rw[mul_comm (f _) ((_:Y)^(-s))]
 rw[ha]
 ring
lemma fD {N:Á} (hN:1<=N) (s:Y):
  (N:Y)^(1-s)-1=(1-s)*∫t in(1:Á)..N,(t:Y)^(-s):=by
 by_cases hs:s=1
 ·subst s
  simp
 ·have hn:(0:Á)∉sG 1 N:=by rw[oh hN];simp
  rw[integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
  simp only[ę,ra]
  have he:-s+1=1-s:=by ring
  rw[he]
  field_simp
lemma jM {f:ℕ->Y} {c:Y} {D:Á} (hf:f 0=0)
  (hD:0<=D) (hb:∀t,1<t->‖a4 f c t‖ <=D)
  {N:ℕ} (hN:1<=N) {s:Y} (hs:0<s.re):
  ax f c s=(∑n∈Icc 1 N,f n*(n:Y)^(-s))-
   a4 f c N*(N:Y)^(-s)+
   s*aG (a4 f c) N s-
   c*∫t in(1:Á)..N,(t:Y)^(-s):=by
 have a1:(1:Á)<=N:=by exact_mod_cast hN
 have b3:(N:Y)≠0:=by exact_mod_cast(lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:=cj zero_lt_one hD (bt f c) hb hs
 have a2:=pA hi a1
 have hp:∀t∈ő (1:Á) (N:Á),
   (t:Y)*(t:Y)^(-(s+1))=(t:Y)^(-s):=by
  intro t ht
  have b4:(t:Y)≠0:=by exact_mod_cast(zero_lt_one.trans_le ht.1).ne'
  nth_rw 1 [←oL (t:Y)]
  rw[←oM _ _ b4]
  congr 1
  ring
 have b2:IntervalIntegrable (fun t:Á=>(t:Y)^(-s)) volume 1 N:=
  o2 (.inr (by rw[oh a1];simp))
 have b1:IntervalIntegrable (fun t:Á=>a4 f c t*(t:Y)^(-(s+1))) volume 1 N:=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le a1).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫t in(1:Á)..N,(∑n∈Icc 1 ⌊t⌋₊,f n)*(t:Y)^(-(s+1)))=
   (∫t in(1:Á)..N,a4 f c t*(t:Y)^(-(s+1)))+
    c*∫t in(1:Á)..N,(t:Y)^(-s):=by
  rw[←Ŏ,←qK b1 (b2.const_mul c)]
  apply ql
  intro t ht
  rw[oh a1]at ht
  dsimp [a4]
  rw[sub_mul,mul_assoc c,hp t ht]
  ring
 have hab:=kn hf hN hs
 rw[hint,←a2]at hab
 have hpow:(N:Y)*(N:Y)^(-s)=(N:Y)^(1-s):=by
  nth_rw 1 [←oL (N:Y)]
  rw[←oM _ _ b3]
  congr 1
 have hc:=fD a1 s
 simp only[ó]at hc
 dsimp [ax,aG]
 rw[hab]
 simp only[a4,Ā,ó]
 rw[sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma ku {f:ℕ->Y} (hf:∀n,‖f n‖ <=1) {ε:Á} (hε:0<ε)
  {s:Y} (hs:1-ε<= s.re) {N:ℕ} (_hN:1<=N):
  ‖∑n∈Icc 1 N,f n*(n:Y)^(-s)‖ <=
   (∑' n:ℕ,(n:Á)^(-1-ε))*(N:Á)^(2*ε):=by
 have b1:Summable (fun n:ℕ=>(n:Á)^(-1-ε)):=
  Real.summable_nat_rpow.mpr (by linarith)
 calc
  _<=∑n∈Icc 1 N,‖f n*(n:Y)^(-s)‖ :=norm_sum_le _ _
  _<=∑n∈Icc 1 N,(n:Á)^(-1-ε)*(N:Á)^(2*ε):=by
   apply H
   intro n hn
   have a2:(1:Á)<=n:=by exact_mod_cast(mem_Icc.mp hn).1
   have b3:(n:Á)<=N:=by exact_mod_cast(mem_Icc.mp hn).2
   have a1:=zero_lt_one.trans_le a2
   rw[norm_mul]
   have b2:(n:Y)=((n:Á):Y):=by simp
   rw[b2,Ó a1,ō]
   calc
    _<=(n:Á)^(-s.re):=by
     simpa using Â (hf n) (w a1.le (-s.re))
    _<=(n:Á)^(-1+ε):=Å a2 (by linarith)
    _=(n:Á)^(-1-ε)*(n:Á)^(2*ε):=by rw[←i a1];congr 1;ring
    _<=_:=À (ë a1.le b3 (by positivity))
     (w a1.le _)
  _=(∑n∈Icc 1 N,(n:Á)^(-1-ε))*(N:Á)^(2*ε):=by rw[z]
  _<=_:=Â (b1.sum_le_tsum _ (fun n _=>w n.cast_nonneg _))
   (w N.cast_nonneg _)
lemma gf {ε N:Á} (hε:0<ε) (hN:1<=N)
  {s:Y} (hs:1-ε<= s.re):
  ‖∫t in(1:Á)..N,(t:Y)^(-s)‖ <=N^ε/ε:=by
 have hn:(0:Á)∉sG 1 N:=by rw[oh hN];simp
 calc
  _<=∫t in(1:Á)..N,t^(-1+ε):=by
   apply oN hN
    (.of_forall (fun t ht=> ?_)) (Ľ (.inr hn))
   rw[Ó (zero_lt_one.trans ht.1),ō]
   exact Å ht.1.le (by linarith)
  _=(N^ε-1)/ε:=by
   rw[integral_rpow (.inl (by linarith:-1< -1+ε))]
   have he:-1+ε+1=ε:=by ring
   simp[he]
  _<=_:=È (by linarith) hε.le
lemma iz {f:ℕ->Y} {c:Y} {D ε:Á}
  (d2:f 0=0) (hf:∀n,‖f n‖ <=1) (hc:‖c‖ <=1) (hD:0<=D)
  (hb:∀t,1<=t->‖a4 f c t‖ <=D)
  (hε:0<ε) (e4:ε<=1/2) {N:ℕ} (hN:1<=N) {s:Y}
  (hs:1-ε<= s.re) (ew:D*(1+‖s‖)<=N):
  ‖ax f c s‖ <=((∑' n:ℕ,(n:Á)^(-1-ε))+2+1/ε)*(N:Á)^(2*ε):=by
 have a2:(1:Á)<=N:=by exact_mod_cast hN
 have a1:=zero_lt_one.trans_le a2
 have b1:0<s.re:=by linarith
 have d0:1/2<= s.re:=by linarith
 have d1:=dt a1 hD (bt f c)
  (fun t ht=>hb t (a2.trans ht.le)) b1
 have b2:‖a4 f c N*(N:Y)^(-s)‖ <=D*(N:Á)^(-s.re):=by
  rw[norm_mul,←ó N,Ó a1,ō]
  exact Â (hb _ a2) (w a1.le _)
 have b4:‖a4 f c N*(N:Y)^(-s)‖ +
   ‖s*aG (a4 f c) N s‖ <=2*(N:Á)^ε:=by
  have ht:D*(N:Á)^(-s.re)/s.re<=2*D*(N:Á)^(-s.re):=by
   apply(div_le_iff₀ b1).mpr
   have hn:=w a1.le (-s.re)
   nlinarith[mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr d0)]
  have he:(N:Á)*(N:Á)^(-s.re)<=(N:Á)^ε:=by
   nth_rw 1 [←Ï (N:Á)]
   rw[←i a1]
   apply Å a2
   linarith
  calc
   _<=D*(N:Á)^(-s.re)+‖s‖*(2*D*(N:Á)^(-s.re)):=by
    nth_rw 2 [norm_mul]
    exact add_le_add b2 (À (d1.trans ht) (norm_nonneg s))
   _<=2*(N:Á)*(N:Á)^(-s.re):=by
    have b3:D+2*‖s‖*D<=2*(N:Á):=by nlinarith
    nlinarith[mul_nonneg (sub_nonneg.mpr b3) (w a1.le (-s.re))]
   _<=_:=by nlinarith[he]
 have hi:‖c*∫t in(1:Á)..N,(t:Y)^(-s)‖ <=(N:Á)^ε/ε:=by
  rw[norm_mul]
  exact(Â hc (norm_nonneg _)).trans (by
   simpa using gf hε a2 hs)
 have hp:(N:Á)^ε<=(N:Á)^(2*ε):=Å a2 (by linarith)
 rw[jM d2 hD (fun t ht=>hb t ht.le) hN b1]
 calc
  _<=‖∑n∈Icc 1 N,f n*(n:Y)^(-s)‖ +
    (‖a4 f c N*(N:Y)^(-s)‖ +
    ‖s*aG (a4 f c) N s‖)+
    ‖c*∫t in(1:Á)..N,(t:Y)^(-s)‖ :=by
   calc
    _<=‖(∑n∈Icc 1 N,f n*(n:Y)^(-s))-a4 f c N*(N:Y)^(-s)+
       s*aG (a4 f c) N s‖ +
       ‖c*∫t in(1:Á)..N,(t:Y)^(-s)‖ :=norm_sub_le _ _
    _<=(‖(∑n∈Icc 1 N,f n*(n:Y)^(-s))-a4 f c N*(N:Y)^(-s)‖ +
       ‖s*aG (a4 f c) N s‖)+
       ‖c*∫t in(1:Á)..N,(t:Y)^(-s)‖ :=add_le_add (norm_add_le _ _) le_rfl
    _<=_:=by
     have e3:=norm_sub_le (∑n∈Icc 1 N,f n*(n:Y)^(-s)) (a4 f c N*(N:Y)^(-s))
     linarith
  _<=((∑' n:ℕ,(n:Á)^(-1-ε)))*(N:Á)^(2*ε)+
   2*(N:Á)^ε+(N:Á)^ε/ε:=add_le_add (add_le_add (ku hf hε hs hN) b4) hi
  _<=((∑' n:ℕ,(n:Á)^(-1-ε)))*(N:Á)^(2*ε)+
   2*(N:Á)^(2*ε)+(N:Á)^(2*ε)/ε:=by
    linarith[È hp hε.le]
  _=_:=by ring
lemma bT {ε:Á} (hε:0<ε) (b3:ε<=1/2):
  ∃K:Á,0<K/\∀(f:ℕ->Y) (c:Y) (D:Á),
   f 0=0->(∀n,‖f n‖ <=1)->‖c‖ <=1->0<=D->
   (∀t,1<=t->‖a4 f c t‖ <=D)->
   ∀s:Y,1-ε<= s.re->
   ‖ax f c s‖ <=K*((D+1)*(‖s‖+2))^(2*ε):=by
 let a1:=(∑' n:ℕ,(n:Á)^(-1-ε))+2+1/ε
 have b1:0<a1:=by
  have ht:0<=∑' n:ℕ,(n:Á)^(-1-ε):=tsum_nonneg (fun n=>w n.cast_nonneg _)
  dsimp [a1]
  positivity
 refine⟨a1*2^(2*ε),by positivity, ?_⟩
 intro f c D d0 hf hc hD hb s hs
 let B:=(D+1)*(‖s‖+2)
 have hB:1<=B:=by dsimp [B];nlinarith[norm_nonneg s]
 let N:=⌈B⌉₊
 have a2:B<=(N:Á):=Ň B
 have hN:1<=N:=by exact_mod_cast(hB.trans a2)
 have b4:(N:Á)<=2*B:=by
  have:=Ō (zero_lt_one.trans_le hB).le
  change(N:Á)<B+1 at this
  linarith
 have b2:=iz d0 hf hc hD hb hε b3 hN hs
  (show D*(1+‖s‖)<=(N:Á) from(by dsimp [B]at a2;nlinarith[norm_nonneg s]))
 calc
  _<=a1*(N:Á)^(2*ε):=b2
  _<=a1*(2*B)^(2*ε):=À
   (ë N.cast_nonneg b4 (by positivity)) b1.le
  _=_:=by rw[ÿ (by norm_num) (by linarith:0<=B)];ring
def ay (f:ℕ->Y) (n:ℕ):Y:=if n=0 then 0 else f n
lemma bK (f:ℕ->Y):ay f 0=0:=by simp[ay]
lemma bd {f:ℕ->Y} (hf:∀n,‖f n‖ <=1) (n:ℕ):
  ‖ay f n‖ <=1:=by
 by_cases hn:n=0<;>simp[ay,hn,hf]
lemma cn (f:ℕ->Y) (N:ℕ):
  ∑n∈Icc 1 N,ay f n=∑n∈Icc 1 N,f n:=by
 apply Ã rfl
 intro n hn
 simp[ay,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma c8 (f:ℕ->Y) (s:Y):
  LSeries (ay f) s=LSeries f s:=by
 apply LSeries_congr
 intro n hn
 simp[ay,hn]
lemma bu {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) (t:Á):
  ‖a4 (ay (fun n=>χ (n:ZMod q))) 0 t‖ <=q+1:=by
 simpa[a4,cn]using jF hχ ⌊t⌋₊
lemma bI {t:Á} (ht:1<=t):
  ‖a4 (ay (fun _=>1)) 1 t‖ <=1:=by
 simp only[a4,cn,ê,nsmul_eq_mul,
  mul_one,o9,pY,one_mul]
 rw[←ó,←Ġ,m,Q]
 have a1:=(show(0:Á)<=t by linarith)
 rw[abs_of_nonpos (sub_nonpos.mpr (Ü a1))]
 have:=Ñ t
 linarith
lemma bJ {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) {s:Y} (hs:0<s.re):
  ax (ay (fun n=>χ (n:ZMod q))) 0 s=χ.LFunction s:=by
 let f:=ay (fun n=>χ (n:ZMod q))
 have a1:oH Y (ax f 0) {s:Y | 0<s.re}:=by
  apply ũ ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
  intro s hs
  exact(c5 (by positivity:(0:Á)<=q+1)
   (fun t _=>bu hχ t) hs).differentiableWithinAt
 have hL:oH Y χ.LFunction {s:Y | 0<s.re}:=
  fun s _=>(Æ hχ).analyticAt s
 have he:ax f 0=ᶠ[𝓝 (2:Y)] χ.LFunction:=by
  filter_upwards[(continuous_re.tendsto (2:Y)).eventually (lt_mem_nhds (by norm_num:(1:Á)<(2:Y).re))]with z hz
  rw[c9 (bd (fun n=>χ.norm_le_one _))
   (by positivity:(0:Á)<=q+1) (fun t _=>bu hχ t) hz]
  simp only[zero_div,sub_zero]
  rw[c8,Ņ χ hz]
 exact a1.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
  (show(2:Y)∈{s:Y | 0<s.re} by norm_num) he hs
lemma gY {ε:Á} (hε:0<ε) (a1:ε<=1/2):
  ∃K:Á,0<K/\∀(q:ℕ) [NeZero q] (χ:O Y q),χ≠1->
   ∀s:Y,1-ε<= s.re->
   ‖χ.LFunction s‖ <=K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain⟨K,hK,h⟩:=bT hε a1
 refine⟨K,hK,fun q _ χ hχ s hs=> ?_⟩
 have he:=h _ 0 (q+1) (bK _) (bd (fun n=>χ.norm_le_one _))
  (by simp) (by positivity) (fun t _=>bu hχ t) s hs
 rw[bJ hχ (by linarith)]at he
 convert he using 1
 congr 3
 ring
lemma cK {ε:Á} (hε:0<ε) (b4:ε<=1/2):
  ∃K:Á,0<K/\∀(f:ℕ->Y) (c:Y) (D:Á),
   f 0=0->(∀n,‖f n‖ <=1)->‖c‖ <=1->0<=D->
   (∀t,1<=t->‖a4 f c t‖ <=D)->
   ∀s:Y,1-ε/2<= s.re->
   ‖deriv (ax f c) s‖ <=K*((D+1)*(‖s‖+2))^(2*ε):=by
 obtain⟨K,hK,h⟩:=bT hε b4
 refine⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D d0 hf hc hD hb s hs
 have a2:0<ε/2:=by positivity
 have b1 (z:Y) (hz:dist z s<=ε/2):1-ε<=z.re:=by
  have hd:=Ò (s-z)
  rw[ġ,←dist_eq_norm,dist_comm]at hd
  linarith
 have hd:DiffContOnCl Y (ax f c) (Ŗ s (ε/2)):=by
  apply Ĕ
  rw[closure_ball _ a2.ne']
  intro z hz
  exact(c5 hD (fun t ht=>hb t ht.le) (by
   have:=b1 z (Metric.mem_closedBall.mp hz)
   linarith)).differentiableWithinAt
 have b2 (z:Y) (hz:z∈rp s (ε/2)):
   ‖ax f c z‖ <=K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
  have a1:=Metric.mem_sphere.mp hz
  have d1:=b1 z a1.le
  have d2:‖z‖+2<=2*(‖s‖+2):=by
   have:‖z‖ <=dist z s+‖s‖ :=by simpa[dist_eq_norm]using norm_add_le (z-s) s
   rw[a1]at this
   nlinarith[norm_nonneg s]
  calc
   _<=K*((D+1)*(‖z‖+2))^(2*ε):=h f c D d0 hf hc hD hb z d1
   _<=K*(2*((D+1)*(‖s‖+2)))^(2*ε):=À
    (ë (by positivity) (by nlinarith) (by positivity)) hK.le
   _=_:=by rw[ÿ (by positivity) (by positivity)];ring
 have b3:=Ģ a2 hd b2
 convert b3 using 1
 ring
end a8
end aa
namespace aa
namespace a8
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma iX {a:ℕ->Á} {M r z:Á} (_hM:0<=M)
  (hr:0<r) (hz:0<=z) (b1:z<r)
  (hb:∀n,|a n| <=M/r^n) (N:ℕ):
  |∑' n:ℕ,a (n+N)*z^(n+N)| <=M*(z/r)^N/(1-z/r):=by
 have a2:0<=z/r:=div_nonneg hz hr.le
 have a1:z/r<1:=(div_lt_one hr).mpr b1
 have hg:=(summable_geometric_of_lt_one a2 a1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖ <=(M*(z/r)^N)*(z/r)^n:=by
  rw[Q,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
  calc
   _<=(M/r^(n+N))*z^(n+N):=Â (hb _) (pow_nonneg hz _)
   _=M*(z/r)^(n+N):=by rw[div_pow];ring
   _=_:=by rw[pow_add];ring
 have hn:=hg.of_nonneg_of_le (fun n=>norm_nonneg _) hbound
 calc
  _=‖∑' n:ℕ,a (n+N)*z^(n+N)‖ :=(Q _).symm
  _<=∑' n:ℕ,‖a (n+N)*z^(n+N)‖ :=norm_tsum_le_tsum_norm hn
  _<=∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum hbound hg
  _=_:=by rw[tsum_mul_left,tsum_geometric_of_lt_one a2 a1];rfl
lemma gr {a:ℕ->Á} {R M r z:Á} {N:ℕ}
  (hM:0<=M) (hr:0<r) (hz:1<z) (a1:z<r)
  (hb:∀n,|a n| <=M/r^n) (d0:1-R<=a 0)
  (ha:∀n,-R<=a n) (hN:1<=N)
  (e4:(∑' n:ℕ,a n*z^n)<=R/(z-1))
  (b3:M*(z/r)^N/(1-z/r)<=1/2):
  (z-1)/2<=R*z^N:=by
 have b1:∀n,(if n=0 then 1 else(0:Á))-R*z^n<=a n*z^n:=by
  intro n
  by_cases hn:n=0
  ·simpa[hn]using d0
  ·simp only[hn,↓reduceIte,zero_sub]
   nlinarith[Â (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:=H (s:=range N) (fun n _=>b1 n)
 have hzero:(∑n∈range N,if n=0 then 1 else(0:Á))=1:=by
  simp[show 0<N by omega]
 rw[ý,hzero,←Z]at hsum
 have a2:=iX hM hr (zero_lt_one.trans hz).le a1 hb N
 have ht:-(1/2:Á)<=∑' n:ℕ,a (n+N)*z^(n+N):=by
  have:=(abs_le.mp (a2.trans b3)).1
  linarith
 have hs:Summable (fun n:ℕ=>a n*z^n):=by
  have d2:0<=z/r:=by positivity
  have b4:z/r<1:=(div_lt_one hr).mpr a1
  apply((summable_geometric_of_lt_one d2 b4).mul_left M).of_norm_bounded
  intro n
  rw[Q,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
  calc
   _<=(M/r^n)*z^n:=Â (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
   _=M*(z/r)^n:=by rw[div_mul_eq_mul_div,div_pow];ring
 have e3:=hs.sum_add_tsum_nat_add N
 have hm:1/2<=R/(z-1)+R*(∑n∈range N,z^n):=by linarith
 have b2:=geom_sum_mul z N
 have hv:=(le_div_iff₀ (sub_pos.mpr hz)).mp
  (show(1/2:Á)<=(R+R*(∑n∈range N,z^n)*(z-1))/(z-1) from by
   rw[add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
   exact hm)
 have d1:R+R*(∑n∈range N,z^n)*(z-1)=R*z^N:=by
  rw[mul_assoc R,b2]
  ring
 rw[d1]at hv
 linarith
noncomputable def aE (H:Y->Y) (n:ℕ):Á:=
 (((-1:Y)^n)*(n.factorial:Y)⁻¹*iteratedDeriv n H 2).re
lemma iP {H:Y->Y} {r z:Á}
  (hf:Ĳ Y H (Ŗ 2 r)) (hz:|z| <r):
  HasSum (fun n=>aE H n*z^n) (H ((2-z:Á):Y)).re:=by
 have a1:((2-z:Á):Y)∈Ŗ (2:Y) r:=by
  rw[Metric.mem_ball,dist_eq_norm]
  have he:((2-z:Á):Y)-(2:Y)=-(z:Y):=by push_cast;ring
  simpa[he,m,Q]using hz
 have hs:=(pP hf a1).map sJ rO
 change HasSum (fun n=>((n.factorial:Y)⁻¹*
  ((((2-z:Á):Y)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:Á):Y)).re at hs
 convert hs using 1
 funext n
 dsimp [aE]
 have he:((2-z:Á):Y)-(2:Y)=-(z:Y):=by push_cast;ring
 rw[he,show(-(z:Y))^n=(-1:Y)^n*(z:Y)^n by rw[←mul_pow];congr 1;ring]
 have hmul:(n.factorial:Y)⁻¹*((-1:Y)^n*(z:Y)^n*iteratedDeriv n H 2)=
   ((-1:Y)^n*(n.factorial:Y)⁻¹*iteratedDeriv n H 2)*(z:Y)^n:=by ring
 rw[hmul]
 simp only[←r9,ģ,q,õ,
  mul_zero,sub_zero]
lemma gK {H:Y->Y} {r M:Á} (hr:0<r)
  (hf:DiffContOnCl Y H (Ŗ 2 r))
  (hb:∀s∈rp 2 r,‖H s‖ <=M) (n:ℕ):
  |aE H n| <=M/r^n:=by
 have a2:=ď n hr hf hb
 have a1:(n.factorial:Á)≠0:=by positivity
 calc
  _<=‖(-1:Y)^n*(n.factorial:Y)⁻¹*iteratedDeriv n H 2‖ :=rI _
  _=(n.factorial:Á)⁻¹*‖iteratedDeriv n H 2‖ :=by simp[norm_pow]
  _<=(n.factorial:Á)⁻¹*((n.factorial:Á)*M/r^n):=by gcongr
  _=_:=by field_simp
lemma jc (R:Á) (n:ℕ):
  aE (fun s:Y=>(R:Y)/(s-1)) n=R:=by
 unfold aE
 simp only[div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:Y=>(s-1)⁻¹) 2=(-1:Y)^n*n.factorial:=by
  rw[iteratedDeriv_eq_iterate]
  simpa only[one_mul,one_pow,show(2:Y)-1=1 by norm_num,one_zpow,mul_one]using
   congrFun (iter_deriv_inv_linear_sub n (1:Y) 1) 2
 rw[hi]
 have hf:(n.factorial:Y)≠0:=by exact_mod_cast Ť n
 have hp:(-1:Y)^n*(-1:Y)^n=1:=by rw[←mul_pow];simp
 have he:(-1:Y)^n*(n.factorial:Y)⁻¹*((R:Y)*((-1:Y)^n*n.factorial))=R:=by
  calc
   _=((-1:Y)^n*(-1:Y)^n)*(R:Y)*((n.factorial:Y)⁻¹*n.factorial):=by ring
   _=_:=by rw[hp,inv_mul_cancel₀ hf];ring
 rw[he,q]
lemma jy {F G:Y->Y} (hF:AnalyticAt Y F 2)
  (hG:AnalyticAt Y G 2) (n:ℕ):
  aE (fun s=>F s-G s) n=aE F n-aE G n:=by
 unfold aE
 have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s=>F s-G s) 2=_ at hd
 rw[hd,mul_sub,ġ]
open scoped ComplexOrder in
lemma fJ {a:ℕ->Y} (ha:∀n,0<=a n)
  (hc:ċ a<(2:Á)) (n:ℕ):
  0<= aE (LSeries a) n:=by
 have h:=p6 ha hc n
 have hf:(0:Á)<=(n.factorial:Á)⁻¹:=by positivity
 have hr:=(Complex.nonneg_iff.mp h).1
 unfold aE
 have he:(-1:Y)^n*(n.factorial:Y)⁻¹*iteratedDeriv n (LSeries a) 2=
   (n.factorial:Y)⁻¹*((-1:Y)^n*iteratedDeriv n (LSeries a) 2):=by ring
 rw[he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma jj {a:ℕ->Y} (ha:∀n,0<=a n)
  (a2:1<=a 1) (hc:ċ a<(2:Á)):
  1<=(LSeries a 2).re:=by
 have hs:ć a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:=hs.le_tsum 1 (fun n _=>r3 (ha n) 2)
 have a1:ķ a 2 1=a 1:=by simp
 rw[a1]at hl
 exact(Complex.le_def.mp (a2.trans hl)).1
open scoped ComplexOrder in
lemma fK {H:Y->Y} {a:ℕ->Y} {R:Á}
  (ha:∀n,0<=a n) (a1:1<=a 1)
  (hc:ċ a<(2:Á))
  (he:H=ᶠ[𝓝 (2:Y)] fun s=>LSeries a s-(R:Y)/(s-1)):
  1-R<=(H 2).re/\∀n,-R<= aE H n:=by
 have hL:AnalyticAt Y (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt Y (fun s:Y=>(R:Y)/(s-1)) 2:=
  analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 ·rw[he.self_of_nhds]
  have h:=jj ha a1 hc
  simp only[show(2:Y)-1=1 by norm_num,div_one,ġ,q]
  linarith
 ·intro n
  unfold aE
  rw[he.iteratedDeriv_eq]
  change-R<= aE (fun s=>LSeries a s-(R:Y)/(s-1)) n
  rw[jy hL hP,jc]
  linarith[fJ ha hc n]
lemma iO {a:ℕ->Á} {R A Q z ε:Á}
  (hA:0<=A) (hQ:2<=Q) (h5:12*A<=Q)
  (hz:1<z) (h6:z<=5/4) (h3:60*(z-1)<=ε)
  (hb:∀n,|a n| <=(A*Q^4)/(3/2)^n)
  (f4:1-R<=a 0) (ha:∀n,-R<=a n)
  (hv:(∑' n:ℕ,a n*z^n)<=R/(z-1)):
  ((z-1)/(2*z))*Q^(-ε)<=R:=by
 have a1:0<Q:=by linarith
 have f3:1<=Q:=by linarith
 have b4:0<C Q:=ē (by linarith)
 have a2:0<z:=by linarith
 have d0:0<C z:=ē hz
 let N:ℕ:=⌈60*C Q⌉₊
 have e4:60*C Q<=(N:Á):=Ň _
 have e3:(N:Á)<60*C Q+1:=Ō (by positivity)
 have hN:1<=N:=by
  have:0<(N:Á):=lt_of_lt_of_le (by positivity) e4
  exact_mod_cast(show 1<=N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
 have f5:0<=z/(3/2):=by positivity
 have f1:z/(3/2)<=5/6:=by linarith
 have b3:C (5/6:Á)<=-(1/6:Á):=by
  have:=ā (by norm_num:(0:Á)<5/6)
  linarith
 have b1:(z/(3/2))^N<=Q^(-10:Á):=by
  calc
   _<=(5/6:Á)^N:=pow_le_pow_left₀ f5 f1 N
   _=U (C (5/6:Á)*(N:Á)):=by
    rw[←ô,û (by norm_num:(0:Á)<5/6)]
   _<=U (C Q*(-10)):=by
    apply Real.exp_le_exp.mpr
    have f2:(0:Á)<=N:=V N
    nlinarith[Â b3 f2]
   _=_:=(û a1 _).symm
 have d1:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))<=1/2:=by
  have ew:0<1-z/(3/2):=by linarith
  have hpow:Q^4*Q^(-10:Á)<=Q⁻¹:=by
   calc
    _=Q^(-6:Á):=by
     rw[←ô,←i a1]
     norm_num
    _<=Q^(-1:Á):=Å f3 (by norm_num)
    _=Q⁻¹:=Real.rpow_neg_one Q
  have hp:(A*Q^4)*(z/(3/2))^N<=A/Q:=by
   calc
    _<=(A*Q^4)*Q^(-10:Á):=À b1 (by positivity)
    _<=A*Q⁻¹:=by rw[mul_assoc];exact À hpow hA
    _=_:=by rw[div_eq_mul_inv]
  have h4:A/Q<=1/12:=(div_le_iff₀ a1).mpr (by linarith)
  apply(div_le_iff₀ ew).mpr
  nlinarith
 have ey:=gr (by positivity:(0:Á)<=A*Q^4)
  (by norm_num:(0:Á)<3/2) hz (by linarith:z<3/2) hb f4 ha hN hv d1
 have d2:z^N<=z*Q^ε:=by
  have b2:60*C z<=ε:=by
   have:=ā a2
   linarith
  calc
   _=U (C z*(N:Á)):=by rw[←ô,û a2]
   _<=U (C z+(C Q)*ε):=by
    apply Real.exp_le_exp.mpr
    have h1:=À e3.le d0.le
    have h2:=À b2 b4.le
    nlinarith
   _=_:=by rw[Ż,oT a2,û a1]
 have hR:0<=R:=by
  by_contra! h
  have:=mul_neg_of_neg_of_pos h (pow_pos a2 N)
  linarith
 have h0:(z-1)/2<=R*(z*Q^ε):=ey.trans (À d2 hR)
 rw[Ý a1.le,←div_eq_mul_inv]
 apply(div_le_iff₀ (Õ a1 ε)).mpr
 apply(div_le_iff₀ (by positivity:(0:Á)<2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def al:Y->Y:=
 ax (ay (fun _=>1)) 1
lemma bV {s:Y} (hs:0<s.re):
  DifferentiableAt Y al s:=
 c5 zero_le_one (fun _ ht=>bI ht.le) hs
lemma gX {s:Y} (hs:1<s.re):
  al s=E s-1/(s-1):=by
 rw[al,c9 (bd (by simp))
  zero_le_one (fun _ ht=>bI ht.le) hs,c8]
 rw[show(fun _:ℕ=>(1:Y))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma dT {s:Y} (hs:0<s.re):
  DirichletCharacter.LFunctionTrivChar₁ 1 s=(s-1)*al s+1:=by
 have hF:oH Y (DirichletCharacter.LFunctionTrivChar₁ 1) {s:Y | 0<s.re}:=
  fun z _=>(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:oH Y (fun s:Y=>(s-1)*al s+1) {s:Y | 0<s.re}:=by
  apply ũ ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
  intro z hz
  exact(((differentiableAt_id.sub_const 1).mul (bV hz)).add_const 1).differentiableWithinAt
 have he:DirichletCharacter.LFunctionTrivChar₁ 1=ᶠ[𝓝 (2:Y)]
   fun s:Y=>(s-1)*al s+1:=by
  filter_upwards[(continuous_re.tendsto (2:Y)).eventually
   (lt_mem_nhds (by norm_num:(1:Á)<(2:Y).re))]with z hz
  have a1:z≠1:=by intro h;simp[h]at hz
  rw[DirichletCharacter.LFunctionTrivChar₁,Č a1,
   Ð,Î,
   gX hz]
  field_simp
  ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
  (show(2:Y)∈{s:Y | 0<s.re} by norm_num) he hs
lemma cB {s:Y} (hs:0<s.re) (a1:s≠1):
  al s=E s-1/(s-1):=by
 have h:=dT hs
 rw[DirichletCharacter.LFunctionTrivChar₁,Č a1,
  Ð,Î]at h
 have hn:s-1≠0:=sub_ne_zero.mpr a1
 apply(mul_left_cancel₀ hn)
 rw[mul_sub,mul_div_cancel₀ _ hn]
 linear_combination-h
lemma dg {f:ℕ->Y} {c:Y} {D:Á} (hD:0<=D)
  (hb:∀t,1<t->‖a4 f c t‖ <=D) {s:Y} (hs:0<s.re):
  ‖ax f c s‖ <=‖c‖+‖s‖*D/s.re:=by
 have h:=dt zero_lt_one hD (bt f c) hb hs
 simp only[Real.one_rpow,mul_one]at h
 calc
  _<=‖c‖+‖s*aG (a4 f c) 1 s‖ :=norm_add_le _ _
  _<=‖c‖+‖s‖*(D/s.re):=by rw[norm_mul];gcongr
  _=_:=by ring
lemma cr {s:Y} (hs:s∈j 2 (7/4:Á)):
  (1/4:Á)<= s.re/\‖s‖ <=4:=by
 have hd:=Metric.mem_closedBall.mp hs
 have hr:=Ò ((2:Y)-s)
 rw[ġ,←dist_eq_norm,dist_comm]at hr
 have hn:‖s‖ <=dist s 2+‖(2:Y)‖ :=by simpa[dist_eq_norm]using norm_add_le (s-2) (2:Y)
 norm_num at hr hn
 constructor<;>linarith
lemma cR {s:Y} (hs:s∈j 2 (7/4:Á)):
  ‖al s‖ <=17:=by
 obtain⟨a2,a1⟩:=cr hs
 have hp:0<s.re:=by linarith
 have h:=dg zero_le_one (fun _ ht=>bI ht.le) hp
 change‖al s‖ <=_ at h
 norm_num at h
 have hq:‖s‖/s.re<=16:=(div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma bX {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) {s:Y} (hs:s∈j 2 (7/4:Á)):
  ‖χ.LFunction s‖ <=16*((q:Á)+1):=by
 obtain⟨a2,a1⟩:=cr hs
 have hp:0<s.re:=by linarith
 have hb:=dg (by positivity:(0:Á)<=q+1)
  (fun t _=>bu hχ t) hp
 rw[bJ hχ hp]at hb
 simp only[norm_zero,zero_add]at hb
 apply hb.trans
 apply(div_le_iff₀ hp).mpr
 nlinarith[V (α:=Á) q]
noncomputable def bf (P:Y->Y) (s:Y):Y:=
 al s*P s+dslope P 1 s
lemma eZ {P:Y->Y}
  (hP:Ĳ Y P {s:Y | 0<s.re}):
  Ĳ Y (bf P) {s:Y | 0<s.re}:=by
 have hs:{s:Y | 0<s.re}∈𝓝 (1:Y):=
  (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:=(qm hs).mpr hP
 have hz:Ĳ Y al {s:Y | 0<s.re}:=
  fun s hs=>(bV hs).differentiableWithinAt
 exact(hz.mul hP).add hd
lemma dh {P:Y->Y} {s:Y} (hs:0<s.re) (a1:s≠1):
  bf P s=E s*P s-P 1/(s-1):=by
 rw[bf,cB hs a1,dslope_of_ne P a1,slope_def_field]
 ring
lemma gI {P:Y->Y} {B:Á}
  (hP:Ĳ Y P {s:Y | 0<s.re}) (_hB:0<=B)
  (hb:∀s∈j (2:Y) (7/4:Á),‖P s‖ <=B):
  DiffContOnCl Y (bf P) (Ŗ 2 (3/2:Á))/\
   ∀s∈j (2:Y) (3/2:Á),‖bf P s‖ <=21*B:=by
 have a1 (s:Y) (hs:s∈j 2 (7/4:Á)):0<s.re:=by
  have:=(cr hs).1
  linarith
 have b1 (s:Y) (hs:s∈j 2 (3/2:Á)):‖deriv P s‖ <=4*B:=by
  have b3:j s (1/4:Á)⊆j (2:Y) (7/4:Á):=by
   intro z hz
   have d2:=dist_triangle z s (2:Y)
   have e3:=Metric.mem_closedBall.mp hz
   have a2:=Metric.mem_closedBall.mp hs
   apply Metric.mem_closedBall.mpr
   linarith
  have d1:DiffContOnCl Y P (Ŗ s (1/4:Á)):=by
   apply Ĕ
   rw[closure_ball _ (by norm_num:(1/4:Á)≠0)]
   exact hP.mono (fun z hz=>a1 z (b3 hz))
  have h:=Ģ (by norm_num:(0:Á)<1/4)
   d1 (fun z hz=>hb z (b3 (ī hz)))
  convert h using 1;ring
 have b2:(1:Y)∈j (2:Y) (3/2:Á):=by
  norm_num[Ù,dist_eq_norm]
 have d0 (s:Y) (hs:s∈j 2 (3/2:Á)):‖dslope P 1 s‖ <=4*B:=by
  by_cases b4:s=1
  ·subst s
   simpa only[dslope_same]using b1 1 b2
  ·rw[dslope_of_ne P b4,slope_def_field,norm_div]
   have hd:=(convex_closedBall (2:Y) (3/2:Á)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz=>(hP z (a1 z (ø (by norm_num) hz))).differentiableAt
     ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (a1 z (ø (by norm_num) hz)))) b1 b2 hs
   exact(div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr b4))).mpr hd
 constructor
 ·apply Ĕ
  rw[closure_ball _ (by norm_num:(3/2:Á)≠0)]
  exact(eZ hP).mono
   (fun z hz=>a1 z (ø (by norm_num) hz))
 ·intro s hs
  have a2:=ø (by norm_num:(3/2:Á)<=7/4) hs
  calc
   _<=‖al s*P s‖+‖dslope P 1 s‖ :=norm_add_le _ _
   _<=17*B+4*B:=by rw[norm_mul];gcongr;exact cR a2;exact hb s a2;exact d0 s hs
   _=_:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def au (p:ℕ) (f g:ArithmeticFunction Y):Prop:=
 ∀k:ℕ,f (p^k)=g (p^k)
lemma au.refl (p:ℕ) (f:ArithmeticFunction Y):au p f f:=fun _=>rfl
lemma au.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction Y}
  (hf:au p f f') (hg:au p g g'):au p (f*g) (f'*g'):=by
 intro k
 simp only[ù]
 apply Ã rfl
 intro x hx
 obtain⟨i,hi,a1⟩:=(qf hp).mp (Nat.mem_divisors.mp
  (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain⟨j,hj,a2⟩:=(qf hp).mp (Nat.mem_divisors.mp
  (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw[a1,a2,hf,hg]
lemma e7 {p:ℕ} (hp:p.Prime) (k:ℕ):
  (t:ArithmeticFunction Y) (p^k)=1:=by
 simp[hp.ne_zero]
lemma ed {p:ℕ} (hp:p.Prime) (k:ℕ):
  (1:ArithmeticFunction Y) (p^k)=(0:Y)^k:=by
 cases k with
 | zero=>simp
 | succ k=>
  have hn:p^(k+1)≠1:=by
   have h:1<p^(k+1):=one_lt_pow₀ hp.one_lt (by omega)
   omega
  simp[hp.ne_one]
lemma b8 {q p:ℕ} (χ:O Y q) (hp:p.Prime) (k:ℕ):
  toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:=by
 simp[toArithmeticFunction,hp.ne_zero]
lemma c6 {f g:ArithmeticFunction Y}
  (hf:∀n,0<=f n) (hg:∀n,0<=g n) (n:ℕ):0<=(f*g) n:=by
 rw[ù]
 exact Ô (fun x _=>mul_nonneg (hf x.1) (hg x.2))
noncomputable def aC {q r:ℕ}
  (χ:O Y q) (ψ:O Y r):ArithmeticFunction Y:=
 t*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·)*
  (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma cI {q r:ℕ}
  (χ:O Y q) (ψ:O Y r):
  (aC χ ψ).IsMultiplicative:=by
 exact((isMultiplicative_zeta.natCast.mul (Ö χ)).mul
  (Ö ψ)).mul
  ((Ö χ).pmul (Ö ψ))
lemma cS {q r:ℕ}
  (χ:O Y q) (ψ:O Y r):
  aC χ ψ=aC ψ χ:=by
 unfold aC
 rw[qU]
 ring
lemma dy {q r p:ℕ}
  (χ:O Y q) (ψ:O Y r) (hp:p.Prime)
  (hχ:χ (p:ZMod q)=0):
  au p (aC χ ψ) ψ.zetaMul:=by
 have hf:au p (toArithmeticFunction (χ ·)) 1:=by
  intro k
  rw[b8 χ hp,hχ,ed hp]
 have hh:au p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
  intro k
  rw[ĕ,b8 χ hp,b8 ψ hp,
   hχ,←mul_pow,zero_mul,ed hp]
 have h:=((au.refl p (t:ArithmeticFunction Y)).mul hp hf).mul hp
  (au.refl p (toArithmeticFunction (ψ ·)))|>.mul hp hh
 simpa only[mul_one,aC,Ĥ]using h
lemma dA {q r p:ℕ}
  (χ:O Y q) (ψ:O Y r) (hp:p.Prime)
  (hχ:χ (p:ZMod q)=1):
  au p (aC χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
 have hf:au p (toArithmeticFunction (χ ·)) t:=by
  intro k
  rw[b8 χ hp,hχ,one_pow,e7 hp]
 have hh:au p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
   (toArithmeticFunction (ψ ·)):=by
  intro k
  rw[ĕ,b8 χ hp,hχ,one_pow,one_mul]
 have h:=((au.refl p (t:ArithmeticFunction Y)).mul hp hf).mul hp
  (au.refl p (toArithmeticFunction (ψ ·)))|>.mul hp hh
 have he:(t:ArithmeticFunction Y)*t*
   toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:=by
  unfold Ĥ
  ring
 simpa only[he,aC]using h
lemma ij {q r p:ℕ}
  (χ:O Y q) (ψ:O Y r) (hp:p.Prime)
  (hχ:χ (p:ZMod q)=-1) (a1:ψ (p:ZMod r)=-1):
  au p (aC χ ψ) (χ.zetaMul*χ.zetaMul):=by
 have hg:au p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
  intro k
  rw[b8 ψ hp,b8 χ hp,hχ,a1]
 have hh:au p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
   t:=by
  intro k
  rw[ĕ,b8 χ hp,b8 ψ hp,
   hχ,a1,←mul_pow,neg_mul_neg,one_mul,one_pow,e7 hp]
 have h:=((au.refl p (t:ArithmeticFunction Y)).mul hp
  (au.refl p (toArithmeticFunction (χ ·)))).mul hp hg|>.mul hp hh
 have he:(t:ArithmeticFunction Y)*toArithmeticFunction (χ ·)*
   toArithmeticFunction (χ ·)*t=χ.zetaMul*χ.zetaMul:=by
  unfold Ĥ
  ring
 simpa only[he,aC]using h
lemma fW {q r:ℕ} {χ:O Y q}
  {ψ:O Y r} (hχ:χ^2=1) (a1:ψ^2=1) (n:ℕ):
  0<=aC χ ψ n:=by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0<=aC χ ψ (p^k):=by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q)with h0|h1|hm
  ·rw[dy χ ψ hp h0 k]
   exact Ë a1 _
  ·rw[dA χ ψ hp h1 k]
   exact c6 (Ë a1)
    (Ë a1) _
  ·rcases MulChar.isQuadratic_iff_sq_eq_one.mpr a1 (p:ZMod r)with h0|h1|a2
   ·rw[cS χ ψ,dy ψ χ hp h0 k]
    exact Ë hχ _
   ·rw[cS χ ψ,dA ψ χ hp h1 k]
    exact c6 (Ë hχ)
     (Ë hχ) _
   ·rw[ij χ ψ hp hm a2 k]
    exact c6 (Ë hχ)
     (Ë hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 ·simp
 ·simpa only[(cI χ ψ).multiplicative_factorization _ hn,
   sM,Ħ]using
   ñ (fun p b1=>hp p (ö b1) _)
end a8
end aa
namespace aa
namespace a8
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma j8 {q:ℕ} {χ:O Y q} (hχ:χ^2=1)
  (a:ZMod q):(χ a).im=0:=by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h<;>simp[h]
lemma jv {f:ℕ->Y} {c:Y} {D:Á}
  (hf:∀n,(f n).im=0) (hc:c.im=0) (hD:0<=D)
  (hb:∀t,1<t->‖a4 f c t‖ <=D) {x:Á} (hx:0<x):
  (ax f c x).im=0:=by
 have hi:=cj zero_lt_one hD (bt f c) hb
  (show 0<(x:Y).re from hx)
 have he:(aG (a4 f c) 1 x).im=0:=by
  unfold aG
  change RCLike.im (∫t in Ioi (1:Á),a4 f c t*(t:Y)^(-((x:Y)+1)))=0
  rw[←integral_im hi]
  apply integral_eq_zero_of_ae
  filter_upwards[o0 measurableSet_Ioi]with t ht
  have hp:((t:Y)^(-((x:Y)+1))).im=0:=by
   rw[show-((x:Y)+1)=(-(x+1):Á) by push_cast;rfl,
    ←r4 (by exact(zero_lt_one.trans ht).le:0<=t)]
   rfl
  change(a4 f c t*(t:Y)^(-((x:Y)+1))).im=0
  rw[Ė,hp,mul_zero,zero_add]
  have hz:(a4 f c t).im=0:=by simp[a4,Ė,hc,hf]
  rw[hz,zero_mul]
 simp[ax,Ė,hc,he]
lemma bq {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) (a1:χ^2=1) {x:Á} (hx:0<x):(χ.LFunction x).im=0:=by
 rw[←bJ hχ hx]
 apply jv _ (by simp) (by positivity:(0:Á)<=q+1)
  (fun t _=>bu hχ t) hx
 intro n
 simp only[ay]
 split_ifs<;>simp[j8 a1]
lemma bn {q:ℕ} [NeZero q] (χ:O Y q)
  {s:Y} (hs:1<s.re):
  ć (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s:=by
 apply(LSeriesSummable_congr _ (fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma c0 {q:ℕ} [NeZero q] (χ:O Y q)
  {s:Y} (hs:1<s.re):
  LSeries (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s=χ.LFunction s:=by
 rw[χ.LFunction_eq_LSeries hs]
 exact(LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma ds {s:Y} (hs:1<s.re):
  LSeries (t:ArithmeticFunction Y) s=E s:=by
 rw[show E s=riemannZeta s from rfl,←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp[hn]
lemma dS {q:ℕ} [NeZero q] (χ:O Y q)
  {s:Y} (hs:1<s.re):LSeries χ.zetaMul s=E s*χ.LFunction s:=by
 have hz:ć (t:ArithmeticFunction Y) s:=by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp[hn]
 rw[Ĥ,ĉ hz
  (bn χ hs),c0 χ hs,ds hs]
open scoped ComplexOrder in
lemma fi {q:ℕ} [NeZero q]
  {χ:O Y q} (a1:χ^2=1) {x:Á} (hx:1<x):
  0<(χ.LFunction x).re:=by
 have hp:=sw (Ë a1)
  (χ.isMultiplicative_zetaMul.map_one▸zero_lt_one)
  (lt_of_le_of_lt (æ
   (fun s hs=>χ.LSeriesSummable_zetaMul hs)) (show(1:EReal)<x by exact_mod_cast hx))
 rw[dS χ hx]at hp
 have hr:=(Complex.pos_iff.mp hp).1
 rw[ģ,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero]at hr
 exact(mul_pos_iff.mp hr).resolve_right (fun h=>(riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le)|>.2
lemma g3 {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) (a1:χ^2=1):0<(χ.LFunction 1).re:=by
 have hc:Continuous (fun x:Á=>(χ.LFunction x).re):=
  Complex.continuous_re.comp ((Æ hχ).continuous.comp
   ov)
 have hn:0<=(χ.LFunction 1).re:=by
  apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds:
   sn (fun x:Á=>(χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
  filter_upwards[self_mem_nhdsWithin]with x hx
  exact(fi a1 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply à hχ
 apply qL
 ·simpa using he.symm
 ·simpa using bq hχ a1 (x:=1) zero_lt_one
lemma fb {q:ℕ} [NeZero q]
  {χ:O Y q} (hχ:χ≠1) (a1:χ^2=1)
  {β:Á} (b2:0<β) (a2:β<=1)
  (hz:∀x∈ő β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
 by_contra! hn
 have hc:Continuous (fun x:Á=>(χ.LFunction x).re):=
  Complex.continuous_re.comp ((Æ hχ).continuous.comp
   ov)
 obtain⟨x,hx,b1⟩:=intermediate_value_Icc a2 hc.continuousOn
  (show(0:Á)∈ő ((χ.LFunction β).re) ((χ.LFunction 1).re) from
   ⟨hn,(g3 hχ a1).le⟩)
 apply hz x hx
 apply qL
 ·simpa using b1
 ·simpa using bq hχ a1 (b2.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def aw {q r:ℕ} (χ:O Y q)
  (ψ:O Y r):O Y (q*r):=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma jT {q m:ℕ} (χ:O Y q) (a1:q∣m)
  {n:ℕ} (hn:n.Coprime m):
  χ.changeLevel a1 (n:ZMod m)=χ (n:ZMod q):=by
 have h:=χ.changeLevel_eq_cast_of_dvd a1 (pT n hn)
 simp only[oS]at h
 rw[ZMod.cast_natCast a1]at h
 exact h
lemma j7 {q r n:ℕ} (χ:O Y q)
  (ψ:O Y r):aw χ ψ (n:ZMod (q*r))=
   χ (n:ZMod q)*ψ (n:ZMod r):=by
 by_cases hn:n.Coprime (q*r)
 ·simp only[aw,sh,jT _ _ hn]
 ·rw[pG _ (by rwa[í])]
  by_cases hq:n.Coprime q
  ·have hr:¬n.Coprime r:=fun hr=>hn (hq.mul_right hr)
   rw[ψ.map_nonunit (by rwa[í]),mul_zero]
  ·rw[χ.map_nonunit (by rwa[í]),zero_mul]
lemma i8 {q r:ℕ} {χ:O Y q}
  {ψ:O Y r} (hχ:χ^2=1) (a1:ψ^2=1):
  (aw χ ψ)^2=1:=by
 simp[aw,mul_pow,←map_pow,hχ,a1]
lemma fh {q r:ℕ} [NeZero q] [NeZero r]
  {χ:O Y q} {ψ:O Y r}
  (hχ:χ.IsPrimitive) (b1:ψ.IsPrimitive) (a1:ψ^2=1) (a2:q≠r):
  aw χ ψ≠1:=by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:=by rw[←map_pow,a1,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):=by
  calc
   _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
     ψ.changeLevel (dvd_mul_left r q):=by rw[mul_assoc,←pow_two,h2,mul_one]
   _=_:=by rw[show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:=congrArg qV he
 rw[ľ,ľ,
  hχ,b1]at hc
 exact a2 hc
lemma cJ {q r:ℕ} (χ:O Y q)
  (ψ:O Y r):
  toArithmeticFunction (aw χ ψ ·)=
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
 ext n
 by_cases hn:n=0
 ·simp[hn]
 ·rw[ĕ]
  simp[toArithmeticFunction,hn,j7]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma d9 {P:Y->Y} {a:ℕ->Y} {A B Q β ε:Á}
  (hP:Ĳ Y P {s:Y | 0<s.re})
  (hB:0<=B) (hb:∀s∈j (2:Y) (7/4:Á),‖P s‖<=B)
  (hA:0<=A) (hQ:2<=Q) (b4:12*A<=Q) (b3:21*B<=A*Q^4)
  (h0:3/4<=β) (f4:β<1) (f3:60*(1-β)<=ε)
  (ha:∀n,0<=a n) (d1:1<=a 1) (d2:ċ a<=1)
  (e3:∀s:Y,1<s.re->LSeries a s=E s*P s)
  (a1:(E β*P β).re<=0) (a2:(P 1).im=0):
  ((1-β)/(2*(2-β)))*Q^(-ε)<=(P 1).re:=by
 let H:=bf P
 have hR:P 1=((P 1).re:Y):=by apply qL<;>simp[a2]
 obtain⟨hf,hbound⟩:=gI hP hB hb
 have he:H=ᶠ[𝓝 (2:Y)] fun s=>LSeries a s-((P 1).re:Y)/(s-1):=by
  filter_upwards[(continuous_re.tendsto (2:Y)).eventually
   (lt_mem_nhds (by norm_num:(1:Á)<(2:Y).re))]with s hs
  have f1:s≠1:=by intro h;simp[h]at hs
  rw[show H s=bf P s from rfl,dh (by linarith) f1,
   ←e3 s hs,hR]
  simp only[q]
 have e4:ċ a<(2:Á):=d2.trans_lt (by exact_mod_cast(show(1:Á)<2 by norm_num))
 obtain⟨d0,ew⟩:=fK ha d1 e4 he
 have hz:1<2-β:=by linarith
 have f2:0<2-β:=by linarith
 have f5:2-β<(3/2:Á):=by linarith
 have hv:(∑' n:ℕ,aE H n*(2-β)^n)<=(P 1).re/((2-β)-1):=by
  rw[(iP hf.differentiableOn (by rwa[abs_of_pos f2])).tsum_eq]
  have b2:0<β:=by linarith
  have b1:(β:Y)≠1:=by intro h;have:=congrArg u h;simp at this;linarith
  rw[show(2-(2-β):Á)=β by ring]
  change(bf P β).re<=_
  rw[dh b2 b1,ġ,hR,
   ←ę,←Ġ,←oi,q]
  have ey:(P 1).re/(β-1)=-(P 1).re/((2-β)-1):=by
   rw[show β-1=-((2-β)-1) by ring,div_neg,neg_div]
  simp only[ę,q]
  rw[ey,neg_div,sub_neg_eq_add]
  exact add_le_of_nonpos_left a1
 have hn (n:ℕ):|aE H n|<=(A*Q^4)/(3/2)^n:=by
  apply(gK (by norm_num:(0:Á)<3/2) hf
   (fun s hs=>(hbound s (ī hs)).trans b3) n)
 have hr:=iO (ε:=ε) hA hQ b4 hz (by linarith) (by linarith) hn
  (by simpa[aE]using d0) ew hv
 convert hr using 1
 congr 2
 ring
lemma jR {β:Á} (b3:99/100<=β) (b2:β<1):
  (E β).re<0:=by
 have b1:0<β:=by linarith
 have a1:(β:Y)≠1:=by intro h;have:=congrArg u h;simp at this;linarith
 have a2:(β:Y)∈j 2 (7/4:Á):=by
  rw[Ù,dist_eq_norm,←po,←Ġ,
   m,Q,abs_of_neg (by linarith:β-2<0)]
  linarith
 have hb:=(Ò (al β)).trans (cR a2)
 rw[cB b1 a1,ġ,←ę,
  ←Ġ,←oi,q]at hb
 have hd:1/(β-1)<=-100:=(div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma cQ {s:Y} (hs:1<s.re):
  ć (t:ArithmeticFunction Y) s:=by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp[hn]
lemma fB {q r:ℕ} [NeZero q] [NeZero r]
  (χ:O Y q) (ψ:O Y r) {s:Y} (hs:1<s.re):
  ć (aC χ ψ) s:=by
 rw[aC,←cJ]
 exact Ø
  (Ø
   (Ø (cQ hs) (bn χ hs))
   (bn ψ hs)) (bn (aw χ ψ) hs)
lemma j1 {q r:ℕ} [NeZero q] [NeZero r]
  (χ:O Y q) (ψ:O Y r) {s:Y} (hs:1<s.re):
  LSeries (aC χ ψ) s=
   E s*(χ.LFunction s*ψ.LFunction s*(aw χ ψ).LFunction s):=by
 have hz:=cQ hs
 have hχ:=bn χ hs
 have a1:=bn ψ hs
 have hp:=bn (aw χ ψ) hs
 rw[aC,←cJ,
  ĉ (Ø (Ø hz hχ) a1) hp,
  ĉ (Ø hz hχ) a1,
  ĉ hz hχ,ds hs,
  c0 χ hs,c0 ψ hs,
  c0 (aw χ ψ) hs]
 ring
lemma ft {q:ℕ} [NeZero q]
  {χ:O Y q} (hχ:χ≠1) (a1:χ^2=1)
  {β ε:Á} (b2:99/100<=β) (a2:β<1) (b1:60*(1-β)<=ε)
  (hq:(4032:Á)<=q+1) (hz:∀x∈ő β 1,χ.LFunction x≠0):
  ((1-β)/(2*(2-β)))*((q:Á)+1)^(-ε)<=‖χ.LFunction 1‖ :=by
 have hQ:(2:Á)<=q+1:=by linarith
 have hpow:(q:Á)+1<=((q:Á)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
 have hv:(E β*χ.LFunction β).re<=0:=by
  rw[ģ,bq hχ a1 (by linarith),mul_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (jR b2 a2).le
   (fb hχ a1 (by linarith) a2.le hz).le
 apply le_trans _ (Ò _)
 apply d9 (a:=χ.zetaMul) (A:=336) (B:=16*((q:Á)+1))
  (Æ hχ).differentiableOn (by positivity)
  (fun s hs=>bX hχ hs) (by norm_num) hQ
  (by norm_num;exact hq) (by nlinarith) (by linarith) a2 b1
  (Ë a1)
  (by simp only[χ.isMultiplicative_zetaMul.map_one,le_refl])
  (æ (fun s hs=>χ.LSeriesSummable_zetaMul hs))
  (fun s hs=>dS χ hs) hv
  (by simpa using bq hχ a1 (x:=1) zero_lt_one)
lemma j2 {q r:ℕ} [NeZero q] [NeZero r]
  {χ:O Y q} {ψ:O Y r}
  (hχ:χ≠1) (b2:ψ≠1) (hp:aw χ ψ≠1)
  {s:Y} (hs:s∈j 2 (7/4:Á)):
  ‖χ.LFunction s*ψ.LFunction s*(aw χ ψ).LFunction s‖<=
   16^3*((q:Á)+1)^2*((r:Á)+1)^2:=by
 have a2:(0:Á)<=q:=V q
 have b1:(0:Á)<=r:=V r
 have a1:=bX hp hs
 simp only[ż]at a1
 calc
  _<=(16*((q:Á)+1))*(16*((r:Á)+1))*(16*((q:Á)*r+1)):=by
   simp only[norm_mul]
   gcongr
   ·exact bX hχ hs
   ·exact bX b2 hs
  _<=_:=by nlinarith[mul_nonneg a2 b1]
lemma fw {q r:ℕ} [NeZero q] [NeZero r]
  {χ:O Y q} {ψ:O Y r}
  (hχ:χ≠1) (a1:χ^2=1) (b1:ψ≠1) (a2:ψ^2=1)
  (hp:aw ψ χ≠1) {β ε:Á}
  (e4:3/4<=β) (d1:β<1) (b3:60*(1-β)<=ε)
  (hq:(12*(21*16^3*((r:Á)+1)^2))<=q+1) (e3:(2:Á)<=q+1)
  (hz:ψ.LFunction β=0):
  ((1-β)/(2*(2-β)))*((q:Á)+1)^(-ε)<=
   ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(aw ψ χ).LFunction 1‖ :=by
 let P:=fun s=>ψ.LFunction s*χ.LFunction s*(aw ψ χ).LFunction s
 have hd:Differentiable Y P:=
  ((Æ b1).mul
   (Æ hχ)).mul
   (Æ hp)
 have hpow:((q:Á)+1)^2<=((q:Á)+1)^4:=
  pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀s∈j (2:Y) (7/4:Á),
   ‖P s‖<=16^3*((r:Á)+1)^2*((q:Á)+1)^2:=fun s hs=>j2 b1 hχ hp hs
 have d0:(ψ.LFunction 1).im=0:=by simpa using bq b1 a2 (x:=1) zero_lt_one
 have b4:(χ.LFunction 1).im=0:=by simpa using bq hχ a1 (x:=1) zero_lt_one
 have d2:((aw ψ χ).LFunction 1).im=0:=by
  simpa using bq hp (i8 a2 a1) (x:=1) zero_lt_one
 have b2:(P 1).im=0:=by simp[P,Ė,d0,b4,d2]
 have hR:=d9 (P:=P) (a:=aC ψ χ)
  (A:=21*16^3*((r:Á)+1)^2) (B:=16^3*((r:Á)+1)^2*((q:Á)+1)^2)
  hd.differentiableOn (by positivity) hb (by positivity) e3 hq
  (by nlinarith[À hpow (by positivity:(0:Á)<=21*16^3*((r:Á)+1)^2)])
  e4 d1 b3 (fW a2 a1)
  (by simp only[(cI ψ χ).map_one,le_refl])
  (æ
   (fun s hs=>fB ψ χ hs))
  (fun s hs=>j1 ψ χ hs) (by simp[P,hz]) b2
 have:=hR.trans (Ò (P 1))
 simpa only[P,norm_mul]using this
lemma ix {ε:Á} (hε:0<ε) (h6:ε<=1):
  ∃c Q₀:Á,0<c/\∀(q:ℕ) [NeZero q] (χ:O Y q),
   χ.IsPrimitive->χ≠1->χ^2=1->Q₀<=(q:Á)+1->c*((q:Á)+1)^(-ε)<=‖χ.LFunction 1‖ :=by
 classical
 let a1:Á:=1-ε/240
 have d0:99/100<=a1:=by dsimp [a1];linarith
 have d2:a1<1:=by dsimp [a1];linarith
 by_cases hex:∃r:ℕ,∃ψ:O Y (r+1),
   ψ.IsPrimitive/\ψ≠1/\ψ^2=1/\∃β∈ő a1 1,ψ.LFunction β=0
 ·obtain⟨r,ψ,e3,b4,f5,β,b1,hzero⟩:=hex
  have f4:β<1:=lt_of_le_of_ne b1.2 (by
   intro he
   apply à b4
   simpa[he]using hzero)
  have hh:99/100<=β:=d0.trans b1.1
  have f1:60*(1-β)<=ε/2:=by dsimp [a1]at b1;linarith[b1.1]
  obtain⟨K,hK,d1⟩:=gY (by linarith:0<ε/4)
   (by linarith:ε/4<=1/2)
  let D:Á:=3*((r:Á)+3)
  let U:Á:=‖ψ.LFunction 1‖*K*D^(ε/2)
  have hD:0<D:=by dsimp [D];positivity
  have hU:0<U:=by
   exact mul_pos (mul_pos (norm_pos_iff.mpr (à b4)) hK)
    (Õ hD _)
  let c:Á:=(1-β)/(2*(2-β))/U
  have hc:0<c:=div_pos (div_pos (by linarith) (by linarith)) hU
  refine⟨c,max (12*(21*16^3*(((r+1:ℕ):Á)+1)^2)) ((r:Á)+3),hc,?_⟩
  intro q _ χ b2 hχ a2 hq
  have h3:(2:Á)<=q+1:=by have:=(le_max_right _ _).trans hq;have:(0:Á)<=r:=V r;linarith
  have h4:r+1≠q:=by
   have hr:=(le_max_right _ _).trans hq
   intro he
   rw[←he]at hr
   push_cast at hr
   linarith
  have hp:aw ψ χ≠1:=
   fh e3 b2 a2 h4
  have hl:=fw hχ a2 b4 f5 hp
   (by linarith) f4 f1 ((le_max_left _ _).trans hq) h3 hzero
  have hb:=d1 ((r+1)*q) (aw ψ χ) hp 1 (by simp;linarith)
  have b3:0<(q:Á)+1:=by positivity
  have he:2*(ε/4)=ε/2:=by ring
  rw[he]at hb
  have h5:(((r+1)*q:ℕ):Á)+2<=((r:Á)+3)*((q:Á)+1):=by push_cast;nlinarith[V (α:=Á) q,V (α:=Á) r]
  have h8:‖(aw ψ χ).LFunction 1‖<=K*D^(ε/2)*((q:Á)+1)^(ε/2):=by
   apply hb.trans
   simp only[norm_one]
   calc
    K*(((((r+1)*q:ℕ):Á)+2)*(1+2))^(ε/2)<=K*(D*((q:Á)+1))^(ε/2):=by
     apply À _ hK.le
     apply ë (by positivity) _ (by linarith)
     dsimp [D]
     nlinarith
    _=_:=by rw[ÿ hD.le b3.le];ring
  have ew:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(aw ψ χ).LFunction 1‖<=
    U*((q:Á)+1)^(ε/2)*‖χ.LFunction 1‖ :=by
   calc
    _<=‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:Á)+1)^(ε/2)):=by gcongr
    _=_:=by dsimp [U];ring
  have f3:=hl.trans ew
  have h0:0<((q:Á)+1)^(ε/2):=Õ b3 _
  have f2:((q:Á)+1)^(-ε)*((q:Á)+1)^(ε/2)=((q:Á)+1)^(-(ε/2)):=by
   rw[←i b3];congr 1;ring
  have e4:U*(c*((q:Á)+1)^(-ε)*((q:Á)+1)^(ε/2))<=
    U*(‖χ.LFunction 1‖*((q:Á)+1)^(ε/2)):=by
   calc
    U*(c*((q:Á)+1)^(-ε)*((q:Á)+1)^(ε/2))=
      ((1-β)/(2*(2-β)))*((q:Á)+1)^(-(ε/2)):=by
     rw[mul_assoc c,f2]
     dsimp [c]
     field_simp
    _<=U*(‖χ.LFunction 1‖*((q:Á)+1)^(ε/2)):=by simpa only[mul_assoc,mul_left_comm,mul_comm]using f3
  exact(mul_le_mul_iff_left₀ h0).mp ((mul_le_mul_iff_right₀ hU).mp e4)
 ·refine⟨(1-a1)/(2*(2-a1)),4032,div_pos (by linarith) (by linarith),?_⟩
  intro q hq χ b2 hχ a2 ey
  apply ft hχ a2 d0 d2
   (by dsimp [a1];linarith) ey
  intro x hx hz
  apply hex
  cases q with
  | zero=>exact(pz 0 rfl).elim
  | succ q=>exact⟨q,χ,b2,hχ,a2,x,hx,hz⟩
lemma jq {ι:Type*} (S:Ç ι) (f:ι->Á)
  (hf:∀i∈S,0<f i):∃c:Á,0<c/\∀i∈S,c<=f i:=by
 classical
 induction S using ŵ with
 | empty=>exact⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih=>
  obtain⟨c,hc,a1⟩:=ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
  refine⟨min c (f a),lt_min hc (hf a (ow _ _)),?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  ·exact min_le_right _ _
  ·exact(min_le_left _ _).trans (a1 i hi)
lemma gZ (N:ℕ):
  ∃c:Á,0<c/\∀(q:ℕ) [NeZero q] (χ:O Y q),
   q<=N->χ≠1->c<=‖χ.LFunction 1‖ :=by
 classical
 induction N with
 | zero=>exact⟨1,zero_lt_one,fun q _ χ hq _=>(pz q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih=>
  obtain⟨c,hc,a1⟩:=ih
  obtain⟨d,hd,a2⟩:=jq
   ((y:Ç (O Y (N+1))).filter (·≠1))
   (fun χ=>‖χ.LFunction 1‖) (fun χ hχ=>
    norm_pos_iff.mpr (à (Finset.mem_filter.mp hχ).2))
  refine⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hq hχ
  rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
  ·exact(min_le_right _ _).trans (a2 χ (by simp[hχ]))
  ·exact(min_le_left _ _).trans (a1 q χ hq hχ)
theorem ks {ε:Á} (hε:0<ε) (a1:ε<=1):
  ∃c:Á,0<c/\∀(q:ℕ) [NeZero q] (χ:O Y q),
   χ.IsPrimitive->χ≠1->χ^2=1->c*((q:Á)+1)^(-ε)<=‖χ.LFunction 1‖ :=by
 obtain⟨c,Q₀,hc,b2⟩:=ix hε a1
 obtain⟨d,hd,b3⟩:=gZ ⌈Q₀⌉₊
 refine⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ b1 hχ a2
 by_cases hq:Q₀<=(q:Á)+1
 ·exact(Â (min_le_left _ _) (w (by positivity) _)).trans
   (b2 q χ b1 hχ a2 hq)
 ·have b4:q<=⌈Q₀⌉₊:=by
   have:=Ň Q₀
   have:(q:Á)<=(⌈Q₀⌉₊:Á):=by linarith
   exact_mod_cast this
  have hp:((q:Á)+1)^(-ε)<=1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=V (α:=Á) q;linarith) (by linarith)
  exact(mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
   ((min_le_right _ _).trans (b3 q χ b4 hχ))
end a8
end aa
namespace aa
namespace a8
section
open Complex Filter Topology Set MeasureTheory Finset
lemma iK {f:ℕ->Y} {q:ℕ} {D:Á} (hq:0<q) (hD:0<=D)
  (hp:∀n,f (q+n)=f n) (hz:∑n∈range q,f n=0)
  (hb:∀n,‖f n‖<=D) (N:ℕ):‖∑n∈range N,f n‖<=q*D:=by
 induction N using oK with
 | h N ih=>
  by_cases hN:N<q
  ·calc
    _<=∑n∈range N,‖f n‖ :=norm_sum_le _ _
    _<=∑_n∈range N,D:=H (fun n _=>hb n)
    _=N*D:=by simp
    _<=q*D:=Â (by exact_mod_cast hN.le) hD
  ·have he:q+(N-q)=N:=oC (not_lt.mp hN)
   rw[←he,rt,hz,zero_add]
   simp_rw[hp]
   exact ih _ (r8 (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def aX {q:ℕ} (χ:O Y q):Y:=
 (∑n∈range q,χ (n:ZMod q))/(q:Y)
lemma ct {q:ℕ} [NeZero q] (χ:O Y q):
  ‖aX χ‖<=1:=by
 rw[aX,norm_div,pc]
 apply(div_le_one (by exact_mod_cast od q:(0:Á)<q)).mpr
 calc
  _<=∑n∈range q,‖χ (n:ZMod q)‖ :=norm_sum_le _ _
  _<=∑_n∈range q,(1:Á):=H (fun n _=>χ.norm_le_one _)
  _=q:=by simp
lemma jl {q:ℕ} [NeZero q] {χ:O Y q} (hχ:χ≠1):
  aX χ=0:=by simp[aX,dN hχ]
lemma cO {q:ℕ} [NeZero q] (χ:O Y q)
  {t:Á} (ht:1<=t):
  ‖a4 (ay (fun n=>χ (n:ZMod q))) (aX χ) t‖<=2*q+3:=by
 let c:=aX χ
 have hc:‖c‖<=1:=ct χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖<=2:=(norm_sub_le _ _).trans (by linarith[χ.norm_le_one (n:ZMod q)])
 have hz:∑n∈range q,(χ (n:ZMod q)-c)=0:=by
  rw[ý,ê,os,nsmul_eq_mul]
  dsimp [c,aX]
  have hq:(q:Y)≠0:=by exact_mod_cast pz q
  field_simp
  ring
 have hr:=iK (od q) (by norm_num:(0:Á)<=2)
  (f:=fun n=>χ (n:ZMod q)-c) (by intro n;simp) hz hb (⌊t⌋₊+1)
 have he:∑n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)=
   χ (0:ZMod q)-c+∑n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
  rw[og,←Ę (x ⌊t⌋₊)]
  simp
  ring
 have a2:0<=t:=by linarith
 have a1:‖(⌊t⌋₊:Y)-(t:Y)‖<=1:=by
  rw[←ó,←Ġ,m,Q,
   abs_of_nonpos (sub_nonpos.mpr (Ü a2))]
  have:=Ñ t
  linarith
 have heq:a4 (ay (fun n=>χ (n:ZMod q))) c t=
   (∑n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:Y)-(t:Y)):=by
  rw[he]
  simp only[a4,cn,ý,ê,o9,
   pY,nsmul_eq_mul]
  ring
 rw[heq]
 calc
  _<=‖∑n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:Y)-(t:Y))‖ :=
   (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  _<=(q:Á)*2+2+1:=by
   gcongr
   ·simpa using hb 0
   ·rw[norm_mul];exact(mul_le_mul hc a1 (norm_nonneg _) zero_le_one).trans_eq (by ring)
  _=_:=by ring
lemma f7 {q:ℕ} [NeZero q] (χ:O Y q)
  {s:Y} (hs:1<s.re):
  χ.LFunction s=ax (ay (fun n=>χ (n:ZMod q))) (aX χ) s+
   aX χ/(s-1):=by
 rw[c9 (bd (fun n=>χ.norm_le_one _))
  (by positivity:(0:Á)<=2*q+3) (fun t ht=>cO χ ht.le) hs,
  sub_add_cancel,c8,←χ.LFunction_eq_LSeries hs]
lemma cN {ε:Á} (hε:0<ε) (a1:ε<=1/2):
  ∃K:Á,0<K/\∀(q:ℕ) [NeZero q] (χ:O Y q),χ≠1->
   ∀s:Y,1-ε/2<= s.re->‖deriv χ.LFunction s‖<=K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain⟨K,hK,h⟩:=cK hε a1
 refine⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:ax (ay (fun n=>χ (n:ZMod q))) 0=ᶠ[𝓝 s] χ.LFunction:=by
  filter_upwards[(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0<s.re))]with z hz
  exact bJ hχ hz
 rw[←he.deriv_eq]
 have hb:=h _ 0 (q+1) (bK _) (bd (fun n=>χ.norm_le_one _))
  (by simp) (by positivity) (fun t _=>bu hχ t) s hs
 convert hb using 1
 congr 3
 ring
noncomputable def aS {q:ℕ} (χ:O Y q):Y->Y:=
 ax (ay (fun n=>χ (n:ZMod q))) (aX χ)
lemma cu {ε:Á} (hε:0<ε) (b2:ε<=1/2):
  ∃K:Á,1<=K/\∀(q:ℕ) [NeZero q] (χ:O Y q) (t:Á),
   (∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->
    ‖aS χ s‖<=K*((q+2)*(|t|+2))^(2*ε))/\
   (χ≠1->∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->
    ‖deriv χ.LFunction s‖<=K*((q+2)*(|t|+2))^(2*ε)):=by
 obtain⟨a1,b3,h₀⟩:=bT hε b2
 obtain⟨a2,b4,h₁⟩:=cN hε b2
 let K:=1+a1*8^(2*ε)+a2*4^(2*ε)
 have d0:0<=a1*8^(2*ε):=by positivity
 have hp₁:0<=a2*4^(2*ε):=by positivity
 have hK:1<=K:=by dsimp [K];linarith
 refine⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:Á)<=q:=V q
 have ht:0<=|t| :=abs_nonneg t
 have hp:0<=((q:Á)+2)*(|t|+2):=by positivity
 have he:0<=2*ε:=by positivity
 constructor
 ·intro s hs hn
  have hb:=h₀ _ (aX χ) (2*q+3) (bK _)
   (bd (fun n=>χ.norm_le_one _)) (ct χ)
   (by positivity) (fun t ht=>cO χ ht) s (by linarith)
  change‖aS χ s‖<=_ at hb
  have b1:(2*q+3+1)*(‖s‖+2)<=8*(((q:Á)+2)*(|t|+2)):=by
   nlinarith[mul_nonneg (show(0:Á)<=2*q+4 by positivity) (sub_nonneg.mpr hn)]
  calc
   _<=a1*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
   _<=a1*(8*(((q:Á)+2)*(|t|+2)))^(2*ε):=
    À (ë (by positivity) b1 he) b3.le
   _=(a1*8^(2*ε))*(((q:Á)+2)*(|t|+2))^(2*ε):=by rw[ÿ (by norm_num) hp];ring
   _<=_:=by gcongr;dsimp [K];linarith
 ·intro hχ s hs hn
  have hb:=h₁ q χ hχ s (by linarith)
  have b1:(q+2)*(‖s‖+2)<=4*(((q:Á)+2)*(|t|+2)):=by
   nlinarith[mul_nonneg (show(0:Á)<=q+2 by positivity) (sub_nonneg.mpr hn)]
  calc
   _<=a2*((q+2)*(‖s‖+2))^(2*ε):=hb
   _<=a2*(4*(((q:Á)+2)*(|t|+2)))^(2*ε):=
    À (ë (by positivity) b1 he) b4.le
   _=(a2*4^(2*ε))*(((q:Á)+2)*(|t|+2))^(2*ε):=by rw[ÿ (by norm_num) hp];ring
   _<=_:=by gcongr;dsimp [K];linarith
lemma cv {f:Y->Y} {t D:Á} (hf:Differentiable Y f)
  (hb:∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->‖deriv f s‖<=D)
  {z w:Y} (hz:1<=z.re) (hw:1<=w.re)
  (a2:‖z‖+2<=4*(|t|+2)) (a1:‖w‖+2<=4*(|t|+2)):
  ‖f z-f w‖<=D*‖z-w‖ :=by
 let S:={s:Y | 1<= s.re}∩j 0 (4*(|t|+2)-2)
 have hS:Convex Á S:=(convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply ą (s:=S) (fun z _=>hf z) ?_ hS
   ⟨hw,by simp[Ù,dist_zero_right];linarith⟩
   ⟨hz,by simp[Ù,dist_zero_right];linarith⟩
 intro s hs
 exact hb s hs.1 (by have:=hs.2;simp only[Ù,dist_zero_right]at this;linarith)
end
lemma dJ {a D E:Á} (ha:0<=a) (hD:1<=D) (hE:1<=E)
  (h:∀δ:Á,0<δ->δ<=1->1<=(2*D/δ)^3*(a+D*δ)^4*E):
  1/(256*D^6*E)<=a:=by
 have b1:0<D:=by linarith
 have b2:0<E:=by linarith
 let δ:=1/(256*D^7*E)
 have a2:0<δ:=by dsimp [δ];positivity
 have a1:δ<=1:=by
  have hp:(1:Á)<=D^7:=one_le_pow₀ hD
  have b3:(1:Á)<=D^7*E:=one_le_mul_of_one_le_of_one_le hp hE
  dsimp [δ]
  apply(div_le_one (by positivity)).mpr
  linarith
 have he:1/(256*D^6*E)=D*δ:=by dsimp [δ];field_simp
 rw[he]
 by_contra! han
 have hb:a+D*δ<=2*D*δ:=by linarith
 have hh:=h δ a2 a1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E<=(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ];field_simp;norm_num
 rw[hv]at hu
 linarith
open Complex Filter Topology Finset
lemma aP {δ t u:Á} (a2:0<=δ) (a1:δ<=1) (hu:|u|<=2*|t|):
  ‖(1:Y)+δ+I*u‖+2<=4*(|t|+2):=by
 have h:=Ř ((1:Y)+δ+I*u)
 simp only[ĸ,pZ,q,ģ,Ĺ,
  ĺ,õ,mul_zero,zero_mul,sub_self,add_zero,İ,
  pq,Ė,one_mul,zero_add]at h
 rw[abs_of_nonneg (by linarith:(0:Á)<=1+δ)]at h
 linarith[abs_nonneg t]
lemma bG {q:ℕ} [NeZero q] (χ:O Y q)
  {s:Y} (hs:1<s.re):
  ‖χ.LFunction s‖<=‖aS χ s‖+1/‖s-1‖ :=by
 rw[f7 χ hs]
 apply(norm_add_le _ _).trans
 dsimp [aS]
 apply add_le_add le_rfl
 rw[norm_div]
 exact È (ct χ) (norm_nonneg _)
lemma fC {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) {s:Y} (hs:0<s.re):aS χ s=χ.LFunction s:=by
 rw[aS,jl hχ,bJ hχ hs]
lemma gT {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) {t c K P:Á} (hc:0<c) (_hc1:c<=1) (hK:1<=K) (hP:1<=P)
  (hr:∀ψ:O Y q,∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->
   ‖aS ψ s‖<=K*P)
  (hd:∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->‖deriv χ.LFunction s‖<=K*P)
  (hh:χ^2=1->c/P<=‖χ.LFunction 1‖):
  min (c/2) (1/(256*K^6*(K+K/c)))/P^8<=‖χ.LFunction (1+I*t)‖ :=by
 have b3:0<K:=by linarith
 have h5:0<P:=by linarith
 have hC:0<K+K/c:=by positivity
 have h3:1<=K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have ey:‖(1:Y)+I*t‖+2<=4*(|t|+2):=by
  simpa using aP (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith[abs_nonneg t])
 have h8:‖(1:Y)‖+2<=4*(|t|+2):=by norm_num;linarith[abs_nonneg t]
 by_cases b4:χ^2=1/\|t|<=c/(2*K*P^2)
 ·have d2:=cv (Æ hχ) hd
   (z:=1) (w:=1+I*t) (by simp) (by simp) h8 ey
  have f2:‖(1:Y)-(1+I*t)‖=|t| :=by
   rw[show(1:Y)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,sH,one_mul,
    m,Q]
  rw[f2]at d2
  have hu:‖χ.LFunction 1-χ.LFunction (1+I*t)‖<=c/(2*P):=by
   calc
    _<=K*P*|t| :=d2
    _<=K*P*(c/(2*K*P^2)):=À b4.2 (by positivity)
    _=_:=by field_simp
  have h0:c/(2*P)<=‖χ.LFunction (1+I*t)‖ :=by
   have f5:=norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
   rw[sub_add_cancel]at f5
   have he:c/P=2*(c/(2*P)):=by ring
   have f4:=hh b4.1
   rw[he]at f4
   linarith
  have h6:P<=P^8:=by simpa using pow_le_pow_right₀ hP (show(1:ℕ)<=8 by norm_num)
  calc
   _<=(c/2)/P^8:=È (min_le_left _ _) (by positivity)
   _<=(c/2)/P:=div_le_div_of_nonneg_left (by positivity) h5 h6
   _=c/(2*P):=by ring
   _<=_:=h0
 ·have h4:1/(256*(K*P)^6*((K+K/c)*P^2))<=‖χ.LFunction (1+I*t)‖ :=by
   apply dJ (norm_nonneg _) h3
    (one_le_mul_of_one_le_of_one_le (by linarith[div_pos b3 hc]) (one_le_pow₀ hP))
   intro δ a1 b2
   have hz:((1:Y)+δ+I*t).re=1+δ:=by simp
   have b1:((1:Y)+δ+2*I*t).re=1+δ:=by simp
   have f3:=aP a1.le b2 (t:=t) (u:=t) (by linarith[abs_nonneg t])
   have e3:‖(1:Y)+δ+2*I*t‖+2<=4*(|t|+2):=by
    simpa only[show I*((2*t:Á):Y)=2*I*t by push_cast;ring]using
     aP a1.le b2 (t:=t) (u:=2*t) (by rw[abs_mul];norm_num)
   have hA:‖Ð q (1+δ)‖<=2*(K*P)/δ:=by
    have hn:‖(1:Y)+δ‖+2<=4*(|t|+2):=by
     simpa using aP a1.le b2 (t:=t) (u:=0) (by simp)
    have a2:=hr (1:O Y q) (1+δ) (by simp;linarith) hn
    have hp:=bG (1:O Y q)
     (s:=1+δ) (by simp;linarith)
    have d0:‖(1:Y)+δ-1‖=δ:=by simp[m,Q,abs_of_pos a1]
    rw[d0]at hp
    change‖ú (1:O Y q) (1+δ)‖<=_
    apply(hp.trans (add_le_add a2 le_rfl)).trans
    apply(le_div_iff₀ a1).mpr
    have hd:(K*P)*δ<=K*P:=mul_le_of_le_one_right (by positivity) b2
    field_simp
    nlinarith
   have hv:‖χ.LFunction (1+δ+I*t)‖<=‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
    have hl:=cv (Æ hχ) hd
     (z:=1+δ+I*t) (w:=1+I*t) (by simp;linarith) (by simp) f3 ey
    have d0:‖(1:Y)+δ+I*t-(1+I*t)‖=δ:=by
     rw[show(1:Y)+δ+I*t-(1+I*t)=(δ:Y) by ring,m,Q,abs_of_pos a1]
    rw[d0]at hl
    have ht:=norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
    rw[sub_add_cancel]at ht
    linarith
   have hB:‖(χ^2).LFunction (1+δ+2*I*t)‖<=(K+K/c)*P^2:=by
    by_cases ew:χ^2=1
    ·have ht:c/(2*K*P^2)< |t| :=lt_of_not_ge (fun ht=>b4 ⟨ew,ht⟩)
     have hF:0< |t| :=(by positivity:0<c/(2*K*P^2)).trans ht
     have hp:=bG (χ^2) (s:=1+δ+2*I*t) (by rw[b1];linarith)
     have hn:2*|t|<=‖(1:Y)+δ+2*I*t-1‖ :=by
      have h:=ç ((1:Y)+δ+2*I*t-1)
      simpa[abs_mul]using h
     have f1:1/‖(1:Y)+δ+2*I*t-1‖<=K*P^2/c:=by
      apply(div_le_div_of_nonneg_left zero_le_one (by positivity:0<2*|t|) hn).trans
      apply(div_le_iff₀ (by positivity:0<2*|t|)).mpr
      have hE:=(div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
      rw[div_mul_eq_mul_div]
      apply(le_div_iff₀ hc).mpr
      nlinarith
     have a2:=hr (χ^2) (1+δ+2*I*t) (by rw[b1];linarith) e3
     have d1:P<=P^2:=by nlinarith
     have h:=hp.trans (add_le_add a2 f1)
     apply h.trans
     calc
      K*P+K*P^2/c<=K*P^2+K*P^2/c:=add_le_add (À d1 b3.le) le_rfl
      _=_:=by ring
    ·have a2:=hr (χ^2) (1+δ+2*I*t) (by rw[b1];linarith) e3
     rw[fC ew (by rw[b1];linarith)]at a2
     have d1:P<=P^2:=by nlinarith
     exact a2.trans (by nlinarith[À d1 b3.le,div_pos b3 hc])
   have e4:=χ.norm_LFunction_product_ge_one a1 t
   simp only[norm_mul,norm_pow]at e4
   exact e4.trans (by gcongr)
  calc
   _<=(1/(256*K^6*(K+K/c)))/P^8:=È (min_le_right _ _) (by positivity)
   _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
   _<=_:=h4
lemma iW {ε:Á} (hε:0<ε) (e4:ε<=1):
  ∃c:Á,0<c/\∀(q:ℕ) [NeZero q] (χ:O Y q),
   χ.IsPrimitive->χ≠1->∀t:Á,
    c*(((q:Á)+2)*(|t|+2))^(-ε)<=‖χ.LFunction (1+I*t)‖ :=by
 obtain⟨K,hK,a2⟩:=cu (by linarith:0<ε/16) (by linarith:ε/16<=1/2)
 obtain⟨b2,b1,b3⟩:=ks (by linarith:0<ε/8) (by linarith:ε/8<=1)
 let c:=min b2 1
 have hc:0<c:=lt_min b1 zero_lt_one
 have d2:c<=1:=min_le_right _ _
 let d:=min (c/2) (1/(256*K^6*(K+K/c)))
 have ew:0<K:=by linarith
 have hd:0<d:=by dsimp [d];positivity
 refine⟨d,hd,?_⟩
 intro q _ χ d0 hχ t
 let X:Á:=((q:Á)+2)*(|t|+2)
 let P:Á:=X^(ε/8)
 have hX:1<=X:=by dsimp [X];nlinarith[V (α:=Á) q,abs_nonneg t]
 have a1:0<X:=by linarith
 have hP:1<=P:=Þ hX (by positivity)
 have he:2*(ε/16)=ε/8:=by ring
 have e3:χ^2=1->c/P<=‖χ.LFunction 1‖ :=by
  intro b4
  have hq:(q:Á)+1<=X:=by dsimp [X];nlinarith[V (α:=Á) q,abs_nonneg t]
  calc
   c/P=c*X^(-(ε/8)):=by rw[Ý a1.le];rfl
   _<=b2*((q:Á)+1)^(-(ε/8)):=by
    apply mul_le_mul (min_le_left _ _) (þ (by positivity) hq (by linarith))
     (w a1.le _) b1.le
   _<=_:=b3 q χ d0 hχ b4
 have hh:=gT hχ hc d2 hK hP
  (fun ψ s hs hn=>by simpa only[he]using(a2 q ψ t).1 s hs hn)
  (fun s hs hn=>by simpa only[he]using(a2 q χ t).2 hχ s hs hn) e3
 have d1:P^8=X^ε:=by
  dsimp [P]
  rw[←Ď a1.le]
  congr 1
  norm_num
 change d/P^8<=_ at hh
 rw[d1]at hh
 change d*X^(-ε)<=_
 simpa only[Ý a1.le,div_eq_mul_inv]using hh
lemma dk {q:ℕ} [NeZero q] (χ:O Y q)
  {t K P δ:Á} (hK:1<=K) (hP:1<=P) (a1:0<δ) (a2:δ<=1)
  (hr:∀ψ:O Y q,∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->
   ‖aS ψ s‖<=K*P):
  δ/(2*K*P)<=‖χ.LFunction (1+δ+I*t)‖ :=by
 have b4:1<=K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have b2:0<K*P:=by linarith
 have hb (ψ:O Y q) (u:Á) (hu:|u|<=2*|t|):
   ‖ψ.LFunction (1+δ+I*u)‖<=2*K*P/δ:=by
  have hp:=bG ψ (s:=1+δ+I*u) (by simp;linarith)
  have hn:δ<=‖(1:Y)+δ+I*u-1‖ :=by
   simpa using Ò ((1:Y)+δ+I*u-1)
  have b3:=hr ψ (1+δ+I*u) (by simp;linarith) (aP a1.le a2 hu)
  have b1:=div_le_div_of_nonneg_left zero_le_one a1 hn
  apply(hp.trans (add_le_add b3 b1)).trans
  apply(le_div_iff₀ a1).mpr
  have hd:=mul_le_of_le_one_right b2.le a2
  have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
  rw[he]
  nlinarith
 have h0:‖Ð q (1+δ)‖<=2*K*P/δ:=by
  simpa using hb (1:O Y q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖<=2*K*P/δ:=by
  simpa only[show I*((2*t:Á):Y)=2*I*t by push_cast;ring]using hb (χ^2) (2*t) (by rw[abs_mul];norm_num)
 have hh:=χ.norm_LFunction_product_ge_one a1 t
 simp only[norm_mul,norm_pow]at hh
 have hu:1<=(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
 have hp:(1:Á)^4<=((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert hu using 1<;>ring
 have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply(div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
 rw[he]at hv
 simpa only[one_mul]using(le_div_iff₀ a1).mp hv
lemma gF {q:ℕ} [NeZero q] {χ:O Y q}
  (hχ:χ≠1) {t c K P δ:Á} (hc:0<c) (hK:1<=K) (hP:1<=P)
  (b2:0<=δ) (b1:δ<=1)
  (hr:∀ψ:O Y q,∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->
   ‖aS ψ s‖<=K*P)
  (hd:∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->‖deriv χ.LFunction s‖<=K*P)
  (hl:c/P<=‖χ.LFunction (1+I*t)‖):
  (c/(4*K^2))/P^3<=‖χ.LFunction (1+δ+I*t)‖ :=by
 have ew:0<K:=by linarith
 have f1:0<P:=by linarith
 by_cases a1:δ<=c/(2*K*P^2)
 ·have e3:‖(1:Y)+I*t‖+2<=4*(|t|+2):=by
   simpa using aP (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith[abs_nonneg t])
  have b4:=aP b2 b1 (t:=t) (u:=t) (by linarith[abs_nonneg t])
  have a2:=cv (Æ hχ) hd
   (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp;linarith) e3 b4
  have b3:‖(1:Y)+I*t-(1+δ+I*t)‖=δ:=by
   rw[show(1:Y)+I*t-(1+δ+I*t)=-(δ:Y) by ring,norm_neg,m,Q,abs_of_nonneg b2]
  rw[b3]at a2
  have f2:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖<=c/(2*P):=by
   apply a2.trans
   calc
    K*P*δ<=K*P*(c/(2*K*P^2)):=À a1 (by positivity)
    _=_:=by field_simp
  have d0:=norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
  rw[sub_add_cancel]at d0
  have e4:c/(2*P)<=‖χ.LFunction (1+δ+I*t)‖ :=by
   have he:c/P=2*(c/(2*P)):=by ring
   rw[he]at hl
   linarith
  apply le_trans ?_ e4
  rw[div_div]
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  have d2:P<=P^3:=by simpa using pow_le_pow_right₀ hP (show(1:ℕ)<=3 by norm_num)
  have ey:1<=K^2:=one_le_pow₀ hK
  nlinarith[À d2 (show(0:Á)<=4*K^2 by positivity)]
 ·have d1:0<δ:=(by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge a1)
  apply le_trans ?_ (dk χ hK hP d1 b1 hr)
  calc
   (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp;norm_num
   _<=δ/(2*K*P):=È (le_of_not_ge a1) (by positivity)
lemma iJ {ε:Á} (hε:0<ε) (b3:ε<=1):
  ∃c:Á,0<c/\∀(q:ℕ) [NeZero q] (χ:O Y q),
   χ.IsPrimitive->χ≠1->∀σ t:Á,1<=σ->σ<=2->
    c*(((q:Á)+2)*(|t|+2))^(-ε)<=‖χ.LFunction (σ+I*t)‖ :=by
 obtain⟨K,hK,hg⟩:=cu (by linarith:0<ε/6) (by linarith:ε/6<=1/2)
 obtain⟨c,hc,hl⟩:=iW (by linarith:0<ε/3) (by linarith:ε/3<=1)
 have d0:0<K:=by linarith
 refine⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ a2 hχ σ t hσ b4
 let X:Á:=((q:Á)+2)*(|t|+2)
 let P:Á:=X^(ε/3)
 have hX:1<=X:=by dsimp [X];nlinarith[V (α:=Á) q,abs_nonneg t]
 have a1:0<X:=by linarith
 have hP:1<=P:=Þ hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have b2:c/P<=‖χ.LFunction (1+I*t)‖ :=by
  have hh:=hl q χ a2 hχ t
  change c*X^(-(ε/3))<=_ at hh
  change c/X^(ε/3)<=_
  simpa only[Ý a1.le,div_eq_mul_inv]using hh
 have hb:=gF hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
  (fun ψ s hs hn=>by simpa only[he]using(hg q ψ t).1 s hs hn)
  (fun s hs hn=>by simpa only[he]using(hg q χ t).2 hχ s hs hn) b2
 have b1:P^3=X^ε:=by dsimp [P];rw[←Ď a1.le];congr 1;norm_num
 rw[b1]at hb
 have hs:(1:Y)+((σ-1:Á):Y)+I*t=(σ:Y)+I*t:=by push_cast;ring
 rw[hs]at hb
 change(c/(4*K^2))*X^(-ε)<=_
 simpa only[Ý a1.le,div_eq_mul_inv]using hb
end a8
end aa
namespace aa
namespace a8
open Complex Filter Topology
lemma dW {ε:Á} (hε:0<ε) (b3:ε<=1/2):
  ∃K:Á,1<=K/\∀s:Y,1-ε/2<= s.re->
   ‖al s‖ <=K*(‖s‖+2)^(2*ε)/\
   ‖deriv al s‖ <=K*(‖s‖+2)^(2*ε):=by
 obtain⟨b1,b4,h₀⟩:=bT hε b3
 obtain⟨b2,d0,h₁⟩:=cK hε b3
 let K:=1+(b1+b2)*2^(2*ε)
 have hK:1<=K:=by dsimp [K];linarith[show 0<(b1+b2)*2^(2*ε) by positivity]
 refine⟨K,hK,?_⟩
 intro s hs
 have a1:=h₀ _ 1 1 (bK _) (bd (by simp))
  (by simp) zero_le_one (fun t ht=>bI ht) s (by linarith)
 have a2:=h₁ _ 1 1 (bK _) (bd (by simp))
  (by simp) zero_le_one (fun t ht=>bI ht) s hs
 change‖al s‖ <=_ at a1
 change‖deriv al s‖ <=_ at a2
 norm_num only[one_add_one_eq_two]at a1 a2
 rw[ÿ (by norm_num) (by positivity)]at a1 a2
 constructor
 ·apply a1.trans
  have hc:b1*2^(2*ε)<=K:=by dsimp [K];nlinarith[Õ (by norm_num:(0:Á)<2) (2*ε)]
  calc
   _=(b1*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
   _<=_:=Â hc (by positivity)
 ·apply a2.trans
  have hc:b2*2^(2*ε)<=K:=by dsimp [K];nlinarith[Õ (by norm_num:(0:Á)<2) (2*ε)]
  calc
   _=(b2*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
   _<=_:=Â hc (by positivity)
lemma jB {s:Y} (hs:0<s.re) (a1:s≠1):
  deriv E s=deriv al s-1/(s-1)^2:=by
 have he:E=ᶠ[𝓝 s] fun z=>al z+1/(z-1):=by
  filter_upwards[(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
   eventually_ne_nhds a1]with z hz a2
  rw[cB hz a2,sub_add_cancel]
 rw[he.deriv_eq]
 have hd:=(hasDerivAt_const s (1:Y)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr a1)
 have hh:=(bV hs).hasDerivAt.add hd
 simpa only[Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add]using hh.deriv
lemma cX {f:Y->Y} {t D:Á}
  (hf:∀s:Y,1<= s.re->s.im=t->DifferentiableAt Y f s)
  (hb:∀s:Y,1<= s.re->s.im=t->‖s‖+2<=4*(|t|+2)->‖deriv f s‖ <=D)
  {z w:Y} (hz:1<=z.re) (hw:1<=w.re) (a2:z.im=t) (a1:w.im=t)
  (b2:‖z‖+2<=4*(|t|+2)) (b1:‖w‖+2<=4*(|t|+2)):
  ‖f z-f w‖ <=D*‖z-w‖ :=by
 let S:=({s:Y | 1<= s.re}∩{s:Y | s.im=t})∩j 0 (4*(|t|+2)-2)
 have hi:Convex Á {s:Y | s.im=t}:=convex_hyperplane (.mk İ sD) t
 have hS:Convex Á S:=((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply ą (s:=S) (fun z hz=>hf z hz.1.1 hz.1.2) ?_ hS
  ⟨⟨hw,a1⟩,by simp[Ù,dist_zero_right];linarith⟩
  ⟨⟨hz,a2⟩,by simp[Ù,dist_zero_right];linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:=hs.2;simp only[Ù,dist_zero_right]at this;linarith)
lemma dF {ε:Á} (hε:0<ε) (b2:ε<=1/2):
  ∃K:Á,1<=K/\∀t:Á,1<=|t| ->
   (∀ψ:O Y 1,∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->
    ‖aS ψ s‖ <=K*(|t|+2)^(2*ε))/\
   (∀s:Y,1<= s.re->s.im=t->‖s‖+2<=4*(|t|+2)->
    ‖deriv E s‖ <=K*(|t|+2)^(2*ε)):=by
 obtain⟨a2,e4,h₀⟩:=cu hε b2
 obtain⟨a1,ew,h₁⟩:=dW hε b2
 let K:=a2*3^(2*ε)+a1*4^(2*ε)+1
 have d2:0<a2:=by linarith
 have e3:0<a1:=by linarith
 have hK:1<=K:=by dsimp [K];linarith[show 0<a2*3^(2*ε) by positivity,show 0<a1*4^(2*ε) by positivity]
 refine⟨K,hK,?_⟩
 intro t ht
 have hP:1<=(|t|+2)^(2*ε):=Þ (by linarith[abs_nonneg t]) (by positivity)
 constructor
 ·intro ψ s hs hn
  have hb:=(h₀ 1 ψ t).1 s hs hn
  norm_num only[Ĩ,show(1:Á)+2=3 by norm_num]at hb
  rw[ÿ (by norm_num) (by positivity)]at hb
  apply hb.trans
  have hc:a2*3^(2*ε)<=K:=by dsimp [K];linarith[show 0<a1*4^(2*ε) by positivity]
  convert Â hc (by positivity:0<=(|t|+2)^(2*ε))using 1
  ring
 ·intro s hs b1 hn
  have d1:s≠1:=by intro h;simp[h]at b1;rw[←b1]at ht;norm_num at ht
  have hd:=(h₁ s (by linarith)).2
  have d0:1<=‖s-1‖ :=by
   have h:=ç (s-1)
   simp only[sI,pq,sub_zero,b1]at h
   exact ht.trans h
  have b3:‖(1:Y)/(s-1)^2‖ <=1:=by
   simp only[norm_div,norm_one,norm_pow]
   exact div_le_one_of_le₀ (one_le_pow₀ d0) (by positivity)
  rw[jB (by linarith) d1]
  apply(norm_sub_le _ _).trans
  have b4:=ë (by positivity:0<=‖s‖+2) hn (by positivity:0<=2*ε)
  rw[ÿ (by norm_num) (by positivity)]at b4
  have hc:a1*4^(2*ε)+1<=K:=by dsimp [K];linarith[show 0<a2*3^(2*ε) by positivity]
  calc
   _<=a1*(‖s‖+2)^(2*ε)+1:=add_le_add hd b3
   _<=(a1*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):=by nlinarith
   _=(a1*4^(2*ε)+1)*(|t|+2)^(2*ε):=by ring
   _<=_:=Â hc (by positivity)
lemma iR {t K P:Á} (ht:1<=|t|) (hK:1<=K) (hP:1<=P)
  (hr:∀ψ:O Y 1,∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->
   ‖aS ψ s‖ <=K*P)
  (hd:∀s:Y,1<= s.re->s.im=t->‖s‖+2<=4*(|t|+2)->‖deriv E s‖ <=K*P):
  (1/(512*K^7))/P^7<=‖E (1+I*t)‖ :=by
 have ey:0<K:=by linarith
 have f3:0<P:=by linarith
 have d1:1<=K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P))<=‖E (1+I*t)‖ :=by
  apply dJ (norm_nonneg _) d1 (by linarith)
  intro δ a1 b1
  have e3:‖(1:Y)+I*t‖+2<=4*(|t|+2):=by
   simpa using aP (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith[abs_nonneg t])
  have d0:=aP a1.le b1 (t:=t) (u:=t) (by linarith[abs_nonneg t])
  have d2:‖Ð 1 (1+δ)‖ <=2*(K*P)/δ:=by
   have hn:‖(1:Y)+δ‖+2<=4*(|t|+2):=by
    simpa using aP a1.le b1 (t:=t) (u:=0) (by simp)
   have b3:=hr 1 (1+δ) (by simp;linarith) hn
   have hp:=bG (1:O Y 1)
    (s:=1+δ) (by simp;linarith)
   have a2:‖(1:Y)+δ-1‖=δ:=by simp[m,Q,abs_of_pos a1]
   rw[a2]at hp
   change‖ú (1:O Y 1) (1+δ)‖ <=_
   apply(hp.trans (add_le_add b3 le_rfl)).trans
   apply(le_div_iff₀ a1).mpr
   have hd:=mul_le_of_le_one_right (by positivity:0<=K*P) b1
   field_simp
   nlinarith
  have f1:‖E (1+δ+I*t)‖ <=‖E (1+I*t)‖+(K*P)*δ:=by
   have hf (s:Y) (_hs:1<= s.re) (b4:s.im=t):DifferentiableAt Y E s:=by
    apply differentiableAt_riemannZeta
    intro hs
    simp[hs]at b4
    rw[←b4]at ht
    norm_num at ht
   have hl:=cX hf hd (z:=1+δ+I*t) (w:=1+I*t)
    (by simp;linarith) (by simp) (by simp) (by simp) d0 e3
   have a2:‖(1:Y)+δ+I*t-(1+I*t)‖=δ:=by
    rw[show(1:Y)+δ+I*t-(1+I*t)=(δ:Y) by ring,m,Q,abs_of_pos a1]
   rw[a2]at hl
   have hh:=norm_add_le (E (1+δ+I*t)-E (1+I*t)) (E (1+I*t))
   rw[sub_add_cancel]at hh
   linarith
  have f2:‖E (1+δ+2*I*t)‖ <=2*K*P:=by
   have hn:‖(1:Y)+δ+2*I*t‖+2<=4*(|t|+2):=by
    simpa only[show I*((2*t:Á):Y)=2*I*t by push_cast;ring]using
     aP a1.le b1 (t:=t) (u:=2*t) (by rw[abs_mul];norm_num)
   have hp:=bG (1:O Y 1)
    (s:=1+δ+2*I*t) (by simp;linarith)
   rw[Î]at hp
   have b3:=hr 1 (1+δ+2*I*t) (by simp;linarith) hn
   have a2:1<=‖(1:Y)+δ+2*I*t-1‖ :=by
    have hb:=ç ((1:Y)+δ+2*I*t-1)
    simp[abs_mul]at hb
    linarith
   have e4:1/‖(1:Y)+δ+2*I*t-1‖ <=1:=div_le_one_of_le₀ a2 (norm_nonneg _)
   linarith
  have b2:=(1:O Y 1).norm_LFunction_product_ge_one a1 t
  simp only[one_pow,Î,norm_mul,norm_pow]at b2
  have ew:‖E (1+δ)‖ <=2*(K*P)/δ:=by
   simpa only[Ð,Î]using d2
  exact b2.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma jQ {ε:Á} (hε:0<ε) (b1:ε<=1):
  ∃c:Á,0<c/\∀t:Á,1<=|t| ->
   c*(|t|+2)^(-ε)<=‖E (1+I*t)‖ :=by
 obtain⟨K,hK,hg⟩:=dF (by linarith:0<ε/14) (by linarith:ε/14<=1/2)
 have b2:0<K:=by linarith
 refine⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:Á:=(|t|+2)^(ε/7)
 have hP:1<=P:=Þ (by linarith[abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:=by ring
 have hh:=iR ht hK hP
  (fun ψ s hs hn=>by simpa only[he]using(hg t ht).1 ψ s hs hn)
  (fun s hs a2 hn=>by simpa only[he]using(hg t ht).2 s hs a2 hn)
 have a1:P^7=(|t|+2)^ε:=by
  dsimp [P]
  rw[←Ď (by positivity:0<=|t|+2)]
  congr 1
  norm_num
 rw[a1]at hh
 simpa only[Ý (by positivity:0<=|t|+2),div_eq_mul_inv]using hh
lemma iF {t c K P δ:Á} (ht:1<=|t|) (hc:0<c) (hK:1<=K) (hP:1<=P)
  (b4:0<=δ) (b2:δ<=1)
  (hr:∀ψ:O Y 1,∀s:Y,1<= s.re->‖s‖+2<=4*(|t|+2)->
   ‖aS ψ s‖<=K*P)
  (hd:∀s:Y,1<= s.re->s.im=t->‖s‖+2<=4*(|t|+2)->‖deriv E s‖<=K*P)
  (hl:c/P<=‖E (1+I*t)‖):
  (c/(4*K^2))/P^3<=‖E (1+δ+I*t)‖ :=by
 have f1:0<K:=by linarith
 have f3:0<P:=by linarith
 by_cases a1:δ<=c/(2*K*P^2)
 ·have ew:‖(1:Y)+I*t‖+2<=4*(|t|+2):=by
   simpa using aP (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith[abs_nonneg t])
  have d1:=aP b4 b2 (t:=t) (u:=t) (by linarith[abs_nonneg t])
  have hf (s:Y) (_hs:1<= s.re) (b3:s.im=t):DifferentiableAt Y E s:=by
   apply differentiableAt_riemannZeta
   intro hs
   simp[hs]at b3
   rw[←b3]at ht
   norm_num at ht
  have b1:=cX hf hd
   (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp;linarith) (by simp) (by simp) ew d1
  have d0:‖(1:Y)+I*t-(1+δ+I*t)‖=δ:=by
   rw[show(1:Y)+I*t-(1+δ+I*t)=-(δ:Y) by ring,norm_neg,m,Q,abs_of_nonneg b4]
  rw[d0]at b1
  have f4:‖E (1+I*t)-E (1+δ+I*t)‖<=c/(2*P):=by
   apply b1.trans
   calc
    K*P*δ<=K*P*(c/(2*K*P^2)):=À a1 (by positivity)
    _=_:=by field_simp
  have d2:=norm_add_le (E (1+I*t)-E (1+δ+I*t)) (E (1+δ+I*t))
  rw[sub_add_cancel]at d2
  have ey:c/(2*P)<=‖E (1+δ+I*t)‖ :=by
   have he:c/P=2*(c/(2*P)):=by ring
   rw[he]at hl
   linarith
  apply le_trans ?_ ey
  rw[div_div]
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  have e4:P<=P^3:=by simpa using pow_le_pow_right₀ hP (show(1:ℕ)<=3 by norm_num)
  have f2:1<=K^2:=one_le_pow₀ hK
  nlinarith[À e4 (show(0:Á)<=4*K^2 by positivity)]
 ·have e3:0<δ:=(by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge a1)
  have a2:=dk (1:O Y 1) hK hP e3 b2 hr
  rw[Î]at a2
  apply le_trans ?_ a2
  calc
   (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp;norm_num
   _<=δ/(2*K*P):=È (le_of_not_ge a1) (by positivity)
lemma jC {ε:Á} (hε:0<ε) (b3:ε<=1):
  ∃c:Á,0<c/\∀σ t:Á,1<=σ->σ<=2->1<=|t| ->
    c*(|t|+2)^(-ε)<=‖E (σ+I*t)‖ :=by
 obtain⟨K,hK,hg⟩:=dF (by linarith:0<ε/6) (by linarith:ε/6<=1/2)
 obtain⟨c,hc,hl⟩:=jQ (by linarith:0<ε/3) (by linarith:ε/3<=1)
 have d0:0<K:=by linarith
 refine⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ b4 ht
 let X:Á:=(|t|+2)
 let P:Á:=X^(ε/3)
 have hX:1<=X:=by dsimp [X];linarith[abs_nonneg t]
 have a1:0<X:=by linarith
 have hP:1<=P:=Þ hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have b2:c/P<=‖E (1+I*t)‖ :=by
  have hh:=hl t ht
  change c*X^(-(ε/3))<=_ at hh
  change c/X^(ε/3)<=_
  simpa only[Ý a1.le,div_eq_mul_inv]using hh
 have hb:=iF ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
  (fun ψ s hs hn=>by simpa only[he]using(hg t ht).1 ψ s hs hn)
  (fun s hs b1 hn=>by simpa only[he]using(hg t ht).2 s hs b1 hn) b2
 have a2:P^3=X^ε:=by dsimp [P];rw[←Ď a1.le];congr 1;norm_num
 rw[a2]at hb
 have hs:(1:Y)+((σ-1:Á):Y)+I*t=(σ:Y)+I*t:=by push_cast;ring
 rw[hs]at hb
 change(c/(4*K^2))*X^(-ε)<=_
 simpa only[Ý a1.le,div_eq_mul_inv]using hb
lemma i7 {s:Y} (hs:0<s.re):
  deriv (a9 (1:O Y 1)) s=al s+(s-1)*deriv al s:=by
 have he:a9 (1:O Y 1)=ᶠ[𝓝 s] (fun z=>(z-1)*al z+1):=by
  filter_upwards[(continuous_re.tendsto s).eventually (lt_mem_nhds hs)]with z hz
  simpa only[a9,ite_true]using dT hz
 have hh:=(((hasDerivAt_id s).sub_const 1).mul (bV hs).hasDerivAt).add_const 1
 rw[he.deriv_eq]
 simpa only[id_eq,one_mul,Pi.mul_apply]using hh.deriv
lemma j6 {ε:Á} (hε:0<ε) (a2:ε<=1):
  ∃K:Á,0<K/\∀s:Y,1-ε/4<= s.re->
   ‖deriv (a9 (1:O Y 1)) s‖ <=K*(‖s‖+2)*(‖s‖+2)^ε:=by
 obtain⟨K,hK,hb⟩:=dW (by linarith:0<ε/2) (by linarith:ε/2<=1/2)
 have a1:0<K:=by linarith
 refine⟨K,a1,?_⟩
 intro s hs
 obtain⟨hl,hd⟩:=hb s (by linarith)
 rw[show 2*(ε/2)=ε by ring]at hl hd
 rw[i7 (by linarith)]
 have hn:‖s-1‖ <=‖s‖+1:=by simpa using norm_sub_le s 1
 calc
  _<=‖al s‖+‖s-1‖*‖deriv al s‖ :=by
   apply(norm_add_le _ _).trans_eq
   rw[norm_mul]
  _<=K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):=by gcongr
  _=_:=by ring
lemma ju {ε:Á} (hε:0<ε) (b4:ε<=1):
  ∃c:Á,0<c/\∀σ t:Á,1<=σ->σ<=2->
   c*(|t|+2)/((|t|+2)^ε)<=‖a9 (1:O Y 1) (σ+I*t)‖ :=by
 obtain⟨a2,e3,hl⟩:=jC hε b4
 let F:=a9 (1:O Y 1)
 let S:Set Y:=(fun p:Á×Á=>(p.1:Y)+I*p.2) '' (ő 1 2×ˢ ő (-1) 1)
 have hS:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have b1 (z:Y):z∈S↔1<=z.re/\z.re<=2/\|z.im| <=1:=by
  constructor
  ·rintro⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
   simpa[abs_le,and_assoc]using And.intro hu hv
  ·rintro⟨h₁,h₂,h₃⟩
   refine⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
   simpa only[mul_comm]using si z
 have hc:ContinuousOn (fun z=>(F z)⁻¹) S:=by
  intro z hz
  exact(((cd 1).continuous.continuousAt).inv₀
   (cx 1 ((b1 z).mp hz).1)).continuousWithinAt
 obtain⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
 let D:=max M 1
 have hD:0<D:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:=min (a2/3) (1/(3*D))
 have hc:0<c:=by dsimp [c];positivity
 refine⟨c,hc,?_⟩
 intro σ t hσ b2
 let z:Y:=(σ:Y)+I*t
 have hz:1<=z.re:=by simpa[z]using hσ
 have hT:1<=|t|+2:=by linarith[abs_nonneg t]
 have hP:1<=(|t|+2)^ε:=Þ hT hε.le
 by_cases ht:1<=|t|
 ·have d1:z≠1:=by intro hh;have hi:=congrArg sO hh;simp[z]at hi;simp[hi]at ht;norm_num at ht
  have he:F z=(z-1)*E z:=by
   simp only[F,a9,ite_true,DirichletCharacter.LFunctionTrivChar₁,Č d1,
    Ð,Î]
  have b3:(|t|+2)/3<=‖z-1‖ :=by
   have hi:=ç (z-1)
   simp[z]at hi
   linarith
  have a1:=hl σ t hσ b2 ht
  rw[Ý (by positivity:0<=|t|+2),←div_eq_mul_inv]at a1
  change c*(|t|+2)/(|t|+2)^ε<=‖F z‖
  rw[he,norm_mul]
  calc
   _<=(a2/3)*(|t|+2)/(|t|+2)^ε:=È
    (Â (min_le_left _ _) (by positivity)) (by positivity)
   _=((|t|+2)/3)*(a2/(|t|+2)^ε):=by ring
   _<=_:=mul_le_mul b3 a1 (by positivity) (norm_nonneg _)
 ·have d0:|t| <=1:=le_of_not_ge ht
  have d2:z∈S:=(b1 z).mpr ⟨hz,by simpa[z]using b2,by simpa[z]using d0⟩
  have hb:=(hM z d2).trans (le_max_left M 1)
  have hn:0<‖F z‖ :=norm_pos_iff.mpr (cx 1 hz)
  rw[norm_inv,inv_eq_one_div]at hb
  have a1:1/D<=‖F z‖ :=by
   apply(div_le_iff₀ hD).mpr
   have hh:=(div_le_iff₀ hn).mp hb
   nlinarith
  change c*(|t|+2)/(|t|+2)^ε<=‖F z‖
  apply le_trans ?_ a1
  calc
   _<=c*(|t|+2):=div_le_self (by positivity) hP
   _<=(1/(3*D))*3:=mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
   _=1/D:=by ring
end a8
end aa
namespace aa
namespace a8
open Complex Filter Topology
noncomputable def aj (f:Y->Y) (s:Y):Y:=(-deriv f s/f s)/(s*(s+1))
lemma dE {z w:Y} {r:Á} (hz:1<=z.re) (hr:r<=1/4)
  (hw:w∈j z r):
  w≠0/\w+1≠0/\(|z.im|+2)^2<=16*‖w‖*‖w+1‖ :=by
 have hd:‖w-z‖ <=r:=by simpa only[Ù,dist_eq_norm]using hw
 have b2:=Ò (z-w)
 rw[ġ,norm_sub_rev]at b2
 have a1:3/4<=w.re:=by linarith
 have b3:w≠0:=by intro h;simp[h]at a1;norm_num at a1
 have b4:w+1≠0:=by
  intro h
  have:=congrArg u h
  simp at this
  linarith
 have d0:3/4<=‖w‖ :=a1.trans (Ò w)
 have d1:3/4<=‖w+1‖ :=by
  have h:=Ò (w+1)
  simp only[ĸ,pZ]at h
  linarith
 have ha:|z.im| <=‖w‖+r:=by
  have ht:=norm_add_le (z-w) w
  rw[sub_add_cancel,norm_sub_rev]at ht
  linarith[ç z]
 have hb:|z.im| <=‖w+1‖+r:=by
  have ht:=norm_add_le (z-w) (w+1)
  rw[show z-w+(w+1)=z+1 by ring,norm_sub_rev]at ht
  have hi:=ç (z+1)
  simp only[İ,pq,add_zero]at hi
  linarith
 have a2:|z.im|+2<=4*‖w‖ :=by linarith
 have b1:|z.im|+2<=4*‖w+1‖ :=by linarith
 refine⟨b3,b4,?_⟩
 have hp:=mul_le_mul a2 b1 (by positivity:0<=|z.im|+2) (by positivity:0<=4*‖w‖)
 nlinarith
lemma kL {f:Y->Y} {z:Y} {r m M:Á}
  (hr:0<r) (b3:r<=1/4) (hm:0< m) (hM:0<=M) (hz:1<=z.re)
  (hf:∀w∈j z r,AnalyticAt Y f w)
  (hb:∀w∈j z r,‖deriv f w‖ <=M)
  (hl:m<=‖f z‖) (ew:M*r<= m/2):
  (∀w∈j z r,f w≠0)/\
   DiffContOnCl Y (aj f) (Ŗ z r)/\
   ∀w∈j z r,‖aj f w‖ <=(32*M/m)/(|z.im|+2)^2:=by
 have e3:z∈j z r:=Metric.mem_closedBall_self hr.le
 have b1 (w:Y) (hw:w∈j z r):m/2<=‖f w‖ :=by
  have hd:=ą
   (fun w hw=>(hf w hw).differentiableAt) hb (convex_closedBall z r) hw e3
  have d1:‖z-w‖ <=r:=by simpa only[Ù,dist_eq_norm,norm_sub_rev]using hw
  have ey:=hd.trans (À d1 hM)
  have ht:=norm_add_le (f z-f w) (f w)
  rw[sub_add_cancel]at ht
  linarith
 have b2 (w:Y) (hw:w∈j z r):f w≠0:=by
  exact norm_pos_iff.mp ((by positivity:0< m/2).trans_le (b1 w hw))
 refine⟨b2,?_,?_⟩
 ·apply Ĕ
  rw[closure_ball _ hr.ne']
  intro w hw
  obtain⟨a1,a2,_⟩:=dE hz b3 hw
  exact(((hf w hw).deriv.neg.div (hf w hw) (b2 w hw)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero a1 a2)).differentiableWithinAt
 ·intro w hw
  obtain⟨a1,a2,e4⟩:=dE hz b3 hw
  have d2:0<‖w‖*‖w+1‖ :=mul_pos (norm_pos_iff.mpr a1) (norm_pos_iff.mpr a2)
  have b4:‖deriv f w‖/‖f w‖ <=2*M/m:=by
   apply(div_le_div₀ hM (hb w hw) (by positivity:0< m/2) (b1 w hw)).trans_eq
   ring
  have d0:1/(‖w‖*‖w+1‖)<=16/(|z.im|+2)^2:=by
   apply(div_le_div_iff₀ d2 (by positivity)).mpr
   nlinarith
  simp only[aj,norm_div,norm_neg,norm_mul]
  calc
   _=(‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
   _<=(2*M/m)*(16/(|z.im|+2)^2):=mul_le_mul b4 d0 (by positivity) (by positivity)
   _=_:=by ring
lemma gE {f:Y->Y} {z:Y} {r m M:Á}
  (n:ℕ) (hr:0<r) (a2:r<=1/4) (hm:0< m) (hM:0<=M) (hz:1<=z.re)
  (hf:∀w∈j z r,AnalyticAt Y f w)
  (hb:∀w∈j z r,‖deriv f w‖ <=M)
  (hl:m<=‖f z‖) (a1:M*r<= m/2):
  ‖iteratedDeriv n (aj f) z‖ <=(n.factorial:Á)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
 have hh:=kL hr a2 hm hM hz hf hb hl a1
 exact ď n hr hh.2.1
  (fun w hw=>hh.2.2 w (ī hw))
lemma dH {f:Y->Y} {z:Y} {P W c K d:Á} (n:ℕ)
  (hP:1<=P) (hW:0<W) (hc:0<c) (hK:0<K) (hd:0<d)
  (b2:d<=1/4) (a1:K*d<=c/2) (hz:1<=z.re)
  (hf:∀w∈j z (d/P^2),AnalyticAt Y f w)
  (hb:∀w∈j z (d/P^2),‖deriv f w‖ <=K*W*P)
  (hl:c*W/P<=‖f z‖):
  ‖iteratedDeriv n (aj f) z‖ <=
   ((n.factorial:Á)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
 have b1:0<P:=by linarith
 have b3:d/P^2<=1/4:=by
  apply(div_le_self hd.le (one_le_pow₀ hP)).trans b2
 have a2:(K*W*P)*(d/P^2)<=(c*W/P)/2:=by
  calc
   _=(K*d)*W/P:=by field_simp
   _<=(c/2)*W/P:=È (Â a1 hW.le) b1.le
   _=_:=by ring
 have hh:=gE n (by positivity:0<d/P^2) b3
  (by positivity:0<c*W/P) (by positivity:0<=K*W*P) hz hf hb hl a2
 apply hh.trans_eq
 rw[div_pow,pow_add,pow_mul]
 field_simp
lemma dP {σ t d P η:Á} (hσ:1<=σ) (b4:σ<=2)
  (hP:1<=P) (hd:0<=d) (d0:d<=1/4) (b3:d<=η/4)
  {w:Y} (hw:w∈j ((σ:Y)+I*t) (d/P^2)):
  1-η/4<=w.re/\‖w‖+2<=3*(|t|+2):=by
 have hr:d/P^2<=d:=div_le_self hd (one_le_pow₀ hP)
 have b2:‖w-((σ:Y)+I*t)‖ <=d/P^2:=by
  simpa only[Ù,dist_eq_norm]using hw
 have b1:=Ò (((σ:Y)+I*t)-w)
 simp only[ġ,ĸ,q,ģ,
  Ĺ,ĺ,õ,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev]at b1
 have a1:=norm_add_le (w-((σ:Y)+I*t)) ((σ:Y)+I*t)
 rw[sub_add_cancel]at a1
 have a2:=Ř ((σ:Y)+I*t)
 simp only[ĸ,İ,q,õ,
  ģ,Ė,Ĺ,ĺ,zero_mul,mul_zero,
  one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith:0<=σ)]at a2
 constructor<;>linarith[abs_nonneg t]
lemma gU (n:ℕ):
  ∃D:Á,0<D/\∀(q:ℕ) [NeZero q] (χ:O Y q),
   χ.IsPrimitive->χ≠1->∀σ t:Á,1<=σ->σ<=2->
    ‖iteratedDeriv n (aj χ.LFunction) (σ+I*t)‖ <=
     D*((q:Á)+2)^(1/2:Á)*(|t|+2)^(-(3/2:Á)):=by
 let ε:Á:=1/(4*(n+1:ℕ))
 have hε:0<ε:=by dsimp [ε];positivity
 have d2:ε<=1:=by
  dsimp [ε]
  apply(div_le_one (by positivity:0<4*((n+1:ℕ):Á))).mpr
  have hn:(1:Á)<=(n+1:ℕ):=by exact_mod_cast(rJ n)
  linarith
 obtain⟨c,hc,hl⟩:=iJ hε d2
 obtain⟨a1,b3,hb⟩:=cN (by linarith:0<ε/2) (by linarith:ε/2<=1/2)
 let K:=a1*3^ε
 have hK:0<K:=by dsimp [K];positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0<d:=by dsimp [d];positivity
 have b2:d<=1/4:=(min_le_left _ _).trans (min_le_left _ _)
 have d0:d<=ε/4:=(min_le_left _ _).trans (min_le_right _ _)
 have e4:K*d<=c/2:=by
  have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
  change d<=c/(2*K)at h
  have hh:=À h hK.le
  have he:K*(c/(2*K))=c/2:=by field_simp
  rwa[he]at hh
 let D:=(n.factorial:Á)*(32*K/c)/d^n
 have hD:0<D:=by dsimp [D];positivity
 refine⟨D,hD,?_⟩
 intro q _ χ e3 hχ σ t hσ b1
 let X:Á:=((q:Á)+2)*(|t|+2)
 let P:Á:=X^ε
 have hX:1<=X:=by dsimp [X];nlinarith[V (α:=Á) q,abs_nonneg t]
 have a2:0<X:=by linarith
 have hP:1<=P:=Þ hX hε.le
 have d1:c*1/P<=‖χ.LFunction (σ+I*t)‖ :=by
  have h:=hl q χ e3 hχ σ t hσ b1
  change c*X^(-ε)<=_ at h
  simpa only[mul_one,Ý a2.le,div_eq_mul_inv]using h
 have hbound:∀w∈j ((σ:Y)+I*t) (d/P^2),‖deriv χ.LFunction w‖ <=K*1*P:=by
  intro w hw
  obtain⟨ew,b4⟩:=dP hσ b1 hP hd.le b2 d0 hw
  have h:=hb q χ hχ w (by linarith)
  rw[show 2*(ε/2)=ε by ring]at h
  have hn:((q:Á)+2)*(‖w‖+2)<=3*X:=by
   dsimp [X]
   nlinarith[mul_nonneg (show(0:Á)<=q+2 by positivity) (sub_nonneg.mpr b4)]
  calc
   _<=a1*((q+2)*(‖w‖+2))^ε:=h
   _<=a1*(3*X)^ε:=À (ë (by positivity) hn hε.le) b3.le
   _=K*1*P:=by rw[ÿ (by norm_num) a2.le];dsimp [K,P];ring
 have hh:=dH n hP zero_lt_one hc hK hd b2 e4 (by simpa using hσ)
  (fun w _=>(Æ hχ).analyticAt w) hbound d1
 have he:ε*(2*n+2:ℕ)=1/2:=by
  dsimp [ε]
  push_cast
  field_simp
  ring
 have hpow:P^(2*n+2)=X^(1/2:Á):=by
  dsimp [P]
  rw[←Ď a2.le,he]
 simp only[İ,õ,Ė,Ĺ,ĺ,
  zero_mul,one_mul,zero_add]at hh
 change‖iteratedDeriv n (aj χ.LFunction) (σ+I*t)‖ <=D*P^(2*n+2)/(|t|+2)^2 at hh
 rw[hpow]at hh
 apply hh.trans_eq
 dsimp [X]
 rw[ÿ (by positivity) (by positivity),Ý (by positivity:0<=|t|+2)]
 have ht:(|t|+2)^(1/2:Á)*(|t|+2)^(3/2:Á)=(|t|+2)^2:=by
  rw[←i (by positivity),show(1/2:Á)+3/2=2 by norm_num]
  norm_num
 field_simp
 rw[←ht]
end a8
end aa
namespace aa
namespace a8
open Complex Real Set MeasureTheory Filter Topology
noncomputable def ao:Á->Y:=(Ioc 0 1).indicator (fun t=>1-(t:Y))
lemma bZ {s:Y} (hs:0<s.re):
  HasMellin ao s (1/(s*(s+1))):=by
 have h₀:=hasMellin_one_Ioc hs
 have h₁:=hasMellin_cpow_Ioc 1 (by simp;linarith:0<s.re+(1:Y).re)
 have hh:=hasMellin_sub h₀.1 h₁.1
 rw[h₀.2,h₁.2]at hh
 have he:(fun t:Á=>(Ioc 0 1).indicator (fun _:Á=>(1:Y)) t-
   (Ioc 0 1).indicator (fun t:Á=>(t:Y)^(1:Y)) t)=ao:=by
  ext t
  by_cases ht:t∈Ioc (0:Á) 1<;>simp[ao,ht]
 rw[he]at hh
 have a1:s≠0:=by intro h;simp[h]at hs
 have a2:s+1≠0:=by intro h;have:=congrArg u h;simp at this;linarith
 have heval:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp;ring
 rwa[heval]at hh
lemma dU {x:Á} (hx:0<x):ao x=(max (1-x) 0:Á):=by
 by_cases a1:x<=1
 ·simp[ao,qM,hx,a1]
 ·simp[ao,qM,hx,a1,max_eq_right (by linarith:1-x<=(0:Á))]
lemma cm {x:Á} (hx:0<x):ContinuousAt ao x:=by
 have he:ao=ᶠ[𝓝 x] (fun x:Á=>((max (1-x) 0:Á):Y)):=by
  filter_upwards[Ioi_mem_nhds hx]with y hy
  exact dU hy
 exact(show ContinuousAt (fun x:Á=>((max (1-x) 0:Á):Y)) x by fun_prop).congr he.symm
lemma j9 {s:Y} (hs:1<= s.re):
  ‖1/(s*(s+1))‖<=2/(1+s.im^2):=by
 have ha:1<=‖s‖ :=hs.trans (Ò s)
 have hb:1<=‖s+1‖ :=by have h:=Ò (s+1);simp at h;linarith
 have a1:|s.im|<=‖s‖ :=ç s
 have a2:|s.im|<=‖s+1‖ :=by simpa using ç (s+1)
 have hp:1<=‖s‖*‖s+1‖ :=one_le_mul_of_one_le_of_one_le ha hb
 have b1:s.im^2<=‖s‖*‖s+1‖ :=by
  simpa only[←sq,sq_abs]using mul_le_mul a1 a2 (abs_nonneg _) (norm_nonneg _)
 rw[norm_div,norm_one,norm_mul]
 apply(div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma c4 {σ:Á} (hσ:1<=σ):
  è (fun s:Y=>1/(s*(s+1))) σ:=by
 have a2 (t:Á):(σ:Y)+(t:Y)*I≠0:=by
  intro h
  have:=congrArg u h
  simp at this
  linarith
 have a1 (t:Á):(σ:Y)+(t:Y)*I+1≠0:=by
  intro h
  have:=congrArg u h
  simp at this
  linarith
 have hm:Continuous (fun t:Á=>1/(((σ:Y)+t*I)*((σ:Y)+t*I+1))):=by
  apply q7 continuous_const (by fun_prop)
  intro t
  exact mul_ne_zero (a2 t) (a1 t)
 apply(integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards[]with t
 have hb:=j9 (s:=(σ:Y)+t*I) (by simpa using hσ)
 simpa only[İ,õ,Ė,Ĺ,mul_zero,
  q,ĺ,mul_one,add_zero,zero_add,div_eq_mul_inv]using hb
lemma jw {σ x:Á} (hσ:1<=σ) (hx:0<x):
  mellinInv σ (fun s:Y=>1/(s*(s+1))) x=ao x:=by
 have a1:(0:Á)<σ:=by linarith
 have hm (t:Á):mellin ao (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)):=
  (bZ (by simpa using a1)).2
 have hF:è (mellin ao) σ:=by
  unfold è
  simp_rw[hm]
  exact c4 hσ
 rw[←mellinInv_mellin_eq σ ao hx (bZ (by simpa using a1)).1 hF
  (cm hx)]
 simp only[mellinInv,hm]
open Complex Filter Topology
lemma iN (n:ℕ):
  ∃D:Á,0<D/\∀σ t:Á,1<=σ->σ<=2->
    ‖iteratedDeriv n (aj (a9 (1:O Y 1))) (σ+I*t)‖ <=
     D*(|t|+2)^(-(3/2:Á)):=by
 let ε:Á:=1/(4*(n+1:ℕ))
 have hε:0<ε:=by dsimp [ε];positivity
 have a2:ε<=1:=by
  dsimp [ε]
  apply(div_le_one (by positivity:0<4*((n+1:ℕ):Á))).mpr
  have hn:(1:Á)<=(n+1:ℕ):=by exact_mod_cast(rJ n)
  linarith
 obtain⟨c,hc,hl⟩:=ju hε a2
 obtain⟨a1,e3,hb⟩:=j6 hε a2
 let K:=3*a1*3^ε
 have hK:0<K:=by dsimp [K];positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0<d:=by dsimp [d];positivity
 have b3:d<=1/4:=(min_le_left _ _).trans (min_le_left _ _)
 have b4:d<=ε/4:=(min_le_left _ _).trans (min_le_right _ _)
 have d1:K*d<=c/2:=by
  have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
  change d<=c/(2*K)at h
  have hh:=À h hK.le
  have he:K*(c/(2*K))=c/2:=by field_simp
  rwa[he]at hh
 let D:=(n.factorial:Á)*(32*K/c)/d^n
 have hD:0<D:=by dsimp [D];positivity
 refine⟨D,hD,?_⟩
 intro σ t hσ b1
 let X:Á:=(|t|+2)
 let P:Á:=X^ε
 have hX:1<=X:=by dsimp [X];linarith[abs_nonneg t]
 have b2:0<X:=by linarith
 have hP:1<=P:=Þ hX hε.le
 have d0:c*(|t|+2)/P<=‖a9 (1:O Y 1) (σ+I*t)‖ :=hl σ t hσ b1
 have hbound:∀w∈j ((σ:Y)+I*t) (d/P^2),
   ‖deriv (a9 (1:O Y 1)) w‖ <=K*(|t|+2)*P:=by
  intro w hw
  obtain⟨d2,e4⟩:=dP hσ b1 hP hd.le b3 b4 hw
  have h:=hb w d2
  calc
   _<=a1*(‖w‖+2)*(‖w‖+2)^ε:=h
   _<=a1*(3*X)*(3*X)^ε:=by gcongr
   _=K*(|t|+2)*P:=by rw[ÿ (by norm_num) b2.le];dsimp [K,P,X];ring
 have hh:=dH n hP (by positivity:0< |t|+2) hc hK hd b3 d1 (by simpa using hσ)
  (fun w _=>(cd (1:O Y 1)).analyticAt w) hbound d0
 have he:ε*(2*n+2:ℕ)=1/2:=by
  dsimp [ε]
  push_cast
  field_simp
  ring
 have hpow:P^(2*n+2)=X^(1/2:Á):=by
  dsimp [P]
  rw[←Ď b2.le,he]
 simp only[İ,õ,Ė,Ĺ,ĺ,
  zero_mul,one_mul,zero_add]at hh
 change‖iteratedDeriv n (aj (a9 (1:O Y 1))) (σ+I*t)‖ <=D*P^(2*n+2)/(|t|+2)^2 at hh
 rw[hpow]at hh
 apply hh.trans_eq
 dsimp [X]
 rw[Ý (by positivity:0<=|t|+2)]
 have ht:(|t|+2)^(1/2:Á)*(|t|+2)^(3/2:Á)=(|t|+2)^2:=by
  rw[←i (by positivity),show(1/2:Á)+3/2=2 by norm_num]
  norm_num
 field_simp
 rw[←ht]
lemma iM (n:ℕ):
  ∃D:Á,0<D/\∀(q:ℕ) [NeZero q] (χ:O Y q),
   χ.IsPrimitive->∀σ t:Á,1<=σ->σ<=2->
    ‖iteratedDeriv n (aj (a9 χ)) (σ+I*t)‖ <=
     D*((q:Á)+2)^(1/2:Á)*(|t|+2)^(-(3/2:Á)):=by
 obtain⟨a1,a2,h₀⟩:=gU n
 obtain⟨D₁,b4,h₁⟩:=iN n
 refine⟨max a1 D₁,lt_of_lt_of_le a2 (le_max_left _ _),?_⟩
 intro q _ χ b2 σ t hσ b1
 have hq:1<=((q:Á)+2)^(1/2:Á):=Þ (by linarith[V (α:=Á) q]) (by norm_num)
 by_cases hχ:χ=1
 ·subst χ
  have d0:q=1:=by simpa[ß,ş]using b2.symm
  subst q
  have b3:1<=((1:Á)+2)^(1/2:Á):=by simpa only[Ĩ]using hq
  have hb:=h₁ σ t hσ b1
  apply hb.trans
  have hc:D₁<= max a1 D₁*((1:Á)+2)^(1/2:Á):=by
   calc
    D₁<= max a1 D₁:=le_max_right _ _
    _<=_:=le_mul_of_one_le_right (le_trans a2.le (le_max_left _ _)) b3
  simpa only[Ĩ]using Â hc (by positivity:0<=(|t|+2)^(-(3/2:Á)))
 ·have hb:=h₀ q χ b2 hχ σ t hσ b1
  simp only[a9,hχ,ite_false]
  apply hb.trans
  exact Â (Â (le_max_left _ _) (by positivity)) (by positivity)
lemma cP {q:ℕ} [NeZero q] (χ:O Y q)
  {s:Y} (hs:1<= s.re):AnalyticAt Y (aj (a9 χ)) s:=by
 have h₀:s≠0:=by intro h;simp[h]at hs;norm_num at hs
 have h₁:s+1≠0:=by
  intro h
  have hh:=congrArg u h
  simp at hh
  linarith
 exact(ff χ (cx χ hs)).div
  (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma fT {f:Y->Y} {z:Y} (h:AnalyticAt Y f z) (n:ℕ):
  AnalyticAt Y (iteratedDeriv n f) z:=by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw[iteratedDeriv_succ];exact ih.deriv
lemma km {f:Y->Y} {z a:Y}
  (hf:∀t:Á,AnalyticAt Y f (z+a*t)):
  ContDiff Á ⊤ (fun t:Á=>f (z+a*t)):=by
 rw[contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt Á ⊤ (fun t:Á=>(t:Y)) t:=Complex.ofRealCLM.contDiff.contDiffAt
 exact((hf t).contDiffAt.restrict_scalars Á).comp t
  (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma jh {f:Y->Y} {z a:Y}
  (hf:∀t:Á,AnalyticAt Y f (z+a*t)) (n:ℕ):
  iteratedDeriv n (fun t:Á=>f (z+a*t))=
   fun t:Á=>a^n*iteratedDeriv n f (z+a*t):=by
 induction n with
 | zero=>ext t;simp
 | succ n ih=>
  rw[iteratedDeriv_succ,ih]
  funext t
  have ha:HasDerivAt (fun t:Á=>z+a*t) a t:=by
   convert(((hasDerivAt_id (t:Y)).const_mul a).const_add z).comp_ofReal using 1<;>simp
  have hd:=((fT (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
  rw[iteratedDeriv_succ]
  simpa only[sj,pow_succ,mul_assoc,mul_comm,mul_left_comm]using hd.deriv
noncomputable def bb (t:Á):Á:=(1+|t|)^(-(3/2:Á))
lemma dm:ň bb:=by
 change ň (fun t:Á=>(1+|t|)^(-(3/2:Á)))
 simpa only[Q]using
  (integrable_one_add_norm (E:=Á) (by norm_num:(Module.finrank Á Á:Á)<3/2))
lemma dc {g:Á->Y} {M:Á} (hg:Continuous g)
  (hb:∀t,‖g t‖ <=M*bb t):ň g:=by
 exact(dm.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma fO {g:Á->Y} {M:Á} (hg:Continuous g)
  (hb:∀t,‖g t‖ <=M*bb t):
  ∫t,‖g t‖ <=M*(∫t,bb t):=by
 rw[←integral_const_mul]
 exact integral_mono (dc hg hb).norm
  (dm.const_mul M) hb
lemma kp {g:Á->Y} (hg:ContDiff Á ⊤ g)
  (hi:∀n:ℕ,ň (iteratedDeriv n g)) (n:ℕ) {M u:Á}
  (hb:(∫t,‖iteratedDeriv n g t‖)<=M) (hu:0< |u|):
  ‖𝓕⁻ g u‖ <=M/|u|^n:=by
 have he:=congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _=>hi n) (n:=n) (by simp)) (-u)
 have hn:=ls Real.fourierChar volume
  (innerₗ Á) (iteratedDeriv n g) (-u)
 change‖𝓕 (iteratedDeriv n g) (-u)‖ <=_ at hn
 have a1:=hn.trans hb
 rw[he,norm_smul,norm_pow]at a1
 have hc:‖(2:Y)*k*I*(-u)‖=2*k*|u| :=by
  simp[m,Q,abs_of_pos ų]
 simp only[sa]at a1
 rw[hc]at a1
 rw[Real.fourierInv_eq_fourier_neg]
 apply(le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:Á)<=2*k:=by linarith[rg]
 have hpow:|u|^n<=(2*k*|u|)^n:=by
  gcongr
  exact le_mul_of_one_le_left hu.le hπ
 nlinarith[Â hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma jV (σ:Á) (f:Y->Y) (a:Y) (x:Á):
  mellinInv σ (fun s=>a*f s) x=a*mellinInv σ f x:=by
 simp[mellinInv,smul_eq_mul,ŀ,mul_left_comm,integral_const_mul,mul_assoc]
lemma jJ {σ y:Á} (hσ:1<=σ) (hy:0<y)
  (a:ℕ->Y) (n:ℕ):
  mellinInv σ (fun s=>ķ a s n/(s*(s+1))) y=
   if n=0 then 0 else a n*ao ((n:Á)*y):=by
 by_cases hn:n=0
 ·simp[hn,mellinInv]
 rw[if_neg hn]
 have hi:=jw hσ (mul_pos (Nat.cast_pos.mpr (ï hn)) hy)
 rw[←hi]
 simp only[mellinInv,oO hn,smul_eq_mul,ŀ]
 rw[mul_left_comm (a n) ((1/(2*π):Á):Y)]
 congr 1
 rw[←integral_const_mul]
 apply integral_congr_ae
 filter_upwards[]with t
 rw[p0,qA (V n) hy.le]
 simp only[ó,sx]
 ring
lemma cV {σ y:Á} (hy:0<y) (a:ℕ->Y) (n:ℕ) (t:Á):
  ‖(y:Y)^(-((σ:Y)+t*I))*(ķ a ((σ:Y)+t*I) n/(((σ:Y)+t*I)*((σ:Y)+t*I+1)))‖=
   (y^(-σ)*‖ķ a (σ:Y) n‖)*‖1/(((σ:Y)+t*I)*((σ:Y)+t*I+1))‖ :=by
 simp only[norm_mul,norm_div,norm_one,Ó hy,
  ō,ĸ,q,ģ,õ,
  Ĺ,ĺ,mul_zero,zero_mul,sub_self,add_zero,rV]
 ring
lemma fI {σ y:Á} (hσ:1<=σ) (hy:0<y)
  (a:ℕ->Y) (ha:ć a (σ:Y)):
  (∀n:ℕ,ň (fun t:Á=>(y:Y)^(-((σ:Y)+t*I))*
    (ķ a ((σ:Y)+t*I) n/(((σ:Y)+t*I)*((σ:Y)+t*I+1)))))/\
  Summable (fun n:ℕ=>∫t:Á,‖(y:Y)^(-((σ:Y)+t*I))*
    (ķ a ((σ:Y)+t*I) n/(((σ:Y)+t*I)*((σ:Y)+t*I+1)))‖):=by
 have hc (n:ℕ):Continuous (fun t:Á=>(y:Y)^(-((σ:Y)+t*I))*
   (ķ a ((σ:Y)+t*I) n/(((σ:Y)+t*I)*((σ:Y)+t*I+1)))):=by
  have hz (t:Á):(σ:Y)+t*I≠0:=by
   intro hh;have:=congrArg u hh;simp at this;linarith
  have a2 (t:Á):(σ:Y)+t*I+1≠0:=by
   intro hh;have:=congrArg u hh;simp at this;linarith
  have hd:Continuous (fun t:Á=>((σ:Y)+t*I)*((σ:Y)+t*I+1)):=by fun_prop
  have he:Continuous (fun t:Á=>-((σ:Y)+t*I)):=by fun_prop
  apply(he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
  apply q7 _ hd (fun t=>mul_ne_zero (hz t) (a2 t))
  by_cases hn:n=0
  ·simpa[hn]using(continuous_const:Continuous (fun _t:Á=>(0:Y)))
  ·simp only[oO hn]
   apply continuous_const.div
   ·exact(show Continuous (fun t:Á=>(σ:Y)+t*I) by fun_prop).const_cpow
     (.inl (Nat.cast_ne_zero.mpr hn))
   ·intro t;exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
 have a1 (n:ℕ):ň (fun t:Á=>‖(y:Y)^(-((σ:Y)+t*I))*
   (ķ a ((σ:Y)+t*I) n/(((σ:Y)+t*I)*((σ:Y)+t*I+1)))‖):=by
  simp_rw[cV hy]
  exact(c4 hσ).norm.const_mul _
 refine⟨fun n=>(integrable_norm_iff (hc n).aestronglyMeasurable).mp (a1 n), ?_⟩
 simp_rw[cV hy,integral_const_mul]
 exact(ha.norm.mul_left (y^(-σ))).mul_right _
lemma iV {σ y:Á} (hσ:1<=σ) (hy:0<y)
  (a:ℕ->Y) (ha:ć a (σ:Y)):
  mellinInv σ (fun s=>LSeries a s/(s*(s+1))) y=
   ∑' n:ℕ,if n=0 then 0 else a n*ao ((n:Á)*y):=by
 obtain⟨hi,hs⟩:=fI hσ hy a ha
 have he:=integral_tsum_of_summable_integral_norm hi hs
 simp only[mellinInv,smul_eq_mul,ŀ]
 simp only[LSeries,←tsum_div_const,←tsum_mul_left]
 rw[←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact jJ hσ hy a n
noncomputable def bc (a:ℕ->Y) (x:Á):Y:=
 ∑n∈P 0 ⌊x⌋₊,a n*(1-(n:Y)/(x:Y))
lemma k0 {x:Á} (hx:0<x) (a:ℕ->Y):
  (∑' n:ℕ,if n=0 then 0 else a n*ao ((n:Á)*(1/x)))=bc a x:=by
 classical
 rw[tsum_eq_sum (s:=P 0 ⌊x⌋₊)]
 ·apply Ã rfl
  intro n hn
  obtain⟨a1,b1⟩:=Finset.mem_Ioc.mp hn
  have b2:(0:Á)<n:=by exact_mod_cast a1
  have b3:(n:Á)<=x:=(Ū hx.le).mp b1
  have b4:0<(n:Á)*(1/x):=mul_pos b2 (one_div_pos.mpr hx)
  have a2:(n:Á)*(1/x)<=1:=by rw[mul_one_div];exact(div_le_one hx).mpr b3
  rw[if_neg (by omega:n≠0),ao,
   Set.indicator_of_mem (show(n:Á)*(1/x)∈Ioc (0:Á) 1 from⟨b4,a2⟩)]
  push_cast
  ring
 ·intro n hn
  by_cases a1:n=0
  ·simp[a1]
  have b1:x<(n:Á):=by
   have hnot:¬n<=⌊x⌋₊:=by intro h;exact hn (Finset.mem_Ioc.mpr ⟨ï a1,h⟩)
   exact lt_of_not_ge (fun h=>hnot ((Ū hx.le).mpr h))
  have a2:¬(n:Á)*(1/x)<=1:=by rw[mul_one_div];exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using b1))
  rw[if_neg a1,ao,
   Set.indicator_of_notMem (show(n:Á)*(1/x)∉Ioc (0:Á) 1 from fun h=>a2 h.2),mul_zero]
lemma kh {σ x:Á} (hσ:1<=σ) (hx:0<x)
  (a:ℕ->Y) (ha:ć a (σ:Y)):
  mellinInv σ (fun s=>LSeries a s/(s*(s+1))) (1/x)=bc a x:=by
 rw[iV hσ (one_div_pos.mpr hx) a ha,k0 hx]
open Complex Real Set MeasureTheory Filter Topology
noncomputable def b6 (y:Á):Y:=
 (1/2:Y)*((y:Y)^(-1:Y)*ao y-ao y)
lemma db {s:Y} (hs:1<s.re):
  HasMellin b6 s (1/((s-1)*s*(s+1))):=by
 have h₀:=bZ (s:=s) (by linarith)
 have h₁:=bZ (s:=s+(-1)) (by simp;linarith)
 have a2:MellinConvergent (fun t:Á=>(t:Y)^(-1:Y)•ao t) s:=
  MellinConvergent.cpow_smul.mpr h₁.1
 have hm:=mellin_cpow_smul ao s (-1)
 have hh:=hasMellin_sub a2 h₀.1
 rw[hm,h₁.2,h₀.2]at hh
 have a1:=hasMellin_const_smul hh.1 (1/2:Y)
 rw[hh.2]at a1
 have he:(1/2:Y)•(1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
   1/((s-1)*s*(s+1)):=by
  have b1:s≠0:=by intro h;simp[h]at hs;norm_num at hs
  have b2:s-1≠0:=by intro h;have:=congrArg u h;simp at this;linarith
  have b3:s+1≠0:=by intro h;have:=congrArg u h;simp at this;linarith
  rw[show s+-1+1=s by ring,←sub_eq_add_neg]
  simp only[smul_eq_mul]
  field_simp[b1,b2,b3]
  ring
 rw[he]at a1
 change HasMellin (fun t:Á=>(1/2:Y)*((t:Y)^(-1:Y)*ao t-ao t)) s _
 simpa only[smul_eq_mul]using a1
lemma gG {y:Á} (hy:0<y):
  ContinuousAt b6 y:=by
 apply continuousAt_const.mul
 apply sy _ (cm hy)
 apply sA _ (cm hy)
 simp only[pr]
 have hr:ContinuousAt (fun t:Á=>(t:Y)) y:=Complex.continuous_ofReal.continuousAt
 exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')
lemma cU {σ:Á} (hσ:1<σ):
  è (fun s:Y=>1/((s-1)*s*(s+1))) σ:=by
 have hn (t:Á):((σ:Y)+t*I-1)*((σ:Y)+t*I)*((σ:Y)+t*I+1)≠0:=by
  apply mul_ne_zero
  ·apply mul_ne_zero
   ·intro h;have:=congrArg u h;simp at this;linarith
   ·intro h;have:=congrArg u h;simp at this;linarith
  ·intro h;have:=congrArg u h;simp at this;linarith
 have hc:Continuous (fun t:Á=>1/(((σ:Y)+t*I-1)*((σ:Y)+t*I)*((σ:Y)+t*I+1))):=
  continuous_const.div (by fun_prop) hn
 apply((c4 hσ.le).norm.const_mul (1/(σ-1))).mono'
  hc.aestronglyMeasurable
 filter_upwards[]with t
 rw[norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1<=‖(σ:Y)+t*I-1‖ :=by simpa using Ò ((σ:Y)+t*I-1)
 have a1:0<‖(σ:Y)+t*I-1‖ :=lt_of_lt_of_le (by linarith) hl
 have hh:1/‖(σ:Y)+t*I-1‖ <=1/(σ-1):=one_div_le_one_div_of_le (by linarith) hl
 simpa only[norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
  using Â hh (norm_nonneg (1/(((σ:Y)+t*I)*((σ:Y)+t*I+1))))
lemma jX {σ y:Á} (hσ:1<σ) (hy:0<y):
  mellinInv σ (fun s:Y=>1/((s-1)*s*(s+1))) y=b6 y:=by
 have hm (t:Á):mellin b6 (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)):=
  (db (by simpa using hσ)).2
 have hf:è (mellin b6) σ:=by
  unfold è
  simp_rw[hm]
  exact cU hσ
 rw[←mellinInv_mellin_eq σ b6 hy
  (db (by simpa using hσ)).1 hf (gG hy)]
 simp only[mellinInv,hm]
lemma jW {x:Á} (hx:1<=x):
  b6 (1/x)=((x/2-1+1/(2*x):Á):Y):=by
 have a1:0<x:=by linarith
 have hy:0<1/x:=one_div_pos.mpr a1
 have a2:1/x<=1:=(div_le_one a1).mpr hx
 rw[b6,dU hy,max_eq_left (by linarith:0<=1-1/x)]
 simp only[pr,oi,ę,inv_div,div_one,
  Ġ,sb,p0,po]
 have hn:(x:Y)≠0:=Complex.ofReal_ne_zero.mpr a1.ne'
 field_simp
 ring
lemma dI {σ y:Á} (hy:0<y) {f:Y->Y}
  (hf:è f σ):
  ň (fun t:Á=>(y:Y)^(-((σ:Y)+t*I))*f ((σ:Y)+t*I)):=by
 have he:Continuous (fun t:Á=>-((σ:Y)+t*I)):=by fun_prop
 have hc:=he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
 apply(hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards[]with t
 change‖(y:Y)^(-((σ:Y)+t*I))*f ((σ:Y)+t*I)‖ <=y^(-σ)*‖f ((σ:Y)+t*I)‖
 simp only[norm_mul,Ó hy,ō,
  ĸ,q,ģ,õ,Ĺ,ĺ,
  mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma fo {σ y:Á} (hy:0<y) {f g:Y->Y}
  (hf:è f σ) (hg:è g σ):
  mellinInv σ (fun s=>f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
 simp only[mellinInv,smul_eq_mul,ŀ,mul_add]
 rw[integral_add (dI hy hf) (dI hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end a8
end aa
namespace aa
namespace a8
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
noncomputable def aW {q:ℕ} [NeZero q] (χ:O Y q)
  (σ t:Á):Y:=aj (a9 χ) (σ+2*π*t*I)
lemma dd {q:ℕ} [NeZero q] (χ:O Y q)
  {σ:Á} (hσ:1<=σ):ContDiff Á ⊤ (aW χ σ):=by
 have h:∀t:Á,AnalyticAt Y (aj (a9 χ)) ((σ:Y)+(2*π*I)*(t:Y)):=by
  intro t
  apply cP
  simpa using hσ
 convert km h using 1
 ext t
 dsimp [aW]
 congr 1
 ring
lemma g1 {q:ℕ} [NeZero q] (χ:O Y q)
  {σ:Á} (hσ:1<=σ) (n:ℕ) (t:Á):
  iteratedDeriv n (aW χ σ) t=
   ((2:Y)*π*I)^n*iteratedDeriv n (aj (a9 χ)) (σ+2*π*t*I):=by
 have h:∀t:Á,AnalyticAt Y (aj (a9 χ)) ((σ:Y)+(2*π*I)*(t:Y)):=by
  intro t
  apply cP
  simpa using hσ
 have he:aW χ σ=(fun t:Á=>aj (a9 χ) ((σ:Y)+(2*π*I)*(t:Y))):=by
  ext t
  dsimp [aW]
  congr 1
  ring
 simpa only[he,mul_assoc,mul_comm,mul_left_comm]using congrFun (jh h n) t
lemma dz (n:ℕ):
  ∃D:Á,0<D/\∀(q:ℕ) [NeZero q] (χ:O Y q),χ.IsPrimitive->
   ∀σ t:Á,1<=σ->σ<=2->
    ‖iteratedDeriv n (aW χ σ) t‖ <=
     (D*((q:Á)+2)^(1/2:Á))*bb t:=by
 obtain⟨D,hD,hb⟩:=iM n
 refine⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ a1
 have he:(σ:Y)+2*π*t*I=(σ:Y)+I*((2*π*t:Á):Y):=by push_cast;ring
 rw[g1 χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:Y)*π*I‖=2*π:=by simp[abs_of_pos ų]
 rw[hc]
 have ht:(|2*π*t|+2)^(-(3/2:Á))<=bb t:=by
  dsimp [bb]
  apply þ (by positivity)
  ·rw[abs_mul,abs_mul,abs_of_pos ų]
   norm_num
   nlinarith[abs_nonneg t,rg]
  ·norm_num
 calc
  _<=(2*π)^n*(D*((q:Á)+2)^(1/2:Á)*(|2*π*t|+2)^(-(3/2:Á))):=
   À (hb q χ hp σ (2*π*t) hσ a1) (by positivity)
  _<=(2*π)^n*(D*((q:Á)+2)^(1/2:Á)*bb t):=by gcongr
  _=_:=by ring
lemma cY {q:ℕ} [NeZero q] (χ:O Y q)
  (hp:χ.IsPrimitive) {σ:Á} (hσ:1<=σ) (a1:σ<=2) (n:ℕ):
  ň (iteratedDeriv n (aW χ σ)):=by
 obtain⟨D,hD,hb⟩:=dz n
 exact dc
  ((dd χ hσ).continuous_iteratedDeriv n (by simp))
  (hb q χ hp σ · hσ a1)
lemma iI (n:ℕ):
  ∃D:Á,0<D/\∀(q:ℕ) [NeZero q] (χ:O Y q),χ.IsPrimitive->
   ∀σ x:Á,1<=σ->σ<=2->1<x->
    ‖mellinInv σ (aj (a9 χ)) (1/x)‖ <=
     D*((q:Á)+2)^(1/2:Á)*x^σ/(C x)^n:=by
 obtain⟨D,hD,hb⟩:=dz n
 let J:Á:=∫t,bb t
 refine⟨D*(|J|+1),by dsimp [J];positivity,?_⟩
 intro q _ χ hp σ x hσ b1 hx
 have a1:0<x:=by linarith
 have a2:0<C x:=ē hx
 have hi:=cY χ hp hσ b1
 have hg:=dd χ hσ
 have b2:(∫t,‖iteratedDeriv n (aW χ σ) t‖)<=D*((q:Á)+2)^(1/2:Á)*J:=
  fO (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ b1)
 have hf:=kp hg hi n b2 (u:=C x) (by rwa[abs_of_pos a2])
 rw[mellinInv_eq_fourierInv σ _ (one_div_pos.mpr a1),norm_smul,
  Ó (one_div_pos.mpr a1)]
 have he:-(C (1/x))=C x:=by simp
 rw[he]
 change(1/x)^(-σ)*‖𝓕⁻ (aW χ σ) (C x)‖ <=_
 rw[one_div,Real.inv_rpow a1.le,←Ý a1.le,neg_neg]
 have hJ:J<=|J|+1:=by linarith[le_abs_self J]
 have b3:0<=D*((q:Á)+2)^(1/2:Á):=by positivity
 calc
  _<=x^σ*(D*((q:Á)+2)^(1/2:Á)*J/|C x|^n):=À hf (by positivity)
  _<=x^σ*(D*((q:Á)+2)^(1/2:Á)*(|J|+1)/(C x)^n):=by
   rw[abs_of_pos a2]
   gcongr
  _=_:=by ring
open Complex Real Set MeasureTheory Filter Topology
noncomputable def aD {q:ℕ} (χ:O Y q) (n:ℕ):Y:=
 χ (n:ZMod q)*(D n:Y)
noncomputable def ar {q:ℕ} (χ:O Y q):Y:=by
 classical
 exact if χ=1 then 1 else 0
lemma dB {q:ℕ} (χ:O Y q):‖ar χ‖<=1:=by
 unfold ar
 split_ifs<;>norm_num
lemma i5 {q:ℕ} (χ:O Y q) {s:Y} (hs:1<s.re):
  ć (aD χ) s:=ž χ hs
lemma iu {q:ℕ} [NeZero q] (χ:O Y q) (n:ℕ):
  ‖aD χ n‖<=C n:=by
 rw[aD,norm_mul,m,Q,
  abs_of_nonneg É]
 exact(mul_le_of_le_one_left É (χ.norm_le_one _)).trans
  pB
lemma jY {q:ℕ} [NeZero q] (χ:O Y q) {s:Y} (hs:1<s.re):
  LSeries (aD χ) s/(s*(s+1))=
   aj (a9 χ) s+ar χ*(1/((s-1)*s*(s+1))):=by
 have he:=gH χ hs
 change bw χ s=LSeries (aD χ) s-_ at he
 have a1:aj (a9 χ) s=bw χ s/(s*(s+1)):=rfl
 have a2:s≠0:=by intro h;simp[h]at hs;norm_num at hs
 have b1:s-1≠0:=by intro h;have:=congrArg u h;simp at this;linarith
 have b2:s+1≠0:=by intro h;have:=congrArg u h;simp at this;linarith
 rw[a1,he,ar]
 split_ifs<;>field_simp<;>ring
lemma gS {q:ℕ} [NeZero q] (χ:O Y q)
  (hp:χ.IsPrimitive) {σ:Á} (hσ:1<=σ) (a1:σ<=2):
  è (aj (a9 χ)) σ:=by
 have hπ:(2*π:Á)≠0:=by positivity
 have hi:=(cY χ hp hσ a1 0).comp_mul_left' (inv_ne_zero hπ)
 simp only[iteratedDeriv_zero]at hi
 have he:(fun t:Á=>aW χ σ ((2*π)⁻¹*t))=
   (fun t:Á=>aj (a9 χ) (σ+t*I)):=by
  ext t
  dsimp [aW]
  congr 1
  push_cast
  field_simp
 rwa[he]at hi
lemma jL {q:ℕ} [NeZero q] (χ:O Y q)
  (hp:χ.IsPrimitive) {σ x:Á} (hσ:1<σ) (a1:σ<=2) (hx:0<x):
  mellinInv σ (aj (a9 χ)) (1/x)=
   bc (aD χ) x-ar χ*b6 (1/x):=by
 have he:bc (aD χ) x=
   mellinInv σ (aj (a9 χ)) (1/x)+ar χ*b6 (1/x):=by
  rw[←kh hσ.le hx _ (i5 χ (by simpa using hσ))]
  calc
   _=mellinInv σ (fun s=>aj (a9 χ) s+
     ar χ*(1/((s-1)*s*(s+1)))) (1/x):=by
    unfold mellinInv
    congr 1
    apply integral_congr_ae
    filter_upwards[]with t
    rw[jY χ (by simpa using hσ)]
   _=mellinInv σ (aj (a9 χ)) (1/x)+
     mellinInv σ (fun s=>ar χ*(1/((s-1)*s*(s+1)))) (1/x):=
    fo (one_div_pos.mpr hx)
     (gS χ hp hσ.le a1) ((cU hσ).const_mul _)
   _=_:=by rw[jV,jX hσ (one_div_pos.mpr hx)]
 linear_combination-he
lemma j5 (n:ℕ):
  ∃D:Á,0<D/\∀(q:ℕ) [NeZero q] (χ:O Y q),χ.IsPrimitive->
   ∀σ x:Á,1<σ->σ<=2->1<x->
    ‖bc (aD χ) x-ar χ*(x:Y)/2‖ <=
     D*((q:Á)+2)^(1/2:Á)*x^σ/(C x)^n+1:=by
 obtain⟨D,hD,hb⟩:=iI n
 refine⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ a1 hx
 have he:=jL χ hp hσ a1 (by linarith:0<x)
 rw[jW hx.le]at he
 have a2:bc (aD χ) x-ar χ*(x:Y)/2=
   mellinInv σ (aj (a9 χ)) (1/x)+ar χ*((-1+1/(2*x):Á):Y):=by
  push_cast at he⊢
  linear_combination-he
 rw[a2]
 apply(norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le a1 hx)
 rw[norm_mul,m,Q]
 have ht:|-1+1/(2*x)|<=1:=by
  rw[abs_le]
  have b3:0<x:=by linarith
  have b1:0<=1/(2*x):=by positivity
  have b2:1/(2*x)<=1:=(div_le_one (by positivity)).mpr (by linarith)
  constructor<;>linarith
 exact(mul_le_mul (dB χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
noncomputable def aR (a:ℕ->Y) (x:Á):Y:=
 ∑n∈P 0 ⌊x⌋₊,((x-(n:Á):Á):Y)*a n
lemma iD {x h:Á} (hh:0<=h) (a:ℕ->Y):
  aR a (x+h)-aR a x=
   (h:Y)*(∑n∈P 0 ⌊x⌋₊,a n)+
   ∑n∈P ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:Á):Á):Y)*a n:=by
 classical
 have a1:⌊x⌋₊<=⌊x+h⌋₊:=ph (by linarith)
 have he:P 0 ⌊x+h⌋₊=P 0 ⌊x⌋₊∪P ⌊x⌋₊ ⌊x+h⌋₊:=by
  ext n
  simp only[ğ,qy]
  omega
 have hd:Disjoint (P 0 ⌊x⌋₊) (P ⌊x⌋₊ ⌊x+h⌋₊):=by
  rw[Finset.disjoint_left]
  intro n h₁ h₂
  simp only[ğ]at h₁ h₂
  omega
 unfold aR
 rw[he,qz hd]
 have hs:(∑n∈P 0 ⌊x⌋₊,((x+h-(n:Á):Á):Y)*a n)=
   (h:Y)*(∑n∈P 0 ⌊x⌋₊,a n)+
   ∑n∈P 0 ⌊x⌋₊,((x-(n:Á):Á):Y)*a n:=by
  rw[Z,←Ê]
  apply Ã rfl
  intro n _
  push_cast
  ring
 rw[hs]
 ring
lemma iE {x h L:Á} (hx:0<=x) (hh:0<=h) (hL:0<=L)
  (a:ℕ->Y) (ha:∀n∈P ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖<=L):
  ‖∑n∈P ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:Á):Á):Y)*a n‖ <=(h+1)*(h*L):=by
 have a2:⌊x⌋₊<=⌊x+h⌋₊:=ph (by linarith)
 have hn (n:ℕ) (hn:n∈P ⌊x⌋₊ ⌊x+h⌋₊):
   0<=x+h-(n:Á)/\x+h-(n:Á)<=h:=by
  obtain⟨h₁,h₂⟩:=Finset.mem_Ioc.mp hn
  have b1:x<(n:Á):=by
   have a1:(⌊x⌋₊:Á)+1<=n:=by exact_mod_cast h₁
   linarith[Ñ x]
  have b2:(n:Á)<=x+h:=(Ū (by linarith)).mp h₂
  constructor<;>linarith
 have hc:((P ⌊x⌋₊ ⌊x+h⌋₊).card:Á)<=h+1:=by
  rw[Nat.card_Ioc,Ś a2]
  have b1:=Ñ x
  have b2:=Ü (by linarith:0<=x+h)
  linarith
 calc
  _<=∑n∈P ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:Á):Á):Y)*a n‖ :=norm_sum_le _ _
  _<=∑_n∈P ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
   apply H
   intro n a1
   rw[norm_mul,m,Q,abs_of_nonneg (hn n a1).1]
   exact mul_le_mul (hn n a1).2 (ha n a1) (norm_nonneg _) hh
  _=((P ⌊x⌋₊ ⌊x+h⌋₊).card:Á)*(h*L):=by simp
  _<=_:=Â hc (mul_nonneg hh hL)
lemma kd {x h L:Á} (hx:0<=x) (hh:0<h) (hL:0<=L)
  (a:ℕ->Y) (δ:Y) (ha:∀n∈P ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖<=L):
  ‖(∑n∈P 0 ⌊x⌋₊,a n)-δ*(x:Y)‖ <=
   (‖aR a (x+h)-δ*((x+h:Á):Y)^2/2‖+
    ‖aR a x-δ*(x:Y)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
 let T:=∑n∈P ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:Á):Á):Y)*a n
 let E (y:Á):=aR a y-δ*(y:Y)^2/2
 have he:(h:Y)*((∑n∈P 0 ⌊x⌋₊,a n)-δ*(x:Y))=
   (E (x+h)-E x)-T+δ*(h:Y)^2/2:=by
  have hd:=iD (x:=x) hh.le a
  change aR a (x+h)-aR a x=_+T at hd
  dsimp [E]
  push_cast
  linear_combination-hd
 have hn:h*‖(∑n∈P 0 ⌊x⌋₊,a n)-δ*(x:Y)‖ <=
   (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
  calc
   _=‖(h:Y)*((∑n∈P 0 ⌊x⌋₊,a n)-δ*(x:Y))‖ :=by
    rw[norm_mul,m,Q,abs_of_pos hh]
   _=‖(E (x+h)-E x)-T+δ*(h:Y)^2/2‖ :=congrArg norm he
   _<=‖E (x+h)-E x‖+‖T‖+‖δ*(h:Y)^2/2‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _<=(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
    have hT:‖T‖<=(h+1)*(h*L):=iE hx hh.le hL a ha
    have a1:‖δ*(h:Y)^2/2‖=‖δ‖*h^2/2:=by
     simp[norm_pow,m,Q,abs_of_pos hh]
    rw[a1]
    exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
   (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by field_simp
 dsimp [E]at hn hd
 apply(mul_le_mul_iff_left₀ hh).mp
 rw[mul_comm _ h,mul_comm _ h,hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma g7 (a:ℕ->Y) {x:Á} (hx:0<x):
  aR a x=(x:Y)*bc a x:=by
 unfold aR bc
 rw[Z]
 apply Ã rfl
 intro n hn
 have a1:(x:Y)≠0:=by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma jN {x:Á} (hx:1<x):
  x^(1+1/C x)=U 1*x:=by
 have a1:0<x:=by linarith
 have a2:C x≠0:=(ē hx).ne'
 rw[i a1,Ï,û a1]
 rw[mul_one_div_cancel a2]
 ring
lemma iv (a:Á):
  ∃D:Á,0<D/\∀(q:ℕ) [NeZero q] (χ:O Y q),χ.IsPrimitive->
   ∀x:Á,1<x->1<=C x->
    ‖aR (aD χ) x-ar χ*(x:Y)^2/2‖ <=
     D*((q:Á)+2)^(1/2:Á)*x^2*(C x)^(-a)+x:=by
 obtain⟨D,hD,hb⟩:=j5 ⌈a⌉₊
 refine⟨D*U 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have a2:0<x:=by linarith
 have a1:0<C x:=ē hx
 have hσ:1<1+1/C x:=by linarith[one_div_pos.mpr a1]
 have b1:1+1/C x<=2:=by
  have:1/C x<=1:=(div_le_one a1).mpr hL
  linarith
 have he:aR (aD χ) x-ar χ*(x:Y)^2/2=
   (x:Y)*(bc (aD χ) x-ar χ*(x:Y)/2):=by
  rw[g7 _ a2]
  ring
 rw[he,norm_mul,m,Q,abs_of_pos a2]
 calc
  _<=x*(D*((q:Á)+2)^(1/2:Á)*x^(1+1/C x)/(C x)^⌈a⌉₊+1):=
   À (hb q χ hp _ x hσ b1 hx) a2.le
  _=D*U 1*((q:Á)+2)^(1/2:Á)*x^2*(C x)^(-(⌈a⌉₊:Á))+x:=by
   rw[jN hx,Ý a1.le,ô]
   ring
  _<=_:=by
   have hn:a<=(⌈a⌉₊:Á):=Ň a
   gcongr
end a8
end aa
namespace aa
namespace a8
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma gg (A B:Á) (hA:0<A) (hB:0<B):
  ∃M:Á,0<M/\∀(q:ℕ) [NeZero q] (χ:O Y q),χ.IsPrimitive->
   ∀x:Á,2<=x->1<=C x->(C x)^(2*A+2)<=x->
    (q:Á)<=(C x)^B->
    ‖ag x χ‖<=M*x*(C x)^(-A):=by
 obtain⟨D,hD,hb⟩:=iv (B+2*A+2)
 refine⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL b2 hq
 let L:=C x
 let K:=A+2
 let a:=B+2*A+2
 let Q:=((q:Á)+2)^(1/2:Á)
 let h:=x/L^K
 have a2:0<x:=by linarith
 have h0:1<x:=by linarith
 have a1:0<L:=lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:=by dsimp [K];linarith
 have ha:0<a:=by dsimp [a];linarith
 have b4:0<L^K:=Õ a1 _
 have b1:0<h:=div_pos a2 b4
 have f1:1<=L^K:=Þ hL hK.le
 have hC:h<=x:=(div_le_self a2.le f1)
 have f2:L^K<=x:=by
  apply(Å hL (show K<=2*A+2 by dsimp [K];linarith)).trans
  exact b2
 have hz:1<=h:=(le_div_iff₀ b4).mpr (by simpa using f2)
 have h4:x<=x+h:=by linarith
 have hy:1<x+h:=by linarith
 have h3:x+h<=2*x:=by linarith
 have b3:L<=C (x+h):=Í a2 h4
 have e4:1<=C (x+h):=hL.trans b3
 have ew:C (x+h)<=2*L:=by
  calc
   _<=C (x^2):=Í (by linarith) (by nlinarith)
   _=_:=by rw[Ē];rfl
 have hv:0<=Q:=by dsimp [Q];positivity
 have hQ:Q<=3*L^B:=by
  have f5:1<=(q:Á)+2:=by have:=V (α:=Á) q;linarith
  have h6:Q<=(q:Á)+2:=by
   simpa only[Ï]using
    Å f5 (show(1/2:Á)<=1 by norm_num)
  have hl:1<=L^B:=Þ hL hB.le
  linarith
 let E (y:Á):=‖aR (aD χ) y-ar χ*(y:Y)^2/2‖
 have h8:E x<=D*Q*x^2*L^(-a)+x:=hb q χ hp x h0 hL
 have hh:E (x+h)<=4*D*Q*x^2*L^(-a)+2*x:=by
  calc
   _<=D*Q*(x+h)^2*(C (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy e4
   _<=D*Q*(2*x)^2*L^(-a)+2*x:=by
    apply add_le_add _ h3
    apply mul_le_mul _ (þ a1 b3 (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
    gcongr
   _=_:=by ring
 have d0 (n:ℕ) (hn:n∈P ⌊x⌋₊ ⌊x+h⌋₊):
   ‖aD χ n‖<=2*L:=by
  have f3:0<(n:Á):=by exact_mod_cast(show 0<n by have:=(Finset.mem_Ioc.mp hn).1;omega)
  have f4:(n:Á)<=x+h:=(Ū (by linarith:0<=x+h)).mp (Finset.mem_Ioc.mp hn).2
  exact(iu χ n).trans ((Í f3 f4).trans ew)
 have heq:ag x χ=
   (∑n∈P 0 ⌊x⌋₊,aD χ n)-ar χ*(x:Y):=by
  classical
  simp only[ag,aU,aD,ar]
  split_ifs<;>simp
 rw[heq]
 have hu:=kd a2.le b1 (show 0<=2*L by positivity)
  (aD χ) (ar χ) d0
 change _<=(E (x+h)+E x)/h+(h+1)*(2*L)+‖ar χ‖*h/2 at hu
 have h5:‖ar χ‖*h/2<=h:=by
  have:=Â (dB χ) b1.le
  linarith
 have e3:(h+1)*(2*L)<=4*h*L:=by nlinarith
 have ey:(E (x+h)+E x)/h<=15*D*x*L^(-A)+3*x*L^(-A):=by
  calc
   _<=(5*D*Q*x^2*L^(-a)+3*x)/h:=by
    apply È _ b1.le
    linarith
   _<=(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
   _=(15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
   _=15*D*x*L^(-A)+3*L^K:=by
    dsimp [h]
    rw[div_eq_mul_inv,inv_div]
    have hr:L^B*L^(-a)*L^K=L^(-A):=by
     rw[←i a1,←i a1]
     congr 1
     dsimp [a,K]
     ring
    field_simp
    linear_combination 15*D*x*hr
   _<=_:=by
    have ht:L^K<=x*L^(-A):=by
     calc
      _=L^(2*A+2)*L^(-A):=by rw[←i a1];congr 1;dsimp [K];ring
      _<=_:=Â b2 (by positivity)
    nlinarith[ht]
 have d1:h<=x*L^(-A):=by
  dsimp [h]
  rw[div_eq_mul_inv,←Ý a1.le]
  exact À
   (Å hL (show-K<=-A by dsimp [K];linarith)) a2.le
 have d2:4*h*L<=4*x*L^(-A):=by
  calc
   _=4*x*L^(1-K):=by
    dsimp [h]
    rw[div_eq_mul_inv,pO a1,Ï]
    ring
   _<=_:=À
    (Å hL (show 1-K<=-A by dsimp [K];linarith)) (by positivity)
 calc
  _<=(E (x+h)+E x)/h+(h+1)*(2*L)+‖ar χ‖*h/2:=hu
  _<=(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=
   add_le_add (add_le_add ey (e3.trans d2)) (h5.trans d1)
  _=_:=by ring
theorem ej:eh:=by
 intro A B hA hB
 obtain⟨M,hM,hb⟩:=gg A B hA hB
 have a1:∀ᶠ x:Á in ł,2<=x/\1<=C x/\(C x)^(2*A+2)<=x:=by
  filter_upwards[Û (2:Á),Û (U 1),
   cb (2*A+2) (by norm_num:(0:Á)<1)]with x hx hex hp
  refine⟨hx,?_,by simpa only[Ï]using hp⟩
  rw[←Real.log_exp (1:Á)]
  exact Í (Ů _) hex
 obtain⟨x₀,b2⟩:=eventually_atTop.mp a1
 refine⟨M,hM,max x₀ 2,by have:=le_max_right x₀ (2:Á);linarith,?_⟩
 intro x hx d hd b1 χ hχ
 let:NeZero d:=⟨ne_of_gt hd⟩
 obtain⟨b4,b3,a2⟩:=b2 x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x b4 b3 a2 b1
theorem mw:dR:=
 fk ej
end a8
end aa
open scoped Classical
namespace eM
open Finset
open aa.a8
theorem l8 (x:Á) {d:ℕ} (hd:0<d):
  |aN D ⌊x⌋₊ d (1%d)-x/d.totient| <=
   (∑e∈d.divisors,ai x e)/(d.totient:Á)+
    (f 2 ⌊x⌋₊:Á)*C d:=by
 have hc:1%d<d:=oj _ hd
 have a1:R (1%d) d:=by
  rcases Nat.lt_or_ge 1 d with h | h
  ·rw[Į h];exact pb d
  ·have:d=1:=by omega
   subst this;simp
 have h1:=cL x hd hc a1
 have h2:=cH x hd
 have h3:=dq x hd
 unfold bs at h2
 calc _<=_:=h1
  _<=_:=h2
  _<=_:=by gcongr
theorem ln {x E:Á} (hE:0<=E) {d:ℕ}
  (h:∀e∈d.divisors,∀χ:O Y e,χ.IsPrimitive->
   ‖ag x χ‖ <=E):
  (∑e∈d.divisors,ai x e)<=d*E:=by
 calc _<=∑e∈d.divisors,(e.totient:Á)*E:=by
       apply H
       intro e he
       have a1:0<e:=oP he
       have a2:(0:Á)<e.totient:=by exact_mod_cast Nat.totient_pos.mpr a1
       have:=de hE a1 (h e he)
       rw[div_le_iff₀ a2]at this
       linarith
  _=d*E:=by
    rw[←z,←rz,qS]
theorem lI (x:Á) (hx:1<=x) (d:ℕ):
  aN D ⌊x⌋₊ d (1%d)<=
   (((Iic ⌊x⌋₊).filter (fun p:ℕ=>p.Prime/\p≡1 [MOD d])).card:Á)*C x
    +2*√x*C x:=by
 set T:=(P 0 ⌊x⌋₊).filter (fun n=>n%d=1%d)with hT
 have a1:=ì T (fun n=>n.Prime)
  (fun n=>D n)
 unfold aN cD
 rw[←hT,←a1]
 apply add_le_add
 ·calc _<=∑n∈T.filter (fun n=>n.Prime),C x:=by
        apply H
        intro n hn
        simp only[T,Ä,ğ]at hn
        have a2:(0:Á)<n:=by exact_mod_cast hn.1.1.1
        have b1:(n:Á)<=x:=(Nat.cast_le.mpr hn.1.1.2).trans (Ü (by linarith))
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Í a2 b1)
   _=(T.filter (fun n=>n.Prime)).card*C x:=by simp
   _<=_:=by
     have b2:0<=C x:=â hx
     gcongr
     intro n hn
     simp only[T,Ä,ğ,Finset.mem_Iic]at hn⊢
     exact⟨hn.1.1.2,hn.2,hn.1.2⟩
 ·calc _<=∑n∈P 0 ⌊x⌋₊ with¬n.Prime,D n:=by
        apply v
        ·intro n hn
         simp only[T,Ä]at hn⊢
         exact⟨hn.1.1,hn.2⟩
        ·intros;exact É
   _=Ĝ x-Ć x:=(o3 x).symm
   _<=_:=q8 hx
theorem mf:∀A:Á,0<A->∃x₀:Á,∀x:Á,x₀<=x->∀d:ℕ,1<=d->(d:Á)<=C x^A->
  x/(2*(K d:Á)*C x)<=
   (((Iic ⌊x⌋₊).filter (fun p:ℕ=>p.Prime/\p≡1 [MOD d])).card:Á):=by
 intro A hA
 obtain⟨M,hM,x₁,_hx₁,h6⟩:=ej (A+1) A (by linarith) hA
 have hl:∀ᶠ x:Á in ł,
   x₁<=x/\64+8*M<=C x/\C x^(2*A+3)<=x:=by
  filter_upwards[Û x₁,
   Real.tendsto_log_atTop.eventually_ge_atTop (64+8*M),
   cb (2*A+3) (by norm_num:(0:Á)<1)]with x h1 h2 h3
  exact⟨h1,h2,by simpa only[Ï]using h3⟩
 obtain⟨x₀,f3⟩:=Filter.eventually_atTop.mp hl
 refine⟨x₀,fun x hx d hd b3=> ?_⟩
 obtain⟨hr,hL,h4⟩:=f3 x hx
 set L:=C x with ht
 have a1:0<L:=by linarith
 have h0:1<=L:=by linarith
 set a:=L^A with ha
 have e4:0<a:=Õ a1 _
 have d2:1<=a:=Þ h0 hA.le
 have hpow:L^(2*A+3)=a*a*L*L*L:=by
  rw[show 2*A+3=A+A+1+1+1 by ring,i a1,i a1,
   i a1,i a1,Ï]
 rw[hpow]at h4
 have a2:0<x:=by
  have:0<a*a*L*L*L:=by positivity
  linarith
 have b4:1<=x:=by nlinarith[mul_le_mul d2 d2 zero_le_one e4.le]
 have b2:0<d:=hd
 have f5:(0:Á)<d.totient:=by exact_mod_cast Nat.totient_pos.mpr b2
 have f2:(d.totient:Á)<=d:=by exact_mod_cast Ŝ d
 have f1:(d.totient:Á)<=a:=f2.trans b3
 set E:=M*x*L^(-(A+1))with hE
 have d0:E=M*x/(a*L):=by
  rw[hE,ha,Ý a1.le,i a1,Ï]
  have:(0:Á)<L^A:=Õ a1 _
  field_simp
 have d1:0<=E:=by rw[d0];positivity
 have ey:=ln (x:=x) d1 (d:=d) (fun e he χ hχ=>
  h6 x hr e (oP he)
   (le_trans (by exact_mod_cast Nat.divisor_le he) b3) χ hχ)
 have hh:(d:Á)*E<=x/8:=by
  have h1:(d:Á)*E<=a*E:=Â b3 d1
  have h2:a*E=M*x/L:=by
   rw[d0];field_simp
  have h3:M*x/L<=x/8:=by
   rw[div_le_div_iff₀ a1 (by norm_num)]
   nlinarith
  linarith
 have f4:=l8 x b2
 set S:=aN D ⌊x⌋₊ d (1%d)with hS
 set N:=(((Iic ⌊x⌋₊).filter (fun p:ℕ=>p.Prime/\p≡1 [MOD d])).card:Á)with hN
 set y:=x/(d.totient:Á)with hy
 have hB:y*d.totient=x:=by rw[hy];field_simp
 set T:=(f 2 ⌊x⌋₊:Á)*C d with hu
 have hk:(f 2 ⌊x⌋₊:Á)<=2*L:=by
  have hX:⌊x⌋₊≠0:=(Nat.floor_pos.mpr b4).ne'
  have h2:((2^f 2 ⌊x⌋₊:ℕ):Á)<=x:=
   (Nat.cast_le.mpr (Ÿ 2 hX)).trans (Ü a2.le)
  have h3:=Í (by positivity) h2
  rw[oW,Ē,pj]at h3
  have:=nZ
  nlinarith
 have ew:C d<=a:=by
  have:=ā (show(0:Á)<d by exact_mod_cast b2)
  linarith
 have e3:0<=C d:=â (by exact_mod_cast hd)
 have hF:0<=T:=by positivity
 have hv:T*d.totient<=x/8:=by
  have:T*d.totient<=(2*L*a)*a:=by
   apply mul_le_mul _ f1 (by positivity) (by positivity)
   exact mul_le_mul hk ew e3 (by positivity)
  have b1:16<=L*L:=by nlinarith
  have hC:(a*a*L)*16<=(a*a*L)*(L*L):=
   À b1 (by positivity)
  have:2*L*a*a=(a*a*L)*2:=by ring
  have:a*a*L*L*L=(a*a*L)*(L*L):=by ring
  linarith
 have hH:T<=y/8:=by
  rw[hy,div_div,le_div_iff₀ (by positivity)]
  linarith[show T*(8*(d.totient:Á))=8*(T*d.totient) by ring]
 have hz:y-y/8-T<=S:=by
  have h1:=(abs_le.mp f4).1
  have h2:(∑e∈d.divisors,ai x e)/(d.totient:Á)<=y/8:=by
   rw[hy,div_div,le_div_iff₀ (by positivity)]
   have:(∑e∈d.divisors,ai x e)<=x/8:=ey.trans hh
   have h8:(∑e∈d.divisors,ai x e)/(d.totient:Á)*((d.totient:Á)*8)
     =8*(∑e∈d.divisors,ai x e):=by
    first
     |(field_simp;done)
     |(field_simp;ring)
     |(rw[div_mul_eq_mul_div,mul_div_assoc,mul_comm (d.totient:Á) 8,mul_div_assoc,
        div_self f5.ne'];ring)
   rw[h8];linarith
  linarith
 have hO:=lI x b4 d
 have hJ:2*√x*L<=y/4:=by
  have hn:0<=√x:=s x
  have hK:√x*√x=x:=Real.mul_self_sqrt a2.le
  have h8:8*a*L<=√x:=by
   rw[Real.le_sqrt (by positivity) a2.le]
   have b1:64<=L:=by linarith
   have h1:(a*a*L*L)*64<=(a*a*L*L)*L:=
    À b1 (by positivity)
   have:(8*a*L)^2=(a*a*L*L)*64:=by ring
   linarith
  rw[hy,div_div,le_div_iff₀ (by positivity)]
  have h1:2*√x*L*((d.totient:Á)*4)<=2*√x*L*(4*a):=by
   have:0<=2*√x*L:=by positivity
   exact À (by linarith) this
  have h2:(8*a*L)*√x<=√x*√x:=Â h8 hn
  have:2*√x*L*(4*a)=(8*a*L)*√x:=by ring
  linarith
 have h5:y/2<=N*L:=by linarith
 rw[div_le_iff₀ (by positivity)]
 have h1:(y/2)*(2*d.totient)<=(N*L)*(2*d.totient):=
  Â h5 (by positivity)
 have:N*(2*(d.totient:Á)*L)=(N*L)*(2*d.totient):=by ring
 have:(y/2)*(2*(d.totient:Á))=y*d.totient:=by ring
 linarith
end eM
theorem kD:OMA.bF.H1:=eM.mf
end
section
open ArithmeticFunction renaming moebius->𝒣,prodPrimeFactors_apply->𝒪,vonMangoldt->𝒭,moebius_apply_of_squarefree->𝓐,moebius_mul_coe_zeta->𝓖,coe_mul_zeta_apply->𝓘,prodPrimeFactors->𝓙,one_apply_ne->𝓡,zeta->𝓪,pmul_apply->𝔘,moebius_apply_one->𝔙,isMultiplicative_moebius->𝔚,cardDistinctFactors_apply->𝔛,cardDistinctFactors->𝔜,abs_moebius_le_one->𝔝
open ArithmeticFunction.IsMultiplicative renaming prodPrimeFactors->𝓅
open Complex renaming I->𝓼,exp->𝔰,digamma->𝔱
open Filter renaming eventually_atTop->𝓠
open Finset renaming Icc->𝒦,sum_filter->𝒾,mul_sum->𝓁,range->𝓉,Ioc->𝓌,mem_filter->𝓏,prod_le_prod_of_subset_of_one_le'->𝓥,prod_le_prod'->𝓦,prod_filter_mul_prod_filter_not->𝓧,sum_congr->𝓷,sum_comm->𝓹,sum_mul->𝓺,sum_div->𝓻,sum_filter_of_ne->𝓽,sum_sub_distrib->𝔁,sum_range_succ->𝔂,sum_product->𝔅,sum_eq_zero->𝔆,sum_subset->𝔋,sum_bij->𝔖,mem_coe->𝔗,sum_ite_eq_of_mem'->𝔲,sum_image->𝔳,sum_filter_add_sum_filter_not->𝔴,sum_fiberwise_of_maps_to->𝔵,sum_eq_single->𝔶,sum_comm'->𝔷,sum_add_distrib->𝔸,sum_Ico_add'->𝔹,squarefree_prod_of_pairwise_isCoprime->𝔺,single_le_sum->𝔾,prod_primes_dvd->𝔿,prod_filter_of_ne->𝕀,prod_filter->𝕁,prod_const->𝕂,mem_Icc->𝕃,filter_subset->𝕄,card_le_card->𝕅,add_sum_Ioc_eq_sum_Icc->𝕆
open Nat renaming dvd_of_mem_divisors->𝒞,Prime->𝒠,prime_of_mem_primeFactors->𝒡,divisors->𝒢,mem_divisors->𝒨,Coprime->𝒬,dvd_of_mem_primeFactors->𝒯,mul_div_cancel'->𝒱,le_floor->𝒶,floor_le->𝒷,mul_div_cancel_left->𝒹,prod_primeFactors_of_squarefree->𝒼,prime_dvd_prime_iff_eq->𝒽,lt_floor_add_one->𝓀,pos_of_mem_divisors->𝓄,pos_of_ne_zero->𝓆,squarefree_mul_iff->𝓇,one_le_iff_ne_zero->𝓈,lt_ceil->𝓊,zero_le->𝓎,mem_primeFactors->𝓓,cast_nonneg->𝓔,primeFactors_prod->𝓨,mul_le_mul_left->𝓭,le_of_dvd->𝓮,floor_le_of_le->𝓱,eq_zero_or_pos->𝓲,Ico_succ_right_eq_insert_Ico->𝓸,eq_of_mul_eq_mul_left->𝓿,coprime_prod_left_iff->𝔀,le_div_iff_mul_le->𝔄,sqrt->𝔇,cast_le->𝔈,primeFactors_mul->𝔊,div_mul_le_self->𝔏,add_sub_cancel->𝔓,le_induction->𝔟,le_floor_iff->𝔡,gcd_eq_left->𝔢,mul_le_mul->𝔤,prime_two->𝔧,factorial->𝔨,ne_of_gt->𝔩,cast_one->𝔪,card_Icc->𝔫,le_ceil->𝔭,lcm_dvd->𝔮
open Nat.Coprime renaming gcd_mul_right_cancel->𝓩
open Nat.Prime renaming dvd_mul->𝓗
open Real renaming log->𝒜,exp->𝒝,log_le_log->𝒤,sqrt->𝒥,exp_le_exp->𝒧,log_pos->𝒩,norm_eq_abs->𝒰,exp_pos->𝒲,log_le_sub_one_of_pos->𝒳,rpow_le_rpow_of_exponent_le->𝒴,add_one_le_exp->𝒸,log_pow->𝒺,exp_add->𝒻,log_nonneg->𝒿,rpow_nonneg->𝓂,exp_log->𝓋,one_le_rpow->𝓑,rpow_def_of_pos->𝓒,log_rpow->𝓛,sqrt_nonneg->𝓢,exp_sum->𝓣,hasDerivAt_log->𝓫,rpow_add->𝓬,mul_self_sqrt->𝓯,log_two_lt_d9->𝓰,log_ne_zero_of_pos_of_ne_one->𝓳,log_mul->𝓴,log_exp->𝓵,sqrt_eq_rpow->𝓶,log_sqrt->𝓾,exp_neg->𝔃,measurable_log->𝔉,log_two_gt_d9->𝔍,exp_one_gt_d9->𝔎,sqrt_le_left->𝔐,rpow_natCast->𝔑,rpow_le_rpow->𝔒,one_le_sqrt->𝔔,exp_nat_mul->𝔕,rpow_one->𝔣,log_div->𝔥,le_sqrt->𝔦,zero_rpow->𝕌,sum_le_exp_of_nonneg->𝕍,sqrt_sq->𝕎,sqrt_pos->𝕏,sqrt_le_sqrt->𝕐,sq_sqrt->𝕑,rpow_two->𝕒,rpow_sub->𝕓,rpow_pos_of_pos->𝕔,rpow_neg->𝕕,rpow_mul->𝕖,rpow_le_one_of_one_le_of_nonpos->𝕗,pow_rpow_inv_natCast->𝕘,one_sub_inv_le_log_of_pos->𝕙,mul_rpow->𝕚,log_zero->𝕛,log_prod->𝕝,log_inv->𝕞,le_sqrt_of_sq_le->𝕟,exp_bound'->𝕠,cos->𝕡
open Set renaming uIcc_of_le->𝓃,mem_ofPred_eq->𝓜,InjOn->𝔞
open ZMod renaming natCast_eq_zero_iff->𝓍,natCast_zmod_val->𝕇,natCast_eq_natCast_iff->𝕈,chineseRemainder->𝕉,card->𝕊
section
open Finset Interval MeasureTheory
variable {𝕜:Type*} [RCLike 𝕜] {f:Á->𝕜} {a b:Á}
noncomputable def B1 (x:Á):Á:=x-⌊x⌋₊-1/2
lemma iS:AEStronglyMeasurable B1:=by
 unfold B1
 fun_prop
lemma kG {x:Á} (hx:0<=x):|B1 x| <=1/2:=by
 unfold B1
 refine abs_le.mpr ⟨?_, ?_⟩
 ·grind [𝒷 hx]
 ·grind [Nat.lt_succ_floor x]
lemma gD (c:𝕜) (hab:a<=b) (a2:IntervalIntegrable (deriv f) volume a b)
  (a1:∀t∈ő a b,DifferentiableAt Á f t):
  ∫t in a..b,(t+c)*deriv f t=(b+c)*f b-(a+c)*f a-∫t in a..b,f t:=by
 rw[←𝓃 hab]at a1
 have:∀t∈[[a,b]],HasDerivAt (fun(t:Á)↦t+c) 1 t:=by
  intro t ht
  simp only[hasDerivAt_add_const_iff]
  convert! qB (RCLike.ofRealCLM (K:=𝕜))using 1
  simp
 replace a1:=fun t ht↦(a1 t ht).hasDerivAt
 rw[ox this a1 (by simp) a2]
 simp
lemma fP (ha:0<=a) (hab:a<=b) (a1:ContinuousOn (deriv f) [[a,b]]):
  IntervalIntegrable (fun t↦deriv f t*B1 t) volume a b:=by
 refine pQ ?_ a1
 rw[intervalIntegrable_iff']
 apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
  (RCLike.continuous_ofReal.comp_aestronglyMeasurable iS) (M:=1/2)
 filter_upwards[self_mem_ae_restrict (by measurability)]with x hx
 rw[𝓃 hab,Set.mem_Icc]at hx
 norm_cast
 exact kG (by linarith)
lemma fF (ha:0<=a) (hab:a<=b)
  (a2:∀t∈ő a b,DifferentiableAt Á f t) (a1:ContinuousOn (deriv f) [[a,b]]):
  ∫t in a..b,deriv f t*(⌊t⌋₊+1)=(b+1/2)*f b-(a+1/2)*f a-(∫t in a..b,f t)-∫t in a..b,deriv f t*B1 t:=by
 calc
 _=∫t in a..b,(deriv f t*(t+1/2)-deriv f t*B1 t):=by
  congr
  ext
  simp only[B1]
  push_cast
  ring
 _=(∫t in a..b,deriv f t*(t+1/2))-∫t in a..b,deriv f t*B1 t:=by
  exact qN (Ţ (by fun_prop)) (fP ha hab a1)
 _=_:=by
  conv=>lhs;arg 1;arg 1;ext;rw[mul_comm]
  rw[gD _ hab a1.intervalIntegrable a2]
theorem fv (ha:0<=a) (hab:a<=b)
  (a1:∀t∈ő a b,DifferentiableAt Á f t)
  (a2:ContinuousOn (deriv f) [[a,b]]):
  ∑k∈Ioc ⌊a⌋₊ ⌊b⌋₊,f k=
   f a*B1 a-f b*B1 b+(∫t in a..b,f t)+∫t in a..b,deriv f t*B1 t:=by
 have:=sum_mul_eq_sub_sub_integral_mul (fun _↦1) ha hab a1 (𝓃 hab▸a2).integrableOn_Icc
 simp only[mul_one,ê,𝔫,tsub_zero,nsmul_eq_mul,rH,𝔪]at this
 rw[this,←Ĉ hab]
 rw[fF ha hab a1 a2]
 unfold B1
 push_cast
 ring
end
section
namespace eF
open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log
lemma gV {f:ℕ->Á} {x:ℕ} (hx:1<=x) (hf:f 1=0):
  ∑n∈Ioc 1 x,f n=∑n∈Ioc 0 x,f n:=by
 rw[(by rfl:Ioc 0 x=Icc 1 x),←oY hx]
 simpa
theorem mD {x:Á} (hx:1<=x):
  ∑n∈Ioc 0 ⌊x⌋₊,log n=
   x*log x-(x-⌊x⌋₊-1/2)*log x-x+1+∫t in 1..x,(t-⌊t⌋₊-1/2)/t:=by
 rw[←gV (𝒶 (by grind)) (by simp)]
 have:1=⌊(1:Á)⌋₊:=by simp
 nth_rw 1 [this]
 rw[fv (by norm_num) hx (fun _ _↦(by fun_prop(disch:=grind)))]
 ·simp only[log_one,B1,Nat.floor_one,𝔪,sub_self,zero_sub,
  RCLike.ofReal_real_eq_id,id_eq,mul_neg,zero_mul,neg_zero,integral_log,mul_zero,sub_zero,
  se]
  ring_nf
  congr
  ext
  ring
 ·simp only[se,𝓃 hx]
  fun_prop(disch:=grind)
theorem lx {x:Á} (hx:1<=x):
  ∑n∈Ioc 0 ⌊x⌋₊,log n<=x*log x:=by
 calc
 _<=∑n∈Ioc 0 ⌊x⌋₊,log x:=by
  refine H fun n hn↦ ?_
  simp only[mem_Ioc]at hn
  exact Í (by exact_mod_cast hn.1) (𝔡 (by linarith)|>.mp hn.2)
 _=⌊x⌋₊*log x:=by simp
 _<=_:=by
  gcongr
  ·exact â hx
  ·exact 𝒷 (by linarith)
lemma kA {a b:Á} (ha:1<=a) (hab:a<=b):
  ∫t in a..b,log t<=log b*(b-a):=by
 apply le_of_abs_le
 have:∀t∈Set.uIoc a b,‖log t‖ <=log b:=by
  intro t ht
  rw[Set.uIoc_of_le hab,qM]at ht
  rw[norm_of_nonneg<| â (by linarith)]
  gcongr<;>linarith
 grw [←Q,om this,
  abs_of_nonneg (by linarith)]
theorem lv {x:Á} (hx:1<=x):
  ∑n∈Ioc 0 ⌊x⌋₊,log n≥x*log x-2*x:=by
 have a1:1<=⌊x⌋₊:=by simpa
 calc
 _=∑n∈Icc 1 ⌊x⌋₊,log n:=by rfl
 _=∑n∈Ico (1+1) (⌊x⌋₊+1),log n:=by
  rw[←oY a1]
  simp
  rfl
 _=∑n∈Ico 1 ⌊x⌋₊,log ((n+1:ℕ)):=by
  rw[←𝔹]
 _≥∫t in 1..⌊x⌋₊,log t:=by
  convert qC a1 ?_|>.ge
  ·norm_cast
  ·exact rv (strictMonoOn_log.mono fun y hy↦(by simp_all;linarith))
 _=(∫t in 1..x,log t)-∫t in⌊x⌋₊..x,log t:=by
  nth_rw 3 [qD]
  rw[sub_neg_eq_add,oy]<;>exact o4
 _≥(∫t in 1..x,log t)-log x:=by
  gcongr
  grw [kA (by simpa) (𝒷 (by linarith))]
  nth_rw 2 [←mul_one (log x)]
  gcongr
  ·exact â hx
  ·linarith[𝓀 x]
 _≥x*log x-x-log x:=by simp
 _≥_:=by linarith[log_le_self (by linarith:0<=x)]
theorem mr (x:Á):
  ∑n∈Ioc 0 ⌊x⌋₊,log n=log (Nat.floor x).factorial:=by
  rw[←prod_Ico_id_eq_factorial,←log_prod,prod_natCast]
  ·congr
  intro x hx
  simp at hx⊢;grind
theorem dv {x:Á}:
  ∑n∈Ioc 0 ⌊x⌋₊,log n=∑d∈Ioc 0 ⌊x⌋₊,Λ d*⌊x/d⌋₊:=by
 have:∀n:ℕ,log n=(Λ*t) n:=by simp[ů]
 simp_rw[this,sum_Ioc_mul_zeta_eq_sum,←Nat.floor_div_natCast]
noncomputable abbrev aZ (x:Á):Á:=∑d∈Ioc 0 ⌊x⌋₊,(Λ d)/d-log x
theorem mv (x:Á):∑d∈Ioc 0 ⌊x⌋₊,(Λ d)/d=log x+aZ x:=by
  grind
theorem aZ.ge {x:Á} (hx:1<=x):
  aZ x≥-2:=by
 unfold aZ
 suffices x*∑d∈Ioc 0 ⌊x⌋₊,Λ d/d≥x*(log x-2) by
  linarith[le_of_mul_le_mul_left this (by linarith)]
 calc
 _=∑d∈Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
  rw[𝓁]
  ring_nf
 _≥∑d∈Ioc 0 ⌊x⌋₊,Λ d*⌊x/d⌋₊:=by
  gcongr
  exact 𝒷<| div_nonneg (by linarith) (by positivity)
 _≥x*log x-2*x:=
  dv▸lv hx
 _=_:=by ring
theorem aZ.le {x:Á} (hx:1<=x):
  aZ x<=log 4+4:=by
 unfold aZ
 suffices x*∑d∈Ioc 0 ⌊x⌋₊,Λ d/d<=x*(log x+log 4+4) by
  linarith[le_of_mul_le_mul_left this (by linarith)]
 calc
 _=∑d∈Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
  rw[𝓁]
  ring_nf
 _<=∑d∈Ioc 0 ⌊x⌋₊,Λ d*(⌊x/d⌋₊+1):=by
  gcongr
  exact 𝓀 _|>.le
 _=(∑d∈Ioc 0 ⌊x⌋₊,log d)+∑d∈Ioc 0 ⌊x⌋₊,Λ d:=by
  simp_rw[mul_add,mul_one]
  rw[𝔸,dv]
 _<=x*log x+(log 4+4)*x:=by
  gcongr
  ·exact lx hx
  ·exact qn (by linarith)
 _=_:=by ring
theorem dw {x:Á} (hx:1<=x):
  |∑d∈Ioc 0 ⌊x⌋₊,(Λ d)/d-log x| <=log 4+4:=by
 grind [aZ.le hx,aZ.ge hx,â]
theorem aZ.bounded':∃c>0,∀x≥1,|aZ x| <=c:=by
 exact⟨log 4+4,(by positivity),fun x hx↦dw hx⟩
end eF
end
section
open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set
noncomputable section
namespace bD
def bC (f:Á->Y) (z:Y):Y:=∫u:Á,f u*𝔰 (𝓼*z*(u:Y))
def l (T:Á):Á:=𝒜 (T/(2*k))
def c3 (T:Á):Á:=l T+2*𝒜 2-1
def D0 (T:Á):Á:=𝒥 T
def mu (τ:Á):Á:=
 (1/(2*k))*(𝔱 (1/4+𝓼*τ/2)).re
  -𝒜 k/(2*k)
def mq (X:Á) (τ:Á):Á:=
 let s:Y:=1/2+𝓼*τ
 1/(2*k*(1/4+τ^2))+(1/k)*(((X:Y)^s-1)/s).re
def PX (X:Á) (τ:Á):Á:=
 -(1/k)*∑n∈𝓌 0 ⌊X⌋₊,(Λ n)/𝒥 n*𝕡 (τ*𝒜 n)
def eO (X:Á) (τ:Á):Á:=mu τ+mq X τ+PX X τ
def eI (ρ:Y):Y:=(ρ-1/2)/𝓼
def reflect (ρ:Y):Y:=1-(qO Y) ρ
structure aY where
 carrier:Set Y
 mult:Y->ℕ
 one_le_mult:∀ρ∈carrier,1<= mult ρ
 strip:∀ρ∈carrier,0<=ρ.re/\ρ.re<=1
 reflect_mem:∀ρ∈carrier,reflect ρ∈carrier
 mult_reflect:∀ρ∈carrier,mult (reflect ρ)=mult ρ
 finite_window:∀a1 a2:Á,(carrier∩{ρ | a1<ρ.im/\ρ.im<=a2}).Finite
namespace aY
variable (Z:aY)
def eL (a1 a2:Á):Set Y:=Z.carrier∩{ρ | a1<ρ.im/\ρ.im<=a2}
def N (a1 a2:Á):ℕ:=∑ᶠ ρ∈Z.eL a1 a2,Z.mult ρ
def eD (f g:Á->Y) (ρ:Y):Y:=
 (Z.mult ρ:Y)*bC f (eI ρ)*(qO Y) (bC g ((qO Y) (eI ρ)))
def W (f g:Á->Y):Y:=∑' ρ:Z.carrier,Z.eD f g ρ
end aY
structure kW (ϱ:Á->Á):Prop where
 contDiff:ContDiff Á 3 ϱ
 monotone:Monotone ϱ
 eq_zero:∀x≤0,ϱ x=0
 eq_one:∀x≥1,ϱ x=1
structure Params where
 ϱ:Á->Á
 lam:Á
 w:Á
structure Params.Valid (P:Params):Prop where
 taper:kW P.ϱ
 lam_pos:0<P.lam
 lam_le_one:P.lam<=1
 one_le_w:1<=P.w
namespace Params
variable (P:Params) (T:Á)
def L:Á:=P.lam*l T
def X:Á:=𝒝 (P.L T)
def d:ℕ:=⌊P.L T*T/(2*k)⌋₊
def phi (u:Á):Á:=P.ϱ ((P.L T/2-|u|)/P.w)
def a:Á:=(P.L T)⁻¹*∫u:Á,(P.phi T u)^2
def b:Á:=(P.L T)⁻¹*∫u:Á,(P.phi T u)^4
def lM (v:Á->Á) (y:Á):Á:=∫u:Á,v u*v (u+y)
def g (y:Á):Á:=lM (fun u=>(P.phi T u)^2) y
def mo:Á:=
 4*(⨆x:Á,|deriv P.ϱ x|)+4*∫x:Á,|deriv (deriv P.ϱ) x|
def psi (r:Á):Á:=if r=0 then P.L T else min (P.L T) (min (2/|r|) (P.mo/(P.w*r^2)))
end Params
namespace aY
def lX (Z:aY) (T:Á):Set Y:=Z.eL (T-D0 T) (2*T+D0 T)
def m5 (Z:aY) (T:Á):Set Y:=Z.lX T∩{ρ | ρ.re≠1/2}
def p (Z:aY) (T:Á):ℕ:=(Z.m5 T).ncard/2
end aY
end bD
end
end
section
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set
noncomputable section
namespace bD
def jD (Z:aY):Prop:=
 ∀(L:Á),0<L->∀(f g:Á->Y),ContDiff Á 2 f-> ContDiff Á 2 g->
  tsupport f⊆Icc (-(L/2)) (L/2)->tsupport g⊆Icc (-(L/2)) (L/2)->
  Summable (fun ρ:Z.carrier=>Z.eD f g ρ)/\
  ň (fun τ:Á=>bC f τ*conj (bC g τ)*(eO (𝒝 L) τ:Y))/\
  Z.W f g=∫τ:Á,bC f τ*conj (bC g τ)*(eO (𝒝 L) τ:Y)
structure k5 (Z:aY):Prop where
 main:∃C a2:Á,∀T:Á,a2<=T->
  |(Z.N T (2*T):Á)-T/(2*k)*c3 T| <=C*𝒜 T
 local_count:∃a1:Á,1<=a1/\∀t:Á,(Z.N t (t+1):Á)<=a1*𝒜 (|t| +3)
structure ko:Prop where
 cheb1a:∃C:Á,∀x:Á,2<=x->∑n∈𝓌 0 ⌊x⌋₊,Λ n<=C*x
 cheb1b:∃x₀:Á,∀x:Á,x₀<=x->
  ∑n∈𝓌 0 ⌊x⌋₊,Λ n/𝒥 n<=3*𝒥 x
 cheb1c:∃C:Á,∀x:Á,2<=x->
  ∑n∈𝓌 0 ⌊x⌋₊,Λ n/(𝒥 n*𝒜 n)<=C*𝒥 x/𝒜 x
 cheb1d:∃C:Á,∀x:Á,2<=x->∑n∈𝓌 0 ⌊x⌋₊,Λ n^2<=C*x*𝒜 x
 cheb2a:∃C:Á,∀x:Á,2<=x->
  |∑n∈𝓌 0 ⌊x⌋₊,Λ n^2/n-𝒜 x^2/2| <=C*𝒜 x
 cheb2b:∃C:Á,∀x:Á,2<=x->
  |∑n∈𝓌 0 ⌊x⌋₊,Λ n^2/n*(𝒜 x-𝒜 n)-𝒜 x^3/6|
   <=C*𝒜 x^2
def lA (C:Á):Prop:=
 ∀(ι:Type) [Fintype ι] [DecidableEq ι] (a1 δ:ι->Á) (x z:ι->Y),
  ob a1->(∀r,0<δ r)->(∀r s,r≠s->δ r<=|a1 r-a1 s|)->
  ‖∑r,∑s,if r=s then(0:Y)else x r*conj (z s)/((a1 r-a1 s:Á):Y)‖
   <=C*𝒥 (∑r,‖x r‖ ^2/δ r)*𝒥 (∑r,‖z r‖ ^2/δ r)
structure lh:Prop where
 even:∀τ:Á,mu (-τ)=mu τ
 smooth:ContDiff Á ∞ mu
 monotoneOn:MonotoneOn mu (Ici 0)
 mu_zero_le:∀τ:Á,mu 0<= mu τ
 neg_one_lt_mu_zero:-1< mu 0
 stirling:∃C:Á,∀τ:Á,1<=|τ| ->
  |mu τ-(1/(2*k))*𝒜 (|τ| /(2*k))| <=C/τ^2
 deriv_bound:∃C:Á,∀τ:Á,1<=|τ| ->|deriv mu τ| <=C/|τ|
 int_mu:∃C a1:Á,∀T:Á,a1<=T->
  |(∫τ in T..(2*T),mu τ)-T*c3 T/(2*k)| <=C/T
 int_mu_sq:∃C a1:Á,∀T:Á,a1<=T->
  |(∫τ in T..(2*T),mu τ^2)-T*c3 T^2/(4*k^2)|
   <=C*(T*c3 T^2/(4*k^2))/l T^2
structure mA (Z:aY):Prop where
 EF:jD Z
 RvM:k5 Z
 cheb:ko
 MV:∃C:Á,0<C/\lA C
 Gamma:lh
end bD
end
end
section
namespace bD
namespace eN
open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime
section Cheb1b
open MeasureTheory intervalIntegral
end Cheb1b
section Cheb2
open MeasureTheory
theorem l4 {x:Á} (hx:1<=x):
  |(∑n∈Ioc 0 ⌊x⌋₊,Λ n/n)-𝒜 x| <=𝒜 4+4:=
 eF.dw hx
end Cheb2
end eN
end bD
end
section
open Real Finset Filter Asymptotics MeasureTheory Set
open ArithmeticFunction hiding log
noncomputable section
namespace ek.eg
def c (n:ℕ):Á:=if n.Prime then 𝒜 n/n else 0
def e (n:ℕ):Á:=𝒭 n-if n.Prime then 𝒜 n else 0
def S (t:Á):Á:=∑k∈𝒦 0 ⌊t⌋₊,c k
lemma mi (t:Á):∑k∈𝒦 0 ⌊t⌋₊,e k=Ĝ t-Ć t:=by
 rw[rq,q9,𝒾,←𝔁]
 rfl
lemma S_eq (t:Á):S t=∑p∈𝒦 0 ⌊t⌋₊ with p.Prime,𝒜 p/p:=by
 rw[S,𝒾];rfl
lemma jZ:∃C,0<=C/\∀t,0<=t->
  0<=Ĝ t-Ć t/\Ĝ t-Ć t<=C*√t:=by
 obtain⟨C,hC⟩:=pR
 refine⟨max C 0,le_max_right _ _,fun t ht=>⟨by linarith[rK t], ?_⟩⟩
 exact(hC t).trans (Â (le_max_left _ _) (𝓢 _))
lemma k8:∃D,∀x:Á,2<=x->
  |(∑k∈𝒦 0 ⌊x⌋₊,𝒭 k/k)-S x| <=D:=by
 obtain⟨C,b4,hC⟩:=jZ
 refine⟨3*C,fun x hx=> ?_⟩
 have a2:0<x:=by linarith
 have b1:=sum_mul_eq_sub_integral_mul₁ e (f:=fun t:Á=>t⁻¹)
  (by simp[e]) (by simp[e]) x
  (fun t ht=>differentiableAt_inv (by linarith[ht.1]))
  (by
   refine ĵ fun t ht=> ?_
   have a1:t≠0:=by linarith[ht.1]
   refine Ċ ?_
   have:deriv (fun t:Á=>t⁻¹)=fun t=>-(t^2)⁻¹:=funext fun _=>deriv_inv
   rw[this]
   exact(((continuous_pow 2:Continuous fun s:Á=>s^2).continuousAt).inv₀
    (pow_ne_zero 2 a1)).neg)
 have b3:∑k∈𝒦 0 ⌊x⌋₊,((k:Á)⁻¹)*e k
   =(∑k∈𝒦 0 ⌊x⌋₊,𝒭 k/k)-S x:=by
  rw[S,←𝔁]
  refine 𝓷 rfl fun k _=> ?_
  simp only[e,c]
  split_ifs<;>ring
 rw[b3]at b1
 simp only[mi]at b1
 rw[b1]
 have hb:=hC x a2.le
 have h1:|x⁻¹*(Ĝ x-Ć x)| <=C:=by
  rw[abs_of_nonneg (mul_nonneg (inv_nonneg.mpr a2.le) hb.1),inv_mul_le_iff₀ a2]
  have hs:√x<=x:=by
   rw[𝔐 (by linarith)];nlinarith
  nlinarith[hb.2,À hs b4]
 have hint:Š (fun t:Á=>C*t^(-(3:Á)/2)) (qe 2 x):=by
  have:=(Ľ (μ:=volume) (r:=-(3:Á)/2) (a:=2) (b:=x)
   (qo (by rw[𝓃 hx];intro h;linarith[h.1]))).const_mul C
  exact(intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp this
 have h2:‖∫t in qe 2 x,deriv (fun t:Á=>t⁻¹) t
   *(Ĝ t-Ć t)‖ <=∫t in qe 2 x,C*t^(-(3:Á)/2):=by
  refine norm_integral_le_of_norm_le hint ?_
  refine(oQ measurableSet_Ioc).mpr (Eventually.of_forall fun t ht=> ?_)
  have a1:0<t:=by linarith[ht.1]
  have b2:=hC t a1.le
  rw[deriv_inv,𝒰,abs_mul,abs_neg,abs_of_pos (by positivity),
   abs_of_nonneg b2.1]
  calc(t^2)⁻¹*(Ĝ t-Ć t)<=(t^2)⁻¹*(C*√t):=
       À b2.2 (by positivity)
   _=C*t^(-(3:Á)/2):=by
     rw[𝓶,show-(3:Á)/2=1/2-2 by norm_num,𝕓 a1,𝕒]
     field_simp
 have h3:∫t in qe 2 x,C*t^(-(3:Á)/2)<=2*C:=by
  rw[←Ĉ hx,Ŏ,
   integral_rpow (qo ⟨by norm_num,by rw[𝓃 hx];intro h;linarith[h.1]⟩)]
  have d1:0<=x^(-(3:Á)/2+1):=𝓂 a2.le _
  have d0:(2:Á)^(-(3:Á)/2+1)<=1:=𝕗 (by norm_num) (by norm_num)
  have e:(x^(-(3:Á)/2+1)-2^(-(3:Á)/2+1))/(-(3:Á)/2+1)
    =2*(2^(-(3:Á)/2+1)-x^(-(3:Á)/2+1)):=by ring
  rw[e]
  nlinarith
 rw[𝒰]at h2
 have:=abs_sub (x⁻¹*(Ĝ x-Ć x))
  (∫t in qe 2 x,deriv (fun t:Á=>t⁻¹) t*(Ĝ t-Ć t))
 linarith
theorem kx:∃K,0<=K/\∀x:Á,2<=x->|S x-𝒜 x| <=K:=by
 obtain⟨D,hD⟩:=k8
 refine⟨𝒜 4+4+|D|,by positivity,fun x hx=> ?_⟩
 have h1:=bD.eN.l4 (x:=x) (by linarith)
 have a1:∑k∈𝒦 0 ⌊x⌋₊,𝒭 k/k
   =∑n∈𝓌 0 ⌊x⌋₊,𝒭 n/n:=by
  rw[←𝕆 (𝓎 _)];simp
 have h2:=hD x hx
 rw[a1]at h2
 have:=abs_sub_le (S x) (∑n∈𝓌 0 ⌊x⌋₊,𝒭 n/n)
  (𝒜 x)
 rw[abs_sub_comm]at h2
 linarith[le_abs_self D]
lemma kV:Measurable S:=by
 have:S=(fun n:ℕ=>∑k∈𝒦 0 n,c k)∘(fun t:Á=>⌊t⌋₊):=rfl
 rw[this]
 exact measurable_from_nat.comp pl
lemma bY {t:Á} (ht:1<t):
  HasDerivAt (fun t=>-(𝒜 t)⁻¹) (t⁻¹/𝒜 t^2) t:=by
 have hl:=(𝒩 ht).ne'
 have:=((𝓫 (by linarith)).inv hl).neg
 exact this.congr_deriv (by ring)
lemma dQ:sn (fun t=>-(𝒜 t)⁻¹) ł (nhds 0):=by
 simpa using(tendsto_log_atTop.inv_tendsto_atTop).neg
lemma dY {x:Á} (hx:1<x):
  Š (fun t=>t⁻¹/𝒜 t^2) (Ioi x):=
 integrableOn_Ioi_deriv_of_nonneg ((bY hx).continuousAt.continuousWithinAt)
  (fun t ht=>bY (hx.trans ht))
  (fun t ht=>by have:0<t:=(by linarith[show x<t from ht]);positivity)
  dQ
lemma kP {x:Á} (hx:1<x):
  ∫t in Ioi x,t⁻¹/𝒜 t^2=(𝒜 x)⁻¹:=by
 rw[integral_Ioi_of_hasDerivAt_of_nonneg
  ((bY hx).continuousAt.continuousWithinAt)
  (fun t ht=>bY (hx.trans ht))
  (fun t ht=>by have:0<t:=(by linarith[show x<t from ht]);positivity)
  dQ]
 ring
def h (t:Á):Á:=t⁻¹*(S t-𝒜 t)/𝒜 t^2
lemma l0:Measurable h:=
 (measurable_inv.mul (kV.sub 𝔉)).div (𝔉.pow_const 2)
lemma eb {K:Á} (hK:∀x:Á,2<=x->|S x-𝒜 x| <=K) {x:Á} (hx:2<=x):
  Š h (Ioi x):=by
 refine Integrable.mono' ((dY (by linarith)).const_mul K)
  l0.aestronglyMeasurable ?_
 refine(oQ measurableSet_Ioi).mpr (Eventually.of_forall fun t ht=> ?_)
 have a1:2<=t:=by linarith[show x<t from ht]
 have hl:0<𝒜 t:=𝒩 (by linarith)
 rw[h,𝒰,abs_div,abs_mul,abs_of_pos (inv_pos.mpr (by linarith)),
  abs_of_pos (by positivity:0<𝒜 t^2),mul_div_assoc',mul_comm K]
 rw[mul_div_assoc,mul_div_assoc]
 exact À
  (È (hK t a1) (by positivity)) (inv_nonneg.mpr (by linarith))
theorem jf:∃B K:Á,0<=K/\∀x:Á,2<=x->
  |(∑p∈𝒦 0 ⌊x⌋₊ with p.Prime,(1/p:Á))-𝒜 (𝒜 x)-B|
   <=K/𝒜 x:=by
 obtain⟨K,ey,hK⟩:=kx
 set I:=∫t in Ioi 2,h t with hI
 refine⟨1-𝒜 (𝒜 2)+I,2*K,by positivity,fun x hx=> ?_⟩
 have a2:1<x:=by linarith
 have b2:0<𝒜 x:=𝒩 a2
 have a1:=sum_mul_eq_sub_integral_mul₁ c (f:=fun t:Á=>(𝒜 t)⁻¹)
  (by simp[c]) (by simp[c]) x
  (fun z hz=>by
   have ew:1<z:=by linarith[hz.1]
   exact((𝓫 (by linarith)).inv (𝒩 ew).ne').differentiableAt)
  (by
   refine ĵ fun z ⟨hz,_⟩↦rr ?_
    (fun _ _↦Ź) Ź
   have:z≠0:=by linarith
   have:𝒜 z^2≠0:=by
    refine pow_ne_zero 2<| 𝓳 ?_ ?_<;>linarith
   exact Ċ<| by fun_prop)
 have b4:∑k∈𝒦 0 ⌊x⌋₊,(𝒜 k)⁻¹*c k
   =∑p∈𝒦 0 ⌊x⌋₊ with p.Prime,(1/p:Á):=by
  rw[𝒾]
  refine 𝓷 rfl fun k _=> ?_
  simp only[c]
  split_ifs with hk
  ·have:𝒜 k≠0:=𝓳 (by exact_mod_cast hk.pos)
    (by exact_mod_cast hk.ne_one)
   field_simp
  ·simp
 rw[b4]at a1
 simp only[Ź,
  show∀t:Á,∑k∈𝒦 0 ⌊t⌋₊,c k=S t from fun _=>rfl]at a1
 rw[a1]
 have b3:∀t∈Ioc (2:Á) x,-t⁻¹/𝒜 t^2*S t=-(t⁻¹/𝒜 t+h t):=by
  intro t ht
  have hl:𝒜 t≠0:=(𝒩 (by linarith[ht.1])).ne'
  simp only[h];field_simp;ring
 have hA:Š (fun t:Á=>t⁻¹/𝒜 t) (Ioc 2 x):=by
  refine(ĵ fun t ht=> ?_).mono_set Ioc_subset_Icc_self
  have:t≠0:=by linarith[ht.1]
  have:𝒜 t≠0:=(𝒩 (by linarith[ht.1])).ne'
  exact Ċ (by fun_prop)
 have b1:=eb hK (le_refl 2)
 have d0:=eb hK hx
 have hJ:∫t in Ioc 2 x,-t⁻¹/𝒜 t^2*S t
   =-((∫t in Ioc 2 x,t⁻¹/𝒜 t)+∫t in Ioc 2 x,h t):=by
  rw[Ŀ measurableSet_Ioc b3,integral_neg,
   integral_add hA (b1.mono_set Ioc_subset_Ioi_self)]
 have d1:∫t in Ioc 2 x,t⁻¹/𝒜 t=𝒜 (𝒜 x)-𝒜 (𝒜 2):=by
  rw[←Ĉ hx]
  refine oF (f:=fun t=>𝒜 (𝒜 t))
   (fun t ht=> ?_) ?_
  ·have e3:1<t:=by
    rw[𝓃 hx]at ht;linarith[ht.1]
   have hl:=(𝒩 e3).ne'
   exact((𝓫 (by linarith)).log hl).congr_deriv (by field_simp)
  ·refine Ţ fun t ht=> ?_
   rw[𝓃 hx]at ht
   have:t≠0:=by linarith[ht.1]
   have:𝒜 t≠0:=(𝒩 (by linarith[ht.1])).ne'
   exact Ċ (by fun_prop)
 have hU:∫t in Ioi 2,h t=(∫t in Ioc 2 x,h t)+∫t in Ioi x,h t:=by
  rw[←Ioc_union_Ioi_eq_Ioi hx,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
   (b1.mono_set Ioc_subset_Ioi_self) d0]
 have hT:|∫t in Ioi x,h t| <=K*(𝒜 x)⁻¹:=by
  have hb:‖∫t in Ioi x,h t‖ <=∫t in Ioi x,K*(t⁻¹/𝒜 t^2):=by
   refine norm_integral_le_of_norm_le ((dY a2).const_mul K) ?_
   refine(oQ measurableSet_Ioi).mpr (Eventually.of_forall fun t ht=> ?_)
   have e4:2<=t:=by linarith[show x<t from ht]
   have hl:0<𝒜 t:=𝒩 (by linarith)
   rw[h,𝒰,abs_div,abs_mul,abs_of_pos (inv_pos.mpr (by linarith)),
    abs_of_pos (by positivity:0<𝒜 t^2),mul_div_assoc]
   calc t⁻¹*(|S t-𝒜 t| /𝒜 t^2)<=t⁻¹*(K/𝒜 t^2):=
         À (È (hK t e4) (by positivity))
           (inv_nonneg.mpr (by linarith))
    _=K*(t⁻¹/𝒜 t^2):=by ring
  rw[integral_const_mul,kP a2,𝒰]at hb
  exact hb
 have hR:|(𝒜 x)⁻¹*(S x-𝒜 x)| <=K*(𝒜 x)⁻¹:=by
  rw[abs_mul,abs_of_pos (inv_pos.mpr b2),mul_comm]
  exact Â (hK x hx) (inv_nonneg.mpr b2.le)
 have d2:(𝒜 x)⁻¹*S x=1+(𝒜 x)⁻¹*(S x-𝒜 x):=by
  field_simp;ring
 rw[hJ,d1,d2,div_eq_mul_inv]
 have key:1+(𝒜 x)⁻¹*(S x-𝒜 x)
   - -((𝒜 (𝒜 x)-𝒜 (𝒜 2))+∫t in Ioc 2 x,h t)
   -𝒜 (𝒜 x)-(1-𝒜 (𝒜 2)+I)
   =(𝒜 x)⁻¹*(S x-𝒜 x)-∫t in Ioi x,h t:=by
  rw[hI,hU];ring
 rw[key]
 have:=abs_sub ((𝒜 x)⁻¹*(S x-𝒜 x)) (∫t in Ioi x,h t)
 linarith
end ek.eg
end
end
open scoped Classical
open Finset
namespace eJ
section SelbergPart
open Real Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
theorem kU (s:BoundingSieve) {Z:ℕ} (hZ:1<=Z):
  s.siftedSum<=
   s.totalMass/(∑l∈(divisors s.prodPrimes).filter (· <=Z),s.selbergTerms l)+
   ∑d1∈(divisors s.prodPrimes).filter (· <=Z),∑d2∈(divisors s.prodPrimes).filter (· <=Z),
    |s.rem (d1.lcm d2)| :=by
 classical
 let P:=s.prodPrimes
 have d0:P≠0:=s.prodPrimes_ne_zero
 let D:=(divisors P).filter (· <=Z)
 let a1:Á:=∑l∈D,s.selbergTerms l
 have hK:1∈D:=mem_filter.mpr ⟨Nat.one_mem_divisors.mpr d0,hZ⟩
 have f4:0<a1:=by
  have h1:0<s.selbergTerms 1:=s.selbergTerms_pos (one_dvd P)
  have hle:s.selbergTerms 1<=a1:=𝔾 (fun l hl=>(s.selbergTerms_pos (𝒞 (mem_filter.mp hl).1)).le) hK
  linarith
 let y:ℕ->Á:=fun l=>if l∈D then s.selbergTerms l/a1 else 0
 let w:ℕ->Á:=fun d=>
  if d∈D then((μ d:Á)/s.nu d)*∑l∈D.filter (d∣ ·),y l else 0
 have nh:w 1=1:=by
  dsimp only[w]
  rw[if_pos hK,𝔙,Int.cast_one,s.nu_mult.map_one,div_one,one_mul]
  have mH:D.filter (1∣ ·)=D:=by ext l;simp
  rw[mH]
  have hsum:∑l∈D,y l=∑l∈D,s.selbergTerms l/a1:=
   Ã rfl fun l hl=>if_pos hl
  rw[hsum,←𝓻,div_self f4.ne']
 have mG:∀l∈divisors P,
   (∑d∈divisors P,if l∣d then s.nu d*w d else 0)=(μ l:Á)*y l:=by
  intro l hl
  have hh:l∣P:=𝒞 hl
  have h0:Squarefree l:=s.squarefree_of_dvd_prodPrimes hh
  have hr:0<l:=𝓆 h0.ne_zero
  have h1:(∑d∈divisors P,if l∣d then s.nu d*w d else 0)=
    ∑d∈D.filter (l∣ ·),s.nu d*w d:=by
   rw[←𝒾]
   symm
   refine 𝔋
    (fun d hd=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩) ?_
   intro d hd ih
   have hO:d∉D:=fun ey=>ih (mem_filter.mpr ⟨ey,(mem_filter.mp hd).2⟩)
   dsimp only[w];rw[if_neg hO,mul_zero]
  rw[h1]
  have h2:∑d∈D.filter (l∣ ·),s.nu d*w d=
    ∑d∈D.filter (l∣ ·),(μ d:Á)*∑m∈D.filter (d∣ ·),y m:=by
   refine Ã rfl fun d hd=> ?_
   have ey:d∈D:=(mem_filter.mp hd).1
   have b3:d∣P:=𝒞 (mem_filter.mp ey).1
   dsimp only[w];rw[if_pos ey]
   have nf:s.nu d≠0:=s.nu_ne_zero b3
   field_simp[nf]
  rw[h2]
  have mQ:(∑d∈D.filter (l∣ ·),(μ d:Á)*∑m∈D.filter (d∣ ·),y m)=
    ∑m∈D.filter (l∣ ·),y m*∑d∈m.divisors.filter (l∣ ·),(μ d:Á):=by
   calc∑d∈D.filter (l∣ ·),(μ d:Á)*∑m∈D.filter (d∣ ·),y m
     =∑d∈D.filter (l∣ ·),∑m∈D.filter (l∣ ·),if d∣m then(μ d:Á)*y m else 0:=by
        refine Ã rfl fun d hd=> ?_
        have f1:l∣d:=(mem_filter.mp hd).2
        rw[𝓁,←𝒾]
        refine Ã ?_ fun _ _=>rfl
        ext m;simp only[Ä]
        exact⟨fun⟨e3,a2⟩=>⟨⟨e3,f1.trans a2⟩,a2⟩,fun⟨⟨e3,_⟩,a2⟩=>⟨e3,a2⟩⟩
    _=∑m∈D.filter (l∣ ·),∑d∈D.filter (l∣ ·),if d∣m then(μ d:Á)*y m else 0:=𝓹
    _=∑m∈D.filter (l∣ ·),y m*∑d∈m.divisors.filter (l∣ ·),(μ d:Á):=by
      refine Ã rfl fun m hm=> ?_
      have e3:m∈D:=(mem_filter.mp hm).1
      have e4:m∣P:=𝒞 (mem_filter.mp e3).1
      have nd:m<=Z:=(mem_filter.mp e3).2
      have h4:m≠0:=ne_zero_of_dvd_ne_zero d0 e4
      rw[←𝒾,𝓁]
      have n4:(D.filter (l∣ ·)).filter (· ∣m)=m.divisors.filter (l∣ ·):=by
        ext d;simp only[Ä,𝒨,D]
        constructor
        ·rintro⟨⟨⟨_,_⟩,f1⟩,a2⟩;exact⟨⟨a2,h4⟩,f1⟩
        ·rintro⟨⟨a2,_⟩,f1⟩
         exact⟨⟨⟨⟨a2.trans e4,d0⟩,(𝓮 (𝓆 h4) a2).trans nd⟩,f1⟩,a2⟩
      rw[n4]
      exact Ã rfl fun _ _=>mul_comm _ _
  rw[mQ]
  have ka:∀m∈D.filter (l∣ ·),
    ∑d∈m.divisors.filter (l∣ ·),(μ d:Á)=if m=l then(μ l:Á)else 0:=by
   intro m hm
   have e3:m∈D:=(mem_filter.mp hm).1
   have nc:l∣m:=(mem_filter.mp hm).2
   have e4:m∣P:=𝒞 (mem_filter.mp e3).1
   have hF:Squarefree m:=s.squarefree_of_dvd_prodPrimes e4
   have h4:m≠0:=hF.ne_zero
   let k:=m/l
   have f3:l*k=m:=𝒱 nc
   have b2:𝒬 l k:=(𝓇.mp (f3.symm▸hF)).1
   have hu:∑d∈m.divisors.filter (l∣ ·),(μ d:Á)=∑t∈k.divisors,(μ (l*t):Á):=by
    refine 𝔖 (fun d _=>d/l) ?_ ?_ ?_ ?_
    ·intro d hd
     obtain⟨a2,f1⟩:=mem_filter.mp hd
     have mT:=(𝒨.mp a2).1
     have hB:d/l∣k:=(mul_dvd_mul_iff_left hr.ne').mp (by rw[𝒱 f1,f3];exact mT)
     exact 𝒨.mpr ⟨hB,by intro n7;rw[n7,mul_zero]at f3;exact h4 f3.symm⟩
    ·intro d1 h5 d2 h6 heq
     have h1:=𝒱 (mem_filter.mp h5).2
     have h2:=𝒱 (mem_filter.mp h6).2
     rw[←h1,←h2,heq]
    ·intro t ht
     have hB:=(𝒨.mp ht).1
     refine⟨l*t,mem_filter.mpr ⟨𝒨.mpr ⟨by rw[←f3];exact mul_dvd_mul_left l hB,h4⟩,dvd_mul_right l t⟩,𝒹 t hr⟩
    ·intro d hd;rw[𝒱 (mem_filter.mp hd).2]
   rw[hu]
   have hU:∀t∈k.divisors,(μ (l*t):Á)=(μ l:Á)*(μ t:Á):=by
    intro t ht
    have hS:𝒬 l t:=b2.coprime_dvd_right (𝒨.mp ht).1
    have:=𝔚.map_mul_of_coprime hS
    exact_mod_cast this
   rw[Ã rfl hU,←𝓁]
   have n2:∑t∈k.divisors,(μ t:Á)=if k=1 then 1 else 0:=by
    have h:((μ:ArithmeticFunction ℤ)*(ζ:ArithmeticFunction ℤ)) k=(1:ArithmeticFunction ℤ) k:=
     congrArg (fun F=>F k) 𝓖
    rw[𝓘]at h
    have hR:∑t∈k.divisors,(μ t:Á)=(((1:ArithmeticFunction ℤ) k:ℤ):Á):=by exact_mod_cast h
    rw[hR]
    by_cases b4:k=1
    ·rw[b4];simp
    ·simp[b4,𝓡 b4]
   rw[n2]
   have hH:m=l↔k=1:=by
    constructor
    ·intro ew;subst ew;exact Nat.div_self hr
    ·intro b4;rw[←f3,b4,mul_one]
   by_cases ew:m=l
   ·have b4:k=1:=hH.mp ew
    simp[ew,b4]
   ·have b4:k≠1:=fun h=>ew (hH.mpr h)
    simp[ew,b4]
  rw[Ã rfl (fun m hm=>by rw[ka m hm])]
  by_cases b1:l∈D
  ·have kb:l∈D.filter (l∣ ·):=mem_filter.mpr ⟨b1,dvd_rfl⟩
   rw[𝔶 l]
   ·simp;ring
   ·intro m _ ew;simp[ew]
   ·intro hnot;exact False.elim (hnot kb)
  ·have hzero:∀m∈D.filter (l∣ ·),y m*(if m=l then(μ l:Á)else 0)=0:=by
    intro m hm
    have n1:m≠l:=fun h=>b1 (h▸(mem_filter.mp hm).1)
    simp[n1]
   rw[𝔆 hzero]
   dsimp only[y];rw[if_neg b1,mul_zero]
 have mL:s.mainSum (ŏ w)=1/a1:=by
  rw[s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
  have n3:∑l∈divisors P,(s.selbergTerms l)⁻¹*
     (∑d∈divisors P,if l∣d then s.nu d*w d else 0)^2=
    ∑l∈divisors P,(s.selbergTerms l)⁻¹*((μ l:Á)*y l)^2:=
   Ã rfl fun l hl=>by rw[mG l hl]
  rw[n3]
  have mz:∀l∈divisors P,((μ l:Á)*y l)^2=(y l)^2:=by
   intro l hl
   have ng:Squarefree l:=s.squarefree_of_dvd_prodPrimes (𝒞 hl)
   rw[mul_pow,𝓐 ng]
   have:(((-1:ℤ)^cardFactors l:ℤ):Á)^2=1:=by
    push_cast;rw[←pow_mul,mul_comm,pow_mul];norm_num
   rw[this,one_mul]
  rw[Ã rfl fun l hl=>by rw[mz l hl]]
  have i3:D⊆divisors P:=ð _ _
  have mF:∑l∈divisors P,(s.selbergTerms l)⁻¹*(y l)^2=
    ∑l∈D,s.selbergTerms l/a1^2:=by
   rw[←𝔋 i3 (fun l _ b1=>by dsimp only[y];rw[if_neg b1];simp)]
   refine Ã rfl fun l b1=> ?_
   dsimp only[y];rw[if_pos b1]
   have n6:s.selbergTerms l≠0:=(s.selbergTerms_pos (𝒞 (mem_filter.mp b1).1)).ne'
   field_simp[n6,f4.ne']
  rw[mF,←𝓻]
  change a1/a1^2=1/a1
  field_simp[f4.ne']
 have hC:∀d,|w d| <=1:=by
  intro d
  dsimp only[w]
  split_ifs with ey
  ·have b3:d∣P:=𝒞 (mem_filter.mp ey).1
   have nq:d<=Z:=(mem_filter.mp ey).2
   have hE:Squarefree d:=s.squarefree_of_dvd_prodPrimes b3
   have f5:0<d:=𝓆 hE.ne_zero
   have hV:0<s.nu d:=s.nu_pos_of_dvd_prodPrimes b3
   have hT:|(μ d:Á)| =1:=by
    rw[𝓐 hE];push_cast;simp
   have i1:0<=∑l∈D.filter (d∣ ·),y l:=Ô fun l hl=>by
    dsimp only[y];rw[if_pos (mem_filter.mp hl).1]
    exact div_nonneg (s.selbergTerms_pos (𝒞 (mem_filter.mp (mem_filter.mp hl).1).1)).le f4.le
   rw[abs_mul,abs_div,hT,abs_of_pos hV,abs_of_nonneg i1]
   have hY:∑l∈D.filter (d∣ ·),y l=
     (s.selbergTerms d/a1)*∑m∈((divisors P).filter (fun m=>𝒬 m d/\m<=Z/d)),s.selbergTerms m:=by
    have h1:∑l∈D.filter (d∣ ·),y l=
      (∑l∈D.filter (d∣ ·),s.selbergTerms l)/a1:=by
     rw[𝓻];refine Ã rfl fun l hl=>by dsimp only[y];rw[if_pos (mem_filter.mp hl).1]
    rw[h1]
    have hu:∑l∈D.filter (d∣ ·),s.selbergTerms l=
      s.selbergTerms d*∑m∈(divisors P).filter (fun m=>𝒬 m d/\m<=Z/d),s.selbergTerms m:=by
     rw[𝓁]
     refine 𝔖 (fun l _=>l/d) ?_ ?_ ?_ ?_
     ·intro l hl
      obtain⟨b1,h8⟩:=mem_filter.mp hl
      obtain⟨mZ,nb⟩:=mem_filter.mp b1
      have hh:l∣P:=𝒞 mZ
      have h0:Squarefree l:=s.squarefree_of_dvd_prodPrimes hh
      have hmul:d*(l/d)=l:=𝒱 h8
      have b2:𝒬 d (l/d):=(𝓇.mp (hmul.symm▸h0)).1
      refine mem_filter.mpr ⟨𝒨.mpr ⟨(Nat.div_dvd_of_dvd h8).trans hh,d0⟩,b2.symm, ?_⟩
      exact(𝔄 f5).mpr (by rw[mul_comm,hmul];exact nb)
     ·intro l1 n9 l2 na heq
      have h1:=𝒱 (mem_filter.mp n9).2
      have h2:=𝒱 (mem_filter.mp na).2
      rw[←h1,←h2,heq]
     ·intro m hm
      obtain⟨hv,b2,hz⟩:=mem_filter.mp hm
      have e4:m∣P:=𝒞 hv
      have mU:d*m∣P:=b2.symm.mul_dvd_of_dvd_of_dvd b3 e4
      have mV:d*m<=Z:=by
        have:=(𝔄 f5).mp hz;linarith
      exact⟨d*m,mem_filter.mpr ⟨mem_filter.mpr ⟨𝒨.mpr ⟨mU,d0⟩,mV⟩,dvd_mul_right d m⟩,𝒹 m f5⟩
     ·intro l hl
      obtain⟨b1,h8⟩:=mem_filter.mp hl
      have h0:Squarefree l:=s.squarefree_of_dvd_prodPrimes (𝒞 (mem_filter.mp b1).1)
      have hmul:d*(l/d)=l:=𝒱 h8
      have b2:𝒬 d (l/d):=(𝓇.mp (hmul.symm▸h0)).1
      conv_lhs=>rw[←hmul]
      exact s.selbergTerms_isMultiplicative.map_mul_of_coprime b2
    rw[hu];ring
   rw[hY]
   have k2:s.selbergTerms d/s.nu d=∑k∈d.divisors,s.selbergTerms k:=by
    have h:=(s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv b3).symm
    rw[div_eq_mul_inv,h,←𝒾,Nat.divisors_filter_dvd_of_dvd d0 b3]
   have hN:(∑k∈d.divisors,s.selbergTerms k)*
     (∑m∈(divisors P).filter (fun m=>𝒬 m d/\m<=Z/d),s.selbergTerms m)<=a1:=by
    let f2:=(divisors P).filter (fun m=>𝒬 m d/\m<=Z/d)
    rw[𝓺]
    have mN:(∑k∈d.divisors,s.selbergTerms k*∑m∈f2,s.selbergTerms m)=
      ∑x∈d.divisors×ˢ f2,s.selbergTerms (x.1*x.2):=by
     rw[𝔅]
     refine Ã rfl fun k hk=> ?_
     rw[𝓁]
     refine Ã rfl fun m hm=> ?_
     have h3:k∣d:=𝒞 hk
     have b2:𝒬 k m:=((mem_filter.mp hm).2.1.symm).coprime_dvd_left h3
     exact(s.selbergTerms_isMultiplicative.map_mul_of_coprime b2).symm
    rw[mN]
    have hinj:𝔞 (fun x:ℕ×ℕ=>x.1*x.2) ((d.divisors×ˢ f2:Ç (ℕ×ℕ)):Set (ℕ×ℕ)):=by
     intro x hx y hy heq
     obtain⟨nj,nk⟩:=mem_product.mp (𝔗.mp hx)
     obtain⟨nm,nn⟩:=mem_product.mp (𝔗.mp hy)
     have hJ:x.1∣d:=𝒞 nj
     have mW:y.1∣d:=𝒞 nm
     have mR:𝒬 x.2 d:=(mem_filter.mp nk).2.1
     have mS:𝒬 y.2 d:=(mem_filter.mp nn).2.1
     have mI:q0 (x.1*x.2) d=x.1:=by
      rw[𝓩 x.1 mR,𝔢 hJ]
     have mJ:q0 (y.1*y.2) d=y.1:=by
      rw[𝓩 y.1 mS,𝔢 mW]
     dsimp only at heq
     have hM:x.1=y.1:=by rw[←mI,heq,mJ]
     have i2:0<x.1:=č hJ f5
     have ni:x.2=y.2:=𝓿 i2 (by rw[←hM]at heq;exact heq)
     exact rW hM ni
    have mM:(d.divisors×ˢ f2).image (fun x=>x.1*x.2)⊆D:=by
     intro n hn
     obtain⟨⟨k,m⟩,n8,rfl⟩:=mem_image.mp hn
     obtain⟨hk,hm⟩:=mem_product.mp n8
     have h3:k∣d:=𝒞 hk
     obtain⟨hv,b2,hz⟩:=mem_filter.mp hm
     have e4:m∣P:=𝒞 hv
     have mX:k*m∣P:=((b2.symm).coprime_dvd_left h3).mul_dvd_of_dvd_of_dvd (h3.trans b3) e4
     have mK:k<=d:=𝓮 f5 h3
     have mY:k*m<=Z:=by
      calc k*m<=d*m:=o6 m mK
        _<=d*(Z/d):=𝓭 d hz
        _<=Z:=Nat.mul_div_le Z d
     exact mem_filter.mpr ⟨𝒨.mpr ⟨mX,d0⟩,mY⟩
    calc∑x∈d.divisors×ˢ f2,s.selbergTerms (x.1*x.2)
      =∑n∈(d.divisors×ˢ f2).image (fun x=>x.1*x.2),s.selbergTerms n:=
         (𝔳 (f:=s.selbergTerms) hinj).symm
     _<=∑n∈D,s.selbergTerms n:=v mM
        fun n hn _=>(s.selbergTerms_pos (𝒞 (mem_filter.mp hn).1)).le
   have hQ:1/s.nu d*(s.selbergTerms d/a1*
      ∑m∈(divisors P).filter (fun m=>𝒬 m d/\m<=Z/d),s.selbergTerms m)=
     (s.selbergTerms d/s.nu d*
      ∑m∈(divisors P).filter (fun m=>𝒬 m d/\m<=Z/d),s.selbergTerms m)/a1:=by ring
   rw[hQ,k2,div_le_one f4]
   exact hN
  ·simp
 have np:s.errSum (ŏ w)<=∑d1∈D,∑d2∈D,|s.rem (d1.lcm d2)| :=by
  rw[errSum]
  have mE:∀d∈divisors P,
    |ŏ w d| *|s.rem d| <=
     ∑d1∈D,∑d2∈D,if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0:=by
   intro d hd
   rw[ŏ]
   have n5:|∑d1∈d.divisors,∑d2∈d.divisors,if d=d1.lcm d2 then w d1*w d2 else 0| <=
     ∑d1∈d.divisors,∑d2∈d.divisors,|if d=d1.lcm d2 then w d1*w d2 else 0| :=
    (ŉ _ _).trans (H fun _ _=>ŉ _ _)
   have hmul:=Â n5 (abs_nonneg (s.rem d))
   refine hmul.trans ?_
   rw[𝓺]
   have hX:(∑d1∈d.divisors,(∑d2∈d.divisors,|if d=d1.lcm d2 then w d1*w d2 else 0|)*|s.rem d|)=
     ∑d1∈d.divisors,∑d2∈d.divisors,if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0:=by
    refine Ã rfl fun d1 _=> ?_
    rw[𝓺]
    refine Ã rfl fun d2 _=> ?_
    split_ifs with heq
    ·rw[heq,abs_mul]
    ·simp
   rw[hX]
   have b3:d∣P:=𝒞 hd
   have mP:∀d1∈d.divisors,
     (∑d2∈d.divisors,if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0)<=
     ∑d2∈D,if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0:=by
    intro d1 _
    have h1:(∑d2∈d.divisors,if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0)=
      ∑d2∈d.divisors.filter (· ∈D),if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0:=by
     symm;refine 𝓽 fun d2 _ hA=> ?_
     by_contra hnot;exact hA (by dsimp only[w];rw[if_neg hnot];simp)
    rw[h1]
    exact v (fun x hx=>(mem_filter.mp hx).2) fun _ _ _=>by split_ifs<;>positivity
   calc(∑d1∈d.divisors,∑d2∈d.divisors,(if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0))
     <=∑d1∈d.divisors,∑d2∈D,(if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0):=
        H mP
    _=∑d1∈d.divisors.filter (· ∈D),∑d2∈D,(if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0):=by
      symm;refine 𝓽 fun d1 _ hA=> ?_
      by_contra hnot
      exact hA (𝔆 fun d2 _=>by dsimp only[w];rw[if_neg hnot];simp)
    _<=∑d1∈D,∑d2∈D,(if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0):=
      v (fun x hx=>(mem_filter.mp hx).2) fun _ _ _=>
        Ô fun _ _=>by split_ifs<;>positivity
  calc∑d∈divisors P,|ŏ w d| *|s.rem d|
    <=∑d∈divisors P,∑d1∈D,∑d2∈D,if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0:=
       H mE
   _=∑d1∈D,∑d2∈D,∑d∈divisors P,if d=d1.lcm d2 then|w d1| *|w d2| *|s.rem (d1.lcm d2)| else 0:=by
     rw[𝓹]
     refine Ã rfl fun d1 _=>𝓹
   _=∑d1∈D,∑d2∈D,|w d1| *|w d2| *|s.rem (d1.lcm d2)| :=by
     refine Ã rfl fun d1 h5=>Ã rfl fun d2 h6=> ?_
     have n0:d1.lcm d2∈divisors P:=𝒨.mpr
      ⟨𝔮 (𝒞 (mem_filter.mp h5).1) (𝒞 (mem_filter.mp h6).1),d0⟩
     rw[𝔲 (divisors P) (d1.lcm d2) _ n0]
   _<=∑d1∈D,∑d2∈D,|s.rem (d1.lcm d2)| :=by
     refine H fun d1 h5=>H fun d2 h6=> ?_
     have h1:|w d1| *|w d2| <=1:=by
      calc|w d1| *|w d2| <=1*1:=mul_le_mul (hC d1) (hC d2) (abs_nonneg _) zero_le_one
        _=1:=one_mul 1
     calc|w d1| *|w d2| *|s.rem (d1.lcm d2)|
        <=1*|s.rem (d1.lcm d2)| :=Â h1 (abs_nonneg _)
      _=|s.rem (d1.lcm d2)| :=one_mul _
 have mO:=s.siftedSum_le_mainSum_errSum_of_upperMoebius (ŏ w) (upperMoebius_lambdaSquared w nh)
 rw[mL,mul_one_div]at mO
 linarith
end SelbergPart
theorem kR (n:ℕ):𝔜 n=n.primeFactors.card:=by
 rw[𝔛,←List.card_toFinset,Nat.toFinset_factors]
theorem lU (s:BoundingSieve) (Z:ℕ):
  ∑d1∈(𝒢 s.prodPrimes).filter (· <=Z),∑d2∈(𝒢 s.prodPrimes).filter (· <=Z),
    |s.rem (d1.lcm d2)| <=
   ∑d∈(𝒢 s.prodPrimes).filter (· <=Z*Z),(3:Á)^d.primeFactors.card*|s.rem d| :=by
 set D:=(𝒢 s.prodPrimes).filter (· <=Z)
 have e4:s.prodPrimes≠0:=s.prodPrimes_squarefree.ne_zero
 have b3:∑d1∈D,∑d2∈D,|s.rem (d1.lcm d2)| =∑x∈D×ˢ D,|s.rem (x.1.lcm x.2)| :=by
  rw[𝔅]
 rw[b3]
 have b2:∀x∈D×ˢ D,(fun x:ℕ×ℕ=>x.1.lcm x.2) x∈
   (𝒢 s.prodPrimes).filter (· <=Z*Z):=by
  intro x hx
  obtain⟨h1,h2⟩:=mem_product.mp hx
  obtain⟨b1,b4⟩:=mem_filter.mp h1
  obtain⟨d0,e3⟩:=mem_filter.mp h2
  refine mem_filter.mpr ⟨𝒨.mpr ⟨𝔮 (𝒞 b1)
   (𝒞 d0),e4⟩, ?_⟩
  calc x.1.lcm x.2<=x.1*x.2:=by
        rw[←Nat.gcd_mul_lcm x.1 x.2]
        have ey:0<x.1.gcd x.2:=Nat.gcd_pos_of_pos_left _
         (𝓄 b1)
        nlinarith[𝓎 (x.1.lcm x.2)]
   _<=Z*Z:=𝔤 b4 e3
 rw[←𝔵 b2]
 refine H fun d hd=> ?_
 have ew:d∣s.prodPrimes:=𝒞 (mem_filter.mp hd).1
 have a1:Squarefree d:=s.prodPrimes_squarefree.squarefree_of_dvd ew
 have heq:∑x∈(D×ˢ D).filter (fun x=>x.1.lcm x.2=d),|s.rem (x.1.lcm x.2)| =
   ((D×ˢ D).filter (fun x=>x.1.lcm x.2=d)).card*|s.rem d| :=by
  rw[𝓷 rfl (g:=fun _=>|s.rem d|),ê,nsmul_eq_mul]
  intro x hx;rw[(mem_filter.mp hx).2]
 rw[heq]
 gcongr
 have hc:=Nat.card_pair_lcm_eq a1
 rw[kR]at hc
 have:((D×ˢ D).filter (fun x=>x.1.lcm x.2=d)).card<=3^d.primeFactors.card:=by
  rw[←hc]
  apply card_le_card
  intro x hx
  obtain⟨f1,a2⟩:=mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩,a2⟩
  ·exact 𝒨.mpr ⟨a2▸Nat.dvd_lcm_left _ _,a1.ne_zero⟩
  ·exact 𝒨.mpr ⟨a2▸Nat.dvd_lcm_right _ _,a1.ne_zero⟩
 exact_mod_cast this
theorem bz (Q:Ç ℕ) (hQ:∀q∈Q,q.Prime):Squarefree (∏q∈Q,q):=by
 apply 𝔺
 ·intro p hp q hq hpq
  show IsRelPrime p q
  rw[←Nat.coprime_iff_isRelPrime]
  exact(œ (hQ p hp) (hQ q hq)).mpr hpq
 ·intro q hq;exact(hQ q hq).squarefree
theorem b0 {Q:Ç ℕ} (hQ:∀q∈Q,q.Prime) {p:ℕ} (hp:p.Prime)
  (h:p∣∏q∈Q,q):p∈Q:=by
 have a1:∏q∈Q,q≠0:=prod_ne_zero_iff.mpr fun q hq=>(hQ q hq).ne_zero
 rw[←𝓨 hQ]
 exact(Nat.mem_primeFactors_of_ne_zero a1).mpr ⟨hp,h⟩
noncomputable def m3 (N:ℕ) (a:ℕ->Á) (ha:∀n,0<=a n) (X:Á) (h:ℕ->Á)
  (Q:Ç ℕ) (hQ:∀q∈Q,q.Prime/\0<h q/\h q<1):BoundingSieve where
 support:=Icc 1 N
 prodPrimes:=∏q∈Q,q
 prodPrimes_squarefree:=bz Q (fun q hq=>(hQ q hq).1)
 weights:=a
 weights_nonneg:=ha
 totalMass:=X
 nu:=𝓙 h
 nu_mult:=𝓅 h
 nu_pos_of_prime:=fun p hp a1=>by
  rw[𝒪 hp.ne_zero,hp.primeFactors,prod_singleton]
  exact(hQ p (b0 (fun q hq=>(hQ q hq).1) hp a1)).2.1
 nu_lt_one_of_prime:=fun p hp a1=>by
  rw[𝒪 hp.ne_zero,hp.primeFactors,prod_singleton]
  exact(hQ p (b0 (fun q hq=>(hQ q hq).1) hp a1)).2.2
noncomputable def eK (ε:Á) (hε:ε≠0):ArithmeticFunction Á:=
 ⟨fun n=>(n:Á)^ε,by simp[𝕌 hε]⟩
theorem cE (ε:Á) (hε:ε≠0) (n:ℕ):eK ε hε n=(n:Á)^ε:=rfl
theorem ld (ε:Á) (hε:ε≠0):(eK ε hε).IsMultiplicative:=by
 refine⟨by simp[cE],fun{m n} _=> ?_⟩
 simp only[cE,ż]
 exact 𝕚 (𝓔 _) (𝓔 _)
theorem dV (s:BoundingSieve) {q:ℕ} (hq:q.Prime):
  s.selbergTerms q=s.nu q*(1-s.nu q)⁻¹:=by
 rw[qg,hq.primeFactors,prod_singleton]
theorem lV (s:BoundingSieve) (Z:ℕ) (Y ε:Á) (hY:0<Y) (f4:Y<=Z+1)
  (hε:0<ε):
  1-Y^(-ε)*∏q∈s.prodPrimes.primeFactors,(1+s.nu q*((q:Á)^ε-1))<=
   (∏q∈s.prodPrimes.primeFactors,(1-s.nu q))*
    ∑l∈(𝒢 s.prodPrimes).filter (· <=Z),s.selbergTerms l:=by
 set P:=s.prodPrimes with f1
 have b1:Squarefree P:=s.prodPrimes_squarefree
 have f3:P≠0:=b1.ne_zero
 set Qf:=P.primeFactors
 have a1:∀q∈Qf,q.Prime:=fun q hq=>𝒡 hq
 have b2:∀q∈Qf,q∣P:=fun q hq=>𝒯 hq
 have a2:∀q∈Qf,s.nu q<1:=fun q hq=>s.nu_lt_one_of_prime q (a1 q hq) (b2 q hq)
 have ew:∀q∈Qf,0<s.nu q:=fun q hq=>s.nu_pos_of_prime q (a1 q hq) (b2 q hq)
 have b3:∀l∈𝒢 P,0<= s.selbergTerms l:=fun l hl=>
  (s.selbergTerms_pos (𝒞 hl)).le
 have d2:∑l∈𝒢 P,s.selbergTerms l=∏q∈Qf,(1+s.selbergTerms q):=
  (s.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree b1).symm
 have b4:=s.selbergTerms_isMultiplicative.pmul (ld ε hε.ne')
 have d0:∑l∈𝒢 P,s.selbergTerms l*(l:Á)^ε=
   ∏q∈Qf,(1+s.selbergTerms q*(q:Á)^ε):=by
  have:=(b4.prodPrimeFactors_one_add_of_squarefree b1).symm
  simpa[𝔘,cE]using this
 have f2:∑l∈(𝒢 P).filter (fun l=>¬l<=Z),s.selbergTerms l<=
   Y^(-ε)*∑l∈𝒢 P,s.selbergTerms l*(l:Á)^ε:=by
  rw[𝓁]
  calc∑l∈(𝒢 P).filter (fun l=>¬l<=Z),s.selbergTerms l
    <=∑l∈(𝒢 P).filter (fun l=>¬l<=Z),Y^(-ε)*(s.selbergTerms l*(l:Á)^ε):=by
       refine H fun l hl=> ?_
       obtain⟨e3,f5⟩:=mem_filter.mp hl
       have e4:Y<=l:=by
        have:(Z:Á)+1<=l:=by exact_mod_cast(show Z+1<=l by omega)
        linarith
       have h1:1<=Y^(-ε)*(l:Á)^ε:=by
        rw[𝕕 hY.le,←div_eq_inv_mul,one_le_div (𝕔 hY ε)]
        exact 𝔒 hY.le e4 hε.le
       have:=b3 l e3
       nlinarith
   _<=∑l∈𝒢 P,Y^(-ε)*(s.selbergTerms l*(l:Á)^ε):=by
     refine v (ð _ _) fun l hl _=> ?_
     have:=b3 l hl
     positivity
 have ey:=𝔴 (𝒢 P) (· <=Z) (s.selbergTerms)
 have hV1:(∏q∈Qf,(1-s.nu q))*∏q∈Qf,(1+s.selbergTerms q)=1:=by
  rw[←Đ]
  refine Ŵ fun q hq=> ?_
  rw[dV s (a1 q hq)]
  have:1-s.nu q≠0:=by linarith[a2 q hq]
  field_simp
  ring
 have hV2:(∏q∈Qf,(1-s.nu q))*∏q∈Qf,(1+s.selbergTerms q*(q:Á)^ε)=
   ∏q∈Qf,(1+s.nu q*((q:Á)^ε-1)):=by
  rw[←Đ]
  refine đ rfl fun q hq=> ?_
  rw[dV s (a1 q hq)]
  have:1-s.nu q≠0:=by linarith[a2 q hq]
  field_simp
  ring
 have d1:0<=∏q∈Qf,(1-s.nu q):=ñ fun q hq=>by linarith[a2 q hq]
 have key:∑l∈(𝒢 P).filter (· <=Z),s.selbergTerms l≥
   ∏q∈Qf,(1+s.selbergTerms q)-Y^(-ε)*∏q∈Qf,(1+s.selbergTerms q*(q:Á)^ε):=by
  rw[←d2,←d0];linarith
 calc 1-Y^(-ε)*∏q∈Qf,(1+s.nu q*((q:Á)^ε-1))
   =(∏q∈Qf,(1-s.nu q))*(∏q∈Qf,(1+s.selbergTerms q)-
     Y^(-ε)*∏q∈Qf,(1+s.selbergTerms q*(q:Á)^ε)):=by
       rw[mul_sub,hV1,←hV2];ring
  _<=_:=À key d1
theorem lg (s:BoundingSieve) (Y ε:Á) (hY:1<=Y) (hε:0<ε)
  (hX:0<= s.totalMass)
  (hη:Y^(-ε)*∏q∈s.prodPrimes.primeFactors,(1+s.nu q*((q:Á)^ε-1))<1):
  s.siftedSum<= s.totalMass*(∏q∈s.prodPrimes.primeFactors,(1-s.nu q))/
    (1-Y^(-ε)*∏q∈s.prodPrimes.primeFactors,(1+s.nu q*((q:Á)^ε-1)))+
   ∑d∈(𝒢 s.prodPrimes).filter (· <=⌊Y⌋₊*⌊Y⌋₊),
    (3:Á)^d.primeFactors.card*|s.rem d| :=by
 set Z:=⌊Y⌋₊
 have hZ:1<=Z:=𝒶 (by exact_mod_cast hY)
 have b2:Y<=Z+1:=(𝓀 Y).le
 have h1:=kU s hZ
 have h2:=lU s Z
 have h3:=lV s Z Y ε (by linarith) b2 hε
 set η:=Y^(-ε)*∏q∈s.prodPrimes.primeFactors,(1+s.nu q*((q:Á)^ε-1))
 set V:=∏q∈s.prodPrimes.primeFactors,(1-s.nu q)
 set G:=∑l∈(𝒢 s.prodPrimes).filter (· <=Z),s.selbergTerms l
 have b1:0<V:=Ĭ fun q hq=>by
  have:=s.nu_lt_one_of_prime q (𝒡 hq) (𝒯 hq)
  linarith
 have a2:0<G:=by
  by_contra a1;replace a1:=not_lt.mp a1
  have:V*G<=0:=mul_nonpos_of_nonneg_of_nonpos b1.le a1
  linarith
 have b3:s.totalMass/G<= s.totalMass*V/(1-η):=by
  rw[div_le_div_iff₀ a2 (by linarith)]
  have:=À h3 hX
  nlinarith
 linarith
theorem ef (N:ℕ) (a:ℕ->Á) (ha:∀n,0<=a n) (X:Á) (hX:0<=X)
  (h:ℕ->Á) (Q:Ç ℕ) (hQ:∀q∈Q,q.Prime/\0<h q/\h q<1) (Y ε:Á)
  (hY:1<=Y) (hε:0<ε)
  (hη:Y^(-ε)*∏q∈Q,(1+h q*((q:Á)^ε-1))<1):
  ∑n∈(Icc 1 N).filter (fun n=>∀q∈Q,¬q∣n),a n<=
   X*(∏q∈Q,(1-h q))/(1-Y^(-ε)*∏q∈Q,(1+h q*((q:Á)^ε-1)))+
   ∑d∈(𝒢 (∏q∈Q,q)).filter (· <=⌊Y⌋₊*⌊Y⌋₊),
    (3:Á)^d.primeFactors.card*
     |(∑n∈(Icc 1 N).filter (d∣ ·),a n)-X*∏p∈d.primeFactors,h p| :=by
 set s:=m3 N a ha X h Q hQ with hs
 have a1:∀q∈Q,q.Prime:=fun q hq=>(hQ q hq).1
 have b3:s.prodPrimes.primeFactors=Q:=𝓨 a1
 have b4:∀d,d≠0->s.nu d=∏p∈d.primeFactors,h p:=fun d hd=>𝒪 hd
 have b2:∀q∈Q,s.nu q=h q:=fun q hq=>by
  rw[b4 q (a1 q hq).ne_zero,(a1 q hq).primeFactors,prod_singleton]
 have b1:∏q∈s.prodPrimes.primeFactors,(1+s.nu q*((q:Á)^ε-1))=
   ∏q∈Q,(1+h q*((q:Á)^ε-1)):=by
  rw[b3];exact đ rfl fun q hq=>by rw[b2 q hq]
 have d0:∏q∈s.prodPrimes.primeFactors,(1-s.nu q)=∏q∈Q,(1-h q):=by
  rw[b3];exact đ rfl fun q hq=>by rw[b2 q hq]
 have a2:=lg s Y ε hY hε hX (by rw[b1];exact hη)
 rw[b1,d0]at a2
 have d1:s.siftedSum=∑n∈(Icc 1 N).filter (fun n=>∀q∈Q,¬q∣n),a n:=by
  rw[rx,Ì]
  refine Ã rfl fun n _=> ?_
  have:𝒬 s.prodPrimes n↔∀q∈Q,¬q∣n:=by
   show 𝒬 (∏q∈Q,q) n↔_
   rw[𝔀]
   exact forall₂_congr fun q hq=>(a1 q hq).coprime_iff_not_dvd
  simp only[this];rfl
 rw[d1]at a2
 refine a2.trans (le_of_eq ?_)
 congr 1
 refine Ã rfl fun d hd=> ?_
 have d2:d≠0:=𝔩 (𝓄 (mem_filter.mp hd).1)
 rw[sm,rP,b4 d d2,←Ì]
 congr 3
 rw[mul_comm];rfl
noncomputable def M1 (h:ℕ->Á) (x:Á):Á:=
 ∑q∈(range ⌈x⌉₊).filter 𝒠,h q*𝒜 q
noncomputable def M2 (h:ℕ->Á) (x:Á):Á:=
 ∑q∈(range ⌈x⌉₊).filter 𝒠,h q*𝒜 q^2
theorem el {t:Á} (h0:0<=t) (h1:t<=1):𝒝 t<=1+t+3/4*t^2:=by
 have:=𝕠 h0 h1 (n:=2) (by norm_num)
 simp[𝔂,𝔨]at this
 linarith
theorem kY {t:Á} (h0:0<=t) (h2:t<=2):𝒝 t<=1+t+23/20*t^2:=by
 have h:=el (t:=t/2) (by linarith) (by linarith)
 have he:𝒝 t=𝒝 (t/2)*𝒝 (t/2):=by
  rw[←𝒻];ring_nf
 have a1:=𝒲 (t/2)
 rw[he]
 have hB:0<=1+t/2+3/4*(t/2)^2:=by positivity
 calc 𝒝 (t/2)*𝒝 (t/2)<=(1+t/2+3/4*(t/2)^2)*(1+t/2+3/4*(t/2)^2):=
       mul_le_mul h h a1.le hB
  _<=1+t+23/20*t^2:=by nlinarith[mul_nonneg h0 h0,mul_nonneg (mul_nonneg h0 h0) h0]
theorem es (Q:Ç ℕ) (h:ℕ->Á) (x ε c κ:Á)
  (hQ:Q⊆(range ⌈x⌉₊).filter 𝒠) (hh:∀p,p.Prime->0<=h p) (hε:0<ε)
  (hc:ε*𝒜 x<=c) (e4:0<=κ)
  (b4:∀t,0<=t->t<=c->𝒝 t<=1+t+κ*t^2):
  ∏q∈Q,(1+h q*((q:Á)^ε-1))<=𝒝 (ε*M1 h x+κ*ε^2*M2 h x):=by
 have a1:∀q∈(range ⌈x⌉₊).filter 𝒠,
   0<=h q*(ε*𝒜 q+κ*(ε*𝒜 q)^2)/\
   (q:Á)^ε-1<=ε*𝒜 q+κ*(ε*𝒜 q)^2/\0<=(q:Á)^ε-1:=by
  intro q hq
  obtain⟨d0,b1⟩:=mem_filter.mp hq
  have a2:(1:Á)<=q:=by exact_mod_cast b1.one_lt.le
  have b2:0<=𝒜 q:=𝒿 a2
  have d1:(q:Á)<x:=𝓊.mp (mem_range.mp d0)
  have b3:𝒜 q<=𝒜 x:=𝒤 (by linarith) d1.le
  have d2:0<=ε*𝒜 q:=mul_nonneg hε.le b2
  have e3:ε*𝒜 q<=c:=(À b3 hε.le).trans hc
  refine⟨mul_nonneg (hh q b1) (by positivity), ?_, ?_⟩
  ·rw[𝓒 (by linarith),mul_comm]
   have:=b4 _ d2 e3
   linarith
  ·have:=𝓑 a2 hε.le
   linarith
 calc∏q∈Q,(1+h q*((q:Á)^ε-1))
   <=∏q∈Q,𝒝 (h q*(ε*𝒜 q+κ*(ε*𝒜 q)^2)):=by
      refine prod_le_prod (fun q hq=> ?_) (fun q hq=> ?_)
      ·have:=a1 q (hQ hq)
       have:=hh q (mem_filter.mp (hQ hq)).2
       nlinarith
      ·have ht:=a1 q (hQ hq)
       have:=hh q (mem_filter.mp (hQ hq)).2
       calc 1+h q*((q:Á)^ε-1)<=1+h q*(ε*𝒜 q+κ*(ε*𝒜 q)^2):=by
             nlinarith
        _<=_:=by linarith[𝒸 (h q*(ε*𝒜 q+κ*(ε*𝒜 q)^2))]
  _=𝒝 (∑q∈Q,h q*(ε*𝒜 q+κ*(ε*𝒜 q)^2)):=(𝓣 _ _).symm
  _<=𝒝 (∑q∈(range ⌈x⌉₊).filter 𝒠,h q*(ε*𝒜 q+κ*(ε*𝒜 q)^2)):=by
    apply 𝒧.mpr
    exact v hQ fun q hq _=>(a1 q hq).1
  _=𝒝 (ε*M1 h x+κ*ε^2*M2 h x):=by
    congr 1
    rw[M1,M2,Z,Z,←Ê]
    refine Ã rfl fun q _=>by ring
theorem lB (f:Á->Á) (hf:∀a b,0<=a->a<=b->f a<=f b) (u:ℕ->Á)
  (hu:∀k,u (k+1)<=u k) (b1:∀k,0<=u k) (v:Á) (a1:0<=v) (hv:v<=u 0)
  (J:ℕ):
  f v<=f (u J)+∑k∈range J,(f (u k)-f (u (k+1)))*(if u (k+1)<v then 1 else 0):=by
 induction J with
 | zero=>simpa using hf v (u 0) a1 hv
 | succ J ih=>
  rw[Ń]
  by_cases hJ:u (J+1)<v
  ·rw[if_pos hJ];linarith
  ·rw[if_neg hJ]
   replace hJ:=not_lt.mp hJ
   have a2:∀k∈range J,0<=(f (u k)-f (u (k+1)))*(if u (k+1)<v then 1 else 0):=by
    intro k _
    have:=hf _ _ (b1 (k+1)) (hu k)
    split_ifs<;>nlinarith
   have:=Ô a2
   have:=hf v (u (J+1)) a1 hJ
   linarith
theorem lK (r:Á) (J:ℕ):
  (∑k∈range J,((k:Á)+1)*r^k)*(1-r)^2=1-(J+1)*r^J+J*r^(J+1):=by
 induction J with
 | zero=>simp
 | succ J ih=>rw[Ń,add_mul,ih];push_cast;ring
theorem en {r:Á} (h0:0<=r) (h1:r<1) (J:ℕ):
  ∑k∈range J,((k:Á)+1)*r^k<=1/(1-r)^2:=by
 have a2:=lK r J
 have a1:0<(1-r)^2:=by have:0<1-r:=by linarith
                       positivity
 rw[le_div_iff₀ a1,a2]
 have b1:0<=r^J:=pow_nonneg h0 J
 have:(J:Á)*r^(J+1)<=(J+1)*r^J:=by
  rw[pow_succ]
  have hJ:(0:Á)<=J:=𝓔 J
  have h2:(J:Á)*r^J*r<=J*r^J:=mul_le_of_le_one_right (mul_nonneg hJ b1) h1.le
  have h3:(J:Á)*(r^J*r)=J*r^J*r:=by ring
  rw[h3];linarith
 linarith
theorem lf {r:Á} (h0:0<=r) (h1:r<1) (J:ℕ):
  ∑k∈range J,r^k<=1/(1-r):=by
 have a1:(∑k∈range J,r^k)*(1-r)=1-r^J:=by
  induction J with
  | zero=>simp
  | succ J ih=>rw[Ń,add_mul,ih];ring
 rw[le_div_iff₀ (by linarith),a1]
 linarith[pow_nonneg h0 J]
def HS (h:ℕ->Á) (K z:Á):Prop:=
 ∀w y:Á,2<=w->w<=y->y<=z->
  ∑q∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),h q<=
   2*𝒜 (𝒜 y/𝒜 w)+K/𝒜 w
theorem ec (h:ℕ->Á) (K z x:Á) (hh:∀p,p.Prime->0<=h p) (hS:HS h K z)
  (h5:2<=x) (d1:x<=z) (f:Á->Á) (hf:∀a b,0<=a->a<=b->f a<=f b)
  (u:ℕ->Á) (hu:∀k,u (k+1)<=u k) (d0:∀k,0<=u k) (b4:u 0=𝒜 x) (J:ℕ)
  (h0:𝒜 2<=u J) (_hfJ0:0<=f (u J)) (hn:f (u J)<=1):
  ∑q∈(range ⌈x⌉₊).filter 𝒠,h q*f (𝒜 q)<=
   (2*𝒜 (𝒜 x/𝒜 2)+K/𝒜 2)+
   ∑k∈range J,(f (u k)-f (u (k+1)))*
    (2*𝒜 (𝒜 x/u (k+1))+K/u (k+1)):=by
 have b3:Antitone u:=antitone_nat_of_succ_le hu
 set Pr:=(range ⌈x⌉₊).filter 𝒠 with ew
 have b2:∀q∈Pr,0<=𝒜 q/\𝒜 q<=u 0:=by
  intro q hq
  obtain⟨b1,a1⟩:=mem_filter.mp hq
  have a2:(1:Á)<=q:=by exact_mod_cast a1.one_lt.le
  have f4:(q:Á)<x:=𝓊.mp (mem_range.mp b1)
  exact⟨𝒿 a2,b4▸𝒤 (by linarith) f4.le⟩
 set I:ℕ->ℕ->Á:=fun k q=>if u (k+1)<𝒜 q then 1 else 0 with hI
 set Δ:ℕ->Á:=fun k=>f (u k)-f (u (k+1))with h6
 have e3:∀k,0<=Δ k:=fun k=>by
  simp only[h6];linarith[hf _ _ (d0 (k+1)) (hu k)]
 have hl:∑q∈Pr,h q<=2*𝒜 (𝒜 x/𝒜 2)+K/𝒜 2:=by
  have:=hS 2 x le_rfl h5 d1
  have ey:(range ⌈x⌉₊).filter (fun p:ℕ=>p.Prime/\(2:Á)<=p)=Pr:=by
   rw[ew];refine rM fun q _=> ?_
   constructor
   ·exact fun h=>h.1
   ·intro hq;exact⟨hq,by exact_mod_cast hq.two_le⟩
  rw[ey]at this;exact this
 have h8:0<=∑q∈Pr,h q:=Ô fun q hq=>hh q (mem_filter.mp hq).2
 have e4:∀k∈range J,∑q∈Pr,h q*I k q<=
   2*𝒜 (𝒜 x/u (k+1))+K/u (k+1):=by
  intro k hk
  have f2:k+1<=J:=mem_range.mp hk
  have f5:𝒜 2<=u (k+1):=h0.trans (b3 f2)
  have h3:(2:Á)<=𝒝 (u (k+1)):=by
   calc(2:Á)=𝒝 (𝒜 2):=(𝓋 (by norm_num)).symm
    _<=_:=𝒧.mpr f5
  have h4:𝒝 (u (k+1))<=x:=by
   calc 𝒝 (u (k+1))<=𝒝 (u 0):=𝒧.mpr (b3 (𝓎 _))
    _=x:=by rw[b4,𝓋 (by linarith)]
  have:=hS (𝒝 (u (k+1))) x h3 h4 d1
  rw[𝓵]at this
  refine le_trans ?_ this
  simp only[hI,mul_ite,mul_one,mul_zero]
  rw[←Ì]
  refine v ?_ fun q hq _=>hh q (mem_filter.mp hq).2.1
  intro q hq
  obtain⟨a2,f3⟩:=mem_filter.mp hq
  obtain⟨b1,a1⟩:=mem_filter.mp a2
  refine mem_filter.mpr ⟨b1,a1, ?_⟩
  have d2:(0:Á)<q:=by exact_mod_cast a1.pos
  calc 𝒝 (u (k+1))<=𝒝 (𝒜 q):=𝒧.mpr f3.le
   _=q:=𝓋 d2
 calc∑q∈Pr,h q*f (𝒜 q)
   <=∑q∈Pr,(f (u J)*h q+∑k∈range J,Δ k*(h q*I k q)):=by
      refine H fun q hq=> ?_
      have hab:=lB f hf u hu d0 (𝒜 q) (b2 q hq).1 (b2 q hq).2 J
      have f1:=hh q (mem_filter.mp hq).2
      calc h q*f (𝒜 q)<=h q*(f (u J)+∑k∈range J,Δ k*I k q):=
            À hab f1
       _=_:=by
          rw[mul_add,Z];congr 1
          ·ring
          ·exact Ã rfl fun k _=>by ring
  _=f (u J)*∑q∈Pr,h q+∑k∈range J,Δ k*∑q∈Pr,h q*I k q:=by
    rw[Ê,←Z,î]
    congr 1
    exact Ã rfl fun k _=>by rw[Z]
  _<=_:=by
    apply add_le_add
    ·nlinarith
    ·exact H fun k hk=>À (e4 k hk) (e3 k)
theorem lQ (L:Á) (hL:𝒜 2<=L):
  ∃J:ℕ,𝒜 2<=L*(99/100:Á)^J/\L*(99/100:Á)^J<=1:=by
 have b4:𝒜 2<0.6931471808:=𝓰
 by_cases a2:L<=1
 ·exact⟨0,by simpa using hL,by simpa using a2⟩
 ·push Not at a2
  have hex:∃n:ℕ,L*(99/100:Á)^n<=1:=by
   obtain⟨n,hn⟩:=exists_pow_lt_of_lt_one (show(0:Á)<1/L by positivity)
    (show(99/100:Á)<1 by norm_num)
   refine⟨n, ?_⟩
   rw[lt_div_iff₀ (by linarith)]at hn
   linarith
  classical
  set J:=Nat.find hex with b3
  have a1:L*(99/100:Á)^J<=1:=Nat.find_spec hex
  have b2:J≠0:=by
   intro h0;rw[h0]at a1;simp at a1;linarith
  obtain⟨j,hj⟩:∃j,J=j+1:=Nat.exists_eq_succ_of_ne_zero b2
  have b1:¬(L*(99/100:Á)^j<=1):=Nat.find_min hex (by omega)
  push Not at b1
  refine⟨J, ?_,a1⟩
  rw[hj,pow_succ]
  nlinarith
theorem kQ (L:Á) (hL:0<L) (k:ℕ):
  𝒜 (L/(L*(99/100:Á)^k))=k*𝒜 (100/99):=by
 rw[←𝒺];congr 1
 field_simp
 rw[←mul_pow];norm_num
theorem m4 (h:ℕ->Á) (K z x:Á) (hh:∀p,p.Prime->0<=h p) (hS:HS h K z)
  (hK:0<=K) (b2:2<=x) (e4:x<=z):
  M1 h x<=200/99*𝒜 x+
    (2*𝒜 (𝒜 x/𝒜 2)+K/𝒜 2)+
    100/99*K*𝒜 (𝒜 x/𝒜 2)/\
  M2 h x<=20000/19701*𝒜 x^2+
    (2*𝒜 (𝒜 x/𝒜 2)+K/𝒜 2)+199/99*K*𝒜 x:=by
 set L:=𝒜 x with h0
 have b3:0<𝒜 2:=𝒩 (by norm_num)
 have d2:𝒜 2<=L:=𝒤 (by norm_num) b2
 have hL:0<L:=lt_of_lt_of_le b3 d2
 obtain⟨J,d1,f2⟩:=lQ L d2
 set ρ:Á:=99/100 with a1
 set ℓ:=𝒜 (100/99)with hℓ
 have hℓup:ℓ<=1/99:=by
  have:=𝒳 (show(0:Á)<100/99 by norm_num);linarith
 have hℓlo:1/100<=ℓ:=by
  have:=𝕙 (show(0:Á)<100/99 by norm_num)
  norm_num at this⊢;linarith
 set u:ℕ->Á:=fun k=>L*ρ^k with hu
 have e3:∀k,u (k+1)<=u k:=fun k=>by
  have hp:0<L*ρ^k:=by positivity
  have:L*ρ^(k+1)=(L*ρ^k)*ρ:=by ring
  simp only[hu];rw[this];exact mul_le_of_le_one_right hp.le (by norm_num[a1])
 have a2:∀k,0<u k:=fun k=>by simp only[hu];positivity
 have d0:u 0=L:=by simp[hu]
 have b4:∀k,𝒜 (L/u (k+1))=((k:Á)+1)*ℓ:=fun k=>by
  simp only[hu];rw[kQ L hL];push_cast;ring
 have f5:(J:Á)<=100*𝒜 (L/𝒜 2):=by
  have h1:(100/99:Á)^J<=L/𝒜 2:=by
   rw[le_div_iff₀ b3]
   have:(100/99:Á)^J*(99/100)^J=1:=by rw[←mul_pow];norm_num
   nlinarith[pow_pos (show(0:Á)<100/99 by norm_num) J]
  have h2:=𝒤 (by positivity) h1
  rw[𝒺]at h2
  nlinarith
 have f1:=en (r:=ρ) (by norm_num) (by norm_num) J
 have ew:=en (r:=ρ^2) (by positivity) (by norm_num) J
 have ey:=lf (r:=ρ) (by norm_num) (by norm_num) J
 constructor
 ·have hg:=ec h K z x hh hS b2 e4 id (fun a b _ hab=>hab) u e3
   (fun k=>(a2 k).le) d0 J d1 (a2 J).le f2
  have b1:∀k∈range J,(id (u k)-id (u (k+1)))*
    (2*𝒜 (L/u (k+1))+K/u (k+1))=
    (2*ℓ*L/100)*(((k:Á)+1)*ρ^k)+K/99:=by
   intro k _
   rw[b4 k]
   simp only[id,hu,pow_succ,a1]
   have:(0:Á)<(99/100)^k:=by positivity
   field_simp
   ring
  rw[Ã rfl b1,Ê,←Z,ê,os,nsmul_eq_mul]at hg
  have f3:M1 h x=∑q∈(range ⌈x⌉₊).filter 𝒠,h q*id (𝒜 q):=rfl
  rw[f3]
  refine hg.trans ?_
  have e1:2*ℓ*L/100*∑k∈range J,((k:Á)+1)*ρ^k<=200/99*L:=by
   calc 2*ℓ*L/100*∑k∈range J,((k:Á)+1)*ρ^k
     <=2*ℓ*L/100*(1/(1-ρ)^2):=by
         apply À f1;positivity
    _=200*ℓ*L:=by rw[a1];norm_num;ring
    _<=200/99*L:=by nlinarith
  have e2:(J:Á)*(K/99)<=100/99*K*𝒜 (L/𝒜 2):=by
   nlinarith
  linarith
 ·have hg:=ec h K z x hh hS b2 e4 (fun a=>a^2)
   (fun a b ha hab=>pow_le_pow_left₀ ha hab 2) u e3
   (fun k=>(a2 k).le) d0 J d1 (by positivity) (by nlinarith[a2 J])
  have b1:∀k∈range J,(u k^2-u (k+1)^2)*
    (2*𝒜 (L/u (k+1))+K/u (k+1))=
    (2*ℓ*L^2*(199/10000))*(((k:Á)+1)*(ρ^2)^k)+
     K*L*(199/9900)*ρ^k:=by
   intro k _
   rw[b4 k]
   simp only[hu,a1]
   have hr:(0:Á)<(99/100)^k:=by positivity
   have e1:((99/100:Á)^2)^k=((99/100:Á)^k)^2:=by
    rw[←pow_mul,mul_comm,pow_mul]
   have e2:(99/100:Á)^(k+1)=(99/100:Á)^k*(99/100):=pow_succ _ _
   rw[e1,e2]
   generalize(99/100:Á)^k=r at hr⊢
   field_simp
   ring
  rw[Ã rfl b1,Ê,←Z,←Z]at hg
  have f4:M2 h x=∑q∈(range ⌈x⌉₊).filter 𝒠,h q*(𝒜 q)^2:=rfl
  rw[f4]
  refine hg.trans ?_
  have e1:2*ℓ*L^2*(199/10000)*∑k∈range J,((k:Á)+1)*(ρ^2)^k<=
    20000/19701*L^2:=by
   calc 2*ℓ*L^2*(199/10000)*∑k∈range J,((k:Á)+1)*(ρ^2)^k
     <=2*ℓ*L^2*(199/10000)*(1/(1-ρ^2)^2):=by
         apply À ew;positivity
    _=2*ℓ*L^2*(10000/199):=by rw[a1];norm_num;ring
    _<=20000/19701*L^2:=by nlinarith[sq_nonneg L]
  have e2:K*L*(199/9900)*∑k∈range J,ρ^k<=199/99*K*L:=by
   calc K*L*(199/9900)*∑k∈range J,ρ^k<=K*L*(199/9900)*(1/(1-ρ)):=by
         apply À ey;positivity
    _=199/99*K*L:=by rw[a1];norm_num;ring
  linarith
theorem cF (h:ℕ->Á) (K z x:Á) (hh:∀p,p.Prime->0<=h p) (hS:HS h K z)
  (hK:0<=K) (d2:2<=x) (e3:x<=z) (hL:(2000*(1+K))^2<=𝒜 x):
  M1 h x<=203/100*𝒜 x/\M2 h x<=103/100*𝒜 x^2:=by
 obtain⟨h1,h2⟩:=m4 h K z x hh hS hK d2 e3
 set L:=𝒜 x
 have h3:=𝔍
 have f2:=𝓰
 have a1:0<𝒜 2:=by linarith
 have a2:0<=L:=le_trans (sq_nonneg _) hL
 set s:=𝒥 L with ey
 have hs:s^2=L:=𝕑 a2
 have d0:2000*(1+K)<= s:=𝕟 hL
 have d1:1<= s:=by nlinarith
 have b4:1<=L:=by nlinarith
 have b3:𝒜 (L/𝒜 2)<=4*s:=by
  set y:=L/𝒜 2
  have b1:0<y:=by positivity
  have e4:y<=(2*s)^2:=by
   rw[div_le_iff₀ a1];nlinarith
  have h4:𝒥 y<=2*s:=by
   calc 𝒥 y<=𝒥 ((2*s)^2):=𝕐 e4
    _=2*s:=𝕎 (by linarith)
  have f3:𝒜 (𝒥 y)=𝒜 y/2:=𝓾 b1.le
  have:=𝒳 (𝕏.mpr b1)
  linarith
 have f4:K/𝒜 2<=2*K:=by
  rw[div_le_iff₀ a1];nlinarith
 have ew:0<=𝒜 (L/𝒜 2):=by
  apply 𝒿;rw[le_div_iff₀ a1];nlinarith
 have f5:K*𝒜 (L/𝒜 2)<=K*(4*s):=À b3 hK
 have P1:2000*(1+K)*s<= s*s:=Â d0 (by linarith)
 have P2:K<=K*s:=le_mul_of_one_le_right hK d1
 have h0:L=s*s:=by rw[←hs];ring
 have P4:s<=L:=by nlinarith
 have b2:2000*(1+K)<=L:=by nlinarith
 have P3:2000*(1+K)*L<=L*L:=Â b2 a2
 have P5:K<=K*L:=le_mul_of_one_le_right hK b4
 constructor
 ·have e:100/99*K*𝒜 (L/𝒜 2)=100/99*(K*𝒜 (L/𝒜 2)):=by ring
  rw[e]at h1
  have f1:K*s=K*s:=rfl
  nlinarith
 ·have e:199/99*K*L=199/99*(K*L):=by ring
  rw[e]at h2
  have e2:L^2=L*L:=by ring
  rw[e2]at h2⊢
  linarith
noncomputable def b7 (N:ℕ) (a:ℕ->Á) (m:ℕ):Á:=
 ∑n∈(Icc 1 N).filter (fun n=>∀p:ℕ,p.Prime->p∣n->m<=p),a n
noncomputable def bl (N:ℕ) (a:ℕ->Á) (p:ℕ):Á:=
 ∑n∈(Icc 1 N).filter (fun n=>p∣n/\∀q:ℕ,q.Prime->q∣n->p<=q),a n
noncomputable def Vp (h:ℕ->Á) (m:ℕ):Á:=∏p∈(range m).filter 𝒠,(1-h p)
theorem lr (N:ℕ) (a:ℕ->Á) (m:ℕ):
  b7 N a m=b7 N a (m+1)+(if m.Prime then bl N a m else 0):=by
 unfold b7 bl
 split_ifs with hm
 ·rw[←ì ((Icc 1 N).filter (fun n=>∀p:ℕ,p.Prime->p∣n->m<=p))
   (fun n=>m∣n),add_comm]
  congr 1
  ·congr 1;ext n;simp only[Ä]
   constructor
   ·rintro⟨⟨hn,hP⟩,a2⟩
    refine⟨hn,fun p hp a1=> ?_⟩
    have:=hP p hp a1
    rcases this.lt_or_eq with h | h
    ·omega
    ·subst h;exact absurd a1 a2
   ·rintro⟨hn,hP⟩
    refine⟨⟨hn,fun p hp a1=>by have:=hP p hp a1;omega⟩,fun a2=> ?_⟩
    have:=hP m hm a2;omega
  ·congr 1;ext n;simp only[Ä];tauto
 ·rw[add_zero]
  congr 1;ext n;simp only[Ä]
  constructor
  ·rintro⟨hn,hP⟩
   refine⟨hn,fun p hp a1=> ?_⟩
   have:=hP p hp a1
   rcases this.lt_or_eq with h | h
   ·omega
   ·subst h;exact absurd hp hm
  ·rintro⟨hn,hP⟩
   exact⟨hn,fun p hp a1=>by have:=hP p hp a1;omega⟩
theorem lO (N:ℕ) (a:ℕ->Á) (w m:ℕ) (a1:w<= m):
  b7 N a w=b7 N a m+∑p∈(Ico w m).filter 𝒠,bl N a p:=by
 induction m,a1 using 𝔟 with
 | base=>simp
 | succ m a1 ih=>
  rw[ih,lr N a m,𝓸 a1,pS]
  split_ifs with hm
  ·rw[p4 (by simp)];ring
  ·ring
theorem telescope (h:ℕ->Á) (w m:ℕ) (a1:w<= m):
  ∑p∈(Ico w m).filter 𝒠,h p*Vp h p=Vp h w-Vp h m:=by
 induction m,a1 using 𝔟 with
 | base=>simp
 | succ m a1 ih=>
  rw[𝓸 a1,pS]
  unfold Vp at*
  rw[range_add_one,pS]
  split_ifs with hm
  ·rw[p4 (by simp),ih,prod_insert (by simp)];ring
  ·rw[ih]
theorem jP (k:ℕ):
  ∑d∈k.divisors,(𝒣 d:Á)=if k=1 then 1 else 0:=by
 have h:((𝒣*𝓪:ArithmeticFunction ℤ)) k=
   (1:ArithmeticFunction ℤ) k:=by rw[𝓖]
 rw[𝓘]at h
 have hR:∑d∈k.divisors,(𝒣 d:Á)=
   (((1:ArithmeticFunction ℤ) k:ℤ):Á):=by exact_mod_cast h
 rw[hR]
 by_cases hk:k=1
 ·subst hk;simp
 ·simp[hk,𝓡 hk]
theorem lT (N:ℕ) (a:ℕ->Á) (w:ℕ):
  b7 N a w=∑d∈𝒢 (∏p∈(range w).filter 𝒠,p),
   (𝒣 d:Á)*∑n∈(Icc 1 N).filter (d∣ ·),a n:=by
 set P:=∏p∈(range w).filter 𝒠,p
 have a1:∀p∈(range w).filter 𝒠,p.Prime:=fun p hp=>(mem_filter.mp hp).2
 have b4:P≠0:=prod_ne_zero_iff.mpr fun p hp=>(a1 p hp).ne_zero
 have b2:∀n,(if(∀p:ℕ,p.Prime->p∣n->w<=p)then(1:Á)else 0)=
   ∑d∈(𝒢 P).filter (· ∣n),(𝒣 d:Á):=by
  intro n
  have b3:(𝒢 P).filter (· ∣n)=𝒢 (q0 P n):=by
   ext d;simp only[Ä,𝒨,Nat.dvd_gcd_iff]
   have:q0 P n≠0:=Nat.gcd_ne_zero_left b4
   tauto
  rw[b3,jP]
  have b1:(∀p:ℕ,p.Prime->p∣n->w<=p)↔q0 P n=1:=by
   rw[←𝒬,𝔀]
   constructor
   ·intro H p hp
    rw[(a1 p hp).coprime_iff_not_dvd]
    intro a2
    have:=H p (a1 p hp) a2
    have:=mem_range.mp (mem_filter.mp hp).1
    omega
   ·intro H p hp a2
    by_contra d1
    have d0:p∈(range w).filter 𝒠:=mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    exact((hp.coprime_iff_not_dvd).mp (H p d0)) a2
  simp only[b1]
 unfold b7
 rw[Ì]
 calc∑n∈Icc 1 N,(if∀p:ℕ,p.Prime->p∣n->w<=p then a n else 0)
   =∑n∈Icc 1 N,a n*∑d∈(𝒢 P).filter (· ∣n),(𝒣 d:Á):=by
      refine Ã rfl fun n _=> ?_
      rw[←b2 n];split_ifs<;>simp
  _=∑n∈Icc 1 N,∑d∈𝒢 P,if d∣n then(𝒣 d:Á)*a n else 0:=by
    refine Ã rfl fun n _=> ?_
    rw[Z,Ì]
    refine Ã rfl fun d _=> ?_
    split_ifs<;>ring
  _=_:=by
    rw[î]
    refine Ã rfl fun d _=> ?_
    rw[Z,Ì]
theorem kK (N:ℕ) (a:ℕ->Á) (X:Á) (h:ℕ->Á) (w:ℕ):
  X*Vp h w-∑d∈𝒢 (∏p∈(range w).filter 𝒠,p),
   |(∑n∈(Icc 1 N).filter (d∣ ·),a n)-X*∏p∈d.primeFactors,h p| <= b7 N a w:=by
 rw[lT]
 set P:=∏p∈(range w).filter 𝒠,p
 have a1:∀p∈(range w).filter 𝒠,p.Prime:=fun p hp=>(mem_filter.mp hp).2
 have b4:Squarefree P:=bz _ a1
 have a2:P.primeFactors=(range w).filter 𝒠:=𝓨 a1
 set f:=𝓙 h
 have hf:f.IsMultiplicative:=𝓅 h
 have h1:=hf.prodPrimeFactors_one_sub_of_squarefree f b4
 have b2:∀p∈P.primeFactors,f p=h p:=fun p hp=>by
  have hp:=𝒡 hp
  simp only[f];rw[𝒪 hp.ne_zero,hp.primeFactors,
   prod_singleton]
 have b1:∀d∈P.divisors,f d=∏p∈d.primeFactors,h p:=fun d hd=>by
  simp only[f];rw[𝒪 (𝔩 (𝓄 hd))]
 have hV:Vp h w=∑d∈P.divisors,(𝒣 d:Á)*∏p∈d.primeFactors,h p:=by
  unfold Vp
  rw[←a2,show∏p∈P.primeFactors,(1-h p)=∏p∈P.primeFactors,(1-f p) from
   đ rfl (fun p hp=>by rw[b2 p hp]),h1]
  exact Ã rfl fun d hd=>by rw[b1 d hd]
 rw[hV,Z,←ý]
 refine H fun d hd=> ?_
 set r:=(∑n∈(Icc 1 N).filter (d∣ ·),a n)-X*∏p∈d.primeFactors,h p
 have hA:(∑n∈(Icc 1 N).filter (d∣ ·),a n)=X*∏p∈d.primeFactors,h p+r:=by ring
 rw[hA]
 have b3:|(𝒣 d:Á)| <=1:=by
  have:=𝔝 (n:=d)
  exact_mod_cast this
 have:-(|r|)<=(𝒣 d:Á)*r:=by
  have:=abs_mul (𝒣 d:Á) r
  have h2:|(𝒣 d:Á)*r| <=|r| :=by
   rw[this];exact mul_le_of_le_one_left (abs_nonneg _) b3
  linarith[neg_abs_le ((𝒣 d:Á)*r)]
 nlinarith
theorem lH (h:ℕ->Á) (K z:Á) (hK:0<=K) (hh:∀p:ℕ,p.Prime->0<=h p/\h p<1)
  (b3:∀w y:Á,2<=w->w<=y->y<=z->
   ∏p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1-h p)⁻¹<=
    (𝒜 y/𝒜 w)^2*(1+K/𝒜 w)):HS h K z:=by
 intro w y hw b1 d0
 have b4:=b3 w y hw b1 d0
 set S:=(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p)
 have a2:0<𝒜 w:=𝒩 (by linarith)
 have e3:𝒜 w<=𝒜 y:=𝒤 (by linarith) b1
 have a1:∀p∈S,0<(1-h p)⁻¹:=fun p hp=>by
  have:=(hh p (mem_filter.mp hp).2.1).2;apply inv_pos.mpr;linarith
 have b2:∀p∈S,h p<=𝒜 ((1-h p)⁻¹):=fun p hp=>by
  have:=(hh p (mem_filter.mp hp).2.1).2
  rw[𝕞]
  have:=𝒳 (show 0<1-h p by linarith)
  linarith
 have d1:0<𝒜 y/𝒜 w:=div_pos (by linarith) a2
 have d2:0<=K/𝒜 w:=div_nonneg hK a2.le
 calc∑p∈S,h p<=∑p∈S,𝒜 ((1-h p)⁻¹):=H b2
  _=𝒜 (∏p∈S,(1-h p)⁻¹):=(𝕝 (fun p hp=>(a1 p hp).ne')).symm
  _<=𝒜 ((𝒜 y/𝒜 w)^2*(1+K/𝒜 w)):=𝒤 (Ĭ a1) b4
  _=2*𝒜 (𝒜 y/𝒜 w)+𝒜 (1+K/𝒜 w):=by
    rw[𝓴 (by positivity) (by positivity),𝒺];push_cast;ring
  _<=2*𝒜 (𝒜 y/𝒜 w)+K/𝒜 w:=by
    have:=𝒳 (show 0<1+K/𝒜 w by positivity)
    linarith
theorem kJ:𝒝 (-1)<3/7:=by
 have:=𝔎
 rw[𝔃,inv_lt_comm₀ (𝒲 1) (by norm_num)]
 linarith
theorem lR:290<=𝒝 (5702/1000):=by
 have h1:=𝔎
 have h2:=𝕍 (show(0:Á)<=7/10 by norm_num) 5
 simp[𝔂,𝔨]at h2
 have h3:𝒝 5=𝒝 1^5:=by rw[←𝔕];norm_num
 have h4:𝒝 (5702/1000)≥𝒝 5*𝒝 (7/10):=by
  rw[←𝒻];exact 𝒧.mpr (by norm_num)
 have h5:(2.7182818283:Á)^5<=𝒝 1^5:=pow_le_pow_left₀ (by norm_num) h1.le 5
 have h6:(0:Á)<=𝒝 5:=(𝒲 5).le
 nlinarith
theorem lP (u:Á) (hu:1<=u):u^3*𝒝 (-(31/2)*u)<=𝒝 (-(31/2)):=by
 have h1:u<=𝒝 (31/6*(u-1)):=by
  have:=𝒸 (31/6*(u-1));nlinarith
 have h2:u^3<=𝒝 (31/2*(u-1)):=by
  have:𝒝 (31/2*(u-1))=𝒝 (31/6*(u-1))^3:=by
   rw[←𝔕];ring_nf
  rw[this];exact pow_le_pow_left₀ (by linarith) h1 3
 have h3:𝒝 (31/2*(u-1))*𝒝 (-(31/2)*u)=𝒝 (-(31/2)):=by
  rw[←𝒻];ring_nf
 calc u^3*𝒝 (-(31/2)*u)<=𝒝 (31/2*(u-1))*𝒝 (-(31/2)*u):=
       Â h2 (𝒲 _).le
  _=_:=h3
theorem lj (z D Y:Á) (d0:Y*Y<=D) (b1:0<=Y) (Q:Ç ℕ)
  (hQ:∀q∈Q,q.Prime/\(q:Á)<z) (d:ℕ)
  (hd:d∈(𝒢 (∏q∈Q,q)).filter (· <=⌊Y⌋₊*⌊Y⌋₊)):
  d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z):=by
 obtain⟨a1,b2⟩:=mem_filter.mp hd
 have a2:d∣∏q∈Q,q:=𝒞 a1
 have b4:Squarefree (∏q∈Q,q):=bz Q fun q hq=>(hQ q hq).1
 refine mem_filter.mpr ⟨mem_Icc.mpr ⟨𝓄 a1,𝒶 ?_⟩,
  b4.squarefree_of_dvd a2,fun p hp=> ?_⟩
 ·have hZ:(⌊Y⌋₊:Á)<=Y:=𝒷 b1
  have:(d:Á)<=⌊Y⌋₊*⌊Y⌋₊:=by exact_mod_cast b2
  nlinarith[𝓔 (α:=Á) ⌊Y⌋₊]
 ·have b3:=b0 (fun q hq=>(hQ q hq).1) (𝒡 hp)
   ((𝒯 hp).trans a2)
  exact(hQ p b3).2
theorem ly (K z:Á) (hK:0<=K) (hC:2<=z) (f5:(2000*(1+K))^2<=𝒜 z)
  (N:ℕ) (a h:ℕ->Á) (X D:Á) (ha:∀n,0<=a n) (hX:0<=X)
  (hh:∀p:ℕ,p.Prime->0<=h p/\h p<1)
  (e4:∀d:ℕ,Squarefree d->h d=∏p∈d.primeFactors,h p) (hS:HS h K z)
  (hD:z^((39:Á)/5)<=D):
  ∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n<=
    7/4*X*∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)+
    2*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
     3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d| :=by
 set L:=𝒜 z with hH
 have hB:0<z:=by linarith
 have b2:0<L:=𝒩 (by linarith)
 have a2:∀p,p.Prime->0<=h p:=fun p hp=>(hh p hp).1
 set Q:=((range ⌈z⌉₊).filter 𝒠).filter (fun p=>0<h p)with d0
 have hQ:∀q∈Q,q.Prime/\0<h q/\h q<1:=fun q hq=>by
  obtain⟨h1,h2⟩:=mem_filter.mp hq
  have hp:=(mem_filter.mp h1).2
  exact⟨hp,h2,(hh q hp).2⟩
 have a1:∀q∈Q,q.Prime/\(q:Á)<z:=fun q hq=>by
  obtain⟨h1,_⟩:=mem_filter.mp hq
  obtain⟨h3,h4⟩:=mem_filter.mp h1
  exact⟨h4,𝓊.mp (mem_range.mp h3)⟩
 have hF:1<=z^((39:Á)/5):=𝓑 (by linarith) (by norm_num)
 have f4:1<=D:=hF.trans hD
 set Y:=𝒥 D with hJ
 have hY:1<=Y:=𝔔.mpr f4
 have h8:Y*Y=D:=𝓯 (by linarith)
 set ε:=1/L with b1
 have hε:0<ε:=by positivity
 have hM:39/5*L<=𝒜 D:=by
  have:=𝒤 (by positivity) hD
  rwa[𝓛 hB]at this
 have d2:𝒜 Y=𝒜 D/2:=𝓾 (by linarith)
 have d1:Q⊆(range ⌈z⌉₊).filter 𝒠:=ð _ _
 have ew:=es Q h z ε 1 (3/4) d1 a2 hε (by rw[b1];field_simp;rfl)
  (by norm_num) (fun t h0 h1=>el h0 h1)
 obtain⟨i1,i2⟩:=cF h K z z a2 hS hK hC le_rfl f5
 set η:=Y^(-ε)*∏q∈Q,(1+h q*((q:Á)^ε-1))with b4
 have b3:0<=∏q∈Q,(1+h q*((q:Á)^ε-1)):=ñ fun q hq=>by
  have hv:(1:Á)<=q:=by exact_mod_cast(hQ q hq).1.one_lt.le
  have:=𝓑 hv hε.le
  have:=(hQ q hq).2.1
  nlinarith
 have hV:0<=η:=mul_nonneg (by positivity) b3
 have hO:η<3/7:=by
  have hl:Y^(-ε)=𝒝 (𝒜 Y*(-ε)):=𝓒 (by linarith) _
  have ey:η<=𝒝 (𝒜 Y*(-ε)+(ε*M1 h z+3/4*ε^2*M2 h z)):=by
   rw[𝒻,←hl]
   exact À ew (by positivity)
  have hE:𝒜 Y*(-ε)+(ε*M1 h z+3/4*ε^2*M2 h z)<=-1:=by
   rw[d2,b1]
   have e1:𝒜 D/2*-(1/L)=-(𝒜 D/L)/2:=by ring
   have e2:1/L*M1 h z=M1 h z/L:=by ring
   have e3:3/4*(1/L)^2*M2 h z=3/4*(M2 h z/L^2):=by ring
   rw[e1,e2,e3]
   have f1:39/5<=𝒜 D/L:=by rw[le_div_iff₀ b2];linarith
   have f2:M1 h z/L<=203/100:=by rw[div_le_iff₀ b2];linarith
   have f3:M2 h z/L^2<=103/100:=by rw[div_le_iff₀ (by positivity)];linarith
   linarith
  calc η<=_:=ey
   _<=𝒝 (-1):=𝒧.mpr hE
   _<3/7:=kJ
 have hU:=ef N a ha X hX h Q hQ Y ε hY hε (by linarith)
 rw[←b4]at hU
 have h6:∏q∈Q,(1-h q)=∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p):=by
  rw[d0];apply qh
  intro p hp hu
  have:=a2 p (mem_filter.mp hp).2
  rcases this.lt_or_eq with h1 | h1
  ·exact h1
  ·exfalso;apply hu;rw[←h1];ring
 rw[h6]at hU
 set V:=∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)
 have h5:0<=V:=ñ fun p hp=>by linarith[(hh p (mem_filter.mp hp).2).2]
 have hN:X*V/(1-η)<=7/4*X*V:=by
  rw[div_le_iff₀ (by linarith)]
  have:0<=X*V:=mul_nonneg hX h5
  nlinarith
 set T:=∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
  (3:Á)^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d|
 have hZ:0<=T:=Ô fun _ _=>by positivity
 have hR:∑d∈(𝒢 (∏q∈Q,q)).filter (· <=⌊Y⌋₊*⌊Y⌋₊),
    (3:Á)^d.primeFactors.card*
     |(∑n∈(Icc 1 N).filter (d∣ ·),a n)-X*∏p∈d.primeFactors,h p| <=T:=by
  have hA:Squarefree (∏q∈Q,q):=bz Q fun q hq=>(hQ q hq).1
  rw[Ã rfl (g:=fun d=>(3:Á)^d.primeFactors.card*
    |(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d|)]
  ·exact v
    (fun d hd=>lj z D Y (le_of_eq h8) (by linarith) Q a1 d hd)
    (fun _ _ _=>by positivity)
  ·intro d hd
   rw[e4 d (hA.squarefree_of_dvd (𝒞 (mem_filter.mp hd).1))]
 have hT:∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n<=
   ∑n∈(Icc 1 N).filter (fun n=>∀q∈Q,¬q∣n),a n:=by
  refine v ?_ (fun n _ _=>ha n)
  intro n hn
  obtain⟨hr,ht⟩:=mem_filter.mp hn
  refine mem_filter.mpr ⟨hr,fun q hq hz=> ?_⟩
  have:=ht q (a1 q hq).1 hz
  linarith[(a1 q hq).2]
 linarith
noncomputable def Qp (h:ℕ->Á) (p:ℕ):Ç ℕ:=((range p).filter 𝒠).filter (fun q=>0<h q)
noncomputable def Sp (h:ℕ->Á) (D:Á) (p:ℕ):Ç ℕ:=
 (𝒢 (∏q∈Qp h p,q)).filter
  (· <=⌊𝒥 (D/p)⌋₊*⌊𝒥 (D/p)⌋₊)
noncomputable def Fm (N:ℕ) (a:ℕ->Á) (X:Á) (h:ℕ->Á) (m:ℕ):Á:=
 (3:Á)^m.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>m∣n),a n)-X*h m|
theorem bk {h:ℕ->Á} {p q:ℕ} (hq:q∈Qp h p):q.Prime/\q<p/\0<h q:=by
 unfold Qp at hq
 obtain⟨h1,h2⟩:=mem_filter.mp hq
 obtain⟨h3,h4⟩:=mem_filter.mp h1
 exact⟨h4,mem_range.mp h3,h2⟩
theorem bQ {h:ℕ->Á} {D:Á} {p d:ℕ} (hd:d∈Sp h D p):
  ∀q∈d.primeFactors,q<p:=by
 intro q hq
 have a1:d∣∏q∈Qp h p,q:=𝒞 (mem_filter.mp hd).1
 have:=b0 (fun q hq=>(bk hq).1) (𝒡 hq)
  ((𝒯 hq).trans a1)
 exact(bk this).2.1
theorem bR {h:ℕ->Á} {D:Á} {p d:ℕ} (hd:d∈Sp h D p):Squarefree d:=
 (bz _ (fun _ hq=>(bk hq).1)).squarefree_of_dvd
  (𝒞 (mem_filter.mp hd).1)
theorem eo {h:ℕ->Á} {D:Á} {p d:ℕ} (hp:p.Prime) (hd:d∈Sp h D p):
  𝒬 p d:=by
 rw[hp.coprime_iff_not_dvd]
 intro a2
 have a1:d≠0:=(bR hd).ne_zero
 have:=bQ hd p (𝓓.mpr ⟨hp,a2,a1⟩)
 omega
theorem lL (h:ℕ->Á) (p m:ℕ) (a1:p<= m):
  Vp h m=Vp h p*∏q∈(range m).filter (fun q:ℕ=>q.Prime/\(p:Á)<=q),(1-h q):=by
 unfold Vp
 rw[←prod_filter_mul_prod_filter_not ((range m).filter 𝒠) (fun q=>q<p)]
 congr 1
 ·congr 1;ext q;simp only[Ä,mem_range]
  constructor
  ·rintro⟨⟨_,h2⟩,h3⟩;exact⟨h3,h2⟩
  ·rintro⟨h1,h2⟩;exact⟨⟨by omega,h2⟩,h1⟩
 ·congr 1;ext q;simp only[Ä,mem_range,not_lt,𝔈];tauto
set_option maxHeartbeats 4000000 in
theorem l7 (K z:Á) (hK:0<=K) (n3:2<=z)
  (N:ℕ) (a h:ℕ->Á) (X D:Á) (ha:∀n,0<=a n) (hX:0<=X)
  (hh:∀p:ℕ,p.Prime->0<=h p/\h p<1)
  (hV:∀d:ℕ,Squarefree d->h d=∏p∈d.primeFactors,h p)
  (kb:∀w y:Á,2<=w->w<=y->y<=z->
   ∏p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1-h p)⁻¹<=
    (𝒜 y/𝒜 w)^2*(1+K/𝒜 w))
  (hS:HS h K z) (hD:z^((31:Á)/2)<=D) (p:ℕ) (hp:p.Prime) (b1:(p:Á)<z)
  (mI:(2000*(1+K))^2<=𝒜 p):
  bl N a p<=X*h p*Vp h p+
   1/250*X*Vp h ⌈z⌉₊*(h p*𝒜 p/𝒜 z)+
   ∑d∈Sp h D p,Fm N a X h (p*d):=by
 set L:=𝒜 z with mX
 set lp:=𝒜 (p:Á)with mW
 have h8:(2:Á)<=p:=by exact_mod_cast hp.two_le
 have b4:(0:Á)<p:=by linarith
 have a1:0<lp:=𝒩 (by linarith)
 have mE:lp<=L:=𝒤 b4 b1.le
 have mZ:0<L:=lt_of_lt_of_le a1 mE
 have a2:∀q,q.Prime->0<=h q:=fun q hq=>(hh q hq).1
 have f5:=a2 p hp
 set a':ℕ->Á:=fun n=>if p∣n then a n else 0 with b2
 have h6:∀n,0<=a' n:=fun n=>by simp only[b2];split_ifs;exacts [ha n,le_rfl]
 set X':=X*h p
 have mK:0<=X':=mul_nonneg hX f5
 set Q:=Qp h p
 have hQ:∀q∈Q,q.Prime/\0<h q/\h q<1:=fun q hq=>
  ⟨(bk hq).1,(bk hq).2.2,(hh q (bk hq).1).2⟩
 have mT:(1:Á)<=z:=by linarith
 have n4:z<=D:=by
  have:z^(1:Á)<=z^((31:Á)/2):=𝒴 mT (by norm_num)
  rw[𝔣]at this;linarith
 have mH:1<=D/p:=by rw[le_div_iff₀ b4];linarith
 set Y:=𝒥 (D/p)with hH
 have hY:1<=Y:=𝔔.mpr mH
 have hR:𝒜 Y=(𝒜 D-lp)/2:=by
  rw[hH,𝓾 (by linarith),𝔥 (by linarith) b4.ne']
 have hO:31/2*L<=𝒜 D:=by
  have:=𝒤 (by positivity) hD
  rwa[𝓛 (by linarith)]at this
 set ε:=2/lp with d1
 have hε:0<ε:=by positivity
 have hu:Q⊆(range ⌈(p:Á)⌉₊).filter 𝒠:=by
  rw[Nat.ceil_natCast];intro q hq;exact(mem_filter.mp hq).1
 have i2:=es Q h (p:Á) ε 2 (23/20) hu a2 hε
  (by rw[d1];field_simp;rfl) (by norm_num) (fun t h0 h2=>kY h0 h2)
 obtain⟨n0,n1⟩:=cF h K z p a2 hS hK h8 b1.le mI
 set η:=Y^(-ε)*∏q∈Q,(1+h q*((q:Á)^ε-1))with d2
 have ht:0<=∏q∈Q,(1+h q*((q:Á)^ε-1)):=ñ fun q hq=>by
  have mQ:(1:Á)<=q:=by exact_mod_cast(hQ q hq).1.one_lt.le
  have:=𝓑 mQ hε.le
  have:=(hQ q hq).2.1
  nlinarith
 have h4:0<=η:=mul_nonneg (by positivity) ht
 set u:=L/lp with b3
 have mS:1<=u:=by rw[b3,le_div_iff₀ a1];linarith
 have h5:η<=𝒝 (9798/1000-31/2*u):=by
  have mL:Y^(-ε)=𝒝 (𝒜 Y*(-ε)):=𝓒 (by linarith) _
  have l2:η<=𝒝 (𝒜 Y*(-ε)+(ε*M1 h p+23/20*ε^2*M2 h p)):=by
   rw[𝒻,←mL]
   exact À i2 (by positivity)
  refine l2.trans (𝒧.mpr ?_)
  rw[hR,d1,b3]
  have e1:(𝒜 D-lp)/2*-(2/lp)=1-𝒜 D/lp:=by field_simp;ring
  have e2:2/lp*M1 h p=2*(M1 h p/lp):=by ring
  have e3:23/20*(2/lp)^2*M2 h p=23/5*(M2 h p/lp^2):=by ring
  rw[e1,e2,e3]
  have f1:31/2*(L/lp)<=𝒜 D/lp:=by
   rw[←mul_div_assoc];exact È hO a1.le
  have f2:M1 h p/lp<=203/100:=by rw[div_le_iff₀ a1];linarith
  have f3:M2 h p/lp^2<=103/100:=by rw[div_le_iff₀ (by positivity)];linarith
  linarith
 have e4:𝒝 (9798/1000-31/2)<=1/290:=by
  have h1:=lR
  have:𝒝 (9798/1000-31/2)=(𝒝 (5702/1000))⁻¹:=by
   rw[←𝔃];norm_num
  rw[this,one_div];exact inv_anti₀ (by norm_num) h1
 have mU:η<=1/290:=by
  refine h5.trans ((𝒧.mpr ?_).trans e4);linarith
 have hU:=ef N a' h6 X' mK h Q hQ Y ε hY hε (by rw[←d2];linarith)
 rw[←d2]at hU
 have hN:bl N a p<=∑n∈(Icc 1 N).filter (fun n=>∀q∈Q,¬q∣n),a' n:=by
  unfold bl
  rw[Ì (p:=fun n=>∀q∈Q,¬q∣n)]
  rw[Ì]
  refine H fun n _=> ?_
  by_cases hc:p∣n/\∀q:ℕ,q.Prime->q∣n->p<=q
  ·rw[if_pos hc]
   have mM:∀q∈Q,¬q∣n:=fun q hq mR=>by
    have:=hc.2 q (bk hq).1 mR;have:=(bk hq).2.1;omega
   rw[if_pos mM,b2];simp only[if_pos hc.1];exact le_rfl
  ·rw[if_neg hc];split_ifs;exacts [h6 n,le_rfl]
 have mJ:∏q∈Q,(1-h q)=Vp h p:=by
  unfold Vp;apply qh
  intro q hq mO
  have:=a2 q (mem_filter.mp hq).2
  rcases this.lt_or_eq with h1 | h1
  ·exact h1
  ·exfalso;apply mO;rw[←h1];ring
 rw[mJ]at hU
 have ew:0<=Vp h p:=ñ fun q hq=>by linarith[(hh q (mem_filter.mp hq).2).2]
 set mz:=⌈z⌉₊
 have mF:p<= mz:=by
  have:(p:Á)<= mz:=b1.le.trans (𝔭 z)
  exact_mod_cast this
 set R:=∏q∈(range mz).filter (fun q:ℕ=>q.Prime/\(p:Á)<=q),(1-h q)with hv
 have d0:=lL h p mz mF
 rw[←hv]at d0
 have hC:0<R:=Ĭ fun q hq=>by linarith[(hh q (mem_filter.mp hq).2.1).2]
 have hz:R⁻¹<=u^2*(1+K/lp):=by
  have:=kb p z h8 b1.le le_rfl
  rw[Ŭ]at this
  exact this
 have ih:Vp h p<=Vp h mz*(u^2*(1+K/lp)):=by
  rw[d0]
  calc Vp h p=Vp h p*R*R⁻¹:=by field_simp
   _<=Vp h p*R*(u^2*(1+K/lp)):=
     À hz (mul_nonneg ew hC.le)
 have mY:K/lp<=1/100:=by
  rw[div_le_iff₀ a1];nlinarith
 have hF:0<=Vp h mz:=ñ fun q hq=>by linarith[(hh q (mem_filter.mp hq).2).2]
 have hJ:=lP u mS
 have hE:u^3*𝒝 (9798/1000-31/2*u)<=1/290:=by
  have:𝒝 (9798/1000-31/2*u)=𝒝 (9798/1000)*𝒝 (-(31/2)*u):=by
   rw[←𝒻];ring_nf
  rw[this]
  have h2:𝒝 (9798/1000)*𝒝 (-(31/2))=𝒝 (9798/1000-31/2):=by
   rw[←𝒻];ring_nf
  calc u^3*(𝒝 (9798/1000)*𝒝 (-(31/2)*u))
    = 𝒝 (9798/1000)*(u^3*𝒝 (-(31/2)*u)):=by ring
   _<= 𝒝 (9798/1000)*𝒝 (-(31/2)):=
     À hJ (𝒲 _).le
   _=_:=h2
   _<=1/290:=e4
 have hr:X'*Vp h p/(1-η)<=X*h p*Vp h p+
   1/250*X*Vp h mz*(h p*lp/L):=by
  have i3:0<1-η:=by linarith
  have hM:1/(1-η)<=1+290/289*η:=by
   rw[div_le_iff₀ i3];nlinarith[mul_nonneg h4 (show 0<=1/290-η by linarith)]
  have hT:lp/L=1/u:=by rw[b3];field_simp
  have hA:0<=X*h p:=mul_nonneg hX f5
  calc X'*Vp h p/(1-η)=X*h p*Vp h p*(1/(1-η)):=by ring
   _<=X*h p*Vp h p*(1+290/289*η):=
     À hM (mul_nonneg hA ew)
   _=X*h p*Vp h p+X*h p*(Vp h p*η)*(290/289):=by ring
   _<=X*h p*Vp h p+X*h p*(Vp h mz*(u^2*(1+1/100))*𝒝 (9798/1000-31/2*u))*(290/289):=by
     have k2:Vp h p*η<=Vp h mz*(u^2*(1+1/100))*𝒝 (9798/1000-31/2*u):=by
      calc Vp h p*η<=Vp h mz*(u^2*(1+K/lp))*𝒝 (9798/1000-31/2*u):=
            mul_le_mul ih h5 h4 (by positivity)
        _<=_:=by gcongr
     exact add_le_add_right (Â (À k2 hA)
      (by norm_num)) _
   _<=X*h p*Vp h p+1/250*X*Vp h mz*(h p*lp/L):=by
     have hl:h p*lp/L=h p*(1/u):=by rw[mul_div_assoc,hT]
     rw[hl]
     have n2:0<u:=by linarith
     set E:=𝒝 (9798/1000-31/2*u)
     have key:u^2*(1+1/100)*E*(290/289)<=1/250*(1/u):=by
      have e:u^2*(1+1/100)*E*(290/289)=
         (101/100*(290/289))*(u^3*E)*(1/u):=by field_simp;ring
      rw[e]
      exact Â (by linarith) (by positivity)
     have hB:0<=X*h p*Vp h mz:=mul_nonneg hA hF
     have:=À key hB
     have e1:X*h p*(Vp h mz*(u^2*(1+1/100))*E)*(290/289)=
        X*h p*Vp h mz*(u^2*(1+1/100)*E*(290/289)):=by ring
     have e2:1/250*X*Vp h mz*(h p*(1/u))=X*h p*Vp h mz*(1/250*(1/u)):=by
      ring
     rw[e1,e2];linarith
 have l1:∑d∈(𝒢 (∏q∈Q,q)).filter (· <=⌊Y⌋₊*⌊Y⌋₊),
    (3:Á)^d.primeFactors.card*
     |(∑n∈(Icc 1 N).filter (d∣ ·),a' n)-X'*∏q∈d.primeFactors,h q| <=
   ∑d∈Sp h D p,Fm N a X h (p*d):=by
  refine H fun d hd=> ?_
  have ey:=eo hp hd
  have f4:=bR hd
  have mN:d≠0:=f4.ne_zero
  have hZ:Squarefree (p*d):=𝓇.mpr ⟨ey,hp.squarefree,f4⟩
  have hn:(p*d).primeFactors=insert p d.primeFactors:=by
   rw[𝔊 hp.ne_zero mN,hp.primeFactors];rfl
  have i1:p∉d.primeFactors:=fun mP=>by have:=bQ hd p mP;omega
  unfold Fm
  have mG:∑n∈(Icc 1 N).filter (d∣ ·),a' n=
    ∑n∈(Icc 1 N).filter (fun n:ℕ=>p*d∣n),a n:=by
   rw[Ì,Ì];refine Ã rfl fun n _=> ?_
   simp only[b2]
   by_cases h1:p*d∣n
   ·rw[if_pos h1,if_pos (dvd_of_mul_left_dvd h1),if_pos (dvd_of_mul_right_dvd h1)]
   ·rw[if_neg h1]
    split_ifs with h2 h3
    ·exact absurd (ey.mul_dvd_of_dvd_of_dvd h3 h2) h1
    ·rfl
    ·rfl
  have ka:X'*∏q∈d.primeFactors,h q=X*h (p*d):=by
   rw[hV _ hZ,hn,prod_insert i1];ring
  rw[mG,ka]
  gcongr
  ·norm_num
  ·rw[hn];exact subset_insert p d.primeFactors
 have mV:=hU.trans (add_le_add hr l1)
 linarith[hN]
theorem et (N:ℕ) (a:ℕ->Á) (X:Á) (h:ℕ->Á) (m:ℕ):0<=Fm N a X h m:=by
 unfold Fm;positivity
theorem m2 (z D:Á) (N:ℕ) (a:ℕ->Á) (X:Á) (h:ℕ->Á) (w mz:ℕ)
  (b3:∀p:ℕ,p< mz->(p:Á)<z) (f5:0<D):
  ∑p∈(Ico w mz).filter 𝒠,∑d∈Sp h D p,Fm N a X h (p*d)<=
   ∑m∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
    Fm N a X h m:=by
 set S:=(Ico w mz).filter 𝒠
 rw[←be (s:=S) (t:=fun p=>Sp h D p) (f:=fun x=>Fm N a X h (x.1*x.2))]
 have hinj:∀x∈S.sigma (fun p=>Sp h D p),∀y∈S.sigma (fun p=>Sp h D p),
   (fun x:(_:ℕ)×ℕ=>x.1*x.2) x=(fun x:(_:ℕ)×ℕ=>x.1*x.2) y->x=y:=by
  rintro⟨p,d⟩ hx ⟨p',d'⟩ hy b1
  simp only[mem_sigma]at hx hy
  simp only at b1
  have hp:=(mem_filter.mp hx.1).2
  have a2:=(mem_filter.mp hy.1).2
  have f4:p=p':=by
   by_contra b4
   have h1:p∣p'*d':=b1▸dvd_mul_right p d
   have h2:p'∣p*d:=b1.symm▸dvd_mul_right p' d'
   rcases(𝓗 hp).mp h1 with h3 | h3
   ·exact b4 ((𝒽 hp a2).mp h3)
   rcases(𝓗 a2).mp h2 with h4 | h4
   ·exact b4 ((𝒽 a2 hp).mp h4).symm
   have d1:=(bR hy.2).ne_zero
   have a1:=(bR hx.2).ne_zero
   have l1:=bQ hy.2 p (𝓓.mpr ⟨hp,h3,d1⟩)
   have l2:=bQ hx.2 p' (𝓓.mpr ⟨a2,h4,a1⟩)
   omega
  subst f4
  have ey:d=d':=𝓿 hp.pos b1
  subst ey
  rfl
 rw[←ü (f:=Fm N a X h) hinj]
 refine v ?_ (fun m _ _=>et N a X h m)
 intro m hm
 obtain⟨⟨p,d⟩,hx,rfl⟩:=mem_image.mp hm
 simp only[mem_sigma]at hx
 obtain⟨f3,hd⟩:=hx
 obtain⟨f2,hp⟩:=mem_filter.mp f3
 have d2:p< mz:=(mem_Ico.mp f2).2
 have b2:=bR hd
 have a1:d≠0:=b2.ne_zero
 have d0:=eo hp hd
 simp only
 refine mem_filter.mpr ⟨mem_Icc.mpr ⟨𝓈.mpr (mul_ne_zero hp.ne_zero a1), ?_⟩,
  𝓇.mpr ⟨d0,hp.squarefree,b2⟩, ?_⟩
 ·apply 𝒶
  have f1:(0:Á)<p:=by exact_mod_cast hp.pos
  have ew:d<=⌊𝒥 (D/p)⌋₊*⌊𝒥 (D/p)⌋₊:=(mem_filter.mp hd).2
  have hZ:(⌊𝒥 (D/p)⌋₊:Á)<=𝒥 (D/p):=𝒷 (𝓢 _)
  have e3:(⌊𝒥 (D/p)⌋₊:Á)*⌊𝒥 (D/p)⌋₊<=D/p:=by
   calc(⌊𝒥 (D/p)⌋₊:Á)*⌊𝒥 (D/p)⌋₊<=𝒥 (D/p)*𝒥 (D/p):=
        mul_le_mul hZ hZ (𝓔 _) (𝓢 _)
    _=D/p:=𝓯 (by positivity)
  have e4:(d:Á)<=D/p:=le_trans (by exact_mod_cast ew) e3
  push_cast
  calc(p:Á)*d<=p*(D/p):=À e4 f1.le
   _=D:=by field_simp
 ·intro q hq
  rw[𝔊 hp.ne_zero a1,hp.primeFactors]at hq
  rcases mem_union.mp hq with hq | hq
  ·rw[mem_singleton.mp hq];exact b3 p d2
  ·have:=bQ hd q hq
   exact b3 q (by omega)
set_option maxHeartbeats 4000000 in
theorem ll (K z:Á) (hK:0<=K) (f1:2<=z)
  (i3:𝒝 ((2000*(1+K))^2)+(2000*(1+K))^2+1<=𝒜 z)
  (N:ℕ) (a h:ℕ->Á) (X D:Á) (ha:∀n,0<=a n) (hX:0<=X)
  (hh:∀p:ℕ,p.Prime->0<=h p/\h p<1)
  (d1:∀d:ℕ,Squarefree d->h d=∏p∈d.primeFactors,h p)
  (hl:∀w y:Á,2<=w->w<=y->y<=z->
   ∏p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1-h p)⁻¹<=
    (𝒜 y/𝒜 w)^2*(1+K/𝒜 w))
  (hS:HS h K z) (hD:z^((31:Á)/2)<=D):
  99/100*X*∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)-
    2*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
     3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d| <=
    ∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n:=by
 set L₀:=(2000*(1+K))^2 with hV
 set a2:=𝒝 L₀ with h4
 set L:=𝒜 z with hU
 have hN:0<=L₀:=sq_nonneg _
 have hM:0<a2:=𝒲 _
 have ey:0<z:=by linarith
 have hr:0<L:=by linarith
 have f3:L₀<=L:=by linarith
 have ew:∀p,p.Prime->0<=h p:=fun p hp=>(hh p hp).1
 set mz:=⌈z⌉₊ with hQ
 have b4:∀p:ℕ,p< mz->(p:Á)<z:=fun p hp=>𝓊.mp hp
 have hJ:a2<=z:=by
  rw[h4,←𝓋 ey];exact 𝒧.mpr f3
 have i2:1<=z^((31:Á)/2):=𝓑 (by linarith) (by norm_num)
 have e3:0<D:=by linarith
 have hY:31/2*L<=𝒜 D:=by
  have:=𝒤 (by positivity) hD
  rwa[𝓛 ey]at this
 have b2:0<𝒜 4:=𝒩 (by norm_num)
 have hO:𝒜 4<2:=by
  have:=𝒳 (show(0:Á)<4 by norm_num)
  have h2:=𝓰
  have:𝒜 4=2*𝒜 2:=by
   rw[show(4:Á)=2^2 by norm_num,𝒺];norm_num
  linarith
 set w:=min ⌊𝒜 D/𝒜 4⌋₊ mz with h6
 have d2:w<= mz:=min_le_right _ _
 have hH:a2<=(w:Á):=by
  rw[h6,Nat.cast_min]
  apply le_min
  ·have h1:a2+1<=𝒜 D/𝒜 4:=by
    rw[le_div_iff₀ b2];nlinarith
   have:=𝓀 (𝒜 D/𝒜 4)
   linarith
  ·exact hJ.trans (𝔭 z)
 set Pw:=∏p∈(range w).filter 𝒠,p with k2
 have h8:(Pw:Á)<=D:=by
  have h1:Pw<=primorial w:=by
   unfold primorial
   apply 𝓥
   ·intro p hp;simp only[Ä,mem_range]at hp⊢;exact⟨by omega,hp.2⟩
   ·intro p hp _;exact(mem_filter.mp hp).2.one_lt.le
  have h2:=primorial_le_four_pow w
  have h3:((4^w:ℕ):Á)<=D:=by
   push_cast
   have hF:(w:Á)<=𝒜 D/𝒜 4:=by
    calc(w:Á)<=⌊𝒜 D/𝒜 4⌋₊:=by exact_mod_cast min_le_left _ _
     _<=_:=𝒷 (div_nonneg (by linarith) b2.le)
   have:(4:Á)^w=𝒝 (w*𝒜 4):=by
    rw[←𝔑,𝓒 (by norm_num)];ring_nf
   rw[this,←𝓋 e3]
   apply 𝒧.mpr
   rwa[le_div_iff₀ b2]at hF
  calc(Pw:Á)<=((4^w:ℕ):Á):=by exact_mod_cast h1.trans h2
   _<=D:=h3
 set T:=∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
  (3:Á)^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d|
  with hTdef
 have hT:T=∑m∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
   Fm N a X h m:=rfl
 have ka:0<=T:=Ô fun _ _=>by positivity
 have f2:∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n=
   b7 N a mz:=by
  unfold b7;congr 1;ext n;simp only[Ä]
  refine and_congr_right fun _=>forall_congr' fun p=>forall_congr' fun _=>
   forall_congr' fun _=> ?_
  exact Nat.ceil_le.symm
 rw[f2]
 have hB:=lO N a w mz d2
 have i1:=kK N a X h w
 have hR:∑d∈𝒢 Pw,
   |(∑n∈(Icc 1 N).filter (d∣ ·),a n)-X*∏p∈d.primeFactors,h p| <=T:=by
  have e4:∀p∈(range w).filter 𝒠,p.Prime:=fun p hp=>(mem_filter.mp hp).2
  have d0:Squarefree Pw:=bz _ e4
  have ht:Pw≠0:=d0.ne_zero
  calc _<=∑d∈𝒢 Pw,Fm N a X h d:=by
        refine H fun d hd=> ?_
        unfold Fm
        rw[←d1 d (d0.squarefree_of_dvd (𝒞 hd))]
        exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
   _<=T:=by
     rw[hT]
     refine v ?_ (fun m _ _=>et N a X h m)
     intro d hd
     have b3:=𝒞 hd
     refine mem_filter.mpr ⟨mem_Icc.mpr ⟨𝓄 hd,𝒶 ?_⟩,
      d0.squarefree_of_dvd b3,fun q hq=> ?_⟩
     ·have:=𝓮 (𝓆 ht) b3
      calc(d:Á)<=Pw:=by exact_mod_cast this
        _<=D:=h8
     ·have hC:=(𝒯 hq).trans b3
      have hE:=b0 e4 (𝒡 hq) hC
      have:=mem_range.mp (mem_filter.mp hE).1
      exact b4 q (by omega)
 set Ps:=(Ico w mz).filter 𝒠
 have hu:∀p∈Ps,bl N a p<=X*h p*Vp h p+
   1/250*X*Vp h mz*(h p*𝒜 p/L)+∑d∈Sp h D p,Fm N a X h (p*d):=by
  intro p hp
  obtain⟨b1,a1⟩:=mem_filter.mp hp
  have hA:w<=p:=(mem_Ico.mp b1).1
  have hn:p< mz:=(mem_Ico.mp b1).2
  have hz:a2<=(p:Á):=hH.trans (by exact_mod_cast hA)
  have hv:L₀<=𝒜 p:=by
   rw[←𝓵 L₀];exact 𝒤 (𝒲 _) hz
  exact l7 K z hK f1 N a h X D ha hX hh d1 hl hS hD p a1 (b4 p hn) hv
 have hZ:∑p∈Ps,bl N a p<=X*(Vp h w-Vp h mz)+
   1/250*X*Vp h mz*((∑p∈Ps,h p*𝒜 p)/L)+
   ∑p∈Ps,∑d∈Sp h D p,Fm N a X h (p*d):=by
  refine(H hu).trans (le_of_eq ?_)
  rw[Ê,Ê]
  congr 1;congr 1
  ·rw[←telescope h w mz d2,Z];exact Ã rfl fun p _=>by ring
  ·rw[sum_div,Z]
 have f4:=m2 z D N a X h w mz b4 e3
 rw[←hT]at f4
 have ih:∑p∈Ps,h p*𝒜 p<=203/100*L:=by
  have:=(cF h K z z ew hS hK f1 le_rfl (by linarith)).1
  refine le_trans ?_ this
  unfold M1
  refine v ?_ fun p hp _=> ?_
  ·intro p hp
   obtain⟨b1,a1⟩:=mem_filter.mp hp
   exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp b1).2,a1⟩
  ·have a1:=(mem_filter.mp hp).2
   exact mul_nonneg (ew p a1) (𝒿 (by exact_mod_cast a1.one_lt.le))
 have h0:0<=Vp h mz:=ñ fun q hq=>by linarith[(hh q (mem_filter.mp hq).2).2]
 have kb:0<=X*Vp h mz:=mul_nonneg hX h0
 have h5:(∑p∈Ps,h p*𝒜 p)/L<=203/100:=by
  rw[div_le_iff₀ hr];linarith
 have hlast:1/250*X*Vp h mz*((∑p∈Ps,h p*𝒜 p)/L)<=
   1/250*X*Vp h mz*(203/100):=by
  apply À h5;positivity
 have f5:Vp h mz=∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p):=rfl
 rw[←f5]
 nlinarith
theorem mb:
 ∀K:Á,0<=K->∃b3:Á,∀z:Á,b3<=z->∀(N:ℕ) (a h:ℕ->Á) (X D:Á),
  (∀n,0<=a n)->0<=X->(∀p:ℕ,p.Prime->0<=h p/\h p<1)->
  (∀d:ℕ,Squarefree d->h d=∏p∈d.primeFactors,h p)->
  (∀w y:Á,2<=w->w<=y->y<=z->
   ∏p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1-h p)⁻¹<=
    (𝒜 y/𝒜 w)^2*(1+K/𝒜 w))->
  (z^((39:Á)/5)<=D->
   ∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n<=
    7/4*X*∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)+
    2*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
     3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d|)/\
  (z^((31:Á)/2)<=D->
   99/100*X*∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)-
    2*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
     3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d| <=
    ∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n):=by
 intro K hK
 set L₀:=(2000*(1+K))^2 with d2
 refine⟨max 2 (𝒝 (𝒝 L₀+L₀+1)), ?_⟩
 intro z hz N a h X D ha hX hh a1 a2
 have b1:2<=z:=(le_max_left _ _).trans hz
 have d0:𝒝 (𝒝 L₀+L₀+1)<=z:=(le_max_right _ _).trans hz
 have b4:𝒝 L₀+L₀+1<=𝒜 z:=by
  rw[←𝓵 (𝒝 L₀+L₀+1)]
  exact 𝒤 (𝒲 _) d0
 have d1:0<=L₀:=sq_nonneg _
 have b2:L₀<=𝒜 z:=by linarith[𝒲 L₀]
 have hS:=lH h K z hK hh a2
 refine⟨fun hD=> ?_,fun hD=> ?_⟩
 ·exact ly K z hK b1 b2 N a h X D ha hX hh a1 hS hD
 ·exact ll K z hK b1 b4 N a h X D ha hX hh a1 a2 hS hD
end eJ
open scoped Classical
open Finset
namespace eG
open Nat in
theorem mh (n:ℕ) (a2:2<n):
  centralBinom n<=(2*n)^sqrt (2*n)*4^(2*n/3)*
   (2*n)^((Ioc n (2*n)).filter 𝒠).card:=by
 have a1:0<n:=(𝓎 _).trans_lt a2
 have b2:1<=2*n:=mul_pos (zero_lt_two' ℕ) a1
 let f x:=x^n.centralBinom.factorization x
 have b1:=𝓧 (𝓉 (2*n+1))
  (fun p=>p<=2*n/3) f
 rw[prod_pow_factorization_centralBinom]at b1
 rw[←b1]
 apply mul_le_mul'
 ·
  have d0:∏x∈(𝓉 (2*n+1)).filter (fun p=>p<=2*n/3),f x=
    ∏x∈𝓉 (2*n/3+1),f x:=by
   congr 1;ext p;simp only[Ä,mem_range];constructor
   ·rintro⟨_,h⟩;omega
   ·intro h;constructor<;>omega
  rw[d0]
  let S:={p∈𝓉 (2*n/3+1) | 𝒠 p}
  have:∏x∈S,f x=∏x∈𝓉 (2*n/3+1),f x:=by
   refine 𝕀 fun p _ h=> ?_
   contrapose h;dsimp only[f]
   rw[ě n.centralBinom h,_root_.pow_zero]
  rw[←this,←𝓧 S (· <= sqrt (2*n))]
  apply mul_le_mul'
  ·refine(𝓦 fun p _=>(?_:f p<=2*n)).trans ?_
   ·exact ſ (mul_pos two_pos a1)
   have:(𝒦 1 (sqrt (2*n))).card=sqrt (2*n):=by rw[o9,𝔓]
   rw[𝕂]
   refine pow_right_mono₀ b2 ((𝕅 fun x hx=> ?_).trans this.le)
   obtain⟨h1,h2⟩:=𝓏.1 hx
   exact 𝕃.mpr ⟨(𝓏.1 h1).2.one_lt.le,h2⟩
  ·refine le_trans ?_ (primorial_le_four_pow (2*n/3))
   refine(𝓦 fun p hp=>(?_:f p<=p)).trans ?_
   ·obtain⟨h1,h2⟩:=𝓏.1 hp
    refine(pow_right_mono₀ (𝓏.1 h1).2.one_lt.le ?_).trans (pow_one p).le
    exact Nat.factorization_choose_le_one (sqrt_lt'.mp<| not_le.1 h2)
   refine 𝓥 (𝕄 _ _) ?_
   exact fun p hp _=>(𝓏.1 hp).2.one_lt.le
 ·
  calc∏x∈(𝓉 (2*n+1)).filter (fun p=>¬p<=2*n/3),f x
    <=∏x∈(𝓉 (2*n+1)).filter (fun p=>¬p<=2*n/3),
      (if x∈(Ioc n (2*n)).filter 𝒠 then 2*n else 1):=by
       apply 𝓦
       intro p hp
       simp only[Ä,mem_range,not_le]at hp
       have h3:2*n<3*p:=by
        have:=(Nat.div_lt_iff_lt_mul (by norm_num:0<3)).1 hp.2;linarith
       by_cases b3:p.Prime
       ·by_cases b4:p<=n
        · have:f p=1:=by
           dsimp only[f]
           rw[factorization_centralBinom_of_two_mul_self_lt_three_mul a2 b4 h3,pow_zero]
          rw[this];split_ifs<;>omega
        · rw[if_pos (by simp only[Ä,mem_Ioc];exact⟨⟨by omega,by omega⟩,b3⟩)]
          exact ſ (mul_pos two_pos a1)
       ·have:f p=1:=by
          dsimp only[f];rw[ě _ b3,pow_zero]
        rw[this];split_ifs<;>omega
   _=(2*n)^(((𝓉 (2*n+1)).filter (fun p=>¬p<=2*n/3)).filter
      (fun x=>x∈(Ioc n (2*n)).filter 𝒠)).card:=by
     rw[←𝕁,oo]
   _<=_:=by
     apply pow_right_mono₀ b2
     apply card_le_card
     intro p hp
     simp only[Ä]at hp
     simpa only[Ä]using hp.2
theorem m0 (n:ℕ) (hn:4<=n):
  (n:Á)*𝒜 4<=𝒜 n+𝒥 (2*n)*𝒜 (2*n)+
   (2*n/3)*𝒜 4+
   (((Ioc n (2*n)).filter 𝒠).card:Á)*𝒜 (2*n):=by
 have h1:=Nat.four_pow_lt_mul_centralBinom n hn
 have h2:=mh n (by omega)
 have h3:4^n<=n*((2*n)^𝔇 (2*n)*4^(2*n/3)*
   (2*n)^((Ioc n (2*n)).filter 𝒠).card):=
  h1.le.trans (𝓭 _ h2)
 have h4:((4^n:ℕ):Á)<=((n*((2*n)^𝔇 (2*n)*4^(2*n/3)*
   (2*n)^((Ioc n (2*n)).filter 𝒠).card):ℕ):Á):=by exact_mod_cast h3
 have b2:(0:Á)<n:=by exact_mod_cast(show 0<n by omega)
 have a2:(1:Á)<=2*n:=by
  have:(4:Á)<=n:=by exact_mod_cast hn
  linarith
 have hl:=𝒤 (by positivity) h4
 push_cast at hl
 rw[𝒺,𝓴 (by positivity) (by positivity),𝓴 (by positivity) (by positivity),𝓴 (by positivity) (by positivity),𝒺,𝒺,𝒺]at hl
 have a1:0<=𝒜 (2*n):=𝒿 a2
 have hs:((𝔇 (2*n):ℕ):Á)<=𝒥 (2*n):=by
  rw[𝔦 (by positivity) (by positivity)]
  have:=Nat.sqrt_le' (2*n)
  have:((𝔇 (2*n)^2:ℕ):Á)<=((2*n:ℕ):Á):=by exact_mod_cast this
  push_cast at this;linarith
 have hd:(((2*n/3:ℕ)):Á)<=2*n/3:=by
  rw[le_div_iff₀ (by norm_num)]
  have:=𝔏 (2*n) 3
  have:(((2*n/3)*3:ℕ):Á)<=((2*n:ℕ):Á):=by exact_mod_cast this
  push_cast at this;linarith
 have b1:0<=𝒜 4:=𝒿 (by norm_num)
 nlinarith[Â hs a1,Â hd b1]
theorem m9:∃d2:Á,∀z:Á,d2<=z->
  z/(10*𝒜 z)<=
   (((Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\z/2<q)).card:Á):=by
 have e3:=(isLittleO_log_rpow_atTop (r:=(1/2:Á)) (by norm_num)).bound
  (show(0:Á)<1/100 by norm_num)
 obtain⟨x₁,b3⟩:=𝓠.1 e3
 refine⟨max 100 (2*x₁+2),fun z hz=> ?_⟩
 have f3:100<=z:=(le_max_left _ _).trans hz
 have hh:2*x₁+2<=z:=(le_max_right _ _).trans hz
 set n:=⌊z/2⌋₊ with hn
 have f1:0<=z/2:=by linarith
 have f4:(n:Á)<=z/2:=𝒷 f1
 have f5:z/2<n+1:=𝓀 _
 have b1:4<=n:=𝒶 (by norm_num;linarith)
 have h6:(4:Á)<=n:=by exact_mod_cast b1
 have key:=m0 n b1
 set y:Á:=2*n with hy
 have ey:x₁<=y:=by linarith
 have a1:=b3 y ey
 have a2:0<y:=by linarith
 have b4:0<=𝒜 y:=𝒿 (by linarith)
 rw[𝒰,𝒰,abs_of_nonneg b4,
  abs_of_nonneg (𝓂 a2.le _)]at a1
 have b2:𝒥 y=y^(1/2:Á):=𝓶 y
 have h0:𝒥 y*𝒥 y=y:=𝓯 a2.le
 have h8:𝒥 y<=y:=by
  rw[𝔐 (by linarith)];nlinarith
 have e1:𝒥 y*𝒜 y<=y/100:=by
  rw[←b2]at a1
  have:=À a1 (𝓢 y)
  nlinarith
 have e2:𝒜 n<=y/100:=by
  have:𝒜 n<=𝒜 y:=𝒤 (by linarith) (by linarith)
  rw[←b2]at a1
  linarith
 have h4:(1.38:Á)<=𝒜 4:=by
  have:=𝔍
  rw[show(4:Á)=2^2 by norm_num,𝒺];push_cast;linarith
 set k:Á:=(((Ioc n (2*n)).filter 𝒠).card:Á)with hk
 have e4:0<=k:=by positivity
 have ew:(3/10)*n<=k*𝒜 y:=by nlinarith
 have d0:𝒜 y<=𝒜 z:=𝒤 a2 (by linarith)
 have h5:0<𝒜 z:=𝒩 (by linarith)
 have d1:(Ioc n (2*n)).filter 𝒠⊆
   (Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\z/2<q):=by
  intro p hp
  simp only[Ä,mem_Ioc,mem_Iic]at hp⊢
  refine⟨𝒶 ?_,hp.2, ?_⟩
  ·have:(p:Á)<=2*n:=by exact_mod_cast hp.1.2
   linarith
  ·have:(n:Á)+1<=p:=by exact_mod_cast hp.1.1
   linarith
 have f2:k<=(((Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\z/2<q)).card:Á):=by
  rw[hk];exact_mod_cast card_le_card d1
 have h3:(3/10)*n<=k*𝒜 z:=ew.trans (À d0 e4)
 rw[div_le_iff₀ (by positivity)]
 nlinarith
theorem roots_mul (m a b:ℕ) (ha:a≠0) (hb:b≠0) (h:a.Coprime b):
  haveI:NeZero a:=⟨ha⟩
  haveI:NeZero b:=⟨hb⟩
  haveI:NeZero (a*b):=⟨mul_ne_zero ha hb⟩
  (univ.filter (fun r:ZMod (a*b)=>r*((m:ZMod (a*b))*r+1)=0)).card=
   (univ.filter (fun r:ZMod a=>r*((m:ZMod a)*r+1)=0)).card*
   (univ.filter (fun r:ZMod b=>r*((m:ZMod b)*r+1)=0)).card:=by
 haveI:NeZero a:=⟨ha⟩
 haveI:NeZero b:=⟨hb⟩
 haveI:NeZero (a*b):=⟨mul_ne_zero ha hb⟩
 set e:=𝕉 h
 rw[←card_product,←card_map e.toEquiv.toEmbedding]
 congr 1
 ext ⟨u,v⟩
 rw[mem_map_equiv]
 simp only[Ä,mem_univ,true_and,Ų]
 set r:=e.toEquiv.symm (u,v)with hr
 have a1:e r=(u,v):=by
  rw[hr];exact e.toEquiv.apply_symm_apply (u,v)
 have key:e (r*((m:ZMod (a*b))*r+1))=(u*((m:ZMod a)*u+1),v*((m:ZMod b)*v+1)):=by
  rw[map_mul,map_add,map_mul,map_one,map_natCast,a1]
  rfl
 constructor
 ·intro h0
  rw[h0,map_zero]at key
  exact⟨(Prod.ext_iff.1 key).1.symm,(Prod.ext_iff.1 key).2.symm⟩
 ·rintro⟨h1,h2⟩
  rw[h1,h2]at key
  exact(map_eq_zero_iff e e.injective).1 key
theorem lb (m p:ℕ) (hp:p.Prime):
  haveI:NeZero p:=⟨hp.ne_zero⟩
  (univ.filter (fun r:ZMod p=>r*((m:ZMod p)*r+1)=0)).card=
   (if p∣m then 1 else 2):=by
 haveI:Fact p.Prime:=⟨hp⟩
 by_cases a1:p∣m
 ·rw[if_pos a1]
  have:(m:ZMod p)=0:=(𝓍 m p).2 a1
  rw[card_eq_one]
  refine⟨0, ?_⟩
  ext r;simp[this]
 ·rw[if_neg a1]
  have hm:(m:ZMod p)≠0:=fun h=>a1 ((𝓍 m p).1 h)
  rw[card_eq_two]
  refine⟨0,-(m:ZMod p)⁻¹, ?_, ?_⟩
  ·intro h;exact(inv_ne_zero hm) (neg_eq_zero.1 h.symm)
  ·ext r
   simp only[Ä,mem_univ,true_and,mem_insert,mem_singleton,mul_eq_zero]
   constructor
   ·rintro(h | h)
    ·exact q3 h
    ·right;field_simp;linear_combination h
   ·rintro(h | h)
    ·exact q3 h
    ·right;rw[h];field_simp;ring
theorem l5 (m:ℕ):∀d:ℕ,(hd:d≠0)->Squarefree d->
  haveI:NeZero d:=⟨hd⟩
  (univ.filter (fun r:ZMod d=>r*((m:ZMod d)*r+1)=0)).card=
   ∏p∈d.primeFactors,(if p∣m then 1 else 2):=by
 intro d
 induction d using Nat.recOnPrimeCoprime with
 | zero=>intro h;exact absurd rfl h
 | prime_pow p n hp=>
  intro hd a1
  rcases n with _ | _ | n
  ·haveI:NeZero (p^0):=⟨hd⟩
   rw[show(p^0).primeFactors= ∅ by simp,prod_empty]
   apply le_antisymm
   ·calc _<=(univ:Ç (ZMod (p^0))).card:=card_le_card (ð _ _)
     _=p^0:=by rw[card_univ,𝕊]
     _=1:=pow_zero p
   ·apply card_pos.2;exact⟨0,mem_filter.2 ⟨mem_univ _,zero_mul _⟩⟩
  ·have b2:(p^(0+1)).Prime:=by simpa using hp
   rw[b2.primeFactors,prod_singleton]
   exact lb m _ b2
  ·exfalso
   have:p*p∣p^(n+2):=⟨p^n,by ring⟩
   exact hp.one_lt.ne' (Nat.isUnit_iff.1 (a1 p this))
 | coprime a b ha hb hab iha ihb=>
  intro hd a1
  have a2:a≠0:=by omega
  have b1:b≠0:=by omega
  rw[hab.primeFactors_mul,prod_union hab.disjoint_primeFactors,
   ←iha a2 (rL a1),←ihb b1 (ry a1)]
  exact roots_mul m a b a2 b1 hab
theorem lD (d x v:ℕ) (hd:0<d):
  |(((Icc 1 x).filter (fun n=>n≡v [MOD d])).card:Á)-x/d| <=2:=by
 have hc:=Nat.count_modEq_card (x+1) hd v
 rw[ı]at hc
 set A:=((Icc 1 x).filter (fun n=>n≡v [MOD d])).card
 set B:=((range (x+1)).filter (fun n=>n≡v [MOD d])).card
 have h1:A<=B:=by
  apply card_le_card;intro n hn;simp only[Ä,mem_Icc,mem_range]at hn⊢
  exact⟨by omega,hn.2⟩
 have h2:B<=A+1:=by
  have:(range (x+1)).filter (fun n=>n≡v [MOD d])⊆
    insert 0 ((Icc 1 x).filter (fun n=>n≡v [MOD d])):=by
   intro n hn;simp only[Ä,mem_Icc,mem_range,mem_insert]at hn⊢
   rcases 𝓲 n with h0 | h0
   ·exact q3 h0
   ·exact qo ⟨⟨h0,by omega⟩,hn.2⟩
  exact(card_le_card this).trans (card_insert_le _ _)
 set N:=(x+1)/d
 have a2:N*d<=x+1:=𝔏 _ _
 have b1:x+1<(N+1)*d:=by
  have h:=Nat.lt_div_mul_add (a:=x+1) hd
  show x+1<((x+1)/d+1)*d
  rw[add_mul,one_mul];exact h
 have a1:(0:Á)<d:=by exact_mod_cast hd
 have b3:(1:Á)<=d:=by exact_mod_cast hd
 have r1:(N:Á)*d<=x+1:=by exact_mod_cast a2
 have r2:(x:Á)+1<(N+1)*d:=by exact_mod_cast b1
 have rA:(A:Á)<=B:=by exact_mod_cast h1
 have rB:(B:Á)<=A+1:=by exact_mod_cast h2
 have hB:(B:Á)<=N+1/\(N:Á)<=B:=by
  rw[hc];split_ifs<;>push_cast<;>constructor<;>linarith
 rw[abs_le]
 have e1:(x:Á)/d<=N+1:=by rw[div_le_iff₀ a1];nlinarith
 have b2:(N:Á)-1<=x/d:=by rw[le_div_iff₀ a1];nlinarith
 have e2:(N:Á)<=x/d+1:=by linarith
 constructor<;>linarith[hB.1,hB.2]
theorem lJ (m x d:ℕ) (hd:Squarefree d):
  |(((Icc 1 x).filter (fun n=>d∣n*(m*n+1))).card:Á)-
    x*∏p∈d.primeFactors,((if p∣m then 1 else 2)/(p:Á))| <=
   2*2^d.primeFactors.card:=by
 have a1:d≠0:=hd.ne_zero
 haveI:NeZero d:=⟨a1⟩
 set S:=univ.filter (fun r:ZMod d=>r*((m:ZMod d)*r+1)=0)with hS
 have a2:=l5 m d a1 hd
 have b2:((Icc 1 x).filter (fun n=>d∣n*(m*n+1)):Set ℕ).MapsTo
   (fun n:ℕ=>(n:ZMod d)) S:=by
  intro n hn
  simp only[Ě,𝓜]at hn
  simp only[hS,Ě,mem_univ,true_and,𝓜]
  have:=(𝓍 (n*(m*n+1)) d).2 hn.2
  push_cast at this;exact this
 rw[oq b2]
 have b4:∀s∈S,((Icc 1 x).filter (fun n=>d∣n*(m*n+1))).filter
   (fun n:ℕ=>((n:ℕ):ZMod d)=s)=(Icc 1 x).filter (fun n=>n≡s.val [MOD d]):=by
  intro s hs
  simp only[hS,Ä,mem_univ,true_and]at hs
  ext k
  simp only[Ä]
  have d0:((k:ℕ):ZMod d)=s↔k≡s.val [MOD d]:=by
   rw[←𝕈,𝕇]
  rw[←d0]
  constructor
  ·rintro⟨⟨h1,_⟩,h3⟩;exact⟨h1,h3⟩
  ·rintro⟨h1,h3⟩
   refine⟨⟨h1, ?_⟩,h3⟩
   rw[←𝓍];push_cast;rw[h3];exact hs
 rw[Ã rfl (fun s hs=>by rw[b4 s hs])]
 have b3:x*∏p∈d.primeFactors,((if p∣m then 1 else 2)/(p:Á))=
   ∑s∈S,(x:Á)/d:=by
  have b1:(d:Á)=∏p∈d.primeFactors,(p:Á):=by
   conv_lhs=>rw[←𝒼 hd]
   push_cast;rfl
  rw[ê,nsmul_eq_mul,a2,ŭ,b1]
  push_cast;ring
 rw[b3]
 push_cast
 rw[←ý]
 calc|∑s∈S,((((Icc 1 x).filter (fun n=>n≡s.val [MOD d])).card:Á)-x/d)|
   <=∑s∈S,|((((Icc 1 x).filter (fun n=>n≡s.val [MOD d])).card:Á)-x/d)| :=
      ŉ _ _
  _<=∑s∈S,(2:Á):=H fun s _=>lD d x s.val (𝓆 a1)
  _=2*S.card:=by rw[ê,nsmul_eq_mul];ring
  _<=2*2^d.primeFactors.card:=by
    apply À _ (by norm_num)
    rw[a2]
    have:∏p∈d.primeFactors,(if p∣m then 1 else 2)<=∏p∈d.primeFactors,2:=
     prod_le_prod' fun p _=>by split_ifs<;>norm_num
    rw[oo]at this
    exact_mod_cast this
theorem lF (N:ℕ):∑i∈Icc 1 N,(1/(i:Á))<=1+𝒜 N:=by
 have h:=harmonic_le_one_add_log N
 rw[harmonic_eq_sum_Icc]at h
 have:((∑i∈Icc 1 N,((i:ℚ))⁻¹:ℚ):Á)=∑i∈Icc 1 N,(1/(i:Á)):=by
  push_cast;simp[one_div]
 rw[←this];exact h
theorem lz (w y:Á) (hw:2<=w) (b1:w<=y):
  ∑p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1/p:Á)<=
   (∑p∈𝒦 0 ⌊y⌋₊ with p.Prime,(1/p:Á))-
    (∑p∈𝒦 0 ⌊w⌋₊ with p.Prime,(1/p:Á))+1/w:=by
 set F:=(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p)with hF
 have b3:0<=y:=by linarith
 have b2:0<=w:=by linarith
 rw[←ì F (fun p=>p<=⌊w⌋₊)]
 have a2:=ì ((𝒦 0 ⌊y⌋₊).filter 𝒠)
  (fun p=>p<=⌊w⌋₊) (fun p:ℕ=>(1/p:Á))
 have a1:((𝒦 0 ⌊y⌋₊).filter 𝒠).filter (fun p=>p<=⌊w⌋₊)=
   (𝒦 0 ⌊w⌋₊).filter 𝒠:=by
  ext p;simp only[Ä,mem_Icc]
  constructor
  ·rintro⟨⟨⟨_,_⟩,hp⟩,h⟩;exact⟨⟨𝓎 _,h⟩,hp⟩
  ·rintro⟨⟨_,h⟩,hp⟩;exact⟨⟨⟨𝓎 _,h.trans (Nat.floor_le_floor b1)⟩,hp⟩,h⟩
 rw[a1]at a2
 have h1:∑p∈F.filter (fun p=>p<=⌊w⌋₊),(1/p:Á)<=1/w:=by
  have hc:(F.filter (fun p=>p<=⌊w⌋₊))⊆{⌊w⌋₊}:=by
   intro p hp
   simp only[hF,Ä,mem_range]at hp
   rw[mem_singleton]
   exact le_antisymm hp.2 (𝓱 hp.1.2.2)
  calc _<=∑p∈F.filter (fun p=>p<=⌊w⌋₊),(1/w:Á):=by
        apply H;intro p hp
        simp only[hF,Ä]at hp
        exact one_div_le_one_div_of_le (by linarith) hp.1.2.2
   _=(F.filter (fun p=>p<=⌊w⌋₊)).card*(1/w):=by rw[ê,nsmul_eq_mul]
   _<=1*(1/w):=by
     apply Â _ (by positivity)
     exact_mod_cast(card_le_card hc).trans (by simp)
   _=1/w:=one_mul _
 have h2:∑p∈F.filter (fun p=>¬p<=⌊w⌋₊),(1/p:Á)<=
   ∑p∈((𝒦 0 ⌊y⌋₊).filter 𝒠).filter (fun p=>¬p<=⌊w⌋₊),(1/p:Á):=by
  apply v
  ·intro p hp
   simp only[hF,Ä,mem_range,mem_Icc]at hp⊢
   refine⟨⟨⟨𝓎 _, ?_⟩,hp.1.2.1⟩,hp.2⟩
   have:(p:Á)<y:=(𝓊).mp hp.1.1
   exact 𝒶 this.le
  ·intros;positivity
 linarith
theorem kI (t:Á) (ht:0<=t):𝒝 t<=1+t*𝒝 t:=by
 have h:=𝒸 (-t)
 have he:=𝒲 t
 have:𝒝 (-t)*𝒝 t=1:=by rw[←𝒻];simp
 nlinarith
theorem er (w y:Á) (hw:2<=w):
  ∑p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1/((p:Á)*(p-1)))<=8/w:=by
 have a1:2<=⌊w⌋₊:=𝒶 (by exact_mod_cast hw)
 have b1:(⌊w⌋₊:Á)<=w:=𝒷 (by linarith)
 have a2:w/2<=(⌊w⌋₊:Á):=by
  have:=𝓀 w
  have h2:(2:Á)<=⌊w⌋₊:=by exact_mod_cast a1
  linarith
 calc _<=∑p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),2*((p:Á)^2)⁻¹:=by
       apply H;intro p hp
       simp only[Ä]at hp
       have b2:(2:Á)<=p:=by exact_mod_cast hp.2.1.two_le
       rw[one_div,←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by nlinarith) (by positivity)]
       nlinarith
  _=2*∑p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),((p:Á)^2)⁻¹:=by
    rw[Z]
  _<=2*∑i∈Ioo (⌊w⌋₊-1) ⌈y⌉₊,((i:Á)^2)⁻¹:=by
    apply À _ (by norm_num)
    apply v
    ·intro p hp
     simp only[Ä,mem_range,mem_Ioo]at hp⊢
     refine⟨?_,hp.1⟩
     have:⌊w⌋₊<=p:=𝓱 hp.2.2
     omega
    ·intros;positivity
  _<=2*(2/(((⌊w⌋₊-1:ℕ):Á)+1)):=À (sum_Ioo_inv_sq_le _ _) (by norm_num)
  _=4/(⌊w⌋₊:Á):=by
    rw[Ś (by omega)];push_cast;ring
  _<=8/w:=by
    rw[div_le_div_iff₀ (by positivity) (by linarith)];linarith
theorem lu (z:Á) (D:ℕ):
  ∑d∈(Icc 1 D).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
   (12:Á)^d.primeFactors.card/d<=
   ∏p∈(range ⌈z⌉₊).filter 𝒠,(1+12/(p:Á)):=by
 set S:=(Icc 1 D).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z)with hS
 set P:=(range ⌈z⌉₊).filter 𝒠 with hP
 rw[ŋ]
 have a1:∀d∈S,(12:Á)^d.primeFactors.card/d=∏p∈d.primeFactors,(12/(p:Á)):=by
  intro d hd
  simp only[hS,Ä]at hd
  rw[ŭ,oo]
  congr 1
  conv_lhs=>rw[←𝒼 hd.2.1]
  push_cast;rfl
 rw[Ã rfl a1]
 have hinj:𝔞 (fun d:ℕ=>d.primeFactors) S:=by
  intro a ha b hb hab
  simp only[hS,Ě,𝓜]at ha hb
  rw[←𝒼 ha.2.1,←𝒼 hb.2.1]
  simp only at hab;rw[hab]
 rw[←ü (f:=fun t:Ç ℕ=>∏p∈t,(12/(p:Á))) hinj]
 apply v
 ·intro t ht
  simp only[mem_image]at ht
  obtain⟨d,hd,rfl⟩:=ht
  simp only[hS,Ä]at hd
  rw[mem_powerset]
  intro p hp
  simp only[hP,Ä,mem_range]
  exact⟨𝓊.mpr (hd.2.2 p hp),𝒡 hp⟩
 ·intros;apply ñ;intros;positivity
theorem la (B K:Á) (hK:0<=K)
  (hM:∀x:Á,2<=x->
   |(∑p∈𝒦 0 ⌊x⌋₊ with p.Prime,(1/p:Á))-𝒜 (𝒜 x)-B|
    <=K/𝒜 x) (z:Á) (hz:2<=z):
  ∏p∈(range ⌈z⌉₊).filter 𝒠,(1+12/(p:Á))<=𝒝 (12*(B+K/𝒜 2))*𝒜 z^12:=by
 have a2:0<𝒜 2:=𝒩 (by norm_num)
 have b1:𝒜 2<=𝒜 z:=𝒤 (by norm_num) hz
 have hs:∑p∈(range ⌈z⌉₊).filter 𝒠,(1/p:Á)<=𝒜 (𝒜 z)+(B+K/𝒜 2):=by
  have e:=hM z hz
  rw[abs_le]at e
  have:∑p∈(range ⌈z⌉₊).filter 𝒠,(1/p:Á)<=
    ∑p∈𝒦 0 ⌊z⌋₊ with p.Prime,(1/p:Á):=by
   apply v
   ·intro p hp
    simp only[Ä,mem_range,mem_Icc]at hp⊢
    exact⟨⟨𝓎 _,𝒶 ((𝓊).mp hp.1).le⟩,hp.2⟩
   ·intros;positivity
  have:K/𝒜 z<=K/𝒜 2:=div_le_div_of_nonneg_left hK a2 b1
  linarith
 calc _<=∏p∈(range ⌈z⌉₊).filter 𝒠,𝒝 (12*(1/(p:Á))):=by
       apply prod_le_prod
       ·intros;positivity
       ·intro p _
        have:=𝒸 (12*(1/(p:Á)))
        rw[mul_one_div]at this⊢;linarith
  _=𝒝 (12*∑p∈(range ⌈z⌉₊).filter 𝒠,(1/p:Á)):=by
    rw[←𝓣,Z]
  _<=𝒝 (12*(𝒜 (𝒜 z)+(B+K/𝒜 2))):=
    𝒧.mpr (by linarith)
  _=_:=by
    have a1:0<𝒜 z:=by linarith
    rw[mul_add,𝒻,show(12:Á)*𝒜 (𝒜 z)=
     ((12:ℕ):Á)*𝒜 (𝒜 z) by norm_num,←𝒺,𝓋 (pow_pos a1 12)]
    ring
noncomputable def hp (m p:ℕ):Á:=(if p∣m then 1 else 2)/(p:Á)
noncomputable def G (m:ℕ):Á:=∏p∈m.primeFactors,((p:Á)/(p-1))
theorem eA (m p:ℕ) (hm:2∣m) (a1:p.Prime):0<=hp m p/\hp m p<1:=by
 unfold hp
 have a2:(2:Á)<=p:=by exact_mod_cast a1.two_le
 constructor
 ·split_ifs<;>positivity
 ·split_ifs with h
  ·rw[div_lt_one (by linarith)];linarith
  ·have b1:p≠2:=by rintro rfl;exact h hm
   have:3<=p:=by have:=a1.two_le;omega
   have:(3:Á)<=p:=by exact_mod_cast this
   rw[div_lt_one (by linarith)];linarith
theorem lG (m p:ℕ) (hm:2∣m) (a1:p.Prime):
  (1-hp m p)⁻¹<=𝒝 (2*(1/(p:Á))+8*(1/((p:Á)*(p-1)))):=by
 have b1:(2:Á)<=p:=by exact_mod_cast a1.two_le
 unfold hp
 split_ifs with h
 ·have e:(1-1/(p:Á))⁻¹=1+1/((p:Á)-1):=by
   have:(p:Á)-1≠0:=by linarith
   field_simp;ring
  rw[e]
  refine(𝒸 _).trans' (add_comm _ _).le|>.trans (𝒧.2 ?_)
  have e2:1/((p:Á)-1)=1/p+1/((p:Á)*(p-1)):=by
   have:(p:Á)-1≠0:=by linarith
   have:(p:Á)≠0:=by linarith
   field_simp;ring
  rw[e2]
  have:0<=1/(p:Á):=by positivity
  have:0<=1/((p:Á)*(p-1)):=by
   apply div_nonneg (by norm_num);nlinarith
  linarith
 ·have b2:p≠2:=by rintro rfl;exact h hm
  have:3<=p:=by have:=a1.two_le;omega
  have a2:(3:Á)<=p:=by exact_mod_cast this
  have e:(1-2/(p:Á))⁻¹=1+2/((p:Á)-2):=by
   have:(p:Á)-2≠0:=by linarith
   field_simp;ring
  rw[e]
  refine(𝒸 _).trans' (add_comm _ _).le|>.trans (𝒧.2 ?_)
  have e2:2/((p:Á)-2)=2*(1/p)+4/((p:Á)*(p-2)):=by
   have:(p:Á)-2≠0:=by linarith
   have:(p:Á)≠0:=by linarith
   field_simp;ring
  rw[e2]
  have:4/((p:Á)*(p-2))<=8*(1/((p:Á)*(p-1))):=by
   rw[mul_one_div,div_le_div_iff₀ (by nlinarith) (by nlinarith)]
   nlinarith
  linarith
theorem m8 (B K:Á) (hK:0<=K)
  (hM:∀x:Á,2<=x->
   |(∑p∈𝒦 0 ⌊x⌋₊ with p.Prime,(1/p:Á))-𝒜 (𝒜 x)-B|
    <=K/𝒜 x):
  ∃K':Á,0<=K'/\∀m:ℕ,2∣m->∀w y:Á,2<=w->w<=y->
   ∏p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1-hp m p)⁻¹<=
    (𝒜 y/𝒜 w)^2*(1+K'/𝒜 w):=by
 set c:=4*K+66 with hc
 set T:=c/𝒜 2 with hT
 have e4:0<𝒜 2:=𝒩 (by norm_num)
 refine⟨c*𝒝 T,by positivity,fun m hm w y hw b3=> ?_⟩
 have f1:𝒜 2<=𝒜 w:=𝒤 (by norm_num) hw
 have b2:0<𝒜 w:=by linarith
 have f2:𝒜 w<=𝒜 y:=𝒤 (by linarith) b3
 have e3:0<𝒜 y:=by linarith
 set F:=(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p)with hF
 have hsum:∑p∈F,(2*(1/(p:Á))+8*(1/((p:Á)*(p-1))))<=
   2*𝒜 (𝒜 y/𝒜 w)+c/𝒜 w:=by
  rw[Ê,←Z,←Z]
  have a1:=lz w y hw b3
  have a2:=er w y hw
  have ey:=hM y (hw.trans b3)
  have ew:=hM w hw
  rw[abs_le]at ey ew
  have d0:𝒜 w<=w:=(𝒳 (by linarith)).trans (by linarith)
  have i1:1/w<=1/𝒜 w:=one_div_le_one_div_of_le b2 d0
  have i2:8/w<=8/𝒜 w:=div_le_div_of_nonneg_left (by norm_num) b2 d0
  have i3:K/𝒜 y<=K/𝒜 w:=div_le_div_of_nonneg_left hK b2 f2
  have f4:𝒜 (𝒜 y/𝒜 w)=𝒜 (𝒜 y)-𝒜 (𝒜 w):=𝔥 e3.ne' b2.ne'
  have:c/𝒜 w=4*(K/𝒜 w)+2*(1/𝒜 w)+8*(8/𝒜 w):=by
   rw[hc];field_simp;ring
  nlinarith
 have d1:∏p∈F,(1-hp m p)⁻¹<=
   (𝒜 y/𝒜 w)^2*𝒝 (c/𝒜 w):=by
  calc∏p∈F,(1-hp m p)⁻¹<=∏p∈F,𝒝 (2*(1/(p:Á))+8*(1/((p:Á)*(p-1)))):=by
       apply prod_le_prod
       ·intro p b1
        simp only[hF,Ä]at b1
        have:=eA m p hm b1.2.1
        have:0<1-hp m p:=by linarith
        positivity
       ·intro p b1
        simp only[hF,Ä]at b1
        exact lG m p hm b1.2.1
   _=𝒝 (∑p∈F,(2*(1/(p:Á))+8*(1/((p:Á)*(p-1))))):=(𝓣 _ _).symm
   _<=𝒝 (2*𝒜 (𝒜 y/𝒜 w)+c/𝒜 w):=𝒧.mpr hsum
   _=_:=by
     rw[𝒻,show 2*𝒜 (𝒜 y/𝒜 w)=
      ((2:ℕ):Á)*𝒜 (𝒜 y/𝒜 w) by norm_num,←𝒺,𝓋 (by positivity)]
 have b4:0<=c/𝒜 w:=by positivity
 have f3:c/𝒜 w<=T:=div_le_div_of_nonneg_left (by positivity) e4 f1
 have d2:𝒝 (c/𝒜 w)<=1+c*𝒝 T/𝒜 w:=by
  have:=kI _ b4
  have h2:c/𝒜 w*𝒝 (c/𝒜 w)<=c/𝒜 w*𝒝 T:=
   À (𝒧.mpr f3) b4
  have h3:c/𝒜 w*𝒝 T=c*𝒝 T/𝒜 w:=by ring
  linarith
 exact d1.trans (À d2 (by positivity))
theorem mj (B K:Á) (hK:0<=K)
  (hM:∀x:Á,2<=x->
   |(∑p∈𝒦 0 ⌊x⌋₊ with p.Prime,(1/p:Á))-𝒜 (𝒜 x)-B|
    <=K/𝒜 x) (w:Á) (hw:2<=w):
  ∏p∈(range ⌈w⌉₊).filter 𝒠,(1-1/(p:Á))<=𝒝 (-B+K/𝒜 2+1/2)/𝒜 w:=by
 have b3:0<𝒜 2:=𝒩 (by norm_num)
 have b4:𝒜 2<=𝒜 w:=𝒤 (by norm_num) hw
 have b1:0<𝒜 w:=by linarith
 have e:=hM w hw
 rw[abs_le]at e
 have a2:2<=⌊w⌋₊:=𝒶 (by exact_mod_cast hw)
 have b2:(𝒦 0 ⌊w⌋₊).filter 𝒠⊆
   insert ⌊w⌋₊ ((range ⌈w⌉₊).filter 𝒠):=by
  intro p hp
  simp only[Ä,mem_Icc,mem_insert,mem_range]at hp⊢
  by_cases a1:(p:Á)<w
  ·exact qo ⟨𝓊.2 a1,hp.2⟩
  ·left
   apply le_antisymm hp.1.2
   exact 𝓱 (le_of_not_gt a1)|>.trans le_rfl|>fun h=>by
    have:(⌊w⌋₊:Á)<=w:=𝒷 (by linarith)
    have:(p:Á)<=⌊w⌋₊:=by exact_mod_cast hp.1.2
    exact_mod_cast(show(⌊w⌋₊:Á)<=p by linarith)
 have d1:∑p∈𝒦 0 ⌊w⌋₊ with p.Prime,(1/p:Á)<=
   1/2+∑p∈(range ⌈w⌉₊).filter 𝒠,(1/p:Á):=by
  calc _<=∑p∈insert ⌊w⌋₊ ((range ⌈w⌉₊).filter 𝒠),(1/p:Á):=
        v b2 (fun _ _ _=>by positivity)
   _<=1/(⌊w⌋₊:Á)+∑p∈(range ⌈w⌉₊).filter 𝒠,(1/p:Á):=by
      by_cases hm:⌊w⌋₊∈(range ⌈w⌉₊).filter 𝒠
      · rw[insert_eq_of_mem hm]
        have:(0:Á)<=1/(⌊w⌋₊:Á):=by positivity
        linarith
      · rw[p4 hm]
   _<=_:=by
     have:(2:Á)<=⌊w⌋₊:=by exact_mod_cast a2
     have:1/(⌊w⌋₊:Á)<=1/2:=one_div_le_one_div_of_le (by norm_num) this
     linarith
 have d0:K/𝒜 w<=K/𝒜 2:=div_le_div_of_nonneg_left hK b3 b4
 calc _<=∏p∈(range ⌈w⌉₊).filter 𝒠,𝒝 (-(1/(p:Á))):=by
       apply prod_le_prod
       ·intro p hp
        simp only[Ä]at hp
        have:(2:Á)<=p:=by exact_mod_cast hp.2.two_le
        rw[sub_nonneg,div_le_one (by linarith)];linarith
       ·intro p _
        have:=𝒸 (-(1/(p:Á)))
        linarith
  _=𝒝 (-∑p∈(range ⌈w⌉₊).filter 𝒠,(1/p:Á)):=by
    rw[←𝓣,sum_neg_distrib]
  _<=𝒝 (-𝒜 (𝒜 w)+(-B+K/𝒜 2+1/2)):=
    𝒧.2 (by linarith)
  _=_:=by
    rw[𝒻,𝔃,𝓋 b1];ring
theorem mn (m:ℕ) (hm:m≠0) (w:Á):
  ∏p∈(range ⌈w⌉₊).filter 𝒠,(1-hp m p)<=
   G m*(∏p∈(range ⌈w⌉₊).filter 𝒠,(1-1/(p:Á)))^2:=by
 set P:=(range ⌈w⌉₊).filter 𝒠 with hP
 have a2:∀p∈P,(2:Á)<=p:=fun p hp=>by
  simp only[hP,Ä]at hp;exact_mod_cast hp.2.two_le
 calc∏p∈P,(1-hp m p)<=∏p∈P,((1-1/(p:Á))^2*
    (if p∣m then(p:Á)/(p-1)else 1)):=by
      apply prod_le_prod
      ·intro p a1
       have h2:=a2 p a1
       unfold hp;split_ifs
       ·rw[sub_nonneg,div_le_one (by linarith)];linarith
       ·rw[sub_nonneg,div_le_one (by linarith)];linarith
      ·intro p a1
       have h2:=a2 p a1
       unfold hp;split_ifs
       ·have:(p:Á)-1≠0:=by linarith
        have:(p:Á)≠0:=by linarith
        apply le_of_eq;field_simp
       ·have:(p:Á)≠0:=by linarith
        rw[mul_one]
        have:(1-1/(p:Á))^2=1-2/p+1/(p:Á)^2:=by field_simp;ring
        rw[this]
        have:0<=1/(p:Á)^2:=by positivity
        linarith
  _=(∏p∈P,(1-1/(p:Á)))^2*∏p∈P.filter (· ∣m),((p:Á)/(p-1)):=by
    rw[Đ,prod_pow];congr 1;exact(prod_filter _ _).symm
  _<=(∏p∈P,(1-1/(p:Á)))^2*G m:=by
    apply À _ (sq_nonneg _)
    unfold G
    apply prod_le_prod_of_subset_of_one_le
    ·intro p a1
     simp only[hP,Ä]at a1
     exact 𝓓.2 ⟨a1.1.2,a1.2,hm⟩
    ·intro p a1
     have:=a2 p (mem_filter.1 a1).1
     apply div_nonneg<;>linarith
    ·intro p a1 _
     have:(2:Á)<=p:=by exact_mod_cast(𝒡 a1).two_le
     rw[le_div_iff₀ (by linarith)];linarith
  _=_:=mul_comm _ _
theorem mm (M:ℕ):∑m∈Icc 1 M,G m/m<=𝒝 4*(1+𝒜 M):=by
 set P:=(range ⌈((M:Á)+1)⌉₊).filter (fun p:ℕ=>p.Prime/\(2:Á)<=p)with hP
 have hG:∀m,G m/m=∑T∈m.primeFactors.powerset,(∏p∈T,(1/((p:Á)-1)))/m:=by
  intro m
  unfold G
  rw[←sum_div,←ŋ]
  congr 1
  apply đ rfl
  intro p hp
  have:(2:Á)<=p:=by exact_mod_cast(𝒡 hp).two_le
  have:(p:Á)-1≠0:=by linarith
  field_simp;ring
 rw[Ã rfl (fun m _=>hG m)]
 rw[𝔷 (t':=P.powerset)
  (s':=fun T=>(Icc 1 M).filter (fun m=>T⊆m.primeFactors))]
 swap
 ·intro m T
  simp only[mem_Icc,mem_powerset,Ä]
  constructor
  ·rintro⟨hm,hT⟩
   refine⟨⟨hm,hT⟩,fun p hp=> ?_⟩
   have b4:=hT hp
   have d0:=𝒡 b4
   have:p<= m:=𝓮 (by omega) (𝒯 b4)
   simp only[hP,Ä,mem_range]
   refine⟨𝓊.2 ?_,d0,by exact_mod_cast d0.two_le⟩
   have:(p:Á)<=M:=by exact_mod_cast this.trans hm.2
   linarith
  ·rintro⟨h1,_⟩;exact h1
 have e4:=lF M
 have d1:∀T∈P.powerset,∑m∈(Icc 1 M).filter (fun m=>T⊆m.primeFactors),
   (∏p∈T,(1/((p:Á)-1)))/m<=
   (∏p∈T,(1/(((p:Á)-1)*p)))*(1+𝒜 M):=by
  intro T hT
  rw[mem_powerset]at hT
  have b1:∀p∈T,p.Prime:=fun p hp=>by
   have:=hT hp;simp only[hP,Ä]at this;exact this.2.1
  set d:=∏p∈T,p with hd
  have a1:0<d:=Ĭ fun p hp=>(b1 p hp).pos
  have f1:(0:Á)<d:=by exact_mod_cast a1
  have ew:0<=∏p∈T,(1/((p:Á)-1)):=ñ fun p hp=>by
   have:(2:Á)<=p:=by exact_mod_cast(b1 p hp).two_le
   apply div_nonneg (by norm_num);linarith
  set S:=(Icc 1 M).filter (fun m=>T⊆m.primeFactors)with hS
  have a2:∀m∈S,d∣m:=by
   intro m hm
   simp only[hS,Ä]at hm
   exact 𝔿 m (fun p hp=>(b1 p hp).prime)
    (fun p hp=>𝒯 (hm.2 hp))
  have d2:∑m∈S,(1/(m:Á))<=(1/(d:Á))*(1+𝒜 M):=by
   have e1:∑m∈S,(1/(m:Á))=∑m∈S,(1/(d:Á))*(1/((m/d:ℕ):Á)):=by
    apply Ã rfl;intro m hm
    obtain⟨k,hk⟩:=a2 m hm
    have ey:m/d=k:=by rw[hk,𝒹 _ a1]
    rw[ey,hk];push_cast;field_simp
   have hinj:𝔞 (fun m:ℕ=>m/d) S:=by
    intro a ha b hb hab
    simp only at hab
    obtain⟨ka,b2⟩:=a2 a ha
    obtain⟨kb,b3⟩:=a2 b hb
    rw[b2,b3,𝒹 _ a1,𝒹 _ a1]at hab
    rw[b2,b3,hab]
   rw[e1,←Z]
   apply À _ (by positivity)
   rw[←ü (f:=fun k:ℕ=>1/(k:Á)) hinj]
   refine le_trans ?_ e4
   apply v
   ·intro k hk
    simp only[mem_image]at hk
    obtain⟨m,hm,rfl⟩:=hk
    obtain⟨j,hj⟩:=a2 m hm
    simp only[hS,Ä,mem_Icc]at hm
    rw[hj,𝒹 _ a1]
    simp only[mem_Icc]
    have:j≠0:=by rintro rfl;simp at hj;omega
    constructor
    ·omega
    ·have:j<=d*j:=Nat.le_mul_of_pos_left j a1
     omega
   ·intros;positivity
  calc∑m∈S,(∏p∈T,(1/((p:Á)-1)))/m
    =(∏p∈T,(1/((p:Á)-1)))*∑m∈S,(1/(m:Á)):=by
       rw[Z];apply Ã rfl;intros;ring
   _<=(∏p∈T,(1/((p:Á)-1)))*((1/(d:Á))*(1+𝒜 M)):=
     À d2 ew
   _=_:=by
     rw[←mul_assoc];congr 1
     rw[hd];push_cast
     rw[one_div (∏p∈T,(p:Á)),←Ŭ,←Đ]
     apply đ rfl;intro p hp
     have:(2:Á)<=p:=by exact_mod_cast(b1 p hp).two_le
     have:(p:Á)-1≠0:=by linarith
     have:(p:Á)≠0:=by linarith
     field_simp
 calc _<=∑T∈P.powerset,(∏p∈T,(1/(((p:Á)-1)*p)))*(1+𝒜 M):=
       H d1
  _=(∏p∈P,(1+1/(((p:Á)-1)*p)))*(1+𝒜 M):=by
    rw[←z,ŋ]
  _<=𝒝 4*(1+𝒜 M):=by
    have e3:0<=1+𝒜 M:=by
     rcases 𝓲 M with h | h
     ·rw[h];simp
     ·have:(1:Á)<=M:=by exact_mod_cast h
      linarith[𝒿 this]
    apply Â _ e3
    calc∏p∈P,(1+1/(((p:Á)-1)*p))
      <=∏p∈P,𝒝 (1/((p:Á)*(p-1))):=by
         apply prod_le_prod
         ·intro p hp
          simp only[hP,Ä]at hp
          have:=hp.2.2
          have:0<=1/(((p:Á)-1)*p):=by apply div_nonneg (by norm_num);nlinarith
          linarith
         ·intro p _
          rw[mul_comm ((p:Á)-1)]
          linarith[𝒸 (1/((p:Á)*(p-1)))]
     _=𝒝 (∑p∈P,(1/((p:Á)*(p-1)))):=(𝓣 _ _).symm
     _<=𝒝 4:=by
        apply 𝒧.2
        have:=er 2 ((M:Á)+1) le_rfl
        linarith
theorem eH (A T:Ç ℕ) (g:ℕ->ℕ):
  ∑k∈T,((A.filter (fun n=>g n=k)).card:Á)=((A.filter (fun n=>g n∈T)).card:Á):=by
 have a1:((A.filter (fun n=>g n∈T)):Set ℕ).MapsTo g T:=by
  intro n hn;simp only[Ě,𝓜]at hn;exact hn.2
 rw[oq a1]
 push_cast
 apply Ã rfl
 intro k hk
 congr 2
 ext n;simp only[Ä]
 constructor
 ·rintro⟨h1,h2⟩;exact⟨⟨h1,h2▸hk⟩,h2⟩
 ·rintro⟨⟨h1,_⟩,h2⟩;exact⟨h1,h2⟩
theorem ml (B K:Á) (hK:0<=K)
  (hM:∀x:Á,2<=x->
   |(∑p∈𝒦 0 ⌊x⌋₊ with p.Prime,(1/p:Á))-𝒜 (𝒜 x)-B|
    <=K/𝒜 x) (K':Á)
  (ey:∀m:ℕ,2∣m->∀w y:Á,2<=w->w<=y->
   ∏p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1-hp m p)⁻¹<=
    (𝒜 y/𝒜 w)^2*(1+K'/𝒜 w))
  (z:Á)
  (f5:∀(N:ℕ) (a h:ℕ->Á) (X D:Á),
   (∀n,0<=a n)->0<=X->(∀p:ℕ,p.Prime->0<=h p/\h p<1)->
   (∀d:ℕ,Squarefree d->h d=∏p∈d.primeFactors,h p)->
   (∀w y:Á,2<=w->w<=y->y<=z->
    ∏p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1-h p)⁻¹<=
     (𝒜 y/𝒜 w)^2*(1+K'/𝒜 w))->
   (z^((39:Á)/5)<=D->
    ∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n<=
     7/4*X*∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)+
     2*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
      3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d|)/\
   (z^((31:Á)/2)<=D->
    99/100*X*∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)-
     2*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
      3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d| <=
     ∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n))
  (ew:2<=z) (m:ℕ) (e3:2∣m) (d2:m≠0) (x:ℕ) (D:Á)
  (hD:z^((39:Á)/5)<=D):
  (((Icc 1 x).filter (fun l:ℕ=>l.Prime/\(m*l+1).Prime/\z<=l)).card:Á)<=
   7/4*x*(G m*(𝒝 (-B+K/𝒜 2+1/2)/𝒜 z)^2)+
    4*D*(𝒝 (12*(B+K/𝒜 2))*𝒜 z^12):=by
 set g:ℕ->ℕ:=fun n=>n*(m*n+1)with hg
 set N:=g x with hN
 set a:ℕ->Á:=fun k=>(((Icc 1 x).filter (fun n=>g n=k)).card:Á)with ha
 set h:ℕ->Á:=fun d=>∏p∈d.primeFactors,hp m p with hh
 have b1:∀p,p.Prime->h p=hp m p:=by
  intro p a2;simp only[hh];rw[a2.primeFactors,prod_singleton]
 have f1:0<=D:=(𝓂 (by linarith) _).trans hD
 obtain⟨b2,-⟩:=f5 N a h x D (fun n=>by positivity) (by positivity)
  (fun p a2=>by rw[b1 p a2];exact eA m p e3 a2)
  (fun d _=>đ rfl (fun p a1=>(b1 p (𝒡 a1)).symm))
  (fun w y hw h0 _=>by
   rw[đ rfl (fun p a1=>by rw[b1 p (mem_filter.1 a1).2.1])]
   exact ey m e3 w y hw h0)
 have b2:=b2 hD
 have b3:∀n,n<=x-> g n<=N:=fun n hn=>by
  simp only[hN,hg]
  exact 𝔤 hn (ĩ (𝓭 m hn) 1)
 have b4:∀n,1<=n->1<=g n:=fun n hn=>by
  simp only[hg];exact 𝓈.2 (mul_ne_zero (by omega) (by omega))
 have hL:(((Icc 1 x).filter (fun l:ℕ=>l.Prime/\(m*l+1).Prime/\z<=l)).card:Á)<=
   ∑k∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a k:=by
  simp only[ha]
  rw[eH]
  apply 𝔈.2
  apply card_le_card
  intro l hl
  simp only[Ä,mem_Icc]at hl⊢
  obtain⟨⟨d0,d1⟩,f3,f4,h4⟩:=hl
  refine⟨⟨d0,d1⟩,⟨b4 l d0,b3 l d1⟩,fun p a2 e4=> ?_⟩
  simp only[hg]at e4
  rcases(𝓗 a2).1 e4 with h1 | h1
  ·rw[(𝒽 a2 f3).1 h1];exact h4
  ·rw[(𝒽 a2 f4).1 h1]
   have:(l:Á)<=((m*l+1:ℕ):Á):=by
    exact_mod_cast(show l<= m*l+1 by nlinarith[𝓈.2 d2])
   linarith
 have hV:∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)<=
   G m*(𝒝 (-B+K/𝒜 2+1/2)/𝒜 z)^2:=by
  rw[đ rfl (fun p a1=>by rw[b1 p (mem_filter.1 a1).2])]
  refine(mn m d2 z).trans (À ?_ ?_)
  ·apply pow_le_pow_left₀ _ (mj B K hK hM z ew)
   apply ñ;intro p a1
   have:(2:Á)<=p:=by exact_mod_cast(mem_filter.1 a1).2.two_le
   rw[sub_nonneg,div_le_one (by linarith)];linarith
  ·unfold G;apply ñ;intro p a1
   have:(2:Á)<=p:=by exact_mod_cast(𝒡 a1).two_le
   apply div_nonneg<;>linarith
 have hR:∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
   3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-x*h d| <=
   2*D*(𝒝 (12*(B+K/𝒜 2))*𝒜 z^12):=by
  calc _<=∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
     2*D*((12:Á)^d.primeFactors.card/d):=by
        apply H
        intro d hd
        simp only[Ä,mem_Icc]at hd
        have h5:(1:Á)<=d:=by exact_mod_cast hd.1.1
        have h6:(d:Á)<=D:=(𝔡 f1).mp hd.1.2
        have hA:(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)=
           (((Icc 1 x).filter (fun n=>d∣n*(m*n+1))).card:Á):=by
         simp only[ha];rw[eH]
         congr 2;ext n;simp only[Ä,mem_Icc]
         constructor
         · rintro⟨h1,_,h3⟩;exact⟨h1,h3⟩
         · rintro⟨h1,h3⟩;exact⟨h1,⟨b4 n h1.1,b3 n h1.2⟩,h3⟩
        have f2:h d=∏p∈d.primeFactors,((if p∣m then 1 else 2)/(p:Á)):=by
         simp only[hh,hp]
        rw[hA,f2]
        have hE:=lJ m x d hd.2.1
        set w:=d.primeFactors.card
        calc(3:Á)^w*|_| <=3^w*(2*2^w):=À hE (by positivity)
         _=2*6^w:=by rw[show(6:Á)=3*2 by norm_num,mul_pow];ring
         _<=2*12^w:=by gcongr;norm_num
         _<=2*D*((12:Á)^w/d):=by
            rw[mul_div_assoc',le_div_iff₀ (by linarith)]
            have:(0:Á)<=12^w:=by positivity
            nlinarith
   _=2*D*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
     ((12:Á)^d.primeFactors.card/d):=by rw[Z]
   _<=2*D*∏p∈(range ⌈z⌉₊).filter 𝒠,(1+12/(p:Á)):=
     À (lu z _) (by positivity)
   _<=_:=À (la B K hK hM z ew) (by positivity)
 have h8:(0:Á)<=x:=by positivity
 calc _<=_:=hL
  _<=_:=b2
  _<=7/4*x*(G m*(𝒝 (-B+K/𝒜 2+1/2)/𝒜 z)^2)+
    2*(2*D*(𝒝 (12*(B+K/𝒜 2))*𝒜 z^12)):=by
    gcongr
  _=_:=by ring
theorem eB (m:ℕ):0<=G m:=by
 unfold G;apply ñ;intro p a1
 have:(2:Á)<=p:=by exact_mod_cast(𝒡 a1).two_le
 apply div_nonneg<;>linarith
set_option maxHeartbeats 4000000 in
theorem glue
  (hS:∀K:Á,0<=K->∃ew:Á,∀z:Á,ew<=z->∀(N:ℕ) (a h:ℕ->Á) (X D:Á),
   (∀n,0<=a n)->0<=X->(∀p:ℕ,p.Prime->0<=h p/\h p<1)->
   (∀d:ℕ,Squarefree d->h d=∏p∈d.primeFactors,h p)->
   (∀w y:Á,2<=w->w<=y->y<=z->
    ∏p∈(range ⌈y⌉₊).filter (fun p:ℕ=>p.Prime/\w<=p),(1-h p)⁻¹<=
     (𝒜 y/𝒜 w)^2*(1+K/𝒜 w))->
   (z^((39:Á)/5)<=D->
    ∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n<=
     7/4*X*∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)+
     2*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
      3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d|)/\
   (z^((31:Á)/2)<=D->
    99/100*X*∏p∈(range ⌈z⌉₊).filter 𝒠,(1-h p)-
     2*∑d∈(Icc 1 ⌊D⌋₊).filter (fun d:ℕ=>Squarefree d/\∀p∈d.primeFactors,p<z),
      3^d.primeFactors.card*|(∑n∈(Icc 1 N).filter (fun n:ℕ=>d∣n),a n)-X*h d| <=
     ∑n∈(Icc 1 N).filter (fun n:ℕ=>∀p:ℕ,p.Prime->p∣n->z<=p),a n))
  (mH:∃B K:Á,0<=K/\∀x:Á,2<=x->
   |(∑p∈𝒦 0 ⌊x⌋₊ with p.Prime,(1/p:Á))-𝒜 (𝒜 x)-B|
    <=K/𝒜 x):
  ∃α:Á,0<α/\α<1/\∃ew:Á,∀z:Á,ew<=z->
   z^((1+α)/2)<=(((Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\z/2<q/\
    ∀ℓ:ℕ,ℓ.Prime->ℓ∣q-1->(ℓ:Á)<=z^α)).card:Á):=by
 obtain⟨B,K,hK,hM⟩:=mH
 obtain⟨K',hZ,i1⟩:=m8 B K hK hM
 obtain⟨d1,mN⟩:=hS K' hZ
 obtain⟨f4,mI⟩:=m9
 set E:=𝒝 (-B+K/𝒜 2+1/2)with hE
 set a2:=𝒝 (12*(B+K/𝒜 2))with n2
 have hN:0<a2:=𝒲 _
 set A0:=7/4*(E*128)^2 with l2
 have n0:0<=A0:=by positivity
 set A1:=A0*𝒝 4 with mz
 have n1:0<=A1:=by positivity
 set α:Á:=1-1/(40*(A1+1))with mQ
 have n6:0<1/(40*(A1+1)):=by positivity
 have mZ:1/(40*(A1+1))<=1/40:=by
  rw[div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
 have ih:α<1:=by linarith
 have n5:39/40<=α:=by linarith
 have hH:A1*(1-α)<=1/40:=by
  rw[mQ,sub_sub_cancel,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
 refine⟨α,by linarith,ih, ?_⟩
 have k2:=(isLittleO_log_rpow_rpow_atTop (13:Á) (show(0:Á)<3/8 by norm_num)).bound
  (show(0:Á)<1/(160*a2) by positivity)
 have ka:=(isLittleO_log_rpow_rpow_atTop (1:Á) (show(0:Á)<(1-α)/2 by linarith)).bound
  (show(0:Á)<1/40 by norm_num)
 obtain⟨f5,hX⟩:=𝓠.1 k2
 obtain⟨h3,hY⟩:=𝓠.1 ka
 refine⟨max (max (max f4 ((max d1 2)^128)) (max f5 h3)) (max (𝒝 (40*A1)) 16), ?_⟩
 intro z hz
 have hB:f4<=z:=le_trans (by simp) hz
 have hA:(max d1 2)^128<=z:=le_trans (by simp) hz
 have hC:f5<=z:=le_trans (by simp) hz
 have hF:h3<=z:=le_trans (by simp) hz
 have hU:𝒝 (40*A1)<=z:=le_trans (by simp) hz
 have n4:16<=z:=le_trans (by simp) hz
 have a1:0<z:=by linarith
 have e3:1<=z:=by linarith
 set L:=𝒜 z with hL
 have ey:0<L:=𝒩 (by linarith)
 have mF:40*A1<=L:=by
  rw[hL,←𝓵 (40*A1)];exact 𝒤 (𝒲 _) hU
 set w:=z^((1:Á)/128)with hw
 have hn:max d1 2<=w:=by
  have h0:(0:Á)<= max d1 2:=by positivity
  have:=𝔒 (by positivity) hA (show(0:Á)<=1/128 by norm_num)
  rw[show((1:Á)/128)=((128:ℕ):Á)⁻¹ by norm_num,𝕘 h0 (by norm_num)]at this
  rw[hw,show((1:Á)/128)=((128:ℕ):Á)⁻¹ by norm_num];exact this
 have hv:d1<=w:=le_trans (le_max_left _ _) hn
 have mO:2<=w:=le_trans (le_max_right _ _) hn
 have hQ:𝒜 w=L/128:=by rw[hw,𝓛 a1];ring
 set D:=z^((1:Á)/8)with mU
 have hD:w^((39:Á)/5)<=D:=by
  rw[hw,←𝕖 a1.le]
  exact 𝒴 e3 (by norm_num)
 have mP:∀t:Á,1/128<=t->w<=z^t:=fun t ht=>𝒴 e3 ht
 set R0:=4*a2*D*L^12 with d2
 have mL:∀m:ℕ,2∣m->m≠0->
   (((Icc 1 ⌊z/m⌋₊).filter (fun l:ℕ=>l.Prime/\(m*l+1).Prime/\w<=l)).card:Á)<=
    A0*z/L^2*(G m/m)+R0:=by
  intro m mK h8
  have h:=ml B K hK hM K' i1 w (mN w hv) mO m mK h8 ⌊z/m⌋₊ D hD
  have n9:(0:Á)< m:=by exact_mod_cast 𝓆 h8
  have hx:((⌊z/m⌋₊:ℕ):Á)<=z/m:=𝒷 (by positivity)
  have n7:=eB m
  rw[hQ]at h
  have e1:7/4*((⌊z/m⌋₊:ℕ):Á)*(G m*(E/(L/128))^2)<=
    A0*z/L^2*(G m/m):=by
   have:7/4*((⌊z/m⌋₊:ℕ):Á)*(G m*(E/(L/128))^2)=
     A0/L^2*G m*((⌊z/m⌋₊:ℕ):Á):=by
    rw[l2];field_simp
   rw[this]
   have:A0*z/L^2*(G m/m)=A0/L^2*G m*(z/m):=by ring
   rw[this]
   exact À hx (by positivity)
  have e2:4*D*(a2*(L/128)^12)<=R0:=by
   rw[d2]
   have:(L/128)^12<=L^12:=pow_le_pow_left₀ (by positivity) (by linarith) 12
   have mE:0<=D:=by positivity
   nlinarith[À this (mul_nonneg mE hN.le)]
  linarith
 set M:=⌊z^(1-α)⌋₊ with mV
 set Ev:=(Icc 1 M).filter (fun m=>2∣m)with h5
 set d0:=(Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\z/2<q/\
   ¬∀ℓ:ℕ,ℓ.Prime->ℓ∣q-1->(ℓ:Á)<=z^α)with hBad
 set f2:=(Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\z/2<q/\
   ∀ℓ:ℕ,ℓ.Prime->ℓ∣q-1->(ℓ:Á)<=z^α)with hGood
 set W:=(Iic ⌊z⌋₊).filter (fun q:ℕ=>q.Prime/\z/2<q)with hW
 have i3:z^α*z^(1-α)=z:=by
  rw[←𝓬 a1];simp
 have mY:4<=z^α:=by
  have:z^((1:Á)/2)<=z^α:=𝒴 e3 (by linarith)
  have h4:(4:Á)<=z^((1:Á)/2):=by
   rw[←𝓶,𝔦 (by norm_num) a1.le];linarith
  linarith
 have hJ:d0⊆Ev.biUnion (fun m=>((Icc 1 ⌊z/m⌋₊).filter
   (fun l:ℕ=>l.Prime/\(m*l+1).Prime/\w<=l)).image (fun l=>m*l+1)):=by
  intro q hq
  simp only[hBad,Ä,mem_Iic]at hq
  obtain⟨mM,hl,na,f3⟩:=hq
  push_neg at f3
  obtain⟨l,f1,hO,e4⟩:=f3
  obtain⟨c,hc⟩:=hO
  have nc:(q:Á)<=z:=(𝔈.2 mM).trans (𝒷 a1.le)
  have nb:3<=q:=by
   have:(2:Á)<q:=by linarith
   have:2<q:=by exact_mod_cast this
   omega
  have mJ:l≠2:=by
   rintro rfl;norm_num at e4;linarith
  have i2:q≠2:=by omega
  have hR:=hl.odd_of_ne_two i2
  have kb:2∣c:=by
   have h2:2∣q-1:=by
    obtain⟨k,hk⟩:=hR;omega
   rw[hc]at h2
   rcases(𝓗 𝔧).1 h2 with h | h
   ·exact absurd ((𝒽 𝔧 f1).1 h).symm mJ
   ·exact h
  have h6:c≠0:=by rintro rfl;simp at hc;omega
  have hh:q=c*l+1:=by rw[mul_comm];omega
  have n3:(l:Á)*c<=z:=by
   have:((l*c:ℕ):Á)<=q:=by exact_mod_cast(show l*c<=q by omega)
   push_cast at this;linarith
  have n8:(1:Á)<=c:=by exact_mod_cast 𝓈.2 h6
  simp only[mem_biUnion,mem_image,Ä,mem_Icc,h5]
  refine⟨c,⟨⟨𝓈.2 h6, ?_⟩,kb⟩,l,⟨⟨f1.one_lt.le, ?_⟩,f1, ?_, ?_⟩,hh.symm⟩
  ·apply 𝒶
   have h1:(c:Á)*z^α<=c*l:=À e4.le (by linarith)
   have h2:(c:Á)*z^α<=z^α*z^(1-α):=by rw[i3];linarith
   have hV:0<z^α:=by linarith
   exact le_of_mul_le_mul_left (by rw[mul_comm];exact h2) hV
  ·apply 𝒶
   rw[le_div_iff₀ (by linarith)];linarith
  ·rw[←hh];exact hl
  ·exact(mP α (by linarith)).trans e4.le
 have hu:(d0.card:Á)<=∑m∈Icc 1 M,(A0*z/L^2*(G m/m)+R0):=by
  calc(d0.card:Á)<=((Ev.biUnion (fun m=>((Icc 1 ⌊z/m⌋₊).filter
     (fun l:ℕ=>l.Prime/\(m*l+1).Prime/\w<=l)).image (fun l=>m*l+1))).card:Á):=by
       exact_mod_cast card_le_card hJ
   _<=∑m∈Ev,((((Icc 1 ⌊z/m⌋₊).filter
     (fun l:ℕ=>l.Prime/\(m*l+1).Prime/\w<=l)).image (fun l=>m*l+1)).card:Á):=by
     exact_mod_cast qZ
   _<=∑m∈Ev,((((Icc 1 ⌊z/m⌋₊).filter
     (fun l:ℕ=>l.Prime/\(m*l+1).Prime/\w<=l))).card:Á):=by
     apply H;intro m _;exact_mod_cast card_image_le
   _<=∑m∈Ev,(A0*z/L^2*(G m/m)+R0):=by
     apply H;intro m hm
     simp only[h5,Ä,mem_Icc]at hm
     exact mL m hm.2 (by omega)
   _<=_:=by
     apply v (ð _ _)
     intro m _ _
     have:=eB m
     have:0<=R0:=by positivity
     positivity
 have hT:=mm M
 have mG:(M:Á)<=z^(1-α):=𝒷 (by positivity)
 have mS:z^(1-α)<=z^((1:Á)/2):=𝒴 e3 (by linarith)
 have mX:𝒜 M<=(1-α)*L:=by
  rcases 𝓲 M with h0 | h0
  ·rw[h0];simp only[Ű,𝕛]
   have:0<=1-α:=by linarith
   positivity
  ·have:(1:Á)<=M:=by exact_mod_cast h0
   calc 𝒜 M<=𝒜 (z^(1-α)):=𝒤 (by linarith) mG
    _=(1-α)*L:=𝓛 a1 _
 have mT:(d0.card:Á)<=A1*z/L^2+A1*(1-α)*(z/L)+z^((1:Á)/2)*R0:=by
  refine hu.trans ?_
  rw[Ê,←Z,ê,𝔫,nsmul_eq_mul]
  have d2:0<=R0:=by positivity
  have t1:A0*z/L^2*∑m∈Icc 1 M,G m/m<=A0*z/L^2*(𝒝 4*(1+(1-α)*L)):=by
   apply À _ (by positivity)
   exact hT.trans (À (by linarith) (𝒲 _).le)
  have t2:((M+1-1:ℕ):Á)*R0<=z^((1:Á)/2)*R0:=by
   apply Â _ d2
   simp only[𝔓];linarith
  have e:A0*z/L^2*(𝒝 4*(1+(1-α)*L))=
    A1*z/L^2+A1*(1-α)*(z/L):=by
   rw[mz];field_simp
  linarith
 have b1:A1*z/L^2<=z/(40*L):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)]
  have l1:=À mF (mul_nonneg a1.le ey.le)
  have e1:A1*z*(40*L)=z*L*(40*A1):=by ring
  have e2:z*L^2=z*L*L:=by ring
  rw[e1,e2];exact l1
 have b2:A1*(1-α)*(z/L)<=z/(40*L):=by
  have:z/(40*L)=1/40*(z/L):=by field_simp
  rw[this];exact Â hH (by positivity)
 have b3:z^((1:Á)/2)*R0<=z/(40*L):=by
  have h:=hX z hC
  rw[𝒰,𝒰,abs_of_nonneg (𝓂 ey.le _),
   abs_of_nonneg (𝓂 a1.le _),show(13:Á)=((13:ℕ):Á) by norm_num,𝔑]at h
  have hr:z^((1:Á)/2)*D*z^((3:Á)/8)=z:=by
   show z^((1:Á)/2)*z^((1:Á)/8)*z^((3:Á)/8)=z
   rw[←𝓬 a1,←𝓬 a1];norm_num
  rw[le_div_iff₀ (by positivity),d2]
  have hp:0<=z^((1:Á)/2)*D:=by positivity
  have:=À h (mul_nonneg hp (by positivity:(0:Á)<=160*a2))
  have e1:z^((1:Á)/2)*(4*a2*D*L^12)*(40*L)=
    z^((1:Á)/2)*D*(160*a2)*L^13:=by ring
  have e2:z^((1:Á)/2)*D*(160*a2)*(1/(160*a2)*z^((3:Á)/8))=z:=by
   calc _=z^((1:Á)/2)*D*z^((3:Á)/8):=by field_simp
    _=z:=hr
  rw[e1];linarith
 have b4:z^((1+α)/2)<=z/(40*L):=by
  have h:=hY z hF
  rw[𝒰,𝒰,𝔣,abs_of_nonneg ey.le,
   abs_of_nonneg (𝓂 a1.le _)]at h
  have hr:z^((1+α)/2)*z^((1-α)/2)=z:=by
   rw[←𝓬 a1];ring_nf;simp
  rw[le_div_iff₀ (by positivity)]
  have:=À h (𝓂 a1.le ((1+α)/2))
  nlinarith
 have mR:(W.card:Á)<=f2.card+d0.card:=by
  have:W⊆f2∪d0:=by
   intro q hq
   simp only[hW,hGood,hBad,Ä,mem_union]at hq⊢
   by_cases h:∀ℓ:ℕ,ℓ.Prime->ℓ∣q-1->(ℓ:Á)<=z^α
   ·exact q3 ⟨hq.1,hq.2.1,hq.2.2,h⟩
   ·exact qo ⟨hq.1,hq.2.1,hq.2.2,h⟩
  exact_mod_cast(card_le_card this).trans (card_union_le _ _)
 have mW:=mI z hB
 have:z/(10*L)=4*(z/(40*L)):=by field_simp;ring
 linarith
end eG
theorem kE:OMA.bF.H2:=
 eG.glue eJ.mb ek.eg.jf
end
section
section
open scoped Classical
open Finset
namespace eu.ea
variable {ι:Type*} [DecidableEq ι]
noncomputable def af (g:ι->Á) (p:ι):Á:=g p/(1-g p)
noncomputable def a7 (g:ι->Á) (D:Ç (Ç ι)):Á:=
 ∑S∈D,∏p∈S,af g p
noncomputable def aL (g:ι->Á) (D:Ç (Ç ι)) (S:Ç ι):Á:=
 (-1)^S.card*(∏p∈S,(g p)⁻¹)/a7 g D*∑T∈D with S⊆T,∏p∈T,af g p
theorem iQ {U T:Ç ι} (a1:U⊆T):
  ∑S∈T.powerset with U⊆S,((-1:Á))^S.card=if T=U then(-1)^U.card else 0:=by
 have h1:∑S∈T.powerset with U⊆S,((-1:Á))^S.card
   =∑V∈(T\U).powerset,(-1:Á)^U.card*(-1)^V.card:=by
  refine Finset.sum_nbij' (fun S=>S\U) (fun V=>U∪V) ?_ ?_ ?_ ?_ ?_
  ·intro S hS
   simp only[Ä,mem_powerset,Ě,qi]at hS⊢
   exact sdiff_subset_sdiff hS.1 le_rfl
  ·intro V hV
   simp only[Ä,mem_powerset,Ě,qi]at hV⊢
   refine⟨union_subset a1 (hV.trans sdiff_subset),subset_union_left⟩
  ·intro S hS
   simp only[Ä,mem_powerset,Ě,qi]at hS
   exact Ŧ hS.2
  ·intro V hV
   simp only[mem_powerset,qi]at hV
   have:Disjoint U V:=by
    rw[disjoint_iff_ne];intro a ha b hb hab;subst hab
    have:=hV hb;simp at this;exact this.2 ha
   exact union_sdiff_cancel_left this
  ·intro S hS
   simp only[Ä,mem_powerset,Ě,qi]at hS
   rw[←pow_add,add_comm,card_sdiff_add_card_eq_card hS.2]
 have h2:∑V∈(T\U).powerset,((-1:Á))^V.card=if T\U= ∅ then 1 else 0:=by
  have:=congrArg (Int.cast:ℤ->Á) (sum_powerset_neg_one_pow_card (x:=T\U))
  push_cast at this
  rw[this]
 rw[h1,←Z,h2]
 have:T\U= ∅ ↔T=U:=by
  constructor
  ·intro h;exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) a1
  ·intro h;subst h;simp
 by_cases hT:T=U
 ·simp[hT]
 ·rw[if_neg (by rwa[this]),if_neg hT,mul_zero]
section Abstract
variable {Q:Ç ι} {g:ι->Á} {D:Ç (Ç ι)}
theorem lS (a1:∀p∈Q,0<g p) (a2:∀p∈Q,g p<1) {p:ι} (hp:p∈Q):
  0<af g p:=div_pos (a1 p hp) (by linarith[a2 p hp])
theorem cC (a1:∀p∈Q,0<g p) (a2:∀p∈Q,g p<1) {S:Ç ι}
  (hS:S⊆Q):0<∏p∈S,af g p:=
 Ĭ fun p hp=>lS a1 a2 (hS hp)
theorem cA (b1:∀p∈Q,0<g p) (b2:∀p∈Q,g p<1)
  (a2:∀S∈D,S⊆Q) (a1: ∅ ∈D):1<= a7 g D:=by
 unfold a7
 have:=single_le_sum (f:=fun S=>∏p∈S,af g p)
  (fun S hS=>(cC b1 b2 (a2 S hS)).le) a1
 simpa using this
theorem ja (a1:∀p∈Q,0<g p) {S:Ç ι} (hS:S⊆Q):
  aL g D S*∏p∈S,g p
   =(-1)^S.card/a7 g D*∑T∈D with S⊆T,∏p∈T,af g p:=by
 unfold aL
 have h:(∏p∈S,(g p)⁻¹)*∏p∈S,g p=1:=by
  rw[←Đ]
  exact Ŵ fun p hp=>inv_mul_cancel₀ (a1 p (hS hp)).ne'
 calc _=(-1)^S.card/a7 g D*(∑T∈D with S⊆T,∏p∈T,af g p)*
    ((∏p∈S,(g p)⁻¹)*∏p∈S,g p):=by ring
  _=_:=by rw[h,mul_one]
theorem lW (d1:∀p∈Q,0<g p) (b3:∀S∈D,S⊆Q)
  (b2:∀S∈D,∀T⊆S,T∈D) (U:Ç ι):
  ∑S∈D with U⊆S,aL g D S*∏p∈S,g p
   =if U∈D then(-1)^U.card*(∏p∈U,af g p)/a7 g D else 0:=by
 set G:=a7 g D
 set hS:Ç ι->Á:=fun T=>∏p∈T,af g p
 have e1:∑S∈D with U⊆S,aL g D S*∏p∈S,g p
   =∑S∈D,∑T∈D,if U⊆S/\S⊆T then(-1)^S.card/G*hS T else 0:=by
  rw[Ì]
  refine Ã rfl fun S b4=> ?_
  by_cases hU:U⊆S
  ·rw[if_pos hU,ja d1 (b3 S b4),Z,Ì]
   refine Ã rfl fun T _=> ?_
   by_cases d0:S⊆T<;>simp[hU,d0,hS,G]
  ·rw[if_neg hU];symm
   exact ĝ fun T _=>by simp[hU]
 rw[e1,î]
 have e2:∀T∈D,(∑S∈D,if U⊆S/\S⊆T then(-1)^S.card/G*hS T else 0)
   =if T=U then(-1)^U.card/G*hS U else 0:=by
  intro T hT
  rw[←Ì]
  by_cases b1:U⊆T
  ·have hf:D.filter (fun S=>U⊆S/\S⊆T)=T.powerset.filter (fun S=>U⊆S):=by
    ext S;simp only[Ä,mem_powerset]
    constructor
    ·rintro⟨_,h1,h2⟩;exact⟨h2,h1⟩
    ·rintro⟨h2,h1⟩;exact⟨b2 T hT S h2,h1,h2⟩
   rw[hf,←z,←sum_div,iQ b1]
   by_cases a1:T=U
   ·subst a1;simp
   ·simp[a1]
  ·have a1:T≠U:=by rintro rfl;exact b1 le_rfl
   rw[if_neg a1]
   refine ĝ fun S a2=> ?_
   simp only[Ä]at a2
   exact absurd (a2.2.1.trans a2.2.2) b1
 rw[Ã rfl e2,pD]
 split_ifs<;>ring
theorem kS (b1:∀p∈Q,0<g p) (b3:∀p∈Q,g p<1) {a1 a2:Ç ι}
  (h₁:a1⊆Q) (h₂:a2⊆Q):
  ∏p∈a1∪a2,g p=(∏p∈a1,g p)*(∏p∈a2,g p)*
   ∑U∈Q.powerset,if U⊆a1/\U⊆a2 then(∏p∈U,af g p)⁻¹ else 0:=by
 have hinv:(∏p∈a1∩a2,g p)⁻¹=∑U∈(a1∩a2).powerset,(∏p∈U,af g p)⁻¹:=by
  rw[←Ŭ]
  have:∀p∈a1∩a2,(g p)⁻¹=1+(af g p)⁻¹:=by
   intro p hp
   have b2:p∈Q:=h₁ (mem_inter.mp hp).1
   have a:=b1 p b2;have b:=b3 p b2
   unfold af;rw[inv_div];field_simp;ring
  rw[đ rfl this,ŋ]
  exact Ã rfl fun U _=>by rw[Ŭ]
 have hsum:∑U∈Q.powerset,(if U⊆a1/\U⊆a2 then(∏p∈U,af g p)⁻¹ else 0)
   =∑U∈(a1∩a2).powerset,(∏p∈U,af g p)⁻¹:=by
  rw[←Ì]
  congr 1
  ext U;simp only[Ä,mem_powerset,subset_inter_iff]
  constructor
  ·exact fun h=>h.2
  ·exact fun h=>⟨h.1.trans h₁,h⟩
 have b4:(∏p∈a1∩a2,g p)≠0:=
  (Ĭ fun p hp=>b1 p (h₁ (mem_inter.mp hp).1)).ne'
 rw[hsum,←hinv,←qG (s₁:=a1) (s₂:=a2)]
 field_simp
theorem kt (b2:∀p∈Q,0<g p) (b3:∀p∈Q,g p<1)
  (b1:∀S∈D,S⊆Q) (d0:∀S∈D,∀T⊆S,T∈D) (d1: ∅ ∈D):
  ∑a1∈D,∑a2∈D,aL g D a1*aL g D a2*∏p∈a1∪a2,g p
   =1/a7 g D:=by
 set G:=a7 g D with hG
 set a:Ç ι->Á:=fun S=>aL g D S*∏p∈S,g p
 set w:Ç ι->Á:=fun U=>(∏p∈U,af g p)⁻¹
 have ew:1<=G:=cA b2 b3 b1 d1
 have e1:∀a1∈D,∀a2∈D,
   aL g D a1*aL g D a2*∏p∈a1∪a2,g p
    =∑U∈Q.powerset,w U*((if U⊆a1 then a a1 else 0)*(if U⊆a2 then a a2 else 0)):=by
  intro a1 h₁ a2 h₂
  rw[kS b2 b3 (b1 _ h₁) (b1 _ h₂),Z,Z]
  refine Ã rfl fun U _=> ?_
  by_cases u1:U⊆a1<;>by_cases u2:U⊆a2<;>simp[u1,u2,a,w]<;>ring
 rw[Ã rfl fun a1 h₁=>Ã rfl fun a2 h₂=>e1 a1 h₁ a2 h₂]
 have b4:∑a1∈D,∑a2∈D,∑U∈Q.powerset,
   w U*((if U⊆a1 then a a1 else 0)*(if U⊆a2 then a a2 else 0))
   =∑U∈Q.powerset,w U*((∑S∈D with U⊆S,a S)*(∑S∈D with U⊆S,a S)):=by
  simp_rw[Ì,qP,Z]
  conv_lhs=>arg 2;ext a1;rw[î]
  rw[î]
 rw[b4]
 have hy:∀U,∑S∈D with U⊆S,a S
   =if U∈D then(-1)^U.card*(∏p∈U,af g p)/G else 0:=
  lW b2 b1 d0
 simp_rw[hy]
 have e3:∀U∈Q.powerset,w U*((if U∈D then(-1)^U.card*(∏p∈U,af g p)/G else 0)*
   (if U∈D then(-1)^U.card*(∏p∈U,af g p)/G else 0))
   =if U∈D then(∏p∈U,af g p)/G^2 else 0:=by
  intro U hU
  split_ifs with d2
  ·have e4:=cC b2 b3 (b1 U d2)
   simp only[w]
   field_simp
   rw[←pow_mul,mul_comm (U.card) 2,pow_mul];simp
  ·simp
 rw[Ã rfl e3,←Ì]
 have:Q.powerset.filter (fun U=>U∈D)=D:=by
  ext U;simp only[Ä,mem_powerset]
  exact⟨fun h=>h.2,fun h=>⟨b1 U h,h⟩⟩
 rw[this,←sum_div]
 change G/G^2=1/G
 field_simp
theorem dG (a2:∀p∈Q,0<g p) (b2:∀p∈Q,g p<1)
  (a1:∀S∈D,S⊆Q) (d0:∀S∈D,∀T⊆S,T∈D) (e3: ∅ ∈D)
  {S:Ç ι} (hS:S∈D):|aL g D S| <=1:=by
 set G:=a7 g D with hG
 set hp:Ç ι->Á:=fun T=>∏p∈T,af g p
 have ew:1<=G:=cA a2 b2 a1 e3
 have b1:=a1 S hS
 have b4:∀T⊆Q,0<=hp T:=fun T hT=>(cC a2 b2 hT).le
 have d1:0<∏p∈S,(g p)⁻¹:=Ĭ fun p h=>inv_pos.mpr (a2 p (b1 h))
 have d2:|aL g D S|
   =(∏p∈S,(g p)⁻¹)*(∑T∈D with S⊆T,hp T)/G:=by
  unfold aL
  rw[abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
   abs_of_pos d1,abs_of_pos (by linarith:(0:Á)<G),
   abs_of_nonneg (Ô fun T hT=>b4 T (a1 T (mem_filter.mp hT).1))]
  ring
 rw[d2,div_le_one (by linarith)]
 have key:∀T∈D.filter (fun T=>S⊆T),
   (∏p∈S,(g p)⁻¹)*hp T=∑W∈S.powerset,hp (W∪(T\S)):=by
  intro T hT
  have e4:=(mem_filter.mp hT).2
  have h1:hp T=hp S*hp (T\S):=by
   simp only[hp];rw[mul_comm,prod_sdiff e4]
  have h2:(∏p∈S,(g p)⁻¹)*hp S=∏p∈S,(1+af g p):=by
   simp only[hp];rw[←Đ]
   refine đ rfl fun p h=> ?_
   have a:=a2 p (b1 h);have b:=b2 p (b1 h)
   have c:1-g p≠0:=by linarith
   unfold af;field_simp;ring
  rw[h1,←mul_assoc,h2,ŋ,z]
  refine Ã rfl fun W hW=> ?_
  simp only[hp]
  rw[prod_union]
  exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
 rw[Z,Ã rfl key,î,←sum_product']
 rw[←ü (s:=S.powerset×ˢ D.filter (fun T=>S⊆T)) (g:=fun x=>x.1∪(x.2\S))
  (f:=hp)]
 ·apply v
  ·intro U hU
   simp only[mem_image,Ų,mem_powerset,Ä]at hU
   obtain⟨⟨W,T⟩,⟨hW,hT,_⟩,rfl⟩:=hU
   exact d0 T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
  ·intro U hU _
   exact b4 U (a1 U hU)
 ·intro x hx y hy b3
  simp only[coe_product,Set.mem_prod,qi,mem_powerset,Ä]at hx hy
  simp only at b3
  have e1:x.1=(x.1∪(x.2\S))∩S:=by
   rw[union_inter_distrib_right,sdiff_inter_self,union_empty,inter_eq_left.mpr hx.1]
  have e2:y.1=(y.1∪(y.2\S))∩S:=by
   rw[union_inter_distrib_right,sdiff_inter_self,union_empty,inter_eq_left.mpr hy.1]
  have f1:x.2=S∪(x.1∪(x.2\S)):=by
   rw[←union_assoc,union_eq_left.mpr hx.1,Ŧ hx.2.2]
  have f2:y.2=S∪(y.1∪(y.2\S)):=by
   rw[←union_assoc,union_eq_left.mpr hy.1,Ŧ hy.2.2]
  exact rW (by rw[e1,e2,b3]) (by rw[f1,f2,b3])
theorem k1 (b1:∀p∈Q,0<g p) (b2:∀p∈Q,g p<1)
  (a2:∀S∈D,S⊆Q) (a1: ∅ ∈D):aL g D ∅ =1:=by
 have b3:1<= a7 g D:=cA b1 b2 a2 a1
 unfold aL
 simp only[card_empty,pow_zero,prod_empty,one_mul,empty_subset,filter_true_of_mem,
  implies_true]
 change 1/a7 g D*a7 g D=1
 field_simp
theorem jb {α:Type*} (A:Ç α) (E:α->Ç ι)
  (d1:∀p∈Q,0<g p) (d2:∀p∈Q,g p<1)
  (b3:∀S∈D,S⊆Q) (e3:∀S∈D,∀T⊆S,T∈D) (b4: ∅ ∈D)
  (X:Á) (r:Ç ι->Á)
  (hr:∀S⊆Q,((A.filter (fun a=>S⊆E a)).card:Á)=X*∏p∈S,g p+r S):
  ((A.filter (fun a=>Disjoint Q (E a))).card:Á)
   <=X/a7 g D+∑b1∈D,∑b2∈D,|r (b1∪b2)| :=by
 set lam:=aL g D
 have step1:((A.filter (fun a=>Disjoint Q (E a))).card:Á)
   <=∑a∈A,(∑S∈D,if S⊆E a then lam S else 0)^2:=by
  rw[ps];push_cast
  refine H fun a _=> ?_
  split_ifs with hd
  ·have:(∑S∈D,if S⊆E a then lam S else 0)=lam ∅ :=by
    have e:=pD D ∅ lam
    rw[if_pos b4]at e
    rw[←e]
    refine Ã rfl fun S hS=> ?_
    by_cases d0:S= ∅
    ·subst d0;simp
    ·have:¬S⊆E a:=by
      intro h
      apply d0
      exact subset_empty.mp fun x hx=>
        (disjoint_left.mp hd (b3 S hS hx) (h hx)).elim
     simp[this,d0,sK d0]
   have e1:lam ∅ =1:=k1 d1 d2 b3 b4
   rw[this,e1];norm_num
  ·positivity
 have step2:∑a∈A,(∑S∈D,if S⊆E a then lam S else 0)^2
   =∑b1∈D,∑b2∈D,lam b1*lam b2*
     ((A.filter (fun a=>b1∪b2⊆E a)).card:Á):=by
  simp_rw[sq,qP,ps]
  push_cast
  rw[î]
  refine Ã rfl fun b1 _=> ?_
  rw[î]
  refine Ã rfl fun b2 _=> ?_
  rw[Z]
  refine Ã rfl fun a _=> ?_
  by_cases h1:b1⊆E a<;>by_cases h2:b2⊆E a<;>simp[h1,h2,union_subset_iff]
 have step3:∑b1∈D,∑b2∈D,lam b1*lam b2*
     ((A.filter (fun a=>b1∪b2⊆E a)).card:Á)
   =X*(∑b1∈D,∑b2∈D,lam b1*lam b2*∏p∈b1∪b2,g p)
    +∑b1∈D,∑b2∈D,lam b1*lam b2*r (b1∪b2):=by
  rw[Z,←Ê]
  refine Ã rfl fun b1 h₁=> ?_
  rw[Z,←Ê]
  refine Ã rfl fun b2 h₂=> ?_
  rw[hr _ (union_subset (b3 _ h₁) (b3 _ h₂))];ring
 have step4:∑b1∈D,∑b2∈D,lam b1*lam b2*r (b1∪b2)
   <=∑b1∈D,∑b2∈D,|r (b1∪b2)| :=by
  refine H fun b1 h₁=>H fun b2 h₂=> ?_
  have a1:=dG d1 d2 b3 e3 b4 h₁
  have a2:=dG d1 d2 b3 e3 b4 h₂
  calc lam b1*lam b2*r (b1∪b2)<=|lam b1*lam b2*r (b1∪b2)| :=le_abs_self _
   _=|lam b1| *|lam b2| *|r (b1∪b2)| :=by rw[abs_mul,abs_mul]
   _<=1*1*|r (b1∪b2)| :=by gcongr
   _=_:=by ring
 rw[kt d1 d2 b3 e3 b4]at step3
 calc _<=_:=step1
  _=_:=step2
  _=_:=step3
  _<=X/a7 g D+∑b1∈D,∑b2∈D,|r (b1∪b2)| :=by
   rw[mul_one_div];linarith
end Abstract
theorem k7 (P:ℕ->Prop) [DecidablePred P] {m:ℕ} (a1:∀n,P n↔P (n%m)) (q:ℕ):
  Ŋ P (m*q)=q*Ŋ P m:=by
 induction q with
 | zero=>simp
 | succ q ih=>
  have a2:(fun k=>P (m*q+k))=P:=by
   funext k;apply propext
   rw[a1 (m*q+k),a1 k,qW]
  rw[Nat.mul_succ,rs,ih]
  have:Ŋ (fun k=>P (m*q+k)) m=Ŋ P m:=by
   simp_rw[a2]
  rw[this];ring
theorem ho (P:ℕ->Prop) [DecidablePred P] {m:ℕ} (hm:0< m)
  (a1:∀n,P n↔P (n%m)) (N:ℕ):
  |(((range N).filter P).card:Á)-N*((range m).filter P).card/m|
   <=((range m).filter P).card:=by
 rw[←ı,←ı]
 set K:=Ŋ P m
 have hN:N=m*(N/m)+N%m:=(Nat.div_add_mod N m).symm
 have hc:Ŋ P N=(N/m)*K+Ŋ P (N%m):=by
  conv_lhs=>rw[hN]
  rw[rs,k7 P a1]
  congr 1
  congr 1
  funext k;apply propext
  rw[a1 (m*(N/m)+k),a1 k,qW]
 have hle:Ŋ P (N%m)<=K:=Nat.count_monotone P (oj N hm).le
 have b1:(0:Á)< m:=by exact_mod_cast hm
 have b4:((N%m:ℕ):Á)< m:=by exact_mod_cast oj N hm
 have a2:(N:Á)=m*((N/m:ℕ):Á)+((N%m:ℕ):Á):=by exact_mod_cast hN
 rw[hc,abs_le]
 push_cast
 have b2:((Ŋ P (N%m):ℕ):Á)<=K:=by exact_mod_cast hle
 have b3:(0:Á)<=K:=by positivity
 have e:(N:Á)*K/m=((N/m:ℕ):Á)*K+((N%m:ℕ):Á)*K/m:=by
  rw[a2];field_simp
 have h2:((N%m:ℕ):Á)*K/m<=K:=by
  rw[div_le_iff₀ b1];nlinarith
 have h3:0<=((N%m:ℕ):Á)*K/m:=by positivity
 rw[e]
 constructor<;>nlinarith[V (α:=Á) (Ŋ P (N%m))]
theorem jk (F:ℕ->Prop) [DecidablePred F] {p:ℕ} (hp:0<p) (m:ℕ):
  ((range (p*m)).filter F).card
   =∑j∈range p,((range m).filter (fun t=>F (j+p*t))).card:=by
 have:((range (p*m)).filter F).card
   =((range p×ˢ range m).filter (fun x=>F (x.1+p*x.2))).card:=by
  refine Finset.card_nbij' (fun r=>(r%p,r/p)) (fun x=>x.1+p*x.2) ?_ ?_ ?_ ?_
  ·intro r hr
   simp only[Ě,mem_range,Ł,Ų]at hr⊢
   refine⟨⟨oj _ hp, ?_⟩,by rw[ħ];exact hr.2⟩
   exact Nat.div_lt_of_lt_mul hr.1
  ·intro x hx
   simp only[Ě,mem_range,Ł,Ų]at hx⊢
   refine⟨?_,hx.2⟩
   calc x.1+p*x.2<p+p*x.2:=by omega
    _=p*(x.2+1):=by ring
    _<=p*m:=pJ _ hx.1.2
  ·intro r _
   simp only[ħ]
  ·intro x hx
   simp only[Ě,mem_range,Ł,Ų]at hx
   simp only
   refine rW ?_ ?_
   ·simp only[oz,Į hx.1.1]
   ·simp only[Nat.add_mul_div_left _ _ hp,qx hx.1.1,zero_add]
 rw[this,ps,Ž]
 refine Ã rfl fun j _=> ?_
 rw[ps]
theorem cp (P:ℕ->Prop) [DecidablePred P] {m p:ℕ} (hm:0< m) (b4:R p m)
  (b3:∀n,P n↔P (n%m)) (j:ℕ):
  ((range m).filter (fun t=>P (j+p*t))).card=((range m).filter P).card:=by
 set f:ℕ->ℕ:=fun t=>(j+p*t)%m
 have hinj:oI f (range m):=by
  intro t ht t' a1 h
  simp only[coe_range,rX]at ht a1
  have h1:j+p*t≡j+p*t' [MOD m]:=h
  have h2:=Nat.ModEq.add_left_cancel' j h1
  have h3:=Nat.ModEq.cancel_left_of_coprime (by rw[Nat.gcd_comm];exact b4) h2
  have:=Į ht;have:=Į a1
  unfold Nat.ModEq at h3;omega
 have b2:(range m).image f=range m:=by
  apply eq_of_subset_of_card_le
  ·intro u hu
   simp only[mem_image,mem_range]at hu⊢
   obtain⟨t,_,rfl⟩:=hu
   exact oj _ hm
  ·rw[card_image_of_injOn hinj]
 have a2:(range m).filter (fun t=>P (j+p*t))=(range m).filter (fun t=>P (f t)):=by
  refine rM fun t _=> ?_
  simp only[f];exact b3 _
 have b1:(range m).filter P=((range m).filter (fun t=>P (f t))).image f:=by
  ext u
  simp only[Ä,mem_image]
  constructor
  ·rintro⟨hu,hP⟩
   rw[←b2]at hu
   obtain⟨t,ht,rfl⟩:=mem_image.mp hu
   exact⟨t,⟨ht,hP⟩,rfl⟩
  ·rintro⟨t,⟨ht,hP⟩,rfl⟩
   exact⟨mem_range.mpr (oj _ hm),hP⟩
 rw[a2,b1,card_image_of_injOn (hinj.mono (ð _ _))]
theorem j3 (C:ℕ->ℕ->Prop) (a1:∀p n,C p n↔C p (n%p))
  (S:Ç ℕ) (hS:∀p∈S,0<p) (b1:(S:Set ℕ).Pairwise R):
  ((range (∏p∈S,p)).filter (fun r=>∀p∈S,C p r)).card
   =∏p∈S,((range p).filter (C p)).card:=by
 induction S using ŵ with
 | empty=>simp
 | insert p S hpS ih=>
  have hp:=hS p (ow p S)
  have a2:∀q∈S,0<q:=fun q hq=>hS q (mem_insert_of_mem hq)
  have b3:(S:Set ℕ).Pairwise R:=b1.mono (by simp)
  have hm:0<∏q∈S,q:=Ĭ fun q hq=>a2 q hq
  have b4:R p (∏q∈S,q):=Nat.Coprime.prod_right fun q hq=>
   b1 (by simp) (by simp[hq]) (fun h=>hpS (h▸hq))
  rw[prod_insert hpS,prod_insert hpS,jk (fun r=>∀q∈insert p S,C q r) hp,←ih a2 b3]
  have b2:∀n,(∀q∈S,C q n)↔(∀q∈S,C q (n%∏q∈S,q)):=by
   intro n
   refine forall₂_congr fun q hq=> ?_
   have:=p3 n (Ą (fun i:ℕ=>i) hq)
   rw[a1 q (n%∏q∈S,q),this,←a1 q n]
  have step:∀j∈range p,
    ((range (∏q∈S,q)).filter (fun t=>∀q∈insert p S,C q (j+p*t))).card
     =if C p j then((range (∏q∈S,q)).filter (fun r=>∀q∈S,C q r)).card else 0:=by
   intro j hj
   have d0:∀t,C p (j+p*t)↔C p j:=by
    intro t
    rw[a1 p,oz,Į (mem_range.mp hj)]
   simp_rw[forall_mem_insert,d0]
   split_ifs with hc
   ·simp only[hc,true_and]
    convert cp (fun n=>∀q∈S,C q n) hm b4 b2 j using 2<;>(ext;simp)
   ·simp[hc]
  rw[Ã rfl step,←Ì,ê,smul_eq_mul]
noncomputable def omega(C:ℕ->ℕ->Prop) (p:ℕ):ℕ:=((range p).filter (C p)).card
noncomputable def o (Q:Ç ℕ) (z:ℕ):Ç (Ç ℕ):=
 Q.powerset.filter (fun S=>∏p∈S,p<z)
theorem k6 (C:ℕ->ℕ->Prop) (a1:∀p n,C p n↔C p (n%p))
  (S:Ç ℕ) (hS:∀p∈S,0<p) (b3:(S:Set ℕ).Pairwise R) (N:ℕ):
  |(((range N).filter (fun n=>∀p∈S,C p n)).card:Á)
    -N*∏p∈S,((omega C p:Á)/p)| <=∏p∈S,(omega C p:Á):=by
 have hm:0<∏p∈S,p:=Ĭ fun p hp=>hS p hp
 have b1:∀n,(∀p∈S,C p n)↔(∀p∈S,C p (n%∏q∈S,q)):=by
  intro n
  refine forall₂_congr fun q hq=> ?_
  have:=p3 n (Ą (fun i:ℕ=>i) hq)
  rw[a1 q (n%∏q∈S,q),this,←a1 q n]
 have a2:=ho (fun n=>∀p∈S,C p n) hm b1 N
 have hK:=j3 C a1 S hS b3
 have b2:(((range (∏p∈S,p)).filter (fun n=>∀p∈S,C p n)).card:Á)
   =∏p∈S,(omega C p:Á):=by
  have e:∏i∈S,omega C i=∏p∈S,((range p).filter (C p)).card:=rfl
  rw[←pL,e,←hK]
 rw[b2]at a2
 convert a2 using 3
 rw[ŭ];push_cast;ring
theorem e8 (N:ℕ) (Q:Ç ℕ) (hQ:∀p∈Q,0<p)
  (e4:(Q:Set ℕ).Pairwise R)
  (C:ℕ->ℕ->Prop) (d0:∀p n,C p n↔C p (n%p))
  (d2:∀p∈Q,0<omega C p) (e3:∀p∈Q,omega C p<p)
  (D:Ç (Ç ℕ)) (b1:∀S∈D,S⊆Q) (b3:∀S∈D,∀T⊆S,T∈D)
  (b4: ∅ ∈D):
  (((range N).filter (fun n=>∀p∈Q,¬C p n)).card:Á)
   <=N/a7 (fun p=>(omega C p:Á)/p) D
    +∑a1∈D,∑a2∈D,∏p∈a1∪a2,(omega C p:Á):=by
 set g:ℕ->Á:=fun p=>(omega C p:Á)/p
 have ew:∀p∈Q,0<g p:=fun p hp=>
  div_pos (by exact_mod_cast d2 p hp) (by exact_mod_cast hQ p hp)
 have ey:∀p∈Q,g p<1:=fun p hp=>by
  have:(0:Á)<p:=by exact_mod_cast hQ p hp
  simp only[g];rw[div_lt_one this];exact_mod_cast e3 p hp
 set E:ℕ->Ç ℕ:=fun n=>Q.filter (fun p=>C p n)
 set r:Ç ℕ->Á:=fun S=>
  (((range N).filter (fun n=>S⊆E n)).card:Á)-N*∏p∈S,g p
 have key:=jb (range N) E ew ey b1 b3 b4 (N:Á) r
  (fun S _=>by simp only[r];rw[add_sub_cancel])
 have d1:∑a1∈D,∑a2∈D,|r (a1∪a2)|
   <=∑a1∈D,∑a2∈D,∏p∈a1∪a2,(omega C p:Á):=by
  refine H fun a1 h₁=>H fun a2 h₂=> ?_
  have b2:a1∪a2⊆Q:=union_subset (b1 _ h₁) (b1 _ h₂)
  have hc:((range N).filter (fun n=>a1∪a2⊆E n)).card
    =((range N).filter (fun n=>∀p∈a1∪a2,C p n)).card:=by
   congr 1;ext n
   simp only[E,Ä,subset_iff]
   exact⟨fun h=>⟨h.1,fun p hp=>(h.2 hp).2⟩,fun h=>⟨h.1,fun p hp=>⟨b2 hp,h.2 p hp⟩⟩⟩
  have:=k6 C d0 (a1∪a2) (fun p hp=>hQ p (b2 hp))
   (e4.mono (by exact_mod_cast b2)) N
  simp only[r];rw[hc]
  exact this
 have k2:=key.trans (add_le_add le_rfl d1)
 have hc:((range N).filter (fun n=>∀p∈Q,¬C p n)).card
   =((range N).filter (fun n=>Disjoint Q (E n))).card:=by
  congr 1;ext n
  simp only[E,disjoint_left,Ä,not_and]
  exact⟨fun h=>⟨h.1,fun p hp _=>h.2 p hp⟩,fun h=>⟨h.1,fun p hp=>h.2 hp hp⟩⟩
 have hc':(((range N).filter (fun n=>∀p∈Q,¬C p n)).card:Á)
   =(((range N).filter (fun n=>Disjoint Q (E n))).card:Á):=by
  exact_mod_cast hc
 rw[hc']
 exact k2
theorem bx {Q:Ç ℕ} {z:ℕ}:∀S∈o Q z,S⊆Q:=
 fun S hS=>mem_powerset.mp (mem_filter.mp hS).1
theorem e6 {Q:Ç ℕ} (hQ:∀p∈Q,0<p) {z:ℕ}:
  ∀S∈o Q z,∀T⊆S,T∈o Q z:=by
 intro S hS T hT
 simp only[o,Ä,mem_powerset]at hS⊢
 refine⟨hT.trans hS.1,lt_of_le_of_lt ?_ hS.2⟩
 exact ř hT fun p hp _=>hQ p (hS.1 hp)
theorem dC {Q:Ç ℕ} {z:ℕ} (hz:2<=z): ∅ ∈o Q z:=by
 simp only[o,Ä,empty_mem_powerset,prod_empty,true_and];omega
theorem lq {Q:Ç ℕ} (b1:∀p∈Q,2<=p) (b2:(Q:Set ℕ).Pairwise R)
  {S T:Ç ℕ} (hS:S⊆Q) (hT:T⊆Q) (h:∏p∈S,p=∏p∈T,p):S=T:=by
 have key:∀{S T:Ç ℕ},S⊆Q->T⊆Q->∏p∈S,p=∏p∈T,p->S⊆T:=by
  intro S T hS hT h p hp
  by_contra b3
  have a2:p∣∏q∈T,q:=h▸Ą (fun i:ℕ=>i) hp
  have a1:R p (∏q∈T,q):=Nat.Coprime.prod_right fun q hq=>
   b2 (hS hp) (hT hq) (fun e=>b3 (e▸hq))
  have:=Nat.Coprime.eq_one_of_dvd a1 a2
  have:=b1 p (hS hp)
  omega
 exact Subset.antisymm (key hS hT h) (key hT hS h.symm)
theorem dM {Q:Ç ℕ} (a1:∀p∈Q,2<=p)
  (a2:(Q:Set ℕ).Pairwise R) (z:ℕ):
  (o Q z).card<=z:=by
 have:=card_le_card_of_injOn (s:=o Q z) (t:=range z) (fun S=>∏p∈S,p)
  (fun S hS=>by
   simp only[o,Ě,mem_powerset,Ł]at hS
   simp only[coe_range,rX];exact hS.2)
  (fun S hS T hT h=>by
   simp only[o,Ě,mem_powerset,Ł]at hS hT
   exact lq a1 a2 hS.1 hT.1 h)
 simpa using this
theorem jx (N z:ℕ) (hz:2<=z) (Q:Ç ℕ) (b4:∀p∈Q,2<=p)
  (d0:(Q:Set ℕ).Pairwise R)
  (C:ℕ->ℕ->Prop) (d2:∀p n,C p n↔C p (n%p))
  (e3:∀p∈Q,0<omega C p) (b3:∀p∈Q,omega C p<p):
  (((range N).filter (fun n=>∀p∈Q,¬C p n)).card:Á)
   <=N/a7 (fun p=>(omega C p:Á)/p) (o Q z)+(z:Á)^4:=by
 have hQ:∀p∈Q,0<p:=fun p hp=>by have:=b4 p hp;omega
 have key:=e8 N Q hQ d0 C d2 e3 b3 (o Q z) bx
  (e6 hQ) (dC hz)
 refine key.trans (add_le_add le_rfl ?_)
 have d1:∀a1∈o Q z,∀a2∈o Q z,
   ∏p∈a1∪a2,(omega C p:Á)<=(z:Á)^2:=by
  intro a1 h₁ a2 h₂
  have b1:=h₁;have b2:=h₂
  simp only[o,Ä,mem_powerset]at b1 b2
  have e4:a1∪a2⊆Q:=union_subset b1.1 b2.1
  have a:∏p∈a1∪a2,(omega C p:Á)<=∏p∈a1∪a2,(p:Á):=
   prod_le_prod (fun p _=>by positivity)
    (fun p hp=>by exact_mod_cast(b3 p (e4 hp)).le)
  have b:∏p∈a1∪a2,p<=(∏p∈a1,p)*∏p∈a2,p:=by
   rw[←qG]
   exact Nat.le_mul_of_pos_right _ (Ĭ fun p hp=>hQ p (b1.1 (mem_inter.mp hp).1))
  have c:(∏p∈a1,p)*∏p∈a2,p<=z*z:=
   pg b1.2.le b2.2.le
  have:((∏p∈a1∪a2,p:ℕ):Á)<=(z:Á)^2:=by
   rw[sq];exact_mod_cast b.trans c
  push_cast at this
  linarith
 calc∑a1∈o Q z,∑a2∈o Q z,∏p∈a1∪a2,(omega C p:Á)
   <=∑a1∈o Q z,∑a2∈o Q z,(z:Á)^2:=
      H fun a1 h₁=>H fun a2 h₂=>d1 a1 h₁ a2 h₂
  _=((o Q z).card:Á)^2*(z:Á)^2:=by
    simp only[ê,nsmul_eq_mul];ring
  _<=(z:Á)^2*(z:Á)^2:=by
    have h1:((o Q z).card:Á)<=z:=by exact_mod_cast dM b4 d0 z
    have h0:(0:Á)<=((o Q z).card:Á):=V _
    exact Â (pow_le_pow_left₀ h0 h1 2) (by positivity)
  _=(z:Á)^4:=by ring
theorem ee {Q:Ç ℕ} {D:Ç (Ç ℕ)} (a1:∀S∈D,S⊆Q)
  {g g':ℕ->Á} (h:∀p∈Q,g p=g' p):a7 g D=a7 g' D:=by
 unfold a7 af
 exact Ã rfl fun S hS=>đ rfl fun p hp=>by rw[h p (a1 S hS hp)]
theorem kz {p:ℕ} (hp:2<=p):0<=af (fun p:ℕ=>1/(p:Á)) p:=by
 have:(2:Á)<=p:=by exact_mod_cast hp
 unfold af
 apply div_nonneg (by positivity)
 rw[sub_nonneg,div_le_one (by linarith)];linarith
theorem kZ {p:ℕ} (hp:2<=p) (K:ℕ):
  ∑k∈Ico 1 K,(1/(p:Á))^k<=af (fun p:ℕ=>1/(p:Á)) p:=by
 have h2:(2:Á)<=p:=by exact_mod_cast hp
 have:=geom_sum_Ico_le_of_lt_one (m:=1) (n:=K) (x:=1/(p:Á)) (by positivity)
  (by rw[div_lt_one (by linarith)];linarith)
 simpa[af]using this
theorem kl (S:Ç ℕ) (hS:∀p∈S,p.Prime) (z:ℕ):
  ∑m∈(Ico 1 z).filter (fun m=>m.primeFactors=S),1/(m:Á)
   <=∏p∈S,af (fun p:ℕ=>1/(p:Á)) p:=by
 set F:=(Ico 1 z).filter (fun m=>m.primeFactors=S)
 set φ:ℕ->((a:ℕ)->a∈S->ℕ):=fun m=>fun p _=>m.factorization p
 have hF:∀m∈F,m≠0/\m<z/\m.primeFactors=S:=by
  intro m hm
  simp only[F,Ä,mem_Ico]at hm
  exact⟨by omega,hm.1.2,hm.2⟩
 have hinj:oI φ F:=by
  intro m hm m' b4 h
  obtain⟨h0,-,a1⟩:=hF m hm
  obtain⟨b3,-,b2⟩:=hF m' b4
  refine Nat.eq_of_factorization_eq h0 b3 fun p=> ?_
  by_cases hp:p∈S
  ·exact congrFun (congrFun h p) hp
  ·have a:p∉m.factorization.support:=by rw[Ħ,a1];exact hp
   have b:p∉m'.factorization.support:=by rw[Ħ,b2];exact hp
   rw[Finsupp.notMem_support_iff.mp a,Finsupp.notMem_support_iff.mp b]
 have b1:F.image φ⊆S.pi (fun _=>Ico 1 z):=by
  intro f hf
  obtain⟨m,hm,rfl⟩:=mem_image.mp hf
  obtain⟨h0,hz,a1⟩:=hF m hm
  rw[mem_pi]
  intro p hp
  simp only[φ,mem_Ico]
  have d1:p∈m.factorization.support:=by rw[Ħ,a1];exact hp
  exact⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp d1),
   (Nat.factorization_lt p h0).trans hz⟩
 have a2:∀m∈F,∏x∈S.attach,(1/(x.1:Á))^(φ m x.1 x.2)=1/(m:Á):=by
  intro m hm
  obtain⟨h0,-,a1⟩:=hF m hm
  simp only[φ]
  rw[prod_attach S (fun p=>(1/(p:Á))^m.factorization p)]
  have e:(m:Á)=∏p∈S,(p:Á)^m.factorization p:=by
   conv_lhs=>rw[Nat.prod_primeFactors_pow_factorization h0]
   rw[a1];push_cast;rfl
  rw[e];simp only[div_pow,one_pow];rw[ŭ,prod_const_one]
 have d0:∀f∈S.pi (fun _=>Ico 1 z),
   0<=∏x∈S.attach,(1/(x.1:Á))^(f x.1 x.2):=fun f _=>
  ñ fun x _=>by positivity
 calc∑m∈F,1/(m:Á)
   =∑m∈F,∏x∈S.attach,(1/(x.1:Á))^(φ m x.1 x.2):=
      (Ã rfl a2).symm
  _=∑f∈F.image φ,∏x∈S.attach,(1/(x.1:Á))^(f x.1 x.2):=
    (ü (f:=fun f=>∏x∈S.attach,(1/(x.1:Á))^(f x.1 x.2)) hinj).symm
  _<=∑f∈S.pi (fun _=>Ico 1 z),∏x∈S.attach,(1/(x.1:Á))^(f x.1 x.2):=
    v b1 fun f hf _=>d0 f hf
  _=∏p∈S,∑k∈Ico 1 z,(1/(p:Á))^k:=
    (prod_sum S (fun _=>Ico 1 z) (fun p k=>(1/(p:Á))^k)).symm
  _<=∏p∈S,af (fun p:ℕ=>1/(p:Á)) p:=
    prod_le_prod (fun p _=>Ô fun k _=>by positivity)
     (fun p hp=>kZ (hS p hp).two_le z)
theorem jI (Q:Ç ℕ) (hQ:∀p∈Q,p.Prime)
  (z:ℕ) (a2:∀p,p.Prime->p<z->p∈Q):
  ∑m∈Ico 1 z,1/(m:Á)<= a7 (fun p:ℕ=>1/(p:Á)) (o Q z):=by
 have a1:∀m∈Ico 1 z,m.primeFactors∈o Q z:=by
  intro m hm
  rw[mem_Ico]at hm
  have h0:m≠0:=by omega
  simp only[o,Ä,mem_powerset]
  refine⟨fun p hp=> ?_, ?_⟩
  ·have b2:=ö hp
   exact a2 p b2 (lt_of_le_of_lt (å (by omega) (Nat.dvd_of_mem_primeFactors hp))
    hm.2)
  ·exact lt_of_le_of_lt (å (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
 rw[←sum_fiberwise_of_maps_to a1]
 unfold a7
 refine H fun S hS=> ?_
 have b1:S⊆Q:=mem_powerset.mp (mem_filter.mp hS).1
 exact kl S (fun p hp=>hQ p (b1 hp)) z
theorem k9 (z:ℕ) (hz:1<=z):
  C z<=∑m∈Ico 1 z,1/(m:Á):=by
 obtain⟨n,rfl⟩:∃n,z=n+1:=⟨z-1,by omega⟩
 have h:=log_add_one_le_harmonic n
 rw[harmonic_eq_sum_Icc]at h
 push_cast at h
 have e:Ico 1 (n+1)=Icc 1 n:=by ext;simp[mem_Ico,mem_Icc]
 rw[e];simpa using h
theorem kB (Q:Ç ℕ) (hQ:∀p∈Q,p.Prime)
  (z:ℕ) (hz:1<=z) (a1:∀p,p.Prime->p<z->p∈Q):
  C z<= a7 (fun p:ℕ=>1/(p:Á)) (o Q z):=
 (k9 z hz).trans (jI Q hQ z a1)
theorem jO (z q:ℕ) (hq:q≠0):
  a7 (fun p:ℕ=>1/(p:Á)) (o ((range z).filter ū) z)
   <=(∏p∈q.primeFactors,(1+af (fun p:ℕ=>1/(p:Á)) p))*
    a7 (fun p:ℕ=>1/(p:Á))
     (o ((range z).filter (fun p=>p.Prime/\¬p∣q)) z):=by
 set g:ℕ->Á:=fun p:ℕ=>1/(p:Á)
 set P:=q.primeFactors
 set LF:=o ((range z).filter ū) z
 set a1:=o ((range z).filter (fun p=>p.Prime/\¬p∣q)) z
 set H:Ç ℕ->Á:=fun S=>∏p∈S,af g p
 have hH:∀S:Ç ℕ,(∀p∈S,p.Prime)->0<=H S:=fun S hS=>
  ñ fun p hp=>kz (hS p hp).two_le
 set ψ:Ç ℕ->Ç ℕ×Ç ℕ:=fun S=>(S∩P,S\P)
 have hinj:oI ψ LF:=by
  intro S _ T _ h
  simp only[ψ,Prod.mk.injEq]at h
  rw[←sdiff_union_inter S P,←sdiff_union_inter T P,h.1,h.2]
 have b1:LF.image ψ⊆P.powerset×ˢ a1:=by
  intro x hx
  obtain⟨S,hS,rfl⟩:=mem_image.mp hx
  simp only[LF,o,Ä,mem_powerset]at hS
  simp only[ψ,Ų,mem_powerset,a1,o,Ä]
  refine⟨inter_subset_right, ?_, ?_⟩
  ·intro p hp
   rw[mem_sdiff]at hp
   have h1:=hS.1 hp.1
   rw[Ä]at h1⊢
   exact⟨h1.1,h1.2,fun hd=>hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2,hd,hq⟩)⟩
  ·refine lt_of_le_of_lt ?_ hS.2
   exact ř sdiff_subset
    fun p hp _=>(mem_filter.mp (hS.1 hp)).2.one_lt.le
 have b2:∀p∈P,p.Prime:=fun p hp=>ö hp
 have a2:∀S∈a1,∀p∈S,p.Prime:=fun S hS p hp=>by
  simp only[a1,o,Ä,mem_powerset]at hS
  exact(mem_filter.mp (hS.1 hp)).2.1
 calc a7 g LF=∑S∈LF,H (ψ S).1*H (ψ S).2:=by
       unfold a7;refine Ã rfl fun S _=> ?_
       simp only[H,ψ];rw[prod_inter_mul_prod_sdiff]
  _=∑x∈LF.image ψ,H x.1*H x.2:=
    (ü (f:=fun x=>H x.1*H x.2) hinj).symm
  _<=∑x∈P.powerset×ˢ a1,H x.1*H x.2:=
    v b1 fun x hx _=>
     mul_nonneg (hH _ fun p hp=>b2 p (mem_powerset.mp (mem_product.mp hx).1 hp))
      (hH _ (a2 _ (mem_product.mp hx).2))
  _=(∑A∈P.powerset,H A)*∑B∈a1,H B:=by rw[Ž,qP]
  _=_:=by rw[ŋ];rfl
theorem gn (q:ℕ) (hq:q≠0):
  (∏p∈q.primeFactors,(1+af (fun p:ℕ=>1/(p:Á)) p))*((K q:Á)/q)=1:=by
 have h:=congrArg (Rat.cast:ℚ->Á) (Nat.totient_eq_mul_prod_factors q)
 push_cast at h
 have a1:(q:Á)≠0:=by exact_mod_cast hq
 rw[h,mul_div_cancel_left₀ _ a1,←Đ]
 refine Ŵ fun p hp=> ?_
 have h2:(2:Á)<=p:=by exact_mod_cast(ö hp).two_le
 have h1:(p:Á)-1≠0:=by linarith
 have h0:(p:Á)≠0:=by linarith
 unfold af
 field_simp
 ring
theorem d4 (z q:ℕ) (hz:1<=z) (hq:q≠0):
  (K q:Á)/q*C z
   <= a7 (fun p:ℕ=>1/(p:Á))
     (o ((range z).filter (fun p=>p.Prime/\¬p∣q)) z):=by
 have hG:=kB ((range z).filter ū) (fun p hp=>(mem_filter.mp hp).2) z hz
  (fun p hp b1=>mem_filter.mpr ⟨mem_range.mpr b1,hp⟩)
 have a1:=jO z q hq
 have a2:=gn q hq
 have hr:0<=(K q:Á)/q:=by positivity
 calc (K q:Á)/q*C z
   <= (K q:Á)/q*a7 (fun p:ℕ=>1/(p:Á))
       (o ((range z).filter ū) z):=À hG hr
  _ <= (K q:Á)/q*((∏p∈q.primeFactors,(1+af (fun p:ℕ=>1/(p:Á)) p))*
      a7 (fun p:ℕ=>1/(p:Á))
       (o ((range z).filter (fun p=>p.Prime/\¬p∣q)) z)):=
      À a1 hr
  _=_:=by rw[←mul_assoc,mul_comm ((K q:Á)/q),a2,one_mul]
theorem l6 (r q N z:ℕ) (hq:1<=q) (hz:2<=z):
  (((range N).filter (fun j=>(r+q*j).Prime/\z<=r+q*j)).card:Á)
   <=N/a7 (fun p:ℕ=>1/(p:Á))
     (o ((range z).filter (fun p=>p.Prime/\¬p∣q)) z)+(z:Á)^4:=by
 set Q:=(range z).filter (fun p=>p.Prime/\¬p∣q)
 have a2:∀p∈Q,2<=p:=fun p hp=>(mem_filter.mp hp).2.1.two_le
 have d1:(Q:Set ℕ).Pairwise R:=fun p hp p' e4 e3=>
  (œ (mem_filter.mp hp).2.1 (mem_filter.mp e4).2.1).mpr e3
 set C:ℕ->ℕ->Prop:=fun ℓ j=>ℓ∣r+q*j
 have b2:∀ℓ n,C ℓ n↔C ℓ (n%ℓ):=by
  intro ℓ n
  simp only[C]
  have e:r+q*n=(r+q*(n%ℓ))+ℓ*(q*(n/ℓ)):=by
   conv_lhs=>rw[←ħ n ℓ]
   ring
  rw[e]
  exact qE (dvd_mul_right _ _)
 have a1:∀ℓ∈Q,omega C ℓ=1:=by
  intro ℓ hℓ
  have hℓp:=(mem_filter.mp hℓ).2.1
  have b1:R q ℓ:=((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
  have hP:∀n,ℓ∣n↔ℓ∣n%ℓ:=fun n=>(qX (dvd_refl ℓ)).symm
  have:=cp (fun t=>ℓ∣t) hℓp.pos b1 hP r
  unfold omega
  simp only[C]
  rw[this]
  have e:(range ℓ).filter (fun t=>ℓ∣t)={0}:=by
   ext t
   simp only[Ä,mem_range,mem_singleton]
   constructor
   ·rintro⟨h1,h2⟩;exact oG h2 h1
   ·rintro rfl;exact⟨hℓp.pos,dvd_zero ℓ⟩
  rw[e,card_singleton]
 have b4:∀p∈Q,0<omega C p:=fun p hp=>by rw[a1 p hp];omega
 have d0:∀p∈Q,omega C p<p:=fun p hp=>by rw[a1 p hp];have:=a2 p hp;omega
 have key:=jx N z hz Q a2 d1 C b2 b4 d0
 have hG:a7 (fun p=>(omega C p:Á)/p) (o Q z)
   =a7 (fun p:ℕ=>1/(p:Á)) (o Q z):=
  ee bx fun p hp=>by rw[a1 p hp];simp
 rw[hG]at key
 refine le_trans ?_ key
 have b3:(range N).filter (fun j=>(r+q*j).Prime/\z<=r+q*j)
   ⊆(range N).filter (fun n=>∀p∈Q,¬C p n):=by
  intro j hj
  rw[Ä]at hj⊢
  refine⟨hj.1,fun ℓ hℓ hd=> ?_⟩
  have hℓp:=(mem_filter.mp hℓ).2.1
  have hℓz:=mem_range.mp (mem_filter.mp hℓ).1
  rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
  ·exact hℓp.one_lt.ne' h
  ·omega
 have d2:(((range N).filter (fun j=>(r+q*j).Prime/\z<=r+q*j)).card:Á)
   <=(((range N).filter (fun n=>∀p∈Q,¬C p n)).card:Á):=by
  exact_mod_cast card_le_card b3
 refine le_of_le_of_eq d2 ?_
 congr 2
 ext n;simp only[Ä]
theorem kg (x q a z:ℕ) (hq:1<=q) (hz:2<=z):
  (((range (x+1)).filter (fun p=>p.Prime/\p%q=a%q)).card:Á)
   <=z+((x/q:ℕ)+1:Á)/((K q:Á)/q*C z)+(z:Á)^4:=by
 set A:=(range (x+1)).filter (fun p=>p.Prime/\p%q=a%q)
 set B:=(range (x/q+1)).filter
  (fun j=>(a%q+q*j).Prime/\z<=a%q+q*j)
 have a2:A⊆(range z).filter ū∪B.image (fun j=>a%q+q*j):=by
  intro p hp
  simp only[A,Ä,mem_range]at hp
  rw[mem_union]
  by_cases b2:p<z
  ·left;exact mem_filter.mpr ⟨mem_range.mpr b2,hp.2.1⟩
  ·right
   refine mem_image.mpr ⟨p/q, ?_, ?_⟩
   ·have e:a%q+q*(p/q)=p:=by rw[←hp.2.2];exact ħ p q
    simp only[B,Ä,mem_range,e]
    refine⟨Nat.lt_succ_of_le (ű (by omega)),hp.2.1,by omega⟩
   ·rw[←hp.2.2];exact ħ p q
 have b3:(A.card:Á)<=z+B.card:=by
  have h1:=(card_le_card a2).trans (card_union_le _ _)
  have h2:((range z).filter ū).card<=z:=(ń _ _).trans (os z).le
  have h3:=card_image_le (s:=B) (f:=fun j=>a%q+q*j)
  have:A.card<=z+B.card:=by omega
  exact_mod_cast this
 have hB:=l6 (a%q) q (x/q+1) z hq hz
 have b1:=d4 z q (by omega) (by omega)
 have b4:0<C z:=ē (by exact_mod_cast hz)
 have a1:0<(K q:Á)/q*C z:=by
  have:0<K q:=Nat.totient_pos.mpr (by omega)
  have:(0:Á)<q:=by exact_mod_cast hq
  positivity
 have hdiv:((x/q+1:ℕ):Á)/a7 (fun p:ℕ=>1/(p:Á))
    (o ((range z).filter (fun p=>p.Prime/\¬p∣q)) z)
   <=((x/q:ℕ)+1:Á)/((K q:Á)/q*C z):=by
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) a1 b1
 linarith
theorem l3 (t:Á) (ht:1<t):
  2<=⌈t^(1/5:Á)⌉₊/\C t/5<=C ⌈t^(1/5:Á)⌉₊/\
   (⌈t^(1/5:Á)⌉₊:Á)+(⌈t^(1/5:Á)⌉₊:Á)^4<=160*t/C t:=by
 set u:=t^(1/5:Á)with hu
 have a2:1<u:=Real.one_lt_rpow ht (by norm_num)
 have b1:u^5=t:=by
  rw[hu,←ô,←Ī (by linarith)];norm_num
 have b2:C t=5*C u:=by
  rw[←b1,Ē];norm_num
 have d0:1<⌈u⌉₊:=Nat.lt_ceil.mpr (by exact_mod_cast a2)
 have b4:(⌈u⌉₊:Á)<=2*u:=by
  have:=Ō (show 0<=u by linarith);linarith
 have b3:u<=⌈u⌉₊:=Ň u
 refine⟨d0, ?_, ?_⟩
 ·rw[b2]
  have:=Í (by linarith) b3
  linarith
 ·have a1:0<C t:=ē ht
  have d1:C u<=u-1:=ā (by linarith)
  have e3:(⌈u⌉₊:Á)^4<=(2*u)^4:=
   pow_le_pow_left₀ (by positivity) b4 4
  rw[le_div_iff₀ a1]
  have d2:1<=u^3:=one_le_pow₀ a2.le
  have h1:(⌈u⌉₊:Á)+(⌈u⌉₊:Á)^4<=32*u^4:=by nlinarith
  have h2:C t<=5*u:=by linarith
  have h3:0<=(⌈u⌉₊:Á)+(⌈u⌉₊:Á)^4:=by positivity
  calc((⌈u⌉₊:Á)+(⌈u⌉₊:Á)^4)*C t<=(32*u^4)*(5*u):=
       mul_le_mul h1 h2 a1.le (by positivity)
   _=160*u^5:=by ring
   _=160*t:=by rw[b1]
theorem mx (x q a:ℕ) (hq:1<=q) (d0:q<x):
  (((range (x+1)).filter (fun p=>p.Prime/\p%q=a%q)).card:Á)
   <=170*x/(K q*C ((x:Á)/q)):=by
 have b4:(0:Á)<q:=by exact_mod_cast hq
 have ew:(q:Á)<x:=by exact_mod_cast d0
 set t:Á:=(x:Á)/q with ht
 have a1:1<t:=by rw[ht,lt_div_iff₀ b4];linarith
 obtain⟨d1,b3,e4⟩:=l3 t a1
 set z:=⌈t^(1/5:Á)⌉₊
 have h:=kg x q a z hq d1
 have hL:0<C t:=ē a1
 have ey:(0:Á)<K q:=by exact_mod_cast Nat.totient_pos.mpr (by omega)
 have b2:(K q:Á)<=q:=by exact_mod_cast Ŝ q
 have b1:((x/q:ℕ)+1:Á)<=2*t:=by
  have:((x/q:ℕ):Á)<=t:=qY
  linarith
 have a2:(K q:Á)/q*(C t/5)
   <=(K q:Á)/q*C z:=
  À b3 (by positivity)
 have e3:((x/q:ℕ)+1:Á)/((K q:Á)/q*C z)
   <=10*x/(K q*C t):=by
  calc((x/q:ℕ)+1:Á)/((K q:Á)/q*C z)
    <=(2*t)/((K q:Á)/q*(C t/5)):=
       div_le_div₀ (by positivity) b1 (by positivity) a2
   _=10*x/(K q*C t):=by rw[ht];field_simp;ring
 have d2:160*t/C t<=160*x/(K q*C t):=by
  have e:160*t/C t=160*x/(q*C t):=by rw[ht];field_simp
  rw[e]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
   (Â b2 hL.le)
 have e:170*(x:Á)/(K q*C t)
   =10*x/(K q*C t)+160*x/(K q*C t):=by ring
 linarith
end eu.ea
end
section bB
open scoped Classical
open Finset eu.ea
namespace bB
theorem iA (N z:ℕ) (hz:2<=z) (Q:Ç ℕ) (b1:∀p∈Q,2<=p)
  (b3:(Q:Set ℕ).Pairwise R)
  (C:ℕ->ℕ->Prop) (d0:∀p n,C p n↔C p (n%p))
  (b2:∀p∈Q,omega C p=1):
  (((range N).filter (fun n=>∀p∈Q,¬C p n)).card:Á)
   <=N/a7 (fun p=>(omega C p:Á)/p) (o Q z)+(z:Á)^2:=by
 have hQ:∀p∈Q,0<p:=fun p hp=>by have:=b1 p hp;omega
 have d1:∀p∈Q,0<omega C p:=fun p hp=>by rw[b2 p hp];omega
 have d2:∀p∈Q,omega C p<p:=fun p hp=>by rw[b2 p hp];have:=b1 p hp;omega
 have key:=e8 N Q hQ b3 C d0 d1 d2 (o Q z) bx
  (e6 hQ) (dC hz)
 refine key.trans (add_le_add le_rfl ?_)
 have b4:∀a1∈o Q z,∀a2∈o Q z,
   ∏p∈a1∪a2,(omega C p:Á)=1:=by
  intro a1 h₁ a2 h₂
  apply Ŵ
  intro p hp
  have e3:p∈Q:=union_subset (bx a1 h₁) (bx a2 h₂) hp
  rw[b2 p e3];simp
 calc∑a1∈o Q z,∑a2∈o Q z,∏p∈a1∪a2,(omega C p:Á)
   =∑a1∈o Q z,∑a2∈o Q z,(1:Á):=
      Ã rfl fun a1 h₁=>Ã rfl fun a2 h₂=>b4 a1 h₁ a2 h₂
  _=((o Q z).card:Á)^2:=by simp only[ê,nsmul_eq_mul];ring
  _<=(z:Á)^2:=by
    have h1:((o Q z).card:Á)<=z:=by exact_mod_cast dM b1 b3 z
    exact pow_le_pow_left₀ (V _) h1 2
theorem ki (r q N z:ℕ) (hq:1<=q) (hz:2<=z):
  (((range N).filter (fun j=>(r+q*j).Prime/\z<=r+q*j)).card:Á)
   <=N/a7 (fun p:ℕ=>1/(p:Á))
     (o ((range z).filter (fun p=>p.Prime/\¬p∣q)) z)+(z:Á)^2:=by
 set Q:=(range z).filter (fun p=>p.Prime/\¬p∣q)
 have b3:∀p∈Q,2<=p:=fun p hp=>(mem_filter.mp hp).2.1.two_le
 have b4:(Q:Set ℕ).Pairwise R:=fun p hp p' d2 d1=>
  (œ (mem_filter.mp hp).2.1 (mem_filter.mp d2).2.1).mpr d1
 set C:ℕ->ℕ->Prop:=fun ℓ j=>ℓ∣r+q*j
 have b1:∀ℓ n,C ℓ n↔C ℓ (n%ℓ):=by
  intro ℓ n
  simp only[C]
  have e:r+q*n=(r+q*(n%ℓ))+ℓ*(q*(n/ℓ)):=by
   conv_lhs=>rw[←ħ n ℓ]
   ring
  rw[e]
  exact qE (dvd_mul_right _ _)
 have a1:∀ℓ∈Q,omega C ℓ=1:=by
  intro ℓ hℓ
  have hℓp:=(mem_filter.mp hℓ).2.1
  have a2:R q ℓ:=
   ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
  have hP:∀n,ℓ∣n↔ℓ∣n%ℓ:=fun n=>(qX (dvd_refl ℓ)).symm
  have:=cp (fun t=>ℓ∣t) hℓp.pos a2 hP r
  unfold omega
  simp only[C]
  rw[this]
  have e:(range ℓ).filter (fun t=>ℓ∣t)={0}:=by
   ext t
   simp only[Ä,mem_range,mem_singleton]
   constructor
   ·rintro⟨h1,h2⟩;exact oG h2 h1
   ·rintro rfl;exact⟨hℓp.pos,dvd_zero ℓ⟩
  rw[e,card_singleton]
 have key:=iA N z hz Q b3 b4 C b1 a1
 have hG:a7 (fun p=>(omega C p:Á)/p) (o Q z)
   =a7 (fun p:ℕ=>1/(p:Á)) (o Q z):=
  ee bx fun p hp=>by rw[a1 p hp];simp
 rw[hG]at key
 refine le_trans ?_ key
 have b2:(range N).filter (fun j=>(r+q*j).Prime/\z<=r+q*j)
   ⊆(range N).filter (fun n=>∀p∈Q,¬C p n):=by
  intro j hj
  rw[Ä]at hj⊢
  refine⟨hj.1,fun ℓ hℓ hd=> ?_⟩
  have hℓp:=(mem_filter.mp hℓ).2.1
  have hℓz:=mem_range.mp (mem_filter.mp hℓ).1
  rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
  ·exact hℓp.one_lt.ne' h
  ·omega
 have d0:(((range N).filter (fun j=>(r+q*j).Prime/\z<=r+q*j)).card:Á)
   <=(((range N).filter (fun n=>∀p∈Q,¬C p n)).card:Á):=by
  exact_mod_cast card_le_card b2
 refine le_of_le_of_eq d0 ?_
 congr 2
 ext n;simp only[Ä]
theorem ke (X Y q a z:ℕ) (hq:1<=q) (hz:2<=z):
  (((Ioc X (X+Y)).filter (fun p=>p.Prime/\p%q=a%q)).card:Á)
   <=z+((Y/q:ℕ)+2:Á)/((K q:Á)/q*C z)+(z:Á)^2:=by
 set r:=a%q+q*(X/q)
 set A:=(Ioc X (X+Y)).filter (fun p=>p.Prime/\p%q=a%q)
 set B:=(range (Y/q+2)).filter (fun j=>(r+q*j).Prime/\z<=r+q*j)
 have a2:A⊆(range z).filter ū∪B.image (fun j=>r+q*j):=by
  intro p hp
  simp only[A,Ä,mem_Ioc]at hp
  rw[mem_union]
  by_cases b3:p<z
  ·left;exact mem_filter.mpr ⟨mem_range.mpr b3,hp.2.1⟩
  ·right
   have hpq:a%q+q*(p/q)=p:=by rw[←hp.2.2];exact ħ p q
   have b2:X/q<=p/q:=ű hp.1.1.le
   have d1:p/q<=X/q+Y/q+1:=by
    have:=Nat.add_div_le_div_add_div_add_one X Y q
    exact(ű hp.1.2).trans (by omega)
   have e:r+q*(p/q-X/q)=p:=by
    have h2:q*(X/q)+q*(p/q-X/q)=q*(p/q):=by
     rw[←mul_add,Nat.add_sub_cancel' b2]
    simp only[r];rw[add_assoc,h2,hpq]
   refine mem_image.mpr ⟨p/q-X/q, ?_,e⟩
   simp only[B,Ä,mem_range,e]
   exact⟨by omega,hp.2.1,by omega⟩
 have b4:(A.card:Á)<=z+B.card:=by
  have h1:=(card_le_card a2).trans (card_union_le _ _)
  have h2:((range z).filter ū).card<=z:=(ń _ _).trans (os z).le
  have h3:=card_image_le (s:=B) (f:=fun j=>r+q*j)
  have:A.card<=z+B.card:=by omega
  exact_mod_cast this
 have hB:=ki r q (Y/q+2) z hq hz
 have b1:=d4 z q (by omega) (by omega)
 have d0:0<C z:=ē (by exact_mod_cast hz)
 have a1:0<(K q:Á)/q*C z:=by
  have:0<K q:=Nat.totient_pos.mpr (by omega)
  have:(0:Á)<q:=by exact_mod_cast hq
  positivity
 have hdiv:((Y/q+2:ℕ):Á)/a7 (fun p:ℕ=>1/(p:Á))
    (o ((range z).filter (fun p=>p.Prime/\¬p∣q)) z)
   <=((Y/q:ℕ)+2:Á)/((K q:Á)/q*C z):=by
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) a1 b1
 linarith
noncomputable def bE (q b:ℕ) (k:ℕ):Á:=if k.Prime/\k≡b [MOD q]then 1 else 0
theorem m6 (q b n:ℕ):
  ∑k∈Icc 0 n,bE q b k=
   (((Ioc 0 (0+n)).filter (fun p=>p.Prime/\p%q=b%q)).card:Á):=by
 unfold bE
 rw[sum_boole,zero_add]
 have e:(Icc 0 n).filter (fun k=>k.Prime/\k≡b [MOD q])=
   (Ioc 0 n).filter (fun p=>p.Prime/\p%q=b%q):=by
  ext k
  rw[Ä,Ä,oe,ğ]
  constructor
  ·rintro⟨⟨-,hk⟩,hp,hm⟩;exact⟨⟨hp.pos,hk⟩,hp,hm⟩
  ·rintro⟨⟨-,hk⟩,hp,hm⟩;exact⟨⟨x _,hk⟩,hp,hm⟩
 rw[e]
theorem lY (θ η s q φ Lz Ls N z:Á) (b3:0<θ) (e4:0<η) (ew:η<=1/8)
  (d1:η<=θ/48) (hs:24/θ<= s) (f5:2<= s) (f1:0<Ls) (a2:0<φ) (a1:φ<=q)
  (b1:(1/2-2*η)*Ls<=Lz) (hN:N<= s) (f2:0<=N)
  (b4:z+z^2<=θ/3*s/Ls):
  z+(N+2)/(φ/q*Lz)+z^2<=(2+θ)*(s*q)/(φ*Ls):=by
 have f4:0<q:=lt_of_lt_of_le a2 a1
 have hc:0<1/2-2*η:=by linarith
 have hd:0<φ/q*((1/2-2*η)*Ls):=by positivity
 have f3:1/2-2*η≠0:=hc.ne'
 have d2:1-η*4≠0:=by intro h;linarith
 have d0:1-4*η≠0:=by intro h;linarith
 have h1:(N+2)/(φ/q*Lz)<=(s+2)/(φ/q*((1/2-2*η)*Ls)):=
  div_le_div₀ (by linarith) (by linarith) hd (À b1 (by positivity))
 have key:s+2<=(2+2*θ/3)*s*(1/2-2*η):=by
  have:1+θ/12<=(2+2*θ/3)*(1/2-2*η):=by nlinarith
  have ey:2<=θ/12*s:=by
   have:=(div_le_iff₀ b3).mp hs;linarith
  nlinarith
 have h2:(s+2)/(φ/q*((1/2-2*η)*Ls))<=(2+2*θ/3)*(s*q)/(φ*Ls):=by
  rw[div_le_div_iff₀ hd (by positivity)]
  have b2:q*(φ/q)=φ:=by field_simp
  have e:(2+2*θ/3)*(s*q)*(φ/q*((1/2-2*η)*Ls))=
    ((2+2*θ/3)*s*(1/2-2*η))*Ls*(q*(φ/q)):=by ring
  rw[e,b2]
  have:=Â key (by positivity:(0:Á)<=φ*Ls)
  nlinarith[this]
 have h3:θ/3*s/Ls<=θ/3*(s*q)/(φ*Ls):=by
  have e:θ/3*(s*q)/(φ*Ls)=θ/3*s/Ls*(q/φ):=by field_simp;try ring
  rw[e]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div a2).mpr a1)
 have e3:(2+θ)*(s*q)/(φ*Ls)=
   θ/3*(s*q)/(φ*Ls)+(2+2*θ/3)*(s*q)/(φ*Ls):=by ring
 linarith
theorem m7 (θ:Á) (hr:0<θ):
  ∃a2:Á,1<a2/\∀q b:ℕ,1<=q->∀t:Á,a2<=t/q->
   ∑k∈Icc 0 ⌊t⌋₊,bE q b k<=(2+θ)*t/((K q:Á)*C (t/q)):=by
 obtain⟨η,hη⟩:∃η:Á,η=min (1/8) (θ/48):=⟨_,rfl⟩
 have b2:0<η:=by rw[hη];exact lt_min (by norm_num) (by linarith)
 have ey:η<=1/8:=by rw[hη];exact min_le_left _ _
 have ew:η<=θ/48:=by rw[hη];exact min_le_right _ _
 have hA:0<1/2-η:=by linarith
 have e1:∀ᶠ s:Á in ł,C s<=θ/6*s^(2*η):=by
  have:=(isLittleO_log_rpow_atTop (by linarith:(0:Á)<2*η)).def
   (by linarith:(0:Á)<θ/6)
  filter_upwards[this,Û (1:Á)]with s hs h5
  have h0:0<=C s:=â h5
  rw[pK h0,pK (w (by linarith) _)]at hs
  exact hs
 have e2:∀ᶠ s:Á in ł,C 2<=η*C s:=by
  have:=Real.tendsto_log_atTop.eventually_ge_atTop (C 2/η)
  filter_upwards[this]with s hs
  rw[div_le_iff₀ b2]at hs;linarith
 have e3:∀ᶠ s:Á in ł,(3:Á)<= s^(1/2-η):=
  (tendsto_rpow_atTop hA).eventually_ge_atTop 3
 obtain⟨b1,d2⟩:=Filter.eventually_atTop.mp ((((e1.and e2).and e3).and
  (Û (24/θ))).and (Û 2))
 refine⟨max b1 2,by have:=le_max_right b1 2;linarith,fun q b hq t ht=> ?_⟩
 obtain⟨s,hs⟩:∃s,s=t/q:=⟨_,rfl⟩
 rw[←hs]at ht⊢
 obtain⟨⟨⟨⟨f1,f2⟩,f3⟩,f4⟩,f5⟩:=d2 s (le_trans (le_max_left _ _) ht)
 have hB:(0:Á)<q:=by exact_mod_cast hq
 have a1:0<s:=by linarith
 have d0:t=s*q:=by rw[hs];field_simp
 have h8:0<t:=by rw[d0];positivity
 have b4:0<C s:=ē (by linarith)
 have hu:(0:Á)<K q:=by exact_mod_cast Nat.totient_pos.mpr (by omega)
 have h3:(K q:Á)<=q:=by exact_mod_cast Ŝ q
 obtain⟨x,hx⟩:∃x,x=s^(1/2-η):=⟨_,rfl⟩
 rw[←hx]at f3
 obtain⟨z,hz⟩:∃z,z=⌊x⌋₊:=⟨_,rfl⟩
 have hC:(3:Á)<=z:=by
  have:=ś (show((3:ℕ):Á)<=x by norm_num;linarith)
  rw[hz];exact_mod_cast this
 have hl:2<=z:=by exact_mod_cast(show(2:Á)<=z by linarith)
 have hn:(z:Á)<=x:=by rw[hz];exact Ü (by linarith)
 have hh:x/2<=z:=by
  have:=Ñ x
  rw[hz];linarith
 have h4:(1/2-2*η)*C s<=C z:=by
  have h1:C (x/2)<=C z:=Í (by linarith) hh
  rw[Real.log_div (by linarith) (by norm_num),hx,Real.log_rpow a1]at h1
  nlinarith
 have b3:=ke 0 ⌊t⌋₊ q b z hq hl
 rw[←m6]at b3
 have e4:((⌊t⌋₊/q:ℕ):Á)<= s:=by
  calc((⌊t⌋₊/q:ℕ):Á)<=(⌊t⌋₊:Á)/q:=qY
   _<=t/q:=by gcongr;exact Ü h8.le
   _=s:=hs.symm
 have hv:(z:Á)^2<= s^(1-2*η):=by
  calc(z:Á)^2<=x^2:=pow_le_pow_left₀ (by positivity) hn 2
   _=s^(1-2*η):=by
    rw[hx,←ô,←Ī a1.le];norm_num;ring_nf
 have hE:(z:Á)<=(z:Á)^2:=by nlinarith
 have d1:(z:Á)+(z:Á)^2<=θ/3*s/C s:=by
  have h6:s^(1-2*η)*s^(2*η)=s:=by
   rw[←i a1];simp
  have h1:2*s^(1-2*η)*C s<=θ/3*s:=by
   calc 2*s^(1-2*η)*C s<=2*s^(1-2*η)*(θ/6*s^(2*η)):=
         À f1 (by positivity)
    _=θ/3*(s^(1-2*η)*s^(2*η)):=by ring
    _=θ/3*s:=by rw[h6]
  rw[le_div_iff₀ b4]
  nlinarith
 have:=lY θ η s q (K q) (C z) (C s) ((⌊t⌋₊/q:ℕ):Á) z hr
  b2 ey ew f4 f5 b4 hu h3 h4 e4 (V _) d1
 refine(b3.trans this).trans (le_of_eq ?_)
 rw[d0]
end bB
end bB
section BTFinal
open scoped Classical
open Finset MeasureTheory Filter bB
theorem my (q b:ℕ) (A B:Á) (hA:0<=A):
  (∑p∈(Iic ⌊B⌋₊).filter (fun p:ℕ=>p.Prime/\A<p/\p≡b [MOD q]),(1/p:Á))=
   ∑k∈Ioc ⌊A⌋₊ ⌊B⌋₊,(fun t:Á=>t⁻¹) k*bE q b k:=by
 have hI:Ioc ⌊A⌋₊ ⌊B⌋₊=(Iic ⌊B⌋₊).filter (fun k:ℕ=>⌊A⌋₊<k):=by
  ext k;simp only[mem_Ioc,Ä,mem_Iic];tauto
 rw[hI,Ì,Ì]
 apply Ã rfl
 intro k _
 have a1:⌊A⌋₊<k↔A<k:=Nat.floor_lt hA
 unfold bE
 by_cases h1:k.Prime/\k≡b [MOD q]
 ·by_cases h2:A<k
  ·rw[if_pos ⟨h1.1,h2,h1.2⟩,if_pos (a1.mpr h2),if_pos h1];simp
  ·rw[if_neg (by tauto),if_neg (by rw[a1];exact h2)]
 ·rw[if_neg (by tauto)]
  split_ifs<;>simp
end BTFinal
section BTCountSec
open scoped Classical
open Finset
namespace eE
theorem lN:
 ∀ε:Á,0<ε->∀u:Á,1<u->∃b3:ℕ,∀q b:ℕ,b3<=q->b.Coprime q->∀x:Á,
  (q:Á)^u<=x->
  (((Iic ⌊x⌋₊).filter (fun p:ℕ=>p.Prime/\p≡b [MOD q])).card:Á)<=
   (2+ε)*x/((K q:Á)*C (x/q)):=by
 intro ε hε u hu
 obtain⟨a1,d2,b4⟩:=bB.m7 ε hε
 have b2:0<u-1:=by linarith
 refine⟨max 1 ⌈a1^(1/(u-1))⌉₊,fun q b hq _ x hx=> ?_⟩
 have b1:1<=q:=le_trans (le_max_left _ _) hq
 have e3:(1:Á)<=q:=by exact_mod_cast b1
 have a2:(0:Á)<q:=by linarith
 have d0:(0:Á)<=a1:=by linarith
 have d1:a1^(1/(u-1))<=(q:Á):=by
  have h1:=Ň (a1^(1/(u-1)))
  have h2:((⌈a1^(1/(u-1))⌉₊:ℕ):Á)<=q:=by
   exact_mod_cast le_trans (le_max_right _ _) hq
  linarith
 have hS:a1<=x/q:=by
  have e:(a1^(1/(u-1)))^(u-1)=a1:=by
   rw[←Ī d0,one_div_mul_cancel b2.ne',Ï]
  have h3:a1<=(q:Á)^(u-1):=by
   rw[←e];exact ë (by positivity) d1 b2.le
  have h4:(q:Á)^(u-1)=(q:Á)^u/q:=by
   rw[pO a2,Ï]
  rw[le_div_iff₀ a2]
  have:(q:Á)^u/q*q=(q:Á)^u:=by field_simp
  nlinarith
 have hsum:=b4 q b b1 x hS
 refine le_trans (le_of_eq ?_) hsum
 unfold bB.bE
 rw[sum_boole]
 congr 2
end eE
end BTCountSec
theorem kF:OMA.bF.H3:=eE.lN
end
theorem md:OMA.bm.H2:=
 OMA.bF.main kD kE kF
end
section
theorem me:OMA.bm.H3:=by
 intro n hn hcomp hs hd b _ hc
 refine⟨?_,hcomp,hn⟩
 change n∣b^(n-1)-1
 conv_lhs=>rw[←Nat.prod_primeFactors_of_squarefree hs]
 refine Finset.prod_primes_dvd _ (fun p hp=>(ö hp).prime) ?_
 intro p hp
 obtain⟨h,d,_⟩:=Nat.mem_primeFactors.mp hp
 obtain⟨k,hk⟩:=hd p h d
 have e:=(Nat.ModEq.pow_totient (hc.of_dvd_left d).symm).pow k
 rw[p8 h,←pow_mul,←hk,one_pow]at e
 exact e.symm.dvd'
end
theorem OMA.solution:type_of%@Erdos1057.erdos_1057.variants.agp_infinite:=
 OMA.bm.main mc md me
