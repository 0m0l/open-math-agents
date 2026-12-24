import OMAStatements.S_mo_326330
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace M
open Algebra renaming algebraMap_eq_smul_one->ru,mul_smul_comm->pQ,smul_def->t3,smul_mul_assoc->pF
open AlternatingMap renaming add_apply->ms,coe_mk->mW,ext->pt,neg_apply->nY,smul_apply->mf,
 sub_apply->mG,zero_apply->pf
open Complex renaming I_mul_I->rF,I_ne_zero->qq,I_sq->sg,abs_im_le_norm->se,conjCLE->oB,
 conj_ofReal->o0,continuous_exp->qE,continuous_im->nI,continuous_normSq->rW,continuous_ofReal->mu,
 continuous_re->nH,exp->mQ,exp_add->qL,exp_conj->qA,exp_eq_one_iff->sd,exp_mul_I->qp,
 exp_nat_mul->sB,exp_ne_zero->q8,ext->qo,im->tB,imCLM->ra,mul_conj->nP,mul_re->qU,normSq->mY,
 normSq_apply->sw,normSq_eq_norm_sq->pu,normSq_pos->sO,norm_I->tg,norm_exp_ofReal_mul_I->rA,
 norm_real->pj,ofRealCLM->nn,ofReal_cos->od,ofReal_im->qn,ofReal_mul->p7,ofReal_natCast->sc,
 ofReal_ne_zero->nf,ofReal_neg->p6,ofReal_one->rf,ofReal_pow->qg,ofReal_re->oS,ofReal_sin->oc,
 ofReal_sum->ob,ofReal_tan->sN,re->sM,reCLM->pU,re_add_im->qm,re_ofReal_mul->sk,re_sum->qT,
 real_smul->mD,star_def->nE,sub_re->tf
open Continuous renaming mul->sT,prodMk_left->n0,prodMk_right->pA,subtype_mk->nz
open ContinuousLinearMap renaming intervalIntegral_comp_comm->pT,mul->pW,mulLeftRight->nA,proj->nL,
 snd->r8,toSpanSingleton->ou
open Equiv renaming Perm->ma,apply_symm_apply->n6,coe_fn_mk->nT,coe_mulRight->ov,congr_fun->qb,
 ext->pw,mulRight->qk,ofBijective->tb,permCongr->nK,permCongr_apply->nC,sumCongr->s0,sum_comp->nw,
 swap->nS,swap_apply_left->qS,swap_apply_of_ne_of_ne->oE,swap_apply_right->sv,symm_apply_apply->nr,
 trans_apply->mS,trans_assoc->qz
open Equiv.Perm renaming coe_one->sj,decomposeFin->ng,inv_def->px,mul_apply->n5,mul_def->q7,
 one_apply->n8,sign->pv,sign_permCongr->oo
open Filter.Eventually renaming of_forall->mh
open Filter renaming Eventually->pL,eventually_of_mem->s9,mem_of_superset->om
open Fin renaming cases->oH,castAdd->m8,cons->mZ,cons_succ->nX,cons_zero->oN,elim0->nq,ext->nm,
 isValue->oM,last->sb,mk_lt_mk->tK,natAdd->m9,natAdd_injective->t2,reduceFinMk->tv,succAbove->oL,
 succAbove_of_castSucc_lt->nl,succAbove_of_le_castSucc->nk,succ_inj->oV,succ_ne_zero->oi,
 sum_univ_castSucc->pl,sum_univ_four->pp,sum_univ_one->tr,sum_univ_six->pz,sum_univ_three->qw,
 sum_univ_two->rO,val->ot,val_cast->nR,val_castAdd->nW,val_castSucc->tq,val_natAdd->pS,val_one->qD,
 val_succ->rE,val_two->t1,val_zero->nZ,zero_eta->sL
open Finset renaming card_empty->t0,card_image_of_injOn->rV,card_insert_of_notMem->rK,
 card_le_card->r7,card_univ->np,image->tu,induction_on->nh,le_sup->s8,measurable_sum->su,
 mem_filter->o2,mem_image->rz,mem_insert_of_mem->ox,mem_insert_self->pb,mem_product->sS,
 mem_range->nV,mem_singleton->sA,mem_univ->mj,mul_sum->md,prod_insert->rl,range->oa,
 single_le_sum->po,subset_univ->rk,sum_add_distrib->mq,sum_apply->ry,sum_attach->sZ,sum_bij->tm,
 sum_comm->mE,sum_congr->m7,sum_const->nF,sum_empty->ta,sum_eq_single->mw,sum_eq_zero->mz,
 sum_eq_zero_iff_of_nonneg->pK,sum_insert->nu,sum_ite_eq'->pC,sum_ite_eq->rr,sum_le_sum->pJ,
 sum_mul->mN,sum_neg_distrib->qK,sum_nonneg->pI,sum_pair->rJ,sum_sigma'->sY,sum_singleton->pZ,
 sum_smul->te,sum_sub_distrib->mK,sum_subset->rq,sup_le->rd,univ->mI,univ_unique->rj
open Finsupp renaming mem_span_range_iff_exists_finsupp->pc,sum_fintype->qX
open Fintype renaming bijective_iff_injective_and_card->qO,card_fin->nb,card_perm->nx,
 linearIndependent_iff->o1,sum_prod_type->nt,sum_sum_type->oR
open Function renaming Injective->p5,comp_apply->oj,comp_def->mT,ne_iff->pa,uncurry->qy,update->ml,
 update_of_ne->mo,update_self->mO
open HasCompactSupport renaming of_compactSpace->n3
open HasDerivAt renaming const_mul->pO,fun_sum->mX
open HasFDerivAt renaming comp_hasDerivAt->rp
open Int renaming cast_add->tJ,cast_mul->tI,ofNat->tp,one_le_abs->sa
open IsUnit renaming mk0->tG,unit_spec->rx
open LinearMap renaming coe_mk->sK,map_span->ss
open Matrix renaming add_apply->mJ,add_mul->tl,adjugate_apply->sr,conjTranspose->pY,
 conjTranspose_apply->mx,cons_val->rI,cons_val_one->oW,cons_val_zero->oT,det->tF,det_apply'->qu,
 det_mul->qj,det_one->tk,diag_apply->oA,diagonal->mr,diagonal_apply->oq,diagonal_apply_eq->qx,
 diagonal_apply_ne->o7,diagonal_conjTranspose->rD,diagonal_eq_diagonal_iff->pN,
 diagonal_mul_diagonal->q6,exp_add_of_commute->ql,exp_diagonal->r0,exp_units_conj->sp,ext->qJ,
 fromBlocks->nM,fromBlocks_conjTranspose->rt,fromBlocks_multiply->rU,inv_def->rT,
 linfty_opNorm_def->ow,map_mul->rS,map_one->tj,mem_unitaryGroup_iff'->q5,mem_unitaryGroup_iff->og,
 mulVec->oU,mulVecLin->oJ,mulVec_mulVec->sz,mulVec_smul->sR,mul_add->oy,mul_apply->mc,mul_assoc->mg,
 mul_neg->rR,mul_nonsing_inv->ol,mul_one->oX,mul_smul->o9,mul_sum->rQ,neg_apply->qC,neg_mul->qi,
 nonsing_inv_mul->nU,of->oe,of_apply->nO,one_apply->n7,one_apply_eq->qa,one_apply_ne->sJ,
 one_mulVec->ro,scalar_apply->sI,single->mA,single_apply->mF,single_mul_single_same->pX,
 smul_apply->mH,smul_mul->oD,star_eq_conjTranspose->oC,sub_apply->mC,sub_mulVec->sX,sum_apply->oI,
 trace->o8,trace_add->t9,trace_diagonal->sn,trace_mul_cycle->p9,trace_neg->t8,trace_smul->pk,
 trace_sub->t7,trace_transpose->si,transpose_apply->p8,transpose_mul->sy,unitaryGroup->q9,
 zero_apply->oz
open MeasureTheory.Measure renaming Regular->t6,haarScalarFactor->rZ,map_apply->sQ,map_map->t5
open MeasureTheory renaming continuous_of_dominated->os,integral_prod->ri
open Metric renaming ball_mem_nhds->nN,closedBall->qt,isOpen_ball->oK,mem_ball->td,mem_nhds_iff->oG
open Module renaming finrank->ti
open MultilinearMap renaming coe_mk->mV
open Multiset renaming mem_toFinset->qI
open MvPolynomial renaming eval->nd,eval_C->rY,eval_X->rX,eval_add->rN,eval_mul->rM,
 induction_on->q4
open NNReal renaming coe_le_coe->pH
open Nat renaming add_comm->rC,cast_injective->pE,cast_lt->tM,cast_ne_zero->mR,cast_nonneg->qf,
 cast_ofNat->tA,cast_one->sH,cast_succ->tE,cast_zero->rn,eq_zero_of_le_zero->sG,
 exists_eq_succ_of_ne_zero->pe,factorial->rm,factorial_ne_zero->mP,factorial_one->qB,
 factorial_succ->tc,factorial_two->th,factorial_zero->qs,le_of_not_lt->qN,lt_of_le_of_ne->rs,
 lt_succ_iff->qV,lt_succ_self->rL,mul_comm->sF,strong_induction_on->qM,sub_ne_zero_of_lt->qW,
 sub_self->tH,sub_zero->sE,succ_add->mL,succ_ne_zero->oh
open NormedSpace renaming exp->mB,expSeries_summable'->qZ,exp_continuous->q3,exp_eq_tsum->rH
open Pi renaming add_apply->nv,neg_apply->rG,pow_apply->tL,smul_apply->mU,sub_apply->nD,
 zero_apply->qH
open Polynomial renaming C->t4,X->rP,eq_C_of_natDegree_eq_zero->qR,eval_X->qY,eval_one->pn,
 eval_zero->ph,mem_roots->qG
open Prod renaming ext->nQ,fst->rv,snd->sP
open Projectivization renaming mk_eq_mk_iff->oQ,mk_rep->oO,rep_nonzero->nB
open Real renaming arctan->o5,continuous_cos->o4,continuous_sin->o3,cos->mi,cos_neg->tD,
 cos_pi_div_six->sW,cos_pi_div_two->rh,cos_pos_of_mem_Ioo->sm,cos_sq_add_sin_sq->qQ,
 hasDerivAt_cos->rg,hasDerivAt_sin->qe,norm_eq_abs->qF,norm_of_nonneg->sV,pi->mm,pi_pos->nJ,sin->mn,
 sin_neg->tC,sin_pi_div_six->sU,sin_pi_div_two->qd,sin_zero->tz,sqrt->sl,tan->p0,
 tan_eq_sin_div_cos->oZ,two_le_pi->s7
open Set renaming Icc->o6,Ioc->rB,Ioc_subset_Icc_self->oF,Ioo->sD,Ioo_subset_Icc_self->pG,range->py,
 subset_univ->tt,uIcc->ty,uIcc_of_le->qr,univ->pR
open SubNegMonoid renaming zsmul_neg'->qh,zsmul_succ'->qc
open Submodule renaming add_mem->rc,map->pM,mem_span_singleton->pV,smul_mem->ny,span->n9,
 span_le->pD,span_singleton_smul_eq->rb,sub_mem->sx,subset_span->mM
open Subtype renaming ext->ni,val->nc
open Sum renaming elim->op,elim_inr->sC,inl_ne_inr->tx,inr_ne_inl->tw
open Unitary renaming conjStarAlgAut_apply->q0
open Units renaming smul_def->oY,val_mul->ts
open intervalIntegral renaming continuous_parametric_intervalIntegral_of_continuous'->pd,
 integral_add->pB,integral_const_mul->nG,integral_eq_sub_of_hasDerivAt->n4,integral_finsetSum->pg,
 integral_of_le->ns,integral_smul->qP,integral_sub->oP
open Set Filter Topology MeasureTheory Matrix Complex BigOperators
open Matrix.Norms.Operator OMA.S_mo_326330
private abbrev tN:=MvPolynomial
private abbrev tO:=Polynomial
private abbrev tP:=MeasurableSpace
private abbrev tQ{n m}(h:n=m):=finCongr h
private abbrev tR{m n}:Fin m⊕Fin n≃Fin (m+n):=finSumFinEquiv
private lemma tS{X Y}[TopologicalSpace X][TopologicalSpace Y]{y:Y}:
 Continuous (fun _:X=>y):=continuous_const
private lemma tT{α}[TopologicalSpace α]{p:α->Prop}:
 Continuous (Subtype.val:Subtype p->α):=continuous_subtype_val
private lemma tU{α β}{a b:α}(f:α->β)(h:a=b):f a=f b:=congr_arg f h
private lemma tV{α}{β:α->Sort _}{f g:(x:α)->β x}(h:f=g)(a:α):f a=g a:=congr_fun h a
private lemma tW{α}[Mul α](a b:α):a•b=a*b:=smul_eq_mul a b
private lemma tX{X Y}[TopologicalSpace X][TopologicalSpace Y]:
 Continuous (Prod.fst:X×Y->X):=continuous_fst
private lemma tY{X Y}[TopologicalSpace X][TopologicalSpace Y]:
 Continuous (Prod.snd:X×Y->Y):=continuous_snd
private lemma tZ{X}[TopologicalSpace X]:Continuous (id:X->X):=continuous_id
private lemma u0{E}[SeminormedAddGroup E](a:E):0≤‖a‖:=norm_nonneg a
private lemma u1{α}[Preorder α]{a b:α}(h:b<a):a≠b:=ne_of_gt h
private lemma u2{ι A X}[AddCommMonoid A][TopologicalSpace A][ContinuousAdd A]
 [TopologicalSpace X]{f:ι->X->A}(s:Finset ι)(h:∀i∈s,Continuous (f i)):
 Continuous (fun a=>∑ i∈s,f i a):=continuous_finsetSum s h
private lemma u3{α β}[AddCommMonoid β]{s:Finset α}{f g:α->β}(h:∀x∈s,f x=g x):
 s.sum f=s.sum g:=Finset.sum_congr rfl h
noncomputable section
private abbrev U4:=q9 (Fin 4) ℂ
private lemma bB(g:U4):g.1*g.1ᴴ=1:=(og.mp g.2)
private lemma bs(g:U4):g.1ᴴ*g.1=1:=(q5.mp g.2)
private lemma jo(g:U4):(g⁻¹:U4).1=g.1ᴴ:=rfl
private instance:CompactSpace U4:=by
 rw[<-isCompact_univ_iff];have h:IsClosed (q9 (Fin 4) ℂ:Set (Matrix (Fin 4) (Fin 4) ℂ)):=by
  have g:IsClosed {A:Matrix (Fin 4) (Fin 4) ℂ | star A*A=1}:=isClosed_eq (continuous_star.mul tZ) tS
  have s:IsClosed {A:Matrix (Fin 4) (Fin 4) ℂ | A*star A=1}:=
   isClosed_eq (continuous_id.mul continuous_star) tS
  convert g.inter s using 1
  ext A;exact Unitary.mem_iff
 have o:Bornology.IsBounded (q9 (Fin 4) ℂ:Set (Matrix (Fin 4) (Fin 4) ℂ)):=by
  rw[Metric.isBounded_iff_subset_closedBall 0];refine⟨4,fun A t=> ?_⟩
  rw[mem_closedBall_zero_iff,ow]
  change ((mI.sup fun i:Fin 4=>∑ j:Fin 4,‖A i j‖₊ : NNReal):ℝ)≤((4:NNReal):ℝ);rw[pH]
  refine rd fun i _=> ?_
  have c:((A*Aᴴ) i i).re=1:=by have g:A*Aᴴ=1:=og.mp t;rw[g];simp
  have d:∑ j:Fin 4,‖A i j‖ ^ 2=1:=by
   rw[<-c];simp only[mc,mx,qT];refine u3 fun j _=> ?_
   change ‖A i j‖ ^ 2=(A i j*starRingEnd ℂ (A i j)).re;rw[nP,oS,pu]
  have r:∀j:Fin 4,(‖A i j‖₊ : ℝ)≤1:=fun j=>by
   have g : ‖A i j‖ ^ 2≤1:=by rw[<-d];exact po (fun l _=>sq_nonneg ‖A i l‖) (mj j)
   change ‖A i j‖ ≤ 1;nlinarith[u0 (A i j)]
  have e:(↑(∑ j:Fin 4,‖A i j‖₊):ℝ)≤4:=by
   push_cast
   calc ∑ j:Fin 4,(‖A i j‖₊ : ℝ)≤∑ _j:Fin 4,(1:ℝ):=
         pJ fun j _=>r j
     _ = 4:=by norm_num
  exact_mod_cast e
 exact isCompact_iff_isCompact_univ.mp (Metric.isCompact_of_isClosed_isBounded h o)
private instance:IsTopologicalGroup U4:={
 continuous_mul:=nz ((continuous_subtype_val.comp tX).mul (continuous_subtype_val.comp tY)) _
 continuous_inv:=nz continuous_subtype_val.star _ }
private def ld:Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
 carrier:={ξ:Matrix (Fin 4) (Fin 4) ℂ | ξᴴ+ξ=0}
 zero_mem':=by simp
 add_mem' {a b} ha hb:=by
  change (a+b)ᴴ+(a+b)=0;rw[conjTranspose_add]
  calc aᴴ+bᴴ+(a+b)
      = (aᴴ+a)+(bᴴ+b):=by abel
    _ = 0:=by rw[ha,hb,add_zero]
 smul_mem' c {a} ha:=by
  change (c•a)ᴴ+c•a=0;have d:(c•a)ᴴ=c•aᴴ:=by ext i j;simp[mx,mD,o0]
  rw[d,<-smul_add,ha,smul_zero]
private abbrev aa:=ld
private lemma eC(ξ:aa):ξ.1ᴴ = -ξ.1:=eq_neg_of_add_eq_zero_left ξ.2
private def al(ξ c:aa):aa:=⟨ξ.1*c.1-c.1*ξ.1,by
 change (ξ.1*c.1-c.1*ξ.1)ᴴ+(ξ.1*c.1-c.1*ξ.1)=0
 rw[conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,eC ξ,eC c];noncomm_ring⟩
private lemma cy(ξ c:aa):al ξ c = -al c ξ:=by
 apply ni;change ξ.1*c.1-c.1*ξ.1 = -(c.1*ξ.1-ξ.1*c.1);abel
private lemma fr(c d e:aa):al (c+d) e=al c e+al d e:=by
 apply ni;change (c.1+d.1)*e.1-e.1*(c.1+d.1)=(c.1*e.1-e.1*c.1)+(d.1*e.1-e.1*d.1);noncomm_ring
private lemma f7(c:ℝ)(ξ d:aa):al (c•ξ) d=c•al ξ d:=by
 apply ni;change (c•ξ.1)*d.1-d.1*(c•ξ.1)=c•(ξ.1*d.1-d.1*ξ.1);rw[oD,o9,smul_sub]
private lemma k5(a b c:aa) : al a (al b c)+al b (al c a)+al c (al a b)=0:=by
 apply ni
 change a.1*(b.1*c.1-c.1*b.1)-(b.1*c.1-c.1*b.1)*a.1 +(b.1*(c.1*a.1-a.1*c.1)-(c.1*a.1-a.1*c.1)*b.1) +
  (c.1*(a.1*b.1-b.1*a.1)-(a.1*b.1-b.1*a.1)*c.1)=0
 noncomm_ring
private def bC(k:U4)(ξ:aa):aa:=⟨k.1*ξ.1*k.1ᴴ,by
 change (k.1*ξ.1*k.1ᴴ)ᴴ+k.1*ξ.1*k.1ᴴ=0
 rw[conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,eC ξ];simp[mg]⟩
private def kO(k:U4):aa →ₗ[ℝ] aa where
 toFun:=bC k
 map_add' a b:=by apply ni;change k.1*(a.1+b.1)*k.1ᴴ=k.1*a.1*k.1ᴴ+k.1*b.1*k.1ᴴ;noncomm_ring
 map_smul' c a:=by apply ni;change k.1*(c•a.1)*k.1ᴴ=c•(k.1*a.1*k.1ᴴ);rw[o9,oD]
private lemma jJ(ξ:aa):mB ξ.1∈q9 (Fin 4) ℂ:=by
 rw[og,oC,<-Matrix.exp_conjTranspose,eC ξ,<-ql ξ.1 (-ξ.1) (Commute.neg_right (Commute.refl ξ.1)),
  add_neg_cancel,NormedSpace.exp_zero]
private def ax(ξ:aa):U4:=⟨mB ξ.1,jJ ξ⟩
private def ah(g:U4)(ξ:aa)(t:ℝ):U4:=g*ax (t•ξ)
private lemma aO(g:U4)(ξ:aa):ah g ξ 0=g:=by apply ni;change g.1*mB (0•ξ.1)=g.1;simp
private lemma jp(k:U4)(ξ:aa) : k*ax ξ*k⁻¹=ax (bC k ξ):=by
 apply ni;have d:IsUnit k.1:=⟨⟨k.1,k.1ᴴ,bB k,bs k⟩,rfl⟩;change k.1*mB ξ.1*k.1ᴴ =mB (k.1*ξ.1*k.1ᴴ)
 have e:(↑d.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)*k.1=1:=d.unit.inv_mul
 have c:(↑d.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)=k.1ᴴ:=by
  rw[<-mul_one (↑d.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ),<-bB k,<-mg,e,one_mul]
 rw[<-c];have g:=(sp d.unit ξ.1).symm;simpa only[c,rx,mg]using g
private def ap{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](F:U4->E):Prop:=
 ∀g:U4,∃c:Matrix (Fin 4) (Fin 4) ℂ->E,ContDiffAt ℝ ⊤ c g.1∧∀ᶠ h in nhds g,F h=c h.1
private lemma cF{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](c:E) : ap (fun _:U4=>c):=
 fun _=>⟨fun _=>c,contDiffAt_const,mh fun _=>rfl⟩
private lemma ap.continuous {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:U4->E} (d:ap F):Continuous F:=by
 rw[continuous_iff_continuousAt];intro g;rcases d g with⟨Ft,c,heq⟩
 exact(c.continuousAt.comp continuous_subtype_val.continuousAt).congr (heq.mono fun _ h=>h.symm)
private lemma ap.add {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G:U4->E} (o:ap F) (r:ap G):ap (F+G):=by
 intro g;rcases o g with⟨Ft,c,d⟩;rcases r g with⟨Gt,e,l⟩
 exact⟨Ft+Gt,c.add e,(d.and l).mono fun h ⟨s,t⟩=>congr_arg₂ (· + ·) s t⟩
private lemma ap.sub {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G:U4->E} (o:ap F) (r:ap G):ap (F-G):=by
 intro g;rcases o g with⟨Ft,c,d⟩;rcases r g with⟨Gt,e,l⟩
 exact⟨Ft-Gt,c.sub e,(d.and l).mono fun h ⟨s,t⟩=>congr_arg₂ (· - ·) s t⟩
private lemma ap.neg {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:U4->E} (e:ap F):ap (-F):=by
 intro g;rcases e g with⟨Ft,c,d⟩;exact⟨-Ft,c.neg,d.mono fun h l=>tU Neg.neg l⟩
private lemma ap.sum {c E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (s:Finset c) {F:c->U4->E} (d:∀i∈s,ap (F i)) :
   ap (fun g=>∑i∈s,F i g):=by
 classical
 induction s using nh with
 | empty=>simpa using cF (0:E)
 | insert a s ha ih=>
   have e:=d a (pb a s);have h:=ih fun i l=>d i (ox l);have :=e.add h;convert this using 1
   ext g;simp[nu ha]
private lemma ap.lq {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (L:E →L[ℝ] F)
  {f:U4->E} (d:ap f):ap (fun g=>L (f g)):=by
 intro g;rcases d g with⟨ft,c,heq⟩
 exact⟨fun X=>L (ft X),L.contDiff.contDiffAt.comp g.1 c,heq.mono fun h e=>by simp[e]⟩
private lemma ap.lj {c d F:Type*} [NormedAddCommGroup c] [NormedSpace ℝ c]
  [NormedAddCommGroup d] [NormedSpace ℝ d] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B:c →L[ℝ] d →L[ℝ] F) {o:U4->c} {r:U4->d}
  (z:ap o) (A:ap r):ap (fun g=>B (o g) (r g)):=by
 intro g;rcases z g with⟨s,e,w⟩;rcases A g with⟨t,l,y⟩
 exact⟨fun X=>B (s X) (t X),B.isBoundedBilinearMap.contDiff.contDiffAt.comp g.1
  (e.prodMk l),(w.and y).mono fun h ⟨D,e2⟩=>by simp[D,e2]⟩
private lemma ap.lr {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (c:ℂ) {F:U4->E} (hF:ap F) :
  ap (fun g=>c•F g):=
 hF.lq {
   toLinearMap:={
    toFun:=fun x=>c•x
    map_add':=fun x y=>smul_add c x y
    map_smul':=fun r x=>by rw[smul_comm];rfl }
   cont:=continuous_const.smul tZ }
private def a5 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ:aa) (F:U4->E) (g:U4):E:=
 deriv (fun t:ℝ=>F (ah g ξ t)) 0
private lemma gO(ξ:aa)(t:ℝ) : HasDerivAt (fun s:ℝ=>mB (s•ξ.1)) (mB (t•ξ.1)*ξ.1) t:=by
 have c:∀s:ℝ,mB (s•ξ.1) =mB (t•ξ.1)*mB ((s-t)•ξ.1):=fun s=>by
  rw[<-ql (t•ξ.1) ((s-t)•ξ.1)
   (((Commute.refl ξ.1).smul_left t).smul_right (s-t)),<-add_smul,add_sub_cancel]
 have o:=hasFDerivAt_exp_zero_of_radius_pos (𝕂 := ℝ) (𝔸 := Matrix (Fin 4) (Fin 4) ℂ)
  (NormedSpace.expSeries_radius_eq_top (𝕂 := ℝ) (𝔸 := Matrix (Fin 4) (Fin 4) ℂ) ▸
   ENNReal.zero_lt_top)
 have d:=((hasDerivAt_id t).sub_const t).smul_const ξ.1
 have e:HasFDerivAt (mB:Matrix (Fin 4) (Fin 4) ℂ->Matrix (Fin 4) (Fin 4) ℂ)
   (1:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ) ((id t-t)•ξ.1):=by
  rwa[id_eq,sub_self,zero_smul]
 have h:=e.comp_hasDerivAt t d
 let l:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ:=
  nA ℝ (Matrix (Fin 4) (Fin 4) ℂ) (mB (t•ξ.1)) 1
 have g:=l.hasFDerivAt.comp_hasDerivAt t h
 have r:l ((1:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ) ((1:ℝ)•ξ.1)) =
   mB (t•ξ.1)*ξ.1:=by
  change mB (t•ξ.1)*((1:ℝ)•ξ.1)*1=_;rw[one_smul,mul_one]
 exact(r ▸ g).congr_of_eventuallyEq (mh fun s=>by
  change mB (s•ξ.1)=mB (t•ξ.1)*mB ((s-t)•ξ.1)*1;rw[mul_one];exact c s)
private lemma bD(g:U4)(ξ:aa)(t:ℝ) : HasDerivAt (fun s:ℝ=>(ah g ξ s).1) ((ah g ξ t).1*ξ.1) t:=by
 let c:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ:=
  nA ℝ (Matrix (Fin 4) (Fin 4) ℂ) g.1 1
 have h:=c.hasFDerivAt.comp_hasDerivAt t (gO ξ t);have d:c (mB (t•ξ.1)*ξ.1)=(ah g ξ t).1*ξ.1:=by
  change g.1*(mB (t•ξ.1)*ξ.1)*1=(g.1*mB (t•ξ.1))*ξ.1;rw[mul_one,mg]
 exact(d ▸ h).congr_of_eventuallyEq (mh fun s=>by
  change g.1*mB (s•ξ.1)=g.1*mB (s•ξ.1)*1;rw[mul_one])
private lemma dP(g:U4)(ξ:aa):Continuous (ah g ξ):=by
 refine nz ?_ _
 exact continuous_const.mul (q3.comp (continuous_id.smul tS:Continuous fun s:ℝ=>s•ξ.1))
private lemma ap.lE {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:U4->E} (w:ap F) (g:U4) (ξ:aa) (t:ℝ) :
  HasDerivAt (fun s:ℝ=>F (ah g ξ s)) (a5 ξ F (ah g ξ t)) t:=by
 rcases w (ah g ξ t) with⟨Ft,l,heq⟩
 have h:HasFDerivAt Ft (fderiv ℝ Ft (ah g ξ t).1) (ah g ξ t).1:=
  (l.differentiableAt (by simp)).hasFDerivAt
 have y:HasDerivAt (fun s:ℝ=>F (ah (ah g ξ t) ξ s))
   (fderiv ℝ Ft (ah g ξ t).1 ((ah g ξ t).1*ξ.1)) 0:=by
  have o:HasDerivAt (fun s:ℝ=>(ah (ah g ξ t) ξ s).1) ((ah g ξ t).1*ξ.1) 0:=by
   simpa only[aO]using bD (ah g ξ t) ξ 0
  have e:HasFDerivAt Ft (fderiv ℝ Ft (ah g ξ t).1) (ah (ah g ξ t) ξ 0).1:=by simpa only[aO]using h
  have d:=rp (0:ℝ) e o;have r:Tendsto (ah (ah g ξ t) ξ) (nhds 0) (nhds (ah g ξ t)):=by
   simpa only[aO]using((dP (ah g ξ t) ξ).continuousAt (x:=0)).tendsto
  have c:(fun s:ℝ=>F (ah (ah g ξ t) ξ s)) =ᶠ[nhds 0]
    (fun s:ℝ=>Ft (ah (ah g ξ t) ξ s).1):=r.eventually heq
  exact d.congr_of_eventuallyEq c
 rw[a5,y.deriv];have d:=h.comp_hasDerivAt t (bD g ξ t)
 have c:(fun s:ℝ=>F (ah g ξ s)) =ᶠ[nhds t] (fun s:ℝ=>Ft (ah g ξ s).1):=
  (dP g ξ).continuousAt.eventually heq
 exact d.congr_of_eventuallyEq c
private lemma bR {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:U4->E} {o:Matrix (Fin 4) (Fin 4) ℂ->E} {g:U4} (r:ContDiffAt ℝ ⊤ o g.1)
  (heq:∀ᶠ h in nhds g,F h=o h.1) (ξ:aa) :
  a5 ξ F g=fderiv ℝ o g.1 (g.1*ξ.1):=by
 have e:=(r.differentiableAt (by simp)).hasFDerivAt;have l:=bD g ξ 0;rw[aO]at l;rw[<-aO g ξ]at e
 have c:=e.comp_hasDerivAt (0:ℝ) l;rw[aO]at c;have t:Tendsto (ah g ξ) (nhds 0) (nhds g):=by
  simpa only[aO]using((dP g ξ).continuousAt (x:=0)).tendsto
 have d:(fun s:ℝ=>F (ah g ξ s)) =ᶠ[nhds 0] (fun s:ℝ=>o (ah g ξ s).1):=t.eventually heq
 exact(c.congr_of_eventuallyEq d).deriv
private lemma ap.lJ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:U4->E} (t:ap F) (ξ:aa):ap (a5 ξ F):=by
 intro g;rcases t g with⟨Ft,o,heq⟩
 obtain⟨V,c,l⟩:=o.contDiffOn (m:=(⊤ : WithTop ℕ∞)) (le_refl _) (by simp);rcases oG.mp c with⟨w,r,d⟩
 have y:ContDiffAt ℝ ⊤ (fun X:Matrix (Fin 4) (Fin 4) ℂ=>fderiv ℝ Ft X (X*ξ.1)) g.1:=by
  exact(o.fderiv_right (m:=(⊤ : WithTop ℕ∞)) (by simp)).clm_apply (contDiff_id.mul
    contDiff_const).contDiffAt
 refine⟨fun X=>fderiv ℝ Ft X (X*ξ.1),y,?_⟩
 have e:∀ᶠ h in nhds g,(∀ᶠ h' in nhds h,F h'=Ft h'.1)∧h.1∈Metric.ball g.1 w:=
  heq.eventually_nhds.and (continuous_subtype_val.continuousAt.eventually (nN g.1 r))
 exact e.mono fun h ⟨heqh,s⟩=>bR (l.contDiffAt (om (oK.mem_nhds s) d)) heqh ξ
private lemma cY {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:U4->E} (l:ap F) (g:U4) :
  ∀(c:ℝ) (d e:aa),a5 (c•d+e) F g=c•a5 d F g+a5 e F g:=by
 rcases l g with⟨Ft,h,heq⟩;intro c d e;simp only[bR h heq]
 have:g.1*(c•d+e).1=c•(g.1*d.1)+g.1*e.1:=by change g.1*(c•d.1+e.1)=_;rw[mul_add,o9]
 rw[this,map_add,map_smul]
private lemma jK {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:U4->E} (L:ap F) (ξ c:aa) (g:U4) :
  a5 ξ (a5 c F) g-a5 c (a5 ξ F) g=a5 (al ξ c) F g:=by
 rcases L g with⟨Ft,d,heq⟩;obtain⟨V,e,r⟩:=d.contDiffOn (m:=(⊤ : WithTop ℕ∞)) (le_refl _) (by simp)
 rcases oG.mp e with⟨N,B,l⟩;have s:∀A:aa,∀ᶠ h in nhds g,a5 A F h=fderiv ℝ Ft h.1 (h.1*A.1):=by
  intro A
  refine(heq.eventually_nhds.and
   (continuous_subtype_val.continuousAt.eventually (nN g.1 B))).mono ?_
  intro h ⟨heqh,D⟩;exact bR (r.contDiffAt (om (oK.mem_nhds D) l)) heqh A
 have K:∀a b:aa,a5 a (a5 b F) g =
    fderiv ℝ (fderiv ℝ Ft) g.1 (g.1*a.1) (g.1*b.1)+fderiv ℝ Ft g.1 (g.1*a.1*b.1):=by
  intro a b
  have G:HasFDerivAt (fderiv ℝ Ft) (fderiv ℝ (fderiv ℝ Ft) g.1) g.1:=
   ((d.fderiv_right (m:=(⊤ : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have t:HasFDerivAt (fun X:Matrix (Fin 4) (Fin 4) ℂ=>X*b.1)
    ((nA ℝ (Matrix (Fin 4) (Fin 4) ℂ) 1 b.1)) g.1:=
   ((nA ℝ (Matrix (Fin 4) (Fin 4) ℂ) 1 b.1).hasFDerivAt).congr_of_eventuallyEq (mh fun X=>by simp)
  have o:=G.clm_apply t
  have H:ContDiffAt ℝ ⊤ (fun X:Matrix (Fin 4) (Fin 4) ℂ=>fderiv ℝ Ft X (X*b.1)) g.1:=
   (d.fderiv_right (m:=(⊤ : WithTop ℕ∞)) (by simp)).clm_apply (contDiff_id.mul
     contDiff_const).contDiffAt
  rw[bR H (s b) a]
  have w:fderiv ℝ (fun X:Matrix (Fin 4) (Fin 4) ℂ=>fderiv ℝ Ft X (X*b.1)) g.1=_:=o.fderiv;rw[w]
  change (fderiv ℝ Ft g.1) (1*(g.1*a.1)*b.1)+(fderiv ℝ (fderiv ℝ Ft) g.1) (g.1*a.1) (g.1*b.1)=_
  rw[one_mul,mg,add_comm]
 rw[K ξ c,K c ξ,bR d heq (al ξ c)]
 have y:fderiv ℝ (fderiv ℝ Ft) g.1 (g.1*ξ.1) (g.1*c.1) =
   fderiv ℝ (fderiv ℝ Ft) g.1 (g.1*c.1) (g.1*ξ.1):=
  d.isSymmSndFDerivAt (by simp) (g.1*ξ.1) (g.1*c.1)
 have z:g.1*(al ξ c).1=g.1*ξ.1*c.1-g.1*c.1*ξ.1:=by change g.1*(ξ.1*c.1-c.1*ξ.1)=_;noncomm_ring
 rw[y,z,map_sub];abel
private lemma iy {e l F:Type*} [NormedAddCommGroup e] [NormedSpace ℝ e]
  [NormedAddCommGroup l] [NormedSpace ℝ l] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B:e →L[ℝ] l →L[ℝ] F) {c:U4->e} {d:U4->l}
  (w:ap c) (y:ap d) (ξ:aa) (g:U4) :
  a5 ξ (fun h=>B (c h) (d h)) g =B (a5 ξ c g) (d g)+B (c g) (a5 ξ d g):=by
 have o:HasDerivAt (fun s:ℝ=>c (ah g ξ s)) (a5 ξ c g) 0:=by simpa only[aO]using w.lE g ξ 0
 have r:HasDerivAt (fun s:ℝ=>d (ah g ξ s)) (a5 ξ d g) 0:=by simpa only[aO]using y.lE g ξ 0
 have t:HasDerivAt (fun s:ℝ=>B (c (ah g ξ s))) (B (a5 ξ c g)) 0:=B.hasFDerivAt.comp_hasDerivAt 0 o
 rw[a5,(t.clm_apply r).deriv,aO,add_comm]
private lemma k6 {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (L:E →L[ℝ] F)
  {f:U4->E} (c:ap f) (ξ:aa) (g:U4) :
  a5 ξ (fun h=>L (f h)) g=L (a5 ξ f g):=by
 have d:HasDerivAt (fun s:ℝ=>f (ah g ξ s)) (a5 ξ f g) 0:=by simpa only[aO]using c.lE g ξ 0
 exact(L.hasFDerivAt.comp_hasDerivAt 0 d).deriv
private lemma k7 {c E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s:Finset c) {f:c->U4->E} (d:∀i∈s,ap (f i)) (ξ:aa) (g:U4) :
  a5 ξ (fun h=>∑i∈s,f i h) g=∑i∈s,a5 ξ (f i) g:=by
 have h:HasDerivAt (fun t:ℝ=>∑i∈s,f i (ah g ξ t)) (∑i∈s,a5 ξ (f i) g) 0:=
  mX fun i e=>by simpa only[aO]using(d i e).lE g ξ 0
 exact h.deriv
private lemma jq {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c:E) (ξ:aa) (g:U4):a5 ξ (fun _=>c) g=0:=by
 simp[a5]
private lemma ig {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k:U4) {F:U4->E} (ξ:aa) (g:U4) :
  a5 ξ (fun h=>F (h*k)) g=a5 (bC k⁻¹ ξ) F (g*k):=by
 have c:∀t:ℝ,ah g ξ t*k=ah (g*k) (bC k⁻¹ ξ) t:=by
  intro t;have e:=jp k⁻¹ (t•ξ);have d:bC k⁻¹ (t•ξ)=t•bC k⁻¹ ξ:=(kO k⁻¹).map_smul t ξ;rw[d]at e
  simp only[ah,<-e]
  group
 simp only[a5,c]
private instance:tP U4:=borel U4
private instance:BorelSpace U4:=⟨rfl⟩
private def eQ:TopologicalSpace.PositiveCompacts U4 where
 carrier:=univ
 isCompact':=isCompact_univ
 interior_nonempty':=by simp
private def bJ:Measure U4:=Measure.haarMeasure eQ
private instance:Measure.IsHaarMeasure bJ:=Measure.isHaarMeasure_haarMeasure eQ
private instance:SecondCountableTopology U4:=by
 have c:SecondCountableTopology (Matrix (Fin 4) (Fin 4) ℂ):=by
  let e:(Fin 4->Fin 4->ℂ) ≃ₜ Matrix (Fin 4) (Fin 4) ℂ:={
   toFun:=fun f=>f
   invFun:=fun f=>f
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl
   continuous_toFun:=continuous_matrix fun i j=>(continuous_apply j).comp (continuous_apply i)
   continuous_invFun:=continuous_pi fun i=>continuous_pi fun j=>continuous_apply_apply i j }
  exact e.symm.isInducing.secondCountableTopology
 exact @TopologicalSpace.Subtype.secondCountableTopology (Matrix (Fin 4) (Fin 4) ℂ) _ _ c
private instance:IsProbabilityMeasure bJ:=⟨by simpa[bJ,eQ]using Measure.haarMeasure_self (K₀:=eQ)⟩
private abbrev bV(p:ℕ):=AlternatingMap ℝ aa ℂ (Fin p)
private abbrev b7(p:ℕ):=U4->bV p
private def aS{p:ℕ}(α:bV p):b7 p:=fun _=>α
private def ai{p q:ℕ}(h:p=q)(α:bV p):bV q:=α.domDomCongr (tQ h)
private def ac{p q:ℕ}(h:p=q)(ω:b7 p):b7 q:=fun g=>ai h (ω g)
private lemma a7{p q:ℕ}(h:p=q)(α:bV p)(v:Fin q->aa) : ai h α v=α (v∘tQ h):=rfl
private structure aq {p:ℕ} (ω:b7 p):Prop where
 cont:∀v:Fin p->aa,Continuous (fun g=>ω g v)
 lD:∀(v:Fin p->aa) (ξ:aa) (g:U4) (t:ℝ),
  HasDerivAt (fun s=>ω (ah g ξ s) v) (a5 ξ (fun h=>ω h v) (ah g ξ t)) t
 ls:∀(v:Fin p->aa) (ξ:aa),
  Continuous (fun g=>a5 ξ (fun h=>ω h v) g)
 lN:∀(v:Fin p->aa) (g:U4) (c:ℝ) (ξ₁ ξ₂:aa),
  a5 (c•ξ₁+ξ₂) (fun h=>ω h v) g =
   c•a5 ξ₁ (fun h=>ω h v) g+a5 ξ₂ (fun h=>ω h v) g
private def av{p:ℕ}(ω:b7 p):Prop:=∀v:Fin p->aa,ap (fun g=>ω g v)
private lemma av.lv{p:ℕ}{ω:b7 p}(c:av ω):aq ω where
 cont v:=(c v).continuous
 lD v ξ g t:=(c v).lE g ξ t
 ls v ξ:=((c v).lJ ξ).continuous
 lN v g:=cY (c v) g
private lemma cz{p:ℕ}(α:bV p):av (aS α):=fun v=>cF (α v)
private lemma dp{p:ℕ}(α:bV p):aq (aS α):=(cz α).lv
private lemma av.add{p:ℕ}{ω₁ ω₂:b7 p}(c:av ω₁)(d:av ω₂) : av (ω₁+ω₂):=fun v=>(c v).add (d v)
private lemma av.sub{p:ℕ}{ω₁ ω₂:b7 p}(c:av ω₁)(d:av ω₂) : av (ω₁-ω₂):=fun v=>(c v).sub (d v)
private lemma av.neg{p:ℕ}{ω:b7 p}(c:av ω) : av (-ω):=fun v=>(c v).neg
private lemma av.smul{p:ℕ}(c:ℂ){ω:b7 p}(d:av ω) : av (c•ω):=fun v=>(d v).lr c
private lemma a0{c:Type*}{p:ℕ}(s:Finset c)(f:c->bV p)(v:Fin p->aa) : (∑i∈s,f i) v=∑i∈s,f i v:=by
 classical
 induction s using nh with
 | empty=>simp
 | insert a s ha ih=>simp[nu ha,ih]
private lemma av.sum {c:Type*} {p:ℕ} (s:Finset c) {ω:c->b7 p}
  (h:∀i∈s,av (ω i)):av (fun g=>∑i∈s,ω i g):=fun v=>by
 have d:=ap.sum s (F:=fun i g=>ω i g v) (fun i e=>h i e v);simpa only[a0]using d
private lemma av.cast{p q:ℕ}(h:p=q){ω:b7 p}(c:av ω) : av (ac h ω):=fun v=>c (v∘tQ h)
private lemma aq.cast{p q:ℕ}(h:p=q){ω:b7 p}(c:aq ω) :
  aq (ac h ω) where
 cont v:=c.cont (v∘tQ h)
 lD v:=c.lD (v∘tQ h)
 ls v:=c.ls (v∘tQ h)
 lN v:=c.lN (v∘tQ h)
private lemma aq.lK {p:ℕ} {ω₁ ω₂:b7 p} (c:aq ω₁) (d:aq ω₂) (v:Fin p->aa) (ξ:aa) (g:U4) :
  a5 ξ (fun h=>(ω₁+ω₂) h v) g =a5 ξ (fun h=>ω₁ h v) g+a5 ξ (fun h=>ω₂ h v) g:=by
 have e:HasDerivAt (fun s=>ω₁ (ah g ξ s) v) (a5 ξ (fun h=>ω₁ h v) g) 0:=by
  simpa only[aO]using c.lD v ξ g 0
 have l:HasDerivAt (fun s=>ω₂ (ah g ξ s) v) (a5 ξ (fun h=>ω₂ h v) g) 0:=by
  simpa only[aO]using d.lD v ξ g 0
 exact(e.add l).deriv
private lemma aq.lL {p:ℕ} (c:ℂ) {ω:b7 p} (d:aq ω) (v:Fin p->aa) (ξ:aa) (g:U4) :
  a5 ξ (fun h=>(c•ω) h v) g=c*a5 ξ (fun h=>ω h v) g:=by
 have e:HasDerivAt (fun s=>ω (ah g ξ s) v) (a5 ξ (fun h=>ω h v) g) 0:=by
  simpa only[aO]using d.lD v ξ g 0
 exact(e.const_mul c).deriv
private lemma aq.add{p:ℕ}{ω₁ ω₂:b7 p}(d:aq ω₁)(e:aq ω₂) :
  aq (ω₁+ω₂) where
 cont v:=(d.cont v).add (e.cont v)
 lD v ξ g t:=by rw[d.lK e];exact(d.lD v ξ g t).add (e.lD v ξ g t)
 ls v ξ:=by simp_rw[d.lK e];exact(d.ls v ξ).add (e.ls v ξ)
 lN v g c ξ₁ ξ₂:=by simp only[d.lK e,d.lN,e.lN,smul_add];abel
private lemma aq.smul{p:ℕ}(a:ℂ){ω:b7 p}(d:aq ω) :
  aq (a•ω) where
 cont v:=continuous_const.mul (d.cont v)
 lD v ξ g t:=by rw[d.lL a];exact(d.lD v ξ g t).const_mul a
 ls v ξ:=by simp_rw[d.lL a];exact continuous_const.mul (d.ls v ξ)
 lN v g c ξ₁ ξ₂:=by simp only[d.lL a,d.lN,mD];ring
private lemma aq.neg{p:ℕ}{ω:b7 p}(c:aq ω):aq (-ω):=by simpa using c.smul (-1:ℂ)
private lemma aq.sub{p:ℕ}{ω₁ ω₂:b7 p}(c:aq ω₁)(d:aq ω₂) : aq (ω₁-ω₂):=by
 rw[sub_eq_add_neg];exact c.add d.neg
private lemma aq.sum {c:Type*} {p:ℕ} (s:Finset c) {ω:c->b7 p}
   (h:∀i∈s,aq (ω i)):aq (fun g=>∑i∈s,ω i g):=by
 classical
 induction s using nh with
 | empty=>simp only[ta];exact dp (0:bV p)
 | insert a s ha ih=>
   have d:=(h a (pb a s)).add (ih fun i e=>h i (ox e));convert d using 1
   ext g v;simp[nu ha]
private lemma d4 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:U4->E} (B:Continuous F) (k:U4) :
  ∫ g:U4,F (g*k) ∂bJ=∫ g:U4,F g ∂bJ:=by
 let h:Measure U4:=Measure.map (fun g:U4=>g*k) bJ
 have d:Measurable (fun g:U4=>g*k):=(continuous_id.mul tS).measurable
 have r:Measure.IsMulLeftInvariant h:=⟨fun x=>by
   have o:Measurable (fun g:U4=>x*g):=(continuous_const.mul tZ).measurable;rw[t5 o d]
   have e:((fun g:U4=>x*g)∘fun g:U4=>g*k) =
    ((fun g:U4=>g*k)∘fun g:U4=>x*g):=funext fun g=>(mul_assoc x g k).symm
   rw[e,<-t5 d o,map_mul_left_eq_self]⟩
 have z:t6 h:=t6.map (Homeomorph.mulRight k)
 have A:IsFiniteMeasure h:=⟨by rw[sQ d MeasurableSet.univ,preimage_univ];exact measure_lt_top _ _⟩
 have c:h=rZ h bJ•bJ:=Measure.isMulInvariant_eq_smul_of_compactSpace h bJ;have l:rZ h bJ=1:=by
  have t:=tU (fun m:Measure U4=>m univ) c
  simp only[Measure.smul_apply,measure_univ,ENNReal.smul_def,tW,mul_one]at t
  rw[sQ d MeasurableSet.univ,preimage_univ,measure_univ]at t;exact ENNReal.coe_eq_one.mp t.symm
 have s:h=bJ:=by rw[c,l,one_smul]
 have w:=integral_map (μ:=bJ) d.aemeasurable B.aestronglyMeasurable
 change ∫ y:U4,F y ∂h=∫ x:U4,F (x*k) ∂bJ at w;rw[s]at w;exact w.symm
private lemma aq.lI {p:ℕ} {ω:b7 p} (d:aq ω) (v:Fin p->aa) (ξ:aa) :
  ∫ g:U4,a5 ξ (fun h=>ω h v) g ∂bJ=0:=by
 obtain⟨C,l⟩:∃C:ℝ,∀g:U4,‖a5 ξ (fun h=>ω h v) g‖ ≤ C:=by
  rcases isCompact_univ.exists_bound_of_continuousOn (d.ls v ξ).continuousOn with⟨C,l⟩
  exact⟨C,fun g=>l g (mem_univ g)⟩
 have c:HasDerivAt (fun t:ℝ=>∫ g:U4,ω (ah g ξ t) v ∂bJ)
    (∫ g:U4,a5 ξ (fun h=>ω h v) (ah g ξ 0) ∂bJ) 0:=by
  refine(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=bJ) (F:=fun t g=>ω (ah g ξ t) v)
    (F':=fun t g=>a5 ξ (fun h=>ω h v) (ah g ξ t))
    (bound:=fun _=>C)
    (nN (0:ℝ) zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact mh fun t=>((d.cont v).comp (continuous_id.mul tS)).aestronglyMeasurable
  · simpa only[aO]using(d.cont v).integrable_of_hasCompactSupport (n3 _)
  · simpa only[aO]using(d.ls v ξ).aestronglyMeasurable
  · exact mh fun g t _=>l (ah g ξ t)
  · exact integrable_const C
  · exact mh fun g t _=>d.lD v ξ g t
 have e:∀t:ℝ,∫ g:U4,ω (ah g ξ t) v ∂bJ=∫ g:U4,ω g v ∂bJ:=fun t=>d4 (d.cont v) (ax (t•ξ))
 simp_rw[e,aO]at c;exact c.unique (hasDerivAt_const 0 _)
private def a9{n:ℕ}(c:ma (Fin n)):ℂ:=((pv c:ℤ):ℂ)
private lemma cL{n:ℕ}(c d:ma (Fin n)) : a9 (c*d)=a9 c*a9 d:=by simp only[a9,map_mul,ts,tI]
private lemma dQ{n:ℕ}(c:ma (Fin n)):a9 c⁻¹=a9 c:=by simp only[a9,map_inv,Int.units_inv_eq_self]
private lemma bH{n:ℕ}:a9 (1:ma (Fin n))=1:=by simp[a9]
private lemma dq{n:ℕ}(c:ma (Fin n)):a9 c*a9 c=1:=by
 simp only[a9];rcases Int.units_eq_one_or (pv c) with h | h<;>rw[h]<;>simp
private lemma eD{n:ℕ}{i j:Fin n}(h:i≠j):a9 (nS i j) = -1:=by simp[a9,Equiv.Perm.sign_swap h]
private lemma cG {n:ℕ} {i j:Fin n} (e:i≠j) (T:ma (Fin n)->ℂ) (g:∀c:ma (Fin n),T (nS i j*c)=T c) :
  ∑ c:ma (Fin n),a9 c*T c=0:=by
 have d:∑ c:ma (Fin n),a9 c*T c = -(∑ c:ma (Fin n),a9 c*T c):=by
  conv_lhs=>
   rw[<-nw (Equiv.mulLeft (nS i j))]
  simp only[Equiv.coe_mulLeft,cL,eD e,g,neg_mul,one_mul,qK]
 exact CharZero.eq_neg_self_iff.mp d
private def a4{p q:ℕ}(α:bV p)(A:bV q):bV (p+q) where
 toFun v:=((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ e:ma (Fin (p+q)),
      a9 e*α (fun i=>v (e (m8 q i)))*A (fun j=>v (e (m9 p j)))
 map_update_add':=by
  intro _ v d x y;rw[<-mul_add];congr 1;rw[<-mq];refine u3 fun e _=> ?_
  rcases finSumFinEquiv.surjective (e.symm d) with⟨k | k,l⟩
  · have s:(fun i=>ml v d (x+y) (e (m8 q i))) =ml (fun i=>v (e (m8 q i))) k (x+y):=by
      funext i;by_cases o:i=k
      · subst i;change ml v d (x+y) (e (tR (Sum.inl k)))=_;rw[l,n6,mO,mO]
      · have g:e (m8 q i)≠d:=by
         intro h;apply o;apply Sum.inl.inj;apply finSumFinEquiv.injective
         change m8 q i=tR (Sum.inl k);rw[l,<-h,nr]
        simp[mo o,mo g]
    have t:(fun i=>ml v d x (e (m8 q i))) =ml (fun i=>v (e (m8 q i))) k x:=by
      funext i;by_cases o:i=k
      · subst i;change ml v d x (e (tR (Sum.inl k)))=_;rw[l,n6,mO,mO]
      · have g:e (m8 q i)≠d:=by
         intro h;apply o;apply Sum.inl.inj;apply finSumFinEquiv.injective
         change m8 q i=tR (Sum.inl k);rw[l,<-h,nr]
        simp[mo o,mo g]
    have B:(fun i=>ml v d y (e (m8 q i))) =ml (fun i=>v (e (m8 q i))) k y:=by
      funext i;by_cases o:i=k
      · subst i;change ml v d y (e (tR (Sum.inl k)))=_;rw[l,n6,mO,mO]
      · have g:e (m8 q i)≠d:=by
         intro h;apply o;apply Sum.inl.inj;apply finSumFinEquiv.injective
         change m8 q i=tR (Sum.inl k);rw[l,<-h,nr]
        simp[mo o,mo g]
    have r:∀z,(fun j=>ml v d z (e (m9 p j))) =(fun j=>v (e (m9 p j))):=fun z=>by
      funext j;have g:e (m9 p j)≠d:=by
        intro h
        have:tR (Sum.inr j)=tR (Sum.inl k):=by change m9 p j=_;rw[l,<-h,nr]
        exact tw (finSumFinEquiv.injective this)
      simp[mo g]
    rw[s,t,B,r (x+y),r x,r y,α.map_update_add];ring
  · have r:∀z,(fun j=>ml v d z (e (m9 p j))) =ml (fun j=>v (e (m9 p j))) k z:=fun z=>by
      funext j;by_cases w:j=k
      · subst j;change ml v d z (e (tR (Sum.inr k)))=_;rw[l,n6,mO,mO]
      · have g:e (m9 p j)≠d:=by
         intro h;apply w;apply Sum.inr.inj;apply finSumFinEquiv.injective
         change m9 p j=tR (Sum.inr k);rw[l,<-h,nr]
        simp[mo w,mo g]
    have s:∀z,(fun i=>ml v d z (e (m8 q i))) =(fun i=>v (e (m8 q i))):=fun z=>by
      funext i;have g:e (m8 q i)≠d:=by
        intro h
        have:tR (Sum.inl i)=tR (Sum.inr k):=by change m8 q i=_;rw[l,<-h,nr]
        exact tx (finSumFinEquiv.injective this)
      simp[mo g]
    rw[s (x+y),s x,s y,r (x+y),r x,r y,A.map_update_add];ring
 map_update_smul':=by
  intro _ v d c x;simp only[mD];rw[<-mul_assoc,mul_comm (c:ℂ),mul_assoc];congr 1;rw[md]
  refine u3 fun e _=> ?_
  rcases finSumFinEquiv.surjective (e.symm d) with⟨k | k,l⟩
  · have s:(fun i=>ml v d (c•x) (e (m8 q i))) =ml (fun i=>v (e (m8 q i))) k (c•x):=by
      funext i;by_cases o:i=k
      · subst i;change ml v d (c•x) (e (tR (Sum.inl k)))=_;rw[l,n6,mO,mO]
      · have g:e (m8 q i)≠d:=by
         intro h;apply o;apply Sum.inl.inj;apply finSumFinEquiv.injective
         change m8 q i=tR (Sum.inl k);rw[l,<-h,nr]
        simp[mo o,mo g]
    have t:(fun i=>ml v d x (e (m8 q i))) =ml (fun i=>v (e (m8 q i))) k x:=by
      funext i;by_cases o:i=k
      · subst i;change ml v d x (e (tR (Sum.inl k)))=_;rw[l,n6,mO,mO]
      · have g:e (m8 q i)≠d:=by
         intro h;apply o;apply Sum.inl.inj;apply finSumFinEquiv.injective
         change m8 q i=tR (Sum.inl k);rw[l,<-h,nr]
        simp[mo o,mo g]
    have r:(fun j=>ml v d (c•x) (e (m9 p j))) =(fun j=>ml v d x (e (m9 p j))):=by
      funext j;have g:e (m9 p j)≠d:=by
        intro h
        have:tR (Sum.inr j)=tR (Sum.inl k):=by change m9 p j=_;rw[l,<-h,nr]
        exact tw (finSumFinEquiv.injective this)
      simp[mo g]
    rw[s,t,r,α.map_update_smul,mD];ring
  · have r:∀z,(fun j=>ml v d z (e (m9 p j))) =ml (fun j=>v (e (m9 p j))) k z:=fun z=>by
      funext j;by_cases w:j=k
      · subst j;change ml v d z (e (tR (Sum.inr k)))=_;rw[l,n6,mO,mO]
      · have g:e (m9 p j)≠d:=by
         intro h;apply w;apply Sum.inr.inj;apply finSumFinEquiv.injective
         change m9 p j=tR (Sum.inr k);rw[l,<-h,nr]
        simp[mo w,mo g]
    have s:(fun i=>ml v d (c•x) (e (m8 q i))) =(fun i=>ml v d x (e (m8 q i))):=by
      funext i;have g:e (m8 q i)≠d:=by
        intro h
        have:tR (Sum.inl i)=tR (Sum.inr k):=by change m8 q i=_;rw[l,<-h,nr]
        exact tx (finSumFinEquiv.injective this)
      simp[mo g]
    rw[s,r (c•x),r x,A.map_update_smul,mD];ring
 map_eq_zero_of_eq' v i j hveq hij:=by
  have G:∀a:Fin (p+q),v (nS i j a)=v a:=fun a=>by
    by_cases D:a=i
    · subst D;simp[hveq]
    · by_cases E:a=j
      · subst E;simp[hveq]
      · simp[oE D E]
  have H:=cG hij (fun e=>α (fun a=>v (e (m8 q a)))*A (fun b=>v (e (m9 p b))))
    (fun e=>by simp only[n5,G])
  simp only[mul_assoc];rw[H,mul_zero]
private def d3{p q:ℕ}(α:b7 p)(c:b7 q):b7 (p+q):=fun g=>a4 (α g) (c g)
private lemma b2{p q:ℕ}(α:bV p)(d:bV q)(v:Fin (p+q)->aa) : a4 α d v =
  ((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+q)),
   a9 c*α (fun i=>v (c (m8 q i)))*d (fun j=>v (c (m9 p j))):=
 rfl
private lemma da{p q:ℕ}(c d:bV p)(e:bV q) : a4 (c+d) e=a4 c e+a4 d e:=by
 ext v;simp only[b2,ms,add_mul,mq,mul_add]
private lemma cA{p q:ℕ}(α:bV p)(c d:bV q) : a4 α (c+d)=a4 α c+a4 α d:=by
 ext v;simp only[b2,ms,mul_add,mq]
private lemma cB{p q:ℕ}(c:ℂ)(α:bV p)(d:bV q) : a4 (c•α) d=c•a4 α d:=by
 ext v;simp only[b2,mf,tW];rw[<-mul_assoc,mul_comm c,mul_assoc];congr 1
 rw[md];refine u3 fun e _=>by ring
private lemma ct{p q:ℕ}(c:ℂ)(α:bV p)(d:bV q) : a4 α (c•d)=c•a4 α d:=by
 ext v;simp only[b2,mf,tW];rw[<-mul_assoc,mul_comm c,mul_assoc];congr 1
 rw[md];refine u3 fun e _=>by ring
private lemma ao{p q:ℕ}(c:bV q):a4 (0:bV p) c=0:=by ext v;simp[b2]
private lemma am{p q:ℕ}(α:bV p):a4 α (0:bV q)=0:=by ext v;simp[b2]
private lemma fI{p q:ℕ}(c d:bV p)(e:bV q) : a4 (c-d) e=a4 c e-a4 d e:=by
 simp only[sub_eq_add_neg,show ∀x:bV p,-x=(-1:ℂ)•x from fun _=>by ext;simp,
  show ∀x:bV (p+q),-x=(-1:ℂ)•x from fun _=>by ext;simp,
  da,cB]
private lemma ii{p q:ℕ}(α:bV p)(c d:bV q) : a4 α (c-d)=a4 α c-a4 α d:=by
 simp only[sub_eq_add_neg,show ∀x:bV q,-x=(-1:ℂ)•x from fun _=>by ext;simp,
  show ∀x:bV (p+q),-x=(-1:ℂ)•x from fun _=>by ext;simp,
  cA,ct]
private lemma em:(mI:Finset (ma (Fin 2)))={1,nS 0 1}:=by
 ext σ;simp only[mj,Finset.mem_insert,sA,true_iff]
 have c:∀x:Fin 2,x=0∨x=1:=fun x=>by fin_cases x<;>simp
 rcases c (σ 0) with h0 | h0<;>rcases c (σ 1) with h1 | h1
 · exact absurd (σ.injective (h0.trans h1.symm)) (by norm_num)
 · left;apply pw;intro i;fin_cases i<;>[exact h0;exact h1]
 · right;apply pw;intro i;fin_cases i<;>[exact h0;exact h1]
 · exact absurd (σ.injective (h0.trans h1.symm)) (by norm_num)
private lemma bX(α l:bV 1)(v:Fin 2->aa) : a4 α l v=α ![v 0]*l ![v 1]-α ![v 1]*l ![v 0]:=by
 rw[b2,em,rJ (fun h=>by have :=qb h 0;norm_num at this),bH,eD (by norm_num:(0:Fin 2)≠1)]
 have c:(fun i:Fin 1=>v ((1:ma (Fin 2)) (m8 1 i)))=![v 0]:=by ext i;fin_cases i;rfl
 have d:(fun j:Fin 1=>v ((1:ma (Fin 2)) (m9 1 j)))=![v 1]:=by ext j;fin_cases j;rfl
 have e:(fun i:Fin 1=>v (nS (0:Fin 2) 1 (m8 1 i)))=![v 1]:=by ext i;fin_cases i;rfl
 have g:(fun j:Fin 1=>v (nS (0:Fin 2) 1 (m9 1 j)))=![v 0]:=by ext j;fin_cases j;rfl
 rw[c,d,e,g];norm_num;ring
private def aV{p q:ℕ}(c:ma (Fin p))(d:ma (Fin q)) : ma (Fin (p+q)):=
 finSumFinEquiv.symm.trans ((s0 c d).trans tR)
private lemma bI {α d:Type*} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d]
  (e:α ≃ d) (c:ma α) :
  ((pv (e.symm.trans (c.trans e)):ℤ):ℂ)=((pv c:ℤ):ℂ):=by
 have:e.symm.trans (c.trans e)=nK e c:=by ext x;simp
 rw[this,oo]
private lemma bo{p q:ℕ}(c:ma (Fin p))(d:ma (Fin q)) : a9 (aV c d)=a9 c*a9 d:=by
 simp only[a9,aV,bI,Equiv.Perm.sign_sumCongr,ts,tI]
private lemma az {p q:ℕ} (c:ma (Fin p)) (d:ma (Fin q)) (i:Fin p):aV c d (m8 q i)=m8 q (c i):=by
 change tR (s0 c d (finSumFinEquiv.symm (tR (Sum.inl i)))) =tR (Sum.inl (c i))
 simp
private lemma aW {p q:ℕ} (d:ma (Fin p)) (c:ma (Fin q)) (j:Fin q):aV d c (m9 p j)=m9 p (c j):=by
 change tR (s0 d c (finSumFinEquiv.symm (tR (Sum.inr j)))) =tR (Sum.inr (c j))
 simp
private lemma bE{q:ℕ}(α:bV 0)(e:bV q) : ai (zero_add q) (a4 α e)=(α nq)•e:=by
 ext v;simp only[a7,b2,mf,tW,qs,one_mul]
 have g:∀c:ma (Fin (0+q)),a9 c*α (fun i=>v (tQ (zero_add q) (c (m8 q i)))) *
      e (fun j=>v (tQ (zero_add q) (c (m9 0 j)))) =
    α nq*e v:=fun c=>by
  let d:ma (Fin q):=(tQ (zero_add q)).symm.trans (c.trans (tQ (zero_add q)))
  have h:(fun i:Fin 0=>v (tQ (zero_add q) (c (m8 q i))))=nq:=by ext i;exact nq i
  have l:(fun j:Fin q=>v (tQ (zero_add q) (c (m9 0 j))))=v∘d:=by
    funext j;simp only[d,oj,mS];congr 2;ext;simp
  have s:a9 d=a9 c:=bI (tQ (zero_add q)) c
  have o:e (v∘d)=a9 d*e v:=by simpa[a9,oY,zsmul_eq_mul]using e.map_perm v d
  rw[h,l,o,<-s];have r:=dq d
  calc a9 d*α nq*(a9 d*e v)
      = (a9 d*a9 d)*(α nq*e v):=by ring
    _ = α nq*e v:=by rw[r,one_mul]
 simp only[oj];rw[u3 fun c _=>g c,nF,np,nx,nb,zero_add,nsmul_eq_mul,<-mul_assoc]
 rw[inv_mul_cancel₀ (mR.mpr (mP q)),one_mul]
private lemma di{p:ℕ}(α:bV p)(e:bV 0) : ai (add_zero p) (a4 α e)=(e nq)•α:=by
 ext v;simp only[a7,b2,mf,tW,qs,mul_one]
 have d:∀c:ma (Fin (p+0)),a9 c*α (fun i=>v (tQ (add_zero p) (c (m8 0 i)))) *
      e (fun j=>v (tQ (add_zero p) (c (m9 p j)))) =
    e nq*α v:=fun c=>by
  have g:(fun j:Fin 0=>v (tQ (add_zero p) (c (m9 p j))))=nq:=by ext j;exact nq j
  have h:(fun i:Fin p=>v (tQ (add_zero p) (c (m8 0 i)))) =(v∘tQ (add_zero p))∘c:=by ext i;rfl
  have l:v∘tQ (add_zero p)=v:=by ext i;congr 1
  have o:α (v∘c)=a9 c*α v:=by simpa[a9,oY,zsmul_eq_mul]using α.map_perm v c
  rw[g,h,l,o];have r:=dq c
  calc a9 c*(a9 c*α v)*e nq
      = (a9 c*a9 c)*(e nq*α v):=by ring
    _ = e nq*α v:=by rw[r,one_mul]
 simp only[oj];rw[u3 fun c _=>d c,nF,np,nx,nb,add_zero,nsmul_eq_mul,<-mul_assoc]
 rw[inv_mul_cancel₀ (mR.mpr (mP p)),one_mul]
private lemma en{p q r:ℕ}(α:bV p)(h:bV q)(l:bV r) :
  ai (add_assoc p q r) (a4 (a4 α h) l)=a4 α (a4 h l):=by
 ext v;simp only[a7,b2]
 have G:∑ g:ma (Fin (p+q+r)),a9 g*(((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (p+q)),
        a9 d*α (fun i=>v (tQ (add_assoc p q r) (g (m8 r (d (m8 q i)))))) *
          h (fun j=>v (tQ (add_assoc p q r) (g (m8 r (d (m9 p j))))))) *
      l (fun k=>v (tQ (add_assoc p q r) (g (m9 (p+q) k)))) =
    ((p.factorial*q.factorial:ℕ):ℂ)⁻¹*((p+q).factorial:ℂ) *∑ c:ma (Fin (p+(q+r))),
        a9 c*α (fun i=>v (c (m8 (q+r) i))) *h (fun j=>v (c (m9 p (m8 r j)))) *
          l (fun k=>v (c (m9 p (m9 q k)))):=by
  have D:∀d:ma (Fin (p+q)),∑ g:ma (Fin (p+q+r)),a9 g*a9 d *
          α (fun i=>v (tQ (add_assoc p q r) (g (m8 r (d (m8 q i)))))) *
          h (fun j=>v (tQ (add_assoc p q r) (g (m8 r (d (m9 p j)))))) *
          l (fun k=>v (tQ (add_assoc p q r) (g (m9 (p+q) k)))) =
      ∑ c:ma (Fin (p+(q+r))),a9 c*α (fun i=>v (c (m8 (q+r) i))) *h (fun j=>v (c (m9 p (m8 r j)))) *
          l (fun k=>v (c (m9 p (m9 q k)))):=fun d=>by
    let e:ma (Fin (p+(q+r))) ≃ ma (Fin (p+q+r)):={
        toFun:=fun c=>((tQ (add_assoc p q r)).trans (c.trans (tQ (add_assoc p q r)).symm)) *aV d⁻¹ 1
        invFun:=fun g=>(tQ (add_assoc p q r)).symm.trans ((g*aV d 1).trans (tQ (add_assoc p q r)))
        left_inv:=fun c=>by ext x;simp[q7,aV,<-qz]
        right_inv:=fun g=>by ext x;simp[q7,aV,<-qz] }
    rw[<-nw e];refine u3 fun c _=> ?_
    have E:a9 (e c)*a9 d=a9 c:=by
      simp only[e,nT,cL,bo,bH,mul_one,dQ]
      have H:a9 ((tQ (add_assoc p q r)).trans (c.trans (tQ (add_assoc p q r)).symm))=a9 c:=by
        exact bI (tQ (add_assoc p q r)).symm c
      have o:a9 d*a9 d=1:=dq d;rw[H,mul_assoc,o,mul_one]
    rw[E]
    have K:(fun i=>v (tQ (add_assoc p q r) (e c (m8 r (d (m8 q i)))))) =
        (fun i=>v (c (m8 (q+r) i))):=by
      funext i;apply tU v
      change tQ (add_assoc p q r) (((tQ (add_assoc p q r)).trans (c.trans (tQ (add_assoc p q
        r)).symm))
        (aV d⁻¹ 1 (m8 r (d (m8 q i)))))=_
      rw[az,show d⁻¹ (d (m8 q i))=m8 q i from d.symm_apply_apply _]
      simp only[mS,n6];apply tU c;ext;simp
    have L:(fun j=>v (tQ (add_assoc p q r) (e c (m8 r (d (m9 p j)))))) =
        (fun j=>v (c (m9 p (m8 r j)))):=by
      funext j;apply tU v
      change tQ (add_assoc p q r) (((tQ (add_assoc p q r)).trans (c.trans (tQ (add_assoc p q
        r)).symm))
        (aV d⁻¹ 1 (m8 r (d (m9 p j)))))=_
      rw[az,show d⁻¹ (d (m9 p j))=m9 p j from d.symm_apply_apply _]
      simp only[mS,n6];apply tU c;ext;simp
    have N:(fun k=>v (tQ (add_assoc p q r) (e c (m9 (p+q) k)))) =(fun k=>v (c (m9 p (m9 q k)))):=by
      funext k;apply tU v
      change tQ (add_assoc p q r) (((tQ (add_assoc p q r)).trans (c.trans (tQ (add_assoc p q
        r)).symm))
        (aV d⁻¹ 1 (m9 (p+q) k)))=_
      rw[aW,n8];simp only[mS,n6];apply tU c;ext;simp[Nat.add_assoc]
    rw[K,L,N]
  calc _ = ((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *
        ∑ d:ma (Fin (p+q)),∑ g:ma (Fin (p+q+r)),a9 g*a9 d *
           α (fun i=>v (tQ (add_assoc p q r) (g (m8 r (d (m8 q i)))))) *
           h (fun j=>v (tQ (add_assoc p q r) (g (m8 r (d (m9 p j)))))) *
           l (fun k=>v (tQ (add_assoc p q r) (g (m9 (p+q) k)))):=by
        rw[mE,md];refine u3 fun g _=> ?_
        simp only[md,mN];refine u3 fun d _=>by ring
    _ = _:=by
        simp_rw[D,nF,np,nx,nb,nsmul_eq_mul,mul_assoc]
 have P:∑ c:ma (Fin (p+(q+r))),a9 c*α (fun i=>v (c (m8 (q+r) i))) *
      (((q.factorial*r.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (q+r)),
          a9 d*h (fun j=>v (c (m9 p (d (m8 r j))))) *l (fun k=>v (c (m9 p (d (m9 q k)))))) =
    ((q.factorial*r.factorial:ℕ):ℂ)⁻¹*((q+r).factorial:ℂ) *∑ c:ma (Fin (p+(q+r))),
        a9 c*α (fun i=>v (c (m8 (q+r) i))) *h (fun j=>v (c (m9 p (m8 r j)))) *
          l (fun k=>v (c (m9 p (m9 q k)))):=by
  have D:∀d:ma (Fin (q+r)),∑ c:ma (Fin (p+(q+r))),a9 c*a9 d*α (fun i=>v (c (m8 (q+r) i))) *
          h (fun j=>v (c (m9 p (d (m8 r j))))) *
          l (fun k=>v (c (m9 p (d (m9 q k))))) =
      ∑ c:ma (Fin (p+(q+r))),a9 c*α (fun i=>v (c (m8 (q+r) i))) *h (fun j=>v (c (m9 p (m8 r j)))) *
          l (fun k=>v (c (m9 p (m9 q k)))):=fun d=>by
    rw[<-nw (qk (aV (1:ma (Fin p)) d⁻¹))];refine u3 fun c _=> ?_
    have E:a9 (c*aV (1:ma (Fin p)) d⁻¹)*a9 d=a9 c:=by
      rw[cL,bo,bH,one_mul,dQ,mul_assoc];have o:a9 d*a9 d=1:=dq d;rw[o,mul_one]
    have s:∀j,d⁻¹ (d (m8 r j))=m8 r j:=fun j=>d.symm_apply_apply _
    have t:∀k,d⁻¹ (d (m9 q k))=m9 q k:=fun k=>d.symm_apply_apply _;simp only[ov,n5,az,aW,n8,s,t,<-E]
  calc _ = ((q.factorial*r.factorial:ℕ):ℂ)⁻¹ *
        ∑ d:ma (Fin (q+r)),∑ c:ma (Fin (p+(q+r))),a9 c*a9 d*α (fun i=>v (c (m8 (q+r) i))) *
           h (fun j=>v (c (m9 p (d (m8 r j))))) *
           l (fun k=>v (c (m9 p (d (m9 q k))))):=by
        rw[mE,md];refine u3 fun c _=> ?_
        simp only[md];refine u3 fun d _=>by ring
    _ = _:=by
        simp_rw[D,nF,np,nx,nb,nsmul_eq_mul,mul_assoc]
 simp only[oj]at G ⊢;rw[G,P]
 set S:=∑ c:ma (Fin (p+(q+r))),a9 c*α (fun i=>v (c (m8 (q+r) i))) *
    h (fun j=>v (c (m9 p (m8 r j)))) *
    l (fun k=>v (c (m9 p (m9 q k))))
 have w:((p+q).factorial:ℂ)≠0:=mR.mpr (mP _);have y:((q+r).factorial:ℂ)≠0:=mR.mpr (mP _)
 have z:(p.factorial:ℂ)≠0:=mR.mpr (mP _);have A:(q.factorial:ℂ)≠0:=mR.mpr (mP _)
 have B:(r.factorial:ℂ)≠0:=mR.mpr (mP _);push_cast;field_simp[w,y,z,A,B]
private def b0(p q:ℕ):ma (Fin (p+q)):=
 finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin p) (Fin q)).trans
  (finSumFinEquiv.trans (tQ (add_comm q p))))
private lemma jf(n:ℕ):a9 (finRotate (n+1))=(-1:ℂ)^n:=by
 rw[a9,sign_finRotate,Units.val_pow_eq_pow_val];push_cast;rfl
private lemma f8(p q:ℕ):a9 (b0 p q)=(-1:ℂ)^(p*q):=by
 induction p with
 | zero=>
   have B:b0 0 q=1:=by
    apply pw;intro i;let j:Fin q:=⟨i.1,by omega⟩;have g:i=m9 0 j:=by ext;simp[j]
    have H:(b0 0 q (m9 0 j)).1=j.1:=by
      unfold b0;dsimp
      have B:(tR (m:=0) (n:=q)).symm (m9 0 j)=Sum.inr j:=
        (tR (m:=0) (n:=q)).symm_apply_eq.mpr (by simp)
      rw[B];rfl
    ext;rw[g,H];simp[j]
   rw[B,bH,zero_mul,pow_zero]
 | succ p ih=>
   let lift:ma (Fin (p+1+q)):=(tQ (by omega:1+(p+q)=p+1+q)).symm.trans
      ((aV (1:ma (Fin 1)) (b0 p q)).trans (tQ (by omega:1+(p+q)=p+1+q)))
   let e:ma (Fin (p+1+q)):=(tQ (by omega:(q+1)+p=p+1+q)).symm.trans
      ((aV (finRotate (q+1))⁻¹ (1:ma (Fin p))).trans (tQ (by omega:(q+1)+p=p+1+q)))
   have c:∀k:Fin (q+1),(finRotate (q+1))⁻¹ k =
      if hk : k.1=0 then ⟨q,by omega⟩ else ⟨k.1-1,by omega⟩:=fun k=>by
    apply(finRotate (q+1)).injective
    have K:finRotate (q+1) ((finRotate (q+1))⁻¹ k)=k:=(finRotate (q+1)).apply_symm_apply k;rw[K]
    split_ifs with hk
    · ext;simp[finRotate,hk]
    · have r:k.1-1< q:=by omega
      have E:=Fin.val_add_one_of_lt (show(⟨k.1-1,by omega⟩:Fin (q+1))< sb q from r)
      have w:(⟨k.1-1,by omega⟩:Fin (q+1))≠sb q:=
        ne_of_lt (show(⟨k.1-1,by omega⟩:Fin (q+1))< sb q from r)
      ext;rw[coe_finRotate_of_ne_last w];dsimp;omega
   have d:∀{a b:ℕ} (i:Fin a),(b0 a b (m8 b i)).1=b+i.1:=fun i=>by
      change (b0 _ _ (tR (Sum.inl i))).1=_;simp[b0,rC]
   have h:∀{a b:ℕ} (j:Fin b),(b0 a b (m9 a j)).1=j.1:=fun j=>by
      change (b0 _ _ (tR (Sum.inr j))).1=_;simp[b0]
   have l:b0 (p+1) q=e*lift:=by
    apply pw;intro x;apply nm;simp only[n5];by_cases s:x.1=0
    · have t:(lift x).1=0:=by
        have g:(tQ (by omega:1+(p+q)=p+1+q)).symm x=m8 (p+q) 0:=nm s
        simp only[lift,mS,g,az,n8,finCongr_apply,nR,nW,nZ]
      have D:(e (lift x)).1=q:=by
        have g:(tQ (by omega:(q+1)+p=p+1+q)).symm (lift x) =m8 p 0:=nm t
        simp only[e,mS,g,az,finCongr_apply,nR,nW,c];simp
      have G:(b0 (p+1) q x).1=q:=by have g:x=m8 q 0:=nm s;rw[g,d];simp
      omega
    · by_cases y:x.1< p+1
      · let a:Fin p:=⟨x.1-1,by omega⟩
        have t:(lift x).1=1+(q+a.1):=by
         have g:(tQ (by omega:1+(p+q)=p+1+q)).symm x =m9 1 (m8 q a):=by ext;simp[a];omega
         simp only[lift,mS,g,aW,finCongr_apply,nR,pS,d]
        have D:(e (lift x)).1=q+1+a.1:=by
         have g:(tQ (by omega:(q+1)+p=p+1+q)).symm (lift x) =m9 (q+1) a:=by ext;simp[t];omega
         simp only[e,mS,g,aW,n8,finCongr_apply,nR,pS]
        have G:(b0 (p+1) q x).1=q+x.1:=by exact d ⟨x.1,y⟩
        dsimp[a]at D;omega
      · let b:Fin q:=⟨x.1-(p+1),by omega⟩
        have t:(lift x).1=1+b.1:=by
         have g:(tQ (by omega:1+(p+q)=p+1+q)).symm x =m9 1 (m9 p b):=by ext;simp[b];omega
         simp only[lift,mS,g,aW,finCongr_apply,nR,pS,h]
        have D:(e (lift x)).1=b.1:=by
         have g:(tQ (by omega:(q+1)+p=p+1+q)).symm (lift x) =m8 p ⟨1+b.1,by omega⟩:=by ext;simp[t]
         simp only[e,mS,g,az,finCongr_apply,nR,nW,c];have o:1+b.1≠0:=by omega
         simp only[dif_neg o];omega
        have G:(b0 (p+1) q x).1=b.1:=by
         have g:x=m9 (p+1) b:=by ext;simp[b];omega
         rw[g,h]
        omega
   have z:a9 lift=(-1:ℂ)^(p*q):=by
    rw[a9,bI];change a9 (aV (1:ma (Fin 1)) (b0 p q))=_;rw[bo,bH,one_mul,ih]
   have A:a9 e=(-1:ℂ)^q:=by
    rw[a9,bI];change a9 (aV (finRotate (q+1))⁻¹ (1:ma (Fin p)))=_;rw[bo,bH,mul_one,dQ,jf]
   rw[l,cL,A,z,<-pow_add,show q+p*q=(p+1)*q by ring]
private lemma fT{p q:ℕ}(α:bV p)(h:bV q) : ai (add_comm p q) (a4 α h)=((-1:ℂ)^(p*q))•a4 h α:=by
 ext v;simp only[a7,b2,mf,tW]
 rw[<-mul_assoc,mul_comm ((-1:ℂ)^(p*q)),mul_assoc,sF p q,sF p.factorial];congr 1
 let e:ma (Fin (q+p)) ≃ ma (Fin (p+q)):={
   toFun:=fun c=>((tQ (add_comm p q)).trans (c.trans (tQ (add_comm p q)).symm))*b0 p q
   invFun:=fun g=>(tQ (add_comm p q)).symm.trans ((g*(b0 p q)⁻¹).trans (tQ (add_comm p q)))
   left_inv:=fun c=>by ext x;simp[q7,<-qz]
   right_inv:=fun g=>by ext x;simp[q7,<-qz] }
 have d:∑ g:ma (Fin (p+q)),a9 g*α (fun i=>v (tQ (add_comm p q) (g (m8 q i)))) *
    h (fun j=>v (tQ (add_comm p q) (g (m9 p j)))) =
   (-1:ℂ)^(p*q)*∑ c:ma (Fin (q+p)),a9 c*h (fun j=>v (c (m8 p j))) *α (fun i=>v (c (m9 q i))):=by
  rw[<-nw e,md];refine u3 fun c _=> ?_
  have o:a9 (e c)=(-1:ℂ)^(p*q)*a9 c:=by
   simp only[e,nT,cL,f8]
   have r:a9 ((tQ (add_comm p q)).trans (c.trans (tQ (add_comm p q)).symm))=a9 c:=
    bI (tQ (add_comm p q)).symm c
   rw[r,mul_comm]
  rw[o];have s:(fun i=>v (tQ (add_comm p q) (e c (m8 q i)))) =(fun i=>v (c (m9 q i))):=by
   ext i
   have l:b0 p q (m8 q i)=tQ (add_comm q p) (m9 q i):=by change b0 p q (tR (Sum.inl i))=_;simp[b0]
   simp[e,l]
  have t:(fun j=>v (tQ (add_comm p q) (e c (m9 p j)))) =(fun j=>v (c (m8 p j))):=by
   ext j
   have l:b0 p q (m9 p j)=tQ (add_comm q p) (m8 p j):=by change b0 p q (tR (Sum.inr j))=_;simp[b0]
   simp[e,l]
  rw[s,t];ring
 rw[sF q p];exact d
private lemma fs{p q:ℕ}(d:Even p)(α:bV p)(c:bV q) : ai (add_comm p q) (a4 α c)=a4 c α:=by
 rw[fT];rcases d with⟨k,rfl⟩;have e:(-1:ℂ)^((k+k)*q)=1:=by
  rw[show(k+k)*q=2*(k*q) by ring,pow_mul];norm_num
 rw[e,one_smul]
private lemma ap.lT{c d:U4->ℂ}(e:ap c)(h:ap d) : ap (fun g=>c g*d g):=ap.lj (pW ℝ ℂ) e h
private lemma av.m4 {p q:ℕ} {α:b7 p} {c:b7 q} (hα:av α) (hβ:av c):av (d3 α c):=fun _=>
 ap.lr _ <| ap.sum mI fun d _=>(ap.lr (a9 d) (hα _)).lT (hβ _)
private lemma aq.lM {p q:ℕ} {α:b7 p} {d:b7 q} (e:aq α) (l:aq d) (v:Fin (p+q)->aa) (ξ:aa) (g:U4) :
  a5 ξ (fun h=>d3 α d h v) g =((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+q)),a9 c *
     (a5 ξ (fun h=>α h (fun i=>v (c (m8 q i)))) g *d g (fun j=>v (c (m9 p j))) +
     α g (fun i=>v (c (m8 q i))) *a5 ξ (fun h=>d h (fun j=>v (c (m9 p j)))) g):=by
 have r:HasDerivAt (fun s=>d3 α d (ah g ξ s) v) (((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *
    ∑ c:ma (Fin (p+q)),a9 c *(a5 ξ (fun h=>α h (fun i=>v (c (m8 q i)))) g *
      d g (fun j=>v (c (m9 p j))) +
     α g (fun i=>v (c (m8 q i))) *a5 ξ (fun h=>d h (fun j=>v (c (m9 p j)))) g)) 0:=by
  refine pO _ (mX fun c _=> ?_)
  have t:HasDerivAt (fun s=>α (ah g ξ s) (fun i=>v (c (m8 q i))))
    (a5 ξ (fun h=>α h (fun i=>v (c (m8 q i)))) g) 0:=by
   simpa only[aO]using e.lD _ ξ g 0
  have w:HasDerivAt (fun s=>d (ah g ξ s) (fun j=>v (c (m9 p j))))
    (a5 ξ (fun h=>d h (fun j=>v (c (m9 p j)))) g) 0:=by
   simpa only[aO]using l.lD _ ξ g 0
  have o:=(t.mul w).const_mul (a9 c);rw[aO]at o
  exact(show a9 c*(_+_)=_ from rfl) ▸ o.congr_of_eventuallyEq (mh fun _=>by dsimp;ring)
 exact r.deriv
private lemma aq.m4 {p q:ℕ} {α:b7 p} {o:b7 q}
  (d:aq α) (e:aq o):aq (d3 α o) where
 cont v:=continuous_const.mul <| u2 _ fun l _=>(continuous_const.mul (d.cont _)).mul (e.cont _)
 lD v ξ g t:=by
  rw[d.lM e];refine pO _ (mX fun l _=> ?_)
  exact(((d.lD _ ξ g t).mul (e.lD _ ξ g t)).const_mul (a9 l)).congr_of_eventuallyEq
   (mh fun _=>by dsimp;ring)
 ls v ξ:=by
  simp_rw[d.lM e]
  exact continuous_const.mul <| u2 _ fun l _=>continuous_const.mul
    (((d.ls _ ξ).mul (e.cont _)).add ((d.cont _).mul (e.ls _ ξ)))
 lN v g c ξ₁ ξ₂:=by
  simp only[d.lM e,d.lN,e.lN,mD];set h:ℂ:=((p.factorial*q.factorial:ℕ):ℂ)⁻¹
  rw[<-mul_assoc (c:ℂ),mul_comm (c:ℂ) h,mul_assoc h,<-mul_add];congr 1;rw[md,<-mq]
  refine u3 fun l _=>by ring
private lemma bb{n:ℕ}(a b:aa)(w:Fin n->aa) : ml (mZ (α:=fun _=>aa) a w) 0 b=mZ b w:=by
 funext j;refine oH ?_ (fun k=> ?_) j<;>simp
private def dx:{p:ℕ}->bV p->bV (p+1)
 | 0,_=>0
 | p+1,α=>
   {
    toFun:=fun v=> -((2*p.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (p+2)),
         a9 d*α (mZ (al (v (d 0)) (v (d 1))) (fun k:Fin p=>v (d k.succ.succ)))
    map_update_add':=by
     intro _ v g x y;rw[<-mul_add];congr 1;rw[<-mq];refine u3 fun d _=> ?_
     by_cases r:d 0=g
     · have s:d 1≠g:=fun h=>(by intro e;have :=tU ot e;simp at this:(0:Fin (p+2))≠1) (d.injective
       (r.trans h.symm))
       have t:∀k:Fin p,d k.succ.succ≠g:=fun k h=>(oi _).symm (d.injective (r.trans h.symm))
       simp only[r,mO,mo s,mo (t _),fr]
       have o:=α.map_update_add (mZ (al x (v (d 1))) (fun k=>v (d k.succ.succ)))
         0 (al x (v (d 1))) (al y (v (d 1)))
       rw[bb,bb,bb]at o;exact(tU (a9 d * ·) o).trans (by ring)
     · by_cases s:d 1=g
       · have t:∀k:Fin p,d k.succ.succ≠g:=fun k h=>
           (by intro e;exact oi k (oV.mp e.symm):(1:Fin (p+2))≠k.succ.succ)
             (d.injective (s.trans h.symm))
         have D:al (v (d 0)) (x+y)=al (v (d 0)) x+al (v (d 0)) y:=by
           rw[cy (v (d 0)) (x+y),fr,neg_add,cy x (v (d 0)),cy y (v (d 0)),neg_neg,neg_neg]
         simp only[s,mO,mo r,mo (t _),D]
         have o:=α.map_update_add (mZ (al (v (d 0)) x) (fun k=>v (d k.succ.succ)))
           0 (al (v (d 0)) x) (al (v (d 0)) y)
         rw[bb,bb,bb]at o;exact(tU (a9 d * ·) o).trans (by ring)
       · have E:∃m:Fin p,d m.succ.succ=g:=by
           let u:=d.symm g
           have L:u.1≠0:=fun h=>r (by have H:u=0:=nm h;rw[<-H];exact d.apply_symm_apply g)
           have N:u.1≠1:=fun h=>s (by
             have H:u=1:=nm (by simpa using h);rw[<-H];exact d.apply_symm_apply g)
           have P:u.1< p+2:=u.2;refine⟨⟨u.1-2,by omega⟩,?_⟩
           have:(⟨u.1-2,by omega⟩:Fin p).succ.succ=u:=by ext;simp;omega
           rw[this];exact d.apply_symm_apply g
         rcases E with⟨m,K⟩
         have l:∀z,mZ (α:=fun _=>aa) (al (v (d 0)) (v (d 1)))
             (fun k:Fin p=>ml v g z (d k.succ.succ)) =
             ml (mZ (α:=fun _=>aa) (al (v (d 0)) (v (d 1)))
               (fun k=>v (d k.succ.succ))) m.succ z:=fun z=>by
           funext j;refine oH ?_ (fun k=> ?_) j
           · rw[oN,mo (oi m).symm,oN]
           · by_cases t:k=m
             · subst k;rw[nX,K,mO,mO]
             · have G:d k.succ.succ≠g:=fun h=>t (oV.mp (oV.mp (d.injective (h.trans K.symm))))
               have w:k.succ≠m.succ:=fun h=>t (oV.mp h);rw[nX,mo G,mo w,nX]
         simp only[mo r,mo s];rw[l (x+y),l x,l y,α.map_update_add];ring
    map_update_smul':=by
     intro _ v g c x;simp only[mD];rw[<-mul_assoc,mul_comm (c:ℂ),mul_assoc];congr 1;rw[md]
     refine u3 fun d _=> ?_
     by_cases r:d 0=g
     · have s:d 1≠g:=fun h=>(by intro e;have :=tU ot e;simp at this:(0:Fin (p+2))≠1) (d.injective
       (r.trans h.symm))
       have t:∀k:Fin p,d k.succ.succ≠g:=fun k h=>(oi _).symm (d.injective (r.trans h.symm))
       simp only[r,mO,mo s,mo (t _),f7]
       have A:=α.map_update_smul (mZ (al x (v (d 1))) (fun k=>v (d k.succ.succ)))
         0 c (al x (v (d 1)))
       rw[bb,bb,mD]at A;exact(tU (a9 d * ·) A).trans (by ring)
     · by_cases s:d 1=g
       · have t:∀k:Fin p,d k.succ.succ≠g:=fun k h=>
           (by intro e;exact oi k (oV.mp e.symm):(1:Fin (p+2))≠k.succ.succ)
             (d.injective (s.trans h.symm))
         have D:al (v (d 0)) (c•x)=c•al (v (d 0)) x:=by
           rw[cy (v (d 0)) (c•x),f7,cy x (v (d 0)),smul_neg,neg_neg]
         simp only[s,mO,mo r,mo (t _),D]
         have A:=α.map_update_smul (mZ (al (v (d 0)) x) (fun k=>v (d k.succ.succ)))
           0 c (al (v (d 0)) x)
         rw[bb,bb,mD]at A;exact(tU (a9 d * ·) A).trans (by ring)
       · have E:∃m:Fin p,d m.succ.succ=g:=by
           let u:=d.symm g
           have L:u.1≠0:=fun h=>r (by have H:u=0:=nm h;rw[<-H];exact d.apply_symm_apply g)
           have N:u.1≠1:=fun h=>s (by
             have H:u=1:=nm (by simpa using h);rw[<-H];exact d.apply_symm_apply g)
           have P:u.1< p+2:=u.2;refine⟨⟨u.1-2,by omega⟩,?_⟩
           have:(⟨u.1-2,by omega⟩:Fin p).succ.succ=u:=by ext;simp;omega
           rw[this];exact d.apply_symm_apply g
         rcases E with⟨m,K⟩
         have l:∀z,mZ (α:=fun _=>aa) (al (v (d 0)) (v (d 1)))
             (fun k:Fin p=>ml v g z (d k.succ.succ)) =
             ml (mZ (α:=fun _=>aa) (al (v (d 0)) (v (d 1)))
               (fun k=>v (d k.succ.succ))) m.succ z:=fun z=>by
           funext j;refine oH ?_ (fun k=> ?_) j
           · rw[oN,mo (oi m).symm,oN]
           · by_cases t:k=m
             · subst k;rw[nX,K,mO,mO]
             · have G:d k.succ.succ≠g:=fun h=>t (oV.mp (oV.mp (d.injective (h.trans K.symm))))
               have w:k.succ≠m.succ:=fun h=>t (oV.mp h);rw[nX,mo G,mo w,nX]
         simp only[mo r,mo s];rw[l (c•x),l x,α.map_update_smul,mD];ring
    map_eq_zero_of_eq':=fun v i j B Q=>by
     have U:∀a:Fin (p+2),v (nS i j a)=v a:=fun a=>by
       by_cases S:a=i
       · subst S;simp[B]
       · by_cases T:a=j
         · subst T;simp[B]
         · simp[oE S T]
     have V:=cG Q (fun d=>α (mZ (al (v (d 0)) (v (d 1))) (fun k=>v (d k.succ.succ))))
       (fun d=>by simp only[n5,U])
     rw[V,mul_zero] }
private lemma l8{p:ℕ}(α c:bV p):dx (α+c)=dx α+dx c:=by
 cases p with
 | zero=>ext;simp[dx]
 | succ p=>
   ext v;simp only[dx,mW,mV,ms,mul_add,mq]
private lemma jr{p:ℕ}(c:ℂ)(α:bV p):dx (c•α)=c•dx α:=by
 cases p with
 | zero=>ext;simp[dx]
 | succ p=>
   ext v;simp only[dx,mW,mV,mf,tW];rw[<-mul_assoc,mul_comm c,mul_assoc];congr 1
   rw[md];refine u3 fun d _=>by ring
private lemma gP(p:ℕ):dx (0:bV p)=0:=by cases p<;>{ ext;simp[dx] }
private def ez{p:ℕ}(ω:b7 p)(o:aq ω):b7 (p+1):=fun g=>{
 toFun:=fun v=>((p.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (p+1)),
      a9 d*a5 (v (d 0)) (fun h=>ω h (fun i:Fin p=>v (d i.succ))) g
 map_update_add':=by
  intro _ v e x y;rw[<-mul_add];congr 1;rw[<-mq];refine u3 fun d _=> ?_
  by_cases w:d 0=e
  · have Q:∀i:Fin p,d i.succ≠e:=fun i h=>(oi i) (d.injective (h.trans w.symm))
    have l:=o.lN (fun i=>v (d i.succ)) g 1 x y;rw[one_smul,one_smul]at l
    simp only[w,mO,mo (Q _),l];ring
  · have B:∃m:Fin p,d m.succ=e:=by
      let u:=d.symm e
      have K:u.1≠0:=fun h=>w (by have S:u=0:=nm h;rw[<-S];exact d.apply_symm_apply e)
      have L:u.1< p+1:=u.2;refine⟨⟨u.1-1,by omega⟩,?_⟩
      have:(⟨u.1-1,by omega⟩:Fin p).succ=u:=by ext;simp;omega
      rw[this];exact d.apply_symm_apply e
    rcases B with⟨m,H⟩
    have r:∀z,(fun i:Fin p=>ml v e z (d i.succ)) =ml (fun i:Fin p=>v (d i.succ)) m z:=fun z=>by
      funext i;by_cases G:i=m
      · subst G;simp[H]
      · have D:d i.succ≠e:=fun h=>G (oV.mp (d.injective (h.trans H.symm)));simp[mo G,mo D]
    simp only[mo w,r]
    have t:(fun h=>ω h (ml (fun i=>v (d i.succ)) m (x+y))) =
        (fun h=>ω h (ml (fun i=>v (d i.succ)) m x) +ω h (ml (fun i=>v (d i.succ)) m y)):=
      funext fun h=>(ω h).map_update_add _ m x y
    have T:HasDerivAt (fun s=>ω (ah g (v (d 0)) s) (ml (fun i=>v (d i.succ)) m x))
        (a5 (v (d 0)) (fun h=>ω h (ml (fun i=>v (d i.succ)) m x)) g) 0:=by
      simpa only[aO]using o.lD _ (v (d 0)) g 0
    have W:HasDerivAt (fun s=>ω (ah g (v (d 0)) s) (ml (fun i=>v (d i.succ)) m y))
        (a5 (v (d 0)) (fun h=>ω h (ml (fun i=>v (d i.succ)) m y)) g) 0:=by
      simpa only[aO]using o.lD _ (v (d 0)) g 0
    have E:a5 (v (d 0)) (fun h=>ω h (ml (fun i=>v (d i.succ)) m x)+ω h (ml (fun i=>v (d i.succ)) m
      y)) g=_:=(T.add W).deriv
    rw[t,E];ring
 map_update_smul':=by
  intro _ v e c x;simp only[mD];rw[<-mul_assoc,mul_comm (c:ℂ),mul_assoc];congr 1;rw[md]
  refine u3 fun d _=> ?_
  by_cases w:d 0=e
  · have Q:∀i:Fin p,d i.succ≠e:=fun i h=>(oi i) (d.injective (h.trans w.symm))
    have l:=o.lN (fun i=>v (d i.succ)) g c x 0
    have N:a5 0 (fun h=>ω h (fun i=>v (d i.succ))) g=0:=by
      have :=o.lN (fun i=>v (d i.succ)) g 1 0 0;simp only[one_smul,add_zero]at this
      exact add_left_cancel (this.symm.trans (add_zero _).symm)
    rw[add_zero,N,add_zero,mD]at l;simp only[w,mO,mo (Q _),l];ring
  · have B:∃m:Fin p,d m.succ=e:=by
      let u:=d.symm e
      have K:u.1≠0:=fun h=>w (by have S:u=0:=nm h;rw[<-S];exact d.apply_symm_apply e)
      have L:u.1< p+1:=u.2;refine⟨⟨u.1-1,by omega⟩,?_⟩
      have:(⟨u.1-1,by omega⟩:Fin p).succ=u:=by ext;simp;omega
      rw[this];exact d.apply_symm_apply e
    rcases B with⟨m,H⟩
    have r:∀z,(fun i:Fin p=>ml v e z (d i.succ)) =ml (fun i:Fin p=>v (d i.succ)) m z:=fun z=>by
      funext i;by_cases G:i=m
      · subst G;simp[H]
      · have D:d i.succ≠e:=fun h=>G (oV.mp (d.injective (h.trans H.symm)));simp[mo G,mo D]
    simp only[mo w,r]
    have t:(fun h=>ω h (ml (fun i=>v (d i.succ)) m (c•x))) =
        (fun h=>(c:ℂ)*ω h (ml (fun i=>v (d i.succ)) m x)):=
      funext fun h=>by rw[(ω h).map_update_smul,mD]
    have T:HasDerivAt (fun s=>ω (ah g (v (d 0)) s) (ml (fun i=>v (d i.succ)) m x))
        (a5 (v (d 0)) (fun h=>ω h (ml (fun i=>v (d i.succ)) m x)) g) 0:=by
      simpa only[aO]using o.lD _ (v (d 0)) g 0
    have E:a5 (v (d 0)) (fun h=>(c:ℂ)*ω h (ml (fun i=>v (d i.succ)) m x)) g=_:=(T.const_mul
      (c:ℂ)).deriv
    rw[t,E];ring
 map_eq_zero_of_eq':=fun v i j A P=>by
  have Y:∀a:Fin (p+1),v (nS i j a)=v a:=fun a=>by
    by_cases U:a=i
    · subst U;simp[A]
    · by_cases V:a=j
      · subst V;simp[A]
      · simp[oE U V]
  have Z:=cG P (fun d=>a5 (v (d 0)) (fun h=>ω h (fun k=>v (d k.succ))) g)
    (fun d=>by simp only[n5,Y])
  rw[Z,mul_zero] }
private def bc{p:ℕ}(ω:b7 p):b7 (p+1):=open Classical in
 if hω : aq ω then fun g=>ez ω hω g+dx (ω g) else 0
private lemma cR{p:ℕ}{ω:b7 p}(c:aq ω)(g:U4) : bc ω g=ez ω c g+dx (ω g):=by simp[bc,dif_pos c]
private lemma cC{p:ℕ}(α:bV p):bc (aS α)=aS (dx α):=by
 ext g v;rw[cR (dp α),ms];have c:ez (aS α) (dp α) g v=0:=by simp[ez,aS,jq]
 rw[c,zero_add];rfl
private lemma av.lB{p:ℕ}{ω:b7 p}(c:av ω) : av (bc ω):=fun v=>by
 have heq:(fun g=>bc ω g v)=fun g=>ez ω c.lv g v+dx (ω g) v:=
   funext fun g=>by rw[cR c.lv];rfl
 rw[heq];refine ap.add ?_ ?_
 · exact ap.lr _ <| ap.sum mI fun d _=>ap.lr (a9 d) ((c _).lJ _)
 · cases p with
   | zero=>simpa[dx]using cF (0:ℂ)
   | succ p=>
     exact ap.lr _ <| ap.sum mI fun d _=>ap.lr (a9 d) (c _)
private lemma gQ{p:ℕ}{ω₁ ω₂:b7 p}(c:aq ω₁)(d:aq ω₂) : bc (ω₁+ω₂)=bc ω₁+bc ω₂:=by
 ext g v;have l:ez (ω₁+ω₂) (c.add d) g v=ez ω₁ c g v+ez ω₂ d g v:=by
  simp only[ez,mW,mV,<-mul_add, <-mq];congr 1;refine u3 fun e _=>by
   have o:=c.lK d (fun i=>v (e i.succ)) (v (e 0)) g
   change a9 e*a5 (v (e 0)) (fun h=>(ω₁+ω₂) h _) g=_;rw[o,mul_add]
 change bc (ω₁+ω₂) g v=(bc ω₁ g+bc ω₂ g) v;rw[cR (c.add d),cR c,cR d];simp only[ms]
 rw[l,show dx ((ω₁+ω₂) g) v=dx (ω₁ g) v+dx (ω₂ g) v from by change dx (ω₁ g+ω₂ g) v=_;rw[l8];rfl]
 ring
private lemma dH{p:ℕ}(c:ℂ){ω:b7 p}(d:aq ω) : bc (c•ω)=c•bc ω:=by
 ext g v;have l:ez (c•ω) (d.smul c) g v=c*ez ω d g v:=by
  simp only[ez,mW,mV];rw[<-mul_assoc,mul_comm c,mul_assoc];congr 1;rw[md];refine u3 fun e _=>by
   have :=d.lL c (fun i=>v (e i.succ)) (v (e 0)) g;change a9 e*a5 (v (e 0)) (fun h=>(c•ω) h _) g=_
   rw[this];ring
 change bc (c•ω) g v=(c•bc ω g) v;rw[cR (d.smul c),cR d];simp only[ms,mf,tW]
 rw[l,show dx ((c•ω) g) v=c*dx (ω g) v from by change dx (c•ω g) v=_;rw[jr];rfl]
 ring
private lemma kP{p:ℕ}{ω₁ ω₂:b7 p}(e:aq ω₁)(d:aq ω₂) : bc (ω₁-ω₂)=bc ω₁-bc ω₂:=by
 have c:∀{x:b7 p},aq x->-x=(-1:ℂ)•x:=fun _=>by ext;simp
 rw[sub_eq_add_neg,c d,gQ e (d.smul (-1)),dH (-1) d]
 ext;simp[sub_eq_add_neg]
private lemma cu{p q:ℕ}(h:p=q)(ω:b7 p) : bc (ac h ω)=ac (tU (· + 1) h) (bc ω):=by subst h;rfl
private lemma iz {e:Type*} {p:ℕ} (s:Finset e) {ω:e->b7 p} (h:∀i∈s,aq (ω i)) :
   bc (fun g=>∑i∈s,ω i g)=fun g=>∑i∈s,bc (ω i) g:=by
 classical
 induction s using nh with
 | empty=>
   have l:(fun _:U4=>(0:bV p))=aS 0:=rfl;simp[l,cC,gP];rfl
 | insert a s ha ih=>
   have c:(fun g=>∑i∈insert a s,ω i g)=ω a+(fun g=>∑i∈s,ω i g):=by ext g v;simp[nu ha]
   rw[c,gQ (h a (pb a s)) (aq.sum s fun i d=>h i (ox d)),ih fun i d=>h i (ox d)];ext g v;simp[nu ha]
private lemma d5{f:b7 0}(e:aq f)(g:U4)(v:Fin 1->aa) : bc f g v=a5 (v 0) (fun h=>f h nq) g:=by
 rw[cR e,ms];have l:dx (f g) v=0:=rfl
 have c:(mI:Finset (ma (Fin 1)))={1}:=by ext d;simp[Subsingleton.elim d 1]
 have o:(fun i:Fin 0=>v i.succ)=nq:=funext fun i=>nq i;rw[l,add_zero]
 change ((rm 0:ℕ):ℂ)⁻¹ *∑ d:ma (Fin 1),a9 d*a5 (v (d 0)) (fun h=>f h (fun i=>v (d i.succ))) g=_
 rw[c,pZ,qs,bH];simp[o]
private lemma dI(α:bV 1)(v:Fin 2->aa) : dx α v = -α ![al (v 0) (v 1)]:=by
 simp only[dx,mW,mV,qs,mul_one]
 have e:∀c:ma (Fin 2),a9 c*α (mZ (al (v (c 0)) (v (c 1))) (fun k:Fin 0=>v (c k.succ.succ))) =
    α ![al (v 0) (v 1)]:=fun c=>by
  have g:∀x:aa,mZ x (fun k:Fin 0=>v (c k.succ.succ))=![x]:=fun x=>by ext i;fin_cases i;rfl
  rw[g];have h:c=1∨c=nS 0 1:=by
    have:c∈({1,nS 0 1}:Finset (ma (Fin 2))):=em ▸ mj c
    simpa using this
  rcases h with rfl | hσ
  · simp[bH]
  · rw[hσ,eD (by norm_num:(0:Fin 2)≠1)];change (-1:ℂ)*α ![al (v 1) (v 0)]=_;rw[cy (v 1) (v 0)]
    have d:=α.map_update_smul ![al (v 0) (v 1)] 0 (-1:ℝ) (al (v 0) (v 1))
    have o:ml (![al (v 0) (v 1)]:Fin 1->aa) 0 ((-1:ℝ)•(al (v 0) (v 1):aa))=![-al (v 0) (v 1)]:=by
     funext i;fin_cases i;exact neg_one_smul ℝ (al (v 0) (v 1):aa)
    have l:ml ![al (v 0) (v 1)] 0 (al (v 0) (v 1)) =![al (v 0) (v 1)]:=by funext i;fin_cases i;rfl
    rw[o,l,mD]at d;rw[d];push_cast;ring
 rw[u3 fun c _=>e c,nF,np,nx,nb,nsmul_eq_mul];norm_num;ring
private lemma fu{α:b7 1}(d:aq α)(g:U4)(v:Fin 2->aa) : bc α g v =a5 (v 0) (fun h=>α h ![v 1]) g -
  a5 (v 1) (fun h=>α h ![v 0]) g -
  α g ![al (v 0) (v 1)]:=by
 rw[cR d,ms,dI];have c:=em;have e:(1:ma (Fin 2))≠nS 0 1:=fun h=>by have :=qb h 0;norm_num at this
 simp only[ez,mW,mV,qB,sH,inv_one,one_mul,c,rJ e,bH,eD (by norm_num:(0:Fin 2)≠1)]
 have eq1:∀a:Fin 2,(fun _:Fin 1=>v a)=![v a]:=fun a=>by ext i;fin_cases i;rfl
 have l:(fun i:Fin 1=>v ((1:ma (Fin 2)) i.succ))=![v 1]:=by ext i;fin_cases i;rfl
 have o:(fun i:Fin 1=>v (nS (0:Fin 2) 1 i.succ))=![v 0]:=by ext i;fin_cases i;rfl
 have _:=eq1;rw[l,o];simp only[sj,id_eq,qS];ring
private lemma js{f:b7 0}(c:av f):bc (bc f)=0:=by
 ext g v;rw[fu c.lB.lv]
 have heq:∀ξ:aa,(fun h=>bc f h ![ξ])=a5 ξ (fun h=>f h nq):=fun ξ=>funext fun h=>d5 c.lv h ![ξ]
 have heq':bc f g ![al (v 0) (v 1)] =a5 (al (v 0) (v 1)) (fun h=>f h nq) g:=
  d5 c.lv g ![al (v 0) (v 1)]
 simp only[heq,heq'];rw[jK (c nq) (v 0) (v 1) g,sub_self];rfl
private def dj{n:ℕ}(i:Fin (n+1)):ma (Fin (n+1)) where
 toFun:=oH i (fun k=>i.succAbove k)
 invFun x:=if x.1=i.1 then 0 else if d : x.1< i.1 then ⟨x.1+1,by have :=i.2;omega⟩ else ⟨x.1,x.2⟩
 left_inv k:=by
  refine oH ?_ (fun j=> ?_) k
  · simp
  · dsimp;by_cases r:j.1< i.1
    · have g:j.castSucc< i:=r;rw[nl _ _ g];have c:j.1≠i.1:=by omega
      simp[c,r];rfl
    · have h:i≤j.castSucc:=qN r;rw[nk _ _ h];have c:j.1+1≠i.1:=by omega
      have l:¬j.1+1< i.1:=by omega
      simp[c,l]
 right_inv x:=by
  dsimp;by_cases e:x.1=i.1
  · simp[e];exact nm e.symm
  · by_cases d:x.1< i.1
    · rw[if_neg e,dif_pos d];exact nl i ⟨x.1,by have :=i.2;omega⟩ d
    · rw[if_neg e,dif_neg d];have o:x=(⟨x.1-1,by omega⟩:Fin n).succ:=by ext;dsimp;omega
      conv_lhs=>rw[o]
      rw[Fin.cases_succ,nk i ⟨x.1-1,by omega⟩
       (show i≤(⟨x.1-1,by omega⟩:Fin n).castSucc by change i.1≤x.1-1;omega)]
      ext;dsimp;omega
private def ak{n:ℕ}:ma (Fin (n+1)) ≃ Fin (n+1) × ma (Fin n) where
 toFun σ:=(σ 0,(ng ((dj (σ 0))⁻¹*σ)).2)
 invFun p:=dj p.1*ng.symm (0,p.2)
 left_inv σ:=by
  dsimp;have d:((dj (σ 0))⁻¹*σ) 0=0:=by rw[n5];exact(dj (σ 0)).symm_apply_apply 0
  have l:(ng ((dj (σ 0))⁻¹*σ)).1=0:=by
   rcases h:ng ((dj (σ 0))⁻¹*σ) with⟨a,g⟩
   have o:ng.symm (a,g)=(dj (σ 0))⁻¹*σ:=ng.symm_apply_eq.mpr h.symm
   simpa only[Equiv.Perm.decomposeFin_symm_apply_zero]using
    (tU (fun f:ma (Fin (n+1))=>f 0) o).trans d
  have c:((0:Fin (n+1)),(ng ((dj (σ 0))⁻¹*σ)).2) =ng ((dj (σ 0))⁻¹*σ):=nQ l.symm rfl
  rw[c,nr,mul_inv_cancel_left]
 right_inv p:=by
  rcases p with⟨i,e⟩;have d:(dj i*ng.symm (0,e)) 0=i:=by simp[dj]
  refine nQ d ?_
  change (ng ((dj ((dj i*ng.symm (0,e)) 0))⁻¹ *(dj i*ng.symm (0,e)))).2=e
  rw[d,inv_mul_cancel_left,n6]
private lemma aY{n:ℕ}(i:Fin (n+1))(c:ma (Fin n)) : ak.symm (i,c) 0=i:=by simp[ak,dj]
private lemma aJ {n:ℕ} (i:Fin (n+1)) (c:ma (Fin n))
  (k:Fin n):ak.symm (i,c) k.succ=i.succAbove (c k):=by
 change dj i (ng.symm (0,c) k.succ)=_
 rw[Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self];rfl
private lemma bx{n:ℕ}(i:Fin (n+1))(d:ma (Fin n)) : a9 (ak.symm (i,d))=(-1:ℂ)^(i:ℕ)*a9 d:=by
 have w:∀j:Fin (n+1),a9 (ak.symm (j,(1:ma (Fin n)))) =(-1:ℂ)^(j:ℕ):=by
  intro i;rcases i with⟨iv,c⟩
  induction iv with
  | zero=>
    have D:ak.symm ((⟨0,c⟩:Fin (n+1)),(1:ma (Fin n)))=1:=by
      apply pw;intro k;refine oH ?_ (fun j=> ?_) k
      · rfl
      · change oL (0:Fin (n+1)) j=j.succ;rw[Fin.succAbove_zero]
    rw[D,bH,pow_zero]
  | succ m ihm=>
    have g:ak.symm (⟨m+1,c⟩,(1:ma (Fin n))) =nS ⟨m,by omega⟩ ⟨m+1,c⟩ *ak.symm (⟨m,by omega⟩,1):=by
      apply pw;intro k;refine oH ?_ (fun j=> ?_) k
      · simp[aY,qS]
      · simp only[n5,aJ,n8];have o:∀a:Fin (n+1),j.castSucc< a ↔ j.1< a.1:=fun _=>Iff.rfl
        by_cases t:j.1< m
        · have h:j.castSucc<(⟨m+1,c⟩:Fin (n+1)):=by change j.1< m+1;omega
          have y:j.castSucc<(⟨m,by omega⟩:Fin (n+1)):=t
          rw[nl _ _ y,nl _ _ h,
            oE (fun e=>by have :=tU ot e;dsimp at this;omega)
             (fun e=>by have :=tU ot e;dsimp at this;omega)]
        · by_cases s:j.1=m
          · have h:j.castSucc<(⟨m+1,c⟩:Fin (n+1)):=by change j.1< m+1;omega
            have l:(⟨m,by omega⟩:Fin (n+1))≤j.castSucc:=qN t;rw[nk _ _ l,nl _ _ h]
            have E:j.succ=⟨m+1,c⟩:=by ext;simp[s]
            have G:j.castSucc=⟨m,by omega⟩:=by ext;simp[s]
            rw[E,G,sv]
          · have z:(⟨m+1,c⟩:Fin (n+1))≤j.castSucc:=by change m+1≤j.1;omega
            have l:(⟨m,by omega⟩:Fin (n+1))≤j.castSucc:=by change m≤j.1;omega
            rw[nk _ _ l,nk _ _ z,
             oE (fun e=>by have B:j.1+1=m:=tU ot e;omega)
              (fun e=>by have B:j.1+1=m+1:=tU ot e;omega)]
    rw[g,cL,eD (fun e=>by have B:m=m+1:=tU ot e;omega),
      ihm (by omega)];change (-1:ℂ)*(-1:ℂ)^m=(-1:ℂ)^(m+1);rw[pow_succ];ring
 have A:a9 (ak.symm ((0:Fin (n+1)),d))=a9 d:=by
  have H:ak.symm ((0:Fin (n+1)),d) =(tQ (by omega:1+n=n+1)).symm.trans
        ((aV (1:ma (Fin 1)) d).trans (tQ (by omega:1+n=n+1))):=by
    apply pw;intro k;refine oH ?_ (fun j=> ?_) k
    · have K:(tQ (by omega:1+n=n+1)).symm 0=m8 n 0:=rfl;simp only[aY,mS,K,az,n8];rfl
    · have t:(tQ (by omega:1+n=n+1)).symm j.succ=m9 1 j:=by
        ext;simp[add_comm]
      simp only[aJ,mS,t,aW]
      ext;simp[rC]
  rw[H,a9,bI];change a9 (aV (1:ma (Fin 1)) d)=a9 d;rw[bo,bH,one_mul]
 have r:ak.symm (i,d) =ak.symm (i,1)*ak.symm (0,d):=by
  apply pw;intro k;refine oH ?_ (fun j=> ?_) k<;>
    simp[aY,aJ]
 rw[r,cL,w i,A]
private lemma ij {n:ℕ} (F:Fin (n+1)->(Fin n->Fin (n+1))->ℂ)
  (l:∀(i:Fin (n+1)) (w:Fin n->Fin (n+1)) (c:ma (Fin n)),F i (w∘c)=a9 c*F i w) :
  ∑ h:ma (Fin (n+1)),a9 h*F (h 0) (fun k=>h k.succ) =(n.factorial:ℂ) *
      ∑ i:Fin (n+1),(-1:ℂ)^(i:ℕ)*F i (fun k=>i.succAbove k):=by
 classical
 rw[<-nw ak.symm,nt,md];refine u3 fun i _=> ?_
 have d:∀c:ma (Fin n),a9 (ak.symm (i,c)) *F (ak.symm (i,c) 0) (fun k=>ak.symm (i,c) k.succ) =
    (-1:ℂ)^(i:ℕ)*F i (fun k=>i.succAbove k):=fun c=>by
  simp only[aY,aJ];have e:(fun k=>i.succAbove (c k))=(fun k=>i.succAbove k)∘c:=rfl
  rw[e,l i (fun k=>i.succAbove k) c,bx];have g:a9 c*a9 c=1:=dq c
  calc (-1:ℂ)^(i:ℕ)*a9 c*(a9 c*F i fun k=>i.succAbove k)
      = (a9 c*a9 c)*((-1:ℂ)^(i:ℕ)*F i fun k=>i.succAbove k):=by ring
    _ = _:=by rw[g,one_mul]
 exact(u3 fun c _=>d c).trans (by
  rw[nF,np,nx,nb,nsmul_eq_mul])
private lemma jL(f:ma (Fin 2)->ℂ) : ∑ c:ma (Fin 2),f c=f 1+f (nS 0 1):=by
 rw[em,rJ (fun h=>by have :=qb h 0;norm_num at this)]
private lemma fU(α:bV 2)(v:Fin 3->aa) : dx α v =
   -α ![al (v 0) (v 1),v 2]+α ![al (v 0) (v 2),v 1]-α ![al (v 1) (v 2),v 0]:=by
 change -((2*rm 1:ℕ):ℂ)⁻¹ *∑ r:ma (Fin 3),a9 r *
   α (mZ (al (v (r 0)) (v (r 1))) (fun k:Fin 1=>v (r k.succ.succ)))=_
 rw[<-nw ak.symm,nt]
 have d:∀a b:aa,mZ a (fun _:Fin 1=>b)=![a,b]:=fun a b=>by funext i;fin_cases i<;>rfl
 have e:∀a b:aa,α ![-a,b] = -α ![a,b]:=fun a b=>by
  have h:=α.map_update_smul ![a,b] 0 (-1:ℝ) a
  have D:ml ![a,b] 0 ((-1:ℝ)•a)=![-a,b]:=by funext i;fin_cases i<;>[exact neg_one_smul ℝ a;rfl]
  have s:ml ![a,b] 0 a=![a,b]:=by funext i;fin_cases i<;>rfl
  rw[D,s,mD]at h;exact h.trans (by push_cast;ring)
 have o:∀i:Fin 3,∑ c:ma (Fin 2),a9 (ak.symm (i,c)) *α (mZ (al (v (ak.symm (i,c) 0))
      (v (ak.symm (i,c) 1)))
      (fun k:Fin 1=>v (ak.symm (i,c) k.succ.succ))) =
   (-1:ℂ)^(i:ℕ) *(α ![al (v i) (v (i.succAbove 0)),v (i.succAbove 1)] -
     α ![al (v i) (v (i.succAbove 1)),v (i.succAbove 0)]):=fun i=>by
  rw[jL,bx,bx,bH,eD (by norm_num:(0:Fin 2)≠1)]
  have g:∀c:ma (Fin 2),ak.symm (i,c) 1=i.succAbove (c 0):=fun c=>aJ i c 0
  have l:∀c:ma (Fin 2),(fun k:Fin 1=>v (ak.symm (i,c) k.succ.succ)) =
    fun _:Fin 1=>v (i.succAbove (c 1)):=fun c=>by
   funext k;fin_cases k;exact tU v (aJ i c 1)
  rw[g,g,l,l,d,d,aY,aY];simp only[sj,id_eq,qS,sv];ring
 rw[u3 fun i _=>o i,qw];have t:oL (0:Fin 3) 0=1:=rfl;have w:oL (0:Fin 3) 1=2:=rfl
 have y:oL (1:Fin 3) 0=0:=rfl;have z:oL (1:Fin 3) 1=2:=rfl;have A:oL (2:Fin 3) 0=0:=rfl
 have B:oL (2:Fin 3) 1=1:=rfl;rw[t,w,y,z,A,B,cy (v 1) (v 0),cy (v 2) (v 0),cy (v 2) (v 1),e,e,e]
 simp only[nZ,qD,t1,qB];norm_num;ring
private lemma jt{c:b7 2}(l:aq c)(g:U4)(v:Fin 3->aa) : bc c g v =a5 (v 0) (fun h=>c h ![v 1,v 2]) g -
  a5 (v 1) (fun h=>c h ![v 0,v 2]) g +
  a5 (v 2) (fun h=>c h ![v 0,v 1]) g -
  c g ![al (v 0) (v 1),v 2] +
  c g ![al (v 0) (v 2),v 1] -
  c g ![al (v 1) (v 2),v 0]:=by
 rw[cR l,ms,fU];simp only[ez,mW,mV]
 rw[ij (F:=fun i w=>a5 (v i) (fun h=>c h (fun k=>v (w k))) g) (fun i w o=>by
  have d:∀h,c h (fun k=>v (w (o k)))=a9 o*c h (fun k=>v (w k)):=fun h=>by
   have r:=(c h).map_perm (fun k=>v (w k)) o;simpa only[a9,oY,zsmul_eq_mul,mT]using r
  have t:HasDerivAt (fun s=>c (ah g (v i) s) (fun k=>v (w k)))
    (a5 (v i) (fun h=>c h (fun k=>v (w k))) g) 0:=by
   simpa only[aO]using l.lD _ (v i) g 0
  exact((t.const_mul (a9 o)).congr_of_eventuallyEq (pL.of_forall fun s=>d (ah g (v i) s))).deriv)]
 have e:((rm 2:ℕ):ℂ)≠0:=by norm_num
 rw[<-mul_assoc,inv_mul_cancel₀ e,one_mul,qw]
 have y:(fun k:Fin 2=>v (oL (0:Fin 3) k))=![v 1,v 2]:=by ext k;fin_cases k<;>rfl
 have z:(fun k:Fin 2=>v (oL (1:Fin 3) k))=![v 0,v 2]:=by ext k;fin_cases k<;>rfl
 have A:(fun k:Fin 2=>v (oL (2:Fin 3) k))=![v 0,v 1]:=by ext k;fin_cases k<;>rfl
 simp only[oM,nZ,qD,t1,y,z,A];norm_num;ring
private lemma kn(d:bV 1):dx (dx d)=0:=by
 ext v;rw[fU,dI,dI,dI];simp only[oT,oW]
 have c:∀a b:aa,ml ![a] 0 b=![b]:=fun a b=>by funext i;fin_cases i;rfl
 have e:∀a b:aa,d ![a+b]=d ![a]+d ![b]:=fun a b=>by
  have h:=d.map_update_add ![a] 0 a b;simp only[c]at h;exact h
 have g:∀a:aa,d ![-a] = -d ![a]:=fun a=>by
  have h:=d.map_update_smul ![a] 0 (-1:ℝ) a
  rw[c,c,neg_one_smul,mD]at h;exact h.trans (by push_cast;ring)
 have o:d ![0]=0:=by
  have h:=d.map_update_smul ![(0:aa)] 0 (0:ℝ) 0
  rw[c,c,zero_smul,mD]at h;exact h.trans (by push_cast;ring)
 have l:=tU (fun x=>d ![x]) (k5 (v 0) (v 1) (v 2));rw[o,e,e]at l
 have r:d ![al (al (v 0) (v 1)) (v 2)] = -d ![al (v 2) (al (v 0) (v 1))]:=by
  rw[cy (al (v 0) (v 1)) (v 2),g]
 have s:d ![al (al (v 0) (v 2)) (v 1)]=d ![al (v 1) (al (v 2) (v 0))]:=by
  have t:al (al (v 0) (v 2)) (v 1)=al (v 1) (al (v 2) (v 0)):=by
   apply ni
   change ((v 0).1*(v 2).1-(v 2).1*(v 0).1)*(v 1).1 - (v 1).1*((v 0).1*(v 2).1-(v 2).1*(v 0).1) =
    (v 1).1*((v 2).1*(v 0).1-(v 0).1*(v 2).1) - ((v 2).1*(v 0).1-(v 0).1*(v 2).1)*(v 1).1
   noncomm_ring
  rw[t]
 have w:d ![al (al (v 1) (v 2)) (v 0)] = -d ![al (v 0) (al (v 1) (v 2))]:=by
  rw[cy (al (v 1) (v 2)) (v 0),g]
 rw[r,s,w];change _=(0:ℂ);linear_combination -l
private lemma iR {p q:ℕ} (α:bV (p+1)) (r:bV (q+1)) (v:Fin (p+1+(q+1)+1)->aa) : dx (a4 α r) v =
  -((2*p.factorial*(q+1).factorial:ℕ):ℂ)⁻¹ *
  ∑ c:ma (Fin (p+1+(q+1)+1)),
  a9 c *
  α (mZ (al (v (c 0)) (v (c 1)))
  (fun i:Fin p=>v (c (m8 (q+1) i.succ).succ))) *
  r (fun j:Fin (q+1)=>v (c (m9 (p+1) j).succ)) +
  (-1:ℂ)^(p+1)*(-((2*(p+1).factorial*q.factorial:ℕ):ℂ)⁻¹ *
  ∑ c:ma (Fin (p+1+(q+1)+1)),
  a9 c *
  α (fun i:Fin (p+1)=>v (c (m8 q i).succ.succ)) *
  r (mZ (al (v (c 0)) (v (c 1)))
  (fun j:Fin q=>v (c (m9 (p+1) j).succ.succ)))):=by
 have be:dx (a4 α r) v = -((2*(p+q+1).factorial:ℕ):ℂ)⁻¹ *(((p+1).factorial*(q+1).factorial:ℕ):ℂ)⁻¹ *
      ∑ A:ma (Fin (p+1+(q+1))),∑ c:ma (Fin (p+1+(q+1)+1)),a9 c*a9 A *
            (let w:Fin (p+1+(q+1))->aa:=
              mZ (al (v (c 0)) (v (c 1))) (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))
            α (fun i=>w (A (m8 (q+1) i))) *r (fun j=>w (A (m9 (p+1) j)))):=by
  let l:p+1+(q+1)=(p+q+1)+1:=by omega
  have h1:dx (a4 α r) v =dx (ai l (a4 α r)) (v∘tQ (tU (· + 1) l).symm):=by
    have hc:∀{a b:ℕ} (h:a=b) (γ:bV a) (u:Fin (a+1)->aa),
        dx γ u=dx (ai h γ) (u∘tQ (tU (· + 1) h).symm):=by
      intro a b h γ u;subst h;rfl
    exact hc l (a4 α r) v
  rw[h1];simp only[dx,mW,mV,a7,b2];rw[mE]
  let o:ma (Fin (p+1+(q+1)+1)) ≃ ma (Fin (p+q+1+2)):=nK (tQ (tU (· + 1) l));rw[<-nw o]
  simp_rw[mul_assoc,md];refine u3 fun c _=> ?_
  have U:a9 (o c)=a9 c:=by simp[o,a9,oo]
  refine u3 fun A _=> ?_
  have hw:∀x:Fin (p+1+(q+1)),(mZ (α:=fun _=>aa) (al (v (c 0)) (v (c 1)))
        (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))) x =
      (mZ (α:=fun _=>aa) (al ((v∘tQ (tU (· + 1) l).symm) (o c 0))
          ((v∘tQ (tU (· + 1) l).symm) (o c 1)))
        (fun k:Fin (p+q+1)=>(v∘tQ (tU (· + 1) l).symm) (o c k.succ.succ)))
        (tQ l x):=fun x=>by
    refine oH ?_ (fun k'=> ?_) x
    · change al (v (c 0)) (v (c 1)) =al (v ((tQ (tU (· + 1) l)).symm (o c 0)))
          (v ((tQ (tU (· + 1) l)).symm (o c 1)))
      congr 2
    · have D:k'.1< p+q+1:=by have :=k'.2;change k'.1< p+1+q at this;omega
      let k:Fin (p+q+1):=⟨k'.1,D⟩;have bu:tQ l k'.succ=k.succ:=by ext;simp[k]
      rw[bu,nX,nX];simp only[oj,o,nC];apply tU v;apply tU c;ext;simp[k]
  rw[U]
  let w0:Fin (p+1+(q+1))->aa:=mZ (al (v (c 0)) (v (c 1)))
    (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by have :=k.2;change k.1< p+1+q at this;omega⟩))
  have c1:(fun i=>((mZ (α:=fun _=>aa) (al ((v∘tQ (tU (· + 1) l).symm) (o c 0))
        ((v∘tQ (tU (· + 1) l).symm) (o c 1)))
      (fun k=>(v∘tQ (tU (· + 1) l).symm) (o c k.succ.succ))) ∘tQ l) (A (m8 (q+1) i))) =
      (fun i=>w0 (A (m8 (q+1) i))):=funext fun i=>(hw _).symm
  have c2:(fun j=>((mZ (α:=fun _=>aa) (al ((v∘tQ (tU (· + 1) l).symm) (o c 0))
        ((v∘tQ (tU (· + 1) l).symm) (o c 1)))
      (fun k=>(v∘tQ (tU (· + 1) l).symm) (o c k.succ.succ))) ∘tQ l) (A (m9 (p+1) j))) =
      (fun j=>w0 (A (m9 (p+1) j))):=funext fun j=>(hw _).symm
  rw[c1,c2];dsimp only[w0];ring
 rw[be]
 let e:ma (Fin (p+1+(q+1))) ≃ Fin (p+1+(q+1)) × ma (Fin (p+q+1)):=
  ({ toFun:=fun A:ma (Fin (p+1+(q+1)))=>A⁻¹,invFun:=fun A=>A⁻¹,left_inv:=inv_inv,right_inv:=inv_inv
    }:ma (Fin (p+1+(q+1))) ≃ ma (Fin (p+1+(q+1)))).trans (ak.trans
    (Equiv.prodCongr (Equiv.refl _) (nK (tQ (by omega:p+1+q=p+q+1)))))
 have V:∀(u:Fin (p+1+(q+1))) (G:ma (Fin (p+q+1))),∑ c:ma (Fin (p+1+(q+1)+1)),
      a9 c*a9 (e.symm (u,G)) *
        (let w:Fin (p+1+(q+1))->aa:=
          mZ (al (v (c 0)) (v (c 1))) (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))
        α (fun i=>w (e.symm (u,G) (m8 (q+1) i))) *r (fun j=>w (e.symm (u,G) (m9 (p+1) j)))) =
    (-1:ℂ)^(u:ℕ) *∑ c:ma (Fin (p+1+(q+1)+1)),a9 c *
          (let w:Fin (p+1+(q+1))->aa:=
            mZ (al (v (c 0)) (v (c 1))) (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))
          α (fun i=>w ((ak.symm (u,1))⁻¹ (m8 (q+1) i))) *
            r (fun j=>w ((ak.symm (u,1))⁻¹ (m9 (p+1) j)))):=by
  intro u G;let W:p+1+q=p+q+1:=by omega
  let g:ma (Fin (p+1+q)):=nK (tQ W).symm G;have E:e.symm (u,G)=(ak.symm (u,g))⁻¹:=rfl
  have Y:(ak.symm (u,g))⁻¹ =(ak.symm (0,g))⁻¹ *(ak.symm (u,1))⁻¹:=by
    rw[<-DivisionMonoid.mul_inv_rev];congr 1;ext k;refine oH ?_ (fun j=> ?_) k<;>simp[aY,aJ]
  let d:ma (Fin (p+1+(q+1)+1)):=(tQ (by omega:2+(p+1+q)=p+1+(q+1)+1)).symm.trans
      ((aV (1:ma (Fin 2)) g).trans (tQ (by omega:2+(p+1+q)=p+1+(q+1)+1)))
  rw[<-nw (qk d),md];refine u3 fun c _=> ?_
  have c3:a9 d=a9 g:=by rw[a9,bI];change a9 (aV (1:ma (Fin 2)) g)=_;rw[bo,bH,one_mul]
  have cf:a9 (e.symm (u,G))=(-1:ℂ)^(u:ℕ)*a9 g:=by rw[E,dQ,bx]
  have s:a9 g*a9 g=1:=dq g;have K:a9 (c*d)*a9 (e.symm (u,G)) =(-1:ℂ)^(u:ℕ)*a9 c:=by
    rw[cL,c3,cf]
    calc a9 c*a9 g*((-1:ℂ)^(u:ℕ)*a9 g)
        = (a9 g*a9 g)*((-1:ℂ)^(u:ℕ)*a9 c):=by ring
      _ = _:=by rw[s,one_mul]
  simp only[ov,K];have ck:d 0=0:=by
    have S:(tQ (by omega:2+(p+1+q)=p+1+(q+1)+1)).symm 0 =m8 (p+1+q) 0:=rfl
    ext;simp only[d,mS,S,az,n8,finCongr_apply,nR,nW,nZ]
  have d1:d 1=1:=by
    have S:(tQ (by omega:2+(p+1+q)=p+1+(q+1)+1)).symm 1 =m8 (p+1+q) 1:=by ext;simp
    ext;simp only[d,mS,S,az,n8,finCongr_apply,nR,nW,qD]
  have d2:∀k:Fin (p+1+q),d ⟨k.1+2,by omega⟩=⟨(g k).1+2,by omega⟩:=fun k=>by
    have S:(tQ (by omega:2+(p+1+q)=p+1+(q+1)+1)).symm ⟨k.1+2,by omega⟩=m9 2 k:=by ext;simp;omega
    ext;simp only[d,mS,S,aW,finCongr_apply,nR,pS];omega
  have hw:∀x:Fin (p+1+(q+1)),(mZ (α:=fun _=>aa) (al (v (c (d 0))) (v (c (d 1))))
        (fun k:Fin (p+1+q)=>v (c (d ⟨k.1+2,by omega⟩))))
        ((ak.symm (0,g))⁻¹ x) =
      (mZ (α:=fun _=>aa) (al (v (c 0)) (v (c 1)))
        (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))) x:=fun x=>by
    rw[ck,d1];refine oH ?_ (fun k=> ?_) x
    · have df:(ak.symm (0,g))⁻¹ 0=0:=by
        apply(ak.symm (0,g)).injective;simp[aY]
      rw[df,oN,oN]
    · have dg:(ak.symm (0,g))⁻¹ k.succ=(g⁻¹ k).succ:=by
        apply(ak.symm (0,g)).injective;simp[aJ]
      rw[dg,nX,nX];have :=d2 (g⁻¹ k);simp only[px,n6]at this;have D:k.1< p+1+q:=k.2
      have f2:(g⁻¹ k).1< p+1+q:=(g⁻¹ k).2;exact tU (fun z=>v (c z)) this
  simp only[E,Y,n5,hw];ring
 rw[<-nw e.symm,nt];simp_rw[V,nF,np,nx,nb,nsmul_eq_mul]
 have L:∀a:Fin (p+1),(-1:ℂ)^((tR (m:=p+1) (n:=q+1) (Sum.inl a):Fin (p+1+(q+1))):ℕ) *
      ∑ c:ma (Fin (p+1+(q+1)+1)),a9 c *
          (let w:Fin (p+1+(q+1))->aa:=
            mZ (al (v (c 0)) (v (c 1))) (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))
          α (fun i=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m8 (q+1) i))) *
            r (fun j=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m9 (p+1) j)))) =
    ∑ c:ma (Fin (p+1+(q+1)+1)),a9 c *α (mZ (al (v (c 0)) (v (c 1)))
          (fun i:Fin p=>v (c (m8 (q+1) i.succ).succ))) *
        r (fun j:Fin (q+1)=>v (c (m9 (p+1) j).succ)):=fun a=>by
  rw[md];refine u3 fun c _=> ?_
  let w:Fin (p+1+(q+1))->aa:=mZ (al (v (c 0)) (v (c 1))) (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))
  let t:ma (Fin (p+1)):=ak.symm (a,1)
  have N:(fun i:Fin (p+1)=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m8 (q+1) (t i)))) =
      mZ (al (v (c 0)) (v (c 1))) (fun i:Fin p=>v (c (m8 (q+1) i.succ).succ)):=by
    ext i;refine oH ?_ (fun H=> ?_) i
    · have h0:(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m8 (q+1) (t 0))=0:=by
        apply(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1)).injective
        simp[t,aY]
      rw[h0];rfl
    · have dm:(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹
          (m8 (q+1) (t H.succ))=(⟨H.1,by have :=H.2;omega⟩:Fin (p+1+q)).succ:=by
        apply(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1)).injective
        ext
        have e0:(tR (m:=p+1) (n:=q+1) (Sum.inl a)).1=a.1:=by simp
        simp only[t,px,n6,aJ,n8];by_cases h:H.1< a.1
        · rw[nl a H h,nl _ _ (by change H.1<_;omega)];simp
        · rw[nk a H (qN h),nk _ _ (by change _≤H.1;omega)];simp
      rw[dm];rfl
  have Z:α (fun i=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m8 (q+1) i))) =
      (-1:ℂ)^(a:ℕ)*α (mZ (al (v (c 0)) (v (c 1))) (fun i:Fin p=>v (c (m8 (q+1) i.succ).succ))):=by
    rw[<-N]
    have hp:=α.map_perm (fun i=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m8 (q+1) i))) t
    have hs:a9 t=(-1:ℂ)^(a:ℕ):=by simp[t,bx,bH]
    have s:(-1:ℂ)^(a:ℕ)*(-1:ℂ)^(a:ℕ)=1:=by rw[<-pow_add,<-two_mul,pow_mul];norm_num
    have P:α (fun i=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m8 (q+1) (t i)))) =
        (-1:ℂ)^(a:ℕ)*α (fun i=>w ((ak.symm
          (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m8 (q+1) i))):=by
      rw[<-hs];simpa only[a9,oY,zsmul_eq_mul,mT]using hp
    rw[P,<-mul_assoc,s,one_mul]
  have Q:(fun j:Fin (q+1)=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹ (m9 (p+1) j))) =
      (fun j:Fin (q+1)=>v (c (m9 (p+1) j).succ)):=by
    ext j
    have hj:(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1))⁻¹
        (m9 (p+1) j)=(⟨p+j.1,by omega⟩:Fin (p+1+q)).succ:=by
      apply(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inl a),1)).injective
      ext
      have e0:(tR (m:=p+1) (n:=q+1) (Sum.inl a)).1=a.1:=by simp
      simp only[px,n6,aJ,n8];rw[nk _ _ (by change _≤p+j.1;have :=a.2;omega)]
      dsimp;omega
    rw[hj];have S:w (⟨p+j.1,by have :=j.2;omega⟩:Fin (p+1+q)).succ=v (c (m9 (p+1) j).succ):=tU v (tU
      c (nm (by dsimp;omega)));rw[S]
  change (-1:ℂ)^(a:ℕ)*(a9 c*(α _*r _))=_;rw[Z,Q]
  have s:(-1:ℂ)^(a:ℕ)*(-1:ℂ)^(a:ℕ)=1:=by rw[<-pow_add,<-two_mul,pow_mul];norm_num
  calc (-1:ℂ)^(a:ℕ)*(a9 c*((-1:ℂ)^(a:ℕ)*α _*r _))
      = ((-1:ℂ)^(a:ℕ)*(-1:ℂ)^(a:ℕ))*(a9 c*α _*r _):=by ring
    _ = _:=by rw[s,one_mul]
 have B:∀b:Fin (q+1),(-1:ℂ)^((tR (m:=p+1) (n:=q+1) (Sum.inr b):Fin (p+1+(q+1))):ℕ) *
      ∑ c:ma (Fin (p+1+(q+1)+1)),a9 c *
          (let w:Fin (p+1+(q+1))->aa:=
            mZ (al (v (c 0)) (v (c 1))) (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))
          α (fun i=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m8 (q+1) i))) *
            r (fun j=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m9 (p+1) j)))) =
    (-1:ℂ)^(p+1) *∑ c:ma (Fin (p+1+(q+1)+1)),a9 c *α (fun i:Fin (p+1)=>v (c (m8 q i).succ.succ)) *
          r (mZ (al (v (c 0)) (v (c 1))) (fun j:Fin q=>v (c (m9 (p+1) j).succ.succ))):=fun b=>by
  rw[md,md];refine u3 fun c _=> ?_
  let w:Fin (p+1+(q+1))->aa:=mZ (al (v (c 0)) (v (c 1))) (fun k:Fin (p+1+q)=>v (c ⟨k.1+2,by omega⟩))
  let y:ma (Fin (q+1)):=ak.symm (b,1)
  have N:(fun i:Fin (p+1)=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m8 (q+1) i))) =
      (fun i:Fin (p+1)=>v (c (m8 q i).succ.succ)):=by
    ext i
    have hi:(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹
        (m8 (q+1) i)=(⟨i.1,by omega⟩:Fin (p+1+q)).succ:=by
      apply(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1)).injective
      ext
      have e1:(tR (m:=p+1) (n:=q+1) (Sum.inr b)).1=p+1+b.1:=by simp
      simp only[px,n6,aJ,n8];rw[nl _ _ (by change i.1<_;have :=i.2;omega)];simp
    rw[hi];rfl
  have Q:(fun j:Fin (q+1)=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m9 (p+1) (y j)))) =
      mZ (al (v (c 0)) (v (c 1))) (fun j:Fin q=>v (c (m9 (p+1) j).succ.succ)):=by
    ext j;refine oH ?_ (fun T=> ?_) j
    · have h0:(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m9 (p+1) (y 0))=0:=by
        apply(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1)).injective
        simp[y,aY]
      rw[h0];rfl
    · have e2:(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m9 (p+1) (y T.succ)) =
          (⟨p+1+T.1,by omega⟩:Fin (p+1+q)).succ:=by
        apply(ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1)).injective
        ext
        have e1:(tR (m:=p+1) (n:=q+1) (Sum.inr b)).1=p+1+b.1:=by simp
        simp only[y,px,n6,aJ,n8];by_cases h:T.1< b.1
        · rw[nl b T h,nl _ _ (by change p+1+T.1<_;omega)];dsimp
        · rw[nk b T (qN h),nk _ _ (by change _≤p+1+T.1;omega)];dsimp;omega
      rw[e2];rfl
  have a1:r (fun j=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m9 (p+1) j))) =
      (-1:ℂ)^(b:ℕ)*r (mZ (al (v (c 0)) (v (c 1))) (fun j:Fin q=>v (c (m9 (p+1) j).succ.succ))):=by
    rw[<-Q]
    have hp:=r.map_perm (fun j=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m9 (p+1) j))) y
    have hs:a9 y=(-1:ℂ)^(b:ℕ):=by simp[y,bx,bH]
    have s:(-1:ℂ)^(b:ℕ)*(-1:ℂ)^(b:ℕ)=1:=by rw[<-pow_add,<-two_mul,pow_mul];norm_num
    have P:r (fun j=>w ((ak.symm (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m9 (p+1) (y j)))) =
        (-1:ℂ)^(b:ℕ)*r (fun j=>w ((ak.symm
          (tR (m:=p+1) (n:=q+1) (Sum.inr b),1))⁻¹ (m9 (p+1) j))):=by
      rw[<-hs];simpa only[a9,oY,zsmul_eq_mul,mT]using hp
    rw[P,<-mul_assoc,s,one_mul]
  have a2:((tR (m:=p+1) (n:=q+1) (Sum.inr b):Fin (p+1+(q+1))):ℕ)=p+1+b.1:=rfl;rw[a2,pow_add]
  change (-1:ℂ)^(p+1)*(-1:ℂ)^(b:ℕ)*(a9 c*(α _*r _))=_;rw[N,a1]
  have s:(-1:ℂ)^(b:ℕ)*(-1:ℂ)^(b:ℕ)=1:=by rw[<-pow_add,<-two_mul,pow_mul];norm_num
  calc (-1:ℂ)^(p+1)*(-1:ℂ)^(b:ℕ) *
        (a9 c*(α _*((-1:ℂ)^(b:ℕ)*r _)))
      = ((-1:ℂ)^(b:ℕ)*(-1:ℂ)^(b:ℕ)) *((-1:ℂ)^(p+1)*(a9 c*α _*r _)):=by ring
    _ = _:=by rw[s,one_mul]
 rw[<-md,<-(tR (m:=p+1) (n:=q+1)).sum_comp,oR];simp_rw[L,B,nF,np,nb,nsmul_eq_mul]
 have e3:((p+q+1).factorial:ℂ)≠0:=mR.mpr (mP _);have e4:(p.factorial:ℂ)≠0:=mR.mpr (mP _)
 have ea:(q.factorial:ℂ)≠0:=mR.mpr (mP _);have a3:((p+1:ℕ):ℂ)≠0:=mR.mpr (oh _)
 have ab:((q+1:ℕ):ℂ)≠0:=mR.mpr (oh _);rw[tc p,tc q];push_cast;field_simp[e3,e4,ea,a3,ab];ring
private lemma k8{p q:ℕ}(α:bV p)(o:bV q) : dx (a4 α o) =ai (mL p q) (a4 (dx α) o) +
      ((-1:ℂ)^p)•a4 α (dx o):=by
 cases p with
 | zero=>
   have hL:a4 α o=ai (zero_add q).symm ((α nq)•o):=by rw[<-bE];ext v;rfl
   have hR:a4 α (dx o)=ai (zero_add (q+1)).symm ((α nq)•dx o):=by rw[<-bE];ext v;rfl
   have T:dx α=0:=rfl;rw[T,ao,pow_zero,one_smul,hR]
   have s:∀{m n:ℕ} (h:m=n) (γ:bV m),dx (ai h γ)=ai (tU (· + 1) h) (dx γ):=by
     intro m n h γ;subst h;rfl
   rw[hL,s,jr];ext v;simp[a7]
 | succ p=>
   cases q with
   | zero=>
     have hL:a4 α o=ai (add_zero (p+1)).symm ((o nq)•α):=by rw[<-di];ext v;rfl
     have hR:ai (mL (p+1) 0) (a4 (dx α) o) =(o nq)•dx α:=di (dx α) o;have T:dx o=0:=rfl
     have s:∀{m n:ℕ} (h:m=n) (γ:bV m),dx (ai h γ)=ai (tU (· + 1) h) (dx γ):=by
      intro m n h γ;subst h;rfl
     have Y:dx (a4 α o)=ai (tU (· + 1) (add_zero (p+1)).symm) ((o nq)•dx α):=by rw[hL,s,jr]
     have Z:a4 α (dx o)=0:=by rw[T];exact am α
     ext v;simp only[Y,hR,Z,smul_zero,add_zero,a7];rfl
   | succ q=>
     ext v;simp only[ms,mf,tW,a7];have a1:=iR α o v
     have eq1:a4 (dx α) o (v∘tQ (mL (p+1) (q+1))) = -((2*p.factorial*(q+1).factorial:ℕ):ℂ)⁻¹ *
         ∑ c:ma (Fin (p+1+(q+1)+1)),a9 c *α (mZ (al (v (c 0)) (v (c 1)))
             (fun i:Fin p=>v (c (m8 (q+1) i.succ).succ))) *
            o (fun j:Fin (q+1)=>v (c (m9 (p+1) j).succ)):=by
      simp only[b2,dx,mW,mV]
      have r:∀d:ma (Fin (p+2)),∑ l:ma (Fin (p+2+(q+1))),a9 l*a9 d *α (mZ
             (al (v (tQ (mL (p+1) (q+1)) (l (m8 (q+1) (d 0)))))
              (v (tQ (mL (p+1) (q+1)) (l (m8 (q+1) (d 1))))))
             (fun k:Fin p=>v (tQ (mL (p+1) (q+1)) (l (m8 (q+1) (d k.succ.succ)))))) *
            o (fun j=>v (tQ (mL (p+1) (q+1)) (l (m9 (p+2) j)))) =
         ∑ c:ma (Fin (p+1+(q+1)+1)),a9 c *α (mZ (al (v (c 0)) (v (c 1)))
             (fun i:Fin p=>v (c (m8 (q+1) i.succ).succ))) *
            o (fun j:Fin (q+1)=>v (c (m9 (p+1) j).succ)):=fun d=>by
       let z:=mL (p+1) (q+1)
       let e:ma (Fin (p+1+(q+1)+1)) ≃ ma (Fin (p+2+(q+1))):={
           toFun:=fun c=>(nK (tQ z).symm c)*aV d⁻¹ 1
           invFun:=fun l=>nK (tQ z) (l*aV d 1)
           left_inv:=fun c=>by ext x;simp[mul_assoc,aV]
           right_inv:=fun l=>by ext x;simp[mul_assoc,aV] }
       rw[<-nw e];refine u3 fun c _=> ?_
       have hs:a9 (e c)*a9 d=a9 c:=by
         simp only[e,nT,cL,bo,bH,mul_one,dQ];have hc:a9 (nK (tQ z).symm c)=a9 c:=by simp[a9,oo]
         have a2:a9 d*a9 d=1:=dq d;rw[hc,mul_assoc,a2,mul_one]
       rw[hs];congr 2
       · have A:∀x,d⁻¹ (d x)=x:=d.symm_apply_apply;apply tU α;funext m;refine oH ?_ (fun k=> ?_) m
         · simp only[oN]
           have a3:v (tQ (mL (p+1) (q+1)) (e c (m8 (q+1) (d 0))))=v (c 0):=by
            apply tU v;simp only[e,nT,n5,az,A,nC,finCongr_apply,finCongr_symm_apply];rfl
           have ab:v (tQ (mL (p+1) (q+1)) (e c (m8 (q+1) (d 1))))=v (c 1):=by
            apply tU v;simp only[e,nT,n5,az,A,nC,finCongr_apply,finCongr_symm_apply];rfl
           rw[a3,ab]
         · simp only[nX];apply tU v
           simp only[e,nT,n5,az,A,nC,finCongr_apply,finCongr_symm_apply];apply tU c;ext;simp
       · funext j;apply tU v;simp only[e,nT,n5,aW,n8,nC,finCongr_apply,finCongr_symm_apply]
         apply tU c;ext;simp;omega
      have t:∑ l:ma (Fin (p+2+(q+1))),a9 l*(-((2*p.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (p+2)),a9 d*α (mZ
             (al ((v∘tQ (mL (p+1) (q+1))) (l (m8 (q+1) (d 0))))
              ((v∘tQ (mL (p+1) (q+1))) (l (m8 (q+1) (d 1)))))
             (fun k=>(v∘tQ (mL (p+1) (q+1))) (l (m8 (q+1) (d k.succ.succ)))))) *
           o (fun j=>(v∘tQ (mL (p+1) (q+1))) (l (m9 (p+2) j))) =
         -((2*p.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (p+2)),∑ l:ma (Fin (p+2+(q+1))),a9 l*a9 d *α (mZ
               (al (v (tQ (mL (p+1) (q+1)) (l (m8 (q+1) (d 0)))))
                (v (tQ (mL (p+1) (q+1)) (l (m8 (q+1) (d 1))))))
               (fun k=>v (tQ (mL (p+1) (q+1)) (l (m8 (q+1) (d k.succ.succ)))))) *
              o (fun j=>v (tQ (mL (p+1) (q+1)) (l (m9 (p+2) j)))):=by
       rw[mE,md];refine u3 fun l _=> ?_
       simp only[oj,md,mN];refine u3 fun d _=>by ring
      rw[t];simp_rw[r,nF,np,nx,nb,nsmul_eq_mul];have hf:((p+2).factorial:ℂ)≠0:=mR.mpr (mP _)
      have U:(p.factorial:ℂ)≠0:=mR.mpr (mP _);have V:((q+1).factorial:ℂ)≠0:=mR.mpr (mP _)
      push_cast;field_simp[hf,U,V]
     have ar:a4 α (dx o) v = -((2*(p+1).factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+1+(q+1)+1)),
           a9 c *α (fun i:Fin (p+1)=>v (c (m8 q i).succ.succ)) *o (mZ (al (v (c 0)) (v (c 1)))
             (fun j:Fin q=>v (c (m9 (p+1) j).succ.succ))):=by
      simp only[b2,dx,mW,mV]
      let D:ma (Fin (p+1+(q+2))):=(tQ (by omega:(p+1)+2+q=p+1+(q+2))).symm.trans
         ((aV (b0 (p+1) 2) (1:ma (Fin q))).trans (tQ (by omega:(p+1)+2+q=p+1+(q+2))))
      have w:a9 D=1:=by
       rw[a9,bI];change a9 (aV (b0 (p+1) 2) (1:ma (Fin q)))=1
       rw[bo,bH,mul_one,f8,mul_comm,pow_mul];norm_num
      have r:∀d:ma (Fin (q+2)),∑ l:ma (Fin (p+1+(q+2))),a9 l*a9 d *α (fun i=>v (l (m8 (q+2) i))) *
            o (mZ (al (v (l (m9 (p+1) (d 0)))) (v (l (m9 (p+1) (d 1)))))
             (fun k:Fin q=>v (l (m9 (p+1) (d k.succ.succ))))) =
         ∑ c:ma (Fin (p+1+(q+1)+1)),a9 c *α (fun i:Fin (p+1)=>v (c (m8 q i).succ.succ)) *
            o (mZ (al (v (c 0)) (v (c 1))) (fun j:Fin q=>v (c (m9 (p+1) j).succ.succ))):=fun d=>by
       let g:p+1+(q+1)+1=p+1+(q+2):=by omega
       let B:ma (Fin (p+1+(q+1)+1)) ≃ ma (Fin (p+1+(q+2))):=(nK (tQ g)).trans
           (qk (D*aV (1:ma (Fin (p+1))) d⁻¹))
       rw[<-nw B];refine u3 fun c _=> ?_
       have hs:a9 (B c)*a9 d=a9 c:=by
         dsimp only[B,mS,ov];rw[cL,cL,w,one_mul,bo,bH,one_mul,dQ,show a9 (nK (tQ g) c)=a9 c from by
            rw[a9,oo];rfl,mul_assoc,dq,mul_one]
       rw[hs]
       have G:∀i:Fin (p+1),(b0 (p+1) 2 (m8 2 i)).1=2+i.1:=
         fun i=>by change (b0 (p+1) 2 (tR (Sum.inl i))).1=_;simp[b0,rC]
       have y:∀j:Fin 2,(b0 (p+1) 2 (m9 (p+1) j)).1=j.1:=
         fun j=>by change (b0 (p+1) 2 (tR (Sum.inr j))).1=_;simp[b0]
       have E:∀i:Fin (p+1),D (m8 (q+2) i)=(m8 q i).succ.succ:=fun i=>by
           have W:(tQ (by omega:(p+1)+2+q=p+1+(q+2))).symm (m8 (q+2) i)=m8 q (m8 2 i):=rfl
           ext;simp only[D,mS,W,az,finCongr_apply,nR,nW,G,rE];omega
       have H:D (m9 (p+1) 0)=0:=by
         have W:(tQ (by omega:(p+1)+2+q=p+1+(q+2))).symm (m9 (p+1) 0)=m8 q (m9 (p+1) 0):=by ext;simp
         ext;simp only[D,mS,W,az,finCongr_apply,nR,nW,y,nZ]
       have K:D (m9 (p+1) 1)=1:=by
         have W:(tQ (by omega:(p+1)+2+q=p+1+(q+2))).symm (m9 (p+1) 1)=m8 q (m9 (p+1) 1):=by ext;simp
         ext;simp only[D,mS,W,az,finCongr_apply,nR,nW,y,qD]
       have L:∀k:Fin q,D (m9 (p+1) k.succ.succ)=(m9 (p+1) k).succ.succ:=fun k=>by
         have W:(tQ (by omega:(p+1)+2+q=p+1+(q+2))).symm
            (m9 (p+1) k.succ.succ)=m9 (p+1+2) k:=by ext;simp;omega
         ext;simp only[D,mS,W,aW,n8,finCongr_apply,nR,pS,rE];omega
       have N:∀i,B c (m8 (q+2) i) =tQ g (c (tQ g.symm (m8 q i).succ.succ)):=fun i=>by
         simp[B,az,E];rfl
       have P:B c (m9 (p+1) (d 0)) =tQ g (c (tQ g.symm 0)):=by simp[B,aW,H];rfl
       have Q:B c (m9 (p+1) (d 1)) =tQ g (c (tQ g.symm 1)):=by simp[B,aW,K];rfl
       have S:∀k:Fin q,B c (m9 (p+1) (d k.succ.succ)) =
           tQ g (c (tQ g.symm (m9 (p+1) k).succ.succ)):=fun k=>by
         simp[B,aW,L];rfl
       congr 1
       · congr 1;apply tU α;funext i;rw[N];rfl
       · apply tU o;funext m;refine oH ?_ (fun k=> ?_) m
         · simp only[oN];rw[P,Q];rfl
         · simp only[nX];rw[S];rfl
      have t:∑ l:ma (Fin (p+1+(q+2))),a9 l*α (fun i=>v (l (m8 (q+2) i))) *
           (-((2*q.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (q+2)),a9 d*o (mZ (al (v (l (m9 (p+1) (d 0))))
              (v (l (m9 (p+1) (d 1)))))
              (fun k=>v (l (m9 (p+1) (d k.succ.succ)))))) =
         -((2*q.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (q+2)),∑ l:ma (Fin (p+1+(q+2))),a9 l*a9 d *
              α (fun i=>v (l (m8 (q+2) i))) *
              o (mZ (al (v (l (m9 (p+1) (d 0)))) (v (l (m9 (p+1) (d 1)))))
               (fun k=>v (l (m9 (p+1) (d k.succ.succ))))):=by
       rw[mE,md];refine u3 fun l _=> ?_
       simp only[md];refine u3 fun d _=>by ring
      rw[t];simp_rw[r,nF,np,nx,nb,nsmul_eq_mul];have hf:((q+2).factorial:ℂ)≠0:=mR.mpr (mP _)
      have U:((p+1).factorial:ℂ)≠0:=mR.mpr (mP _);have V:(q.factorial:ℂ)≠0:=mR.mpr (mP _)
      push_cast;field_simp[hf,U,V]
     rw[a1,eq1,ar]
private lemma gi{p q:ℕ}{α:b7 p}{o:b7 q}(A:aq α)(B:aq o) : bc (d3 α o) =ac (mL p q) (d3 (bc α) o) +
     ((-1:ℂ)^p)•d3 α (bc o):=by
 ext g v;simp only[cR (A.m4 B),cR A,cR B,nv,mU,ms,mf,tW,ac,a7,d3,da,cA,k8]
 suffices hder:ez (d3 α o) (A.m4 B) g v =a4 (ez α A g) (o g) (v∘tQ (mL p q)) +
     (-1:ℂ)^p*a4 (α g) (ez o B g) v by
  rw[hder];ring
 simp only[ez,mW,mV,A.lM B,b2,oj]
 have L:(((p+q).factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+q+1)),a9 c*(((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *
       ∑ d:ma (Fin (p+q)),a9 d *(a5 (v (c 0)) (fun h=>α h (fun i=>v (c (d (m8 q i)).succ))) g *
             o g (fun j=>v (c (d (m9 p j)).succ)) +
           α g (fun i=>v (c (d (m8 q i)).succ)) *
             a5 (v (c 0)) (fun h=>o h (fun j=>v (c (d (m9 p j)).succ))) g)) =
   ((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+q+1)),a9 c *
         a5 (v (c 0)) (fun h=>α h (fun i=>v (c (m8 q i).succ))) g *
         o g (fun j=>v (c (m9 p j).succ)) +
   ((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+q+1)),a9 c *α g (fun i=>v (c (m8 q i).succ)) *
         a5 (v (c 0)) (fun h=>o h (fun j=>v (c (m9 p j).succ))) g:=by
  have s:∀d:ma (Fin (p+q)),∑ c:ma (Fin (p+q+1)),a9 c*a9 d *
         (a5 (v (c 0)) (fun h=>α h (fun i=>v (c (d (m8 q i)).succ))) g *
           o g (fun j=>v (c (d (m9 p j)).succ)) +
         α g (fun i=>v (c (d (m8 q i)).succ)) *
           a5 (v (c 0)) (fun h=>o h (fun j=>v (c (d (m9 p j)).succ))) g) =
     ∑ c:ma (Fin (p+q+1)),a9 c *(a5 (v (c 0)) (fun h=>α h (fun i=>v (c (m8 q i).succ))) g *
           o g (fun j=>v (c (m9 p j).succ)) +
         α g (fun i=>v (c (m8 q i).succ)) *
           a5 (v (c 0)) (fun h=>o h (fun j=>v (c (m9 p j).succ))) g):=
   fun d=>by
     let lift:ma (Fin (p+q+1)):=ak.symm (0,d⁻¹);rw[<-nw (qk lift)];refine u3 fun c _=> ?_
     have T:a9 (c*lift)*a9 d=a9 c:=by
       rw[cL,show a9 lift=a9 d from by simp[lift,bx,dQ],mul_assoc]
       have w:a9 d*a9 d=1:=dq d;rw[w,mul_one]
     simp[ov,T,lift,aY,aJ]
  have D:∑ c:ma (Fin (p+q+1)),a9 c*(((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (p+q)),a9 d *
           (a5 (v (c 0)) (fun h=>α h (fun i=>v (c (d (m8 q i)).succ))) g *
             o g (fun j=>v (c (d (m9 p j)).succ)) +
           α g (fun i=>v (c (d (m8 q i)).succ)) *
             a5 (v (c 0)) (fun h=>o h (fun j=>v (c (d (m9 p j)).succ))) g)) =
     ((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ d:ma (Fin (p+q)),∑ c:ma (Fin (p+q+1)),a9 c*a9 d *
             (a5 (v (c 0)) (fun h=>α h (fun i=>v (c (d (m8 q i)).succ))) g *
               o g (fun j=>v (c (d (m9 p j)).succ)) +
             α g (fun i=>v (c (d (m8 q i)).succ)) *
               a5 (v (c 0)) (fun h=>o h (fun j=>v (c (d (m9 p j)).succ))) g):=by
   rw[mE,md];refine u3 fun c _=> ?_
   simp only[md];refine u3 fun d _=>by ring
  rw[D];simp_rw[s,nF,np,nx,nb,nsmul_eq_mul];have N:((p+q).factorial:ℂ)≠0:=mR.mpr (mP _)
  have z:(((p+q).factorial:ℕ):ℂ)⁻¹*(((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *
     (((p+q).factorial:ℂ)*∑ c:ma (Fin (p+q+1)),
       a9 c*(a5 (v (c 0)) (fun h=>α h (fun i=>v (c (m8 q i).succ))) g *
           o g (fun j=>v (c (m9 p j).succ)) +
         α g (fun i=>v (c (m8 q i).succ)) *
           a5 (v (c 0)) (fun h=>o h (fun j=>v (c (m9 p j).succ))) g))) =
     ((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+q+1)),
         (a9 c*a5 (v (c 0)) (fun h=>α h (fun i=>v (c (m8 q i).succ))) g *
             o g (fun j=>v (c (m9 p j).succ)) +
           a9 c*α g (fun i=>v (c (m8 q i).succ)) *
             a5 (v (c 0)) (fun h=>o h (fun j=>v (c (m9 p j).succ))) g):=by
   field_simp[N]
  simp only[Nat.cast_mul]at z ⊢;rw[z,mq,mul_add]
 have V:(((p+1).factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ l:ma (Fin (p+1+q)),a9 l*((p.factorial:ℂ)⁻¹ *
       ∑ d:ma (Fin (p+1)),a9 d*a5 (v (tQ (mL p q) (l (m8 q (d 0))))) (fun h=>α h (fun i=>
             v (tQ (mL p q) (l (m8 q (d i.succ)))))) g) *
       o g (fun j=>v (tQ (mL p q) (l (m9 (p+1) j)))) =
   ((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+q+1)),a9 c *
         a5 (v (c 0)) (fun h=>α h (fun i=>v (c (m8 q i).succ))) g *
         o g (fun j=>v (c (m9 p j).succ)):=by
  have s:∀d:ma (Fin (p+1)),∑ l:ma (Fin (p+1+q)),a9 l*a9 d *a5 (v (tQ (mL p q) (l (m8 q (d 0)))))
           (fun h=>α h (fun i=>v (tQ (mL p q) (l (m8 q (d i.succ)))))) g *
         o g (fun j=>v (tQ (mL p q) (l (m9 (p+1) j)))) =
     ∑ c:ma (Fin (p+q+1)),a9 c *a5 (v (c 0)) (fun h=>α h (fun i=>v (c (m8 q i).succ))) g *
         o g (fun j=>v (c (m9 p j).succ)):=fun d=>by
   let r:=mL p q
   let e:ma (Fin (p+q+1)) ≃ ma (Fin (p+1+q)):={
       toFun:=fun c=>(nK (tQ r).symm c)*aV d⁻¹ 1
       invFun:=fun l=>nK (tQ r) (l*aV d 1)
       left_inv:=fun c=>by ext x;simp[mul_assoc,aV]
       right_inv:=fun l=>by ext x;simp[mul_assoc,aV] }
   rw[<-nw e];refine u3 fun c _=> ?_
   have T:a9 (e c)*a9 d=a9 c:=by
     simp only[e,nT,cL,bo,bH,mul_one,dQ];have hc:a9 (nK (tQ r).symm c)=a9 c:=by simp[a9,oo]
     have w:a9 d*a9 d=1:=dq d;rw[hc,mul_assoc,w,mul_one]
   rw[T];congr 2
   · have t:∀x,d⁻¹ (d x)=x:=d.symm_apply_apply;congr 1
     · apply tU v;simp only[e,nT,n5,az,t,nC,finCongr_apply,finCongr_symm_apply];apply tU c;ext;simp
     · funext h;congr 1;funext i;apply tU v
       simp only[e,nT,n5,az,t,nC,finCongr_apply,finCongr_symm_apply];apply tU c;ext;simp
   · funext j;apply tU v;simp only[e,nT,n5,aW,n8,nC,finCongr_apply,finCongr_symm_apply]
     apply tU c;ext;simp;omega
  have D:∑ l:ma (Fin (p+1+q)),a9 l*((p.factorial:ℂ)⁻¹ *∑ d:ma (Fin (p+1)),
         a9 d*a5 (v (tQ (mL p q) (l (m8 q (d 0))))) (fun h=>α h (fun i=>
             v (tQ (mL p q) (l (m8 q (d i.succ)))))) g) *
       o g (fun j=>v (tQ (mL p q) (l (m9 (p+1) j)))) =
     (p.factorial:ℂ)⁻¹ *∑ d:ma (Fin (p+1)),∑ l:ma (Fin (p+1+q)),a9 l*a9 d *
             a5 (v (tQ (mL p q) (l (m8 q (d 0))))) (fun h=>α h (fun i=>
                 v (tQ (mL p q) (l (m8 q (d i.succ)))))) g *
             o g (fun j=>v (tQ (mL p q) (l (m9 (p+1) j)))):=by
   rw[mE,md];refine u3 fun l _=> ?_
   simp only[md,mN];refine u3 fun d _=>by ring
  rw[D];simp_rw[s,nF,np,nx,nb,nsmul_eq_mul];have P:((p+1).factorial:ℂ)≠0:=mR.mpr (mP _)
  have H:(p.factorial:ℂ)≠0:=mR.mpr (mP _);have K:(q.factorial:ℂ)≠0:=mR.mpr (mP _)
  push_cast;field_simp[P,H,K]
 have W:(-1:ℂ)^p*(((p.factorial*(q+1).factorial:ℕ):ℂ)⁻¹ *∑ l:ma (Fin (p+(q+1))),
     a9 l*α g (fun i=>v (l (m8 (q+1) i))) *((q.factorial:ℂ)⁻¹ *∑ d:ma (Fin (q+1)),
           a9 d*a5 (v (l (m9 p (d 0)))) (fun h=>o h (fun j=>v (l (m9 p (d j.succ))))) g)) =
   ((p.factorial*q.factorial:ℕ):ℂ)⁻¹ *∑ c:ma (Fin (p+q+1)),a9 c *α g (fun i=>v (c (m8 q i).succ)) *
         a5 (v (c 0)) (fun h=>o h (fun j=>v (c (m9 p j).succ))) g:=by
  let E:ma (Fin (p+(q+1))):=(tQ (by omega:(p+1)+q=p+(q+1))).symm.trans
     ((aV (b0 p 1) (1:ma (Fin q))).trans (tQ (by omega:(p+1)+q=p+(q+1))))
  have y:a9 E=(-1:ℂ)^p:=by
   rw[a9,bI];change a9 (aV (b0 p 1) (1:ma (Fin q)))=_;rw[bo,bH,mul_one,f8,mul_one]
  have s:∀d:ma (Fin (q+1)),∑ l:ma (Fin (p+(q+1))),a9 l*a9 d*α g (fun i=>v (l (m8 (q+1) i))) *
         a5 (v (l (m9 p (d 0)))) (fun h=>o h (fun j=>v (l (m9 p (d j.succ))))) g =
     (-1:ℂ)^p *∑ c:ma (Fin (p+q+1)),a9 c *α g (fun i=>v (c (m8 q i).succ)) *
           a5 (v (c 0)) (fun h=>o h (fun j=>v (c (m9 p j).succ))) g:=
   fun d=>by
     let r:p+q+1=p+(q+1):=by omega
     let e:ma (Fin (p+q+1)) ≃ ma (Fin (p+(q+1))):=(nK (tQ r)).trans (qk (E*aV 1 d⁻¹));rw[<-nw e,md]
     refine u3 fun c _=> ?_
     have T:a9 (e c)*a9 d=(-1:ℂ)^p*a9 c:=by
       simp only[e,mS,ov,cL,y,bo,bH,one_mul,dQ];have hc:a9 (nK (tQ r) c)=a9 c:=by rw[a9,oo];rfl
       have w:a9 d*a9 d=1:=dq d;rw[hc]
       calc a9 c*((-1:ℂ)^p*a9 d)*a9 d
           = (a9 d*a9 d)*((-1:ℂ)^p*a9 c):=by ring
         _ = _:=by rw[w,one_mul]
     rw[T];have ha:∀i:Fin p,(tQ r).symm (E (m8 (q+1) i)) =(m8 q i).succ:=fun i=>by
       have U:(tQ (by omega:p+1+q=p+(q+1))).symm (m8 (q+1) i) =m8 q (m8 1 i):=rfl
       have Y:(b0 p 1 (m8 1 i)).1=1+i.1:=by change (b0 p 1 (tR (Sum.inl i))).1=_;simp[b0,rC]
       ext;simp only[E,mS,U,az,finCongr_apply,finCongr_symm_apply,nR,nW,Y,rE];omega
     have h0:(tQ r).symm (E (m9 p 0))=0:=by
       have U:(tQ (by omega:p+1+q=p+(q+1))).symm (m9 p 0) =m8 q (m9 p 0):=by ext;simp
       have Z:(b0 p 1 (m9 p 0)).1=0:=by change (b0 p 1 (tR (Sum.inr 0))).1=_;simp[b0]
       ext;simp only[E,mS,U,az,finCongr_apply,finCongr_symm_apply,nR,nW,Z,nZ]
     have hb:∀j:Fin q,(tQ r).symm (E (m9 p j.succ)) =(m9 p j).succ:=fun j=>by
       have U:(tQ (by omega:p+1+q=p+(q+1))).symm (m9 p j.succ) =m9 (p+1) j:=by ext;simp;omega
       ext;simp only[E,mS,U,aW,n8,finCongr_apply,finCongr_symm_apply,nR,pS,rE];omega
     have t:∀x,d⁻¹ (d x)=x:=d.symm_apply_apply
     have heq_a:(fun i=>v (e c (m8 (q+1) i))) =(fun i=>v (c (m8 q i).succ)):=by
       funext i;apply tU v;simp only[e,mS,ov,n5,az,n8,nC,ha];rfl
     have heq_0:v (e c (m9 p (d 0)))=v (c 0):=by apply tU v;simp only[e,mS,ov,n5,aW,t,nC,h0];rfl
     have heq_b:(fun j=>v (e c (m9 p (d j.succ)))) =(fun j=>v (c (m9 p j).succ)):=by
       funext j;apply tU v;simp only[e,mS,ov,n5,aW,t,nC,hb];rfl
     rw[heq_a,heq_0,heq_b];ring
  have D:∑ l:ma (Fin (p+(q+1))),a9 l*α g (fun i=>v (l (m8 (q+1) i))) *((q.factorial:ℂ)⁻¹ *
         ∑ d:ma (Fin (q+1)),a9 d*a5 (v (l (m9 p (d 0))))
             (fun h=>o h (fun j=>v (l (m9 p (d j.succ))))) g) =
     (q.factorial:ℂ)⁻¹ *∑ d:ma (Fin (q+1)),∑ l:ma (Fin (p+(q+1))),
           a9 l*a9 d*α g (fun i=>v (l (m8 (q+1) i))) *a5 (v (l (m9 p (d 0))))
               (fun h=>o h (fun j=>v (l (m9 p (d j.succ))))) g:=by
   rw[mE,md];refine u3 fun l _=> ?_
   simp only[md];refine u3 fun d _=>by ring
  rw[D];simp_rw[s,nF,np,nx,nb,nsmul_eq_mul]
  have w:(-1:ℂ)^p*(-1:ℂ)^p=1:=by rw[<-pow_add,<-two_mul,pow_mul];norm_num
  have Q:((q+1).factorial:ℂ)≠0:=mR.mpr (mP _);have H:(p.factorial:ℂ)≠0:=mR.mpr (mP _)
  have K:(q.factorial:ℂ)≠0:=mR.mpr (mP _);push_cast
  set S:=∑ c:ma (Fin (p+q+1)),a9 c*α g (fun i=>v (c (m8 q i).succ)) *
     a5 (v (c 0)) (fun h=>o h (fun j=>v (c (m9 p j).succ))) g
  have G:(-1:ℂ)^p*(((p.factorial:ℂ)*(q+1).factorial)⁻¹ *
     ((q.factorial:ℂ)⁻¹*((q+1).factorial*((-1:ℂ)^p*S)))) =
     ((-1:ℂ)^p*(-1:ℂ)^p)*(((p.factorial:ℂ)*q.factorial)⁻¹*S):=by
   field_simp[Q,H,K]
  rw[G,w,one_mul]
 rw[L,V,W]
private def b9{p:ℕ}(ω:b7 p):bV p:=open Classical in
 if hω : ∀v:Fin p->aa,Integrable (fun g=>ω g v) bJ then {
  toFun:=fun v=>∫ g:U4,ω g v ∂bJ
  map_update_add':=fun v i x y=>by simp_rw[(ω _).map_update_add];exact integral_add (hω _) (hω _)
  map_update_smul':=fun v i c x=>by simp_rw[(ω _).map_update_smul];exact integral_smul c _
  map_eq_zero_of_eq':=fun v i j heq d=>by simp_rw[(ω _).map_eq_zero_of_eq v heq d,integral_zero] }
 else 0
private lemma aZ {p:ℕ} {ω:b7 p} (d:∀v,Continuous (fun g=>ω g v))
  (v:Fin p->aa):b9 ω v=∫ g:U4,ω g v ∂bJ:=by
 have c:∀u,Integrable (fun g=>ω g u) bJ:=fun u=>(d u).integrable_of_hasCompactSupport (n3 _)
 rw[b9,dif_pos c];rfl
private lemma fi{p:ℕ}(α:bV p):b9 (aS α)=α:=by
 ext v;rw[aZ (ω:=aS α) (fun u=>show Continuous fun _:U4=>α u from tS)];simp[aS]
private lemma kw {p:ℕ} {ω₁ ω₂:b7 p}
  (c:∀v,Continuous (fun g=>ω₁ g v)) (d:∀v,Continuous (fun g=>ω₂ g v)) :
  b9 (ω₁-ω₂)=b9 ω₁-b9 ω₂:=by
 ext v;rw[aZ (ω:=ω₁-ω₂) (fun u=>(c u).sub (d u)),mG,aZ c,aZ d]
 exact integral_sub ((c v).integrable_of_hasCompactSupport (n3 _))
  ((d v).integrable_of_hasCompactSupport (n3 _))
private lemma dy{p:ℕ}{ω:b7 p}(c:aq ω) : b9 (bc ω)=dx (b9 ω):=by
 have e:∀v,Continuous (fun g=>bc ω g v):=fun v=>by
   have heq:(fun g=>bc ω g v)=fun g=>ez ω c g v+dx (ω g) v:=
     funext fun g=>by rw[cR c];rfl
   rw[heq];refine Continuous.add ?_ ?_
   · exact continuous_const.mul <| u2 _ fun d _=>continuous_const.mul (c.ls _ _)
   · cases p with
     | zero=>exact tS
     | succ p=>
       exact continuous_const.mul <| u2 _ fun d _=>continuous_const.mul (c.cont _)
 ext v;rw[aZ e]
 have heq:(fun g=>bc ω g v)=fun g=>ez ω c g v+dx (ω g) v:=
   funext fun g=>by rw[cR c];rfl
 have o:Continuous (fun g=>ez ω c g v):=continuous_const.mul <| u2 _ fun d _=>
     continuous_const.mul (c.ls _ _)
 have r:Continuous (fun g=>dx (ω g) v):=by
   cases p with
   | zero=>exact tS
   | succ p=>
     exact continuous_const.mul <| u2 _ fun d _=>continuous_const.mul (c.cont _)
 simp_rw[heq]
 rw[integral_add (o.integrable_of_hasCompactSupport (n3 _))
   (r.integrable_of_hasCompactSupport (n3 _))]
 have l:∫ g:U4,ez ω c g v ∂bJ=0:=by
   simp only[ez,mW,mV]
   rw[integral_const_mul,integral_finsetSum mI (f:=fun(d:ma (Fin (p+1))) (g:U4)=>
       a9 d*a5 (v (d 0)) (fun h=>ω h (fun i=>v (d i.succ))) g)
     (fun d _=>(continuous_const.mul (c.ls (fun i=>v (d i.succ))
       (v (d 0)))).integrable_of_hasCompactSupport (n3 _))]
   simp_rw[integral_const_mul,c.lI,mul_zero,Finset.sum_const_zero,mul_zero]
 rw[l,zero_add]
 cases p with
 | zero=>simp[dx]
 | succ p=>
   simp only[dx,mW,mV]
   rw[integral_const_mul,integral_finsetSum mI (f:=fun(d:ma (Fin (p+2))) (g:U4)=>
       a9 d*ω g (mZ (al (v (d 0)) (v (d 1))) (fun k=>v (d k.succ.succ))))
     (fun d _=>(continuous_const.mul (c.cont (mZ (al (v (d 0)) (v (d 1)))
       (fun k=>v (d k.succ.succ))))).integrable_of_hasCompactSupport
       (n3 _))]
   congr 1;refine u3 fun d _=> ?_
   rw[integral_const_mul,aZ c.cont]
private def T4:Set U4:={t:U4 | ∀i j:Fin 4,i≠j->t.1 i j=0}
private def ju:Set aa:={ξ:aa | ∀i j:Fin 4,i≠j->ξ.1 i j=0}
private lemma gK{ξ:aa}(e:ξ∈ju)(s:ℝ) : ax (s•ξ)∈T4:=by
 intro i j g;have c:(s•ξ).1=mr (fun a=>(s:ℂ)*ξ.1 a a):=by
  ext a b;by_cases d:a=b
  · subst d;simp[mD]
  · simp[d,e a b d]
 change (mB (s•ξ).1) i j=0;rw[c,r0,o7 _ g]
private def aU{p:ℕ}(α:bV p):Prop:=∀(v:Fin p->aa) (i:Fin p),v i∈ju->α v=0
private def aL{p:ℕ}(ω:b7 p):Prop:=∀g:U4,aU (ω g)
private def jv{p:ℕ}(α:bV p):Prop:=∀t∈T4,∀v:Fin p->aa,α (fun i=>bC t (v i))=α v
private def kx{p:ℕ}(ω:b7 p):Prop:=∀t∈T4,∀(g:U4) (v:Fin p->aa),ω (g*t) (fun i=>bC t⁻¹ (v i))=ω g v
private lemma i8{p:ℕ}{α:bV p}(h:aU α):aL (aS α):=fun _=>h
private lemma gj(f:b7 0):aL f:=fun _ _ i=>nq i
private lemma aU.add{p:ℕ}{α e:bV p}(c:aU α)(d:aU e) : aU (α+e):=fun v i g=>by simp[c v i g,d v i g]
private lemma aU.sub{p:ℕ}{α e:bV p}(c:aU α)(d:aU e) : aU (α-e):=fun v i g=>by simp[c v i g,d v i g]
private lemma aU.neg{p:ℕ}{α:bV p}(c:aU α) : aU (-α):=fun v i d=>by simp[c v i d]
private lemma aU.smul{p:ℕ}(c:ℂ){α:bV p}(d:aU α) : aU (c•α):=fun v i e=>by simp[d v i e]
private lemma aU.cast{p q:ℕ}(h:p=q){α:bV p}(c:aU α) : aU (ai h α):=fun v i d=>
 c (v∘tQ h) ((tQ h).symm i) (by simpa using d)
private lemma aU.m4 {p q:ℕ} {α:bV p} {e:bV q} (g:aU α) (h:aU e):aU (a4 α e):=by
 intro v l d;rw[b2]
 suffices hs:∑ c:ma (Fin (p+q)),a9 c*α (fun i=>v (c (m8 q i)))*e (fun j=>v (c (m9 p j)))=0 by
   rw[hs,mul_zero]
 refine mz fun c _=> ?_
 rcases finSumFinEquiv.surjective (c⁻¹ l) with⟨k | k,o⟩
 · have:α (fun i=>v (c (m8 q i)))=0:=g _ k (by change v (c (tR (Sum.inl k)))∈ju;simpa[o]using d)
   simp[this]
 · have:e (fun j=>v (c (m9 p j)))=0:=h _ k (by change v (c (tR (Sum.inr k)))∈ju;simpa[o]using d)
   simp[this]
private lemma aL.add{p:ℕ}{ω₁ ω₂:b7 p}(c:aL ω₁)(d:aL ω₂) : aL (ω₁+ω₂):=fun g=>(c g).add (d g)
private lemma aL.sub{p:ℕ}{ω₁ ω₂:b7 p}(c:aL ω₁)(d:aL ω₂) : aL (ω₁-ω₂):=fun g=>(c g).sub (d g)
private lemma aL.neg{p:ℕ}{ω:b7 p}(c:aL ω) : aL (-ω):=fun g=>(c g).neg
private lemma aL.smul{p:ℕ}(c:ℂ){ω:b7 p}(d:aL ω) : aL (c•ω):=fun g=>(d g).smul c
private lemma aL.cast{p q:ℕ}(h:p=q){ω:b7 p}(c:aL ω) : aL (ac h ω):=fun g=>(c g).cast h
private lemma aL.m4{p q:ℕ}{ω₁:b7 p}{ω₂:b7 q}(c:aL ω₁)(d:aL ω₂) :
 aL (d3 ω₁ ω₂):=fun g=>(c g).m4 (d g)
private lemma aL.sum {c:Type*} {p:ℕ} (s:Finset c) {ω:c->b7 p}
  (h:∀i∈s,aL (ω i)):aL (fun g=>∑i∈s,ω i g):=fun g v k d=>by
 rw[a0];exact mz fun i e=>h i e g v k d
private lemma aL.lg {p:ℕ} {ω:b7 p} (c:∀v,Continuous (fun g=>ω g v))
  (hh:aL ω):aU (b9 ω):=fun v i d=>by
 rw[aZ c];simp[hh _ v i d]
private lemma ky{t:U4}(d:t∈T4):t⁻¹∈T4:=fun i j c=>by
 change (starRingEnd ℂ) (t.1 j i)=0;rw[d j i c.symm,map_zero]
private lemma kx.lg {p:ℕ} {ω:b7 p} (d:∀v,Continuous (fun g=>ω g v)) (e:kx ω):jv (b9 ω):=by
 intro t c v;rw[aZ d,aZ d, <-d4 (d _) t⁻¹];refine integral_congr_ae (mh fun g=> ?_)
 have h:=e t⁻¹ (ky c) g v;simpa[inv_inv]using h
private def J:Fin 6->Fin 4 × Fin 4:=![(1,0),(2,0),(3,0),(2,1),(3,1),(3,2)]
private lemma cv(r:Fin 6):(J r).1≠(J r).2:=by fin_cases r<;>simp[J]
private def af(r:Fin 6):aa:=⟨mA (J r).1 (J r).2 1 - mA (J r).2 (J r).1 1,by
 change (mA (J r).1 (J r).2 (1:ℂ) - mA (J r).2 (J r).1 1)ᴴ+_=0;ext i j;simp[mF]⟩
private def aN(r:Fin 6):aa:=⟨mA (J r).1 (J r).2 I +mA (J r).2 (J r).1 I,by
 change (mA (J r).1 (J r).2 I +mA (J r).2 (J r).1 I)ᴴ+_=0
 ext i j;simp only[conjTranspose_add,mJ,mx,mF];fin_cases r<;>fin_cases i<;>fin_cases j<;>simp[J]⟩
private def bi(k:Fin 12):aa:=if k.1 % 2=0 then af ⟨k.1/2,by omega⟩ else aN ⟨k.1/2,by omega⟩
private lemma k9 (r:Fin 6) (ξ:aa) (c:∀x y:Fin 4,¬(x=(J r).1∧y=(J r).2)->
     ¬(x=(J r).2∧y=(J r).1)->ξ.1 x y=0) :
   ξ=(ξ.1 (J r).1 (J r).2).re•af r +(ξ.1 (J r).1 (J r).2).im•aN r:=by
 have e:=cv r;apply ni;ext x y
 change ξ.1 x y=((ξ.1 _ _).re:ℂ)*(af r).1 x y+((ξ.1 _ _).im:ℂ)*(aN r).1 x y
 by_cases s:x=(J r).1∧y=(J r).2
 · rcases s with⟨rfl,rfl⟩;have g:¬((J r).2=(J r).1∧(J r).1=(J r).2):=fun h=>e h.2
   simp only[af,aN,mC,mJ,mF,and_self,↓reduceIte,g];simp[qm]
 · by_cases g:x=(J r).2∧y=(J r).1
   · rcases g with⟨rfl,rfl⟩;have d:¬((J r).1=(J r).2∧(J r).2=(J r).1):=fun h=>e h.1
     have l:ξ.1 (J r).2 (J r).1 = -star (ξ.1 (J r).1 (J r).2):=by
      have :=tV (tV ξ.2 (J r).2) (J r).1;simpa[mx,add_eq_zero_iff_eq_neg']using this
     simp only[af,aN,mC,mJ,mF,d,↓reduceIte,and_self,l];apply qo<;>simp
   · have d:¬((J r).1=x∧(J r).2=y):=fun h=>s ⟨h.1.symm,h.2.symm⟩
     have o:¬((J r).2=x∧(J r).1=y):=fun h=>g ⟨h.1.symm,h.2.symm⟩;rw[c x y s g];simp[af,aN,d,o]
private lemma jw{r s:Fin 6}(l:r≠s) : ∃u:Fin 6,u≠r∧u≠s∧∀(ξ o:aa),(∀x y,¬(x=(J r).1∧y=(J r).2)->
      ¬(x=(J r).2∧y=(J r).1)->ξ.1 x y=0)->
    (∀x y,¬(x=(J s).1∧y=(J s).2)->¬(x=(J s).2∧y=(J s).1)->o.1 x y=0)->
    ∀x y,¬(x=(J u).1∧y=(J u).2)->¬(x=(J u).2∧y=(J u).1)->(al ξ o).1 x y=0:=by
 have G:∃u:Fin 6,u≠r∧u≠s∧∀(x y z:Fin 4),((x=(J r).1∧z=(J r).2)∨(x=(J r).2∧z=(J r).1))->
    ((z=(J s).1∧y=(J s).2)∨(z=(J s).2∧y=(J s).1))->
    (x=(J u).1∧y=(J u).2)∨(x=(J u).2∧y=(J u).1):=by
  let w:Fin 6->Fin 6->Fin 6:=![![0,3,4,1,2,1],![3,0,5,0,0,2],![4,5,0,0,0,1],
      ![1,0,0,0,5,4],![2,0,0,5,0,3],![1,2,1,4,3,0]]
  refine⟨w r s,?_,?_,?_⟩
  · fin_cases r<;>fin_cases s<;>first | exact absurd rfl l | (intro e;cases e)
  · fin_cases r<;>fin_cases s<;>first | exact absurd rfl l | (intro e;cases e)
  · intro x y z Q S;fin_cases r<;>fin_cases s
    all_goals first
      | exact absurd rfl l
      | (dsimp only[w,J,oT,oW,
           rI]at Q S ⊢
         rcases Q with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>
          rcases S with⟨h,rfl⟩ | ⟨h,rfl⟩<;>
          first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | cases h)
 rcases G with⟨u,H,K,g⟩;refine⟨u,H,K,fun ξ o A B x y D E=> ?_⟩
 change (ξ.1*o.1-o.1*ξ.1) x y=0;simp only[mC,mc];have L:∑ z:Fin 4,ξ.1 x z*o.1 z y=0:=mz fun z _=>by
  by_cases c:(x=(J r).1∧z=(J r).2)∨(x=(J r).2∧z=(J r).1)
  · by_cases d:(z=(J s).1∧y=(J s).2)∨(z=(J s).2∧y=(J s).1)
    · exact(g x y z c d).elim (fun h=>absurd h D) (fun h=>absurd h E)
    · rw[B z y (not_or.mp d).1 (not_or.mp d).2,mul_zero]
  · rw[A x z (not_or.mp c).1 (not_or.mp c).2,zero_mul]
 have N:∑ z:Fin 4,o.1 x z*ξ.1 z y=0:=mz fun z _=>by
  by_cases d:(x=(J s).1∧z=(J s).2)∨(x=(J s).2∧z=(J s).1)
  · by_cases c:(z=(J r).1∧y=(J r).2)∨(z=(J r).2∧y=(J r).1)
    · have P:(y=(J r).1∧z=(J r).2)∨(y=(J r).2∧z=(J r).1):=
        c.elim (fun h=>Or.inr ⟨h.2,h.1⟩) (fun h=>Or.inl ⟨h.2,h.1⟩)
      have t:(z=(J s).1∧x=(J s).2)∨(z=(J s).2∧x=(J s).1):=
        d.elim (fun h=>Or.inr ⟨h.2,h.1⟩) (fun h=>Or.inl ⟨h.2,h.1⟩)
      exact(g y x z P t).elim (fun h=>absurd ⟨h.2,h.1⟩ E) (fun h=>absurd ⟨h.2,h.1⟩ D)
    · rw[A z y (not_or.mp c).1 (not_or.mp c).2,mul_zero]
  · rw[B x z (not_or.mp d).1 (not_or.mp d).2,zero_mul]
 rw[L,N,sub_zero]
private lemma g7(i j:Fin 12)(_:i≠j) : al (bi i) (bi j)∈ju ∨∃(u:Fin 6) (a b:ℝ),u.1≠i.1/2∧u.1≠j.1/2 ∧
     al (bi i) (bi j)=a•af u+b•aN u:=by
 have c:∀(k:Fin 12) (x y:Fin 4),¬(x=(J ⟨k.1/2,by omega⟩).1∧y=(J ⟨k.1/2,by omega⟩).2)->
    ¬(x=(J ⟨k.1/2,by omega⟩).2∧y=(J ⟨k.1/2,by omega⟩).1)->
    (bi k).1 x y=0:=fun k x y t w=>by
   have A:¬((J ⟨k.1/2,by omega⟩).1=x∧(J ⟨k.1/2,by omega⟩).2=y):=fun h=>t ⟨h.1.symm,h.2.symm⟩;have
     B:¬((J ⟨k.1/2,by omega⟩).2=x∧(J ⟨k.1/2,by omega⟩).1=y):=fun h=>w ⟨h.1.symm,h.2.symm⟩;simp
     only[bi];split_ifs<;>simp[af,aN,A,B]
 by_cases d:i.1/2=j.1/2
 · left;intro x y o;have N:(⟨j.1/2,by omega⟩:Fin 6)=⟨i.1/2,by omega⟩:=nm d.symm
   set r:Fin 6:=⟨i.1/2,by omega⟩;have _:=cv r;change ((bi i).1*(bi j).1-(bi j).1*(bi i).1) x y=0
   simp only[mC,mc]
   have g:∀(ξ L:aa),(∀a b,¬(a=(J r).1∧b=(J r).2)->¬(a=(J r).2∧b=(J r).1)->ξ.1 a b=0)->
     (∀a b,¬(a=(J r).1∧b=(J r).2)->¬(a=(J r).2∧b=(J r).1)->L.1 a b=0)->
     ∑ z:Fin 4,ξ.1 x z*L.1 z y=0:=fun ξ L D E=>
    mz fun z _=>by
     by_cases t:(x=(J r).1∧z=(J r).2) ∨(x=(J r).2∧z=(J r).1)
     · have w:¬(z=(J r).1∧y=(J r).2) ∧¬(z=(J r).2∧y=(J r).1):=by
        rcases t with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact⟨fun e=>cv r e.1.symm,fun e=>o e.2.symm⟩
        · exact⟨fun e=>o e.2.symm,fun e=>cv r e.1⟩
       rw[E z y w.1 w.2,mul_zero]
     · rw[D x z (not_or.mp t).1 (not_or.mp t).2,zero_mul]
   have s:∀a b,¬(a=(J r).1∧b=(J r).2)->¬(a=(J r).2∧b=(J r).1)->(bi j).1 a b=0:=by
    simpa only[N]using c j
   rw[g _ _ (c i) s,g _ _ s (c i),sub_zero]
 · right
   have G:(⟨i.1/2,by omega⟩:Fin 6)≠⟨j.1/2,by omega⟩:=fun e=>d (tU ot e);rcases jw G with⟨u,H,K,l⟩
   exact⟨u,_,_,fun e=>H (nm e),fun e=>K (nm e),k9 u _ (l _ _ (c i) (c j))⟩
private lemma gR{z:b7 11}(s:aq z)(U:aL z) : b9 (bc z) bi=0:=by
 rw[dy s];have D:aU (b9 z):=U.lg s.cont;set α:bV 11:=b9 z;simp only[dx,mW,mV]
 suffices hs:∑ c:ma (Fin 12),a9 c*α (mZ (al (bi (c 0)) (bi (c 1)))
     (fun k:Fin 10=>bi (c k.succ.succ)))=0 by
   rw[hs,mul_zero]
 refine mz fun c _=> ?_
 have E:c 0≠c 1:=fun h=>(by norm_num:(0:Fin 12)≠1) (c.injective h)
 rcases g7 (c 0) (c 1) E with ht | ⟨u,a,b,t,w,G⟩
 · rw[D _ 0 ht,mul_zero]
 ·
   let A:Fin 12:=⟨2*u.1,by omega⟩;let B:Fin 12:=⟨2*u.1+1,by omega⟩
   have e:∃Q:Fin 10,c Q.succ.succ=A:=by
    let m:=c⁻¹ A
    have V:m≠0:=fun h=>t (by
     have:c 0=A:=by rw[<-h];exact c.apply_symm_apply _
     rw[this];change u.1=(2*u.1)/2;omega)
    have W:m≠1:=fun h=>w (by
     have:c 1=A:=by rw[<-h];exact c.apply_symm_apply _
     rw[this];change u.1=(2*u.1)/2;omega)
    refine⟨⟨m.1-2,by omega⟩,?_⟩
    have:(⟨m.1-2,by omega⟩:Fin 10).succ.succ=m:=by ext;simp;omega
    rw[this];exact c.apply_symm_apply _
   have g:∃S:Fin 10,c S.succ.succ=B:=by
    let m:=c⁻¹ B
    have V:m≠0:=fun h=>t (by
     have:c 0=B:=by rw[<-h];exact c.apply_symm_apply _
     rw[this];change u.1=(2*u.1+1)/2;omega)
    have W:m≠1:=fun h=>w (by
     have:c 1=B:=by rw[<-h];exact c.apply_symm_apply _
     rw[this];change u.1=(2*u.1+1)/2;omega)
    refine⟨⟨m.1-2,by omega⟩,?_⟩
    have:(⟨m.1-2,by omega⟩:Fin 10).succ.succ=m:=by ext;simp;omega
    rw[this];exact c.apply_symm_apply _
   rcases e with⟨Q,H⟩;rcases g with⟨S,K⟩;let d:Fin 10->aa:=fun k=>bi (c k.succ.succ)
   have l:=α.map_update_add (mZ (a•af u) d) 0 (a•af u) (b•aN u);simp only[bb]at l
   have o:=α.map_update_smul (mZ (af u) d) 0 a (af u)
   have r:=α.map_update_smul (mZ (aN u) d) 0 b (aN u);simp only[bb]at o r
   have L:α (mZ (af u) d)=0:=α.map_eq_zero_of_eq _ (by
     simp only[oN,nX,d,H,bi,A];have N:(2*u.1) % 2=0:=by omega
     have y:(⟨(2*u.1)/2,by omega⟩:Fin 6)=u:=by ext;simp
     simp[N]) (oi Q).symm
   have P:α (mZ (aN u) d)=0:=α.map_eq_zero_of_eq _ (by
     simp only[oN,nX,d,K,bi,B];have T:(2*u.1+1) % 2≠0:=by omega
     have y:(⟨(2*u.1+1)/2,by omega⟩:Fin 6)=u:=by ext;simp;omega
     simp[y]) (oi S).symm
   rw[G,l,o,r,L,P,smul_zero,smul_zero,add_zero,mul_zero]
private def ed(r:Fin 6):aa →ₗ[ℝ] ℝ where
 toFun ξ:=(ξ.1 (J r).1 (J r).2).re
 map_add' a b:=by simp
 map_smul' c a:=by simp[mD]
private def ee(r:Fin 6):aa →ₗ[ℝ] ℝ where
 toFun ξ:=(ξ.1 (J r).1 (J r).2).im
 map_add' a b:=by simp
 map_smul' c a:=by simp[mD]
private def bO(r:Fin 6):bV 2 where
 toFun v:=((ed r (v 0)*ee r (v 1)-ed r (v 1)*ee r (v 0):ℝ):ℂ)
 map_update_add' v idx x y:=by fin_cases idx<;>simp[map_add]<;>ring
 map_update_smul' v idx c x:=by fin_cases idx<;>simp[map_smul,mD]<;>ring
 map_eq_zero_of_eq' v i j heq hij:=by fin_cases i<;>fin_cases j<;>simp_all
private lemma bp(r:Fin 6):aU (bO r):=by
 intro v i c;have d:ed r (v i)=0:=by change ((v i).1 _ _).re=0;rw[c _ _ (cv r)];simp
 have e:ee r (v i)=0:=by change ((v i).1 _ _).im=0;rw[c _ _ (cv r)];simp
 fin_cases i
 · simp[bO,show ed r (v 0)=0 from d,show ee r (v 0)=0 from e]
 · simp[bO,show ed r (v 1)=0 from d,show ee r (v 1)=0 from e]
private def fv(ξ:aa):aa:=⟨mr (fun a=>ξ.1 a a),by
 ext i j;by_cases c:i=j
 · subst c;simpa[mr,mx]using tV (tV ξ.2 i) i
 · simp[mr,c,Ne.symm c]⟩
private lemma fw(ξ:aa):fv ξ∈ju:=fun _ _ c=>o7 _ c
private lemma gk(ξ:aa) : ξ=fv ξ+∑ r:Fin 6,(ed r ξ•af r+ee r ξ•aN r):=by
 apply ni;ext i j;have d:∀a b:Fin 4,ξ.1 b a = -star (ξ.1 a b):=fun a b=>by
   have :=tV (tV ξ.2 b) a;simpa[mx,add_eq_zero_iff_eq_neg']using this
 change ξ.1 i j=(fv ξ).1 i j+(∑ r:Fin 6,(ed r ξ•af r+ee r ξ•aN r)).1 i j
 rw[AddSubmonoidClass.coe_finsetSum,oI,pz]
 have e:∀a b:Fin 4,ξ.1 a b = -((ξ.1 b a).re:ℂ)+((ξ.1 b a).im:ℂ)*I:=
   fun a b=>by rw[d b a];apply qo<;>simp
 have g:∀a b:Fin 4,ξ.1 a b=((ξ.1 a b).re:ℂ)+((ξ.1 a b).im:ℂ)*I:=fun a b=>(qm _).symm;by_cases c:i=j
 · subst c;fin_cases i<;>simp[fv,ed,ee,af,aN,J]
 · rw[show(fv ξ).1 i j=0 from o7 _ c,zero_add];by_cases h:i< j
   · rw[e i j];fin_cases i<;>fin_cases j
     all_goals first | (simp only[tK]at h;omega) | exact absurd rfl c |
      simp[ed,ee,af,aN,J,mD]
   · rw[g i j];fin_cases i<;>fin_cases j
     all_goals first | (simp only[tK]at h;omega) | exact absurd rfl c |
      simp[ed,ee,af,aN,J,mD]
private def fJ(a:Fin 4):bV 1 where
 toFun v:=(I/2)*(v 0).1 a a
 map_update_add' v idx x y:=by fin_cases idx;simp[mul_add]
 map_update_smul' v idx c x:=by fin_cases idx;simp[mD];ring
 map_eq_zero_of_eq' _ i j _ hij:=absurd (Subsingleton.elim i j) hij
private def bQ(a:Fin 4):bV 2:=dx (fJ a)
private lemma kG(a:Fin 4):dx (bQ a)=0:=kn (fJ a)
private lemma d6(r:Fin 6)(v:Fin 2->aa) : (bO r) v =(((v 0).1 (J r).1 (J r).2).re:ℂ) *
   (((v 1).1 (J r).1 (J r).2).im:ℂ) -
  (((v 1).1 (J r).1 (J r).2).re:ℂ) *(((v 0).1 (J r).1 (J r).2).im:ℂ):=by
 dsimp only[bO,mW,mV,ed,ee,sK,AddHom.coe_mk];push_cast;rfl
private lemma fx : bQ 0 = -(bO 0+bO 1+bO 2) ∧bQ 1=bO 0-bO 3-bO 4 ∧bQ 2=bO 1+bO 3-bO 5 ∧
   bQ 3=bO 2+bO 4+bO 5:=by
 have e:∀a:Fin 4,∀v:Fin 2->aa,bQ a v = -(I/2)*((v 0).1*(v 1).1-(v 1).1*(v 0).1) a a:=fun a v=>by
   rw[bQ,dI];simp[fJ,al]
 have g:∀(ξ:aa) (p q:Fin 4),ξ.1 q p = -starRingEnd ℂ (ξ.1 p q):=fun ξ p q=>by
   have :=tV (tV ξ.2 q) p;simpa[mx,add_eq_zero_iff_eq_neg']using this
 have d:∀(v:Fin 2->aa) (p q:Fin 4), -(I/2)*((v 0).1 p q*(v 1).1 q p-(v 1).1 p q*(v 0).1 q p) =
    (((v 0).1 p q).re*((v 1).1 p q).im-((v 1).1 p q).re*((v 0).1 p q).im:ℝ):=by
   intro v p q;rw[g (v 1) p q,g (v 0) p q];apply qo<;>simp[qU,Complex.mul_im]<;>ring
 have c:∀(v:Fin 2->aa) (p q:Fin 4), -(I/2)*((v 0).1 q p*(v 1).1 p q-(v 1).1 q p*(v 0).1 p q) =
    -((((v 0).1 p q).re*((v 1).1 p q).im-((v 1).1 p q).re*((v 0).1 p q).im:ℝ):ℂ):=by
   intro v p q;rw[<-d v p q];ring
 refine⟨?_,?_,?_,?_⟩
 · ext v;rw[e];simp only[mC,mc,pp]
   rw[show -(I/2)*_ = -(I/2)*((v 0).1 0 1*(v 1).1 1 0-(v 1).1 0 1*(v 0).1 1 0) +
    -(I/2)*((v 0).1 0 2*(v 1).1 2 0-(v 1).1 0 2*(v 0).1 2 0) +
    -(I/2)*((v 0).1 0 3*(v 1).1 3 0-(v 1).1 0 3*(v 0).1 3 0) by ring,
    c v 1 0,c v 2 0,c v 3 0]
   rw[nY,ms,ms,d6,d6,d6];dsimp[J];push_cast;ring
 · ext v;rw[e];simp only[mC,mc,pp]
   rw[show -(I/2)*_ = -(I/2)*((v 0).1 1 0*(v 1).1 0 1-(v 1).1 1 0*(v 0).1 0 1) +
    -(I/2)*((v 0).1 1 2*(v 1).1 2 1-(v 1).1 1 2*(v 0).1 2 1) +
    -(I/2)*((v 0).1 1 3*(v 1).1 3 1-(v 1).1 1 3*(v 0).1 3 1) by ring,
    d v 1 0,c v 2 1,c v 3 1]
   rw[mG,mG,d6,d6,d6];dsimp[J];push_cast;ring
 · ext v;rw[e];simp only[mC,mc,pp]
   rw[show -(I/2)*_ = -(I/2)*((v 0).1 2 0*(v 1).1 0 2-(v 1).1 2 0*(v 0).1 0 2) +
    -(I/2)*((v 0).1 2 1*(v 1).1 1 2-(v 1).1 2 1*(v 0).1 1 2) +
    -(I/2)*((v 0).1 2 3*(v 1).1 3 2-(v 1).1 2 3*(v 0).1 3 2) by ring,
    d v 2 0,d v 2 1,c v 3 2]
   rw[mG,ms,d6,d6,d6];dsimp[J];push_cast;ring
 · ext v;rw[e];simp only[mC,mc,pp]
   rw[show -(I/2)*_ = -(I/2)*((v 0).1 3 0*(v 1).1 0 3-(v 1).1 3 0*(v 0).1 0 3) +
    -(I/2)*((v 0).1 3 1*(v 1).1 1 3-(v 1).1 3 1*(v 0).1 1 3) +
    -(I/2)*((v 0).1 3 2*(v 1).1 2 3-(v 1).1 3 2*(v 0).1 2 3) by ring,
    d v 3 0,d v 3 1,d v 3 2]
   rw[ms,ms,d6,d6,d6];dsimp[J];push_cast;ring
private lemma iS(a:Fin 4):aU (bQ a):=by
 rcases fx with⟨c,d,e,g⟩;fin_cases a
 · change aU (bQ 0);rw[c];exact(((bp 0).add (bp 1)).add (bp 2)).neg
 · change aU (bQ 1);rw[d];exact((bp 0).sub (bp 3)).sub (bp 4)
 · change aU (bQ 2);rw[e];exact((bp 1).add (bp 3)).sub (bp 5)
 · change aU (bQ 3);rw[g];exact((bp 2).add (bp 4)).add (bp 5)
private def dT(l:Fin 4->ℝ):U4:=⟨mr (fun a=>mQ (I*(l a:ℂ))),by
 have d:mr (fun a=>mQ (I*(l a:ℂ))) *(mr (fun a=>mQ (I*(l a:ℂ))))ᴴ=1:=by
  ext a b;simp only[mc,mx,oq,n7];by_cases c:a=b
  · subst c;rw[mw a]
    · simp[<-qA,<-qL]
    · intro x _ hxa;simp[hxa.symm]
    · intro h;exact absurd (mj a) h
  · rw[if_neg c];refine mz fun x _=> ?_
    by_cases e:a=x
    · subst e;have g:b≠a:=Ne.symm c;simp[g]
    · simp[e]
 exact og.mpr d⟩
private lemma kz(d:Fin 4->ℝ):dT d∈T4:=fun _ _ c=>o7 _ c
private lemma g8(c:Fin 4->ℝ)(r:Fin 6) :
   let φ:=c (J r).1-c (J r).2
   bC (dT c) (af r)=mi φ•af r+mn φ•aN r ∧
   bC (dT c) (aN r)=(-mn φ)•af r+mi φ•aN r:=by
 intro φ
 have d:∀a b:Fin 4,mQ (I*(c a:ℂ))*star (mQ (I*(c b:ℂ))) =
     (mi (c a-c b):ℂ)+(mn (c a-c b):ℂ)*I:=fun a b=>by
   rw[nE,<-qA]
   have e:I*(c a:ℂ)+(starRingEnd ℂ) (I*(c b:ℂ)) =((c a-c b:ℝ):ℂ)*I:=by push_cast;simp;ring
   rw[<-qL,e,qp,<-od,<-oc]
 have g:=cv r
 have l:∀(A:Matrix (Fin 4) (Fin 4) ℂ) (x y:Fin 4),((dT c).1*A*(dT c).1ᴴ) x y =
       (mQ (I*(c x:ℂ))*star (mQ (I*(c y:ℂ)))) *A x y:=fun A x y=>by
   simp only[dT,rD,mc,oq,Pi.star_apply]
   rw[mw y (fun b _ B=>by simp[B]) (fun h=>absurd (mj y) h),
     mw x (fun a _ D=>by simp[D.symm]) (fun h=>absurd (mj x) h)]
   simp only[↓reduceIte];ring
 have o:mQ (I*(c (J r).2:ℂ)) *star (mQ (I*(c (J r).1:ℂ))) =(mi φ:ℂ)-(mn φ:ℂ)*I:=by
   rw[d,show c (J r).2-c (J r).1 = -φ by dsimp[φ];ring,tD,tC];push_cast;ring
 have s:¬((J r).2=(J r).1∧(J r).1=(J r).2):=fun h=>g h.2
 have t:¬((J r).1=(J r).2∧(J r).2=(J r).1):=fun h=>g h.1;constructor<;>apply ni<;>ext x y
 · change ((dT c).1*(af r).1*(dT c).1ᴴ) x y =(mi φ:ℂ)*(af r).1 x y+(mn φ:ℂ)*(aN r).1 x y;rw[l]
   by_cases w:(J r).1=x∧(J r).2=y
   · rcases w with⟨rfl,rfl⟩;simp only[af,aN,mC,mJ,mF,and_self,s,↓reduceIte];rw[d];dsimp only[φ];ring
   · by_cases z:(J r).2=x∧(J r).1=y
     · rcases z with⟨rfl,rfl⟩;simp only[af,aN,mC,mJ,mF,and_self,t,↓reduceIte];rw[o];ring
     · simp only[af,aN,mC,mJ,mF,w,z,↓reduceIte];ring
 · change ((dT c).1*(aN r).1*(dT c).1ᴴ) x y =((-mn φ:ℝ):ℂ)*(af r).1 x y+(mi φ:ℂ)*(aN r).1 x y;rw[l]
   by_cases w:(J r).1=x∧(J r).2=y
   · rcases w with⟨rfl,rfl⟩;simp only[af,aN,mC,mJ,
       mF,and_self,s,↓reduceIte];rw[d];simp only[φ,p6];linear_combination (mn (c (J r).1-c (J
         r).2):ℂ)*sg
   · by_cases z:(J r).2=x∧(J r).1=y
     · rcases z with⟨rfl,rfl⟩;simp only[af,aN,mC,mJ,
        mF,and_self,t,↓reduceIte];rw[o];simp only[p6];linear_combination -(mn φ:ℂ)*sg
     · simp only[af,aN,mC,mJ,mF,w,z,↓reduceIte];ring
private lemma eU{α:bV 2}(hh:aU α)(ht:jv α)(hm:dx α=0) : α=(α ![af 0,aN 0])•(-bQ 0) +
      (α ![af 3,aN 3])•(-bQ 0-bQ 1) +
      (α ![af 5,aN 5])•bQ 3:=by
 have bu:∀x y z:aa,ml (![y,z]:Fin 2->aa) 0 x=![x,z]:=fun x y z=>by ext i;fin_cases i<;>rfl
 have c1:∀x y z:aa,ml (![x,y]:Fin 2->aa) 1 z=![x,z]:=fun x y z=>by ext i;fin_cases i<;>rfl
 have N:∀Y U b,α ![Y+U,b]=α ![Y,b]+α ![U,b]:=fun Y U b=>by
  have h:=α.map_update_add ![U,b] 0 Y U;rwa[bu,bu,bu]at h
 have P:∀a Z V,α ![a,Z+V]=α ![a,Z]+α ![a,V]:=fun a Z V=>by
  have h:=α.map_update_add ![a,V] 1 Z V;rwa[c1,c1,c1]at h
 have a1:∀(c:ℝ) a b,α ![c•a,b]=(c:ℂ)*α ![a,b]:=fun c a b=>by
  have h:=α.map_update_smul ![a,b] 0 c a;rw[bu,bu,mD]at h;exact h
 have ar:∀(c:ℝ) a b,α ![a,c•b]=(c:ℂ)*α ![a,b]:=fun c a b=>by
  have h:=α.map_update_smul ![a,b] 1 c b;rw[c1,c1,mD]at h;exact h
 have ck:∀r s:Fin 6,r≠s->α ![af r,af s]=0∧α ![af r,aN s]=0 ∧α ![aN r,af s]=0∧α ![aN r,aN s]=0:=by
  intro r s ho;let L:Fin 4->ℝ:=![0,1/10,3/10,7/10];let D:=L (J r).1-L (J r).2
  let A:=L (J s).1-L (J s).2;rcases g8 L r with⟨hp,hq⟩;rcases g8 L s with⟨hu,hw⟩
  have a2:∀u w:aa,α ![bC (dT L) u,bC (dT L) w]=α ![u,w]:=fun u w=>by
    simpa[show(fun i:Fin 2=>bC (dT L) (![u,w] i)) =
      ![bC (dT L) u,bC (dT L) w] from by ext i;fin_cases i<;>rfl]using
      ht (dT L) (kz L) ![u,w]
  set a:=α ![af r,af s];set b:=α ![af r,aN s];set c:=α ![aN r,af s];set d:=α ![aN r,aN s]
  have e1:=a2 (af r) (af s);have e2:=a2 (af r) (aN s);have e3:=a2 (aN r) (af s)
  have e4:=a2 (aN r) (aN s);simp only[hp,hq,hu,hw,N,P,a1,ar,p6]at e1 e2 e3 e4
  have ab:∀(g l:ℝ),(g=1∨g = -1)->(l=1∨l = -1)->mQ (((g*D+l*A:ℝ):ℂ)*I)≠1:=by
    intro g l h1 h2 heq;rw[sd]at heq;rcases heq with⟨n,hn⟩;have W:g*D+l*A=(n:ℝ)*(2*mm):=by
      have :=tU (fun z=>(z*(-I)).re) hn;simpa[mul_assoc]using this
    have ea:0 < |g*D+l*A| ∧ |g*D+l*A| < 4:=by
      have ft:∀t:Fin 6,L (J t).1-L (J t).2 =(![1/10,3/10,7/10,2/10,6/10,4/10]:Fin 6->ℝ) t:=fun t=>by
        fin_cases t<;>{ dsimp[L,J];norm_num }
      have eb:∀t:Fin 6,0< L (J t).1-L (J t).2 ∧L (J t).1-L (J t).2≤7/10:=fun t=>by
        rw[ft t];fin_cases t<;>norm_num
      have g4:∀Q S:Fin 6,Q≠S->L (J Q).1-L (J Q).2≠L (J S).1-L (J S).2:=fun Q S c2=>by
          rw[ft Q,ft S];fin_cases Q<;>fin_cases S<;>first | exact absurd rfl c2 | norm_num
      have T:g*D+l*A≠0 ∧ |g*D+l*A| ≤ 14/10:=by
        have pr:=eb r;have ps:=eb s;have c2:=g4 r s ho;dsimp only[D,A]
        rcases h1 with rfl|rfl<;>rcases h2 with rfl|rfl<;>
          refine⟨fun h=> ?_,by rw[abs_le];constructor<;>linarith⟩<;>
          first | linarith | exact c2 (by linarith)
      exact⟨abs_pos.mpr T.1,lt_of_le_of_lt T.2 (by norm_num)⟩
    have go:(2:ℝ)≤mm:=s7;by_cases gt:n=0
    · subst gt;simp at W;linarith[ea.1,abs_eq_zero.mpr W]
    · have nj:(1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast sa gt
      have : |g*D+l*A| ≥ 2*mm:=by rw[W,abs_mul,abs_of_pos (by linarith:(0:ℝ)<2*mm)];nlinarith
      linarith[ea.2]
  have a3:∀(g l:ℂ) (H K:ℝ),g=(H:ℂ)*I->l=(K:ℂ)*I->(H=1∨H = -1)->(K=1∨K = -1)->a+l*b+g*c+g*l*d=0:=by
    intro g l H K d1 h7 h1 h2;have ec:g*g = -1:=by rw[d1];rcases h1 with rfl|rfl<;>simp
    have es:l*l = -1:=by rw[h7];rcases h2 with rfl|rfl<;>simp
    have g5:(mQ (((-H*D + -K*A:ℝ):ℂ)*I)-1) *(a+l*b+g*c+g*l*d)=0:=by
      have hx:mQ (((-H*D + -K*A:ℝ):ℂ)*I) =((mi D:ℂ)-g*(mn D:ℂ)) *((mi A:ℂ)-l*(mn A:ℂ)):=by
        push_cast;rw[add_mul,qL];congr 1
        · rw[qp,<-od,<-oc,d1];rcases h1 with rfl|rfl<;>simp<;>ring
        · rw[qp,<-od,<-oc,h7];rcases h2 with rfl|rfl<;>simp<;>ring
      rw[hx]
      have ev:((mi D:ℂ)-g*(mn D:ℂ)) *((mi A:ℂ)-l*(mn A:ℂ)) *(a+l*b+g*c+g*l*d) -
          (a+l*b+g*c+g*l*d)=0:=by
        have hy:g*g+1=0:=by rw[ec];ring
        have hz:l*l+1=0:=by rw[es];ring
        have f1:((mi D:ℂ)-g*(mn D:ℂ)) *((mi A:ℂ)-l*(mn A:ℂ)) *(a+l*b+g*c+g*l*d) -
           (a+l*b+g*c+g*l*d) =
           ((mi D:ℂ)*((mi A:ℂ)*a+(mn A:ℂ)*b) +(mn D:ℂ)*((mi A:ℂ)*c+(mn A:ℂ)*d)-a) +
           l*((mi D:ℂ)*(-(mn A:ℂ)*a+(mi A:ℂ)*b) +(mn D:ℂ)*(-(mn A:ℂ)*c+(mi A:ℂ)*d)-b) +
           g*(-(mn D:ℂ)*((mi A:ℂ)*a+(mn A:ℂ)*b) +(mi D:ℂ)*((mi A:ℂ)*c+(mn A:ℂ)*d)-c) +
           g*l*(-(mn D:ℂ)*(-(mn A:ℂ)*a+(mi A:ℂ)*b) +(mi D:ℂ)*(-(mn A:ℂ)*c+(mi A:ℂ)*d)-d):=by
          linear_combination (-(mi D:ℂ)*(mn A:ℂ)*(b+g*d) +(mn D:ℂ)*(mn A:ℂ)*(g*b+g*g*d))*hz +
           (-(mn D:ℂ)*(mi A:ℂ)*(c+l*d) +(mn D:ℂ)*(mn A:ℂ)*(l*c-d))*hy
        rw[f1];have i1:(mi D:ℂ)*((mi A:ℂ)*a+(mn A:ℂ)*b)+(mn D:ℂ)*((mi A:ℂ)*c+(mn A:ℂ)*d)-a=0:=
          sub_eq_zero.mpr (by dsimp[a,b,c,d,D,A];linear_combination e1);have i2:(mi D:ℂ)*(-(mn
          A:ℂ)*a+(mi A:ℂ)*b)+(mn D:ℂ)*(-(mn A:ℂ)*c+(mi A:ℂ)*d)-b=0:=sub_eq_zero.mpr (by
          dsimp[a,b,c,d,D,A];linear_combination e2);have ia : -(mn D:ℂ)*((mi A:ℂ)*a+(mn A:ℂ)*b)+(mi
          D:ℂ)*((mi A:ℂ)*c+(mn A:ℂ)*d)-c=0:=sub_eq_zero.mpr (by
          dsimp[a,b,c,d,D,A];linear_combination e3);have ib : -(mn D:ℂ)*(-(mn A:ℂ)*a+(mi A:ℂ)*b)+(mi
          D:ℂ)*(-(mn A:ℂ)*c+(mi A:ℂ)*d)-d=0:=sub_eq_zero.mpr (by
          dsimp[a,b,c,d,D,A];linear_combination e4);rw[i1,i2,ia,ib]
        ring
      simpa[sub_mul]using ev
    have c2:mQ (((-H*D + -K*A:ℝ):ℂ)*I)-1≠0:=sub_ne_zero.mpr (ab (-H) (-K)
        (by rcases h1 with rfl|rfl<;>simp) (by rcases h2 with rfl|rfl<;>simp))
    exact(mul_eq_zero.mp g5).resolve_left c2
  have d2:=a3 I I 1 1 (by simp) (by simp) (Or.inl rfl) (Or.inl rfl)
  have df:=a3 I (-I) 1 (-1) (by simp) (by simp) (Or.inl rfl) (Or.inr rfl)
  have dg:=a3 (-I) I (-1) 1 (by simp) (by simp) (Or.inr rfl) (Or.inl rfl)
  have dm:=a3 (-I) (-I) (-1) (-1) (by simp) (by simp) (Or.inr rfl) (Or.inr rfl)
  have ha:a=0:=by linear_combination (d2+df+dg+dm)/4
  have hb:b=0:=by
    have:I*b=0:=by linear_combination (d2-df+dg-dm)/4
    exact(mul_eq_zero.mp this).resolve_left qq
  have hc:c=0:=by
    have:I*c=0:=by linear_combination (d2+df-dg-dm)/4
    exact(mul_eq_zero.mp this).resolve_left qq
  have hd:d=0:=by
    have:I*(I*d)=0:=by linear_combination (d2-df-dg+dm)/4
    exact(mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left qq)).resolve_left qq
  exact⟨ha,hb,hc,hd⟩
 have ge:α=∑ r:Fin 6,(α ![af r,aN r])•bO r:=by
  ext v;have hv:v=![v 0,v 1]:=by ext i;fin_cases i<;>rfl
  rw[hv]
  have f2:∀(f:Fin 6->aa) (w:aa),α ![∑ r:Fin 6,f r,w]=∑ r:Fin 6,α ![f r,w]:=fun f w=>by simp[pz,N]
  have fn:∀(u:aa) (f:Fin 6->aa),α ![u,∑ s:Fin 6,f s]=∑ s:Fin 6,α ![u,f s]:=fun u f=>by simp[pz,P]
  conv_lhs=>rw[gk (v 0),gk (v 1)]
  rw[N,hh _ 0 (fw (v 0)),zero_add,P,hh _ 1 (fw (v 1)),zero_add,f2,a0];simp only[mf,tW]
  refine u3 fun r _=> ?_
  rw[fn,mw r]
  · simp only[N,P,a1,ar,
      show α ![af r,af r]=0 from α.map_eq_zero_of_eq (v:=![af r,af r]) (i:=0) (j:=1) rfl (by
        norm_num),
      show α ![aN r,aN r]=0 from α.map_eq_zero_of_eq (v:=![aN r,aN r]) (i:=0) (j:=1) rfl (by
        norm_num)]
    have fp:α ![aN r,af r] = -α ![af r,aN r]:=by
      simpa[show ![af r,aN r]∘nS (0:Fin 2) 1=![aN r,af r] from by
        ext i;fin_cases i<;>rfl]using α.map_swap ![af r,aN r] (by norm_num:(0:Fin 2)≠1)
    rw[fp,bO];simp only[mW,mV,oT,oW];push_cast;ring
  · intro s _ ic;rcases ck r s ic.symm with⟨h1,h2,h3,h4⟩;simp[N,P,a1,ar,h1,h2,h3,h4]
  · intro hr;exact absurd (mj r) hr
 have au:∀(B o E:Fin 6),al (af B) (af o)=af E->al (af B) (aN E) = -aN o->al (af o) (aN E)=aN B->
    α ![af E,aN E]=α ![af B,aN B]+α ![af o,aN o]:=by
  intro B o E ih iv k1;have h0:dx α ![af B,af o,aN E]=0:=by rw[hm];rfl
  rw[fU]at h0;simp only[oT,oW,rI,ih,iv,k1]at h0;have hn:α ![-aN o,af o]=α ![af o,aN o]:=by
    rw[show(-aN o:aa)=(-1:ℝ)•aN o from(neg_one_smul ℝ (aN o)).symm,a1]
    have hs:=α.map_swap ![af o,aN o] (by norm_num:(0:Fin 2)≠1)
    have k2:α ![aN o,af o] = -α ![af o,aN o]:=by
      simpa[show ![af o,aN o]∘nS (0:Fin 2) 1=![aN o,af o] from by ext i;fin_cases i<;>rfl]using hs
    rw[k2];push_cast;ring
  have d1:α ![aN B,af B] = -α ![af B,aN B]:=by
    simpa[show ![af B,aN B]∘nS (0:Fin 2) 1=![aN B,af B] from by
      ext i;fin_cases i<;>rfl]using α.map_swap ![af B,aN B] (by norm_num:(0:Fin 2)≠1)
  rw[hn,d1]at h0;linear_combination -h0
 have G:∀B o E:Fin 6,(J B).2=(J o).1->(J B).1=(J E).1->(J o).2=(J E).2->al (af B) (af o)=af E ∧
    al (af B) (aN E) = -aN o ∧
    al (af o) (aN E)=aN B:=by
  intro B o E e0 g0 g1;have h9:∀t:Fin 6,(J t).2<(J t).1:=fun t=>by fin_cases t<;>simp[J]
  set c:=(J B).1;set b:=(J B).2;set a:=(J o).2;have g2:a< b:=e0 ▸ h9 o;have g3:b< c:=h9 B
  have he:a< c:=lt_trans g2 g3;have h1:a≠b:=ne_of_lt g2;have h2:b≠a:=u1 g2
  have h3:b≠c:=ne_of_lt g3;have h4:c≠b:=u1 g3;have h5:a≠c:=ne_of_lt he;have h6:c≠a:=u1 he
  have be:∀(p q r' s':Fin 4) (u w:ℂ),mA p q u*mA r' s' w =
        if q=r' then mA p s' (u*w) else 0:=fun p q r' s' u w=>by
    ext i j;simp only[mc,mF];by_cases h:q=r'
    · subst h;rw[if_pos rfl,mw q (fun x _ ka=>by have:¬(q=x):=fun e=>ka e.symm;simp[this])
        (fun hc=>absurd (mj q) hc)]
      by_cases go:p=i<;>by_cases kb:s'=j<;>simp[go,kb]
    · rw[if_neg h];refine mz fun x _=> ?_
      by_cases hf:q=x
      · subst hf;simp[Ne.symm h]
      · simp[hf]
  refine⟨ni ?_,ni ?_,ni ?_⟩
  · change (af B).1*(af o).1-(af o).1*(af B).1=(af E).1
    simp only[af,<-e0,<-g0,<-g1,sub_mul,mul_sub,be]
    simp only[a,b,c,h1,h2,h3,h4,h5,h6,↓reduceIte,mul_one,sub_zero,zero_sub];abel
  · change (af B).1*(aN E).1-(aN E).1*(af B).1 = -(aN o).1
    simp only[af,aN,<-e0,<-g0,<-g1,sub_mul,mul_sub,add_mul,mul_add,be]
    simp[a,b,c,h1,h2,h3,h4,h5,h6];abel
  · change (af o).1*(aN E).1-(aN E).1*(af o).1=(aN B).1
    simp only[af,aN,<-e0,<-g0,<-g1,sub_mul,mul_sub,add_mul,mul_add,be]
    simp[a,b,c,h1,h2,h3,h4,h5,h6];abel
 have kp:=au 3 0 1 (G 3 0 1 rfl rfl rfl).1 (G 3 0 1 rfl rfl rfl).2.1 (G 3 0 1 rfl rfl rfl).2.2
 have kv:=au 5 3 4 (G 5 3 4 rfl rfl rfl).1 (G 5 3 4 rfl rfl rfl).2.1 (G 5 3 4 rfl rfl rfl).2.2
 have l1:=au 5 1 2 (G 5 1 2 rfl rfl rfl).1 (G 5 1 2 rfl rfl rfl).2.1 (G 5 1 2 rfl rfl rfl).2.2
 rcases fx with⟨l2,lf,_,m0⟩
 conv_lhs=>rw[ge,pz]
 rw[l1,kp,kv,l2,lf,m0];ext v;simp only[ms,mG,nY,mf,tW];ring
private def c4(m:Fin 5):ℂ:=mQ (I*((m:ℕ):ℂ)/5)
private lemma jg(m:Fin 5):c4 m*star (c4 m)=1:=by
 rw[c4,nE,<-qA,<-qL]
 have:I*((m:ℕ):ℂ)/5+(starRingEnd ℂ) (I*((m:ℕ):ℂ)/5)=0:=by
  simp[div_eq_mul_inv,Complex.conj_I,Complex.conj_ofNat]
 rw[this,Complex.exp_zero]
private lemma fy(m:Fin 5):c4 m≠0:=q8 _
private lemma iT:p5 c4:=by
 intro d c heq;have h:mQ ((((d:ℕ):ℝ)/5-((c:ℕ):ℝ)/5:ℝ)*I)=1:=by
  have l:c4 d/c4 c=1:=(div_eq_one_iff_eq (fy c)).mpr heq;rw[c4,c4,<-Complex.exp_sub]at l
  convert l using 2;push_cast;ring
 rw[sd]at h;rcases h with⟨n,y⟩;have o:((d:ℕ):ℝ)/5-((c:ℕ):ℝ)/5=(n:ℝ)*(2*mm):=by
  have :=tU (fun z=>(z*(-I)).re) y;simpa[mul_assoc]using this
 have A : |((d:ℕ):ℝ)/5-((c:ℕ):ℝ)/5| < 1:=by
  have r:((d:ℕ):ℝ)<5:=by exact_mod_cast d.2
  have s:((c:ℕ):ℝ)<5:=by exact_mod_cast c.2
  have B:(0:ℝ)≤(d:ℕ):=qf _;have D:(0:ℝ)≤(c:ℕ):=qf _;exact abs_lt.mpr ⟨by linarith,by linarith⟩
 have t:=s7;have e:n=0:=by
  by_contra g;have w:(1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast sa g
  have : |((d:ℕ):ℝ)/5-((c:ℕ):ℝ)/5| ≥ 2*mm:=by
   rw[o,abs_mul,abs_of_pos (by linarith:(0:ℝ)<2*mm)];nlinarith
  linarith
 subst e;simp at o
 have:((d:ℕ):ℝ)=((c:ℕ):ℝ):=by linarith
 exact nm (pE this)
private def bz(m:Fin 5):Set U4:={h:U4 | ((c4 m)⁻¹•h.1+1).det≠0}
private lemma cm(m:Fin 5):IsOpen (bz m):=by
 have c:Continuous (fun h:U4=>(c4 m)⁻¹•h.1+1):=by
  have d:Continuous (fun h:U4=>(c4 m)⁻¹•h.1):=(tT:Continuous (nc:U4->Matrix (Fin 4) (Fin 4)
    ℂ)).const_smul (c4 m)⁻¹
  exact d.add tS
 exact isOpen_compl_singleton.preimage c.matrix_det
private lemma iU(h:U4):∃m:Fin 5,h∈bz m:=by
 by_contra d;have e:∀m:Fin 5,Polynomial.eval (-c4 m) h.1.charpoly=0:=fun m=>by
  have y:((c4 m)⁻¹•h.1+1).det=0:=by by_contra r;exact d ⟨m,r⟩
  rw[Matrix.eval_charpoly];have g:Matrix.scalar (Fin 4) (-c4 m)-h.1 =(-c4 m)•((c4 m)⁻¹•h.1+1):=by
    ext i j;have t:=fy m;by_cases c:i=j
    · subst c;simp[sI];field_simp[t];ring
    · simp[sI,o7 _ c,sJ c];field_simp[t]
  rw[g,Matrix.det_smul,y,mul_zero]
 let S:Finset ℂ:=mI.image (fun m:Fin 5=> -c4 m);have l:S≤h.1.charpoly.roots.toFinset:=fun z A=>by
  rcases rz.mp A with⟨m,_,rfl⟩;rw[qI,qG (Matrix.charpoly_monic h.1).ne_zero];exact e m
 have o:S.card=5:=by
  rw[Finset.card_image_of_injective _ (fun a b s=>iT (neg_inj.mp s))]
  simp
 have w:S.card≤4:=
  calc S.card≤h.1.charpoly.roots.toFinset.card:=r7 l
    _ ≤ h.1.charpoly.roots.card:=Multiset.toFinset_card_le _
    _ ≤ h.1.charpoly.natDegree:=Polynomial.card_roots' _
    _ = 4:=by simp[Matrix.charpoly_natDegree_eq_dim]
 omega
private def bd(m:Fin 5)(h:U4):Matrix (Fin 4) (Fin 4) ℂ:=((c4 m)⁻¹•h.1-1)*((c4 m)⁻¹•h.1+1)⁻¹
private lemma jh(m:Fin 5)(h:U4) :
   let u:=(c4 m)⁻¹•h.1
   u*uᴴ=1∧uᴴ*u=1:=by
 have c:(c4 m)⁻¹*star (c4 m)⁻¹=1:=by rw[star_inv₀,<-mul_inv,jg,inv_one]
 refine⟨?_,?_⟩
 · rw[conjTranspose_smul,pQ,pF,smul_smul,mul_comm _ (c4 m)⁻¹,c,one_smul,bB]
 · rw[conjTranspose_smul,pQ,pF,smul_smul,c,one_smul,bs]
private lemma gS{m:Fin 5}{h:U4}(y:h∈bz m) : (bd m h)ᴴ+bd m h=0:=by
 set u:=(c4 m)⁻¹•h.1;rcases jh m h with⟨w,r⟩;have o:IsUnit (u+1).det:=Ne.isUnit y
 have c:(u+1)*(u+1)⁻¹=1:=ol (u+1) o;have d:(u+1)⁻¹*(u+1)=1:=nU (u+1) o
 have e:(u+1)ᴴ*((u+1)⁻¹)ᴴ=1:=by rw[<-conjTranspose_mul,d,conjTranspose_one]
 have g:((u+1)⁻¹)ᴴ*(u+1)ᴴ=1:=by rw[<-conjTranspose_mul,c,conjTranspose_one]
 have l:(u+1)ᴴ*((bd m h)ᴴ+bd m h)*(u+1)=0:=by
   rw[show bd m h=(u-1)*(u+1)⁻¹ from rfl,conjTranspose_mul]
   have s:(u+1)ᴴ*(((u+1)⁻¹)ᴴ*(u-1)ᴴ)*(u+1) =(u-1)ᴴ*(u+1):=by rw[<-mg (u+1)ᴴ,e,one_mul]
   have t:(u+1)ᴴ*((u-1)*(u+1)⁻¹)*(u+1) =(u+1)ᴴ*(u-1):=by rw[mg,mg,d,mul_one]
   rw[mul_add (u+1)ᴴ,add_mul,s,t,conjTranspose_sub,conjTranspose_add,conjTranspose_one]
   calc (uᴴ-1)*(u+1)+(uᴴ+1)*(u-1)
       = 2•(uᴴ*u-1):=by noncomm_ring
     _ = 0:=by rw[r,sub_self,smul_zero]
 calc (bd m h)ᴴ+bd m h
     = ((u+1)⁻¹)ᴴ *((u+1)ᴴ*((bd m h)ᴴ+bd m h)*(u+1)) *(u+1)⁻¹:=by
       simp only[<-mg,g,one_mul];rw[mg,c,mul_one]
   _ = 0:=by rw[l,mul_zero,zero_mul]
private def cO(m:Fin 5)(h:U4):Matrix (Fin 4) (Fin 4) ℂ:=
 (I*((m:ℕ):ℂ)/5)•(1:Matrix (Fin 4) (Fin 4) ℂ) +∫ s in (-1:ℝ)..1,bd m h*(1-((s^2:ℝ):ℂ)•(bd m h^2))⁻¹
private lemma eV(C:Matrix (Fin 4) (Fin 4) ℂ)(hC:Cᴴ+C=0) :
   let L:=∫ s in (-1:ℝ)..1,C*(1-((s^2:ℝ):ℂ)•(C^2))⁻¹
   (∀s:ℝ,(1-((s^2:ℝ):ℂ)•(C^2)).det≠0) ∧
   Lᴴ+L=0 ∧
   ‖L‖ ≤ 16*mm ∧
   (1-C)*mB L=1+C:=by
 have P:Cᴴ = -C:=eq_neg_of_add_eq_zero_left hC;have hH:((-I)•C).IsHermitian:=by
   change ((-I)•C)ᴴ=(-I)•C;rw[conjTranspose_smul,P];simp
 let U:U4:=hH.eigenvectorUnitary;let c:Fin 4->ℝ:=hH.eigenvalues
 have Q:(-I)•C=U.1*mr (fun k=>(c k:ℂ))*U.1ᴴ:=by have hs:=hH.spectral_theorem;rw[q0]at hs;exact hs
 have g:C=U.1*mr (fun k=>I*(c k:ℂ))*U.1ᴴ:=by
   calc C=I•((-I)•C):=by
         rw[smul_smul];norm_num[rF]
     _ = U.1*(I•mr (fun k=>(c k:ℂ)))*U.1ᴴ:=by
         rw[Q,pQ,pF]
     _ = _:=by
         congr 2;ext i j;by_cases h:i=j<;>simp[h,mr]
 have e:∀w y:Fin 4->ℂ,(U.1*mr w*U.1ᴴ) *(U.1*mr y*U.1ᴴ) =U.1*mr (fun k=>w k*y k)*U.1ᴴ:=fun w y=>by
   calc (U.1*mr w*U.1ᴴ) *
         (U.1*mr y*U.1ᴴ)
       = U.1*mr w*(U.1ᴴ*U.1)*mr y *U.1ᴴ:=by simp only[mg]
     _ = U.1*(mr w*mr y)*U.1ᴴ:=by
         rw[bs U,mul_one,mg U.1]
     _ = _:=by rw[q6]
 have ck:∀s:ℝ,1-((s^2:ℝ):ℂ)•(C^2) =U.1*mr (fun k=>((1+(s*c k)^2:ℝ):ℂ))*U.1ᴴ:=fun s=>by
   have dg:C^2=U.1*mr (fun k=> -((c k:ℂ)^2))*U.1ᴴ:=by
     rw[sq,g,e];congr 2;ext k;simp[sq,mul_mul_mul_comm,rF]
   have h1:(1:Matrix (Fin 4) (Fin 4) ℂ)=U.1*mr (fun _=>1)*U.1ᴴ:=by simp[bB]
   rw[dg];conv_lhs=>rw[h1]
   have dm:((s^2:ℝ):ℂ)•(U.1*mr (fun k=> -((c k:ℂ)^2))*U.1ᴴ) =
       U.1*mr (fun k=> -(((s*c k)^2:ℝ):ℂ))*U.1ᴴ:=by
     ext i j;simp only[mH,mc,oq,tW,md];refine u3 fun a _=> ?_
     rw[<-mul_assoc,md];congr 1;refine u3 fun b _=> ?_
     by_cases A:b=a
     · subst A;simp only[↓reduceIte];push_cast;ring
     · simp only[A,↓reduceIte,mul_zero]
   rw[dm,<-sub_mul,<-mul_sub];congr 2;ext i j;by_cases e0:i=j<;>simp[e0,sub_eq_add_neg]
 have z:∀(s:ℝ) (k:Fin 4),(0:ℝ)<1+(s*c k)^2:=fun s k=>by positivity
 have d1:∀(s:ℝ) (k:Fin 4),((1+(s*c k)^2:ℝ):ℂ)≠0:=fun s k=>nf.mpr (u1 (z s k))
 have N:∀s:ℝ,(1-((s^2:ℝ):ℂ)•(C^2)).det≠0:=fun s=>by
   rw[ck s,qj,qj,Matrix.det_diagonal];have S:U.1.det*U.1ᴴ.det=1:=by rw[<-qj,bB,tk]
   have hd:(∏ k:Fin 4,((1+(s*c k)^2:ℝ):ℂ))≠0:=Finset.prod_ne_zero_iff.mpr fun k _=>d1 s k
   rw[mul_right_comm,S,one_mul];exact hd
 have ab:∀s:ℝ,(1-((s^2:ℝ):ℂ)•(C^2))⁻¹ =U.1*mr (fun k=>(((1+(s*c k)^2)⁻¹:ℝ):ℂ))*U.1ᴴ:=fun s=>by
     let R:=U.1*mr (fun k=>(((1+(s*c k)^2)⁻¹:ℝ):ℂ))*U.1ᴴ;have ar:(1-((s^2:ℝ):ℂ)•(C^2))*R=1:=by
       rw[ck s,e]
       have hd:(fun k=>((1+(s*c k)^2:ℝ):ℂ)*(((1+(s*c k)^2)⁻¹:ℝ):ℂ)) =fun _=>1:=funext fun k=>by
         rw[<-p7,mul_inv_cancel₀ (u1 (z s k)),rf]
       rw[hd,Matrix.diagonal_one,mul_one,bB]
     calc (1-((s^2:ℝ):ℂ)•(C^2))⁻¹
         = (1-((s^2:ℝ):ℂ)•(C^2))⁻¹*((1-((s^2:ℝ):ℂ)•(C^2))*R):=by rw[ar,mul_one]
       _ = R:=by rw[<-mg,nU _ (Ne.isUnit (N s)),one_mul]
 have o:(∫ s in (-1:ℝ)..1,C*(1-((s^2:ℝ):ℂ)•(C^2))⁻¹) =U.1*mr (fun k=>I*((2*o5 (c k):ℝ):ℂ)) *U.1ᴴ:=by
   have T:∀s:ℝ,C*(1-((s^2:ℝ):ℂ)•(C^2))⁻¹ =U.1*mr (fun k=>I*((c k/(1+(s*c k)^2):ℝ):ℂ)) *
         U.1ᴴ:=fun s=>by
     conv_lhs=>arg 1;rw[g]
     rw[ab s,e];congr 2;rw[pN];intro k;push_cast;field_simp[d1 s k]
   have e1:∀k:Fin 4,∫ s in (-1:ℝ)..1,c k/(1+(s*c k)^2)=2*o5 (c k):=fun k=>by
     have hd:∀s∈ty (-1:ℝ) 1,HasDerivAt (fun t:ℝ=>o5 (t*c k)) (c k/(1+(s*c k)^2)) s:=fun s _=>by
         have h1:=((hasDerivAt_id s).mul_const (c k)).arctan
         simpa[one_mul,div_eq_mul_inv,mul_comm]using h1
     have hc:Continuous (fun s:ℝ=>c k/(1+(s*c k)^2)):=
       continuous_const.div (continuous_const.add ((continuous_id.mul tS).pow 2)) (fun s=>u1 (z s
         k))
     rw[n4 hd (hc.intervalIntegrable _ _)];simp[Real.arctan_neg];ring
   simp_rw[T];ext i j
   let fM:ℝ->Matrix (Fin 4) (Fin 4) ℂ:=fun s=>U.1*mr (fun k=>I*((c k/(1+(s*c k)^2):ℝ):ℂ))*U.1ᴴ
   let r:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ:=(nL (R:=ℝ) j).comp
       (nL (R:=ℝ) (φ:=fun _:Fin 4=>Fin 4->ℂ) i)
   have e2:Continuous fM:=by
     refine(continuous_const.mul (continuous_matrix fun a b=> ?_)).mul tS
     by_cases A:a=b
     · subst A;simp only[qx]
       exact continuous_const.mul (mu.comp (continuous_const.div
           (continuous_const.add ((continuous_id.mul tS).pow 2))
           (fun s=>u1 (z s a))))
     · simpa[A]using tS
   have W:r (∫ s in (-1:ℝ)..1,fM s)=∫ s in (-1:ℝ)..1,r (fM s):=
     (pT r (e2.intervalIntegrable (-1) 1)).symm
   have G:∀M:Matrix (Fin 4) (Fin 4) ℂ,r M=M i j:=fun _=>rfl;change r (∫ s in (-1:ℝ)..1,fM s)=_;rw[W]
   have D:∀(d:Fin 4->ℂ),(U.1*mr d*U.1ᴴ) i j =∑ k:Fin 4,U.1 i k*d k*U.1ᴴ k j:=fun d=>by
     simp only[mc,oq];refine u3 fun k _=> ?_
     rw[mw k (fun x _ e3=>by simp[e3]) (fun hc=>absurd (mj k) hc)]
     simp
   simp_rw[G,fM,D]
   simp only[show ∀(k:Fin 4) (x:ℂ),U.1 i k*(I*x)*U.1ᴴ k j =
     (U.1 i k*I*U.1ᴴ k j)*x from fun _ _=>by ring]
   have H:∀k:Fin 4,IntervalIntegrable (fun s:ℝ=>(U.1 i k*I*U.1ᴴ k j) *
         ((c k/(1+(s*c k)^2):ℝ):ℂ)) volume (-1) 1:=fun k=>by
     refine Continuous.intervalIntegrable ?_ (-1) 1
     have au:Continuous (fun s:ℝ=>(1:ℝ)+(s*c k)^2):=
       continuous_const.add ((continuous_id.mul tS).pow 2)
     exact continuous_const.mul (mu.comp (continuous_const.div au fun s=>u1 (z s k)))
   rw[pg fun k _=>H k];refine u3 fun k _=> ?_
   rw[nG,intervalIntegral.integral_ofReal,e1 k]
 refine⟨N,?_,?_,?_⟩
 · rw[o,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,rD,mg U.1]
   have be:mr (star fun k:Fin 4=>I*((2*o5 (c k):ℝ):ℂ)) = -mr (fun k=>I*((2*o5 (c k):ℝ):ℂ)):=by
     ext a b;by_cases A:a=b
     · subst A;simp
     · simp[A]
   rw[be,qi,rR,neg_add_cancel]
 · rw[o]
   have E:∀V:U4,‖V.1‖ ≤ 4:=fun V=>by
     rw[ow];change ((mI.sup fun i:Fin 4=>∑ j:Fin 4,‖V.1 i j‖₊ : NNReal):ℝ) ≤((4:NNReal):ℝ);rw[pH]
     refine rd fun i _=> ?_
     have Y:((V.1*V.1ᴴ) i i).re=1:=by rw[bB];simp
     have bu:∑ j:Fin 4,‖V.1 i j‖ ^ 2=1:=by
       rw[<-Y];simp only[mc,mx,qT];refine u3 fun j _=> ?_
       change ‖V.1 i j‖ ^ 2=(V.1 i j*starRingEnd ℂ (V.1 i j)).re;rw[nP,oS,pu]
     have e4:∀j:Fin 4,(‖V.1 i j‖₊ : ℝ)≤1:=fun j=>by
       have : ‖V.1 i j‖ ^ 2≤1:=by
         rw[<-bu];exact po (f:=fun l:Fin 4=> ‖V.1 i l‖ ^ 2) (fun l _=>sq_nonneg _) (mj j)
       change ‖V.1 i j‖ ≤ 1;nlinarith[u0 (V.1 i j)]
     exact_mod_cast (calc ∑ j:Fin 4,(‖V.1 i j‖₊ : ℝ)≤∑ _:Fin 4,(1:ℝ):=pJ fun j _=>e4 j
       _ = 4:=by norm_num)
   have K : ‖mr (fun k=>I*((2*o5 (c k):ℝ):ℂ))‖ ≤
       mm:=by
     rw[ow];have ea:0≤mm:=nJ.le
     refine(pH.mpr (rd fun i _=> ?_)).trans (show((⟨mm,ea⟩:NNReal):ℝ)≤mm from le_rfl)
     rw[mw i (fun j _ eb=>by simp[o7 _ eb.symm]) (fun h=>absurd (mj i) h)]
     refine pH.mp ?_
     rw[qx];change ‖I*((2*o5 (c i):ℝ):ℂ)‖ ≤ mm
     rw[norm_mul,tg,one_mul,pj,qF,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
     have h1:=Real.arctan_lt_pi_div_two (c i);have h2:=Real.neg_pi_div_two_lt_arctan (c i)
     have g1 : |o5 (c i)| ≤ mm/2:=abs_le.mpr ⟨by linarith,by linarith⟩;linarith
   have ec:=E U;have es:=E U⁻¹;have g2:0≤mm:=nJ.le
   calc ‖U.1*mr _*U.1ᴴ‖
       ≤ ‖U.1*mr _‖ * ‖(U⁻¹:U4).1‖ := norm_mul_le _ _
     _ ≤ (‖U.1‖ * ‖mr _‖) * ‖(U⁻¹:U4).1‖ :=
         mul_le_mul_of_nonneg_right (norm_mul_le _ _) (u0 _)
     _ ≤ (4*mm)*4:=by
         refine mul_le_mul (mul_le_mul ec K (u0 _) (by norm_num)) es (u0 _) (by positivity)
     _ = 16*mm:=by ring
 · rw[o]
   have Z:mB (U.1*mr (fun k=>I*((2*o5 (c k):ℝ):ℂ)) *U.1ᴴ) =U.1*mr (fun k=>
         mQ (I*((2*o5 (c k):ℝ):ℂ)))*U.1ᴴ:=by
     have hU:IsUnit U.1:=⟨⟨U.1,U.1ᴴ,bB U,bs U⟩,rfl⟩
     have f1:(↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)=U.1ᴴ:=by
       calc (↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)
           = (↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)*(U.1*U.1ᴴ):=by rw[bB,mul_one]
         _ = U.1ᴴ:=by
             rw[<-mg,show(↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)*U.1=1 from hU.unit.inv_val,one_mul]
     have he:=(sp hU.unit (mr (fun k=>I*((2*o5 (c k):ℝ):ℂ)))).symm;rw[r0]at he
     have f2:mB (U.1*(mr (fun k=>I*((2*o5 (c k):ℝ):ℂ)) *U.1ᴴ)) =U.1*(mr
           (mB (fun k=>I*((2*o5 (c k):ℝ):ℂ))) *U.1ᴴ):=by
       simpa only[f1,rx,mg]using he.symm
     have a1:mB (U.1*mr (fun k=>I*((2*o5 (c k):ℝ):ℂ)) *U.1ᴴ) =U.1*mr
           (mB (fun k=>I*((2*o5 (c k):ℝ):ℂ))) *U.1ᴴ:=by
       simpa only[mg]using f2
     rw[a1];congr 2;rw[pN];intro k;simp[Complex.exp_eq_exp_ℂ]
   have h1:(1:Matrix (Fin 4) (Fin 4) ℂ)=U.1*mr (fun _=>1)*U.1ᴴ:=by simp[bB]
   have c1:1-C=U.1*mr (fun k=>1-I*(c k:ℂ))*U.1ᴴ:=by
     conv_lhs=>rw[h1,g]
     rw[<-sub_mul,<-mul_sub];congr 2;ext i j;by_cases h:i=j<;>simp[h]
   have c2:1+C=U.1*mr (fun k=>1+I*(c k:ℂ))*U.1ᴴ:=by
     conv_lhs=>rw[h1,g]
     rw[<-add_mul,<-mul_add];congr 2;ext i j;by_cases h:i=j<;>simp[h]
   rw[Z,c1,c2,e];congr 2;rw[pN];intro k;set B:=o5 (c k)
   have c3:(mi B:ℂ)≠0:=nf.mpr (u1 (Real.cos_arctan_pos (c k)))
   have cf:(c k:ℂ)=(mn B:ℂ)/(mi B:ℂ):=by rw[<-Complex.ofReal_div,<-oZ,Real.tan_arctan]
   have fn:mQ (I*((2*B:ℝ):ℂ)) =(mQ ((B:ℂ)*I))^2:=by rw[<-sB];congr 1;push_cast;ring
   have a1:mQ ((B:ℂ)*I)=(mi B:ℂ)+(mn B:ℂ)*I:=by rw[qp,<-od,<-oc]
   have fp:(mi B:ℂ)^2+(mn B:ℂ)^2=1:=by exact_mod_cast qQ B
   change (1-I*(c k:ℂ))*mQ (I*((2*B:ℝ):ℂ))=1+I*(c k:ℂ);rw[fn,a1,cf];field_simp[c3]
   linear_combination ((mi B:ℂ)+(mn B:ℂ)*I)*fp - ((mi B:ℂ)+(mn B:ℂ)*I)*(mn B:ℂ)^2*sg
private lemma eA{m:Fin 5}{h:U4}(E:h∈bz m) : (cO m h)ᴴ+cO m h=0 ∧‖cO m h‖ ≤ 1+16*mm ∧
   mB (cO m h)=h.1:=by
 rcases eV (bd m h) (gS E) with⟨_,A,B,w⟩;set L:=∫ s in (-1:ℝ)..1,bd m h*(1-((s^2:ℝ):ℂ)•(bd m h^2))⁻¹
 set c:ℂ:=I*((m:ℕ):ℂ)/5;refine⟨?_,?_,?_⟩
 · change (c•(1:Matrix (Fin 4) (Fin 4) ℂ)+L)ᴴ+(c•1+L)=0
   rw[conjTranspose_add,conjTranspose_smul,conjTranspose_one];have H:star c = -c:=by simp[c];ring
   rw[H];calc (-c)•(1:Matrix (Fin 4) (Fin 4) ℂ)+Lᴴ+(c•1+L)
      = ((-c)•(1:Matrix (Fin 4) (Fin 4) ℂ)+c•1)+(Lᴴ+L):=by abel
    _ = 0:=by rw[neg_smul,neg_add_cancel,A,add_zero]
 · refine(norm_add_le _ _).trans (add_le_add ?_ B)
   rw[norm_smul,norm_one,mul_one]
   simp only[norm_div,norm_mul,tg,one_mul,Complex.norm_natCast];norm_num;have :=m.2
   have G:((m:ℕ):ℝ)≤4:=by exact_mod_cast Nat.le_of_lt_succ this
   linarith
 · have e:Commute (c•(1:Matrix (Fin 4) (Fin 4) ℂ)) L:=by
    change (c•1)*L=L*(c•1);simp
   change mB (c•1+L)=h.1;rw[ql _ _ e];have g:mB (c•(1:Matrix (Fin 4) (Fin 4) ℂ))=c4 m•1:=by
    have K:c•(1:Matrix (Fin 4) (Fin 4) ℂ)=mr (fun _=>c):=by ext i j;by_cases t:i=j<;>simp[t]
    rw[show mB (c•(1:Matrix (Fin 4) (Fin 4) ℂ))=mB (mr (fun _:Fin 4=>c)) by rw[K],r0]
    ext i j;by_cases t:i=j<;>simp[t,c4,c,mr,Complex.exp_eq_exp_ℂ]
   set u:=(c4 m)⁻¹•h.1;have d:IsUnit (u+1).det:=Ne.isUnit E
   have y:(1-bd m h)*(u+1)=(2:ℂ)•(1:Matrix (Fin 4) (Fin 4) ℂ):=by
    rw[sub_mul,one_mul,show bd m h=(u-1)*(u+1)⁻¹ from rfl,mg,nU _ d,mul_one]
    ext i j;simp only[mC,mJ,mH,tW];ring
   have z:(1+bd m h)*(u+1)=(2:ℂ)•u:=by
    rw[add_mul,one_mul,show bd m h=(u-1)*(u+1)⁻¹ from rfl,mg,nU _ d,mul_one]
    ext i j;simp only[mC,mJ,mH,tW];ring
   have l:(2:ℂ)•mB L=(2:ℂ)•u:=by
    calc (2:ℂ)•mB L
        = ((u+1)*((1-bd m h)*mB L)):=by
          have o:(u+1)*(1-bd m h)=(2:ℂ)•1:=by
            calc (u+1)*(1-bd m h)
                = (u+1)*((1-bd m h)*(u+1))*(u+1)⁻¹:=by simp only[mg,ol _ d,mul_one]
              _ = (2:ℂ)•1:=by
                  rw[y,o9,mul_one,oD,ol _ d]
          rw[<-mg,o,oD,one_mul]
      _ = (u+1)*(1+bd m h):=by rw[w]
      _ = (2:ℂ)•u:=by
          calc (u+1)*(1+bd m h)
              = (u+1)*((1+bd m h)*(u+1))*(u+1)⁻¹:=by simp only[mg,ol _ d,mul_one]
            _ = (2:ℂ)•((u+1)*u*(u+1)⁻¹):=by
                rw[z,pQ,pF]
            _ = (2:ℂ)•u:=by
                have D:(u+1)*u=u*(u+1):=by noncomm_ring
                rw[D,mg,ol _ d,mul_one]
   have r:mB L=u:=by have :=tU ((2:ℂ)⁻¹ • ·) l;simpa[smul_smul]using this
   rw[g,r,oD,one_mul,smul_smul,mul_inv_cancel₀ (fy m),one_smul]
private lemma ef : ContinuousOn (fun A:Matrix (Fin 4) (Fin 4) ℂ=>A⁻¹)
   {A:Matrix (Fin 4) (Fin 4) ℂ | A.det≠0}:=by
 have heq:∀A:Matrix (Fin 4) (Fin 4) ℂ,A⁻¹=Ring.inverse A.det•A.adjugate:=fun A=>rT A
 have c:Continuous (fun A:Matrix (Fin 4) (Fin 4) ℂ=>A.adjugate):=by
  refine continuous_matrix fun i j=> ?_
  simp only[sr];refine Continuous.matrix_det (continuous_matrix fun a b=> ?_)
  simp only[Matrix.updateRow_apply]
  split_ifs<;>[exact tS;exact((nL b).comp (nL a:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Fin 4->
    ℂ)).continuous]
 refine ContinuousOn.congr (f:=fun A:Matrix (Fin 4) (Fin 4) ℂ=>(A.det)⁻¹•A.adjugate) ?_
  (fun A (hA:A.det≠0)=>by simp[rT,Ring.inverse,hA])
 exact(continuous_id.matrix_det.continuousOn.inv₀ (fun _ h=>h)).smul c.continuousOn
private instance iA:tP (Matrix (Fin 4) (Fin 4) ℂ):=borel _
private instance jM:BorelSpace (Matrix (Fin 4) (Fin 4) ℂ):=⟨rfl⟩
private lemma aB(i j:Fin 4) : Continuous (fun M:Matrix (Fin 4) (Fin 4) ℂ=>M i j):=
 ((nL (R:=ℝ) j).comp (nL (R:=ℝ) (φ:=fun _:Fin 4=>Fin 4->ℂ) i)).continuous
private lemma fj {X:Type*} [TopologicalSpace X] [FirstCountableTopology X] (f:X->ℝ->ℂ) (x₀:X) (B:ℝ)
  (hf:Continuous (qy f))
  (hB:∀ᶠ x in nhds x₀,∀s∈ty (-1:ℝ) 1,‖f x s‖ ≤ B) :
  ContinuousAt (fun x=>∫ s in (-1:ℝ)..1,f x s) x₀:=
 intervalIntegral.continuousAt_of_dominated_interval (bound:=fun _=>B) (mh fun x=>
   (show Continuous (f x) from hf.comp (continuous_const.prodMk tZ)).aestronglyMeasurable)
  (pL.mono hB fun _ c=>mh fun s d=>c s (Set.uIoc_subset_uIcc d))
  intervalIntegrable_const
  (mh fun s _=>Continuous.continuousAt (hf.comp (continuous_id.prodMk (tS:Continuous fun _:X=>s))))
private lemma f9(m:Fin 5) : ContinuousOn (cO m) (bz m):=by
 have a1:ContinuousOn (bd m) (bz m):=by
  have Y:Continuous (fun h:U4=>(c4 m)⁻¹•h.1):=(tT:Continuous (nc:U4->Matrix (Fin 4) (Fin 4)
    ℂ)).const_smul (c4 m)⁻¹
  have h1:Continuous (fun h:U4=>(c4 m)⁻¹•h.1-1):=Y.sub tS
  have h2:Continuous (fun h:U4=>(c4 m)⁻¹•h.1+1):=Y.add tS
  exact h1.continuousOn.mul (ef.comp h2.continuousOn fun _ w=>w)
 refine continuousOn_const.add ?_
 intro c d;let S:=bz m
 let F:S->ℝ->Matrix (Fin 4) (Fin 4) ℂ:=fun x s=>bd m x.1*(1-((s^2:ℝ):ℂ)•(bd m x.1^2))⁻¹
 have V:Continuous (qy F):=by
  have g:Continuous (fun p:S × ℝ=>bd m p.1.1):=(a1.domRestrict).comp tX;refine g.mul ?_
  have H:Continuous (fun p:S × ℝ=>(1:Matrix (Fin 4) (Fin 4) ℂ)-((p.2^2:ℝ):ℂ)•(bd m p.1.1^2)):=
    continuous_const.sub ((mu.comp (continuous_snd.pow 2)).smul (g.pow 2))
  refine ef.comp_continuous H fun p=> ?_
  exact(eV _ (gS p.1.2)).1 p.2
 obtain⟨K,r,t⟩:∃K:Set S,IsCompact K∧K∈nhds (⟨c,d⟩:S):=by
  have N:S∈nhds c:=(cm m).mem_nhds d;rcases oG.mp N with⟨Z,W,z⟩
  have a2:qt c (Z/2)⊆S:=(Metric.closedBall_subset_ball (half_lt_self W)).trans z
  refine⟨nc ⁻¹' qt c (Z/2),?_,?_⟩
  · have P:nc '' (nc ⁻¹' qt c (Z/2):Set S) =
      qt c (Z/2):=Set.image_preimage_eq_iff.mpr (by simpa[S]using a2)
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
     (P.symm ▸ IsCompact.of_isClosed_subset isCompact_univ Metric.isClosed_closedBall (tt _))
  · exact continuous_subtype_val.continuousAt.eventually (Metric.closedBall_mem_nhds c (half_pos W))
 obtain⟨G,a3,E⟩:∃G:S->ℝ->Matrix (Fin 4) (Fin 4) ℂ,G=F∧Continuous (qy G):=⟨F,rfl,V⟩;clear V
 rcases (r.prod (isCompact_uIcc (a:=(-1:ℝ)) (b:=1))).exists_bound_of_continuousOn
  E.continuousOn with⟨B,hB⟩
 have y:ContinuousAt (fun x:S=>∫ s in (-1:ℝ)..1,G x s) ⟨c,d⟩:=by
  have A:∀i j:Fin 4,ContinuousAt (fun x:S=>(∫ s in (-1:ℝ)..1,G x s) i j) ⟨c,d⟩:=fun i j=>by
    let Q:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ:=(nL (R:=ℝ) j).comp
      (nL (R:=ℝ) (φ:=fun _:Fin 4=>Fin 4->ℂ) i)
    have D:∀x:S,(∫ s in (-1:ℝ)..1,G x s) i j=∫ s in (-1:ℝ)..1,G x s i j:=fun x=>by
      have ab:Continuous (G x):=E.comp (continuous_const.prodMk tZ)
      exact(pT Q (ab.intervalIntegrable (-1) 1)).symm
    simp_rw[D];have T:Continuous (fun p:S × ℝ=>G p.1 p.2 i j):=(aB i j).comp E
    have ar:∀M:Matrix (Fin 4) (Fin 4) ℂ,‖M i j‖ ≤ ‖M‖ := fun M=>by
     rw[ow]
     have h1 : ‖M i j‖₊ ≤ ∑ l:Fin 4,‖M i l‖₊ :=po (f:=fun l:Fin 4=> ‖M i l‖₊) (fun _ _=>bot_le)
       (mj j)
     have h2:∑ l:Fin 4,‖M i l‖₊ ≤ mI.sup fun a:Fin 4=>∑ l:Fin 4,‖M a l‖₊ :=
      s8 (f:=fun a:Fin 4=>∑ l:Fin 4,‖M a l‖₊) (mj i)
     exact_mod_cast h1.trans h2
    exact fj (fun x s=>G x s i j) ⟨c,d⟩ B T (pL.mono t fun x hx s Y=>(ar _).trans (hB (x,s) ⟨hx,Y⟩))
  exact continuousAt_pi.mpr fun i=>continuousAt_pi.mpr fun j=>A i j
 rw[a3]at y;rw[ContinuousWithinAt];have e:S∈nhds c:=(cm m).mem_nhds d;rw[nhdsWithin_eq_nhds.mpr e]
 classical
 let o:U4->S:=fun h=>if w : h∈S then ⟨h,w⟩ else ⟨c,d⟩;have U:Tendsto o (nhds c) (nhds ⟨c,d⟩):=by
  rw[tendsto_subtype_rng];refine tendsto_id.congr' (pL.mono e fun h w=> ?_)
  change h=(o h).1;rw[show o h=⟨h,w⟩ from dif_pos w]
 exact(y.tendsto.comp U).congr' (pL.mono e fun h w=>by
  change ∫ s in (-1:ℝ)..1,F (o h) s=_;have au:o h=⟨h,w⟩:=dif_pos w;rw[au])
private def cc(m:Fin 5)(h:U4):aa:=open Classical in
 if hm : h∈bz m then ⟨cO m h,(eA hm).1⟩ else 0
private instance l7:tP aa:=borel aa
private instance kQ:BorelSpace aa:=⟨rfl⟩
private lemma dK {α c:Type*} [tP α] [TopologicalSpace c] [mβ:tP c] [hβ:BorelSpace c] {p:c->Prop}
  [mb:tP (Subtype p)] [hb : @BorelSpace (Subtype p) _ mb]
  {f:α->Subtype p} (d:Measurable fun x=>(f x).1):Measurable f:=by
 have heq:mb=MeasurableSpace.comap nc mβ:=by
  rw[hb.measurable_eq,hβ.measurable_eq];refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun U e=> ?_
    rcases isOpen_induced_iff.mp e with⟨V,g,rfl⟩
    exact⟨V,MeasurableSpace.measurableSet_generateFrom g,rfl⟩
  · rw[MeasurableSpace.comap_le_iff_le_map];exact continuous_subtype_val.borel_measurable
 rw[heq,measurable_comap_iff];exact d
private lemma ch(m:Fin 5):Measurable (cc m):=by
 refine dK ?_
 classical
 have c:(fun h=>(cc m h).1) =(bz m).piecewise (cO m) (fun _=>0):=by
  ext h;by_cases d:h∈bz m
  · rw[Set.piecewise_eq_of_mem _ _ _ d];simp[cc,d]
  · rw[Set.piecewise_eq_of_notMem _ _ _ d];simp[cc,d]
 classical
 rw[c];exact ContinuousOn.measurable_piecewise (f9 m) continuousOn_const (cm m).measurableSet
private def aX(h:U4):aa:=open Classical in
 if h∈bz 0 then cc 0 h
 else if h∈bz 1 then cc 1 h
 else if h∈bz 2 then cc 2 h
 else if h∈bz 3 then cc 3 h
 else cc 4 h
private lemma eE:Measurable aX:=by
 classical
 refine Measurable.ite (cm 0).measurableSet (ch 0) ?_
 refine Measurable.ite (cm 1).measurableSet (ch 1) ?_
 refine Measurable.ite (cm 2).measurableSet (ch 2) ?_
 exact Measurable.ite (cm 3).measurableSet (ch 3) (ch 4)
private lemma jx(h:U4) : ax (aX h)=h ∧ ‖(aX h).1‖ ≤ 1+16*mm:=by
 have c:∀m:Fin 5,h∈bz m->ax (cc m h)=h ∧ ‖(cc m h).1‖ ≤ 1+16*mm:=fun m d=>by
     simp only[cc,dif_pos d];rcases eA d with⟨_,s,l⟩;exact⟨ni l,s⟩
 classical
 by_cases e:h∈bz 0
 · simpa[aX,e]using c 0 e
 · by_cases g:h∈bz 1
   · simpa[aX,e,g]using c 1 g
   · by_cases o:h∈bz 2
     · simpa[aX,e,g,o]using c 2 o
     · by_cases r:h∈bz 3
       · simpa[aX,e,g,o,r]using c 3 r
       · rcases iU h with⟨m,d⟩
         have t:h∈bz 4:=by
          fin_cases m
          · exact(e d).elim
          · exact(g d).elim
          · exact(o d).elim
          · exact(r d).elim
          · exact d
         simpa[aX,e,g,o,r]using c 4 t
private def kR(a:Fin 4):aa:=⟨mA a a I,by
 change (mA a a I)ᴴ+mA a a I=0;ext i j;by_cases d:a=i
 · subst d;by_cases c:a=j
   · subst c;simp
   · simp[c]
 · by_cases c:a=j
   · subst c;simp[d]
   · simp[d,c]⟩
private def bq:Fin 16->aa:=fun k=>if c : k.1<4 then kR ⟨k.1,c⟩
 else if hk2 : k.1<10 then af ⟨k.1-4,by omega⟩
 else aN ⟨k.1-10,by omega⟩
private def bf(k:Fin 16)(ξ:aa):ℝ:=if c : k.1<4 then (ξ.1 ⟨k.1,c⟩ ⟨k.1,c⟩).im
 else if hk2 : k.1<10 then ed ⟨k.1-4,by omega⟩ ξ
 else ee ⟨k.1-10,by omega⟩ ξ
private lemma gT(ξ:aa):∑ k:Fin 16,bf k ξ•bq k=ξ:=by
 have z:fv ξ=∑ a:Fin 4,(ξ.1 a a).im•kR a:=by
  apply ni;ext i j;have e:(ξ.1 i i).re=0:=by have :=tU sM (tV (tV ξ.2 i) i);simp[mx]at this;linarith
  simp only[fv,AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,oI,mH,kR,mF,mD];by_cases d:i=j
  · subst d;rw[qx,mw i (fun a _ g=>by simp[g]) (fun h=>absurd (mj i) h)]
    simp[Complex.ext_iff,e]
  · rw[o7 _ d]
    exact(mz fun a _=>by
     have:¬(a=i∧a=j):=fun⟨A,e2⟩=>d (A.symm.trans e2)
     simp[this]).symm
 conv_rhs=>rw[gk ξ,z]
 have c:∑ k:Fin 16,bf k ξ•bq k =(∑ a:Fin 4,(ξ.1 a a).im•kR a) +
    (∑ r:Fin 6,(ed r ξ•af r+ee r ξ•aN r)):=by
  have l:∑ k:Fin 16,bf k ξ•bq k =(∑ a:Fin 4,bf ⟨a.1,by omega⟩ ξ•bq ⟨a.1,by omega⟩) +
     (∑ r:Fin 6,bf ⟨r.1+4,by omega⟩ ξ•bq ⟨r.1+4,by omega⟩) +
     (∑ r:Fin 6,bf ⟨r.1+10,by omega⟩ ξ•bq ⟨r.1+10,by omega⟩):=by
    simp only[pl,Fin.sum_univ_zero,zero_add];abel
  have o:∀a:Fin 4,bf ⟨a.1,by omega⟩ ξ•bq ⟨a.1,by omega⟩ =(ξ.1 a a).im•kR a:=fun a=>by
    have B:a.1<4:=a.2;simp[bf,bq,B]
  have s:∀r:Fin 6,bf ⟨r.1+4,by omega⟩ ξ•bq ⟨r.1+4,by omega⟩ =ed r ξ•af r:=fun r=>by
    have w:¬(r.1+4<4):=by omega
    have y:r.1+4<10:=by omega
    simp[bf,bq,w,y]
  have t:∀r:Fin 6,bf ⟨r.1+10,by omega⟩ ξ•bq ⟨r.1+10,by omega⟩ =ee r ξ•aN r:=fun r=>by
    have w:¬(r.1+10<4):=by omega
    have y:¬(r.1+10<10):=by omega
    simp[bf,bq,w,y]
  simp_rw[l,o,s,t,mq,add_assoc]
 rw[c]
private lemma fz(k:Fin 16)(ξ:aa) : |bf k ξ| ≤ ‖ξ.1‖ := by
 have c:∀i j:Fin 4,‖ξ.1 i j‖ ≤ ‖ξ.1‖ := fun i j=>by
   rw[ow]
   have d : ‖ξ.1 i j‖₊ ≤ ∑ l:Fin 4,‖ξ.1 i l‖₊ :=
    po (f:=fun l:Fin 4=> ‖ξ.1 i l‖₊) (fun _ _=>bot_le) (mj j)
   have e:∑ l:Fin 4,‖ξ.1 i l‖₊ ≤ mI.sup fun a:Fin 4=>∑ l:Fin 4,‖ξ.1 a l‖₊ :=
    s8 (f:=fun a:Fin 4=>∑ l:Fin 4,‖ξ.1 a l‖₊) (mj i)
   exact_mod_cast d.trans e
 simp only[bf];split_ifs with d e
 · exact(se _).trans (c _ _)
 · exact(Complex.abs_re_le_norm _).trans (c _ _)
 · exact(se _).trans (c _ _)
private lemma gL(k:Fin 16)(Y ξ:aa)(g:U4)(t:ℝ) : HasDerivAt (fun s:ℝ=>(bf k (bC (ah g ξ s)⁻¹ Y):ℂ))
   (-(bf k (al ξ (bC (ah g ξ t)⁻¹ Y)):ℂ)) t:=by
 let L:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ:={
   toLinearMap:={
      toFun:=fun M=>if E : k.1<4 then ((M ⟨k.1,E⟩ ⟨k.1,E⟩).im:ℂ) else if hk2 : k.1<10 then
        ((M (J ⟨k.1-4,by omega⟩).1 (J ⟨k.1-4,by omega⟩).2).re:ℂ)
       else ((M (J ⟨k.1-10,by omega⟩).1 (J ⟨k.1-10,by omega⟩).2).im:ℂ)
      map_add':=fun a b=>by split_ifs<;>simp
      map_smul':=fun c a=>by split_ifs<;>simp[mD] }
   cont:=by
    split_ifs
    · exact mu.comp (nI.comp (aB _ _))
    · exact mu.comp (nH.comp (aB _ _))
    · exact mu.comp (nI.comp (aB _ _)) }
 have d:∀y:aa,(bf k y:ℂ)=L y.1:=fun y=>by
  simp only[bf,L,ContinuousLinearMap.coe_mk',sK,AddHom.coe_mk];split_ifs<;>rfl
 let G:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ:={
   toLinearMap:={
      toFun:=pY
      map_add':=conjTranspose_add
      map_smul':=fun r A=>by ext i j;simp[mD] }
   cont:=continuous_star }
 have o:=bD g ξ t;have h:HasDerivAt (fun s:ℝ=>(ah g ξ s).1ᴴ) (-ξ.1*(ah g ξ t).1ᴴ) t:=by
  have H:=G.hasFDerivAt.comp_hasDerivAt t o;have w:G ((ah g ξ t).1*ξ.1) = -ξ.1*(ah g ξ t).1ᴴ:=by
   change ((ah g ξ t).1*ξ.1)ᴴ=_;rw[conjTranspose_mul,eC ξ]
  exact w ▸ H
 have e:HasDerivAt (fun s:ℝ=>(ah g ξ s).1ᴴ*Y.1*(ah g ξ s).1) (-(al ξ (bC (ah g ξ t)⁻¹ Y)).1) t:=by
  let B:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ:=
   pW ℝ (Matrix (Fin 4) (Fin 4) ℂ)
  have K:HasDerivAt (fun s:ℝ=>(ah g ξ s).1ᴴ*Y.1) ((-ξ.1*(ah g ξ t).1ᴴ)*Y.1) t:=by
   have z:HasFDerivAt (fun s:ℝ=>((ah g ξ s).1ᴴ,Y.1)) _ t:=
    h.hasFDerivAt.prodMk (hasDerivAt_const t Y.1).hasFDerivAt
   have D:=((B.isBoundedBilinearMap.hasFDerivAt ((ah g ξ t).1ᴴ,Y.1)).comp t z).hasDerivAt
   have heq:(B.isBoundedBilinearMap.deriv ((ah g ξ t).1ᴴ,Y.1)) (((ou ℝ (-ξ.1*(ah g ξ t).1ᴴ)).prod
        (ou ℝ 0)) 1) =
      (-ξ.1*(ah g ξ t).1ᴴ)*Y.1:=by
    change (ah g ξ t).1ᴴ*((1:ℝ)•(0:Matrix (Fin 4) (Fin 4) ℂ)) +((1:ℝ)•(-ξ.1*(ah g ξ t).1ᴴ))*Y.1=_
    rw[one_smul,one_smul,mul_zero,zero_add]
   exact heq ▸ D
  have N:HasDerivAt (fun s:ℝ=>(ah g ξ s).1ᴴ*Y.1*(ah g ξ s).1)
    (((ah g ξ t).1ᴴ*Y.1)*((ah g ξ t).1*ξ.1) +((-ξ.1*(ah g ξ t).1ᴴ)*Y.1)*(ah g ξ t).1) t:=by
   have z:HasFDerivAt (fun s:ℝ=>((ah g ξ s).1ᴴ*Y.1,(ah g ξ s).1)) _ t:=
    K.hasFDerivAt.prodMk o.hasFDerivAt
   have D:=((B.isBoundedBilinearMap.hasFDerivAt
    ((ah g ξ t).1ᴴ*Y.1,(ah g ξ t).1)).comp t z).hasDerivAt
   have heq:(B.isBoundedBilinearMap.deriv ((ah g ξ t).1ᴴ*Y.1,(ah g ξ t).1)) (((ou ℝ
         ((-ξ.1*(ah g ξ t).1ᴴ)*Y.1)).prod
        (ou ℝ ((ah g ξ t).1*ξ.1))) 1) =
      ((ah g ξ t).1ᴴ*Y.1)*((ah g ξ t).1*ξ.1) +((-ξ.1*(ah g ξ t).1ᴴ)*Y.1)*(ah g ξ t).1:=by
    change ((ah g ξ t).1ᴴ*Y.1)*((1:ℝ)•((ah g ξ t).1*ξ.1)) +
      ((1:ℝ)•((-ξ.1*(ah g ξ t).1ᴴ)*Y.1))*(ah g ξ t).1=_
    rw[one_smul,one_smul]
   exact heq ▸ D
  have w:((ah g ξ t).1ᴴ*Y.1)*((ah g ξ t).1*ξ.1) +((-ξ.1*(ah g ξ t).1ᴴ)*Y.1)*(ah g ξ t).1 =
    -(al ξ (bC (ah g ξ t)⁻¹ Y)).1:=by
   simp only[al,bC,jo,conjTranspose_conjTranspose];noncomm_ring
  exact w ▸ N
 have l:=L.hasFDerivAt.comp_hasDerivAt t e
 have w:L (-(al ξ (bC (ah g ξ t)⁻¹ Y)).1) = -(bf k (al ξ (bC (ah g ξ t)⁻¹ Y)):ℂ):=by rw[map_neg,<-d]
 refine(w ▸ l).congr_of_eventuallyEq (mh fun s=> ?_)
 dsimp only[oj];rw[d];congr 1;simp[bC,oC]
private lemma eg {o:b7 2} (L:av o) (hh:aL o) (hu:bc o=0) : ∃τ:b7 1,aq τ∧aL τ∧aS (b9 o)-o=bc τ ∧
    (∀(g:U4) (e:aa),τ g ![e]=∫ p:U4 × ℝ,o (ax (p.2•aX p.1)*g) ![bC g⁻¹ (aX p.1),e]
        ∂(bJ.prod (volume.restrict (o6 (0:ℝ) 1)))):=by
 let dg:Measure ℝ:=volume.restrict (o6 (0:ℝ) 1);let P:Measure (U4 × ℝ):=bJ.prod dg
 have hs:IsFiniteMeasure dg:=⟨by simp[dg]⟩;have ht:IsFiniteMeasure P:=inferInstance
 let K:U4 × ℝ->U4->aa->ℂ:=fun p g e=>o (ax (p.2•aX p.1)*g) ![bC g⁻¹ (aX p.1),e]
 let K':U4 × ℝ->U4->aa->aa->ℂ:=fun p g ξ e=>
  a5 ξ (fun u=>o u ![bC g⁻¹ (aX p.1),e]) (ax (p.2•aX p.1)*g) -
    o (ax (p.2•aX p.1)*g) ![al ξ (bC g⁻¹ (aX p.1)),e]
 have ea:∀x y z:aa,ml (![y,z]:Fin 2->aa) 0 x=![x,z]:=fun x y z=>by ext i;fin_cases i<;>rfl
 have e2:∀u cf ar b,o u ![cf+ar,b]=o u ![cf,b]+o u ![ar,b]:=fun u cf ar b=>by
  have h:=(o u).map_update_add ![ar,b] 0 cf ar;rwa[ea,ea,ea]at h
 have au:∀u (c:ℝ) a b,o u ![c•a,b]=(c:ℂ)*o u ![a,b]:=fun u c a b=>by
  have h:=(o u).map_update_smul ![a,b] 0 c a;rwa[ea,ea,mD]at h
 have bu:∀u (f:Fin 16->aa) b,o u ![∑ k:Fin 16,f k,b]=∑ k:Fin 16,o u ![f k,b]:=fun u f b=>by
  classical
  have:∀s:Finset (Fin 16),o u ![∑k∈s,f k,b]=∑k∈s,o u ![f k,b]:=fun s=>by
    induction s using nh with
    | empty=>
      simpa[show ml ![(0:aa),b] 0 (0:aa)=![0,b] from by
        ext i;fin_cases i<;>rfl]using(o u).map_update_smul ![(0:aa),b] 0 (0:ℝ) 0
    | insert a s ha ih=>simp[nu ha,e2,ih]
  exact this mI
 have H:∀p g e,K p g e =∑ k:Fin 16,(bf k (bC g⁻¹ (aX p.1)):ℂ) *
      o (ax (p.2•aX p.1)*g) ![bq k,e]:=fun p g e=>by
  dsimp only[K]
  conv_lhs=>rw[<-gT (bC g⁻¹ (aX p.1))]
  rw[bu];refine u3 fun k _=>au _ _ _ _
 have D:∀p g ξ e,K' p g ξ e =∑ k:Fin 16,((bf k (bC g⁻¹ (aX p.1)):ℂ) *
        a5 ξ (fun u=>o u ![bq k,e]) (ax (p.2•aX p.1)*g) -
      (bf k (al ξ (bC g⁻¹ (aX p.1))):ℂ) *o (ax (p.2•aX p.1)*g) ![bq k,e]):=fun p g ξ e=>by
  dsimp only[K']
  have h1:a5 ξ (fun u=>o u ![bC g⁻¹ (aX p.1),e]) (ax (p.2•aX p.1)*g) =
      ∑ k:Fin 16,(bf k (bC g⁻¹ (aX p.1)):ℂ) *a5 ξ (fun u=>o u ![bq k,e]) (ax (p.2•aX p.1)*g):=by
    have go:(fun u=>o u ![bC g⁻¹ (aX p.1),e]) =
        fun u=>∑ k:Fin 16,(bf k (bC g⁻¹ (aX p.1)):ℂ)*o u ![bq k,e]:=
      funext fun u=>by
        conv_lhs=>rw[<-gT (bC g⁻¹ (aX p.1))]
        rw[bu];refine u3 fun k _=>au _ _ _ _
    rw[go,k7 mI (f:=fun(k:Fin 16) (u:U4)=>(bf k (bC g⁻¹ (aX p.1)):ℂ)*o u ![bq k,e]) (fun k _=>(L
      ![bq k,e]).lr _)]
    refine u3 fun k _=>L.lv.lL (bf k (bC g⁻¹ (aX p.1)):ℂ) ![bq k,e] ξ _
  have h2:o (ax (p.2•aX p.1)*g) ![al ξ (bC g⁻¹ (aX p.1)),e] =
      ∑ k:Fin 16,(bf k (al ξ (bC g⁻¹ (aX p.1))):ℂ) *o (ax (p.2•aX p.1)*g) ![bq k,e]:=by
    conv_lhs=>rw[<-gT (al ξ (bC g⁻¹ (aX p.1)))]
    rw[bu];refine u3 fun k _=>au _ _ _ _
  rw[h1,h2,<-mK]
 have c2:∀V:U4,‖V.1‖ ≤ 4:=fun V=>by
  rw[ow];change ((mI.sup fun i:Fin 4=>∑ j:Fin 4,‖V.1 i j‖₊ : NNReal):ℝ)≤((4:NNReal):ℝ)
  rw[pH];refine rd fun i _=> ?_
  have fn:((V.1*V.1ᴴ) i i).re=1:=by rw[bB];simp
  have gt:∑ j:Fin 4,‖V.1 i j‖ ^ 2=1:=by
    rw[<-fn];simp only[mc,mx,qT];refine u3 fun j _=> ?_
    change ‖V.1 i j‖ ^ 2=(V.1 i j*starRingEnd ℂ (V.1 i j)).re;rw[nP,oS,pu]
  have hw:∀j:Fin 4,(‖V.1 i j‖₊ : ℝ)≤1:=fun j=>by
    have : ‖V.1 i j‖ ^ 2≤1:=by
      rw[<-gt];exact po (f:=fun l:Fin 4=> ‖V.1 i l‖ ^ 2) (fun l _=>sq_nonneg _) (mj j)
    change ‖V.1 i j‖ ≤ 1;nlinarith[u0 (V.1 i j)]
  exact_mod_cast (calc ∑ j:Fin 4,(‖V.1 i j‖₊ : ℝ)≤∑ _:Fin 4,(1:ℝ):=pJ fun j _=>hw j
    _ = 4:=by norm_num)
 let N:ℝ:=16*(1+16*mm);have T:∀(g h:U4),‖(bC g⁻¹ (aX h)).1‖ ≤ N:=fun g h=>by
  have fp:(g⁻¹:U4).1ᴴ=g.1:=by rw[jo,conjTranspose_conjTranspose]
  change ‖(g⁻¹:U4).1*(aX h).1*(g⁻¹:U4).1ᴴ‖ ≤ _;rw[fp];have hl:=(jx h).2
  have h1:=c2 g⁻¹;have h2:=c2 g;have hg:0≤1+16*mm:=by linarith[nJ]
  calc ‖(g⁻¹:U4).1*(aX h).1*g.1‖
      ≤ (‖(g⁻¹:U4).1‖ * ‖(aX h).1‖) * ‖g.1‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (u0 _))
    _ ≤ (4*(1+16*mm))*4:=
        mul_le_mul (mul_le_mul h1 hl (u0 _) (by norm_num)) h2 (u0 _) (by positivity)
    _ = N:=by dsimp[N];ring
 have Q:Measurable (fun p:U4 × ℝ=>ax (p.2•aX p.1)):=by
  have hx:Measurable (fun p:U4 × ℝ=>p.2•(aX p.1).1):=by
    have hg : @Measurable (U4 × ℝ) (Fin 4->Fin 4->ℂ) _ MeasurableSpace.pi (fun p=>p.2•(aX p.1).1):=
      measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>measurable_snd.smul
          (((aB i j).comp (tT:Continuous (nc:aa->_))).measurable.comp (eE.comp measurable_fst))
    have heq:iA=MeasurableSpace.pi:=
      (@Pi.borelSpace (Fin 4) (fun _=>Fin 4->ℂ) _ _ _ _ fun _=>inferInstance).measurable_eq.symm
    exact heq ▸ hg
  exact @dK (U4 × ℝ) (Matrix (Fin 4) (Fin 4) ℂ) _ _ iA jM _ _ _ _ (q3.borel_measurable.comp hx)
 have S:∀(k:Fin 16) (g:U4),Measurable (fun p:U4 × ℝ=>(bf k (bC g⁻¹ (aX p.1)):ℂ)):=fun k g=>by
  have g1:Continuous (fun e:aa=>(bf k e:ℂ)):=by
    simp only[bf];split_ifs
    · exact mu.comp (nI.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
    · exact mu.comp (nH.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
    · exact mu.comp (nI.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
  have g2:Continuous (bC g⁻¹):=nz ((continuous_const.mul tT).mul tS) _
  exact g1.measurable.comp (g2.measurable.comp (eE.comp measurable_fst))
 have Y:∀(k:Fin 16) (g:U4) (ξ:aa),Measurable (fun p:U4 × ℝ=>(bf k (al ξ (bC g⁻¹ (aX p.1))):ℂ)):=
  fun k g ξ=>by
    have g1:Continuous (fun e:aa=>(bf k (al ξ e):ℂ)):=by
      have hy:Continuous (al ξ):=nz ((continuous_const.mul tT).sub
          (continuous_subtype_val.mul tS)) _
      have hc:Continuous (fun w:aa=>(bf k w:ℂ)):=by
        simp only[bf];split_ifs
        · exact mu.comp (nI.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
        · exact mu.comp (nH.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
        · exact mu.comp (nI.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
      exact hc.comp hy
    have g2:Continuous (bC g⁻¹):=nz ((continuous_const.mul tT).mul tS) _
    exact g1.measurable.comp (g2.measurable.comp (eE.comp measurable_fst))
 have E:∀g e,Measurable (fun p=>K p g e):=fun g e=>by
  simp_rw[H]
  exact su mI fun k _=>
    (S k g).mul (((L _).continuous.comp (continuous_id.mul tS)).measurable.comp Q)
 have A:∀g ξ e,Measurable (fun p=>K' p g ξ e):=fun g ξ e=>by
  simp_rw[D];refine su mI fun k _=>Measurable.sub ?_ ?_
  · exact(S k g).mul ((((L _).lJ ξ).continuous.comp (continuous_id.mul tS)).measurable.comp Q)
  · exact(Y k g ξ).mul (((L _).continuous.comp (continuous_id.mul tS)).measurable.comp Q)
 have U:∀e,∃C:ℝ,0≤C∧∀p g,‖K p g e‖ ≤ C:=fun e=>by
  have i1:∀k:Fin 16,∃B:ℝ,∀u:U4,‖o u ![bq k,e]‖ ≤ B:=fun k=>by
    rcases isCompact_univ.exists_bound_of_continuousOn (L ![bq k,e]).continuous.continuousOn
      with⟨B,hB⟩
    exact⟨max B 0,fun u=>(hB u (mem_univ u)).trans (le_max_left _ _)⟩
  choose B hB using i1
  refine⟨∑ k:Fin 16,N*B k,pI fun k _=>mul_nonneg (by dsimp[N];linarith[nJ])
      ((u0 _).trans (hB k 1)),fun p g=> ?_⟩
  rw[H];refine(norm_sum_le _ _).trans (pJ fun k _=> ?_)
  rw[norm_mul,pj,qF]
  exact mul_le_mul ((fz _ _).trans (T g p.1)) (hB k _) (u0 _) (by dsimp[N];linarith[nJ])
 have G:∀ξ e,∃C:ℝ,0≤C∧∀p g,‖K' p g ξ e‖ ≤ C:=fun ξ e=>by
  have h3:∀k:Fin 16,∃B:ℝ,∀u:U4,‖a5 ξ (fun w=>o w ![bq k,e]) u‖ ≤ B:=fun k=>by
      rcases isCompact_univ.exists_bound_of_continuousOn
        ((L ![bq k,e]).lJ ξ).continuous.continuousOn with⟨B,hB⟩
      exact⟨max B 0,fun u=>(hB u (mem_univ u)).trans (le_max_left _ _)⟩
  have h4:∀k:Fin 16,∃B:ℝ,∀u:U4,‖o u ![bq k,e]‖ ≤ B:=fun k=>by
    rcases isCompact_univ.exists_bound_of_continuousOn
      (L ![bq k,e]).continuous.continuousOn with⟨B,hB⟩
    exact⟨max B 0,fun u=>(hB u (mem_univ u)).trans (le_max_left _ _)⟩
  choose B1 hB1 using h3
  choose B2 hB2 using h4
  have e3:0≤N:=by dsimp[N];linarith[nJ]
  refine⟨∑ k:Fin 16,(N*B1 k+2 * ‖ξ.1‖ * N*B2 k),pI fun k _=>add_nonneg
      (mul_nonneg e3 ((u0 _).trans (hB1 k 1)))
      (mul_nonneg (by positivity) ((u0 _).trans (hB2 k 1))),fun p g=> ?_⟩
  rw[D];refine(norm_sum_le _ _).trans (pJ fun k _=> ?_)
  refine(norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw[norm_mul,pj,qF];exact mul_le_mul ((fz _ _).trans (T g p.1)) (hB1 k _) (u0 _) e3
  · rw[norm_mul,pj,qF]
    have es : ‖(al ξ (bC g⁻¹ (aX p.1))).1‖ ≤ 2 * ‖ξ.1‖ * N:=by
      change ‖ξ.1*(bC g⁻¹ (aX p.1)).1-(bC g⁻¹ (aX p.1)).1*ξ.1‖ ≤ _
      have h1:=(norm_mul_le ξ.1 (bC g⁻¹ (aX p.1)).1).trans
        (mul_le_mul_of_nonneg_left (T g p.1) (u0 _))
      have h2:=(norm_mul_le (bC g⁻¹ (aX p.1)).1 ξ.1).trans
        (mul_le_mul_of_nonneg_right (T g p.1) (u0 _))
      linarith[norm_sub_le (ξ.1*(bC g⁻¹ (aX p.1)).1) ((bC g⁻¹ (aX p.1)).1*ξ.1)]
    exact mul_le_mul ((fz _ _).trans es) (hB2 k _) (u0 _) (by positivity)
 have ck:∀p g ξ e t,HasDerivAt (fun s:ℝ=>K p (ah g ξ s) e) (K' p (ah g ξ t) ξ e) t:=by
  intro p g ξ e t;simp_rw[H,D];refine mX fun k _=> ?_
  have d1:=gL k (aX p.1) ξ g t
  have d2:HasDerivAt (fun s:ℝ=>o (ax (p.2•aX p.1)*ah g ξ s) ![bq k,e])
      (a5 ξ (fun u=>o u ![bq k,e]) (ax (p.2•aX p.1)*ah g ξ t)) t:=by
    simpa only[ah,mul_assoc]using (L ![bq k,e]).lE (ax (p.2•aX p.1)*g) ξ t
  have dm:=d1.mul d2
  have heq : -(bf k (al ξ (bC (ah g ξ t)⁻¹ (aX p.1))):ℂ) *o (ax (p.2•aX p.1)*ah g ξ t) ![bq k,e] +
      (bf k (bC (ah g ξ t)⁻¹ (aX p.1)):ℂ) *a5 ξ (fun u=>o u ![bq k,e]) (ax (p.2•aX p.1)*ah g ξ t) =
      (bf k (bC (ah g ξ t)⁻¹ (aX p.1)):ℂ) *a5 ξ (fun u=>o u ![bq k,e]) (ax (p.2•aX p.1)*ah g ξ t) -
      (bf k (al ξ (bC (ah g ξ t)⁻¹ (aX p.1))):ℂ) *o (ax (p.2•aX p.1)*ah g ξ t) ![bq k,e]:=by ring
  exact heq ▸ dm
 let τ:b7 1:=fun g=>{
    toFun:=fun v=>∫ p,K p g (v 0) ∂P
    map_update_add':=fun v g3 x y=>by
      fin_cases g3
      rcases U x with⟨Cx,_,i2⟩;rcases U y with⟨Cy,_,iv⟩
      have h5:∀p,K p g (x+y)=K p g x+K p g y:=fun p=>by
        have e0:∀a b d:aa,ml (![a,b]:Fin 2->aa) 1 d=![a,d]:=fun a b d=>by ext i;fin_cases i<;>rfl
        have h:=(o (ax (p.2•aX p.1)*g)).map_update_add ![bC g⁻¹ (aX p.1),y] 1 x y;rwa[e0,e0,e0]at h
      simp only[sL,oM,mO,h5]
      exact integral_add ((integrable_const Cx).mono' (E g x).aestronglyMeasurable
          (mh fun p=>i2 p g))
        ((integrable_const Cy).mono' (E g y).aestronglyMeasurable (mh fun p=>iv p g))
    map_update_smul':=fun v g3 c x=>by
      fin_cases g3
      have k1:∀p,K p g (c•x)=c•K p g x:=fun p=>by
        have e0:∀a b d:aa,ml (![a,b]:Fin 2->aa) 1 d=![a,d]:=fun a b d=>by ext i;fin_cases i<;>rfl
        have h:=(o (ax (p.2•aX p.1)*g)).map_update_smul ![bC g⁻¹ (aX p.1),x] 1 c x
        rw[e0,e0,mD]at h;exact h
      simp only[sL,oM,mO,k1,integral_smul]
    map_eq_zero_of_eq':=fun _ i j _ k2=>by fin_cases i;fin_cases j;exact absurd rfl k2 }
 have c3:∀(v:Fin 1->aa) (ξ:aa) (g:U4) (t:ℝ),
    HasDerivAt (fun s:ℝ=>τ (ah g ξ s) v) (∫ p,K' p (ah g ξ t) ξ (v 0) ∂P) t:=by
  intro v ξ g t;rcases U (v 0) with⟨C0,_,g4⟩;rcases G ξ (v 0) with⟨C1,_,eb⟩
  exact(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=P) (bound:=fun _=>C1)
    (nN t zero_lt_one)
    (mh fun s=>(E (ah g ξ s) (v 0)).aestronglyMeasurable)
    ((integrable_const C0).mono' (E (ah g ξ t) (v 0)).aestronglyMeasurable (mh fun p=>g4 p _))
    (A (ah g ξ t) ξ (v 0)).aestronglyMeasurable
    (mh fun p s _=>eb p _)
    (integrable_const C1)
    (mh fun p s _=>ck p g ξ (v 0) s)).2
 have W:∀(v:Fin 1->aa) (ξ:aa) (g:U4),a5 ξ (fun h=>τ h v) g=∫ p,K' p g ξ (v 0) ∂P:=fun v ξ g=>by
  have hd:=(c3 v ξ g 0).deriv;rw[aO]at hd;exact hd
 have a3:aq τ:={
    cont:=fun v=>by
      rcases U (v 0) with⟨C0,_,g4⟩
      refine os (fun g=>(E g (v 0)).aestronglyMeasurable) (fun g=>mh fun p=>g4 p g)
        (integrable_const C0) (mh fun p=> ?_)
      simp_rw[H];refine u2 _ fun k _=>sT ?_ ?_
      · have hc:Continuous (fun w:aa=>(bf k w:ℂ)):=by
          simp only[bf];split_ifs
          · exact mu.comp (nI.comp
              ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
          · exact mu.comp (nH.comp
              ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
          · exact mu.comp (nI.comp
              ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
        refine hc.comp (nz ?_ _)
        exact(((tT:Continuous (nc:U4->Matrix (Fin 4) (Fin 4) ℂ)).comp continuous_inv).mul tS).mul
          (continuous_star.comp ((tT:Continuous (nc:U4->Matrix (Fin 4) (Fin 4) ℂ)).comp
            continuous_inv))
      · exact(L _).continuous.comp (continuous_const.mul tZ)
    lD:=fun v ξ g t=>by rw[W];exact c3 v ξ g t
    ls:=fun v ξ=>by
      simp_rw[W];rcases G ξ (v 0) with⟨C1,_,eb⟩
      refine os (fun g=>(A g ξ (v 0)).aestronglyMeasurable) (fun g=>mh fun p=>eb p g)
        (integrable_const C1) (mh fun p=> ?_)
      simp_rw[D]
      have e4:Continuous (fun g:U4=>bC g⁻¹ (aX p.1)):=
        nz ((((tT:Continuous (nc:U4->Matrix (Fin 4) (Fin 4) ℂ)).comp continuous_inv).mul
          tS).mul (continuous_star.comp ((tT:Continuous (nc:U4->Matrix (Fin 4) (Fin 4) ℂ)).comp
            continuous_inv))) _
      have ft:Continuous (al ξ):=nz
        ((continuous_const.mul (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))).sub
          ((tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ)).mul tS)) _
      have hj:∀k:Fin 16,Continuous (fun w:aa=>(bf k w:ℂ)):=fun k=>by
        simp only[bf];split_ifs
        · exact mu.comp (nI.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
        · exact mu.comp (nH.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
        · exact mu.comp (nI.comp ((aB _ _).comp (tT:Continuous (nc:aa->Matrix (Fin 4) (Fin 4) ℂ))))
      exact u2 _ fun k _=>(((hj k).comp e4).mul (((L _).lJ ξ).continuous.comp
          (continuous_const.mul tZ))).sub
        (((hj k).comp (ft.comp e4)).mul ((L _).continuous.comp (continuous_const.mul tZ)))
    lN:=fun v g c Z a1=>by
      simp only[W];have h6:∀p,K' p g (c•Z+a1) (v 0) =c•K' p g Z (v 0)+K' p g a1 (v 0):=fun p=>by
        simp only[K',cY (L _),fr,f7,e2,au,mD];ring
      simp_rw[h6];rcases G Z (v 0) with⟨C1,_,eb⟩;rcases G a1 (v 0) with⟨C2,_,ka⟩
      have kb:Integrable (fun p=>K' p g Z (v 0)) P:=
        (integrable_const C1).mono' (A g Z (v 0)).aestronglyMeasurable (mh fun p=>eb p g)
      have kp:Integrable (fun p=>K' p g a1 (v 0)) P:=
        (integrable_const C2).mono' (A g a1 (v 0)).aestronglyMeasurable (mh fun p=>ka p g)
      have hk:=integral_add (kb.smul c) kp;dsimp only[nv,mU]at hk;rw[hk,integral_smul] }
 have be:aL τ:=fun g v i hi=>by
  fin_cases i
  change ∫ p,K p g (v 0) ∂P=0;have h0:∀p,K p g (v 0)=0:=fun p=>hh _ _ 1 hi;simp[h0]
 refine⟨τ,a3,be,?_,fun _ _=>rfl⟩
 ext g v;rw[fu a3,W ![v 1] (v 0) g,W ![v 0] (v 1) g]
 change (b9 o) v-o g v =(∫ p,K' p g (v 0) (v 1) ∂P)-(∫ p,K' p g (v 1) (v 0) ∂P) -
    ∫ p,K p g (al (v 0) (v 1)) ∂P
 rcases G (v 0) (v 1) with⟨Ca,_,kv⟩;rcases G (v 1) (v 0) with⟨Cb,_,l1⟩
 rcases U (al (v 0) (v 1)) with⟨Cc,_,l2⟩
 have ia:Integrable (fun p=>K' p g (v 0) (v 1)) P:=
  (integrable_const Ca).mono' (A g (v 0) (v 1)).aestronglyMeasurable (mh fun p=>kv p g)
 have ib:Integrable (fun p=>K' p g (v 1) (v 0)) P:=
  (integrable_const Cb).mono' (A g (v 1) (v 0)).aestronglyMeasurable (mh fun p=>l1 p g)
 have ic:Integrable (fun p=>K p g (al (v 0) (v 1))) P:=
  (integrable_const Cc).mono' (E g (al (v 0) (v 1))).aestronglyMeasurable (mh fun p=>l2 p g)
 have hm:=(integral_sub ia ib).symm;have hn:=(integral_sub (ia.sub ib) ic).symm
 dsimp only[nD]at hm hn;rw[hm,hn]
 have ab:∀p:U4 × ℝ,K' p g (v 0) (v 1)-K' p g (v 1) (v 0)-K p g (al (v 0) (v 1)) =
    a5 (bC g⁻¹ (aX p.1)) (fun u=>o u ![v 0,v 1]) (ax (p.2•aX p.1)*g):=fun p=>by
  set e:=bC g⁻¹ (aX p.1);set u:=ax (p.2•aX p.1)*g;have h0:bc o u ![e,v 0,v 1]=0:=by rw[hu];rfl
  rw[jt L.lv]at h0;simp only[oT,oW,rI]at h0;have f1:∀a b,o u ![-a,b] = -o u ![a,b]:=fun a b=>by
    rw[show(-a:aa)=(-1:ℝ)•a from(neg_one_smul ℝ a).symm,au];push_cast;ring
  have lf:o u ![al (v 0) (v 1),e] = -o u ![e,al (v 0) (v 1)]:=by
    simpa[show ![e,al (v 0) (v 1)]∘nS (0:Fin 2) 1 =
      ![al (v 0) (v 1),e] from by ext i;fin_cases i<;>rfl]using
      (o u).map_swap ![e,al (v 0) (v 1)] (by norm_num:(0:Fin 2)≠1)
  dsimp only[K',K];rw[cy (v 0) e,cy (v 1) e,f1,f1];rw[lf]at h0;linear_combination -h0
 have df:=(ia.sub ib).sub ic
 rw[show(∫ a:U4 × ℝ,K' a g (v 0) (v 1)-K' a g (v 1) (v 0)-K a g (al (v 0) (v 1)) ∂P)=∫ a:U4 × ℝ,a5
   (bC g⁻¹ (aX a.1)) (fun u=>o u ![v 0,v 1]) (ax (a.2•aX a.1)*g) ∂P from integral_congr_ae (mh ab)]
 have e1:Integrable (fun a:U4 × ℝ=>a5 (bC g⁻¹ (aX a.1)) (fun u=>o u ![v 0,v 1])
      (ax (a.2•aX a.1)*g)) P:=
  df.congr (mh ab)
 rw[ri _ e1]
 have ev:∀h:U4,∫ s:ℝ,a5 (bC g⁻¹ (aX h)) (fun u=>o u ![v 0,v 1])
      (ax (s•aX h)*g) ∂dg=o (h*g) v-o g v:=fun h=>by
  let e:aa:=bC g⁻¹ (aX h);let γ:ℝ->ℂ:=fun s=>o (ax (s•aX h)*g) ![v 0,v 1]
  have c1:∀s:ℝ,ax (s•aX h)*g=ah g e s:=fun s=>by
    apply ni;change mB (s•(aX h).1)*g.1=g.1*mB (s•e.1)
    have hU:IsUnit g.1:=⟨⟨g.1,g.1ᴴ,bB g,bs g⟩,rfl⟩
    have ho:(↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)=g.1ᴴ:=by
      calc (↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)
          = (↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)*(g.1*g.1ᴴ):=by rw[bB,mul_one]
        _ = g.1ᴴ:=by
            rw[<-mg,show(↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)*g.1=1 from hU.unit.inv_val,one_mul]
    have hz:s•e.1=(↑hU.unit⁻¹:Matrix (Fin 4) (Fin 4) ℂ)*(s•(aX h).1)*g.1:=by
      rw[ho];have m0:e.1=g.1ᴴ*(aX h).1*g.1:=by simp[e,bC,oC]
      change s•e.1=_;rw[m0];ext a b;simp only[mH,mc,mD,md,mul_assoc,mul_left_comm,mul_comm];exact mE
    have h7:=Matrix.exp_units_conj' hU.unit (s•(aX h).1)
    have g0:mB (s•e.1) =g.1ᴴ*mB (s•(aX h).1)*g.1:=by rw[hz];simpa only[ho,rx,mg]using h7
    rw[g0,<-mg,<-mg,bB,one_mul]
  have m1:∀s∈ty (0:ℝ) 1,HasDerivAt γ (a5 e (fun u=>o u ![v 0,v 1]) (ax (s•aX h)*g)) s:=fun s _=>by
      have hd:=(L ![v 0,v 1]).lE g e s;rw[<-c1 s]at hd
      exact hd.congr_of_eventuallyEq (mh fun r=>by dsimp[γ];rw[c1 r])
  have mb:Continuous (fun s:ℝ=>a5 e (fun u=>o u ![v 0,v 1]) (ax (s•aX h)*g)):=by
    have he:(fun s:ℝ=>a5 e (fun u=>o u ![v 0,v 1]) (ax (s•aX h)*g)) =
        fun s:ℝ=>a5 e (fun u=>o u ![v 0,v 1]) (ah g e s):=by
      ext s;rw[c1 s]
    rw[he]
    have me:Continuous (ah g e):=nz (continuous_const.mul (q3.comp (continuous_id.smul tS))) _
    exact((L ![v 0,v 1]).lJ e).continuous.comp me
  have h9:∫ s:ℝ,a5 e (fun u=>o u ![v 0,v 1]) (ax (s•aX h)*g) ∂dg =
      ∫ s in (0:ℝ)..1,a5 e (fun u=>o u ![v 0,v 1]) (ax (s•aX h)*g):=by
    rw[ns (by norm_num:(0:ℝ)≤1)]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
  rw[show(∫ s:ℝ,a5 (bC g⁻¹ (aX h)) (fun u=>o u ![v 0,v 1]) (ax (s•aX h)*g) ∂dg) =
      ∫ s in (0:ℝ)..1,a5 e (fun u=>o u ![v 0,v 1]) (ax (s•aX h)*g) from h9,
    n4 m1 (mb.intervalIntegrable 0 1)]
  have hv:(![v 0,v 1]:Fin 2->aa)=v:=by ext i;fin_cases i<;>rfl
  dsimp only[γ];have mp:ax 0=1:=ni (by change mB 0=1;simp)
  rw[one_smul,(jx h).1,zero_smul,mp,one_mul,hv]
 simp_rw[ev]
 have hb:Integrable (fun x:U4=>(o (x*g)) v) bJ:=Continuous.integrable_of_hasCompactSupport
    ((L v).continuous.comp (continuous_id.mul tS))
    (n3 _)
 have hf:(∫ x:U4,(o (x*g)) v-(o g) v ∂bJ) =(∫ x:U4,(o (x*g)) v ∂bJ)-∫ _:U4,(o g) v ∂bJ:=
  integral_sub hb (integrable_const ((o g) v))
 rw[hf,d4 (L v).continuous g,MeasureTheory.integral_const,
  show bJ.real pR=1 by simp[Measure.real,measure_univ],one_smul,
  aZ (fun w=>(L w).continuous) v]
private def ba(c:ℂ):bV 0:=AlternatingMap.constOfIsEmpty ℝ aa (Fin 0) c
private lemma cP(c:ℂ)(v:Fin 0->aa):ba c v=c:=rfl
private def aj:Type:=(k:Fin 7)->b7 (2*k.1)
private def gU:aj:=fun _=>0
private def bh:aj:=fun k=>if hk : k.1=0 then ac (by omega) (aS (ba 1)) else 0
private def fk(α c:aj):aj:=fun k=>α k+c k
private def l9(α:aj):aj:=fun k=> -α k
private def la(α c:aj):aj:=fun k=>α k-c k
private def kS(c:ℂ)(α:aj):aj:=fun k=>c•α k
private def bg(α c:aj):aj:=fun k g=>∑ p:Fin (k.1+1),ai (by omega:2*p.1+2*(k.1-p.1)=2*k.1)
 (a4 (α ⟨p.1,by omega⟩ g) (c ⟨k.1-p.1,by omega⟩ g))
private lemma gC{a b c:ℕ}(d:a=b)(e:b=c)(ω:bV a) : ai e (ai d ω)=ai (d.trans e) ω:=by
 subst d;subst e;rfl
private lemma j6{a b:ℕ}(h:a=b)(ω₁ ω₂:bV a) : ai h (ω₁+ω₂)=ai h ω₁+ai h ω₂:=by subst h;rfl
private lemma eo{a b:ℕ}(h:a=b)(c:ℂ)(ω:bV a) : ai h (c•ω)=c•ai h ω:=by subst h;rfl
private lemma cd{a b:ℕ}(h:a=b):ai h (0:bV a)=0:=by subst h;rfl
private lemma cQ {c d e g r:ℕ} (h:c=d) (l:e=g) (s:d+g=r) (α:bV c) (o:bV e) :
  ai s (a4 (ai h α) (ai l o)) =ai (by omega) (a4 α o):=by
 subst h;subst l;rfl
private lemma jN(a b c:aj) : bg (bg a b) c=bg a (bg b c):=
 funext fun k=>funext fun g=>by
  ext v;dsimp only[bg];simp only[a0]
  let T:Finset (ℕ × ℕ):=(oa (k.1+1)×ˢoa (k.1+1)).filter (fun d=>d.1+d.2≤k.1)
  let term:(d:ℕ × ℕ)->d.1+d.2≤k.1->ℂ:=fun d H=>ai (by omega:2*d.1+(2*d.2+2*(k.1-d.1-d.2))=2*k.1)
    (a4 (a ⟨d.1,by omega⟩ g) (a4 (b ⟨d.2,by omega⟩ g) (c ⟨k.1-d.1-d.2,by omega⟩ g))) v
  have K:(∑ m:Fin (k.1+1),ai (by omega:2*m.1+2*(k.1-m.1)=2*k.1)
     (a4 (bg a b ⟨m.1,by omega⟩ g) (c ⟨k.1-m.1,by omega⟩ g)) v) =
    ∑d∈T.attach,term d.1 (o2.mp d.2).2:=by
   have o:∀m:Fin (k.1+1),ai (by omega:2*m.1+2*(k.1-m.1)=2*k.1)
       (a4 (bg a b ⟨m.1,by omega⟩ g) (c ⟨k.1-m.1,by omega⟩ g)) v =
     ∑ p:Fin (m.1+1),term (p.1,m.1-p.1) (by omega):=fun m=>by
    have w:∀(n:ℕ) (f:Fin n->bV (2*m.1)) (z:bV (2*(k.1-m.1))),
       a4 (∑ i:Fin n,f i) z=∑ i:Fin n,a4 (f i) z:=fun n f z=>by
     induction n with
     | zero=>simp[ao]
     | succ n ih=>simp[pl,da,ih]
    change ai _ (a4 (∑ p:Fin (m.1+1),_) _) v=_;rw[w,a7,a0];refine u3 fun p _=> ?_
    have A:=cQ (by omega:2*p.1+2*(m.1-p.1)=2*m.1) (rfl:2*(k.1-m.1)=2*(k.1-m.1))
     (by omega:2*m.1+2*(k.1-m.1)=2*k.1)
     (a4 (a ⟨p.1,by omega⟩ g) (b ⟨m.1-p.1,by omega⟩ g)) (c ⟨k.1-m.1,by omega⟩ g)
    have D:=tU (ai (by omega:2*p.1+(2*(m.1-p.1)+2*(k.1-m.1))=2*k.1))
     (en (a ⟨p.1,by omega⟩ g) (b ⟨m.1-p.1,by omega⟩ g) (c ⟨k.1-m.1,by omega⟩ g))
    rw[gC]at D;have E:=tU (fun ω=>ω v) (A.trans D);dsimp only[a7]at E
    exact E.trans (by
     dsimp only[term];have r:k.1-p.1-(m.1-p.1)=k.1-m.1:=by omega
     have s:∀(n:ℕ) (hn:n=k.1-m.1) (L:n<7) (hl:2*p.1+(2*(m.1-p.1)+2*n)=2*k.1),
        (ai hl (a4 (a ⟨p.1,by omega⟩ g) (a4 (b ⟨m.1-p.1,by omega⟩ g) (c ⟨n,L⟩ g)))) v =
        (a4 (a ⟨p.1,by omega⟩ g) (a4 (b ⟨m.1-p.1,by omega⟩ g) (c ⟨k.1-m.1,by omega⟩ g))) (v∘tQ (show
          2*p.1+(2*(m.1-p.1)+2*(k.1-m.1))=2*k.1 by have :=p.2;have :=m.2;omega)):=by
       rintro n rfl _ _;rfl
     exact(s (k.1-p.1-(m.1-p.1)) r _ _).symm)
   simp_rw[o]
   refine(sY mI (fun m:Fin (k.1+1)=>(mI:Finset (Fin (m.1+1))))
    (fun m p=>term (p.1,m.1-p.1) (by have :=p.2;have :=m.2;omega))).trans ?_
   refine tm (fun x _=>⟨(x.2.1,x.1.1-x.2.1),o2.mpr ⟨sS.mpr
       ⟨nV.mpr (by omega),nV.mpr (by omega)⟩,by omega⟩⟩)
    (fun _ _=>mj _)
    (fun e _ l _ B=>by
     have h:=tU nc B;simp only[Prod.mk.injEq]at h
     have G:e.1=l.1:=by ext;have :=e.2.2;have :=l.2.2;omega
     cases e;cases l;dsimp at G h;subst G
     congr;exact nm h.1)
    (fun y _=>by
     rcases y with⟨⟨p,q⟩,hy⟩;have t:p+q≤k.1:=(o2.mp hy).2
     refine⟨⟨⟨p+q,by omega⟩,⟨p,show p< p+q+1 by omega⟩⟩,mj _,?_⟩
     apply ni;simp)
    (fun _ _=>rfl)
  have N:(∑ p:Fin (k.1+1),ai (by omega:2*p.1+2*(k.1-p.1)=2*k.1)
     (a4 (a ⟨p.1,by omega⟩ g) (bg b c ⟨k.1-p.1,by omega⟩ g)) v) =
    ∑d∈T.attach,term d.1 (o2.mp d.2).2:=by
   have o:∀p:Fin (k.1+1),ai (by omega:2*p.1+2*(k.1-p.1)=2*k.1)
       (a4 (a ⟨p.1,by omega⟩ g) (bg b c ⟨k.1-p.1,by omega⟩ g)) v =
     ∑ q:Fin (k.1-p.1+1),term (p.1,q.1) (by omega):=fun p=>by
    have w:∀(n:ℕ) (α:bV (2*p.1)) (f:Fin n->bV (2*(k.1-p.1))),
       a4 α (∑ i:Fin n,f i)=∑ i:Fin n,a4 α (f i):=fun n α f=>by
     induction n with
     | zero=>simp[am]
     | succ n ih=>simp[pl,cA,ih]
    change ai _ (a4 _ (∑ q:Fin (k.1-p.1+1),_)) v=_;rw[w,a7,a0];refine u3 fun q _=> ?_
    have A:=cQ (rfl:2*p.1=2*p.1) (by omega:2*q.1+2*(k.1-p.1-q.1)=2*(k.1-p.1))
     (by omega:2*p.1+2*(k.1-p.1)=2*k.1)
     (a ⟨p.1,by omega⟩ g)
     (a4 (b ⟨q.1,by omega⟩ g) (c ⟨k.1-p.1-q.1,by omega⟩ g))
    exact tU (fun ω=>ω v) A
   simp_rw[o]
   refine(sY mI (fun p:Fin (k.1+1)=>(mI:Finset (Fin (k.1-p.1+1))))
    (fun p q=>term (p.1,q.1) (by have :=p.2;have :=q.2;omega))).trans ?_
   refine tm (fun x _=>⟨(x.1.1,x.2.1),o2.mpr ⟨sS.mpr
       ⟨nV.mpr (by omega),nV.mpr (by omega)⟩,by omega⟩⟩)
    (fun _ _=>mj _)
    (fun e _ l _ B=>by
     have h:=tU nc B;simp only[Prod.mk.injEq]at h
     cases e;cases l;dsimp at h;have P:=nm h.1;subst P;congr;exact nm h.2)
    (fun y _=>by
     rcases y with⟨⟨p,q⟩,hy⟩;have t:p+q≤k.1:=(o2.mp hy).2
     exact⟨⟨⟨p,by omega⟩,⟨q,show q< k.1-p+1 by omega⟩⟩,mj _,rfl⟩)
    (fun _ _=>rfl)
  exact K.trans N.symm
private lemma iB(a b c:aj) : bg a (fk b c)=fk (bg a b) (bg a c):=
 funext fun k=>funext fun g=>pt fun v=>by
  dsimp only[fk];rw[nv,ms];dsimp only[bg];rw[a0,a0,a0, <-mq];refine u3 fun p _=> ?_
  dsimp only[fk,nv];rw[cA,j6,ms]
private lemma ik(a b c:aj) : bg (fk a b) c=fk (bg a c) (bg b c):=
 funext fun k=>funext fun g=>pt fun v=>by
  dsimp only[fk];rw[nv,ms];dsimp only[bg];rw[a0,a0,a0, <-mq];refine u3 fun p _=> ?_
  dsimp only[fk,nv];rw[da,j6,ms]
private lemma jO(a:aj):bg gU a=gU:=
 funext fun k=>funext fun g=>mz fun p _=>by change ai _ (a4 0 _)=0;rw[ao,cd]
private lemma jP(a:aj):bg a gU=gU:=
 funext fun k=>funext fun g=>mz fun p _=>by change ai _ (a4 _ 0)=0;rw[am,cd]
private lemma kc(a:aj):bg bh a=a:=funext fun k=>funext fun g=>by
 change ∑ p:Fin (k.1+1),_=a k g;rw[mw 0]
 · change ai (zero_add (2*k.1)) (a4 (ba 1) (a k g))=a k g;rw[bE,cP,one_smul]
 · intro p _ c;have d:p.1≠0:=fun h=>c (nm h);have e:bh ⟨p.1,by omega⟩ g=0:=by simp[bh,d]
   change ai _ (a4 (bh ⟨p.1,by omega⟩ g) _)=0;rw[e,ao,cd]
 · intro h;exact absurd (mj 0) h
private lemma kd(a:aj):bg a bh=a:=funext fun k=>funext fun g=>by
 change ∑ p:Fin (k.1+1),_=a k g;rw[mw ⟨k.1,by omega⟩]
 · have c:∀(m:Fin 7) (o:m.1=0) (len:2*k.1+2*m.1=2*k.1),ai len (a4 (a k g) (bh m g))=a k g:=by
    rintro⟨mv,r⟩ o len;subst o;change ai (add_zero (2*k.1)) (a4 (a k g) (ba 1))=a k g
    rw[di,cP,one_smul]
   exact c ⟨k.1-k.1,by omega⟩ (tH k.1) _
 · intro p _ d;have s:=p.2;have e:k.1-p.1≠0:=by intro h;apply d;apply nm;dsimp;omega
   have l:bh ⟨k.1-p.1,by omega⟩ g=0:=by simp[bh,e]
   change ai _ (a4 _ (bh ⟨k.1-p.1,by omega⟩ g))=0;rw[l,am,cd]
 · intro h;exact absurd (mj _) h
private lemma jQ(a b:aj):bg a b=bg b a:=funext fun k=>funext fun g=>by
 change ∑ p:Fin (k.1+1),_=∑ q:Fin (k.1+1),_
 let rev:Fin (k.1+1) ≃ Fin (k.1+1):={
   toFun:=fun p=>⟨k.1-p.1,by omega⟩
   invFun:=fun q=>⟨k.1-q.1,by omega⟩
   left_inv:=fun p=>by ext;simp;omega
   right_inv:=fun q=>by ext;simp;omega }
 rw[<-nw rev];refine u3 fun q _=> ?_
 have d:k.1-(k.1-q.1)=q.1:=by omega
 have r:(⟨k.1-(rev q).1,by omega⟩:Fin 7)=⟨q.1,by omega⟩:=nm d
 have e:=fs ⟨(rev q).1,by dsimp[rev];omega⟩ (a ⟨(rev q).1,by omega⟩ g) (b ⟨q.1,by omega⟩ g)
 have o:(rev q).1=k.1-q.1:=rfl;have c:2*q.1+2*(rev q).1=2*k.1:=by rw[o];omega
 have l:ai c (ai (add_comm (2*(rev q).1) (2*q.1))
    (a4 (a ⟨(rev q).1,by omega⟩ g) (b ⟨q.1,by omega⟩ g))) =
   ai c (a4 (b ⟨q.1,by omega⟩ g) (a ⟨(rev q).1,by omega⟩ g)):=by
  rw[e]
 rw[gC]at l
 have h:∀(m:Fin 7) (hm:m.1=q.1) (len:2*(rev q).1+2*m.1=2*k.1),
   ai len (a4 (a ⟨(rev q).1,by omega⟩ g) (b m g)) =
   ai (by have :=q.2;omega) (a4 (b ⟨q.1,by omega⟩ g) (a ⟨(rev q).1,by omega⟩ g)):=by
  rintro⟨mv,s⟩ (hm:mv=q.1) len;subst hm;exact l
 exact h ⟨k.1-(rev q).1,by omega⟩ d _
private instance:CommRing aj where
 add:=fk
 add_assoc a b c:=funext fun k=>add_assoc (a k) (b k) (c k)
 zero:=gU
 zero_add a:=funext fun k=>zero_add (a k)
 add_zero a:=funext fun k=>add_zero (a k)
 nsmul n a:=fun k=>n•a k
 nsmul_zero a:=funext fun k=>zero_nsmul (a k)
 nsmul_succ n a:=funext fun k=>succ_nsmul (a k) n
 neg:=l9
 sub:=la
 sub_eq_add_neg a b:=funext fun k=>sub_eq_add_neg (a k) (b k)
 zsmul n a:=fun k=>n•a k
 zsmul_zero' a:=funext fun k=>zero_zsmul (a k)
 zsmul_succ' n a:=funext fun k=>qc n (a k)
 zsmul_neg' n a:=funext fun k=>qh n (a k)
 neg_add_cancel a:=funext fun k=>neg_add_cancel (a k)
 add_comm a b:=funext fun k=>add_comm (a k) (b k)
 one:=bh
 mul:=bg
 left_distrib:=iB
 right_distrib:=ik
 zero_mul:=jO
 mul_zero:=jP
 mul_assoc:=jN
 one_mul:=kc
 mul_one:=kd
 mul_comm:=jQ
private instance:Module ℂ aj where
 smul:=kS
 one_smul a:=funext fun k=>one_smul ℂ (a k)
 mul_smul c₁ c₂ a:=funext fun k=>mul_smul c₁ c₂ (a k)
 smul_zero c:=funext fun _=>smul_zero c
 smul_add c a b:=funext fun k=>smul_add c (a k) (b k)
 add_smul c₁ c₂ a:=funext fun k=>add_smul c₁ c₂ (a k)
 zero_smul a:=funext fun k=>zero_smul ℂ (a k)
private instance:Algebra ℂ aj:=Algebra.ofModule (fun c a b=>funext fun k=>funext fun g=>by
  ext v;change (∑ p:Fin (k.1+1),(_:bV _)) v=c*(∑ p:Fin (k.1+1),(_:bV _)) v;simp only[a0,md]
  refine u3 fun p _=> ?_
  change ai _ (a4 (c•a _ g) (b _ g)) v=_;rw[cB,eo];rfl)
 (fun c a b=>funext fun k=>funext fun g=>by
  ext v;change (∑ p:Fin (k.1+1),(_:bV _)) v=c*(∑ p:Fin (k.1+1),(_:bV _)) v;simp only[a0,md]
  refine u3 fun p _=> ?_
  change ai _ (a4 (a _ g) (c•b _ g)) v=_;rw[ct,eo];rfl)
private def bk(α:aj):Prop:=∀k:Fin 7,av (α k)∧aL (α k)∧bc (α k)=0
private lemma dv:bk 0:=fun _=>⟨cz 0,fun _ _ _ _=>rfl,by
 change bc (aS 0)=0;rw[cC,gP];rfl⟩
private lemma dM:bk 1:=fun k=>by
 change av (bh k)∧aL (bh k)∧bc (bh k)=0;simp only[bh];split_ifs with hk
 · refine⟨(cz _).cast _,(gj _).cast _,?_⟩
   rw[cu,cC,show dx (ba 1)=0 from rfl];rfl
 · exact dv k
private lemma bk.add{α e:aj}(c:bk α)(d:bk e):bk (α+e):=fun k=>
 ⟨(c k).1.add (d k).1,(c k).2.1.add (d k).2.1,by
  change bc (α k+e k)=0;rw[gQ (c k).1.lv (d k).1.lv,(c k).2.2,(d k).2.2,add_zero]⟩
private lemma bk.smul(c:ℂ){α:aj}(d:bk α):bk (c•α):=fun k=>⟨(d k).1.smul c,(d k).2.1.smul c,by
 change bc (c•α k)=0;rw[dH c (d k).1.lv,(d k).2.2,smul_zero]⟩
private lemma bk.neg{α:aj}(c:bk α):bk (-α):=by
 have h : -α=(-1:ℂ)•α:=funext fun k=>by ext g v;change -(α k g v)=(-1:ℂ)*α k g v;ring
 rw[h];exact c.smul (-1:ℂ)
private lemma bk.sub{α e:aj}(c:bk α)(d:bk e):bk (α-e):=by rw[sub_eq_add_neg];exact c.add d.neg
private lemma bk.mul{α e:aj}(c:bk α)(d:bk e):bk (α*e):=fun k=>by
 refine⟨av.sum mI fun p _=>((c _).1.m4 (d _).1).cast _,
  aL.sum mI fun p _=>((c _).2.1.m4 (d _).2.1).cast _,?_⟩
 let h:Fin (k.1+1)->b7 (2*k.1):=fun p=>
  ac (show 2*p.1+2*(k.1-p.1)=2*k.1 by have :=p.2;omega)
   (d3 (α ⟨p.1,by have :=p.2;omega⟩) (e ⟨k.1-p.1,by omega⟩))
 change bc (fun g=>∑ p:Fin (k.1+1),h p g)=0
 rw[iz (ω:=h) mI fun p _=>((c _).1.lv.m4 (d _).1.lv).cast _];ext g v;rw[a0];refine mz fun p _=> ?_
 rw[cu,gi (c _).1.lv (d _).1.lv,(c _).2.2,(d _).2.2];simp[ac,a7,d3,ao,am]
private lemma bk.pow{α:aj}(c:bk α)(n:ℕ):bk (α^n):=by
 induction n with
 | zero=>simpa using dM
 | succ n ih=>rw[pow_succ];exact ih.mul c
private def b1(α c:aj):Prop:=bk α∧bk c ∧∀k:Fin 7,if hk : k.1=0 then α k=c k
 else ∃d:b7 (2*k.1-1),aq d∧aL d ∧α k-c k=ac (by omega) (bc d)
private lemma b1.refl{α:aj}(c:bk α):b1 α α:=⟨c,c,fun k=>by
 split_ifs
 · rfl
 · refine⟨aS 0,dp 0,fun _ _ _ _=>rfl,?_⟩
   rw[sub_self,cC,gP];rfl⟩
private lemma b1.symm{α d:aj}(h:b1 α d):b1 d α:=⟨h.2.1,h.1,fun k=>by
 have c:=h.2.2 k;split_ifs at c ⊢
 · exact c.symm
 · rcases c with⟨σ,e,l,heq⟩;refine⟨-σ,e.neg,l.neg,?_⟩
   have o : -σ=(-1:ℂ)•σ:=by ext;simp
   rw[o,dH (-1) e];ext g v;have :=tU (fun ω=>ω g v) heq;simp only[nD,mG,ac,a7,mU,mf,tW]at this ⊢
   linear_combination -this⟩
private lemma b1.trans{α r s:aj}(t:b1 α r)(w:b1 r s) : b1 α s:=⟨t.1,w.2.1,fun k=>by
 have l:=t.2.2 k;have o:=w.2.2 k;split_ifs at l o ⊢
 · exact l.trans o
 · rcases l with⟨c,d1,e,e1⟩;rcases o with⟨d,d2,h,e2⟩;refine⟨c+d,d1.add d2,e.add h,?_⟩
   rw[gQ d1 d2];ext g v;have y:=tU (fun ω=>ω g v) e1;have z:=tU (fun ω=>ω g v) e2
   simp only[nD,nv,mG,ms,ac,a7]at y z ⊢;linear_combination y+z⟩
private lemma b1.add{c d e h:aj}(r:b1 c d)(s:b1 e h) : b1 (c+e) (d+h):=
 ⟨r.1.add s.1,r.2.1.add s.2.1,fun k=>by
  have y:=r.2.2 k;have z:=s.2.2 k;split_ifs at y z ⊢
  · change c k+e k=d k+h k;rw[y,z]
  · rcases y with⟨l,d1,t,e1⟩;rcases z with⟨o,d2,w,e2⟩;refine⟨l+o,d1.add d2,t.add w,?_⟩
    rw[gQ d1 d2];ext g v;have A:=tU (fun ω=>ω g v) e1;have B:=tU (fun ω=>ω g v) e2
    change (c k g v+e k g v)-(d k g v+h k g v)=_;simp only[nD,nv,mG,ms,ac,a7]at A B ⊢
    linear_combination A+B⟩
private lemma b1.smul(c:ℂ){α d:aj}(h:b1 α d):b1 (c•α) (c•d):=⟨h.1.smul c,h.2.1.smul c,fun k=>by
 have e:=h.2.2 k;split_ifs at e ⊢
 · change c•α k=c•d k;rw[e]
 · rcases e with⟨o,l,r,s⟩;refine⟨c•o,l.smul c,r.smul c,?_⟩
   rw[dH c l];ext g v;have a:=tU (fun ω=>ω g v) s;change c*α k g v-c*d k g v=_
   simp only[nD,mU,mG,mf,tW,ac,a7]at a ⊢;linear_combination c*a⟩
private lemma b1.mul_right{c d:aj}(r:b1 c d){s:aj}(h:bk s) : b1 (c*s) (d*s):=by
 refine⟨r.1.mul h,r.2.1.mul h,fun k=> ?_⟩
 split_ifs with hk0
 · have N:k=0:=nm hk0;subst N;have G:c 0=d 0:=by simpa using r.2.2 0
   ext g v;change (∑ p:Fin 1,(_:bV _)) v=(∑ p:Fin 1,(_:bV _)) v;simp[G]
 ·
   have D:∀p:Fin k.1,∃H:b7 (2*k.1-1),aq H∧aL H ∧
     ac (show 2*(p.1+1)+2*(k.1-(p.1+1))=2*k.1 by have :=p.2;omega)
      (let q:Fin 7:=⟨p.1+1,by omega⟩;d3 (c q-d q)
       (s ⟨k.1-(p.1+1),by omega⟩)) =
     ac (show(2*k.1-1)+1=2*k.1 by omega) (bc H):=fun p=>by
    have K:=r.2.2 ⟨p.1+1,by omega⟩;simp only[oh,↓reduceDIte]at K;rcases K with⟨e,l,t,y⟩
    let o:(2*(p.1+1)-1)+2*(k.1-(p.1+1))=2*k.1-1:=by omega
    refine⟨ac o (d3 e (s ⟨k.1-(p.1+1),by omega⟩)),
     (l.m4 (h _).1.lv).cast o,(t.m4 (h _).2.1).cast o,?_⟩
    rw[cu,gi l (h _).1.lv,(h _).2.2];ext g v;dsimp only;rw[y]
    have P:=cQ (by omega:(2*(p.1+1)-1)+1=2*(p.1+1)) (rfl:2*(k.1-(p.1+1))=2*(k.1-(p.1+1)))
     (by have :=p.2;omega:2*(p.1+1)+2*(k.1-(p.1+1))=2*k.1)
     (bc e g) (s ⟨k.1-(p.1+1),by omega⟩ g)
    have A:=tU (fun ω=>ω v) P;have E:(a4 (e g) ((0:b7 (2*(k.1-(p.1+1))+1)) g))=0:=am _
    simp only[ac,a7,d3,nv,mU,E,smul_zero,add_zero,mT]at A ⊢;exact A
   choose B hσs using D
   refine⟨fun g=>∑ p:Fin k.1,B p g,aq.sum mI fun p _=>(hσs p).1,aL.sum mI fun p _=>(hσs p).2.1,?_⟩
   rw[iz mI fun p _=>(hσs p).1];ext g v
   change (bg c s k g) v-(bg d s k g) v =(∑ p:Fin k.1,bc (B p) g) (v∘tQ _);simp only[bg,a0,<-mK]
   rw[Fin.sum_univ_succ];have G:c 0=d 0:=by simpa using r.2.2 0
   have Q:∀(z w:Fin 7) (hz0:z=0) (hl:2*z.1+2*w.1=2*k.1),(ai hl (a4 (c z g) (s w g))) v -
     (ai hl (a4 (d z g) (s w g))) v=0:=by
    rintro z w rfl hl;rw[G,sub_self]
   rw[Q ⟨(0:Fin (k.1+1)).1,by omega⟩ ⟨k.1-(0:Fin (k.1+1)).1,by omega⟩ rfl _,zero_add]
   refine u3 fun p _=> ?_
   have L:=tU (fun ω=>ω g v) (hσs p).2.2;simp only[ac,a7,d3,nD,fI,mG]at L;exact L
private lemma b1.mul{g c d e:aj}(h:b1 g c)(l:b1 d e) : b1 (g*d) (c*e):=(h.mul_right l.1).trans (by
 rw[mul_comm c d,mul_comm c e];exact l.mul_right h.2.1)
private lemma b1.pow{α c:aj}(h:b1 α c)(n:ℕ):b1 (α^n) (c^n):=by
 induction n with
 | zero=>simpa using b1.refl dM
 | succ n ih=>rw[pow_succ];exact ih.mul h
private def bS(c:b7 2):aj:=fun k=>if hk0 : k.1=0 then ac (by omega) (aS (ba 1))
 else if hk1 : k.1=1 then ac (by omega) c
 else 0
private def cn(ω:bV 2):aj:=bS (aS ω)
private lemma gD{c:b7 2}(d:av c)(e:aL c)(g:bc c=0) : bk (bS c):=fun k=>by
 simp only[bS];split_ifs with h0 h1
 · refine⟨(cz _).cast _,(gj _).cast _,?_⟩
   rw[cu,cC,show dx (ba 1)=0 from rfl];rfl
 · refine⟨d.cast _,e.cast _,?_⟩
   rw[cu,g];rfl
 · exact dv k
private lemma ji{ω:bV 2}(c:aU ω)(d:dx ω=0) : bk (cn ω):=gD (cz ω) (i8 c) (by rw[cC,d];rfl)
private lemma g9 {c:b7 2} (l:av c) (r:aL c) (s:bc c=0):b1 (bS c) (cn (b9 c)):=by
 have d:=gD l r s
 have e:=ji (r.lg (fun v=>(l v).continuous))
   (by rw[<-dy l.lv,s];ext v;exact(aZ (ω:=(0:b7 3)) (fun _=>tS) v).trans (by simp))
 refine⟨d,e,fun k=> ?_⟩
 split_ifs with h0
 · simp[bS,cn,h0]
 · by_cases t:k.1=1
   · have y:k=1:=nm t;subst y;rcases eg l r s with⟨h,w,o,heq,_⟩;refine⟨-h,w.neg,o.neg,?_⟩
     have z : -h=(-1:ℂ)•h:=by ext;simp
     rw[z,dH (-1) w];ext g v;have a:=tU (fun ω=>ω g v) heq;change c g v-(b9 c) v=(-1:ℂ)*bc h g v
     change (b9 c) v-c g v=bc h g v at a;linear_combination -a
   · refine⟨aS 0,dp 0,fun _ _ _ _=>rfl,?_⟩
     simp only[bS,cn,dif_neg h0,dif_neg t,sub_self,cC,gP];rfl
private abbrev dk:=(j:Fin 6)->b7 (2*(j.1+1))
private def ga(s:dk):Prop:=∀j:Fin 6,av (s j)∧aL (s j)∧bc (s j)=0
private def ag(s:dk):aj:=fun k=>if hk : k.1=0 then 0
 else ((-1:ℂ)^(k.1-1))•ac (show 2*(k.1-1+1)=2*k.1 by omega) (s ⟨k.1-1,by omega⟩)
private lemma eH{s:dk}(d:ga s):bk (ag s):=fun k=>by
 simp only[ag];split_ifs with hk
 · exact dv k
 · rcases d ⟨k.1-1,by omega⟩ with⟨c,e,g⟩;refine⟨(c.cast _).smul _,(e.cast _).smul _,?_⟩
   rw[dH _ (c.lv.cast _),cu,g]
   ext;simp[ac,a7]
private lemma iC(c d:dk) : ag (fun j=>c j+d j)=ag c+ag d:=by
 funext k;change ag _ k=ag c k+ag d k;simp only[ag];split_ifs with hk
 · simp
 · ext g v;simp[ac,a7,mul_add]
private def d7(s:dk):(k:ℕ)->k<7->b7 (2*k)
 | 0,_=>aS (ba 1)
 | k+1,hk=>
   ((k+1:ℕ):ℂ)⁻¹•fun g=>∑ j:Fin (k+1),((-1:ℂ)^j.1) •ai (by omega:2*(k-j.1)+2*(j.1+1)=2*(k+1))
    (a4 (d7 s (k-j.1) (by omega) g) (s ⟨j.1,by omega⟩ g))
private def aC(s:dk):aj:=fun k=>d7 s k.1 k.2
private def e7(α:aj):aj:=fun k=>(k.1:ℂ)•α k
private lemma jy(α c:aj) : e7 (α*c)=e7 α*c+α*e7 c:=by
 funext k;ext g v
 change (k.1:ℂ)*(∑ p:Fin (k.1+1),(_:bV _)) v =
  (∑ p:Fin (k.1+1),(_:bV _)) v+(∑ p:Fin (k.1+1),(_:bV _)) v
 simp only[a0,md,<-mq];refine u3 fun p _=> ?_
 change (k.1:ℂ)*_ =ai _ (a4 ((p.1:ℂ)•α _ g) (c _ g)) v +ai _ (a4 (α _ g) (((k.1-p.1:ℕ):ℂ)•c _ g)) v
 rw[cB,ct,eo,eo];simp only[mf,tW];have d:(k.1:ℂ)=(p.1:ℂ)+((k.1-p.1:ℕ):ℂ):=by
  exact_mod_cast (show k.1=p.1+(k.1-p.1) by omega)
 rw[d];ring
private lemma dY(s:dk):aC s 0=bh 0:=by dsimp only[aC,nZ];rw[d7];rfl
private lemma iV(α:aj)(k:Fin 7)(g:U4)(v:Fin (2*k.1)->aa) : e7 α k g v=(k.1:ℂ)*α k g v:=rfl
private lemma ca(s:dk) : e7 (aC s)=aC s*ag s:=by
 funext k;ext g v;rcases k with⟨kv,c⟩
 cases kv with
 | zero=>
   change ((0:ℕ):ℂ)*(aC s ⟨0,c⟩ g) v=(bg (aC s) (ag s) ⟨0,c⟩ g) v;rw[rn]
   rw[zero_mul];dsimp only[bg];rw[a0,tr];have h:∀(z:Fin 7),z.1=0->ag s z g=0:=fun z l=>by simp[ag,l]
   rw[h _ (by simp),am,cd];rfl
 | succ m=>
   have r:((m+1:ℕ):ℂ)≠0:=mR.mpr (oh m);rw[iV]
   have d:(aC s ⟨m+1,c⟩ g) v =((m+1:ℕ):ℂ)⁻¹ *∑ j:Fin (m+1),(-1:ℂ)^j.1 *
       (ai (show 2*(m-j.1)+2*(j.1+1)=2*(m+1) by have :=j.2;omega)
        (a4 (d7 s (m-j.1) (by omega) g) (s ⟨j.1,by omega⟩ g))) v:=by
    have D:aC s ⟨m+1,c⟩ =((m+1:ℕ):ℂ)⁻¹•(fun A=>∑ j:Fin (m+1),(-1:ℂ)^j.1 •
       ai (show 2*(m-j.1)+2*(j.1+1)=2*(m+1) by have :=j.2;omega)
        (a4 (d7 s (m-j.1) (by omega) A) (s ⟨j.1,by omega⟩ A))):=by
     dsimp only[aC];rw[d7]
    rw[D];simp only[mU,mf,a0,tW]
   rw[d,<-mul_assoc,mul_inv_cancel₀ r,one_mul];change _=(bg (aC s) (ag s) ⟨m+1,c⟩ g) v
   dsimp only[bg];rw[a0]
   conv_rhs=>rw[pl]
   have e:∀(w z:Fin 7) (l:z.1=0) (hl:2*w.1+2*z.1=2*(m+1)),(ai hl (a4 (aC s w g) (ag s z g))) v=0:=by
    intro w z l hl;have h:ag s z g=0:=by simp[ag,l]
    rw[h,am,cd];rfl
   rw[e ⟨(sb (m+1)).1,by omega⟩ ⟨m+1-(sb (m+1)).1,by omega⟩ (by simp) _,add_zero]
   let rev:Fin (m+1) ≃ Fin (m+1):={
     toFun:=fun j=>⟨m-j.1,by omega⟩
     invFun:=fun p=>⟨m-p.1,by omega⟩
     left_inv:=fun j=>by ext;simp;omega
     right_inv:=fun p=>by ext;simp;omega }
   conv_rhs=>rw[<-nw rev]
   refine u3 fun j _=> ?_
   have o:m+1-(m-j.1)=j.1+1:=by omega
   have y:m+1-(m-j.1)≠0:=by omega
   have t:∀(z:Fin 7) (l:z.1=j.1+1),ag s z g=(-1:ℂ)^j.1 •
      ai (show 2*(j.1+1)=2*z.1 by omega) (s ⟨j.1,by have :=j.2;omega⟩ g):=by
    rintro⟨zv,B⟩ (l:zv=j.1+1);subst l;simp[ag];rfl
   dsimp only[tq,rev,nT,aC];rw[t ⟨m+1-(m-j.1),by omega⟩ o,ct,eo,mf,tW];congr 1
   have E:=cQ (rfl:2*(m-j.1)=2*(m-j.1)) (show 2*(j.1+1)=2*(m+1-(m-j.1)) by omega)
    (show 2*(m-j.1)+2*(m+1-(m-j.1))=2*(m+1) by omega)
    (d7 s (m-j.1) (by omega) g) (s ⟨j.1,by omega⟩ g)
   exact(tU (fun ω=>ω v) E).symm
private lemma cj {α:aj} {s:dk} (t:α 0=bh 0) (w:e7 α=α*ag s) : α=aC s:=by
 have e:∀(n:ℕ) (d:n<7),α ⟨n,d⟩=aC s ⟨n,d⟩:=by
  intro n
  induction n using qM with
  | h n ih=>
    intro d
    cases n with
    | zero=>exact t.trans (dY s).symm
    | succ m=>
      have r:=tV w ⟨m+1,d⟩;have y:=tV (ca s) ⟨m+1,d⟩
      have c:(α*ag s) ⟨m+1,d⟩ =(aC s*ag s) ⟨m+1,d⟩:=by
       ext g v;change (∑ p:Fin (m+2),(_:bV _)) v=(∑ p:Fin (m+2),(_:bV _)) v;simp only[a0]
       refine u3 fun p _=> ?_
       by_cases l:p.1< m+1
       · rw[ih p.1 l (by omega)]
       · have heq:m+1-p.1=0:=by omega
         simp only[ag,dif_pos heq];change ai _ (a4 _ 0) v=ai _ (a4 _ 0) v;simp[am,a7]
      rw[c,<-y]at r;have o:((m+1:ℕ):ℂ)≠0:=mR.mpr (oh m);ext g v;have z:=tU (fun ω=>ω g v) r
      exact mul_left_cancel₀ o z
 funext k;exact e k.1 k.2
private lemma jz(c d:dk) : aC (fun j=>c j+d j)=aC c*aC d:=by
 symm;apply cj
 · ext g v;change (∑ p:Fin 1,(_:bV _)) v=(1:ℂ);rw[a0,rj,pZ]
   have e:∀(t:dk) (h:0<7),aC t ⟨0,h⟩ g=ba 1:=fun t _=>by change aC t 0 g=_;rw[dY];rfl
   dsimp only[nZ,sE];rw[e c,e d];change ai (zero_add 0) (a4 (ba 1) (ba 1)) v=1;rw[bE];simp[ba]
 · rw[jy,ca,ca,iC];ring
private lemma ep{s:dk}(t:ga s):bk (aC s):=by
 have l:∀(n:ℕ) (d:n<7),av (aC s ⟨n,d⟩)∧aL (aC s ⟨n,d⟩) ∧bc (aC s ⟨n,d⟩)=0:=by
  intro n
  induction n using qM with
  | h n ih=>
    intro d
    cases n with
    | zero=>change av (aC s 0)∧aL (aC s 0)∧bc (aC s 0)=0;rw[dY];exact dM 0
    | succ m=>
      have w:=tV (ca s) ⟨m+1,d⟩;have r:((m+1:ℕ):ℂ)≠0:=mR.mpr (oh m)
      have heq:aC s ⟨m+1,d⟩ =((m+1:ℕ):ℂ)⁻¹•(aC s*ag s) ⟨m+1,d⟩:=by
       rw[<-w];change _=((m+1:ℕ):ℂ)⁻¹•(((m+1:ℕ):ℂ)•_);rw[smul_smul,inv_mul_cancel₀ r,one_smul]
      let c:aj:=fun k=>if k.1< m+1 then aC s k else 0;have o:bk c:=fun k=>by
       dsimp[c];split_ifs with hk
       · exact ih k.1 hk k.2
       · exact dv k
      have e:(aC s*ag s) ⟨m+1,d⟩ =(c*ag s) ⟨m+1,d⟩:=by
       ext g v;change (∑ p:Fin (m+2),(_:bV _)) v=(∑ p:Fin (m+2),(_:bV _)) v
       simp only[a0];refine u3 fun p _=> ?_
       by_cases y:p.1< m+1
       · dsimp only[c];rw[if_pos y]
       · have z:m+1-p.1=0:=by omega
         simp only[ag,dif_pos z];change ai _ (a4 _ 0) v=ai _ (a4 _ 0) v;simp[am,a7]
      rw[heq,e];exact((o.mul (eH t)).smul _) ⟨m+1,d⟩
 intro k;exact l k.1 k.2
private lemma iW {d e:dk} (S:ga d) (T:ga e) (N:∀j:Fin 6,∃y:b7 (2*(j.1+1)-1),
    aq y∧aL y∧d j-e j=ac (by omega) (bc y)) :
  b1 (aC d) (aC e):=by
 have W:b1 (ag d) (ag e):=by
  refine⟨eH S,eH T,fun k=> ?_⟩
  split_ifs with G
  · simp[ag,G]
  · rcases N ⟨k.1-1,by omega⟩ with⟨y,U,Y,Z⟩;let c:ℂ:=(-1:ℂ)^(k.1-1)
    let l:2*(k.1-1+1)-1=2*k.1-1:=by omega
    refine⟨c•ac l y,(U.cast l).smul c,(Y.cast l).smul c,?_⟩
    rw[dH c (U.cast l),cu];ext g v
    have a:=tU (fun ω=>ω g (v∘tQ (show 2*(k.1-1+1)=2*k.1 by omega))) Z
    simp only[ag,dif_neg G,nD,mU,mG,mf,tW,ac,a7,mT]at a ⊢;rw[<-mul_sub];congr 1
 have z:=ep S;have A:=ep T;refine⟨z,A,?_⟩
 have H:∀(n:ℕ) (w:n<7),if V : n=0 then aC d ⟨n,w⟩=aC e ⟨n,w⟩ else ∃y:b7 (2*n-1),aq y∧aL y ∧
      aC d ⟨n,w⟩-aC e ⟨n,w⟩=ac (show(2*n-1)+1=2*n by omega) (bc y):=by
  intro n
  induction n using qM with
  | h n ih=>
    intro w
    cases n with
    | zero=>simp[aC,d7]
    | succ m=>
      simp only[oh,↓reduceDIte];let o:aj:=fun k=>if k.1< m+1 then aC d k else 0
      let r:aj:=fun k=>if k.1< m+1 then aC e k else 0
      have ht:b1 o r:=
       ⟨fun k=>by dsimp[o];split_ifs<;>[exact z k;exact dv k],
        fun k=>by dsimp[r];split_ifs<;>[exact A k;exact dv k],
        fun k=>by
         dsimp[o,r];by_cases E:k.1< m+1
         · simp only[if_pos E];exact ih k.1 E k.2
         · simp only[if_neg E];have P:k.1≠0:=by omega
           simp only[dif_neg P];refine⟨aS 0,dp 0,fun _ _ _ _=>rfl,?_⟩
           rw[sub_self,cC,gP];rfl⟩
      let c:ℂ:=((m+1:ℕ):ℂ)⁻¹;have B:=(ht.mul W).smul c;have Q:=B.2.2 ⟨m+1,w⟩
      simp only[oh,↓reduceDIte]at Q
      have L:∀(s:dk) (t:aj),(∀k:Fin 7,k.1< m+1->t k=aC s k)->(c•(t*ag s)) ⟨m+1,w⟩=aC s ⟨m+1,w⟩:=
       fun s t K=>by
         have D:(t*ag s) ⟨m+1,w⟩ =(aC s*ag s) ⟨m+1,w⟩:=by
           ext g v;change (∑ p:Fin (m+2),(_:bV _)) v=(∑ p:Fin (m+2),(_:bV _)) v
           simp only[a0];refine u3 fun p _=> ?_
           by_cases hp:p.1< m+1
           · rw[K ⟨p.1,by omega⟩ hp]
           · have V:m+1-p.1=0:=by omega
             simp only[ag,dif_pos V];change ai _ (a4 _ 0) v=ai _ (a4 _ 0) v;simp[am,a7]
         change c•(t*ag s) ⟨m+1,w⟩=_;rw[D,<-tV (ca s) ⟨m+1,w⟩];change c•(((m+1:ℕ):ℂ)•_)=_
         rw[smul_smul,inv_mul_cancel₀ (mR.mpr (oh m)),one_smul]
      rw[L d o (fun k G=>dif_pos G),L e r (fun k G=>dif_pos G)]at Q;exact Q
 intro k;exact H k.1 k.2
private lemma iX {l:b7 2} (_hs:av l) (_hh:aL l) (_hc:bc l=0) (s:dk) (r:∀j:Fin 6,s j =
    ac (by omega:2*(j.1+1)=2*(j.1+1)) (((bS l-1)^(j.1+1):aj) ⟨j.1+1,by omega⟩)) :
   aC s=bS l:=by
 symm;apply cj
 · rfl
 ·
   set X:aj:=bS l-1;have B:∀k:Fin 7,k.1≠1->X k=0:=fun k o=>by
    change bS l k-bh k=0;simp only[bS,bh];by_cases D:k.1=0
    · simp[D]
    · simp[D,o]
   have d:∀(m:ℕ) (k:Fin 7),k.1≠m->(X^m) k=0:=by
    intro m
    induction m with
    | zero=>intro k o;rw[pow_zero];change bh k=0;simp[bh,o]
    | succ m ih=>
      intro k o;rw[pow_succ];ext g v;change (∑ p:Fin (k.1+1),(_:bV _)) v=0
      rw[a0];refine mz fun p _=> ?_
      by_cases E:p.1=m
      · have G:k.1-p.1≠1:=by omega
        rw[B ⟨k.1-p.1,by omega⟩ G];change ai _ (a4 _ 0) v=0;simp[am,a7]
      · rw[ih ⟨p.1,by omega⟩ E];change ai _ (a4 0 _) v=0;simp[ao,a7]
   have V:ag s=∑ j:Fin 6,((-1:ℂ)^j.1)•X^(j.1+1):=by
    funext k;ext g v
    have t:(∑ j:Fin 6,((-1:ℂ)^j.1)•X^(j.1+1)) k g v =∑ j:Fin 6,(-1:ℂ)^j.1*((X^(j.1+1)) k g v):=by
      have w:∀a b:aj,((a+b) k g) v=(a k g) v+(b k g) v:=fun _ _=>rfl
      have H:∀(c:ℂ) (a:aj),((c•a) k g) v=c*(a k g) v:=fun _ _=>rfl;simp only[pz,w,H]
    rw[t];simp only[ag];split_ifs with o
    · symm;refine mz fun j _=> ?_
      rw[d (j.1+1) k (by omega)];simp
    · rw[mw ⟨k.1-1,by omega⟩]
      · have y:k.1-1+1=k.1:=by omega
        have z:(⟨k.1-1+1,by omega⟩:Fin 7)=k:=nm y;have W:=r ⟨k.1-1,by omega⟩
        simp only[mU,mf,tW,ac,a7,W];congr 1
        have A:∀(a:ℕ) (T:a<7) (heq:(⟨a,T⟩:Fin 7)=k) (hl1:2*a=2*(k.1-1+1)) (hl2:2*(k.1-1+1)=2*k.1),
          ((X^a) ⟨a,T⟩ g) ((v∘tQ hl2)∘tQ hl1) =((X^a) k g) v:=by
         rintro a T rfl _ _;rfl
        exact A (k.1-1+1) (by omega) z _ _
      · intro j _ K;rw[d (j.1+1) k (by intro e;apply K;ext;dsimp;omega)];simp
      · intro h;exact absurd (mj _) h
   have L:X^7=0:=funext fun k=>d 7 k (by omega);have N:bS l=1+X:=by dsimp[X];abel
   have P:e7 (bS l)=X:=by
    funext k;by_cases U:k.1=1
    · have o:k=1:=nm U;subst o;change ((1:ℕ):ℂ)•bS l 1=bS l 1-bh 1;have Q:bh 1=0:=rfl
      rw[sH,one_smul,Q,sub_zero]
    · rw[B k U];change (k.1:ℂ)•bS l k=0;by_cases D:k.1=0
      · simp[D]
      · simp[bS,D,U]
   rw[P,V,N,pz]
   simp only[oM,nZ,qD,t1,show((3:Fin 6):ℕ)=3 from rfl,show((4:Fin 6):ℕ)=4 from rfl,
    show((5:Fin 6):ℕ)=5 from rfl,
    show((-1:ℂ)^0)=1 by norm_num,show((-1:ℂ)^1) = -1 by norm_num,
    show((-1:ℂ)^2)=1 by norm_num,show((-1:ℂ)^3) = -1 by norm_num,
    show((-1:ℂ)^4)=1 by norm_num,show((-1:ℂ)^5) = -1 by norm_num,
    one_smul]
   have S:∀a:aj,(-1:ℂ)•a = -a:=fun a=>
    funext fun k=>funext fun g=>pt fun v=>by change (-1:ℂ)*a k g v = -(a k g v);ring
   simp only[S];linear_combination L
private abbrev aR(c:Type*)(p:ℕ):=Matrix c c (b7 p)
private def aE{c:Type*}{p q:ℕ}(h:p=q)(A:aR c p):aR c q:=fun i j=>ac h (A i j)
private def a6{c:Type*}[Fintype c]{p q:ℕ}(A:aR c p)(B:aR c q) : aR c (p+q):=
 fun i j g=>∑ l:c,a4 (A i l g) (B l j g)
private def ce{c:Type*}{p:ℕ}(A:aR c p):aR c (p+1):=fun i j=>bc (A i j)
private def b3{c:Type*}[Fintype c]{p:ℕ}(A:aR c p):b7 p:=fun g=>∑ i:c,A i i g
private def bj{c:Type*}{p:ℕ}(A:aR c p):Prop:=∀i j,av (A i j)
private def cS{c:Type*}{p:ℕ}(A:aR c p):Prop:=∀i j,aL (A i j)
private lemma bj.add{c:Type*}{p:ℕ}{A B:aR c p}(d:bj A)(e:bj B) :
 bj (A+B):=fun i j=>(d i j).add (e i j)
private lemma bj.sub{c:Type*}{p:ℕ}{A B:aR c p}(d:bj A)(e:bj B) :
 bj (A-B):=fun i j=>(d i j).sub (e i j)
private lemma bj.smul{d:Type*}{p:ℕ}(c:ℂ){A:aR d p}(e:bj A) : bj (c•A):=fun i j=>(e i j).smul c
private lemma bj.cast{c:Type*}{p q:ℕ}(h:p=q){A:aR c p}(d:bj A) :
 bj (aE h A):=fun i j=>(d i j).cast h
private lemma bj.m4 {c:Type*} [Fintype c] {p q:ℕ} {A:aR c p} {B:aR c q}
  (hA:bj A) (hB:bj B):bj (a6 A B):=
 fun i j=>av.sum mI fun l _=>(hA i l).m4 (hB l j)
private lemma bj.lB{c:Type*}{p:ℕ}{A:aR c p}(d:bj A) : bj (ce A):=fun i j=>(d i j).lB
private lemma bj.trace{c:Type*}[Fintype c]{p:ℕ}{A:aR c p}(d:bj A) :
 av (b3 A):=av.sum mI fun i _=>d i i
private lemma cS.add{c:Type*}{p:ℕ}{A B:aR c p}(d:cS A)(e:cS B) :
 cS (A+B):=fun i j=>(d i j).add (e i j)
private lemma cS.sub{c:Type*}{p:ℕ}{A B:aR c p}(d:cS A)(e:cS B) :
 cS (A-B):=fun i j=>(d i j).sub (e i j)
private lemma cS.smul{d:Type*}{p:ℕ}(c:ℂ){A:aR d p}(e:cS A) : cS (c•A):=fun i j=>(e i j).smul c
private lemma cS.m4 {c:Type*} [Fintype c] {p q:ℕ} {A:aR c p} {B:aR c q}
  (hA:cS A) (hB:cS B):cS (a6 A B):=
 fun i j=>aL.sum mI fun l _=>(hA i l).m4 (hB l j)
private lemma ko{c:Type*}(A:aR c 0):cS A:=fun i j=>gj (A i j)
private lemma cS.trace{c:Type*}[Fintype c]{p:ℕ}{A:aR c p}(d:cS A) :
 aL (b3 A):=aL.sum mI fun i _=>d i i
private lemma bY {c:Type*} [Fintype c] {p q r:ℕ} (A:aR c p) (B:aR c q) (C:aR c r) :
  aE (add_assoc p q r) (a6 (a6 A B) C)=a6 A (a6 B C):=by
 have d:∀{m n:ℕ} (s:Finset c) (f:c->bV m) (h:bV n),a4 (∑a∈s,f a) h=∑a∈s,a4 (f a) h:=fun s f h=>by
  classical
  induction s using nh with
  | empty=>simp[ao]
  | insert a s ha ih=>simp[nu ha,da,ih]
 have e:∀(s:Finset c) (α:bV p) (f:c->bV (q+r)),a4 α (∑b∈s,f b)=∑b∈s,a4 α (f b):=fun s α f=>by
  classical
  induction s using nh with
  | empty=>simp[am]
  | insert b s hb ih=>simp[nu hb,cA,ih]
 ext i j g v;simp only[aE,ac,a7,a6,a0]
 have l:∀b:c,(a4 (∑ a:c,a4 (A i a g) (B a b g)) (C b j g)) (v∘tQ (add_assoc p q r)) =
    ∑ a:c,(a4 (A i a g) (a4 (B a b g) (C b j g))) v:=fun b=>by
  rw[d mI (fun a=>a4 (A i a g) (B a b g)) (C b j g),a0]
  refine u3 fun a _=>tU (fun ω=>ω v) (en (A i a g) (B a b g) (C b j g))
 simp_rw[l,e,a0];exact mE
private lemma eI {e:Type*} [Fintype e] {p q:ℕ} (A:aR e p) (c d:aR e q) :
  a6 A (c+d)=a6 A c+a6 A d:=by
 ext i j g v;change (∑ l:e,a4 (A i l g) (c l j g+d l j g)) v =(∑ l:e,(_:bV _)) v+(∑ l:e,(_:bV _)) v
 simp only[cA,mq,ms,a0]
private lemma gE {e:Type*} [Fintype e] {p q:ℕ} (c d:aR e p) (B:aR e q) :
  a6 (c-d) B=a6 c B-a6 d B:=by
 ext i j g v;change (∑ l:e,a4 (c i l g-d i l g) (B l j g)) v =(∑ l:e,(_:bV _)) v-(∑ l:e,(_:bV _)) v
 simp only[fI,mK,mG,a0]
private lemma eJ {e:Type*} [Fintype e] {p q:ℕ} (A:aR e p) (c d:aR e q) :
  a6 A (c-d)=a6 A c-a6 A d:=by
 ext i j g v;change (∑ l:e,a4 (A i l g) (c l j g-d l j g)) v =(∑ l:e,(_:bV _)) v-(∑ l:e,(_:bV _)) v
 simp only[ii,mK,mG,a0]
private lemma iY {d:Type*} [Fintype d] {p q:ℕ} (c:ℂ) (A:aR d p) (B:aR d q) : a6 (c•A) B=c•a6 A B:=by
 ext i j g v;change (∑ l:d,a4 (c•A i l g) (B l j g)) v=c*(∑ l:d,(_:bV _)) v
 simp only[cB,a0,mf,tW,md]
private lemma iD {d:Type*} [Fintype d] {p q:ℕ} (c:ℂ) (A:aR d p) (B:aR d q) : a6 A (c•B)=c•a6 A B:=by
 ext i j g v;change (∑ l:d,a4 (A i l g) (c•B l j g)) v=c*(∑ l:d,(_:bV _)) v
 simp only[ct,a0,mf,tW,md]
private lemma eK{c:Type*}[Fintype c]{p q:ℕ}(B:aR c q) : a6 (0:aR c p) B=0:=by
 ext i j g v;change (∑ l:c,a4 0 (B l j g)) v=0;simp[ao]
private lemma co{c:Type*}[Fintype c]{p q:ℕ}(A:aR c p) : a6 A (0:aR c q)=0:=by
 ext i j g v;change (∑ l:c,a4 (A i l g) 0) v=0;simp[am]
private lemma cV {c:Type*} [Fintype c] {p q:ℕ} {A:aR c p} {B:aR c q} (d:bj A) (e:bj B) :
  ce (a6 A B) =aE (mL p q) (a6 (ce A) B)+((-1:ℂ)^p)•a6 A (ce B):=by
 ext i j g v;change bc (fun h=>∑ l:c,d3 (A i l) (B l j) h) g v=_
 rw[iz mI fun l _=>(d i l).lv.m4 (e l j).lv]
 simp only[aE,ac,a7,a6,ce,mJ,mH,nv,mU,ms,mf,tW,a0,md,<-mq];refine u3 fun l _=> ?_
 rw[gi (d i l).lv (e l j).lv];rfl
private lemma j7{c:Type*}[Fintype c]{p:ℕ}{A:aR c p}(d:bj A) : bc (b3 A)=b3 (ce A):=
 iz mI fun i _=>(d i i).lv
private lemma dL{c:Type*}[Fintype c]{p q:ℕ}(A:aR c p)(B:aR c q) : ac (add_comm p q) (b3 (a6 A B)) =
  ((-1:ℂ)^(p*q))•b3 (a6 B A):=by
 ext g v;simp only[ac,a7,b3,a6,mU,mf,tW,a0,md];rw[mE];refine u3 fun j _=>u3 fun i _=> ?_
 exact tU (fun ω=>ω v) (fT (A i j g) (B j i g))
private def cI{c:Type*}(F:U4->Matrix c c ℂ):aR c 0:=fun i j g=>ba (F g i j)
private lemma kT{c:Type*}[Fintype c](F G:U4->Matrix c c ℂ) :
  a6 (cI F) (cI G)=cI (fun g=>F g*G g):=by
 ext i j g v;have d:v=nq:=funext fun x=>nq x;subst d;simp only[a6,cI,a0,mc];refine u3 fun l _=> ?_
 have :=tU (fun ω=>ω nq) (bE (ba (F g i l)) (ba (G g l j)));simpa[a7,ba]using this
private lemma aM {c:Type*} [Fintype c] {q:ℕ} (F:U4->Matrix c c ℂ) (B:aR c q) (i j:c) (g:U4) :
  ai (zero_add q) (a6 (cI F) B i j g)=∑ l:c,(F g i l)•B l j g:=by
 ext v;simp only[a7,a6,a0,mf,tW];refine u3 fun l _=>tU (fun ω=>ω v) (bE (ba (F g i l)) (B l j g))
private lemma aG {c:Type*} [Fintype c] {p:ℕ} (A:aR c p) (F:U4->Matrix c c ℂ) (i j:c) (g:U4) :
  ai (add_zero p) (a6 A (cI F) i j g)=∑ l:c,(F g l j)•A i l g:=by
 ext v;simp only[a7,a6,a0,mf,tW];refine u3 fun l _=>tU (fun ω=>ω v) (di (A i l g) (ba (F g l j)))
private def b6{c:Type*}[Fintype c]{p:ℕ}(F:U4->Matrix c c ℂ)(A:aR c p) :
 aR c p:=aE (zero_add p) (a6 (cI F) A)
private def bm{c:Type*}[Fintype c]{p:ℕ}(A:aR c p)(F:U4->Matrix c c ℂ) :
 aR c p:=aE (add_zero p) (a6 A (cI F))
private lemma gl {h:Type*} [Fintype h] {c d e g r:ℕ}
  (l:c=d) (o:e=g) (s:d+g=r) (A:aR h c) (B:aR h e) :
  aE s (a6 (aE l A) (aE o B))=aE (by omega) (a6 A B):=by
 subst l;subst o;rfl
private lemma kH{c:Type*}{a b:ℕ}(h:a=b)(A B:aR c a) : aE h (A-B)=aE h A-aE h B:=by subst h;rfl
private lemma cW{g:Type*}{a b c:ℕ}(d:a=b)(e:b=c)(A:aR g a) :
 aE e (aE d A)=aE (d.trans e) A:=by subst d;subst e;rfl
private def b4{c:Type*}[Fintype c][DecidableEq c](M:aR c 2):(j:ℕ)->aR c (2*j)
 | 0=>cI (fun _=>1)
 | j+1=>a6 (b4 M j) M
private lemma bj.lR {c:Type*} [Fintype c] [DecidableEq c] {M:aR c 2} (d:bj M) (j:ℕ):bj (b4 M j):=by
 induction j with
 | zero=>intro i l;exact cz _
 | succ j ih=>exact ih.m4 d
private lemma cS.lR {c:Type*} [Fintype c] [DecidableEq c] {M:aR c 2} (d:cS M) (j:ℕ):cS (b4 M j):=by
 induction j with
 | zero=>exact ko _
 | succ j ih=>exact ih.m4 d
private structure aD {ι:Type*} [Fintype ι] [DecidableEq ι] (P:U4->Matrix ι ι ℂ):Prop where
 lY:∀i j:ι,ap (fun g=>P g i j)
 lH:∀g:U4,P g*P g=P g
 lG:∀g:U4,(P g)ᴴ=P g
 m3:∀t∈T4,∀g:U4,P (g*t)=P g
private lemma aD.lS {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ}
 (hP:aD P):bj (cI P):=fun i j _=>hP.lY i j
private def an{c:Type*}(P:U4->Matrix c c ℂ):aR c 1:=ce (cI P)
private lemma aD.lz {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ}
 (hP:aD P):bj (an P):=hP.lS.lB
private lemma aD.lx {e:Type*} [Fintype e] [DecidableEq e] {P:U4->Matrix e e ℂ}
  (l:aD P):cS (an P):=by
 intro i j g v h d;fin_cases h
 rw[an,ce,d5 (l.lS i j).lv]
 have c:∀s:ℝ,P (ah g (v 0) s) i j=P g i j:=fun s=>tV (tV (l.m3 _ (gK d s) g) i) j
 simp only[a5,cI,cP,c,deriv_const]
private lemma aD.lC {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ}
  (d:aD P):ce (an P)=0:=by
 ext i j g v;rw[ce,an,ce,js (d.lS i j)];rfl
private lemma eh {c:Type*} [Fintype c] {q:ℕ} (F:U4->Matrix c c ℂ) (B:aR c q)
  (i j:c) (g:U4) (v:Fin q->aa) :
  (b6 F B i j g) v=∑ l:c,F g i l*(B l j g) v:=by
 change (ai (zero_add q) (a6 (cI F) B i j g)) v=_;rw[aM,a0];simp only[mf,tW]
private lemma eW {c:Type*} [Fintype c] {p:ℕ} (A:aR c p) (F:U4->Matrix c c ℂ)
  (i j:c) (g:U4) (v:Fin p->aa) :
  (bm A F i j g) v=∑ l:c,F g l j*(A i l g) v:=by
 change (ai (add_zero p) (a6 A (cI F) i j g)) v=_;rw[aG,a0];simp only[mf,tW]
private lemma aD.ly {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ}
  (d:aD P):bm (an P) P+b6 P (an P)=an P:=by
 have heq:cI (fun g=>P g*P g)=cI P:=by simp_rw[d.lH]
 rw[<-kT]at heq;have e:=tU ce heq;rw[cV d.lS d.lS,pow_zero,one_smul]at e;exact e
private lemma aD.lW {e:Type*} [Fintype e] [DecidableEq e] {P:U4->Matrix e e ℂ}
  (l:aD P):bm (b6 P (an P)) P=0:=by
 have c:∀{q:ℕ} (A:aR e q),b6 P (b6 P A)=b6 P A:=fun A=>by
  ext i j g v;simp only[eh,md];rw[mE];refine u3 fun b _=> ?_
  have:∑ a:e,P g i a*(P g a b*(A b j g) v) =(∑ a:e,P g i a*P g a b)*(A b j g) v:=by
   rw[mN];exact u3 fun a _=>by ring
  rw[this,<-mc,l.lH]
 have o:b6 P (bm (an P) P+b6 P (an P))=b6 P (an P):=by rw[l.ly]
 have h:b6 P (bm (an P) P+b6 P (an P)) =b6 P (bm (an P) P)+b6 P (an P):=by
  simp only[b6,eI]
  rw[show ∀A B:aR e (0+1),aE (zero_add 1) (A+B) =
   aE (zero_add 1) A+aE (zero_add 1) B from fun _ _=>rfl]
  change b6 P (bm (an P) P)+b6 P (b6 P (an P))=_;rw[c (an P)];rfl
 have d:b6 P (bm (an P) P)=bm (b6 P (an P)) P:=by
  ext i j g v;simp only[eh,eW,md];rw[mE];refine u3 fun a _=>u3 fun b _=>by ring
 rw[h,d]at o;exact add_eq_right.mp o
private def aF{c:Type*}[Fintype c](P:U4->Matrix c c ℂ):aR c 2:=(I/2)•bm (b6 P (a6 (an P) (an P))) P
private lemma aD.lQ {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ} (hP:aD P):bj (aF P):=
 ((((hP.lS.m4 (hP.lz.m4 hP.lz)).cast _).m4 hP.lS).cast _).smul _
private lemma aD.lP {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ}
  (d:aD P):cS (aF P):=by
 intro i j;refine aL.smul _ (fun g v k e=> ?_)
 simp only[bm,b6,aE,ac,aG,aM,a0,mf,tW]
 exact mz fun a _=>mul_eq_zero_of_right _ <| mz fun b _=>mul_eq_zero_of_right _ <|
   (d.lx.m4 d.lx) b a g v k e
private def O{c:Type*}(ξ:aa)(F:U4->Matrix c c ℂ)(g:U4):Matrix c c ℂ:=
 fun i j=>a5 ξ (fun h=>F h i j) g
private lemma aD.lw {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ}
  (hP:aD P) (i j:c) (g:U4) (ξ:aa) :
  an P i j g ![ξ]=O ξ P g i j:=
 d5 (hP.lS i j).lv g ![ξ]
private lemma aD.lO {d:Type*} [Fintype d] [DecidableEq d] {P:U4->Matrix d d ℂ}
  (e:aD P) (g:U4) (v:Fin 2->aa) :
  (fun i j=>aF P i j g v) =(I/2)•(P g*(O (v 0) P g*O (v 1) P g - O (v 1) P g*O (v 0) P g)*P g):=by
 ext i j;simp only[aF,mH,mU,mf,tW];congr 1
 have c:∀(a b:d),(a6 (an P) (an P) a b g) v =(O (v 0) P g*O (v 1) P g -
   O (v 1) P g*O (v 0) P g) a b:=fun a b=>by
  simp only[a6,a0,bX,e.lw,mC,mc,mK]
 simp only[eW,eh,c,mc,md,mN];exact u3 fun b _=>u3 fun a _=>by ring
private def aw{c:Type*}[Fintype c](P:U4->Matrix c c ℂ):aR c 1:=bm (an P) P-b6 P (an P)
private lemma aD.lh {o:Type*} [Fintype o] [DecidableEq o] {P:U4->Matrix o o ℂ} (h:aD P) :
  ce (aF P) =a6 (aw P) (aF P) - aE (add_comm 2 1) (a6 (aF P) (aw P)):=by
 have E:∀(g:U4) (ξ:aa),O ξ P g*P g+P g*O ξ P g=O ξ P g:=fun g ξ=>by
  ext i j;have :=tU (fun M=>M i j g ![ξ]) h.ly
  simpa only[mJ,nv,ms,bm,b6,aE,ac,aG,aM,a0,mf,tW,h.lw,mc,mul_comm (P g _ j)]using this
 have G:∀(g:U4) (ξ:aa),P g*O ξ P g*P g=0:=fun g ξ=>by
  ext i j;have :=tU (fun M=>M i j g ![ξ]) h.lW;simp only[eW,eh,h.lw,oz,qH,pf,mc,mN,md]at this ⊢
  rw[<-this];exact u3 fun a _=>u3 fun b _=>by ring
 have au:bj (bm (b6 P (a6 (an P) (an P))) P):=(((h.lS.m4 (h.lz.m4 h.lz)).cast _).m4 h.lS).cast _
 have N:ce (a6 (an P) (an P))=0:=by
  rw[cV h.lz h.lz,h.lC,eK,co]
  ext;simp[aE,ac,a7]
 have V:ce (b6 P (a6 (an P) (an P))) =a6 (an P) (a6 (an P) (an P)):=by
  ext i j g v;change bc (ac (zero_add 2) (a6 (cI P) (a6 (an P) (an P)) i j)) g v=_
  rw[cu,show bc (a6 (cI P) (a6 (an P) (an P)) i j) =ce (a6 (cI P) (a6 (an P) (an P))) i j from rfl,
    cV h.lS (h.lz.m4 h.lz),N,co,
    smul_zero,add_zero]
  rfl
 have K:ce (bm (b6 P (a6 (an P) (an P))) P) =bm (a6 (an P) (a6 (an P) (an P))) P +
      a6 (b6 P (a6 (an P) (an P))) (an P):=by
  ext i j g v;change bc (ac (add_zero 2) _) g v=_
  rw[cu,show bc (a6 _ (cI P) i j)=ce (a6 _ (cI P)) i j from rfl,
    show b6 P (a6 (an P) (an P))=aE (zero_add 2) (a6 (cI P) (a6 (an P) (an P))) from rfl,
    cV ((h.lS.m4 (h.lz.m4 h.lz)).cast _) h.lS,
    show aE (zero_add 2) (a6 (cI P) (a6 (an P) (an P)))=b6 P (a6 (an P) (an P)) from rfl,
    V]
  have hp:(-1:ℂ)^2=1:=by norm_num
  rw[hp,one_smul];rfl
 have H:∀(g:U4) (v:Fin 3->aa),
    let Q:=P g;let D:=fun k:Fin 3=>O (v k) P g
    ∀(a b c:Fin 3),
      let dm:=Q*(D b*D c-D c*D b)*Q
      D a*(D b*D c-D c*D b)*Q+Q*(D a*D b-D b*D a)*D c =
      D a*(D b*D c-D c*D b)*Q+Q*(D a*D b-D b*D a)*D c:=
  fun _ _ _ _ _=>rfl
 have _:=H
 have t:∀(Q A B C:Matrix o o ℂ),Q*Q=Q->A*Q+Q*A=A->B*Q+Q*B=B->C*Q+Q*C=C->Q*A*Q=0->Q*B*Q=0->Q*C*Q=0->
    A*B*C*Q=(A*Q-Q*A)*(Q*B*C*Q):=by
  intro Q A B C hQ hA hB _ be bu _;have c1:B*C*Q=Q*B*C*Q:=by
    have e0:Q*B=B-B*Q:=eq_sub_of_add_eq' hB
    calc B*C*Q=(B*Q+Q*B)*C*Q:=by rw[hB]
      _ = B*(Q*C*Q)+Q*B*C*Q:=by noncomm_ring
      _ = Q*B*C*Q:=by simp_all
  have T:(A*Q-Q*A)*Q=A*Q:=by
    calc (A*Q-Q*A)*Q=A*(Q*Q)-Q*A*Q:=by noncomm_ring
      _ = A*Q:=by rw[hQ,be,sub_zero]
  calc A*B*C*Q=A*(B*C*Q):=by noncomm_ring
    _ = A*(Q*B*C*Q):=by rw[c1]
    _ = (A*Q)*B*C*Q:=by noncomm_ring
    _ = ((A*Q-Q*A)*Q)*B*C*Q:=by rw[T]
    _ = (A*Q-Q*A)*(Q*B*C*Q):=by noncomm_ring
 have w:∀(Q A B C:Matrix o o ℂ),Q*Q=Q->A*Q+Q*A=A->B*Q+Q*B=B->C*Q+Q*C=C->Q*A*Q=0->Q*B*Q=0->Q*C*Q=0->
    Q*A*B*C = -(Q*A*B*Q)*(C*Q-Q*C):=by
  intro Q A B C hQ _ hB _ _ bu c2;have W:Q*A*B=Q*A*B*Q:=by
    calc Q*A*B=Q*A*(B*Q+Q*B):=by rw[hB]
      _ = Q*A*B*Q+(Q*A*Q)*B:=by noncomm_ring
      _ = Q*A*B*Q:=by
        have:Q*A*Q=0:=by assumption
        rw[this,zero_mul,add_zero]
  have T:Q*(C*Q-Q*C) = -(Q*C):=by
    calc Q*(C*Q-Q*C)=Q*C*Q-(Q*Q)*C:=by noncomm_ring
      _ = -(Q*C):=by rw[c2,hQ,zero_sub]
  calc Q*A*B*C=(Q*A*B)*C:=by noncomm_ring
    _ = (Q*A*B*Q)*C:=by conv_lhs=>rw[W]
    _ = (Q*A*B)*(Q*C):=by noncomm_ring
    _ = (Q*A*B)*(-(Q*(C*Q-Q*C))):=by rw[T,neg_neg]
    _ = -(Q*A*B*Q)*(C*Q-Q*C):=by noncomm_ring
 have c3:bm (a6 (an P) (a6 (an P) (an P))) P =a6 (aw P) (bm (b6 P (a6 (an P) (an P))) P):=by
  ext i j g v
  have ab:∀(α:aR o 1) (U:aR o 2) (a b:o),a6 α U a b g v=(2:ℂ)⁻¹ *∑ e:ma (Fin 3),a9 e *
          (∑ l:o,α a l g ![v (e 0)]*U l b g ![v (e 1),v (e 2)]):=fun α U a b=>by
    simp only[a6,a0,b2,qB,one_mul,th,tA,md];rw[mE];refine u3 fun e _=> ?_
    refine u3 fun l _=> ?_
    have e1:(fun x:Fin 1=>v (e (m8 2 x)))=![v (e 0)]:=by ext x;fin_cases x;rfl
    have e2:(fun y:Fin 2=>v (e (m9 1 y)))=![v (e 1),v (e 2)]:=by ext y;fin_cases y<;>rfl
    rw[e1,e2];ring
  have z:∀(a b:o) (x y:aa),a6 (an P) (an P) a b g ![x,y] =((O x P g*O y P g-O y P g*O x P g) a b):=
    fun a b x y=>by simp[a6,a0,bX,h.lw,mc,mK]
  have r:∀(a b:o) (x:aa),aw P a b g ![x] =(O x P g*P g-P g*O x P g) a b:=fun a b x=>by
    simp only[aw,mC,nD,mG,bm,b6,aE,ac,aG,aM,a0,mf,tW,h.lw,mc]
    congr 1;refine u3 fun l _=>mul_comm _ _
  have hΩ_ap:∀(a b:o) (x y:aa),bm (b6 P (a6 (an P) (an P))) P a b g ![x,y] =(P g*(O x P g*O y P g -
          O y P g*O x P g)*P g) a b:=fun a b x y=>by
    simp only[bm,b6,aE,ac,aG,aM,a0,mf,tW,z,mc,md,mN];refine u3 fun c _=>u3 fun d _=>by ring
  simp only[ab,r,hΩ_ap];simp only[eW,ab,z,h.lw];simp only[md];rw[mE];refine u3 fun e _=> ?_
  simp only[<-md];let A:=O (v (e 0)) P g;let B:=O (v (e 1)) P g;let C:=O (v (e 2)) P g
  have Y:=t (P g) A B C (h.lH g) (E g _) (E g _) (E g _) (G g _) (G g _) (G g _)
  have Z:=t (P g) A C B (h.lH g) (E g _) (E g _) (E g _) (G g _) (G g _) (G g _)
  have s:(A*(B*C-C*B)*P g) i j =((A*P g-P g*A)*(P g*(B*C-C*B)*P g)) i j:=by
    have:A*(B*C-C*B)*P g=A*B*C*P g-A*C*B*P g:=by noncomm_ring
    rw[this,Y,Z];noncomm_ring
  have a1:∑ x:o,P g x j*(2⁻¹*(a9 e*∑ l:o,A i l*(B*C-C*B) l x)) =2⁻¹*(a9 e*(A*(B*C-C*B)*P g) i j):=by
    simp only[mc,md,mN];exact u3 fun d _=>u3 fun c _=>by ring
  change ∑ x:o,P g x j*(2⁻¹*(a9 e*∑ l:o,A i l*(B*C-C*B) l x)) =
    2⁻¹*(a9 e*((A*P g-P g*A)*(P g*(B*C-C*B)*P g)) i j)
  rw[a1,s]
 have cf:a6 (b6 P (a6 (an P) (an P))) (an P) = -aE (add_comm 2 1)
      (a6 (bm (b6 P (a6 (an P) (an P))) P) (aw P)):=by
  ext i j g v
  have ck:∀(U:aR o 2) (α:aR o 1) (a b:o) (u:Fin 3->aa),a6 U α a b g u=(2:ℂ)⁻¹ *∑ e:ma (Fin 3),a9 e *
          (∑ l:o,U a l g ![u (e 0),u (e 1)]*α l b g ![u (e 2)]):=fun U α a b u=>by
    simp only[a6,a0,b2,qB,mul_one,th,tA,md];rw[mE];refine u3 fun e _=> ?_
    refine u3 fun l _=> ?_
    have e2:(fun x:Fin 2=>u (e (m8 1 x)))=![u (e 0),u (e 1)]:=by ext x;fin_cases x<;>rfl
    have e1:(fun y:Fin 1=>u (e (m9 2 y)))=![u (e 2)]:=by ext y;fin_cases y;rfl
    rw[e2,e1];ring
  have z:∀(a b:o) (x y:aa),a6 (an P) (an P) a b g ![x,y] =(O x P g*O y P g-O y P g*O x P g) a b:=
    fun a b x y=>by simp[a6,a0,bX,h.lw,mc,mK]
  have r:∀(a b:o) (x:aa),aw P a b g ![x] =(O x P g*P g-P g*O x P g) a b:=fun a b x=>by
    simp only[aw,mC,nD,mG,bm,b6,aE,ac,aG,aM,a0,mf,tW,h.lw,mc]
    congr 1;refine u3 fun l _=>mul_comm _ _
  have L:∀(a b:o) (x y:aa),b6 P (a6 (an P) (an P)) a b g ![x,y] =(P g*(O x P g*O y P g -
          O y P g*O x P g)) a b:=fun a b x y=>by
    simp[b6,aE,ac,aM,a0,z,mc]
  have hΩ_ap:∀(a b:o) (x y:aa),bm (b6 P (a6 (an P) (an P))) P a b g ![x,y] =(P g*(O x P g*O y P g -
          O y P g*O x P g)*P g) a b:=fun a b x y=>by
    simp only[bm,aE,ac,aG,a0,mf,tW,L,mc];refine u3 fun l _=>mul_comm _ _
  have d1:v∘tQ (add_comm 2 1)=v:=by ext x;rfl
  simp only[qC,rG,nY,aE,ac,a7,d1,ck,L,hΩ_ap,r,h.lw,<-qK, <-mul_neg];congr 1;refine u3 fun e _=> ?_
  congr 1;let A:=O (v (e 0)) P g;let B:=O (v (e 1)) P g;let C:=O (v (e 2)) P g
  have a2:=w (P g) A B C (h.lH g) (E g _) (E g _) (E g _) (G g _) (G g _) (G g _)
  have a3:=w (P g) B A C (h.lH g) (E g _) (E g _) (E g _) (G g _) (G g _) (G g _)
  have s:(P g*(A*B-B*A)*C) i j =(-((P g*(A*B-B*A)*P g)*(C*P g-P g*C))) i j:=by
    have:P g*(A*B-B*A)*C=P g*A*B*C-P g*B*A*C:=by noncomm_ring
    have heq:P g*(A*B-B*A)*C = -((P g*(A*B-B*A)*P g)*(C*P g-P g*C)):=by
      rw[this,a2,a3,qi,qi];simp only[Matrix.mul_sub,Matrix.sub_mul,mg];abel
    rw[heq]
  simpa only[mc,qC,mul_neg,qK]using s
 rw[c3,cf]at K;ext i j g v;change bc ((I/2)•_) g v=_;rw[dH (I/2) (au i j).lv]
 have S:=tU (fun M=>M i j g v) K
 simp only[aF,iD,iY,mC,mJ,qC,mH,nD,nv,rG,mU,mG,ms,nY,mf,tW,aE,ac,a7]at S ⊢
 change (I/2)*(ce _ i j g) v=_;rw[S];ring
private lemma aD.li {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ} (e:aD P) (j:ℕ) :
   ce (b4 (aF P) j) =aE (by omega) (a6 (aw P) (b4 (aF P) j)) -
     aE (by omega) (a6 (b4 (aF P) j) (aw P)):=by
 induction j with
 | zero=>
   ext i l g v
   have h:bc (cI (fun _:U4=>(1:Matrix c c ℂ)) i l) g v=0:=by change bc (aS _) g v=0;rw[cC];rfl
   rw[show ce (b4 (aF P) 0) i l g v=_ from h];simp only[mC,nD,mG,aE,ac,b4]
   have o:aE (by omega:1+0=0+1) (a6 (aw P) (cI fun _=>1)) i l g v =aw P i l g v:=by
    have :=eW (aw P) (fun _=>1) i l g v
    simp only[n7,ite_mul,one_mul,zero_mul,pC,mj,↓reduceIte]at this;exact this
   have r:aE (by omega:0+1=0+1) (a6 (cI fun _=>1) (aw P)) i l g v =aw P i l g v:=by
    have :=eh (fun _=>1) (aw P) i l g v
    simp only[n7,ite_mul,one_mul,zero_mul,rr,mj,↓reduceIte]at this;exact this
   change 0=aE _ _ i l g v-aE _ _ i l g v;rw[o,r,sub_self]
 | succ j ih=>
   change ce (a6 (b4 (aF P) j) (aF P))=_;rw[cV (e.lQ.lR j) e.lQ,ih,e.lh]
   have d:(-1:ℂ)^(2*j)=1:=by rw[pow_mul];norm_num
   rw[d,one_smul,gE,eJ]
   have s:aE (mL (2*j) 2) (a6 (aE (by omega:1+2*j=2*j+1) (a6 (aw P) (b4 (aF P) j))) (aF P)) =
     aE (by omega) (a6 (aw P) (a6 (b4 (aF P) j) (aF P))):=by
    exact(gl (by omega:1+2*j=2*j+1) (rfl:2=2) (mL (2*j) 2) (a6 (aw P) (b4 (aF P) j)) (aF P)).trans
      (by rw[<-bY,cW])
   have t:aE (mL (2*j) 2) (a6 (aE (by omega:2*j+1=2*j+1) (a6 (b4 (aF P) j) (aw P))) (aF P)) =
     a6 (b4 (aF P) j) (a6 (aw P) (aF P)):=by
    exact(gl (by omega:2*j+1=2*j+1) (rfl:2=2) (mL (2*j) 2) (a6 (b4 (aF P) j) (aw P)) (aF P)).trans
      (by rw[<-bY])
   have w:a6 (b4 (aF P) j) (aE (add_comm 2 1) (a6 (aF P) (aw P))) =
     aE (by omega) (a6 (a6 (b4 (aF P) j) (aF P)) (aw P)):=by
    have :=gl (rfl:2*j=2*j) (add_comm 2 1) (rfl:2*j+(1+2)=2*j+3) (b4 (aF P) j) (a6 (aF P) (aw P))
    change aE rfl (a6 (aE rfl _) (aE _ _))=_;rw[this,<-bY,cW]
   ext i l g v;have y:=tU (fun M=>M i l g v) s;have z:=tU (fun M=>M i l g v) t
   have A:=tU (fun M=>M i l g v) w;simp only[kH,mJ,mC,nv,nD,ms,mG];rw[y,z,A];dsimp only[b4];ring
private def bF{c:Type*}[Fintype c][DecidableEq c](P:U4->Matrix c c ℂ):dk:=
 fun j=>b3 (b4 (aF P) (j.1+1))
private def aT{c:Type*}[Fintype c][DecidableEq c](P:U4->Matrix c c ℂ):aj:=aC (bF P)
private lemma aD.m6 {d:Type*} [Fintype d] [DecidableEq d] {P:U4->Matrix d d ℂ}
  (e:aD P):ga (bF P):=fun j=>by
 refine⟨(e.lQ.lR _).trace,(e.lP.lR _).trace,?_⟩
 dsimp only[bF];rw[j7 (e.lQ.lR _),e.li];ext g v;simp only[b3,mC,nD,a0,mG,mK,aE,ac,a7,mT]
 have c:=tU (fun ω=>ω g (v∘tQ (by omega))) (dL (aw P) (b4 (aF P) (j.1+1)))
 have h:(-1:ℂ)^(1*(2*(j.1+1)))=1:=by rw[one_mul,pow_mul];norm_num
 rw[h,one_smul]at c;simp only[ac,a7,b3,a0,mT]at c;refine sub_eq_zero.mpr (Eq.trans ?_ c)
 exact u3 fun i _=>rfl
private lemma aD.m5 {c:Type*} [Fintype c] [DecidableEq c] {P:U4->Matrix c c ℂ} (hP:aD P):bk (aT P):=
 ep hP.m6
private lemma cT{c:Type*}[Fintype c][DecidableEq c](P:U4->Matrix c c ℂ) : aT P 1=b3 (aF P):=by
 ext g v
 have l:aT P 1=((1:ℕ):ℂ)⁻¹•(fun e=>∑ j:Fin 1,(-1:ℂ)^j.1 •
   ai (show 2*(0-j.1)+2*(j.1+1)=2*1 by have :=j.2;omega) (a4 (d7 (bF P) (0-j.1) (by omega) e)
    (bF P ⟨j.1,by omega⟩ e))):=by
  dsimp only[aT,aC,oM,qD];rw[d7]
 have d:∀h,d7 (bF P) 0 h g=ba 1:=fun _=>by rw[d7];rfl
 rw[l];simp only[sH,inv_one,one_smul,tr,nZ,pow_zero,sE,d]
 change ai (zero_add 2) (a4 (ba 1) (bF P 0 g)) v=_;rw[bE,cP,one_smul];simp only[bF,nZ,b4,b3,a0]
 refine u3 fun i _=> ?_
 have :=tU (fun ω=>ω v) (aM (fun _=>1) (aF P) i i g);simpa[a7,a0,n7]using this
private def ad(F:ℝ->U4->ℂ):Prop:=∀(t:ℝ) (g:U4),∃c:ℝ × Matrix (Fin 4) (Fin 4) ℂ->ℂ,
 ContDiffAt ℝ ⊤ c (t,g.1)∧∀ᶠ p:ℝ × U4 in nhds (t,g),F p.1 p.2=c (p.1,p.2.1)
private lemma bv(c:ℂ):ad (fun _ _=>c):=fun _ _=>⟨fun _=>c,contDiffAt_const,mh fun _=>rfl⟩
private lemma ad.lV{F:U4->ℂ}(e:ap F):ad (fun _ g=>F g):=by
 intro t g;rcases e g with⟨Ft,c,heq⟩;rcases oG.mp heq with⟨o,d,h⟩
 exact⟨fun p=>Ft p.2,c.comp (t,g.1) contDiffAt_snd,s9 (nN (t,g) d) fun p l=>
  h (td.mpr ((le_max_right _ _).trans_lt (td.mp l)))⟩
private lemma ad.lU{f:ℝ->ℂ}(c:ContDiff ℝ ⊤ f):ad (fun t _=>f t):=
 fun t g=>⟨fun p=>f p.1,c.contDiffAt.comp (t,g.1) contDiffAt_fst,mh fun _=>rfl⟩
private lemma ad.lX{F:ℝ->U4->ℂ}(d:ad F)(t:ℝ):ap (F t):=by
 intro g;rcases d t g with⟨Ft,c,heq⟩
 exact⟨fun X=>Ft (t,X),c.comp g.1 (contDiffAt_const.prodMk contDiffAt_id),
  (pA t).continuousAt.eventually heq⟩
private lemma ad.continuous{F:ℝ->U4->ℂ}(e:ad F) : Continuous (qy F):=by
 rw[continuous_iff_continuousAt];rintro⟨t,g⟩;rcases e t g with⟨Ft,d,heq⟩
 have c:Continuous (fun q:ℝ × U4=>(q.1,q.2.1)):=continuous_fst.prodMk
  ((tT:Continuous (nc:U4->_)).comp tY)
 exact(ContinuousAt.comp (x:=(t,g)) d.continuousAt c.continuousAt).congr (heq.mono fun _ h=>h.symm)
private lemma ad.add{F G:ℝ->U4->ℂ}(e:ad F)(h:ad G) : ad (fun t g=>F t g+G t g):=fun t g=>by
 rcases e t g with⟨Ft,c,eF⟩;rcases h t g with⟨Gt,d,eG⟩
 exact⟨Ft+Gt,c.add d,(eF.and eG).mono fun _ ⟨a,b⟩=>congr_arg₂ (· + ·) a b⟩
private lemma ad.sub{F G:ℝ->U4->ℂ}(e:ad F)(h:ad G) : ad (fun t g=>F t g-G t g):=fun t g=>by
 rcases e t g with⟨Ft,c,eF⟩;rcases h t g with⟨Gt,d,eG⟩
 exact⟨Ft-Gt,c.sub d,(eF.and eG).mono fun _ ⟨a,b⟩=>congr_arg₂ (· - ·) a b⟩
private lemma ad.neg{F:ℝ->U4->ℂ}(d:ad F) : ad (fun t g=> -F t g):=fun t g=>by
 rcases d t g with⟨Ft,c,eF⟩;exact⟨-Ft,c.neg,eF.mono fun _ a=>tU Neg.neg a⟩
private lemma ad.mul{F G:ℝ->U4->ℂ}(e:ad F)(h:ad G) : ad (fun t g=>F t g*G t g):=fun t g=>by
 rcases e t g with⟨Ft,c,eF⟩;rcases h t g with⟨Gt,d,eG⟩
 exact⟨fun p=>Ft p*Gt p,c.mul d,(eF.and eG).mono fun _ ⟨a,b⟩=>congr_arg₂ (· * ·) a b⟩
private lemma ad.sum {c:Type*} (s:Finset c) {F:c->ℝ->U4->ℂ}
   (d:∀i∈s,ad (F i)):ad (fun t g=>∑i∈s,F i t g):=by
 classical
 induction s using nh with
 | empty=>simpa using bv 0
 | insert a s ha ih=>
   simpa only[nu ha]using (d a (pb a s)).add (ih fun i e=>d i (ox e))
private def fa(F:ℝ->U4->ℂ)(t:ℝ)(g:U4):ℂ:=deriv (fun s:ℝ=>F s g) t
private lemma ad.lF{F:ℝ->U4->ℂ}(e:ad F)(t:ℝ)(g:U4) : HasDerivAt (fun s:ℝ=>F s g) (fa F t g) t:=by
 rcases e t g with⟨Ft,c,heq⟩
 have h:HasDerivAt (fun s:ℝ=>Ft (s,g.1)) (fderiv ℝ Ft (t,g.1) (1,0)) t:=
  (c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
   ((hasDerivAt_id t).prodMk (hasDerivAt_const t g.1))
 have l:(fun s:ℝ=>F s g) =ᶠ[nhds t] (fun s:ℝ=>Ft (s,g.1)):=(n0 g).continuousAt.eventually heq
 have d:=h.congr_of_eventuallyEq l;rwa[fa,d.deriv]
private lemma eL {F:ℝ->U4->ℂ} {c:ℝ × Matrix (Fin 4) (Fin 4) ℂ->ℂ}
  {t:ℝ} {g:U4} (d:ContDiffAt ℝ ⊤ c (t,g.1))
  (heq:∀ᶠ p:ℝ × U4 in nhds (t,g),F p.1 p.2=c (p.1,p.2.1)) :
  fa F t g=fderiv ℝ c (t,g.1) (1,0):=by
 have e:HasDerivAt (fun s:ℝ=>c (s,g.1)) (fderiv ℝ c (t,g.1) (1,0)) t:=
  (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
   ((hasDerivAt_id t).prodMk (hasDerivAt_const t g.1))
 exact(e.congr_of_eventuallyEq ((n0 g).continuousAt.eventually heq)).deriv
private lemma ad.lZ{F:ℝ->U4->ℂ}(s:ad F) : ad (fa F):=by
 intro t g;rcases s t g with⟨Ft,h,heq⟩
 obtain⟨V,c,e⟩:=h.contDiffOn (m:=(⊤ : WithTop ℕ∞)) (le_refl _) (by simp);rcases oG.mp c with⟨w,l,d⟩
 refine⟨fun p=>fderiv ℝ Ft p (1,0),
  (h.fderiv_right (m:=(⊤ : WithTop ℕ∞)) (by simp)).clm_apply contDiffAt_const,?_⟩
 refine(heq.eventually_nhds.and
  ((continuous_fst.prodMk (continuous_subtype_val.comp tY)).continuousAt.eventually
   (nN (t,g.1) l))).mono fun p ⟨o,r⟩=> ?_
 exact eL (e.contDiffAt (om (oK.mem_nhds r) d)) o
private lemma ad.lJ{F:ℝ->U4->ℂ}(B:ad F)(ξ:aa) : ad (fun t g=>a5 ξ (F t) g):=by
 intro t g;rcases B t g with⟨Ft,o,heq⟩
 obtain⟨V,e,d⟩:=o.contDiffOn (m:=(⊤ : WithTop ℕ∞)) (le_refl _) (by simp);rcases oG.mp e with⟨D,s,c⟩
 refine⟨fun p=>fderiv ℝ Ft p (0,p.2*ξ.1),(o.fderiv_right (m:=(⊤ : WithTop ℕ∞)) (by simp)).clm_apply
   (contDiffAt_const.prodMk (contDiffAt_snd.mul contDiffAt_const)),?_⟩
 refine(heq.eventually_nhds.and
  ((continuous_fst.prodMk (continuous_subtype_val.comp tY)).continuousAt.eventually
   (nN (t,g.1) s))).mono fun p ⟨w,r⟩=> ?_
 have l:ContDiffAt ℝ ⊤ (fun X=>Ft (p.1,X)) p.2.1:=(d.contDiffAt (om (oK.mem_nhds r) c)).comp p.2.1
   (contDiffAt_const.prodMk contDiffAt_id)
 have heqX:∀ᶠ h in nhds p.2,F p.1 h=Ft (p.1,h.1):=(pA p.1).continuousAt.eventually w;dsimp only
 rw[bR l heqX ξ]
 have y:=((d.contDiffAt (om (oK.mem_nhds r) c)).differentiableAt (by simp)).hasFDerivAt
 have z:HasFDerivAt (fun X:Matrix (Fin 4) (Fin 4) ℂ=>(p.1,X))
   (ContinuousLinearMap.inr ℝ ℝ (Matrix (Fin 4) (Fin 4) ℂ)) p.2.1:=
  (hasFDerivAt_const p.1 p.2.1).prodMk (hasFDerivAt_id p.2.1)
 have A:HasFDerivAt (fun X:Matrix (Fin 4) (Fin 4) ℂ=>Ft (p.1,X)) _ p.2.1:=y.comp p.2.1 z
 rw[A.fderiv];rfl
private lemma ad.m2 {F:ℝ->U4->ℂ} (P:ad F) (ξ:aa) (t:ℝ) (g:U4) : fa (fun s h=>a5 ξ (F s) h) t g =
   a5 ξ (fa F t) g:=by
 rcases P t g with⟨Ft,d,heq⟩;obtain⟨V,o,e⟩:=d.contDiffOn (m:=(⊤ : WithTop ℕ∞)) (le_refl _) (by simp)
 rcases oG.mp o with⟨S,H,c⟩
 have r:∀ᶠ p:ℝ × U4 in nhds (t,g),a5 ξ (F p.1) p.2=fderiv ℝ Ft (p.1,p.2.1) (0,p.2.1*ξ.1):=by
  refine(heq.eventually_nhds.and
   ((continuous_fst.prodMk (continuous_subtype_val.comp tY)).continuousAt.eventually
    (nN (t,g.1) H))).mono fun p ⟨z,A⟩=> ?_
  have l:=e.contDiffAt (om (oK.mem_nhds A) c)
  rw[bR (l.comp p.2.1 (contDiffAt_const.prodMk contDiffAt_id))
   ((pA p.1).continuousAt.eventually z) ξ]
  have L:HasFDerivAt (fun X:Matrix (Fin 4) (Fin 4) ℂ=>Ft (p.1,X)) _ p.2.1:=
   (l.differentiableAt (by simp)).hasFDerivAt.comp p.2.1
    ((hasFDerivAt_const p.1 p.2.1).prodMk (hasFDerivAt_id p.2.1))
  change (fderiv ℝ (fun X=>Ft (p.1,X)) p.2.1) (p.2.1*ξ.1)=_;rw[L.fderiv];rfl
 have w:∀ᶠ h in nhds g,fa F t h=fderiv ℝ Ft (t,h.1) (1,0):=by
  refine(pA t).continuousAt.eventually ((heq.eventually_nhds.and ((continuous_fst.prodMk
    (continuous_subtype_val.comp tY)).continuousAt.eventually (nN (t,g.1) H))).mono fun p ⟨z,A⟩=>
    eL (e.contDiffAt (om (oK.mem_nhds A) c)) z)
 have K:=((d.fderiv_right (m:=(⊤ : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
 have B:ContDiffAt ℝ ⊤ (fun p:ℝ × Matrix (Fin 4) (Fin 4) ℂ=>fderiv ℝ Ft p (0,p.2*ξ.1)) (t,g.1):=
  (d.fderiv_right (m:=(⊤ : WithTop ℕ∞)) (by simp)).clm_apply
   (contDiffAt_const.prodMk (contDiffAt_snd.mul contDiffAt_const))
 rw[eL B r]
 have y:HasFDerivAt (fun p:ℝ × Matrix (Fin 4) (Fin 4) ℂ=>((0:ℝ),p.2*ξ.1))
   ((ContinuousLinearMap.inr ℝ ℝ (Matrix (Fin 4) (Fin 4) ℂ)).comp
    ((nA ℝ (Matrix (Fin 4) (Fin 4) ℂ) 1 ξ.1).comp (r8 ℝ ℝ (Matrix (Fin 4) (Fin 4) ℂ)))) (t,g.1):=by
  have Q:HasFDerivAt (fun X:Matrix (Fin 4) (Fin 4) ℂ=>X*ξ.1)
    (nA ℝ (Matrix (Fin 4) (Fin 4) ℂ) 1 ξ.1) g.1:=
   (nA ℝ (Matrix (Fin 4) (Fin 4) ℂ) 1 ξ.1).hasFDerivAt.congr_of_eventuallyEq
    (mh fun X=>by change X*ξ.1=1*X*ξ.1;rw[one_mul])
  exact(hasFDerivAt_const (0:ℝ) (t,g.1)).prodMk (Q.comp (t,g.1) (r8 ℝ ℝ _).hasFDerivAt)
 have N:HasFDerivAt (fun p:ℝ × Matrix (Fin 4) (Fin 4) ℂ=>fderiv ℝ Ft p (0,p.2*ξ.1))
   _ (t,g.1):=K.clm_apply y
 rw[N.fderiv]
 have D:ContDiffAt ℝ ⊤ (fun X:Matrix (Fin 4) (Fin 4) ℂ=>fderiv ℝ Ft (t,X) (1,0)) g.1:=
  ((d.fderiv_right (m:=(⊤ : WithTop ℕ∞)) (by simp)).comp g.1
   (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
 rw[bR D w ξ]
 have E:HasFDerivAt (fun X:Matrix (Fin 4) (Fin 4) ℂ=>fderiv ℝ Ft (t,X) (1,0)) _ g.1:=(K.comp g.1
   ((hasFDerivAt_const t g.1).prodMk (hasFDerivAt_id g.1))).clm_apply
    (hasFDerivAt_const ((1:ℝ),(0:Matrix (Fin 4) (Fin 4) ℂ)) g.1)
 rw[E.fderiv];have G:=d.isSymmSndFDerivAt (by simp) (1,0) (0,g.1*ξ.1)
 change (fderiv ℝ Ft (t,g.1)) (0,1*0*ξ.1) +(fderiv ℝ (fderiv ℝ Ft) (t,g.1)) (1,0) (0,g.1*ξ.1) =
  (fderiv ℝ Ft (t,g.1)) 0 +(fderiv ℝ (fderiv ℝ Ft) (t,g.1)) (0,g.1*ξ.1) (1,0)
 simp only[one_mul,zero_mul,Prod.mk_zero_zero,map_zero,zero_add];exact G
private def c7{p:ℕ}(ω:ℝ->b7 p):Prop:=∀v:Fin p->aa,ad (fun t g=>ω t g v)
private lemma ke {p:ℕ} (ω:ℝ->b7 p) (d:c7 ω) (W:∀t∈o6 (0:ℝ) 1,aL (ω t)) : ∃z:b7 p,aq z∧aL z ∧
     ∀(g:U4) (v:Fin (p+1)->aa),bc z g v=∫ t in (0:ℝ)..1,bc (ω t) g v:=by
 let z:b7 p:=fun g=>{
     toFun:=fun v=>∫ t in (0:ℝ)..1,ω t g v
     map_update_add':=fun v i x y=>by
      simp_rw[(ω _ g).map_update_add]
      exact pB (((d _).continuous.comp (n0 g)).intervalIntegrable 0 1)
       (((d _).continuous.comp (n0 g)).intervalIntegrable 0 1)
     map_update_smul':=fun v i c x=>by simp_rw[(ω _ g).map_update_smul];exact qP c _
     map_eq_zero_of_eq':=fun v i j heq N=>by
      simp_rw[(ω _ g).map_eq_zero_of_eq v heq N,intervalIntegral.integral_zero] }
 have K:∀(v:Fin p->aa) (ξ:aa) (g:U4) (s:ℝ),HasDerivAt (fun r=>z (ah g ξ r) v)
      (∫ t in (0:ℝ)..1,a5 ξ (fun h=>ω t h v) (ah g ξ s)) s:=by
   intro v ξ g s
   rcases ((isCompact_uIcc (a:=(0:ℝ)) (b:=1)).prod isCompact_univ).exists_bound_of_continuousOn
     ((d v).lJ ξ).continuous.continuousOn with⟨C,L⟩
   have G:=((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (rB (0:ℝ) 1))
      (F:=fun r t=>ω t (ah g ξ r) v)
      (F':=fun r t=>a5 ξ (fun h=>ω t h v) (ah g ξ r))
      (bound:=fun _=>C)
      (nN s zero_lt_one)
      (mh fun r=>((d v).continuous.comp (n0 (ah g ξ r))).aestronglyMeasurable)
      (((d v).continuous.comp (n0 (ah g ξ s))).integrableOn_Ioc)
      (((d v).lJ ξ).continuous.comp (n0 (ah g ξ s))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t E r _=>
       L (t,ah g ξ r) ⟨by rw[qr zero_le_one];exact oF E,mem_univ _⟩)
      (integrable_const C)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ r _=>
       ((d v).lX t).lE g ξ r)).2).congr_of_eventuallyEq
     (mh fun r=>ns zero_le_one)
   rwa[<-ns zero_le_one]at G
 have A:∀(v:Fin p->aa) (ξ:aa) (g:U4),a5 ξ (fun h=>z h v) g=∫ t in (0:ℝ)..1,a5 ξ (fun h=>ω t h v) g:=
   fun v ξ g=>by have h:=(K v ξ g 0).deriv;rwa[aO]at h
 have o:aq z:={
     cont:=fun v=>by
      rcases ((isCompact_uIcc (a:=(0:ℝ)) (b:=1)).prod isCompact_univ).exists_bound_of_continuousOn
       (d v).continuous.continuousOn with⟨C,L⟩
      have Y:Continuous (fun g:U4=>∫ t in rB (0:ℝ) 1,ω t g v):=os
        (fun g=>((d v).continuous.comp (n0 g)).aestronglyMeasurable)
        (fun g=>ae_restrict_of_forall_mem measurableSet_Ioc fun t E=>
         L (t,g) ⟨by rw[qr zero_le_one];exact oF E,mem_univ _⟩)
        (integrable_const C)
        (mh fun t=>((d v).lX t).continuous)
      have heq:(fun g:U4=>z g v)=fun g:U4=>∫ t in rB (0:ℝ) 1,ω t g v:=
       funext fun _=>ns zero_le_one
      rwa[heq]
     lD:=fun v ξ g s=>by rw[A];exact K v ξ g s
     ls:=fun v ξ=>by
      simp_rw[A]
      rcases ((isCompact_uIcc (a:=(0:ℝ)) (b:=1)).prod isCompact_univ).exists_bound_of_continuousOn
       ((d v).lJ ξ).continuous.continuousOn with⟨C,L⟩
      have Y:Continuous (fun g:U4=>∫ t in rB (0:ℝ) 1,a5 ξ (fun h=>ω t h v) g):=os
        (fun g=>(((d v).lJ ξ).continuous.comp (n0 g)).aestronglyMeasurable)
        (fun g=>ae_restrict_of_forall_mem measurableSet_Ioc fun t E=>
         L (t,g) ⟨by rw[qr zero_le_one];exact oF E,mem_univ _⟩)
        (integrable_const C)
        (mh fun t=>(((d v).lX t).lJ ξ).continuous)
      have heq:(fun g:U4=>∫ t in (0:ℝ)..1,a5 ξ (fun h=>ω t h v) g) =
        fun g:U4=>∫ t in rB (0:ℝ) 1,a5 ξ (fun h=>ω t h v) g:=
       funext fun _=>ns zero_le_one
      rwa[heq]
     lN:=fun v g c e l=>by
      simp only[A];simp_rw[cY ((d v).lX _) g c e l]
      have Z:Continuous (fun t:ℝ=>a5 e (fun h=>ω t h v) g):=((d v).lJ e).continuous.comp (n0 g)
      have P:Continuous (fun t:ℝ=>c•a5 e (fun h=>ω t h v) g):=Z.const_smul c
      have Q:Continuous (fun t:ℝ=>a5 l (fun h=>ω t h v) g):=((d v).lJ l).continuous.comp (n0 g)
      rw[pB (P.intervalIntegrable 0 1) (Q.intervalIntegrable 0 1),qP] }
 have H:aL z:=fun g v i hi=>by
   change ∫ t in (0:ℝ)..1,ω t g v=0;rw[ns zero_le_one]
   exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t E=>W t (oF E) g v i hi
 refine⟨z,o,H,fun g v=> ?_⟩
 rw[cR o,ms];have D:∀t:ℝ,aq (ω t):=fun t=>av.lv (fun u=>(d u).lX t)
 have heq:∀t:ℝ,bc (ω t) g v=ez (ω t) (D t) g v+dx (ω t g) v:=fun t=>by rw[cR (D t)];rfl
 simp_rw[heq]
 have S:Continuous (fun t:ℝ=>ez (ω t) (D t) g v):=continuous_const.mul <| u2 _ fun B _=>
     continuous_const.mul (((d _).lJ _).continuous.comp (n0 g))
 have T:Continuous (fun t:ℝ=>dx (ω t g) v):=by
   cases p with
   | zero=>exact tS
   | succ p=>
     exact continuous_const.mul <| u2 _ fun B _=>continuous_const.mul ((d _).continuous.comp (n0 g))
 rw[pB (S.intervalIntegrable 0 1) (T.intervalIntegrable 0 1)];congr 1
 · simp only[ez,mW,mV,A]
   have U:∀(ξ:aa) (w:Fin p->aa),Continuous (fun t:ℝ=>a5 ξ (fun h=>ω t h w) g):=fun ξ w=>
     ((d w).lJ ξ).continuous.comp (n0 g)
   rw[nG,pg fun B _=>
     (continuous_const.mul (U (v (B 0)) (fun i=>v (B i.succ)))).intervalIntegrable 0 1]
   congr 1;refine u3 fun B _=>(nG _ _).symm
 · cases p with
   | zero=>simp[dx]
   | succ p=>
     simp only[dx,mW,mV]
     have V:∀(c:ℂ) (w:Fin (p+1)->aa),Continuous (fun t:ℝ=>c*ω t g w):=
      fun c w=>continuous_const.mul ((d w).continuous.comp (n0 g))
     rw[nG,pg fun B _=>(V (a9 B) _).intervalIntegrable 0 1];congr 1;refine u3 fun B _=>(nG _ _).symm
private lemma kf {w:Type*} [Fintype w] [DecidableEq w] (P:ℝ->U4->Matrix w w ℂ)
  (T:∀i j:w,ad (fun t g=>P t g i j))
  (G:∀t:ℝ,aD (P t)) :
  let D:ℝ->U4->Matrix w w ℂ:=fun t g i l=>fa (fun s h=>P s h i l) t g
  let β:ℝ->aR w 1:=fun t=>(I/2)•bm (b6 (P t)
       (b6 (D t) (an (P t))-bm (an (P t)) (D t))) (P t)
  let γ:ℝ->U4->Matrix w w ℂ:=fun t g=>D t g*P t g-P t g*D t g
  ∀(t:ℝ) (a b:w) (g:U4) (v:Fin 2->aa),fa (fun s h=>aF (P s) a b h v) t g =
       (ce (β t)-(a6 (aw (P t)) (β t)+a6 (β t) (aw (P t))) +
          (b6 (γ t) (aF (P t))-bm (aF (P t)) (γ t))) a b g v:=by
 intro D β γ t a b g v;have c2:∀i l,ad (fun t g=>D t g i l):=fun i l=>(T i l).lZ
 have K:D t g*P t g+P t g*D t g=D t g:=by
  ext x y;have f1:∀s,(P s g*P s g) x y=P s g x y:=fun s=>tV (tV ((G s).lH g) x) y
  have gt:HasDerivAt (fun s=>∑ l:w,P s g x l*P s g l y)
       (∑ l:w,(D t g x l*P t g l y+P t g x l*D t g l y)) t:=
    mX fun l _=>((T x l).lF t g).mul ((T l y).lF t g)
  have h0:HasDerivAt (fun s=>P s g x y) (D t g x y) t:=(T x y).lF t g
  have heq:=(gt.congr_of_eventuallyEq (mh fun s=>by simpa only[mc]using(f1 s).symm)).unique h0
  simpa[mc,mq]using heq
 have au:P t g*D t g*P t g=0:=by
  have h1:=tU (fun X=>P t g*X) K;simp only[mul_add,<-mg,(G t).lH g]at h1;exact add_eq_right.mp h1
 let Q:=P t g;let R:=D t g;let o:=O (v 0) (P t) g;let r:=O (v 1) (P t) g
 let R0:=O (v 0) (D t) g;let R1:=O (v 1) (D t) g;have hQ:Q*Q=Q:=(G t).lH g;have hR:R*Q+Q*R=R:=K
 have ab:Q*R*Q=0:=au;have V:∀ξ:aa,O ξ (P t) g*Q+Q*O ξ (P t) g=O ξ (P t) g:=fun ξ=>by
  ext x y;have :=tU (fun M=>M x y g ![ξ]) (G t).ly
  simp only[mJ,nv,ms,bm,b6,aE,ac,aG,aM,a0,mf,tW,(G t).lw,mc]at this ⊢
  rw[<-this];congr 1;exact u3 fun l _=>mul_comm _ _
 have e3:∀ξ:aa,Q*O ξ (P t) g*Q=0:=fun ξ=>by
  have h1:=tU (fun X=>Q*X) (V ξ);simp only[mul_add,<-mg,hQ]at h1;exact add_eq_right.mp h1
 have d1:∀(ξ:aa) (x y:w),HasDerivAt (fun s=>O ξ (P s) g x y) (O ξ (D t) g x y) t:=fun ξ x y=>by
    have hd:=((T x y).lJ ξ).lF t g;rwa[(T x y).m2 ξ t g]at hd
 have f2:fa (fun s h=>aF (P s) a b h v) t g =(I/2) *(R*(o*r-r*o)*Q +Q*(R0*r+o*R1-R1*o-r*R0)*Q +
         Q*(o*r-r*o)*R) a b:=by
  have fn:∀s,aF (P s) a b g v=(I/2) *∑ x:w,∑ y:w,P s g a x *
          (∑ z:w,(O (v 0) (P s) g x z*O (v 1) (P s) g z y -
            O (v 1) (P s) g x z*O (v 0) (P s) g z y)) *
          P s g y b:=fun s=>by
    have :=tV (tV ((G s).lO g v) a) b;rw[this,mH,tW];congr 1;simp only[mc,mC,mN]
    rw[mE];refine u3 fun x _=>u3 fun y _=>by rw[<-mK]
  have h2:HasDerivAt (fun s=>aF (P s) a b g v) ((I/2)*∑ x:w,∑ y:w,
          ((R a x*(∑ z:w,(o x z*r z y-r x z*o z y)) +Q a x*(∑ z:w,((R0 x z*r z y+o x z*R1 z y) -
             (R1 x z*o z y+r x z*R0 z y))))*Q y b +
           Q a x*(∑ z:w,(o x z*r z y-r x z*o z y))*R y b)) t:=by
    refine(pO (I/2) <| mX fun x _=>mX fun y _=> ?_).congr_of_eventuallyEq (mh fn)
    exact(((T a x).lF t g).mul (mX fun z _=>((d1 (v 0) x z).mul (d1 (v 1) z y)).sub
          ((d1 (v 1) x z).mul (d1 (v 0) z y)))).mul ((T y b).lF t g)
  rw[fa,h2.deriv];congr 1
  have h3:∀X Y Z:Matrix w w ℂ,(X*Y*Z) a b=∑ x:w,∑ y:w,X a x*Y x y*Z y b:=fun X Y Z=>by
    simp only[mc,mN];exact mE
  simp only[mJ,h3,<-mq];refine u3 fun x _=>u3 fun y _=>by
    simp only[mJ,mC,mc,add_mul,sub_mul,mul_add,mul_sub,md,mN,<-mq, <-mK];refine u3 fun z _=>by ring
 have E:bj (cI (D t)):=fun x y _=>(c2 x y).lX t
 have a3:bj (b6 (D t) (an (P t))-bm (an (P t)) (D t)):=
  ((E.m4 (G t).lz).cast _).sub (((G t).lz.m4 E).cast _)
 have c3:ce (b6 (D t) (an (P t))-bm (an (P t)) (D t)) =a6 (ce (cI (D t))) (an (P t)) +
       a6 (an (P t)) (ce (cI (D t))):=by
  ext x y g' u
  change bc (ac (zero_add 1) (a6 (cI (D t)) (an (P t)) x y) -
    ac (add_zero 1) (a6 (an (P t)) (cI (D t)) x y)) g' u=_
  rw[kP ((E.m4 (G t).lz x y).cast (zero_add 1)).lv (((G t).lz.m4 E x y).cast (add_zero 1)).lv,cu,cu]
  have e1:=tU (fun M=>M x y g' u) (cV E (G t).lz);have e2:=tU (fun M=>M x y g' u) (cV (G t).lz E)
  rw[(G t).lC,co]at e1;rw[(G t).lC,eK]at e2
  simp only[ce,mJ,mH,oz,nv,nD,mU,qH,ms,mG,mf,pf,tW,mul_zero,add_zero,zero_add,pow_one,
    aE,ac,a7]at e1 e2 ⊢
  have hu:u∘tQ (tU (· + 1) (zero_add 1))=u:=by ext k;rfl
  have h4:u∘tQ (mL 0 1)=u:=by ext k;rfl
  rw[h4]at e1;simp only[hu];rw[e1,e2];ring
 have eb:ce (β t) a b g v=(I/2) *(o*(R*r-r*R)*Q-r*(R*o-o*R)*Q +Q*(R0*r-R1*o+o*R1-r*R0)*Q -
      Q*(R*o-o*R)*r+Q*(R*r-r*R)*o) a b:=by
  let H:=b6 (D t) (an (P t))-bm (an (P t)) (D t);have e4:bj (b6 (P t) H):=((G t).lS.m4 a3).cast _
  have ec:bj (bm (b6 (P t) H) (P t)):=(e4.m4 (G t).lS).cast _;change bc ((I/2)•_) g v=_
  rw[dH (I/2) (ec a b).lv];simp only[mU,mf,tW];congr 1;change bc (ac (add_zero 1) _) g v=_;rw[cu]
  have e_out:=tU (fun M=>M a b g v) (cV e4 (G t).lS)
  have S:∀x y (ξ:aa),H x y g ![ξ]=(R*O ξ (P t) g-O ξ (P t) g*R) x y:=fun x y ξ=>by
       simp only[H,mC,nD,mG,b6,bm,aE,ac,aM,aG,a0,mf,tW,(G t).lw,mc]
       congr 1;exact u3 fun l _=>mul_comm _ _
  have be:∀x y (ξ:aa),ce (cI (D t)) x y g ![ξ]=O ξ (D t) g x y:=fun x y ξ=>d5 (E x y).lv g ![ξ]
  have h5:ce (b6 (P t) H) =a6 (an (P t)) H +b6 (P t) (a6 (ce (cI (D t))) (an (P t)) +
            a6 (an (P t)) (ce (cI (D t)))):=by
    ext x y g' u;change bc (ac (zero_add 1) _) g' u=_;rw[cu]
    have :=tU (fun M=>M x y g' u) (cV (G t).lS a3);rw[c3,pow_zero,one_smul]at this
    have hu:u∘tQ (tU (· + 1) (zero_add 1))=u:=by ext k;rfl
    change (ce _ x y g') (u∘tQ (tU (· + 1) (zero_add 1)))=_;rw[hu,this];rfl
  have h6:v∘tQ (tU (· + 1) (add_zero 1))=v:=by ext k;rfl
  change (ce (a6 (b6 (P t) H) (cI (P t))) a b g) (v∘tQ (tU (· + 1) (add_zero 1)))=_
  rw[h6,e_out,h5,pow_one]
  let Z:aR w 2:=a6 (an (P t)) H +b6 (P t) (a6 (ce (cI (D t))) (an (P t)) +
       a6 (an (P t)) (ce (cI (D t))))
  have fp:∀x y,Z x y g v =(o*(R*r-r*R)-r*(R*o-o*R) +Q*(R0*r-R1*o+o*R1-r*R0)) x y:=fun x y=>by
    simp only[Z,mJ,nv,ms,eh,a0,a6,bX,(G t).lw,S,be]
    have U:∀(X Y:Matrix w w ℂ) (i j:w),(X*Y) i j=∑ l:w,X i l*Y l j:=fun _ _ _ _=>rfl
    simp only[mJ,mC,U];dsimp only[Q,R,o,r,R0,R1];simp only[mul_add,mul_sub,md,mq,mK];abel
  have ft:(a6 Z (cI (P t)) a b g) (v∘tQ (mL 1 0)) =(o*(R*r-r*R)*Q-r*(R*o-o*R)*Q +
         Q*(R0*r-R1*o+o*R1-r*R0)*Q) a b:=by
    have g3:=tU (fun ω=>ω v) (aG Z (P t) a b g);simp only[a7,a0,mf,tW,fp]at g3
    have h7:v∘tQ (mL 1 0)=v∘tQ (add_zero 2):=by ext k;rfl
    rw[h7,g3];have U:∀X Y:Matrix w w ℂ,(X*Y) a b=∑ l:w,X a l*Y l b:=fun _ _=>rfl
    simp only[mJ,mC,U,<-mq, <-mK];exact u3 fun l _=>by dsimp[Q];ring
  have g0:a6 (b6 (P t) H) (an (P t)) a b g v =(Q*(R*o-o*R)*r-Q*(R*r-r*R)*o) a b:=by
    have hl:∀x y (ξ:aa),b6 (P t) H x y g ![ξ] =(Q*(R*O ξ (P t) g-O ξ (P t) g*R)) x y:=fun x y ξ=>by
       simp only[b6,aE,ac,aM,a0,mf,tW,S];rfl
    simp only[a6,a0,bX,hl,(G t).lw]
    have U:∀X Y:Matrix w w ℂ,(X*Y) a b=∑ l:w,X a l*Y l b:=fun _ _=>rfl;simp only[mC,U,<-mK]
    exact u3 fun l _=>rfl
  change (a6 Z (cI (P t)) a b g) (v∘tQ (mL 1 0)) +(-1:ℂ)*a6 (b6 (P t) H) (an (P t)) a b g v=_
  rw[ft,g0];simp only[mJ,mC];ring
 have cf:∀x y (ξ:aa),β t x y g ![ξ] =(I/2)*(Q*(R*O ξ (P t) g-O ξ (P t) g*R)*Q) x y:=fun x y ξ=>by
    simp only[β,mH,mU,mf,tW];congr 1;simp only[bm,b6,aE,ac,aG,aM,a0,mf,tW,mC,nD,mG,(G t).lw,mc]
    refine u3 fun d _=>by
       rw[mul_comm (P t g d y)];congr 1;refine u3 fun c _=>by
          congr 1;rw[<-mK,<-mK];exact u3 fun e _=>by dsimp[Q,R];ring
 have ck:∀x y (ξ:aa),aw (P t) x y g ![ξ] =(O ξ (P t) g*Q-Q*O ξ (P t) g) x y:=fun x y ξ=>by
  simp only[aw,mC,nD,mG,bm,b6,aE,ac,aG,aM,a0,mf,tW,(G t).lw,mc]
  congr 1;exact u3 fun l _=>mul_comm _ _
 have U:∀X Y:Matrix w w ℂ,(X*Y) a b=∑ l:w,X a l*Y l b:=fun _ _=>rfl
 have es:(a6 (aw (P t)) (β t)+a6 (β t) (aw (P t))) a b g v =(I/2) *((o*Q-Q*o)*(Q*(R*r-r*R)*Q) -
         (r*Q-Q*r)*(Q*(R*o-o*R)*Q) +
         (Q*(R*o-o*R)*Q)*(r*Q-Q*r) -
         (Q*(R*r-r*R)*Q)*(o*Q-Q*o)) a b:=by
  simp only[mJ,nv,ms,a6,a0,bX,ck,cf,mC,U, <-mq,<-mK,md];exact u3 fun l _=>by dsimp[o,r];ring
 have g1:(b6 (γ t) (aF (P t))-bm (aF (P t)) (γ t)) a b g v =(I/2) *((R*Q-Q*R)*(Q*(o*r-r*o)*Q) -
         (Q*(o*r-r*o)*Q)*(R*Q-Q*R)) a b:=by
  have g2:∀x y,aF (P t) x y g v =(I/2)*(Q*(o*r-r*o)*Q) x y:=fun x y=>by
    simpa[Q,o,r]using tV (tV ((G t).lO g v) x) y
  simp only[mC,nD,mG,b6,bm,aE,ac,aM,aG,a0,mf,tW,g2,γ,U,<-mK,md];exact u3 fun l _=>by dsimp[Q,R];ring
 rw[f2]
 change _=ce (β t) a b g v - (a6 (aw (P t)) (β t)+a6 (β t) (aw (P t))) a b g v +
  (b6 (γ t) (aF (P t))-bm (aF (P t)) (γ t)) a b g v
 rw[eb,es,g1];have ev:∀x y z:ℂ,(I/2)*x-(I/2)*y+(I/2)*z =(I/2)*(x-y+z):=fun _ _ _=>by ring
 rw[ev];congr 1;have d2:o*Q+Q*o=o:=V (v 0);have df:r*Q+Q*r=r:=V (v 1);have L:Q*o*Q=0:=e3 (v 0)
 have N:Q*r*Q=0:=e3 (v 1)
 have g4:∀A:Matrix w w ℂ,A*Q+Q*A=A->Q*A*Q=0->(R*A-A*R)*Q=Q*(R*A-A*R)*Q:=fun A hA W=>by
  calc (R*A-A*R)*Q=(R*Q+Q*R)*A*Q-(A*Q+Q*A)*R*Q:=by
          rw[hR,hA];noncomm_ring
    _ = R*(Q*A*Q)-A*(Q*R*Q)+Q*(R*A-A*R)*Q:=by noncomm_ring
    _ = Q*(R*A-A*R)*Q:=by rw[W,ab];simp
 have g5:∀A:Matrix w w ℂ,A*Q+Q*A=A->Q*A*Q=0->Q*(R*A-A*R)=Q*(R*A-A*R)*Q:=fun A hA W=>by
  calc Q*(R*A-A*R)=Q*R*(A*Q+Q*A)-Q*A*(R*Q+Q*R):=by
          rw[hR,hA];noncomm_ring
    _ = Q*(R*A-A*R)*Q+(Q*R*Q)*A-(Q*A*Q)*R:=by noncomm_ring
    _ = Q*(R*A-A*R)*Q:=by rw[W,ab];simp
 have bu:∀A B:Matrix w w ℂ,Q*A*Q=0->(A*Q-Q*A)*(Q*B*Q)=A*(Q*B*Q):=fun A B W=>by
  calc (A*Q-Q*A)*(Q*B*Q)=A*(Q*Q)*B*Q-(Q*A*Q)*B*Q:=by
          noncomm_ring
    _ = A*(Q*B*Q):=by rw[hQ,W];noncomm_ring
 have c1:∀A B:Matrix w w ℂ,Q*A*Q=0->(Q*B*Q)*(A*Q-Q*A) = -(Q*B*Q)*A:=fun A B W=>by
  calc (Q*B*Q)*(A*Q-Q*A)=Q*B*(Q*A*Q)-Q*B*(Q*Q)*A:=by
          noncomm_ring
    _ = -(Q*B*Q)*A:=by rw[hQ,W];noncomm_ring
 have h9:(o*r-r*o)*Q=Q*(o*r-r*o)*Q:=by
  calc (o*r-r*o)*Q
       = (o*Q+Q*o)*r*Q-(r*Q+Q*r)*o*Q:=by rw[d2,df];noncomm_ring
    _ = o*(Q*r*Q)-r*(Q*o*Q)+Q*(o*r-r*o)*Q:=by noncomm_ring
    _ = Q*(o*r-r*o)*Q:=by rw[L,N];simp
 have ha:Q*(o*r-r*o)=Q*(o*r-r*o)*Q:=by
  calc Q*(o*r-r*o)
       = Q*o*(r*Q+Q*r)-Q*r*(o*Q+Q*o):=by rw[d2,df];noncomm_ring
    _ = Q*(o*r-r*o)*Q+(Q*o*Q)*r-(Q*r*Q)*o:=by noncomm_ring
    _ = Q*(o*r-r*o)*Q:=by rw[L,N];simp
 let B1:=Q*(R*r-r*R)*Q;let B0:=Q*(R*o-o*R)*Q;let M0:=Q*(o*r-r*o)*Q
 have hM:R*((o*r-r*o)*Q) +Q*(R0*r+o*R1-R1*o-r*R0)*Q +(Q*(o*r-r*o))*R =
    (o*((R*r-r*R)*Q)-r*((R*o-o*R)*Q) +Q*(R0*r-R1*o+o*R1-r*R0)*Q - (Q*(R*o-o*R))*r+(Q*(R*r-r*R))*o) -
    ((o*Q-Q*o)*B1-(r*Q-Q*r)*B0 +B0*(r*Q-Q*r)-B1*(o*Q-Q*o)) +
    ((R*Q-Q*R)*M0-M0*(R*Q-Q*R)):=by
  have r1:(R*r-r*R)*Q=B1:=g4 r df N;have r2:(R*o-o*R)*Q=B0:=g4 o d2 L
  have r3:Q*(R*o-o*R)=B0:=g5 o d2 L;have r4:Q*(R*r-r*R)=B1:=g5 r df N;have r5:(o*r-r*o)*Q=M0:=h9
  have r6:Q*(o*r-r*o)=M0:=ha;have s1:(o*Q-Q*o)*B1=o*B1:=bu o _ L;have s2:(r*Q-Q*r)*B0=r*B0:=bu r _ N
  have s3:B0*(r*Q-Q*r) = -B0*r:=c1 r _ N;have s4:B1*(o*Q-Q*o) = -B1*o:=c1 o _ L
  have s5:(R*Q-Q*R)*M0=R*M0:=bu R _ ab;have s6:M0*(R*Q-Q*R) = -M0*R:=c1 R _ ab
  rw[r1,r2,r3,r4,r5,r6,s1,s2,s3,s4,s5,s6];noncomm_ring
 simpa only[B1,B0,M0,mJ,mC,mg]using tV (tV hM a) b
private lemma iG {j:Fin 6} {α l:b7 (2*(j.1+1))} {d:b7 (2*j.1+1)} (o:aq d) (r:aL d)
  (h:∀(g:U4) (v:Fin (2*(j.1+1))->aa),α g v-l g v=bc d g v) :
  ∃e:b7 (2*(j.1+1)-1),aq e∧aL e ∧α-l=ac (by omega) (bc e):=by
 have c:2*j.1+1=2*(j.1+1)-1:=by omega
 refine⟨ac c d,o.cast c,r.cast c,?_⟩
 rw[cu];ext g v;simp only[nD,mG,ac,a7]
 have s:(v∘tQ (by omega:2*(j.1+1)-1+1=2*(j.1+1))) ∘tQ (tU (· + 1) c)=v:=by ext k;rfl
 rw[s];exact h g v
private lemma cp {c:Type*} [Fintype c] {p d q r:ℕ} (e:p=d) (g:d+q=r) (A:aR c p) (B:aR c q) :
  aE g (a6 (aE e A) B)=aE (by omega:p+q=r) (a6 A B):=by
 subst e;rfl
private lemma dz {c:Type*} [Fintype c] {p q d r:ℕ} (e:q=d) (g:p+d=r) (A:aR c p) (B:aR c q) :
  aE g (a6 A (aE e B))=aE (by omega:p+q=r) (a6 A B):=by
 subst e;rfl
private lemma gM {D:Type*} [Fintype D] [DecidableEq D] (M:ℝ->aR D 2) (d:aR D 2) (m:ℕ) (t:ℝ) (g:U4)
  (S:∀(a b:D) (u:Fin 2->aa),HasDerivAt (fun s=>M s a b g u) (d a b g u) t)
  (v:Fin (2*(m+1))->aa) :
  HasDerivAt (fun s=>b3 (b4 (M s) (m+1)) g v) (((m+1:ℕ):ℂ)*b3 (a6 (b4 (M t) m) d) g v) t:=by
 have A:∀(k:ℕ) (a b:D) (u:Fin (2*k)->aa),HasDerivAt (fun s=>b4 (M s) k a b g u)
      (∑ r:Fin k,aE (by omega:2*r.1+2+2*(k-1-r.1)=2*k)
        (a6 (a6 (b4 (M t) r.1) d) (b4 (M t) (k-1-r.1))) a b g u) t:=by
  intro k;induction k with
  | zero=>intro a b u;simpa[b4,cI]using hasDerivAt_const t _
  | succ k ih=>
    intro a b u
    have hd:HasDerivAt (fun s=>a6 (b4 (M s) k) (M s) a b g u) (a6 (fun x y h=>{
            toFun:=fun w=>∑ r:Fin k,aE (by omega:2*r.1+2+2*(k-1-r.1)=2*k)
               (a6 (a6 (b4 (M t) r.1) d) (b4 (M t) (k-1-r.1))) x y h w
            map_update_add':=fun w T x1 x2=>by simp[mq]
            map_update_smul':=fun w T c x1=>by simp[mD,md]
            map_eq_zero_of_eq':=fun w i1 i2 heq U=>mz fun r _=>
               (aE _ _ x y h).map_eq_zero_of_eq w heq U })
           (M t) a b g u +
          a6 (b4 (M t) k) d a b g u) t:=by
      simp only[a6,a0,b2];rw[<-mq];refine mX fun l _=> ?_
      rw[<-mul_add,<-mq];refine pO _ (mX fun P _=> ?_)
      exact((ih a l (fun x=>u (P (m8 2 x)))).const_mul (a9 P)).mul
        (S l b (fun y=>u (P (m9 (2*k) y))))
    refine hd.congr_deriv ?_
    rw[pl];congr 1
    · simp only[a6,a0,b2,mW,mV]
      have E:∀r:Fin k,aE (by omega:2*k+2=2*(k+1)) (a6 (aE (by omega:2*r.1+2+2*(k-1-r.1)=2*k)
              (a6 (a6 (b4 (M t) r.1) d) (b4 (M t) (k-1-r.1)))) (M t)) =
           aE (by omega:2*r.1+2+2*(k-r.1)=2*(k+1))
            (a6 (a6 (b4 (M t) r.1) d) (b4 (M t) (k-r.1))):=fun r=>by
        have L:k-r.1=(k-1-r.1)+1:=by omega
        have V:∀(q s:ℕ) (h:q=s+1),b4 (M t) q=aE (by omega:2*s+2=2*q) (a6 (b4 (M t) s) (M t)):=
           by intro q s h;subst h;rfl
        rw[cp,V _ _ L,dz,<-bY,cW]
      calc _ = ∑ r:Fin k,a6
            (aE (by omega:2*r.1+2+2*(k-1-r.1)=2*k) (a6 (a6 (b4 (M t) r.1) d) (b4 (M t) (k-1-r.1))))
            (M t) a b g u:=by
            simp only[a6,a0,b2];rw[mE];refine u3 fun l _=> ?_
            simp only[md];rw[mE];refine u3 fun P _=> ?_
            simp only[mN,md]
        _ = _:=u3 fun r _=>by
            simp only[tq];have :=tU (fun X=>X a b g u) (E r);simpa[aE,ac,a7]using this
    · have G:k+1-1-k=0:=by omega
      have W:∀(q:ℕ) (h:q=0),b4 (M t) q=aE (by omega:0=2*q) (cI (fun _=>1)):=by intro q h;subst h;rfl
      change _=aE _ (a6 (a6 (b4 (M t) k) d) (b4 (M t) (k+1-1-k))) a b g u;rw[W _ G,dz];symm
      have h1:2*k+2=2*(k+1):=by omega
      have Q:2*k+2+0=2*(k+1):=by omega
      have :=tU (fun ω=>ω (u∘tQ h1)) (aG (a6 (b4 (M t) k) d) (fun _=>1) a b g)
      simp only[a7,n7,ite_smul,one_smul,zero_smul,pC,mj,↓reduceIte]at this
      have Y:(u∘tQ h1)∘tQ (add_zero (2*k+2))=u∘tQ Q:=by ext i;rfl
      have Z:u∘tQ h1=u:=by ext i;rfl
      rw[Y,Z]at this;exact this
 have hs:=mX (u:=mI) fun i _=>A (m+1) i i v
 refine(hs.congr_of_eventuallyEq (mh fun s=>by simp[b3,a0])).congr_deriv ?_
 rw[mE]
 have e:∀a b:ℕ,aE (by omega:2*a+2*b=2*(a+b))
      (a6 (b4 (M t) a) (b4 (M t) b))=b4 (M t) (a+b):=fun a b=>by
  induction b with
  | zero=>
    ext x y h w;dsimp only[b4];have :=tU (fun ω=>ω w) (aG (b4 (M t) a) (fun _=>1) x y h)
    simpa[aE,ac,a7,a0,n7]using this
  | succ b ihb=>
    change aE _ (a6 (b4 (M t) a) (a6 (b4 (M t) b) (M t))) =a6 (b4 (M t) (a+b)) (M t)
    rw[<-ihb,<-bY,cW];exact(cp _ rfl _ _).symm
 have H:∀r:Fin (m+1),∑ i:D,aE (by omega:2*r.1+2+2*(m-r.1)=2*(m+1))
      (a6 (a6 (b4 (M t) r.1) d) (b4 (M t) (m-r.1))) i i g v =
    b3 (a6 (b4 (M t) m) d) g v:=fun r=>by
  have z:=tU (fun ω=>ω g (v∘tQ (by omega))) (dL (a6 (b4 (M t) r.1) d) (b4 (M t) (m-r.1)))
  have a1:(-1:ℂ)^((2*r.1+2)*(2*(m-r.1)))=1:=by
    have:(2*r.1+2)*(2*(m-r.1))=2*((r.1+1)*(2*(m-r.1))):=by ring
    rw[this,pow_mul];norm_num
  rw[a1,one_smul]at z
  have o:aE (by omega:2*(m-r.1)+(2*r.1+2)=2*m+2) (a6 (b4 (M t) (m-r.1)) (a6 (b4 (M t) r.1) d)) =
      a6 (b4 (M t) m) d:=by
    have K:m-r.1+r.1=m:=by omega
    rw[<-bY,cW]
    have N:aE (by omega:2*(m-r.1)+2*r.1=2*m) (a6 (b4 (M t) (m-r.1)) (b4 (M t) r.1)) =
        aE (tU (2 * ·) K) (b4 (M t) (m-r.1+r.1)):=by
      rw[<-e (m-r.1) r.1,cW]
    have Q:=cp (by omega:2*(m-r.1)+2*r.1=2*m) (rfl:2*m+2=2*m+2)
      (a6 (b4 (M t) (m-r.1)) (b4 (M t) r.1)) d
    rw[<-Q,N];clear Q N;generalize m-r.1+r.1=q at K ⊢;subst K;rfl
  simp only[aE,ac,a7,b3,a0,mT] at z o ⊢;exact z.trans (u3 fun i _=>tU (fun X=>X i i g v) o)
 have B:∀r:Fin (m+1),∑ i:D,aE (by omega:2*r.1+2+2*(m+1-1-r.1)=2*(m+1))
      (a6 (a6 (b4 (M t) r.1) d) (b4 (M t) (m+1-1-r.1))) i i g v =
    b3 (a6 (b4 (M t) m) d) g v:=H
 rw[u3 fun r _=>B r];simp[nsmul_eq_mul]
private lemma gV {r:Type*} [Fintype r] [DecidableEq r] (M:aR r 2) (c:U4->Matrix r r ℂ) (m:ℕ) (g:U4)
  (v:Fin (2*(m+1))->aa) :
  b3 (a6 (b4 M m) (b6 c M-bm M c)) g v=0:=by
 rw[eJ];have s:∀X Y:aR r (2*(m+1)),b3 (X-Y) g v=b3 X g v-b3 Y g v:=fun _ _=>by simp[b3,a0,mK]
 have S:b3 (a6 (b4 M m) (b6 c M)) g v =b3 (b6 c (b4 M (m+1))) g v:=by
  have d:∀q:ℕ,a6 M (b4 M q) =aE (by omega:2*(q+1)=2+2*q) (b4 M (q+1)):=fun q=>by
   induction q with
   | zero=>
     ext x y h w;have N:=tU (fun ω=>ω w) (aG M (fun _=>1) x y h)
     have P:=tU (fun ω=>ω (w∘tQ (by omega:0+2=2))) (aM (fun _=>1) M x y h)
     simp only[a7,n7,ite_smul,one_smul,zero_smul,rr,pC,mj,↓reduceIte]at N P
     have A:w∘tQ (add_zero 2)=w:=by ext k;rfl
     have B:(w∘tQ (by omega:0+2=2))∘tQ (zero_add 2) =w∘tQ (by omega:2*1=2+0):=by ext k;rfl
     rw[A]at N;rw[B]at P;exact N.trans P.symm
   | succ n ihn=>
     change a6 M (a6 (b4 M n) M)=_;rw[<-bY,ihn,cp];rfl
  have D:a6 (b4 M m) (b6 c M)=a6 (a6 (b4 M m) (cI c)) M:=by
   dsimp[b6];change aE rfl (a6 (b4 M m) (aE (zero_add 2) _))=_;rw[dz,<-bY,cW];rfl
  rw[D];have t:(-1:ℂ)^((2*m+0)*2)=1:=by rw[add_zero,mul_comm,pow_mul];norm_num
  have l:2+(2*m+0)=2*(m+1):=by omega
  have e:b3 (a6 (a6 (b4 M m) (cI c)) M) g v =b3 (a6 M (a6 (b4 M m) (cI c))) g (v∘tQ l):=by
   have Q:=dL (a6 (b4 M m) (cI c)) M;rw[t,one_smul]at Q;have z:=tU (fun ω=>ω g (v∘tQ l)) Q
   simp only[ac,a7]at z;have E:(v∘tQ l)∘tQ (add_comm (2*m+0) 2)=v:=by ext k;rfl
   rwa[E]at z
  rw[e,<-bY];have G:a6 (a6 M (b4 M m)) (cI c) =aE (by omega:2*(m+1)=2+2*m+0) (bm (b4 M (m+1)) c):=by
   rw[d m];dsimp[bm];change aE rfl (a6 (aE _ _) _)=_;rw[cp];symm;rw[cW]
  have H:b3 (bm (b4 M (m+1)) c) g v=b3 (b6 c (b4 M (m+1))) g v:=by
   simp only[b3,bm,b6,aE,ac,aG,aM,a0,mf,tW];exact mE
  rw[<-H];simp only[b3,a0,aE,ac,a7];refine u3 fun i _=>by
   have o:2+2*m+0=2*(m+1):=by omega
   have :=tU (fun X=>X i i g (v∘tQ o)) G;simp only[aE,ac,a7]at this
   have K:(v∘tQ o)∘tQ (by omega:2*(m+1)=2+2*m+0)=v:=by ext k;rfl
   have L:(v∘tQ l)∘tQ (add_assoc 2 (2*m) 0).symm =v∘tQ o:=by ext k;rfl
   rw[K]at this;rwa[L]
 have T:b3 (a6 (b4 M m) (bm M c)) g v =b3 (b6 c (b4 M (m+1))) g v:=by
  have U:a6 (b4 M m) (bm M c)=bm (b4 M (m+1)) c:=by
   dsimp[bm,b4];change aE rfl (a6 (b4 M m) (aE (add_zero 2) _))=_;rw[dz,<-bY,cW]
  rw[U];simp only[b3,bm,b6,aE,ac,aG,aM,a0,mf,tW];exact mE
 rw[s,S,T,sub_self]
private lemma gW {s:Type*} [Fintype s] [DecidableEq s] (P:U4->Matrix s s ℂ) (G:aD P)
  (c:aR s 1) (l:bj c) (A:U4->Matrix s s ℂ)
  (H:aR s 2)
  (B:H=ce c-(a6 (aw P) c+a6 c (aw P)) +(b6 A (aF P)-bm (aF P) A))
  (m:ℕ) (g:U4) (v:Fin (2*(m+1))->aa) :
  ((m+1:ℕ):ℂ)*b3 (a6 (b4 (aF P) m) H) g v =bc (((m+1:ℕ):ℂ)•b3 (a6 (b4 (aF P) m) c)) g v:=by
 have o:bj (b4 (aF P) m):=G.lQ.lR m;rw[dH _ (o.m4 l).trace.lv,mU,mf,tW];congr 1
 rw[j7 (o.m4 l),cV o l,G.li m];have D:(-1:ℂ)^(2*m)=1:=by rw[pow_mul];norm_num
 rw[D,one_smul,B,eI,eJ,eI,gE]
 have K:aE (mL (2*m) 1) (a6 (aE (by omega:2*m+1=2*m+1) (a6 (b4 (aF P) m) (aw P)))
      c)=a6 (b4 (aF P) m) (a6 (aw P) c):=by
  rw[cp,<-bY]
 have L:b3 (aE (mL (2*m) 1) (a6 (aE (by omega:1+2*m=2*m+1) (a6 (aw P) (b4 (aF P) m))) c)) g v =
    -(b3 (a6 (b4 (aF P) m) (a6 c (aw P))) g v):=by
  have N:aE (mL (2*m) 1) (a6 (aE (by omega:1+2*m=2*m+1) (a6 (aw P) (b4 (aF P) m)))
       c)=aE (by omega:1+(2*m+1)=2*m+2)
       (a6 (aw P) (a6 (b4 (aF P) m) c)):=by
    rw[cp,<-bY,cW]
  have w:1+(2*m+1)=2*m+2:=by omega
  have z:(2*m+1)+1=2*m+2:=by omega
  have r:=tU (fun ω=>ω g (v∘tQ z)) (dL (aw P) (a6 (b4 (aF P) m) c))
  have y:(-1:ℂ)^(1*(2*m+1)) = -1:=by rw[one_mul,pow_add,pow_mul];norm_num
  rw[y]at r;simp only[b3,ac,a7,a0,mU,mf,tW,neg_one_mul]at r
  have E:(v∘tQ z)∘tQ (add_comm 1 (2*m+1))=v∘tQ w:=by ext k;rfl
  rw[E]at r;rw[tU (fun X=>b3 X g v) N]
  have t:b3 (aE w (a6 (aw P) (a6 (b4 (aF P) m) c))) g v =
      ∑ i:s,(a6 (aw P) (a6 (b4 (aF P) m) c) i i g) (v∘tQ w):=by
    simp only[b3,aE,ac,a7,a0]
  rw[t,r,neg_inj];simpa only[b3,aE,ac,a7,a0]using tU (fun X=>b3 X g v) (bY (b4 (aF P) m) c (aw P))
 have d:∀X Y:aR s (2*(m+1)),b3 (X+Y) g v=b3 X g v+b3 Y g v:=fun _ _=>by simp[b3,a0,mq]
 have e:∀X Y:aR s (2*(m+1)),b3 (X-Y) g v=b3 X g v-b3 Y g v:=fun _ _=>by simp[b3,a0,mK]
 have Q:=gV (aF P) A m g v
 have h:∀X Y:aR s (2*m+1+1),aE (mL (2*m) 1) (X-Y) =aE (mL (2*m) 1) X-aE (mL (2*m) 1) Y:=fun _ _=>rfl
 rw[h,K]
 have S:=d (a6 (b4 (aF P) m) (ce c) - (a6 (b4 (aF P) m) (a6 (aw P) c) +
     a6 (b4 (aF P) m) (a6 c (aw P))))
  (a6 (b4 (aF P) m) (b6 A (aF P)-bm (aF P) A))
 have T:=e (a6 (b4 (aF P) m) (ce c)) (a6 (b4 (aF P) m) (a6 (aw P) c) +
   a6 (b4 (aF P) m) (a6 c (aw P)))
 have U:=d (a6 (b4 (aF P) m) (a6 (aw P) c)) (a6 (b4 (aF P) m) (a6 c (aw P)))
 have V:=d (aE (mL (2*m) 1) (a6 (aE (by omega) (a6 (aw P) (b4 (aF P) m))) c) -
   a6 (b4 (aF P) m) (a6 (aw P) c))
  (a6 (b4 (aF P) m) (ce c))
 have W:=e (aE (mL (2*m) 1) (a6 (aE (by omega) (a6 (aw P) (b4 (aF P) m))) c))
  (a6 (b4 (aF P) m) (a6 (aw P) c))
 linear_combination S+T-U+Q-V-W-L
private lemma c7.lu {p:ℕ} {ω:ℝ->b7 p} (d:c7 ω)
  (g:U4) (v:Fin (p+1)->aa):Continuous (fun t:ℝ=>bc (ω t) g v):=by
 have e:∀t,aq (ω t):=fun t=>av.lv (fun u=>(d u).lX t)
 have h:Continuous (fun t:ℝ=>ez (ω t) (e t) g v):=continuous_const.mul <| u2 _ fun r _=>
    continuous_const.mul (((d _).lJ _).continuous.comp (n0 g))
 have l:Continuous (fun t:ℝ=>dx (ω t g) v):=by
  cases p with
  | zero=>exact tS
  | succ p=>
    have o:∀(c:ℂ) (w:Fin (p+1)->aa),Continuous (fun t:ℝ=>c*ω t g w):=
     fun c w=>continuous_const.mul ((d w).continuous.comp (n0 g))
    exact continuous_const.mul <| u2 _ fun r _=>o (a9 r) _
 exact(h.add l).congr fun t=>by rw[cR (e t)];rfl
private lemma fA {D:Type*} [Fintype D] [DecidableEq D] (P:ℝ->U4->Matrix D D ℂ)
  (E:∀i j:D,ad (fun t g=>P t g i j))
  (U:∀t:ℝ,aD (P t)) :
  b1 (aT (P 1)) (aT (P 0)):=by
 refine iW (U 1).m6 (U 0).m6 fun j=> ?_
 let T:ℝ->U4->Matrix D D ℂ:=fun t g i l=>fa (fun s h=>P s h i l) t g
 let Z:ℝ->aR D 1:=fun t=>(I/2)•bm (b6 (P t)
    (b6 (T t) (an (P t))-bm (an (P t)) (T t))) (P t)
 let γ:ℝ->U4->Matrix D D ℂ:=fun t g=>T t g*P t g-P t g*T t g;let m:=j.1
 let η:ℝ->b7 (2*m+1):=fun t=>((m+1:ℕ):ℂ)•b3 (a6 (b4 (aF (P t)) m) (Z t))
 have G:∀i l,ad (fun t g=>T t g i l):=fun i l=>(E i l).lZ
 have w:∀i l,c7 (fun t=>an (P t) i l):=fun i l v=>by
  have heq:∀t g,an (P t) i l g v=a5 (v 0) (fun h=>P t h i l) g:=fun t g=>d5 ((U t).lS i l).lv g v
  simp_rw[heq];exact(E i l).lJ (v 0)
 have o:∀{p q:ℕ} {A:ℝ->aR D p} {B:ℝ->aR D q},
    (∀a b,c7 (fun t=>A t a b))->(∀a b,c7 (fun t=>B t a b))->
    ∀a b,c7 (fun t=>a6 (A t) (B t) a b):=fun hA hB a b v=>by
  simp only[a6,a0,b2]
  exact ad.sum mI fun l _=>(bv _).mul (ad.sum mI fun π _=>((bv _).mul (hA a l _)).mul (hB l b _))
 have r:∀{F:ℝ->U4->Matrix D D ℂ},(∀a b,ad (fun t g=>F t g a b))->∀a b,c7 (fun t=>cI (F t) a b):=
  fun hF a b _=>hF a b
 have z:∀a b,c7 (fun t=>aF (P t) a b):=fun a b v=>(bv _).mul
    (o (fun x y u=>o (r E) (o w w) x y (u∘_)) (r E) a b (v∘_))
 have L:∀(k:ℕ) (a b:D),c7 (fun t=>b4 (aF (P t)) k a b):=by
  intro k;induction k with
  | zero=>intro a b _;exact bv _
  | succ k ih=>exact o ih z
 have N:∀a b,c7 (fun t=>(b6 (T t) (an (P t))-bm (an (P t)) (T t)) a b):=fun a b u=>
  (o (r G) w a b (u∘tQ (zero_add 1).symm)).sub (o w (r G) a b (u∘tQ (add_zero 1).symm))
 have Q:∀a b,c7 (fun t=>b6 (P t) (b6 (T t) (an (P t))-bm (an (P t)) (T t)) a b):=
  fun a b u=>o (r E) N a b (u∘tQ (zero_add 1).symm)
 have H:∀a b,c7 (fun t=>Z t a b):=fun a b v=>(bv _).mul (o Q (r E) a b (v∘tQ (add_zero 1).symm))
 have K:c7 η:=fun v=>by
  simpa only[η,mU,mf,tW,b3,a0] using(bv _).mul (ad.sum mI fun i _=>o (L m) H i i v)
 have V:∀t:ℝ,cS (Z t):=fun t a b=>aL.smul _ fun g v k hk=>by
    simp only[bm,b6,aE,ac,aG,aM,a0,mf,tW,mC,nD,mG]
    exact mz fun c _=>mul_eq_zero_of_right _ <|
     mz fun d _=>mul_eq_zero_of_right _ <| sub_eq_zero.mpr <| by
      rw[mz fun e _=>mul_eq_zero_of_right _ ((U t).lx e c g v k hk),
       mz fun e _=>mul_eq_zero_of_right _ ((U t).lx d e g v k hk)]
 have W:∀t∈o6 (0:ℝ) 1,aL (η t):=fun t _=>(((U t).lP.lR m).m4 (V t)).trace.smul _;have Y:=kf P E U
 have S:∀(t:ℝ) (g:U4) (v:Fin (2*(m+1))->aa),
    HasDerivAt (fun s=>bF (P s) j g v) (bc (η t) g v) t:=fun t g v=>by
  let M':aR D 2:=ce (Z t) - (a6 (aw (P t)) (Z t)+a6 (Z t) (aw (P t))) +
    (b6 (γ t) (aF (P t))-bm (aF (P t)) (γ t))
  exact(gM (fun s=>aF (P s)) M' m t g
    (fun a b u=>by have hd:=(z a b u).lF t g;rwa[Y t a b g u]at hd)
    v).congr_deriv (gW (P t) (U t) (Z t) (fun a b u=>(H a b u).lX t) (γ t) M' rfl m g v)
 rcases ke η K W with⟨σ,hd,hh,a1⟩;refine iG hd hh fun g v=> ?_
 rw[a1 g v];exact(n4 (fun t _=>S t g v) ((K.lu g v).intervalIntegrable 0 1)).symm
private def cb {c d:Type*} [DecidableEq c] [DecidableEq d]
  (P₁:U4->Matrix c c ℂ) (P₂:U4->Matrix d d ℂ) :
  U4->Matrix (c ⊕ d) (c ⊕ d) ℂ:=
 fun g=>nM (P₁ g) 0 0 (P₂ g)
private lemma dE {e l:Type*} [Fintype e] [DecidableEq e]
  [Fintype l] [DecidableEq l] (c:U4->Matrix e e ℂ) (d:U4->Matrix l l ℂ) :
  aT (cb c d)=aT c*aT d:=by
 have z:an (cb c d) =nM (an c) 0 0 (an d):=by
  ext (i | i) (j | j) g v
  · rfl
  · change bc (aS 0) g v=0;rw[cC];rfl
  · change bc (aS 0) g v=0;rw[cC];rfl
  · rfl
 have o:∀{p q:ℕ} (r:aR e p) (s:aR l p) (w:aR e q) (y:aR l q),a6 (nM r 0 0 s) (nM w 0 0 y) =
     nM (a6 r w) 0 0 (a6 s y):=fun r s w y=>by
  ext (i | i) (j | j) g v<;>
    simp[a6,a0,oR,ao,am]
 have A:aF (cb c d) =nM (aF c) 0 0 (aF d):=by
  have E:cI (cb c d)=nM (cI c) 0 0 (cI d):=by ext (i | i) (j | j) g v<;>rfl
  have t:∀{p q:ℕ} (h:p=q) (r:aR e p) (s:aR l p),aE h (nM r 0 0 s)=nM (aE h r) 0 0 (aE h s):=by
    intro p q h r s;subst h;ext (i | i) (j | j) g v<;>rfl
  ext (i | i) (j | j) g v<;>
    simp[aF,bm,b6,E,z,o,t]
 have B:∀k:ℕ,b4 (aF (cb c d)) k =nM (b4 (aF c) k) 0 0 (b4 (aF d) k):=fun k=>by
  induction k with
  | zero=>
    ext (i | i) (j | j) g v<;>simp[b4,cI,n7,cP]
  | succ k ih=>change a6 _ _=_;rw[ih,A,o];rfl
 have D:bF (cb c d)=fun j=>bF c j+bF d j:=by funext j;ext g v;simp[bF,B,b3,a0,oR]
 rw[aT,D,jz];rfl
private lemma eM(c:Type*)[Fintype c][DecidableEq c] : aT (fun _:U4=>(0:Matrix c c ℂ))=1:=by
 have d:aF (fun _:U4=>(0:Matrix c c ℂ))=0:=by ext i j g v;simp[aF,bm,aE,ac,aG]
 have e:bF (fun _:U4=>(0:Matrix c c ℂ))=fun _=>0:=by funext j;ext g v;simp[bF,b4,d,co,b3]
 symm;apply cj
 · rfl
 · have h:ag (bF (fun _:U4=>(0:Matrix c c ℂ)))=0:=by
    funext k;change ag _ k=(0:b7 (2*k.1));simp only[ag,e];split_ifs<;>{ ext;simp[ac,a7] }
   rw[h,mul_zero];funext k;change (k.1:ℂ)•bh k=0;simp only[bh];split_ifs with hk<;>simp[hk]
private lemma er {w:Type*} [Fintype w] [DecidableEq w] {d c:U4->Matrix w w ℂ} (B:aD d) (s:aD c)
  (e:∀g:U4,d g*c g=0) :
  aD (fun g=>d g+c g) ∧b1 (aT (fun g=>d g+c g)) (aT d*aT c):=by
 have h:∀g:U4,c g*d g=0:=fun g=>by
  have :=tU pY (e g);rwa[conjTranspose_mul,B.lG g,s.lG g,conjTranspose_zero]at this
 have G:aD (fun g=>d g+c g):={
    lY:=fun i j=>(B.lY i j).add (s.lY i j)
    lH:=fun g=>by
     calc (d g+c g)*(d g+c g)
         = d g*d g+d g*c g+c g*d g+c g*c g:=by noncomm_ring
       _ = d g+c g:=by rw[B.lH,s.lH,e,h];simp
    lG:=fun g=>by rw[conjTranspose_add,B.lG,s.lG]
    m3:=fun t S g=>by simp[B.m3 t S g,s.m3 t S g] }
 refine⟨G,?_⟩
 let l:ℝ->ℂ:=fun t=>(mi (mm/2*t):ℂ);let o:ℝ->ℂ:=fun t=>(mn (mm/2*t):ℂ)
 let Q:ℝ->U4->Matrix (w ⊕ w) (w ⊕ w) ℂ:=fun t g=>nM (d g+(l t^2)•c g) ((l t*o t)•c g)
    ((l t*o t)•c g) ((o t^2)•c g)
 have y:ad (fun t _=>l t):=ad.lU <|
  nn.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
 have z:ad (fun t _=>o t):=ad.lU <|
  nn.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
 have D:∀i j:w ⊕ w,ad (fun t g=>Q t g i j):=by
  rintro(i | i) (j | j)
  · simpa only[Q,Matrix.fromBlocks_apply₁₁,mJ,mH,tW,sq]using(ad.lV (B.lY i j)).add
       ((y.mul y).mul (ad.lV (s.lY i j)))
  · exact(y.mul z).mul (ad.lV (s.lY i j))
  · exact(y.mul z).mul (ad.lV (s.lY i j))
  · simpa only[Q,Matrix.fromBlocks_apply₂₂,mH,tW,sq]using (z.mul z).mul (ad.lV (s.lY i j))
 have H:∀t:ℝ,aD (Q t):=fun t=>by
  have A:l t^2+o t^2=1:=by dsimp only[l,o];exact_mod_cast qQ (mm/2*t)
  have K:(starRingEnd ℂ) (l t)=l t:=o0 _;have L:(starRingEnd ℂ) (o t)=o t:=o0 _
  refine {
     lY:=fun i j=>(D i j).lX t
     lH:=fun g=>by
       simp only[Q,rU,o9,oD,add_mul,mul_add,B.lH g,s.lH g,e g,h g,smul_zero,add_zero,zero_add,
         smul_smul,<-add_smul]
       ext (i | i) (j | j)<;>
         simp only[Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
           Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,mJ,
           mH,tW]
       · linear_combination (l t^2*c g i j)*A
       · linear_combination (l t*o t*c g i j)*A
       · linear_combination (l t*o t*c g i j)*A
       · linear_combination (o t^2*c g i j)*A
     lG:=fun g=>by simp[Q,rt,conjTranspose_add,conjTranspose_smul,B.lG g,s.lG g,K,L]
     m3:=fun r T g=>by simp[Q,B.m3 r T g,s.m3 r T g] }
 have N:Q 0=cb (fun g=>d g+c g) (fun _=>0):=by ext g i j;simp[Q,cb,l,o]
 have P:Q 1=cb d c:=by ext g i j;simp[Q,cb,l,o,mul_one]
 have E:=(fA Q D H).symm;rw[N,P,dE,dE,eM,mul_one]at E;exact E
private def cx:Type:=(k:Fin 7)->bV (2*k.1)
private def c0(g:U4)(α:aj):cx:=fun k=>α k g
private def kg:cx:=fun k=>if hk : k.1=0 then ai (by omega) (ba 1) else 0
private def kA(a b:cx):cx:=fun k=>∑ p:Fin (k.1+1),ai (by omega:2*p.1+2*(k.1-p.1)=2*k.1)
 (a4 (a ⟨p.1,by omega⟩) (b ⟨k.1-p.1,by omega⟩))
private def dU(x:cx):aj:=fun k _=>x k
private lemma il:dU kg=(1:aj):=by
 funext k;ext g v;change kg k v=bh k g v;dsimp[kg,bh];split_ifs<;>rfl
private instance:CommRing cx where
 zero:=fun _=>0
 one:=kg
 add a b:=fun k=>a k+b k
 neg a:=fun k=> -a k
 sub a b:=fun k=>a k-b k
 nsmul n a:=fun k=>n•a k
 zsmul n a:=fun k=>n•a k
 mul:=kA
 add_assoc a b c:=funext fun k=>add_assoc (a k) (b k) (c k)
 zero_add a:=funext fun k=>zero_add (a k)
 add_zero a:=funext fun k=>add_zero (a k)
 add_comm a b:=funext fun k=>add_comm (a k) (b k)
 sub_eq_add_neg a b:=funext fun k=>sub_eq_add_neg (a k) (b k)
 neg_add_cancel a:=funext fun k=>neg_add_cancel (a k)
 nsmul_zero a:=funext fun k=>zero_nsmul (a k)
 nsmul_succ n a:=funext fun k=>succ_nsmul (a k) n
 zsmul_zero' a:=funext fun k=>zero_zsmul (a k)
 zsmul_succ' n a:=funext fun k=>qc n (a k)
 zsmul_neg' n a:=funext fun k=>qh n (a k)
 left_distrib a b c:=funext fun k=>tV (tV (left_distrib (dU a) (dU b) (dU c)) k) 1
 right_distrib a b c:=funext fun k=>tV (tV (right_distrib (dU a) (dU b) (dU c)) k) 1
 zero_mul a:=funext fun k=>tV (tV (zero_mul (dU a)) k) 1
 mul_zero a:=funext fun k=>tV (tV (mul_zero (dU a)) k) 1
 one_mul a:=funext fun k=>by have h:=tV (tV (one_mul (dU a)) k) 1;rwa[<-il]at h
 mul_one a:=funext fun k=>by have h:=tV (tV (mul_one (dU a)) k) 1;rwa[<-il]at h
 mul_comm a b:=funext fun k=>tV (tV (mul_comm (dU a) (dU b)) k) 1
 mul_assoc a b c:=funext fun k=>tV (tV (mul_assoc (dU a) (dU b) (dU c)) k) 1
private def i0(ω:bV 2):cx:=fun k=>if hk : k.1=1 then ai (by omega) ω else 0
private def b8(c:ℂ):cx:=fun k=>if hk : k.1=0 then ai (by omega) (ba c) else 0
private lemma jR(a b:ℂ):b8 (a+b)=b8 a+b8 b:=by
 funext k;change b8 (a+b) k=b8 a k+b8 b k;dsimp[b8];split_ifs with hk
 · ext v;simp[a7,ba]
 · ext v;simp
private lemma jS(a b:ℂ):b8 (a*b)=b8 a*b8 b:=by
 funext k;change b8 (a*b) k=∑ p:Fin (k.1+1),_;by_cases g:k.1=0
 · have c:k=0:=nm g;subst c;ext v;change b8 (a*b) 0 v=(kA (b8 a) (b8 b) 0) v
   rw[kA,a0,mw 0 (fun p _ e=>absurd (nm (by have :=p.2;change p.1<1 at this;change p.1=0;omega)) e)
     (fun h=>absurd (mj 0) h)]
   simp only[nZ,b8,↓reduceDIte];have l:=tU (fun ω=>ω (v∘tQ (zero_add 0))) (bE (ba a) (ba b))
   simp only[a7,cP]at l ⊢;exact(by simp[ba]:a*b=_).trans l.symm
 · simp only[b8,dif_neg g];symm;refine mz fun p _=> ?_
   by_cases e:p.1=0
   · have d:k.1-p.1≠0:=by omega
     simp only[dif_neg d,am,cd]
   · simp only[dif_neg e,ao,cd]
private lemma fB(c:ℂ)(x:cx)(k:Fin 7) : (b8 c*x) k=c•x k:=by
 change ∑ p:Fin (k.1+1),_=c•x k;rw[mw 0]
 · simp only[nZ,sE,b8,↓reduceDIte];change ai (zero_add (2*k.1)) (a4 (ba c) (x k))=c•x k;rw[bE,cP]
 · intro p _ e;have d:p.1≠0:=fun h=>e (nm h);simp only[b8,dif_neg d,ao,cd]
 · intro h;exact absurd (mj 0) h
private def cE:ℂ →+* cx where
 toFun:=b8
 map_one':=rfl
 map_mul':=jS
 map_zero':=by funext k;change b8 0 k=(0:bV (2*k.1));dsimp[b8];split_ifs<;>{ ext;simp[a7,ba] }
 map_add':=jR
private lemma iH(g:U4)(α c:aj) : c0 g (α*c)=c0 g α*c0 g c:=rfl
private lemma kh(g:U4)(α c:aj) : c0 g (α+c)=c0 g α+c0 g c:=rfl
private lemma ki(g:U4)(α c:aj) : c0 g (α-c)=c0 g α-c0 g c:=rfl
private lemma iI(g:U4)(α:aj)(n:ℕ) : c0 g (α^n)=(c0 g α)^n:=by
 induction n with
 | zero=>funext k;exact tV (tV il.symm k) g
 | succ n ih=>rw[pow_succ,pow_succ,iH,ih]
private lemma jj{c:Type*}[Fintype c][DecidableEq c](M:aR c 2)(g:U4) :
   let t:Matrix c c cx:=fun a b=>i0 (M a b g)
   ∀(m:ℕ) (a b:c) (k:Fin 7),(t^m) a b k =if hk : k.1=m then ai (by omega) (b4 M m a b g) else 0:=by
 intro t m;have d:∀(f:c->cx) (k:Fin 7),(∑ l:c,f l) k=∑ l:c,f l k:=fun f k=>by
     have:∀s:Finset c,(∑l∈s,f l) k=∑l∈s,f l k:=fun s=>by
       induction s using nh with
       | empty=>rfl
       | insert x s hx ihs=>
         simp only[nu hx];change f x k+(∑l∈s,f l) k=_;rw[ihs]
     exact this mI
 induction m with
 | zero=>
   intro a b k;simp only[pow_zero,n7,b4,cI];by_cases w:a=b
   · subst w;simp only[↓reduceIte];rfl
   · simp only[w,↓reduceIte];split_ifs with hk
     · ext v;change 0=_;simp[a7,ba]
     · rfl
 | succ m ih=>
   intro a b k;rw[pow_succ,mc,d]
   have e:∀l:c,((t^m) a l*t l b) k =if hk : k.1=m+1 then
         ai (by omega:2*m+2=2*k.1) (a4 (b4 M m a l g) (M l b g))
       else 0:=fun l=>by
     change ∑ p:Fin (k.1+1),_=_;split_ifs with hk
     · rw[mw ⟨m,by omega⟩]
       · let A:Fin 7:=⟨m,by omega⟩;let y:Fin 7:=⟨k.1-m,by omega⟩
         have z:=cQ (rfl:2*m=2*A.1) (by dsimp[y];omega:2=2*y.1)
          (by dsimp[A,y];omega:2*A.1+2*y.1=2*k.1)
          (b4 M m a l g) (M l b g)
         simp only[ih a l,↓reduceDIte,t,i0,show k.1-m=1 by omega]
         exact z
       · intro p _ o;have r:p.1≠m:=fun h=>o (nm h);simp only[ih a l,dif_neg r,ao,cd]
       · intro h;exact absurd (mj _) h
     · refine mz fun p _=> ?_
       by_cases o:p.1=m
       · have r:k.1-p.1≠1:=by omega
         simp only[t,i0,dif_neg r,am,cd]
       · simp only[ih a l,dif_neg o,ao,cd]
   simp_rw[e];split_ifs with hk
   · ext v;simp[b4,a6,a7,a0]
   · simp
private lemma aD.lA {o:Type*} [Fintype o] [DecidableEq o]
   {P:U4->Matrix o o ℂ} (hP:aD P) (g:U4) (r:ℕ)
   (d2:(P g).trace=(r:ℂ)) :
   ∃A:Matrix (Fin r) (Fin r) cx,∀j:Fin 6,c0 g (fun k=>
       if hk : k.1=j.1+1 then ac (by omega) (bF P j) else 0) =
       (A^(j.1+1)).trace:=by
 have hH:(P g).IsHermitian:=hP.lG g;let U:Matrix o o ℂ:=(hH.eigenvectorUnitary:Matrix o o ℂ)
 have c1:U*Uᴴ=1:=og.mp hH.eigenvectorUnitary.2;have a2:Uᴴ*U=1:=q5.mp hH.eigenvectorUnitary.2
 let z:o->ℝ:=hH.eigenvalues;have E:P g=U*mr (fun i=>(z i:ℂ))*Uᴴ:=by
   have hs:=hH.spectral_theorem;simpa[U,z,q0,oC,<-mg,mT]using hs
 have G:∀i:o,z i=0∨z i=1:=fun i=>by
   have L:mr (fun a=>(z a:ℂ))=Uᴴ*P g*U:=by rw[E];simp only[<-mg,a2,one_mul];rw[mg,a2,mul_one]
   have df:mr (fun a=>(z a:ℂ))*mr (fun a=>(z a:ℂ)) =mr (fun a=>(z a:ℂ)):=by
     calc _ = Uᴴ*P g*(U*Uᴴ)*P g*U:=by
           rw[L];noncomm_ring
       _ = mr (fun a=>(z a:ℂ)):=by
           rw[c1,mul_one,mg (Uᴴ),hP.lH g,<-L]
   have hi:(z i:ℂ)*(z i:ℂ)=(z i:ℂ):=by simpa[q6]using tV (tV df i) i
   have e1:z i*z i=z i:=by exact_mod_cast hi
   rcases mul_eq_zero.mp (show z i*(z i-1)=0 by linarith) with h0 | h1
   · exact Or.inl h0
   · exact Or.inr (by linarith)
 let S:Finset o:=mI.filter (fun i=>z i=1);have ab:S.card=r:=by
   have ht:(P g).trace=(S.card:ℂ):=by
     rw[E,p9,a2,one_mul,sn]
     calc ∑ i:o,(z i:ℂ)=∑ i:o,if z i=1 then (1:ℂ) else 0:=
           u3 fun i _=>by rcases G i with h | h<;>simp[h]
       _ = (S.card:ℂ):=by simp[S]
   exact pE (ht.symm.trans d2)
 let e:Fin r ≃ S:=(Fintype.equivOfCardEq (by simp[ab]))
 let d:Matrix o o cx:=fun a b=>i0 (aF P a b g);let y:Matrix o o cx:=(U).map cE
 let c:Matrix o o cx:=(Uᴴ).map cE;let w:Matrix o o cx:=c*d*y
 let A:Matrix (Fin r) (Fin r) cx:=fun p q=>w (e p).1 (e q).1
 have c2:(P g).map cE*d=d∧d*(P g).map cE=d:=by
   have dg:∀v:Fin 2->aa,P g*(oe fun a b=>aF P a b g v) =(oe fun a b=>aF P a b g v):=fun v=>by
     have hm:(oe fun a b=>aF P a b g v)=_:=hP.lO g v;rw[hm,o9,<-mg,<-mg,hP.lH g]
   have dm:∀v:Fin 2->aa,(oe fun a b=>aF P a b g v)*P g =(oe fun a b=>aF P a b g v):=fun v=>by
     have hm:(oe fun a b=>aF P a b g v)=_:=hP.lO g v;rw[hm,oD,mg,hP.lH g]
   refine⟨qJ fun a b=>funext fun k=>pt fun v=> ?_,qJ fun a b=>funext fun k=>pt fun v=> ?_⟩
   · change (∑ l:o,b8 (P g a l)*d l b) k v=d a b k v
     have N:(∑ l:o,b8 (P g a l)*d l b) k =∑ l:o,P g a l•d l b k:=by
       have:∀s:Finset o,(∑l∈s,b8 (P g a l)*d l b) k =∑l∈s,(b8 (P g a l)*d l b) k:=fun s=>by
         induction s using nh with
         | empty=>rfl
         | insert x s hx ih=>simp only[nu hx];rw[<-ih];rfl
       rw[this];exact u3 fun l _=>fB _ _ _
     rw[N,a0];simp only[d,i0,mf,tW];split_ifs with hk
     · simpa[a7,mc]using tV (tV (dg (v∘tQ _)) a) b
     · simp
   · change (∑ l:o,d a l*b8 (P g l b)) k v=d a b k v
     have N:(∑ l:o,d a l*b8 (P g l b)) k =∑ l:o,P g l b•d a l k:=by
       have:∀s:Finset o,(∑l∈s,d a l*b8 (P g l b)) k =∑l∈s,(d a l*b8 (P g l b)) k:=fun s=>by
         induction s using nh with
         | empty=>rfl
         | insert x s hx ih=>simp only[nu hx];rw[<-ih];rfl
       rw[this];exact u3 fun l _=>by
         have hc:d a l*b8 (P g l b)=b8 (P g l b)*d a l:=mul_comm _ _;rw[hc,fB]
     rw[N,a0];simp only[d,i0,mf,tW];split_ifs with hk
     · simpa[a7,mc,mul_comm (P g _ b)]using tV (tV (dm (v∘tQ _)) a) b
     · simp
 let H:Matrix o o cx:=(mr (fun i=>(z i:ℂ))).map cE;have a3:y*c=1:=by
   dsimp[y,c];rw[<-rS,c1,tj cE (map_zero _) (map_one _)]
 have Q:c*y=1:=by dsimp[y,c];rw[<-rS,a2,tj cE (map_zero _) (map_one _)]
 have c3:(P g).map cE=y*H*c:=by rw[E];simp[rS,y,H,c]
 have cf:H*w=w∧w*H=w:=by
   refine⟨?_,?_⟩
   · calc H*w=c*((y*H*c)*d)*y:=by
           have:H*(c*d*y)=(c*y)*H*c*d*y:=by rw[Q,one_mul];noncomm_ring
           dsimp only[w];rw[this];noncomm_ring
       _ = c*((P g).map cE*d)*y:=by rw[<-c3]
       _ = w:=by rw[c2.1]
   · calc w*H=c*(d*(y*H*c))*y:=by
           have:c*d*y*H=c*d*y*H*(c*y):=by rw[Q,mul_one]
           rw[this];noncomm_ring
       _ = c*(d*(P g).map cE)*y:=by rw[<-c3]
       _ = w:=by rw[c2.2]
 have B:∀a b:o,a ∉ S->w a b=0:=fun a b ha=>by
   have T:z a=0:=(G a).resolve_right fun h=>ha (o2.mpr ⟨mj a,h⟩);rw[<-cf.1];simp[mc,H,oq,T]
 have D:∀a b:o,b ∉ S->w a b=0:=fun a b hb=>by
   have T:z b=0:=(G b).resolve_right fun h=>hb (o2.mpr ⟨mj b,h⟩);rw[<-cf.2];simp[mc,H,oq,T]
 have W:∀(m:ℕ),m ≥ 1->∀p q:Fin r,(A^m) p q=(w^m) (e p).1 (e q).1:=by
   intro m hm;obtain⟨n,rfl⟩:=pe (by omega:m≠0)
   induction n with
   | zero=>intro p q;rw[pow_one,pow_one]
   | succ n ih=>
     intro p q;rw[pow_succ A,pow_succ w,mc,mc]
     have V:∑ l:o,(w^(n+1)) (e p).1 l*w l (e q).1 =∑l∈S,(w^(n+1)) (e p).1 l*w l (e q).1:=
       (rq (rk S) fun l _ hl=>by rw[B l (e q).1 hl,mul_zero]).symm
     rw[V,<-sZ S];symm;refine(nw e (fun x:S=>(w^(n+1)) (e p).1 x.1*w x.1 (e q).1)).symm.trans ?_
     exact u3 fun t _=>by rw[ih (by omega) p t]
 have Y:∀m:ℕ,m ≥ 1->(A^m).trace=(d^m).trace:=fun m hm=>by
   have ar:∀q:ℕ,w^q=c*(d^q)*y:=fun q=>by
     induction q with
     | zero=>simp[Q]
     | succ n ihn=>
       rw[pow_succ w,ihn,pow_succ d]
       calc c*d^n*y*(c*d*y)
           = c*d^n*(y*c)*d*y:=by noncomm_ring
         _ = c*(d^n*d)*y:=by rw[a3,mul_one];noncomm_ring
   have bu:(w^m).trace=(d^m).trace:=by rw[ar m,p9,a3,one_mul]
   rw[<-bu,o8,o8];simp only[oA,W m hm];have Z:∀i:o,i ∉ S->(w^m) i i=0:=fun i hi=>by
     obtain⟨n,rfl⟩:=pe (by omega:m≠0);rw[pow_succ,mc];exact mz fun l _=>by rw[D l i hi,mul_zero]
   have V:∑ i:o,(w^m) i i=∑i∈S,(w^m) i i:=(rq (rk S) fun i _ hi=>Z i hi).symm;rw[V,<-sZ S]
   exact(nw e (fun x:S=>(w^m) x.1 x.1))
 have K:=jj (aF P) g;refine⟨A,fun j=> ?_⟩
 rw[Y (j.1+1) (by omega)];funext k;ext v;have a1:((d^(j.1+1)).trace) k=∑ i:o,(d^(j.1+1)) i i k:=by
   have:∀s:Finset o,(∑i∈s,(d^(j.1+1)) i i) k =∑i∈s,(d^(j.1+1)) i i k:=fun s=>by
     induction s using nh with
     | empty=>rfl
     | insert x s hx ihs=>
       simp only[nu hx];change (d^(j.1+1)) x x k+(∑i∈s,(d^(j.1+1)) i i) k=_;rw[ihs]
   exact this mI
 rw[a1,a0];dsimp only[c0,d];simp only[K];split_ifs with hk
 · simp[bF,b3,ac,a7,a0]
 · simp
private lemma aD.ln {e:Type*} [Fintype e] [DecidableEq e]
  {P:U4->Matrix e e ℂ} (t:aD P) (o:∀g:U4,(P g).trace=1) :
  aT P=bS (aT P 1):=by
 have d:=t.m5 1;refine iX d.1 d.2.1 d.2.2 (bF P) fun j=> ?_
 ext g v;rcases t.lA g 1 (by simpa using o g) with⟨A,w⟩
 have c:∀m:ℕ,m ≥ 1->(A^m).trace=(A 0 0)^m:=fun m D=>by
  have r:∀n:ℕ,(A^(n+1)) 0 0=(A 0 0)^(n+1):=fun n=>by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw[pow_succ A,mc,rj,pZ];have h:(default:Fin 1)=0:=rfl;rw[h,ih,<-pow_succ]
  obtain⟨n,rfl⟩:=pe (by omega:m≠0);rw[o8,rj,pZ];have h:(default:Fin 1)=0:=rfl;rw[h,oA,r n]
 have s:A 0 0=c0 g (bS (aT P 1)-1):=by
  have :=w 0;have l:(A^((0:Fin 6).1+1)).trace=A 0 0:=by rw[nZ,zero_add,c 1 (by omega),pow_one]
  rw[l]at this;rw[<-this];funext k
  change (if y : k.1=1 then ac _ (bF P 0) else 0) g =bS (aT P 1) k g-bh k g;simp only[bS,bh,cT]
  by_cases h:k.1=0
  · simp[h]
  · by_cases z:k.1=1
    · have y:k=1:=nm z;subst y;ext u;change (ac _ (bF P 0) g) u =(ac _ (b3 (aF P)) g) u-(0:b7 2) g u
      simp only[ac,a7,mT,bF,nZ,b4,b3,a0];rw[show((0:b7 2) g) u=0 from rfl,sub_zero]
      refine u3 fun i _=> ?_
      have :=tU (fun ω=>ω u) (aM (fun _:U4=>(1:Matrix e e ℂ)) (aF P) i i g)
      simp only[a7,n7,ite_smul,one_smul,zero_smul,rr,mj,↓reduceIte]at this;simpa[mT]using this
    · simp[h,z]
 have B:=tV (w j) ⟨j.1+1,by omega⟩;rw[c (j.1+1) (by omega),s,<-iI]at B
 simpa[c0,ac,a7]using tU (fun ω=>ω v) B
private lemma aD.lo {c:Type*} [Fintype c] [DecidableEq c]
  {P:U4->Matrix c c ℂ} (e:aD P) (d:∀g:U4,(P g).trace=1) :
  aT P 2=0:=by
 rw[e.ln d];rfl
private lemma jA{R:Type*}[CommRing R](A:Matrix (Fin 3) (Fin 3) R) :
  let g:=A.trace;let h:=(A^2).trace;let l:=(A^3).trace;let o:=(A^4).trace
  g^4-6*g^2*h+3*h^2+8*g*l-6*o=0:=by
 have c:A^2=A*A:=sq A;have d:A^3=A^2*A:=pow_succ A 2;have e:A^4=A^3*A:=pow_succ A 3;rw[e,d,c]
 simp only[o8,oA,mc,qw,oM];ring
private lemma aD.lp {ι:Type*} [Fintype ι] [DecidableEq ι]
  {P:U4->Matrix ι ι ℂ} (hP:aD P) (df:∀g:U4,(P g).trace=3) :
  aT P 4=0:=by
 let D:Fin 6->aj:=fun j k=>if H : k.1=j.1+1 then ac (by omega) (bF P j) else 0;let o:=D 0;let t:=D 1
 let y:=D 2;let B:=D 3;have dg:=ca (bF P);set c:=aT P
 have S:∀(m:Fin 7),(m.1:ℂ)•c m=(c*ag (bF P)) m:=fun m=>tV dg m
 have E:∀(m:Fin 7),m.1≤4->ag (bF P) m=(o-t+y-B) m:=fun m hm=>by
  change ag (bF P) m=o m-t m+y m-B m;rcases m with⟨mv,g2⟩;dsimp only at hm
  have:mv=0∨mv=1∨mv=2∨mv=3∨mv=4:=by omega
  rcases this with rfl|rfl|rfl|rfl|rfl<;>
    { ext g v;simp[ag,o,t,y,B,D,ac,a7];try ring }
 have w:∀(α Q:aj) (m:Fin 7) (g:U4) (v:Fin (2*m.1)->aa),(α*Q) m g v=∑ p:Fin (m.1+1),
      ai (by omega:2*p.1+2*(m.1-p.1)=2*m.1)
        (a4 (α ⟨p.1,by omega⟩ g) (Q ⟨m.1-p.1,by omega⟩ g)) v:=fun α Q m g v=>by
  change (bg α Q m g) v=_;simp only[bg,a0]
 have L:∀(α:aj) (m:Fin 7),m.1≤4->(α*ag (bF P)) m=(α*(o-t+y-B)) m:=fun α m hm=>by
  ext g v;rw[w,w];refine u3 fun p _=> ?_
  rw[E ⟨m.1-p.1,by omega⟩ (by change m.1-p.1≤4;omega)]
 let r:Fin 7->aj:=fun m k=>if hm : k.1=m.1 then ac (by omega) (c m) else 0;have V:r 0=1:=by
  funext k;change r 0 k=bh k;dsimp[r,bh];split_ifs with h
  · have H:k=0:=nm h;subst H;ext g v;simp[c,aT,dY,bh,ac,a7]
  · rfl
 have K:∀(m:Fin 7),m.1≤4->m.1≠0->(m.1:ℂ)•r m=fun k=>if H : k.1=m.1 then
        ac (by omega) (((r 0+r 1+r 2+r 3)*(o-t+y-B)) m)
      else 0:=fun m hm c1=>by
  funext k;change (m.1:ℂ)•r m k=_;dsimp only[r];split_ifs with H
  · have a1:k=m:=nm H;subst a1;have c2:∀ω:b7 (2*k.1),ac rfl ω=ω:=fun _=>by ext;rfl
    rw[c2,c2,S k,L c k hm];ext g v;rw[w,w];refine u3 fun p _=> ?_
    by_cases g3:p.1< k.1
    · have T:∀q:Fin 7,q.1<4->(r 0+r 1+r 2+r 3) q=c q:=fun q hq=>by
          rcases q with⟨qv,g4⟩;dsimp only at hq
          have:qv=0∨qv=1∨qv=2∨qv=3:=by omega
          rcases this with rfl|rfl|rfl|rfl<;>
            { ext h u
              change r 0 _ h u+r 1 _ h u+r 2 _ h u+r 3 _ h u=_;simp[r,ac,a7] }
      rw[T ⟨p.1,by omega⟩ (by change p.1<4;omega)]
    · have h0:k.1-p.1=0:=by omega
      have dm:(o-t+y-B) ⟨k.1-p.1,by omega⟩=0:=by rw[<-E _ (by change k.1-p.1≤4;omega)];simp[ag,h0]
      rw[dm];simp[am,a7]
  · simp
 have N:∀(α Q:aj) (a b:ℕ),(∀k:Fin 7,k.1≠a->α k=0)->(∀k:Fin 7,k.1≠b->Q k=0)->
    ∀k:Fin 7,k.1≠a+b->(α*Q) k=0:=fun α Q a b a2 a3 k H=>by
  ext g v;rw[w];refine mz fun p _=> ?_
  by_cases e0:p.1=a
  · rw[a3 ⟨k.1-p.1,by omega⟩ (by change k.1-p.1≠b;omega)]
    simp[am,a7]
  · rw[a2 ⟨p.1,by omega⟩ e0];simp[ao,a7]
 have e:∀(j:Fin 6) (k:Fin 7),k.1≠j.1+1->D j k=0:=fun j k H=>dif_neg H
 have s:∀(m k:Fin 7),k.1≠m.1->r m k=0:=fun m k H=>dif_neg H
 have eq_hom:∀(m:Fin 7) (X:aj),m.1≤4->m.1≠0->(∀k:Fin 7,k.1≠m.1->X k=0)->
    (∀k:Fin 7,k=m->((r 0+r 1+r 2+r 3)*(o-t+y-B)) k=X k)->
    (m.1:ℂ)•r m=X:=fun m X hm c1 e1 e2=>by
  rw[K m hm c1];funext k;split_ifs with H
  · have a1:k=m:=nm H;subst a1;rw[e2 k rfl];ext;rfl
  · exact(e1 k H).symm
 have d:∀(α Q:aj) (a b:ℕ) (k:Fin 7),(∀l:Fin 7,l.1≠a->α l=0)->(∀l:Fin 7,l.1≠b->Q l=0)->
    k.1≠a+b->(α*Q) k=0:=fun α Q a b k a2 a3 H=>N α Q a b a2 a3 k H
 have ab:r 1=o:=by
  have h:=eq_hom 1 o (by norm_num) (by norm_num) (e 0) fun k H=>by
    subst H;have G:(r 0+r 1+r 2+r 3)*(o-t+y-B) =o+(-t+y-B)+(r 1+r 2+r 3)*(o-t+y-B):=by rw[V];ring
    rw[G];have z1:(-t+y-B) 1=0:=by
      change -t 1+y 1-B 1=0;dsimp only[t,y,B]
      rw[e 1 1 (by norm_num),e 2 1 (by norm_num),e 3 1 (by norm_num)];simp
    have z2:((r 1+r 2+r 3)*(o-t+y-B)) 1=0:=by
      ext g v;rw[w];refine mz fun p _=> ?_
      fin_cases p
      · change ai _ (a4 (r 1 0 g+r 2 0 g+r 3 0 g) _) v=0
        rw[s 1 0 (by norm_num),s 2 0 (by norm_num),s 3 0 (by norm_num)];simp[ao,a7]
      · change ai _ (a4 _ ((o-t+y-B) 0 g)) v=0;rw[<-E 0 (by norm_num)];simp[ag,am,a7]
    change o 1+(-t+y-B) 1+_=o 1;rw[z1,z2];simp
  simpa using h
 have e3:(2:ℂ)•r 2=o^2-t:=by
  refine eq_hom 2 (o^2-t) (by norm_num) (by norm_num) (fun k H=>by
    rw[sq];change (o*o) k-t k=0;dsimp only[o,t]
    rw[d (D 0) (D 0) 1 1 k (e 0) (e 0) H,e 1 k H,sub_zero])
    fun k H=>by
      subst H
      have G:(r 0+r 1+r 2+r 3)*(o-t+y-B) =(o^2-t)+(o+y-B-o*t+o*y-o*B) +
          (r 2+r 3)*(o-t+y-B):=by rw[V,ab];ring
      rw[G];have z1:(o+y-B-o*t+o*y-o*B) 2=0:=by
        change o 2+y 2-B 2-(o*t) 2+(o*y) 2-(o*B) 2=0
        rw[d o t 1 2 2 (e 0) (e 1) (by norm_num),d o y 1 3 2 (e 0) (e 2) (by norm_num),
          d o B 1 4 2 (e 0) (e 3) (by norm_num)]
        dsimp only[o,y,B];rw[e 0 2 (by norm_num),e 2 2 (by norm_num),e 3 2 (by norm_num)];simp
      have z2:((r 2+r 3)*(o-t+y-B)) 2=0:=by
        ext g v;rw[w];refine mz fun p _=> ?_
        fin_cases p
        · change ai _ (a4 (r 2 0 g+r 3 0 g) _) v=0;rw[s 2 0 (by norm_num),s 3 0 (by norm_num)]
          simp[ao,a7]
        · change ai _ (a4 (r 2 1 g+r 3 1 g) _) v=0;rw[s 2 1 (by norm_num),s 3 1 (by norm_num)]
          simp[ao,a7]
        · change ai _ (a4 _ ((o-t+y-B) 0 g)) v=0;rw[<-E 0 (by norm_num)];simp[ag,am,a7]
      change (o^2-t) 2+_+_=_;rw[z1,z2];simp
 have W:r 2=(2:ℂ)⁻¹•(o^2-t):=by rw[<-e3,smul_smul];norm_num
 have e4:(3:ℂ)•r 3=r 2*o-o*t+y:=by
  refine eq_hom 3 (r 2*o-o*t+y) (by norm_num) (by norm_num) (fun k H=>by
    change (r 2*o) k-(o*t) k+y k=0;rw[d (r 2) o 2 1 k (s 2) (e 0) H,d o t 1 2 k (e 0) (e 1) H]
    dsimp only[y];rw[e 2 k H];simp)
    fun k H=>by
      subst H
      have G:(r 0+r 1+r 2+r 3)*(o-t+y-B) =(r 2*o-o*t+y) +(o-t-B+o*o+o*y-o*B-r 2*t+r 2*y-r 2*B) +
          r 3*(o-t+y-B):=by rw[V,ab];ring
      rw[G];have z1:(o-t-B+o*o+o*y-o*B-r 2*t+r 2*y-r 2*B) 3=0:=by
        change o 3-t 3-B 3+(o*o) 3+(o*y) 3-(o*B) 3 - (r 2*t) 3+(r 2*y) 3-(r 2*B) 3=0
        rw[d o o 1 1 3 (e 0) (e 0) (by norm_num),d o y 1 3 3 (e 0) (e 2) (by norm_num),
          d o B 1 4 3 (e 0) (e 3) (by norm_num),
          d (r 2) t 2 2 3 (s 2) (e 1) (by norm_num),
          d (r 2) y 2 3 3 (s 2) (e 2) (by norm_num),
          d (r 2) B 2 4 3 (s 2) (e 3) (by norm_num)]
        dsimp only[o,t,B];rw[e 0 3 (by norm_num),e 1 3 (by norm_num),e 3 3 (by norm_num)];simp
      have z2:(r 3*(o-t+y-B)) 3=0:=by
        ext g v;rw[w];refine mz fun p _=> ?_
        fin_cases p
        · change ai _ (a4 (r 3 0 g) _) v=0;rw[s 3 0 (by norm_num)];simp[ao,a7]
        · change ai _ (a4 (r 3 1 g) _) v=0;rw[s 3 1 (by norm_num)];simp[ao,a7]
        · change ai _ (a4 (r 3 2 g) _) v=0;rw[s 3 2 (by norm_num)];simp[ao,a7]
        · change ai _ (a4 _ ((o-t+y-B) 0 g)) v=0;rw[<-E 0 (by norm_num)];simp[ag,am,a7]
      change (r 2*o-o*t+y) 3+_+_=_;rw[z1,z2];simp
 have au:r 3=(6:ℂ)⁻¹•(o^3-(3:ℂ)•(o*t)+(2:ℂ)•y):=by
  have:(3:ℂ)•r 3=(2:ℂ)⁻¹•(o^3-(3:ℂ)•(o*t)+(2:ℂ)•y):=by
    rw[e4,W];simp only[t3]
    have ea:algebraMap ℂ aj 2⁻¹*algebraMap ℂ aj 2=1:=by rw[<-map_mul];norm_num
    have eb:algebraMap ℂ aj 3=algebraMap ℂ aj 2+1:=by
      rw[<-map_one (algebraMap ℂ aj),<-map_add];norm_num
    rw[eb];linear_combination (o*t-y)*ea
  calc r 3=(3:ℂ)⁻¹•((3:ℂ)•r 3):=by rw[smul_smul];norm_num
    _ = _:=by rw[this,smul_smul];norm_num
 have ec:(24:ℂ)•c 4 =(o^4-(6:ℂ)•(o^2*t)+(3:ℂ)•t^2+(8:ℂ)•(o*y) - (6:ℂ)•B) 4:=by
  have h4:=tV (K 4 (by norm_num) (by norm_num)) 4
  simp only[r,↓reduceDIte,oM,show((4:Fin 7):ℕ)=4 from rfl]at h4
  have es:(4:ℂ)•c 4=(r 3*o-r 2*t+o*y-B) 4:=by
    have ev:(4:ℂ)•c 4=((r 0+r 1+r 2+r 3)*(o-t+y-B)) 4:=by
      have f1:=tV (K 4 (by norm_num) (by norm_num)) 4;ext g v;have hv:=tU (fun ω=>ω g v) f1
      change ((4:Fin 7).1:ℂ)*r 4 4 g v=_ at hv
      have f2:v∘tQ (rfl:2*(4:Fin 7).1=2*(4:Fin 7).1)=v:=by ext;rfl
      simp only[r,↓reduceDIte,ac,a7,f2]at hv;exact hv
    rw[ev]
    have G:(r 0+r 1+r 2+r 3)*(o-t+y-B) =(r 3*o-r 2*t+o*y-B) +(o-t+y+o*o-o*t-o*B+r 2*o+r 2*y-r 2*B -
          r 3*t+r 3*y-r 3*B):=by rw[V,ab];ring
    rw[G];have z:(o-t+y+o*o-o*t-o*B+r 2*o+r 2*y-r 2*B - r 3*t+r 3*y-r 3*B) 4=0:=by
      change o 4-t 4+y 4+(o*o) 4-(o*t) 4-(o*B) 4 +(r 2*o) 4+(r 2*y) 4-(r 2*B) 4 -
        (r 3*t) 4+(r 3*y) 4-(r 3*B) 4=0
      rw[d o o 1 1 4 (e 0) (e 0) (by norm_num),d o t 1 2 4 (e 0) (e 1) (by norm_num),
        d o B 1 4 4 (e 0) (e 3) (by norm_num),
        d (r 2) o 2 1 4 (s 2) (e 0) (by norm_num),
        d (r 2) y 2 3 4 (s 2) (e 2) (by norm_num),
        d (r 2) B 2 4 4 (s 2) (e 3) (by norm_num),
        d (r 3) t 3 2 4 (s 3) (e 1) (by norm_num),
        d (r 3) y 3 3 4 (s 3) (e 2) (by norm_num),
        d (r 3) B 3 4 4 (s 3) (e 3) (by norm_num)]
      dsimp only[o,t,y];rw[e 0 4 (by norm_num),e 1 4 (by norm_num),e 2 4 (by norm_num)];simp
    change (r 3*o-r 2*t+o*y-B) 4+_=_;rw[z,add_zero]
  have be:(6:ℂ)•(r 3*o-r 2*t+o*y-B) =o^4-(6:ℂ)•(o^2*t)+(3:ℂ)•t^2+(8:ℂ)•(o*y) - (6:ℂ)•B:=by
    rw[au,W];simp only[t3];have h6:(6:ℂ)*(6:ℂ)⁻¹=1:=by norm_num
    have h2:(6:ℂ)*(2:ℂ)⁻¹=3:=by norm_num
    calc _ = algebraMap ℂ aj ((6:ℂ)*(6:ℂ)⁻¹) *
            (o^3-algebraMap ℂ aj 3*(o*t)+algebraMap ℂ aj 2*y)*o -
          algebraMap ℂ aj ((6:ℂ)*(2:ℂ)⁻¹)*(o^2-t)*t +
          algebraMap ℂ aj 6*(o*y-B):=by simp only[map_mul];ring
      _ = _:=by rw[h6,h2];simp only[map_one,map_ofNat];ring
  calc (24:ℂ)•c 4=(6:ℂ)•((4:ℂ)•c 4):=by rw[smul_smul];norm_num
    _ = ((6:ℂ)•(r 3*o-r 2*t+o*y-B)) 4:=by rw[es];rfl
    _ = _:=by rw[be]
 ext g v
 suffices h24:(24:ℂ)*c 4 g v=0 from(mul_eq_zero.mp h24).resolve_left (by norm_num)
 have U:=tU (fun ω=>ω g v) ec;change (24:ℂ)*c 4 g v=_ at U;rw[U]
 rcases hP.lA g 3 (by simpa using df g) with⟨A,hA⟩;have bu:=tU (fun x:cx=>x 4 v) (jA A)
 have Y:∀(n:ℕ) (x:aj),c0 g ((n:ℂ)•x)=(n:cx)*c0 g x:=fun n x=>by
    rw[<-nsmul_eq_mul];funext k;ext u;exact show(n:ℂ)*x k g u=(n•x k g) u by simp
 have fn:c0 g o=A.trace:=by simpa[o,D]using hA 0
 have fp:c0 g t=(A^2).trace:=by simpa[t,D]using hA 1
 have ft:c0 g y=(A^3).trace:=by simpa[y,D]using hA 2
 have g0:c0 g B=(A^4).trace:=by simpa[B,D]using hA 3
 have Z:c0 g (o^4-(6:ℂ)•(o^2*t)+(3:ℂ)•t^2+(8:ℂ)•(o*y)-(6:ℂ)•B) =
    A.trace^4-6*A.trace^2*(A^2).trace+3*(A^2).trace^2 +8*A.trace*(A^3).trace-6*(A^4).trace:=by
  simp only[ki,kh,iI,iH,show(6:ℂ)=((6:ℕ):ℂ) by norm_num,show(3:ℂ)=((3:ℕ):ℂ) by norm_num,
    show(8:ℂ)=((8:ℕ):ℂ) by norm_num,Y,fn,fp,ft,g0]
  norm_num;ring
 exact(tU (fun x:cx=>x 4 v) Z).trans bu
private lemma j8{d:Type*}[Fintype d][DecidableEq d](c:Matrix d d ℂ) : aT (fun _:U4=>c)=1:=by
 have e:an (fun _:U4=>c)=0:=by ext i j g v;change bc (aS _) g v=0;rw[cC];rfl
 have h:aF (fun _:U4=>c)=0:=by
   have l:b6 (fun _:U4=>c) (0:aR d 2)=0:=by ext i j g v;simp[b6,aE,ac,a7,co]
   ext i j g v;simp[aF,e,co,l,bm,eK,aE,ac,a7]
 have o:bF (fun _:U4=>c)=fun _=>0:=by funext j;ext g v;simp[bF,b4,h,co,b3]
 symm;apply cj
 · rfl
 · have r:ag (bF (fun _:U4=>c))=0:=by
    funext k;change ag _ k=(0:b7 (2*k.1));simp only[ag,o];split_ifs<;>{ ext;simp[ac,a7] }
   rw[r,mul_zero];funext k;change (k.1:ℂ)•bh k=0;simp only[bh];split_ifs with hk<;>simp[hk]
private def fl{c:Type*}(u:U4->c->ℂ):U4->Matrix c c ℂ:=fun g i j=>u g i*star (u g j)
private lemma jT {h:Type*} [Fintype h] [DecidableEq h] {u:U4->h->ℂ} (B:∀i,ap (fun g=>u g i))
  (U:∀t∈T4,∀g,u (g*t)=u g)
  (A:∀g,∑ i:h,u g i*star (u g i)=1) :
  aD (fl u)∧b1 (aT (fl u)) 1:=by
 have d:∀{f:U4->ℂ},ap f->ap (fun g=>star (f g)):=fun V=>V.lq oB.toContinuousLinearMap
 have W:aD (fl u):={
    lY:=fun i j=>(B i).lT (d (B j))
    lH:=fun g=>by
     ext i j;simp only[mc,fl]
     calc ∑ l:h,u g i*star (u g l)*(u g l*star (u g j))
         = u g i*(∑ l:h,u g l*star (u g l))*star (u g j):=by
           simp only[md,mN];refine u3 fun l _=>by ring
       _ = u g i*star (u g j):=by rw[A g,mul_one]
    lG:=fun g=>by ext i j;simp[fl,mul_comm]
    m3:=fun t K g=>by ext i j;simp[fl,U t K g] }
 refine⟨W,?_⟩
 let c:ℝ->ℝ:=fun t=>(1-t)^2+t^2;have e:∀t:ℝ,0< c t:=fun t=>by dsimp[c];nlinarith[sq_nonneg (2*t-1)]
 let w:ℝ->U4->h ⊕ Unit->ℂ:=fun t g x=>match x with
  | Sum.inl i=>((1-t:ℝ):ℂ)*u g i
  | Sum.inr ()=>(t:ℂ)
 let Q:ℝ->U4->Matrix (h ⊕ Unit) (h ⊕ Unit) ℂ:=fun t g x y=>(((c t)⁻¹:ℝ):ℂ)*(w t g x*star (w t g y))
 have o:ad (fun t _=>(((c t)⁻¹:ℝ):ℂ)):=ad.lU <| nn.contDiff.comp <|
    ContDiff.inv (((contDiff_const.sub contDiff_id).pow 2).add (contDiff_id.pow 2)) fun t=>u1 (e t)
 have G:∀x:h ⊕ Unit,ad (fun t g=>w t g x):=by
  rintro(i | ⟨⟩)
  · exact(ad.lU (nn.contDiff.comp (contDiff_const.sub contDiff_id))).mul (ad.lV (B i))
  · exact ad.lU nn.contDiff
 have s:∀x:h ⊕ Unit,ad (fun t g=>star (w t g x)):=by
  rintro(i | ⟨⟩)
  · have:(fun t g=>star (w t g (Sum.inl i))) =fun t g=>((1-t:ℝ):ℂ)*star (u g i):=by ext t g;simp[w]
    rw[this];exact(ad.lU (nn.contDiff.comp (contDiff_const.sub contDiff_id))).mul (ad.lV (d (B i)))
  · have:(fun t g=>star (w t g (Sum.inr ())))=fun(t:ℝ) (_:U4)=>(t:ℂ):=by
     ext t g;simp[w]
    rw[this];exact ad.lU nn.contDiff
 have D:∀x y,ad (fun t g=>Q t g x y):=fun x y=>o.mul ((G x).mul (s y))
 have L:∀t:ℝ,aD (Q t):=fun t=>{
    lY:=fun x y=>(D x y).lX t
    lH:=fun g=>by
     have H:∑ z:h ⊕ Unit,w t g z*star (w t g z)=(c t:ℂ):=by
       rw[oR,Fintype.sum_unique (fun x:Unit=>w t g (Sum.inr x)*star (w t g (Sum.inr x)))]
       have Y:∑ i:h,w t g (Sum.inl i)*star (w t g (Sum.inl i)) =(((1-t)^2:ℝ):ℂ):=by
         calc _ = (((1-t)^2:ℝ):ℂ)*∑ i:h,u g i*star (u g i):=by
               rw[md];refine u3 fun i _=>by simp[w];ring
           _ = _:=by rw[A g,mul_one]
       have N:(default:Unit)=():=rfl;rw[Y,N];simp[w,c];ring
     ext x y;change ∑ z,Q t g x z*Q t g z y=Q t g x y;simp only[Q]
     calc _ = (((c t)⁻¹:ℝ):ℂ)^2*(∑ z,w t g z*star (w t g z)) *
           (w t g x*star (w t g y)):=by
           simp only[md,mN];refine u3 fun z _=>by ring
       _ = _:=by
           rw[H];have P:(c t:ℂ)≠0:=nf.mpr (u1 (e t));push_cast;field_simp[P]
    lG:=fun g=>by
     ext x y;change star (Q t g y x)=Q t g x y;simp only[Q,star_mul,star_star];rw[nE,o0];ring
    m3:=fun r Z g=>by ext (x | ⟨⟩) (y | ⟨⟩)<;>simp[Q,w,U r Z g] }
 have S:Q 0=cb (fl u) (fun _=>0):=by ext g (x | ⟨⟩) (y | ⟨⟩)<;>simp[Q,w,c,cb,fl]
 have T:Q 1=fun _=>nM (0:Matrix h h ℂ) 0 0 1:=by ext g (x | ⟨⟩) (y | ⟨⟩)<;>simp[Q,w,c]
 have E:=(fA Q D L).symm;rw[S,T,dE,eM,mul_one,j8]at E;exact E
private def aQ{c d:Type*}(e:U4->Matrix c c ℂ)(h:U4->Matrix d d ℂ) : U4->Matrix (c × d) (c × d) ℂ:=
 fun g p q=>e g p.1 q.1*h g p.2 q.2
private lemma ei {e h:Type*} [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] {c:U4->Matrix e e ℂ} {d:U4->Matrix h h ℂ}
  (z:aD c) (A:aD d):aD (aQ c d) where
 lY p q:=(z.lY p.1 q.1).lT (A.lY p.2 q.2)
 lH g:=by
  ext ⟨l,o⟩ ⟨r,s⟩;simp only[mc,aQ,nt]
  have:∀a b,c g l a*d g o b*(c g a r*d g b s) =(c g l a*c g a r)*(d g o b*d g b s):=fun _ _=>by ring
  simp_rw[this,<-md,<-mN];have w:=tV (tV (z.lH g) l) r;have y:=tV (tV (A.lH g) o) s
  simp only[mc]at w y;rw[w,y]
 lG g:=by ext ⟨l,o⟩ ⟨r,s⟩;simp only[mx,aQ,star_mul];rw[<-mx (c g),<-mx (d g),z.lG g,A.lG g,mul_comm]
 m3 t ht g:=by ext p q;simp[aQ,z.m3 t ht g,A.m3 t ht g]
private lemma et {c d:Type*} [Fintype c] [Fintype d]
  (e:U4->Matrix c c ℂ) (h:U4->Matrix d d ℂ) (g:U4) :
  (aQ e h g).trace=(e g).trace*(h g).trace:=by
 simp only[o8,oA,aQ,nt, <-md,<-mN]
private lemma cX {c:Type*} [Fintype c] [DecidableEq c]
  {P:U4->Matrix c c ℂ} (d:aD P):aD (fun g=>(P g).transpose) where
 lY i j:=d.lY j i
 lH g:=by rw[<-sy,d.lH g]
 lG g:=by ext i j;simp only[mx,p8];have :=tV (tV (d.lG g) j) i;simpa[mx]using this
 m3 t ht g:=by simp[d.m3 t ht g]
private lemma kj {c:Type*} [Fintype c] [DecidableEq c]
  {P:U4->Matrix c c ℂ} (d:aD P):aD (fun g=>1-P g) where
 lY i j:=(cF _).sub (d.lY i j)
 lH g:=by
  calc (1-P g)*(1-P g)=1-P g-P g+P g*P g:=by noncomm_ring
    _ = 1-P g:=by rw[d.lH g];abel
 lG g:=by rw[conjTranspose_sub,conjTranspose_one,d.lG g]
 m3 t ht g:=by simp[d.m3 t ht g]
private lemma eY {l o:Type*} [Fintype l] [DecidableEq l]
  [Fintype o] [DecidableEq o] {e:U4->Matrix l l ℂ} {h:U4->Matrix o o ℂ}
  (P:aD e) (Q:aD h)
  (S:∀g,(e g).trace=1) (T:∀g,(h g).trace=1) :
  aT (aQ e h) 1=aT e 1+aT h 1:=by
 ext g v;simp only[cT,nv,ms,b3,a0];have U:=ei P Q
 have Y:∀ξ:aa,O ξ (aQ e h) g =fun p q=>O ξ e g p.1 q.1*h g p.2 q.2 +
     e g p.1 q.1*O ξ h g p.2 q.2:=fun ξ=>by
  ext p q;exact iy (pW ℝ ℂ) (P.lY p.1 q.1) (Q.lY p.2 q.2) ξ g
 have H:∀ξ:aa,e g*O ξ e g*e g=0:=fun ξ=>by
  ext a b;have :=tU (fun M=>M a b g ![ξ]) P.lW
  simp only[bm,b6,aE,ac,aG,aM,a0,mf,tW,P.lw,oz,qH,pf,mc,mN,md]at this ⊢
  rw[<-this];exact u3 fun y _=>u3 fun x _=>by ring
 have K:∀ξ:aa,h g*O ξ h g*h g=0:=fun ξ=>by
  ext a b;have :=tU (fun M=>M a b g ![ξ]) Q.lW
  simp only[bm,b6,aE,ac,aG,aM,a0,mf,tW,Q.lw,oz,qH,pf,mc,mN,md]at this ⊢
  rw[<-this];exact u3 fun y _=>u3 fun x _=>by ring
 let t:=fun(r:Matrix l l ℂ) (s:Matrix o o ℂ)=>oe fun p q:l × o=>r p.1 q.1*s p.2 q.2
 have G:∀(r w:Matrix l l ℂ) (s z:Matrix o o ℂ),t r s*t w z=t (r*w) (s*z):=fun r w s z=>by
   ext ⟨a,b⟩ ⟨c,d⟩;simp only[t,mc,nO,nt]
   calc ∑ x:l,∑ y:o,r a x*s b y*(w x c*z y d)
       = ∑ x:l,(r a x*w x c)*∑ y:o,s b y*z y d:=u3 fun x _=>by rw[md];exact u3 fun y _=>by ring
     _ = _:=by rw[<-mN]
 have L:(oe fun p q=>aF (aQ e h) p q g v) =(I/2)•(t (e g*(O (v 0) e g*O (v 1) e g -
       O (v 1) e g*O (v 0) e g)*e g) (h g) +
     t (e g) (h g*(O (v 0) h g*O (v 1) h g - O (v 1) h g*O (v 0) h g)*h g)):=by
  change (fun p q=>aF (aQ e h) p q g v)=_;rw[U.lO g v];congr 1
  have E:∀ξ,O ξ (aQ e h) g =t (O ξ e g) (h g)+t (e g) (O ξ h g):=fun ξ=>by rw[Y ξ];rfl
  have N:aQ e h g=t (e g) (h g):=rfl;have kp_zero_l:∀s,t 0 s=0:=fun _=>by ext;simp[t]
  have kp_zero_r:∀r,t r 0=0:=fun _=>by ext;simp[t]
  have kp_sub_l:∀A B C,t (A-B) C=t A C-t B C:=fun _ _ _=>by ext;simp[t,sub_mul]
  have kp_sub_r:∀A B C,t A (B-C)=t A B-t A C:=fun _ _ _=>by ext;simp[t,mul_sub]
  rw[N,E (v 0),E (v 1)]
  simp only[add_mul,mul_add,sub_mul,mul_sub,G,P.lH g,Q.lH g, <-mg,H (v 0),H (v 1),K (v 0),K (v 1),
   zero_mul,kp_zero_l,kp_zero_r,kp_sub_l,kp_sub_r]
  abel
 change (oe fun p q=>aF (aQ e h) p q g v).trace =
  (oe fun a b=>aF e a b g v).trace+(oe fun a b=>aF h a b g v).trace
 have D:∀r s,(t r s).trace=r.trace*s.trace:=fun r s=>et (fun _=>r) (fun _=>s) g
 have V:(oe fun a b=>aF e a b g v)=_:=P.lO g v;have W:(oe fun a b=>aF h a b g v)=_:=Q.lO g v
 rw[L,V,W,pk,t9,D,D,T g,S g,mul_one,one_mul,pk,pk,smul_add]
private lemma jk {N:ℕ} {M:Matrix (Fin (N+1)) (Fin (N+1)) ℂ}
  (w:M.IsHermitian) (A:M*M=M) (B:M.trace=1) (i j a b:Fin (N+1)) :
  M i j*M b a=M i a*star (M j b):=by
 let U:Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=w.eigenvectorUnitary.1
 have s:Uᴴ*U=1:=q5.mp w.eigenvectorUnitary.2;have D:U*Uᴴ=1:=og.mp w.eigenvectorUnitary.2
 let e:=w.eigenvalues;have t:M=U*mr (fun k=>(e k:ℂ))*Uᴴ:=by
  have P:=w.spectral_theorem;simpa[U,e,q0,oC,<-mg,mT]using P
 have g:∀k,e k=0∨e k=1:=fun k=>by
  have L:mr (fun l=>(e l:ℂ))=Uᴴ*M*U:=by rw[t];simp only[<-mg,s,one_mul];rw[mg,s,mul_one]
  have E:mr (fun l=>(e l:ℂ))*mr (fun l=>(e l:ℂ)) =mr (fun l=>(e l:ℂ)):=by
    calc _ = Uᴴ*M*(U*Uᴴ)*M*U:=by rw[L];noncomm_ring
      _ = _:=by rw[D,mul_one,mg Uᴴ,A,<-L]
  have T:e k*e k=e k:=by exact_mod_cast (by simpa[q6]using tV (tV E k) k : (e k:ℂ)*e k=e k)
  rcases mul_eq_zero.mp (show e k*(e k-1)=0 by linarith) with K | h1
  · exact Or.inl K
  · exact Or.inr (by linarith)
 let S:=mI.filter (fun k=>e k=1);have G:S.card=1:=by
  have Q:M.trace=(S.card:ℂ):=by
    rw[t,p9,s,one_mul,sn]
    calc ∑ k,(e k:ℂ)=∑ k,if e k=1 then (1:ℂ) else 0:=
          u3 fun k _=>by rcases g k with h | h<;>simp[h]
      _ = (S.card:ℂ):=by simp[S]
  exact pE (Q.symm.trans (by simpa using B))
 rcases Finset.card_eq_one.mp G with⟨d,o⟩;have c:∀x y,M x y=U x d*star (U y d):=fun x y=>by
  rw[t];simp only[mc,oq,mx,mul_ite,mul_zero,pC,mj,↓reduceIte];rw[mw d]
  · have z:d∈S:=o.symm ▸ Finset.mem_singleton_self d;rw[(o2.mp z).2];simp
  · intro k _ H
    have K:e k=0:=(g k).resolve_right fun h=>by
      have z:k∈S:=o2.mpr ⟨mj k,h⟩;rw[o]at z;exact H (sA.mp z)
    rw[K];simp
  · intro h;exact absurd (mj d) h
 have r:star (M j b)=M b j:=by simpa[mx]using tV (tV w.eq b) j
 rw[r,c i j,c b a,c i a,c b j];ring
private lemma gm {N:ℕ} {c:U4->Matrix (Fin (N+1)) (Fin (N+1)) ℂ} (K:aD c) (P:∀g:U4,(c g).trace=1) :
  let d:=fun g=>(1:Matrix (Fin (N+1)) (Fin (N+1)) ℂ)-c g;let PLt:=fun g=>(c g).transpose
  aD PLt ∧
  aD (aQ d PLt) ∧
  (∀g:U4,(aQ d PLt g).trace=(N:ℂ)) ∧
  b1 (aT (aQ d PLt)) (cn (b9 (aT PLt 1))^(N+1)):=by
 intro d PLt;have hQ:aD d:=kj K;have r:aD PLt:=cX K
 have o:∀g,(PLt g).trace=1:=fun g=>by simp[PLt,P g]
 have H:aD (aQ d PLt):=ei hQ r;have L:∀g,(aQ d PLt g).trace=(N:ℂ):=fun g=>by
  rw[et,o g,mul_one];dsimp only[d];rw[t7,Matrix.trace_one,nb,P g];push_cast;ring
 have e:b1 (aT (aQ c PLt)) 1:=by
  let u:U4->Fin (N+1) × Fin (N+1)->ℂ:=fun g p=>c g p.1 p.2
  have A:aQ c PLt=fl u:=by ext g ⟨i,a⟩ ⟨j,b⟩;exact jk (K.lG g) (K.lH g) (P g) i j a b
  have be:=(jT (u:=u) (fun p=>K.lY p.1 p.2)
    (fun t ht g=>funext fun p=>by dsimp only[u];rw[K.m3 t ht g])
    (fun g=>by
     dsimp only[u];rw[nt]
     have h1:∀i a,c g i a*star (c g i a)=c g i a*c g a i:=fun i a=>
      tU (c g i a * ·) (tV (tV (K.lG g) a) i)
     have a1:∀i,∑ a,c g i a*c g a i=c g i i:=fun i=>tV (tV (K.lH g) i) i
     simp_rw[h1,a1];exact P g)).2
  rwa[A]
 refine⟨r,H,L,?_⟩
 have S:∀g,aQ d PLt g*aQ c PLt g=0:=fun g=>by
  ext ⟨i,a⟩ ⟨j,b⟩;simp only[mc,aQ,nt]
  have:∀x y,d g i x*PLt g a y*(c g x j*PLt g y b) =
     (d g i x*c g x j)*(PLt g a y*PLt g y b):=fun _ _=>by ring
  simp_rw[this,<-md,<-mN];have h0:∑ x,d g i x*c g x j=0:=by
    change (d g*c g) i j=0;dsimp[d];rw[sub_mul,one_mul,K.lH g,sub_self,oz]
  rw[h0,zero_mul];rfl
 have B:(fun g=>aQ d PLt g+aQ c PLt g) =aQ (fun _=>(1:Matrix (Fin (N+1)) (Fin (N+1)) ℂ)) PLt:=by
  ext g ⟨i,a⟩ ⟨j,b⟩;simp[aQ,d,sub_mul]
 have w:=(er H (ei K r) S).2;rw[B]at w
 let E:Fin (N+1)->U4->Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=fun a _=>mA a a 1
 have hE:∀a,aD (E a):=fun a=>{
    lY:=fun _ _=>cF _
    lH:=fun _=>by simp[E,pX]
    lG:=fun _=>by simp[E,Matrix.conjTranspose_single]
    m3:=fun _ _ _=>rfl }
 have l:∀a,b1 (aT (aQ (E a) PLt)) (cn (b9 (aT PLt 1))):=fun a=>by
    have T:=ei (hE a) r;have G:∀g,(E a g).trace=1:=fun _=>by simp[E]
    have D:∀g,(aQ (E a) PLt g).trace=1:=fun g=>by rw[et,G g,o g,one_mul]
    rw[T.ln D,eY (hE a) r G o,show aT (E a) 1=0 from by rw[j8];rfl,zero_add]
    have hw:=r.m5 1;exact g9 hw.1 hw.2.1 hw.2.2
 have z:∀s:Finset (Fin (N+1)),aD (fun g=>∑a∈s,aQ (E a) PLt g) ∧b1 (aT (fun g=>∑a∈s,aQ (E a) PLt g))
     (cn (b9 (aT PLt 1))^s.card):=fun s=>by
  induction s using nh with
  | empty=>
    let Z:U4->Matrix (Fin (N+1) × Fin (N+1)) (Fin (N+1) × Fin (N+1)) ℂ:=fun _=>0
    have hz:(fun g:U4=>∑a∈(∅ : Finset (Fin (N+1))),aQ (E a) PLt g)=Z:=by ext;simp[Z]
    simp only[t0,pow_zero];rw[hz,eM]
    exact⟨{
          lY:=fun _ _=>cF 0,lH:=fun _=>by simp[Z],
          lG:=fun _=>by simp[Z],m3:=fun _ _ _=>rfl },
         b1.refl dM⟩
  | insert a s ha ih=>
    have ho:∀g,aQ (E a) PLt g*(∑b∈s,aQ (E b) PLt g)=0:=fun g=>by
     rw[rQ];refine mz fun b hb=> ?_
     have a2:a≠b:=fun h=>ha (h ▸ hb);ext ⟨i,x⟩ ⟨j,y⟩;simp only[mc,aQ,nt]
     have:∀u v,E a g i u*PLt g x v*(E b g u j*PLt g v y) =
       (E a g i u*E b g u j)*(PLt g x v*PLt g v y):=fun _ _=>by ring
     simp_rw[this,<-md,<-mN];have h0:∑ u,E a g i u*E b g u j=0:=mz fun u _=>by
       by_cases W:u=a
       · subst W;simp[E,mF,a2.symm]
       · simp[E,mF,Ne.symm W]
     rw[h0,zero_mul];rfl
    rcases er (ei (hE a) r) ih.1 ho with⟨hp,hc⟩
    have a3:(fun g=>∑b∈insert a s,aQ (E b) PLt g) =fun g=>aQ (E a) PLt g+∑b∈s,aQ (E b) PLt g:=by
     ext g;simp[nu ha]
    rw[a3,rK ha,pow_succ'];exact⟨hp,hc.trans ((l a).mul ih.2)⟩
 have U:(fun g=>∑ a:Fin (N+1),aQ (E a) PLt g) =
    aQ (fun _=>(1:Matrix (Fin (N+1)) (Fin (N+1)) ℂ)) PLt:=by
  ext g ⟨i,x⟩ ⟨j,y⟩;simp only[oI,aQ,<-mN,E,mF,n7];congr 1;by_cases Y:i=j
  · subst Y;simp
  · simp[Y]
 have Q:=(z mI).2;rw[U,np,nb]at Q;have V:b1 (aT (aQ d PLt)) (aT (aQ d PLt)*aT (aQ c PLt)):=by
  have :=(b1.refl H.m5).mul e.symm;simpa only[mul_one]using this
 exact V.trans (w.symm.trans Q)
private lemma aD.lm {c:Type*} [Fintype c] [DecidableEq c]
  {P:U4->Matrix c c ℂ} (d:aD P) {k:U4} (e:∀g:U4,P (g*k)=P g)
  (g:U4) (v:Fin 2->aa) :
  aT P 1 (g*k) (fun i=>bC k⁻¹ (v i))=aT P 1 g v:=by
 have o:∀ξ:aa,O (bC k⁻¹ ξ) P (g*k)=O ξ P g:=fun ξ=>by
  ext i j;have :=ig k (F:=fun h=>P h i j) ξ g;simp only[e]at this;exact this.symm
 simp only[cT,b3,a0]
 change o8 (fun i j=>aF P i j (g*k) (fun l=>bC k⁻¹ (v l))) =o8 (fun i j=>aF P i j g v)
 rw[d.lO,d.lO,e g,o (v 0),o (v 1)]
private lemma aD.ll {c:Type*} [Fintype c] [DecidableEq c]
  {P:U4->Matrix c c ℂ} (hP:aD P):kx (aT P 1):=
 fun t d g v=>hP.lm (hP.m3 t d) g v
private lemma aD.lk {d:Type*} [Fintype d] [DecidableEq d]
  {P:U4->Matrix d d ℂ} (l:aD P) (g:U4) (v:Fin 2->aa) :
  (aT P 1 g v).im=0:=by
 have e:∀ξ:aa,(O ξ P g)ᴴ=O ξ P g:=fun ξ=>by
  ext i j;have r:=k6 oB.toContinuousLinearMap (l.lY j i) ξ g
  have heq:(fun h=>star (P h j i))=fun h=>P h i j:=funext fun h=>tV (tV (l.lG h) i) j
  change star (a5 ξ (fun h=>P h j i) g)=a5 ξ (fun h=>P h i j) g;rw[<-heq];exact r.symm
 let M:Matrix d d ℂ:=(fun i j=>aF P i j g v);have o:Mᴴ=M:=by
  dsimp[M];rw[l.lO g v,conjTranspose_smul,conjTranspose_mul,conjTranspose_mul,
   conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,l.lG g,e (v 0),e (v 1)]
  have s:star (I/2) = -(I/2):=by simp[neg_div]
  rw[s,neg_smul,<-smul_neg];congr 1;noncomm_ring
 have c:star (aT P 1 g v)=aT P 1 g v:=by
  simp only[cT,b3,a0];change star M.trace=M.trace;rw[<-Matrix.trace_conjTranspose,o]
 have :=tU tB c;simp at this;linarith
private def cq(a:Fin 4):U4->Matrix (Fin 4) (Fin 4) ℂ:=fun g i j=>g.1 i a*star (g.1 j a)
private lemma dZ(a:Fin 4):aD (cq a) where
 lY i j:=by
  let o:Fin 4->Fin 4->(Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ):=fun k l=>{
      toLinearMap:={ toFun:=fun M=>M k l,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
      cont:=continuous_apply_apply k l }
  have r:ap (fun g:U4=>g.1 i a):=fun _=>⟨fun X=>X i a,(o i a).contDiff.contDiffAt,mh fun _=>rfl⟩
  exact r.lT ((show ap (fun g:U4=>g.1 j a) from fun _=>
    ⟨fun X=>X j a,(o j a).contDiff.contDiffAt,mh fun _=>rfl⟩).lq oB.toContinuousLinearMap)
 lH g:=by
  have heq:cq a g=g.1*mA a a 1*g.1ᴴ:=by ext i j;simp[cq,mc,mF,ite_and]
  rw[heq]
  calc (g.1*mA a a 1*g.1ᴴ) *
        (g.1*mA a a 1*g.1ᴴ)
      = g.1*mA a a 1*(g.1ᴴ*g.1) *mA a a 1*g.1ᴴ:=by noncomm_ring
    _ = g.1*(mA a a 1*mA a a 1)*g.1ᴴ:=by
        rw[bs g,mul_one];noncomm_ring
    _ = _:=by rw[pX,mul_one]
 lG g:=by ext i j;simp[cq,mul_comm]
 m3 t ht g:=by
  ext i j;have e:∀l:Fin 4,(g*t).1 l a=g.1 l a*t.1 a a:=fun l=>by
    change ∑ x:Fin 4,g.1 l x*t.1 x a=_
    rw[mw a (fun x _ d=>by rw[ht x a d,mul_zero]) (fun h=>absurd (mj a) h)]
  have c:t.1 a a*star (t.1 a a)=1:=by
    have :=tV (tV (bB t) a) a;simp only[mc,mx,qa]at this
    rw[<-this,mw a (fun x _ d=>by rw[ht a x d.symm,zero_mul]) (fun h=>absurd (mj a) h)]
  simp only[cq,e,star_mul]
  calc g.1 i a*t.1 a a*(star (t.1 a a)*star (g.1 j a))
      = g.1 i a*(t.1 a a*star (t.1 a a))*star (g.1 j a):=by ring
    _ = g.1 i a*star (g.1 j a):=by rw[c,mul_one]
private lemma eu(a:Fin 4)(g:U4):(cq a g).trace=1:=by
 have :=tV (tV (bs g) a) a;simp only[mc,mx,qa]at this;simp only[o8,oA,cq,mul_comm (g.1 _ a),this]
private lemma fC(a:Fin 4):aT (cq a) 1=aS (bQ a):=by
 ext g v;have P:=dZ a;let E:Matrix (Fin 4) (Fin 4) ℂ:=mA a a 1
 have t:∀h:U4,cq a h=h.1*E*h.1ᴴ:=fun h=>by ext i j;simp[cq,E,mc,mF,ite_and]
 have G:∀ξ:aa,O ξ (cq a) g =g.1*(ξ.1*E-E*ξ.1)*g.1ᴴ:=fun ξ=>by
  ext i j
  have z:HasDerivAt (fun s:ℝ=>((ah g ξ s).1*E*(ah g ξ s).1ᴴ) i j)
      ((g.1*(ξ.1*E-E*ξ.1)*g.1ᴴ) i j) 0:=by
    have H:=bD g ξ 0;rw[aO]at H
    have e:∀(k l:Fin 4),HasDerivAt (fun s:ℝ=>(ah g ξ s).1 k l) ((g.1*ξ.1) k l) 0:=fun k l=>by
      let Q:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ:={
          toLinearMap:={ toFun:=fun M=>M k l,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
          cont:=continuous_apply_apply k l }
      exact Q.hasFDerivAt.comp_hasDerivAt 0 H
    have o:∀(k l:Fin 4),HasDerivAt (fun s:ℝ=>star ((ah g ξ s).1 l k)) (star ((g.1*ξ.1) l k)) 0:=
      fun k l=>oB.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (e l k)
    have K:=(e i a).mul (o a j);rw[aO]at K
    refine(K.congr_of_eventuallyEq (mh fun s=>by simp[E,mc,mF,ite_and])).congr_deriv ?_
    have D:star ((g.1*ξ.1) j a)=(-ξ.1*g.1ᴴ) a j:=by
      change (g.1*ξ.1)ᴴ a j=_;rw[conjTranspose_mul,eC ξ]
    rw[D];simp only[E,mc,mC,mF,qC,pp,oM,ite_and]
    simp only[mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul];fin_cases a<;>simp<;>ring
  rw[O,a5];exact(z.congr_of_eventuallyEq (mh fun s=>tV (tV (t (ah g ξ s)) i) j)).deriv
 simp only[cT,b3,a0,aS];change o8 (fun i j=>aF (cq a) i j g v)=bQ a v
 rw[P.lO g v,t g,G (v 0),G (v 1),pk]
 have c:∀X Y:Matrix (Fin 4) (Fin 4) ℂ,(g.1*X*g.1ᴴ)*(g.1*Y*g.1ᴴ) =g.1*(X*Y)*g.1ᴴ:=fun X Y=>by
  calc (g.1*X*g.1ᴴ)*(g.1*Y*g.1ᴴ)
      = g.1*X*(g.1ᴴ*g.1)*Y*g.1ᴴ:=by noncomm_ring
    _ = g.1*(X*Y)*g.1ᴴ:=by rw[bs g,mul_one];noncomm_ring
 have d:∀X Y:Matrix (Fin 4) (Fin 4) ℂ,g.1*X*g.1ᴴ-g.1*Y*g.1ᴴ =
    g.1*(X-Y)*g.1ᴴ:=fun _ _=>by noncomm_ring
 rw[c,c,d,c,c,p9,bs g,one_mul];have r:E*E=E:=by simp[E,pX]
 have N:∀A B:Matrix (Fin 4) (Fin 4) ℂ,E*((A*E-E*A)*(B*E-E*B))*E =E*A*E*B*E-E*A*B*E:=fun A B=>by
  have S:E*(A*E*(B*E))*E=E*A*E*B*E:=by
    calc E*(A*E*(B*E))*E=E*A*E*B*(E*E):=by simp only[mg]
      _ = E*A*E*B*E:=by rw[r]
  have T:E*(E*A*(B*E))*E=E*A*B*E:=by
    calc E*(E*A*(B*E))*E=(E*E)*A*B*(E*E):=by simp only[mg]
      _ = E*A*B*E:=by rw[r]
  have U:E*(A*E*(E*B))*E=E*A*E*B*E:=by
    calc E*(A*E*(E*B))*E=E*A*(E*E)*B*E:=by simp only[mg]
      _ = E*A*E*B*E:=by rw[r]
  have V:E*(E*A*(E*B))*E=E*A*E*B*E:=by
    calc E*(E*A*(E*B))*E=(E*E)*A*E*B*E:=by simp only[mg]
      _ = E*A*E*B*E:=by rw[r]
  simp only[mul_sub,sub_mul,S,T,U,V];abel
 have heq:E*(((v 0).1*E-E*(v 0).1)*((v 1).1*E-E*(v 1).1) -
    ((v 1).1*E-E*(v 1).1)*((v 0).1*E-E*(v 0).1))*E =
    -(E*((v 0).1*(v 1).1-(v 1).1*(v 0).1)*E):=by
  have w:E*(v 0).1*E*(v 1).1*E=E*(v 1).1*E*(v 0).1*E:=by ext i j;simp[E,mc,mF,ite_and,mul_comm]
  rw[mul_sub,sub_mul,N,N,w];simp only[mul_sub,sub_mul,mg];abel
 rw[heq,t8];have y:∀M:Matrix (Fin 4) (Fin 4) ℂ,(E*M*E).trace=M a a:=fun M=>by simp[E]
 rw[y,bQ,dI];simp[fJ,al];ring
private lemma i4 {d:Type*} [Fintype d] [DecidableEq d] {P:U4->Matrix d d ℂ} (l:aD P) :
  aT (fun g=>(P g).transpose) 1 = -aT P 1:=by
 ext g v;have e:=cX l;have c:∀ξ,O ξ (fun h=>(P h).transpose) g=(O ξ P g).transpose:=fun _=>rfl
 simp only[cT,rG,nY,b3,a0]
 change o8 (fun i j=>aF (fun h=>(P h).transpose) i j g v) = -o8 (fun i j=>aF P i j g v)
 rw[e.lO g v,l.lO g v,c (v 0),c (v 1),pk,pk]
 have o:(P g).transpose*((O (v 0) P g).transpose*(O (v 1) P g).transpose -
   (O (v 1) P g).transpose*(O (v 0) P g).transpose)*(P g).transpose =
   -(P g*(O (v 0) P g*O (v 1) P g - O (v 1) P g*O (v 0) P g)*P g).transpose:=by
  simp only[<-sy,<-Matrix.transpose_sub,<-Matrix.transpose_neg,mg];congr 1;noncomm_ring
 rw[o,t8,si,smul_neg]
private def cZ(p q:Fin 4):U4->Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ:=
 aQ (cq p) (fun g=>(cq q g).transpose)
private lemma jB(p q:Fin 4) : aD (cZ p q) ∧(∀g:U4,(cZ p q g).trace=1) ∧
  aT (cZ p q)=cn (bQ p-bQ q):=by
 have l:=dZ p;have c:=cX (dZ q);have d:=ei l c;have e:∀g,(cZ p q g).trace=1:=fun g=>by
  rw[cZ,et,eu p g,si,eu q g,mul_one]
 refine⟨d,e,?_⟩
 rw[show aT (cZ p q)=bS (aT (cZ p q) 1) from d.ln e]
 have h:aT (cZ p q) 1 =aT (cq p) 1+aT (fun g=>(cq q g).transpose) 1:=
  eY l c (eu p) (fun g=>by simp[eu q g])
 rw[h,fC p,i4 (dZ q),fC q]
 have:aS (bQ p) + -aS (bQ q)=aS (bQ p-bQ q):=by ext g v;simp[aS,sub_eq_add_neg]
 rw[this];rfl
private lemma gX {l:Type*} [Fintype l] [DecidableEq l]
  {A:ℝ->U4->Matrix l l ℂ} (w:∀i j,ad (fun t g=>A t g i j))
  (r:∀t g,(A t g).det≠0) (i j:l) :
  ad (fun t g=>(A t g)⁻¹ i j):=by
 have c:∀(s:Finset l) (f:l->ℝ->U4->ℂ),(∀k∈s,ad (f k))->ad (fun t g=> ∏ k∈s,f k t g):=fun s f D=>by
  induction s using nh with
  | empty=>simpa using bv 1
  | insert a s ha ih=>
    simpa only[rl ha]using (D a (pb a s)).mul (ih fun k E=>D k (ox E))
 have e:ad (fun t g=>(A t g).det):=by
  have heq:(fun t g=>(A t g).det)=fun t g=>∑ o:ma l,((pv o:ℤ):ℂ) * ∏ k:l,A t g (o k) k:=
    funext fun t=>funext fun g=>by simp[qu]
  rw[heq];exact ad.sum mI fun o _=>(bv _).mul (c mI _ fun k _=>w (o k) k)
 have d:ad (fun t g=>((A t g).det)⁻¹):=fun t g=>by
  rcases e t g with⟨ft,z,heq⟩;have B:ft (t,g.1)≠0:=by rw[<-heq.self_of_nhds];exact r t g
  exact⟨fun p=>(ft p)⁻¹,z.inv B,heq.mono fun _ G=>tU Inv.inv G⟩
 have h:ad (fun t g=>(A t g).adjugate i j):=by
  have heq:(fun t g=>(A t g).adjugate i j)=fun t g=>∑ o:ma l,((pv o:ℤ):ℂ) *
     ∏ k:l,(A t g).updateRow j (Pi.single i 1) (o k) k:=
    funext fun t=>funext fun g=>by simp[sr,qu]
  rw[heq];refine ad.sum mI fun o _=>(bv _).mul (c mI _ fun k _=> ?_)
  by_cases y:o k=j
  · simpa[y,Matrix.updateRow_self]using bv _
  · simpa[Matrix.updateRow_ne y]using w (o k) k
 have heq:(fun t g=>(A t g)⁻¹ i j)=fun t g=>((A t g).det)⁻¹*(A t g).adjugate i j:=
  funext fun t=>funext fun g=>by rw[rT,Ring.inverse_eq_inv',mH,tW]
 rw[heq];exact d.mul h
private lemma cU {d c:Type*} [Fintype d] [Fintype c] (M:Matrix d c ℂ) (x:c->ℂ) :
   (∑ i:c,star (x i)*((Mᴴ*M).mulVec x) i).re =∑ k:d,‖(M.mulVec x) k‖ ^ 2:=by
 have e:(∑ k:d,star ((M.mulVec x) k)*(M.mulVec x) k).re =∑ k:d,‖(M.mulVec x) k‖ ^ 2:=by
   simp only[qT];refine u3 fun k _=> ?_
   rw[mul_comm,nE,nP,oS,pu]
 rw[<-e];congr 1
 calc ∑ i:c,star (x i)*((Mᴴ*M).mulVec x) i
     = ∑ i:c,∑ j:c,∑ k:d,star (x i)*(star (M k i)*M k j)*x j:=by
       simp only[oU,dotProduct,mc,mx,md,mN,mul_assoc]
   _ = ∑ i:c,∑ k:d,∑ j:c,star (M k i)*star (x i)*(M k j*x j):=
       u3 fun i _=>by rw[mE];exact u3 fun k _=>u3 fun j _=>by ring
   _ = ∑ k:d,∑ i:c,∑ j:c,star (M k i)*star (x i)*(M k j*x j):=mE
   _ = ∑ k:d,star ((M.mulVec x) k)*(M.mulVec x) k:=by
       refine u3 fun k _=> ?_
       simp only[oU,dotProduct,star_sum,star_mul,md,mN];rw[mE];exact u3 fun i _=>u3 fun j _=>by ring
private lemma gN {e d:Type*} [Fintype e] [DecidableEq e] [Fintype d] [DecidableEq d]
  {c:U4->Matrix e e ℂ} {o:U4->Matrix d d ℂ}
  (D:aD c) (h2:aD o)
  (B:U4->Matrix d e ℂ)
  (Z:∀i j,ap (fun g=>B g i j))
  (es:∀t∈T4,∀g,B (g*t)=B g)
  (dg:∀g,o g*B g=B g)
  (S:∀g,B g*c g=B g)
  (c1:∀(g:U4) (v:e->ℂ),(c g).mulVec v=v->(B g).mulVec v=0->v=0) :
  ∃U:U4->Matrix d d ℂ,aD U ∧(∀g:U4,(U g).trace=(o g).trace-(c g).trace) ∧b1 (aT o) (aT c*aT U):=by
 let G:ℝ->U4->Matrix e e ℂ:=fun t g=>(((1-t)^2:ℝ):ℂ)•c g+((t^2:ℝ):ℂ)•((B g)ᴴ*B g)+(1-c g)
 have P:∀t g,(G t g)ᴴ=G t g:=fun t g=>by
  simp[G,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,conjTranspose_mul,D.lG g]
 have A:∀t g,(G t g).det≠0:=fun t g=>by
  by_contra h0;obtain⟨v,ar,g1⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have c2:(c g)ᴴ*c g=c g:=by rw[D.lG g,D.lH g]
  have c3:(1-c g)ᴴ*(1-c g)=1-c g:=by
     rw[conjTranspose_sub,conjTranspose_one,D.lG g]
     calc (1-c g)*(1-c g)=1-c g-c g+c g*c g:=by noncomm_ring
        _ = 1-c g:=by rw[D.lH g];abel
  have cf:(1-t)^2*(∑ i,‖((c g).mulVec v) i‖ ^ 2) +t^2*(∑ k,‖((B g).mulVec v) k‖ ^ 2) +
        ∑ i,‖((1-c g).mulVec v) i‖ ^ 2=0:=by
     have g2:(∑ i,star (v i)*((G t g).mulVec v) i).re=0:=by simp[g1]
     rw[<-g2];symm;dsimp only[G]
     simp only[Matrix.add_mulVec,Matrix.smul_mulVec,nv,mU,tW,mul_add,mq,Complex.add_re]
     congr 1;congr 1
     ·  have:∑ i,star (v i)*((((1-t)^2:ℝ):ℂ)*(c g).mulVec v i) =
            (((1-t)^2:ℝ):ℂ)*∑ i,star (v i)*((c g)ᴴ*c g).mulVec v i:=by
          rw[c2,md];refine u3 fun i _=>by ring
        rw[this,sk,cU (c g) v]
     ·  have:∑ i,star (v i)*(((t^2:ℝ):ℂ)*((B g)ᴴ*B g).mulVec v i) =
            ((t^2:ℝ):ℂ)*∑ i,star (v i)*((B g)ᴴ*B g).mulVec v i:=by
          rw[md];refine u3 fun i _=>by ring
        rw[this,sk,cU (B g) v]
     ·  conv_lhs=>rw[<-c3]
        exact cU (1-c g) v
  have ev:∀i,0 ≤ ‖((c g).mulVec v) i‖ ^ 2:=fun _=>sq_nonneg _
  have f1:∀k,0 ≤ ‖((B g).mulVec v) k‖ ^ 2:=fun _=>sq_nonneg _
  have f2:∀i,0 ≤ ‖((1-c g).mulVec v) i‖ ^ 2:=fun _=>sq_nonneg _
  have h7:0≤(1-t)^2*∑ i,‖((c g).mulVec v) i‖ ^ 2:=mul_nonneg (sq_nonneg _) (pI fun i _=>ev i)
  have h9:0≤t^2*∑ k,‖((B g).mulVec v) k‖ ^ 2:=mul_nonneg (sq_nonneg _) (pI fun k _=>f1 k)
  have ha:0≤∑ i,‖((1-c g).mulVec v) i‖ ^ 2:=pI fun i _=>f2 i;have Q:(c g).mulVec v=v:=by
     have g3:∑ i,‖((1-c g).mulVec v) i‖ ^ 2=0:=by linarith
     have K:=(pK fun i _=>f2 i).mp g3;ext i
     have hi:((1-c g).mulVec v) i=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp (K i (mj i)))
     simp[sX]at hi;exact(sub_eq_zero.mp hi).symm
  by_cases fn:t=0
  ·  subst fn;simp at cf
     have K:=(pK fun i _=>ev i).mp (by linarith:∑ i,‖((c g).mulVec v) i‖ ^ 2=0)
     apply ar;rw[<-Q];ext i;exact norm_eq_zero.mp (sq_eq_zero_iff.mp (K i (mj i)))
  ·  have hb:0< t^2:=sq_pos_of_ne_zero fn
     have g4:∑ k,‖((B g).mulVec v) k‖ ^ 2=0:=by nlinarith
     have K:=(pK fun k _=>f1 k).mp g4
     have g5:(B g).mulVec v=0:=funext fun k=>norm_eq_zero.mp (sq_eq_zero_iff.mp (K k (mj k)))
     exact ar (c1 g v Q g5)
 have dm:∀t g,c g*G t g=G t g*c g:=fun t g=>by
  have df:(B g)ᴴ*B g*c g=(B g)ᴴ*B g:=by rw[mg,S g]
  have ge:c g*((B g)ᴴ*B g)=(B g)ᴴ*B g:=by
     rw[<-mg];have :=tU pY (S g);rw[conjTranspose_mul,D.lG g]at this;rw[this]
  simp only[G,mul_add,add_mul,o9,oD,mul_sub,sub_mul,mul_one,one_mul,D.lH g,df,ge]
 have V:∀t g,c g*(G t g)⁻¹=(G t g)⁻¹*c g:=fun t g=>by
  have a2:=Ne.isUnit (A t g)
  calc c g*(G t g)⁻¹=(G t g)⁻¹*(G t g*c g)*(G t g)⁻¹:=by
          simp only[<-mg,nU _ a2,one_mul]
     _ = (G t g)⁻¹*(c g*G t g)*(G t g)⁻¹:=by rw[dm]
     _ = (G t g)⁻¹*c g:=by simp only[mg,ol _ a2,mul_one]
 let h:ℝ->U4->Matrix (e ⊕ d) e ℂ:=fun t g x j=>
  Sum.casesOn x (fun i=>((1-t:ℝ):ℂ)*c g i j) (fun k=>(t:ℂ)*B g k j)
 have au:∀t g,(h t g)ᴴ*h t g=G t g*c g:=fun t g=>by
  have df:(B g)ᴴ*B g*c g=(B g)ᴴ*B g:=by rw[mg,S g]
  have e0:(h t g)ᴴ*h t g =(((1-t)^2:ℝ):ℂ)•c g+((t^2:ℝ):ℂ)•((B g)ᴴ*B g):=by
     ext a b
     change (∑ x:e ⊕ d,star (h t g x a)*h t g x b) =(((1-t)^2:ℝ):ℂ)*c g a b +
        ((t^2:ℝ):ℂ)*∑ k:d,star (B g k a)*B g k b
     rw[oR];congr 1
     · calc ∑ x:e,star (((1-t:ℝ):ℂ)*c g x a)*(((1-t:ℝ):ℂ)*c g x b)
            = (((1-t)^2:ℝ):ℂ)*((c g)ᴴ*c g) a b:=by
              simp only[mc,mx,md,star_mul,nE,o0];push_cast;exact u3 fun x _=>by ring
          _ = _:=by rw[D.lG g,D.lH g]
     ·  dsimp only[h]
        simp only[md,star_mul,nE,o0];push_cast;exact u3 fun k _=>by ring
  rw[e0];simp only[G,add_mul,sub_mul,one_mul,oD,D.lH g,df,sub_self,add_zero]
 have ck:∀t g,h t g*c g=h t g:=fun t g=>by
  ext (i | k) j
  ·  change ∑ l,((1-t:ℝ):ℂ)*c g i l*c g l j=((1-t:ℝ):ℂ)*c g i j
     simp_rw[mul_assoc,<-md];rw[show ∑ l,c g i l*c g l j=(c g*c g) i j from rfl,D.lH g]
  ·  change ∑ l,(t:ℂ)*B g k l*c g l j=(t:ℂ)*B g k j
     simp_rw[mul_assoc,<-md];rw[show ∑ l,B g k l*c g l j=(B g*c g) k j from rfl,S g]
 let Qt:ℝ->U4->Matrix (e ⊕ d) (e ⊕ d) ℂ:=fun t g=>h t g*(G t g)⁻¹*(h t g)ᴴ
 have z:∀j k,ap (fun g=>star (B g k j)):=fun j k=>(Z k j).lq oB.toContinuousLinearMap
 have e1:∀a b,ad (fun t g=>G t g a b):=fun a b=>by
  dsimp only[G];simp only[mJ,mC,mH,tW,mc,mx]
  refine(((ad.lU (nn.contDiff.comp ((contDiff_const.sub contDiff_id).pow 2))).mul
          (ad.lV (D.lY a b))).add
     ((ad.lU (nn.contDiff.comp (contDiff_id.pow 2))).mul (ad.sum mI fun k _=>
          ad.lV ((z a k).lT (Z k b))))).add
     ((bv _).sub (ad.lV (D.lY a b)))
 have W:=gX e1 A;have d1:∀x j,ad (fun t g=>h t g x j):=by
  rintro(i | k) j
  · exact(ad.lU (nn.contDiff.comp (contDiff_const.sub contDiff_id))).mul (ad.lV (D.lY i j))
  · exact(ad.lU nn.contDiff).mul (ad.lV (Z k j))
 have Y:∀j y,ad (fun t g=>(h t g)ᴴ j y):=by
  intro j;rintro(i | k)
  ·  have:(fun(t:ℝ) (g:U4)=>(h t g)ᴴ j (Sum.inl i)) =fun(t:ℝ) (g:U4)=>((1-t:ℝ):ℂ)*c g j i:=
        funext fun t=>funext fun g=>by
          change star (((1-t:ℝ):ℂ)*c g i j)=((1-t:ℝ):ℂ)*c g j i
          have hh:star (c g i j)=c g j i:=tV (tV (D.lG g) j) i
          rw[star_mul,hh,show star ((1-t:ℝ):ℂ)=((1-t:ℝ):ℂ) by simp,mul_comm]
     rw[this];exact(ad.lU (nn.contDiff.comp
        (contDiff_const.sub contDiff_id))).mul (ad.lV (D.lY j i))
  ·  have:(fun(t:ℝ) (g:U4)=>(h t g)ᴴ j (Sum.inr k)) =fun(t:ℝ) (g:U4)=>(t:ℂ)*star (B g k j):=
        funext fun t=>funext fun g=>by change star ((t:ℂ)*B g k j)=_;rw[star_mul];simp[mul_comm]
     rw[this];exact(ad.lU nn.contDiff).mul (ad.lV (z j k))
 have N:∀x y,ad (fun t g=>Qt t g x y):=fun x y=>by
  simp only[Qt,mc];exact ad.sum mI fun b _=>(ad.sum mI fun a _=>(d1 x a).mul (W a b)).mul (Y b y)
 have E:∀t g,((G t g)⁻¹)ᴴ=(G t g)⁻¹:=fun t g=>by
  have a2:=Ne.isUnit (A t g);have e2:G t g*((G t g)⁻¹)ᴴ=1:=by
     conv_lhs=>rw[<-P t g]
     rw[<-conjTranspose_mul,P t g,nU _ a2,conjTranspose_one]
  calc ((G t g)⁻¹)ᴴ=(G t g)⁻¹*(G t g*((G t g)⁻¹)ᴴ):=by
          rw[<-mg,nU _ a2,one_mul]
     _ = (G t g)⁻¹:=by rw[e2,mul_one]
 have T:∀t:ℝ,aD (Qt t):=fun t=>{
     lY:=fun x y=>(N x y).lX t
     lH:=fun g=>by
        dsimp only[Qt]
        calc (h t g*(G t g)⁻¹*(h t g)ᴴ) *
              (h t g*(G t g)⁻¹*(h t g)ᴴ)
            = h t g*((G t g)⁻¹*((h t g)ᴴ*h t g)*(G t g)⁻¹) *(h t g)ᴴ:=by simp only[mg]
          _ = h t g*(((G t g)⁻¹*G t g)*(c g*(G t g)⁻¹)) *
              (h t g)ᴴ:=by rw[au];simp only[mg]
          _ = (h t g*c g)*(G t g)⁻¹*(h t g)ᴴ:=by
              rw[nU _ (Ne.isUnit (A t g)),one_mul];simp only[mg]
          _ = _:=by rw[ck]
     lG:=fun g=>by simp[Qt,conjTranspose_mul,E t g,mg]
     m3:=fun r hr g=>by
        have go:G t (g*r)=G t g:=by simp[G,D.m3 r hr g,es r hr g]
        have e3:h t (g*r)=h t g:=by ext (i | k) j<;>simp[h,D.m3 r hr g,es r hr g]
        simp[Qt,go,e3] }
 let s:U4->Matrix d d ℂ:=fun g=>B g*(G 1 g)⁻¹*(B g)ᴴ;have e4:Qt 0=cb c (fun _=>0):=by
  ext g (i | k) (j | l)
  ·  have gt:G 0 g=1:=by simp[G]
     have fp:∀a b,h 0 g (Sum.inl a) b=c g a b:=fun a b=>by simp[h]
     have ea:∀a b,(h 0 g)ᴴ a (Sum.inl b)=c g a b:=fun a b=>by
        change star (h 0 g (Sum.inl b) a)=_;rw[fp];exact tV (tV (D.lG g) a) b
     simp only[Qt,gt,inv_one,oX,cb,Matrix.fromBlocks_apply₁₁]
     change ∑ a,h 0 g (Sum.inl i) a*(h 0 g)ᴴ a (Sum.inl j)=c g i j
     simp_rw[fp,ea];exact tV (tV (D.lH g) i) j
  · change ∑ a,_*star (h 0 g (Sum.inr l) a)=0;simp[h]
  · change ∑ a,(∑ b,h 0 g (Sum.inr k) b*_)*_=0;simp[h]
  · change ∑ a,(∑ b,h 0 g (Sum.inr k) b*_)*_=0;simp[h]
 have L:Qt 1=cb (fun _=>0) s:=by
  ext g (i | k) (j | l)
  · change ∑ a,(∑ b,h 1 g (Sum.inl i) b*_)*_=0;simp[h]
  · change ∑ a,(∑ b,h 1 g (Sum.inl i) b*_)*_=0;simp[h]
  · change ∑ a,_*star (h 1 g (Sum.inl j) a)=0;simp[h]
  ·  have h3:∀a b,h 1 g (Sum.inr a) b=B g a b:=fun a b=>by simp[h]
     change ∑ a,(∑ b,h 1 g (Sum.inr k) b*(G 1 g)⁻¹ b a)*star (h 1 g (Sum.inr l) a)=_;simp_rw[h3];rfl
 have H:b1 (aT s) (aT c):=by have hh:=fA Qt N T;rw[e4,L,dE,dE,eM,eM,one_mul,mul_one]at hh;exact hh
 have w:aD s:=
  ⟨fun i j=>by have :=(N (Sum.inr i) (Sum.inr j)).lX 1;rwa[L]at this,fun g=>by
       have :=tU (fun M=>M.toBlocks₂₂) ((T 1).lH g);simpa[L,cb,rU]using this,
    fun g=>by have :=tU (fun M=>M.toBlocks₂₂) ((T 1).lG g);simpa[L,cb,rt]using this,
    fun r hr g=>by have :=tU (fun M=>M.toBlocks₂₂) ((T 1).m3 r hr g);simpa[L,cb]using this⟩
 have be:∀g,o g*s g=s g:=fun g=>by dsimp[s];rw[<-mg,<-mg,dg g]
 have bu:∀g,s g*o g=s g:=fun g=>by have :=tU pY (be g);rwa[conjTranspose_mul,h2.lG g,w.lG g]at this
 let U:U4->Matrix d d ℂ:=fun g=>o g-s g
 have a1:aD U:={
     lY:=fun i j=>(h2.lY i j).sub (w.lY i j)
     lH:=fun g=>by
        dsimp[U]
        calc (o g-s g)*(o g-s g)
            = o g*o g-o g*s g-s g*o g+s g*s g:=by noncomm_ring
          _ = o g-s g:=by rw[h2.lH g,be g,bu g,w.lH g];abel
     lG:=fun g=>by dsimp[U];rw[conjTranspose_sub,h2.lG g,w.lG g]
     m3:=fun r hr g=>by dsimp[U];rw[h2.m3 r hr g,w.m3 r hr g] }
 have d2:∀g,s g*U g=0:=fun g=>by dsimp[U];rw[mul_sub,bu g,w.lH g,sub_self]
 have eb:∀g,(s g).trace=(c g).trace:=fun g=>by
  dsimp[s];rw[p9 (B g) (G 1 g)⁻¹ (B g)ᴴ];have h4:(B g)ᴴ*B g=G 1 g*c g:=by
     rw[<-au 1 g];ext a b;change ∑ k:d,star (B g k a)*B g k b=∑ x:e ⊕ d,star (h 1 g x a)*h 1 g x b
     rw[oR];simp[h]
  rw[h4,mg,V 1 g,<-mg,ol _ (Ne.isUnit (A 1 g)),one_mul]
 refine⟨U,a1,fun g=>by simp[U,t7,eb g],?_⟩
 have ec:(fun g=>s g+U g)=o:=by ext g;simp[U]
 have hc:=(er w a1 d2).2;rw[ec]at hc;exact hc.trans (H.mul (b1.refl a1.m5))
private def bA:ℕ->Type
 | 0=>ℂ
 | n+1=>bA n × bA n
private def cl:{n:ℕ}->bA n
 | 0=>(0:ℂ)
 | _+1=>(cl,cl)
private def iZ:{n:ℕ}->bA n
 | 0=>(1:ℂ)
 | _+1=>(iZ,cl)
private def bT:{n:ℕ}->bA n->bA n->bA n
 | 0,(a:ℂ),(b:ℂ)=>a+b
 | _+1,a,b=>(bT a.1 b.1,bT a.2 b.2)
private def io:{n:ℕ}->bA n->bA n
 | 0,(a:ℂ)=> -a
 | _+1,a=>(io a.1,io a.2)
private def bl:{n:ℕ}->bA n->bA n->bA n
 | 0,(a:ℂ),(b:ℂ)=>a*b
 | _+1,a,b=>(bl a.1 b.1,bT (bl a.1 b.2) (bl a.2 b.1))
private def b5(c:ℂ):{n:ℕ}->bA n
 | 0=>c
 | _+1=>(b5 c,cl)
private def gb(m:ℕ):{n:ℕ}->bA n->bA n
 | 0,(a:ℂ)=>m•a
 | _+1,a=>(gb m a.1,gb m a.2)
private def eZ(m:ℤ):{n:ℕ}->bA n->bA n
 | 0,(a:ℂ)=>m•a
 | _+1,a=>(eZ m a.1,eZ m a.2)
private lemma fV:{n:ℕ}->(a:bA n)->gb 0 a=cl
 | 0,(a:ℂ)=>zero_nsmul a
 | _+1,a=>nQ (fV a.1) (fV a.2)
private lemma fW(m:ℕ):{n:ℕ}->(a:bA n)->gb (m+1) a=bT (gb m a) a
 | 0,(a:ℂ)=>succ_nsmul a m
 | _+1,a=>nQ (fW m a.1) (fW m a.2)
private lemma fX:{n:ℕ}->(a:bA n)->eZ 0 a=cl
 | 0,(a:ℂ)=>zero_zsmul a
 | _+1,a=>nQ (fX a.1) (fX a.2)
private lemma fY(m:ℕ):{n:ℕ}->(a:bA n)->eZ (tp m.succ) a=bT (eZ (tp m) a) a
 | 0,(a:ℂ)=>qc m a
 | _+1,a=>nQ (fY m a.1) (fY m a.2)
private lemma gn(m:ℕ):{n:ℕ}->(a:bA n)->eZ (Int.negSucc m) a=io (eZ (tp m.succ) a)
 | 0,(a:ℂ)=>qh m a
 | _+1,a=>nQ (gn m a.1) (gn m a.2)
private lemma f0:{n:ℕ}->(a b:bA n)->bT a b=bT b a
 | 0,(a:ℂ),(b:ℂ)=>add_comm a b
 | _+1,a,b=>nQ (f0 a.1 b.1) (f0 a.2 b.2)
private lemma db:{n:ℕ}->(a b c:bA n)->bT (bT a b) c=bT a (bT b c)
 | 0,(a:ℂ),(b:ℂ),(c:ℂ)=>add_assoc a b c
 | _+1,a,b,c=>nQ (db a.1 b.1 c.1) (db a.2 b.2 c.2)
private lemma f3:{n:ℕ}->(a:bA n)->bT cl a=a
 | 0,(a:ℂ)=>zero_add a
 | _+1,a=>nQ (f3 a.1) (f3 a.2)
private lemma fK:{n:ℕ}->(a:bA n)->bT a cl=a
 | 0,(a:ℂ)=>add_zero a
 | _+1,a=>nQ (fK a.1) (fK a.2)
private lemma ip:{n:ℕ}->(a:bA n)->bT (io a) a=cl
 | 0,(a:ℂ)=>neg_add_cancel a
 | _+1,a=>nQ (ip a.1) (ip a.2)
private lemma f4:{n:ℕ}->(a:bA n)->bl cl a=cl
 | 0,(a:ℂ)=>zero_mul a
 | _+1,a=>nQ (f4 a.1) (by
   change bT (bl cl a.2) (bl cl a.1)=cl;rw[f4 a.2,f4 a.1,f3])
private lemma fL:{n:ℕ}->(a:bA n)->bl a cl=cl
 | 0,(a:ℂ)=>mul_zero a
 | _+1,a=>nQ (fL a.1) (by
   change bT (bl a.1 cl) (bl a.2 cl)=cl;rw[fL a.1,fL a.2,f3])
private lemma gp:{n:ℕ}->(a:bA n)->bl iZ a=a
 | 0,(a:ℂ)=>one_mul a
 | _+1,a=>nQ (gp a.1) (by
   change bT (bl iZ a.2) (bl cl a.1)=a.2;rw[gp a.2,f4 a.1,fK])
private lemma dw:{n:ℕ}->(a b:bA n)->bl a b=bl b a
 | 0,(a:ℂ),(b:ℂ)=>mul_comm a b
 | _+1,a,b=>nQ (dw a.1 b.1) (by
   change bT (bl a.1 b.2) (bl a.2 b.1)=bT (bl b.1 a.2) (bl b.2 a.1);rw[dw a.1 b.2,dw a.2 b.1,f0])
private lemma d8:{n:ℕ}->(a b c:bA n)->bl a (bT b c)=bT (bl a b) (bl a c)
 | 0,(a:ℂ),(b:ℂ),(c:ℂ)=>mul_add a b c
 | _+1,a,b,c=>nQ (d8 a.1 b.1 c.1) (by
   change bT (bl a.1 (bT b.2 c.2)) (bl a.2 (bT b.1 c.1)) =
    bT (bT (bl a.1 b.2) (bl a.2 b.1)) (bT (bl a.1 c.2) (bl a.2 c.1))
   rw[d8 a.1 b.2 c.2,d8 a.2 b.1 c.1,db,db];congr 1;rw[<-db,f0 (bl a.1 c.2),db])
private lemma gc{n:ℕ}(a b c:bA n) : bl (bT a b) c=bT (bl a c) (bl b c):=by rw[dw,d8,dw c,dw c]
private lemma ew:{n:ℕ}->(a b c:bA n)->bl (bl a b) c=bl a (bl b c)
 | 0,(a:ℂ),(b:ℂ),(c:ℂ)=>mul_assoc a b c
 | _+1,a,b,c=>nQ (ew a.1 b.1 c.1) (by
   change bT (bl (bl a.1 b.1) c.2) (bl (bT (bl a.1 b.2) (bl a.2 b.1)) c.1) =
    bT (bl a.1 (bT (bl b.1 c.2) (bl b.2 c.1))) (bl a.2 (bl b.1 c.1))
   rw[gc,d8,ew a.1 b.1 c.2,ew a.1 b.2 c.1,ew a.2 b.1 c.1,db])
private instance (n:ℕ):CommRing (bA n) where
 zero:=cl
 one:=iZ
 add:=bT
 neg:=io
 sub a b:=bT a (io b)
 nsmul m a:=gb m a
 zsmul m a:=eZ m a
 mul:=bl
 add_assoc:=db
 zero_add:=f3
 add_zero:=fK
 add_comm:=f0
 neg_add_cancel:=ip
 sub_eq_add_neg _ _:=rfl
 nsmul_zero:=fV
 nsmul_succ m a:=fW m a
 zsmul_zero':=fX
 zsmul_succ' m a:=fY m a
 zsmul_neg' m a:=gn m a
 left_distrib:=d8
 right_distrib:=gc
 zero_mul:=f4
 mul_zero:=fL
 mul_assoc:=ew
 one_mul:=gp
 mul_one a:=(dw a iZ).trans (gp a)
 mul_comm:=dw
private lemma c8{n:ℕ}{a b:bA (n+1)}(c:a.1=b.1)(d:a.2=b.2):a=b:=nQ c d
private lemma kI{n:ℕ}:(0:bA (n+1))=((0:bA n),(0:bA n)):=rfl
private lemma kU{n:ℕ}:(1:bA (n+1))=((1:bA n),(0:bA n)):=rfl
private lemma kV{n:ℕ}(a b:bA (n+1)):a+b=(a.1+b.1,a.2+b.2):=rfl
private lemma kW{n:ℕ}(a b:bA (n+1)):a*b=(a.1*b.1,a.1*b.2+a.2*b.1):=rfl
private lemma kX(a b:ℂ):(a:bA 0)*(b:bA 0)=((a*b:ℂ):bA 0):=rfl
private def bM:{n:ℕ}->bA n->ℂ
 | 0,(c:ℂ)=>c
 | _+1,a=>bM a.1
private def cg:{n:ℕ}->bA n->ℂ
 | 0,(c:ℂ)=>c
 | _+1,a=>cg a.2
private def aK:{n:ℕ}->ℕ->bA n->bA n
 | 0,0,(c:ℂ)=>c
 | 0,_+1,_=>(0:ℂ)
 | _+1,0,a=>(aK 0 a.1,cl)
 | _+1,d+1,a=>(aK (d+1) a.1,aK d a.2)
private def bK:{n:ℕ}->bA n->bA n
 | 0,_=>(1:ℂ)
 | _+1,a=>
   let i:=bK a.1
   (i,io (bl (bl i i) a.2))
private def br:{n:ℕ}->Fin n->bA n
 | n+1,i=>
   if _ : i.1=n then (cl,iZ)
   else (br ⟨i.1,by omega⟩,cl)
private lemma kJ{n:ℕ}(a:bA (n+1)):aK 0 a=(aK 0 a.1,0):=rfl
private lemma kK{n d:ℕ}(a:bA (n+1)) : aK (d+1) a=(aK (d+1) a.1,aK d a.2):=rfl
private lemma kL(a:bA 0):aK 0 a=a:=rfl
private lemma kM(d:ℕ)(a:bA 0):aK (d+1) a=((0:ℂ):bA 0):=rfl
private lemma kY{n:ℕ}(c:ℂ):(b5 c:bA (n+1))=(b5 c,0):=rfl
private lemma jU(n:ℕ):bM (0:bA n)=0:=by
 induction n with
 | zero=>exact rfl
 | succ _ ih=>exact ih
private lemma gq(n:ℕ):bM (1:bA n)=1:=by
 induction n with
 | zero=>exact rfl
 | succ _ ih=>exact ih
private lemma gr:{n:ℕ}->(a b:bA n)->bM (a+b)=bM a+bM b
 | 0,(_:ℂ),(_:ℂ)=>rfl
 | _+1,a,b=>gr a.1 b.1
private lemma gs:{n:ℕ}->(a:bA n)->bM (-a) = -bM a
 | 0,(_:ℂ)=>rfl
 | _+1,a=>gs a.1
private lemma fm:{n:ℕ}->(a b:bA n)->bM (a-b)=bM a-bM b
 | 0,(a:ℂ),(b:ℂ)=>(sub_eq_add_neg a b).symm
 | _+1,a,b=>fm a.1 b.1
private lemma gu:{n:ℕ}->(a b:bA n)->bM (a*b)=bM a*bM b
 | 0,(_:ℂ),(_:ℂ)=>rfl
 | _+1,a,b=>gu a.1 b.1
private lemma gF(n:ℕ)(i:Fin n):bM (br i)=0:=by
 induction n with
 | zero=>exact nq i
 | succ n ih=>
   by_cases h:i.1=n
   · have c:(br i).1=0:=by simp[br,h];rfl
     change bM (br i).1=0;rw[c];exact jU n
   · have c:(br i).1=br ⟨i.1,by omega⟩:=by simp[br,h]
     change bM (br i).1=0;rw[c];exact ih ⟨i.1,by omega⟩
private lemma fN(n:ℕ):cg (0:bA n)=0:=by
 induction n with
 | zero=>exact rfl
 | succ _ ih=>exact ih
private lemma gv:{n:ℕ}->(a b:bA n)->cg (a+b)=cg a+cg b
 | 0,(_:ℂ),(_:ℂ)=>rfl
 | _+1,a,b=>gv a.2 b.2
private lemma gY(c:ℂ):{n:ℕ}->(a:bA n)->cg (b5 c*a)=c*cg a
 | 0,(_:ℂ)=>rfl
 | n+1,a=>by
   change cg (b5 c*a.2+0*a.1)=c*cg a.2;rw[zero_mul,add_zero];exact gY c a.2
private lemma kq(n:ℕ):(b5 0:bA n)=0:=by
 induction n with
 | zero=>exact rfl
 | succ _ ih=>exact c8 ih rfl
private lemma gw(n:ℕ):(b5 1:bA n)=1:=by
 induction n with
 | zero=>exact rfl
 | succ _ ih=>exact c8 ih rfl
private lemma kB(x y:ℂ)(n:ℕ):(b5 (x+y):bA n)=b5 x+b5 y:=by
 induction n with
 | zero=>exact rfl
 | succ _ ih=>exact c8 ih (zero_add (0:bA _)).symm
private lemma gx(x y:ℂ)(n:ℕ):(b5 (x*y):bA n)=b5 x*b5 y:=by
 induction n with
 | zero=>exact rfl
 | succ n ih=>
   refine c8 ih ?_
   change (0:bA n)=b5 x*0+0*b5 y;simp
private lemma fO(n d:ℕ):aK d (0:bA n)=0:=by
 induction n generalizing d with
 | zero=>cases d<;>exact rfl
 | succ n ih=>
   cases d with
   | zero=>exact c8 (ih 0) rfl
   | succ d=>exact c8 (ih (d+1)) (ih d)
private lemma bL:{n:ℕ}->(d:ℕ)->(a b:bA n)->aK d (a+b)=aK d a+aK d b
 | 0,0,(_:ℂ),(_:ℂ)=>rfl
 | 0,_+1,(_:ℂ),(_:ℂ)=>(zero_add (0:ℂ)).symm
 | _+1,0,a,b=>c8 (bL 0 a.1 b.1) (zero_add (0:bA _)).symm
 | _+1,d+1,a,b=>c8 (bL (d+1) a.1 b.1) (bL d a.2 b.2)
private lemma cH(c:ℂ):{n:ℕ}->(d:ℕ)->(a:bA n)->aK d (b5 c*a)=b5 c*aK d a
 | 0,0,(_:ℂ)=>rfl
 | 0,_+1,(_:ℂ)=>(mul_zero c).symm
 | n+1,0,a=>c8 (cH c 0 a.1) (by change (0:bA n)=b5 c*0+0*aK 0 a.1;simp)
 | n+1,d+1,a=>c8 (cH c (d+1) a.1) (by
   change aK d (b5 c*a.2+0*a.1)=b5 c*aK d a.2+0*aK (d+1) a.1
   rw[zero_mul,add_zero,zero_mul,add_zero];exact cH c d a.2)
private lemma dr:{n:ℕ}->{x:bA n}->aK 1 x=x->∀y:bA n,aK 0 (x*y)=0
 | 0,(x:ℂ),hx,(y:ℂ)=>by
   have c:x=0:=hx.symm;change (x*y:ℂ)=0;rw[c,zero_mul]
 | _+1,x,hx,y=>
   c8 (dr (tU rv hx) y.1) rfl
private lemma dF:{n:ℕ}->{x:bA n}->aK 0 x=x->∀(d:ℕ) (y:bA n),aK d (x*y)=x*aK d y
 | 0,(_:ℂ),_,0,(_:ℂ)=>rfl
 | 0,(x:ℂ),_,_+1,(_:ℂ)=>(mul_zero x).symm
 | n+1,x,hx,0,y=>
   have c:x.2=0:=(tU sP hx).symm
   c8 (dF (tU rv hx) 0 y.1) (by change (0:bA n)=x.1*0+x.2*aK 0 y.1;rw[c];simp)
 | n+1,x,hx,d+1,y=>
   have c:x.2=0:=(tU sP hx).symm
   c8 (dF (tU rv hx) (d+1) y.1) (by
    change aK d (x.1*y.2+x.2*y.1)=x.1*aK d y.2+x.2*aK (d+1) y.1
    rw[c,zero_mul,add_zero,zero_mul,add_zero];exact dF (tU rv hx) d y.2)
private lemma ds:{n:ℕ}->{x:bA n}->aK 1 x=x->∀(d:ℕ) (y:bA n),aK (d+1) (x*y)=x*aK d y
 | 0,(x:ℂ),hx,0,(y:ℂ)=>by
   have c:x=0:=hx.symm;exact(show(x*y:ℂ)=0 by rw[c,zero_mul]).symm
 | 0,(x:ℂ),hx,_+1,(_:ℂ)=>by
   have c:x=0:=hx.symm;exact(show(x*0:ℂ)=0 by rw[c,zero_mul]).symm
 | _+1,x,hx,d,y=>
   have e:aK 1 x.1=x.1:=tU rv hx;have g:aK 0 x.2=x.2:=tU sP hx
   c8 (by cases d<;>exact ds e _ y.1) (by
    cases d with
    | zero=>
      change aK 0 (x.1*y.2+x.2*y.1)=x.1*0+x.2*aK 0 y.1;rw[bL,dr e,dF g,mul_zero]
    | succ d=>
      change aK (d+1) (x.1*y.2+x.2*y.1) =x.1*aK d y.2+x.2*aK (d+1) y.1;rw[bL,ds e,dF g])
private lemma fb{n:ℕ}{x:bA n}(c:aK 1 x=x) : ∀(m d:ℕ) (y:bA n),
     aK d (x^m*y)=if m≤d then x^m*aK (d-m) y else 0
 | 0,d,y=>by simp
 | m+1,0,y=>by
   rw[if_neg (Nat.not_succ_le_zero m),pow_succ',mul_assoc];exact dr c _
 | m+1,d+1,y=>by
   rw[pow_succ',mul_assoc,ds c,fb c m d y];by_cases h:m≤d
   · have e:m+1≤d+1:=by omega
     simp[h,e,mul_assoc]
   · have e:¬(m+1≤d+1):=by omega
     simp[h,e]
private abbrev cw:ℕ->Type
 | 0=>ℤ
 | n+1=>cw n × cw n
private def bn:{n:ℕ}->cw n
 | 0=>(0:ℤ)
 | _+1=>(bn,bn)
private def i9:{n:ℕ}->cw n
 | 0=>(1:ℤ)
 | _+1=>(i9,bn)
private def ej:{n:ℕ}->cw n->cw n->cw n
 | 0,(a:ℤ),(b:ℤ)=>a+b
 | _+1,a,b=>(ej a.1 b.1,ej a.2 b.2)
private def j9:{n:ℕ}->cw n->cw n
 | 0,(a:ℤ)=> -a
 | _+1,a=>(j9 a.1,j9 a.2)
private def iJ{n:ℕ}(a b:cw n):cw n:=ej a (j9 b)
private def dd:{n:ℕ}->ℕ->cw n->cw n
 | 0,_,_=>(0:ℤ)
 | n+1,i,a=>if i=n then (bn,a.1) else (dd i a.1,dd i a.2)
private def ex:{n:ℕ}->ℕ->cw n->cw n->ℤ
 | 0,0,(a:ℤ),(b:ℤ)=>a*b
 | 0,_+1,_,_=>0
 | _+1,0,a,b=>ex 0 a.1 b.2
 | _+1,d+1,a,b=>ex (d+1) a.1 b.2+ex d a.2 b.1
private def aA:{n:ℕ}->cw n->bA n
 | 0,(c:ℤ)=>((c:ℂ):bA 0)
 | _+1,a=>(aA a.1,aA a.2)
private lemma ja(n:ℕ):aA (bn:cw n)=0:=by
 induction n with
 | zero=>exact(Int.cast_zero:((0:ℤ):ℂ)=0)
 | succ _ ih=>exact c8 ih ih
private lemma iq(n:ℕ):aA (i9:cw n)=1:=by
 induction n with
 | zero=>exact(Int.cast_one:((1:ℤ):ℂ)=1)
 | succ n ih=>exact c8 ih (ja n)
private lemma dC:{n:ℕ}->(a b:cw n)->aA (ej a b)=aA a+aA b
 | 0,(a:ℤ),(b:ℤ)=>(tJ a b:((a+b:ℤ):ℂ)=(a:ℂ)+(b:ℂ))
 | _+1,a,b=>c8 (dC a.1 b.1) (dC a.2 b.2)
private lemma eN:{n:ℕ}->(a:cw n)->aA (j9 a) = -aA a
 | 0,(a:ℤ)=>(Int.cast_neg a:((-a:ℤ):ℂ) = -(a:ℂ))
 | _+1,a=>c8 (eN a.1) (eN a.2)
private lemma ir{n:ℕ}(a b:cw n):aA (iJ a b)=aA a-aA b:=by rw[iJ,dC,eN];rfl
private lemma gZ{n:ℕ}(i:Fin (n+1)) : br i=if _ : i.1=n then ((0:bA n),(1:bA n))
 else (br ⟨i.1,by omega⟩,(0:bA n)):=rfl
private lemma gy(n:ℕ)(i:Fin (n+1))(h:i.1=n) : br i=((0:bA n),(1:bA n)):=by rw[gZ,dif_pos h]
private lemma i3(n:ℕ)(i:Fin (n+1))(h:i.1≠n) : br i=(br ⟨i.1,by omega⟩,(0:bA n)):=by rw[gZ,dif_neg h]
private lemma ek:{n:ℕ}->(i:Fin n)->(a:cw n)->aA (dd i.1 a)=aA a*br i
 | 0,i,_=>nq i
 | n+1,i,a=>by
   by_cases h:i.1=n
   · rw[dd,if_pos h,gy n i h];refine c8 ?_ ?_
     · change aA bn=aA a.1*0;rw[ja,mul_zero]
     · change aA a.1=aA a.1*1+aA a.2*0;rw[mul_one,mul_zero,add_zero]
   · rw[dd,if_neg h,i3 n i h];refine c8 (ek ⟨i.1,by omega⟩ a.1) ?_
     change aA (dd i.1 a.2)=aA a.1*0+aA a.2*br ⟨i.1,by omega⟩
     rw[mul_zero,zero_add,ek ⟨i.1,by omega⟩ a.2]
private lemma f5:{n:ℕ}->(d:ℕ)->(a b:cw n)->cg (aK d (aA a)*aA b)=(ex d a b:ℂ)
 | 0,0,(a:ℤ),(b:ℤ)=>by change (a:ℂ)*(b:ℂ)=((a*b:ℤ):ℂ);push_cast;rfl
 | 0,_+1,(_:ℤ),(b:ℤ)=>by change (0:ℂ)*(b:ℂ)=((0:ℤ):ℂ);simp
 | _+1,0,a,b=>by
   change cg (aK 0 (aA a.1)*aA b.2+0*aA b.1)=_;rw[zero_mul,add_zero];exact f5 0 a.1 b.2
 | _+1,d+1,a,b=>by
   change cg (aK (d+1) (aA a.1)*aA b.2 +aK d (aA a.2)*aA b.1)=_;rw[gv,f5 (d+1) a.1 b.2,f5 d a.2 b.1]
   exact(tJ _ _).symm
private lemma fD:{n:ℕ}->{z:bA n}->bM z=1->z*bK z=1
 | 0,(z:ℂ),hz=>by
   have d:z=1:=hz;subst d;exact kX 1 1 ▸ tU (fun c:ℂ=>(c:bA 0)) (mul_one 1)
 | _+1,z,hz=>by
   have e:z.1*bK z.1=1:=fD hz;refine c8 e ?_
   change z.1 * -(bK z.1*bK z.1*z.2)+z.2*bK z.1=0
   calc z.1 * -(bK z.1*bK z.1*z.2)+z.2*bK z.1
       = -((z.1*bK z.1)*bK z.1*z.2)+z.2*bK z.1:=by ring
     _ = 0:=by rw[e];ring
private lemma ff:{n:ℕ}->{z:bA n}->bM z=0->z^(n+1)=0
 | 0,(z:ℂ),hz=>by
   have e:(z:bA 0)^1=(z:bA 0):=pow_one (z:bA 0);exact e.trans hz
 | n+1,z,hz=>by
   have d:z.1^(n+1)=0:=ff hz
   have c:∀m:ℕ,z^(m+1) =((z.1^(m+1),((m+1:ℕ):bA n)*z.1^m*z.2):bA (n+1)):=by
    intro m;induction m with
    | zero=>
      rw[pow_one,pow_one,pow_zero];refine c8 rfl ?_
      change z.2=((1:ℕ):bA n)*1*z.2;ring
    | succ m ihm=>
      rw[pow_succ,ihm];refine c8 rfl ?_
      change z.1^(m+1)*z.2+((m+1:ℕ):bA n)*z.1^m*z.2*z.1 =((m+1+1:ℕ):bA n)*(z.1^m*z.1)*z.2
      push_cast;ring
   rw[c (n+1),d,pow_succ z.1 (n+1),d,zero_mul,mul_zero,zero_mul];exact rfl
private lemma jC{z:bA 6}(e:bM z=1) : bK z=∑j∈oa 7,(1-z)^j:=by
 have d:(1-z)^7=0:=ff (by rw[fm,gq 6,e,sub_self]);have c:z*∑j∈oa 7,(1-z)^j=1:=by
   have h:=mul_geom_sum (1-z) 7;rw[d,show 1-z-1 = -z by ring]at h
   calc z*∑j∈oa 7,(1-z)^j
       = -(-z*∑j∈oa 7,(1-z)^j):=by ring
     _ = -((0:bA 6)-1):=by rw[h]
     _ = 1:=by ring
 calc bK z=bK z*(z*∑j∈oa 7,(1-z)^j):=by rw[c,mul_one]
   _ = (z*bK z)*∑j∈oa 7,(1-z)^j:=by ring
   _ = ∑j∈oa 7,(1-z)^j:=by rw[fD e,one_mul]
private def el(L:aa →ₗ[ℝ] ℝ):bV 1 where
 toFun v:=(L (v 0):ℂ)
 map_update_add' v idx x y:=by fin_cases idx;simp[map_add]
 map_update_smul' v idx c x:=by fin_cases idx;simp[map_smul,mD]
 map_eq_zero_of_eq' _ i j _ hij:=absurd (Subsingleton.elim i j) hij
private lemma iK(L:aa →ₗ[ℝ] ℝ):a4 (el L) (el L)=0:=by ext v;rw[bX];simp[el];ring
private lemma jD(r:Fin 6) : bO r=a4 (el (ed r)) (el (ee r)):=by ext v;rw[bX];simp[bO,el]
private lemma j0(r:Fin 6):a4 (bO r) (bO r)=0:=by
 rw[jD];set e:=el (ed r);set f:=el (ee r)
 have t:a4 (a4 e f) (a4 e f) =ai (by omega) (a4 (a4 (a4 e f) e) f):=by
  ext v;have :=tU (fun α:bV (1+1+1+1)=>α v) (en (a4 e f) e f);simpa[ai]using this.symm
 have w:a4 (a4 e f) e=0:=by
  have g:a4 f e=(-1:ℂ)•a4 e f:=by simpa[ai]using fT f e
  have c:=en e f e;have y:a4 (a4 e e) f=0:=by rw[iK,ao]
  ext v;have l:a4 e (a4 f e) v = -a4 e (a4 e f) v:=by rw[g,ct];simp
  have d:a4 e (a4 e f)=a4 (a4 e f) e:=by
   ext u;have :=tU (fun α:bV (1+2)=>α u) (fs (p:=2) (q:=1) ⟨1,rfl⟩ (a4 e f) e)
   simpa[ai]using this.symm
  have s:=tU (fun α:bV (1+1+1)=>α v) c;dsimp[ai]at s
  have h:a4 (a4 e f) e v=a4 e (a4 f e) v:=by simpa using s
  rw[l,d]at h;have o:(2:ℂ)*a4 (a4 e f) e v=0:=by
   calc (2:ℂ)*a4 (a4 e f) e v
       = a4 (a4 e f) e v+a4 (a4 e f) e v:=by ring
     _ = -a4 (a4 e f) e v+a4 (a4 e f) e v:=by
         conv_lhs=>arg 1;rw[h]
     _ = 0:=by ring
  exact(mul_eq_zero.mp o).resolve_left (by norm_num)
 rw[t,w,ao];rfl
private def aI(ω:bV 2):aj:=fun k=>if h : k.1=1 then ac (by omega) (aS ω) else 0
private lemma d0(ω₁ ω₂:bV 2) : aI (ω₁+ω₂)=aI ω₁+aI ω₂:=by
 funext k;change aI (ω₁+ω₂) k=aI ω₁ k+aI ω₂ k;dsimp[aI];split_ifs with h
 · ext g v;simp[ac,ai,aS]
 · simp
private lemma dt(ω:bV 2):aI (-ω) = -aI ω:=by
 funext k;change aI (-ω) k = -aI ω k;dsimp[aI];split_ifs with h
 · ext g v;simp[ac,ai,aS]
 · simp
private lemma gG(c:ℂ)(ω:bV 2):aI (c•ω)=c•aI ω:=by
 funext k;change aI (c•ω) k=c•aI ω k;dsimp[aI];split_ifs with h
 · ext g v;simp[ac,ai,aS]
 · simp
private lemma e8(ω:bV 2):1+aI ω=cn ω:=by
 funext k;change (bh k)+(aI ω k)=cn ω k;simp only[bh,aI,cn,bS];by_cases c:k.1=0
 · simp[c]
 · by_cases d:k.1=1
   · simp[d]
   · simp[c,d]
private lemma i5(r:Fin 6) : aI (bO r)*aI (bO r)=0:=by
 funext k;change bg (aI (bO r)) (aI (bO r)) k=0;ext g v;simp only[bg,a0];refine mz fun i _=> ?_
 by_cases h:i.1=1
 · by_cases l:k.1-i.1=1
   · rcases k with⟨kv,o⟩;rcases i with⟨iv,s⟩;dsimp only at h l;have c:kv=2:=by omega
     subst h;subst c;have t:=tU (fun α:bV 4=>α v) (j0 r);simpa[aI,ac,ai,d3,aS]using t
   · have d:aI (bO r) ⟨k.1-i.1,by omega⟩=0:=by simp[aI,l]
     simp[d,ai,am]
 · have e:aI (bO r) ⟨i.1,by omega⟩=0:=by simp[aI,h]
   simp[e,ai,ao]
private def aP:(n:ℕ)->n≤6->bA n →+* aj
 | 0,_=>
   {
    toFun:=fun(c:ℂ)=>algebraMap ℂ aj c
    map_zero':=map_zero _
    map_one':=map_one _
    map_add':=fun(a b:ℂ)=>map_add _ a b
    map_mul':=fun(a b:ℂ)=>map_mul _ a b }
 | n+1,hn=>
   let f:=aP n (by omega);let B:=aI (bO ⟨n,by omega⟩)
   {
    toFun:=fun p=>f p.1+f p.2*B
    map_zero':=by rw[kI];simp
    map_one':=by rw[kU];simp
    map_add':=fun p q=>by rw[kV,f.map_add,f.map_add];ring
    map_mul':=fun p q=>by
     have d:B*B=0:=i5 ⟨n,by omega⟩;rw[kW,f.map_mul,f.map_add,f.map_mul,f.map_mul]
     calc f p.1*f q.1+(f p.1*f q.2+f p.2*f q.1)*B
         = f p.1*f q.1+(f p.1*f q.2+f p.2*f q.1)*B+f p.2*f q.2*(B*B):=by rw[d,mul_zero,add_zero]
       _ = (f p.1+f p.2*B)*(f q.1+f q.2*B):=by ring }
private lemma c9(n:ℕ)(c:n+1≤6)(p:bA (n+1)) : aP (n+1) c p =
 aP n (by omega) p.1+aP n (by omega) p.2*aI (bO ⟨n,by omega⟩):=rfl
private lemma ie(n:ℕ)(d:n≤6)(c:ℂ) : aP n d (b5 c)=algebraMap ℂ aj c:=by
 induction n with
 | zero=>exact rfl
 | succ n ih=>
   rw[c9,kY,ih (by omega),map_zero,zero_mul,add_zero]
private lemma eR(n:ℕ)(e:n≤6)(i:Fin n) : aP n e (br i)=aI (bO ⟨i.1,by omega⟩):=by
 induction n with
 | zero=>exact nq i
 | succ n ih=>
   rw[c9];by_cases h:i.1=n
   · have c:(br i).1=0:=by rw[gy n i h]
     have d:(br i).2=1:=by rw[gy n i h]
     rw[c,d,map_zero,map_one,zero_add,one_mul];congr 2;ext;exact h.symm
   · have c:(br i).1=br ⟨i.1,by omega⟩:=by rw[i3 n i h]
     have d:(br i).2=0:=by rw[i3 n i h]
     rw[c,d,ih (by omega),map_zero,zero_mul,add_zero]
private lemma bN(α:aj)(ω:bV 2)(k:Fin 7) : (α*aI ω) k =if hk : k.1=0 then 0
     else ac (show 2*(k.1-1)+2=2*k.1 by omega) (d3 (α ⟨k.1-1,by omega⟩) (aS ω)):=by
 change bg α (aI ω) k=_;ext g v;simp only[bg,a0];split_ifs with hk
 · refine mz fun i _=> ?_
   have l:k.1-i.1≠1:=by omega
   simp[aI,l,ai,am]
 · have d:(⟨k.1-1,by omega⟩:Fin (k.1+1))∈mI:=mj _;rw[mw ⟨k.1-1,by omega⟩]
   · have c:k=1∨k=2∨k=3∨k=4∨k=5∨k=6:=by
      fin_cases k<;>simp_all
     rcases c with rfl|rfl|rfl|rfl|rfl|rfl<;>rfl
   · intro i _ e;have l:k.1-i.1≠1:=by intro he;apply e;ext;dsimp;omega
     simp[aI,dif_neg l,ai,am]
   · intro h;exact absurd d h
private lemma dW(n:ℕ)(r:n≤6)(d:ℕ)(z:bA n)(k:Fin 7) :
   aP n r (aK d z) k=if k.1=d then aP n r z k else 0:=by
 induction n generalizing d k with
 | zero=>
   let c:ℂ:=z;have l:∀e:k.1≠0,aP 0 r z k=0:=fun e=>by change c•bh k=0;simp[bh,e]
   cases d with
   | zero=>
     rw[kL];split_ifs with hk
     · rfl
     · exact l hk
   | succ d=>
     rw[kM];change aP 0 r 0 k=_;rw[map_zero];split_ifs with hk
     · exact(l (by omega)).symm
     · rfl
 | succ n ih=>
   cases d with
   | zero=>
     rw[c9,c9,kJ]
     change aP n _ (aK 0 z.1) k+(aP n _ 0*_) k =if k.1=0 then aP n _ z.1 k+(aP n _ z.2*_) k else 0
     rw[map_zero,zero_mul,show(0:aj) k=0 from rfl,add_zero,ih (by omega),bN];split_ifs with hk
     · simp
     · rfl
   | succ d=>
     rw[c9,c9,kK]
     change aP n _ (aK (d+1) z.1) k+(aP n _ (aK d z.2)*_) k =
       if k.1=d+1 then aP n _ z.1 k+(aP n _ z.2*_) k else 0
     rw[ih (by omega),bN,bN];by_cases e:k.1=0
     · simp[e]
     · simp only[dif_neg e,ih (by omega)];by_cases o:k.1=d+1
       · simp[o]
       · have h:k.1-1≠d:=by omega
         simp only[if_neg o,if_neg h,zero_add];ext g v;change a4 (0:bV _) _ _=0;rw[ao];rfl
private lemma f6 {z:bA 6} (e:bM z=1) (g:bk (aP 6 le_rfl z)):bk (aP 6 le_rfl (bK z)):=by
 rw[jC e,map_sum];have d:bk (1-aP 6 le_rfl z):=dM.sub g
 have c:∀m:ℕ,bk (∑j∈oa m,(1-aP 6 le_rfl z)^j):=fun m=>by
  induction m with
  | zero=>simpa using dv
  | succ m ihm=>
    rw[Finset.sum_range_succ];exact ihm.add (d.pow m)
 simpa only[map_pow,map_sub,map_one]using c 7
private lemma jE(n:ℕ)(d:n≤6)(z:bA n)(k:Fin 7)(h:n< k.1) : aP n d z k=0:=by
 induction n generalizing k with
 | zero=>
   let c:ℂ:=z;have e:k.1≠0:=by omega
   change c•bh k=0;simp[bh,e]
 | succ n ih=>
   rw[c9];change aP n _ z.1 k+(aP n _ z.2*aI (bO ⟨n,_⟩)) k=0
   rw[ih (by omega) z.1 k (by omega),zero_add,bN,
    dif_neg (by omega:k.1≠0),ih (by omega) z.2 ⟨k.1-1,by omega⟩ (by dsimp;omega)]
   ext g v;change a4 (0:bV _) _ _=0;rw[ao];rfl
private def dl:(n:ℕ)->n≤6->bV (2*n)
 | 0,_=>ba 1
 | n+1,hn=>ai (by omega) (a4 (dl n (by omega)) (bO ⟨n,by omega⟩))
private lemma kr(n:ℕ)(e:n≤6)(z:bA n) : aP n e z ⟨n,by omega⟩=aS (cg z•dl n e):=by
 induction n with
 | zero=>
   let c:ℂ:=z;ext g v;change c•bh 0 g v=c*1;simp[bh,ac,ai,aS,ba]
 | succ n ih=>
   rw[c9];change aP n _ z.1 ⟨n+1,_⟩ +(aP n _ z.2*aI (bO ⟨n,_⟩)) ⟨n+1,_⟩=_
   rw[jE n (by omega) z.1 ⟨n+1,by omega⟩ (by dsimp;omega),zero_add,bN,dif_neg (oh n)]
   have d:aP n (by omega) z.2 ⟨(⟨n+1,by omega⟩:Fin 7).1-1,by omega⟩ =
    aS (cg z.2•dl n (by omega)):=ih (by omega) z.2
   rw[d];ext g v;simp[dl,cg,ac,ai,d3,aS,cB]
private lemma fo:p5 J:=fun c d e=>by
 revert e;fin_cases c<;>fin_cases d<;>exact fun e=>by first | rfl | cases e
private lemma it(n:ℕ)(hn:n≤6) : dl n hn (fun i:Fin (2*n)=>bi ⟨i.1,by omega⟩)=1:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   have o:∀c:ℕ,(hc:c<2*n)->ed ⟨n,by omega⟩ (bi ⟨c,by omega⟩)=0 ∧
      ee ⟨n,by omega⟩ (bi ⟨c,by omega⟩)=0:=fun c hc=>by
    have U:(⟨n,by omega⟩:Fin 6)≠⟨c/2,by omega⟩:=fun e=>by have :=tU ot e;dsimp at this;omega
    have B:J ⟨n,by omega⟩≠J ⟨c/2,by omega⟩:=fun e=>U (fo e)
    have D:((J ⟨n,by omega⟩).1,(J ⟨n,by omega⟩).2) ≠((J ⟨c/2,by omega⟩).2,(J ⟨c/2,by omega⟩).1):=by
      intro e;have N:∀r:Fin 6,(J r).2<(J r).1:=fun r=>by fin_cases r<;>simp[J]
      have l1:=N ⟨n,by omega⟩;have l2:=N ⟨c/2,by omega⟩
      have e1:(J ⟨n,by omega⟩).1=(J ⟨c/2,by omega⟩).2:=tU rv e
      have e2:(J ⟨n,by omega⟩).2=(J ⟨c/2,by omega⟩).1:=tU sP e;rw[e1,e2]at l1;exact lt_asymm l1 l2
    have S:¬((J ⟨c/2,by omega⟩).1=(J ⟨n,by omega⟩).1 ∧(J ⟨c/2,by omega⟩).2=(J ⟨n,by omega⟩).2):=
      fun⟨a,b⟩=>B (nQ a.symm b.symm)
    have h2:¬((J ⟨c/2,by omega⟩).2=(J ⟨n,by omega⟩).1 ∧(J ⟨c/2,by omega⟩).1=(J ⟨n,by omega⟩).2):=
      fun⟨a,b⟩=>D (nQ a.symm b.symm)
    have V:∀ξ:aa,ed ⟨n,by omega⟩ ξ =(ξ.1 (J ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).2).re:=fun _=>rfl
    have W:∀ξ:aa,ee ⟨n,by omega⟩ ξ =(ξ.1 (J ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).2).im:=fun _=>rfl
    rw[V,W];dsimp only[bi]
    split_ifs<;>dsimp only[af,aN]<;>
      simp only[mC,mJ,mF,if_neg S,if_neg h2,
        sub_zero,add_zero,Complex.zero_re,Complex.zero_im,and_self]
   let v:Fin (2*n+2)->aa:=fun i=>bi ⟨i.1,by omega⟩
   change (((2*n).factorial*rm 2:ℕ):ℂ)⁻¹ *∑ l:ma (Fin (2*n+2)),
      a9 l*dl n (by omega) (fun i=>v (l (m8 2 i))) *bO ⟨n,by omega⟩ (fun j=>v (l (m9 (2*n) j)))=1
   let s:ma (Fin (2*n)) × ma (Fin 2) ↪ ma (Fin (2*n+2)):=⟨fun p=>aV p.1 p.2,fun p q h=>by
      refine nQ (pw fun i=> ?_) (pw fun j=> ?_)
      · have :=qb h (m8 2 i);rw[az,az]at this
        exact nm (show(p.1 i).1=(q.1 i).1 from by simpa only[nW]using tU ot this)
      · have :=qb h (m9 (2*n) j);rw[aW,aW]at this;exact t2 _ _ this⟩
   have H:∑ l:ma (Fin (2*n+2)),a9 l*dl n (by omega) (fun i=>v (l (m8 2 i))) *
          bO ⟨n,by omega⟩ (fun j=>v (l (m9 (2*n) j))) =
      ∑ p:ma (Fin (2*n)) × ma (Fin 2),a9 (s p)*dl n (by omega) (fun i=>v (s p (m8 2 i))) *
          bO ⟨n,by omega⟩ (fun j=>v (s p (m9 (2*n) j))):=by
    let term:ma (Fin (2*n+2))->ℂ:=fun l=>a9 l*dl n (by omega) (fun i=>v (l (m8 2 i))) *
        bO ⟨n,by omega⟩ (fun j=>v (l (m9 (2*n) j)))
    change ∑ l,term l=∑ p,term (s p);rw[<-Finset.sum_map mI s term]
    refine(rq (rk _) fun l _ K=> ?_).symm
    by_cases Y:(l (m9 (2*n) 0)).1<2*n∨(l (m9 (2*n) 1)).1<2*n
    · have hz:bO ⟨n,by omega⟩ (fun j=>v (l (m9 (2*n) j)))=0:=by
        rcases Y with h0 | S
        · simp[bO,v,(o _ h0).1,(o _ h0).2]
        · simp[bO,v,(o _ S).1,(o _ S).2]
      dsimp only[term];rw[hz,mul_zero]
    · exfalso;apply K;have c3:2*n≤(l (m9 (2*n) 0)).1:=by omega
      have cf:2*n≤(l (m9 (2*n) 1)).1:=by omega
      have E:l (m9 (2*n) 0)≠l (m9 (2*n) 1):=l.injective.ne (by intro e;have :=tU ot e;simp at this)
      have t:∀i:Fin (2*n),(l (m8 2 i)).1<2*n:=fun i=>by
        by_contra d1;have L:(l (m8 2 i)).1=(l (m9 (2*n) 0)).1 ∨(l (m8 2 i)).1=(l (m9 (2*n) 1)).1:=by
          have :=(l (m8 2 i)).2;have :=(l (m9 (2*n) 0)).2;have :=(l (m9 (2*n) 1)).2
          have:(l (m9 (2*n) 0)).1≠(l (m9 (2*n) 1)).1:=fun e=>E (nm e)
          omega
        rcases L with e | e
        · have :=tU ot (l.injective (nm e));dsimp at this;omega
        · have :=tU ot (l.injective (nm e));dsimp at this;omega
      let Q:Fin (2*n)->Fin (2*n):=fun i=>⟨(l (m8 2 i)).1,t i⟩;have Z:p5 Q:=fun w y e=>by
        have hv:(Q w).1=(Q y).1:=tU ot e;have he:l (m8 2 w)=l (m8 2 y):=nm hv
        have h2:=tU ot (l.injective he);exact nm (by simpa only[nW]using h2)
      let d:ma (Fin (2*n)):=tb Q ((qO Q).mpr ⟨Z,rfl⟩)
      let T:Fin 2->Fin 2:=fun j=>⟨(l (m9 (2*n) j)).1-2*n,by fin_cases j<;>dsimp<;>omega⟩
      have a1:p5 T:=fun z A e=>by
        have hv:=tU ot e;have d2:2*n≤(l (m9 (2*n) z)).1:=by fin_cases z<;>assumption
        have df:2*n≤(l (m9 (2*n) A)).1:=by fin_cases A<;>assumption
        exact t2 _ _ (l.injective (nm (by dsimp[T]at hv;omega)))
      let g:ma (Fin 2):=tb T ((qO T).mpr ⟨a1,rfl⟩)
      refine Finset.mem_map.mpr ⟨(d,g),mj _,pw fun x=> ?_⟩
      rcases finSumFinEquiv.surjective x with⟨i | j,rfl⟩
      · change aV d g (m8 2 i)=l (m8 2 i);rw[az];ext;rfl
      · change aV d g (m9 (2*n) j)=l (m9 (2*n) j);rw[aW];ext
        have hj:2*n≤(l (m9 (2*n) j)).1:=by fin_cases j<;>assumption
        change 2*n+((l (m9 (2*n) j)).1-2*n)=_;omega
   have a2:bO ⟨n,by omega⟩ (fun j:Fin 2=>v (m9 (2*n) j))=1:=by
    have a3:v (m9 (2*n) 0)=af ⟨n,by omega⟩:=by
      have ab:(2*n+0) % 2=0:=by omega
      change (if (2*n+0) % 2=0 then af ⟨(2*n+0)/2,by omega⟩ else aN ⟨(2*n+0)/2,by omega⟩)=_
      rw[if_pos ab];congr 1;ext;change (2*n+0)/2=n;omega
    have ar:v (m9 (2*n) 1)=aN ⟨n,by omega⟩:=by
      have hm:(2*n+1) % 2≠0:=by omega
      change (if (2*n+1) % 2=0 then af ⟨(2*n+1)/2,by omega⟩ else aN ⟨(2*n+1)/2,by omega⟩)=_
      rw[if_neg hm];congr 1;ext;change (2*n+1)/2=n;omega
    have P:¬((J ⟨n,by omega⟩).2=(J ⟨n,by omega⟩).1 ∧(J ⟨n,by omega⟩).1=(J ⟨n,by omega⟩).2):=
      fun h=>cv ⟨n,by omega⟩ h.2
    change ((ed ⟨n,by omega⟩ (v (m9 (2*n) 0)) *ee ⟨n,by omega⟩ (v (m9 (2*n) 1)) -
      ed ⟨n,by omega⟩ (v (m9 (2*n) 1)) *ee ⟨n,by omega⟩ (v (m9 (2*n) 0)):ℝ):ℂ)=1
    rw[a3,ar]
    change ((((af ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).2).re *
        ((aN ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).2).im -
      ((aN ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).2).re *
        ((af ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).1 (J ⟨n,by omega⟩).2).im:ℝ) :
      ℂ)=1
    dsimp only[af,aN,mC,mJ,mF]
    rw[if_pos ⟨rfl,rfl⟩,if_neg P,if_pos ⟨rfl,rfl⟩,if_neg P,
      sub_zero,add_zero,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,sub_zero,rf]
   have G:∀p:ma (Fin (2*n)) × ma (Fin 2),a9 (s p)*dl n (by omega) (fun i=>v (s p (m8 2 i))) *
        bO ⟨n,by omega⟩ (fun j=>v (s p (m9 (2*n) j)))=1:=fun⟨d,g⟩=>by
    change a9 (aV d g) *dl n (by omega) (fun i=>v (aV d g (m8 2 i))) *
        bO ⟨n,by omega⟩ (fun j=>v (aV d g (m9 (2*n) j)))=1
    rw[bo];simp_rw[az,aW]
    have au:dl n (by omega) (fun i=>v (m8 2 (d i))) =a9 d*dl n (by omega) (fun i=>v (m8 2 i)):=by
      simpa only[a9,oY,zsmul_eq_mul,mT]using (dl n (by omega)).map_perm (fun i=>v (m8 2 i)) d
    have be:bO ⟨n,by omega⟩ (fun j=>v (m9 (2*n) (g j))) =
        a9 g*bO ⟨n,by omega⟩ (fun j=>v (m9 (2*n) j)):=by
      simpa only[a9,oY,zsmul_eq_mul,mT]using (bO ⟨n,by omega⟩).map_perm (fun j=>v (m9 (2*n) j)) g
    have bu:dl n (by omega) (fun i=>v (m8 2 i))=1:=ih (by omega);rw[au,be,bu,a2]
    calc a9 d*a9 g*(a9 d*1)*(a9 g*1)
        = (a9 d*a9 d)*(a9 g*a9 g):=by ring
      _ = 1:=by rw[dq,dq,one_mul]
   rw[H,u3 fun p _=>G p,nF,np,Fintype.card_prod,nx,nx,nb,nb,nsmul_eq_mul,mul_one,inv_mul_cancel₀]
   exact mR.mpr (Nat.mul_ne_zero (mP _) (by norm_num))
private lemma eO(z:bA 6) : b9 (aP 6 le_rfl z 6) bi=cg z:=by
 have c:aP 6 le_rfl z 6=aS (cg z•dl 6 le_rfl):=kr 6 le_rfl z;rw[c,fi,mf,it 6 le_rfl,tW,mul_one]
private def eX:Fin 4->bA 6
 | 0=> -(br 0+br 1+br 2)
 | 1=>br 0-br 3-br 4
 | 2=>br 1+br 3-br 5
 | 3=>br 2+br 4+br 5
private lemma gd(a:Fin 4):aP 6 le_rfl (eX a)=aI (bQ a):=by
 rcases fx with⟨c,d,e,g⟩;fin_cases a
 · simp only[eX,sL,oM,map_neg,map_add,eR,c,dt,d0]
 · simp only[eX,Fin.mk_one,oM,sub_eq_add_neg,map_add,map_neg,eR,d,d0,dt]
 · simp only[eX,tv,oM,sub_eq_add_neg,map_add,map_neg,eR,e,d0,dt]
 · simp only[eX,tv,oM,map_add,eR,g,d0]
private lemma iL{ω:bV 2}(c:aU ω)(d:dx ω=0) : bk (aI ω):=fun k=>by
 simp only[aI];split_ifs with hk
 · refine⟨(cz ω).cast _,(i8 c).cast _,?_⟩
   rw[cu,cC,d];rfl
 · exact dv k
private lemma ci(a:Fin 4):bk (aP 6 le_rfl (eX a)):=by rw[gd];exact iL (iS a) (kG a)
private lemma j1(p q:Fin 4) : aP 6 le_rfl (1+(eX p-eX q))=cn (bQ p-bQ q):=by
 rw[map_add,map_one,map_sub,gd,gd,sub_eq_add_neg (aI _), <-dt,<-d0,<-sub_eq_add_neg,e8]
private lemma jF {p d q r:ℕ} (e:p=d) (h:d+q=r) (α:b7 p) (c:b7 q) (g:U4) (v:Fin r->aa) :
  ac h (d3 (-ac e α) c) g v = -d3 α c g (fun m=>v ⟨m.1,by omega⟩):=by
 subst e;subst h;change a4 (-α g) (c g) v = -a4 (α g) (c g) v
 rw[show -α g=(-1:ℂ)•α g by simp,cB];simp
private lemma dG {α:aj} {z w:bA 6} (d:Fin 7) (hd:1≤d.1) (N:b1 α (aP 6 le_rfl z)) (P:α d=0)
  (hw:bk (aP 6 le_rfl w)) :
  cg (aK d.1 z*w)=0:=by
 have Z:d.1≠0:=by omega
 have l:=N.2.2 d;rw[dif_neg Z,P,zero_sub]at l;rcases l with⟨A,D,Q,K⟩;let r:=aK d.1 z
 let H:=aK (6-d.1) w;have s:cg (r*w)=cg (r*H):=by
  have h1:aP 6 le_rfl (r*w) 6=aP 6 le_rfl (r*H) 6:=by
    rw[map_mul,map_mul]
    change bg (aP 6 le_rfl r) (aP 6 le_rfl w) 6 =bg (aP 6 le_rfl r) (aP 6 le_rfl H) 6
    ext g v;simp only[bg,a0];refine u3 fun i _=> ?_
    by_cases L:i.1=d.1
    · have E:=dW 6 le_rfl (6-d.1) w ⟨(6:Fin 7).1-i.1,by omega⟩
      rw[if_pos (by change 6-i.1=6-d.1;omega)]at E
      dsimp only[H];rw[E]
    · have G:=dW 6 le_rfl d.1 z ⟨i.1,by omega⟩
      rw[if_neg (show(⟨i.1,by omega⟩:Fin 7).1≠d.1 from L)]at G;dsimp only[r];rw[G];simp[ai,ao]
  rw[<-eO,<-eO,h1]
 rw[s,<-eO]
 have a1:aP 6 le_rfl (r*H) 6 =
    ac (show 2*d.1+2*(6-d.1)=12 by omega) (d3 (aP 6 le_rfl z d)
      (aP 6 le_rfl w ⟨6-d.1,by omega⟩)):=by
  rw[map_mul];change bg (aP 6 le_rfl r) (aP 6 le_rfl H) 6=_;ext g v;simp only[bg,a0]
  rw[mw ⟨d.1,by omega⟩]
  · have V:=dW 6 le_rfl d.1 z ⟨d.1,by omega⟩
    rw[if_pos (show(⟨d.1,by omega⟩:Fin 7).1=d.1 from rfl)]at V
    have W:=dW 6 le_rfl (6-d.1) w ⟨(6:Fin 7).1-d.1,by omega⟩
    have a2:(⟨(6:Fin 7).1-d.1,by omega⟩:Fin 7).1=6-d.1:=rfl;rw[if_pos a2]at W
    dsimp only[r,H];rw[V,W];rfl
  · intro i _ a3;have L:(⟨i.1,by omega⟩:Fin 7).1≠d.1:=fun e=>a3 (nm e)
    have Y:=dW 6 le_rfl d.1 z ⟨i.1,by omega⟩;rw[if_neg L]at Y;dsimp only[r];rw[Y];simp[ai,ao]
  · intro h;exact absurd (mj _) h
 set y:b7 (2*(6-d.1)):=aP 6 le_rfl w ⟨6-d.1,by omega⟩;have B:av y∧aL y∧bc y=0:=hw ⟨6-d.1,by omega⟩
 have ab:aP 6 le_rfl z d = -ac (by omega) (bc A):=by rw[<-K,neg_neg]
 let o:b7 11:=ac (by omega) (d3 A y);have c:aq o:=(D.m4 B.1.lv).cast _
 have S:aL o:=(Q.m4 B.2.1).cast _;have ar:aP 6 le_rfl (r*H) 6 = -bc o:=by
  rw[a1,ab];ext g v
  have t:=tU (fun η:b7 (2*d.1-1+2*(6-d.1)+1)=>η g (fun m=>v ⟨m.1,by omega⟩)) (gi D B.1.lv)
  have T:bc y=0:=B.2.2;rw[T]at t
  have au:d3 A (0:b7 (2*(6-d.1)+1)) g=0:=by ext u;exact tU (fun α=>α u) (am (A g))
  simp only[nv,mU,ms,mf,au]at t
  change bc (d3 A y) g (fun m=>v ⟨m.1,by omega⟩) =d3 (bc A) y g (fun m=>v ⟨m.1,by omega⟩) +
      ((-1:ℂ)^(2*d.1-1))*0 at t
  rw[mul_zero,add_zero]at t
  have hL:ac (show 2*d.1+2*(6-d.1)=12 by omega) (d3 (-ac (by omega) (bc A)) y) g v =
      -d3 (bc A) y g (fun m=>v ⟨m.1,by omega⟩):=
    jF _ _ (bc A) y g v
  have hR:(-bc o) g v = -bc (d3 A y) g (fun m=>v ⟨m.1,by omega⟩):=by simp only[o,cu,rG,nY];rfl
  rw[hL,hR,t]
 rw[ar];have U:b9 (-bc o) = -b9 (bc o):=by
  have h:=kw (ω₁:=0) (ω₂:=bc o) (fun _=>tS) (by
      intro u
      have heq:(fun g=>bc o g u)=fun g=>ez o c g u+dx (o g) u:=
       funext fun g=>by rw[cR c];rfl
      rw[heq]
      exact(continuous_const.mul (u2 _ fun _ _=>continuous_const.mul (c.ls _ _))).add
       (continuous_const.mul (u2 _ fun _ _=>continuous_const.mul (c.cont _))))
  have h0:b9 (0:b7 12)=0:=fi 0;have be:(0:b7 12)-bc o = -bc o:=zero_sub _
  rw[be,h0,zero_sub]at h;exact h
 rw[U,nY,gR c S,neg_zero]
private def cM:bA 6:=(1+(eX 1-eX 0))*(1+(eX 2-eX 0))*(1+(eX 3-eX 0)) *
 (1+(eX 3-eX 1))*(1+(eX 3-eX 2))
private def cN:bA 6:=(1+(eX 1-eX 0))*(1+(eX 2-eX 0))*(1+(eX 3-eX 0)) *
 (1+(eX 2-eX 1))*(1+(eX 3-eX 1))
private def kC(c:Fin 4)(a:cw 6):cw 6:=if c=0 then j9 (ej (ej (dd 0 a) (dd 1 a)) (dd 2 a))
 else if c=1 then iJ (iJ (dd 0 a) (dd 3 a)) (dd 4 a)
 else if c=2 then iJ (ej (dd 1 a) (dd 3 a)) (dd 5 a)
 else ej (ej (dd 2 a) (dd 4 a)) (dd 5 a)
private lemma kZ(a:cw 6) : aA (dd 0 a)=aA a*br 0∧aA (dd 1 a)=aA a*br 1 ∧
  aA (dd 2 a)=aA a*br 2∧aA (dd 3 a)=aA a*br 3 ∧
  aA (dd 4 a)=aA a*br 4∧aA (dd 5 a)=aA a*br 5:=
 ⟨ek 0 a,ek 1 a,ek 2 a,ek 3 a,ek 4 a,ek 5 a⟩
private lemma gf(c:Fin 4)(a:cw 6):aA (kC c a)=aA a*eX c:=by
 rcases kZ a with⟨g0,g1,g2,g3,g4,g5⟩;fin_cases c
 · change aA (j9 (ej (ej (dd 0 a) (dd 1 a)) (dd 2 a)))=aA a*eX 0;simp only[eX,eN,dC,g0,g1,g2];ring
 · change aA (iJ (iJ (dd 0 a) (dd 3 a)) (dd 4 a))=aA a*eX 1;simp only[eX,ir,g0,g3,g4];ring
 · change aA (iJ (ej (dd 1 a) (dd 3 a)) (dd 5 a))=aA a*eX 2;simp only[eX,ir,dC,g1,g3,g5];ring
 · change aA (ej (ej (dd 2 a) (dd 4 a)) (dd 5 a))=aA a*eX 3;simp only[eX,dC,g2,g4,g5];ring
private def lb(p q:Fin 4)(a:cw 6):cw 6:=ej a (iJ (kC p a) (kC q a))
private lemma iu{p q:Fin 4}{a:cw 6}(b:cw 6)(h:lb p q a=b) : aA a*(1+(eX p-eX q))=aA b:=by
 rw[<-h,lb,dC,ir,gf,gf];ring
private def iM(a:cw 6):cw 6:=ej (ej (dd 0 a) (dd 1 a)) (dd 2 a)
private def jX(a:cw 6):cw 6:=ej (ej (dd 1 a) (dd 2 a)) (ej (dd 3 a) (dd 4 a))
private lemma e9(a:cw 6):aA (iM a)=(-eX 0)*aA a:=by
 rcases kZ a with⟨g0,g1,g2,_,_,_⟩;simp only[iM,eX,dC,g0,g1,g2];ring
private lemma gz(a:cw 6):aA (jX a)=(-eX 0-eX 1)*aA a:=by
 rcases kZ a with⟨_,g1,g2,g3,g4,_⟩;simp only[jX,eX,dC,g1,g2,g3,g4];ring
private def iN(f:cw 6->cw 6):ℕ->cw 6->cw 6
 | 0,a=>a
 | m+1,a=>iN f m (f a)
private lemma du{f:cw 6->cw 6}{w:bA 6}(c:∀a,aA (f a)=w*aA a) :
   ∀(m:ℕ) (a:cw 6),aA (iN f m a)=w^m*aA a
 | 0,a=>by rw[iN,pow_zero,one_mul]
 | m+1,a=>by rw[iN,du c m,c,pow_succ];ring
private lemma ks{t:bA 6}{k:cw 6}(c:bM t=1)(d:aA k*t=1) : bK t=aA k:=by
 calc bK t=bK t*(aA k*t):=by rw[d,mul_one]
   _ = (t*bK t)*aA k:=by ring
   _ = aA k:=by rw[fD c,one_mul]
private def jY:cw 6:=((((((1,-3),(-3,14)),((-6,22),(22,-120))),(((0,-2),(2,0)),((0,16),(-16,0)))),
  ((((-3,6),(8,-28)),((22,-56),(-72,304))),(((2,0),(-16,48)),((-16,0),(148,-500))))),
 (((((-3,8),(6,-28)),((22,-72),(-56,304))),(((-2,16),(0,-48)),((16,-148),(0,500)))),
  ((((14,-28),(-28,116)),((-120,304),(304,-1480))),(((0,-48),(48,0)),((0,500),(-500,0))))))
private def gH:cw 6:=((((((1,-2),(-5,14)),((-5,14),(30,-112))),
   (((-3,2),(18,-24)),((16,-20),(-112,236)))),
  ((((-3,2),(16,-20)),((18,-24),(-112,236))),(((14,0),(-88,52)),((-88,52),(628,-888))))),
 ((((bn,(-2,4)),((2,-4),bn)),(((-2,4),(24,-48)),((4,-36),(-108,460)))),
  ((((2,-4),(-4,36)),((-24,48),(108,-460))),((bn,(-60,-52)),((60,52),bn)))))
private lemma fZ:bM cM=1:=by simp[cM,eX,gu,gr,fm,gs,gq,gF]
private lemma g6:bM cN=1:=by simp[cN,eX,gu,gr,fm,gs,gq,gF]
private def lc:cw 6:=((((((1,-4),(-4,21)),((-4,21),(21,-136))),(((0,-1),i9),((0,6),(-6,0)))),
  ((((0,-1),(0,6)),(i9,(-6,0))),(((1,-8),(-6,56)),((-6,56),(44,-464))))),
 ((((bn,(-1,6)),((1,-6),bn)),(((-1,6),(8,-56)),((6,-44),(-56,464)))),
  ((((1,-6),(-6,44)),((-8,56),(56,-464))),bn)))
private lemma kt : aA lc*(1+(eX 3-eX 0))*(1+(eX 2-eX 0))*(1+(eX 1-eX 0))=1:=by
 let c:cw 6:=((((((1,-3),(-3,13)),((-2,9),(9,-52))),(((0,-1),i9),((0,4),(-4,0)))),
   ((((1,-5),(-4,26)),((-3,20),(16,-130))),(((1,-8),(-4,42)),((-4,40),(20,-252))))),
  (((((1,-4),(-5,26)),((-3,16),(20,-130))),(((-1,4),(8,-42)),((4,-20),(-40,252)))),
   ((((1,-6),(-6,44)),((-4,30),(30,-264))),(((0,-2),(2,0)),((0,12),(-12,0))))))
 let d:cw 6:=((((((1,-2),(-1,4)),((-1,4),(2,-12))),(((1,-4),(-2,12)),((-2,12),(6,-48)))),
   ((((1,-4),(-2,12)),((-2,12),(6,-48))),(((2,-12),(-6,48)),((-6,48),(24,-240))))),bn)
 rw[iu c rfl,iu d rfl,iu i9 rfl,iq]
private lemma l0:bK cM=aA jY:=by
 refine ks fZ ?_
 let c:cw 6:=((((((1,-3),(-4,17)),((-5,19),(25,-128))),(((-1,1),(5,-12)),((6,-8),(-36,104)))),
      ((((-2,3),(8,-20)),((13,-28),(-64,212))),(((5,-8),(-24,76)),((-36,72),(204,-756))))),
     (((((-1,2),(3,-8)),((7,-20),(-28,108))),(((1,4),(0,-36)),((-8,-28),(8,296)))),
      ((((5,-8),(-20,60)),((-40,92),(196,-756))),(((-12,-4),(44,-20)),((104,0),(-460,480))))))
 calc aA jY*cM
      = aA jY*(1+(eX 3-eX 2))*(1+(eX 3-eX 1)) *(1+(eX 3-eX 0))*(1+(eX 2-eX 0))*(1+(eX 1-eX 0)):=by
        dsimp only[cM];ring
   _ = 1:=by rw[iu c rfl,iu lc rfl,kt]
private lemma l3:bK cN=aA gH:=by
 refine ks g6 ?_
 let c:cw 6:=((((((1,-3),(-5,19)),((-4,17),(25,-128))),(((-2,3),(13,-28)),((8,-20),(-64,212)))),
      ((((-1,1),(6,-8)),((5,-12),(-36,104))),(((5,-8),(-36,72)),((-24,76),(204,-756))))),
     (((((1,-2),(-7,20)),((-3,8),(28,-108))),(((-5,8),(40,-92)),((20,-60),(-196,756)))),
      ((((-1,-4),(8,28)),((0,36),(-8,-296))),(((12,4),(-104,0)),((-44,20),(460,-480))))))
 calc aA gH*cN
      = aA gH*(1+(eX 3-eX 1))*(1+(eX 2-eX 1)) *(1+(eX 3-eX 0))*(1+(eX 2-eX 0))*(1+(eX 1-eX 0)):=by
        dsimp only[cN];ring
   _ = 1:=by rw[iu c rfl,iu lc rfl,kt]
private lemma bW(n:ℕ)(i:Fin n):aK 1 (br i)=br i:=by
 induction n with
 | zero=>exact nq i
 | succ n ih=>
   by_cases h:i.1=n
   · rw[gy n i h];refine c8 (fO n 1) ?_
     change aK 0 (1:bA n)=1
     clear ih h i;induction n with
     | zero=>exact rfl
     | succ _ ihn=>exact c8 ihn rfl
   · rw[i3 n i h];exact c8 (ih ⟨i.1,by omega⟩) (fO n 0)
private lemma jZ(a:Fin 4):aK 1 (eX a)=eX a:=by
 have d:∀x:bA 6,aK 1 x=x->aK 1 (-x) = -x:=fun x e=>by
   have :=bL 1 x (-x);rw[add_neg_cancel,fO,e]at this;exact eq_neg_of_add_eq_zero_right this.symm
 have c:∀x y:bA 6,aK 1 x=x->aK 1 y=y->aK 1 (x-y)=x-y:=
   fun x y e g=>by rw[sub_eq_add_neg,bL,e,d y g,<-sub_eq_add_neg]
 fin_cases a<;>simp only[eX]
 · exact d _ ((bL 1 _ _).trans (congr_arg₂ _ ((bL 1 _ _).trans
    (congr_arg₂ _ (bW 6 0) (bW 6 1))) (bW 6 2)))
 · exact c _ _ (c _ _ (bW 6 0) (bW 6 3)) (bW 6 4)
 · exact c _ _ ((bL 1 _ _).trans (congr_arg₂ _ (bW 6 1) (bW 6 3))) (bW 6 5)
 · exact(bL 1 _ _).trans (congr_arg₂ _ ((bL 1 _ _).trans (congr_arg₂ _ (bW 6 2) (bW 6 4))) (bW 6 5))
private lemma gI {e g:bA 6} (r:aK 1 e=e) (s:aK 1 g=g) (m:ℕ) (c:ℂ) (i j d:ℕ) (y W:bA 6) :
   cg (aK d ((m:bA 6)*(b5 c*(e^i*(g^j*y))))*W) =if i+j≤d then (m:ℂ)*c*cg (aK (d-i-j) y*(e^i*g^j*W))
     else 0:=by
 have t:(m:bA 6)=b5 (m:ℂ):=by
   induction m with
   | zero=>rw[rn,rn,kq]
   | succ m ih=>rw[tE,ih,tE,kB,gw]
 rw[t,<-mul_assoc,<-gx,cH,mul_assoc,gY,fb r];by_cases l:i≤d
 · rw[if_pos l,fb s];by_cases o:j≤d-i
   · have h:i+j≤d:=by omega
     rw[if_pos o,if_pos h];congr 2;ring
   · have h:¬(i+j≤d):=by omega
     rw[if_neg o,if_neg h,mul_zero,zero_mul,fN,mul_zero]
 · have h:¬(i+j≤d):=by omega
   rw[if_neg l,if_neg h,zero_mul,fN,mul_zero]
private lemma e5 {c e:bA 6} (g:aK 1 c=c) (h:aK 1 e=e) (u v:ℂ):∀(r d:ℕ),d< r->∀q:bA 6,
    aK d ((b5 u*c+b5 v*e)^r*q)=0
 | 0,_,hd,_=>absurd hd (Nat.not_lt_zero _)
 | r+1,0,_,q=>by
   rw[pow_succ',add_mul,add_mul,bL,mul_assoc,mul_assoc,cH,dr g,mul_zero,
    mul_assoc,mul_assoc,cH,dr h,mul_zero,add_zero]
 | r+1,d+1,hd,q=>by
   rw[pow_succ',add_mul,add_mul,bL,mul_assoc,mul_assoc,cH,ds g,
    e5 g h u v r d (by omega),mul_zero,mul_zero,
    mul_assoc,mul_assoc,cH,ds h,
    e5 g h u v r d (by omega),mul_zero,mul_zero,add_zero]
private lemma iw(x:ℂ):∀n:ℕ,(b5 x:bA 6)^n=b5 (x^n)
 | 0=>by simp[gw]
 | n+1=>by rw[pow_succ,iw x n,<-gx,<-pow_succ]
private lemma eS(c:Fin 4):aK 1 (-eX c) = -eX c:=by
 have :=bL 1 (eX c) (-eX c);rw[add_neg_cancel,fO,jZ c]at this
 exact eq_neg_of_add_eq_zero_right this.symm
private lemma jG(a b:ℂ) :
  let H:=b5 a*(-eX 0)+b5 b*eX 3;let W:=(-eX 0)^3*(-eX 1)
  cg (aK 2 ((1+H)^7*bK cM)*W) =12*(21*b^2-21*b+6):=by
 dsimp only;let r:cw 6:=(((bn,(bn,(bn,(0,6)))),((bn,(bn,(0,6))),bn)),bn)
 have s:j9 (kC 1 (iN iM 3 i9))=r:=rfl;have t:(-eX 0)^3*(-eX 1)=aA r:=by rw[<-s,eN,gf,du e9,iq];ring
 have g:aK 1 (-eX 0) = -eX 0:=eS 0;have h:aK 1 (eX 3)=eX 3:=jZ 3
 have l:∀x,aA (kC 3 x)=eX 3*aA x:=fun x=>by rw[gf,mul_comm]
 have e:∀(m i j d:ℕ) (c:ℂ) (v:ℤ),i+j+d=2->ex d jY (iN iM i (iN (kC 3) j r))=v->
   cg (aK 2 ((m:bA 6)*(b5 c *((-eX 0)^i*(eX 3^j*aA jY))))*aA r) =
     (m:ℂ)*c*(v:ℂ):=fun m i j d c v z w=>by
  rw[gI g h,if_pos (by omega),show 2-i-j=d by omega,mul_assoc ((-eX 0)^i),<-du l,<-du e9,f5,w]
 rw[t,l0];generalize (-eX 0)=w1 at g e ⊢;generalize eX 3=w2 at h e ⊢;generalize aA r=W at e ⊢
 generalize aA jY=K at e ⊢;let S:=b5 a*w1+b5 b*w2
 have y:(1+S)^7=1+7*S+21*S^2 +S^3*(35+35*S+21*S^2+7*S^3+S^4):=by ring
 have o:(1+S)^7*K =(((1:ℕ):bA 6)*(b5 1*(w1^0*(w2^0*K))) +((7:ℕ):bA 6)*(b5 b*(w1^0*(w2^1*K))) +
    ((21:ℕ):bA 6)*(b5 (b^2)*(w1^0*(w2^2*K))) +
    ((7:ℕ):bA 6)*(b5 a*(w1^1*(w2^0*K))) +
    ((42:ℕ):bA 6)*(b5 (a*b)*(w1^1*(w2^1*K))) +
    ((21:ℕ):bA 6)*(b5 (a^2)*(w1^2*(w2^0*K)))) +
   S^3*((35+35*S+21*S^2+7*S^3+S^4)*K):=by
  rw[y,add_mul,mul_assoc];refine congr_arg₂ (· + ·) ?_ rfl
  simp only[S,gw,gx,<-iw];push_cast;ring
 rw[o];simp only[bL,add_mul,gv]
 rw[e5 g h a b 3 2 (by omega),zero_mul,fN,
  e 1 0 0 2 1 72 rfl rfl,e 7 0 1 1 b (-36) rfl rfl,e 21 0 2 0 (b^2) 12 rfl rfl,
  e 7 1 0 1 a 0 rfl rfl,e 42 1 1 0 (a*b) 0 rfl rfl,e 21 2 0 0 (a^2) 0 rfl rfl]
 push_cast;ring
private lemma jH(a b:ℂ) :
  let H:=b5 a*(-eX 0)+b5 b*(-eX 0-eX 1);let W:=(-eX 0)*(-eX 2);let u:=a-1;let v:=b-1
  cg (aK 4 ((1+H)^9*bK cN)*W) =12*(136+360*u+216*u^2+792*v+1656*u*v+756*u^2*v +
      1620*v^2+2520*u*v^2+756*u^2*v^2 +
      1176*v^3+1008*u*v^3+252*v^4):=by
 dsimp only
 let l:cw 6:=(((((bn,(0,-1)),(bn,(-1,0))),(((0,-1),(-1,0)),((-1,0),bn))),bn),
   (((((0,1),i9),i9),bn),bn))
 let r:cw 6:=(((bn,(bn,(bn,(0,-4)))),
    ((bn,(bn,(0,-2))),((bn,(0,-4)),((0,-2),(-6,0))))),
   (((bn,(bn,(0,2))),((bn,(0,2)),((0,2),(4,0)))),
    (((bn,(0,2)),((0,2),(4,0))),(((0,2),(2,0)),((2,0),bn)))))
 let s:cw 6:=((((bn,(bn,(0,-2))),((bn,(0,-2)),((0,-2),(-2,0)))),bn),
   ((((bn,(0,2)),((0,2),(2,0))),bn),bn))
 have D:j9 (kC 2 (iM i9))=l:=rfl;have E:(-eX 0)*(-eX 2)=aA l:=by rw[<-D,eN,gf,e9,iq];ring
 have t:aK 1 (-eX 0) = -eX 0:=eS 0
 have w:aK 1 (-eX 0-eX 1) = -eX 0-eX 1:=by rw[sub_eq_add_neg,bL,eS 0,eS 1]
 have B:∀(i j:ℕ) {y:cw 6},aA y=(-eX 0)^i*((-eX 0-eX 1)^j*aA l)->
    ∀(m d:ℕ) (c:ℂ) (val:ℤ),i+j+d=4->ex d gH y=val->
    cg (aK 4 ((m:bA 6)*(b5 c *((-eX 0)^i*((-eX 0-eX 1)^j*aA gH))))*aA l) =
      (m:ℂ)*c*(val:ℂ):=fun i j y B m d c val A z=>by
  rw[gI t w,if_pos (by omega),show 4-i-j=d by omega,mul_assoc ((-eX 0)^i),<-B,f5,z]
 have h:∀(m i j d:ℕ) (c:ℂ) (val:ℤ),i+j+d=4->ex d gH (iN iM i (iN jX j l))=val->
    cg (aK 4 ((m:bA 6)*(b5 c *((-eX 0)^i*((-eX 0-eX 1)^j*aA gH))))*aA l) =
      (m:ℂ)*c*(val:ℂ):=fun m i j d c val A z=>
  B i j (by rw[du e9,du gz]) m d c val A z
 have g:∀(m i j d:ℕ) (c:ℂ) (val:ℤ),i+(j+2)+d=4->ex d gH (iN iM i (iN jX j r))=val->
    cg (aK 4 ((m:bA 6)*(b5 c *((-eX 0)^i*((-eX 0-eX 1)^(j+2)*aA gH))))*aA l) =
      (m:ℂ)*c*(val:ℂ):=fun m i j d c val A z=>
  B i (j+2) (by
    have:iN jX 2 l=r:=rfl
    rw[du e9,du gz,<-this,du gz];ring)
    m d c val A z
 have e:∀(m i j d:ℕ) (c:ℂ) (val:ℤ),(i+1)+j+d=4->ex d gH (iN iM i (iN jX j s))=val->
    cg (aK 4 ((m:bA 6)*(b5 c *((-eX 0)^(i+1)*((-eX 0-eX 1)^j*aA gH))))*aA l) =
      (m:ℂ)*c*(val:ℂ):=fun m i j d c val A z=>
  B (i+1) j (by
    have:iM l=s:=rfl
    rw[du e9,du gz,<-this,e9];ring)
    m d c val A z
 rw[E,l3];generalize (-eX 0-eX 1)=w2 at w h g e ⊢;generalize (-eX 0)=w1 at t h g e ⊢
 generalize aA l=W at h g e ⊢;generalize aA gH=K at h g e ⊢;let S:=b5 a*w1+b5 b*w2
 have G:(1+S)^9=1+9*S+36*S^2+84*S^3+126*S^4 +S^5*(126+84*S+36*S^2+9*S^3+S^4):=by ring
 have o:(1+S)^9*K =(((1:ℕ):bA 6)*(b5 1*(w1^0*(w2^0*K))) +((9:ℕ):bA 6)*(b5 b*(w1^0*(w2^1*K))) +
     ((36:ℕ):bA 6)*(b5 (b^2)*(w1^0*(w2^2*K))) +
     ((84:ℕ):bA 6)*(b5 (b^3)*(w1^0*(w2^3*K))) +
     ((126:ℕ):bA 6)*(b5 (b^4)*(w1^0*(w2^4*K))) +
     ((9:ℕ):bA 6)*(b5 a*(w1^1*(w2^0*K))) +
     ((72:ℕ):bA 6)*(b5 (a*b)*(w1^1*(w2^1*K))) +
     ((252:ℕ):bA 6)*(b5 (a*b^2)*(w1^1*(w2^2*K))) +
     ((504:ℕ):bA 6)*(b5 (a*b^3)*(w1^1*(w2^3*K))) +
     ((36:ℕ):bA 6)*(b5 (a^2)*(w1^2*(w2^0*K))) +
     ((252:ℕ):bA 6)*(b5 (a^2*b)*(w1^2*(w2^1*K))) +
     ((756:ℕ):bA 6)*(b5 (a^2*b^2)*(w1^2*(w2^2*K))) +
     ((84:ℕ):bA 6)*(b5 (a^3)*(w1^3*(w2^0*K))) +
     ((504:ℕ):bA 6)*(b5 (a^3*b)*(w1^3*(w2^1*K))) +
     ((126:ℕ):bA 6)*(b5 (a^4)*(w1^4*(w2^0*K)))) +
    S^5*((126+84*S+36*S^2+9*S^3+S^4)*K):=by
  rw[G,add_mul,mul_assoc];refine congr_arg₂ (· + ·) ?_ rfl
  simp only[S,gw,gx,<-iw];push_cast;ring
 rw[o];simp only[bL,add_mul,gv]
 rw[e5 t w a b 5 4 (by omega),zero_mul,fN,
  h 1 0 0 4 1 480 rfl rfl,h 9 0 1 3 b (-432) rfl rfl,g 36 0 0 2 (b^2) 288 rfl rfl,
  g 84 0 1 1 (b^3) (-120) rfl rfl,g 126 0 2 0 (b^4) 24 rfl rfl,
  e 9 0 0 3 a (-288) rfl rfl,e 72 0 1 2 (a*b) 192 rfl rfl,
  g 252 1 0 1 (a*b^2) (-96) rfl rfl,g 504 1 1 0 (a*b^3) 24 rfl rfl,
  e 36 1 0 2 (a^2) 72 rfl rfl,e 252 1 1 1 (a^2*b) (-36) rfl rfl,
  g 756 2 0 0 (a^2*b^2) 12 rfl rfl,e 84 2 0 1 (a^3) 0 rfl rfl,
  e 504 2 1 0 (a^3*b) 0 rfl rfl,e 126 3 0 0 (a^4) 0 rfl rfl]
 push_cast;ring
private lemma jb:bk (aP 6 le_rfl cM):=by
 have c:∀p q:Fin 4,bk (aP 6 le_rfl (1+(eX p-eX q))):=fun p q=>by
  rw[map_add,map_one,map_sub];exact dM.add ((ci p).sub (ci q))
 simp only[cM,map_mul];exact((((c 1 0).mul (c 2 0)).mul (c 3 0)).mul (c 3 1)).mul (c 3 2)
private lemma jc:bk (aP 6 le_rfl cN):=by
 have c:∀p q:Fin 4,bk (aP 6 le_rfl (1+(eX p-eX q))):=fun p q=>by
  rw[map_add,map_one,map_sub];exact dM.add ((ci p).sub (ci q))
 simp only[cN,map_mul];exact((((c 1 0).mul (c 2 0)).mul (c 3 0)).mul (c 2 1)).mul (c 3 1)
private lemma l4 {o:Type*} [Fintype o] [DecidableEq o] {l:U4->Matrix o o ℂ}
  (r:aD l) (s:∀g,(l g).trace=1) (a b:ℝ)
  (h:b1 (cn ((a:ℂ)•(-bQ 0)+(b:ℂ)•bQ 3)^7) (aP 6 le_rfl cM*aT l)):False:=by
 let H:bA 6:=b5 (a:ℂ)*(-eX 0)+b5 (b:ℂ)*eX 3
 have e:aP 6 le_rfl (1+H) =cn ((a:ℂ)•(-bQ 0)+(b:ℂ)•bQ 3):=by
  simp only[H,map_add,map_one,map_mul,map_neg,ie,gd,ru,smul_mul_assoc,one_mul,<-dt, <-gG,<-d0,e8]
 have c:bk (aP 6 le_rfl (bK cM)):=f6 fZ jb;have d:=(b1.refl c).mul h.symm
 have y:aP 6 le_rfl (bK cM)*(aP 6 le_rfl cM*aT l) =aT l:=by
  rw[<-mul_assoc,<-map_mul,mul_comm (bK cM),fD fZ,map_one,one_mul]
 have z:aP 6 le_rfl (bK cM) *cn ((a:ℂ)•(-bQ 0)+(b:ℂ)•bQ 3)^7 =aP 6 le_rfl ((1+H)^7*bK cM):=by
  rw[<-e,<-map_pow,<-map_mul,mul_comm]
 rw[y,z]at d;let W:bA 6:=(-eX 0)^3*(-eX 1);have A:bk (aP 6 le_rfl W):=by
  simp only[W,map_mul,map_pow,map_neg];exact((ci 0).neg.pow 3).mul (ci 1).neg
 have t:cg (aK 2 ((1+H)^7*bK cM)*W)=0:=dG (2:Fin 7) (by norm_num) d (r.lo s) A
 rw[jG (a:ℂ) (b:ℂ)]at t;have w:(12:ℝ)*(21*b^2-21*b+6)=0:=by exact_mod_cast t
 nlinarith[sq_nonneg (b-1/2)]
private lemma l5 {s:Type*} [Fintype s] [DecidableEq s] {r:U4->Matrix s s ℂ}
  (t:aD r) (w:∀g,(r g).trace=3) {a b:ℝ} (B:1≤a) (D:1≤b)
  (o:b1 (cn ((a:ℂ)•(-bQ 0)+(b:ℂ)•(-bQ 0-bQ 1))^9) (aP 6 le_rfl cN*aT r)):False:=by
 let H:bA 6:=b5 (a:ℂ)*(-eX 0)+b5 (b:ℂ)*(-eX 0-eX 1)
 have e:aP 6 le_rfl (1+H) =cn ((a:ℂ)•(-bQ 0)+(b:ℂ)•(-bQ 0-bQ 1)):=by
  simp only[H,sub_eq_add_neg,map_add,map_one,map_mul,map_neg,ie,gd,ru,smul_mul_assoc,one_mul,<-dt,
   <-d0,<-gG,e8]
 have c:bk (aP 6 le_rfl (bK cN)):=f6 g6 jc;have d:=(b1.refl c).mul o.symm
 have E:aP 6 le_rfl (bK cN)*(aP 6 le_rfl cN*aT r) =aT r:=by
  rw[<-mul_assoc,<-map_mul,mul_comm (bK cN),fD g6,map_one,one_mul]
 have G:aP 6 le_rfl (bK cN) *cn ((a:ℂ)•(-bQ 0)+(b:ℂ)•(-bQ 0-bQ 1))^9 =
   aP 6 le_rfl ((1+H)^9*bK cN):=by
  rw[<-e,<-map_pow,<-map_mul,mul_comm]
 rw[E,G]at d;let W:bA 6:=(-eX 0)*(-eX 2);have K:bk (aP 6 le_rfl W):=by
  simp only[W,map_mul,map_neg];exact(ci 0).neg.mul (ci 2).neg
 have y:cg (aK 4 ((1+H)^9*bK cN)*W)=0:=dG (4:Fin 7) (by norm_num) d (t.lp w) K
 rw[jH (a:ℂ) (b:ℂ)]at y;set u:ℝ:=a-1;set v:ℝ:=b-1;have L:0≤u:=sub_nonneg.mpr B
 have N:0≤v:=sub_nonneg.mpr D
 have A:(12:ℝ)*(136+360*u+216*u^2+792*v+1656*u*v +756*u^2*v+1620*v^2+2520*u*v^2+756*u^2*v^2 +
   1176*v^3+1008*u*v^3+252*v^4)=0:=by
  have h:((a:ℂ)-1)=((u:ℝ):ℂ):=by simp[u]
  have l:((b:ℂ)-1)=((v:ℝ):ℂ):=by simp[v]
  rw[h,l]at y;exact_mod_cast y
 have z:(0:ℝ)<(12:ℝ)*(136+360*u+216*u^2+792*v+1656*u*v +756*u^2*v+1620*v^2+2520*u*v^2+756*u^2*v^2 +
   1176*v^3+1008*u*v^3+252*v^4):=by positivity
 linarith
private lemma eP{k:ℕ}(w:k≤4)(g:U4) :
  LinearIndependent ℂ (fun m:Fin k=>fun i:Fin 4=>g.1 i ⟨m.1,by omega⟩):=by
 rw[o1];intro c s m
 have d:∀a b:Fin 4,∑ i:Fin 4,star (g.1 i a)*g.1 i b=if a=b then 1 else 0:=fun a b=>by
    have :=tV (tV (bs g) a) b;simpa[mc,n7]using this
 have l:∑ i:Fin 4,star (g.1 i ⟨m.1,by omega⟩) *(∑ r:Fin k,c r*g.1 i ⟨r.1,by omega⟩)=0:=by
  have o:∀i,∑ r:Fin k,c r*g.1 i ⟨r.1,by omega⟩=0:=fun i=>by simpa using tV s i
  simp[o]
 simp_rw[md,<-mul_assoc,mul_comm (star _) (c _),mul_assoc]at l;rw[mE]at l;simp_rw[<-md,d]at l
 have t:∑ r:Fin k,c r*(if (⟨m.1,by omega⟩:Fin 4)=⟨r.1,by omega⟩ then (1:ℂ) else 0) = c m:=by
  rw[mw m]
  · simp
  · intro r _ hr;have:(⟨m.1,by omega⟩:Fin 4)≠⟨r.1,by omega⟩:=
     fun e=>hr (nm (show r.1=m.1 from(tU ot e).symm));simp[this]
  · intro h;exact absurd (mj m) h
 rwa[t]at l
private def bG(k:ℕ)(h:1≤k)(d:k≤4)(g:U4):PartialFlag k:=⟨(n9 ℂ {fun i:Fin 4=>g.1 i 0},
 n9 ℂ (py fun m:Fin k=>fun i:Fin 4=>g.1 i ⟨m.1,by omega⟩)),by
 have c:=eP d g;have e:(fun i:Fin 4=>g.1 i 0)≠0:=by have :=c.ne_zero ⟨0,by omega⟩;simpa using this
 refine⟨finrank_span_singleton e,?_,Submodule.span_mono ?_⟩
 · rw[finrank_span_eq_card c,nb]
 · rintro _ rfl;exact⟨⟨0,by omega⟩,rfl⟩⟩
private lemma dN {k:ℕ} (e:1≤k) (g:k≤4) (c d:U4) (h1:n9 ℂ {fun i=>c.1 i 0}=n9 ℂ {fun i=>d.1 i 0})
  (h2:n9 ℂ (py fun m:Fin k=>fun i=>c.1 i ⟨m.1,by omega⟩) =
   n9 ℂ (py fun m:Fin k=>fun i=>d.1 i ⟨m.1,by omega⟩)) :
  bG k e g c=bG k e g d:=
 ni (nQ h1 h2)
private lemma jl{k:ℕ}(e:1≤k)(l:k≤4)(g:U4){t:U4}(s:t∈T4) : bG k e l (g*t)=bG k e l g:=by
 have c:∀a:Fin 4,(fun i=>(g*t).1 i a)=t.1 a a•(fun i=>g.1 i a):=fun a=>by
   ext i;change ∑ b:Fin 4,g.1 i b*t.1 b a=t.1 a a*g.1 i a;rw[mw a]
   · ring
   · intro b _ d;rw[s b a d,mul_zero]
   · intro h;exact absurd (mj a) h
 have o:∀a:Fin 4,t.1 a a≠0:=fun a w=>by
   have r:=tV (tV (bB t) a) a;simp only[mc,mx,qa]at r;rw[mw a]at r
   · simp[w]at r
   · intro b _ d;simp[s a b d.symm]
   · intro h;exact absurd (mj a) h
 apply dN
 · rw[c 0];exact rb (tG _ (o 0)) _
 · apply le_antisymm<;>rw[pD]<;>rintro _ ⟨m,rfl⟩
   · dsimp only;rw[c];exact ny _ _ (mM ⟨m,rfl⟩)
   · have heq:(fun i=>g.1 i ⟨m.1,by omega⟩) =
       (t.1 ⟨m.1,by omega⟩ ⟨m.1,by omega⟩)⁻¹•(fun i=>(g*t).1 i ⟨m.1,by omega⟩):=by
      rw[c,inv_smul_smul₀ (o _)]
     dsimp only;rw[heq];exact ny _ _ (mM ⟨m,rfl⟩)
private lemma fq{k:ℕ}(b:Fin k->Fin 4->ℂ)(C:Matrix (Fin k) (Fin k) ℂ) :
  pluckerCoords (fun i=>∑ r:Fin k,C i r•b r)=C.det•pluckerCoords b:=by
 ext σ;simp only[pluckerCoords,mU,tW,<-qj];congr 1;ext i j;simp[mc]
private lemma gg {k:ℕ} {d e:Fin k->Fin 4->ℂ} (A:LinearIndependent ℂ d) (_h2:LinearIndependent ℂ e)
  (o:n9 ℂ (py d)=n9 ℂ (py e)) :
  ∃c:ℂ,c≠0∧pluckerCoords e=c•pluckerCoords d:=by
 have g:∀i,∃r:Fin k->ℂ,e i=∑ m,r m•d m:=fun i=>by
  have:e i∈n9 ℂ (py d):=o ▸ mM ⟨i,rfl⟩
  rcases pc.mp this with⟨r,y⟩;exact⟨fun m=>r m,by simpa[qX]using y.symm⟩
 have h:∀i,∃r:Fin k->ℂ,d i=∑ m,r m•e m:=fun i=>by
  have:d i∈n9 ℂ (py e):=o.symm ▸ mM ⟨i,rfl⟩
  rcases pc.mp this with⟨r,y⟩;exact⟨fun m=>r m,by simpa[qX]using y.symm⟩
 let C:Matrix (Fin k) (Fin k) ℂ:=fun i m=>Classical.choose (g i) m
 let D:Matrix (Fin k) (Fin k) ℂ:=fun i m=>Classical.choose (h i) m
 have z:∀i,e i=∑ m,C i m•d m:=fun i=>Classical.choose_spec (g i)
 have B:∀i,d i=∑ m,D i m•e m:=fun i=>Classical.choose_spec (h i);have t:D*C=1:=by
  ext i m;have E:∑ r,(D*C) i r•d r=d i:=by
   calc ∑ r,(D*C) i r•d r
       = ∑ r,(∑ s,D i s*C s r)•d r:=rfl
     _ = ∑ s,D i s•∑ r,C s r•d r:=by
         simp_rw[te,Finset.smul_sum,mul_smul];exact mE
     _ = ∑ s,D i s•e s:=by simp_rw[<-z]
     _ = d i:=(B i).symm
  have w:=o1.mp A (fun r=>(D*C) i r-if i=r then 1 else 0) (by simp_rw[sub_smul,mK,E];simp) m
  simpa[n7,sub_eq_zero]using w
 have l:C.det≠0:=fun G=>by have :=tU tF t;rw[qj,G,mul_zero,tk]at this;exact zero_ne_one this
 refine⟨C.det,l,?_⟩
 rw[show e=(fun i=>∑ m,C i m•d m) from funext z,fq]
private lemma i6 {k:ℕ} {x:PartialFlag k} {e g:Fin 4->ℂ}
  {h l:PluckerIdx k->ℂ} (D:IsFlagRep x e h) (z:IsFlagRep x g l) :
  ∃c d:ℂ,c≠0∧d≠0∧g=c•e∧l=d•h:=by
 have E:g∈n9 ℂ {e}:=D.2.1.symm ▸ z.2.1 ▸ mM rfl;rcases pV.mp E with⟨c,rfl⟩
 have w:c≠0:=fun G=>z.1 (by simp[G]);rcases D.2.2 with⟨A,o,r,rfl⟩;rcases z.2.2 with⟨B,s,t,rfl⟩
 rcases gg o s (r.trans t.symm) with⟨d,y,H⟩;exact⟨c,d,w,y,rfl,H⟩
private def de(X:Matrix (Fin 4) (Fin 4) ℂ):Fin 4->ℂ:=fun i=>X i 0
private def dJ(k:ℕ)(c:k≤4)(X:Matrix (Fin 4) (Fin 4) ℂ):PluckerIdx k->ℂ:=
 pluckerCoords (fun m i=>X i ⟨m.1,by omega⟩)
private def fP(a b:Fin 4):Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ where
 toLinearMap:=
  { toFun:=fun M=>M a b,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 cont:=continuous_apply_apply a b
private lemma dD{k:ℕ}(e:1≤k)(c:k≤4)(g:U4) : IsFlagRep (bG k e c g) (de g.1) (dJ k c g.1):=by
 have d:=eP c g;have h:de g.1≠0:=by unfold de;simpa using d.ne_zero ⟨0,by omega⟩
 exact⟨h,rfl,_,d,rfl,rfl⟩
private lemma dV{k:ℕ}(h:k≤4)(P:tN (Fin 4 ⊕ PluckerIdx k) ℂ) :
   ContDiff ℝ ⊤ (fun X:Matrix (Fin 4) (Fin 4) ℂ=>nd (op (de X) (dJ k h X)) P):=by
 have d:∀a b:Fin 4,ContDiff ℝ ⊤ (fun X:Matrix (Fin 4) (Fin 4) ℂ=>X a b):=fun a b=>(fP a b).contDiff
 have e:∀s:Fin 4 ⊕ PluckerIdx k,ContDiff ℝ ⊤
     (fun X:Matrix (Fin 4) (Fin 4) ℂ=>op (de X) (dJ k h X) s):=by
   rintro(i | σ)
   · exact d i 0
   · simp only[sC,dJ,pluckerCoords,qu];refine ContDiff.sum fun l _=>contDiff_const.mul ?_
     have g:∀S:Finset (Fin k),ContDiff ℝ ⊤ (fun X:Matrix (Fin 4) (Fin 4) ℂ=>
         ∏ m∈S,X (σ.1 m) ⟨(l m).1,by omega⟩):=fun S=>by
      induction S using nh with
      | empty=>simpa using contDiff_const
      | insert a S ha ih=>
        simp_rw[rl ha];exact(d _ _).mul ih
     simpa[nO]using g mI
 induction P using q4 with
 | C c=>simpa only[rY]using contDiff_const
 | add p q hp hq=>simpa only[rN]using hp.add hq
 | mul_X p s hp=>simpa only[rM,rX]using hp.mul (e s)
private lemma dn {k:ℕ} (h:k≤4) (P:tN (Fin 4 ⊕ PluckerIdx k) ℂ)
   (g:ℂ->Matrix (Fin 4) (Fin 4) ℂ) (e:∀a b,Differentiable ℂ (fun t=>g t a b)) :
   Differentiable ℂ (fun t:ℂ=>nd (op (de (g t)) (dJ k h (g t))) P):=by
 have d:∀s:Fin 4 ⊕ PluckerIdx k,Differentiable ℂ (fun t:ℂ=>op (de (g t)) (dJ k h (g t)) s):=by
   rintro(i | σ)
   · exact e i 0
   · simp only[sC,dJ,pluckerCoords,qu]
     exact fun t=>DifferentiableAt.fun_sum fun l _=>
      (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd fun m _=>e _ _ t)
 induction P using q4 with
 | C c=>simpa only[rY]using differentiable_const c
 | add p q hp hq=>
   simp only[rN];exact fun t=>(hp t).add (hq t)
 | mul_X p s hp=>
   simp only[rM,rX];exact fun t=>(hp t).mul (d s t)
private def ay{N:ℕ}(w:Fin (N+1)->ℂ):Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=
 ((∑ l:Fin (N+1),(mY (w l):ℝ))⁻¹:ℂ) •oe (fun i j=>w i*star (w j))
private lemma cr{N:ℕ}{w:Fin (N+1)->ℂ}(e:w≠0) : 0<∑ l:Fin (N+1),mY (w l):=by
 obtain⟨c,d⟩:∃c,w c≠0:=pa.mp e
 exact Finset.sum_pos' (fun l _=>Complex.normSq_nonneg _) ⟨c,mj _,sO.mpr d⟩
private lemma fE{N:ℕ}{c:ℂ}(g:c≠0)(w:Fin (N+1)->ℂ) : ay (c•w)=ay w:=by
 have d:(mY c:ℂ)≠0:=nf.mpr (u1 (sO.mpr g));ext i j
 simp only[ay,mU,tW,mH,nO,Complex.normSq_mul,p7,<-md,star_mul,_root_.mul_inv_rev]
 have e:c*star c=(mY c:ℂ):=nP c
 calc (∑ x,(mY (w x):ℂ))⁻¹*(mY c:ℂ)⁻¹ *
       (c*w i*(star (w j)*star c))
     = ((mY c:ℂ)⁻¹*(c*star c)) *((∑ x,(mY (w x):ℂ))⁻¹*(w i*star (w j))):=by ring
   _ = _:=by rw[e,inv_mul_cancel₀ d,one_mul]
private lemma dR{N:ℕ}(w:Fin (N+1)->ℂ)(d:w≠0) : ay (Projectivization.mk ℂ w d).rep=ay w:=by
 have c:Projectivization.mk ℂ (Projectivization.mk ℂ w d).rep (nB _)=Projectivization.mk ℂ w d:=oO _
 rcases (oQ ℂ _ _ _ _).mp c with⟨u,e⟩;rw[<-e];exact fE u.ne_zero _
private lemma fc{N:ℕ}{w:Fin (N+1)->ℂ}(g:w≠0) : ay w*ay w=ay w ∧(ay w)ᴴ=ay w ∧(ay w).trace=1:=by
 set s:ℝ:=∑ l:Fin (N+1),mY (w l);have e:(s:ℂ)≠0:=nf.mpr (u1 (cr g))
 have c:∑ l:Fin (N+1),w l*star (w l)=(s:ℂ):=by simp[s,nP]
 have d:(∑ l:Fin (N+1),(mY (w l):ℂ))=(s:ℂ):=by simp[s]
 refine⟨?_,?_,?_⟩
 · ext i j;simp only[ay,mc,mH,nO,tW,d]
   calc ∑ m,(s:ℂ)⁻¹*(w i*star (w m))*((s:ℂ)⁻¹*(w m*star (w j)))
       = (s:ℂ)⁻¹*(s:ℂ)⁻¹*(w i*star (w j))*∑ m,w m*star (w m):=by rw[md];refine u3 fun m _=>by ring
     _ = (s:ℂ)⁻¹*(w i*star (w j)):=by rw[c];field_simp[e]
 · ext i j;simp[ay,mul_comm]
 · simp only[ay,o8,oA,mH,nO,tW,<-md,c,d,inv_mul_cancel₀ e]
private lemma h8 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N:ℕ}
  {w:E->Fin (N+1)->ℂ} {c:E} (r:∀j,ContDiffAt ℝ ⊤ (fun x=>w x j) c)
  (s:w c≠0) (i j:Fin (N+1)) :
  ContDiffAt ℝ ⊤ (fun x=>ay (w x) i j) c:=by
 have d:ContDiffAt ℝ ⊤ (fun x=>∑ l:Fin (N+1),mY (w x l)) c:=by
  refine ContDiffAt.sum fun l _=> ?_
  have h:=pU.contDiff.contDiffAt.comp c (r l);have o:=ra.contDiff.contDiffAt.comp c (r l)
  simpa[sw]using(h.mul h).add (o.mul o)
 have g:ContDiffAt ℝ ⊤ (fun x=>((∑ l,(mY (w x l):ℂ))⁻¹)) c:=(nn.contDiff.contDiffAt.comp c
   (d.inv (u1 (cr s)))).congr_of_eventuallyEq
   (mh fun x=>by simp)
 have e:ContDiffAt ℝ ⊤ (fun x=>star (w x j)) c:=
  (oB.toContinuousLinearMap:ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp c (r j)
 exact g.mul ((r i).mul e)
private lemma e6 {k N:ℕ} (w:1≤k) (l:k≤4) {f:PartialFlag k->ProjSpace N}
  (E:IsRegularMorphism f) (c:U4) :
  ∃(e g:ℕ) (P:Fin (N+1)->tN (Fin 4 ⊕ PluckerIdx k) ℂ),(∀j,IsBihomogeneous (P j) e g) ∧
   (fun j=>nd (op (de c.1) (dJ k l c.1)) (P j))≠0 ∧
   ∀(y:PartialFlag k) (v:Fin 4->ℂ) (p:PluckerIdx k->ℂ),IsFlagRep y v p->
    ∀G:(fun j=>nd (op v p) (P j))≠0,f y=Projectivization.mk ℂ (fun j=>nd (op v p) (P j)) G:=by
 rcases E (bG k w l c) with⟨e,g,P,z,⟨v₀,o,d,h⟩,r⟩;rcases i6 d (dD w l c) with⟨s,t,A,B,H,K⟩
 refine⟨e,g,P,z,?_,r⟩
 intro h0;apply h;ext j;have D:=tV h0 j;rw[H,K,z j s t v₀ o]at D
 exact((mul_eq_zero.mp D).resolve_left (mul_ne_zero (pow_ne_zero _ A) (pow_ne_zero _ B)))
private def cs{k N:ℕ}(c:1≤k)(d:k≤4)(f:PartialFlag k->ProjSpace N)(g:U4) :
  Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=
 ay (f (bG k c d g)).rep
private lemma dX {k N:ℕ} (e:1≤k) (c:k≤4) {f:PartialFlag k->ProjSpace N} (z:IsRegularMorphism f) :
  aD (cs e c f)∧∀g,(cs e c f g).trace=1:=by
 refine⟨⟨fun i j r=> ?_,fun g=>(fc (nB _)).1,fun g=>(fc (nB _)).2.1,
  fun t A g=>by simp[cs,jl e c g A]⟩,
  fun g=>(fc (nB _)).2.2⟩
 rcases e6 e c z r with⟨_,_,P,_,d,w⟩
 let W:Matrix (Fin 4) (Fin 4) ℂ->Fin (N+1)->ℂ:=fun X j=>nd (op (de X) (dJ k c X)) (P j)
 have s:∀l,ContDiff ℝ ⊤ (fun X=>W X l):=fun l=>dV c (P l)
 have o:Continuous (fun h:U4=>W h.1):=continuous_pi fun l=>(s l).continuous.comp tT
 have y:∀ᶠ h:U4 in nhds r,W h.1≠0:=o.continuousAt.eventually_ne d
 refine⟨fun X=>ay (W X) i j,h8 (fun l=>(s l).contDiffAt) d i j,y.mono fun h B=> ?_⟩
 simp only[cs,w (bG k e c h) _ _ (dD e c h) B,dR];rfl
private lemma gJ{ξ:aa}{a:Fin 4}(g:∀i,ξ.1 i a=0)(s:ℝ)(i:Fin 4) :
   (ax (s•ξ)).1 i a=(1:Matrix (Fin 4) (Fin 4) ℂ) i a:=by
 have c:∀m:ℕ,(((s•ξ:aa).1^(m+1)) i a)=0:=fun m=>by
   induction m generalizing i with
   | zero=>simp[pow_one,g i]
   | succ m _=>
     rw[pow_succ,mc];exact mz fun b _=>by simp[g b]
 have d:(ax (s•ξ)).1=mB (s•ξ:aa).1:=rfl;rw[d,rH (𝕂 := ℝ)]
 have e:(∑' m:ℕ,((m.factorial:ℝ)⁻¹•(s•ξ:aa).1^m)) i a =
     ∑' m:ℕ,((m.factorial:ℝ)⁻¹•((s•ξ:aa).1^m) i a):=by
   exact(fP i a).map_tsum (qZ (𝕂 := ℝ) (s•ξ:aa).1)
 dsimp only;rw[e,tsum_eq_single 0]
 · simp[pow_zero]
 · intro m l;rcases pe l with⟨h,rfl⟩;rw[show((s•ξ:aa).1^(h+1)) i a=0 from c h,smul_zero]
private lemma gA {ξ:aa} (g:∀i:Fin 4,ξ.1 3 i=0∧ξ.1 i 3=0)
  (s:ℝ) (m:Fin 3):(ax (s•ξ)).1 3 ⟨m.1,by omega⟩=0:=by
 have d:∀n:ℕ,((s•ξ:aa).1^n) 3 ⟨m.1,by omega⟩=0:=fun n=>by
  induction n with
  | zero=>
    have:(3:Fin 4)≠⟨m.1,by omega⟩:=fun e=>by have :=tU ot e;dsimp at this;omega
    simp[this]
  | succ n _=>
    rw[pow_succ',mc];exact mz fun b _=>by simp[(g b).1]
 let c:Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ:=fP 3 ⟨m.1,by omega⟩;change c (mB (s•ξ:aa).1)=0
 rw[rH (𝕂 := ℝ),c.map_tsum (qZ (𝕂 := ℝ) (s•ξ:aa).1)];have h:∀n:ℕ,c ((s•ξ:aa).1^n)=0:=d
 simp_rw[map_smul,h,smul_zero,tsum_zero]
private lemma dh {c:Type*} {P:U4->Matrix c c ℂ} {ξ:aa}
  (h:∀g s,P (ah g ξ s)=P g) (g:U4):O ξ P g=0:=by
 ext i j;change deriv (fun s=>P (ah g ξ s) i j) 0=0;simp_rw[h g];exact deriv_const 0 _
private lemma iO{f:PartialFlag 3->ProjSpace 6}(K:IsRegularMorphism f) :
  let PLt:=fun g=>(cs (by omega) (by omega) f g).transpose
  ∃a b:ℝ,b9 (aT PLt 1)=(a:ℂ)•(-bQ 0)+(b:ℂ)•bQ 3:=by
 intro PLt;have B:=(dX (k:=3) (by omega) (by omega) K).1;have e:aD PLt:=cX B;have c:=e.m5 1
 have l:aU (b9 (aT PLt 1)):=c.2.1.lg c.1.lv.cont;have o:jv (b9 (aT PLt 1)):=e.ll.lg c.1.lv.cont
 have t:dx (b9 (aT PLt 1))=0:=by rw[<-dy c.1.lv,c.2.2];exact fi 0
 have w:=eU l o t
 have y:∀g s,bG 3 (by omega) (by omega) (ah g (af 3) s) =bG 3 (by omega) (by omega) g:=fun g s=>by
  apply dN
  · congr 2;ext i;change (g.1*(ax (s•af 3)).1) i 0=g.1 i 0
    rw[mc];simp_rw[gJ (ξ:=af 3) (a:=0) (fun b=>by fin_cases b<;>simp[af,J]) s]
    simp[n7]
  · have D:n9 ℂ (py fun m:Fin 3=>fun i=>(ah g (af 3) s).1 i ⟨m.1,by omega⟩) ≤
      n9 ℂ (py fun m:Fin 3=>fun i=>g.1 i ⟨m.1,by omega⟩):=by
     rw[pD];rintro _ ⟨m,rfl⟩
     have E:(ax (s•af 3)).1 3 ⟨m.1,by omega⟩=0:=gA (fun b=>by fin_cases b<;>simp[af,J]) s m
     have heq:(fun i=>(ah g (af 3) s).1 i ⟨m.1,by omega⟩) =
       ∑ r:Fin 3,(ax (s•af 3)).1 ⟨r.1,by omega⟩ ⟨m.1,by omega⟩ •(fun i=>g.1 i ⟨r.1,by omega⟩):=by
      ext i;change ∑ b:Fin 4,g.1 i b*(ax (s•af 3)).1 b ⟨m.1,by omega⟩=_;simp[pp,qw,E,mul_comm]
     dsimp only;rw[heq];exact Submodule.sum_mem _ fun r _=>ny _ _ (mM ⟨r,rfl⟩)
    exact Submodule.eq_of_le_of_finrank_eq D (by
     rw[finrank_span_eq_card (eP (by omega) _),finrank_span_eq_card (eP (by omega) _)])
 have G:∀g,O (af 3) PLt g=0:=dh fun g s=>by simp[PLt,cs,y g s]
 have H:b9 (aT PLt 1) ![af 3,aN 3]=0:=by
  rw[aZ c.1.lv.cont];have L:∀g,aT PLt 1 g ![af 3,aN 3]=0:=fun g=>by
    rw[cT];change ∑ i,aF PLt i i g ![af 3,aN 3]=0;have N:=e.lO g ![af 3,aN 3]
    have:∀i,aF PLt i i g ![af 3,aN 3]=0:=fun i=>by have :=tV (tV N i) i;simpa[G g]using this
    simp[this]
  simp[L]
 have z:∀v,(b9 (aT PLt 1) v).im=0:=fun v=>by
  rw[aZ c.1.lv.cont]
  have A:Integrable (fun g=>aT PLt 1 g v) bJ:=(c.1.lv.cont v).integrable_of_hasCompactSupport (n3 _)
  have h:=ra.integral_comp_comm A;change (∫ g,(aT PLt 1 g v).im ∂bJ)=(∫ g,aT PLt 1 g v ∂bJ).im at h
  rw[<-h];simp[e.lk]
 have d:∀v,b9 (aT PLt 1) v=((b9 (aT PLt 1) v).re:ℂ):=fun v=>qo rfl (by simp[z v])
 refine⟨(b9 (aT PLt 1) ![af 0,aN 0]).re,(b9 (aT PLt 1) ![af 5,aN 5]).re,?_⟩
 conv_lhs=>rw[w]
 rw[H,zero_smul,add_zero,d ![af 0,aN 0],d ![af 5,aN 5]];rfl
private lemma iP{f:PartialFlag 2->ProjSpace 8}(A:IsRegularMorphism f) :
  let PLt:=fun g=>(cs (by omega) (by omega) f g).transpose
  ∃a b:ℝ,a=(b9 (aT PLt 1) ![af 0,aN 0]).re ∧b=(b9 (aT PLt 1) ![af 3,aN 3]).re ∧
    b9 (aT PLt 1)=(a:ℂ)•(-bQ 0)+(b:ℂ)•(-bQ 0-bQ 1):=by
 intro PLt;have w:=(dX (k:=2) (by omega) (by omega) A).1;have e:aD PLt:=cX w;have c:=e.m5 1
 have o:=eU (c.2.1.lg c.1.lv.cont) (e.ll.lg c.1.lv.cont) (by rw[<-dy c.1.lv,c.2.2];exact fi 0)
 have r:∀g s,bG 2 (by omega) (by omega) (ah g (af 5) s) =bG 2 (by omega) (by omega) g:=fun g s=>by
  have l:∀a:Fin 2,(fun i=>(ah g (af 5) s).1 i ⟨a.1,by omega⟩) =
      (fun i=>g.1 i ⟨a.1,by omega⟩):=fun a=>by
    ext i;change (g.1*(ax (s•af 5)).1) i ⟨a.1,by omega⟩=_;rw[mc]
    simp_rw[gJ (ξ:=af 5) (a:=⟨a.1,by omega⟩) (fun b=>by
       change mA (3:Fin 4) (2:Fin 4) (1:ℂ) b ⟨a.1,by omega⟩ -
        mA (2:Fin 4) (3:Fin 4) (1:ℂ) b ⟨a.1,by omega⟩=0
       simp only[mF]
       rw[if_neg fun h=>by have:2=a.1:=tU ot h.2;omega,
        if_neg fun h=>by have:3=a.1:=tU ot h.2;omega,sub_zero]) s]
    simp[n7]
  apply dN
  · simpa using tU (fun u=>n9 ℂ {u}) (l 0)
  · congr 1;ext u;simp only[Set.mem_range];constructor<;>rintro⟨m,rfl⟩
    · exact⟨m,(l m).symm⟩
    · exact⟨m,l m⟩
 have y:∀g,O (af 5) PLt g=0:=dh fun g s=>by simp[PLt,cs,r g s]
 have z:b9 (aT PLt 1) ![af 5,aN 5]=0:=by
  rw[aZ c.1.lv.cont];have B:∀g,aT PLt 1 g ![af 5,aN 5]=0:=fun g=>by
    rw[cT];change ∑ i,aF PLt i i g ![af 5,aN 5]=0;have D:=e.lO g ![af 5,aN 5]
    simp[fun i=>show aF PLt i i g ![af 5,aN 5]=0 by have :=tV (tV D i) i;simpa[y g]using this]
  simp[B]
 have d:∀v,b9 (aT PLt 1) v=((b9 (aT PLt 1) v).re:ℂ):=fun v=>qo rfl (by
    simp only[qn];rw[aZ c.1.lv.cont]
    have t:Integrable (fun g=>aT PLt 1 g v) bJ:=(c.1.lv.cont v).integrable_of_hasCompactSupport
       (n3 _)
    have h:=ra.integral_comp_comm t
    change (∫ g,(aT PLt 1 g v).im ∂bJ)=(∫ g,aT PLt 1 g v ∂bJ).im at h;rw[<-h];simp[e.lk])
 refine⟨_,_,rfl,rfl,?_⟩
 conv_lhs=>rw[o]
 rw[z,zero_smul,add_zero,d ![af 0,aN 0],d ![af 3,aN 3]];rfl
private def a8(k:ℕ):Fin 5->Fin 6:=if k=2 then ![0,1,2,3,4] else ![0,1,2,4,5]
private lemma fd{k:ℕ}:p5 (a8 k):=fun a b h=>by
 unfold a8 at h;split_ifs at h<;>fin_cases a<;>fin_cases b<;>first | rfl | cases h
private lemma iQ{c d e h:Fin 4}(A:(c,d)≠(e,h))(g:U4) : cZ c d g*cZ e h g=0:=by
 have l:∀a b:Fin 4,∑ m:Fin 4,star (g.1 m a)*g.1 m b=if a=b then 1 else 0:=fun a b=>by
    have :=tV (tV (bs g) a) b;simpa[mc,n7]using this
 ext ⟨o,r⟩ ⟨s,t⟩;simp only[cZ,aQ,cq,mc,p8,nt,oz]
 have z:∑ x:Fin 4,∑ y:Fin 4,g.1 o c*star (g.1 x c)*(g.1 y d*star (g.1 r d)) *
      (g.1 x e*star (g.1 s e)*(g.1 t h*star (g.1 y h))) =
    g.1 o c*star (g.1 s e)*star (g.1 r d)*g.1 t h *
     (∑ x,star (g.1 x c)*g.1 x e)*star (∑ y,star (g.1 y d)*g.1 y h):=by
   set B:=g.1 o c*star (g.1 s e)*star (g.1 r d)*g.1 t h;symm;rw[star_sum,md]
   have w:∑ y:Fin 4,B*(∑ x:Fin 4,star (g.1 x c)*g.1 x e) *star (star (g.1 y d)*g.1 y h) =
     ∑ y:Fin 4,∑ x:Fin 4,B*(star (g.1 x c)*g.1 x e) *(star (g.1 y h)*g.1 y d):=
    u3 fun y _=>by rw[md,mN,star_mul',star_star];exact u3 fun _ _=>by ring
   rw[w,mE];exact u3 fun x _=>u3 fun y _=>by simp only[B];ring
 rw[z,l c e,l d h];by_cases E:c=e
 · have D:d≠h:=fun D=>A (nQ E D);simp[D]
 · simp[E]
private def fQ(k:ℕ)(g:U4):Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ:=
 ∑ m:Fin 5,cZ (J (a8 k m)).1 (J (a8 k m)).2 g
private lemma jV(k:ℕ) : aD (fQ k) ∧(∀g,(fQ k g).trace=5) ∧b1 (aT (fQ k))
    (aP 6 le_rfl (if k=2 then cN else cM)):=by
 let Q:Fin 5->U4->Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ:=fun m=>cZ (J (a8 k m)).1 (J (a8 k m)).2
 have t:∀m,aD (Q m)∧(∀g,(Q m g).trace=1) ∧aT (Q m)=aP 6 le_rfl (1+(eX (J (a8 k m)).1 -
     eX (J (a8 k m)).2)):=fun m=>by
  rcases jB (J (a8 k m)).1 (J (a8 k m)).2 with
    ⟨B,D,E⟩
  exact⟨B,D,E.trans (j1 _ _).symm⟩
 have h:∀c d:Fin 5,c≠d->∀g,Q c g*Q d g=0:=fun c d w g=>iQ (fun e=>w (fd (fo e))) g
 have o:∀(S:Finset (Fin 5)),aD (fun g=>∑m∈S,Q m g) ∧(∀g,(∑m∈S,Q m g).trace=(S.card:ℂ)) ∧
    b1 (aT (fun g=>∑m∈S,Q m g)) (∏ m∈S,aP 6 le_rfl (1+(eX (J (a8 k m)).1 -
      eX (J (a8 k m)).2))):=fun S=>by
  induction S using nh with
  | empty=>
    simp only[ta,t0,rn,Finset.prod_empty]
    refine⟨⟨fun _ _=>cF 0,fun _=>by simp,fun _=>by simp,fun _ _ _=>rfl⟩,fun _=>by simp,?_⟩
    rw[eM];exact b1.refl dM
  | insert a S ha ih=>
    simp_rw[nu ha,rK ha,rl ha];have y:∀g,Q a g*(∑m∈S,Q m g)=0:=fun g=>by
     rw[rQ];exact mz fun m G=>h a m (fun e=>ha (e ▸ G)) g
    rcases er (t a).1 ih.1 y with⟨z,r⟩;refine⟨z,fun g=>by rw[t9,(t a).2.1,ih.2.1];push_cast;ring,?_⟩
    rw[<-(t a).2.2];exact r.trans ((b1.refl (t a).1.m5).mul ih.2.2)
 rcases o mI with⟨H,A,s⟩;refine⟨H,fun g=>by simpa[fQ,Q,Matrix.trace_sum]using A g,s.trans ?_⟩
 have l:(∏ m:Fin 5,aP 6 le_rfl (1+(eX (J (a8 k m)).1 - eX (J (a8 k m)).2))) =
    aP 6 le_rfl (if k=2 then cN else cM):=by
  rw[<-map_prod];congr 1
  by_cases K:k=2<;>
    simp[K,Fin.prod_univ_five,a8,J,cN,cM]
 rw[l];exact b1.refl (by split_ifs<;>[exact jc;exact jb])
private def bU {k N:ℕ} (c:1≤k) (d:k≤4) (f:PartialFlag k->ProjSpace N)
  (r:Fin 6) (g:U4):Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=
 let e:=cs c d f
 (1-e g)*O (af r) e g*e g
private def jd{k N:ℕ}(e:1≤k)(h:k≤4)(f:PartialFlag k->ProjSpace N)(g:U4) :
  Matrix (Fin (N+1) × Fin (N+1)) (Fin 4 × Fin 4) ℂ:=
 fun c d=>∑ m:Fin 5,
  let r:=a8 k m
  bU e h f r g c.1 c.2 *(star (g.1 d.1 (J r).1)*g.1 d.2 (J r).2)
private lemma hJ {k:ℕ} (T:k=2∨k=3) (m:Fin 5) (g:U4) (X:Matrix (Fin 4) (Fin 4) ℂ) (z:ℂ)
   (U:X=g.1*(1+z•mA (J (a8 k m)).2 (J (a8 k m)).1 1))
   (E:1≤k) (o:k≤4) :
   IsFlagRep (bG k E o g) (de X) (dJ k o X):=by
 set r:=a8 k m;set p:=(J r).1;set q:=(J r).2
 have s:q< p∧(q=0∨k≤p.1):=by rcases T with rfl|rfl<;>fin_cases m<;>simp[r,p,q,a8,J]
 have d:∀a:Fin 4,(fun i=>X i a) =(fun i=>g.1 i a)+(if a=p then z else 0)•(fun i=>g.1 i q):=fun a=>by
   ext i;simp[U,oy,mc,mF];by_cases l:a=p
   · simp[l,mul_comm]
   · have H:p≠a:=Ne.symm l;simp[l,H]
 have G:(0:Fin 4)≠p:=ne_of_lt (lt_of_le_of_lt (Fin.zero_le q) s.1)
 have S:de X=de g.1:=by change (fun i=>X i 0)=_;rw[d 0,if_neg G,zero_smul,add_zero];rfl
 have w:=eP o g;refine⟨S ▸ (dD E o g).1,S ▸ rfl,fun a:Fin k=>fun i=>X i ⟨a.1,by omega⟩,?_,?_,rfl⟩
 · by_cases K:k≤p.1
   · have heq:(fun a:Fin k=>fun i=>X i ⟨a.1,by omega⟩) =
         (fun a:Fin k=>fun i=>g.1 i ⟨a.1,by omega⟩):=by
       ext a i;have L:(⟨a.1,by omega⟩:Fin 4)≠p:=fun e=>by have :=tU ot e;dsimp at this;omega
       simpa[L]using tV (d ⟨a.1,by omega⟩) i
     rwa[heq]
   · have A:q=0:=s.2.resolve_right K;rw[o1];intro c V
     have B:∑ a:Fin k,(if (⟨a.1,by omega⟩:Fin 4)=p then c a else 0) =c ⟨p.1,by omega⟩:=by
       rw[mw ⟨p.1,by omega⟩]
       · simp
       · intro a _ ha;have:(⟨a.1,by omega⟩:Fin 4)≠p:=
          fun e=>ha (nm (show a.1=p.1 from tU ot e));simp[this]
       · intro h;exact absurd (mj _) h
     have D:∑ a:Fin k,(c a+if a=⟨0,by omega⟩ then z*c ⟨p.1,by omega⟩ else 0) •
          (fun i=>g.1 i ⟨a.1,by omega⟩)=0:=by
       rw[<-V];simp_rw[d,A,smul_add,mq,add_smul,mq];congr 1
       simp only[ite_smul,zero_smul,pC,mj,↓reduceIte]
       have:∑ x:Fin k,(if (⟨x.1,by omega⟩:Fin 4)=p then c x•z•(fun i=>g.1 i 0)
          else 0)=(z*c ⟨p.1,by omega⟩)•(fun i=>g.1 i 0):=by
         have W:∀x:Fin k,(if (⟨x.1,by omega⟩:Fin 4)=p then c x•z•(fun i=>g.1 i 0) else 0) =
           ((if (⟨x.1,by omega⟩:Fin 4)=p then c x else 0)*z)•(fun i=>g.1 i 0):=
          fun x=>by split_ifs<;>simp[smul_smul]
         simp_rw[W,<-te,<-mN,B,mul_comm]
       change (z*c ⟨p.1,by omega⟩)•(fun i=>g.1 i 0)=_
       rw[<-this];exact u3 fun x _=>by split_ifs<;>simp
     have t:=o1.mp w _ D;have N:c ⟨p.1,by omega⟩=0:=by
       have y:(⟨p.1,by omega⟩:Fin k)≠⟨0,by omega⟩:=
         fun e=>G (nm (show(0:Fin 4).1=p.1 from(tU ot e).symm))
       simpa[y]using t ⟨p.1,by omega⟩
     intro a;simpa[N]using t a
 · change n9 ℂ _=n9 ℂ _;apply le_antisymm<;>rw[pD]<;>rintro _ ⟨a,rfl⟩
   · dsimp only;rw[d];refine rc _ (mM ⟨a,rfl⟩) ?_
     split_ifs with l
     · have P:q.1< k:=lt_of_lt_of_le s.1 (l ▸ Nat.le_of_lt a.2);exact ny _ _ (mM ⟨⟨q.1,P⟩,rfl⟩)
     · simp
   · by_cases l:(⟨a.1,by omega⟩:Fin 4)=p
     · have A:q=0:=s.2.resolve_right (by rw[<-l];exact not_le.mpr a.2)
       have Q:(fun i=>g.1 i 0)=(fun i=>X i 0):=tU id S.symm
       have heq:(fun i=>g.1 i ⟨a.1,by omega⟩) =(fun i=>X i ⟨a.1,by omega⟩)-z•(fun i=>X i 0):=by
         rw[d,if_pos l,A,<-Q,add_sub_cancel_right]
       dsimp only;rw[heq];exact sx _ (mM ⟨a,rfl⟩) (ny _ _ (mM ⟨⟨0,by omega⟩,rfl⟩))
     · have heq:=d ⟨a.1,by omega⟩;rw[if_neg l,zero_smul,add_zero]at heq
       dsimp only;rw[<-heq];exact mM ⟨a,rfl⟩
private lemma eB {k N:ℕ} (hk:k=2∨k=3) (T:1≤k) (D:k≤4)
  {f:PartialFlag k->ProjSpace N} (_:IsRegularMorphism f) (g:U4)
  {P:Fin (N+1)->tN (Fin 4 ⊕ PluckerIdx k) ℂ}
  (bu:(fun j=>nd (op (de g.1) (dJ k D g.1)) (P j))≠0)
  (ab:∀(y:PartialFlag k) (v:Fin 4->ℂ) (p:PluckerIdx k->ℂ),IsFlagRep y v p->
    ∀hw:(fun j=>nd (op v p) (P j))≠0,f y=Projectivization.mk ℂ (fun j=>nd (op v p) (P j)) hw)
  (m:Fin 5) :
  let r:=a8 k m;let A:=cs T D f;let e:Fin (N+1)->ℂ:=fun j=>nd (op (de g.1) (dJ k D g.1)) (P j)
  let E:Matrix (Fin 4) (Fin 4) ℂ:=mA (J r).1 (J r).2 1
  let Z:Fin (N+1)->ℂ:=fun j=>deriv (fun z:ℂ=>
    nd (op (de (g.1*(1+z•E))) (dJ k D (g.1*(1+z•E)))) (P j)) 0
  let o:ℝ:=∑ l,mY (e l)
  (∀t w,bU T D f r g t w =((o:ℂ)⁻¹*((1-A g).mulVec Z) t)*star (e w)) ∧
  (1-A g)*O (aN r) A g*A g =I•bU T D f r g:=by
 intro r A e E Z o;let F:Matrix (Fin 4) (Fin 4) ℂ:=mA (J r).2 (J r).1 1
 let W:Matrix (Fin 4) (Fin 4) ℂ->Fin (N+1)->ℂ:=fun X j=>nd (op (de X) (dJ k D X)) (P j)
 have K:∀j,ContDiff ℝ ⊤ (fun X=>W X j):=fun j=>dV D (P j)
 have d1:A g=ay e:=by simp only[A,cs,ab _ _ _ (dD T D g) bu,dR];rfl
 have ft:(o:ℂ)≠0:=nf.mpr (u1 (cr bu))
 have a3:∀(u:ℝ->Fin (N+1)->ℂ) (H:Fin (N+1)->ℂ),u 0=e->(∀j,HasDerivAt (fun s=>u s j) (H j) 0)->
    ∀t w,((1-A g) *oe (fun a b=>deriv (fun s=>ay (u s) a b) 0)*A g) t w =
      ((o:ℂ)⁻¹*((1-A g).mulVec H) t)*star (e w):=by
  intro u H cf ck t w;let S:ℝ->ℝ:=fun s=>∑ l,mY (u s l);have e1:S 0=o:=by simp[S,o,cf]
  have g5:HasDerivAt S (∑ l,(2*(e l).re*(H l).re+2*(e l).im*(H l).im)) 0:=by
    have df:∀l:Fin (N+1),HasDerivAt (fun s=>mY (u s l))
        (2*(e l).re*(H l).re+2*(e l).im*(H l).im) 0:=fun l=>by
      have g0:HasDerivAt (fun s=>(u s l).re) (H l).re 0:=pU.hasFDerivAt.comp_hasDerivAt 0 (ck l)
      have g1:HasDerivAt (fun s=>(u s l).im) (H l).im 0:=ra.hasFDerivAt.comp_hasDerivAt 0 (ck l)
      have ge:HasDerivAt (fun s=>(u s l).re*(u s l).re+(u s l).im*(u s l).im)
          ((H l).re*(e l).re+(e l).re*(H l).re +((H l).im*(e l).im+(e l).im*(H l).im)) 0:=by
        have hm:=(g0.mul g0).add (g1.mul g1);rw[cf]at hm;exact hm
      have heq:(fun s=>mY (u s l)) =(fun s=>(u s l).re*(u s l).re+(u s l).im*(u s l).im):=
        funext fun s=>sw (u s l)
      rw[heq];convert ge using 1;ring
    exact mX fun l _=>df l
  set S':ℝ:=∑ l,(2*(e l).re*(H l).re+2*(e l).im*(H l).im)
  have ea:HasDerivAt (fun s=>((S s:ℂ))⁻¹) ((-(S'/o^2):ℝ):ℂ) 0:=by
    have hr:HasDerivAt (fun s=>(S s)⁻¹) (-S'/o^2) 0:=by
      have hi:=g5.inv (by rw[e1];exact u1 (cr bu))
      rw[e1]at hi;exact hi
    have hc:=nn.hasFDerivAt.comp_hasDerivAt 0 hr
    simpa only[mT,Complex.ofRealCLM_apply,Complex.ofReal_inv,neg_div]using hc
  have eb:∀a b,deriv (fun s=>ay (u s) a b) 0 =((-(S'/o^2):ℝ):ℂ)*(e a*star (e b)) +
      (o:ℂ)⁻¹*(H a*star (e b)+e a*star (H b)):=fun a b=>by
    have go:HasDerivAt (fun s=>star (u s b)) (star (H b)) 0:=
      (oB.toContinuousLinearMap:ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 (ck b)
    have gt:HasDerivAt (fun s=>u s a*star (u s b)) (H a*star (e b)+e a*star (H b)) 0:=by
      have hm:=(ck a).mul go;rw[cf]at hm;exact hm
    have ec:HasDerivAt (fun s=>((S s:ℂ))⁻¹*(u s a*star (u s b)))
        (((-(S'/o^2):ℝ):ℂ)*(e a*star (e b)) +(o:ℂ)⁻¹*(H a*star (e b)+e a*star (H b))) 0:=by
      have hm:=ea.mul gt;rw[e1,cf]at hm;exact hm
    have es:(fun s=>ay (u s) a b) =(fun s=>((S s:ℂ))⁻¹*(u s a*star (u s b))):=by ext s;simp[ay,S]
    rw[es];exact ec.deriv
  have Y:(∑ c,(mY (e c):ℂ))=(o:ℂ):=by simp[o]
  have dg:∀a,∑ c,(1-A g) a c*e c=0:=fun a=>by
    simp only[d1,ay,mC,n7,mH,nO,tW,sub_mul,mK,Y]
    have h1:∑ c,(if a=c then (1:ℂ) else 0)*e c=e a:=by simp
    have h2:∑ c,(o:ℂ)⁻¹*(e a*star (e c))*e c =(o:ℂ)⁻¹*e a*(o:ℂ):=by
      rw[<-Y,md];refine u3 fun c _=>by have e2:e c*star (e c)=(mY (e c):ℂ):=nP (e c);rw[<-e2];ring
    rw[h1,h2];field_simp[ft];ring
  have dm:∀b,∑ d,star (e d)*A g d b=star (e b):=fun b=>by
    simp only[d1,ay,mH,nO,tW,Y]
    calc ∑ d,star (e d)*((o:ℂ)⁻¹*(e d*star (e b)))
        = (o:ℂ)⁻¹*star (e b)*(o:ℂ):=by
          rw[<-Y,md];refine u3 fun d _=>by
            have e2:e d*star (e d)=(mY (e d):ℂ):=nP (e d);rw[<-e2];ring
      _ = star (e b):=by field_simp[ft]
  simp only[mc,nO,eb,oU,dotProduct]
  calc ∑ d,(∑ c,(1-A g) t c *
          (((-(S'/o^2):ℝ):ℂ)*(e c*star (e d)) +(o:ℂ)⁻¹*(H c*star (e d)+e c*star (H d))))*A g d w
      = ((-(S'/o^2):ℝ):ℂ)*(∑ c,(1-A g) t c*e c) *(∑ d,star (e d)*A g d w) +
        (o:ℂ)⁻¹*(∑ c,(1-A g) t c*H c)*(∑ d,star (e d)*A g d w) +
        (o:ℂ)⁻¹*(∑ c,(1-A g) t c*e c)*(∑ d,star (H d)*A g d w):=by
        simp only[md,mN];rw[<-mq,<-mq];refine u3 fun d _=> ?_
        simp only[<-mq];refine u3 fun c _=>by ring
    _ = _:=by rw[dg,dm];ring
 have c2:∀j,HasDerivAt (fun z:ℂ=>W (g.1*(1+z•E)) j) (Z j) 0:=fun j=>
  (dn D (P j) (fun z=>g.1*(1+z•E)) fun a b=>by
    simp only[oy,oX,o9,mJ,mH,tW]
    exact(differentiable_const _).add (differentiable_id.mul_const _)).differentiableAt.hasDerivAt
 have a1:∀(c:ℂ) (j:Fin (N+1)),fderiv ℝ (fun X=>W X j) g.1 (g.1*(c•E))=c*Z j:=fun c j=>by
  have h1:HasDerivAt (fun s:ℝ=>W (g.1*(1+((s:ℂ)*c)•E)) j) (c*Z j) 0:=by
    have h0:HasDerivAt (fun z:ℂ=>W (g.1*(1+z•E)) j) (Z j) ((0:ℂ)*c):=by
      simpa only[zero_mul]using c2 j
    have ev:=(h0.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).mul_const c)).comp_ofReal
    simpa only[mT,one_mul,mul_comm (Z j) c]using ev
  have h2:HasDerivAt (fun s:ℝ=>W (g.1*(1+((s:ℂ)*c)•E)) j)
      (fderiv ℝ (fun X=>W X j) g.1 (g.1*(c•E))) 0:=by
    have ar:HasDerivAt (fun s:ℝ=>g.1+s•(g.1*(c•E))) (g.1*(c•E)) 0:=by
      have h:=((hasDerivAt_id' (0:ℝ)).smul_const (g.1*(c•E))).const_add g.1;rw[one_smul]at h;exact h
    have heq:∀s:ℝ,g.1*(1+((s:ℂ)*c)•E)=g.1+s•(g.1*(c•E)):=fun s=>by ext a b;simp[oy,mD,mul_assoc]
    simp_rw[heq];have U:=((K j).differentiable (by simp)).differentiableAt (x:=g.1).hasFDerivAt
    have c1:g.1+(0:ℝ)•(g.1*(c•E))=g.1:=by rw[zero_smul,add_zero]
    rw[<-c1]at U;have au:=U.comp_hasDerivAt (0:ℝ) ar;rwa[c1]at au
  exact h2.unique h1
 have a2:∀(c:ℂ) (t w:Fin (N+1)),((1-A g)*oe (fun a b=>deriv (fun s:ℝ=>
      ay (W (g.1+s•(g.1*(c•F)))) a b) 0)*A g) t w=0:=by
  intro c t w
  have Q:Continuous (fun s:ℝ=>W (g.1+s•(g.1*(c•F)))):=continuous_pi fun j=>(K j).continuous.comp
      (continuous_const.add (continuous_id.smul tS))
  have e3:∀ᶠ s:ℝ in nhds 0,W (g.1+s•(g.1*(c•F)))≠0:=
    Q.continuousAt.eventually_ne (by simpa[W]using bu)
  have c3:∀a b,deriv (fun s:ℝ=>ay (W (g.1+s•(g.1*(c•F)))) a b) 0=0:=fun a b=>by
      have be:(fun s:ℝ=>ay (W (g.1+s•(g.1*(c•F)))) a b) =ᶠ[nhds 0]
          fun _=>A g a b:=e3.mono fun s hs=>by
        have f1:g.1+s•(g.1*(c•F))=g.1*(1+((s:ℂ)*c)•F):=by ext x y;simp[oy,mD,mul_assoc]
        have f2:=hJ hk m g _ ((s:ℂ)*c) f1 T D;have h3:=ab _ _ _ f2 hs;simp only[A,cs,h3,dR];rfl
      rw[be.deriv_eq,deriv_const]
  have h4:oe (fun a b=>deriv (fun s:ℝ=>ay (W (g.1+s•(g.1*(c•F)))) a b) 0)=0:=qJ c3
  rw[h4,mul_zero,zero_mul,oz]
 have g2:∀(ξ:aa) (G B:ℂ),ξ.1=G•E+B•F->∀t w,((1-A g)*O ξ A g*A g) t w =
      ((o:ℂ)⁻¹*((1-A g).mulVec (G•Z)) t)*star (e w):=by
  intro ξ G B h5 t w
  have fn:∀a b,O ξ A g a b =deriv (fun s:ℝ=>ay (W (ah g ξ s).1) a b) 0:=fun a b=>by
    have Q:Continuous (fun s:ℝ=>W (ah g ξ s).1):=continuous_pi fun j=>(K j).continuous.comp
        (continuous_subtype_val.comp (dP g ξ))
    have e3:∀ᶠ s:ℝ in nhds 0,W (ah g ξ s).1≠0:=Q.continuousAt.eventually_ne (by simpa[aO,W]using bu)
    have be:(fun s:ℝ=>A (ah g ξ s) a b) =ᶠ[nhds 0]
        (fun s:ℝ=>ay (W (ah g ξ s).1) a b):=e3.mono fun s hs=>by
      simp only[A,cs,ab _ _ _ (dD T D _) hs,dR];rfl
    exact be.deriv_eq
  let V:Fin (N+1)->ℂ:=fun j=>fderiv ℝ (fun X=>W X j) g.1 (g.1*(B•F))
  have h6:∀j,HasDerivAt (fun s:ℝ=>W (g.1+s•(g.1*(B•F))) j) (V j) 0:=fun j=>by
      have ar:HasDerivAt (fun s:ℝ=>g.1+s•(g.1*(B•F))) (g.1*(B•F)) 0:=by
        have h:=((hasDerivAt_id' (0:ℝ)).smul_const (g.1*(B•F))).const_add g.1
        rw[one_smul]at h;exact h
      have U:=((K j).differentiable (by simp)).differentiableAt (x:=g.1).hasFDerivAt
      have c1:g.1+(0:ℝ)•(g.1*(B•F))=g.1:=by rw[zero_smul,add_zero]
      rw[<-c1]at U;have au:=U.comp_hasDerivAt (0:ℝ) ar;rwa[c1]at au
  have h7:((o:ℂ)⁻¹*((1-A g).mulVec V) t)*star (e w)=0:=by
    rw[<-a3 (fun s=>W (g.1+s•(g.1*(B•F)))) V (by simp[e,W]) h6 t w];exact a2 B t w
  have fp:∀j,HasDerivAt (fun s:ℝ=>W (ah g ξ s).1 j) (G*Z j+V j) 0:=fun j=>by
      have h9:HasDerivAt (fun s:ℝ=>(ah g ξ s).1) (g.1*ξ.1) 0:=by simpa[aO]using bD g ξ 0
      have U:HasFDerivAt (fun X=>W X j) (fderiv ℝ (fun X=>W X j) g.1) (ah g ξ 0).1:=by
        rw[aO];exact((K j).differentiable (by simp)).differentiableAt.hasFDerivAt (x:=g.1)
      have h1:HasDerivAt (fun s:ℝ=>W (ah g ξ s).1 j) (fderiv ℝ (fun X=>W X j) g.1 (g.1*ξ.1)) 0:=by
        change HasDerivAt ((fun X=>W X j)∘fun s:ℝ=>(ah g ξ s).1) _ 0;exact rp 0 U h9
      have h2:fderiv ℝ (fun X=>W X j) g.1 (g.1*ξ.1)=G*Z j+V j:=by rw[h5,mul_add,map_add,a1 G j]
      rwa[h2]at h1
  have ha:O ξ A g =oe (fun a b=>deriv (fun s=>ay (W (ah g ξ s).1) a b) 0):=qJ fn
  have e0:∀j,HasDerivAt (fun s:ℝ=>W (ah g ξ s).1 j) ((G•Z+V) j) 0:=
    fun j=>by dsimp only[nv,mU,tW];exact fp j
  rw[ha,a3 (fun s=>W (ah g ξ s).1) (G•Z+V) (by simp[aO,e,W]) e0 t w,Matrix.mulVec_add,nv]
  linear_combination h7
 have he:=g2 (af r) 1 (-1) (by simp[af,E,F,sub_eq_add_neg]);have hb:=g2 (aN r) I I (by simp[aN,E,F])
 refine⟨fun t w=>by simpa[bU,one_smul]using he t w,qJ fun t w=> ?_⟩
 rw[hb t w,mH,tW,show bU T D f r g t w=_ from by simpa[bU,one_smul]using he t w,sR,mU,tW]
 change ((o:ℂ)⁻¹*(I*((1-A g).mulVec Z) t))*star (e w) =I*(((o:ℂ)⁻¹*((1-A g).mulVec Z) t)*star (e w))
 ring
private lemma kN {k N:ℕ} (hk:k=2∨k=3) (Q:1≤k) (E:k≤4)
  {f:PartialFlag k->ProjSpace N} (hf:IsProjectiveEmbedding f)
  (g:U4) (v:Fin 4 × Fin 4->ℂ)
  (hv:(fQ k g).mulVec v=v)
  (ho:(jd Q E f g).mulVec v=0):v=0:=by
 let PL:=cs Q E f;let PQ:U4->Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=fun h=>1-PL h;let B:=jd Q E f
 have K:∀(a b:Fin 4),∑ x:Fin 4,star (g.1 x a)*g.1 x b=if a=b then 1 else 0:=fun a b=>by
  have :=tV (tV (bs g) a) b;simpa[mc,n7]using this
 have a3:∀{m₁ m₂:Fin 5},m₁≠m₂->J (a8 k m₁)≠J (a8 k m₂):=fun H e=>H (fd (fo e))
 let coeff:Fin 5->ℂ:=fun m=>∑ d:Fin 4 × Fin 4,star (g.1 d.1 (J (a8 k m)).1) *
      g.1 d.2 (J (a8 k m)).2*v d
 suffices hc0:∀m:Fin 5,coeff m=0 by
  rw[<-hv];ext ⟨G,D⟩;simp only[fQ,oU,dotProduct,oI,cZ,aQ,cq,p8,mN,qH];rw[mE];refine mz fun m _=> ?_
  have:∑ d:Fin 4 × Fin 4,g.1 G (J (a8 k m)).1 *star (g.1 d.1 (J (a8 k m)).1) *
        (g.1 d.2 (J (a8 k m)).2 *star (g.1 D (J (a8 k m)).2))*v d =
      g.1 G (J (a8 k m)).1 *star (g.1 D (J (a8 k m)).2)*coeff m:=by
    simp only[coeff,md];refine u3 fun d _=>by ring
  rw[this,hc0 m,mul_zero]
 let o:Matrix (Fin 4) (Fin 4) ℂ:=∑ m:Fin 5,coeff m•mA (J (a8 k m)).1 (J (a8 k m)).2 1
 let A:Matrix (Fin 4) (Fin 4) ℂ:=g.1*o*g.1ᴴ;have fp:∀a b:Fin 4,a≤b->o a b=0:=fun a b hq=>by
  simp only[o,oI,mH,mF,tW];refine mz fun m _=> ?_
  have hr:(J (a8 k m)).2<(J (a8 k m)).1:=by
    have hw:∀r:Fin 6,(J r).2<(J r).1:=fun r=>by fin_cases r<;>simp[J]
    exact hw _
  have H:¬((J (a8 k m)).1=a∧(J (a8 k m)).2=b):=fun⟨h1,h2⟩=>not_lt_of_ge hq (h1 ▸ h2 ▸ hr)
  rw[if_neg H,mul_zero]
 have be:o^4=0:=by
  have Z:∀(n:ℕ) (a b:Fin 4),a.1< b.1+n->(o^n) a b=0:=fun n=>by
    induction n with
    | zero=>
      intro a b h;have H:a≠b:=fun e=>by subst e;omega
      rw[pow_zero,sJ H]
    | succ n ih=>
      intro a b h;rw[pow_succ,mc];refine mz fun x _=> ?_
      by_cases hx:a.1< x.1+n
      · rw[ih a x hx,zero_mul]
      · rw[fp x b (show x≤b by change x.1≤b.1;omega),mul_zero]
  ext a b;exact Z 4 a b (by omega)
 have e2:∀t:ℂ,(1+t•A) *(1-t•A+t^2•A^2-t^3•A^3)=1:=fun t=>by
  have hy:A^4=0:=by
    have hp:∀n:ℕ,A^(n+1)=g.1*o^(n+1)*g.1ᴴ:=fun n=>by
      induction n with
      | zero=>simp[A]
      | succ n ih=>
        rw[pow_succ,ih,pow_succ]
        calc g.1*o^(n+1)*g.1ᴴ*(g.1*o*g.1ᴴ)
            = g.1*o^(n+1)*(g.1ᴴ*g.1)*o*g.1ᴴ:=by simp only[mg]
          _ = g.1*(o^(n+1)*o)*g.1ᴴ:=by
              rw[bs g];simp only[oX,mg]
    rw[hp 3,be];simp
  have h2:A*A=A^2:=(sq A).symm;have h3:A*A^2=A^3:=(pow_succ' A 2).symm
  have h4:A*A^3=A^4:=(pow_succ' A 3).symm
  calc (1+t•A)*(1-t•A+t^2•A^2-t^3•A^3)
      = 1-t^4•A^4:=by
        simp only[add_mul,mul_add,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h2,h3,h4]
        ext i j;simp only[mJ,mC,mH,tW];ring
    _ = 1:=by rw[hy,smul_zero,sub_zero]
 have c3:∀t:ℂ,p5 (oJ (1+t•A)):=fun t ft g0 he=>by
  have hz:(1+t•A).mulVec ft=(1+t•A).mulVec g0:=he;have h:=tU (oU (1-t•A+t^2•A^2-t^3•A^3)) hz
  have h2:(1-t•A+t^2•A^2-t^3•A^3)*(1+t•A)=1:=mul_eq_one_comm.mp (e2 t);rwa[sz,sz,h2,ro,ro]at h
 have V:∀(t:ℂ) (U:Submodule ℂ (Fin 4->ℂ)),ti ℂ (pM (oJ (1+t•A)) U)=ti ℂ U:=fun t U=>by
    have g1:pM (oJ (1+t•A)) U =LinearMap.range ((oJ (1+t•A)).comp U.subtype):=by ext;simp
    rw[g1]
    exact(LinearEquiv.ofInjective ((oJ (1+t•A)).comp U.subtype)
      ((c3 t).comp Subtype.val_injective)).finrank_eq.symm
 let x:=bG k Q E g
 let γ:ℂ->PartialFlag k:=fun t=>⟨(pM (oJ (1+t•A)) x.1.1,
    pM (oJ (1+t•A)) x.1.2),
    ⟨(V t x.1.1).trans x.2.1,(V t x.1.2).trans x.2.2.1,Submodule.map_mono x.2.2.2⟩⟩
 rcases e6 Q E hf.1 g with⟨_,_,P,_,H,a2⟩
 let W:Matrix (Fin 4) (Fin 4) ℂ->Fin (N+1)->ℂ:=fun X j=>nd (op (de X) (dJ k E X)) (P j);let w:=W g.1
 let w':Fin (N+1)->ℂ:=fun j=>deriv (fun t:ℂ=>W (g.1*(1+t•o)) j) 0;have g2:(PQ g).mulVec w'=0:=by
  obtain⟨D,e3⟩:∃D,w D≠0:=pa.mp H
  let ev:Fin 5->Fin (N+1)->ℂ:=fun m j=>deriv (fun z:ℂ=>W (g.1*(1+z•mA
      (J (a8 k m)).1 (J (a8 k m)).2 1)) j) 0
  have bu:w'=∑ m:Fin 5,coeff m•ev m:=by
    ext j;have g3:ContDiff ℝ ⊤ (fun X=>W X j):=dV E (P j)
    have Y:∀M:Matrix (Fin 4) (Fin 4) ℂ,deriv (fun z:ℂ=>W (g.1*(1+z•M)) j) 0 =
          fderiv ℝ (fun X=>W X j) g.1 (g.1*M):=fun M=>by
      have f1:HasDerivAt (fun z:ℂ=>W (g.1*(1+z•M)) j) (deriv (fun z:ℂ=>W (g.1*(1+z•M)) j) 0) 0:=
        (dn E (P j) (fun z=>g.1*(1+z•M)) fun a b=>by
          simp only[oy,oX,o9,mJ,mH,tW]
          exact(differentiable_const _).add
            (differentiable_id.mul_const _)).differentiableAt.hasDerivAt
      have i1:HasDerivAt (fun s:ℝ=>W (g.1*(1+(s:ℂ)•M)) j)
          (deriv (fun z:ℂ=>W (g.1*(1+z•M)) j) 0) 0:=by
        simpa only[mT]using f1.comp_ofReal
      have i2:HasDerivAt (fun s:ℝ=>W (g.1*(1+(s:ℂ)•M)) j)
          (fderiv ℝ (fun X=>W X j) g.1 (g.1*M)) 0:=by
        have g4:HasDerivAt (fun s:ℝ=>g.1+s•(g.1*M)) (g.1*M) 0:=by
          have h:=((hasDerivAt_id' (0:ℝ)).smul_const (g.1*M)).const_add g.1;rw[one_smul]at h;exact h
        have heq:∀s:ℝ,g.1*(1+(s:ℂ)•M)=g.1+s•(g.1*M):=fun s=>by ext a b;simp[oy,mD]
        simp_rw[heq];have h9:=(g3.differentiable (by simp)).differentiableAt (x:=g.1).hasFDerivAt
        have ha:g.1+(0:ℝ)•(g.1*M)=g.1:=by rw[zero_smul,add_zero]
        rw[<-ha]at h9;have g5:=h9.comp_hasDerivAt (0:ℝ) g4;rwa[ha]at g5
      exact i1.unique i2
    have e4:∀(c:ℂ) (M:Matrix (Fin 4) (Fin 4) ℂ),fderiv ℝ (fun X=>W X j) g.1 (g.1*(c•M)) =
          c*deriv (fun z:ℂ=>W (g.1*(1+z•M)) j) 0:=fun c M=>by
      rw[<-Y (c•M)]
      have f1:HasDerivAt (fun z:ℂ=>W (g.1*(1+z•M)) j)
          (deriv (fun z:ℂ=>W (g.1*(1+z•M)) j) 0) ((0:ℂ)*c):=by
        simpa only[zero_mul]using (dn E (P j) (fun z=>g.1*(1+z•M)) fun a b=>by
            simp only[oy,oX,o9,mJ,mH,tW]
            exact(differentiable_const _).add
              (differentiable_id.mul_const _)).differentiableAt.hasDerivAt
      have hc:HasDerivAt (fun z:ℂ=>z*c) c 0:=by
        simpa only[one_mul]using(hasDerivAt_id' (0:ℂ)).mul_const c
      have df:HasDerivAt (fun z:ℂ=>W (g.1*(1+z•(c•M))) j)
          (deriv (fun z:ℂ=>W (g.1*(1+z•M)) j) 0*c) 0:=by
        simpa only[mT,smul_smul]using f1.comp (0:ℂ) hc
      rw[mul_comm];exact df.deriv
    simp only[w',ev,ry,mU,tW,Y o,o,rQ,map_sum,e4]
  ext G;have h0:∑ d,jd Q E f g (G,D) d*v d=0:=tV ho (G,D);dsimp only[jd]at h0;simp_rw[mN]at h0
  rw[mE]at h0;have hb:∑ m:Fin 5,bU Q E f (a8 k m) g G D*coeff m=0:=by
    rw[<-h0];refine u3 fun m _=> ?_
    simp only[coeff,md];refine u3 fun d _=>by ring
  have ia:∀m,bU Q E f (a8 k m) g G D =(((∑ l,mY (w l):ℝ):ℂ)⁻¹*((PQ g).mulVec (ev m)) G) *
        star (w D):=fun m=>(eB hk Q E hf.1 g H a2 m).1 G D
  simp_rw[ia]at hb;have ge:(((∑ l,mY (w l):ℝ):ℂ)⁻¹*star (w D)) *((PQ g).mulVec w') G=0:=by
    rw[bu,Matrix.mulVec_sum,ry,md,<-hb];refine u3 fun m _=>by rw[sR,mU,tW];ring
  have ib:((∑ l,mY (w l):ℝ):ℂ)⁻¹*star (w D)≠0:=mul_ne_zero (inv_ne_zero (nf.mpr (u1 (cr H))))
      (star_ne_zero.mpr e3)
  exact(mul_eq_zero.mp ge).resolve_left ib
 have ab:∃hd:ℂ,w'=hd•w:=by
  have h1:w'=(PL g).mulVec w':=by have :=g2;simp only[PQ,sX,ro,sub_eq_zero]at this;exact this
  have go:PL g=ay w:=by simp only[PL,cs,a2 _ _ _ (dD Q E g) H,dR];rfl
  refine⟨((∑ l,(mY (w l):ℂ)))⁻¹*∑ m,star (w m)*w' m,?_⟩
  ext i;conv_lhs=>rw[h1]
  simp only[go,ay,oU,dotProduct,mH,nO,mU,tW,md,mN];exact u3 fun m _=>by ring
 rcases ab with⟨hd,gt⟩
 have c1:∀y:Fin (N+1),(f x).rep y≠0->
    ∀j:Fin (N+1),deriv (fun t:ℂ=>affineCoords y (f (γ t)) j) 0=0:=by
  intro y ea j;have ic:f x=Projectivization.mk ℂ w H:=a2 x _ _ (dD Q E g) H;have a1:w y≠0:=by
    have f2:Projectivization.mk ℂ (f x).rep (nB _) =Projectivization.mk ℂ w H:=(oO _).trans ic
    rcases (oQ ℂ _ _ _ _).mp f2 with⟨u,hu⟩;intro h0;apply ea;rw[<-hu];simp[h0]
  have S:∀l,HasDerivAt (fun t:ℂ=>W (g.1*(1+t•o)) l) (w' l) 0:=fun l=>
    (dn E (P l) (fun t=>g.1*(1+t•o)) fun a b=>by
      simp only[oy,oX,o9,mJ,mH,tW]
      exact(differentiable_const _).add
        (differentiable_id.mul_const _)).differentiableAt.hasDerivAt
  have iv:∀ᶠ t:ℂ in nhds 0,W (g.1*(1+t•o)) y≠0:=
    (S y).continuousAt.eventually_ne (by simpa[w]using a1)
  have c2:(fun t:ℂ=>affineCoords y (f (γ t)) j) =ᶠ[nhds 0]
      (fun t:ℂ=>(W (g.1*(1+t•o)) y)⁻¹*W (g.1*(1+t•o)) j):=
    iv.mono fun t ht=>by
      have ck:W (g.1*(1+t•o))≠0:=fun h0=>ht (tV h0 y);have h5:(1+t•A)*g.1=g.1*(1+t•o):=by
        calc (1+t•A)*g.1=g.1+t•(g.1*o*(g.1ᴴ*g.1)):=by
              simp only[A,tl,Matrix.one_mul,smul_mul_assoc,mg]
          _ = g.1*(1+t•o):=by
              rw[bs g,oX,oy,oX,mul_smul_comm]
      have dg:IsFlagRep (γ t) (de (g.1*(1+t•o))) (dJ k E (g.1*(1+t•o))):=by
        rw[<-h5];let L:=oJ (1+t•A);have hg:=(eP E g).map' L (LinearMap.ker_eq_bot.mpr (c3 t))
        have k1:de ((1+t•A)*g.1)≠0:=by have :=hg.ne_zero ⟨0,by omega⟩;exact this
        refine⟨k1,?_,fun m:Fin k=>fun i=>((1+t•A)*g.1) i ⟨m.1,by omega⟩,hg,?_,rfl⟩
        · change n9 ℂ {L (fun i=>g.1 i 0)} =pM L (n9 ℂ {fun i=>g.1 i 0});rw[ss,Set.image_singleton]
        · change n9 ℂ (py fun m:Fin k=>L (fun i=>g.1 i ⟨m.1,by omega⟩)) =
            pM L (n9 ℂ (py fun m:Fin k=>fun i=>g.1 i ⟨m.1,by omega⟩))
          rw[ss,<-Set.range_comp];rfl
      have h6:=a2 (γ t) _ _ dg ck
      have f2:Projectivization.mk ℂ (f (γ t)).rep (nB _) =
          Projectivization.mk ℂ (W (g.1*(1+t•o))) ck:=
        (oO _).trans h6
      rcases (oQ ℂ _ _ _ _).mp f2 with⟨u,hu⟩
      simp only[affineCoords,<-hu,oY,mU,tW,_root_.mul_inv_rev];have k2:(u:ℂ)≠0:=u.ne_zero
      field_simp[k2,ht]
  rw[c2.deriv_eq]
  have eb:deriv (fun t:ℂ=>(W (g.1*(1+t•o)) y)⁻¹ *W (g.1*(1+t•o)) j) 0 =
      -(w' y/w y^2)*w j+(w y)⁻¹*w' j:=by
    have T:W (g.1*(1+(0:ℂ)•o))=w:=by simp[w]
    have ec:HasDerivAt (fun t:ℂ=>(W (g.1*(1+t•o)) y)⁻¹) (-w' y/w y^2) 0:=by
      have hi:=(S y).inv (by rw[T];exact a1)
      rw[T]at hi;exact hi
    have hm:=ec.mul (S j);rw[T,neg_div]at hm;exact hm.deriv
  rw[eb,gt,mU,mU,tW,tW];field_simp[a1];ring
 rcases hf.2.2 x A γ (mh fun _=>⟨rfl,rfl⟩) c1 with⟨ka,kb⟩
 have dm:∀q:Fin 4,A.mulVec (fun i=>g.1 i q) =fun i=>∑ a:Fin 4,o a q*g.1 i a:=fun q=>by
  have h7:A*g.1=g.1*o:=by simp[A,mg,bs g]
  ext i;have h1:=tV (tV h7 i) q;simp only[mc]at h1;rw[oU,dotProduct,h1]
  exact u3 fun a _=>mul_comm _ _
 have ar:∀p q:Fin 4,(q=0∧1≤p.1)∨(q.1< k∧k≤p.1)->o p q=0:=by
  intro p q es;have hL:∀r:Fin 4,∑ i,star (g.1 i p)*A.mulVec (fun i=>g.1 i r) i=o p r:=fun r=>by
      simp_rw[dm r,md];rw[mE]
      have hs:∑ a,∑ i,star (g.1 i p)*(o a r*g.1 i a) =∑ a,o a r*(∑ i,star (g.1 i p)*g.1 i a):=
        u3 fun a _=>by rw[md];exact u3 fun i _=>by ring
      rw[hs];simp_rw[K];simp
  rcases es with⟨rfl,n1⟩ | ⟨kp,n2⟩
  · have d1:=ka _ (mM rfl);rcases pV.mp d1 with⟨c,hc⟩
    have d2:∑ i,star (g.1 i p)*A.mulVec (fun i=>g.1 i 0) i =c*∑ i,star (g.1 i p)*g.1 i 0:=by
      rw[md];refine u3 fun i _=> ?_
      rw[<-tV hc i,mU,tW];ring
    have kv:p≠0:=fun e=>by subst e;omega
    rw[hL 0,K,if_neg kv,mul_zero]at d2;exact d2
  · have d1:=kb _ (mM ⟨⟨q.1,kp⟩,rfl⟩);rcases pc.mp d1 with⟨cf,l1⟩;let c:Fin k->ℂ:=fun m=>cf m
    have hc:∑ m:Fin k,c m•(fun i=>g.1 i ⟨m.1,by omega⟩) =
        A.mulVec (fun i=>g.1 i q):=by simpa[c,qX]using l1
    have d2:∑ i,star (g.1 i p)*A.mulVec (fun i=>g.1 i q) i =
        ∑ m:Fin k,c m*∑ i,star (g.1 i p)*g.1 i ⟨m.1,by omega⟩:=by
      have h1:∀i,A.mulVec (fun i=>g.1 i q) i =∑ m:Fin k,c m*g.1 i ⟨m.1,by omega⟩:=fun i=>by
        have :=(tV hc i).symm;simpa only[ry,mU,tW]using this
      have Z:∑ i,star (g.1 i p)*A.mulVec (fun i=>g.1 i q) i =
          ∑ m:Fin k,∑ i,star (g.1 i p)*(c m*g.1 i ⟨m.1,by omega⟩):=by
        simp_rw[h1,md];exact mE
      rw[Z];refine u3 fun m _=> ?_
      rw[md];exact u3 fun i _=>by ring
    rw[hL q]at d2;rw[d2];refine mz fun m _=> ?_
    have l2:p≠⟨m.1,by omega⟩:=fun e=>by have :=tU ot e;dsimp at this;omega
    rw[K,if_neg l2,mul_zero]
 intro m;have heq:o (J (a8 k m)).1 (J (a8 k m)).2=coeff m:=by
  simp only[o,oI,mH,mF,tW];rw[mw m]
  · simp
  · intro m' _ H
    have:¬((J (a8 k m')).1=(J (a8 k m)).1 ∧(J (a8 k m')).2=(J (a8 k m)).2):=fun⟨a,b⟩=>a3 H (nQ a b)
    rw[if_neg this,mul_zero]
  · intro h;exact absurd (mj m) h
 rw[<-heq];apply ar;rcases hk with rfl|rfl<;>fin_cases m<;>simp[a8,J]
private lemma fF {k N:ℕ} (hk:k=2∨k=3) (w:1≤k) (z:k≤4)
  (f:PartialFlag k->ProjSpace N) (hf:IsProjectiveEmbedding f) :
  let D:=cs w z f;let PLt:=fun g=>(D g).transpose
  ∃PN:U4->Matrix (Fin (N+1) × Fin (N+1)) (Fin (N+1) × Fin (N+1)) ℂ,aD PN ∧
    (∀g,(PN g).trace=(N:ℂ)-5) ∧
    b1 (cn (b9 (aT PLt 1))^(N+1)) (aP 6 le_rfl (if k=2 then cN else cM)*aT PN):=by
 intro D PLt;rcases dX w z hf.1 with⟨K,ck⟩;let Y:U4->Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=fun g=>1-D g
 rcases gm K ck with⟨hg,g5,d1,bu⟩;rcases jV k with⟨ge,d2,c1⟩;let B:=jd w z f
 have a1:∀a b:Fin 4,ap (fun g:U4=>g.1 a b):=fun a b _=>
  ⟨fun X=>X a b,(fP a b).contDiff.contDiffAt,mh fun _=>rfl⟩
 have ec:∀c d,ap (fun g=>B g c d):=fun c d=>by
  refine ap.sum _ fun m _=> ?_
  set r:=a8 k m;have e1:ap (fun g=>bU w z f r g c.1 c.2):=by
    simp only[bU,mc,mC,n7];refine ap.sum _ fun b _=>(ap.sum _ fun a _=> ?_).lT (K.lY b c.2)
    exact((cF _).sub (K.lY c.1 a)).lT ((K.lY a b).lJ (af r))
  have go:ap (fun g=>star (g.1 d.1 (J r).1)):=
    (a1 d.1 (J r).1).lq (oB.toContinuousLinearMap:ℂ →L[ℝ] ℂ)
  exact e1.lT (go.lT (a1 d.2 (J r).2))
 have gt:∀t∈T4,∀g,B (g*t)=B g:=fun t ht g=>by
  rcases e6 w z hf.1 g with⟨_,_,P,_,au,es⟩;ext c d;simp only[B,jd];refine u3 fun m _=> ?_
  set r:=a8 k m;set p:=(J r).1;set q:=(J r).2
  have g1:∀(a b:Fin 4),(g*t).1 a b=g.1 a b*t.1 b b:=fun a b=>by
    change ∑ x,g.1 a x*t.1 x b=_;rw[mw b]
    · intro x _ e2;rw[ht x b e2,mul_zero]
    · intro h;exact absurd (mj b) h
  have ar:∀a:Fin 4,t.1 a a*star (t.1 a a)=1:=fun a=>by
    have h1:=tV (tV (bB t) a) a;simp only[mc,mx,qa]at h1;rw[mw a]at h1
    · exact h1
    · intro x _ hxa;simp[ht a x hxa.symm]
    · intro h;exact absurd (mj a) h
  set A:ℂ:=t.1 p p*star (t.1 q q);have h0:bC t (af r)=A.re•af r+A.im•aN r:=by
    have c2:=cv r
    have ev:∀a b,(t.1*(af r).1*t.1ᴴ) a b =t.1 a a*(af r).1 a b*star (t.1 b b):=fun a b=>by
      simp only[mc,mx];rw[mw b]
      · rw[mw a]
        · intro x _ hxa;rw[ht a x hxa.symm,zero_mul]
        · intro h;exact absurd (mj a) h
      · intro x _ e2;simp[ht b x e2.symm]
      · intro h;exact absurd (mj b) h
    ext a b;change (t.1*(af r).1*t.1ᴴ) a b =(A.re:ℂ)*(af r).1 a b+(A.im:ℂ)*(aN r).1 a b
    rw[ev];dsimp only[af,aN];simp only[mJ,mC,mF]
    change t.1 a a*((if p=a∧q=b then (1:ℂ) else 0) -
        (if q=a∧p=b then (1:ℂ) else 0))*star (t.1 b b) =
      (A.re:ℂ)*((if p=a∧q=b then (1:ℂ) else 0) - (if q=a∧p=b then (1:ℂ) else 0)) +
      (A.im:ℂ)*((if p=a∧q=b then I else 0) +(if q=a∧p=b then I else 0))
    by_cases h1:p=a∧q=b
    · have h2:¬(q=a∧p=b):=fun h=>c2 (h1.1.trans h.1.symm);simp_rw[if_pos h1,if_neg h2]
      rcases h1 with⟨ha,hb⟩;have e3:t.1 a a=t.1 p p:=by rw[ha]
      have e4:t.1 b b=t.1 q q:=by rw[hb]
      rw[e3,e4];simpa[A]using(qm A).symm
    · by_cases h2:q=a∧p=b
      · simp_rw[if_neg h1,if_pos h2];rcases h2 with⟨ha,hb⟩;have e3:t.1 a a=t.1 q q:=by rw[ha]
        have e4:t.1 b b=t.1 p p:=by rw[hb]
        rw[e3,e4];have f1:star A=(A.re:ℂ)-(A.im:ℂ)*I:=by apply qo<;>simp
        have hs:t.1 q q*(0-1)*star (t.1 p p) = -star A:=by simp[A];ring
        rw[hs,f1];ring
      · simp_rw[if_neg h1,if_neg h2];ring
  have ab:O (af r) D (g*t)=O (bC t (af r)) D g:=by
    ext i j;change deriv (fun s=>D (ah (g*t) (af r) s) i j) 0=_
    have h3:∀s,D (ah (g*t) (af r) s)=D (ah g (bC t (af r)) s):=fun s=>by
      have heq:ah (g*t) (af r) s=ah g (bC t (af r)) s*t:=by
        apply ni;change g.1*t.1*(ax (s•af r)).1 =g.1*(ax (s•bC t (af r))).1*t.1
        have h4:s•bC t (af r)=bC t (s•af r):=((kO t).map_smul s (af r)).symm
        have h5:(ax (bC t (s•af r))).1 =t.1*(ax (s•af r)).1*t.1ᴴ:=(tU nc (jp t (s•af r))).symm
        rw[h4,h5];simp[mg,bs t]
      rw[heq];exact K.m3 t ht _
    simp_rw[h3];rfl
  have f2:∀(U Q:ℝ) (H G:aa),O (U•H+Q•G) D g =(U:ℂ)•O H D g+(Q:ℂ)•O G D g:=
    fun U Q H G=>qJ fun i j=>by
      change a5 _ _ g=(U:ℂ)*a5 H _ g+(Q:ℂ)*a5 G _ g;have hz:a5 0 (fun h=>D h i j) g=0:=by
        change deriv (fun s=>D (ah g 0 s) i j) 0=0;have hc:∀s,ah g 0 s=g:=fun s=>ni (by simp[ah,ax])
        simp_rw[hc];exact deriv_const 0 _
      have h1:=cY (K.lY i j) g U H (Q•G);have h2:=cY (K.lY i j) g Q G 0
      rw[add_zero,hz,add_zero]at h2;rw[h1,h2,mD,mD]
  have h6:(1-D g)*O (aN r) D g*D g =I•bU w z f r g:=(eB hk w z hf.1 g au es m).2
  have e1:bU w z f r (g*t)=A•bU w z f r g:=by
    have df:D (g*t)=D g:=K.m3 t ht g;change (1-D (g*t))*O (af r) D (g*t)*D (g*t)=_;rw[df,ab,h0,f2]
    simp only[oy,tl,mul_smul_comm,smul_mul_assoc]
    rw[h6,smul_smul];change (A.re:ℂ)•bU w z f r g +((A.im:ℂ)*I)•bU w z f r g=_
    rw[<-add_smul];congr 1;exact qm A
  rw[e1,mH,tW,g1 d.1 p,g1 d.2 q,star_mul']
  have fn:A*bU w z f r g c.1 c.2 *(star (g.1 d.1 p)*star (t.1 p p)*(g.1 d.2 q*t.1 q q)) =
      (t.1 p p*star (t.1 p p))*(t.1 q q*star (t.1 q q)) *
        (bU w z f r g c.1 c.2*(star (g.1 d.1 p)*g.1 d.2 q)):=by
    simp only[A];ring
  rw[fn,ar p,ar q,one_mul,one_mul]
 have a2:∀g,Y g*Y g=Y g:=fun g=>by
  have ea:D g*D g=D g:=K.lH g;dsimp only[Y];rw[sub_mul,one_mul,mul_sub,mul_one,ea,sub_self,sub_zero]
 have fp:∀g,aQ Y PLt g*B g=B g:=fun g=>by
  ext ⟨S,T⟩ d;simp only[mc,aQ,PLt,p8,B,jd,md,nt];rw[mE];conv_lhs=>arg 2;ext y;rw[mE]
  rw[mE];refine u3 fun m _=> ?_
  set X:=bU w z f (a8 k m) g;have ea:D g*D g=D g:=K.lH g;have hX:Y g*X*D g=X:=by
    change Y g*(Y g*O _ D g*D g)*D g =Y g*O _ D g*D g;rw[<-mg (Y g),<-mg (Y g),a2 g,mg,ea]
  have ft:∑ x,∑ y,Y g S x*D g y T*X x y=(Y g*X*D g) S T:=by
    simp only[mc,mN];rw[mE];refine u3 fun x _=>u3 fun y _=>by ring
  have Z:(∑ x,∑ y,Y g S x*D g y T *(X x y*(star (g.1 d.1 (J (a8 k m)).1) *
          g.1 d.2 (J (a8 k m)).2))) =
      (∑ x,∑ y,Y g S x*D g y T*X x y) *(star (g.1 d.1 (J (a8 k m)).1) *g.1 d.2 (J (a8 k m)).2):=by
    simp only[mN];exact u3 fun x _=>u3 fun y _=>by ring
  have dg:∑ x,∑ y,Y g S x*D g y T*X x y=X S T:=by rw[ft,hX]
  rw[mE];exact Z.trans (tU (· * (star (g.1 d.1 (J (a8 k m)).1) *g.1 d.2 (J (a8 k m)).2)) dg)
 have g0:∀g,B g*fQ k g=B g:=fun g=>by
  have E:∀(a b:Fin 4),∑ x:Fin 4,star (g.1 x a)*g.1 x b=if a=b then 1 else 0:=fun a b=>by
    have :=tV (tV (bs g) a) b;simpa[mc,n7]using this
  have a3:∀{o l:Fin 5},o≠l->J (a8 k o)≠J (a8 k l):=fun au e=>au (fd (fo e));ext c ⟨V,W⟩
  simp only[mc,B,jd,fQ,oI,cZ,aQ,cq,p8,nt]
  have dm:∑ x:Fin 4,∑ y:Fin 4,(∑ o:Fin 5,bU w z f (a8 k o) g c.1 c.2 *(star (g.1 x (J (a8 k o)).1) *
           g.1 y (J (a8 k o)).2)) *
        (∑ l:Fin 5,g.1 x (J (a8 k l)).1 *star (g.1 V (J (a8 k l)).1) *(g.1 W (J (a8 k l)).2 *
           star (g.1 y (J (a8 k l)).2))) =
      ∑ o:Fin 5,∑ l:Fin 5,bU w z f (a8 k o) g c.1 c.2 *(star (g.1 V (J (a8 k l)).1) *
           g.1 W (J (a8 k l)).2) *
          (∑ x,star (g.1 x (J (a8 k o)).1) *g.1 x (J (a8 k l)).1) *
          star (∑ y,star (g.1 y (J (a8 k o)).2) *g.1 y (J (a8 k l)).2):=by
    have hL:∑ x:Fin 4,∑ y:Fin 4,(∑ o:Fin 5,bU w z f (a8 k o) g c.1 c.2 *
           (star (g.1 x (J (a8 k o)).1) *g.1 y (J (a8 k o)).2)) *
          (∑ l:Fin 5,g.1 x (J (a8 k l)).1 *star (g.1 V (J (a8 k l)).1) *(g.1 W (J (a8 k l)).2 *
            star (g.1 y (J (a8 k l)).2))) =
        ∑ o:Fin 5,∑ l:Fin 5,∑ x:Fin 4,∑ y:Fin 4,(bU w z f (a8 k o) g c.1 c.2 *
           (star (g.1 x (J (a8 k o)).1) *g.1 y (J (a8 k o)).2)) *
          (g.1 x (J (a8 k l)).1 *star (g.1 V (J (a8 k l)).1) *(g.1 W (J (a8 k l)).2 *
            star (g.1 y (J (a8 k l)).2))):=by
      simp_rw[mN,md];rw[mE];conv_lhs=>arg 2;ext y;rw[mE]
      rw[mE];refine u3 fun o _=> ?_
      rw[mE];conv_lhs=>arg 2;ext x;rw[mE]
      exact mE
    rw[hL];refine u3 fun o _=>u3 fun l _=> ?_
    set C0:=bU w z f (a8 k o) g c.1 c.2 *(star (g.1 V (J (a8 k l)).1) *g.1 W (J (a8 k l)).2);symm
    rw[star_sum,md]
    have Z:∑ y:Fin 4,C0*(∑ x:Fin 4,star (g.1 x (J (a8 k o)).1) *g.1 x (J (a8 k l)).1) *
          star (star (g.1 y (J (a8 k o)).2) *g.1 y (J (a8 k l)).2) =
        ∑ y:Fin 4,∑ x:Fin 4,C0*(star (g.1 x (J (a8 k o)).1) *g.1 x (J (a8 k l)).1) *
          (star (g.1 y (J (a8 k l)).2) *g.1 y (J (a8 k o)).2):=
      u3 fun y _=>by rw[md,mN,star_mul',star_star];exact u3 fun _ _=>by ring
    rw[Z,mE];exact u3 fun x _=>u3 fun y _=>by simp only[C0];ring
  rw[dm];refine u3 fun o _=> ?_
  rw[mw o]
  · rw[E,if_pos rfl,E,if_pos rfl,star_one,mul_one,mul_one]
  · intro l _ au;rw[E,E];by_cases hp:(J (a8 k o)).1=(J (a8 k l)).1
    · have hq:(J (a8 k o)).2≠(J (a8 k l)).2:=fun hq=>a3 au.symm (nQ hp hq)
      rw[if_neg hq,star_zero,mul_zero]
    · rw[if_neg hp,mul_zero,zero_mul]
  · intro h;exact absurd (mj _) h
 rcases gN ge g5 B ec gt fp g0 (kN hk w z hf) with⟨PN,g2,e0,c3⟩
 refine⟨PN,g2,fun g=>by rw[e0 g,d1 g,d2 g],?_⟩
 exact bu.symm.trans (c3.trans (c1.mul (b1.refl g2.m5)))
private lemma j2:¬HasProjectiveEmbedding 3 6:=by
 rintro⟨f,l⟩;rcases fF (Or.inr rfl) (by omega) (by omega) f l with⟨PN,d,e,c⟩
 rcases iO l.1 with⟨a,b,h⟩;rw[h,if_neg (by omega:(3:ℕ)≠2)]at c
 exact l4 d (fun g=>by have :=e g;norm_num at this;exact this) a b c
private lemma dS (f:PartialFlag 2->ProjSpace 8) (l:IsProjectiveEmbedding f)
  (o:1≤(b9 (aT (fun g=>(cs (by omega) (by omega) f g).transpose) 1) ![af 0,aN 0]).re)
  (r:1≤(b9 (aT (fun g=>(cs (by omega) (by omega) f g).transpose) 1) ![af 3,aN 3]).re):False:=by
 rcases fF (Or.inl rfl) (by omega) (by omega) f l with⟨PN,d,e,c⟩;rcases iP l.1 with⟨a,b,rfl,rfl,h⟩
 rw[h,if_pos rfl]at c;exact l5 d (fun g=>by have :=e g;norm_num at this;exact this) o r c
private def bt(a:Fin 4):aa:=⟨mA a a I,by
 change (mA a a I)ᴴ+mA a a I=0;ext i j;simp only[mJ,mx,mF,oz]
 by_cases c:a=i<;>by_cases d:a=j<;>by_cases e:i=j<;>
  simp[c,d,e,eq_comm]⟩
private lemma d9(a:Fin 4):bt a∈ju:=fun i j c=>by
 change mA a a I i j=0;simp only[mF];split_ifs with h
 · exact absurd (h.1.symm.trans h.2) c
 · rfl
private lemma bZ{f:ℝ->ℝ}{d s:ℝ}(h:HasDerivAt f d s) : HasDerivAt (fun u:ℝ=>(f u:ℂ)) (d:ℂ) s:=by
 simpa[mT]using nn.hasFDerivAt.comp_hasDerivAt s h
private lemma dc {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g:ℝ->E} {f:ℝ->ℝ} {c:E} {d s:ℝ}
  (e:HasDerivAt g c (f s)) (h:HasDerivAt f d s) :
  HasDerivAt (fun u=>g (f u)) (d•c) s:=by
 simpa[mT]using e.hasFDerivAt.comp_hasDerivAt s h
private lemma fg(c s:ℂ)(x:ℝ) : HasDerivAt (fun u:ℝ=>mQ (c*(u:ℂ)*s)) ((c*s)*mQ (c*(x:ℂ)*s)) x:=by
 have d:HasDerivAt (fun u:ℝ=>c*(u:ℂ)*s) (c*s) x:=by
  simpa using((bZ (hasDerivAt_id' x)).const_mul c).mul_const s
 have e:=((Complex.hasDerivAt_exp (c*(x:ℂ)*s)).hasFDerivAt.restrictScalars ℝ)
 simpa[mT,tW,mul_comm]using e.comp_hasDerivAt x d
private lemma hK {F:ℝ->Matrix (Fin 4) (Fin 4) ℂ} {D:Matrix (Fin 4) (Fin 4) ℂ} {s:ℝ}
  (h:∀i j,HasDerivAt (fun u=>F u i j) (D i j) s):HasDerivAt F D s:=by
 have heq:∀M:Matrix (Fin 4) (Fin 4) ℂ,(∑ i:Fin 4,∑ j:Fin 4,M i j•mA i j (1:ℂ))=M:=fun M=>by
  ext a b;simp only[oI,mH,mF,tW,mul_ite,mul_one,mul_zero];rw[mw a]
  · rw[mw b]
    · simp
    · intro j _ hjb;exact if_neg fun h=>hjb h.2
    · intro c;exact absurd (mj b) c
  · intro i _ hia;exact mz fun j _=>if_neg fun h=>hia h.1
  · intro d;exact absurd (mj a) d
 have e:HasDerivAt (fun u=>∑ i:Fin 4,∑ j:Fin 4,F u i j•mA i j (1:ℂ))
    (∑ i:Fin 4,∑ j:Fin 4,D i j•mA i j (1:ℂ)) s:=
  mX fun i _=>mX fun j _=>(h i j).smul_const _
 simpa only[heq]using e
private lemma fG(ξ:aa)(a b:ℝ) : ax ((a+b)•ξ)=ax (a•ξ)*ax (b•ξ):=by
 apply ni;have c:=NormedSpace.exp_add_of_commute (((Commute.refl ξ.1).smul_left a).smul_right b)
 rw[<-add_smul]at c;exact c
private lemma eT(ξ:aa)(s:ℝ) : (ax (s•ξ)).1*(ax ((-s)•ξ)).1=1:=by
 have :=tU nc (fG ξ s (-s));simpa[ax]using this.symm
private def c5(a:Fin 4)(c:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=
 fun i j=>if i=j then (if i=a then mQ ((c:ℂ)*I) else 1) else 0
private lemma fe(a:Fin 4)(e:ℝ) : (ax (e•bt a)).1=c5 a e:=by
 let F:ℝ->Matrix (Fin 4) (Fin 4) ℂ:=fun s=>(ax ((-s)•bt a)).1*c5 a s
 have w:∀s,HasDerivAt F 0 s:=fun s=>by
   have y:HasDerivAt (fun u:ℝ=>(ax ((-u)•bt a)).1) ((ax ((-s)•bt a)).1*(-(bt a).1)) s:=by
     have z:=dc (f:=fun u:ℝ=> -u) (bD 1 (bt a) (-s)) (hasDerivAt_id' s).neg
     have A:(-1:ℝ)•((ah 1 (bt a) (-s)).1*(bt a).1) =(ax ((-s)•bt a)).1*(-(bt a).1):=by
       simp[ah,one_mul]
     have o:(fun u:ℝ=>(ah 1 (bt a) (-u)).1) =fun u:ℝ=>(ax ((-u)•bt a)).1:=
       funext fun u=>by simp[ah,one_mul]
     rwa[A,o]at z
   have B:HasDerivAt (c5 a) ((bt a).1*c5 a s) s:=by
     refine hK fun i j=> ?_
     have D:HasDerivAt (fun u:ℝ=>mQ ((u:ℂ)*I)) (I*mQ ((s:ℂ)*I)) s:=by simpa using fg 1 I s
     have l:((bt a).1*c5 a s) i j =if i=j∧i=a then I*mQ ((s:ℂ)*I) else 0:=by
       simp only[c5,bt,mc,mF];rw[mw a]
       · by_cases c:i=j<;>by_cases d:i=a<;>
          simp[c,d,eq_comm (a:=a)]
       · intro x _ hxa;simp[Ne.symm hxa]
       · intro E;exact absurd (mj a) E
     rw[l];dsimp only[c5];by_cases c:i=j
     · by_cases d:i=a
       · simp only[if_pos c,if_pos d,if_pos (And.intro c d)];exact D
       · simp only[if_pos c,if_neg d,if_neg (fun h:i=j∧i=a=>d h.2)];exact hasDerivAt_const s (1:ℂ)
     · simp only[if_neg c,if_neg (fun h:i=j∧i=a=>c h.1)];exact hasDerivAt_const s (0:ℂ)
   have G:=y.mul B;rwa[rR,qi,mg,neg_add_cancel]at G
 have g:F e=F 0:=is_const_of_deriv_eq_zero (fun s=>(w s).differentiableAt) (fun s=>(w s).deriv) e 0
 have r:F 0=1:=by
   have t:(ax ((-0:ℝ)•bt a)).1=1:=by change mB _=1;simp
   change (ax ((-0:ℝ)•bt a)).1*c5 a 0=1;rw[t,one_mul];ext i j;simp[c5,n7]
 calc (ax (e•bt a)).1=(ax (e•bt a)).1*F e:=by rw[g,r,mul_one]
   _ = ((ax (e•bt a)).1*(ax ((-e)•bt a)).1)*c5 a e:=by
       simp only[F,mg]
   _ = c5 a e:=by rw[eT,one_mul]
private def c6(r:Fin 6)(t:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=
 let p:=(J r).1;let q:=(J r).2
 fun i j=>if i=q∧j=q then (mi t:ℂ) else if i=q∧j=p then -(mn t:ℂ) else if i=p∧j=q then (mn t:ℂ)
  else if i=p∧j=p then (mi t:ℂ)
  else if i=j then 1 else 0
private lemma hN(r:Fin 6)(t:ℝ) : (ax (t•af r)).1=c6 r t:=by
 have c:(J r).1≠(J r).2:=cv r;have d:(J r).2≠(J r).1:=c.symm
 let F:ℝ->Matrix (Fin 4) (Fin 4) ℂ:=fun s=>(ax ((-s)•af r)).1*c6 r s
 have P:∀s,HasDerivAt F 0 s:=fun s=>by
   have A:HasDerivAt (fun u:ℝ=>(ax ((-u)•af r)).1) ((ax ((-s)•af r)).1*(-(af r).1)) s:=by
     have Q:=dc (f:=fun u:ℝ=> -u) (bD 1 (af r) (-s)) (hasDerivAt_id' s).neg
     have S:(-1:ℝ)•((ah 1 (af r) (-s)).1*(af r).1) =(ax ((-s)•af r)).1*(-(af r).1):=by
       simp[ah,one_mul]
     have G:(fun u:ℝ=>(ah 1 (af r) (-u)).1) =fun u:ℝ=>(ax ((-u)•af r)).1:=
       funext fun u=>by simp[ah,one_mul]
     rwa[S,G]at Q
   have o:HasDerivAt (fun u:ℝ=>(mi u:ℂ)) (-(mn s:ℂ)) s:=by simpa using bZ (rg s)
   have w:HasDerivAt (fun u:ℝ=>(mn u:ℂ)) (mi s:ℂ) s:=bZ (qe s)
   have E:HasDerivAt (c6 r) ((af r).1*c6 r s) s:=by
     refine hK fun i j=> ?_
     have B:∀(a b:Fin 4),∑ x:Fin 4,mA a b (1:ℂ) i x*c6 r s x j =
         if a=i then c6 r s b j else 0:=fun a b=>by
       rw[mw b]
       · by_cases H:a=i<;>simp[H]
       · intro x _ hxb;simp[Ne.symm hxb]
       · intro T;exact absurd (mj b) T
     have K:((af r).1*c6 r s) i j =(if (J r).1=i then c6 r s (J r).2 j else 0) -
           (if (J r).2=i then c6 r s (J r).1 j else 0):=by
       change ∑ x,(mA (J r).1 (J r).2 (1:ℂ) i x - mA (J r).2 (J r).1 (1:ℂ) i x)*c6 r s x j=_
       simp_rw[sub_mul,mK,B]
     have D:((af r).1*c6 r s) i j =if i=(J r).2∧j=(J r).2 then -(mn s:ℂ)
         else if i=(J r).2∧j=(J r).1 then -(mi s:ℂ)
         else if i=(J r).1∧j=(J r).2 then (mi s:ℂ)
         else if i=(J r).1∧j=(J r).1 then -(mn s:ℂ)
         else 0:=by
       rw[K];dsimp only[c6];generalize (J r).1=p at c d ⊢;generalize (J r).2=q at c d ⊢
       by_cases y:i=q
       · rw[y,if_neg c,if_pos rfl,zero_sub];by_cases e:j=q
         · rw[e];simp[c,d]
         · by_cases g:j=p
           · rw[g];simp[c]
           · simp[e,g,Ne.symm g,c]
       · by_cases z:i=p
         · rw[z,if_pos rfl,if_neg d,sub_zero];by_cases e:j=q
           · rw[e];simp[c,d]
           · by_cases g:j=p
             · rw[g];simp[c]
             · simp[e,g,Ne.symm e,d]
         · simp[y,z,Ne.symm y,Ne.symm z]
     rw[D];dsimp only[c6];split_ifs
     · exact o
     · exact w.neg
     · exact w
     · exact o
     · exact hasDerivAt_const s (1:ℂ)
     · exact hasDerivAt_const s (0:ℂ)
   have U:=A.mul E;rwa[rR,qi,mg,neg_add_cancel]at U
 have h:F t=F 0:=is_const_of_deriv_eq_zero (fun s=>(P s).differentiableAt) (fun s=>(P s).deriv) t 0
 have L:F 0=1:=by
   have N:(ax ((-0:ℝ)•af r)).1=1:=by change mB _=1;simp
   change (ax ((-0:ℝ)•af r)).1*c6 r 0=1;rw[N,one_mul];ext i j;dsimp only[c6];rw[n7];by_cases l:i=j
   · subst l;by_cases A:i=(J r).2
     · simp[A]
     · by_cases E:i=(J r).1<;>simp[A,E,c]
   · simp only[if_neg l];split_ifs with A E h3 h4
     · exact absurd (A.1.trans A.2.symm) l
     · simp
     · simp
     · exact absurd (h4.1.trans h4.2.symm) l
     · rfl
 calc (ax (t•af r)).1=(ax (t•af r)).1*F t:=by rw[h,L,mul_one]
   _ = ((ax (t•af r)).1*(ax ((-t)•af r)).1)*c6 r t:=by
       simp only[F,mg]
   _ = c6 r t:=by rw[eT,one_mul]
private def aH(r:Fin 6)(t c:ℝ):U4:=ax (c•bt (J r).1)*ax (t•af r)
private lemma k0(r:Fin 6)(t c:ℝ) : (aH r t c).1=c5 (J r).1 c*c6 r t:=by
 change (ax (c•bt (J r).1)).1*(ax (t•af r)).1=_;rw[fe,hN]
private def cK(r:Fin 6)(t:ℝ):aa:=bC (ax ((-t)•af r)) (bt (J r).1)
private lemma ku(r:Fin 6)(t c s:ℝ) : aH r (t+s) c=ah (aH r t c) (af r) s:=by
 simp only[aH,ah,fG,mul_assoc]
private lemma kk(r:Fin 6)(t g s:ℝ) : aH r t (g+s)=ah (aH r t g) (cK r t) s:=by
 apply ni
 change (ax ((g+s)•bt (J r).1)).1*(ax (t•af r)).1 =(ax (g•bt (J r).1)).1*(ax (t•af r)).1 *
     (ax (s•cK r t)).1
 rw[fG];have d:(ax ((-t)•af r)).1*(ax (t•af r)).1=1:=by simpa using eT (af r) (-t)
 have c:(ax (t•af r)).1*(ax ((-t)•af r)).1=1:=eT (af r) t
 let u:(Matrix (Fin 4) (Fin 4) ℂ)ˣ :=⟨(ax ((-t)•af r)).1,(ax (t•af r)).1,d,c⟩
 have l:(ax ((-t)•af r)).1ᴴ=(ax (t•af r)).1:=by
   calc (ax ((-t)•af r)).1ᴴ
       = (ax ((-t)•af r)).1ᴴ *((ax ((-t)•af r)).1*(ax (t•af r)).1):=by rw[d,mul_one]
     _ = (ax (t•af r)).1:=by
         rw[<-mg,bs (ax ((-t)•af r)),one_mul]
 have e:(ax (s•cK r t)).1 =(ax ((-t)•af r)).1*(ax (s•bt (J r).1)).1 *(ax (t•af r)).1:=by
   have o:=NormedSpace.exp_units_conj u (s•(bt (J r).1).1)
   have h:(s•cK r t).1=u.1*(s•(bt (J r).1).1)*(u⁻¹).1:=by
     change s•((ax ((-t)•af r)).1*(bt (J r).1).1 *(ax ((-t)•af r)).1ᴴ) =
       (ax ((-t)•af r)).1*(s•(bt (J r).1).1)*(ax (t•af r)).1
     rw[l,mul_smul_comm,smul_mul_assoc]
   exact(tU mB h).trans o
 rw[e];change (ax (g•bt (J r).1)).1*(ax (s•bt (J r).1)).1 *(ax (t•af r)).1=_
 calc (ax (g•bt (J r).1)).1*(ax (s•bt (J r).1)).1 *
       (ax (t•af r)).1
     = (ax (g•bt (J r).1)).1 *((ax (t•af r)).1*(ax ((-t)•af r)).1) *
         (ax (s•bt (J r).1)).1*(ax (t•af r)).1:=by
         rw[c,mul_one]
   _ = _:=by simp only[mg]
private lemma kl(r:Fin 6)(t:ℝ):aH r t (2*mm)=aH r t 0:=by
 have h:ax ((2*mm)•bt (J r).1) =ax ((0:ℝ)•bt (J r).1):=by
  apply ni;rw[fe,fe];ext i j;simp[c5,Complex.exp_two_pi_mul_I]
 simp only[aH,h]
private lemma gh {F:U4->ℂ} (r:Fin 6) (t c:ℝ) (h:HasDerivAt (fun s=>F (ah (aH r t c) (af r) s))
   (a5 (af r) F (aH r t c)) 0) :
  HasDerivAt (fun d=>F (aH r d c)) (a5 (af r) F (aH r t c)) t:=by
 have e:HasDerivAt (fun s=>F (ah (aH r t c) (af r) s))
   (a5 (af r) F (aH r t c)) (t-t):=by simpa only[sub_self]using h
 have g:=dc (f:=fun d=>d-t) e ((hasDerivAt_id' t).sub_const t)
 simpa only[<-ku,add_sub_cancel,one_smul]using g
private lemma fR {F:U4->ℂ} (r:Fin 6) (t c:ℝ) (h:HasDerivAt (fun s=>F (ah (aH r t c) (cK r t) s))
   (a5 (cK r t) F (aH r t c)) 0) :
  HasDerivAt (fun d=>F (aH r t d)) (a5 (cK r t) F (aH r t c)) c:=by
 have e:HasDerivAt (fun s=>F (ah (aH r t c) (cK r t) s))
   (a5 (cK r t) F (aH r t c)) (c-c):=by simpa only[sub_self]using h
 have g:=dc (f:=fun d=>d-c) e ((hasDerivAt_id' c).sub_const c)
 simpa only[<-kk,add_sub_cancel,one_smul]using g
private lemma cD(r:Fin 6):Continuous (fun x:ℝ × ℝ=>aH r x.1 x.2):=by
 refine nz ?_ _
 have heq:(fun x:ℝ × ℝ=>(aH r x.1 x.2).1) =fun x:ℝ × ℝ=>c5 (J r).1 x.2*c6 r x.1:=
   funext fun x=>k0 r x.1 x.2
 change Continuous (fun x:ℝ × ℝ=>(aH r x.1 x.2).1);rw[heq]
 refine sT (continuous_pi fun i=>continuous_pi fun j=> ?_)
   (continuous_pi fun i=>continuous_pi fun j=> ?_)
 · dsimp only[c5];split_ifs
   · exact qE.comp ((mu.comp tY).mul tS)
   · exact tS
   · exact tS
 · dsimp only[c6];split_ifs
   · exact mu.comp (o4.comp tX)
   · exact(mu.comp (o3.comp tX)).neg
   · exact mu.comp (o3.comp tX)
   · exact mu.comp (o4.comp tX)
   · exact tS
   · exact tS
private lemma jn(r:Fin 6)(t:ℝ) : cK r t=(mn t^2)•bt (J r).2 +
    (mi t^2)•bt (J r).1+(mn t*mi t)•aN r:=by
 have c:(J r).1≠(J r).2:=cv r;have d:(J r).2≠(J r).1:=c.symm;apply ni
 change (ax ((-t)•af r)).1*(bt (J r).1).1 *(ax ((-t)•af r)).1ᴴ=_;rw[hN];ext i j
 have y:(c6 r (-t)*(bt (J r).1).1*(c6 r (-t))ᴴ) i j =
    c6 r (-t) i (J r).1*I*star (c6 r (-t) j (J r).1):=by
  simp only[mc,bt,mF,mx];rw[mw (J r).1]
  · congr 1;rw[mw (J r).1]
    · rw[if_pos ⟨rfl,rfl⟩]
    · intro x _ hx;simp[Ne.symm hx]
    · intro h;exact absurd (mj _) h
  · intro x _ hx;simp[Ne.symm hx]
  · intro h;exact absurd (mj _) h
 rw[y]
 change _=((mn t^2:ℝ):ℂ) *mA (J r).2 (J r).2 I i j +((mi t^2:ℝ):ℂ)*mA (J r).1 (J r).1 I i j +
  ((mn t*mi t:ℝ):ℂ) *(mA (J r).1 (J r).2 I i j +mA (J r).2 (J r).1 I i j)
 dsimp only[c6];rw[tD,tC];have e:star (mi t:ℂ)=(mi t:ℂ):=o0 _;have g:star (mn t:ℂ)=(mn t:ℂ):=o0 _
 generalize (J r).1=p at c d ⊢;generalize (J r).2=q at c d ⊢
 by_cases l:i=q<;>by_cases o:i=p<;>
  by_cases s:j=q<;>by_cases w:j=p<;>
  simp only[c,d,l,o,s,w,mF,eq_comm (a:=p),eq_comm (a:=q),and_self,and_false,false_and,↓reduceIte,p6,
    neg_neg,star_zero,nE]<;>
  simp only[<-nE,e,g,qg,p7]<;>ring
private def fH(r:Fin 6)(t:ℝ):aa:=(2*mn t*mi t)•bt (J r).2 +(-(2*mn t*mi t))•bt (J r).1 +
 (mi t^2-mn t^2)•aN r
private lemma jm(r:Fin 6)(t:ℝ) : al (af r) (cK r t) = -fH r t:=by
 have c:(J r).1≠(J r).2:=cv r;have d:(J r).2≠(J r).1:=c.symm;rw[jn];apply ni
 let X:=(mn t^2)•bt (J r).2+(mi t^2)•bt (J r).1 +(mn t*mi t)•aN r
 change ((af r).1*X.1-X.1*(af r).1) = -(fH r t).1;ext i j
 have e:∀a b:Fin 4,∑ x,mA a b (1:ℂ) i x*X.1 x j =if a=i then X.1 b j else 0:=fun a b=>by
  rw[mw b]
  · by_cases h:a=i<;>simp[h]
  · intro x _ hx;simp[Ne.symm hx]
  · intro h;exact absurd (mj b) h
 have g:∀a b:Fin 4,∑ x,X.1 i x*mA a b (1:ℂ) x j =if b=j then X.1 i a else 0:=fun a b=>by
  rw[mw a]
  · by_cases h:b=j<;>simp[h]
  · intro x _ hx;simp[Ne.symm hx]
  · intro h;exact absurd (mj a) h
 have y:((af r).1*X.1-X.1*(af r).1) i j =((if (J r).1=i then X.1 (J r).2 j else 0) -
     (if (J r).2=i then X.1 (J r).1 j else 0)) -
    ((if (J r).2=j then X.1 i (J r).1 else 0) - (if (J r).1=j then X.1 i (J r).2 else 0)):=by
  change (∑ x,(mA _ _ (1:ℂ) i x-mA _ _ (1:ℂ) i x)*X.1 x j) -
    (∑ x,X.1 i x*(mA _ _ (1:ℂ) x j-mA _ _ (1:ℂ) x j))=_
  simp_rw[sub_mul,mul_sub,mK,e,g]
 have z:∀a b,X.1 a b =((mn t^2:ℝ):ℂ)*mA (J r).2 (J r).2 I a b +
    ((mi t^2:ℝ):ℂ)*mA (J r).1 (J r).1 I a b +
    ((mn t*mi t:ℝ):ℂ) *(mA (J r).1 (J r).2 I a b +mA (J r).2 (J r).1 I a b):=fun a b=>by
  change ((mn t^2:ℝ):ℂ)*(bt (J r).2).1 a b +((mi t^2:ℝ):ℂ)*(bt (J r).1).1 a b +
    ((mn t*mi t:ℝ):ℂ)*(aN r).1 a b=_;rfl
 have A:(-(fH r t).1) i j = -(((2*mn t*mi t:ℝ):ℂ) *mA (J r).2 (J r).2 I i j +(-(2*mn t*mi t:ℝ):ℂ) *
    mA (J r).1 (J r).1 I i j +
    ((mi t^2-mn t^2:ℝ):ℂ) *(mA (J r).1 (J r).2 I i j +mA (J r).2 (J r).1 I i j)):=by
  change -(((2*mn t*mi t:ℝ):ℂ)*(bt (J r).2).1 i j +((-(2*mn t*mi t):ℝ):ℂ)*(bt (J r).1).1 i j +
    ((mi t^2-mn t^2:ℝ):ℂ)*(aN r).1 i j)=_
  rw[p6];rfl
 rw[y,A];simp only[z];generalize (J r).1=p at c d ⊢;generalize (J r).2=q at c d ⊢
 by_cases l:i=q<;>by_cases o:i=p<;>
  by_cases s:j=q<;>by_cases w:j=p<;>
  simp only[c,d,l,o,s,w,mF,eq_comm (a:=p),eq_comm (a:=q),and_self,and_false,false_and,↓reduceIte,
    qg,p7,Complex.ofReal_sub,Complex.ofReal_ofNat]<;>ring
private lemma je {F:ℝ->ℝ->ℝ} {a b c d:ℝ} (g:a≤b) (h:c≤d)
  (l:IntegrableOn (fun x:ℝ × ℝ=>F x.1 x.2) (o6 a b×ˢo6 c d)) :
  (∫ t in a..b,∫ θ in c..d,F t θ)=∫ θ in c..d,∫ t in a..b,F t θ:=by
 simp only[ns g,ns h]
 have e:Integrable (fun x:ℝ × ℝ=>F x.1 x.2)
   ((volume.restrict (rB a b)).prod (volume.restrict (rB c d))):=by
  rw[Measure.prod_restrict];exact l.mono_set (Set.prod_mono oF oF)
 have o:=ri (fun x:ℝ × ℝ=>F x.1 x.2) e
 have r:=MeasureTheory.integral_prod_symm (fun x:ℝ × ℝ=>F x.1 x.2) e;exact o.symm.trans r
private lemma k3(α:bV 1)(d e g:ℝ)(h l o:aa) : α ![d•h+e•l+g•o] =
   (d:ℂ)*α ![h]+(e:ℂ)*α ![l]+(g:ℂ)*α ![o]:=by
 have s:∀x y:aa,ml (![y]:Fin 1->aa) 0 x=![x]:=fun x _=>by ext i;fin_cases i;rfl
 have t:∀x y:aa,α ![x+y]=α ![x]+α ![y]:=fun x y=>by simpa[s]using α.map_update_add ![y] 0 x y
 have r:∀(c:ℝ) (x:aa),α ![c•x]=(c:ℂ)*α ![x]:=fun c x=>by
  simpa[s,mD]using α.map_update_smul ![x] 0 c x
 rw[t,t,r,r,r]
private lemma kD(r:Fin 6){e:b7 1}(d:aq e)(w:aL e) : (∫ t in (0:ℝ)..(mm/2),∫ c in (0:ℝ)..(2*mm),
    (bc e (aH r t c) ![af r,cK r t]).re)=0:=by
 have l:∀g t,e g ![cK r t]=((mn t*mi t:ℝ):ℂ)*e g ![aN r]:=fun g t=>by
   rw[jn,k3,w g _ 0 (d9 _),w g _ 0 (d9 _)];ring
 have y:∀g t,e g ![fH r t] =((mi t^2-mn t^2:ℝ):ℂ)*e g ![aN r]:=fun g t=>by
  rw[fH,k3,w g _ 0 (d9 _),w g _ 0 (d9 _)];ring
 let A:ℝ->ℝ->ℝ:=fun t c=>(e (aH r t c) ![cK r t]).re
 let B:ℝ->ℝ->ℝ:=fun t c=>(e (aH r t c) ![af r]).re
 let z:ℝ->ℝ->ℝ:=fun t c=>(mi t^2-mn t^2)*(e (aH r t c) ![aN r]).re +
   (mn t*mi t)*(a5 (af r) (fun g=>e g ![aN r]) (aH r t c)).re
 let D:ℝ->ℝ->ℝ:=fun t c=>(a5 (cK r t) (fun g=>e g ![af r]) (aH r t c)).re
 have T:∀t c,HasDerivAt (fun o=>A o c) (z t c) t:=fun t c=>by
  have U:HasDerivAt (fun o:ℝ=>((mn o*mi o:ℝ):ℂ)) ((mi t^2-mn t^2:ℝ):ℂ) t:=by
   have hr:HasDerivAt (fun o:ℝ=>mn o*mi o) (mi t^2-mn t^2) t:=by
    have hm:HasDerivAt (fun o:ℝ=>mn o*mi o) (mi t*mi t+mn t*(-mn t)) t:=(qe t).mul (rg t)
    convert hm using 1;ring
   exact bZ hr
  have G:HasDerivAt (fun s=>e (ah (aH r t c) (af r) s) ![aN r])
    (a5 (af r) (fun g=>e g ![aN r]) (aH r t c)) 0:=by
   simpa only[aO]using d.lD ![aN r] (af r) (aH r t c) 0
  have hf:=gh (F:=fun g=>e g ![aN r]) r t c G
  have hp:HasDerivAt (fun o=>e (aH r o c) ![cK r o]) (((mi t^2-mn t^2:ℝ):ℂ)*e (aH r t c) ![aN r] +
     ((mn t*mi t:ℝ):ℂ) *a5 (af r) (fun g=>e g ![aN r]) (aH r t c)) t:=
   (U.mul hf).congr_of_eventuallyEq (mh fun o=>l _ o)
  have V:=pU.hasFDerivAt.comp_hasDerivAt t hp
  simpa only[A,z,mT,ContinuousLinearMap.map_add,Complex.reCLM_apply,
   qU,oS,qn,zero_mul,sub_zero]using V
 have W:∀t c,HasDerivAt (fun Y=>B t Y) (D t c) c:=fun t c=>by
  have G:HasDerivAt (fun s=>e (ah (aH r t c) (cK r t) s) ![af r])
    (a5 (cK r t) (fun g=>e g ![af r]) (aH r t c)) 0:=by
   simpa only[aO]using d.lD ![af r] (cK r t) (aH r t c) 0
  have hp:=fR (F:=fun g=>e g ![af r]) r t c G;simpa[B,D,mT]using pU.hasFDerivAt.comp_hasDerivAt c hp
 have H:∀t c,(bc e (aH r t c) ![af r,cK r t]).re=z t c-D t c:=fun t c=>by
   rw[fu d];dsimp only[oT,oW];rw[jm];have K:e (aH r t c) ![-fH r t] = -e (aH r t c) ![fH r t]:=by
    have :=(e (aH r t c)).map_update_smul ![fH r t] 0 (-1:ℝ) (fH r t)
    rw[show ml (![fH r t]:Fin 1->aa) 0 ((-1:ℝ)•fH r t) =![-fH r t] from by ext i;fin_cases i;simp,
     show ml (![fH r t]:Fin 1->aa) 0 (fH r t)=![fH r t] from
      by ext i;fin_cases i;rfl,neg_one_smul]at this
    exact this
   have Z:a5 (af r) (fun g=>e g ![cK r t]) (aH r t c) =((mn t*mi t:ℝ):ℂ) *
      a5 (af r) (fun g=>e g ![aN r]) (aH r t c):=by
    have G:HasDerivAt (fun s=>e (ah (aH r t c) (af r) s) ![aN r])
      (a5 (af r) (fun g=>e g ![aN r]) (aH r t c)) 0:=by
     simpa only[aO]using d.lD ![aN r] (af r) (aH r t c) 0
    change deriv (fun s=>e (ah (aH r t c) (af r) s) ![cK r t]) 0=_
    simp_rw[l];exact(G.const_mul _).deriv
   rw[K,y,Z];simp only[z,D,tf,Complex.neg_re,qU,oS,qn,zero_mul,sub_zero];ring
 have E:Continuous (fun x:ℝ × ℝ=>z x.1 x.2):=by
  have Q:Continuous (fun x:ℝ × ℝ=>mn x.1):=o3.comp tX
  have S:Continuous (fun x:ℝ × ℝ=>mi x.1):=o4.comp tX
  exact(((S.pow 2).sub (Q.pow 2)).mul (nH.comp ((d.cont ![aN r]).comp (cD r)))).add
   ((Q.mul S).mul (nH.comp ((d.ls ![aN r] (af r)).comp (cD r))))
 have P:Continuous (fun x:ℝ × ℝ=>D x.1 x.2):=by
  have G:∀g,a5 0 (fun h=>e h ![af r]) g=0:=fun g=>by
   have :=d.lN ![af r] g 1 0 0;rw[one_smul,add_zero,one_smul]at this;linear_combination this.symm
  have L:∀x:ℝ × ℝ,a5 (cK r x.1) (fun g=>e g ![af r]) (aH r x.1 x.2) =
    (mn x.1^2)•a5 (bt (J r).2) (fun g=>e g ![af r]) (aH r x.1 x.2) +
     (mi x.1^2)•a5 (bt (J r).1) (fun g=>e g ![af r]) (aH r x.1 x.2) +
     (mn x.1*mi x.1) •a5 (aN r) (fun g=>e g ![af r]) (aH r x.1 x.2):=fun x=>by
   rw[jn,add_assoc,d.lN,d.lN,show(mn x.1*mi x.1)•aN r =(mn x.1*mi x.1)•aN r+0 by simp,
    d.lN,G,add_zero,<-add_assoc]
  have Q:Continuous (fun x:ℝ × ℝ=>mn x.1):=o3.comp tX
  have S:Continuous (fun x:ℝ × ℝ=>mi x.1):=o4.comp tX;refine nH.comp ?_;simp_rw[L]
  exact(((Q.pow 2).smul ((d.ls ![af r] _).comp (cD r))).add
   ((S.pow 2).smul ((d.ls ![af r] _).comp (cD r)))).add
   ((Q.mul S).smul ((d.ls ![af r] _).comp (cD r)))
 simp_rw[H];have a1:∀t,∫ c in (0:ℝ)..(2*mm),D t c=0:=fun t=>by
  rw[n4 (fun c _=>W t c) ((P.comp (continuous_const.prodMk tZ)).intervalIntegrable _ _)];simp[B,kl]
 have N:∀t,(∫ c in (0:ℝ)..(2*mm),(z t c-D t c)) =∫ c in (0:ℝ)..(2*mm),z t c:=fun t=>by
  have a2:IntervalIntegrable (fun c=>z t c) volume 0 (2*mm):=
   (E.comp (continuous_const.prodMk tZ)).intervalIntegrable _ _
  have a3:IntervalIntegrable (fun c=>D t c) volume 0 (2*mm):=
   (P.comp (continuous_const.prodMk tZ)).intervalIntegrable _ _
  rw[oP a2 a3,a1,sub_zero]
 simp_rw[N]
 rw[je (by linarith[nJ]) (by linarith[nJ])
  (E.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
 have ab:∀c,∫ t in (0:ℝ)..(mm/2),z t c=0:=fun c=>by
  rw[n4 (fun t _=>T t c) ((E.comp (continuous_id.prodMk tS)).intervalIntegrable _ _)];simp[A,l]
 simp[ab]
private lemma ix{m:ℕ}(d:Fin m->tO ℂ)(H:∃j,d j≠0) : ∃(D:tO ℂ) (g:Fin m->tO ℂ),
     D≠0∧(∀j,d j=D*g j)∧(∀z:ℂ,∃j,(g j).eval z≠0):=by
 rcases H with⟨c,t⟩
 suffices h:∀(n:ℕ) (f:Fin m->tO ℂ),f c≠0->(f c).natDegree≤n->∃(D:tO ℂ) (g:Fin m->tO ℂ),
      D≠0∧(∀j,f j=D*g j)∧(∀z:ℂ,∃j,(g j).eval z≠0) from
   h (d c).natDegree d t le_rfl
 intro n;induction n with
 | zero=>
   intro f l o;refine⟨1,f,one_ne_zero,fun _=>(one_mul _).symm,fun _=>⟨c,?_⟩⟩
   rw[qR (sG o)]at l ⊢;rw[Polynomial.eval_C];exact fun N=>l (by simp[N])
 | succ n ih=>
   intro f l o;by_cases r:∀z:ℂ,∃j,(f j).eval z≠0
   · exact⟨1,f,one_ne_zero,fun _=>(one_mul _).symm,r⟩
   · have K:∃e:ℂ,∀j,(f j).eval e=0:=by
      by_contra h;apply r;intro z;by_contra Q;exact h ⟨z,fun j=>Classical.not_not.mp fun S=>Q ⟨j,S⟩⟩
     rcases K with⟨e,w⟩;let A:tO ℂ:=rP-t4 e;have G:A≠0:=Polynomial.X_sub_C_ne_zero e
     have B:∀j,A∣f j:=fun j=>Polynomial.dvd_iff_isRoot.mpr (w j);choose P hf' using B
     have s:P c≠0:=fun N=>l (by rw[hf' c,N,mul_zero]);have y:(P c).natDegree≤n:=by
      have :=tU Polynomial.natDegree (hf' c)
      rw[Polynomial.natDegree_mul G s,Polynomial.natDegree_X_sub_C]at this;omega
     rcases ih P s y with⟨D,g,T,L,E⟩
     exact⟨A*D,g,mul_ne_zero G T,fun j=>by rw[hf' j,L j,mul_assoc],E⟩
private lemma km{g:Type*}(P:tN g ℂ)(φ:g->tO ℂ) :
   ∃Q:tO ℂ,∀z:ℂ,nd (fun s=>(φ s).eval z) P=Q.eval z:=by
 induction P using q4 with
 | C c=>exact⟨t4 c,fun _=>by simp⟩
 | add p q hp hq=>
   rcases hp with⟨Qp,d⟩;rcases hq with⟨Qq,e⟩;exact⟨Qp+Qq,fun z=>by simp[d z,e z]⟩
 | mul_X p s hp=>
   rcases hp with⟨Qp,d⟩;exact⟨Qp*φ s,fun z=>by simp[d z]⟩
private def ey(d:ℕ)(q:tO ℂ)(t c:ℝ):ℂ:=∑m∈oa (d+1),star (q.coeff m) *(mi t:ℂ)^(d-m)*(mn t:ℂ)^m *
 mQ (-(m:ℂ)*(c:ℂ)*I)
private lemma k4(d:ℕ)(q:tO ℂ):Continuous (fun x:ℝ × ℝ=>ey d q x.1 x.2):=u2 _ fun _ _=>
 (((continuous_const.mul ((mu.comp (o4.comp tX)).pow _)).mul ((mu.comp (o3.comp tX)).pow _)).mul
  (qE.comp ((continuous_const.mul (mu.comp tY)).mul tS)))
private lemma fS {d:ℕ} {q:tO ℂ} (r:q.natDegree≤d) {t:ℝ} (s:mi t≠0) (c:ℝ) : ey d q t c=(mi t:ℂ)^d *
     star (q.eval ((p0 t:ℂ)*mQ ((c:ℂ)*I))):=by
 unfold ey;rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le r),star_sum,md]
 refine u3 fun m w=> ?_
 have h:m≤d:=qV.mp (nV.mp w)
 have l:(mi t:ℂ)^d=(mi t:ℂ)^(d-m)*(mi t:ℂ)^m:=by rw[<-pow_add,Nat.sub_add_cancel h]
 have e:(mi t:ℂ)*(p0 t:ℂ)=(mn t:ℂ):=by
   have:mi t*p0 t=mn t:=by rw[oZ,mul_div_cancel₀ _ s]
   exact_mod_cast this
 have g:star (mQ ((c:ℂ)*I)^m) =mQ (-(m:ℂ)*(c:ℂ)*I):=by rw[<-sB,nE,<-qA];congr 1;simp;ring
 have o:star ((p0 t:ℂ)^m)=(p0 t:ℂ)^m:=by rw[star_pow,nE,o0]
 rw[mul_pow,star_mul',star_mul',o,g,l]
 calc star (q.coeff m)*(mi t:ℂ)^(d-m)*(mn t:ℂ)^m *
         mQ (-(m:ℂ)*(c:ℂ)*I)
     = star (q.coeff m)*(mi t:ℂ)^(d-m) *((mi t:ℂ)*(p0 t:ℂ))^m *mQ (-(m:ℂ)*(c:ℂ)*I):=by rw[e]
   _ = _:=by rw[mul_pow];ring
private lemma dO(r:Fin 6)(t c:ℝ)(i j:Fin 4) : (aH r t c).1 i j =
  (if i=(J r).1 then mQ ((c:ℂ)*I) else 1)*c6 r t i j:=by
 rw[k0];simp[c5,mc]
private lemma jW (f:PartialFlag 2->ProjSpace 8) (hf:IsProjectiveEmbedding f)
  (r:Fin 6) (hr:r=0∨r=3) :
  ∃(d:ℕ) (g:Fin 9->tO ℂ),1≤d∧(∀j,(g j).natDegree≤d) ∧(∀t∈o6 (0:ℝ) (mm/2),∀B:ℝ,∃j,ey d (g j) t B≠0) ∧
    (∀t∈o6 (0:ℝ) (mm/2),∀B:ℝ,(cs (by omega) (by omega) f (aH r t B)).transpose =
        ay (fun j=>ey d (g j) t B)):=by
 let vP:Fin 4->tO ℂ:=if r=0 then ![1,rP,0,0] else ![1,0,0,0]
 let bP:Fin 2->Fin 4->tO ℂ:=if r=0 then ![![1,0,0,0],![0,1,0,0]] else ![![1,0,0,0],![0,1,rP,0]]
 let pP:PluckerIdx 2->tO ℂ:=fun σ=>tF (oe fun i j=>bP i (σ.1 j))
 have e4:∀z:ℂ,(fun σ=>(pP σ).eval z) =pluckerCoords (fun i j=>(bP i j).eval z):=fun z=>by
  ext σ;simp[pP,pluckerCoords,Matrix.det_fin_two]
 let A:ℝ->ℝ->ℂ:=fun t B=>(p0 t:ℂ)*mQ ((B:ℂ)*I)
 have ea:∀{t:ℝ},mi t≠0->∀B:ℝ,IsFlagRep (bG 2 (by omega) (by omega) (aH r t B))
      (fun i=>(vP i).eval (A t B)) (fun σ=>(pP σ).eval (A t B)):=fun {t} T B=>by
  have ar:(mi t:ℂ)≠0:=nf.mpr T;have ft:(mi t:ℂ)*(p0 t:ℂ)=(mn t:ℂ):=by
    have:mi t*p0 t=mn t:=by rw[oZ,mul_div_cancel₀ _ T]
    exact_mod_cast this
  have i1:(mi t:ℂ)^2+(mn t:ℂ)^2=1:=by exact_mod_cast qQ t
  set e:ℂ:=mQ ((B:ℂ)*I);have m1:e≠0:=q8 _;rw[e4];rcases hr with rfl|rfl
  · have dm:(fun i=>(aH 0 t B).1 i 0) =(mi t:ℂ)•![1,A t B,0,0]:=by
      ext i;rw[dO];fin_cases i<;>simp[c6,J,A,-od,-oc, -sN]
      rw[<-ft];ring
    have a1:(fun i:Fin 4=>(vP i).eval (A t B))=![1,A t B,0,0]:=by
      ext i;fin_cases i<;>first | exact ph | exact pn | exact qY
    have a2:(fun i:Fin 2=>fun j:Fin 4=>(bP i j).eval (A t B)) =
        ![(![1,0,0,0]:Fin 4->ℂ),![0,1,0,0]]:=by
      ext i j;fin_cases i<;>fin_cases j<;>first | exact ph | exact pn
    rw[a1,a2];refine⟨fun h=>one_ne_zero (tV h 0),?_,_,?_,?_,rfl⟩
    · change n9 ℂ {_}=n9 ℂ {fun i=>(aH 0 t B).1 i 0};rw[dm,rb (tG _ ar)]
    · rw[o1];intro c hc m;have h0:=tV hc 0;have h1:=tV hc 1
      simp[rO]at h0 h1;fin_cases m<;>assumption
    · dsimp only[bG];apply le_antisymm<;>rw[pD]<;>rintro _ ⟨m,rfl⟩
      · have mb:(![1,0,0,0]:Fin 4->ℂ) =(mi t:ℂ)•(fun i=>(aH 0 t B).1 i 0) -
             (mn t:ℂ)•(fun i=>(aH 0 t B).1 i 1):=by
          ext i;fin_cases i<;>
            simp[dO,c6,J,-od,-oc]
          · linear_combination -i1
          · ring
        have me:(![0,1,0,0]:Fin 4->ℂ) =(e⁻¹*(mn t:ℂ))•(fun i=>(aH 0 t B).1 i 0) +
             (e⁻¹*(mi t:ℂ))•(fun i=>(aH 0 t B).1 i 1):=by
          ext i;fin_cases i<;>
            simp[dO,c6,J,-od,-oc]
          · ring
          · change 1=e⁻¹*(mn t:ℂ)*(e*(mn t:ℂ)) +e⁻¹*(mi t:ℂ)*(e*(mi t:ℂ))
            have:e⁻¹*(mn t:ℂ)*(e*(mn t:ℂ)) +e⁻¹*(mi t:ℂ)*(e*(mi t:ℂ)) =
             (e⁻¹*e)*((mi t:ℂ)^2+(mn t:ℂ)^2):=by ring
            rw[this,inv_mul_cancel₀ m1,i1,mul_one]
        fin_cases m
        · dsimp;rw[mb];exact sx _ (ny _ _ (mM ⟨0,rfl⟩)) (ny _ _ (mM ⟨1,rfl⟩))
        · dsimp;rw[me];exact rc _ (ny _ _ (mM ⟨0,rfl⟩)) (ny _ _ (mM ⟨1,rfl⟩))
      · have heq:(fun i=>(aH 0 t B).1 i ⟨m.1,by omega⟩) =
            ((aH 0 t B).1 0 ⟨m.1,by omega⟩)•(![1,0,0,0]:Fin 4->ℂ) +
             ((aH 0 t B).1 1 ⟨m.1,by omega⟩)•(![0,1,0,0]:Fin 4->ℂ):=by
          fin_cases m<;>{ ext i;fin_cases i<;>simp[dO,c6,J] }
        change (fun i=>(aH 0 t B).1 i ⟨m.1,by omega⟩)∈_
        rw[heq];exact rc _ (ny _ _ (mM ⟨0,rfl⟩)) (ny _ _ (mM ⟨1,rfl⟩))
  · have hv:(fun i=>(aH 3 t B).1 i 0)=![1,0,0,0]:=by
      ext i;fin_cases i<;>simp[dO,c6,J]
    have cf:(fun i=>(aH 3 t B).1 i 1) =(mi t:ℂ)•![0,1,A t B,0]:=by
      ext i;rw[dO];fin_cases i<;>simp[c6,J,A,-od,-oc, -sN]
      rw[<-ft];ring
    have a1:(fun i:Fin 4=>(vP i).eval (A t B))=![1,0,0,0]:=by
      ext i;fin_cases i<;>first | exact ph | exact pn
    have a2:(fun i:Fin 2=>fun j:Fin 4=>(bP i j).eval (A t B)) =
        ![(![1,0,0,0]:Fin 4->ℂ),![0,1,A t B,0]]:=by
      ext i j;fin_cases i<;>fin_cases j<;>first | exact ph | exact pn | exact qY
    rw[a1,a2];refine⟨fun h=>one_ne_zero (tV h 0),by change _=n9 ℂ {_};rw[hv],_,?_,?_,rfl⟩
    · rw[o1];intro c hc m;have h0:=tV hc 0;have h1:=tV hc 1
      simp[rO]at h0 h1;fin_cases m<;>assumption
    · dsimp only[bG];apply le_antisymm<;>rw[pD]<;>rintro _ ⟨m,rfl⟩
      · fin_cases m
        · dsimp;rw[<-hv];exact mM ⟨0,rfl⟩
        · dsimp;rw[show(![0,1,A t B,0]:Fin 4->ℂ) =
            (mi t:ℂ)⁻¹•(fun i=>(aH 3 t B).1 i 1) by rw[cf,inv_smul_smul₀ ar]]
          exact ny _ _ (mM ⟨1,rfl⟩)
      · fin_cases m
        · change (fun i=>(aH 3 t B).1 i 0)∈_;rw[hv];exact mM ⟨0,rfl⟩
        · change (fun i=>(aH 3 t B).1 i 1)∈_;rw[cf];exact ny _ _ (mM ⟨1,rfl⟩)
 rcases e6 (k:=2) (by omega) (by omega) hf.1 (aH r 0 0) with
  ⟨_,_,P,_,ha,hb⟩
 choose bu hg₀ using fun j=>km (P j) (op vP pP)
 have W:∀j z,nd (op (fun i=>(vP i).eval z) (fun σ=>(pP σ).eval z)) (P j)=(bu j).eval z:=fun j z=>by
    have ev:(fun s=>(op vP pP s).eval z) =op (fun i=>(vP i).eval z) (fun σ=>(pP σ).eval z):=
      funext fun s=>by cases s<;>rfl
    rw[<-ev];exact hg₀ j z
 have mt:(aH r 0 0).1=1:=by change (ax ((0:ℝ)•bt (J r).1)).1*(ax ((0:ℝ)•af r)).1=1;simp[ax]
 have f2:∃j,bu j≠0:=by
  have heq:(fun j=>(bu j).eval 0)=(fun j=>nd
      (op (de (aH r 0 0).1) (dJ 2 (by omega) (aH r 0 0).1)) (P j)):=by
    ext j;rw[<-W j 0,mt];congr 2;apply funext;intro s;cases s with
    | inl i=>rcases hr with rfl|rfl<;>fin_cases i<;>simp[vP,de]
    | inr σ=>
      simp only[sC,e4,dJ];refine tV (tU pluckerCoords ?_) σ
      rcases hr with rfl|rfl<;>
        { ext a b;fin_cases a<;>fin_cases b<;>first | exact ph | exact pn |
             exact qY }
  obtain⟨j,hj⟩:=pa.mp (heq.symm ▸ ha);exact⟨j,fun h=>hj (by simp[h])⟩
 rcases ix bu f2 with⟨D,g,hD,i2,g0⟩;let d:ℕ:=mI.sup (fun j:Fin 9=>(g j).natDegree)
 have c1:∀j,(g j).natDegree≤d:=fun j=>s8 (f:=fun l:Fin 9=>(g l).natDegree) (mj j)
 have g5:∀{t:ℝ},mi t≠0->∀{B:ℝ},D.eval (A t B)≠0->(cs (by omega) (by omega) f (aH r t B)).transpose =
      ay (fun j=>ey d (g j) t B):=fun {t} T {B} ia=>by
  obtain⟨V,S⟩:=g0 (A t B)
  have hw:(fun j=>nd (op (fun i=>(vP i).eval (A t B)) (fun σ=>(pP σ).eval (A t B))) (P j))≠0:=
    fun h0=>mul_ne_zero ia S (by simpa[W,i2]using tV h0 V)
  have mv:=hb _ _ _ (ea T B) hw
  have my:cs (by omega) (by omega) f (aH r t B) =ay (fun j=>(g j).eval (A t B)):=by
    simp only[cs,mv,dR]
    rw[show(fun j=>nd _ (P j)) =D.eval (A t B)•(fun j=>(g j).eval (A t B)) from by ext j;simp[W,i2],
      fE ia]
  have hd:(fun j=>ey d (g j) t B) =((mi t:ℂ)^d)•(fun j=>star ((g j).eval (A t B))):=by
    ext j;exact fS (c1 j) T B
  have ge:(ay (fun j=>(g j).eval (A t B))).transpose =ay (fun j=>star ((g j).eval (A t B))):=by
    ext a b;simp[ay,mul_comm]
  rw[my,ge,hd,fE (pow_ne_zero d (nf.mpr T))]
 have na:1≤d:=by
  by_contra go;have nj:∀j,(g j).natDegree=0:=fun j=>sG ((c1 j).trans (by omega))
  have hc:∀j,(g j).eval (A (mm/4) 0)=(g j).eval (A 0 0):=fun j=>by rw[qR (nj j)];simp
  have au:∀(t:ℝ),mn t≠0->mi t≠0->∃B:ℝ,D.eval (A t B)≠0:=fun t ok T=>by
    by_contra Z;simp only[not_exists,Classical.not_not]at Z;let M:ℕ:=D.roots.toFinset.card+1
    have f1:(0:ℝ)<(M:ℝ):=by exact_mod_cast Nat.succ_pos _
    let o:Fin M->ℝ:=fun m=>(m.1:ℝ)/(M:ℝ)
    have g2:(p0 t:ℂ)≠0:=nf.mpr (by rw[oZ];exact div_ne_zero ok T)
    have eb:Set.InjOn (fun m=>A t (o m)) pR:=fun E _ G _ he=>by
      have hg:=mul_left_cancel₀ g2 he;rcases Complex.exp_eq_exp_iff_exists_int.mp hg with⟨k,hk⟩
      have ib:o E=o G+(k:ℝ)*(2*mm):=by have :=tU tB hk;simp at this;linarith
      have s4 : |o E-o G| < 1:=by
        have h1:0≤o E∧o E<1:=⟨div_nonneg (qf _) (le_of_lt f1),(div_lt_one f1).mpr (tM.mpr E.2)⟩
        have h2:0≤o G∧o G<1:=⟨div_nonneg (qf _) (le_of_lt f1),(div_lt_one f1).mpr (tM.mpr G.2)⟩
        rw[abs_lt];constructor<;>linarith
      have gt:k=0:=by
        by_contra gt;have st:(1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast sa gt
        have u4:(1:ℝ)<2*mm:=by linarith[s7]
        have hh:(0:ℝ)<2*mm:=by linarith
        have:1 < |o E-o G| := by
          rw[show o E-o G=(k:ℝ)*(2*mm) by linarith,abs_mul,abs_of_pos hh]
          nlinarith
        linarith
      subst gt;simp at ib;exact nm (pE ((div_left_inj' (u1 f1)).mp ib))
    have ec:tu (fun m=>A t (o m)) mI⊆D.roots.toFinset:=by
      intro w hw;rcases rz.mp hw with⟨m,_,rfl⟩;exact qI.mpr ((qG hD).mpr (Z (o m)))
    have a3:=r7 ec;rw[rV (fun a _ b _ h=>eb trivial trivial h),np,nb]at a3;omega
  have p1:mn (mm/4)≠0:=by rw[Real.sin_pi_div_four];positivity
  have cf:mi (mm/4)≠0:=by rw[Real.cos_pi_div_four];positivity
  have p2:mn (mm/6)≠0:=by rw[sU];norm_num
  have h3:mi (mm/6)≠0:=by rw[sW];positivity
  rcases au (mm/4) p1 cf with⟨H,fn⟩;rcases au (mm/6) p2 h3 with⟨K,fp⟩;have _:=hc
  have hi:cs (by omega) (by omega) f (aH r (mm/4) H) =cs (by omega) (by omega) f (aH r (mm/6) K):=by
    have p3:=g5 cf fn;have p4:=g5 h3 fp
    have pm:ay (fun j=>ey d (g j) (mm/4) H) =ay (fun j=>ey d (g j) (mm/6) K):=by
      have ab:d=0:=by omega
      have ic:∀t B,(fun j=>ey d (g j) t B)=fun j=>star ((g j).coeff 0):=
        fun t B=>by ext j;simp[ey,ab]
      rw[ic,ic]
    exact Matrix.transpose_injective (p3.trans (pm.trans p4.symm))
  have hl:f (bG 2 (by omega) (by omega) (aH r (mm/4) H)) =
      f (bG 2 (by omega) (by omega) (aH r (mm/6) K)):=by
    set q1:=f (bG 2 (by omega) (by omega) (aH r (mm/4) H))
    set U:=f (bG 2 (by omega) (by omega) (aH r (mm/6) K));obtain⟨V,S⟩:=pa.mp (nB U)
    set S2:ℂ:=((∑ l,mY (U.rep l):ℝ):ℂ);have hs:S2≠0:=nf.mpr (u1 (cr (nB U)))
    have pq:∑ x,U.rep x*star (U.rep x)=S2:=by simp only[S2,ob];exact u3 fun x _=>by rw[nE,nP]
    have ho:U.rep=(ay q1.rep).mulVec U.rep:=by
      change U.rep=(cs (by omega) (by omega) f _).mulVec U.rep;rw[hi];ext i
      simp only[cs,ay,oU,dotProduct,mH,nO,tW,<-ob]
      change U.rep i=∑ x,S2⁻¹*(U.rep i*star (U.rep x))*U.rep x
      have hf:∑ x,S2⁻¹*(U.rep i*star (U.rep x))*U.rep x =S2⁻¹*U.rep i*∑ x,U.rep x*star (U.rep x):=by
        rw[md];exact u3 fun x _=>by ring
      rw[hf,pq];field_simp[hs]
    set S1:ℂ:=((∑ l,mY (q1.rep l):ℝ):ℂ);let c:ℂ:=S1⁻¹*∑ x,star (q1.rep x)*U.rep x
    have ih:U.rep=c•q1.rep:=by
      ext i;conv_lhs=>rw[ho]
      simp only[ay,oU,dotProduct,mH,nO,tW,<-ob,mU,c,S1,md,mN];exact u3 fun x _=>by ring
    have ar:c≠0:=fun h0=>S (by simp[ih,h0]);rw[<-oO q1,<-oO U,oQ]
    exact⟨Units.mk0 c⁻¹ (inv_ne_zero ar),by
      change c⁻¹•U.rep=q1.rep;rw[ih,inv_smul_smul₀ ar]⟩
  have iv:=hf.2.1 hl;have g3 : ‖A (mm/4) H‖ ≠ ‖A (mm/6) K‖ := by
    simp only[A,norm_mul,rA,mul_one,pj,Real.tan_pi_div_four,norm_one]
    have pr:p0 (mm/6)=1/sl 3:=by rw[oZ,sU,sW];field_simp
    rw[pr,sV (by positivity)];intro h;have:sl 3=1:=by field_simp at h;linarith
    have :=tU (· ^ 2) this;norm_num at this
  rcases ea cf H with⟨_,ps,_,_,_,_⟩;rcases ea h3 K with⟨_,qv,_,_,_,_⟩;rcases hr with rfl|rfl
  · have ev:=ps.trans ((tU (fun x=>x.1.1) iv).trans qv.symm)
    have c2:(fun i=>(vP i).eval (A (mm/4) H)) ∈n9 ℂ {fun i=>(vP i).eval (A (mm/6) K)}:=by
      rw[<-ev];exact mM rfl
    rcases pV.mp c2 with⟨c,ck⟩;have e0:=tV ck 0;have e1:=tV ck 1
    simp[vP]at e0 e1;exact g3 (by rw[<-e1,e0,one_mul])
  · have ev:(bG 2 (by omega) (by omega) (aH 3 (mm/4) H)).1.2 =
        (bG 2 (by omega) (by omega) (aH 3 (mm/6) K)).1.2:=
      tU (fun x=>x.1.2) iv
    have hm:(fun i:Fin 4=>(aH 3 (mm/4) H).1 i 1) ∈
        (bG 2 (by omega) (by omega) (aH 3 (mm/6) K)).1.2:=by
      rw[<-ev];exact mM ⟨1,rfl⟩
    dsimp only[bG]at hm;rw[Submodule.mem_span_range_iff_exists_fun]at hm;rcases hm with⟨c,ck⟩
    rw[rO]at ck;have e1:=tV ck 1;have e2:=tV ck 2;simp[dO,c6,J,-od,-oc]at e1 e2
    have n1:=tU norm e1;have n2:=tU norm e2
    simp only[norm_mul,norm_div,norm_inv,Complex.norm_ofNat,rA,
      pj,sV (Real.sqrt_nonneg _),one_mul]at n1 n2
    have ar : ‖c 1‖ ≠ 0:=fun h=>by rw[h,zero_mul]at n2;linarith[show(0:ℝ)< sl 2/2 by positivity]
    have r1:sl 3=1:=mul_left_cancel₀ ar (by linarith);have :=tU (· ^ 2) r1;norm_num at this
 have k1:∀t∈o6 (0:ℝ) (mm/2),∀B:ℝ,∃j,ey d (g j) t B≠0:=by
  intro t ht B;by_cases go:t< mm/2
  · have T:mi t≠0:=u1 (sm ⟨by linarith[ht.1,nJ],go⟩);obtain⟨j,hj⟩:=g0 (A t B)
    exact⟨j,by rw[fS (c1 j) T B];exact mul_ne_zero (pow_ne_zero d (nf.mpr T)) (star_ne_zero.mpr hj)⟩
  · have es:t=mm/2:=le_antisymm ht.2 (le_of_not_gt go);subst es
    obtain⟨V,_,S⟩:=Finset.exists_mem_eq_sup mI Finset.univ_nonempty (fun j:Fin 9=>(g j).natDegree)
    have k2:(g V).natDegree=d:=S.symm;have hq:g V≠0:=fun h0=>by simp[h0]at k2;omega
    refine⟨V,?_⟩
    rw[ey,mw d]
    · simp only[tH,pow_zero,mul_one,qd,rf,one_pow,<-k2,Polynomial.coeff_natDegree]
      exact mul_ne_zero (star_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)) (q8 _)
    · intro m hm r2;have hu:m< d:=rs (qV.mp (nV.mp hm)) r2;simp[rh,zero_pow (qW hu)]
    · intro h;exact absurd (nV.mpr (rL d)) h
 have Q:∀j,Continuous (fun x:ℝ × ℝ=>ey d (g j) x.1 x.2):=fun j=>k4 d (g j)
 refine⟨d,g,na,c1,k1,fun t ht B=> ?_⟩
 have r3:=(dX (k:=2) (by omega) (by omega) hf.1).1
 have r4:ContinuousOn (fun x:ℝ × ℝ=>(cs (by omega) (by omega) f (aH r x.1 x.2)).transpose)
    (o6 0 (mm/2)×ˢpR):=
  (continuous_pi fun a=>continuous_pi fun b=>(r3.lY b a).continuous.comp (cD r)).continuousOn
 have r5:ContinuousOn (fun x:ℝ × ℝ=>ay (fun j=>ey d (g j) x.1 x.2)) (o6 0 (mm/2)×ˢpR):=by
  refine continuousOn_pi.mpr fun a=>continuousOn_pi.mpr fun b=> ?_
  have r6:Continuous (fun x:ℝ × ℝ=>∑ l:Fin 9,mY (ey d (g l) x.1 x.2)):=u2 _ fun l _=>rW.comp (Q l)
  have hy:(fun y:ℝ × ℝ=>ay (fun j=>ey d (g j) y.1 y.2) a b) =
      fun y:ℝ × ℝ=>(((∑ l:Fin 9,mY (ey d (g l) y.1 y.2))⁻¹:ℝ):ℂ) *
        (ey d (g a) y.1 y.2*star (ey d (g b) y.1 y.2)):=
    funext fun y=>by simp[ay,<-ob]
  rw[hy]
  exact(mu.comp_continuousOn (r6.continuousOn.inv₀ fun x (hx:x∈o6 (0:ℝ) (mm/2)×ˢ(pR:Set ℝ))=>
      u1 (cr (pa.mpr (k1 x.1 hx.1 x.2))))).mul
    (((Q a).mul (continuous_star.comp (Q b))).continuousOn)
 let Y:ℕ->ℝ:=fun n=>if t< mm/4 then t+mm/(8*((n:ℝ)+1)) else t-mm/(8*((n:ℝ)+1))
 have L:∀n,Y n∈sD (0:ℝ) (mm/2):=fun n=>by
  have m0:0< mm/(8*((n:ℝ)+1)) ∧mm/(8*((n:ℝ)+1))≤mm/8:=by
    refine⟨by have :=nJ;positivity,?_⟩
    exact div_le_div_of_nonneg_left (le_of_lt nJ) (by norm_num) (by linarith[qf (α:=ℝ) n])
  dsimp only[Y];split_ifs with h
  · exact⟨by linarith[ht.1],by linarith[nJ]⟩
  · exact⟨by linarith[nJ],by linarith[ht.2]⟩
 have e3:Tendsto Y atTop (nhds t):=by
  have h0:Tendsto (fun n:ℕ=>mm/(8*((n:ℝ)+1))) atTop (nhds 0):=by
    have:(fun n:ℕ=>mm/(8*((n:ℝ)+1))) =fun n:ℕ=>(mm/8)*(1/((n:ℝ)+1)):=by ext n;field_simp
    rw[this];simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (mm/8)
  by_cases h:t< mm/4
  · simp only[Y,if_pos h];simpa using tendsto_const_nhds.add h0
  · simp only[Y,if_neg h];simpa using tendsto_const_nhds.sub h0
 have g4:∃ᶠ n:ℕ in atTop,D.eval (A (Y n) B)≠0:=by
  rw[Filter.frequently_atTop];intro N
  by_contra Z;simp only[not_exists,not_and,Classical.not_not]at Z
  let o:Fin (D.roots.toFinset.card+1)->ℕ:=fun m=>N+m.1
  have eb:Set.InjOn (fun m=>A (Y (o m)) B) pR:=fun E _ G _ he=>by
    have es:(p0 (Y (o E)):ℂ)=(p0 (Y (o G)):ℂ):=mul_right_cancel₀ (q8 _) he
    have ge:p0 (Y (o E))=p0 (Y (o G)):=Complex.ofReal_injective es;have h1:=L (o E);have h2:=L (o G)
    have be:Y (o E)=Y (o G):=Real.strictMonoOn_tan.injOn (show Y (o E)∈sD (-(mm/2)) (mm/2) from
          ⟨by linarith[h1.1,nJ],h1.2⟩)
        (show Y (o G)∈sD (-(mm/2)) (mm/2) from ⟨by linarith[h2.1,nJ],h2.2⟩) ge
    have ab:mm/(8*((o E:ℝ)+1))=mm/(8*((o G:ℝ)+1)):=by dsimp only[Y]at be;split_ifs at be<;>linarith
    have s5:8*((o E:ℝ)+1)=8*((o G:ℝ)+1):=by
      have hp:=u1 nJ;have d1:(8*((o E:ℝ)+1))≠0:=by positivity
      have d2:(8*((o G:ℝ)+1))≠0:=by positivity
      field_simp[hp,d1,d2]at ab;linarith
    have hz:o E=o G:=pE (by linarith:(o E:ℝ)=o G);exact nm (by dsimp[o]at hz;omega)
  have ec:tu (fun m=>A (Y (o m)) B) mI⊆D.roots.toFinset:=by
    intro w hw;rcases rz.mp hw with⟨m,_,rfl⟩
    exact qI.mpr ((qG hD).mpr (Z (o m) (Nat.le_add_right N m.1)))
  have a3:=r7 ec;rw[rV (fun a _ b _ h=>eb trivial trivial h),np,nb]at a3;omega
 have ka:Tendsto (fun n=>(Y n,B)) atTop (nhds (t,B)):=e3.prodMk_nhds tendsto_const_nhds
 have c2:∀n,(Y n,B)∈o6 (0:ℝ) (mm/2)×ˢ(pR:Set ℝ):=fun n=>⟨pG (L n),trivial⟩
 have hL:=(r4.continuousWithinAt ⟨ht,trivial⟩).tendsto.comp
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ka (mh c2))
 have hR:=(r5.continuousWithinAt ⟨ht,trivial⟩).tendsto.comp
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ka (mh c2))
 exact tendsto_nhds_unique_of_frequently_eq hL hR (g4.mono fun n hn=>
  g5 (u1 (sm ⟨by linarith[(L n).1,nJ],(L n).2⟩)) hn)
private def j3(d:ℕ)(q:tO ℂ)(t c:ℝ):ℂ:=∑m∈oa (d+1),star (q.coeff m) *
 (((d-m:ℕ):ℂ)*(mi t:ℂ)^(d-m-1)*(-(mn t:ℂ)) *(mn t:ℂ)^m +(mi t:ℂ)^(d-m)*(((m:ℕ):ℂ)*(mn t:ℂ)^(m-1) *
  (mi t:ℂ))) *
 mQ (-(m:ℂ)*(c:ℂ)*I)
private def gB(d:ℕ)(q:tO ℂ)(t c:ℝ):ℂ:=∑m∈oa (d+1),star (q.coeff m) *(mi t:ℂ)^(d-m)*(mn t:ℂ)^m *
 ((-(m:ℂ)*I)*mQ (-(m:ℂ)*(c:ℂ)*I))
private def hO(d:ℕ)(q:tO ℂ)(t c:ℝ):ℂ:=∑m∈oa (d+1),star (q.coeff m) *
 (((d-m:ℕ):ℂ)*(mi t:ℂ)^(d-m-1)*(-(mn t:ℂ)) *(mn t:ℂ)^m +(mi t:ℂ)^(d-m)*(((m:ℕ):ℂ)*(mn t:ℂ)^(m-1) *
  (mi t:ℂ))) *
 ((-(m:ℂ)*I)*mQ (-(m:ℂ)*(c:ℂ)*I))
private lemma bw(d:ℕ)(q:tO ℂ)(t c:ℝ) : HasDerivAt (fun g=>ey d q g c) (j3 d q t c) t ∧
   HasDerivAt (fun e=>ey d q t e) (gB d q t c) c ∧
   HasDerivAt (fun g=>gB d q g c) (hO d q t c) t ∧
   HasDerivAt (fun e=>j3 d q t e) (hO d q t c) c:=by
 have h:∀k:ℕ,HasDerivAt (fun g:ℝ=>(mi g:ℂ)^k) ((k:ℂ)*(mi t:ℂ)^(k-1)*(-(mn t:ℂ))) t:=fun k=>by
   simpa only[tL,qg,p7,sc,p6]using bZ ((rg t).pow k)
 have l:∀k:ℕ,HasDerivAt (fun g:ℝ=>(mn g:ℂ)^k) ((k:ℂ)*(mn t:ℂ)^(k-1)*(mi t:ℂ)) t:=fun k=>by
   simpa only[tL,qg,p7,sc]using bZ ((qe t).pow k)
 have o:∀m:ℕ,HasDerivAt (fun e:ℝ=>mQ (-(m:ℂ)*(e:ℂ)*I)) ((-(m:ℂ)*I)*mQ (-(m:ℂ)*(c:ℂ)*I)) c:=
   fun m=>fg (-(m:ℂ)) I c
 refine⟨?_,?_,?_,?_⟩
 · unfold ey j3;exact mX fun m _=>((((h (d-m)).mul (l m)).const_mul (star (q.coeff m))).mul_const
    (mQ (-(m:ℂ)*(c:ℂ)*I))).congr_of_eventuallyEq
    (mh fun _=>by dsimp;ring)
 · unfold ey gB;exact mX fun m _=>(o m).const_mul _
 · unfold gB hO;exact mX fun m _=>((((h (d-m)).mul (l m)).const_mul (star (q.coeff m))).mul_const
    ((-(m:ℂ)*I) *mQ (-(m:ℂ)*(c:ℂ)*I))).congr_of_eventuallyEq
    (mh fun _=>by dsimp;ring)
 · unfold j3 hO;exact mX fun m _=>(o m).const_mul _
private lemma hY{u h uth:Fin 9->ℂ}(S:u≠0) :
  let N:ℂ:=((∑ l,mY (u l):ℝ):ℂ);let z:ℂ:=∑ l,(star (h l)*u l+star (u l)*h l)
  let Nth:ℂ:=∑ l,(star (uth l)*u l+star (u l)*uth l);let P:=ay u
  let K:Matrix (Fin 9) (Fin 9) ℂ:=fun i j=>
    -(N^2)⁻¹*z*(u i*star (u j))+N⁻¹*(h i*star (u j)+u i*star (h j))
  let y:Matrix (Fin 9) (Fin 9) ℂ:=fun i j=>
    -(N^2)⁻¹*Nth*(u i*star (u j))+N⁻¹*(uth i*star (u j)+u i*star (uth j))
  (P*(K*y-y*K)*P).trace =N⁻¹*(∑ l,(star (h l)*uth l-star (uth l)*h l)) -
      (N^2)⁻¹*(z*(∑ l,star (u l)*uth l)-Nth*(∑ l,star (u l)*h l)):=by
 intro N z Nth P K y;have o:N≠0:=nf.mpr (u1 (cr S));have c:∑ l,star (u l)*u l=N:=by
  simp only[N,ob];exact u3 fun l _=>by rw[mul_comm,nE,nP]
 have D:∀A:Matrix (Fin 9) (Fin 9) ℂ,(P*A*P).trace=N⁻¹*∑ i,∑ j,star (u i)*A i j*u j:=fun A=>by
  have B:(P*A*P).trace=((P*P)*A).trace:=by rw[Matrix.trace_mul_comm (P*A) P,<-mg]
  have E:P*P=P:=by
    ext i j;simp only[P,ay,mc,mH,nO,tW,<-ob]
    change ∑ x,N⁻¹*(u i*star (u x))*(N⁻¹*(u x*star (u j))) =N⁻¹*(u i*star (u j))
    calc ∑ x,N⁻¹*(u i*star (u x))*(N⁻¹*(u x*star (u j)))
        = N⁻¹*N⁻¹*(u i*star (u j))*∑ x,star (u x)*u x:=by rw[md];exact u3 fun x _=>by ring
      _ = N⁻¹*(u i*star (u j)):=by rw[c];field_simp[o]
  rw[B,E];simp only[o8,oA,mc,P,ay,mH,nO,tW,<-ob];change ∑ i,∑ j,N⁻¹*(u i*star (u j))*A j i=_
  rw[md,mE];exact u3 fun j _=>by rw[md];exact u3 fun i _=>by ring
 have g:∀(a b:Fin 9->ℂ) (r s:ℂ),r=∑ l,(star (a l)*u l+star (u l)*a l)->
    s=∑ l,(star (b l)*u l+star (u l)*b l)->
    (∑ i,∑ j,star (u i)*(∑ k,(-(N^2)⁻¹*r*(u i*star (u k))+N⁻¹*(a i*star (u k)+u i*star (a k))) *
      (-(N^2)⁻¹*s*(u k*star (u j))+N⁻¹*(b k*star (u j)+u k*star (b j)))) *
      u j) =
    (∑ l,star (a l)*b l)-N⁻¹*(∑ l,star (a l)*u l)*(∑ l,star (u l)*b l):=by
  intro a b r s G H;set L:=∑ l,star (u l)*a l;set d:=∑ l,star (a l)*u l
  set e:=∑ l,star (u l)*b l;set Q:=∑ l,star (b l)*u l;set T:=∑ l,star (a l)*b l
  have U:∀i k,star (u i) *(-(N^2)⁻¹*r*(u i*star (u k))+N⁻¹*(a i*star (u k)+u i*star (a k))) =
      (-(N^2)⁻¹*r*(star (u i)*u i)+N⁻¹*(star (u i)*a i))*star (u k) +
        N⁻¹*(star (u i)*u i)*star (a k):=fun _ _=>by ring
  have V:∀k j,(-(N^2)⁻¹*s*(u k*star (u j))+N⁻¹*(b k*star (u j)+u k*star (b j))) *u j =
      u k*(-(N^2)⁻¹*s*(star (u j)*u j)+N⁻¹*(star (b j)*u j)) +
        b k*(N⁻¹*(star (u j)*u j)):=fun _ _=>by ring
  have t:∀k,∑ i,star (u i) *(-(N^2)⁻¹*r*(u i*star (u k))+N⁻¹*(a i*star (u k)+u i*star (a k))) =
      -(N⁻¹)*d*star (u k)+star (a k):=fun k=>by
    simp_rw[U,mq,<-mN,mq, <-md,c]
    have:r=d+L:=by simp only[G,d,L,mq]
    rw[this,<-inv_pow];linear_combination (inv_mul_cancel₀ o) *(star (a k)-(d+L)*(N⁻¹*star (u k)))
  have w:∀k,∑ j,(-(N^2)⁻¹*s*(u k*star (u j))+N⁻¹*(b k*star (u j)+u k*star (b j))) *
      u j = -(N⁻¹)*e*u k+b k:=fun k=>by
    simp_rw[V,mq,<-md,mq, <-md,c]
    have:s=Q+e:=by simp only[H,Q,e,mq]
    rw[this,<-inv_pow];linear_combination (inv_mul_cancel₀ o) *(b k-(Q+e)*(N⁻¹*u k))
  calc (∑ i,∑ j,star (u i)*(∑ k,_*_)*u j)
      = ∑ k,(∑ i,star (u i)*_)*(∑ j,_*u j):=by
        have B:∀i,(∑ j,star (u i)*(∑ k,
            (-(N^2)⁻¹*r*(u i*star (u k))+N⁻¹*(a i*star (u k)+u i*star (a k))) *
            (-(N^2)⁻¹*s*(u k*star (u j))+N⁻¹*(b k*star (u j)+u k*star (b j)))) *
            u j)=∑ k,(star (u i) *
            (-(N^2)⁻¹*r*(u i*star (u k))+N⁻¹*(a i*star (u k)+u i*star (a k)))) *
            (∑ j,(-(N^2)⁻¹*s*(u k*star (u j)) +N⁻¹*(b k*star (u j)+u k*star (b j)))*u j):=fun i=>by
          simp_rw[md,mN];rw[mE];exact u3 fun k _=>u3 fun j _=>by ring
        simp_rw[B];rw[mE];exact u3 fun k _=>(mN _ _ _).symm
    _ = ∑ k,(-(N⁻¹)*d*star (u k)+star (a k))*(-(N⁻¹)*e*u k+b k):=
        u3 fun k _=>by rw[t k,w k]
    _ = (N⁻¹)^2*d*e*(∑ k,star (u k)*u k)-N⁻¹*d*(∑ k,star (u k)*b k) -
          N⁻¹*e*(∑ k,star (a k)*u k)+∑ k,star (a k)*b k:=by
        have:∀k,(-(N⁻¹)*d*star (u k)+star (a k))*(-(N⁻¹)*e*u k+b k) =
            (N⁻¹)^2*d*e*(star (u k)*u k)+(-(N⁻¹)*d*(star (u k)*b k)) +
              (-(N⁻¹)*e*(star (a k)*u k))+star (a k)*b k:=fun _=>by ring
        simp_rw[this,mq,<-md];ring
    _ = T-N⁻¹*d*e:=by
        rw[c];linear_combination (inv_mul_cancel₀ o)*(N⁻¹*d*e)
 rw[D];simp only[mC,mc,mul_sub,sub_mul,mK];rw[g h uth z Nth rfl rfl,g uth h Nth z rfl rfl]
 have B:z=(∑ l,star (h l)*u l)+∑ l,star (u l)*h l:=mq
 have W:Nth=(∑ l,star (uth l)*u l)+∑ l,star (u l)*uth l:=mq;rw[B,W,<-inv_pow];ring
private lemma i7 {n:Type*} [Fintype n] [DecidableEq n] {P:U4->Matrix n n ℂ}
  (e:aD P) (g:U4) (ξ c:aa) :
  aT P 1 g ![ξ,c]=(I/2) *(P g*(O ξ P g*O c P g - O c P g*O ξ P g)*P g).trace:=by
 simp only[cT,b3,a0,aF,mH,mU,mf,tW,<-md];congr 1
 have d:∀a b:n,a6 (an P) (an P) a b g ![ξ,c] =(O ξ P g*O c P g-O c P g*O ξ P g) a b:=fun a b=>by
   simp[a6,a0,bX,e.lw,mc,mK]
 simp only[bm,b6,aE,ac,aG,aM,a0,mf,tW,d,o8,oA,mc,mN,md]
 exact u3 fun _ _=>u3 fun _ _=>u3 fun _ _=>by ring
private lemma jI {P:U4->Matrix (Fin 9) (Fin 9) ℂ} (hP:aD P) {η:b7 2} (h4:∀g ξ ζ,η g ![ξ,ζ]=(I/2) *
    (P g*(O ξ P g*O ζ P g - O ζ P g*O ξ P g)*P g).trace)
  (r:Fin 6) (d:ℕ) (g:Fin 9->tO ℂ)
  (gt:∀t∈o6 (0:ℝ) (mm/2),∀c:ℝ,∃j:Fin 9,ey d (g j) t c≠0)
  (heq:∀t∈o6 (0:ℝ) (mm/2),∀c:ℝ,P (aH r t c)=ay (fun j=>ey d (g j) t c)) :
  (∫ t in (0:ℝ)..(mm/2),∫ c in (0:ℝ)..(2*mm),(η (aH r t c) ![af r,cK r t]).re)=mm*(d:ℝ):=by
 let u:ℝ->ℝ->Fin 9->ℂ:=fun t c j=>ey d (g j) t c;let G:ℝ->ℝ->Fin 9->ℂ:=fun t c j=>j3 d (g j) t c
 let uth:ℝ->ℝ->Fin 9->ℂ:=fun t c j=>gB d (g j) t c;let B:ℝ->ℝ->Fin 9->ℂ:=fun t c j=>hO d (g j) t c
 let NR:ℝ->ℝ->ℝ:=fun t c=>∑ l,mY (u t c l);let N:ℝ->ℝ->ℂ:=fun t c=>(NR t c:ℂ)
 let Nt:ℝ->ℝ->ℂ:=fun t c=>∑ l,(star (G t c l)*u t c l+star (u t c l)*G t c l)
 let Nth:ℝ->ℝ->ℂ:=fun t c=>∑ l,(star (uth t c l)*u t c l+star (u t c l)*uth t c l)
 let α:ℝ->ℝ->ℂ:=fun t c=>(I/2)*((N t c)⁻¹*∑ l,star (u t c l)*uth t c l)
 let β:ℝ->ℝ->ℂ:=fun t c=>(I/2)*((N t c)⁻¹*∑ l,star (u t c l)*G t c l)
 let z:ℝ->ℝ->ℂ:=fun t c=>(I/2) *(-(N t c^2)⁻¹*Nt t c*(∑ l,star (u t c l)*uth t c l) +
    (N t c)⁻¹*∑ l,(star (G t c l)*uth t c l+star (u t c l)*B t c l))
 let E:ℝ->ℝ->ℂ:=fun t c=>(I/2) *(-(N t c^2)⁻¹*Nth t c*(∑ l,star (u t c l)*G t c l) +
    (N t c)⁻¹*∑ l,(star (uth t c l)*G t c l+star (u t c l)*B t c l))
 have e:∀{φ:ℝ->ℂ} {w:ℂ} {x:ℝ},
    HasDerivAt φ w x->HasDerivAt (fun y=>star (φ y)) (star w) x:=fun {φ w x} h=>by
  simpa[mT]using (oB.toContinuousLinearMap:ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x h
 have cf:∀t c,HasDerivAt (fun H=>N H c) (Nt t c) t ∧
    HasDerivAt (fun o=>N t o) (Nth t c) c:=fun t c=>by
  have dg:∀a b,N a b=∑ l,star (u a b l)*u a b l:=fun a b=>by
    simp only[N,NR,ob];exact u3 fun l _=>by rw[mul_comm,nE,nP]
  simp_rw[dg]
  exact⟨mX fun l _=>(e (bw d (g l) t c).1).mul (bw d (g l) t c).1,mX fun l _=>
      (e (bw d (g l) t c).2.1).mul (bw d (g l) t c).2.1⟩
 have bu:∀{t},t∈o6 (0:ℝ) (mm/2)->∀c,N t c≠0:=fun {t} A c=>nf.mpr (u1 (cr (pa.mpr (gt t A c))))
 have D:∀{t},t∈o6 (0:ℝ) (mm/2)->∀c,HasDerivAt (fun H=>(N H c)⁻¹) (-(N t c^2)⁻¹*Nt t c) t ∧
    HasDerivAt (fun o=>(N t o)⁻¹) (-(N t c^2)⁻¹*Nth t c) c:=fun {t} A c=>by
  refine⟨?_,?_⟩
  · have h:HasDerivAt (fun H=>(N H c)⁻¹) (-Nt t c/N t c^2) t:=(cf t c).1.inv (bu A c)
    have he : -Nt t c/N t c^2 = -(N t c^2)⁻¹*Nt t c:=by ring
    rwa[he]at h
  · have h:HasDerivAt (fun o=>(N t o)⁻¹) (-Nth t c/N t c^2) c:=(cf t c).2.inv (bu A c)
    have he : -Nth t c/N t c^2 = -(N t c^2)⁻¹*Nth t c:=by ring
    rwa[he]at h
 have f1:∀{t},t∈o6 (0:ℝ) (mm/2)->∀c,HasDerivAt (fun H=>(α H c).re) (z t c).re t:=fun {t} A c=>by
  have hs:HasDerivAt (fun H=>∑ l,star (u H c l)*uth H c l)
      (∑ l,(star (G t c l)*uth t c l+star (u t c l)*B t c l)) t:=
    mX fun l _=>(e (bw d (g l) t c).1).mul (bw d (g l) t c).2.2.1
  have hp:=((D A c).1.mul hs).const_mul (I/2);simpa[α,z,mT]using pU.hasFDerivAt.comp_hasDerivAt t hp
 have f2:∀{t},t∈o6 (0:ℝ) (mm/2)->∀c,HasDerivAt (fun o=>(β t o).re) (E t c).re c:=fun {t} A c=>by
  have hs:HasDerivAt (fun o=>∑ l,star (u t o l)*G t o l)
      (∑ l,(star (uth t c l)*G t c l+star (u t c l)*B t c l)) c:=
    mX fun l _=>(e (bw d (g l) t c).2.1).mul (bw d (g l) t c).2.2.2
  have hp:=((D A c).2.mul hs).const_mul (I/2);simpa[β,E,mT]using pU.hasFDerivAt.comp_hasDerivAt c hp
 have dm:∀t∈sD (0:ℝ) (mm/2),∀c:ℝ,η (aH r t c) ![af r,cK r t]=z t c-E t c:=fun t A c=>by
  have a3:t∈o6 (0:ℝ) (mm/2):=pG A
  have ar:∀a b i j,ay (u a b) i j=(N a b)⁻¹*(u a b i*star (u a b j)):=fun a b i j=>by simp[ay,N,NR]
  have W:∀i j,HasDerivAt (fun H=>ay (u H c) i j) (-(N t c^2)⁻¹*Nt t c*(u t c i*star (u t c j)) +
          (N t c)⁻¹*(G t c i*star (u t c j)+u t c i*star (G t c j))) t ∧
      HasDerivAt (fun o=>ay (u t o) i j) (-(N t c^2)⁻¹*Nth t c*(u t c i*star (u t c j)) +
          (N t c)⁻¹*(uth t c i*star (u t c j)+u t c i*star (uth t c j))) c:=
    fun i j=>by
      simp_rw[ar]
      exact⟨(D a3 c).1.mul ((bw d (g i) t c).1.mul (e (bw d (g j) t c).1)),
        (D a3 c).2.mul ((bw d (g i) t c).2.1.mul (e (bw d (g j) t c).2.1))⟩
  have h5:O (af r) P (aH r t c)=fun i j=> -(N t c^2)⁻¹*Nt t c*(u t c i*star (u t c j)) +
        (N t c)⁻¹*(G t c i*star (u t c j)+u t c i*star (G t c j)):=by
    ext i j
    have h0:HasDerivAt (fun s=>P (ah (aH r t c) (af r) s) i j)
        (a5 (af r) (fun q=>P q i j) (aH r t c)) 0:=by
      simpa only[aO]using(hP.lY i j).lE (aH r t c) (af r) 0
    have hL:=gh (F:=fun q=>P q i j) r t c h0
    have e4:(fun H=>ay (u H c) i j) =ᶠ[nhds t] (fun H=>P (aH r H c) i j):=
      s9 (isOpen_Ioo.mem_nhds A) fun H fn=>(tV (tV (heq H (pG fn) c) i) j).symm
    exact hL.unique ((W i j).1.congr_of_eventuallyEq e4.symm)
  have fp:O (cK r t) P (aH r t c)=fun i j=> -(N t c^2)⁻¹*Nth t c*(u t c i*star (u t c j)) +
        (N t c)⁻¹*(uth t c i*star (u t c j)+u t c i*star (uth t c j)):=by
    ext i j
    have h0:HasDerivAt (fun s=>P (ah (aH r t c) (cK r t) s) i j)
        (a5 (cK r t) (fun q=>P q i j) (aH r t c)) 0:=by
      simpa only[aO]using(hP.lY i j).lE (aH r t c) (cK r t) 0
    have hL:=fR (F:=fun q=>P q i j) r t c h0
    have e4:(fun o=>ay (u t o) i j) =ᶠ[nhds c] (fun o=>P (aH r t o) i j):=
      mh fun o=>(tV (tV (heq t a3 o) i) j).symm
    exact hL.unique ((W i j).2.congr_of_eventuallyEq e4.symm)
  rw[h4,h5,fp,heq t a3 c,hY (pa.mpr (gt t a3 c))];simp only[z,E,N,NR,Nt,Nth,u,<-mul_sub,mq,mK];ring
 have c1:Continuous (fun x:ℝ × ℝ=>(mi x.1:ℂ)):=mu.comp (o4.comp tX)
 have c2:Continuous (fun x:ℝ × ℝ=>(mn x.1:ℂ)):=mu.comp (o3.comp tX)
 have ea:∀m:ℕ,Continuous (fun x:ℝ × ℝ=>mQ (-(m:ℂ)*(x.2:ℂ)*I)):=fun _=>qE.comp
    ((continuous_const.mul (mu.comp tY)).mul tS)
 have ck:∀m:ℕ,Continuous (fun x:ℝ × ℝ=>((d-m:ℕ):ℂ)*(mi x.1:ℂ)^(d-m-1) * -(mn x.1:ℂ) *(mn x.1:ℂ)^m +
    (mi x.1:ℂ)^(d-m) *(((m:ℕ):ℂ)*(mn x.1:ℂ)^(m-1)*(mi x.1:ℂ))):=fun m=>
  (((continuous_const.mul (c1.pow _)).mul c2.neg).mul (c2.pow _)).add
    ((c1.pow _).mul ((continuous_const.mul (c2.pow _)).mul c1))
 have ab:∀j,Continuous (fun x:ℝ × ℝ=>u x.1 x.2 j):=fun j=>k4 d (g j)
 have d1:∀j,Continuous (fun x:ℝ × ℝ=>G x.1 x.2 j):=fun _=>
  u2 _ fun m _=>(continuous_const.mul (ck m)).mul (ea m)
 have Y:∀j,Continuous (fun x:ℝ × ℝ=>uth x.1 x.2 j):=fun _=>u2 _ fun m _=>
    (((continuous_const.mul (c1.pow _)).mul (c2.pow _)).mul (continuous_const.mul (ea m)))
 have au:∀j,Continuous (fun x:ℝ × ℝ=>B x.1 x.2 j):=fun _=>u2 _ fun m _=>
    (continuous_const.mul (ck m)).mul (continuous_const.mul (ea m))
 have h6:Continuous (fun x:ℝ × ℝ=>N x.1 x.2):=mu.comp (u2 _ fun l _=>rW.comp (ab l))
 have d2:ContinuousOn (fun x:ℝ × ℝ=>(N x.1 x.2)⁻¹) (o6 0 (mm/2)×ˢpR):=
  h6.continuousOn.inv₀ fun x hx=>bu hx.1 x.2
 have S:∀(a b:ℝ->ℝ->Fin 9->ℂ),(∀l,Continuous (fun x:ℝ × ℝ=>a x.1 x.2 l))->
    (∀l,Continuous (fun x:ℝ × ℝ=>b x.1 x.2 l))->
    ContinuousOn (fun x:ℝ × ℝ=>((I/2) *(-(N x.1 x.2^2)⁻¹*(∑ l,(star (a x.1 x.2 l)*u x.1 x.2 l +
          star (u x.1 x.2 l)*a x.1 x.2 l))*(∑ l,star (u x.1 x.2 l)*b x.1 x.2 l) +
        (N x.1 x.2)⁻¹*∑ l,(star (a x.1 x.2 l)*b x.1 x.2 l +star (u x.1 x.2 l)*B x.1 x.2 l))).re)
      (o6 0 (mm/2)×ˢpR):=fun a b ha hb=>
  nH.comp_continuousOn <| continuousOn_const.mul <|
    (((((d2.pow 2).neg.congr fun _ _=>by simp[inv_pow]).mul
      (u2 _ fun l _=>((continuous_star.comp (ha l)).mul (ab l)).add
        ((continuous_star.comp (ab l)).mul (ha l))).continuousOn).mul
      (u2 _ fun l _=>(continuous_star.comp (ab l)).mul (hb l)).continuousOn).add
      (d2.mul (u2 _ fun l _=>((continuous_star.comp (ha l)).mul (hb l)).add
          ((continuous_star.comp (ab l)).mul (au l))).continuousOn))
 have Q:ContinuousOn (fun x:ℝ × ℝ=>(z x.1 x.2).re) (o6 0 (mm/2)×ˢpR):=S G uth d1 Y
 have Z:ContinuousOn (fun x:ℝ × ℝ=>(E x.1 x.2).re) (o6 0 (mm/2)×ˢpR):=S uth G Y d1
 have K:(0:ℝ)≤mm/2:=by linarith[nJ]
 have ft:(0:ℝ)≤2*mm:=by linarith[nJ]
 have g0:∀{t},t∈o6 (0:ℝ) (mm/2)->∫ c in (0:ℝ)..(2*mm),(E t c).re=0:=fun {t} A=>by
  have a1:IntervalIntegrable (fun c=>(E t c).re) volume 0 (2*mm):=
    (Z.comp (continuous_const.prodMk tZ).continuousOn (fun c _=>⟨A,trivial⟩)).intervalIntegrable
  rw[n4 (fun c _=>f2 A c) a1]
  have T:∀m:ℕ,mQ (-(m:ℂ)*((2*mm:ℝ):ℂ)*I) =mQ (-(m:ℂ)*((0:ℝ):ℂ)*I):=fun m=>by
    have : -(m:ℂ)*((2*mm:ℝ):ℂ)*I =((-m:ℤ):ℂ)*(2 * ↑mm*I):=by push_cast;ring
    rw[this,Complex.exp_int_mul_two_pi_mul_I];simp
  have g1:u t (2*mm)=u t 0:=by ext j;dsimp only[u,ey];simp_rw[T]
  have e0:G t (2*mm)=G t 0:=by ext j;dsimp only[G,j3];simp_rw[T]
  simp[β,N,NR,g1,e0]
 have be:∫ t in (0:ℝ)..(mm/2),(∫ c in (0:ℝ)..(2*mm),(η (aH r t c) ![af r,cK r t]).re) =
    ∫ t in (0:ℝ)..(mm/2),(∫ c in (0:ℝ)..(2*mm),(z t c).re):=by
  have h7:∀ᵐ t ∂volume,t∈Set.uIoc 0 (mm/2)->(∫ c in (0:ℝ)..(2*mm),
        (η (aH r t c) ![af r,cK r t]).re) =
      (∫ c in (0:ℝ)..(2*mm),(z t c).re):=by
    have U:∀ᵐ t:ℝ ∂volume,t≠mm/2:=by
      rw[ae_iff]
      have:{t:ℝ | ¬t≠mm/2}={mm/2}:=by ext x;simp
      rw[this,Real.volume_singleton]
    refine U.mono fun t h9 A=> ?_
    rw[Set.uIoc_of_le K]at A;have df:t∈sD (0:ℝ) (mm/2):=⟨A.1,lt_of_le_of_ne A.2 h9⟩
    have a2:t∈o6 (0:ℝ) (mm/2):=pG df
    have heq_th:∀c,(η (aH r t c) ![af r,cK r t]).re =
        (z t c).re-(E t c).re:=fun c=>by rw[dm t df c,tf]
    simp_rw[heq_th]
    have g2:IntervalIntegrable (fun c=>(z t c).re) volume 0 (2*mm):=
      (Q.comp (continuous_const.prodMk tZ).continuousOn fun _ _=>⟨a2,trivial⟩).intervalIntegrable
    have g3:IntervalIntegrable (fun c=>(E t c).re) volume 0 (2*mm):=
      (Z.comp (continuous_const.prodMk tZ).continuousOn fun _ _=>⟨a2,trivial⟩).intervalIntegrable
    rw[oP g2 g3,g0 a2,sub_zero]
  exact intervalIntegral.integral_congr_ae h7
 rw[be]
 have e1:IntegrableOn (fun x:ℝ × ℝ=>(z x.1 x.2).re) (o6 0 (mm/2)×ˢo6 0 (2*mm)):=
  (Q.mono (Set.prod_mono_right (tt _))).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
 rw[je K ft e1];have g4:∀c,∫ t in (0:ℝ)..(mm/2),(z t c).re=(d:ℝ)/2:=fun c=>by
  have a1:IntervalIntegrable (fun t=>(z t c).re) volume 0 (mm/2):=by
    refine(Q.comp (continuous_id.prodMk tS).continuousOn ?_).intervalIntegrable
    rw[qr K];exact fun t A=>⟨A,trivial⟩
  rw[n4 (fun t A=>f1 (by rwa[qr K]at A) c) a1];have h0:uth 0 c=0:=by
    ext j;unfold uth gB;refine mz fun m _=> ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp[tz,zero_pow (Nat.ne_of_gt hm)]
  have e2:∀j,u (mm/2) c j =star ((g j).coeff d)*mQ (-(d:ℂ)*(c:ℂ)*I):=fun j=>by
    unfold u ey;rw[mw d]
    · simp[qd]
    · intro m hm eb;have ec:m< d:=rs (qV.mp (nV.mp hm)) eb;simp[rh,zero_pow (qW ec)]
    · intro h;exact absurd (nV.mpr (rL d)) h
  have V:∀j,uth (mm/2) c j=(-(d:ℂ)*I)*u (mm/2) c j:=fun j=>by
      rw[e2];unfold uth gB;rw[mw d]
      · simp[qd];ring
      · intro m hm eb;have ec:m< d:=rs (qV.mp (nV.mp hm)) eb;simp[rh,zero_pow (qW ec)]
      · intro h;exact absurd (nV.mpr (rL d)) h
  have g5:∑ l,star (u (mm/2) c l)*uth (mm/2) c l =(-(d:ℂ)*I)*N (mm/2) c:=by
    simp only[N,NR,ob,md];refine u3 fun l _=> ?_
    rw[V,<-nP,<-nE];ring
  have ge:=bu ⟨K,le_rfl⟩ c;have go:(α 0 c).re=0:=by simp[α,h0]
  have e3:(α (mm/2) c).re=(d:ℝ)/2:=by
    have:α (mm/2) c=((d:ℂ)/2):=by
      simp only[α,g5]
      calc (I/2)*((N (mm/2) c)⁻¹*(-(d:ℂ)*I*N (mm/2) c))
          = (-(I*I))*((d:ℂ)/2) *((N (mm/2) c)⁻¹*N (mm/2) c):=by ring
        _ = (d:ℂ)/2:=by rw[inv_mul_cancel₀ ge,rF];ring
    have h1:=tU sM this;rw[Complex.div_ofNat_re,Complex.natCast_re]at h1;exact h1
  rw[e3,go,sub_zero]
 simp_rw[g4];simp;ring
private lemma hZ(r:Fin 6)(t:ℝ){ω:bV 2}(e:aU ω) :
  ω ![af r,cK r t]=((mn t*mi t:ℝ):ℂ)*ω ![af r,aN r]:=by
 have g:∀x y:aa,ml (![af r,y]:Fin 2->aa) 1 x=![af r,x]:=fun x _=>by ext i;fin_cases i<;>rfl
 have h:∀x y,ω ![af r,x+y]=ω ![af r,x]+ω ![af r,y]:=fun x y=>by
  simpa[g]using ω.map_update_add ![af r,y] 1 x y
 have d:∀(c:ℝ) x,ω ![af r,c•x]=(c:ℂ)*ω ![af r,x]:=fun c x=>by
  simpa[g,mD]using ω.map_update_smul ![af r,x] 1 c x
 rw[jn,h,h,d,d,d,e _ 1 (d9 _),e _ 1 (d9 _)];ring
private lemma j4 {c:b7 2} (g:av c∧aL c∧bc c=0) (r:Fin 6) {d:ℕ} (E:1≤d) (l:(∫ t in (0:ℝ)..(mm/2),
   ∫ e in (0:ℝ)..(2*mm),(c (aH r t e) ![af r,cK r t]).re) =
   mm*(d:ℝ)) :
  1≤(b9 c ![af r,aN r]).re:=by
 rcases eg g.1 g.2.1 g.2.2 with⟨U,z,A,w,_⟩;set y:ℝ:=(b9 c ![af r,aN r]).re
 have h:∀t:ℝ,(b9 c ![af r,cK r t]).re =y*(mn t*mi t):=fun t=>by
  rw[hZ r t (g.2.1.lg (fun v=>(g.1 v).continuous)),qU,oS,qn,zero_mul,sub_zero,mul_comm]
 have o:(∫ t in (0:ℝ)..(mm/2),∫ e in (0:ℝ)..(2*mm),(b9 c ![af r,cK r t]).re)=mm*y:=by
  simp_rw[h,intervalIntegral.integral_const,tW,sub_zero,show ∀t,2*mm*(y*(mn t*mi t)) =
    (2*mm*y)*(mn t*mi t) from fun _=>by ring,
   nG]
  have G:∫ t in (0:ℝ)..(mm/2),mn t*mi t=1/2:=by
   have W:∀t:ℝ,HasDerivAt (fun s=>mn s^2/2) (mn t*mi t) t:=fun t=>by
     have Y:HasDerivAt (fun s=>mn s^2/2) (((2:ℕ)*mn t^(2-1)*mi t)/2) t:=((qe t).pow 2).div_const 2
     convert Y using 1;norm_num;ring
   rw[n4 (fun t _=>W t) ((o3.mul o4).intervalIntegrable _ _)];simp[qd,tz]
  rw[G];ring
 have B:Continuous (fun x:ℝ × ℝ=>(b9 c ![af r,cK r x.1]).re):=by
  simp_rw[h];exact continuous_const.mul ((o3.comp tX).mul (o4.comp tX))
 have D:Continuous (fun x:ℝ × ℝ=>(c (aH r x.1 x.2) ![af r,cK r x.1]).re):=by
  have Z:∀x:ℝ × ℝ,c (aH r x.1 x.2) ![af r,cK r x.1] =
    ((mn x.1*mi x.1:ℝ):ℂ)*c (aH r x.1 x.2) ![af r,aN r]:=
   fun x=>hZ r x.1 (g.2.1 _)
  simp_rw[Z]
  exact nH.comp ((mu.comp ((o3.comp tX).mul (o4.comp tX))).mul
   ((g.1 ![af r,aN r]).continuous.comp (cD r)))
 have S:(mm*y)-(mm*(d:ℝ))=0:=by
  rw[<-o,<-l]
  have H:∀t e,(b9 c ![af r,cK r t]).re - (c (aH r t e) ![af r,cK r t]).re =
    (bc U (aH r t e) ![af r,cK r t]).re:=fun t e=>by
   simpa[aS]using tU sM (tU (fun ω:b7 2=>ω (aH r t e) ![af r,cK r t]) w)
  have K:∀t,(∫ e in (0:ℝ)..(2*mm),(b9 c ![af r,cK r t]).re) -
    (∫ e in (0:ℝ)..(2*mm),(c (aH r t e) ![af r,cK r t]).re) =
    ∫ e in (0:ℝ)..(2*mm),(bc U (aH r t e) ![af r,cK r t]).re:=fun t=>by
   have L:IntervalIntegrable (fun e=>(b9 c ![af r,cK r t]).re) volume 0 (2*mm):=
    (B.comp (continuous_const.prodMk tZ)).intervalIntegrable _ _
   have N:IntervalIntegrable (fun e=>(c (aH r t e) ![af r,cK r t]).re) volume 0 (2*mm):=
    (D.comp (continuous_const.prodMk tZ)).intervalIntegrable _ _
   rw[<-oP L N];simp_rw[H]
  have P:IntervalIntegrable (fun t=>∫ e in (0:ℝ)..(2*mm),(b9 c ![af r,cK r t]).re) volume 0 (mm/2):=
   (pd (f:=fun t e=>(b9 c ![af r,cK r t]).re) B 0 (2*mm)).intervalIntegrable _ _
  have Q:IntervalIntegrable (fun t=>∫ e in (0:ℝ)..(2*mm),(c (aH r t e) ![af r,cK r t]).re)
    volume 0 (mm/2):=
   (pd (f:=fun t e=>(c (aH r t e) ![af r,cK r t]).re) D 0 (2*mm)).intervalIntegrable _ _
  rw[<-oP P Q];exact(intervalIntegral.integral_congr fun t _=>K t).trans (kD r z A)
 have V:y=(d:ℝ):=mul_left_cancel₀ (u1 nJ) (by linarith);have T:(1:ℝ)≤(d:ℝ):=by exact_mod_cast E
 linarith
private lemma fh {f:PartialFlag 2->ProjSpace 8} (w:IsProjectiveEmbedding f)
  {P:U4->Matrix (Fin 9) (Fin 9) ℂ}
  (c:P=fun g=>(cs (by omega) (by omega) f g).transpose) (y:aD P)
  {e:b7 2} (h:av e∧aL e∧bc e=0)
  (l:∀g ξ ζ,e g ![ξ,ζ]=(I/2) *(P g*(O ξ P g*O ζ P g - O ζ P g*O ξ P g)*P g).trace)
  (r:Fin 6) (z:r=0∨r=3) :
  1≤(b9 e ![af r,aN r]).re:=by
 rcases jW f w r z with⟨d,g,o,_,s,heq⟩
 exact j4 h r o (jI y l r d g s fun t A B=>(tV c _).trans (heq t A B))
private lemma l6{P:U4->Matrix (Fin 9) (Fin 9) ℂ}(c:aD P) : av (aT P 1:b7 2)∧aL (aT P 1:b7 2) ∧
 bc (aT P 1:b7 2)=0:=c.m5 1
private lemma j5:¬HasProjectiveEmbedding 2 8:=fun⟨f,d⟩=>by
 have e:aD (fun g=>(cs (by omega) (by omega) f g).transpose):=
  cX (dX (k:=2) (by omega) (by omega) d.1).1
 have h:=i7 e;have c:=l6 e
 exact dS f d (fh d rfl e c h 0 (Or.inl rfl)) (fh d rfl e c h 3 (Or.inr rfl))
end
end M
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326330.main) := by
  rintro (h2 | h3)
  · exact M.j5 h2.1
  · exact M.j2 h3.1
